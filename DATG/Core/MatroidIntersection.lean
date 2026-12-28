/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CutFlow
import DATG.Core.TotalUnimodularity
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
5. **Matroid Minors (Restriction & Contraction) & Universal Rank-2 Gluing (`Section 5`):**
   - Restriction `matroidRestrict` (`M | F`) and contraction `matroidContract` (`M / F`), their
     exact rank formulas (`matroidRestrict_rank`, `matroidContract_rank`), basis-invariance of
     contraction (`matroidContract_indep_of_isBasis`), and free basis combination
     (`matroid_combine_bases`).
   - Perfect pairings (`PerfectPairing`), paired two-base split goodness (`IsGoodMatroid`),
     tight-flat two-base splitting (`exists_two_bases_of_tight`), and universal rank-2 flat
     gluing (`rank2_universal_gluing_clean`, `rank2_universal_gluing`).
6. **Frank's Crossing-Supermodular Base Polyhedron, Two-Base Rebalancing, & Forest Flow Routing (`Section 6`):**
   - Crossing-supermodular base matroid (`crossingBaseMatroid`, `crossingBaseMatroid_isBasis_iff`)
     and exact two-base decomposition (`crossing_supermodular_two_base_decomp`) via cross-free
     basis extraction and two-laminar total unimodularity.
   - Akrami–Liu–Raj–Végh subset balancing between two disjoint bases (`balance_two_bases`) via
     strongly-connected-component shortest-path triangular exchange.
   - Spanning-forest signed integral flow routing (`exists_signed_int_flow_of_comp_sum_zero`).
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

export DATG.Core.CutFlow (UndirAdj UndirReach undirAdj_symm undirReach_refl
  undirReach_trans undirReach_symm undirReach_mono
  undirComp undirComps mem_undirComp self_mem_undirComp
  undirComp_eq_of_reach undirComp_eq_iff_reach undirComp_empty)

section UndirComps

variable {V B : Type*} [Fintype V] [DecidableEq V]

/-- Number of undirected connected components of `(V, S)`. -/
noncomputable def numComps (H : MultiDigraph V B) (S : Finset B) : ℕ :=
  (undirComps H S).card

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

/-! ## Section 5: Matroid Minors (Restriction & Contraction) & Universal Rank-2 Gluing -/

section Rank2Gluing

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Restriction of a finite matroid `M` to a subset `F : Finset E`. -/
def matroidRestrict (M : FinMatroid E) (F : Finset E) : FinMatroid {e : E // e ∈ F} where
  Indep I := M.Indep (I.image Subtype.val)
  indep_empty := by simpa using M.indep_empty
  indep_subset hIJ hJ := M.indep_subset (Finset.image_subset_image hIJ) hJ
  indep_aug := fun {I J} hI hJ hlt => by
    have hlt' : (I.image Subtype.val).card < (J.image Subtype.val).card := by
      rwa [Finset.card_image_of_injective _ Subtype.val_injective,
           Finset.card_image_of_injective _ Subtype.val_injective]
    obtain ⟨x, hx, hind⟩ := M.indep_aug hI hJ hlt'
    rcases Finset.mem_sdiff.mp hx with ⟨hxJ, hxI⟩
    rcases Finset.mem_image.mp hxJ with ⟨e, heJ, rfl⟩
    refine ⟨e, Finset.mem_sdiff.mpr ⟨heJ, fun heI => hxI (Finset.mem_image_of_mem _ heI)⟩, ?_⟩
    simpa [Finset.image_insert] using hind

/-- Contraction of a finite matroid `M` by a subset `F : Finset E`. -/
noncomputable def matroidContract (M : FinMatroid E) (F : Finset E) : FinMatroid {e : E // e ∉ F} :=
  let BF := (M.exists_basis F).choose
  let hBF : M.IsBasis BF F := (M.exists_basis F).choose_spec
  { Indep := fun I => M.Indep (I.image Subtype.val ∪ BF)
    indep_empty := by simpa using hBF.2.1
    indep_subset := fun hIJ hJ =>
      M.indep_subset (Finset.union_subset_union_left (Finset.image_subset_image hIJ)) hJ
    indep_aug := fun {I J} hI hJ hlt => by
      have hdI : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
      have hdJ : Disjoint (J.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
      have hlt' : (I.image Subtype.val ∪ BF).card < (J.image Subtype.val ∪ BF).card := by
        rw [Finset.card_union_of_disjoint hdI, Finset.card_union_of_disjoint hdJ,
            Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_image_of_injective _ Subtype.val_injective]
        omega
      obtain ⟨x, hx, hind⟩ := M.indep_aug hI hJ hlt'
      rcases Finset.mem_sdiff.mp hx with ⟨hxJ, hxI⟩
      have hxnotBF : x ∉ BF := fun h => hxI (Finset.mem_union_right _ h)
      rcases Finset.mem_union.mp hxJ with hxJi | hxBF
      · rcases Finset.mem_image.mp hxJi with ⟨e, heJ, rfl⟩
        refine ⟨e, Finset.mem_sdiff.mpr ⟨heJ, fun heI => hxI (Finset.mem_union_left _ (Finset.mem_image_of_mem _ heI))⟩, ?_⟩
        simpa [Finset.image_insert, Finset.insert_union] using hind
      · exact absurd hxBF hxnotBF }

lemma matroidRestrict_rank (M : FinMatroid E) (F : Finset E) (S : Finset {e : E // e ∈ F}) :
    (matroidRestrict M F).rank S = M.rank (S.image Subtype.val) := by
  apply le_antisymm
  · refine (matroidRestrict M F).rank_le_of_forall fun I hIS hI => ?_
    calc I.card = (I.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ M.rank (S.image Subtype.val) := M.card_le_rank (Finset.image_subset_image hIS) hI
  · obtain ⟨B, hBS, hBind, hBcard⟩ := M.exists_indep_card_eq_rank (S.image Subtype.val)
    let B' : Finset {e : E // e ∈ F} := S.filter fun e => e.1 ∈ B
    have himg : B'.image Subtype.val = B := by
      ext x; simp only [B', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, heB⟩, rfl⟩; exact heB
      · intro hxB; rcases Finset.mem_image.mp (hBS hxB) with ⟨e, heS, rfl⟩; exact ⟨e, ⟨heS, hxB⟩, rfl⟩
    calc M.rank (S.image Subtype.val) = B.card := hBcard.symm
      _ = B'.card := by rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      _ ≤ (matroidRestrict M F).rank S := (matroidRestrict M F).card_le_rank (Finset.filter_subset _ _) (by change M.Indep (B'.image Subtype.val); rw [himg]; exact hBind)

lemma matroidContract_rank (M : FinMatroid E) (F : Finset E) (S : Finset {e : E // e ∉ F}) :
    (matroidContract M F).rank S = M.rank (S.image Subtype.val ∪ F) - M.rank F := by
  let BF := (M.exists_basis F).choose
  have hBF : M.IsBasis BF F := (M.exists_basis F).choose_spec
  have hBFc : BF.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF.1 hBF.2.1).mp hBF
  apply le_antisymm
  · refine (matroidContract M F).rank_le_of_forall fun I hIS hI => ?_
    have hd : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
    have hle := M.card_le_rank (Finset.union_subset_union (Finset.image_subset_image hIS) hBF.1) hI
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective, hBFc] at hle
    omega
  · obtain ⟨B, hsub, hBbas⟩ := M.exists_basis_superset (hBF.1.trans Finset.subset_union_right) hBF.2.1
    have hBcard : B.card = M.rank (S.image Subtype.val ∪ F) := (M.isBasis_iff_card_eq_rank hBbas.1 hBbas.2.1).mp hBbas
    let I : Finset {e : E // e ∉ F} := S.filter fun e => e.1 ∈ B
    have hEq : I.image Subtype.val ∪ BF = B := by
      apply Finset.Subset.antisymm
      · refine Finset.union_subset (fun x hx => ?_) hsub
        rcases Finset.mem_image.mp hx with ⟨e, heI, rfl⟩; exact (Finset.mem_filter.mp heI).2
      · intro x hxB
        by_cases hxF : x ∈ F
        · refine Finset.mem_union_right _ ?_
          by_contra hxBF
          have hind : M.Indep (insert x BF) := M.indep_subset (Finset.insert_subset_iff.mpr ⟨hxB, hsub⟩) hBbas.2.1
          exact hxBF (hBF.2.2 (insert x BF) (Finset.subset_insert _ _) (Finset.insert_subset_iff.mpr ⟨hxF, hBF.1⟩) hind ▸ Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp (hBbas.1 hxB) with hSi | hF
          · rcases Finset.mem_image.mp hSi with ⟨e, heS, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hxB⟩, rfl⟩)
          · exact absurd hF hxF
    have hd : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
    have hIcard : I.card = M.rank (S.image Subtype.val ∪ F) - M.rank F := by
      have : (I.image Subtype.val ∪ BF).card = B.card := congrArg Finset.card hEq
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective, hBFc, hBcard] at this
      omega
    rw [← hIcard]
    exact (matroidContract M F).card_le_rank (Finset.filter_subset _ _) (by change M.Indep (I.image Subtype.val ∪ BF); rw [hEq]; exact hBbas.2.1)

/-- Independence in `matroidContract M F` is independent of the chosen basis of `F`! -/
lemma matroidContract_indep_of_isBasis (M : FinMatroid E) (F : Finset E)
    {BF : Finset E} (hBF : M.IsBasis BF F) {I : Finset {e : E // e ∉ F}}
    (hI : (matroidContract M F).Indep I) :
    M.Indep (I.image Subtype.val ∪ BF) := by
  let BF₀ := (M.exists_basis F).choose
  have hBF₀ : M.IsBasis BF₀ F := (M.exists_basis F).choose_spec
  have hBFc : BF.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF.1 hBF.2.1).mp hBF
  have hBF₀c : BF₀.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF₀.1 hBF₀.2.1).mp hBF₀
  have hcl : M.closure BF = M.closure BF₀ := by
    have h1 : M.closure BF = M.closure F := M.closure_eq_of_indep_subset_closure hBF.2.1
      (hBF.1.trans (M.subset_closure F)) hBFc
    have h2 : M.closure BF₀ = M.closure F := M.closure_eq_of_indep_subset_closure hBF₀.2.1
      (hBF₀.1.trans (M.subset_closure F)) hBF₀c
    exact h1.trans h2.symm
  have hd : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
  have hd0 : Disjoint (I.image Subtype.val) BF₀ := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF₀.1 h2)
  -- `rank(I ∪ BF) = rank(I ∪ BF₀) = |I| + |BF₀| = |I| + |BF|`!
  have hcl_u : M.rank (I.image Subtype.val ∪ BF) = M.rank (I.image Subtype.val ∪ BF₀) := by
    have hsub1 : I.image Subtype.val ∪ BF₀ ⊆ M.closure (I.image Subtype.val ∪ BF) := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact M.subset_closure _ (Finset.mem_union_left _ h)
      · exact M.closure_mono Finset.subset_union_right (hcl.symm ▸ M.subset_closure BF₀ h)
    have hsub2 : I.image Subtype.val ∪ BF ⊆ M.closure (I.image Subtype.val ∪ BF₀) := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact M.subset_closure _ (Finset.mem_union_left _ h)
      · exact M.closure_mono Finset.subset_union_right (hcl ▸ M.subset_closure BF h)
    exact le_antisymm ((M.rank_mono hsub2).trans (by rw [M.rank_closure]))
                      ((M.rank_mono hsub1).trans (by rw [M.rank_closure]))
  rw [← M.rank_eq_card_iff_indep, hcl_u, M.rank_eq_card_iff_indep.mpr hI,
      Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd, hBF₀c, hBFc]

/-- Bases of `matroidRestrict M F` and `matroidContract M F` combine freely into bases of `M`. -/
theorem matroid_combine_bases (M : FinMatroid E) (F : Finset E)
    {B₁ : Finset {e : E // e ∈ F}} {B₂ : Finset {e : E // e ∉ F}}
    (h₁ : (matroidRestrict M F).IsBasis B₁ Finset.univ)
    (h₂ : (matroidContract M F).IsBasis B₂ Finset.univ) :
    M.IsBasis (B₁.image Subtype.val ∪ B₂.image Subtype.val) Finset.univ := by
  have huniv1 : (Finset.univ : Finset {e : E // e ∈ F}).image Subtype.val = F := by
    ext x; simp
  have huniv2 : (Finset.univ : Finset {e : E // e ∉ F}).image Subtype.val ∪ F = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases h : x ∈ F; exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩
  have hB₁_F : M.IsBasis (B₁.image Subtype.val) F := by
    have hcard : B₁.card = M.rank F := by
      have := ((matroidRestrict M F).isBasis_iff_card_eq_rank h₁.1 h₁.2.1).mp h₁
      rwa [matroidRestrict_rank, huniv1] at this
    exact (M.isBasis_iff_card_eq_rank
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2) h₁.2.1).mpr
      ((Finset.card_image_of_injective _ Subtype.val_injective).trans hcard)
  have hind : M.Indep (B₁.image Subtype.val ∪ B₂.image Subtype.val) := by
    rw [Finset.union_comm]; exact matroidContract_indep_of_isBasis M F hB₁_F h₂.2.1
  have hB₂_card : B₂.card = M.rank Finset.univ - M.rank F := by
    have := ((matroidContract M F).isBasis_iff_card_eq_rank h₂.1 h₂.2.1).mp h₂
    rwa [matroidContract_rank, huniv2] at this
  have hd : Disjoint (B₁.image Subtype.val) (B₂.image Subtype.val) := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨e1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e2, _, heq⟩
    exact e2.2 (heq ▸ e1.2)
  have hcard : (B₁.image Subtype.val ∪ B₂.image Subtype.val).card = M.rank Finset.univ := by
    have hB1c : B₁.card = M.rank F := by
      have h := (M.isBasis_iff_card_eq_rank hB₁_F.1 hB₁_F.2.1).mp hB₁_F
      rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective, hB1c, hB₂_card]
    have := M.rank_mono (Finset.subset_univ F); omega
  exact (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hind).mpr hcard

/-- A perfect pairing of a type `α`: a fixed-point-free involution `mate : α → α`. -/
structure PerfectPairing (α : Type*) where
  /-- Partner map. -/
  mate : α → α
  /-- Involution property. -/
  invol : ∀ x : α, mate (mate x) = x
  /-- No fixed points. -/
  ne_self : ∀ x : α, mate x ≠ x

/-- A finite matroid `M` on `2r` elements is **good** if every perfect
pairing of its ground set splits into two disjoint bases. -/
def IsGoodMatroid {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α) : Prop :=
  Fintype.card α = 2 * M.rank Finset.univ ∧
  ∀ P : PerfectPairing α,
    ∃ B₀ B₁ : Finset α,
      M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧
      ∀ x : α, x ∈ B₀ ↔ P.mate x ∈ B₁

/-- In a rank-2 matroid on 4 elements partitioning into two bases, there exists a pairing `Q` of
the 4 elements such that every transversal of `Q` is a basis. -/
private lemma rank2_four_exists_good_pairing {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (_hcard : Fintype.card α = 4) (hrank : M.rank Finset.univ = 2)
    (A₀ A₁ : Finset α) (hA₀ : M.IsBasis A₀ Finset.univ) (hA₁ : M.IsBasis A₁ Finset.univ)
    (hdisj : Disjoint A₀ A₁) (hunion : A₀ ∪ A₁ = Finset.univ) :
    ∃ q : PerfectPairing α,
      ∀ T : Finset α, T.card = 2 → (∀ x : α, x ∈ T ↔ q.mate x ∉ T) → M.IsBasis T Finset.univ := by
  have hc0 : A₀.card = 2 := ((M.isBasis_iff_card_eq_rank hA₀.1 hA₀.2.1).mp hA₀).trans hrank
  have hc1 : A₁.card = 2 := ((M.isBasis_iff_card_eq_rank hA₁.1 hA₁.2.1).mp hA₁).trans hrank
  obtain ⟨a, b, hab, hA0eq⟩ := Finset.card_eq_two.mp hc0
  obtain ⟨c, d, hcd, hA1eq⟩ := Finset.card_eq_two.mp hc1
  have hac : a ≠ c := fun h =>
    Finset.disjoint_left.mp hdisj
      (show a ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_self a {b})
      (show a ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_self c {d})
  have had : a ≠ d := fun h =>
    Finset.disjoint_left.mp hdisj
      (show a ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_self a {b})
      (show a ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hbc : b ≠ c := fun h =>
    Finset.disjoint_left.mp hdisj
      (show b ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (show b ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_self c {d})
  have hbd : b ≠ d := fun h =>
    Finset.disjoint_left.mp hdisj
      (show b ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (show b ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hcov : ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d := fun x => by
    have : x ∈ A₀ ∪ A₁ := hunion ▸ Finset.mem_univ x
    rw [hA0eq, hA1eq] at this; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have hpair_bas : ∀ u v : α, u ≠ v → M.Indep {u, v} → M.IsBasis {u, v} Finset.univ := fun u v huv hi =>
    (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hi).mpr (by rw [Finset.card_pair huv, hrank])
  have hmk_pairing : ∀ (x y z w : α), x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (∀ t : α, t = x ∨ t = y ∨ t = z ∨ t = w) →
      M.Indep {x, z} → M.Indep {x, w} → M.Indep {y, z} → M.Indep {y, w} →
      ∃ q : PerfectPairing α,
        ∀ T : Finset α, T.card = 2 → (∀ t : α, t ∈ T ↔ q.mate t ∉ T) → M.IsBasis T Finset.univ := by
    intro x y z w hxy hxz hxw hyz hyw hzw hcv hxzI hxwI hyzI hywI
    let m : α → α := fun t => if t = x then y else if t = y then x else if t = z then w else z
    let q : PerfectPairing α :=
      { mate := m
        invol := fun t => by rcases hcv t with rfl | rfl | rfl | rfl <;> simp [m, hxy.symm, hxz.symm, hxw.symm, hyz.symm, hyw.symm, hzw.symm]
        ne_self := fun t => by rcases hcv t with rfl | rfl | rfl | rfl <;> simp [m, hxy, hxy.symm, hxz.symm, hxw.symm, hyz.symm, hyw.symm, hzw, hzw.symm] }
    refine ⟨q, fun T _ hT => ?_⟩
    by_cases hxT : x ∈ T
    · have hy_not : y ∉ T := fun h => ((hT x).mp hxT) (by simp [q, m, h])
      by_cases hzT : z ∈ T
      · have hw_not : w ∉ T := fun h => ((hT z).mp hzT) (by simp [q, m, hxz.symm, hyz.symm, h])
        have hEq : T = {x, z} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hy_not, hzT, hw_not, hxy.symm, hxz, hxz.symm, hxw.symm, hyz, hzw.symm]
        exact hEq ▸ hpair_bas x z hxz hxzI
      · have hwT : w ∈ T := (hT w).mpr (by simp [q, m, hxw.symm, hyw.symm, hzw.symm, hzT])
        have hEq : T = {x, w} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hy_not, hzT, hwT, hxy.symm, hxz.symm, hxw, hxw.symm, hyw, hzw]
        exact hEq ▸ hpair_bas x w hxw hxwI
    · have hyT : y ∈ T := (hT y).mpr (by simp [q, m, hxy.symm, hxT])
      by_cases hzT : z ∈ T
      · have hw_not : w ∉ T := fun h => ((hT z).mp hzT) (by simp [q, m, hxz.symm, hyz.symm, h])
        have hEq : T = {y, z} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hyT, hzT, hw_not, hxy, hxz, hyz, hyz.symm, hyw.symm, hzw.symm]
        exact hEq ▸ hpair_bas y z hyz hyzI
      · have hwT : w ∈ T := (hT w).mpr (by simp [q, m, hxw.symm, hyw.symm, hzw.symm, hzT])
        have hEq : T = {y, w} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hyT, hzT, hwT, hxy, hxw, hyz.symm, hyw, hyw.symm, hzw]
        exact hEq ▸ hpair_bas y w hyw hywI
  have habI : M.Indep {a, b} := hA0eq ▸ hA₀.2.1
  have hcdI : M.Indep {c, d} := hA1eq ▸ hA₁.2.1
  have ha_ind : M.Indep {a} := M.indep_subset (by simp) habI
  have hb_ind : M.Indep {b} := M.indep_subset (by simp) habI
  have hc_ind : M.Indep {c} := M.indep_subset (by simp) hcdI
  have hd_ind : M.Indep {d} := M.indep_subset (by simp) hcdI
  have hpar_safe : ∀ u v w : α, u ≠ w → M.Indep {v} → ¬ M.Indep {u, v} → M.Indep {u, w} → M.Indep {v, w} := by
    intro u v w huw_ne hv_ind hdep huw
    by_contra hvw_dep
    have hu_ind : M.Indep {u} := M.indep_subset (by simp) huw
    have huv : u ≠ v := fun h => by subst h; exact hdep (by simpa using hv_ind)
    have hvw : v ≠ w := fun h => hdep (by rwa [h])
    have huv_r : M.rank {u, v} = 1 := by
      have h1 := M.card_le_rank (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v})) hu_ind
      have h2 := M.rank_le_card {u, v}
      have h3 : M.rank {u, v} ≠ 2 := fun h => hdep (M.rank_eq_card_iff_indep.mp (by rwa [Finset.card_pair huv]))
      rw [Finset.card_singleton] at h1; rw [Finset.card_pair huv] at h2; omega
    have hvw_r : M.rank {v, w} = 1 := by
      have h1 := M.card_le_rank (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {w})) hv_ind
      have h2 := M.rank_le_card {v, w}
      have h3 : M.rank {v, w} ≠ 2 := fun h => hvw_dep (M.rank_eq_card_iff_indep.mp (by rwa [Finset.card_pair hvw]))
      rw [Finset.card_singleton] at h1; rw [Finset.card_pair hvw] at h2; omega
    have hu_cl_v : u ∈ M.closure {v} := by
      rw [M.mem_closure, huv_r, M.rank_eq_card_iff_indep.mpr hv_ind, Finset.card_singleton]
    have hw_cl_v : w ∈ M.closure {v} := by
      rw [M.mem_closure, Finset.pair_comm w v, hvw_r, M.rank_eq_card_iff_indep.mpr hv_ind, Finset.card_singleton]
    have hle : M.rank {u, w} ≤ 1 := by
      calc M.rank {u, w} ≤ M.rank (M.closure {v}) := M.rank_mono (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
        _ = M.rank {v} := M.rank_closure _
        _ = 1 := by rw [M.rank_eq_card_iff_indep.mpr hv_ind, Finset.card_singleton]
    have := M.rank_eq_card_iff_indep.mpr huw; rw [Finset.card_pair huw_ne] at this; omega
  by_cases h1 : M.Indep {a, c}
  · by_cases h2 : M.Indep {a, d}
    · by_cases h3 : M.Indep {b, c}
      · exact hmk_pairing b d a c hbd hab.symm hbc had.symm hcd.symm hac
          (fun t => by rcases hcov t with h | h | h | h <;> tauto)
          (by rwa [Finset.pair_comm]) h3 (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm])
      · have hbd_I : M.Indep {b, d} := hpar_safe c b d hcd hb_ind (by rwa [Finset.pair_comm]) hcdI
        exact hmk_pairing b c a d hbc hab.symm hbd hac.symm hcd had
          (fun t => by rcases hcov t with h | h | h | h <;> tauto)
          (by rwa [Finset.pair_comm]) hbd_I (by rwa [Finset.pair_comm]) hcdI
    · have hdb_I : M.Indep {d, b} := hpar_safe a d b hab hd_ind h2 habI
      exact hmk_pairing a d b c had hab hac hbd.symm hcd.symm hbc
        (fun t => by rcases hcov t with h | h | h | h <;> tauto)
        habI h1 hdb_I (by rwa [Finset.pair_comm])
  · have had_I : M.Indep {a, d} := hpar_safe c a d hcd ha_ind (by rwa [Finset.pair_comm]) hcdI
    have hcb_I : M.Indep {c, b} := hpar_safe a c b hab hc_ind h1 habI
    exact hmk_pairing a c b d hac hab had hbc.symm hcd hbd
      (fun t => by rcases hcov t with h | h | h | h <;> tauto)
      habI had_I hcb_I hcdI

/-- **Universal Rank-2 Flat Gluing (Base-Split Form):**
Let `M` be a finite matroid on `2r` elements partitioning into two bases, and let `F ⊆ E` be a tight
rank-2 flat (`|F| = 4`, `r(F) = 2`). If the contraction `M / F` is good, then `M` is good. -/
theorem rank2_universal_gluing_clean {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (S : Finset α)
    (hcard_tot : Fintype.card α = 2 * M.rank Finset.univ)
    (hS_card : S.card = 4)
    (hS_rank : M.rank S = 2)
    (hM₁_split : ∃ A₀ A₁ : Finset {x : α // x ∈ S},
      (matroidRestrict M S).IsBasis A₀ Finset.univ ∧ (matroidRestrict M S).IsBasis A₁ Finset.univ ∧
      Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = Finset.univ)
    (hM₂_good : IsGoodMatroid (matroidContract M S)) :
    IsGoodMatroid M := by
  let M₁ := matroidRestrict M S
  let M₂ := matroidContract M S
  have hS_tcard : Fintype.card {x : α // x ∈ S} = 4 := by simpa [Fintype.card_coe] using hS_card
  have hM₁_rank : M₁.rank Finset.univ = 2 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ S}).image Subtype.val = S by ext x; simp, hS_rank]
  obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := hM₁_split
  obtain ⟨q, hq_bas⟩ := rank2_four_exists_good_pairing M₁ hS_tcard hM₁_rank A₀ A₁ hA₀ hA₁ hAd hAu
  have hglue : ∀ (P : PerfectPairing α)
      (F₀ F₁ : Finset {x : α // x ∈ S}) (C₀ C₁ : Finset {x : α // x ∉ S}),
      M₁.IsBasis F₀ Finset.univ → M₁.IsBasis F₁ Finset.univ →
      Disjoint F₀ F₁ → F₀ ∪ F₁ = Finset.univ →
      M₂.IsBasis C₀ Finset.univ → M₂.IsBasis C₁ Finset.univ →
      Disjoint C₀ C₁ → C₀ ∪ C₁ = Finset.univ →
      (∀ x : α, x ∈ (F₀.image Subtype.val ∪ C₀.image Subtype.val) ↔
        P.mate x ∈ (F₁.image Subtype.val ∪ C₁.image Subtype.val)) →
      ∃ B₀ B₁ : Finset α, M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
        Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧ ∀ x, x ∈ B₀ ↔ P.mate x ∈ B₁ := by
    intro P F₀ F₁ C₀ C₁ hF₀ hF₁ hFd hFu hC₀ hC₁ hCd hCu hsep
    refine ⟨F₀.image Subtype.val ∪ C₀.image Subtype.val,
            F₁.image Subtype.val ∪ C₁.image Subtype.val,
            matroid_combine_bases M S hF₀ hC₀, matroid_combine_bases M S hF₁ hC₁, ?_, ?_, hsep⟩
    · rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp hFd ha (Subtype.ext hab ▸ hb)
      · rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, _, hab⟩
        exact b.2 (hab ▸ a.2)
      · rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, _, hab⟩
        exact a.2 (hab.symm ▸ b.2)
      · rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp hCd ha (Subtype.ext hab ▸ hb)
    · ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hx : x ∈ S
      · rcases Finset.mem_union.mp (hFu ▸ Finset.mem_univ (⟨x, hx⟩ : {y : α // y ∈ S})) with h | h
        · exact Or.inl (Or.inl ⟨⟨x, hx⟩, h, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨x, hx⟩, h, rfl⟩)
      · rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (⟨x, hx⟩ : {y : α // y ∉ S})) with h | h
        · exact Or.inl (Or.inr ⟨⟨x, hx⟩, h, rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨x, hx⟩, h, rfl⟩)
  -- Enumerate `S = {y₁, y₂, y₃, y₄}` with `q` pairing `(y₁, y₂)` and `(y₃, y₄)`.
  have hQ_ex : ∃ y₁ y₂ y₃ y₄ : {x : α // x ∈ S},
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₁ ≠ y₄ ∧ y₂ ≠ y₃ ∧ y₂ ≠ y₄ ∧ y₃ ≠ y₄ ∧
      q.mate y₁ = y₂ ∧ q.mate y₂ = y₁ ∧ q.mate y₃ = y₄ ∧ q.mate y₄ = y₃ ∧
      ∀ y : {x : α // x ∈ S}, y = y₁ ∨ y = y₂ ∨ y = y₃ ∨ y = y₄ := by
    obtain ⟨y₁, _⟩ := Finset.card_pos.mp (by rw [Finset.card_univ, hS_tcard]; omega : 0 < (Finset.univ : Finset {x : α // x ∈ S}).card)
    let y₂ := q.mate y₁
    have h12 : y₁ ≠ y₂ := (q.ne_self y₁).symm
    have hrem_card : ((Finset.univ.erase y₁).erase y₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hS_tcard]
    obtain ⟨y₃, y₄, h34, hrem⟩ := Finset.card_eq_two.mp hrem_card
    have h3m : y₃ ∈ (Finset.univ.erase y₁).erase y₂ := hrem ▸ by simp
    have h4m : y₄ ∈ (Finset.univ.erase y₁).erase y₂ := hrem ▸ by simp
    have h13 : y₁ ≠ y₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h3m)).1.symm
    have h23 : y₂ ≠ y₃ := (Finset.mem_erase.mp h3m).1.symm
    have h14 : y₁ ≠ y₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h4m)).1.symm
    have h24 : y₂ ≠ y₄ := (Finset.mem_erase.mp h4m).1.symm
    have hcv : ∀ y : {x : α // x ∈ S}, y = y₁ ∨ y = y₂ ∨ y = y₃ ∨ y = y₄ := fun y => by
      by_cases hy1 : y = y₁; exact Or.inl hy1
      by_cases hy2 : y = y₂; exact Or.inr (Or.inl hy2)
      have : y ∈ (Finset.univ.erase y₁).erase y₂ := Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩
      rw [hrem, Finset.mem_insert, Finset.mem_singleton] at this; tauto
    have h34m : q.mate y₃ = y₄ := by
      rcases hcv (q.mate y₃) with h | h | h | h
      · exact absurd (by simpa [q.invol] using congrArg q.mate h) h23.symm
      · exact absurd (by simpa [y₂, q.invol] using congrArg q.mate h) h13.symm
      · exact absurd h (q.ne_self y₃)
      · exact h
    exact ⟨y₁, y₂, y₃, y₄, h12, h13, h14, h23, h24, h34, rfl, q.invol y₁, h34m, h34m ▸ q.invol y₃, hcv⟩
  obtain ⟨y₁, y₂, y₃, y₄, h12, h13, h14, h23, h24, h34, hq12, hq21, hq34, hq43, hcov⟩ := hQ_ex
  refine ⟨hcard_tot, fun P => ?_⟩
  let cross : Finset {x : α // x ∈ S} := Finset.univ.filter fun y => P.mate y.1 ∉ S
  -- Case split on `cross.card ∈ {0, 2, 4}`!
  have hcross_even : cross.card = 0 ∨ cross.card = 2 ∨ cross.card = 4 := by
    have htot_even : ∀ n : ℕ, ∀ U : Finset {x : α // x ∈ S}, U.card = n →
        (∀ y ∈ U, P.mate y.1 ∈ S) →
        (∀ y ∈ U, ∀ h : P.mate y.1 ∈ S, (⟨P.mate y.1, h⟩ : {x : α // x ∈ S}) ∈ U) →
        U.card % 2 = 0 := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro U hUn hUin hUcl
        by_cases h0 : U = ∅
        · simp [h0]
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          have hm := hUin a ha
          let b : {x : α // x ∈ S} := ⟨P.mate a.1, hm⟩
          have hb := hUcl a ha hm
          have hab : a ≠ b := fun h => P.ne_self a.1 (congrArg Subtype.val h).symm
          have hge2 : 2 ≤ n := by
            have := Finset.card_le_card (show ({a, b} : Finset _) ⊆ U by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h; exact ha; rwa [Finset.mem_singleton.mp h])
            rw [Finset.card_pair hab] at this; omega
          let U' := (U.erase a).erase b
          have hU'c : U'.card = n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
                Finset.card_erase_of_mem ha, hUn]; omega
          have hrec := ihn (n - 2) (by omega) U' hU'c
            (fun y hy => hUin y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
            (fun y hy hmy => Finset.mem_erase.mpr ⟨fun heq => by
              have hval : P.mate y.1 = b.1 := congrArg Subtype.val heq
              have : y.1 = a.1 := by rw [← P.invol y.1, hval]; exact P.invol a.1
              exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1 (Subtype.ext this),
              Finset.mem_erase.mpr ⟨fun heq => by
              have hval : P.mate y.1 = a.1 := congrArg Subtype.val heq
              have : y.1 = b.1 := by rw [← P.invol y.1, hval]
              exact (Finset.mem_erase.mp hy).1 (Subtype.ext this),
              hUcl y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hmy⟩⟩)
          omega
    have hrem_ev := htot_even (Finset.univ \ cross).card (Finset.univ \ cross) rfl
      (fun y hy => not_not.mp fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (fun y hy hmy => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [cross, P.invol, y.2]⟩)
    have hsplit : (Finset.univ \ cross).card + cross.card = 4 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, hS_tcard]
    omega
  rcases hcross_even with hc0 | hc2 | hc4
  · -- **Case `c = 0`:** `P` splits into independent pairings on `S` and `Sᶜ`!
    have hall_in : ∀ y : {x : α // x ∈ S}, P.mate y.1 ∈ S := fun y => by
      by_contra h; exact Finset.notMem_empty y (Finset.card_eq_zero.mp hc0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hall_out : ∀ z : {x : α // x ∉ S}, P.mate z.1 ∉ S := fun z hz =>
      z.2 (by simpa [P.invol] using hall_in ⟨P.mate z.1, hz⟩)
    let PR : PerfectPairing {x : α // x ∉ S} :=
      { mate := fun z => ⟨P.mate z.1, hall_out z⟩
        invol := fun z => Subtype.ext (P.invol z.1)
        ne_self := fun z h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep⟩ := hM₂_good.2 PR
    -- Pick a common transversal `(F₀, F₁)` of `q` and `P|_S` directly!
    have hF_ex : ∃ F₀ F₁ : Finset {x : α // x ∈ S},
        F₀.card = 2 ∧ F₁.card = 2 ∧ Disjoint F₀ F₁ ∧ F₀ ∪ F₁ = Finset.univ ∧
        (∀ y, y ∈ F₀ ↔ q.mate y ∉ F₀) ∧ (∀ y, y ∈ F₁ ↔ q.mate y ∉ F₁) ∧
        (∀ y, y ∈ F₀ ↔ P.mate y.1 ∈ F₁.image Subtype.val) := by
      have hm1 : (⟨P.mate y₁.1, hall_in y₁⟩ : {x : α // x ∈ S}) = y₂ ∨
          (⟨P.mate y₁.1, hall_in y₁⟩ : {x : α // x ∈ S}) = y₃ ∨
          (⟨P.mate y₁.1, hall_in y₁⟩ : {x : α // x ∈ S}) = y₄ := by
        rcases hcov ⟨P.mate y₁.1, hall_in y₁⟩ with h | h | h | h
        · exact absurd (congrArg Subtype.val h) (P.ne_self y₁.1)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hdisj2 : ∀ (u₁ u₂ v₁ v₂ : {x : α // x ∈ S}),
          u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ → Disjoint ({u₁, u₂} : Finset _) {v₁, v₂} :=
        fun u₁ u₂ v₁ v₂ a1 a2 a3 a4 => Finset.disjoint_left.mpr fun y hy1 hy2 => by
          rcases Finset.mem_insert.mp hy1 with rfl | h1
          · rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a1 h2
            · exact a2 (Finset.mem_singleton.mp h2)
          · have h1' := Finset.mem_singleton.mp h1; subst h1'
            rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a3 h2
            · exact a4 (Finset.mem_singleton.mp h2)
      rcases hm1 with hP12 | hP13 | hP14
      · have hP12' : P.mate y₁.1 = y₂.1 := congrArg Subtype.val hP12
        have hP21 : P.mate y₂.1 = y₁.1 := by rw [← hP12', P.invol]
        have hP34 : P.mate y₃.1 = y₄.1 := by
          rcases hcov ⟨P.mate y₃.1, hall_in y₃⟩ with h | h | h | h
          · have h1 : P.mate y₃.1 = y₁.1 := congrArg Subtype.val h
            have he : y₃.1 = y₂.1 := by rw [← P.invol y₃.1, h1, hP12']
            exact absurd (Subtype.ext he) h23.symm
          · have h1 : P.mate y₃.1 = y₂.1 := congrArg Subtype.val h
            have he : y₃.1 = y₁.1 := by rw [← P.invol y₃.1, h1, hP21]
            exact absurd (Subtype.ext he) h13.symm
          · exact absurd (congrArg Subtype.val h) (P.ne_self y₃.1)
          · exact congrArg Subtype.val h
        have hP43 : P.mate y₄.1 = y₃.1 := by rw [← hP34, P.invol]
        refine ⟨{y₁, y₃}, {y₂, y₄}, Finset.card_pair h13, Finset.card_pair h24,
          hdisj2 y₁ y₃ y₂ y₄ h12 h14 h23.symm h34,
          by ext y; rcases hcov y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12.symm, h13, h13.symm, h14.symm, h23, h34.symm],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12, h14, h23.symm, h24, h24.symm, h34],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;>
            simp [hP12', hP21, hP34, hP43, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm, Subtype.val_injective.eq_iff]⟩
      · have hP13' : P.mate y₁.1 = y₃.1 := congrArg Subtype.val hP13
        have hP31 : P.mate y₃.1 = y₁.1 := by rw [← hP13', P.invol]
        have hP24 : P.mate y₂.1 = y₄.1 := by
          rcases hcov ⟨P.mate y₂.1, hall_in y₂⟩ with h | h | h | h
          · have h1 : P.mate y₂.1 = y₁.1 := congrArg Subtype.val h
            have he : y₂.1 = y₃.1 := by rw [← P.invol y₂.1, h1, hP13']
            exact absurd (Subtype.ext he) h23
          · exact absurd (congrArg Subtype.val h) (P.ne_self y₂.1)
          · have h1 : P.mate y₂.1 = y₃.1 := congrArg Subtype.val h
            have he : y₂.1 = y₁.1 := by rw [← P.invol y₂.1, h1, hP31]
            exact absurd (Subtype.ext he) h12.symm
          · exact congrArg Subtype.val h
        have hP42 : P.mate y₄.1 = y₂.1 := by rw [← hP24, P.invol]
        refine ⟨{y₁, y₄}, {y₂, y₃}, Finset.card_pair h14, Finset.card_pair h23,
          hdisj2 y₁ y₄ y₂ y₃ h12 h13 h24.symm h34.symm,
          by ext y; rcases hcov y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12.symm, h13.symm, h14, h14.symm, h24, h34],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12, h13, h23, h23.symm, h24.symm, h34.symm],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;>
            simp [hP13', hP31, hP24, hP42, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm, Subtype.val_injective.eq_iff]⟩
      · have hP14' : P.mate y₁.1 = y₄.1 := congrArg Subtype.val hP14
        have hP41 : P.mate y₄.1 = y₁.1 := by rw [← hP14', P.invol]
        have hP23 : P.mate y₂.1 = y₃.1 := by
          rcases hcov ⟨P.mate y₂.1, hall_in y₂⟩ with h | h | h | h
          · have h1 : P.mate y₂.1 = y₁.1 := congrArg Subtype.val h
            have he : y₂.1 = y₄.1 := by rw [← P.invol y₂.1, h1, hP14']
            exact absurd (Subtype.ext he) h24
          · exact absurd (congrArg Subtype.val h) (P.ne_self y₂.1)
          · exact congrArg Subtype.val h
          · have h1 : P.mate y₂.1 = y₄.1 := congrArg Subtype.val h
            have he : y₂.1 = y₁.1 := by rw [← P.invol y₂.1, h1, hP41]
            exact absurd (Subtype.ext he) h12.symm
        have hP32 : P.mate y₃.1 = y₂.1 := by rw [← hP23, P.invol]
        refine ⟨{y₁, y₃}, {y₂, y₄}, Finset.card_pair h13, Finset.card_pair h24,
          hdisj2 y₁ y₃ y₂ y₄ h12 h14 h23.symm h34,
          by ext y; rcases hcov y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12.symm, h13, h13.symm, h14.symm, h23, h34.symm],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12, h14, h23.symm, h24, h24.symm, h34],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;>
            simp [hP14', hP41, hP23, hP32, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm, Subtype.val_injective.eq_iff]⟩
    obtain ⟨F₀, F₁, hF0c, hF1c, hFd, hFu, hFq0, hFq1, hFsep⟩ := hF_ex
    refine hglue P F₀ F₁ C₀ C₁ (hq_bas F₀ hF0c hFq0) (hq_bas F₁ hF1c hFq1) hFd hFu hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ S
    · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ F₀ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, ha, he⟩ => by have : a = ⟨x, hx⟩ := Subtype.ext he; rwa [← this]) (fun ⟨b, _, he⟩ => absurd (he ▸ hx) b.2),
               fun h => Or.inl ⟨⟨x, hx⟩, h, rfl⟩⟩
      have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ P.mate x ∈ F₁.image Subtype.val := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim id (fun ⟨b, _, he⟩ => absurd (he ▸ hall_in ⟨x, hx⟩) b.2), Or.inl⟩
      rw [h1, h2]; exact hFsep ⟨x, hx⟩
    · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) hx) (fun ⟨b, hb, he⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext he; rwa [← this]),
               fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
      have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) (hall_out ⟨x, hx⟩))
          (fun ⟨b, hb, he⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext he; rwa [← this]),
               fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, rfl⟩⟩
      rw [h1, h2]; exact hCsep ⟨x, hx⟩
  · -- **Case `c = 2`:** pair the two cross-mates `{x₁, x₂}` in `Sᶜ`, separate in `M₂`, and place the internal pair `{w₃, w₄}` to separate both `q` and `P`!
    obtain ⟨w₁, w₂, hw12, hcross_eq⟩ := Finset.card_eq_two.mp hc2
    have hw1_m : w₁ ∈ cross := by rw [hcross_eq]; exact Finset.mem_insert_self w₁ {w₂}
    have hw2_m : w₂ ∈ cross := by rw [hcross_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
    have hw1_out : P.mate w₁.1 ∉ S := (Finset.mem_filter.mp hw1_m).2
    have hw2_out : P.mate w₂.1 ∉ S := (Finset.mem_filter.mp hw2_m).2
    let x₁ : {x : α // x ∉ S} := ⟨P.mate w₁.1, hw1_out⟩
    let x₂ : {x : α // x ∉ S} := ⟨P.mate w₂.1, hw2_out⟩
    have hx12 : x₁ ≠ x₂ := fun h => hw12 (Subtype.ext (by
      have hm := congrArg (fun z : {x : α // x ∉ S} => P.mate z.1) h
      dsimp only [x₁, x₂] at hm
      rwa [P.invol, P.invol] at hm))
    let PR : PerfectPairing {x : α // x ∉ S} :=
      { mate := fun z =>
          if h1 : z = x₁ then x₂ else if h2 : z = x₂ then x₁
          else ⟨P.mate z.1, fun hm => by
            have hmem : (⟨P.mate z.1, hm⟩ : {x : α // x ∈ S}) ∈ cross :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P.invol] using z.2⟩
            rw [hcross_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact h1 (Subtype.ext (by simpa [x₁, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h2 (Subtype.ext (by simpa [x₂, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))⟩
        invol := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; simp [hx12.symm]
            · rw [dite_eq_right h1, dite_eq_right h2]
              have hn1 : P.mate z.1 ≠ x₁.1 := fun h => z.2 (by
                have hm := congrArg P.mate h; dsimp only [x₁] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ w₁.2)
              have hn2 : P.mate z.1 ≠ x₂.1 := fun h => z.2 (by
                have hm := congrArg P.mate h; dsimp only [x₂] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ w₂.2)
              rw [dite_eq_right (fun h => hn1 (congrArg Subtype.val h)),
                  dite_eq_right (fun h => hn2 (congrArg Subtype.val h))]
              exact Subtype.ext (P.invol z.1)
        ne_self := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; rw [dite_eq_right hx12.symm, dite_eq_left rfl]; exact hx12
            · rw [dite_eq_right h1, dite_eq_right h2]; exact fun h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀', C₁', hC₀', hC₁', hCd', hCu', hCsep'⟩ := hM₂_good.2 PR
    -- WLOG `x₁ ∈ C₀` and `x₂ ∈ C₁` (swap `C₀', C₁'` if needed).
    have hC_ex : ∃ C₀ C₁ : Finset {x : α // x ∉ S},
        M₂.IsBasis C₀ Finset.univ ∧ M₂.IsBasis C₁ Finset.univ ∧
        Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = Finset.univ ∧
        (∀ z, z ∈ C₀ ↔ PR.mate z ∈ C₁) ∧ x₁ ∈ C₀ ∧ x₂ ∈ C₁ := by
      have hPR12 : PR.mate x₁ = x₂ := by simp [PR]
      rcases Finset.mem_union.mp (hCu' ▸ Finset.mem_univ x₁) with hx10 | hx11
      · exact ⟨C₀', C₁', hC₀', hC₁', hCd', hCu', hCsep', hx10, hPR12 ▸ (hCsep' x₁).mp hx10⟩
      · have hx20 : x₂ ∈ C₀' := by
          by_contra hn; exact Finset.disjoint_left.mp hCd' (by
            rcases Finset.mem_union.mp (hCu' ▸ Finset.mem_univ x₂) with h | h; exact absurd h hn
            have : x₁ ∈ C₀' := (hCsep' x₁).mpr (hPR12.symm ▸ h); exact this) hx11
        exact ⟨C₁', C₀', hC₁', hC₀', hCd'.symm, (Finset.union_comm C₁' C₀').trans hCu',
          fun z => by have := hCsep' (PR.mate z); rw [PR.invol] at this; exact this.symm, hx11, hx20⟩
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep, hx1_C0, hx2_C1⟩ := hC_ex
    have hrem2 : (Finset.univ \ cross).card = 2 := by
      have hsp : cross.card + (Finset.univ \ cross).card = 4 := by
        rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, hS_tcard]
      omega
    obtain ⟨w₃, w₄, hw34, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hcov_w : ∀ y : {x : α // x ∈ S}, y = w₁ ∨ y = w₂ ∨ y = w₃ ∨ y = w₄ := fun y => by
      by_cases hc : y ∈ cross
      · rw [hcross_eq, Finset.mem_insert, Finset.mem_singleton] at hc; tauto
      · have : y ∈ Finset.univ \ cross := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hc⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at this; tauto
    have hw3_in : P.mate w₃.1 ∈ S := not_not.mp fun h => by
      have hw3_mem : w₃ ∈ Finset.univ \ cross := by rw [hrem_eq]; exact Finset.mem_insert_self w₃ {w₄}
      exact (Finset.mem_sdiff.mp hw3_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hw13 : w₁ ≠ w₃ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self w₃ {w₄})).2 (h ▸ hcross_eq ▸ by simp)
    have hw14 : w₁ ≠ w₄ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₄))).2 (h ▸ hcross_eq ▸ by simp)
    have hw23 : w₂ ≠ w₃ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self w₃ {w₄})).2 (h ▸ hcross_eq ▸ by simp)
    have hw24 : w₂ ≠ w₄ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₄))).2 (h ▸ hcross_eq ▸ by simp)
    have hPw34 : P.mate w₃.1 = w₄.1 := by
      rcases hcov_w ⟨P.mate w₃.1, hw3_in⟩ with h | h | h | h
      · exfalso
        have hm := congrArg (fun z : {x : α // x ∈ S} => P.mate z.1) h
        dsimp only at hm; rw [P.invol] at hm
        exact hw1_out (hm ▸ w₃.2)
      · exfalso
        have hm := congrArg (fun z : {x : α // x ∈ S} => P.mate z.1) h
        dsimp only at hm; rw [P.invol] at hm
        exact hw2_out (hm ▸ w₃.2)
      · exact absurd (congrArg Subtype.val h) (P.ne_self w₃.1)
      · exact congrArg Subtype.val h
    have hPw43 : P.mate w₄.1 = w₃.1 := by
      have hm := congrArg P.mate hPw34; rw [P.invol] at hm; exact hm.symm
    -- Choose `(F₀, F₁) = ({w₂, w₃}, {w₁, w₄})` if `q.mate w₁ ≠ w₄`, else `({w₂, w₄}, {w₁, w₃})`.
    have hF_ex : ∃ F₀ F₁ : Finset {x : α // x ∈ S},
        F₀.card = 2 ∧ F₁.card = 2 ∧ Disjoint F₀ F₁ ∧ F₀ ∪ F₁ = Finset.univ ∧
        (∀ y, y ∈ F₀ ↔ q.mate y ∉ F₀) ∧ (∀ y, y ∈ F₁ ↔ q.mate y ∉ F₁) ∧
        w₁ ∈ F₁ ∧ w₂ ∈ F₀ ∧ (w₃ ∈ F₀ ∧ w₄ ∈ F₁ ∨ w₄ ∈ F₀ ∧ w₃ ∈ F₁) := by
      have hdisj2w : ∀ (u₁ u₂ v₁ v₂ : {x : α // x ∈ S}),
          u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ → Disjoint ({u₁, u₂} : Finset _) {v₁, v₂} :=
        fun u₁ u₂ v₁ v₂ a1 a2 a3 a4 => Finset.disjoint_left.mpr fun y hy1 hy2 => by
          rcases Finset.mem_insert.mp hy1 with rfl | h1
          · rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a1 h2
            · exact a2 (Finset.mem_singleton.mp h2)
          · have h1' := Finset.mem_singleton.mp h1; subst h1'
            rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a3 h2
            · exact a4 (Finset.mem_singleton.mp h2)
      rcases hcov_w (q.mate w₁) with h | h | h | h
      · exact absurd h (q.ne_self w₁)
      · -- `q` pairs `{w₁, w₂}` and `{w₃, w₄}`!
        have hq34' : q.mate w₃ = w₄ := by
          rcases hcov_w (q.mate w₃) with h' | h' | h' | h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [h]; exact hw23.symm)
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [← h, q.invol]; exact hw13.symm)
          · exact absurd h' (q.ne_self w₃)
          · exact h'
        have hq21' : q.mate w₂ = w₁ := by rw [← h, q.invol]
        have hq43' : q.mate w₄ = w₃ := by rw [← hq34', q.invol]
        refine ⟨{w₂, w₃}, {w₁, w₄}, Finset.card_pair hw23, Finset.card_pair hw14,
          hdisj2w w₂ w₃ w₁ w₄ hw12.symm hw24 hw13.symm hw34,
          by ext y; rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq21', hq34', hq43', hw12, hw13, hw23, hw24.symm, hw34.symm],
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq21', hq34', hq43', hw14, hw24, hw34, hw12.symm, hw13.symm, hw14.symm],
          by simp, by simp, Or.inl ⟨by simp, by simp⟩⟩
      · -- `q` pairs `{w₁, w₃}` and `{w₂, w₄}`!
        have hq24' : q.mate w₂ = w₄ := by
          rcases hcov_w (q.mate w₂) with h' | h' | h' | h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [h]; exact hw23)
          · exact absurd h' (q.ne_self w₂)
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [← h, q.invol]; exact hw12.symm)
          · exact h'
        have hq31' : q.mate w₃ = w₁ := by rw [← h, q.invol]
        have hq42' : q.mate w₄ = w₂ := by rw [← hq24', q.invol]
        refine ⟨{w₂, w₃}, {w₁, w₄}, Finset.card_pair hw23, Finset.card_pair hw14,
          hdisj2w w₂ w₃ w₁ w₄ hw12.symm hw24 hw13.symm hw34,
          by ext y; rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq24', hq31', hq42', hw12, hw13, hw23, hw24.symm, hw34.symm],
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq24', hq31', hq42', hw14, hw24, hw34, hw12.symm, hw13.symm, hw14.symm],
          by simp, by simp, Or.inl ⟨by simp, by simp⟩⟩
      · -- `q` pairs `{w₁, w₄}` and `{w₂, w₃}`!
        have hq23' : q.mate w₂ = w₃ := by
          rcases hcov_w (q.mate w₂) with h' | h' | h' | h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [h]; exact hw24)
          · exact absurd h' (q.ne_self w₂)
          · exact h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [← h, q.invol]; exact hw12.symm)
        have hq41' : q.mate w₄ = w₁ := by rw [← h, q.invol]
        have hq32' : q.mate w₃ = w₂ := by rw [← hq23', q.invol]
        refine ⟨{w₂, w₄}, {w₁, w₃}, Finset.card_pair hw24, Finset.card_pair hw13,
          hdisj2w w₂ w₄ w₁ w₃ hw12.symm hw23 hw14.symm hw34.symm,
          by ext y; rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq23', hq41', hq32', hw12, hw14, hw24, hw34, hw23.symm, hw24.symm],
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq23', hq41', hq32', hw13, hw23, hw12.symm, hw13.symm, hw14.symm, hw34.symm],
          by simp, by simp, Or.inr ⟨by simp, by simp⟩⟩
    obtain ⟨F₀, F₁, hF0c, hF1c, hFd, hFu, hFq0, hFq1, hw1_F1, hw2_F0, hw34_opp⟩ := hF_ex
    refine hglue P F₀ F₁ C₀ C₁ (hq_bas F₀ hF0c hFq0) (hq_bas F₁ hF1c hFq1) hFd hFu hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ S
    · rcases hcov_w ⟨x, hx⟩ with heq | heq | heq | heq
      · have hx1 : x = w₁.1 := congrArg Subtype.val heq; subst hx1
        have hn0 : w₁.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
          simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd ha (Subtype.ext e ▸ hw1_F1), fun ⟨b, _, e⟩ => b.2 (e ▸ w₁.2)⟩
        have hn1 : P.mate w₁.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
          simp only [Finset.mem_union, Finset.mem_image, not_or]
          exact ⟨fun ⟨a, _, e⟩ => hw1_out (e ▸ a.2),
                 fun ⟨b, hb, e⟩ => Finset.disjoint_left.mp hCd hx1_C0 (by have : b = x₁ := Subtype.ext e; rwa [← this])⟩
        simp [hn0, hn1]
      · have hx2 : x = w₂.1 := congrArg Subtype.val heq; subst hx2
        exact iff_of_true
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₂, hw2_F0, rfl⟩))
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₂, hx2_C1, rfl⟩))
      · have hx3 : x = w₃.1 := congrArg Subtype.val heq; subst hx3
        rcases hw34_opp with ⟨h3, h4⟩ | ⟨h4, h3⟩
        · simp [Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₃, h3, rfl⟩), hPw34,
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₄, h4, rfl⟩)]
        · have hn3 : w₃.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd ha (Subtype.ext e ▸ h3), fun ⟨b, _, e⟩ => b.2 (e ▸ w₃.2)⟩
          have hn4 : w₄.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd h4 (Subtype.ext e.symm ▸ ha), fun ⟨b, _, e⟩ => b.2 (e ▸ w₄.2)⟩
          simp [hn3, hPw34, hn4]
      · have hx4 : x = w₄.1 := congrArg Subtype.val heq; subst hx4
        rcases hw34_opp with ⟨h3, h4⟩ | ⟨h4, h3⟩
        · have hn4 : w₄.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd ha (Subtype.ext e ▸ h4), fun ⟨b, _, e⟩ => b.2 (e ▸ w₄.2)⟩
          have hn3 : w₃.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd h3 (Subtype.ext e.symm ▸ ha), fun ⟨b, _, e⟩ => b.2 (e ▸ w₃.2)⟩
          simp [hn4, hPw43, hn3]
        · simp [Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₄, h4, rfl⟩), hPw43,
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₃, h3, rfl⟩)]
    · by_cases hx1 : (⟨x, hx⟩ : {y : α // y ∉ S}) = x₁
      · have hx_eq : x = P.mate w₁.1 := congrArg Subtype.val hx1; subst hx_eq
        exact iff_of_true
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₁, hx1_C0, rfl⟩))
          (by rw [P.invol]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₁, hw1_F1, rfl⟩))
      · by_cases hx2 : (⟨x, hx⟩ : {y : α // y ∉ S}) = x₂
        · have hx_eq : x = P.mate w₂.1 := congrArg Subtype.val hx2; subst hx_eq
          have hn0 : x₂.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, _, e⟩ => x₂.2 (e ▸ a.2), fun ⟨b, hb, e⟩ => Finset.disjoint_left.mp hCd hb (by have : b = x₂ := Subtype.ext e; rwa [this])⟩
          have hn1 : w₂.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd hw2_F0 (by have : a = w₂ := Subtype.ext e; rwa [← this]), fun ⟨b, _, e⟩ => b.2 (e ▸ w₂.2)⟩
          exact iff_of_false hn0 (by rw [P.invol]; exact hn1)
        · have hPR_eq : (PR.mate ⟨x, hx⟩).1 = P.mate x := by simp [PR, hx1, hx2]
          have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
            simp only [Finset.mem_union, Finset.mem_image]
            exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hx) (fun ⟨b, hb, e⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext e; rwa [← this]),
                   fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
          have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
            simp only [Finset.mem_union, Finset.mem_image]
            exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) (hPR_eq ▸ (PR.mate ⟨x, hx⟩).2))
              (fun ⟨b, hb, e⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext (e.trans hPR_eq.symm); rwa [← this]),
                   fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, hPR_eq⟩⟩
          rw [h1, h2]; exact hCsep ⟨x, hx⟩
  · -- **Case `c = 4`:** pair `{x₁, x₂}` and `{x₃, x₄}` in `Sᶜ`, separate in `M₂`, put each `yᵢ` opposite `xᵢ`!
    have hall_out : ∀ y : {x : α // x ∈ S}, P.mate y.1 ∉ S := fun y => by
      have hmem : y ∈ cross := by
        rw [Finset.eq_univ_of_card cross (by rw [hc4, hS_tcard])]
        exact Finset.mem_univ y
      exact (Finset.mem_filter.mp hmem).2
    let x₁ : {x : α // x ∉ S} := ⟨P.mate y₁.1, hall_out y₁⟩
    let x₂ : {x : α // x ∉ S} := ⟨P.mate y₂.1, hall_out y₂⟩
    let x₃ : {x : α // x ∉ S} := ⟨P.mate y₃.1, hall_out y₃⟩
    let x₄ : {x : α // x ∉ S} := ⟨P.mate y₄.1, hall_out y₄⟩
    have hxinj : ∀ a b : {x : α // x ∈ S}, P.mate a.1 = P.mate b.1 → a = b := fun a b h =>
      Subtype.ext (by simpa [P.invol] using congrArg P.mate h)
    have hx12 : x₁ ≠ x₂ := fun h => h12 (hxinj _ _ (congrArg Subtype.val h))
    have hx13 : x₁ ≠ x₃ := fun h => h13 (hxinj _ _ (congrArg Subtype.val h))
    have hx14 : x₁ ≠ x₄ := fun h => h14 (hxinj _ _ (congrArg Subtype.val h))
    have hx23 : x₂ ≠ x₃ := fun h => h23 (hxinj _ _ (congrArg Subtype.val h))
    have hx24 : x₂ ≠ x₄ := fun h => h24 (hxinj _ _ (congrArg Subtype.val h))
    have hx34 : x₃ ≠ x₄ := fun h => h34 (hxinj _ _ (congrArg Subtype.val h))
    let PR : PerfectPairing {x : α // x ∉ S} :=
      { mate := fun z =>
          if h1 : z = x₁ then x₂ else if h2 : z = x₂ then x₁
          else if h3 : z = x₃ then x₄ else if h4 : z = x₄ then x₃
          else ⟨P.mate z.1, fun hm => by
            rcases hcov ⟨P.mate z.1, hm⟩ with h | h | h | h
            · exact h1 (Subtype.ext (by simpa [x₁, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h2 (Subtype.ext (by simpa [x₂, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h3 (Subtype.ext (by simpa [x₃, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h4 (Subtype.ext (by simpa [x₄, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))⟩
        invol := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; simp [hx12.symm]
            · by_cases h3 : z = x₃
              · subst h3; simp [hx13.symm, hx23.symm, hx14.symm, hx24.symm, hx34.symm]
              · by_cases h4 : z = x₄
                · subst h4; simp [hx14.symm, hx24.symm, hx13.symm, hx23.symm, hx34.symm]
                · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
                  have hn1 : P.mate z.1 ≠ x₁.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₁] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₁.2)
                  have hn2 : P.mate z.1 ≠ x₂.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₂] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₂.2)
                  have hn3 : P.mate z.1 ≠ x₃.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₃] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₃.2)
                  have hn4 : P.mate z.1 ≠ x₄.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₄] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₄.2)
                  rw [dite_eq_right (fun h => hn1 (congrArg Subtype.val h)),
                      dite_eq_right (fun h => hn2 (congrArg Subtype.val h)),
                      dite_eq_right (fun h => hn3 (congrArg Subtype.val h)),
                      dite_eq_right (fun h => hn4 (congrArg Subtype.val h))]
                  exact Subtype.ext (P.invol z.1)
        ne_self := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; rw [dite_eq_right hx12.symm, dite_eq_left rfl]; exact hx12
            · by_cases h3 : z = x₃
              · subst h3; simp [hx13.symm, hx23.symm, hx34.symm]
              · by_cases h4 : z = x₄
                · subst h4; rw [dite_eq_right hx14.symm, dite_eq_right hx24.symm, dite_eq_right hx34.symm, dite_eq_left rfl]; exact hx34
                · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
                  exact fun h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep⟩ := hM₂_good.2 PR
    let F₀ : Finset {x : α // x ∈ S} := Finset.univ.filter fun y => (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S}) ∈ C₁
    let F₁ : Finset {x : α // x ∈ S} := Finset.univ.filter fun y => (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S}) ∈ C₀
    have hPR12 : PR.mate x₁ = x₂ := by simp [PR]
    have hPR34 : PR.mate x₃ = x₄ := by simp [PR, hx13.symm, hx23.symm]
    have hqm : ∀ y : {x : α // x ∈ S},
        (⟨P.mate (q.mate (q.mate y)).1, hall_out (q.mate (q.mate y))⟩ : {x : α // x ∉ S}) =
          ⟨P.mate y.1, hall_out y⟩ := fun y =>
      Subtype.ext (congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) (q.invol y))
    have hq_opp : ∀ y : {x : α // x ∈ S}, (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S}) ∈ C₀ ↔
        (⟨P.mate (q.mate y).1, hall_out (q.mate y)⟩ : {x : α // x ∉ S}) ∈ C₁ := fun y => by
      rcases hcov y with rfl | rfl | rfl | rfl
      · simp only [hq12]; have h1 := hCsep x₁; rwa [hPR12] at h1
      · simp only [hq21]
        have h2 := hCsep x₂; simp only [show PR.mate x₂ = x₁ by simp [PR, hx12.symm]] at h2; exact h2
      · simp only [hq34]; have h3 := hCsep x₃; rwa [hPR34] at h3
      · simp only [hq43]
        have h4 := hCsep x₄; simp only [show PR.mate x₄ = x₃ by simp [PR, hx14.symm, hx24.symm, hx34.symm]] at h4; exact h4
    have hFq0 : ∀ y, y ∈ F₀ ↔ q.mate y ∉ F₀ := fun y => by
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1 h2; exact Finset.disjoint_left.mp hCd ((hq_opp (q.mate y)).mpr ((hqm y).symm ▸ h1)) h2
      · intro hn
        rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (⟨P.mate (q.mate y).1, hall_out (q.mate y)⟩ : {x : α // x ∉ S})) with hc | hc
        · exact hqm y ▸ (hq_opp (q.mate y)).mp hc
        · exact absurd hc hn
    have hFq1 : ∀ y, y ∈ F₁ ↔ q.mate y ∉ F₁ := fun y => by
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1 h2; exact Finset.disjoint_left.mp hCd h2 ((hq_opp y).mp h1)
      · intro hn
        rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S})) with hc | hc
        · exact hc
        · exact absurd ((hq_opp (q.mate y)).mpr ((hqm y).symm ▸ hc)) hn
    have hF0c : F₀.card = 2 := by
      have hpart : F₀.card + F₁.card = 4 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun y _ h1 h2 => Finset.disjoint_left.mp hCd h2 h1),
            show F₀ ∪ F₁ = Finset.univ by ext y; simp only [Finset.mem_union, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (Finset.mem_union.mp (hCu ▸ Finset.mem_univ _)).symm,
            Finset.card_univ, hS_tcard]
      have heq : F₀.card = F₁.card := Finset.card_bij (fun y _ => q.mate y)
        (fun y hy => by simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact (hq_opp (q.mate y)).mpr ((hqm y).symm ▸ hy))
        (fun a _ b _ h => by simpa [q.invol] using congrArg q.mate h)
        (fun y hy => ⟨q.mate y, by simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact (hq_opp y).mp hy, q.invol y⟩)
      omega
    have hF1c : F₁.card = 2 := by
      have hpart : F₀.card + F₁.card = 4 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun y _ h1 h2 => Finset.disjoint_left.mp hCd h2 h1),
            show F₀ ∪ F₁ = Finset.univ by ext y; simp only [Finset.mem_union, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (Finset.mem_union.mp (hCu ▸ Finset.mem_univ _)).symm,
            Finset.card_univ, hS_tcard]
      omega
    have hFd : Disjoint F₀ F₁ := Finset.disjoint_filter.mpr fun y _ h1 h2 => Finset.disjoint_left.mp hCd h2 h1
    have hFu : F₀ ∪ F₁ = Finset.univ := by
      ext y; simp only [Finset.mem_union, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Finset.mem_union.mp (hCu ▸ Finset.mem_univ _)).symm
    refine hglue P F₀ F₁ C₀ C₁ (hq_bas F₀ hF0c hFq0) (hq_bas F₁ hF1c hFq1) hFd hFu hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ S
    · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ (⟨P.mate x, hall_out ⟨x, hx⟩⟩ : {y : α // y ∉ S}) ∈ C₁ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, ha, e⟩ => by have : a = ⟨x, hx⟩ := Subtype.ext e; subst this; exact (Finset.mem_filter.mp ha).2)
                              (fun ⟨b, _, e⟩ => absurd (e ▸ hx) b.2),
               fun h => Or.inl ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
      have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ (⟨P.mate x, hall_out ⟨x, hx⟩⟩ : {y : α // y ∉ S}) ∈ C₁ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) (hall_out ⟨x, hx⟩))
                              (fun ⟨b, hb, e⟩ => by have : b = ⟨P.mate x, hall_out ⟨x, hx⟩⟩ := Subtype.ext e; rwa [← this]),
               fun h => Or.inr ⟨⟨P.mate x, hall_out ⟨x, hx⟩⟩, h, rfl⟩⟩
      rw [h1, h2]
    · by_cases hxm : P.mate x ∈ S
      · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hx)
                                (fun ⟨b, hb, e⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext e; rwa [← this]),
                 fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
        have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, ha, e⟩ => by
              have : (⟨P.mate a.1, hall_out a⟩ : {y : α // y ∉ S}) = ⟨x, hx⟩ :=
                Subtype.ext (by dsimp only; rw [e, P.invol])
              exact this ▸ (Finset.mem_filter.mp ha).2)
            (fun ⟨b, _, e⟩ => absurd (e ▸ hxm) b.2),
            fun h => Or.inl ⟨⟨P.mate x, hxm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P.invol] using h⟩, rfl⟩⟩
        rw [h1, h2]
      · have hn1 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₁ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₁] at hm; rw [P.invol] at hm; exact hm ▸ y₁.2)
        have hn2 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₂ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₂] at hm; rw [P.invol] at hm; exact hm ▸ y₂.2)
        have hn3 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₃ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₃] at hm; rw [P.invol] at hm; exact hm ▸ y₃.2)
        have hn4 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₄ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₄] at hm; rw [P.invol] at hm; exact hm ▸ y₄.2)
        have hPR_eq : (PR.mate ⟨x, hx⟩).1 = P.mate x := by simp [PR, hn1, hn2, hn3, hn4]
        have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hx)
                                (fun ⟨b, hb, e⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext e; rwa [← this]),
                 fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
        have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hxm)
            (fun ⟨b, hb, e⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext (e.trans hPR_eq.symm); rwa [← this]),
                 fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, hPR_eq⟩⟩
        rw [h1, h2]; exact hCsep ⟨x, hx⟩

/-- Helper: if `M` splits into two disjoint bases and `F` is tight (`F.card = 2 * M.rank F`),
then `F` splits into two disjoint bases of `matroidRestrict M F`. -/
theorem exists_two_bases_of_tight {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (F : Finset α)
    (hsplit : ∃ B₀ B₁ : Finset α, M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ)
    (htight : F.card = 2 * M.rank F) :
    ∃ A₀ A₁ : Finset {x : α // x ∈ F},
      (matroidRestrict M F).IsBasis A₀ Finset.univ ∧
      (matroidRestrict M F).IsBasis A₁ Finset.univ ∧
      Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = Finset.univ := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu⟩ := hsplit
  let A₀ : Finset {x : α // x ∈ F} := Finset.univ.filter fun e => e.1 ∈ B₀
  let A₁ : Finset {x : α // x ∈ F} := Finset.univ.filter fun e => e.1 ∈ B₁
  have hle0 : A₀.card ≤ M.rank F := by
    have hi : M.Indep (A₀.image Subtype.val) := M.indep_subset (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₀.2.1
    calc A₀.card = (A₀.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ M.rank F := M.card_le_rank (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2) hi
  have hle1 : A₁.card ≤ M.rank F := by
    have hi : M.Indep (A₁.image Subtype.val) := M.indep_subset (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₁.2.1
    calc A₁.card = (A₁.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ M.rank F := M.card_le_rank (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2) hi
  have hAd : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun e _ h0 h1 => Finset.disjoint_left.mp hd h0 h1
  have hAu : A₀ ∪ A₁ = Finset.univ := by
    ext e; simp only [Finset.mem_union, A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp (hu ▸ Finset.mem_univ e.1)
  have hsum : A₀.card + A₁.card = F.card := by
    rw [← Finset.card_union_of_disjoint hAd, hAu, Finset.card_univ, Fintype.card_coe]
  have hr : (matroidRestrict M F).rank Finset.univ = M.rank F := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ F}).image Subtype.val = F by ext x; simp]
  refine ⟨A₀, A₁,
    ((matroidRestrict M F).isBasis_iff_card_eq_rank (Finset.subset_univ _)
      (M.indep_subset (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₀.2.1)).mpr (by rw [hr]; omega),
    ((matroidRestrict M F).isBasis_iff_card_eq_rank (Finset.subset_univ _)
      (M.indep_subset (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₁.2.1)).mpr (by rw [hr]; omega),
    hAd, hAu⟩

/-- **Universal Rank-2 Matroid Gluing (`rank2_universal_gluing`):**
If a finite matroid `M` on `2r` elements partitions into two bases, has a tight rank-2 flat `F`
(`|F| = 4`, `r(F) = 2`), and the contraction `M / F` is good, then `M` is good. -/
theorem rank2_universal_gluing {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (F : Finset α)
    (hcard_tot : Fintype.card α = 2 * M.rank Finset.univ)
    (hsplit : ∃ B₀ B₁ : Finset α, M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ)
    (hF_card : F.card = 4) (hF_rank : M.rank F = 2)
    (hcontract_good : IsGoodMatroid (matroidContract M F)) :
    IsGoodMatroid M :=
  rank2_universal_gluing_clean M F hcard_tot hF_card hF_rank
    (exists_two_bases_of_tight M F hsplit (by omega)) hcontract_good

end Rank2Gluing

/-! ## Section 6: Frank's Crossing-Supermodular Base Polyhedron, Two-Base Rebalancing, & Forest Flow Routing -/

section CrossingBaseAndRebalancing

open scoped BigOperators Classical Matrix
open DATG.Core.CutFlow
open DATG.Core.TotalUnimodularity
open DATG.Core.LucchesiYounger

variable {V A : Type*} [Fintype V] [DecidableEq V]

/-- **Frank Crossing-Supermodular Base Matroid:**
Given a crossing family `𝒞` on `V`, ground set `E : Finset V`, integer `r : ℕ`, and
crossing-supermodular `p : Finset V → ℤ`, if `{B ⊆ E | |B| = r ∧ ∀ U ∈ 𝒞, p U ≤ |B ∩ U|}` is
nonempty, it forms the basis family of a `FinMatroid {v // v ∈ E}`. -/
def crossingBaseMatroid (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ)
    (hne : ∃ B : Finset {v : V // v ∈ E}, B.card = r ∧
      ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ)) :
    FinMatroid {v : V // v ∈ E} := by
  let IsBase : Finset {v : V // v ∈ E} → Prop := fun B =>
    B.card = r ∧ ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ)
  -- Symmetric basis exchange for crossing-supermodular base polyhedra.
  have hexch : ∀ B C : Finset {v : V // v ∈ E}, IsBase B → IsBase C →
      ∀ e ∈ B \ C, ∃ f ∈ C \ B, IsBase (insert f (B.erase e)) := by
    intro B C hB hC e he
    rcases Finset.mem_sdiff.mp he with ⟨heB, heC⟩
    let 𝒯 : Finset (Finset V) := 𝒞.filter fun U =>
      e.1 ∈ U ∧ ((B.filter fun a => a.1 ∈ U).card : ℤ) = p U
    -- `𝒯` is closed under intersection whenever `U ∪ W ≠ univ`.
    have h𝒯_inter : ∀ U ∈ 𝒯, ∀ W ∈ 𝒯, U ∪ W ≠ Finset.univ → U ∩ W ∈ 𝒯 := by
      intro U hU W hW hne_univ
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, heU, hUtight⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, heW, hWtight⟩
      by_cases hsub1 : U ⊆ W
      · rwa [Finset.inter_eq_left.mpr hsub1]
      · by_cases hsub2 : W ⊆ U
        · rwa [Finset.inter_eq_right.mpr hsub2]
        · have hcross : Crosses U W := ⟨⟨e.1, Finset.mem_inter.mpr ⟨heU, heW⟩⟩, hne_univ, hsub1, hsub2⟩
          obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hcross
          have hmod : (B.filter fun a => a.1 ∈ U ∩ W).card + (B.filter fun a => a.1 ∈ U ∪ W).card =
              (B.filter fun a => a.1 ∈ U).card + (B.filter fun a => a.1 ∈ W).card := by
            have h1 : ∀ X : Finset V, (B.filter fun a => a.1 ∈ X).card =
                ∑ a ∈ B, if a.1 ∈ X then (1 : ℕ) else 0 := fun X => by rw [Finset.card_filter]
            rw [h1, h1, h1, h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by by_cases h1' : a.1 ∈ U <;> by_cases h2' : a.1 ∈ W <;> simp [h1', h2']
          have hI_ge := hB.2 (U ∩ W) hI𝒞
          have hUcup_ge := hB.2 (U ∪ W) hUcup𝒞
          have hps := hp U hU𝒞 W hW𝒞 hcross
          have hmodZ : ((B.filter fun a => a.1 ∈ U ∩ W).card : ℤ) +
              ((B.filter fun a => a.1 ∈ U ∪ W).card : ℤ) =
              ((B.filter fun a => a.1 ∈ U).card : ℤ) + ((B.filter fun a => a.1 ∈ W).card : ℤ) := by
            exact_mod_cast hmod
          exact Finset.mem_filter.mpr ⟨hI𝒞, Finset.mem_inter.mpr ⟨heU, heW⟩, by linarith⟩
    -- Maximal complements `Uᶜ` for `U ∈ 𝒯` are pairwise disjoint!
    let ℳ : Finset (Finset V) := 𝒯.filter fun U => ∀ W ∈ 𝒯, W ⊆ U → W = U
    let comps : Finset (Finset V) := ℳ.image fun U => Uᶜ
    have hdisj_comps : ∀ X ∈ comps, ∀ Y ∈ comps, X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hneXY
      rcases Finset.mem_image.mp hX with ⟨U, hUℳ, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨W, hWℳ, rfl⟩
      have hneUW : U ≠ W := fun h => hneXY (by rw [h])
      rcases Finset.mem_filter.mp hUℳ with ⟨hU𝒯, hUmin⟩
      rcases Finset.mem_filter.mp hWℳ with ⟨hW𝒯, hWmin⟩
      by_contra hnd
      rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      obtain ⟨z, hz⟩ := hnd
      have hne_univ : U ∪ W ≠ Finset.univ := fun hu => by
        have := hu ▸ Finset.mem_univ z
        rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
        exact (Finset.mem_union.mp this).elim (Finset.mem_compl.mp hz1) (Finset.mem_compl.mp hz2)
      have hI𝒯 : U ∩ W ∈ 𝒯 := h𝒯_inter U hU𝒯 W hW𝒯 hne_univ
      have hIU : U ∩ W = U := hUmin (U ∩ W) hI𝒯 Finset.inter_subset_left
      have hIW : U ∩ W = W := hWmin (U ∩ W) hI𝒯 Finset.inter_subset_right
      exact hneUW (hIU.symm.trans hIW)
    let K : Finset V := comps.biUnion id
    -- On every `X ∈ comps`, `|C ∩ X| ≤ |B ∩ X|`, so on `Kᶜ` we have `|B ∩ Kᶜ| ≤ |C ∩ Kᶜ|`.
    have hle_on_comp : ∀ X ∈ comps,
        (C.filter fun a => a.1 ∈ X).card ≤ (B.filter fun a => a.1 ∈ X).card := by
      intro X hX
      rcases Finset.mem_image.mp hX with ⟨U, hUℳ, rfl⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hUℳ).1 with ⟨hU𝒞, _, hUtight⟩
      have hCU : ((C.filter fun a => a.1 ∈ U).card : ℤ) ≥ p U := hC.2 U hU𝒞
      have hBsplit : (B.filter fun a => a.1 ∈ U).card + (B.filter fun a => a.1 ∈ Uᶜ).card = B.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun a _ h1 h2 => (Finset.mem_compl.mp h2) h1)]
        congr 1; ext a; by_cases h : a.1 ∈ U <;> simp [h]
      have hCsplit : (C.filter fun a => a.1 ∈ U).card + (C.filter fun a => a.1 ∈ Uᶜ).card = C.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun a _ h1 h2 => (Finset.mem_compl.mp h2) h1)]
        congr 1; ext a; by_cases h : a.1 ∈ U <;> simp [h]
      have hBC : B.card = C.card := hB.1.trans hC.1.symm
      omega
    have hle_K : (C.filter fun a => a.1 ∈ K).card ≤ (B.filter fun a => a.1 ∈ K).card := by
      have hsum_card : ∀ S : Finset {v : V // v ∈ E},
          (S.filter fun a => a.1 ∈ K).card = ∑ X ∈ comps, (S.filter fun a => a.1 ∈ X).card := by
        intro S
        have hEq : (S.filter fun a => a.1 ∈ K) = comps.biUnion fun X => S.filter fun a => a.1 ∈ X := by
          ext a; simp only [Finset.mem_filter, Finset.mem_biUnion, K, id]
          exact ⟨fun ⟨h1, X, hX, h2⟩ => ⟨X, hX, h1, h2⟩, fun ⟨X, hX, h1, h2⟩ => ⟨h1, X, hX, h2⟩⟩
        rw [hEq, Finset.card_biUnion]
        intro X hX Y hY hne
        exact Finset.disjoint_filter.mpr fun a _ h1 h2 =>
          Finset.disjoint_left.mp (hdisj_comps X hX Y hY hne) h1 h2
      rw [hsum_card C, hsum_card B]
      exact Finset.sum_le_sum hle_on_comp
    -- `e ∈ B \ C` lies in `Kᶜ`, so `(C \ B) ∩ Kᶜ` is nonempty!
    have he_notK : e.1 ∉ K := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨X, hX, heX⟩
      rcases Finset.mem_image.mp hX with ⟨U, hUℳ, rfl⟩
      exact (Finset.mem_compl.mp heX) (Finset.mem_filter.mp (Finset.mem_filter.mp hUℳ).1).2.1
    have hB_K_le_C_K : (B.filter fun a => a.1 ∉ K).card ≤ (C.filter fun a => a.1 ∉ K).card := by
      have hBsplit : (B.filter fun a => a.1 ∈ K).card + (B.filter fun a => a.1 ∉ K).card = B.card :=
        Finset.card_filter_add_card_filter_not _
      have hCsplit : (C.filter fun a => a.1 ∈ K).card + (C.filter fun a => a.1 ∉ K).card = C.card :=
        Finset.card_filter_add_card_filter_not _
      have hBC : B.card = C.card := hB.1.trans hC.1.symm
      omega
    have hex_f : ∃ f ∈ C \ B, f.1 ∉ K := by
      by_contra hall; push Not at hall
      have hsub : (C.filter fun a => a.1 ∉ K) ⊆ (B.filter fun a => a.1 ∉ K).erase e := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haC, haK⟩
        have haB : a ∈ B := by by_contra hna; exact haK (hall a (Finset.mem_sdiff.mpr ⟨haC, hna⟩))
        have hne : a ≠ e := fun h => heC (h ▸ haC)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨haB, haK⟩⟩
      have he_in : e ∈ B.filter fun a => a.1 ∉ K := Finset.mem_filter.mpr ⟨heB, he_notK⟩
      have hlt : ((B.filter fun a => a.1 ∉ K).erase e).card < (B.filter fun a => a.1 ∉ K).card :=
        Finset.card_erase_lt_of_mem he_in
      have := Finset.card_le_card hsub
      omega
    obtain ⟨f, hfCB, hf_notK⟩ := hex_f
    rcases Finset.mem_sdiff.mp hfCB with ⟨hfC, hfB⟩
    refine ⟨f, hfCB, ?_, ?_⟩
    · have hnot : f ∉ B.erase e := fun h => hfB (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one heB, hB.1]
    · intro U hU𝒞
      by_cases heU : e.1 ∈ U
      · by_cases htight : ((B.filter fun a => a.1 ∈ U).card : ℤ) = p U
        · -- `U ∈ 𝒯`, so `U` contains some minimal `W ∈ ℳ`, hence `Uᶜ ⊆ Wᶜ ⊆ K`, so `f.1 ∈ U`!
          have hU𝒯 : U ∈ 𝒯 := Finset.mem_filter.mpr ⟨hU𝒞, heU, htight⟩
          let subs := 𝒯.filter fun W => W ⊆ U
          obtain ⟨W, hWsubs, hWmin⟩ := subs.exists_min_image Finset.card ⟨U, Finset.mem_filter.mpr ⟨hU𝒯, Finset.Subset.refl U⟩⟩
          rcases Finset.mem_filter.mp hWsubs with ⟨hW𝒯, hWU⟩
          have hWℳ : W ∈ ℳ := Finset.mem_filter.mpr ⟨hW𝒯, fun W' hW' hW'W =>
            Finset.eq_of_subset_of_card_le hW'W (hWmin W' (Finset.mem_filter.mpr ⟨hW', hW'W.trans hWU⟩))⟩
          have hfU : f.1 ∈ U := by
            by_contra hnfU
            have hnfW : f.1 ∈ Wᶜ := Finset.mem_compl.mpr fun h => hnfU (hWU h)
            exact hf_notK (Finset.mem_biUnion.mpr ⟨Wᶜ, Finset.mem_image.mpr ⟨W, hWℳ, rfl⟩, hnfW⟩)
          have hfilt : ((insert f (B.erase e)).filter fun a => a.1 ∈ U) =
              insert f ((B.filter fun a => a.1 ∈ U).erase e) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, haB⟩, haU⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, haB, haU⟩
            · rintro (rfl | ⟨hne, haB, haU⟩)
              · exact ⟨Or.inl rfl, hfU⟩
              · exact ⟨Or.inr ⟨hne, haB⟩, haU⟩
          have hfn : f ∉ (B.filter fun a => a.1 ∈ U).erase e :=
            fun h => hfB (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
          have hein : e ∈ B.filter fun a => a.1 ∈ U := Finset.mem_filter.mpr ⟨heB, heU⟩
          rw [hfilt, Finset.card_insert_of_notMem hfn, Finset.card_erase_add_one hein, htight]
        · have hgt : p U + 1 ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ) := by
            have := hB.2 U hU𝒞; omega
          have hsub : ((B.filter fun a => a.1 ∈ U).erase e) ⊆
              ((insert f (B.erase e)).filter fun a => a.1 ∈ U) := by
            intro a ha; rcases Finset.mem_erase.mp ha with ⟨hne, ha'⟩
            rcases Finset.mem_filter.mp ha' with ⟨haB, haU⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, haB⟩), haU⟩
          have hein : e ∈ B.filter fun a => a.1 ∈ U := Finset.mem_filter.mpr ⟨heB, heU⟩
          have hcard_le := Finset.card_le_card hsub
          have hdrop := Finset.card_erase_add_one hein
          omega
      · have hsub : (B.filter fun a => a.1 ∈ U) ⊆
            ((insert f (B.erase e)).filter fun a => a.1 ∈ U) := by
          intro a ha; rcases Finset.mem_filter.mp ha with ⟨haB, haU⟩
          have hne : a ≠ e := fun h => heU (h ▸ haU)
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, haB⟩), haU⟩
        have hle := Finset.card_le_card hsub
        have := hB.2 U hU𝒞
        omega
  exact
    { Indep := fun I => ∃ B : Finset {v : V // v ∈ E}, IsBase B ∧ I ⊆ B
      indep_empty := let ⟨B, hB⟩ := hne; ⟨B, hB, Finset.empty_subset B⟩
      indep_subset := fun hIJ ⟨B, hB, hJB⟩ => ⟨B, hB, hIJ.trans hJB⟩
      indep_aug := by
        -- Standard augmentation from symmetric basis exchange.
        intro I J ⟨B0, hB0, hIB0⟩ ⟨C, hC, hJC⟩ hlt
        let Cands : Finset (Finset {v : V // v ∈ E}) :=
          Finset.univ.filter fun B => IsBase B ∧ I ⊆ B
        obtain ⟨B, hBmem, hBmax⟩ :=
          Cands.exists_max_image (fun B => (B ∩ C).card)
            ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0, hIB0⟩⟩
        rcases Finset.mem_filter.mp hBmem with ⟨_, hB, hIB⟩
        have hsub_BC : B \ C ⊆ I := by
          intro e he
          by_contra heI
          obtain ⟨f, hfCB, hB'⟩ := hexch B C hB hC e he
          have hIB' : I ⊆ insert f (B.erase e) := fun x hx =>
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heI (h ▸ hx), hIB hx⟩)
          have hmem' : insert f (B.erase e) ∈ Cands :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB', hIB'⟩
          rcases Finset.mem_sdiff.mp hfCB with ⟨hfC, hfB⟩
          rcases Finset.mem_sdiff.mp he with ⟨heB, heC⟩
          have hinc : (B ∩ C).card < ((insert f (B.erase e)) ∩ C).card := by
            have hEq : (insert f (B.erase e)) ∩ C = insert f (B ∩ C) := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨_, hxB⟩, hxC⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxB, hxC⟩
              · rintro (rfl | ⟨hxB, hxC⟩)
                · exact ⟨Or.inl rfl, hfC⟩
                · exact ⟨Or.inr ⟨fun h => heC (h ▸ hxC), hxB⟩, hxC⟩
            rw [hEq, Finset.card_insert_of_notMem (fun h => hfB (Finset.mem_inter.mp h).1)]
            exact Nat.lt_succ_self _
          exact not_lt_of_ge (hBmax _ hmem') hinc
        have hex_j : (J \ I).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact not_lt_of_ge (Finset.card_le_card hemp) hlt
        have hex_f : ∃ f ∈ J \ I, f ∈ B := by
          by_contra hall; push Not at hall
          have hJI_sub : J \ I ⊆ C \ B := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hJC (Finset.mem_sdiff.mp hx).1, hall x hx⟩
          have hBC_sub : B \ C ⊆ I \ J := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hsub_BC hx, fun hxJ => (Finset.mem_sdiff.mp hx).2 (hJC hxJ)⟩
          have h1 : (J \ I).card ≤ (C \ B).card := Finset.card_le_card hJI_sub
          have h2 : (B \ C).card ≤ (I \ J).card := Finset.card_le_card hBC_sub
          have h3 : (B \ C).card + (B ∩ C).card = B.card := Finset.card_sdiff_add_card_inter B C
          have h4 : (C \ B).card + (B ∩ C).card = C.card := by
            rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter C B
          have h5 : B.card = C.card := hB.1.trans hC.1.symm
          have h6 : (I \ J).card + (I ∩ J).card = I.card := Finset.card_sdiff_add_card_inter I J
          have h7 : (J \ I).card + (I ∩ J).card = J.card := by
            rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter J I
          omega
        obtain ⟨f, hfJI, hfB⟩ := hex_f
        refine ⟨f, hfJI, B, hB, Finset.insert_subset_iff.mpr ⟨hfB, hIB⟩⟩ }

lemma crossingBaseMatroid_isBasis_iff (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ)
    (hne : ∃ B : Finset {v : V // v ∈ E}, B.card = r ∧
      ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ))
    (B : Finset {v : V // v ∈ E}) :
    (crossingBaseMatroid 𝒞 h𝒞 p hp E r hne).IsBasis B Finset.univ ↔
      B.card = r ∧ ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ) := by
  let M := crossingBaseMatroid 𝒞 h𝒞 p hp E r hne
  have hrank : M.rank Finset.univ = r := by
    apply le_antisymm
    · refine M.rank_le_of_forall fun I _ ⟨B', hB', hIB'⟩ => ?_
      calc I.card ≤ B'.card := Finset.card_le_card hIB'
        _ = r := hB'.1
    · obtain ⟨B₀, hB₀⟩ := hne
      calc r = B₀.card := hB₀.1.symm
        _ ≤ M.rank Finset.univ := M.card_le_rank (Finset.subset_univ B₀) ⟨B₀, hB₀, Finset.Subset.refl B₀⟩
  constructor
  · intro hBas
    have hcard : B.card = r := ((M.isBasis_iff_card_eq_rank hBas.1 hBas.2.1).mp hBas).trans hrank
    obtain ⟨B', hB', hBB'⟩ := hBas.2.1
    have hEq : B = B' := Finset.eq_of_subset_of_card_le hBB' (by rw [hcard, hB'.1])
    exact hEq ▸ hB'
  · intro hB
    exact (M.isBasis_iff_card_eq_rank (Finset.subset_univ B) ⟨B, hB, Finset.Subset.refl B⟩).mpr
      (hB.1.trans hrank.symm)

/-- **Frank Crossing-Supermodular Two-Base Decomposition:**
If `|E| = 2r` and every `U ∈ 𝒞` satisfies `2 * p U ≤ |E ∩ U|`, then `E` partitions into two bases
`Q, Q'` of `{B ⊆ E | |B| = r ∧ ∀ U ∈ 𝒞, p U ≤ |B ∩ U|}`. -/
theorem crossing_supermodular_two_base_decomp (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ) (hcard : E.card = 2 * r)
    (hfeas : ∀ U ∈ 𝒞, 2 * p U ≤ ((E ∩ U).card : ℤ)) :
    ∃ Q Q' : Finset {v : V // v ∈ E},
      Disjoint Q Q' ∧ Q ∪ Q' = Finset.univ ∧
      Q.card = r ∧ Q'.card = r ∧
      (∀ U ∈ 𝒞, p U ≤ ((Q.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((Q'.filter fun a => a.1 ∈ U).card : ℤ)) := by
  -- Handle `E = ∅` (so `r = 0`) cleanly; otherwise pick a root `v₀ ∈ V`.
  by_cases hE0 : E = ∅
  · subst hE0
    have hr0 : r = 0 := by simp at hcard; omega
    subst hr0
    refine ⟨∅, ∅, Finset.disjoint_empty_left _, ?_, rfl, rfl, ?_, ?_⟩
    · ext a; exact (Finset.notMem_empty a.1 a.2).elim
    · intro U hU; have := hfeas U hU; simp at this ⊢; omega
    · intro U hU; have := hfeas U hU; simp at this ⊢; omega
  · obtain ⟨v₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
    let α := {v : V // v ∈ E}
    let row : Finset V → α → ℝ := fun U a => if a.1 ∈ U then 1 else 0
    let loR : Finset V → ℝ := fun U => (p U : ℝ)
    let hiR : Finset V → ℝ := fun U => ((E ∩ U).card : ℝ) - (p U : ℝ)
    have hcard_flt : ∀ U : Finset V, (Finset.univ.filter fun a : α => a.1 ∈ U).card = (E ∩ U).card := by
      intro U
      refine Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_inter.mp hv).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).2⟩, rfl⟩)
    let P : Set (α → ℝ) :=
      {x | (∀ a : α, 0 ≤ x a ∧ x a ≤ 1) ∧
           (∑ a : α, x a = (r : ℝ)) ∧
           (∀ U ∈ 𝒞, loR U ≤ (∑ a : α, row U a * x a) ∧ (∑ a : α, row U a * x a) ≤ hiR U)}
    have hhalf_mem : (fun _ : α => (1 / 2 : ℝ)) ∈ P := by
      refine ⟨fun _ => by norm_num, ?_, fun U hU => ?_⟩
      · have hcardα : Fintype.card α = 2 * r := by simpa [α, Fintype.card_coe] using hcard
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardα]
        push_cast; ring
      · have hsum : ∑ a : α, row U a * (1 / 2 : ℝ) = ((E ∩ U).card : ℝ) / 2 := by
          calc ∑ a : α, row U a * (1 / 2 : ℝ)
              = (∑ a : α, if a.1 ∈ U then (1 : ℝ) else 0) * (1 / 2) := by
                rw [Finset.sum_mul]
            _ = ((Finset.univ.filter fun a : α => a.1 ∈ U).card : ℝ) * (1 / 2) := by simp [Finset.sum_boole]
            _ = ((E ∩ U).card : ℝ) / 2 := by rw [hcard_flt]; ring
        have h2p : 2 * (p U : ℝ) ≤ ((E ∩ U).card : ℝ) := by exact_mod_cast hfeas U hU
        rw [hsum]; dsimp only [loR, hiR]; constructor <;> linarith
    -- Compactness + maximize tight-constraint count to obtain a vertex `xStar` with trivial tight kernel!
    let idxType := (α ⊕ α) ⊕ (𝒞 ⊕ 𝒞)
    let isTight : (α → ℝ) → idxType → Prop
      | x, Sum.inl (Sum.inl a) => x a = 0
      | x, Sum.inl (Sum.inr a) => x a = 1
      | x, Sum.inr (Sum.inl U) => ∑ a : α, row U.1 a * x a = loR U.1
      | x, Sum.inr (Sum.inr U) => ∑ a : α, row U.1 a * x a = hiR U.1
    let tightCard : (α → ℝ) → ℕ := fun x => (Finset.univ.filter fun t : idxType => isTight x t).card
    have hP_bdd : ∀ x ∈ P, ∀ a : α, x a ∈ Set.Icc (0 : ℝ) 1 := fun x hx a => hx.1 a
    have hex_max : ∃ xStar ∈ P, ∀ x ∈ P, tightCard x ≤ tightCard xStar := by
      let vals : Finset ℕ := (Finset.range (Fintype.card idxType + 1)).filter fun k =>
        ∃ x ∈ P, tightCard x = k
      have hne_v : vals.Nonempty := ⟨tightCard (fun _ => 1 / 2), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), _, hhalf_mem, rfl⟩⟩
      let m := vals.max' hne_v
      obtain ⟨xStar, hxStarP, hxStar_m⟩ := (Finset.mem_filter.mp (Finset.max'_mem vals hne_v)).2
      refine ⟨xStar, hxStarP, fun x hx => ?_⟩
      have hmem : tightCard x ∈ vals := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), x, hx, rfl⟩
      rw [hxStar_m]; exact Finset.le_max' vals _ hmem
    obtain ⟨xStar, hxStarP, hxStar_max⟩ := hex_max
    -- Trivial tight kernel at `xStar`!
    have hker : ∀ d : α → ℝ,
        (∀ a : α, (xStar a = 0 ∨ xStar a = 1) → d a = 0) →
        (∑ a : α, d a = 0) →
        (∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = loR U) → ∑ a : α, row U a * d a = 0) →
        (∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = hiR U) → ∑ a : α, row U a * d a = 0) →
        d = 0 := by
      intro d hd_box hd_sum hd_lo hd_hi
      by_contra hd_ne
      have hex_nz : ∃ a₀ : α, d a₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hd_ne (funext hall)
      obtain ⟨a₀, ha₀⟩ := hex_nz
      -- Flip sign so `d₁ a₀ > 0` (thus `xStar a₀ < 1`).
      let sgn : ℝ := if 0 < d a₀ then 1 else -1
      let d₁ : α → ℝ := fun a => sgn * d a
      have hd₁_pos : 0 < d₁ a₀ := by
        dsimp only [d₁, sgn]; split_ifs with h
        · linarith
        · have hlt : d a₀ < 0 := lt_of_le_of_ne (not_lt.mp h) ha₀; linarith
      have hd₁_box : ∀ a : α, (xStar a = 0 ∨ xStar a = 1) → d₁ a = 0 := fun a h => by
        dsimp only [d₁]; rw [hd_box a h, mul_zero]
      have hd₁_sum : ∑ a : α, d₁ a = 0 := by
        dsimp only [d₁]; rw [← Finset.mul_sum, hd_sum, mul_zero]
      have hd₁_lo : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = loR U) → ∑ a : α, row U a * d₁ a = 0 :=
        fun U hU ht => by
          have : ∑ a : α, row U a * d₁ a = sgn * ∑ a : α, row U a * d a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by dsimp only [d₁]; ring
          rw [this, hd_lo U hU ht, mul_zero]
      have hd₁_hi : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = hiR U) → ∑ a : α, row U a * d₁ a = 0 :=
        fun U hU ht => by
          have : ∑ a : α, row U a * d₁ a = sgn * ∑ a : α, row U a * d a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by dsimp only [d₁]; ring
          rw [this, hd_hi U hU ht, mul_zero]
      -- Compute slack/rate for every non-tight constraint pushed positively by `d₁`.
      let ratio : idxType → ℝ
        | Sum.inl (Sum.inl a) => if d₁ a < 0 then xStar a / (-d₁ a) else 0
        | Sum.inl (Sum.inr a) => if 0 < d₁ a then (1 - xStar a) / d₁ a else 0
        | Sum.inr (Sum.inl U) =>
            let v := ∑ a : α, row U.1 a * d₁ a
            if v < 0 then (∑ a : α, row U.1 a * xStar a - loR U.1) / (-v) else 0
        | Sum.inr (Sum.inr U) =>
            let v := ∑ a : α, row U.1 a * d₁ a
            if 0 < v then (hiR U.1 - ∑ a : α, row U.1 a * xStar a) / v else 0
      let isAppr : idxType → Prop
        | Sum.inl (Sum.inl a) => ¬ isTight xStar (Sum.inl (Sum.inl a)) ∧ d₁ a < 0
        | Sum.inl (Sum.inr a) => ¬ isTight xStar (Sum.inl (Sum.inr a)) ∧ 0 < d₁ a
        | Sum.inr (Sum.inl U) => ¬ isTight xStar (Sum.inr (Sum.inl U)) ∧ ∑ a : α, row U.1 a * d₁ a < 0
        | Sum.inr (Sum.inr U) => ¬ isTight xStar (Sum.inr (Sum.inr U)) ∧ 0 < ∑ a : α, row U.1 a * d₁ a
      let appr := Finset.univ.filter isAppr
      have happr_ne : appr.Nonempty := ⟨Sum.inl (Sum.inr a₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun ht => by have := hd₁_box a₀ (Or.inr ht); linarith, hd₁_pos⟩⟩
      obtain ⟨tStar, htStar_mem, htStar_min⟩ := appr.exists_min_image ratio happr_ne
      let ε := ratio tStar
      have hε_pos : 0 < ε := by
        have ha := (Finset.mem_filter.mp htStar_mem).2
        cases tStar with
        | inl s => cases s with
          | inl a =>
            rcases ha with ⟨hnt, hneg⟩
            have hpos : 0 < xStar a := lt_of_le_of_ne (hxStarP.1 a).1 (Ne.symm hnt)
            dsimp only [ε, ratio]; rw [ite_eq_left hneg]; exact div_pos hpos (by linarith)
          | inr a =>
            rcases ha with ⟨hnt, hposd⟩
            have hlt1 : xStar a < 1 := lt_of_le_of_ne (hxStarP.1 a).2 hnt
            dsimp only [ε, ratio]; rw [ite_eq_left hposd]; exact div_pos (by linarith) hposd
        | inr s => cases s with
          | inl U =>
            rcases ha with ⟨hnt, hneg⟩
            have hgt : loR U.1 < ∑ a : α, row U.1 a * xStar a := lt_of_le_of_ne (hxStarP.2.2 U.1 U.2).1 (Ne.symm hnt)
            dsimp only [ε, ratio]; rw [ite_eq_left hneg]; exact div_pos (by linarith) (by linarith)
          | inr U =>
            rcases ha with ⟨hnt, hposd⟩
            have hlt : ∑ a : α, row U.1 a * xStar a < hiR U.1 := lt_of_le_of_ne (hxStarP.2.2 U.1 U.2).2 hnt
            dsimp only [ε, ratio]; rw [ite_eq_left hposd]; exact div_pos (by linarith) hposd
      let x' : α → ℝ := fun a => xStar a + ε * d₁ a
      have hx'_lin : ∀ U : Finset V,
          ∑ a : α, row U a * x' a = (∑ a : α, row U a * xStar a) + ε * ∑ a : α, row U a * d₁ a := fun U => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by dsimp only [x']; ring
      have hx'_P : x' ∈ P := by
        refine ⟨fun a => ⟨?_, ?_⟩, ?_, fun U hU => ⟨?_, ?_⟩⟩
        · by_cases ht : xStar a = 0
          · dsimp only [x']; rw [ht, hd₁_box a (Or.inl ht)]; linarith
          · by_cases hneg : d₁ a < 0
            · have hle : ε ≤ xStar a / (-d₁ a) := by
                have := htStar_min (Sum.inl (Sum.inl a)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hneg⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hneg] at this
              have := (le_div_iff₀ (show 0 < -d₁ a by linarith)).mp hle
              dsimp only [x']; linarith
            · dsimp only [x']; nlinarith [(hxStarP.1 a).1]
        · by_cases ht : xStar a = 1
          · dsimp only [x']; rw [ht, hd₁_box a (Or.inr ht)]; linarith
          · by_cases hpos : 0 < d₁ a
            · have hle : ε ≤ (1 - xStar a) / d₁ a := by
                have := htStar_min (Sum.inl (Sum.inr a)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hpos⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hpos] at this
              have := (le_div_iff₀ hpos).mp hle
              dsimp only [x']; linarith
            · dsimp only [x']; nlinarith [(hxStarP.1 a).2]
        · have : ∑ a : α, x' a = (∑ a : α, xStar a) + ε * ∑ a : α, d₁ a := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [this, hxStarP.2.1, hd₁_sum]; ring
        · rw [hx'_lin]
          by_cases ht : ∑ a : α, row U a * xStar a = loR U
          · rw [ht, hd₁_lo U hU ht]; linarith
          · by_cases hneg : ∑ a : α, row U a * d₁ a < 0
            · have hle : ε ≤ (∑ a : α, row U a * xStar a - loR U) / (-(∑ a : α, row U a * d₁ a)) := by
                have := htStar_min (Sum.inr (Sum.inl ⟨U, hU⟩)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hneg⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hneg] at this
              have := (le_div_iff₀ (show 0 < -(∑ a : α, row U a * d₁ a) by linarith)).mp hle
              linarith
            · nlinarith [(hxStarP.2.2 U hU).1]
        · rw [hx'_lin]
          by_cases ht : ∑ a : α, row U a * xStar a = hiR U
          · rw [ht, hd₁_hi U hU ht]; linarith
          · by_cases hpos : 0 < ∑ a : α, row U a * d₁ a
            · have hle : ε ≤ (hiR U - ∑ a : α, row U a * xStar a) / ∑ a : α, row U a * d₁ a := by
                have := htStar_min (Sum.inr (Sum.inr ⟨U, hU⟩)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hpos⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hpos] at this
              have := (le_div_iff₀ hpos).mp hle
              linarith
            · nlinarith [(hxStarP.2.2 U hU).2]
      have htight_sub : (Finset.univ.filter fun t : idxType => isTight xStar t) ⊆
          Finset.univ.filter fun t : idxType => isTight x' t := by
        intro t ht
        have h := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases t with
        | inl s => cases s with
          | inl a => dsimp only [isTight, x'] at h ⊢; rw [h, hd₁_box a (Or.inl h)]; ring
          | inr a => dsimp only [isTight, x'] at h ⊢; rw [h, hd₁_box a (Or.inr h)]; ring
        | inr s => cases s with
          | inl U => dsimp only [isTight] at h ⊢; rw [hx'_lin, h, hd₁_lo U.1 U.2 h]; ring
          | inr U => dsimp only [isTight] at h ⊢; rw [hx'_lin, h, hd₁_hi U.1 U.2 h]; ring
      have htStar_tight : isTight x' tStar := by
        have ha := (Finset.mem_filter.mp htStar_mem).2
        cases tStar with
        | inl s => cases s with
          | inl a =>
            dsimp only [isTight, x', ε, ratio]; rw [ite_eq_left ha.2]
            have hne : -d₁ a ≠ 0 := by linarith [ha.2]
            have : xStar a / (-d₁ a) * d₁ a = -xStar a := by
              have h := div_mul_cancel₀ (xStar a) hne; linarith
            linarith
          | inr a =>
            dsimp only [isTight, x', ε, ratio]; rw [ite_eq_left ha.2]
            have := div_mul_cancel₀ (1 - xStar a) (ne_of_gt ha.2); linarith
        | inr s => cases s with
          | inl U =>
            dsimp only [isTight]; rw [hx'_lin]; dsimp only [ε, ratio]; rw [ite_eq_left ha.2]
            have hne : -(∑ a : α, row U.1 a * d₁ a) ≠ 0 := by linarith [ha.2]
            have h := div_mul_cancel₀ (∑ a : α, row U.1 a * xStar a - loR U.1) hne
            linarith
          | inr U =>
            dsimp only [isTight]; rw [hx'_lin]; dsimp only [ε, ratio]; rw [ite_eq_left ha.2]
            have h := div_mul_cancel₀ (hiR U.1 - ∑ a : α, row U.1 a * xStar a) (ne_of_gt ha.2)
            linarith
      have htStar_nottight : ¬ isTight xStar tStar := by
        have ha := (Finset.mem_filter.mp htStar_mem).2
        cases tStar with
        | inl s => cases s with | inl _ => exact ha.1 | inr _ => exact ha.1
        | inr s => cases s with | inl _ => exact ha.1 | inr _ => exact ha.1
      have hlt : tightCard xStar < tightCard x' :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨htight_sub, fun heq => htStar_nottight
            ((Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htStar_tight⟩)).2)⟩)
      exact not_lt_of_ge (hxStar_max x' hx'_P) hlt
    -- Extract cross-free spanning bases of the lower-tight and upper-tight crossing families!
    let ℒall := 𝒞.filter fun U => ∑ a : α, row U a * xStar a = loR U
    let 𝒰all := 𝒞.filter fun U => ∑ a : α, row U a * xStar a = hiR U
    have hmod_row : ∀ U W : Finset V, ∀ a : α, row (U ∩ W) a + row (U ∪ W) a = row U a + row W a :=
      fun U W a => by dsimp only [row]; by_cases h1 : a.1 ∈ U <;> by_cases h2 : a.1 ∈ W <;> simp [h1, h2]
    have hmod_sum : ∀ U W : Finset V,
        (∑ a : α, row (U ∩ W) a * xStar a) + (∑ a : α, row (U ∪ W) a * xStar a) =
        (∑ a : α, row U a * xStar a) + (∑ a : α, row W a * xStar a) := fun U W => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← add_mul, ← add_mul, hmod_row]
    have hℒ_cross : IsCrossingFamily ℒall := fun U hU W hW hc => by
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, hUt⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, hWt⟩
      obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hc
      have h1 := (hxStarP.2.2 (U ∩ W) hI𝒞).1
      have h2 := (hxStarP.2.2 (U ∪ W) hUcup𝒞).1
      have hm := hmod_sum U W
      have hps : loR U + loR W ≤ loR (U ∩ W) + loR (U ∪ W) := by
        dsimp only [loR]; exact_mod_cast hp U hU𝒞 W hW𝒞 hc
      exact ⟨Finset.mem_filter.mpr ⟨hI𝒞, by linarith⟩, Finset.mem_filter.mpr ⟨hUcup𝒞, by linarith⟩⟩
    have h𝒰_cross : IsCrossingFamily 𝒰all := fun U hU W hW hc => by
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, hUt⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, hWt⟩
      obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hc
      have h1 := (hxStarP.2.2 (U ∩ W) hI𝒞).2
      have h2 := (hxStarP.2.2 (U ∪ W) hUcup𝒞).2
      have hm := hmod_sum U W
      have hcm : (E ∩ (U ∩ W)).card + (E ∩ (U ∪ W)).card = (E ∩ U).card + (E ∩ W).card := by
        have h := Finset.card_union_add_card_inter (E ∩ U) (E ∩ W)
        rw [← Finset.inter_union_distrib_left] at h
        have hi : (E ∩ U) ∩ (E ∩ W) = E ∩ (U ∩ W) := by ext v; simp; tauto
        rw [hi] at h; omega
      have hcmR : ((E ∩ (U ∩ W)).card : ℝ) + ((E ∩ (U ∪ W)).card : ℝ) =
          ((E ∩ U).card : ℝ) + ((E ∩ W).card : ℝ) := by exact_mod_cast hcm
      have hps : (p U : ℝ) + (p W : ℝ) ≤ (p (U ∩ W) : ℝ) + (p (U ∪ W) : ℝ) := by
        exact_mod_cast hp U hU𝒞 W hW𝒞 hc
      have hsub : hiR (U ∩ W) + hiR (U ∪ W) ≤ hiR U + hiR W := by dsimp only [hiR]; linarith
      exact ⟨Finset.mem_filter.mpr ⟨hI𝒞, by linarith⟩, Finset.mem_filter.mpr ⟨hUcup𝒞, by linarith⟩⟩
    obtain ⟨ℒcf, hℒsub, hℒcf, hℒspan⟩ :=
      exists_crossFree_span_basis ℒall hℒ_cross row (fun U _ W _ _ a => hmod_row U W a)
    obtain ⟨𝒰cf, h𝒰sub, h𝒰cf, h𝒰span⟩ :=
      exists_crossFree_span_basis 𝒰all h𝒰_cross row (fun U _ W _ _ a => hmod_row U W a)
    -- Root-complement both cross-free families to obtain two laminar families `ℒ₁` (with `univ`) and `ℒ₂`!
    let rootComp : Finset V → Finset V := fun U => if v₀ ∈ U then Uᶜ else U
    let ℒ₁ : Finset (Finset V) := insert Finset.univ (ℒcf.image rootComp)
    let ℒ₂ : Finset (Finset V) := 𝒰cf.image rootComp
    have hℒ₁_lam : IsLaminar ℒ₁ := fun X hX Y hY => by
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact Or.inr (Or.inl (Finset.subset_univ Y))
      · rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact Or.inl (Finset.subset_univ X)
        · exact laminar_of_crossFree_root v₀ ℒcf hℒcf X hX' Y hY'
    have hℒ₂_lam : IsLaminar ℒ₂ := laminar_of_crossFree_root v₀ 𝒰cf h𝒰cf
    -- Stack `ℒ₁` and `ℒ₂` into a TU matrix `M`; every row value at `xStar` is an integer!
    let R := {U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}
    let M : Matrix R α ℤ := fun s a =>
      match s with
      | Sum.inl U => if a.1 ∈ U.1 then 1 else 0
      | Sum.inr U => if a.1 ∈ U.1 then 1 else 0
    have hTU : IsTotallyUnimodular M := fun k f g =>
      twoLaminar_isTotallyUnimodular ℒ₁ ℒ₂ hℒ₁_lam hℒ₂_lam k f (fun j => (g j).1)
    have hrow_int : ∀ s : R, ∃ k : ℤ, ∑ a : α, (M s a : ℝ) * xStar a = (k : ℝ) := by
      intro s
      have hcomp_sum : ∀ U : Finset V,
          ∑ a : α, (if a.1 ∈ Uᶜ then (1 : ℝ) else 0) * xStar a =
          (r : ℝ) - ∑ a : α, row U a * xStar a := fun U => by
        have h1 : ∑ a : α, ((if a.1 ∈ Uᶜ then (1 : ℝ) else 0) + row U a) * xStar a =
            ∑ a : α, xStar a :=
          Finset.sum_congr rfl fun a _ => by by_cases h : a.1 ∈ U <;> simp [row, h]
        simp_rw [add_mul, Finset.sum_add_distrib] at h1
        rw [hxStarP.2.1] at h1; linarith
      cases s with
      | inl U =>
        rcases Finset.mem_insert.mp U.2 with hEq | hImg
        · refine ⟨r, ?_⟩
          have : ∑ a : α, (M (Sum.inl U) a : ℝ) * xStar a = ∑ a : α, xStar a :=
            Finset.sum_congr rfl fun a _ => by simp [M, hEq]
          rw [this, hxStarP.2.1]; push_cast; rfl
        · rcases Finset.mem_image.mp hImg with ⟨W, hWcf, hWrc⟩
          have hWt : ∑ a : α, row W a * xStar a = (p W : ℝ) := (Finset.mem_filter.mp (hℒsub hWcf)).2
          by_cases hv : v₀ ∈ W
          · refine ⟨(r : ℤ) - p W, ?_⟩
            have : ∑ a : α, (M (Sum.inl U) a : ℝ) * xStar a =
                ∑ a : α, (if a.1 ∈ Wᶜ then (1 : ℝ) else 0) * xStar a :=
              Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv]
            rw [this, hcomp_sum, hWt]; push_cast; ring
          · refine ⟨p W, ?_⟩
            have : ∑ a : α, (M (Sum.inl U) a : ℝ) * xStar a = ∑ a : α, row W a * xStar a :=
              Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv, row]
            rw [this, hWt]
      | inr U =>
        rcases Finset.mem_image.mp U.2 with ⟨W, hWcf, hWrc⟩
        have hWt : ∑ a : α, row W a * xStar a = ((E ∩ W).card : ℝ) - (p W : ℝ) :=
          (Finset.mem_filter.mp (h𝒰sub hWcf)).2
        by_cases hv : v₀ ∈ W
        · refine ⟨(r : ℤ) - ((E ∩ W).card : ℤ) + p W, ?_⟩
          have : ∑ a : α, (M (Sum.inr U) a : ℝ) * xStar a =
              ∑ a : α, (if a.1 ∈ Wᶜ then (1 : ℝ) else 0) * xStar a :=
            Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv]
          rw [this, hcomp_sum, hWt]; push_cast; ring
        · refine ⟨((E ∩ W).card : ℤ) - p W, ?_⟩
          have : ∑ a : α, (M (Sum.inr U) a : ℝ) * xStar a = ∑ a : α, row W a * xStar a :=
            Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv, row]
          rw [this, hWt]; push_cast; ring
    let rhs : R → ℤ := fun s => (hrow_int s).choose
    have hrhs_eq : ∀ s : R, ∑ a : α, (M s a : ℝ) * xStar a = (rhs s : ℝ) := fun s =>
      (hrow_int s).choose_spec
    let l' : α → ℤ := fun a => if xStar a = 1 then 1 else 0
    let u' : α → ℤ := fun a => if xStar a = 0 then 0 else 1
    have hxStar_box : xStar ∈ BoxPoly M l' u' rhs rhs :=
      ⟨fun a =>
        ⟨by dsimp only [l']; by_cases h : xStar a = 1
            · rw [ite_eq_left h, h]; norm_num
            · rw [ite_eq_right h]; norm_num; exact (hxStarP.1 a).1,
         by dsimp only [u']; by_cases h : xStar a = 0
            · rw [ite_eq_left h, h]; norm_num
            · rw [ite_eq_right h]; norm_num; exact (hxStarP.1 a).2⟩,
       fun s => by rw [hrhs_eq s]; exact ⟨le_rfl, le_rfl⟩⟩
    obtain ⟨z, hz_box, _⟩ := tu_box_polytope_exists_int_min hTU l' u' rhs rhs (fun _ => 0) ⟨xStar, hxStar_box⟩
    -- Prove `z = xStar` by applying `hker` to `z - xStar`!
    have hz_eq_xStar : ∀ a : α, (z a : ℝ) = xStar a := by
      let d : α → ℝ := fun a => (z a : ℝ) - xStar a
      have hd_sum : ∑ a : α, d a = 0 := by
        have hU0 : (Finset.univ : Finset V) ∈ ℒ₁ := Finset.mem_insert_self _ _
        have hzU := le_antisymm (hz_box.2 (Sum.inl ⟨Finset.univ, hU0⟩)).2
          (hz_box.2 (Sum.inl ⟨Finset.univ, hU0⟩)).1
        have hxU := hrhs_eq (Sum.inl ⟨Finset.univ, hU0⟩)
        have hrew : ∀ x : α → ℝ, ∑ a : α, (M (Sum.inl ⟨Finset.univ, hU0⟩) a : ℝ) * x a = ∑ a : α, x a :=
          fun x => Finset.sum_congr rfl fun a _ => by simp [M]
        rw [hrew] at hzU hxU
        dsimp only [d]; rw [Finset.sum_sub_distrib]; linarith
      have hφ_zero_rc : ∀ (U : Finset V) (h1 : U ∈ ℒ₁ ∨ U ∈ ℒ₂),
          ∑ a : α, (if a.1 ∈ U then (1 : ℝ) else 0) * d a = 0 := by
        intro U h1
        rcases h1 with hL1 | hL2
        · have hzU := le_antisymm (hz_box.2 (Sum.inl ⟨U, hL1⟩)).2 (hz_box.2 (Sum.inl ⟨U, hL1⟩)).1
          have hxU := hrhs_eq (Sum.inl ⟨U, hL1⟩)
          have hsub : ∑ a : α, (M (Sum.inl ⟨U, hL1⟩) a : ℝ) * d a = 0 := by
            dsimp only [d]; simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
          simpa [M] using hsub
        · have hzU := le_antisymm (hz_box.2 (Sum.inr ⟨U, hL2⟩)).2 (hz_box.2 (Sum.inr ⟨U, hL2⟩)).1
          have hxU := hrhs_eq (Sum.inr ⟨U, hL2⟩)
          have hsub : ∑ a : α, (M (Sum.inr ⟨U, hL2⟩) a : ℝ) * d a = 0 := by
            dsimp only [d]; simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
          simpa [M] using hsub
      let φ : (α → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => ∑ a : α, v a * d a
          map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring }
      have hφ_of_rc : ∀ W : Finset V, (rootComp W ∈ ℒ₁ ∨ rootComp W ∈ ℒ₂) → φ (row W) = 0 := by
        intro W hmem
        have hzrc := hφ_zero_rc (rootComp W) hmem
        by_cases hv : v₀ ∈ W
        · simp only [rootComp, hv, ite_true] at hzrc
          have htot : ∑ a : α, ((if a.1 ∈ Wᶜ then (1 : ℝ) else 0) + row W a) * d a = 0 := by
            have : ∑ a : α, ((if a.1 ∈ Wᶜ then (1 : ℝ) else 0) + row W a) * d a = ∑ a : α, d a :=
              Finset.sum_congr rfl fun a _ => by by_cases h : a.1 ∈ W <;> simp [row, h]
            rw [this, hd_sum]
          simp_rw [add_mul, Finset.sum_add_distrib] at htot
          change ∑ a : α, row W a * d a = 0; linarith
        · simp only [rootComp, hv, ite_false] at hzrc; exact hzrc
      have hφ_lo : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = loR U) → ∑ a : α, row U a * d a = 0 := by
        intro U hU ht
        have hmem : row U ∈ Submodule.span ℝ (row '' (ℒcf : Set (Finset V))) := by
          rw [hℒspan]; exact Submodule.subset_span ⟨U, Finset.mem_filter.mpr ⟨hU, ht⟩, rfl⟩
        have hle : Submodule.span ℝ (row '' (ℒcf : Set (Finset V))) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨W, hW, rfl⟩
          exact hφ_of_rc W (Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rootComp hW)))
        exact hle hmem
      have hφ_hi : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = hiR U) → ∑ a : α, row U a * d a = 0 := by
        intro U hU ht
        have hmem : row U ∈ Submodule.span ℝ (row '' (𝒰cf : Set (Finset V))) := by
          rw [h𝒰span]; exact Submodule.subset_span ⟨U, Finset.mem_filter.mpr ⟨hU, ht⟩, rfl⟩
        have hle : Submodule.span ℝ (row '' (𝒰cf : Set (Finset V))) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨W, hW, rfl⟩
          exact hφ_of_rc W (Or.inr (Finset.mem_image_of_mem rootComp hW))
        exact hle hmem
      have hd0 : d = 0 := hker d (fun a ha => by
        have ⟨hlo, hhi⟩ := hz_box.1 a; dsimp only [l', u'] at hlo hhi
        have : (z a : ℝ) = xStar a := by
          rcases ha with h | h
          · simp only [h, show (0 : ℝ) ≠ 1 by norm_num, ite_false, ite_true, Int.cast_zero] at hlo hhi ⊢; linarith
          · simp only [h, show (1 : ℝ) ≠ 0 by norm_num, ite_false, ite_true, Int.cast_one] at hlo hhi ⊢; linarith
        simp [d, this]) hd_sum hφ_lo hφ_hi
      intro a; have := congrFun hd0 a; dsimp only [d, Pi.zero_apply] at this; linarith
    -- `z` is a `{0, 1}` vector partitioning `α` into `Q` and `Q'`!
    have hz01 : ∀ a : α, z a = 0 ∨ z a = 1 := fun a => by
      have ⟨hlo, hhi⟩ := hxStarP.1 a
      rw [← hz_eq_xStar a] at hlo hhi
      have h0 : 0 ≤ z a := by exact_mod_cast hlo
      have h1 : z a ≤ 1 := by exact_mod_cast hhi
      omega
    let Q : Finset α := Finset.univ.filter fun a => z a = 1
    let Q' : Finset α := Finset.univ.filter fun a => z a = 0
    have hQ_disj : Disjoint Q Q' :=
      Finset.disjoint_filter.mpr fun a _ h1 h0 => by omega
    have hQ_union : Q ∪ Q' = Finset.univ := by
      ext a; simp only [Finset.mem_union, Q, Q', Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hz01 a).symm
    have hQ_sum : (Q.card : ℝ) = ∑ a : α, xStar a := by
      calc (Q.card : ℝ) = ∑ a : α, if z a = 1 then (1 : ℝ) else 0 := by simp [Q, Finset.sum_boole]
        _ = ∑ a : α, (z a : ℝ) := Finset.sum_congr rfl fun a _ => by rcases hz01 a with h | h <;> simp [h]
        _ = ∑ a : α, xStar a := Finset.sum_congr rfl fun a _ => hz_eq_xStar a
    have hQ_card : Q.card = r := by
      have hR : (Q.card : ℝ) = (r : ℝ) := hQ_sum.trans hxStarP.2.1
      exact_mod_cast hR
    have hQ'_card : Q'.card = r := by
      have htot : Q.card + Q'.card = Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hQ_disj, hQ_union, Finset.card_univ]
      have hαcard : Fintype.card α = 2 * r := by simpa [α, Fintype.card_coe] using hcard
      omega
    have hQU : ∀ U ∈ 𝒞, ((Q.filter fun a => a.1 ∈ U).card : ℝ) = ∑ a : α, row U a * xStar a := by
      intro U _
      calc ((Q.filter fun a => a.1 ∈ U).card : ℝ)
          = ∑ a : α, if a.1 ∈ U ∧ z a = 1 then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole]; congr 2; ext a; simp [Q, and_comm]
        _ = ∑ a : α, row U a * (z a : ℝ) := Finset.sum_congr rfl fun a _ => by
            rcases hz01 a with h | h <;> by_cases hU' : a.1 ∈ U <;> simp [row, h, hU']
        _ = ∑ a : α, row U a * xStar a := Finset.sum_congr rfl fun a _ => by rw [hz_eq_xStar a]
    refine ⟨Q, Q', hQ_disj, hQ_union, hQ_card, hQ'_card, fun U hU => ?_, fun U hU => ?_⟩
    · have hge : loR U ≤ ((Q.filter fun a => a.1 ∈ U).card : ℝ) := by rw [hQU U hU]; exact (hxStarP.2.2 U hU).1
      dsimp only [loR] at hge; exact_mod_cast hge
    · have hle : ((Q.filter fun a => a.1 ∈ U).card : ℝ) ≤ hiR U := by rw [hQU U hU]; exact (hxStarP.2.2 U hU).2
      have hsplit : (Q.filter fun a => a.1 ∈ U).card + (Q'.filter fun a => a.1 ∈ U).card = (E ∩ U).card := by
        have hdF : Disjoint (Q.filter fun a => a.1 ∈ U) (Q'.filter fun a => a.1 ∈ U) :=
          Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.disjoint_left.mp hQ_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        rw [← Finset.card_union_of_disjoint hdF, ← hcard_flt U]
        congr 1; ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Q, Q']
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; exact (hz01 a).elim (fun h0 => Or.inr ⟨h0, h⟩) (fun h1 => Or.inl ⟨h1, h⟩)
      have hQR : ((Q.filter fun a => a.1 ∈ U).card : ℤ) ≤ ((E ∩ U).card : ℤ) - p U := by
        dsimp only [hiR] at hle; exact_mod_cast hle
      have hspZ : ((Q.filter fun a => a.1 ∈ U).card : ℤ) + ((Q'.filter fun a => a.1 ∈ U).card : ℤ) = ((E ∩ U).card : ℤ) := by
        exact_mod_cast hsplit
      linarith

/-- **Akrami–Liu–Raj–Végh Subset Balancing Between Two Bases:**
If a finite matroid has two disjoint bases `A, B`, then for any subset `W` there exist disjoint
bases `A', B'` with `A' ∪ B' = A ∪ B` whose counts in `W` differ by at most `1`. -/
theorem balance_two_bases {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (A B : Finset E)
    (hA : M.IsBasis A Finset.univ) (hB : M.IsBasis B Finset.univ)
    (hdisj : Disjoint A B) (W : Finset E) :
    ∃ A' B' : Finset E,
      M.IsBasis A' Finset.univ ∧ M.IsBasis B' Finset.univ ∧
      Disjoint A' B' ∧ A' ∪ B' = A ∪ B ∧
      (A' ∩ W).card ≤ (B' ∩ W).card + 1 ∧
      (B' ∩ W).card ≤ (A' ∩ W).card + 1 := by
  -- Helper: single balancing step strictly reducing `|B ∩ W| - |A ∩ W|` whenever `|A ∩ W| + 2 ≤ |B ∩ W|`.
  have hstep : ∀ A B : Finset E,
      M.IsBasis A Finset.univ → M.IsBasis B Finset.univ → Disjoint A B →
      (A ∩ W).card + 2 ≤ (B ∩ W).card →
      ∃ A' B' : Finset E,
        M.IsBasis A' Finset.univ ∧ M.IsBasis B' Finset.univ ∧
        Disjoint A' B' ∧ A' ∪ B' = A ∪ B ∧
        (A' ∩ W).card = (A ∩ W).card + 1 ∧
        (B' ∩ W).card + 1 = (B ∩ W).card := by
    intro A B hA hB hdisj hgap
    have hAB_card : A.card = B.card := by
      rw [(M.isBasis_iff_card_eq_rank hA.1 hA.2.1).mp hA,
          (M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB]
    -- Bipartite exchange relation between `A` and `B`.
    let Ex : E → E → Prop := fun x y =>
      (x ∈ A ∧ y ∈ B ∧ M.Indep (insert y (A.erase x))) ∨
      (x ∈ B ∧ y ∈ A ∧ M.Indep (insert y (B.erase x)))
    let ExW : E → E → Prop := fun x y => x ∈ W ∧ y ∈ W ∧ Ex x y
    let ReachW : E → E → Prop := Relation.ReflTransGen ExW
    let SameSCC : E → E → Prop := fun x y => ReachW x y ∧ ReachW y x
    let sccOf : E → Finset E := fun x => (W ∩ (A ∪ B)).filter fun y => SameSCC x y
    have hscc_eq_iff : ∀ x y : E, x ∈ W ∩ (A ∪ B) → y ∈ W ∩ (A ∪ B) →
        (sccOf x = sccOf y ↔ SameSCC x y) := fun x y hx hy => by
      constructor
      · intro heq
        have : y ∈ sccOf x := heq ▸ Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        exact (Finset.mem_filter.mp this).2
      · intro hxy; ext z; simp only [sccOf, Finset.mem_filter]
        exact and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ⟨hxy.2.trans h1, h2.trans hxy.1⟩,
          fun ⟨h1, h2⟩ => ⟨hxy.1.trans h1, h2.trans hxy.2⟩⟩
    -- Partition `W ∩ (A ∪ B)` by SCCs; some SCC `K` has `|K ∩ A| < |K ∩ B|`.
    let sccs : Finset (Finset E) := (W ∩ (A ∪ B)).image sccOf
    have hpart_sum : ∀ S : Finset E, S ⊆ W ∩ (A ∪ B) →
        ∑ K ∈ sccs, (K ∩ S).card = S.card := fun S hS => by
      have hU : sccs.biUnion (fun K => K ∩ S) = S := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_inter, sccs, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hx⟩; exact hx.2
        · intro hxS
          have hmem : x ∈ W ∩ (A ∪ B) := hS hxS
          exact ⟨sccOf x, ⟨x, by rcases Finset.mem_inter.mp hmem with ⟨h1, h2⟩; exact ⟨h1, h2⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨hmem, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, hxS⟩
      rw [← Finset.card_biUnion]
      · exact congrArg Finset.card hU
      · intro K1 hK1 K2 hK2 hne
        rcases Finset.mem_image.mp hK1 with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp hK2 with ⟨x2, hx2, rfl⟩
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz2).1).2
        have h12 : SameSCC x1 x2 := ⟨h1.1.trans h2.2, h2.1.trans h1.2⟩
        exact hne ((hscc_eq_iff x1 x2 hx1 hx2).mpr h12)
    have hA_sum := hpart_sum (A ∩ W) (fun x hx => by
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW⟩
      exact Finset.mem_inter.mpr ⟨hxW, Finset.mem_union_left _ hxA⟩)
    have hB_sum := hpart_sum (B ∩ W) (fun x hx => by
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxW⟩
      exact Finset.mem_inter.mpr ⟨hxW, Finset.mem_union_right _ hxB⟩)
    have hK_ex : ∃ K ∈ sccs, (K ∩ (A ∩ W)).card < (K ∩ (B ∩ W)).card := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum hall; omega
    obtain ⟨K, hKsccs, hKlt⟩ := hK_ex
    rcases Finset.mem_image.mp hKsccs with ⟨root, hroot_mem, hK_eq⟩
    have hK_sub_W : K ⊆ W := fun x hx =>
      (Finset.mem_inter.mp (Finset.mem_filter.mp (hK_eq ▸ hx)).1).1
    have hK_same : ∀ x ∈ K, ∀ y ∈ K, SameSCC x y := fun x hx y hy => by
      have h1 := (Finset.mem_filter.mp (hK_eq ▸ hx)).2
      have h2 := (Finset.mem_filter.mp (hK_eq ▸ hy)).2
      exact ⟨h1.2.trans h2.1, h2.2.trans h1.1⟩
    let KA := K ∩ A; let KB := K ∩ B
    let HA := A \ K; let HB := B \ K
    have hKA_eq : KA = K ∩ (A ∩ W) := by ext x; simp only [KA, Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hK_sub_W h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    have hKB_eq : KB = K ∩ (B ∩ W) := by ext x; simp only [KB, Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hK_sub_W h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    have hKcard_lt : KA.card < KB.card := by rwa [hKA_eq, hKB_eq]
    -- Find `t ∈ HA \ cl(HB)` with an arc `t → y₁ ∈ KB`.
    have hex_t : ∃ t ∈ HA, t ∉ M.closure HB ∧ ∃ y₁ ∈ KB, M.Indep (insert y₁ (A.erase t)) := by
      by_contra hall; push Not at hall
      have hB_sub_cl : B ⊆ M.closure (KA ∪ HB) := by
        intro y hyB
        by_cases hyK : y ∈ K
        · have hyKB : y ∈ KB := Finset.mem_inter.mpr ⟨hyK, hyB⟩
          have hy_notA : y ∉ A := Finset.disjoint_right.mp hdisj hyB
          have hy_dep : ¬ M.Indep (insert y A) := fun hi => by
            have := hA.2.2 (insert y A) (Finset.subset_insert y A) (Finset.subset_univ _) hi
            exact hy_notA (this ▸ Finset.mem_insert_self y A)
          obtain ⟨hCcirc, hCsub, hyC, _⟩ := M.fundCircuit_spec hA.2.1 hy_notA hy_dep
          have hCer_sub : (M.fundCircuit A y).erase y ⊆ M.closure (KA ∪ HB) := by
            intro x hx
            have hx_ne : x ≠ y := (Finset.mem_erase.mp hx).1
            have hxC : x ∈ M.fundCircuit A y := (Finset.mem_erase.mp hx).2
            have hxA : x ∈ A := (Finset.mem_insert.mp (hCsub hxC)).resolve_left hx_ne
            by_cases hxK : x ∈ K
            · exact M.subset_closure _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxK, hxA⟩))
            · have hxHA : x ∈ HA := Finset.mem_sdiff.mpr ⟨hxA, hxK⟩
              have hsw : M.Indep (insert y (A.erase x)) :=
                (M.indep_insert_erase_iff_mem_fundCircuit hxA hy_notA).mpr hxC
              have hxcl := hall x hxHA
              by_contra hncl
              exact hxcl (fun hc => hncl (M.closure_mono Finset.subset_union_right hc)) y hyKB hsw
          have hy_cl_er : y ∈ M.closure ((M.fundCircuit A y).erase y) := by
            rw [M.mem_closure, Finset.insert_erase hyC]
            have h1 := M.isCircuit_rank hCcirc
            have h2 := M.rank_eq_card_iff_indep.mpr (hCcirc.2 y hyC)
            have h3 := Finset.card_erase_add_one hyC
            omega
          have := M.closure_mono hCer_sub hy_cl_er
          rwa [M.closure_idem] at this
        · exact M.subset_closure _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB, hyK⟩))
      have hrank_le : M.rank B ≤ (KA ∪ HB).card := by
        calc M.rank B ≤ M.rank (M.closure (KA ∪ HB)) := M.rank_mono hB_sub_cl
          _ = M.rank (KA ∪ HB) := M.rank_closure _
          _ ≤ (KA ∪ HB).card := M.rank_le_card _
      have hB_rank : M.rank B = B.card := M.rank_eq_card_iff_indep.mpr hB.2.1
      have hHB_card : KB.card + HB.card = B.card := by
        change (K ∩ B).card + (B \ K).card = B.card
        rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff B K
      have hU_le : (KA ∪ HB).card ≤ KA.card + HB.card := Finset.card_union_le _ _
      omega
    obtain ⟨t, htHA, ht_notcl, y₁, hy₁KB, ht_y1⟩ := hex_t
    rcases Finset.mem_sdiff.mp htHA with ⟨htA, ht_notK⟩
    -- Since `B` spans `t` and `HB` does not, there exists `y₂ ∈ KB` with `y₂ → t`.
    have ht_notB : t ∉ B := Finset.disjoint_left.mp hdisj htA
    have ht_depB : ¬ M.Indep (insert t B) := fun hi => by
      have := hB.2.2 (insert t B) (Finset.subset_insert t B) (Finset.subset_univ _) hi
      exact ht_notB (this ▸ Finset.mem_insert_self t B)
    obtain ⟨hCBcirc, hCBsub, htCB, _⟩ := M.fundCircuit_spec hB.2.1 ht_notB ht_depB
    have hex_y2 : ∃ y₂ ∈ KB, M.Indep (insert t (B.erase y₂)) := by
      by_contra hall; push Not at hall
      have hsub : (M.fundCircuit B t).erase t ⊆ HB := by
        intro y hy
        have hy_ne : y ≠ t := (Finset.mem_erase.mp hy).1
        have hyC : y ∈ M.fundCircuit B t := (Finset.mem_erase.mp hy).2
        have hyB : y ∈ B := (Finset.mem_insert.mp (hCBsub hyC)).resolve_left hy_ne
        have hy_sw : M.Indep (insert t (B.erase y)) :=
          (M.indep_insert_erase_iff_mem_fundCircuit hyB ht_notB).mpr hyC
        have hy_notK : y ∉ K := fun hyK => hall y (Finset.mem_inter.mpr ⟨hyK, hyB⟩) hy_sw
        exact Finset.mem_sdiff.mpr ⟨hyB, hy_notK⟩
      have ht_cl : t ∈ M.closure ((M.fundCircuit B t).erase t) := by
        rw [M.mem_closure, Finset.insert_erase htCB]
        have h1 := M.isCircuit_rank hCBcirc
        have h2 := M.rank_eq_card_iff_indep.mpr (hCBcirc.2 t htCB)
        have h3 := Finset.card_erase_add_one htCB
        omega
      exact ht_notcl (M.closure_mono hsub ht_cl)
    obtain ⟨y₂, hy₂KB, hy2_t⟩ := hex_y2
    -- `t ∉ W` because otherwise `t` would belong to the SCC `K`.
    have ht_notW : t ∉ W := fun htW => by
      have h1 : ExW t y₁ := ⟨htW, hK_sub_W (Finset.mem_inter.mp hy₁KB).1, Or.inl ⟨htA, (Finset.mem_inter.mp hy₁KB).2, ht_y1⟩⟩
      have h2 : ExW y₂ t := ⟨hK_sub_W (Finset.mem_inter.mp hy₂KB).1, htW, Or.inr ⟨(Finset.mem_inter.mp hy₂KB).2, htA, hy2_t⟩⟩
      have hsame_12 := hK_same y₁ (Finset.mem_inter.mp hy₁KB).1 y₂ (Finset.mem_inter.mp hy₂KB).1
      have ht_mem : t ∈ W ∩ (A ∪ B) := Finset.mem_inter.mpr ⟨htW, Finset.mem_union_left _ htA⟩
      have hsame_t1 : SameSCC t y₁ := ⟨Relation.ReflTransGen.single h1,
        (hsame_12.1).tail h2⟩
      have hr1 := (Finset.mem_filter.mp (hK_eq ▸ (Finset.mem_inter.mp hy₁KB).1)).2
      exact ht_notK (hK_eq.symm ▸ Finset.mem_filter.mpr ⟨ht_mem, hr1.1.trans hsame_t1.2, hsame_t1.1.trans hr1.2⟩)
    -- Extract a shortest directed path `p : List E` inside `K` from some `b₀ ∈ KB` (`t → b₀`) to some `b_last ∈ KB` (`b_last → t`).
    let GoodPath : ℕ → Prop := fun len =>
      ∃ p : List E, p.length = len ∧ 0 < len ∧
        (∀ x ∈ p, x ∈ K) ∧
        (∀ i : ℕ, (hi : i + 1 < p.length) → Ex (p[i]'(by omega)) (p[i + 1]'hi)) ∧
        (∃ b₀ : E, p.head? = some b₀ ∧ b₀ ∈ KB ∧ Ex t b₀) ∧
        (∃ bl : E, p.getLast? = some bl ∧ bl ∈ KB ∧ Ex bl t)
    have hGood_ex : ∃ len, GoodPath len := by
      -- Build a path inside `K` from `y₁` to `y₂` via `ReachW y₁ y₂`.
      have hreach_list : ∀ u v : E, ReachW u v → u ∈ K → v ∈ K →
          ∃ p : List E, p ≠ [] ∧ (∀ x ∈ p, x ∈ K) ∧
            p.head? = some u ∧ p.getLast? = some v ∧
            ∀ i : ℕ, (hi : i + 1 < p.length) → Ex (p[i]'(by omega)) (p[i + 1]'hi) := by
        intro u v hr huK hvK
        -- Walk stays inside `K` because every vertex reachable from `u ∈ K` that can reach `v ∈ K` lies in `K`!
        have hstep_ind : ∀ w : E, ReachW u w → ReachW w v →
            ∃ p : List E, p ≠ [] ∧ (∀ x ∈ p, x ∈ K) ∧
              p.head? = some u ∧ p.getLast? = some w ∧
              ∀ i : ℕ, (hi : i + 1 < p.length) → Ex (p[i]'(by omega)) (p[i + 1]'hi) := by
          intro w huw
          induction huw with
          | refl =>
            intro _
            exact ⟨[u], by simp, fun x hx => by simp at hx; rwa [hx], rfl, rfl, fun i hi => by simp at hi⟩
          | @tail x y hux hxy ih =>
            intro hyv
            have hxK : x ∈ K := by
              have hsame : SameSCC root x := ⟨(Finset.mem_filter.mp (hK_eq ▸ huK)).2.1.trans hux,
                (hxy.2 |> fun _ => (Relation.ReflTransGen.single hxy).trans hyv).trans (Finset.mem_filter.mp (hK_eq ▸ hvK)).2.2⟩
              have hx_mem : x ∈ W ∩ (A ∪ B) := by
                rcases hxy.2.2 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                · exact Finset.mem_inter.mpr ⟨hxy.1, Finset.mem_union_left _ h1⟩
                · exact Finset.mem_inter.mpr ⟨hxy.1, Finset.mem_union_right _ h1⟩
              exact hK_eq.symm ▸ Finset.mem_filter.mpr ⟨hx_mem, hsame⟩
            have hyK : y ∈ K := by
              have hsame : SameSCC root y := ⟨(Finset.mem_filter.mp (hK_eq ▸ huK)).2.1.trans (hux.tail hxy),
                hyv.trans (Finset.mem_filter.mp (hK_eq ▸ hvK)).2.2⟩
              have hy_mem : y ∈ W ∩ (A ∪ B) := by
                rcases hxy.2.2 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
                · exact Finset.mem_inter.mpr ⟨hxy.2.1, Finset.mem_union_right _ h2⟩
                · exact Finset.mem_inter.mpr ⟨hxy.2.1, Finset.mem_union_left _ h2⟩
              exact hK_eq.symm ▸ Finset.mem_filter.mpr ⟨hy_mem, hsame⟩
            obtain ⟨p, hpne, hpK, hph, hpl, hpadj⟩ := ih ((Relation.ReflTransGen.single hxy).trans hyv)
            refine ⟨p ++ [y], by simp, fun z hz => by
              rcases List.mem_append.mp hz with h | h; exact hpK z h; simp at h; rwa [h], ?_, ?_, ?_⟩
            · rw [List.head?_append_of_ne_nil p hpne, hph]
            · simp
            · intro i hi
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < p.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact hpadj i hlt
              · have heq : i + 1 = p.length := by omega
                have hlast : p[i]'(by omega) = x := by
                  have h1 : p.getLast? = some (p[p.length - 1]'(by
                    have := List.length_pos_of_ne_nil hpne; omega)) := List.getLast?_eq_some_getLast hpne ▸ by
                    simp [List.getLast_eq_getElem]
                  rw [hpl] at h1
                  have := Option.some.inj h1
                  have hidx : i = p.length - 1 := by omega
                  simp [hidx, this]
                rw [List.getElem_append_left (by omega), hlast,
                    List.getElem_append_right (by omega)]
                simp only [heq, Nat.sub_self, List.getElem_singleton]
                exact hxy.2.2
        exact hstep_ind v hr Relation.ReflTransGen.refl
      obtain ⟨p, hpne, hpK, hph, hpl, hpadj⟩ :=
        hreach_list y₁ y₂ (hK_same y₁ (Finset.mem_inter.mp hy₁KB).1 y₂ (Finset.mem_inter.mp hy₂KB).1).1
          (Finset.mem_inter.mp hy₁KB).1 (Finset.mem_inter.mp hy₂KB).1
      exact ⟨p.length, p, rfl, List.length_pos_of_ne_nil hpne, hpK, hpadj,
        ⟨y₁, hph, hy₁KB, Or.inl ⟨htA, (Finset.mem_inter.mp hy₁KB).2, ht_y1⟩⟩,
        ⟨y₂, hpl, hy₂KB, Or.inr ⟨(Finset.mem_inter.mp hy₂KB).2, htA, hy2_t⟩⟩⟩
    let L := @Nat.find GoodPath (Classical.decPred _) hGood_ex
    obtain ⟨p, hp_len, hp_pos, hpK, hpadj, ⟨b0, hb0_h, hb0_KB, htb0⟩, ⟨bl, hbl_l, hbl_KB, hblt⟩⟩ :=
      @Nat.find_spec GoodPath (Classical.decPred _) hGood_ex
    have hp_min : ∀ q : List E, 0 < q.length → (∀ x ∈ q, x ∈ K) →
        (∀ i : ℕ, (hi : i + 1 < q.length) → Ex (q[i]'(by omega)) (q[i + 1]'hi)) →
        (∃ b₀ : E, q.head? = some b₀ ∧ b₀ ∈ KB ∧ Ex t b₀) →
        (∃ bl' : E, q.getLast? = some bl' ∧ bl' ∈ KB ∧ Ex bl' t) →
        p.length ≤ q.length := fun q hpos hK hE hb hbl => by
      rw [hp_len]
      by_contra hlt; push Not at hlt
      exact @Nat.find_min GoodPath (Classical.decPred _) hGood_ex q.length hlt ⟨q, rfl, hpos, hK, hE, hb, hbl⟩
    -- Even indices lie in `KB` and odd indices lie in `KA`.
    have hp_parity : ∀ i : ℕ, (hi : i < p.length) →
        (i % 2 = 0 → p[i]'hi ∈ KB) ∧ (i % 2 = 1 → p[i]'hi ∈ KA) := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine ⟨fun _ => ?_, fun h => by omega⟩
        have : p[0]'hi = b0 := by
          have := List.head?_eq_getElem? (l := p)
          rw [List.getElem?_eq_getElem hi, hb0_h] at this
          exact Option.some.inj this.symm
        rwa [this]
      | succ i ih =>
        intro hi
        have ⟨heven, hodd⟩ := ih (by omega)
        have hstep_i := hpadj i hi
        have hK_next : p[i + 1]'hi ∈ K := hpK _ (List.getElem_mem hi)
        constructor
        · intro hpar
          have hprevA : p[i]'(by omega) ∈ KA := hodd (by omega)
          rcases hstep_i with ⟨_, hyB, _⟩ | ⟨hxB, _, _⟩
          · exact Finset.mem_inter.mpr ⟨hK_next, hyB⟩
          · exact absurd hxB (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hprevA).2)
        · intro hpar
          have hprevB : p[i]'(by omega) ∈ KB := heven (by omega)
          rcases hstep_i with ⟨hxA, _, _⟩ | ⟨_, hyA, _⟩
          · exact absurd hxA (Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp hprevB).2)
          · exact Finset.mem_inter.mpr ⟨hK_next, hyA⟩
    have hlast_eq : p[p.length - 1]'(by omega) = bl := by
      have h1 : p.getLast? = some (p[p.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
      rw [hbl_l] at h1; exact Option.some.inj h1.symm
    have hp_odd : p.length % 2 = 1 := by
      by_contra hne
      have hlast_A : p[p.length - 1]'(by omega) ∈ KA := (hp_parity (p.length - 1) (by omega)).2 (by omega)
      rw [hlast_eq] at hlast_A
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hlast_A).2 (Finset.mem_inter.mp hbl_KB).2
    let m : ℕ := p.length / 2 + 1
    have hplen_eq : p.length = 2 * m - 1 := by omega
    have hm_pos : 0 < m := by omega
    -- Assemble `a : Fin m → E` (`a 0 = t`, `a (j+1) = p[2j+1] ∈ KA`) and `b : Fin m → E` (`b j = p[2j] ∈ KB`).
    let a : Fin m → E := fun j =>
      if h : j.val = 0 then t else p[2 * j.val - 1]'(by have := j.isLt; omega)
    let b : Fin m → E := fun j => p[2 * j.val]'(by have := j.isLt; omega)
    have ha_inA : ∀ j : Fin m, a j ∈ A := fun j => by
      dsimp only [a]; split_ifs with h
      · exact htA
      · exact (Finset.mem_inter.mp ((hp_parity (2 * j.val - 1) (by have := j.isLt; omega)).2 (by omega))).2
    have ha_inK_pos : ∀ j : Fin m, 0 < j.val → a j ∈ K := fun j hj => by
      dsimp only [a]; rw [dite_eq_right (by omega)]
      exact hpK _ (List.getElem_mem _)
    have hb_inKB : ∀ j : Fin m, b j ∈ KB := fun j =>
      (hp_parity (2 * j.val) (by have := j.isLt; omega)).1 (by omega)
    have hb_inB : ∀ j : Fin m, b j ∈ B := fun j => (Finset.mem_inter.mp (hb_inKB j)).2
    have hb_inK : ∀ j : Fin m, b j ∈ K := fun j => (Finset.mem_inter.mp (hb_inKB j)).1
    -- Helper: splicing out any proper middle chunk preserves endpoints and validity!
    have hno_chord_p : ∀ i j : ℕ, (hi : i < p.length) → (hj : j < p.length) → i + 1 < j →
        ¬ Ex (p[i]'hi) (p[j]'hj) := by
      intro i j hi hj hlt hex
      let q : List E := p.take (i + 1) ++ p.drop j
      have hq_len : q.length = (i + 1) + (p.length - j) := by
        simp [q, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
      have hq_lt : q.length < p.length := by omega
      have hq_pos : 0 < q.length := by omega
      have hq_K : ∀ x ∈ q, x ∈ K := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hpK x (List.mem_of_mem_take h1)
        · exact hpK x (List.mem_of_mem_drop h2)
      have hq_head : q.head? = some b0 := by
        have ht_ne : p.take (i + 1) ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
        rw [List.head?_append_of_ne_nil _ ht_ne, List.head?_take, ite_eq_right (by omega), hb0_h]
      have hq_last : q.getLast? = some bl := by
        have hd_ne : p.drop j ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
        rw [List.getLast?_append_of_ne_nil _ hd_ne, List.getLast?_drop, ite_eq_right (by omega), hbl_l]
      have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := by
        intro r hr
        have hlen_t : (p.take (i + 1)).length = i + 1 := by simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
        by_cases h1 : r + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
          exact hpadj r (by omega)
        · by_cases h2 : r = i
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop]
            convert hex using 2
            · rw [hlen_t]; omega
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
            have hidx : j + (r - (i + 1)) + 1 = j + (r + 1 - (i + 1)) := by omega
            have := hpadj (j + (r - (i + 1))) (by omega)
            simpa [hlen_t, hidx] using this
      exact not_lt_of_ge (hp_min q hq_pos hq_K hq_ex ⟨b0, hq_head, hb0_KB, htb0⟩ ⟨bl, hq_last, hbl_KB, hblt⟩) hq_lt
    have hp_nodup : ∀ i j : ℕ, (hi : i < p.length) → (hj : j < p.length) → p[i]'hi = p[j]'hj → i = j := by
      intro i j hi hj heq
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
      have hsucc : i + 1 < j := by
        by_contra hge
        have hj1 : j = i + 1 := by omega
        have := hpadj i (by omega)
        have hself : Ex (p[i]'hi) (p[i]'hi) := by simpa [hj1, heq] using this
        rcases hself with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Finset.disjoint_left.mp hdisj h1 h2
        · exact Finset.disjoint_right.mp hdisj h1 h2
      have hj_lt : j + 1 < p.length := by
        by_contra hge
        have hpar_eq : i % 2 = j % 2 := by
          by_cases hip : i % 2 = 0
          · by_contra hne'
            have hjp : j % 2 = 1 := by omega
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mp ((hp_parity j hj).2 hjp)).2
              (heq ▸ (Finset.mem_inter.mp ((hp_parity i hi).1 hip)).2)
          · by_contra hne'
            have hjp : j % 2 = 0 := by omega
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mp ((hp_parity i hi).2 (by omega))).2
              (heq.symm ▸ (Finset.mem_inter.mp ((hp_parity j hj).1 hjp)).2)
        -- If `j = p.length - 1`, then `p[i] = p[j] = bl` so we can truncate `p` to `p.take (i + 1)`!
        have hjlast : j = p.length - 1 := by omega
        let q := p.take (i + 1)
        have hq_len : q.length = i + 1 := by simp [q, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
        have hq_last : q.getLast? = some bl := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
          have hbl' : p[j]'hj = bl := by simpa [hjlast] using hlast_eq
          simp [q, hq_len, heq.trans hbl']
        have hq_head : q.head? = some b0 := by
          rw [List.head?_take, ite_eq_right (by omega), hb0_h]
        have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := fun r hr => by
          rw [List.getElem_take, List.getElem_take]; exact hpadj r (by omega)
        have hle := hp_min q (by omega) (fun x hx => hpK x (List.mem_of_mem_take hx)) hq_ex
          ⟨b0, hq_head, hb0_KB, htb0⟩ ⟨bl, hq_last, hbl_KB, hblt⟩
        omega
      have hchord : Ex (p[i]'hi) (p[j + 1]'hj_lt) := by
        have h := hpadj j hj_lt
        exact heq.symm ▸ h
      exact absurd hchord (hno_chord_p i (j + 1) hi hj_lt (by omega))
    have ha_inj : Function.Injective a := by
      intro i j hij
      dsimp only [a] at hij
      split_ifs at hij with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd (hij ▸ hpK _ (List.getElem_mem _)) ht_notK
      · exact absurd (hij.symm ▸ hpK _ (List.getElem_mem _)) ht_notK
      · have := hp_nodup (2 * i.val - 1) (2 * j.val - 1) (by have := i.isLt; omega) (by have := j.isLt; omega) hij
        exact Fin.ext (by omega)
    have hb_inj : Function.Injective b := fun i j hij => by
      have := hp_nodup (2 * i.val) (2 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega) hij
      exact Fin.ext (by omega)
    -- No early chord from `t` to `b j` (`j > 0`) and no early return from `b j` (`j < m - 1`) to `t`.
    have hno_t_to_b : ∀ j : Fin m, 0 < j.val → ¬ Ex t (b j) := fun j hj hex => by
      let q := p.drop (2 * j.val)
      have hq_len : q.length = p.length - 2 * j.val := List.length_drop
      have hq_lt : q.length < p.length := by omega
      have hq_pos : 0 < q.length := by have := j.isLt; omega
      have hq_head : q.head? = some (b j) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq_pos, List.getElem_drop]; simp [b]
      have hq_last : q.getLast? = some bl := by rw [List.getLast?_drop, ite_eq_right (by omega), hbl_l]
      have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := fun r hr => by
        rw [List.getElem_drop, List.getElem_drop]
        exact hpadj (2 * j.val + r) (by omega)
      exact not_lt_of_ge (hp_min q hq_pos (fun x hx => hpK x (List.mem_of_mem_drop hx)) hq_ex
        ⟨b j, hq_head, hb_inKB j, hex⟩ ⟨bl, hq_last, hbl_KB, hblt⟩) hq_lt
    have hno_b_to_t : ∀ j : Fin m, j.val + 1 < m → ¬ Ex (b j) t := fun j hj hex => by
      let q := p.take (2 * j.val + 1)
      have hq_len : q.length = 2 * j.val + 1 := by simp [q, List.length_take, Nat.min_eq_left (by omega : 2 * j.val + 1 ≤ p.length)]
      have hq_lt : q.length < p.length := by omega
      have hq_pos : 0 < q.length := by omega
      have hq_head : q.head? = some b0 := by
        rw [List.head?_take, ite_eq_right (by omega), hb0_h]
      have hq_last : q.getLast? = some (b j) := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hq_pos), List.getLast_eq_getElem]
        simp [q, hq_len, b]
      have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := fun r hr => by
        rw [List.getElem_take, List.getElem_take]
        exact hpadj r (by omega)
      exact not_lt_of_ge (hp_min q hq_pos (fun x hx => hpK x (List.mem_of_mem_take hx)) hq_ex
        ⟨b0, hq_head, hb0_KB, htb0⟩ ⟨b j, hq_last, hb_inKB j, hex⟩) hq_lt
    -- Triangular swap 1: replace `a_i` by `b_i` in `A`!
    have hA'_ind := M.indep_swap_of_triangular m A b a hA.2.1 hb_inj ha_inj
      (fun j => Finset.disjoint_right.mp hdisj (hb_inB j)) ha_inA
      (fun j hi => by
        have := hA.2.2 (insert (b j) A) (Finset.subset_insert _ _) (Finset.subset_univ _) hi
        exact Finset.disjoint_right.mp hdisj (hb_inB j) (this ▸ Finset.mem_insert_self _ _))
      (fun j => by
        have hEx_j : Ex (a j) (b j) := by
          dsimp only [a, b]; split_ifs with h
          · simp only [h, Nat.mul_zero]
            have : p[0]'(by omega) = b0 := by
              have := List.head?_eq_getElem? (l := p)
              rw [List.getElem?_eq_getElem (by omega), hb0_h] at this; exact Option.some.inj this.symm
            rwa [this]
          · have := hpadj (2 * j.val - 1) (by have := j.isLt; omega)
            have hidx : 2 * j.val - 1 + 1 = 2 * j.val := by omega
            simpa [hidx] using this
        rcases hEx_j with ⟨_, _, hind⟩ | ⟨hB', _, _⟩
        · exact hind
        · exact absurd hB' (Finset.disjoint_left.mp hdisj (ha_inA j)))
      (fun i j hij hind => by
        have hEx_ij : Ex (a i) (b j) := Or.inl ⟨ha_inA i, hb_inB j, hind⟩
        dsimp only [a] at hEx_ij
        split_ifs at hEx_ij with hi0
        · exact hno_t_to_b j (by omega) hEx_ij
        · exact hno_chord_p (2 * i.val - 1) (2 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
            (by omega) hEx_ij)
    -- Triangular swap 2: replace `b_j` by `a_{(j+1) mod m}` in `B`!
    let aShift : Fin m → E := fun j => a ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    have haShift_inj : Function.Injective aShift := fun i j hij => by
      have hidx := congrArg Fin.val (ha_inj hij)
      dsimp only at hidx
      have hi := i.isLt; have hj := j.isLt
      by_cases hiL : i.val + 1 = m <;> by_cases hjL : j.val + 1 = m
      · exact Fin.ext (by omega)
      · rw [hiL, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx; omega
      · rw [hjL, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; exact Fin.ext (by omega)
    have hB'_ind := M.indep_swap_of_triangular m B aShift b hB.2.1 haShift_inj hb_inj
      (fun j => Finset.disjoint_left.mp hdisj (ha_inA _)) hb_inB
      (fun j hi => by
        have := hB.2.2 (insert (aShift j) B) (Finset.subset_insert _ _) (Finset.subset_univ _) hi
        exact Finset.disjoint_left.mp hdisj (ha_inA _) (this ▸ Finset.mem_insert_self _ _))
      (fun j => by
        have hEx_j : Ex (b j) (aShift j) := by
          dsimp only [aShift, a, b]
          by_cases hlast : j.val + 1 = m
          · have hmod0 : (j.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
            simp only [hmod0, dite_true]
            have hidx : 2 * j.val = p.length - 1 := by omega
            have : p[2 * j.val]'(by have := j.isLt; omega) = bl := by simpa [hidx] using hlast_eq
            rwa [this]
          · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
            simp only [hmod, show j.val + 1 ≠ 0 by omega, dite_false]
            have := hpadj (2 * j.val) (by have := j.isLt; omega)
            have hidx : 2 * (j.val + 1) - 1 = 2 * j.val + 1 := by omega
            simpa [hidx] using this
        rcases hEx_j with ⟨hA', _, _⟩ | ⟨_, _, hind⟩
        · exact absurd hA' (Finset.disjoint_right.mp hdisj (hb_inB j))
        · exact hind)
      (fun i j hij hind => by
        have hEx_ij : Ex (b i) (aShift j) := Or.inr ⟨hb_inB i, ha_inA _, hind⟩
        dsimp only [aShift, a] at hEx_ij
        by_cases hlast : j.val + 1 = m
        · have hmod0 : (j.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
          simp only [hmod0, dite_true] at hEx_ij
          exact hno_b_to_t i (by have := j.isLt; omega) hEx_ij
        · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
          simp only [hmod, show j.val + 1 ≠ 0 by omega, dite_false] at hEx_ij
          exact hno_chord_p (2 * i.val) (2 * (j.val + 1) - 1)
            (by have := i.isLt; omega) (by have := j.isLt; omega) (by omega) hEx_ij)
    let Sa : Finset E := Finset.univ.image a
    let Sb : Finset E := Finset.univ.image b
    have haShift_img : Finset.univ.image aShift = Sa := by
      ext x; simp only [Sa, Finset.mem_image, Finset.mem_univ, true_and, aShift]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k.val = 0
        · refine ⟨⟨m - 1, by omega⟩, congrArg a (Fin.ext ?_)⟩
          change (m - 1 + 1) % m = k.val; rw [Nat.sub_add_cancel hm_pos, Nat.mod_self, hk0]
        · refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, congrArg a (Fin.ext ?_)⟩
          change (k.val - 1 + 1) % m = k.val
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.isLt]
    let A' := (A \ Sa) ∪ Sb
    let B' := (B \ Sb) ∪ Sa
    have hSa_sub : Sa ⊆ A := fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ha_inA j
    have hSb_sub : Sb ⊆ B := fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hb_inB j
    have hSa_card : Sa.card = m := by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
    have hSb_card : Sb.card = m := by rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
    have hA'_card : A'.card = A.card := by
      have hd : Disjoint (A \ Sa) Sb := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h1).1 (hSb_sub h2)
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hSa_sub, hSa_card, hSb_card]
      have := Finset.card_le_card hSa_sub; omega
    have hB'_card : B'.card = B.card := by
      have hd : Disjoint (B \ Sb) Sa := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mp h1).1 (hSa_sub h2)
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hSb_sub, hSa_card, hSb_card]
      have := Finset.card_le_card hSb_sub; omega
    have hA'_bas : M.IsBasis A' Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ A') hA'_ind.1).mpr
        (hA'_card.trans ((M.isBasis_iff_card_eq_rank hA.1 hA.2.1).mp hA))
    have hB'_bas : M.IsBasis B' Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ B') (by
        have hEqB : (B \ Sb) ∪ Finset.univ.image aShift = B' := by
          dsimp only [B']; rw [haShift_img]
        rw [← hEqB]; exact hB'_ind.1)).mpr
        (hB'_card.trans ((M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB))
    have hdisj' : Disjoint A' B' := by
      rw [Finset.disjoint_left]; intro x hxA' hxB'
      rcases Finset.mem_union.mp hxA' with h1 | h1 <;> rcases Finset.mem_union.mp hxB' with h2 | h2
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
      · exact (Finset.mem_sdiff.mp h1).2 h2
      · exact (Finset.mem_sdiff.mp h2).2 h1
      · exact Finset.disjoint_right.mp hdisj (hSb_sub h1) (hSa_sub h2)
    have hunion' : A' ∪ B' = A ∪ B := by
      ext x; simp only [A', B', Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((⟨h, _⟩ | h) | (⟨h, _⟩ | h))
        · exact Or.inl h
        · exact Or.inr (hSb_sub h)
        · exact Or.inr h
        · exact Or.inl (hSa_sub h)
      · rintro (h | h)
        · by_cases hs : x ∈ Sa; exact Or.inr (Or.inr hs); exact Or.inl (Or.inl ⟨h, hs⟩)
        · by_cases hs : x ∈ Sb; exact Or.inl (Or.inr hs); exact Or.inr (Or.inl ⟨h, hs⟩)
    -- `Sa ∩ W = Sa.erase t` (size `m - 1`) while `Sb ∩ W = Sb` (size `m`)!
    have hSaW : Sa ∩ W = Sa.erase t := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxW⟩; exact ⟨fun h => ht_notW (h ▸ hxW), hx⟩
      · rintro ⟨hne, hx⟩
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hj0 : j.val = 0
        · exfalso; apply hne; dsimp only [a]; rw [dite_eq_left hj0]
        · exact ⟨hx, hK_sub_W (ha_inK_pos j (by omega))⟩
    have hSbW : Sb ∩ W = Sb := Finset.inter_eq_left.mpr fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hK_sub_W (hb_inK j)
    have ht_in_Sa : t ∈ Sa := Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, by simp [a]⟩
    have hAW_inc : (A' ∩ W).card = (A ∩ W).card + 1 := by
      have hd : Disjoint ((A \ Sa) ∩ W) (Sb ∩ W) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1
          (hSb_sub (Finset.mem_inter.mp h2).1)
      have hEq : A' ∩ W = ((A \ Sa) ∩ W) ∪ (Sb ∩ W) := Finset.union_inter_distrib_right _ _ _
      have hsplitA : ((A \ Sa) ∩ W).card + (Sa ∩ W).card = (A ∩ W).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨by rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2⟩; exact ⟨hSa_sub h1, h2⟩,
               fun ⟨h1, h2⟩ => by by_cases hs : x ∈ Sa; exact Or.inr ⟨hs, h2⟩; exact Or.inl ⟨⟨h1, hs⟩, h2⟩⟩
      rw [hEq, Finset.card_union_of_disjoint hd, hSbW, hSb_card]
      rw [hSaW] at hsplitA
      have := Finset.card_erase_add_one ht_in_Sa
      omega
    have hBW_dec : (B' ∩ W).card + 1 = (B ∩ W).card := by
      have hd : Disjoint ((B \ Sb) ∩ W) (Sa ∩ W) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1
          (hSa_sub (Finset.mem_inter.mp h2).1)
      have hEq : B' ∩ W = ((B \ Sb) ∩ W) ∪ (Sa ∩ W) := Finset.union_inter_distrib_right _ _ _
      have hsplitB : ((B \ Sb) ∩ W).card + (Sb ∩ W).card = (B ∩ W).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨by rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2⟩; exact ⟨hSb_sub h1, h2⟩,
               fun ⟨h1, h2⟩ => by by_cases hs : x ∈ Sb; exact Or.inr ⟨hs, h2⟩; exact Or.inl ⟨⟨h1, hs⟩, h2⟩⟩
      rw [hEq, Finset.card_union_of_disjoint hd, hSaW]
      rw [hSbW, hSb_card] at hsplitB
      have := Finset.card_erase_add_one ht_in_Sa
      omega
    exact ⟨A', B', hA'_bas, hB'_bas, hdisj', hunion', hAW_inc, hBW_dec⟩
  -- Strong induction on `|(A ∩ W).card - (B ∩ W).card|`.
  suffices hind : ∀ (g : ℕ) (A B : Finset E),
      M.IsBasis A Finset.univ → M.IsBasis B Finset.univ → Disjoint A B →
      ((A ∩ W).card - (B ∩ W).card) + ((B ∩ W).card - (A ∩ W).card) = g →
      ∃ A' B' : Finset E,
        M.IsBasis A' Finset.univ ∧ M.IsBasis B' Finset.univ ∧
        Disjoint A' B' ∧ A' ∪ B' = A ∪ B ∧
        (A' ∩ W).card ≤ (B' ∩ W).card + 1 ∧
        (B' ∩ W).card ≤ (A' ∩ W).card + 1 from
    hind _ A B hA hB hdisj rfl
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro A B hA hB hdisj hg
    by_cases h1 : (A ∩ W).card + 2 ≤ (B ∩ W).card
    · obtain ⟨A', B', hA', hB', hd', hu', hinc, hdec⟩ := hstep A B hA hB hdisj h1
      obtain ⟨A'', B'', hA'', hB'', hd'', hu'', hl1, hl2⟩ :=
        ih _ (by omega) A' B' hA' hB' hd' rfl
      exact ⟨A'', B'', hA'', hB'', hd'', hu''.trans hu', hl1, hl2⟩
    · by_cases h2 : (B ∩ W).card + 2 ≤ (A ∩ W).card
      · obtain ⟨B', A', hB', hA', hd', hu', hinc, hdec⟩ := hstep B A hB hA hdisj.symm h2
        obtain ⟨A'', B'', hA'', hB'', hd'', hu'', hl1, hl2⟩ :=
          ih _ (by omega) A' B' hA' hB' hd'.symm rfl
        exact ⟨A'', B'', hA'', hB'', hd'', by rw [hu'', Finset.union_comm A' B', hu', Finset.union_comm B A], hl1, hl2⟩
      · exact ⟨A, B, hA, hB, hdisj, rfl, by omega, by omega⟩

/-- **Signed Integral Flow Routing on Spanning Forests:**
On any finite loopless directed multigraph `G`, any integer demand `d : V → ℤ` summing to `0` on
every undirected connected component of `G` is the divergence `CutFlow.div G y` of a signed
integral flow `y : A → ℤ`. -/
theorem exists_signed_int_flow_of_comp_sum_zero [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (d : V → ℤ)
    (hzero : ∀ K ∈ undirComps G Finset.univ, ∑ v ∈ K, d v = 0) :
    ∃ y : A → ℤ, ∀ v : V, div G y v = d v := by
  suffices h : ∀ (n : ℕ) (S : Finset V) (d : V → ℤ), S.card = n →
      (∀ K ∈ undirComps G Finset.univ, ∑ v ∈ K, d v = 0) →
      (∀ v : V, v ∉ S → d v = 0) →
      (∀ u ∈ S, ∀ v ∈ S, UndirReach G Finset.univ u v →
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ UndirAdj G Finset.univ x y) u v) →
      ∃ y : A → ℤ, ∀ v : V, div G y v = d v by
    exact h (Fintype.card V) Finset.univ d Finset.card_univ hzero
      (fun _ hv => absurd (Finset.mem_univ _) hv)
      (fun u _ v _ hr => by
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact (ih (Finset.mem_univ _)).tail ⟨Finset.mem_univ _, Finset.mem_univ _, hs⟩)
  intro n
  induction n with
  | zero =>
    intro S d hS _ hout _
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    subst hemp
    refine ⟨fun _ => 0, fun v => ?_⟩
    simp [div, hout v (Finset.notMem_empty v)]
  | succ m ih =>
    intro S d hS hzero hout hconnS
    -- Pick any `v ∈ S`. If `v` has no neighbor in `S`, then `d v = 0` and delete `v`.
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let ReachS : V → V → Prop :=
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ UndirAdj G Finset.univ x y)
    let nbrs : V → Finset V := fun u => S.filter (UndirAdj G Finset.univ u)
    by_cases hiso : ∃ v ∈ S, nbrs v = ∅
    · obtain ⟨v, hvS, hvno⟩ := hiso
      -- Check `∑ u ∈ undirComp G univ v, d u = 0` where all `u ≠ v` have `u ∉ S` so `d u = 0`.
      have hdv0 : d v = 0 := by
        have hsum := hzero (undirComp G Finset.univ v)
          (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        have hEq : ∑ u ∈ undirComp G Finset.univ v, d u = d v := by
          refine Finset.sum_eq_single v (fun u hu hne => ?_) (fun h => absurd (self_mem_undirComp G _ v) h)
          by_cases huS : u ∈ S
          · exfalso
            have hrs := hconnS v hvS u huS (mem_undirComp.mp hu)
            have hstay : ∀ x y, ReachS x y → x = v → y = v := fun x y h => by
              induction h with
              | refl => exact id
              | tail _ hs ih =>
                intro hx; have hxv := ih hx; subst hxv
                exact absurd (show _ ∈ nbrs _ → False from fun hm => by rw [hvno] at hm; exact Finset.notMem_empty _ hm) (fun f => f (Finset.mem_filter.mpr ⟨hs.2.1, hs.2.2⟩))
            exact hne (hstay v u hrs rfl)
          · exact hout u huS
        linarith
      have hcard' : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hS]; rfl
      refine ih (S.erase v) d hcard' hzero (fun u hu => ?_) (fun u hu w hw hr => ?_)
      · by_cases huv : u = v; exact huv ▸ hdv0; exact hout u (fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩))
      · have hstay : ∀ x y, ReachS x y → x ≠ v → y ≠ v →
            Relation.ReflTransGen (fun a b => a ∈ S.erase v ∧ b ∈ S.erase v ∧ UndirAdj G Finset.univ a b) x y := by
          intro x y h
          induction h with
          | refl => intro _ _; exact Relation.ReflTransGen.refl
          | @tail a b hab hstep ih' =>
            intro hxv hbv
            have hav : a ≠ v := fun h => by
              subst h
              exact absurd (Finset.mem_filter.mpr ⟨hstep.2.1, hstep.2.2⟩) (show _ ∉ nbrs _ from by rw [hvno]; simp)
            exact (ih' hxv hav).tail ⟨Finset.mem_erase.mpr ⟨hav, hstep.1⟩,
              Finset.mem_erase.mpr ⟨hbv, hstep.2.1⟩, hstep.2.2⟩
        exact hstay u w (hconnS u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hr)
          (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hw)
    · -- Non-isolated: take a vertex `v ∈ compS(v₀)` maximizing shortest-path distance from `v₀` in `S`!
      push Not at hiso
      let compS : Finset V := S.filter (ReachS v₀)
      have hpath_ex : ∀ u ∈ compS, ∃ k : ℕ, ∃ l : List V, l.length = k + 1 ∧ l.head? = some v₀ ∧ l.getLast? = some u ∧
          (∀ x ∈ l, x ∈ S) ∧ ∀ i (hi : i + 1 < l.length), UndirAdj G Finset.univ (l[i]'(by omega)) (l[i + 1]'hi) := by
        intro u hu
        have hr := (Finset.mem_filter.mp hu).2
        induction hr with
        | refl => exact ⟨0, [v₀], rfl, rfl, rfl, fun x hx => by simp at hx; rwa [hx], fun _ h => by simp at h⟩
        | @tail x y hux hstep ih' =>
          obtain ⟨k, l, hl, hh, hlt, hS', hadj⟩ := ih' (Finset.mem_filter.mpr ⟨hstep.1, hux⟩)
          refine ⟨k + 1, l ++ [y], by simp [hl], ?_, by simp,
            fun z hz => by
              rcases List.mem_append.mp hz with h | h
              · exact hS' z h
              · simp at h; rw [h]; exact hstep.2.1, ?_⟩
          · rw [List.head?_append_of_ne_nil l (List.ne_nil_of_length_pos (by omega)), hh]
          · intro i hi; rw [List.length_append, List.length_singleton] at hi
            by_cases h1 : i + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hadj i h1
            · have hlast : l[i]'(by omega) = x := by
                have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
                have h1' : l.getLast? = some (l[l.length - 1]'(by omega)) := by
                  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
                rw [hlt] at h1'; have := Option.some.inj h1'
                have hidx : i = l.length - 1 := by omega
                simp [hidx, this]
              rw [List.getElem_append_left (by omega), hlast, List.getElem_append_right (by omega)]
              simp only [show i + 1 - l.length = 0 by omega, List.getElem_singleton]
              exact hstep.2.2
      let dist : V → ℕ := fun u =>
        if hu : u ∈ compS then
          @Nat.find (fun k => ∃ l : List V, l.length = k + 1 ∧ l.head? = some v₀ ∧ l.getLast? = some u ∧
            (∀ x ∈ l, x ∈ S) ∧ ∀ i (hi : i + 1 < l.length), UndirAdj G Finset.univ (l[i]'(by omega)) (l[i + 1]'hi))
            (Classical.decPred _) (hpath_ex u hu)
        else 0
      obtain ⟨v, hv_comp, hv_max⟩ := compS.exists_max_image dist
        ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, Relation.ReflTransGen.refl⟩⟩
      have hvS : v ∈ S := (Finset.mem_filter.mp hv_comp).1
      -- `v` has a neighbor `p ∈ compS` with `dist p < dist v` (so `v ≠ v₀` since `v` is non-isolated!).
      have hv_ne_v0 : v ≠ v₀ := fun heq => by
        subst heq
        obtain ⟨w, hw⟩ := hiso v hvS
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        have hw_comp : w ∈ compS := Finset.mem_filter.mpr ⟨hwS, Relation.ReflTransGen.single ⟨hvS, hwS, hadj⟩⟩
        have hdv0 : dist v = 0 := by
          dsimp only [dist]; rw [dite_eq_left hv_comp]
          exact Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) _ 0
            ⟨[v], rfl, rfl, rfl, fun x hx => by simp at hx; rwa [hx], fun _ h => by simp at h⟩)
        have hdw_pos : 0 < dist w := by
          dsimp only [dist]; rw [dite_eq_left hw_comp]
          by_contra h0; push Not at h0
          have hspec := @Nat.find_spec _ (Classical.decPred _) (hpath_ex w hw_comp)
          have hlen1 : @Nat.find _ (Classical.decPred _) _ = 0 := Nat.eq_zero_of_le_zero h0
          obtain ⟨l, hl, hh, hlt, _, _⟩ := hspec
          rw [hlen1] at hl
          cases l with
          | nil => simp at hl
          | cons x xs =>
            cases xs with
            | nil =>
              simp at hh hlt
              have hvw : v = w := hh.symm.trans hlt
              rcases hadj with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact G.loopless e (h1.trans (hvw.trans h2.symm))
              · exact G.loopless e (h1.trans (hvw.symm.trans h2.symm))
            | cons _ _ => simp at hl
        have := hv_max w hw_comp; omega
      -- Extract parent `par ∈ compS` and connecting edge `e : A` between `par` and `v`.
      have hex_par : ∃ par ∈ compS, par ≠ v ∧ UndirAdj G Finset.univ par v := by
        have hv_hr := (Finset.mem_filter.mp hv_comp).2
        cases hv_hr with
        | refl => exact absurd rfl hv_ne_v0
        | @tail x _ hux hstep =>
          exact ⟨x, Finset.mem_filter.mpr ⟨hstep.1, hux⟩,
            fun heq => by rcases hstep.2.2 with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact G.loopless e (by rw [h1, h2, heq]),
            hstep.2.2⟩
      obtain ⟨par, hpar_comp, hpar_ne, e, _, he_dir⟩ := hex_par
      have hparS : par ∈ S := (Finset.mem_filter.mp hpar_comp).1
      -- Actually route `d v` along `e` from `v` to `par` by updating `d` at `v ↦ 0` and `par ↦ d par + d v`!
      let d' : V → ℤ := fun u => if u = v then 0 else if u = par then d par + d v else d u
      let ye : ℤ := if G.src e = v then d v else -d v
      have hdiv_e : ∀ u : V, div G (fun a => if a = e then ye else 0) u =
          if u = v then d v else if u = par then -d v else 0 := by
        intro u
        rcases he_dir with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · have hye : ye = -d v := by simp [ye, hs, hpar_ne]
          simp only [div, hye, outArcs_singleton, inArcs_singleton, Finset.sum_ite_eq',
            Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hu1 : u = v
          · subst hu1; simp [hs, ht, hpar_ne]
          · by_cases hu2 : u = par
            · subst hu2; simp [hs, ht, hpar_ne, hpar_ne.symm]
            · simp [hs, ht, hu1, hu2, Ne.symm hu1, Ne.symm hu2]
        · have hye : ye = d v := by simp [ye, hs]
          simp only [div, hye, outArcs_singleton, inArcs_singleton, Finset.sum_ite_eq',
            Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hu1 : u = v
          · subst hu1; simp [hs, ht, hpar_ne]
          · by_cases hu2 : u = par
            · subst hu2; simp [hs, ht, hpar_ne, hpar_ne.symm]
            · simp [hs, ht, hu1, hu2, Ne.symm hu1, Ne.symm hu2]
      have hzero' : ∀ K ∈ undirComps G Finset.univ, ∑ u ∈ K, d' u = 0 := fun K hK => by
        have hsumK : ∑ u ∈ K, d' u = ∑ u ∈ K, d u := by
          have hpair : v ∈ K ↔ par ∈ K := by
            rcases Finset.mem_image.mp hK with ⟨r, _, rfl⟩
            simp only [mem_undirComp]
            exact ⟨fun h => h.trans (Relation.ReflTransGen.single (undirAdj_symm ⟨e, Finset.mem_univ e, he_dir⟩)),
                   fun h => h.trans (Relation.ReflTransGen.single ⟨e, Finset.mem_univ e, he_dir⟩)⟩
          by_cases hvK : v ∈ K
          · have hpK : par ∈ K := hpair.mp hvK
            have hdiff : ∑ u ∈ K, (d' u - d u) = 0 := by
              have hterm : ∀ u ∈ K, d' u - d u = (if u = par then d v else 0) - (if u = v then d v else 0) := by
                intro u _; dsimp only [d']; by_cases h1 : u = v
                · subst h1; simp [hpar_ne.symm]
                · by_cases h2 : u = par
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
              simp [hvK, hpK]
            rw [Finset.sum_sub_distrib] at hdiff; linarith
          · have hpK : par ∉ K := mt hpair.mpr hvK
            exact Finset.sum_congr rfl fun u hu => by
              have h1 : u ≠ v := fun h => hvK (h ▸ hu)
              have h2 : u ≠ par := fun h => hpK (h ▸ hu)
              simp [d', h1, h2]
        rw [hsumK, hzero K hK]
      --WAIT: to guarantee `S.erase v` stays connected, delete `v` ONLY using the distance-maximizer parent property!
      -- Every vertex `w ∈ compS` with `w ≠ v` has a shortest path from `v₀` of length `≤ dist v`,
      -- and `v` can only appear as the LAST vertex of a shortest path — never strictly before the end!
      have hconn' : ∀ u ∈ S.erase v, ∀ w ∈ S.erase v, UndirReach G Finset.univ u w →
          Relation.ReflTransGen (fun x y => x ∈ S.erase v ∧ y ∈ S.erase v ∧ UndirAdj G Finset.univ x y) u w := by
        -- Prove any `u ∈ compS \ {v}` reaches `v₀` in `S.erase v`!
        let ReachEr : V → V → Prop :=
          Relation.ReflTransGen (fun x y => x ∈ S.erase v ∧ y ∈ S.erase v ∧ UndirAdj G Finset.univ x y)
        have hto_v0 : ∀ u ∈ compS, u ≠ v → ReachEr u v₀ := by
          intro u hu huv
          have hpl := hpath_ex u hu
          let du := @Nat.find _ (Classical.decPred _) hpl
          obtain ⟨l, hl, hh, hlt, hlS, hladj⟩ := @Nat.find_spec _ (Classical.decPred _) hpl
          have hdu_eq : dist u = du := by dsimp only [dist, du]; rw [dite_eq_left hu]
          have hno_v : ∀ i : ℕ, (hi : i < l.length) → l[i]'hi ≠ v := by
            intro i hi heq
            have hprefix_dist : dist v ≤ i := by
              dsimp only [dist]; rw [dite_eq_left hv_comp]
              refine @Nat.find_min' _ (Classical.decPred _) _ i ⟨l.take (i + 1),
                by simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length)],
                by rw [List.head?_take, ite_eq_right (by omega), hh],
                by rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
                       List.getLast_eq_getElem]; simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length), heq],
                fun z hz => hlS z (List.mem_of_mem_take hz),
                fun r hr => by
                  rw [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length)] at hr
                  rw [List.getElem_take, List.getElem_take]; exact hladj r (by omega)⟩
            have hlt_len : i < du := by
              by_contra hge
              have heqi : i = l.length - 1 := by omega
              have hlast_eq : l[l.length - 1]'(by omega) = u := by
                have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
                have h1' : l.getLast? = some (l[l.length - 1]'(by omega)) := by
                  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
                rw [hlt] at h1'; exact Option.some.inj h1'.symm
              have heqi' : l[l.length - 1]'(by omega) = l[i]'hi := by congr 1; exact heqi.symm
              exact huv (hlast_eq.symm.trans (heqi'.trans heq))
            have := hv_max u hu; omega
          have hwalk : ∀ i : ℕ, (hi : i < l.length) → ReachEr (l[i]'hi) v₀ := by
            intro i; induction i with
            | zero =>
              intro hi
              have : l[0]'hi = v₀ := by
                have := List.head?_eq_getElem? (l := l); rw [List.getElem?_eq_getElem hi, hh] at this
                exact Option.some.inj this.symm
              rw [this]
            | succ i ih' =>
              intro hi
              exact (Relation.ReflTransGen.single
                ⟨Finset.mem_erase.mpr ⟨hno_v (i + 1) hi, hlS _ (List.getElem_mem hi)⟩,
                 Finset.mem_erase.mpr ⟨hno_v i (by omega), hlS _ (List.getElem_mem (by omega))⟩,
                 undirAdj_symm (hladj i hi)⟩).trans (ih' (by omega))
          have hlast_u : l[l.length - 1]'(by omega) = u := by
            have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
            have h1' : l.getLast? = some (l[l.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
            rw [hlt] at h1'; exact Option.some.inj h1'.symm
          exact hlast_u ▸ hwalk (l.length - 1) (by omega)
        -- If `u ∈ compS`, then `w ∈ compS` (since `UndirReach` in `S` stays in `compS`), so both reach `v₀`!
        -- Wait: what if `u, w ∉ compS`? Then ANY path in `S` between `u, w` NEVER hits `v ∈ compS`!
        intro u hu w hw hr
        have huS := Finset.mem_of_mem_erase hu; have hwS := Finset.mem_of_mem_erase hw
        have huv := Finset.ne_of_mem_erase hu; have hwv := Finset.ne_of_mem_erase hw
        have hsym_er : ∀ x y, ReachEr x y → ReachEr y x := fun x y hr' => by
          induction hr' with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih' => exact (Relation.ReflTransGen.single ⟨hs.2.1, hs.1, undirAdj_symm hs.2.2⟩).trans ih'
        by_cases huc : u ∈ compS
        · have hwc : w ∈ compS :=
            Finset.mem_filter.mpr ⟨hwS, (Finset.mem_filter.mp huc).2.trans (hconnS u huS w hwS hr)⟩
          exact (hto_v0 u huc huv).trans (hsym_er w v₀ (hto_v0 w hwc hwv))
        · have hrs := hconnS u huS w hwS hr
          have hno_in_comp : ∀ x y, ReachS x y → x ∉ compS → y ∉ compS := fun x y h => by
            induction h with
            | refl => exact id
            | tail _ hs ih' =>
              intro hx hyc
              apply ih' hx
              exact Finset.mem_filter.mpr ⟨hs.1, (Finset.mem_filter.mp hyc).2.tail ⟨hs.2.1, hs.1, undirAdj_symm hs.2.2⟩⟩
          have hstay : ∀ x y, ReachS x y → x ∉ compS → ReachEr x y := fun x y h => by
            induction h with
            | refl => intro _; exact Relation.ReflTransGen.refl
            | @tail a b hab hs ih' =>
              intro hx
              have ha_nc := hno_in_comp x a hab hx
              have hb_nc := hno_in_comp x b (hab.tail hs) hx
              exact (ih' hx).tail ⟨Finset.mem_erase.mpr ⟨fun h => ha_nc (h ▸ hv_comp), hs.1⟩,
                Finset.mem_erase.mpr ⟨fun h => hb_nc (h ▸ hv_comp), hs.2.1⟩, hs.2.2⟩
          exact hstay u w hrs huc
      have hcard' : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hS]; rfl
      obtain ⟨y', hy'⟩ := ih (S.erase v) d' hcard' hzero' (fun u hu => by
        by_cases huv : u = v; simp [d', huv]
        have hu_notS : u ∉ S := fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩)
        have hup : u ≠ par := fun h => hu_notS (h ▸ hparS)
        simp [d', huv, hup, hout u hu_notS]) hconn'
      refine ⟨fun a => y' a + (if a = e then ye else 0), fun u => ?_⟩
      rw [div_add, hy' u, hdiv_e u]
      dsimp only [d']
      by_cases hu1 : u = v
      · subst hu1; simp
      · by_cases hu2 : u = par
        · subst hu2; simp [hu1]
        · simp [hu1, hu2]

end CrossingBaseAndRebalancing

/-! ## Section 7: Weighted Polymatroid Intersection, Weight-Splitting Duality, & All-`j` Crossing-Base Integer Decomposition -/

section WeightedPolymatroidAndAllJDecomp

open scoped BigOperators Classical Matrix
open DATG.Core.CutFlow
open DATG.Core.TotalUnimodularity
open DATG.Core.LucchesiYounger

/-! ### Weighted Edmonds Polymatroid Intersection Theorem (Real Objectives & Integer Box Bounds) -/

section WeightedPolymatroidIntersection

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Weighted Box-Constrained Polymatroid Intersection Theorem (General Integer Box):**
For any two integer polymatroids `f₁, f₂ : Polymatroid E`, any integer box bounds `l, u : E → ℤ`,
and any real linear objective `c : E → ℝ`, whenever the box-constrained real intersection
`{y | l ≤ y ≤ u ∧ ∀ S, ∑ e ∈ S, y e ≤ f₁(S) ∧ ∀ S, ∑ e ∈ S, y e ≤ f₂(S)}` is nonempty, the
maximum of `∑ e, c e * y e` is attained at an **integral** vector `x : E → ℤ`.
Proved via `LucchesiYounger.edmonds_giles_submodular_flow_int_min` on the bipartite digraph
`L(e) → R(e)` augmented with an isolated marker vertex `none`. -/
theorem edmonds_weighted_polymatroid_intersection_int_box
    (f₁ f₂ : Polymatroid E) (l u : E → ℤ) (c : E → ℝ)
    (hne : ∃ y : E → ℝ,
      (∀ e : E, (l e : ℝ) ≤ y e ∧ y e ≤ (u e : ℝ)) ∧
      (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₁.rank S : ℝ)) ∧
      (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₂.rank S : ℝ))) :
    ∃ x : E → ℤ,
      (∀ e : E, l e ≤ x e ∧ x e ≤ u e) ∧
      (∀ S : Finset E, ∑ e ∈ S, x e ≤ (f₁.rank S : ℤ)) ∧
      (∀ S : Finset E, ∑ e ∈ S, x e ≤ (f₂.rank S : ℤ)) ∧
      ∀ y : E → ℝ,
        (∀ e : E, (l e : ℝ) ≤ y e ∧ y e ≤ (u e : ℝ)) →
        (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₁.rank S : ℝ)) →
        (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₂.rank S : ℝ)) →
        ∑ e : E, c e * y e ≤ ∑ e : E, c e * (x e : ℝ) := by
  let V := Option (E ⊕ E)
  let D : MultiDigraph V E :=
    { src := fun e => some (Sum.inl e)
      tgt := fun e => some (Sum.inr e)
      loopless := fun _ h => by cases h }
  let Lset : Finset E → Finset V := fun S => S.image fun e => some (Sum.inl e)
  let Rset : Finset E → Finset V := fun T => Finset.univ \ (T.image fun e => some (Sum.inr e))
  let ℱ₁ : Finset (Finset V) := Finset.univ.image Lset
  let ℱ₂ : Finset (Finset V) := Finset.univ.image Rset
  let ℱ : Finset (Finset V) := ℱ₁ ∪ ℱ₂
  let f : Finset V → ℤ := fun U =>
    if (none : V) ∈ U then
      (f₂.rank (Finset.univ.filter fun e : E => (some (Sum.inr e) : V) ∉ U) : ℤ)
    else
      (f₁.rank (Finset.univ.filter fun e : E => (some (Sum.inl e) : V) ∈ U) : ℤ)
  have hL_none : ∀ S : Finset E, (none : V) ∉ Lset S := by
    intro S h; rcases Finset.mem_image.mp h with ⟨_, _, h0⟩; cases h0
  have hR_none : ∀ T : Finset E, (none : V) ∈ Rset T := by
    intro T; simp only [Rset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    rintro ⟨_, _, h0⟩; cases h0
  have hL_sub_R : ∀ S T : Finset E, Lset S ⊆ Rset T := by
    intro S T v hv
    rcases Finset.mem_image.mp hv with ⟨e, _, rfl⟩
    simp only [Rset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    rintro ⟨_, _, h0⟩; cases h0
  have hL_inter : ∀ S₁ S₂ : Finset E, Lset S₁ ∩ Lset S₂ = Lset (S₁ ∩ S₂) := by
    intro S₁ S₂; ext v; simp only [Lset, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨e₁, h1, rfl⟩, ⟨e₂, h2, h12⟩⟩
      cases h12; exact ⟨e₁, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨e, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨e, h1, rfl⟩, ⟨e, h2, rfl⟩⟩
  have hL_union : ∀ S₁ S₂ : Finset E, Lset S₁ ∪ Lset S₂ = Lset (S₁ ∪ S₂) := by
    intro S₁ S₂; ext v; simp only [Lset, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨e, h, rfl⟩ | ⟨e, h, rfl⟩)
      · exact ⟨e, Or.inl h, rfl⟩
      · exact ⟨e, Or.inr h, rfl⟩
    · rintro ⟨e, h1 | h2, rfl⟩
      · exact Or.inl ⟨e, h1, rfl⟩
      · exact Or.inr ⟨e, h2, rfl⟩
  have hR_inter : ∀ T₁ T₂ : Finset E, Rset T₁ ∩ Rset T₂ = Rset (T₁ ∪ T₂) := by
    intro T₁ T₂; ext v
    simp only [Rset, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ ⟨e, he1 | he2, hev⟩
      · exact h1 ⟨e, he1, hev⟩
      · exact h2 ⟨e, he2, hev⟩
    · intro h
      exact ⟨fun ⟨e, he, hev⟩ => h ⟨e, Or.inl he, hev⟩,
             fun ⟨e, he, hev⟩ => h ⟨e, Or.inr he, hev⟩⟩
  have hR_union : ∀ T₁ T₂ : Finset E, Rset T₁ ∪ Rset T₂ = Rset (T₁ ∩ T₂) := by
    intro T₁ T₂; ext v
    simp only [Rset, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro (h1 | h2) ⟨e, ⟨he1, he2⟩, hev⟩
      · exact h1 ⟨e, he1, hev⟩
      · exact h2 ⟨e, he2, hev⟩
    · intro h
      by_cases h1 : ∃ e ∈ T₁, (some (Sum.inr e) : V) = v
      · rcases h1 with ⟨e, he1, rfl⟩
        exact Or.inr fun ⟨e', he2, heq⟩ => by cases heq; exact h ⟨e, ⟨he1, he2⟩, rfl⟩
      · exact Or.inl h1
  have hf_L : ∀ S : Finset E, f (Lset S) = (f₁.rank S : ℤ) := by
    intro S
    have hfilt : Finset.univ.filter (fun e : E => (some (Sum.inl e) : V) ∈ Lset S) = S := by
      ext e; simp [Lset]
    simp [f, hL_none S, hfilt]
  have hf_R : ∀ T : Finset E, f (Rset T) = (f₂.rank T : ℤ) := by
    intro T
    have hfilt : Finset.univ.filter (fun e : E => (some (Sum.inr e) : V) ∉ Rset T) = T := by
      ext e; simp [Rset]
    simp [f, hR_none T, hfilt]
  have hℱ_cross : IsCrossingFamily ℱ := by
    intro U hU W hW hcross
    rcases Finset.mem_union.mp hU with hU1 | hU2 <;> rcases Finset.mem_union.mp hW with hW1 | hW2
    · rcases Finset.mem_image.mp hU1 with ⟨S₁, _, rfl⟩
      rcases Finset.mem_image.mp hW1 with ⟨S₂, _, rfl⟩
      rw [hL_inter, hL_union]
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
             Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    · rcases Finset.mem_image.mp hU1 with ⟨S, _, rfl⟩
      rcases Finset.mem_image.mp hW2 with ⟨T, _, rfl⟩
      exact (hcross.2.2.1 (hL_sub_R S T)).elim
    · rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
      rcases Finset.mem_image.mp hW1 with ⟨S, _, rfl⟩
      exact (hcross.2.2.2 (hL_sub_R S T)).elim
    · rcases Finset.mem_image.mp hU2 with ⟨T₁, _, rfl⟩
      rcases Finset.mem_image.mp hW2 with ⟨T₂, _, rfl⟩
      rw [hR_inter, hR_union]
      exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
             Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hf_submod : IsCrossingSubmodular ℱ f := by
    intro U hU W hW hcross
    rcases Finset.mem_union.mp hU with hU1 | hU2 <;> rcases Finset.mem_union.mp hW with hW1 | hW2
    · rcases Finset.mem_image.mp hU1 with ⟨S₁, _, rfl⟩
      rcases Finset.mem_image.mp hW1 with ⟨S₂, _, rfl⟩
      rw [hL_inter, hL_union, hf_L, hf_L, hf_L, hf_L]
      exact_mod_cast f₁.rank_submodular S₁ S₂
    · rcases Finset.mem_image.mp hU1 with ⟨S, _, rfl⟩
      rcases Finset.mem_image.mp hW2 with ⟨T, _, rfl⟩
      exact (hcross.2.2.1 (hL_sub_R S T)).elim
    · rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
      rcases Finset.mem_image.mp hW1 with ⟨S, _, rfl⟩
      exact (hcross.2.2.2 (hL_sub_R S T)).elim
    · rcases Finset.mem_image.mp hU2 with ⟨T₁, _, rfl⟩
      rcases Finset.mem_image.mp hW2 with ⟨T₂, _, rfl⟩
      rw [hR_inter, hR_union, hf_R, hf_R, hf_R, hf_R, add_comm]
      exact_mod_cast f₂.rank_submodular T₁ T₂
  -- Compute vertex divergences of `D`: `div D y (L e) = y e`, `div D y (R e) = -y e`, `div D y none = 0`.
  have hdiv_L : ∀ (y : E → ℝ) (e : E), CutFlow.div D y (some (Sum.inl e)) = y e := by
    intro y e
    have hout : outArcs D {some (Sum.inl e)} = {e} := by
      ext a; simp [D, V, mem_outArcs]
    have hin : inArcs D {some (Sum.inl e)} = ∅ := by
      ext a; simp [D, V, mem_inArcs]
    simp [CutFlow.div, hout, hin]
  have hdiv_R : ∀ (y : E → ℝ) (e : E), CutFlow.div D y (some (Sum.inr e)) = -y e := by
    intro y e
    have hout : outArcs D {some (Sum.inr e)} = ∅ := by
      ext a; simp [D, V, mem_outArcs]
    have hin : inArcs D {some (Sum.inr e)} = {e} := by
      ext a; simp [D, V, mem_inArcs]
    simp [CutFlow.div, hout, hin]
  have hdiv_none : ∀ y : E → ℝ, CutFlow.div D y none = 0 := by
    intro y
    have hout : outArcs D {none} = ∅ := by ext a; simp [D, V, mem_outArcs]
    have hin : inArcs D {none} = ∅ := by ext a; simp [D, V, mem_inArcs]
    simp [CutFlow.div, hout, hin]
  have hsum_L : ∀ (y : E → ℝ) (S : Finset E),
      ∑ v ∈ Lset S, CutFlow.div D y v = ∑ e ∈ S, y e := by
    intro y S
    rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
    exact Finset.sum_congr rfl fun e _ => hdiv_L y e
  have hsum_R : ∀ (y : E → ℝ) (T : Finset E),
      ∑ v ∈ Rset T, CutFlow.div D y v = ∑ e ∈ T, y e := by
    intro y T
    have htot : ∑ v : V, CutFlow.div D y v = 0 := by
      change ∑ v : Option (E ⊕ E), CutFlow.div D y v = 0
      rw [Fintype.sum_option, Fintype.sum_sum_type, hdiv_none]
      simp_rw [hdiv_L, hdiv_R, Finset.sum_neg_distrib]
      ring
    have hsplit : (∑ v ∈ Rset T, CutFlow.div D y v) +
        (∑ v ∈ T.image (fun e : E => (some (Sum.inr e) : V)), CutFlow.div D y v) =
        ∑ v : V, CutFlow.div D y v := by
      rw [← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    have hRimg : ∑ v ∈ T.image (fun e : E => (some (Sum.inr e) : V)), CutFlow.div D y v =
        -(∑ e ∈ T, y e) := by
      rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => hdiv_R y e
    linarith
  -- Identify `SubmodularFlowPoly D ℱ f l u` with the box-constrained polymatroid intersection.
  have hmem_iff : ∀ y : E → ℝ,
      y ∈ SubmodularFlowPoly D ℱ f l u ↔
        (∀ e : E, (l e : ℝ) ≤ y e ∧ y e ≤ (u e : ℝ)) ∧
        (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₁.rank S : ℝ)) ∧
        (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₂.rank S : ℝ)) := by
    intro y
    constructor
    · rintro ⟨hbox, hsub⟩
      refine ⟨hbox, fun S => ?_, fun T => ?_⟩
      · have h := hsub (Lset S) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ S)))
        rwa [hsum_L, hf_L, Int.cast_natCast] at h
      · have h := hsub (Rset T) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ T)))
        rwa [hsum_R, hf_R, Int.cast_natCast] at h
    · rintro ⟨hbox, h1, h2⟩
      refine ⟨hbox, fun U hU => ?_⟩
      rcases Finset.mem_union.mp hU with hU1 | hU2
      · rcases Finset.mem_image.mp hU1 with ⟨S, _, rfl⟩
        rw [hsum_L, hf_L, Int.cast_natCast]; exact h1 S
      · rcases Finset.mem_image.mp hU2 with ⟨T, _, rfl⟩
        rw [hsum_R, hf_R, Int.cast_natCast]; exact h2 T
  obtain ⟨y₀, hy₀⟩ := hne
  have hne_sf : (SubmodularFlowPoly D ℱ f l u).Nonempty := ⟨y₀, (hmem_iff y₀).mpr hy₀⟩
  obtain ⟨x, hx_mem, hx_min⟩ :=
    edmonds_giles_submodular_flow_int_min D ℱ hℱ_cross f hf_submod l u (fun e => -c e) hne_sf
  obtain ⟨hx_box, hx₁, hx₂⟩ := (hmem_iff (fun e => (x e : ℝ))).mp hx_mem
  refine ⟨x, fun e => ⟨by exact_mod_cast (hx_box e).1, by exact_mod_cast (hx_box e).2⟩,
    fun S => by exact_mod_cast hx₁ S, fun S => by exact_mod_cast hx₂ S,
    fun y hbox hy1 hy2 => ?_⟩
  have hle := hx_min y ((hmem_iff y).mpr ⟨hbox, hy1, hy2⟩)
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hle
  exact hle

/-- **Weighted Nonnegative Box-Constrained Polymatroid Intersection Theorem:**
For any two polymatroids `f₁, f₂ : Polymatroid E`, any integer coordinate box `l, u : E → ℤ`, and
any real objective `c : E → ℝ`, whenever `P_ℝ(f₁) ∩ P_ℝ(f₂) ∩ [l, u]` is nonempty, the maximum of
`∑ e, c e * y e` is attained at a natural-number vector `x ∈ P_ℕ(f₁) ∩ P_ℕ(f₂) ∩ [l, u]`. -/
theorem edmonds_weighted_polymatroid_intersection_box
    (f₁ f₂ : Polymatroid E) (l u : E → ℤ) (c : E → ℝ)
    (hne : ∃ y : E → ℝ, InPolytope f₁ y ∧ InPolytope f₂ y ∧
      ∀ e : E, (l e : ℝ) ≤ y e ∧ y e ≤ (u e : ℝ)) :
    ∃ x : E → ℕ,
      InIntPolytope f₁ x ∧ InIntPolytope f₂ x ∧
      (∀ e : E, l e ≤ (x e : ℤ) ∧ (x e : ℤ) ≤ u e) ∧
      ∀ y : E → ℝ, InPolytope f₁ y → InPolytope f₂ y →
        (∀ e : E, (l e : ℝ) ≤ y e ∧ y e ≤ (u e : ℝ)) →
        ∑ e : E, c e * y e ≤ ∑ e : E, c e * (x e : ℝ) := by
  let l' : E → ℤ := fun e => max 0 (l e)
  have hne' : ∃ y : E → ℝ,
      (∀ e : E, (l' e : ℝ) ≤ y e ∧ y e ≤ (u e : ℝ)) ∧
      (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₁.rank S : ℝ)) ∧
      (∀ S : Finset E, ∑ e ∈ S, y e ≤ (f₂.rank S : ℝ)) := by
    obtain ⟨y, hy1, hy2, hbox⟩ := hne
    refine ⟨y, fun e => ⟨?_, (hbox e).2⟩, hy1.2, hy2.2⟩
    dsimp only [l']; push_cast; exact max_le (hy1.1 e) (hbox e).1
  obtain ⟨xZ, hx_box, hx1, hx2, hmax⟩ :=
    edmonds_weighted_polymatroid_intersection_int_box f₁ f₂ l' u c hne'
  have hx_nn : ∀ e : E, 0 ≤ xZ e := fun e => (le_max_left 0 (l e)).trans (hx_box e).1
  let x : E → ℕ := fun e => (xZ e).toNat
  have hx_castZ : ∀ e : E, (x e : ℤ) = xZ e := fun e => Int.toNat_of_nonneg (hx_nn e)
  have hx_castR : ∀ e : E, (x e : ℝ) = (xZ e : ℝ) := fun e => by exact_mod_cast hx_castZ e
  refine ⟨x, fun S => ?_, fun S => ?_, fun e => ?_, fun y hy1 hy2 hbox => ?_⟩
  · have h := hx1 S; simp_rw [← hx_castZ] at h; exact_mod_cast h
  · have h := hx2 S; simp_rw [← hx_castZ] at h; exact_mod_cast h
  · rw [hx_castZ e]; exact ⟨(le_max_right 0 (l e)).trans (hx_box e).1, (hx_box e).2⟩
  · simp_rw [hx_castR]
    refine hmax y (fun e => ⟨?_, (hbox e).2⟩) hy1.2 hy2.2
    dsimp only [l']; push_cast; exact max_le (hy1.1 e) (hbox e).1

/-- **Weighted Edmonds Polymatroid Intersection Theorem (Unconditional Real Objective):**
For ANY two integer polymatroids `f₁, f₂ : Polymatroid E` and ANY real linear objective `c : E → ℝ`,
there exists an integral vector `x : E → ℕ` in `P_ℕ(f₁) ∩ P_ℕ(f₂)` maximizing `∑ e, c e * y e`
over the ENTIRE real polymatroid intersection `P_ℝ(f₁) ∩ P_ℝ(f₂)`. -/
theorem edmonds_weighted_polymatroid_intersection (f₁ f₂ : Polymatroid E) (c : E → ℝ) :
    ∃ x : E → ℕ, InIntPolytope f₁ x ∧ InIntPolytope f₂ x ∧
      ∀ y : E → ℝ, InPolytope f₁ y → InPolytope f₂ y →
        ∑ e : E, c e * y e ≤ ∑ e : E, c e * (x e : ℝ) := by
  let u : E → ℤ := fun e => (min (f₁.rank {e}) (f₂.rank {e}) : ℤ)
  have hbox_all : ∀ y : E → ℝ, InPolytope f₁ y → InPolytope f₂ y →
      ∀ e : E, (0 : ℝ) ≤ y e ∧ y e ≤ (u e : ℝ) := fun y hy1 hy2 e => by
    refine ⟨hy1.1 e, ?_⟩
    have h1 : y e ≤ (f₁.rank {e} : ℝ) := by simpa using hy1.2 {e}
    have h2 : y e ≤ (f₂.rank {e} : ℝ) := by simpa using hy2.2 {e}
    dsimp only [u]; push_cast; exact le_min h1 h2
  have hzero1 : InPolytope f₁ (fun _ => 0) := ⟨fun _ => le_rfl, fun S => by simp⟩
  have hzero2 : InPolytope f₂ (fun _ => 0) := ⟨fun _ => le_rfl, fun S => by simp⟩
  obtain ⟨x, hx1, hx2, _, hmax⟩ := edmonds_weighted_polymatroid_intersection_box f₁ f₂ (fun _ => 0) u c
    ⟨fun _ => 0, hzero1, hzero2, fun e => by simpa using hbox_all _ hzero1 hzero2 e⟩
  exact ⟨x, hx1, hx2, fun y hy1 hy2 => hmax y hy1 hy2 (fun e => by simpa using hbox_all y hy1 hy2 e)⟩

/-- **Weighted Edmonds Matroid Intersection Theorem:**
For ANY two finite matroids `M₁, M₂ : FinMatroid E` and ANY real weight function `c : E → ℝ`,
there exists a common independent set `I : Finset E` maximizing `∑ e ∈ I, c e` over the ENTIRE
real common-independent polytope `P_ℝ(M₁) ∩ P_ℝ(M₂)` (and in particular over all common independent
sets `J : Finset E`). -/
theorem edmonds_weighted_matroid_intersection (M₁ M₂ : FinMatroid E) (c : E → ℝ) :
    ∃ I : Finset E, M₁.Indep I ∧ M₂.Indep I ∧
      (∀ y : E → ℝ, InPolytope M₁.toPolymatroid y → InPolytope M₂.toPolymatroid y →
        ∑ e : E, c e * y e ≤ ∑ e ∈ I, c e) ∧
      (∀ J : Finset E, M₁.Indep J → M₂.Indep J → ∑ e ∈ J, c e ≤ ∑ e ∈ I, c e) := by
  obtain ⟨x, hx1, hx2, hmax⟩ :=
    edmonds_weighted_polymatroid_intersection M₁.toPolymatroid M₂.toPolymatroid c
  have hx01 : ∀ e : E, x e = 0 ∨ x e = 1 := fun e => by
    have h1 : x e ≤ M₁.rank {e} := by simpa [FinMatroid.toPolymatroid] using hx1 {e}
    have h2 : M₁.rank {e} ≤ 1 := by simpa using M₁.rank_le_card {e}
    omega
  let I : Finset E := Finset.univ.filter fun e => x e = 1
  have hsum_I : ∑ e : E, c e * (x e : ℝ) = ∑ e ∈ I, c e := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hx01 e with h | h <;> simp [h]
  have hI_ind : ∀ M : FinMatroid E, InIntPolytope M.toPolymatroid x → M.Indep I := fun M hxM => by
    have hle : I.card ≤ M.rank I := by
      have h := hxM I
      have hcard : ∑ e ∈ I, x e = I.card := by
        calc ∑ e ∈ I, x e = ∑ _e ∈ I, 1 := Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
          _ = I.card := by simp
      simpa [FinMatroid.toPolymatroid, hcard] using h
    exact M.rank_eq_card_iff_indep.mp (le_antisymm (M.rank_le_card I) hle)
  have hind_poly : ∀ (M : FinMatroid E) (J : Finset E), M.Indep J →
      InPolytope M.toPolymatroid (fun e => if e ∈ J then (1 : ℝ) else 0) := fun M J hJ => by
    refine ⟨fun e => by dsimp; split_ifs <;> norm_num, fun S => ?_⟩
    have hsum : (∑ e ∈ S, if e ∈ J then (1 : ℝ) else 0) = ((S ∩ J).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hsum]
    exact_mod_cast M.card_le_rank Finset.inter_subset_left (M.indep_subset Finset.inter_subset_right hJ)
  refine ⟨I, hI_ind M₁ hx1, hI_ind M₂ hx2,
    fun y hy1 hy2 => by rw [← hsum_I]; exact hmax y hy1 hy2,
    fun J hJ1 hJ2 => ?_⟩
  have hJsum : ∑ e : E, c e * (if e ∈ J then (1 : ℝ) else 0) = ∑ e ∈ J, c e := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun e : E => e ∈ J) = J := by ext e; simp
    simp [hfilt]
  rw [← hJsum, ← hsum_I]
  exact hmax _ (hind_poly M₁ J hJ1) (hind_poly M₂ J hJ2)

/-- Maximum of a linear objective `c` over a polymatroid polytope `P_ℝ(f)` (realized integrally by
`edmonds_polymatroid_greedy`). -/
noncomputable def polyMax (f : Polymatroid E) (c : E → ℝ) : ℝ :=
  ∑ e : E, c e * ((edmonds_polymatroid_greedy f c).choose e : ℝ)

lemma dot_le_polyMax (f : Polymatroid E) (c : E → ℝ) {y : E → ℝ} (hy : InPolytope f y) :
    ∑ e : E, c e * y e ≤ polyMax f c :=
  (edmonds_polymatroid_greedy f c).choose_spec.2 y hy

lemma exists_int_eq_polyMax (f : Polymatroid E) (c : E → ℝ) :
    ∃ x : E → ℕ, InIntPolytope f x ∧ ∑ e : E, c e * (x e : ℝ) = polyMax f c :=
  ⟨(edmonds_polymatroid_greedy f c).choose, (edmonds_polymatroid_greedy f c).choose_spec.1, rfl⟩

lemma polyMax_mono (f : Polymatroid E) {c c' : E → ℝ} (h : ∀ e, c e ≤ c' e) :
    polyMax f c ≤ polyMax f c' := by
  obtain ⟨x, hx, hEq⟩ := exists_int_eq_polyMax f c
  rw [← hEq]
  calc ∑ e : E, c e * (x e : ℝ)
      ≤ ∑ e : E, c' e * (x e : ℝ) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (h e) (Nat.cast_nonneg _)
    _ ≤ polyMax f c' := dot_le_polyMax f c' (inPolytope_of_inIntPolytope hx)

lemma polyMax_pos_part_eq (f : Polymatroid E) (c : E → ℝ) :
    polyMax f (fun e => max 0 (c e)) = polyMax f c := by
  apply le_antisymm
  · obtain ⟨x, hx, hEq⟩ := exists_int_eq_polyMax f (fun e => max 0 (c e))
    rw [← hEq]
    let y : E → ℝ := fun e => if 0 ≤ c e then (x e : ℝ) else 0
    have hy : InPolytope f y := by
      refine ⟨fun e => by dsimp only [y]; split_ifs <;> positivity, fun S => ?_⟩
      calc ∑ e ∈ S, y e ≤ ∑ e ∈ S, (x e : ℝ) := Finset.sum_le_sum fun e _ => by
            dsimp only [y]; split_ifs
            · exact le_rfl
            · positivity
        _ ≤ (f.rank S : ℝ) := by exact_mod_cast hx S
    calc ∑ e : E, max 0 (c e) * (x e : ℝ)
        = ∑ e : E, c e * y e := Finset.sum_congr rfl fun e _ => by
            dsimp only [y]; by_cases hc : 0 ≤ c e
            · rw [ite_eq_left hc, max_eq_right hc]
            · rw [ite_eq_right hc, max_eq_left (le_of_not_ge hc)]; ring
      _ ≤ polyMax f c := dot_le_polyMax f c hy
  · exact polyMax_mono f fun e => le_max_right 0 (c e)

lemma continuous_polyMax (f : Polymatroid E) : Continuous (polyMax f) := by
  let M : ℝ := ∑ e : E, (f.rank {e} : ℝ)
  have hlip : ∀ c₁ c₂ : E → ℝ, |polyMax f c₁ - polyMax f c₂| ≤ M * dist c₁ c₂ := by
    have hone : ∀ a b : E → ℝ, polyMax f a - polyMax f b ≤ M * dist a b := by
      intro a b
      obtain ⟨x, hx, hEq⟩ := exists_int_eq_polyMax f a
      have hb := dot_le_polyMax f b (inPolytope_of_inIntPolytope hx)
      rw [← hEq]
      calc (∑ e : E, a e * (x e : ℝ)) - polyMax f b
          ≤ (∑ e : E, a e * (x e : ℝ)) - ∑ e : E, b e * (x e : ℝ) := by linarith
        _ = ∑ e : E, (a e - b e) * (x e : ℝ) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
        _ ≤ ∑ e : E, dist a b * (f.rank {e} : ℝ) := Finset.sum_le_sum fun e _ => by
            have h1 : a e - b e ≤ dist a b :=
              (le_abs_self _).trans ((Real.dist_eq (a e) (b e)).symm ▸ dist_le_pi_dist a b e)
            have h2 : (x e : ℝ) ≤ (f.rank {e} : ℝ) := by
              have hxe : x e ≤ f.rank {e} := by simpa using hx {e}
              exact_mod_cast hxe
            have hd_nn : 0 ≤ dist a b := dist_nonneg
            have hx_nn : (0 : ℝ) ≤ (x e : ℝ) := Nat.cast_nonneg _
            calc (a e - b e) * (x e : ℝ) ≤ dist a b * (x e : ℝ) := mul_le_mul_of_nonneg_right h1 hx_nn
              _ ≤ dist a b * (f.rank {e} : ℝ) := mul_le_mul_of_nonneg_left h2 hd_nn
        _ = M * dist a b := by rw [← Finset.mul_sum]; ring
    intro c₁ c₂
    rw [abs_sub_le_iff]
    exact ⟨hone c₁ c₂, by rw [dist_comm]; exact hone c₂ c₁⟩
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨ε / (M + 1), div_pos hε (by
    have hM : 0 ≤ M := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
    linarith), fun c' hc' => ?_⟩
  rw [Real.dist_eq]
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
  have h1 := hlip c' c
  have h2 : M * dist c' c < (M + 1) * (ε / (M + 1)) := by
    have hd_nn : 0 ≤ dist c' c := dist_nonneg
    calc M * dist c' c ≤ (M + 1) * dist c' c := mul_le_mul_of_nonneg_right (by linarith) hd_nn
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hc' (by linarith)
  have h3 : (M + 1) * (ε / (M + 1)) = ε := mul_div_cancel₀ ε (by linarith)
  linarith

/-- **Edmonds Weight-Splitting Strong Duality for Weighted Polymatroid Intersection:**
For EVERY two integer polymatroids `f₁, f₂ : Polymatroid E` and EVERY real linear objective
`c : E → ℝ`:
1. (Weak duality) For every splitting `c₁ + c₂ = c` and every `y ∈ P_ℝ(f₁) ∩ P_ℝ(f₂)`,
   `c · y ≤ polyMax f₁ c₁ + polyMax f₂ c₂`.
2. (Exact strong duality with integral primal & greedy dual attainment) There exist an integral
   vector `x ∈ P_ℕ(f₁) ∩ P_ℕ(f₂)` and a weight splitting `c₁, c₂ : E → ℝ` (`c₁ + c₂ = c`) with
   `∑ e, c e * x e = polyMax f₁ c₁ + polyMax f₂ c₂` (and hence integral greedy maximizers
   `x₁ ∈ P_ℕ(f₁), x₂ ∈ P_ℕ(f₂)` achieving equality). -/
theorem edmonds_weighted_polymatroid_intersection_split_duality
    (f₁ f₂ : Polymatroid E) (c : E → ℝ) :
    (∀ (c₁ c₂ : E → ℝ), (∀ e, c₁ e + c₂ e = c e) →
      ∀ y : E → ℝ, InPolytope f₁ y → InPolytope f₂ y →
        ∑ e : E, c e * y e ≤ polyMax f₁ c₁ + polyMax f₂ c₂) ∧
    ∃ (x : E → ℕ) (c₁ c₂ : E → ℝ),
      InIntPolytope f₁ x ∧ InIntPolytope f₂ x ∧
      (∀ e : E, c₁ e + c₂ e = c e) ∧
      (∀ y : E → ℝ, InPolytope f₁ y → InPolytope f₂ y →
        ∑ e : E, c e * y e ≤ ∑ e : E, c e * (x e : ℝ)) ∧
      ∑ e : E, c e * (x e : ℝ) = polyMax f₁ c₁ + polyMax f₂ c₂ := by
  have hweak : ∀ (c₁ c₂ : E → ℝ), (∀ e, c₁ e + c₂ e = c e) →
      ∀ y : E → ℝ, InPolytope f₁ y → InPolytope f₂ y →
        ∑ e : E, c e * y e ≤ polyMax f₁ c₁ + polyMax f₂ c₂ := fun c₁ c₂ hsplit y hy1 hy2 => by
    have hsum : ∑ e : E, c e * y e = (∑ e : E, c₁ e * y e) + ∑ e : E, c₂ e * y e := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [← hsplit e]; ring
    rw [hsum]
    exact add_le_add (dot_le_polyMax f₁ c₁ hy1) (dot_le_polyMax f₂ c₂ hy2)
  obtain ⟨x, hx1, hx2, hx_max⟩ := edmonds_weighted_polymatroid_intersection f₁ f₂ c
  set opt : ℝ := ∑ e : E, c e * (x e : ℝ)
  -- Compactness & convexity of `P₁ := {y | InPolytope f₁ y}` and `P₂ := {y | InPolytope f₂ y}`.
  have hP_comp_conv : ∀ f : Polymatroid E,
      IsCompact {y : E → ℝ | InPolytope f y} ∧ Convex ℝ {y : E → ℝ | InPolytope f y} := by
    intro f
    have hclosed : IsClosed {y : E → ℝ | InPolytope f y} := by
      have h1 : IsClosed {y : E → ℝ | ∀ e : E, 0 ≤ y e} := by
        have : {y : E → ℝ | ∀ e : E, 0 ≤ y e} = ⋂ e : E, {y | 0 ≤ y e} := by ext; simp
        rw [this]; exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
      have h2 : IsClosed {y : E → ℝ | ∀ S : Finset E, ∑ e ∈ S, y e ≤ (f.rank S : ℝ)} := by
        have : {y : E → ℝ | ∀ S : Finset E, ∑ e ∈ S, y e ≤ (f.rank S : ℝ)} =
            ⋂ S : Finset E, {y | ∑ e ∈ S, y e ≤ (f.rank S : ℝ)} := by ext; simp
        rw [this]
        exact isClosed_iInter fun S =>
          isClosed_le (continuous_finsetSum S fun e _ => continuous_apply e) continuous_const
      exact h1.inter h2
    have hsub : {y : E → ℝ | InPolytope f y} ⊆
        Set.univ.pi fun e : E => Set.Icc (0 : ℝ) (f.rank {e} : ℝ) := fun y hy e _ =>
      ⟨hy.1 e, by simpa using hy.2 {e}⟩
    refine ⟨(isCompact_univ_pi fun e => isCompact_Icc).of_isClosed_subset hclosed hsub, ?_⟩
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨fun e => add_nonneg (mul_nonneg ha (hy₁.1 e)) (mul_nonneg hb (hy₂.1 e)), fun S => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hy₁.2 S) ha
    have h2 := mul_le_mul_of_nonneg_left (hy₂.2 S) hb
    calc a * ∑ e ∈ S, y₁ e + b * ∑ e ∈ S, y₂ e
        ≤ a * (f.rank S : ℝ) + b * (f.rank S : ℝ) := add_le_add h1 h2
      _ = (a + b) * (f.rank S : ℝ) := by ring
      _ = (f.rank S : ℝ) := by rw [hab, one_mul]
  obtain ⟨hP1_comp, hP1_conv⟩ := hP_comp_conv f₁
  obtain ⟨hP2_comp, hP2_conv⟩ := hP_comp_conv f₂
  -- For every `ε > 0`, Hahn–Banach separates `{(y₁ - y₂, c · y₁) | y₁ ∈ P₁, y₂ ∈ P₂}` from `{(0, t) | t ≥ opt + ε}`.
  have heps : ∀ ε : ℝ, 0 < ε →
      ∃ c₂ : E → ℝ, (∀ e, 0 ≤ c₂ e ∧ c₂ e ≤ max 0 (c e)) ∧
        polyMax f₁ (fun e => c e - c₂ e) + polyMax f₂ c₂ ≤ opt + ε := by
    intro ε hε
    let P12 : Set ((E → ℝ) × (E → ℝ)) := {y | InPolytope f₁ y} ×ˢ {y | InPolytope f₂ y}
    let Φ : (E → ℝ) × (E → ℝ) → (E → ℝ) × ℝ := fun p => (p.1 - p.2, ∑ e : E, c e * p.1 e)
    have hΦ_cont : Continuous Φ := Continuous.prodMk
      (continuous_fst.sub continuous_snd)
      (continuous_finsetSum _ fun e _ => continuous_const.mul ((continuous_apply e).comp continuous_fst))
    have hK_comp : IsCompact (Φ '' P12) := (hP1_comp.prod hP2_comp).image hΦ_cont
    have hK_conv : Convex ℝ (Φ '' P12) := by
      rintro _ ⟨⟨y₁, z₁⟩, ⟨hy₁, hz₁⟩, rfl⟩ _ ⟨⟨y₂, z₂⟩, ⟨hy₂, hz₂⟩, rfl⟩ a b ha hb hab
      refine ⟨(a • y₁ + b • y₂, a • z₁ + b • z₂),
        ⟨hP1_conv hy₁ hy₂ ha hb hab, hP2_conv hz₁ hz₂ ha hb hab⟩, ?_⟩
      apply Prod.ext
      · funext e
        simp only [Φ, Prod.smul_fst, Prod.fst_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Φ, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
    let L : Set ((E → ℝ) × ℝ) := {q | q.1 = 0 ∧ opt + ε ≤ q.2}
    have hL_conv : Convex ℝ L := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      refine ⟨by simp [hq₁.1, hq₂.1], ?_⟩
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      calc opt + ε = (a + b) * (opt + ε) := by rw [hab, one_mul]
        _ = a * (opt + ε) + b * (opt + ε) := by ring
        _ ≤ a * q₁.2 + b * q₂.2 := add_le_add
            (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb)
    have hL_closed : IsClosed L :=
      (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)
    have hdisj : Disjoint (Φ '' P12) L := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩ ⟨hzero, hge⟩
      have heq : y₁ = y₂ := sub_eq_zero.mp hzero
      subst heq
      have hle := hx_max y₁ hy₁ hy₂
      linarith
    obtain ⟨φ, u, v, hKu, huv, hLv⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hL_conv hL_closed hdisj
    set α : ℝ := φ (0, 1)
    have hα_pos : 0 < α := by
      by_contra hle
      push Not at hle
      have hv_lt : v < (opt + ε) * α := by
        have h := hLv (0, opt + ε) ⟨rfl, le_rfl⟩
        have hsmul : (0, opt + ε) = (opt + ε) • ((0 : E → ℝ), (1 : ℝ)) := by ext <;> simp
        rwa [hsmul, map_smul, smul_eq_mul] at h
      by_cases hα0 : α = 0
      · have h0 := hKu (Φ (0, 0)) ⟨(0, 0), ⟨⟨fun _ => le_rfl, fun S => by simp⟩,
            ⟨fun _ => le_rfl, fun S => by simp⟩⟩, rfl⟩
        have hΦ0 : Φ (0, 0) = 0 := by ext <;> simp [Φ]
        rw [hΦ0, map_zero] at h0
        rw [hα0, mul_zero] at hv_lt
        linarith
      · have hα_neg : α < 0 := lt_of_le_of_ne hle hα0
        let t : ℝ := max (opt + ε) ((|v| + 1) / (-α))
        have ht_mem : ((0 : E → ℝ), t) ∈ L := ⟨rfl, le_max_left _ _⟩
        have ht_gt : v < t * α := by
          have h := hLv (0, t) ht_mem
          have hsmul : ((0 : E → ℝ), t) = t • ((0 : E → ℝ), (1 : ℝ)) := by ext <;> simp
          rwa [hsmul, map_smul, smul_eq_mul] at h
        have h1 : (|v| + 1) / (-α) ≤ t := le_max_right _ _
        have h2 : |v| + 1 ≤ t * (-α) := (div_le_iff₀ (by linarith)).mp h1
        have h3 : -|v| ≤ v := neg_abs_le v
        linarith
    -- Extract raw splitting `d₁, d₂` from `φ`: `φ (w, t) = α * t + ∑ e, w e * φ (Pi.single e 1, 0)`.
    let d₂ : E → ℝ := fun e => -(φ (Pi.single e 1, 0)) / α
    let d₁ : E → ℝ := fun e => c e - d₂ e
    have hφ_decomp : ∀ (w : E → ℝ) (t : ℝ),
        φ (w, t) = α * (t - ∑ e : E, d₂ e * w e) := by
      intro w t
      have hdecomp : (w, t) = (∑ e : E, w e • (Pi.single e (1 : ℝ), (0 : ℝ))) +
          t • ((0 : E → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · funext e
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            Pi.zero_apply, smul_zero, add_zero, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
          simp
        · simp [Prod.snd_sum]
      rw [hdecomp, map_add, map_sum, map_smul]
      simp_rw [map_smul, smul_eq_mul]
      have hαne : α ≠ 0 := ne_of_gt hα_pos
      have hterm : ∀ e : E, w e * φ (Pi.single e 1, 0) = -(α * (d₂ e * w e)) := fun e => by
        dsimp only [d₂]; field_simp [hαne]
      simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
      change -(α * ∑ e : E, d₂ e * w e) + t * α = α * (t - ∑ e : E, d₂ e * w e)
      ring
    have hu_lt_opt : u / α < opt + ε := by
      have h := hLv (0, opt + ε) ⟨rfl, le_rfl⟩
      rw [hφ_decomp] at h
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h
      exact (div_lt_iff₀ hα_pos).mpr (by linarith)
    have hraw_le : polyMax f₁ d₁ + polyMax f₂ d₂ ≤ opt + ε := by
      obtain ⟨x₁, hx₁, hEq₁⟩ := exists_int_eq_polyMax f₁ d₁
      obtain ⟨x₂, hx₂, hEq₂⟩ := exists_int_eq_polyMax f₂ d₂
      have hK := hKu (Φ (fun e => (x₁ e : ℝ), fun e => (x₂ e : ℝ)))
        ⟨(fun e => (x₁ e : ℝ), fun e => (x₂ e : ℝ)),
          ⟨inPolytope_of_inIntPolytope hx₁, inPolytope_of_inIntPolytope hx₂⟩, rfl⟩
      dsimp only [Φ] at hK
      rw [hφ_decomp] at hK
      simp only [Pi.sub_apply] at hK
      have hval : (∑ e : E, c e * (x₁ e : ℝ)) - ∑ e : E, d₂ e * ((x₁ e : ℝ) - (x₂ e : ℝ)) =
          polyMax f₁ d₁ + polyMax f₂ d₂ := by
        rw [← hEq₁, ← hEq₂, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by dsimp only [d₁]; ring
      rw [hval] at hK
      have hdiv : polyMax f₁ d₁ + polyMax f₂ d₂ < u / α := (lt_div_iff₀ hα_pos).mpr (by linarith)
      linarith
    -- Two-step nonnegative truncation places `c₂` inside the compact box `∏ e, [0, max 0 (c e)]`.
    let d₁' : E → ℝ := fun e => max 0 (d₁ e)
    let d₂' : E → ℝ := fun e => c e - d₁' e
    let c₂ : E → ℝ := fun e => max 0 (d₂' e)
    let c₁ : E → ℝ := fun e => c e - c₂ e
    have hc2_box : ∀ e : E, 0 ≤ c₂ e ∧ c₂ e ≤ max 0 (c e) := fun e => by
      refine ⟨le_max_left _ _, max_le (le_max_left _ _) ?_⟩
      have hd1'_nn : 0 ≤ d₁' e := le_max_left _ _
      have hc_le : c e ≤ max 0 (c e) := le_max_right _ _
      dsimp only [d₂']; linarith
    have hstep1 : polyMax f₁ d₁' + polyMax f₂ d₂' ≤ polyMax f₁ d₁ + polyMax f₂ d₂ := by
      have h1 : polyMax f₁ d₁' = polyMax f₁ d₁ := polyMax_pos_part_eq f₁ d₁
      have h2 : polyMax f₂ d₂' ≤ polyMax f₂ d₂ := polyMax_mono f₂ fun e => by
        have : d₁ e ≤ d₁' e := le_max_right _ _
        dsimp only [d₂', d₁] at this ⊢; linarith
      linarith
    have hstep2 : polyMax f₁ c₁ + polyMax f₂ c₂ ≤ polyMax f₁ d₁' + polyMax f₂ d₂' := by
      have h2 : polyMax f₂ c₂ = polyMax f₂ d₂' := polyMax_pos_part_eq f₂ d₂'
      have h1 : polyMax f₁ c₁ ≤ polyMax f₁ d₁' := polyMax_mono f₁ fun e => by
        have : d₂' e ≤ c₂ e := le_max_right _ _
        dsimp only [c₁, d₂'] at this ⊢; linarith
      linarith
    exact ⟨c₂, hc2_box, by linarith⟩
  -- Minimize the continuous splitting objective over the compact box `B = ∏ e, [0, max 0 (c e)]`.
  let B : Set (E → ℝ) := Set.univ.pi fun e : E => Set.Icc (0 : ℝ) (max 0 (c e))
  have hB_comp : IsCompact B := isCompact_univ_pi fun e => isCompact_Icc
  have hB_ne : B.Nonempty := ⟨0, fun e _ => ⟨le_rfl, le_max_left _ _⟩⟩
  let obj : (E → ℝ) → ℝ := fun c₂ => polyMax f₁ (fun e => c e - c₂ e) + polyMax f₂ c₂
  have hobj_cont : Continuous obj :=
    ((continuous_polyMax f₁).comp (continuous_pi fun e => continuous_const.sub (continuous_apply e))).add
      (continuous_polyMax f₂)
  obtain ⟨c₂Star, _, hc₂_min⟩ := hB_comp.exists_isMinOn hB_ne hobj_cont.continuousOn
  let c₁Star : E → ℝ := fun e => c e - c₂Star e
  have hsplitStar : ∀ e : E, c₁Star e + c₂Star e = c e := fun e => by dsimp only [c₁Star]; ring
  have hle_opt : obj c₂Star ≤ opt := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨c₂, hc₂B, hc₂_le⟩ := heps ε hε
    exact (hc₂_min (fun e _ => hc₂B e)).trans hc₂_le
  have hge_opt : opt ≤ obj c₂Star :=
    hweak c₁Star c₂Star hsplitStar (fun e => (x e : ℝ))
      (inPolytope_of_inIntPolytope hx1) (inPolytope_of_inIntPolytope hx2)
  exact ⟨hweak, x, c₁Star, c₂Star, hx1, hx2, hsplitStar, hx_max, le_antisymm hge_opt hle_opt⟩

end WeightedPolymatroidIntersection

/-! ### Full Arbitrary-Multiplicity Crossing-Base Integer Decomposition (All `j ≥ 1`, All Integral `m`) -/

section AllJCrossingBaseDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integral membership in a box-constrained crossing-supermodular base polyhedron:
`l ≤ x ≤ u`, `∑ v, x v = r`, and `∀ U ∈ 𝒞, p U ≤ ∑ v ∈ U, x v`. -/
def InIntCrossingBaseBox (𝒞 : Finset (Finset V)) (p : Finset V → ℤ)
    (l u : V → ℤ) (r : ℤ) (x : V → ℤ) : Prop :=
  (∀ v : V, l v ≤ x v ∧ x v ≤ u v) ∧
  (∑ v : V, x v = r) ∧
  (∀ U ∈ 𝒞, p U ≤ ∑ v ∈ U, x v)

/-- Single-peel integrality lemma: for `k ≥ 1`, if `m : V → ℤ` lies in `(k + 1) • P`, then there
exists an integral vector `z ∈ P` such that `m - z ∈ k • P`. -/
private theorem crossing_supermodular_box_int_peel
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (l u : V → ℤ) (r : ℤ) (k : ℕ) (hk : 1 ≤ k) (m : V → ℤ)
    (hm_box : ∀ v : V, ((k + 1 : ℕ) : ℤ) * l v ≤ m v ∧ m v ≤ ((k + 1 : ℕ) : ℤ) * u v)
    (hm_sum : ∑ v : V, m v = ((k + 1 : ℕ) : ℤ) * r)
    (hm_cut : ∀ U ∈ 𝒞, ((k + 1 : ℕ) : ℤ) * p U ≤ ∑ v ∈ U, m v) :
    ∃ z : V → ℤ,
      InIntCrossingBaseBox 𝒞 p l u r z ∧
      (∀ v : V, (k : ℤ) * l v ≤ m v - z v ∧ m v - z v ≤ (k : ℤ) * u v) ∧
      (∑ v : V, (m v - z v) = (k : ℤ) * r) ∧
      (∀ U ∈ 𝒞, (k : ℤ) * p U ≤ ∑ v ∈ U, (m v - z v)) := by
  by_cases hV : IsEmpty V
  · have hm0 : ∑ v : V, m v = 0 := Finset.sum_eq_zero fun v _ => (IsEmpty.false v).elim
    have hk1_ne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    have hr0 : r = 0 := (mul_eq_zero.mp (hm0 ▸ hm_sum).symm).resolve_left hk1_ne
    refine ⟨fun v => (IsEmpty.false v).elim,
      ⟨fun v => (IsEmpty.false v).elim, by simp [hr0], fun U hU => ?_⟩,
      fun v => (IsEmpty.false v).elim, by simp [hr0], fun U hU => ?_⟩
    · have hcut := hm_cut U hU
      have hU0 : ∑ v ∈ U, m v = 0 := Finset.sum_eq_zero fun v _ => (IsEmpty.false v).elim
      rw [hU0] at hcut
      rw [Finset.sum_eq_zero (fun v _ => (IsEmpty.false v).elim)]
      have hk1_posZ : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
      nlinarith
    · have hcut := hm_cut U hU
      have hU0 : ∑ v ∈ U, m v = 0 := Finset.sum_eq_zero fun v _ => (IsEmpty.false v).elim
      rw [hU0] at hcut
      rw [Finset.sum_eq_zero (fun v _ => (IsEmpty.false v).elim)]
      have hk1_posZ : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) := by positivity
      have hp0 : p U ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hp0
  · rw [not_isEmpty_iff] at hV
    obtain ⟨v₀⟩ := hV
    let loC : V → ℤ := fun v => max (l v) (m v - (k : ℤ) * u v)
    let hiC : V → ℤ := fun v => min (u v) (m v - (k : ℤ) * l v)
    let hiCut : Finset V → ℤ := fun U => (∑ v ∈ U, m v) - (k : ℤ) * p U
    let R₀ := Unit ⊕ {U : Finset V // U ∈ 𝒞}
    let M₀ : Matrix R₀ V ℤ := fun s v =>
      match s with
      | Sum.inl () => 1
      | Sum.inr U => if v ∈ U.1 then 1 else 0
    let L₀ : R₀ → ℤ := fun s => match s with | Sum.inl () => r | Sum.inr U => p U.1
    let U₀ : R₀ → ℤ := fun s => match s with | Sum.inl () => r | Sum.inr U => hiCut U.1
    -- Feasibility witness `x₀ = m / (k + 1)` in `BoxPoly M₀ loC hiC L₀ U₀`.
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk1_pos' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let x₀ : V → ℝ := fun v => (m v : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hx₀_box : x₀ ∈ BoxPoly M₀ loC hiC L₀ U₀ := by
      refine ⟨fun v => ⟨?_, ?_⟩, fun s => ?_⟩
      · have ⟨hlo, hhi⟩ := hm_box v
        have hloR : ((k + 1 : ℕ) : ℝ) * (l v : ℝ) ≤ (m v : ℝ) := by exact_mod_cast hlo
        have hhiR : (m v : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (u v : ℝ) := by exact_mod_cast hhi
        have hkR : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hkR] at hloR hhiR
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp only [loC, x₀]; push_cast
        rw [max_le_iff, le_div_iff₀ hk1_pos', le_div_iff₀ hk1_pos']
        constructor <;> nlinarith
      · have ⟨hlo, hhi⟩ := hm_box v
        have hloR : ((k + 1 : ℕ) : ℝ) * (l v : ℝ) ≤ (m v : ℝ) := by exact_mod_cast hlo
        have hhiR : (m v : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (u v : ℝ) := by exact_mod_cast hhi
        have hkR : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hkR] at hloR hhiR
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp only [hiC, x₀]; push_cast
        rw [le_min_iff, div_le_iff₀ hk1_pos', div_le_iff₀ hk1_pos']
        constructor <;> nlinarith
      · cases s with
        | inl u_unit =>
          cases u_unit
          have hsumR : ∑ v : V, (M₀ (Sum.inl ()) v : ℝ) * x₀ v = (r : ℝ) := by
            have h1 : ∑ v : V, (m v : ℝ) = ((k + 1 : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hm_sum
            simp only [M₀, Int.cast_one, one_mul, x₀, ← Finset.sum_div, h1]
            exact mul_div_cancel_left₀ (r : ℝ) (ne_of_gt hk1_pos)
          rw [hsumR]; exact ⟨le_rfl, le_rfl⟩
        | inr U =>
          have hcutR : ((k + 1 : ℕ) : ℝ) * (p U.1 : ℝ) ≤ ∑ v ∈ U.1, (m v : ℝ) := by
            exact_mod_cast hm_cut U.1 U.2
          have hsumU : ∑ v : V, (M₀ (Sum.inr U) v : ℝ) * x₀ v =
              (∑ v ∈ U.1, (m v : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
            have h1 : ∑ v : V, (if v ∈ U.1 then (1 : ℝ) else 0) * x₀ v = ∑ v ∈ U.1, x₀ v := by
              simp [ite_mul, Finset.sum_ite_mem]
            have hM : ∀ v : V, (M₀ (Sum.inr U) v : ℝ) = if v ∈ U.1 then (1 : ℝ) else 0 := fun v => by
              dsimp only [M₀]; split_ifs <;> simp
            simp_rw [hM]; rw [h1]; simp only [x₀, Finset.sum_div]
          rw [hsumU]
          dsimp only [L₀, U₀, hiCut]; push_cast
          have hkR : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
          rw [hkR] at hcutR
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          rw [le_div_iff₀ hk1_pos', div_le_iff₀ hk1_pos']
          constructor <;> nlinarith
    obtain ⟨xStar, hxStar_box, _, hker⟩ :=
      CutFlow.boxPoly_exists_min_trivial_tight_kernel M₀ loC hiC L₀ U₀ (fun _ => 0) ⟨x₀, hx₀_box⟩
    let row : Finset V → V → ℝ := fun U v => if v ∈ U then 1 else 0
    have hsum_row_eq : ∀ U : {U : Finset V // U ∈ 𝒞}, ∀ y : V → ℝ,
        ∑ v : V, (M₀ (Sum.inr U) v : ℝ) * y v = ∑ v : V, row U.1 v * y v := fun U y =>
      Finset.sum_congr rfl fun v _ => by dsimp only [M₀, row]; split_ifs <;> simp
    have hxStar_sum : ∑ v : V, xStar v = (r : ℝ) := by
      have h := hxStar_box.2 (Sum.inl ())
      have h1 : ∑ v : V, (M₀ (Sum.inl ()) v : ℝ) * xStar v = ∑ v : V, xStar v := by simp [M₀]
      rw [h1] at h; exact le_antisymm h.2 h.1
    have hmod_row : ∀ U W : Finset V, ∀ v : V, row (U ∩ W) v + row (U ∪ W) v = row U v + row W v :=
      fun U W v => by dsimp only [row]; by_cases h1 : v ∈ U <;> by_cases h2 : v ∈ W <;> simp [h1, h2]
    have hmod_sum : ∀ U W : Finset V,
        (∑ v : V, row (U ∩ W) v * xStar v) + (∑ v : V, row (U ∪ W) v * xStar v) =
        (∑ v : V, row U v * xStar v) + (∑ v : V, row W v * xStar v) := fun U W => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [← add_mul, ← add_mul, hmod_row]
    let ℒall := 𝒞.filter fun U => ∑ v : V, row U v * xStar v = (p U : ℝ)
    let 𝒰all := 𝒞.filter fun U => ∑ v : V, row U v * xStar v = (hiCut U : ℝ)
    have hℒ_cross : IsCrossingFamily ℒall := fun U hU W hW hc => by
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, hUt⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, hWt⟩
      obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hc
      have h1 : (p (U ∩ W) : ℝ) ≤ ∑ v : V, row (U ∩ W) v * xStar v := by
        rw [← hsum_row_eq ⟨U ∩ W, hI𝒞⟩ xStar]; exact (hxStar_box.2 (Sum.inr ⟨U ∩ W, hI𝒞⟩)).1
      have h2 : (p (U ∪ W) : ℝ) ≤ ∑ v : V, row (U ∪ W) v * xStar v := by
        rw [← hsum_row_eq ⟨U ∪ W, hUcup𝒞⟩ xStar]; exact (hxStar_box.2 (Sum.inr ⟨U ∪ W, hUcup𝒞⟩)).1
      have hm := hmod_sum U W
      have hps : (p U : ℝ) + (p W : ℝ) ≤ (p (U ∩ W) : ℝ) + (p (U ∪ W) : ℝ) := by
        exact_mod_cast hp U hU𝒞 W hW𝒞 hc
      exact ⟨Finset.mem_filter.mpr ⟨hI𝒞, by linarith⟩, Finset.mem_filter.mpr ⟨hUcup𝒞, by linarith⟩⟩
    have h𝒰_cross : IsCrossingFamily 𝒰all := fun U hU W hW hc => by
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, hUt⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, hWt⟩
      obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hc
      have h1 : ∑ v : V, row (U ∩ W) v * xStar v ≤ (hiCut (U ∩ W) : ℝ) := by
        rw [← hsum_row_eq ⟨U ∩ W, hI𝒞⟩ xStar]; exact (hxStar_box.2 (Sum.inr ⟨U ∩ W, hI𝒞⟩)).2
      have h2 : ∑ v : V, row (U ∪ W) v * xStar v ≤ (hiCut (U ∪ W) : ℝ) := by
        rw [← hsum_row_eq ⟨U ∪ W, hUcup𝒞⟩ xStar]; exact (hxStar_box.2 (Sum.inr ⟨U ∪ W, hUcup𝒞⟩)).2
      have hm := hmod_sum U W
      have hm_mod : (∑ v ∈ U ∪ W, m v) + (∑ v ∈ U ∩ W, m v) = (∑ v ∈ U, m v) + (∑ v ∈ W, m v) :=
        Finset.sum_union_inter
      have hps := hp U hU𝒞 W hW𝒞 hc
      have hsub_Z : hiCut (U ∩ W) + hiCut (U ∪ W) ≤ hiCut U + hiCut W := by
        dsimp only [hiCut]
        have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
        nlinarith
      have hsub_R : (hiCut (U ∩ W) : ℝ) + (hiCut (U ∪ W) : ℝ) ≤ (hiCut U : ℝ) + (hiCut W : ℝ) := by
        exact_mod_cast hsub_Z
      exact ⟨Finset.mem_filter.mpr ⟨hI𝒞, by linarith⟩, Finset.mem_filter.mpr ⟨hUcup𝒞, by linarith⟩⟩
    obtain ⟨ℒcf, hℒsub, hℒcf, hℒspan⟩ :=
      exists_crossFree_span_basis ℒall hℒ_cross row (fun U _ W _ _ v => hmod_row U W v)
    obtain ⟨𝒰cf, h𝒰sub, h𝒰cf, h𝒰span⟩ :=
      exists_crossFree_span_basis 𝒰all h𝒰_cross row (fun U _ W _ _ v => hmod_row U W v)
    let rootComp : Finset V → Finset V := fun U => if v₀ ∈ U then Uᶜ else U
    let ℒ₁ : Finset (Finset V) := insert Finset.univ (ℒcf.image rootComp)
    let ℒ₂ : Finset (Finset V) := 𝒰cf.image rootComp
    have hℒ₁_lam : IsLaminar ℒ₁ := fun X hX Y hY => by
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact Or.inr (Or.inl (Finset.subset_univ Y))
      · rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact Or.inl (Finset.subset_univ X)
        · exact laminar_of_crossFree_root v₀ ℒcf hℒcf X hX' Y hY'
    have hℒ₂_lam : IsLaminar ℒ₂ := laminar_of_crossFree_root v₀ 𝒰cf h𝒰cf
    let R := {U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}
    let M : Matrix R V ℤ := fun s v =>
      match s with
      | Sum.inl U => if v ∈ U.1 then 1 else 0
      | Sum.inr U => if v ∈ U.1 then 1 else 0
    have hTU : IsTotallyUnimodular M := fun n f g =>
      twoLaminar_isTotallyUnimodular ℒ₁ ℒ₂ hℒ₁_lam hℒ₂_lam n f g
    have hrow_int : ∀ s : R, ∃ q : ℤ, ∑ v : V, (M s v : ℝ) * xStar v = (q : ℝ) := by
      intro s
      have hcomp_sum : ∀ U : Finset V,
          ∑ v : V, (if v ∈ Uᶜ then (1 : ℝ) else 0) * xStar v =
          (r : ℝ) - ∑ v : V, row U v * xStar v := fun U => by
        have h1 : ∑ v : V, ((if v ∈ Uᶜ then (1 : ℝ) else 0) + row U v) * xStar v =
            ∑ v : V, xStar v :=
          Finset.sum_congr rfl fun v _ => by by_cases h : v ∈ U <;> simp [row, h]
        simp_rw [add_mul, Finset.sum_add_distrib] at h1
        rw [hxStar_sum] at h1; linarith
      cases s with
      | inl U =>
        rcases Finset.mem_insert.mp U.2 with hEq | hImg
        · refine ⟨r, ?_⟩
          have : ∑ v : V, (M (Sum.inl U) v : ℝ) * xStar v = ∑ v : V, xStar v :=
            Finset.sum_congr rfl fun v _ => by simp [M, hEq]
          rw [this, hxStar_sum]
        · rcases Finset.mem_image.mp hImg with ⟨W, hWcf, hWrc⟩
          have hWt : ∑ v : V, row W v * xStar v = (p W : ℝ) := (Finset.mem_filter.mp (hℒsub hWcf)).2
          by_cases hv : v₀ ∈ W
          · refine ⟨r - p W, ?_⟩
            have : ∑ v : V, (M (Sum.inl U) v : ℝ) * xStar v =
                ∑ v : V, (if v ∈ Wᶜ then (1 : ℝ) else 0) * xStar v :=
              Finset.sum_congr rfl fun v _ => by simp [M, ← hWrc, rootComp, hv]
            rw [this, hcomp_sum, hWt]; push_cast; ring
          · refine ⟨p W, ?_⟩
            have : ∑ v : V, (M (Sum.inl U) v : ℝ) * xStar v = ∑ v : V, row W v * xStar v :=
              Finset.sum_congr rfl fun v _ => by simp [M, ← hWrc, rootComp, hv, row]
            rw [this, hWt]
      | inr U =>
        rcases Finset.mem_image.mp U.2 with ⟨W, hWcf, hWrc⟩
        have hWt : ∑ v : V, row W v * xStar v = (hiCut W : ℝ) := (Finset.mem_filter.mp (h𝒰sub hWcf)).2
        by_cases hv : v₀ ∈ W
        · refine ⟨r - hiCut W, ?_⟩
          have : ∑ v : V, (M (Sum.inr U) v : ℝ) * xStar v =
              ∑ v : V, (if v ∈ Wᶜ then (1 : ℝ) else 0) * xStar v :=
            Finset.sum_congr rfl fun v _ => by simp [M, ← hWrc, rootComp, hv]
          rw [this, hcomp_sum, hWt]; push_cast; ring
        · refine ⟨hiCut W, ?_⟩
          have : ∑ v : V, (M (Sum.inr U) v : ℝ) * xStar v = ∑ v : V, row W v * xStar v :=
            Finset.sum_congr rfl fun v _ => by simp [M, ← hWrc, rootComp, hv, row]
          rw [this, hWt]
    let rhs : R → ℤ := fun s => (hrow_int s).choose
    have hrhs_eq : ∀ s : R, ∑ v : V, (M s v : ℝ) * xStar v = (rhs s : ℝ) := fun s =>
      (hrow_int s).choose_spec
    let l' : V → ℤ := fun v => if xStar v = (hiC v : ℝ) then hiC v else loC v
    let u' : V → ℤ := fun v => if xStar v = (loC v : ℝ) then loC v else hiC v
    have hxStar_sub : xStar ∈ BoxPoly M l' u' rhs rhs :=
      ⟨fun v =>
        ⟨by dsimp only [l']; split_ifs with h
            · linarith
            · exact (hxStar_box.1 v).1,
         by dsimp only [u']; split_ifs with h
            · linarith
            · exact (hxStar_box.1 v).2⟩,
       fun s => by rw [hrhs_eq s]; exact ⟨le_rfl, le_rfl⟩⟩
    obtain ⟨z, hz_box, _⟩ := tu_box_polytope_exists_int_min hTU l' u' rhs rhs (fun _ => 0) ⟨xStar, hxStar_sub⟩
    -- Prove `z = xStar` by applying `hker` to `d = z - xStar`.
    have hz_eq_xStar : ∀ v : V, (z v : ℝ) = xStar v := by
      let d : V → ℝ := fun v => (z v : ℝ) - xStar v
      have hd_sum : ∑ v : V, d v = 0 := by
        have hU0 : (Finset.univ : Finset V) ∈ ℒ₁ := Finset.mem_insert_self _ _
        have hzU := le_antisymm (hz_box.2 (Sum.inl ⟨Finset.univ, hU0⟩)).2
          (hz_box.2 (Sum.inl ⟨Finset.univ, hU0⟩)).1
        have hxU := hrhs_eq (Sum.inl ⟨Finset.univ, hU0⟩)
        have hrew : ∀ y : V → ℝ, ∑ v : V, (M (Sum.inl ⟨Finset.univ, hU0⟩) v : ℝ) * y v = ∑ v : V, y v :=
          fun y => Finset.sum_congr rfl fun v _ => by simp [M]
        rw [hrew] at hzU hxU
        dsimp only [d]; rw [Finset.sum_sub_distrib]; linarith
      have hφ_zero_rc : ∀ U : Finset V, (U ∈ ℒ₁ ∨ U ∈ ℒ₂) →
          ∑ v : V, (if v ∈ U then (1 : ℝ) else 0) * d v = 0 := by
        intro U h1
        rcases h1 with hL1 | hL2
        · have hzU := le_antisymm (hz_box.2 (Sum.inl ⟨U, hL1⟩)).2 (hz_box.2 (Sum.inl ⟨U, hL1⟩)).1
          have hxU := hrhs_eq (Sum.inl ⟨U, hL1⟩)
          have hsub : ∑ v : V, (M (Sum.inl ⟨U, hL1⟩) v : ℝ) * d v = 0 := by
            dsimp only [d]; simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
          simpa [M] using hsub
        · have hzU := le_antisymm (hz_box.2 (Sum.inr ⟨U, hL2⟩)).2 (hz_box.2 (Sum.inr ⟨U, hL2⟩)).1
          have hxU := hrhs_eq (Sum.inr ⟨U, hL2⟩)
          have hsub : ∑ v : V, (M (Sum.inr ⟨U, hL2⟩) v : ℝ) * d v = 0 := by
            dsimp only [d]; simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
          simpa [M] using hsub
      let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun w => ∑ v : V, w v * d v
          map_add' := fun _ _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ => by ring }
      have hφ_of_rc : ∀ W : Finset V, (rootComp W ∈ ℒ₁ ∨ rootComp W ∈ ℒ₂) → φ (row W) = 0 := by
        intro W hmem
        have hzrc := hφ_zero_rc (rootComp W) hmem
        by_cases hv : v₀ ∈ W
        · simp only [rootComp, hv, ite_true] at hzrc
          have htot : ∑ v : V, ((if v ∈ Wᶜ then (1 : ℝ) else 0) + row W v) * d v = 0 := by
            have : ∑ v : V, ((if v ∈ Wᶜ then (1 : ℝ) else 0) + row W v) * d v = ∑ v : V, d v :=
              Finset.sum_congr rfl fun v _ => by by_cases h : v ∈ W <;> simp [row, h]
            rw [this, hd_sum]
          simp_rw [add_mul, Finset.sum_add_distrib] at htot
          change ∑ v : V, row W v * d v = 0; linarith
        · simp only [rootComp, hv, ite_false] at hzrc; exact hzrc
      have hd0 : d = 0 := by
        apply hker d
        · intro v hv
          have ⟨hlo, hhi⟩ := hz_box.1 v
          dsimp only [l', u'] at hlo hhi
          have hzeq : (z v : ℝ) = xStar v := by
            rcases hv with h | h
            · split_ifs at hlo hhi <;> linarith
            · split_ifs at hlo hhi <;> linarith
          simp [d, hzeq]
        · intro s hs
          cases s with
          | inl u_unit => cases u_unit; simpa [M₀] using hd_sum
          | inr U =>
            rw [hsum_row_eq U xStar] at hs
            rw [hsum_row_eq U d]
            rcases hs with hlo | hhi
            · have hmem : row U.1 ∈ Submodule.span ℝ (row '' (ℒcf : Set (Finset V))) := by
                rw [hℒspan]; exact Submodule.subset_span ⟨U.1, Finset.mem_filter.mpr ⟨U.2, hlo⟩, rfl⟩
              have hle : Submodule.span ℝ (row '' (ℒcf : Set (Finset V))) ≤ LinearMap.ker φ := by
                rw [Submodule.span_le]; rintro _ ⟨W, hW, rfl⟩
                exact hφ_of_rc W (Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rootComp hW)))
              exact hle hmem
            · have hmem : row U.1 ∈ Submodule.span ℝ (row '' (𝒰cf : Set (Finset V))) := by
                rw [h𝒰span]; exact Submodule.subset_span ⟨U.1, Finset.mem_filter.mpr ⟨U.2, hhi⟩, rfl⟩
              have hle : Submodule.span ℝ (row '' (𝒰cf : Set (Finset V))) ≤ LinearMap.ker φ := by
                rw [Submodule.span_le]; rintro _ ⟨W, hW, rfl⟩
                exact hφ_of_rc W (Or.inr (Finset.mem_image_of_mem rootComp hW))
              exact hle hmem
      intro v; have := congrFun hd0 v; dsimp only [d, Pi.zero_apply] at this; linarith
    -- Extract integer inequalities for `z` and `m - z`.
    have hz_lo : ∀ v : V, loC v ≤ z v := fun v => by
      have h := (hxStar_box.1 v).1; rw [← hz_eq_xStar v] at h; exact_mod_cast h
    have hz_hi : ∀ v : V, z v ≤ hiC v := fun v => by
      have h := (hxStar_box.1 v).2; rw [← hz_eq_xStar v] at h; exact_mod_cast h
    have hz_sum : ∑ v : V, z v = r := by
      have h : ((∑ v : V, z v : ℤ) : ℝ) = (r : ℝ) := by
        rw [Int.cast_sum, Finset.sum_congr rfl fun v _ => hz_eq_xStar v, hxStar_sum]
      exact_mod_cast h
    have hz_cut : ∀ U ∈ 𝒞, p U ≤ ∑ v ∈ U, z v ∧ ∑ v ∈ U, z v ≤ hiCut U := fun U hU => by
      have h := hxStar_box.2 (Sum.inr ⟨U, hU⟩)
      rw [hsum_row_eq ⟨U, hU⟩ xStar] at h
      have hsumU : ∑ v : V, row U v * xStar v = ((∑ v ∈ U, z v : ℤ) : ℝ) := by
        calc ∑ v : V, row U v * xStar v
            = ∑ v : V, row U v * (z v : ℝ) := Finset.sum_congr rfl fun v _ => by rw [hz_eq_xStar v]
          _ = ∑ v ∈ U, (z v : ℝ) := by simp [row, ite_mul, Finset.sum_ite_mem]
          _ = ((∑ v ∈ U, z v : ℤ) : ℝ) := by rw [Int.cast_sum]
      rw [hsumU] at h
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    refine ⟨z, ⟨fun v => ⟨(le_max_left _ _).trans (hz_lo v), (hz_hi v).trans (min_le_left _ _)⟩,
        hz_sum, fun U hU => (hz_cut U hU).1⟩,
      fun v => ⟨by have := (hz_hi v).trans (min_le_right _ _); omega,
                by have := (le_max_right _ _).trans (hz_lo v); omega⟩,
      by rw [Finset.sum_sub_distrib, hm_sum, hz_sum]; push_cast; ring,
      fun U hU => by
        rw [Finset.sum_sub_distrib]
        have := (hz_cut U hU).2
        dsimp only [hiCut] at this; omega⟩

/-- **Full Arbitrary-Multiplicity Crossing-Base Integer Decomposition Theorem (All `j ≥ 1`, All
Integral `m ∈ j • P`, Arbitrary Integer Box `l ≤ x ≤ u`):**
For EVERY crossing family `𝒞`, integer crossing-supermodular `p : Finset V → ℤ`, integer box
bounds `l, u : V → ℤ`, integer total `r : ℤ`, multiplicity `j ≥ 1`, and integral vector
`m : V → ℤ` satisfying `m ∈ j • P` (i.e., `j * l ≤ m ≤ j * u`, `∑ m = j * r`, and
`∀ U ∈ 𝒞, j * p U ≤ ∑_{v ∈ U} m v`), there exist `j` integral vectors `x : Fin j → V → ℤ` in `P`
whose sum equals `m`! -/
theorem crossing_supermodular_box_int_decomp
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (l u : V → ℤ) (r : ℤ) :
    ∀ (j : ℕ), 1 ≤ j → ∀ (m : V → ℤ),
      (∀ v : V, (j : ℤ) * l v ≤ m v ∧ m v ≤ (j : ℤ) * u v) →
      (∑ v : V, m v = (j : ℤ) * r) →
      (∀ U ∈ 𝒞, (j : ℤ) * p U ≤ ∑ v ∈ U, m v) →
      ∃ x : Fin j → V → ℤ,
        (∀ i : Fin j, InIntCrossingBaseBox 𝒞 p l u r (x i)) ∧
        (∀ v : V, ∑ i : Fin j, x i v = m v) := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ k ih =>
    intro _ m hbox hsum hcut
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun _ => m, fun _ => ⟨fun v => by simpa using hbox v, by simpa using hsum,
        fun U hU => by simpa using hcut U hU⟩, fun v => by simp⟩
    · have hk1 : 1 ≤ k := by omega
      obtain ⟨z, hzP, hm'_box, hm'_sum, hm'_cut⟩ :=
        crossing_supermodular_box_int_peel 𝒞 h𝒞 p hp l u r k hk1 m hbox hsum hcut
      obtain ⟨y, hyP, hy_sum⟩ := ih hk1 (fun v => m v - z v) hm'_box hm'_sum hm'_cut
      refine ⟨Fin.cons z y, fun i => ?_, fun v => ?_⟩
      · refine Fin.cases hzP hyP i
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hy_sum v]; ring

/-- **All-`j`, All-Multiplicity `{0, 1}`-Base Integer Decomposition on `E : Finset V`:**
For ANY `j ≥ 1` and ANY integral multiplicity vector `m : {v : V // v ∈ E} → ℕ` with `m ≤ j`,
`∑ m = j * r`, and `∀ U ∈ 𝒞, j * p U ≤ ∑_{a ∈ E ∩ U} m a`, there exist `j` bases
`B : Fin j → Finset {v : V // v ∈ E}` of `{B ⊆ E | |B| = r ∧ ∀ U ∈ 𝒞, p U ≤ |B ∩ U|}` covering
each `a : {v : V // v ∈ E}` with exact multiplicity `m a`. -/
theorem crossing_supermodular_finset_int_decomp
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r j : ℕ) (hj : 1 ≤ j)
    (m : {v : V // v ∈ E} → ℕ)
    (hm_le : ∀ a : {v : V // v ∈ E}, m a ≤ j)
    (hm_sum : ∑ a : {v : V // v ∈ E}, m a = j * r)
    (hm_cut : ∀ U ∈ 𝒞, (j : ℤ) * p U ≤ ∑ a ∈ Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U), (m a : ℤ)) :
    ∃ B : Fin j → Finset {v : V // v ∈ E},
      (∀ i : Fin j, (B i).card = r) ∧
      (∀ i : Fin j, ∀ U ∈ 𝒞, p U ≤ (((B i).filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ a : {v : V // v ∈ E}, (Finset.univ.filter fun i : Fin j => a ∈ B i).card = m a) := by
  let l : V → ℤ := fun _ => 0
  let u : V → ℤ := fun v => if v ∈ E then 1 else 0
  let mV : V → ℤ := fun v => if hv : v ∈ E then (m ⟨v, hv⟩ : ℤ) else 0
  have hmV_box : ∀ v : V, (j : ℤ) * l v ≤ mV v ∧ mV v ≤ (j : ℤ) * u v := fun v => by
    dsimp only [l, u, mV]; split_ifs with hv
    · exact ⟨by simp, by have := hm_le ⟨v, hv⟩; omega⟩
    · simp
  have hmV_sum : ∑ v : V, mV v = (j : ℤ) * (r : ℤ) := by
    have h1 : ∑ v : V, mV v = ∑ a : {v : V // v ∈ E}, (m a : ℤ) := by
      trans ∑ v ∈ E, mV v
      · symm; refine Finset.sum_subset (Finset.subset_univ E) fun v _ hv => by simp [mV, hv]
      · rw [← Finset.sum_attach E mV]
        refine Finset.sum_congr rfl fun a _ => by simp [mV, a.2]
    rw [h1]; exact_mod_cast hm_sum
  have hmV_cut : ∀ U ∈ 𝒞, (j : ℤ) * p U ≤ ∑ v ∈ U, mV v := fun U hU => by
    have h1 : ∑ v ∈ U, mV v =
        ∑ a ∈ Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U), (m a : ℤ) := by
      trans ∑ v ∈ E ∩ U, mV v
      · symm; refine Finset.sum_subset Finset.inter_subset_right fun v hvU hvNot => by
          have hvE : v ∉ E := fun h => hvNot (Finset.mem_inter.mpr ⟨h, hvU⟩)
          simp [mV, hvE]
      · refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_inter.mp hv).1⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun a ha => ⟨a.1, Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩, Subtype.ext rfl⟩)
          (fun v hv => by simp [mV, (Finset.mem_inter.mp hv).1])
    rw [h1]; exact hm_cut U hU
  obtain ⟨x, hxP, hx_sum⟩ :=
    crossing_supermodular_box_int_decomp 𝒞 h𝒞 p hp l u (r : ℤ) j hj mV hmV_box hmV_sum hmV_cut
  have hx_out : ∀ (i : Fin j) (v : V), v ∉ E → x i v = 0 := fun i v hv => by
    have ⟨hlo, hhi⟩ := (hxP i).1 v; dsimp only [l, u] at hlo hhi; simp [hv] at hhi; omega
  have hx_01 : ∀ (i : Fin j) (a : {v : V // v ∈ E}), x i a.1 = 0 ∨ x i a.1 = 1 := fun i a => by
    have ⟨hlo, hhi⟩ := (hxP i).1 a.1; dsimp only [l, u] at hlo hhi; simp [a.2] at hhi; omega
  let B : Fin j → Finset {v : V // v ∈ E} := fun i => Finset.univ.filter fun a => x i a.1 = 1
  have hsum_B : ∀ (i : Fin j) (U : Finset V),
      (((B i).filter fun a => a.1 ∈ U).card : ℤ) = ∑ v ∈ U, x i v := fun i U => by
    have h1 : ∑ v ∈ U, x i v = ∑ a ∈ Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U), x i a.1 := by
      trans ∑ v ∈ E ∩ U, x i v
      · symm; refine Finset.sum_subset Finset.inter_subset_right fun v hvU hvNot =>
          hx_out i v fun h => hvNot (Finset.mem_inter.mpr ⟨h, hvU⟩)
      · refine Finset.sum_bij (fun v hv => ⟨v, (Finset.mem_inter.mp hv).1⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun a ha => ⟨a.1, Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩, Subtype.ext rfl⟩)
          (fun _ _ => rfl)
    rw [h1]
    calc (((B i).filter fun a => a.1 ∈ U).card : ℤ)
        = ∑ a ∈ Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U),
            if x i a.1 = 1 then (1 : ℤ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext a; simp [B, and_comm]
      _ = ∑ a ∈ Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U), x i a.1 :=
          Finset.sum_congr rfl fun a _ => by rcases hx_01 i a with h | h <;> simp [h]
  refine ⟨B, fun i => ?_, fun i U hU => ?_, fun a => ?_⟩
  · have h := hsum_B i Finset.univ
    simp only [Finset.mem_univ, Finset.filter_true, (hxP i).2.1] at h
    exact_mod_cast h
  · rw [hsum_B i U]; exact (hxP i).2.2 U hU
  · have h : ((Finset.univ.filter fun i : Fin j => a ∈ B i).card : ℤ) = (m a : ℤ) := by
      calc ((Finset.univ.filter fun i : Fin j => a ∈ B i).card : ℤ)
          = ∑ i : Fin j, if x i a.1 = 1 then (1 : ℤ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext i; simp [B]
        _ = ∑ i : Fin j, x i a.1 :=
            Finset.sum_congr rfl fun i _ => by rcases hx_01 i a with h | h <;> simp [h]
        _ = mV a.1 := hx_sum a.1
        _ = (m a : ℤ) := by simp [mV, a.2]
    exact_mod_cast h

/-- **All-`j` Crossing-Supermodular Base Partition Theorem (`m ≡ 1`):**
If `j ≥ 1`, `|E| = j * r`, and `∀ U ∈ 𝒞, j * p U ≤ |E ∩ U|`, then `E` partitions into `j`
pairwise disjoint bases `B : Fin j → Finset {v : V // v ∈ E}` of the crossing-supermodular base
matroid. -/
theorem crossing_supermodular_j_base_partition
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r j : ℕ) (hj : 1 ≤ j)
    (hcard : E.card = j * r)
    (hfeas : ∀ U ∈ 𝒞, (j : ℤ) * p U ≤ ((E ∩ U).card : ℤ)) :
    ∃ B : Fin j → Finset {v : V // v ∈ E},
      (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂)) ∧
      (Finset.univ.biUnion B = Finset.univ) ∧
      (∀ i : Fin j, (B i).card = r) ∧
      (∀ i : Fin j, ∀ U ∈ 𝒞, p U ≤ (((B i).filter fun a => a.1 ∈ U).card : ℤ)) := by
  have hm_sum : ∑ _a : {v : V // v ∈ E}, (1 : ℕ) = j * r := by
    simp [hcard]
  have hm_cut : ∀ U ∈ 𝒞, (j : ℤ) * p U ≤
      ∑ _a ∈ Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U), (1 : ℤ) := fun U hU => by
    have hbij : (Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U)).card = (E ∩ U).card :=
      Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_inter.mp hv).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).2⟩, rfl⟩)
    have hsum : (∑ _a ∈ Finset.univ.filter (fun a : {v : V // v ∈ E} => a.1 ∈ U), (1 : ℤ)) =
        ((E ∩ U).card : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hbij]
    rw [hsum]
    exact hfeas U hU
  obtain ⟨B, hB_card, hB_cut, hB_mult⟩ :=
    crossing_supermodular_finset_int_decomp 𝒞 h𝒞 p hp E r j hj (fun _ => 1) (fun _ => hj) hm_sum hm_cut
  refine ⟨B, fun i₁ i₂ hne => Finset.disjoint_left.mpr fun a h1 h2 => ?_, ?_, hB_card, hB_cut⟩
  · have hpair : ({i₁, i₂} : Finset (Fin j)) ⊆ Finset.univ.filter fun i => a ∈ B i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
      · rw [Finset.mem_singleton.mp hi2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair hne, hB_mult a] at hc
    omega
  · ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hpos : 0 < (Finset.univ.filter fun i : Fin j => a ∈ B i).card := by rw [hB_mult a]; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Explicit `j = 2` specialization of `crossing_supermodular_j_base_partition`. -/
theorem crossing_supermodular_two_base_partition
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ) (hcard : E.card = 2 * r)
    (hfeas : ∀ U ∈ 𝒞, 2 * p U ≤ ((E ∩ U).card : ℤ)) :
    ∃ B₀ B₁ : Finset {v : V // v ∈ E},
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧
      B₀.card = r ∧ B₁.card = r ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₀.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₁.filter fun a => a.1 ∈ U).card : ℤ)) := by
  obtain ⟨B, hdisj, hcov, hbc, hcut⟩ :=
    crossing_supermodular_j_base_partition 𝒞 h𝒞 p hp E r 2 (by omega) hcard (by simpa using hfeas)
  refine ⟨B 0, B 1, hdisj 0 1 (by decide), ?_, hbc 0, hbc 1, hcut 0, hcut 1⟩
  ext a
  have ha := Finset.mem_biUnion.mp (hcov.symm ▸ Finset.mem_univ a)
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rcases ha with ⟨i, _, hi⟩
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- Explicit `j = 3` specialization of `crossing_supermodular_j_base_partition`:
if `|E| = 3r` and every `U ∈ 𝒞` satisfies `3 * p U ≤ |E ∩ U|`, then `E` partitions into three
pairwise disjoint bases `B₀, B₁, B₂` of the crossing-supermodular base matroid. -/
theorem crossing_supermodular_three_base_decomp
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ) (hcard : E.card = 3 * r)
    (hfeas : ∀ U ∈ 𝒞, 3 * p U ≤ ((E ∩ U).card : ℤ)) :
    ∃ B₀ B₁ B₂ : Finset {v : V // v ∈ E},
      Disjoint B₀ B₁ ∧ Disjoint B₀ B₂ ∧ Disjoint B₁ B₂ ∧
      B₀ ∪ B₁ ∪ B₂ = Finset.univ ∧
      B₀.card = r ∧ B₁.card = r ∧ B₂.card = r ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₀.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₁.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₂.filter fun a => a.1 ∈ U).card : ℤ)) := by
  obtain ⟨B, hdisj, hcov, hbc, hcut⟩ :=
    crossing_supermodular_j_base_partition 𝒞 h𝒞 p hp E r 3 (by omega) hcard (by simpa using hfeas)
  refine ⟨B 0, B 1, B 2, hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    ?_, hbc 0, hbc 1, hbc 2, hcut 0, hcut 1, hcut 2⟩
  ext a
  have ha := Finset.mem_biUnion.mp (hcov.symm ▸ Finset.mem_univ a)
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rcases ha with ⟨i, _, hi⟩
  fin_cases i
  · exact Or.inl (Or.inl hi)
  · exact Or.inl (Or.inr hi)
  · exact Or.inr hi

end AllJCrossingBaseDecomp

end WeightedPolymatroidAndAllJDecomp

end DATG.Core.MatroidIntersection
