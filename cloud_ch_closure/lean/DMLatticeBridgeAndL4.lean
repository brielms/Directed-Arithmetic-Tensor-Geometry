/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# DM Tight-Subset Lattice (Theorems L1 & L2), Exact Bridge (Theorem B1), No-Pruning Lemma,
and Characteristic-Free `L4 > L3` Subspace Separation

This completely self-contained pure-Mathlib module formalizes three unified structural pillars over
an arbitrary field `K`:

1. **Section 1 — Dulmage–Mendelsohn Tight-Subset Lattice (`L1`, `L2`) & Exact Bridge (`B1`):**
   - For any finite-dimensional `DMSystem K V W` satisfying Rado / PQ-admissibility
     (`b * |J| ≤ finrank (L_span J)`) and global tightness (`finrank (L_span univ) = b * |V|`):
     - **DM Theorem L1** (`isTight_empty`, `isTight_univ`, `isTight_inter_and_union`,
       `L_span_inter_eq_inf`): tight subsets form a distributive sublattice of `Finset V` with
       exact subspace intersection `L_span (J₁ ∩ J₂) = L_span J₁ ⊓ L_span J₂`.
     - Canonical Birkhoff / DM closures `JStar`, `JLess`, `DMComp` with `isTight_JStar`,
       `isTight_JLess`, `mem_DMComp_self`, and `singleton_DMComp_iff`.
     - **Theorem B1** (`finrank_ker_sumMap_eq`, `ker_sumMap_hits_target_iff`,
       `theoremB1_exact_dm_equivalence`): exact equivalence between Theorem C closing root `i`
       at some `J ∌ i` and `DMComp i = {i} ∧ K_sub i ≤ L_span (JLess i)`, with `JLess i` as the
       unique inclusion-minimal closing subset.
     - **DM Theorem L2** (`dm_theorem_L2_singleton_step`): whenever a coordinate projection `π`
       cuts out `K_sub i` inside `L_sub i` and vanishes on `L_span (JLess i)`, `DMComp i = {i}`
       forces `K_sub i = L_span (JLess i) ⊓ L_sub i` and closes Theorem C at `J = JLess i`.
     - **`SING_IN_A_FAIL` Determinant Obstruction** (`direct_sum_of_singleton_DMComp`,
       `nonZero_head_component_of_not_le_JLess`): if `DMComp i = {i}` and
       `¬ (K_sub i ≤ L_span (JLess i))`, then for any `b`-dimensional head block `P_i ≤ L_sub i`
       disjoint from `L_span (JLess i)`, some `w ∈ K_sub i` decomposes uniquely as `w = u_J + u_i`
       with `u_J ∈ L_span (JLess i)`, `u_i ∈ P_i`, and `u_i ≠ 0`.
     - **Trivial-Lattice Obstruction** (`trivial_tight_lattice_implies_all_pos_and_all_fail`):
       when `2 ≤ |V|` and only `∅, univ` are tight, every `d_i > 0` and Theorem C fails at every
       root `i` and every `J ∌ i`.
     - **Combinatorial `B = A^2` Identity** (`aVal_eq_M3_row_of_c3Free`): for any reflexive
       antisymmetric `C_3`-free `A`, `3 * |N_i| - |N_i A^2| = 2 * |N_i| - |S_i| - |T_i|`.

2. **Section 2 — Universal No-Pruning Lemma (Valid Across `L2`, `L3`, and `L4`):**
   - `finrank_sup_add_le_of_le`: Grassmann modular subadditivity
     `finrank (A ⊔ B) + finrank C ≤ finrank (A ⊔ C) + finrank B` whenever `C ≤ B`.
   - `no_pruning_lemma` and `no_pruning_lemma_finset`: replacing `U v₀` by `W v₀` (for any vertex
     `v₀` with `|{z | B v₀ z}| ≤ m`) never decreases `subspaceScore B m`.

3. **Section 3 — Characteristic-Free `L4 > L3` Non-Graphic Subspace Separation Over EVERY Field:**
   - On `W4 K ≤ (Fin 4 → K)` (`finrank = 3`), with graphic 2-planes
     `S1 = span {e 0 - e 2, e 1 - e 3}` and `S2 = span {e 0 - e 3, e 1 - e 2}`, proves over
     **every** field `K` (including `char K = 2`):
     - `S1_inf_S2_eq_ellStar`: `S1 K ⊓ S2 K = ellStar K = span {(1, 1, -1, -1)}`.
     - `ellStar_no_pair_diff` and `not_isGraphic_ellStar`: `ellStar K` contains no nonzero
       pair-difference `e a - e b` and is not a graphic subspace.
     - `gadgetScore_ellStar_eq_one` (`= 1`) and `gadgetScore_le_zero_of_isGraphic` (`≤ 0`).
     - `L4_strictly_beats_L3_char_free` and `subspaceScore_L4_strictly_beats_all_graphic_tuples`:
       strict separation between non-graphic `L4` subspaces and all graphic `L3` subspaces over
       every field `K`, lifted to full `subspaceScore` via `no_pruning_lemma`.
-/

open scoped BigOperators

namespace DMLatticeBridgeAndL4

/-! ## Section 1: DM Tight-Subset Lattice (Theorems L1 & L2) & Exact Bridge (Theorem B1) -/

section DMLatticeAndBridge

/-- Abstract finite-dimensional Rado / PQ-admissible linear system over a field `K`, modeling the
local subspaces `K_sub j ≤ L_sub j ≤ W` with `dim L_sub j = b + d j`, `dim K_sub j = d j`,
Rado lower bound `b * |J| ≤ dim (L_span J)`, and global tightness `dim (L_span univ) = b * |V|`. -/
structure DMSystem (K : Type*) [Field K] (V : Type*) [Fintype V] [DecidableEq V]
    (W : Type*) [AddCommGroup W] [Module K W] [FiniteDimensional K W] where
  /-- Uniform block dimension `b` (representing `k * r`). -/
  b : ℕ
  /-- Local excess dimensions `d j` (representing `r * a_j`). -/
  d : V → ℕ
  /-- Local row subspaces `L_sub j ≤ W`. -/
  L_sub : V → Submodule K W
  /-- Local kernel subspaces `K_sub j ≤ L_sub j`. -/
  K_sub : V → Submodule K W
  /-- Inclusion `K_sub j ≤ L_sub j`. -/
  K_le_L : ∀ j : V, K_sub j ≤ L_sub j
  /-- Local subspace dimension `finrank K (L_sub j) = b + d j`. -/
  finrank_L : ∀ j : V, Module.finrank K (L_sub j) = b + d j
  /-- Local kernel dimension `finrank K (K_sub j) = d j`. -/
  finrank_K : ∀ j : V, Module.finrank K (K_sub j) = d j
  /-- Rado / PQ-admissibility: `b * |J| ≤ finrank K (L_span J)` for every `J : Finset V`. -/
  hRado : ∀ J : Finset V, b * J.card ≤ Module.finrank K ↥(⨆ j ∈ J, L_sub j)
  /-- Global tightness: `finrank K (L_span univ) = b * |V|`. -/
  hGlobal : Module.finrank K ↥(⨆ j ∈ (Finset.univ : Finset V), L_sub j) = b * Fintype.card V

variable {K : Type*} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Span `L_span J = ⨆ j ∈ J, L_sub j` of local subspaces over a subset `J : Finset V`. -/
def DMSystem.L_span (S : DMSystem K V W) (J : Finset V) : Submodule K W :=
  ⨆ j ∈ J, S.L_sub j

/-- Tightness predicate `IsTight J : finrank K (L_span J) = b * |J|`. -/
def DMSystem.IsTight (S : DMSystem K V W) (J : Finset V) : Prop :=
  Module.finrank K (S.L_span J) = S.b * J.card

private lemma L_span_empty (S : DMSystem K V W) : S.L_span ∅ = ⊥ := by
  simp [DMSystem.L_span]

private lemma L_span_singleton (S : DMSystem K V W) (i : V) :
    S.L_span {i} = S.L_sub i := by
  simp [DMSystem.L_span]

private lemma L_span_mono (S : DMSystem K V W) {J₁ J₂ : Finset V} (h : J₁ ⊆ J₂) :
    S.L_span J₁ ≤ S.L_span J₂ := by
  unfold DMSystem.L_span
  exact iSup₂_le fun j hj => le_biSup S.L_sub (h hj)

private lemma L_span_union (S : DMSystem K V W) (J₁ J₂ : Finset V) :
    S.L_span (J₁ ∪ J₂) = S.L_span J₁ ⊔ S.L_span J₂ := by
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    rcases Finset.mem_union.mp hj with h₁ | h₂
    · exact le_trans (le_biSup S.L_sub h₁) le_sup_left
    · exact le_trans (le_biSup S.L_sub h₂) le_sup_right
  · refine sup_le ?_ ?_
    · exact L_span_mono S Finset.subset_union_left
    · exact L_span_mono S Finset.subset_union_right

private lemma L_span_inter_le (S : DMSystem K V W) (J₁ J₂ : Finset V) :
    S.L_span (J₁ ∩ J₂) ≤ S.L_span J₁ ⊓ S.L_span J₂ :=
  le_inf (L_span_mono S Finset.inter_subset_left) (L_span_mono S Finset.inter_subset_right)

private lemma L_span_insert (S : DMSystem K V W) (i : V) (J : Finset V) :
    S.L_span (insert i J) = S.L_sub i ⊔ S.L_span J := by
  rw [← Finset.singleton_union, L_span_union, L_span_singleton]

private lemma L_sub_le_L_span (S : DMSystem K V W) {i : V} {J : Finset V} (hi : i ∈ J) :
    S.L_sub i ≤ S.L_span J :=
  le_biSup S.L_sub hi

/-- The empty set is always tight. -/
theorem isTight_empty (S : DMSystem K V W) : S.IsTight ∅ := by
  simp [DMSystem.IsTight, L_span_empty]

/-- The full vertex set `Finset.univ` is tight by global tightness. -/
theorem isTight_univ (S : DMSystem K V W) : S.IsTight Finset.univ := by
  unfold DMSystem.IsTight DMSystem.L_span
  rw [Finset.card_univ]
  exact S.hGlobal

/-- **DM Theorem L1 (Tight-Subset Distributive Sublattice):**
If `J₁` and `J₂` are tight, then both `J₁ ∩ J₂` and `J₁ ∪ J₂` are tight. -/
theorem isTight_inter_and_union (S : DMSystem K V W) {J₁ J₂ : Finset V}
    (h₁ : S.IsTight J₁) (h₂ : S.IsTight J₂) :
    S.IsTight (J₁ ∩ J₂) ∧ S.IsTight (J₁ ∪ J₂) := by
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq (S.L_span J₁) (S.L_span J₂)
  have hCard := Finset.card_union_add_card_inter J₁ J₂
  have hUnion : S.L_span (J₁ ∪ J₂) = S.L_span J₁ ⊔ S.L_span J₂ := L_span_union S J₁ J₂
  have hInterLe : S.L_span (J₁ ∩ J₂) ≤ S.L_span J₁ ⊓ S.L_span J₂ := L_span_inter_le S J₁ J₂
  have hRadoU : S.b * (J₁ ∪ J₂).card ≤ Module.finrank K (S.L_span (J₁ ∪ J₂)) := S.hRado (J₁ ∪ J₂)
  have hRadoI : S.b * (J₁ ∩ J₂).card ≤ Module.finrank K (S.L_span (J₁ ∩ J₂)) := S.hRado (J₁ ∩ J₂)
  have hMono : Module.finrank K (S.L_span (J₁ ∩ J₂)) ≤
      Module.finrank K ↥(S.L_span J₁ ⊓ S.L_span J₂) := Submodule.finrank_mono hInterLe
  have hSum : S.b * (J₁ ∪ J₂).card + S.b * (J₁ ∩ J₂).card =
      S.b * J₁.card + S.b * J₂.card := by
    rw [← mul_add, hCard, mul_add]
  rw [h₁, h₂, ← hUnion] at hGrass
  constructor <;> unfold DMSystem.IsTight <;> omega

/-- **DM Theorem L1 (Exact Subspace Intersection):**
For any two tight subsets `J₁, J₂`, `L_span (J₁ ∩ J₂) = L_span J₁ ⊓ L_span J₂`. -/
theorem L_span_inter_eq_inf (S : DMSystem K V W) {J₁ J₂ : Finset V}
    (h₁ : S.IsTight J₁) (h₂ : S.IsTight J₂) :
    S.L_span (J₁ ∩ J₂) = S.L_span J₁ ⊓ S.L_span J₂ := by
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq (S.L_span J₁) (S.L_span J₂)
  have hCard := Finset.card_union_add_card_inter J₁ J₂
  have hUnion : S.L_span (J₁ ∪ J₂) = S.L_span J₁ ⊔ S.L_span J₂ := L_span_union S J₁ J₂
  have hInterLe : S.L_span (J₁ ∩ J₂) ≤ S.L_span J₁ ⊓ S.L_span J₂ := L_span_inter_le S J₁ J₂
  have hTight := isTight_inter_and_union S h₁ h₂
  have hSum : S.b * (J₁ ∪ J₂).card + S.b * (J₁ ∩ J₂).card =
      S.b * J₁.card + S.b * J₂.card := by
    rw [← mul_add, hCard, mul_add]
  have hFinEq : Module.finrank K (S.L_span (J₁ ∩ J₂)) =
      Module.finrank K ↥(S.L_span J₁ ⊓ S.L_span J₂) := by
    have hT₁ : Module.finrank K (S.L_span (J₁ ∩ J₂)) = S.b * (J₁ ∩ J₂).card := hTight.1
    have hT₂ : Module.finrank K (S.L_span (J₁ ∪ J₂)) = S.b * (J₁ ∪ J₂).card := hTight.2
    rw [h₁, h₂, ← hUnion, hT₂] at hGrass
    omega
  exact Submodule.eq_of_le_of_finrank_eq hInterLe hFinEq

open Classical in
/-- Canonical Birkhoff / DM closure `J^*(i)`: intersection of all tight subsets containing `i`. -/
noncomputable def DMSystem.JStar (S : DMSystem K V W) (i : V) : Finset V :=
  Finset.univ.filter (fun v => ∀ J : Finset V, S.IsTight J → i ∈ J → v ∈ J)

open Classical in
/-- Canonical Birkhoff / DM strict predecessor closure `J^<(i)`: union of all tight subsets
`J ⊆ J^*(i)` not containing `i`. -/
noncomputable def DMSystem.JLess (S : DMSystem K V W) (i : V) : Finset V :=
  Finset.univ.filter (fun v => ∃ J : Finset V, S.IsTight J ∧ J ⊆ S.JStar i ∧ i ∉ J ∧ v ∈ J)

/-- Canonical Dulmage–Mendelsohn component `DMComp i = J^*(i) \ J^<(i)`. -/
noncomputable def DMSystem.DMComp (S : DMSystem K V W) (i : V) : Finset V :=
  S.JStar i \ S.JLess i

private lemma mem_JStar (S : DMSystem K V W) {i v : V} :
    v ∈ S.JStar i ↔ ∀ J : Finset V, S.IsTight J → i ∈ J → v ∈ J := by
  simp [DMSystem.JStar]

private lemma mem_JLess (S : DMSystem K V W) {i v : V} :
    v ∈ S.JLess i ↔ ∃ J : Finset V, S.IsTight J ∧ J ⊆ S.JStar i ∧ i ∉ J ∧ v ∈ J := by
  simp [DMSystem.JLess]

private lemma mem_JStar_self (S : DMSystem K V W) (i : V) : i ∈ S.JStar i := by
  rw [mem_JStar]
  intro _ _ hi
  exact hi

private lemma JStar_subset_of_isTight (S : DMSystem K V W) {i : V} {J : Finset V}
    (hJ : S.IsTight J) (hi : i ∈ J) : S.JStar i ⊆ J := by
  intro v hv
  exact (mem_JStar S).mp hv J hJ hi

private lemma JLess_subset_JStar (S : DMSystem K V W) (i : V) : S.JLess i ⊆ S.JStar i := by
  intro v hv
  obtain ⟨J, _, hJsub, _, hvJ⟩ := (mem_JLess S).mp hv
  exact hJsub hvJ

private lemma not_mem_JLess_self (S : DMSystem K V W) (i : V) : i ∉ S.JLess i := by
  intro hi
  obtain ⟨J, _, _, hiJ, hiJ'⟩ := (mem_JLess S).mp hi
  exact hiJ hiJ'

private lemma subset_JLess_of_isTight (S : DMSystem K V W) {i : V} {J : Finset V}
    (hJ : S.IsTight J) (hsub : J ⊆ S.JStar i) (hi : i ∉ J) : J ⊆ S.JLess i := by
  intro v hv
  exact (mem_JLess S).mpr ⟨J, hJ, hsub, hi, hv⟩

private lemma isTight_inter_family (S : DMSystem K V W) (F : Finset (Finset V))
    (hne : F.Nonempty) (hF : ∀ J ∈ F, S.IsTight J) :
    S.IsTight (Finset.univ.filter (fun v => ∀ J ∈ F, v ∈ J)) := by
  induction F using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert J₀ F' hnotmem ih =>
    have hJ₀ : S.IsTight J₀ := hF J₀ (Finset.mem_insert_self J₀ F')
    by_cases hF'ne : F'.Nonempty
    · have hTail : S.IsTight (Finset.univ.filter (fun v => ∀ J ∈ F', v ∈ J)) :=
        ih hF'ne (fun J hJ => hF J (Finset.mem_insert_of_mem hJ))
      have hEq : Finset.univ.filter (fun v => ∀ J ∈ insert J₀ F', v ∈ J) =
          J₀ ∩ Finset.univ.filter (fun v => ∀ J ∈ F', v ∈ J) := by
        ext v
        simp [Finset.mem_insert, forall_eq_or_imp]
      rw [hEq]
      exact (isTight_inter_and_union S hJ₀ hTail).1
    · rw [Finset.not_nonempty_iff_eq_empty] at hF'ne
      subst hF'ne
      have hEq : Finset.univ.filter (fun v => ∀ J ∈ insert J₀ (∅ : Finset (Finset V)), v ∈ J) =
          J₀ := by
        ext v
        simp
      rw [hEq]
      exact hJ₀

private lemma isTight_biUnion_family (S : DMSystem K V W) (F : Finset (Finset V))
    (hF : ∀ J ∈ F, S.IsTight J) :
    S.IsTight (F.biUnion id) := by
  induction F using Finset.induction_on with
  | empty =>
    simpa using isTight_empty S
  | @insert J₀ F' hnotmem ih =>
    have hJ₀ : S.IsTight J₀ := hF J₀ (Finset.mem_insert_self J₀ F')
    have hTail : S.IsTight (F'.biUnion id) :=
      ih (fun J hJ => hF J (Finset.mem_insert_of_mem hJ))
    rw [Finset.biUnion_insert]
    exact (isTight_inter_and_union S hJ₀ hTail).2

/-- The canonical closure `J^*(i)` is tight. -/
theorem isTight_JStar (S : DMSystem K V W) (i : V) : S.IsTight (S.JStar i) := by
  classical
  let F : Finset (Finset V) := Finset.univ.filter (fun J => S.IsTight J ∧ i ∈ J)
  have hne : F.Nonempty := ⟨Finset.univ, by simp [F, isTight_univ S]⟩
  have hF : ∀ J ∈ F, S.IsTight J := fun J hJ => (Finset.mem_filter.mp hJ).2.1
  have hEq : S.JStar i = Finset.univ.filter (fun v => ∀ J ∈ F, v ∈ J) := by
    ext v
    simp [F, mem_JStar]
  rw [hEq]
  exact isTight_inter_family S F hne hF

/-- The canonical predecessor closure `J^<(i)` is tight. -/
theorem isTight_JLess (S : DMSystem K V W) (i : V) : S.IsTight (S.JLess i) := by
  classical
  let F : Finset (Finset V) :=
    Finset.univ.filter (fun J => S.IsTight J ∧ J ⊆ S.JStar i ∧ i ∉ J)
  have hF : ∀ J ∈ F, S.IsTight J := fun J hJ => (Finset.mem_filter.mp hJ).2.1
  have hEq : S.JLess i = F.biUnion id := by
    ext v
    simp [F, mem_JLess, and_assoc]
  rw [hEq]
  exact isTight_biUnion_family S F hF

/-- Every vertex belongs to its own DM component `DMComp i`. -/
theorem mem_DMComp_self (S : DMSystem K V W) (i : V) : i ∈ S.DMComp i :=
  Finset.mem_sdiff.mpr ⟨mem_JStar_self S i, not_mem_JLess_self S i⟩

/-- Singleton DM component characterization: `DMComp i = {i} ↔ J^<(i) = (J^*(i)).erase i`. -/
theorem singleton_DMComp_iff (S : DMSystem K V W) (i : V) :
    S.DMComp i = {i} ↔ S.JLess i = (S.JStar i).erase i := by
  constructor
  · intro hDM
    ext v
    simp only [Finset.mem_erase]
    constructor
    · intro hv
      exact ⟨fun hvi => not_mem_JLess_self S i (hvi ▸ hv), JLess_subset_JStar S i hv⟩
    · rintro ⟨hne, hv⟩
      by_contra hnot
      have hmem : v ∈ S.DMComp i := Finset.mem_sdiff.mpr ⟨hv, hnot⟩
      rw [hDM, Finset.mem_singleton] at hmem
      exact hne hmem
  · intro hErase
    ext v
    simp only [DMSystem.DMComp, Finset.mem_sdiff, hErase, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hnot⟩
      by_contra hne
      exact hnot ⟨hne, hv⟩
    · rintro rfl
      exact ⟨mem_JStar_self S v, fun h => h.1 rfl⟩

/-- Exact Theorem C sum-map for root `i` and subset `J`:
`(x, y) ↦ x + ∑ j : J, y j` from `K_sub i × ∏ j : J, L_sub j` into `W`. -/
def DMSystem.sumMap (S : DMSystem K V W) (i : V) (J : Finset V) :
    (↥(S.K_sub i) × (∀ j : ↥J, ↥(S.L_sub j.1))) →ₗ[K] W where
  toFun p := p.1.1 + ∑ j : ↥J, (p.2 j).1
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
      Finset.sum_add_distrib]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply,
      RingHom.id_apply, smul_add, Finset.smul_sum]

private lemma range_sumMap (S : DMSystem K V W) (i : V) (J : Finset V) :
    LinearMap.range (S.sumMap i J) = S.K_sub i ⊔ S.L_span J := by
  apply le_antisymm
  · rintro w ⟨⟨x, y⟩, rfl⟩
    refine add_mem (Submodule.mem_sup_left x.2) ?_
    refine Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.mem_sup_right (L_sub_le_L_span S j.2 (y j).2)
  · refine sup_le ?_ ?_
    · intro x hx
      refine ⟨(⟨x, hx⟩, 0), ?_⟩
      simp [DMSystem.sumMap]
    · refine iSup₂_le fun j hj x hx => ?_
      let y : ∀ k : ↥J, ↥(S.L_sub k.1) := fun k =>
        if h : k.1 = j then ⟨x, h ▸ hx⟩ else 0
      refine ⟨(0, y), ?_⟩
      have hsum : ∑ k : ↥J, (y k).1 = x := by
        rw [Finset.sum_eq_single (⟨j, hj⟩ : ↥J)]
        · simp [y]
        · intro k _ hkne
          have hk : k.1 ≠ j := fun h => hkne (Subtype.ext h)
          simp [y, hk]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      simpa [DMSystem.sumMap] using hsum

/-- Lower bound `b * |J| ≤ finrank K (K_sub i ⊔ L_span J)` from Rado admissibility. -/
theorem b_mul_card_le_finrank_K_sup_L_span (S : DMSystem K V W) (i : V) (J : Finset V) :
    S.b * J.card ≤ Module.finrank K ↥(S.K_sub i ⊔ S.L_span J) :=
  le_trans (S.hRado J) (Submodule.finrank_mono le_sup_right)

/-- **Theorem B1 (Rank–Nullity Identity for the Sum-Map):**
`finrank (ker (sumMap i J)) + (finrank (K_sub i ⊔ L_span J) - b * |J|) = d i + ∑ j ∈ J, d j`. -/
theorem finrank_ker_sumMap_eq (S : DMSystem K V W) (i : V) (J : Finset V) :
    Module.finrank K (LinearMap.ker (S.sumMap i J)) +
      (Module.finrank K ↥(S.K_sub i ⊔ S.L_span J) - S.b * J.card) =
        S.d i + ∑ j ∈ J, S.d j := by
  have hRN := LinearMap.finrank_range_add_finrank_ker (S.sumMap i J)
  have hRange := range_sumMap S i J
  have hDom : Module.finrank K (↥(S.K_sub i) × (∀ j : ↥J, ↥(S.L_sub j.1))) =
      S.d i + S.b * J.card + ∑ j ∈ J, S.d j := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, S.finrank_K i]
    have hPi : ∑ j : ↥J, Module.finrank K (S.L_sub j.1) =
        S.b * J.card + ∑ j ∈ J, S.d j := by
      calc
        ∑ j : ↥J, Module.finrank K (S.L_sub j.1)
            = ∑ j : ↥J, (S.b + S.d j.1) :=
              Finset.sum_congr rfl fun j _ => S.finrank_L j.1
        _ = ∑ j ∈ J, (S.b + S.d j) := Finset.sum_coe_sort J (fun j => S.b + S.d j)
        _ = ∑ _j ∈ J, S.b + ∑ j ∈ J, S.d j := Finset.sum_add_distrib
        _ = S.b * J.card + ∑ j ∈ J, S.d j := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hPi]
    omega
  have hLe := b_mul_card_le_finrank_K_sup_L_span S i J
  rw [hRange, hDom] at hRN
  omega

/-- **Theorem B1 (Exact Kernel Target Characterization):**
`finrank (ker (sumMap i J)) = d i + ∑ j ∈ J, d j ↔ IsTight J ∧ K_sub i ≤ L_span J`. -/
theorem ker_sumMap_hits_target_iff (S : DMSystem K V W) (i : V) (J : Finset V) :
    Module.finrank K (LinearMap.ker (S.sumMap i J)) = S.d i + ∑ j ∈ J, S.d j ↔
      S.IsTight J ∧ S.K_sub i ≤ S.L_span J := by
  have hEq := finrank_ker_sumMap_eq S i J
  have hRado : S.b * J.card ≤ Module.finrank K (S.L_span J) := S.hRado J
  have hMono : Module.finrank K (S.L_span J) ≤
      Module.finrank K ↥(S.K_sub i ⊔ S.L_span J) := Submodule.finrank_mono le_sup_right
  constructor
  · intro hHit
    have hTight : S.IsTight J := by
      unfold DMSystem.IsTight
      omega
    have hSupFin : Module.finrank K (S.L_span J) =
        Module.finrank K ↥(S.K_sub i ⊔ S.L_span J) := by
      have : Module.finrank K (S.L_span J) = S.b * J.card := hTight
      omega
    have hSupEq : S.L_span J = S.K_sub i ⊔ S.L_span J :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right hSupFin
    have hKLe : S.K_sub i ≤ S.L_span J := sup_eq_right.mp hSupEq.symm
    exact ⟨hTight, hKLe⟩
  · rintro ⟨hTight, hKLe⟩
    have hSup : S.K_sub i ⊔ S.L_span J = S.L_span J := sup_eq_right.mpr hKLe
    have hFin : Module.finrank K ↥(S.K_sub i ⊔ S.L_span J) = S.b * J.card := by
      rw [hSup]
      exact hTight
    omega

private lemma isTight_insert_of_K_le_L_span (S : DMSystem K V W) {i : V} {J : Finset V}
    (hi : i ∉ J) (hTight : S.IsTight J) (hKLe : S.K_sub i ≤ S.L_span J) :
    S.IsTight (insert i J) := by
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq (S.L_sub i) (S.L_span J)
  have hInfLe : S.K_sub i ≤ S.L_sub i ⊓ S.L_span J := le_inf (S.K_le_L i) hKLe
  have hInfFin : S.d i ≤ Module.finrank K ↥(S.L_sub i ⊓ S.L_span J) := by
    rw [← S.finrank_K i]
    exact Submodule.finrank_mono hInfLe
  have hIns : S.L_span (insert i J) = S.L_sub i ⊔ S.L_span J := L_span_insert S i J
  have hRado : S.b * (insert i J).card ≤ Module.finrank K (S.L_span (insert i J)) :=
    S.hRado (insert i J)
  have hCard : (insert i J).card = J.card + 1 := Finset.card_insert_of_notMem hi
  rw [S.finrank_L i, hTight, ← hIns] at hGrass
  unfold DMSystem.IsTight
  rw [hCard, mul_add, mul_one] at hRado ⊢
  omega

/-- **Theorem B1 (Exact Structural Bridge: Theorem C ⇔ DM Tight Lattice):**
For every root `i : V`:
1. Theorem C closes `i` at some `J ∌ i` if and only if `DMComp i = {i}` and
   `K_sub i ≤ L_span (J^<(i))`.
2. Every closing subset `J` (`i ∉ J`, `IsTight J`, `K_sub i ≤ L_span J`) contains `J^<(i)`,
   so `J^<(i)` is the unique inclusion-minimal closing subset whenever closing succeeds. -/
theorem theoremB1_exact_dm_equivalence (S : DMSystem K V W) (i : V) :
    ((∃ J : Finset V, i ∉ J ∧
        Module.finrank K (LinearMap.ker (S.sumMap i J)) = S.d i + ∑ j ∈ J, S.d j) ↔
      (S.DMComp i = {i} ∧ S.K_sub i ≤ S.L_span (S.JLess i))) ∧
    (∀ J : Finset V, i ∉ J → S.IsTight J → S.K_sub i ≤ S.L_span J → S.JLess i ⊆ J) := by
  have hMinAndDM : ∀ J : Finset V, i ∉ J → S.IsTight J → S.K_sub i ≤ S.L_span J →
      S.DMComp i = {i} ∧ S.K_sub i ≤ S.L_span (S.JLess i) ∧ S.JLess i ⊆ J := by
    intro J hi hTight hKLe
    have hTightIns : S.IsTight (insert i J) := isTight_insert_of_K_le_L_span S hi hTight hKLe
    have hStarSub : S.JStar i ⊆ insert i J :=
      JStar_subset_of_isTight S hTightIns (Finset.mem_insert_self i J)
    have hInterEq : S.JStar i ∩ J = (S.JStar i).erase i := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hvS, hvJ⟩
        exact ⟨fun hvi => hi (hvi ▸ hvJ), hvS⟩
      · rintro ⟨hne, hvS⟩
        have hvIns := hStarSub hvS
        rw [Finset.mem_insert] at hvIns
        exact ⟨hvS, hvIns.resolve_left hne⟩
    have hTightStar : S.IsTight (S.JStar i) := isTight_JStar S i
    have hTightErase : S.IsTight ((S.JStar i).erase i) := by
      rw [← hInterEq]
      exact (isTight_inter_and_union S hTightStar hTight).1
    have hEraseSubLess : (S.JStar i).erase i ⊆ S.JLess i :=
      subset_JLess_of_isTight S hTightErase (Finset.erase_subset i (S.JStar i))
        (Finset.notMem_erase i (S.JStar i))
    have hLessSubErase : S.JLess i ⊆ (S.JStar i).erase i := by
      intro v hv
      exact Finset.mem_erase.mpr
        ⟨fun hvi => not_mem_JLess_self S i (hvi ▸ hv), JLess_subset_JStar S i hv⟩
    have hLessEq : S.JLess i = (S.JStar i).erase i :=
      Finset.Subset.antisymm hLessSubErase hEraseSubLess
    have hDM : S.DMComp i = {i} := (singleton_DMComp_iff S i).mpr hLessEq
    have hSpanEq : S.L_span (S.JLess i) = S.L_span (S.JStar i) ⊓ S.L_span J := by
      rw [hLessEq, ← hInterEq]
      exact L_span_inter_eq_inf S hTightStar hTight
    have hKLeLess : S.K_sub i ≤ S.L_span (S.JLess i) := by
      rw [hSpanEq]
      exact le_inf (le_trans (S.K_le_L i) (L_sub_le_L_span S (mem_JStar_self S i))) hKLe
    have hLessSubJ : S.JLess i ⊆ J := by
      rw [hLessEq, ← hInterEq]
      exact Finset.inter_subset_right
    exact ⟨hDM, hKLeLess, hLessSubJ⟩
  refine ⟨⟨?_, ?_⟩, fun J hi hTight hKLe => (hMinAndDM J hi hTight hKLe).2.2⟩
  · rintro ⟨J, hi, hHit⟩
    obtain ⟨hTight, hKLe⟩ := (ker_sumMap_hits_target_iff S i J).mp hHit
    exact ⟨(hMinAndDM J hi hTight hKLe).1, (hMinAndDM J hi hTight hKLe).2.1⟩
  · rintro ⟨_, hKLeLess⟩
    refine ⟨S.JLess i, not_mem_JLess_self S i, ?_⟩
    exact (ker_sumMap_hits_target_iff S i (S.JLess i)).mpr ⟨isTight_JLess S i, hKLeLess⟩

/-- **DM Theorem L2 (Singleton-Step Closure):**
Suppose a linear projection `π : W →ₗ[K] H` cuts out `K_sub i` inside `L_sub i`
(`∀ x ∈ L_sub i, x ∈ K_sub i ↔ π x = 0`) and vanishes on every `L_sub j` for `j ∈ J^<(i)`
(modeling `i ∉ A(J^<(i))`). Then `DMComp i = {i}` forces
`K_sub i = L_span (J^<(i)) ⊓ L_sub i`, hence `K_sub i ≤ L_span (J^<(i))`, and Theorem C closes
root `i` at `J = J^<(i)`. -/
theorem dm_theorem_L2_singleton_step (S : DMSystem K V W) {H : Type*}
    [AddCommGroup H] [Module K H] (i : V) (π : W →ₗ[K] H)
    (hDM : S.DMComp i = {i})
    (hKer : ∀ x ∈ S.L_sub i, x ∈ S.K_sub i ↔ π x = 0)
    (hVanish : ∀ j ∈ S.JLess i, ∀ x ∈ S.L_sub j, π x = 0) :
    S.K_sub i = S.L_span (S.JLess i) ⊓ S.L_sub i ∧
    S.K_sub i ≤ S.L_span (S.JLess i) ∧
    Module.finrank K (LinearMap.ker (S.sumMap i (S.JLess i))) =
      S.d i + ∑ j ∈ S.JLess i, S.d j := by
  have hSpanKer : S.L_span (S.JLess i) ≤ LinearMap.ker π := by
    unfold DMSystem.L_span
    exact iSup₂_le fun j hj x hx => hVanish j hj x hx
  have hInfLeK : S.L_span (S.JLess i) ⊓ S.L_sub i ≤ S.K_sub i := by
    rintro x ⟨hxSpan, hxL⟩
    exact (hKer x hxL).mpr (hSpanKer hxSpan)
  have hLessEq : S.JLess i = (S.JStar i).erase i := (singleton_DMComp_iff S i).mp hDM
  have hInsEq : insert i (S.JLess i) = S.JStar i := by
    rw [hLessEq, Finset.insert_erase (mem_JStar_self S i)]
  have hCard : (S.JStar i).card = (S.JLess i).card + 1 := by
    rw [← hInsEq, Finset.card_insert_of_notMem (not_mem_JLess_self S i)]
  have hSupEq : S.L_span (S.JLess i) ⊔ S.L_sub i = S.L_span (S.JStar i) := by
    rw [← hInsEq, L_span_insert, sup_comm]
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq (S.L_span (S.JLess i)) (S.L_sub i)
  have hInfFin : Module.finrank K ↥(S.L_span (S.JLess i) ⊓ S.L_sub i) =
      Module.finrank K (S.K_sub i) := by
    have hTStar : Module.finrank K (S.L_span (S.JStar i)) = S.b * (S.JStar i).card :=
      isTight_JStar S i
    have hTLess : Module.finrank K (S.L_span (S.JLess i)) = S.b * (S.JLess i).card :=
      isTight_JLess S i
    rw [hSupEq, hTStar, hTLess, S.finrank_L i, hCard, mul_add, mul_one] at hGrass
    rw [S.finrank_K i]
    omega
  have hEq : S.K_sub i = S.L_span (S.JLess i) ⊓ S.L_sub i :=
    (Submodule.eq_of_le_of_finrank_eq hInfLeK hInfFin).symm
  have hKLe : S.K_sub i ≤ S.L_span (S.JLess i) := hEq ▸ inf_le_left
  have hHit : Module.finrank K (LinearMap.ker (S.sumMap i (S.JLess i))) =
      S.d i + ∑ j ∈ S.JLess i, S.d j :=
    (ker_sumMap_hits_target_iff S i (S.JLess i)).mpr ⟨isTight_JLess S i, hKLe⟩
  exact ⟨hEq, hKLe, hHit⟩

/-- **`SING_IN_A_FAIL` Direct-Sum Decomposition:**
If `DMComp i = {i}` and `P_i ≤ L_sub i` is a `b`-dimensional subspace with
`L_span (J^<(i)) ⊓ P_i = ⊥`, then `L_span (J^*(i)) = L_span (J^<(i)) ⊔ P_i` (internal direct sum).
-/
theorem direct_sum_of_singleton_DMComp (S : DMSystem K V W) (i : V) (P_i : Submodule K W)
    (hDM : S.DMComp i = {i}) (hPLe : P_i ≤ S.L_sub i) (hPFin : Module.finrank K P_i = S.b)
    (hDisj : S.L_span (S.JLess i) ⊓ P_i = ⊥) :
    S.L_span (S.JStar i) = S.L_span (S.JLess i) ⊔ P_i := by
  have hLessEq : S.JLess i = (S.JStar i).erase i := (singleton_DMComp_iff S i).mp hDM
  have hInsEq : insert i (S.JLess i) = S.JStar i := by
    rw [hLessEq, Finset.insert_erase (mem_JStar_self S i)]
  have hCard : (S.JStar i).card = (S.JLess i).card + 1 := by
    rw [← hInsEq, Finset.card_insert_of_notMem (not_mem_JLess_self S i)]
  have hLe : S.L_span (S.JLess i) ⊔ P_i ≤ S.L_span (S.JStar i) :=
    sup_le (L_span_mono S (JLess_subset_JStar S i))
      (le_trans hPLe (L_sub_le_L_span S (mem_JStar_self S i)))
  have hGrass := Submodule.finrank_sup_add_finrank_inf_eq (S.L_span (S.JLess i)) P_i
  have hFinEq : Module.finrank K ↥(S.L_span (S.JLess i) ⊔ P_i) =
      Module.finrank K (S.L_span (S.JStar i)) := by
    have hTStar : Module.finrank K (S.L_span (S.JStar i)) = S.b * (S.JStar i).card :=
      isTight_JStar S i
    have hTLess : Module.finrank K (S.L_span (S.JLess i)) = S.b * (S.JLess i).card :=
      isTight_JLess S i
    rw [hDisj, finrank_bot, add_zero, hTLess, hPFin] at hGrass
    rw [hGrass, hTStar, hCard, mul_add, mul_one]
  exact (Submodule.eq_of_le_of_finrank_eq hLe hFinEq).symm

/-- **`SING_IN_A_FAIL` Determinant Obstruction (Nonzero Head Component):**
If `DMComp i = {i}` and `¬ (K_sub i ≤ L_span (J^<(i)))`, then for any `b`-dimensional head block
`P_i ≤ L_sub i` disjoint from `L_span (J^<(i))`, there exists `w ∈ K_sub i` decomposing uniquely
as `w = u_J + u_i` with `u_J ∈ L_span (J^<(i))`, `u_i ∈ P_i`, and `u_i ≠ 0`. -/
theorem nonZero_head_component_of_not_le_JLess (S : DMSystem K V W) (i : V) (P_i : Submodule K W)
    (hDM : S.DMComp i = {i}) (hNotLe : ¬ S.K_sub i ≤ S.L_span (S.JLess i))
    (hPLe : P_i ≤ S.L_sub i) (hPFin : Module.finrank K P_i = S.b)
    (hDisj : S.L_span (S.JLess i) ⊓ P_i = ⊥) :
    ∃ w ∈ S.K_sub i, ∃ uJ ∈ S.L_span (S.JLess i), ∃ ui ∈ P_i,
      w = uJ + ui ∧ ui ≠ 0 ∧
        ∀ uJ' ∈ S.L_span (S.JLess i), ∀ ui' ∈ P_i, w = uJ' + ui' → uJ' = uJ ∧ ui' = ui := by
  have hDir := direct_sum_of_singleton_DMComp S i P_i hDM hPLe hPFin hDisj
  have hEx : ∃ w ∈ S.K_sub i, w ∉ S.L_span (S.JLess i) := by
    by_contra hAll
    push Not at hAll
    exact hNotLe hAll
  obtain ⟨w, hwK, hwNot⟩ := hEx
  have hwStar : w ∈ S.L_span (S.JStar i) :=
    L_sub_le_L_span S (mem_JStar_self S i) (S.K_le_L i hwK)
  rw [hDir] at hwStar
  obtain ⟨uJ, huJ, ui, hui, hEq⟩ := Submodule.mem_sup.mp hwStar
  have huiNe : ui ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hEq
    exact hwNot (hEq ▸ huJ)
  refine ⟨w, hwK, uJ, huJ, ui, hui, hEq.symm, huiNe, ?_⟩
  intro uJ' huJ' ui' hui' hEq'
  have hDiff : uJ' - uJ = ui - ui' := by
    have : uJ' + ui' = uJ + ui := hEq'.symm.trans hEq.symm
    exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, this]; abel)
  have hMem : uJ' - uJ ∈ S.L_span (S.JLess i) ⊓ P_i :=
    ⟨sub_mem huJ' huJ, hDiff ▸ sub_mem hui hui'⟩
  rw [hDisj, Submodule.mem_bot] at hMem
  have huJEq : uJ' = uJ := sub_eq_zero.mp hMem
  have huiEq : ui' = ui := (sub_eq_zero.mp (hDiff.symm.trans hMem)).symm
  exact ⟨huJEq, huiEq⟩

/-- **Exact Trivial-Lattice Obstruction:**
If `2 ≤ |V|` and the tight-subset lattice is trivial (`IsTight J → J = ∅ ∨ J = univ`), then:
1. `0 < d i` for every `i : V`, and
2. `finrank K (ker (sumMap i J)) < d i + ∑ j ∈ J, d j` for every `i : V` and every `J ∌ i`. -/
theorem trivial_tight_lattice_implies_all_pos_and_all_fail (S : DMSystem K V W)
    (hCard : 2 ≤ Fintype.card V)
    (hTriv : ∀ J : Finset V, S.IsTight J → J = ∅ ∨ J = Finset.univ) :
    (∀ i : V, 0 < S.d i) ∧
    (∀ i : V, ∀ J : Finset V, i ∉ J →
      Module.finrank K (LinearMap.ker (S.sumMap i J)) < S.d i + ∑ j ∈ J, S.d j) := by
  have hPos : ∀ i : V, 0 < S.d i := by
    intro i
    by_contra hZero
    have hd0 : S.d i = 0 := Nat.eq_zero_of_not_pos hZero
    have hTightSing : S.IsTight {i} := by
      unfold DMSystem.IsTight
      rw [L_span_singleton, S.finrank_L i, hd0, add_zero, Finset.card_singleton, mul_one]
    rcases hTriv {i} hTightSing with hEmp | hUniv
    · exact Finset.singleton_ne_empty i hEmp
    · have h1 : Fintype.card V = 1 := by
        rw [← Finset.card_univ, ← hUniv, Finset.card_singleton]
      omega
  refine ⟨hPos, ?_⟩
  intro i J hi
  have hLe : Module.finrank K (LinearMap.ker (S.sumMap i J)) ≤ S.d i + ∑ j ∈ J, S.d j := by
    have hEq := finrank_ker_sumMap_eq S i J
    omega
  refine lt_of_le_of_ne hLe ?_
  intro hHit
  obtain ⟨hTight, hKLe⟩ := (ker_sumMap_hits_target_iff S i J).mp hHit
  rcases hTriv J hTight with rfl | rfl
  · rw [L_span_empty, le_bot_iff] at hKLe
    have hd0 : S.d i = 0 := by
      rw [← S.finrank_K i, hKLe, finrank_bot]
    exact (hPos i).ne' hd0
  · exact hi (Finset.mem_univ i)

end DMLatticeAndBridge

section CombinatorialA2Identity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strict out-neighborhood `N_i = {v ≠ i | A i v}`. -/
def outNbr (A : V → V → Prop) [DecidableRel A] (i : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ i ∧ A i v)

/-- Relational image `S R = {z | ∃ v ∈ S, R v z}`. -/
def relImage (R : V → V → Prop) [DecidableRel R] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun z => ∃ v ∈ S, R v z)

/-- Relational square `A^2`: `relSq A u z ↔ ∃ y, A u y ∧ A y z`. -/
def relSq (A : V → V → Prop) (u z : V) : Prop :=
  ∃ y : V, A u y ∧ A y z

/-- Decidability of the relational square `A^2` on a finite type. -/
instance instDecidableRelSq (A : V → V → Prop) [DecidableRel A] :
    DecidableRel (relSq A) := fun _ _ => Fintype.decidableExistsFintype

/-- Strict second out-neighborhood `S_i = {w ≠ i | w ∉ N_i ∧ ∃ v ∈ N_i, A v w}`. -/
def secondNbr (A : V → V → Prop) [DecidableRel A] (i : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ i ∧ w ∉ outNbr A i ∧ ∃ v ∈ outNbr A i, A v w)

/-- Strict third out-neighborhood `T_i = {z ≠ i | z ∉ N_i ∧ z ∉ S_i ∧ ∃ w ∈ S_i, A w z}`. -/
def thirdNbr (A : V → V → Prop) [DecidableRel A] (i : V) : Finset V :=
  Finset.univ.filter
    (fun z => z ≠ i ∧ z ∉ outNbr A i ∧ z ∉ secondNbr A i ∧ ∃ w ∈ secondNbr A i, A w z)

/-- Local excess `a_j = m * |N_j| - |N_j B|`. -/
def aVal (A B : V → V → Prop) [DecidableRel A] [DecidableRel B] (m : ℕ) (j : V) : ℤ :=
  (m : ℤ) * ((outNbr A j).card : ℤ) - ((relImage B (outNbr A j)).card : ℤ)

/-- **Combinatorial `B = A^2` Identity:**
For any reflexive, antisymmetric, `C_3`-free relation `A` with `B = A^2`,
`aVal A (relSq A) 3 i = 3 * |N_i| - |N_i A^2| = 2 * |N_i| - |S_i| - |T_i|`. -/
theorem aVal_eq_M3_row_of_c3Free (A : V → V → Prop) [DecidableRel A]
    (hRefl : ∀ x : V, A x x)
    (hAntisymm : ∀ x y : V, A x y → A y x → x = y)
    (hC3Free : ∀ x y z : V, x ≠ y → y ≠ z → z ≠ x → ¬ (A x y ∧ A y z ∧ A z x))
    (i : V) :
    aVal A (relSq A) 3 i =
      (2 : ℤ) * ((outNbr A i).card : ℤ) -
        ((secondNbr A i).card : ℤ) - ((thirdNbr A i).card : ℤ) := by
  have hPart : relImage (relSq A) (outNbr A i) =
      (outNbr A i ∪ secondNbr A i) ∪ thirdNbr A i := by
    ext z
    simp only [relImage, relSq, outNbr, secondNbr, thirdNbr, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union]
    constructor
    · rintro ⟨v, ⟨hvne, haiv⟩, y, havy, hayz⟩
      have hyne : y ≠ i := by
        intro hyi
        subst hyi
        exact hvne (hAntisymm y v haiv havy).symm
      have hzne : z ≠ i := by
        intro hzi
        subst hzi
        by_cases hyN : A z y
        · exact hyne (hAntisymm z y hyN hayz).symm
        · have hvy : v ≠ y := fun h => hyN (h ▸ haiv)
          exact hC3Free z v y hvne.symm hvy hyne ⟨haiv, havy, hayz⟩
      by_cases hzN : A i z
      · exact Or.inl (Or.inl ⟨hzne, hzN⟩)
      · by_cases hzS : ∃ u : V, (u ≠ i ∧ A i u) ∧ A u z
        · exact Or.inl (Or.inr ⟨hzne, fun h => hzN h.2, hzS⟩)
        · refine Or.inr ⟨hzne, fun h => hzN h.2, fun h => hzS h.2.2, y, ?_, hayz⟩
          have hyNotN : ¬ (y ≠ i ∧ A i y) := fun hy => hzS ⟨y, hy, hayz⟩
          exact ⟨hyne, hyNotN, v, ⟨hvne, haiv⟩, havy⟩
    · rintro ((⟨hzne, hzA⟩ | ⟨_, _, v, hv, havz⟩) | ⟨_, _, _, w, ⟨_, _, v, hv, havw⟩, hawz⟩)
      · exact ⟨z, ⟨hzne, hzA⟩, z, hRefl z, hRefl z⟩
      · exact ⟨v, hv, z, havz, hRefl z⟩
      · exact ⟨v, hv, w, havw, hawz⟩
  have hDisj12 : Disjoint (outNbr A i) (secondNbr A i) := by
    rw [Finset.disjoint_left]
    intro x hxN hxS
    exact (Finset.mem_filter.mp hxS).2.2.1 hxN
  have hDisj123 : Disjoint (outNbr A i ∪ secondNbr A i) (thirdNbr A i) := by
    rw [Finset.disjoint_left]
    intro x hx12 hxT
    have hT := (Finset.mem_filter.mp hxT).2
    rcases Finset.mem_union.mp hx12 with hxN | hxS
    · exact hT.2.1 hxN
    · exact hT.2.2.1 hxS
  have hCard : (relImage (relSq A) (outNbr A i)).card =
      (outNbr A i).card + (secondNbr A i).card + (thirdNbr A i).card := by
    rw [hPart, Finset.card_union_of_disjoint hDisj123, Finset.card_union_of_disjoint hDisj12]
  unfold aVal
  rw [hCard]
  push_cast
  ring

end CombinatorialA2Identity

/-! ## Section 2: Universal No-Pruning Lemma (Valid Across `L2`, `L3`, and `L4`) -/

section NoPruningLemma

variable {K : Type*} [Field K] {V : Type*} {E : Type*} [AddCommGroup E] [Module K E]

/-- Output subspace sum `S_z = ⨆ v (_ : B v z), U v` at target vertex `z`. -/
def outputSum (B : V → V → Prop) (U : V → Submodule K E) (z : V) : Submodule K E :=
  ⨆ (v : V) (_ : B v z), U v

/-- Theorem C subspace score
`subspaceScore B m U = m * ∑ v, finrank (U v) - ∑ z, finrank (outputSum B U z)`. -/
noncomputable def subspaceScore [Fintype V] (B : V → V → Prop) (m : ℕ)
    (U : V → Submodule K E) : ℤ :=
  (m : ℤ) * (∑ v : V, (Module.finrank K (U v) : ℤ)) -
    ∑ z : V, (Module.finrank K (outputSum B U z) : ℤ)

private lemma finrank_congr_submodule {A B : Submodule K E} (h : A = B) :
    Module.finrank K A = Module.finrank K B := by
  subst h
  rfl

/-- Modular Grassmann subadditivity: for submodules `A, C, B` of a finite-dimensional space with
`C ≤ B`, `finrank (A ⊔ B) + finrank C ≤ finrank (A ⊔ C) + finrank B`. -/
theorem finrank_sup_add_le_of_le [FiniteDimensional K E] {A C B : Submodule K E} (hCB : C ≤ B) :
    Module.finrank K ↥(A ⊔ B) + Module.finrank K C ≤
      Module.finrank K ↥(A ⊔ C) + Module.finrank K B := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A C
  have hInf : Module.finrank K ↥(A ⊓ C) ≤ Module.finrank K ↥(A ⊓ B) :=
    Submodule.finrank_mono (inf_le_inf_left A hCB)
  omega

/-- **Universal No-Pruning Lemma (Single Vertex, Valid Across `L2`, `L3`, and `L4`):**
For any finite `V`, field `K`, finite-dimensional `E`, relation `B`, integer `m`, ambient
subspaces `W`, subspace tuple `U` with `∀ v, U v ≤ W v`, and any vertex `v₀` with
`B`-outdegree `|{z | B v₀ z}| ≤ m`, replacing `U v₀` by `W v₀` never decreases `subspaceScore B m`.
-/
theorem no_pruning_lemma [Fintype V] [DecidableEq V] [FiniteDimensional K E]
    (B : V → V → Prop) [DecidableRel B] (m : ℕ)
    (W U : V → Submodule K E) (hU : ∀ v : V, U v ≤ W v) (v₀ : V)
    (hDeg : (Finset.univ.filter (fun z => B v₀ z)).card ≤ m) :
    subspaceScore B m U ≤ subspaceScore B m (Function.update U v₀ (W v₀)) := by
  let U' : V → Submodule K E := Function.update U v₀ (W v₀)
  let Δ : ℤ := (Module.finrank K (W v₀) : ℤ) - (Module.finrank K (U v₀) : ℤ)
  have hΔnonneg : 0 ≤ Δ := by
    have hle : Module.finrank K (U v₀) ≤ Module.finrank K (W v₀) :=
      Submodule.finrank_mono (hU v₀)
    omega
  have hDomDiff : (∑ v : V, (Module.finrank K (U' v) : ℤ)) -
      (∑ v : V, (Module.finrank K (U v) : ℤ)) = Δ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v₀]
    · have h0 : U' v₀ = W v₀ := Function.update_self v₀ (W v₀) U
      rw [finrank_congr_submodule h0]
    · intro v _ hv
      have hv' : U' v = U v := Function.update_of_ne hv (W v₀) U
      rw [finrank_congr_submodule hv', sub_self]
    · intro hnot
      exact (hnot (Finset.mem_univ v₀)).elim
  have hOutDiff : ∀ z : V,
      (Module.finrank K (outputSum B U' z) : ℤ) -
        (Module.finrank K (outputSum B U z) : ℤ) ≤ if B v₀ z then Δ else 0 := by
    intro z
    by_cases hbz : B v₀ z
    · simp only [hbz, ↓reduceIte]
      let Sother : Submodule K E := ⨆ (v : V) (_ : B v z ∧ v ≠ v₀), U v
      have hSU : outputSum B U z = Sother ⊔ U v₀ := by
        apply le_antisymm
        · refine iSup₂_le fun v hv => ?_
          by_cases hvv : v = v₀
          · subst hvv
            exact le_sup_right
          · exact le_trans (le_iSup₂ (f := fun v (_ : B v z ∧ v ≠ v₀) => U v) v ⟨hv, hvv⟩)
              le_sup_left
        · refine sup_le ?_ (le_iSup₂ (f := fun v (_ : B v z) => U v) v₀ hbz)
          exact iSup₂_le fun v hv => le_iSup₂ (f := fun v (_ : B v z) => U v) v hv.1
      have hSU' : outputSum B U' z = Sother ⊔ W v₀ := by
        apply le_antisymm
        · refine iSup₂_le fun v hv => ?_
          by_cases hvv : v = v₀
          · subst hvv
            simp only [U', Function.update_self]
            exact le_sup_right
          · simp only [U', Function.update_of_ne hvv]
            exact le_trans (le_iSup₂ (f := fun v (_ : B v z ∧ v ≠ v₀) => U v) v ⟨hv, hvv⟩)
              le_sup_left
        · refine sup_le ?_ ?_
          · refine iSup₂_le fun v hv => ?_
            have hEq : U v = U' v := by simp [U', hv.2]
            rw [hEq]
            exact le_iSup₂ (f := fun v (_ : B v z) => U' v) v hv.1
          · have hEq : W v₀ = U' v₀ := by simp [U']
            rw [hEq]
            exact le_iSup₂ (f := fun v (_ : B v z) => U' v) v₀ hbz
      have hMod := finrank_sup_add_le_of_le (A := Sother) (hU v₀)
      rw [hSU, hSU']
      omega
    · simp only [hbz, ↓reduceIte]
      have hEq : outputSum B U' z = outputSum B U z := by
        unfold outputSum
        refine iSup_congr fun v => iSup_congr fun hv => ?_
        have hne : v ≠ v₀ := fun h => hbz (h ▸ hv)
        simp [U', hne]
      rw [hEq, sub_self]
  have hSumOut : (∑ z : V, (Module.finrank K (outputSum B U' z) : ℤ)) -
      (∑ z : V, (Module.finrank K (outputSum B U z) : ℤ)) ≤ (m : ℤ) * Δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ z : V, ((Module.finrank K (outputSum B U' z) : ℤ) -
          (Module.finrank K (outputSum B U z) : ℤ))
          ≤ ∑ z : V, (if B v₀ z then Δ else 0) :=
            Finset.sum_le_sum fun z _ => hOutDiff z
      _ = ∑ _z ∈ Finset.univ.filter (fun z => B v₀ z), Δ := by
            rw [Finset.sum_filter]
      _ = ((Finset.univ.filter (fun z => B v₀ z)).card : ℤ) * Δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℤ) * Δ := by
            exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hDeg) hΔnonneg
  unfold subspaceScore
  have hScoreDiff : (m : ℤ) * (∑ v : V, (Module.finrank K (U' v) : ℤ)) -
      (∑ z : V, (Module.finrank K (outputSum B U' z) : ℤ)) -
      ((m : ℤ) * (∑ v : V, (Module.finrank K (U v) : ℤ)) -
        (∑ z : V, (Module.finrank K (outputSum B U z) : ℤ))) =
      (m : ℤ) * ((∑ v : V, (Module.finrank K (U' v) : ℤ)) -
        (∑ v : V, (Module.finrank K (U v) : ℤ))) -
      ((∑ z : V, (Module.finrank K (outputSum B U' z) : ℤ)) -
        (∑ z : V, (Module.finrank K (outputSum B U z) : ℤ))) := by
    ring
  rw [hDomDiff] at hScoreDiff
  change _ ≤ (m : ℤ) * (∑ v : V, (Module.finrank K (U' v) : ℤ)) -
    (∑ z : V, (Module.finrank K (outputSum B U' z) : ℤ))
  linarith

/-- **Universal No-Pruning Lemma (Iterated Over Any Low-Outdegree Set `S`):**
Simultaneously replacing `U v` by `W v` on every vertex `v ∈ S` whose `B`-outdegree is `≤ m`
never decreases `subspaceScore B m`. -/
theorem no_pruning_lemma_finset [Fintype V] [DecidableEq V] [FiniteDimensional K E]
    (B : V → V → Prop) [DecidableRel B] (m : ℕ)
    (W U : V → Submodule K E) (hU : ∀ v : V, U v ≤ W v) (S : Finset V)
    (hDeg : ∀ v ∈ S, (Finset.univ.filter (fun z => B v z)).card ≤ m) :
    subspaceScore B m U ≤ subspaceScore B m (fun v => if v ∈ S then W v else U v) := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert v₀ S' hnotmem ih =>
    have hIH := ih (fun v hv => hDeg v (Finset.mem_insert_of_mem hv))
    let U₁ : V → Submodule K E := fun v => if v ∈ S' then W v else U v
    have hU₁ : ∀ v : V, U₁ v ≤ W v := by
      intro v
      by_cases hv : v ∈ S'
      · simp [U₁, hv]
      · simp [U₁, hv, hU v]
    have hStep := no_pruning_lemma B m W U₁ hU₁ v₀ (hDeg v₀ (Finset.mem_insert_self v₀ S'))
    have hEq : Function.update U₁ v₀ (W v₀) =
        (fun v => if v ∈ insert v₀ S' then W v else U v) := by
      funext v
      by_cases hvv : v = v₀
      · subst hvv
        simp [U₁]
      · simp [U₁, hvv]
    rw [hEq] at hStep
    exact le_trans hIH hStep

end NoPruningLemma

/-! ## Section 3: Characteristic-Free `L4 > L3` Subspace Separation Over EVERY Field `K` -/

section L4StrictSeparation

/-- Zero-sum subspace supported on a finset `S` inside `α → K`. -/
def zeroSumSubmodule (K : Type*) [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) : Submodule K (α → K) where
  carrier := {x | (∀ a, x a ≠ 0 → a ∈ S) ∧ ∑ a, x a = 0}
  zero_mem' := ⟨fun _ ha => (ha rfl).elim, by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun a ha => ?_, ?_⟩
    · by_cases hxa : x a = 0
      · exact hy.1 a (fun hya => ha (by simp [hxa, hya]))
      · exact hx.1 a hxa
    · simp [Finset.sum_add_distrib, hx.2, hy.2]
  smul_mem' := by
    intro c x hx
    refine ⟨fun a ha => hx.1 a (fun hxa => ha (by simp [hxa])), ?_⟩
    simp [← Finset.mul_sum, hx.2]

/-- The 3-dimensional zero-sum hyperplane `W4 K ≤ (Fin 4 → K)`. -/
def W4 (K : Type*) [Field K] : Submodule K (Fin 4 → K) :=
  zeroSumSubmodule K (Finset.univ : Finset (Fin 4))

/-- Graphic pair-difference vector `e_a - e_b` in `Fin 4 → K`. -/
def pairDiff (K : Type*) [Field K] (a b : Fin 4) : Fin 4 → K :=
  Pi.single a (1 : K) - Pi.single b (1 : K)

/-- First graphic 2-plane `S1 = span {e_0 - e_2, e_1 - e_3}` in `Fin 4 → K`. -/
def S1 (K : Type*) [Field K] : Submodule K (Fin 4 → K) :=
  Submodule.span K ({pairDiff K 0 2, pairDiff K 1 3} : Set (Fin 4 → K))

/-- Second graphic 2-plane `S2 = span {e_0 - e_3, e_1 - e_2}` in `Fin 4 → K`. -/
def S2 (K : Type*) [Field K] : Submodule K (Fin 4 → K) :=
  Submodule.span K ({pairDiff K 0 3, pairDiff K 1 2} : Set (Fin 4 → K))

/-- Characteristic-free non-graphic generator `vStar = (1, 1, -1, -1)` in `Fin 4 → K`. -/
def vStar (K : Type*) [Field K] : Fin 4 → K :=
  fun i => if i = 0 ∨ i = 1 then (1 : K) else (-1 : K)

/-- The 1-dimensional non-graphic line `ellStar = span {(1, 1, -1, -1)}` in `Fin 4 → K`. -/
def ellStar (K : Type*) [Field K] : Submodule K (Fin 4 → K) :=
  Submodule.span K ({vStar K} : Set (Fin 4 → K))

/-- Graphic (partition) subspaces of `Fin 4 → K`: spans of finite sets of pair-differences
`e_a - e_b`. -/
def IsGraphicSubspace (K : Type*) [Field K] (U : Submodule K (Fin 4 → K)) : Prop :=
  ∃ S : Finset (Fin 4 × Fin 4),
    U = Submodule.span K
      ((fun p : Fin 4 × Fin 4 => pairDiff K p.1 p.2) '' (S : Set (Fin 4 × Fin 4)))

/-- Local `m = 3` gadget score modeling 2 private outputs, 2 outputs seeing `S1`, and 2 outputs
seeing `S2`:
`3 * dim U - (2 * dim U + 2 * (dim (S1 ⊔ U) - dim S1) + 2 * (dim (S2 ⊔ U) - dim S2))`. -/
noncomputable def gadgetScore (K : Type*) [Field K] (U : Submodule K (Fin 4 → K)) : ℤ :=
  (3 : ℤ) * (Module.finrank K U : ℤ) -
    ((2 : ℤ) * (Module.finrank K U : ℤ) +
      (2 : ℤ) * ((Module.finrank K ↥(S1 K ⊔ U) : ℤ) - (Module.finrank K (S1 K) : ℤ)) +
      (2 : ℤ) * ((Module.finrank K ↥(S2 K ⊔ U) : ℤ) - (Module.finrank K (S2 K) : ℤ)))

private lemma mem_W4_iff (K : Type*) [Field K] {x : Fin 4 → K} :
    x ∈ W4 K ↔ x 0 + x 1 + x 2 + x 3 = 0 := by
  simp [W4, zeroSumSubmodule, Fin.sum_univ_four]

private lemma pairDiff_mem_W4 (K : Type*) [Field K] (a b : Fin 4) :
    pairDiff K a b ∈ W4 K := by
  rw [W4, zeroSumSubmodule]
  change (∀ c, pairDiff K a b c ≠ 0 → c ∈ Finset.univ) ∧ ∑ c : Fin 4, pairDiff K a b c = 0
  refine ⟨fun _ _ => Finset.mem_univ _, ?_⟩
  simp [pairDiff, Finset.sum_sub_distrib]

/-- Every graphic subspace is contained in `W4 K`. -/
theorem isGraphic_le_W4 (K : Type*) [Field K] {U : Submodule K (Fin 4 → K)}
    (hG : IsGraphicSubspace K U) : U ≤ W4 K := by
  obtain ⟨S, rfl⟩ := hG
  refine Submodule.span_le.mpr ?_
  rintro x ⟨p, _, rfl⟩
  exact pairDiff_mem_W4 K p.1 p.2

/-- Over every field `K`, `finrank K (W4 K) = 3`. -/
theorem finrank_W4_eq_three (K : Type*) [Field K] : Module.finrank K (W4 K) = 3 := by
  let sum4 : (Fin 4 → K) →ₗ[K] K :=
    { toFun := fun x => ∑ i : Fin 4, x i
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  have hKer : LinearMap.ker sum4 = W4 K := by
    ext x
    simp [sum4, W4, zeroSumSubmodule]
  have hRange : LinearMap.range sum4 = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨Pi.single 0 c, ?_⟩
    simp [sum4]
  have hRN := LinearMap.finrank_range_add_finrank_ker sum4
  rw [hRange, hKer, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hRN
  omega

private lemma mem_S1_iff (K : Type*) [Field K] {x : Fin 4 → K} :
    x ∈ S1 K ↔ x 0 + x 2 = 0 ∧ x 1 + x 3 = 0 := by
  constructor
  · intro hx
    let P : Submodule K (Fin 4 → K) :=
      { carrier := {y | y 0 + y 2 = 0 ∧ y 1 + y 3 = 0}
        zero_mem' := by simp
        add_mem' := fun {y z} hy hz => by
          refine ⟨?_, ?_⟩
          · change (y 0 + z 0) + (y 2 + z 2) = 0
            linear_combination hy.1 + hz.1
          · change (y 1 + z 1) + (y 3 + z 3) = 0
            linear_combination hy.2 + hz.2
        smul_mem' := fun c {y} hy => by
          refine ⟨?_, ?_⟩
          · change c * y 0 + c * y 2 = 0
            linear_combination c * hy.1
          · change c * y 1 + c * y 3 = 0
            linear_combination c * hy.2 }
    have hSub : S1 K ≤ P := by
      refine Submodule.span_le.mpr ?_
      intro y hy
      rcases hy with rfl | rfl <;>
        simp [P, pairDiff]
    exact hSub hx
  · rintro ⟨h02, h13⟩
    have hEq : x = x 0 • pairDiff K 0 2 + x 1 • pairDiff K 1 3 := by
      ext i
      fin_cases i
      · simp [pairDiff]
      · simp [pairDiff]
      · simp only [Pi.add_apply, Pi.smul_apply, pairDiff, Pi.sub_apply, Pi.single_apply,
          smul_eq_mul]
        have : x 2 = -x 0 := eq_neg_of_add_eq_zero_right h02
        simp [this]
      · simp only [Pi.add_apply, Pi.smul_apply, pairDiff, Pi.sub_apply, Pi.single_apply,
          smul_eq_mul]
        have : x 3 = -x 1 := eq_neg_of_add_eq_zero_right h13
        simp [this]
    rw [hEq]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma mem_S2_iff (K : Type*) [Field K] {x : Fin 4 → K} :
    x ∈ S2 K ↔ x 0 + x 3 = 0 ∧ x 1 + x 2 = 0 := by
  constructor
  · intro hx
    let P : Submodule K (Fin 4 → K) :=
      { carrier := {y | y 0 + y 3 = 0 ∧ y 1 + y 2 = 0}
        zero_mem' := by simp
        add_mem' := fun {y z} hy hz => by
          refine ⟨?_, ?_⟩
          · change (y 0 + z 0) + (y 3 + z 3) = 0
            linear_combination hy.1 + hz.1
          · change (y 1 + z 1) + (y 2 + z 2) = 0
            linear_combination hy.2 + hz.2
        smul_mem' := fun c {y} hy => by
          refine ⟨?_, ?_⟩
          · change c * y 0 + c * y 3 = 0
            linear_combination c * hy.1
          · change c * y 1 + c * y 2 = 0
            linear_combination c * hy.2 }
    have hSub : S2 K ≤ P := by
      refine Submodule.span_le.mpr ?_
      intro y hy
      rcases hy with rfl | rfl <;>
        simp [P, pairDiff]
    exact hSub hx
  · rintro ⟨h03, h12⟩
    have hEq : x = x 0 • pairDiff K 0 3 + x 1 • pairDiff K 1 2 := by
      ext i
      fin_cases i
      · simp [pairDiff]
      · simp [pairDiff]
      · simp only [Pi.add_apply, Pi.smul_apply, pairDiff, Pi.sub_apply, Pi.single_apply,
          smul_eq_mul]
        have : x 2 = -x 1 := eq_neg_of_add_eq_zero_right h12
        simp [this]
      · simp only [Pi.add_apply, Pi.smul_apply, pairDiff, Pi.sub_apply, Pi.single_apply,
          smul_eq_mul]
        have : x 3 = -x 0 := eq_neg_of_add_eq_zero_right h03
        simp [this]
    rw [hEq]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma S1_le_W4 (K : Type*) [Field K] : S1 K ≤ W4 K := by
  intro x hx
  rw [mem_S1_iff] at hx
  rw [mem_W4_iff]
  linear_combination hx.1 + hx.2

private lemma S2_le_W4 (K : Type*) [Field K] : S2 K ≤ W4 K := by
  intro x hx
  rw [mem_S2_iff] at hx
  rw [mem_W4_iff]
  linear_combination hx.1 + hx.2

/-- Over every field `K`, `finrank K (S1 K) = 2`. -/
theorem finrank_S1_eq_two (K : Type*) [Field K] : Module.finrank K (S1 K) = 2 := by
  let e : (K × K) ≃ₗ[K] ↥(S1 K) :=
    { toFun := fun p =>
        ⟨p.1 • pairDiff K 0 2 + p.2 • pairDiff K 1 3, by
          rw [mem_S1_iff]
          simp [pairDiff]⟩
      map_add' := fun p q => by
        ext i
        simp [add_smul]
        ring
      map_smul' := fun c p => by
        ext i
        simp [mul_smul]
      invFun := fun x => (x.1 0, x.1 1)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> simp [pairDiff]
      right_inv := fun ⟨x, hx⟩ => by
        rw [mem_S1_iff] at hx
        ext i
        fin_cases i
        · simp [pairDiff]
        · simp [pairDiff]
        · have : x 2 = -x 0 := eq_neg_of_add_eq_zero_right hx.1
          simp [pairDiff, this]
        · have : x 3 = -x 1 := eq_neg_of_add_eq_zero_right hx.2
          simp [pairDiff, this] }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Over every field `K`, `finrank K (S2 K) = 2`. -/
theorem finrank_S2_eq_two (K : Type*) [Field K] : Module.finrank K (S2 K) = 2 := by
  let e : (K × K) ≃ₗ[K] ↥(S2 K) :=
    { toFun := fun p =>
        ⟨p.1 • pairDiff K 0 3 + p.2 • pairDiff K 1 2, by
          rw [mem_S2_iff]
          simp [pairDiff]⟩
      map_add' := fun p q => by
        ext i
        simp [add_smul]
        ring
      map_smul' := fun c p => by
        ext i
        simp [mul_smul]
      invFun := fun x => (x.1 0, x.1 1)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> simp [pairDiff]
      right_inv := fun ⟨x, hx⟩ => by
        rw [mem_S2_iff] at hx
        ext i
        fin_cases i
        · simp [pairDiff]
        · simp [pairDiff]
        · have : x 2 = -x 1 := eq_neg_of_add_eq_zero_right hx.2
          simp [pairDiff, this]
        · have : x 3 = -x 0 := eq_neg_of_add_eq_zero_right hx.1
          simp [pairDiff, this] }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma vStar_ne_zero (K : Type*) [Field K] : vStar K ≠ 0 := by
  intro h
  have h0 : vStar K 0 = 0 := congrFun h 0
  simp [vStar] at h0

/-- Over every field `K`, `ellStar K ≤ W4 K`. -/
theorem ellStar_le_W4 (K : Type*) [Field K] : ellStar K ≤ W4 K := by
  refine Submodule.span_le.mpr ?_
  rintro x rfl
  rw [SetLike.mem_coe, mem_W4_iff]
  simp [vStar]

/-- Over every field `K`, `ellStar K ≤ S1 K`. -/
theorem ellStar_le_S1 (K : Type*) [Field K] : ellStar K ≤ S1 K := by
  refine Submodule.span_le.mpr ?_
  rintro x rfl
  rw [SetLike.mem_coe, mem_S1_iff]
  simp [vStar]

/-- Over every field `K`, `ellStar K ≤ S2 K`. -/
theorem ellStar_le_S2 (K : Type*) [Field K] : ellStar K ≤ S2 K := by
  refine Submodule.span_le.mpr ?_
  rintro x rfl
  rw [SetLike.mem_coe, mem_S2_iff]
  simp [vStar]

/-- Over every field `K` (including `char K = 2`), `S1 K ⊓ S2 K = ellStar K`. -/
theorem S1_inf_S2_eq_ellStar (K : Type*) [Field K] : S1 K ⊓ S2 K = ellStar K := by
  apply le_antisymm
  · rintro x ⟨hx1, hx2⟩
    change x ∈ S1 K at hx1
    change x ∈ S2 K at hx2
    rw [mem_S1_iff] at hx1
    rw [mem_S2_iff] at hx2
    have hx2_eq : x 2 = -x 0 := eq_neg_of_add_eq_zero_right hx1.1
    have hx3_eq : x 3 = -x 0 := eq_neg_of_add_eq_zero_right hx2.1
    have hx1_eq : x 1 = x 0 := by
      have h : x 1 + (-x 0) = 0 := hx2_eq ▸ hx2.2
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
    rw [ellStar, Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp [vStar]
    · simp [vStar, hx1_eq]
    · simp [vStar, hx2_eq]
    · simp [vStar, hx3_eq]
  · exact le_inf (ellStar_le_S1 K) (ellStar_le_S2 K)

/-- Over every field `K`, `finrank K (ellStar K) = 1`. -/
theorem finrank_ellStar_eq_one (K : Type*) [Field K] : Module.finrank K (ellStar K) = 1 :=
  finrank_span_singleton (vStar_ne_zero K)

/-- **Characteristic-Free Non-Graphic Line Property:**
Over every field `K`, `ellStar K` contains NO nonzero pair-difference `e_a - e_b` (`a ≠ b`). -/
theorem ellStar_no_pair_diff (K : Type*) [Field K] (a b : Fin 4) (hab : a ≠ b) :
    pairDiff K a b ∉ ellStar K := by
  intro hmem
  rw [ellStar, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul] at hc
    have ha := congrFun hc a
    simp [pairDiff, hab] at ha
  · have hEx : ∃ k : Fin 4, k ≠ a ∧ k ≠ b := by
      fin_cases a <;> fin_cases b <;> decide
    obtain ⟨k, hka, hkb⟩ := hEx
    have hk := congrFun hc k
    simp only [Pi.smul_apply, smul_eq_mul, pairDiff, Pi.sub_apply,
      Pi.single_eq_of_ne hka, Pi.single_eq_of_ne hkb, sub_self] at hk
    have hvne : vStar K k ≠ 0 := by
      unfold vStar
      split_ifs <;> simp
    exact mul_ne_zero hc0 hvne hk

/-- Over every field `K`, `ellStar K` is NOT a graphic subspace. -/
theorem not_isGraphic_ellStar (K : Type*) [Field K] : ¬ IsGraphicSubspace K (ellStar K) := by
  rintro ⟨S, hS⟩
  have hEx : ∃ p ∈ S, p.1 ≠ p.2 := by
    by_contra hAll
    push Not at hAll
    have hLeBot : ellStar K ≤ ⊥ := by
      rw [hS, Submodule.span_le]
      rintro x ⟨p, hpS, rfl⟩
      have hp := hAll p hpS
      simp [pairDiff, hp]
    have hBot : ellStar K = ⊥ := le_bot_iff.mp hLeBot
    have h0 : Module.finrank K (ellStar K) = 0 := by rw [hBot, finrank_bot]
    rw [finrank_ellStar_eq_one K] at h0
    exact one_ne_zero h0
  obtain ⟨p, hpS, hpne⟩ := hEx
  have hMem : pairDiff K p.1 p.2 ∈ ellStar K := by
    rw [hS]
    exact Submodule.subset_span ⟨p, Finset.mem_coe.mpr hpS, rfl⟩
  exact ellStar_no_pair_diff K p.1 p.2 hpne hMem

/-- Over every field `K`, `gadgetScore K (ellStar K) = 1`. -/
theorem gadgetScore_ellStar_eq_one (K : Type*) [Field K] :
    gadgetScore K (ellStar K) = 1 := by
  have hSup1 : S1 K ⊔ ellStar K = S1 K := sup_eq_left.mpr (ellStar_le_S1 K)
  have hSup2 : S2 K ⊔ ellStar K = S2 K := sup_eq_left.mpr (ellStar_le_S2 K)
  unfold gadgetScore
  rw [hSup1, hSup2, finrank_ellStar_eq_one K]
  ring

private lemma S1_ne_S2 (K : Type*) [Field K] : S1 K ≠ S2 K := by
  intro hEq
  have hMem1 : pairDiff K 0 2 ∈ S1 K :=
    Submodule.subset_span (Set.mem_insert _ _)
  rw [hEq, mem_S2_iff] at hMem1
  have h03 := hMem1.1
  simp [pairDiff] at h03

private lemma finrank_lt_of_not_le {K : Type*} [Field K] {M : Type*} [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] {A B : Submodule K M} (hNot : ¬ B ≤ A) :
    Module.finrank K A < Module.finrank K ↥(A ⊔ B) := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_of_ne le_sup_left (fun h => hNot (sup_eq_left.mp h.symm))

/-- **Exact Uniqueness of the Positive-Score Subspace:**
Over every field `K`, every subspace `U ≤ W4 K` distinct from `ellStar K` satisfies
`gadgetScore K U ≤ 0`. -/
theorem gadgetScore_le_zero_of_ne_ellStar (K : Type*) [Field K]
    {U : Submodule K (Fin 4 → K)} (hUW : U ≤ W4 K) (hNe : U ≠ ellStar K) :
    gadgetScore K U ≤ 0 := by
  have hDimLe : Module.finrank K U ≤ 3 := by
    rw [← finrank_W4_eq_three K]
    exact Submodule.finrank_mono hUW
  have hInc1 : Module.finrank K (S1 K) ≤ Module.finrank K ↥(S1 K ⊔ U) :=
    Submodule.finrank_mono le_sup_left
  have hInc2 : Module.finrank K (S2 K) ≤ Module.finrank K ↥(S2 K ⊔ U) :=
    Submodule.finrank_mono le_sup_left
  have hCases : Module.finrank K U = 0 ∨ Module.finrank K U = 1 ∨
      Module.finrank K U = 2 ∨ Module.finrank K U = 3 := by omega
  rcases hCases with h0 | h1 | h2 | h3
  · unfold gadgetScore
    rw [h0]
    omega
  · have hNotBoth : ¬ (U ≤ S1 K ∧ U ≤ S2 K) := by
      rintro ⟨h1Le, h2Le⟩
      have hInf : U ≤ ellStar K := by
        rw [← S1_inf_S2_eq_ellStar K]
        exact le_inf h1Le h2Le
      have hEq : U = ellStar K :=
        Submodule.eq_of_le_of_finrank_eq hInf (by rw [h1, finrank_ellStar_eq_one K])
      exact hNe hEq
    by_cases hU1 : U ≤ S1 K
    · have hNot2 : ¬ U ≤ S2 K := fun hU2 => hNotBoth ⟨hU1, hU2⟩
      have hLt2 := finrank_lt_of_not_le hNot2
      unfold gadgetScore
      rw [h1]
      omega
    · have hLt1 := finrank_lt_of_not_le hU1
      unfold gadgetScore
      rw [h1]
      omega
  · by_cases hU1 : U ≤ S1 K
    · have hEq1 : U = S1 K :=
        Submodule.eq_of_le_of_finrank_eq hU1 (by rw [h2, finrank_S1_eq_two K])
      have hNot2 : ¬ U ≤ S2 K := by
        intro hU2
        have hEq2 : U = S2 K :=
          Submodule.eq_of_le_of_finrank_eq hU2 (by rw [h2, finrank_S2_eq_two K])
        exact S1_ne_S2 K (hEq1.symm.trans hEq2)
      have hLt2 := finrank_lt_of_not_le hNot2
      unfold gadgetScore
      rw [h2]
      omega
    · have hLt1 := finrank_lt_of_not_le hU1
      unfold gadgetScore
      rw [h2]
      omega
  · have hEqW : U = W4 K :=
      Submodule.eq_of_le_of_finrank_eq hUW (by rw [h3, finrank_W4_eq_three K])
    have hSup1 : S1 K ⊔ U = W4 K := by
      rw [hEqW]
      exact sup_eq_right.mpr (S1_le_W4 K)
    have hSup2 : S2 K ⊔ U = W4 K := by
      rw [hEqW]
      exact sup_eq_right.mpr (S2_le_W4 K)
    unfold gadgetScore
    rw [h3, hSup1, hSup2, finrank_W4_eq_three K, finrank_S1_eq_two K, finrank_S2_eq_two K]
    omega

/-- Over every field `K`, every graphic subspace `U` satisfies `gadgetScore K U ≤ 0`. -/
theorem gadgetScore_le_zero_of_isGraphic (K : Type*) [Field K]
    {U : Submodule K (Fin 4 → K)} (hG : IsGraphicSubspace K U) :
    gadgetScore K U ≤ 0 :=
  gadgetScore_le_zero_of_ne_ellStar K (isGraphic_le_W4 K hG)
    (fun hEq => not_isGraphic_ellStar K (hEq ▸ hG))

/-- **Headline Characteristic-Free `L4 > L3` Separation Theorem (Over EVERY Field `K`):**
Over every field `K` (including `char K = 2`), `ellStar K ≤ W4 K` is a non-graphic 1-dimensional
subspace whose `m = 3` gadget score equals `1`, strictly exceeding `gadgetScore K U' ≤ 0` for
every graphic subspace `U'`. -/
theorem L4_strictly_beats_L3_char_free (K : Type*) [Field K] :
    ∃ U : Submodule K (Fin 4 → K),
      U ≤ W4 K ∧ ¬ IsGraphicSubspace K U ∧ gadgetScore K U = 1 ∧
        ∀ U' : Submodule K (Fin 4 → K), IsGraphicSubspace K U' →
          gadgetScore K U' ≤ 0 ∧ gadgetScore K U' < gadgetScore K U := by
  refine ⟨ellStar K, ellStar_le_W4 K, not_isGraphic_ellStar K, gadgetScore_ellStar_eq_one K, ?_⟩
  intro U' hG
  have hLe := gadgetScore_le_zero_of_isGraphic K hG
  exact ⟨hLe, by rw [gadgetScore_ellStar_eq_one K]; omega⟩

/-- Reflexive 6-vertex partial-order relation `gadgetB` realizing the 6-output `L4 > L3` gadget
directly inside `subspaceScore B 3`:
- vertex `0` sees all 6 outputs `{0, 1, 2, 3, 4, 5}` (2 private outputs `0, 5`, 2 `S1`-outputs
  `1, 3`, 2 `S2`-outputs `2, 4`);
- vertex `1` sees `{1, 3}` (outdegree `2 ≤ 3`);
- vertex `2` sees `{2, 4}` (outdegree `2 ≤ 3`);
- vertices `3, 4, 5` are self-loop-only sinks (outdegree `1 ≤ 3`). -/
def gadgetB (v z : Fin 6) : Prop :=
  v = 0 ∨ (v = 1 ∧ (z = 1 ∨ z = 3)) ∨ (v = 2 ∧ (z = 2 ∨ z = 4)) ∨ v = z

instance : DecidableRel gadgetB := fun v z => by
  unfold gadgetB
  infer_instance

/-- Ambient subspace assignment `gadgetW K` on `Fin 6`:
`W 0 = W4 K`, `W 1 = S1 K`, `W 2 = S2 K`, `W 3 = W 4 = W 5 = ⊥`. -/
def gadgetW (K : Type*) [Field K] : Fin 6 → Submodule K (Fin 4 → K)
  | 0 => W4 K
  | 1 => S1 K
  | 2 => S2 K
  | 3 => ⊥
  | 4 => ⊥
  | 5 => ⊥

/-- Canonical gadget subspace tuple `gadgetTuple K U` fixing `S1 K` at vertex `1`, `S2 K` at
vertex `2`, `⊥` at `3, 4, 5`, and placing `U` at vertex `0`. -/
def gadgetTuple (K : Type*) [Field K] (U : Submodule K (Fin 4 → K)) :
    Fin 6 → Submodule K (Fin 4 → K)
  | 0 => U
  | 1 => S1 K
  | 2 => S2 K
  | 3 => ⊥
  | 4 => ⊥
  | 5 => ⊥

private lemma outputSum_gadgetTuple (K : Type*) [Field K] (U : Submodule K (Fin 4 → K)) :
    outputSum gadgetB (gadgetTuple K U) 0 = U ∧
    outputSum gadgetB (gadgetTuple K U) 1 = S1 K ⊔ U ∧
    outputSum gadgetB (gadgetTuple K U) 2 = S2 K ⊔ U ∧
    outputSum gadgetB (gadgetTuple K U) 3 = S1 K ⊔ U ∧
    outputSum gadgetB (gadgetTuple K U) 4 = S2 K ⊔ U ∧
    outputSum gadgetB (gadgetTuple K U) 5 = U := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · refine iSup₂_le fun v hv => ?_
      fin_cases v <;> simp_all [gadgetB, gadgetTuple]
    · exact le_iSup₂ (f := fun v (_ : gadgetB v 0) => gadgetTuple K U v) 0 (by decide)
  · apply le_antisymm
    · refine iSup₂_le fun v hv => ?_
      fin_cases v <;> simp_all [gadgetB, gadgetTuple]
    · refine sup_le ?_ ?_
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 1) => gadgetTuple K U v) 1 (by decide)
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 1) => gadgetTuple K U v) 0 (by decide)
  · apply le_antisymm
    · refine iSup₂_le fun v hv => ?_
      fin_cases v <;> simp_all [gadgetB, gadgetTuple]
    · refine sup_le ?_ ?_
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 2) => gadgetTuple K U v) 2 (by decide)
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 2) => gadgetTuple K U v) 0 (by decide)
  · apply le_antisymm
    · refine iSup₂_le fun v hv => ?_
      fin_cases v <;> simp_all [gadgetB, gadgetTuple]
    · refine sup_le ?_ ?_
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 3) => gadgetTuple K U v) 1 (by decide)
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 3) => gadgetTuple K U v) 0 (by decide)
  · apply le_antisymm
    · refine iSup₂_le fun v hv => ?_
      fin_cases v <;> simp_all [gadgetB, gadgetTuple]
    · refine sup_le ?_ ?_
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 4) => gadgetTuple K U v) 2 (by decide)
      · exact le_iSup₂ (f := fun v (_ : gadgetB v 4) => gadgetTuple K U v) 0 (by decide)
  · apply le_antisymm
    · refine iSup₂_le fun v hv => ?_
      fin_cases v <;> simp_all [gadgetB, gadgetTuple]
    · exact le_iSup₂ (f := fun v (_ : gadgetB v 5) => gadgetTuple K U v) 0 (by decide)

/-- Exact identity connecting the full `subspaceScore` on `gadgetB` to `gadgetScore`:
`subspaceScore gadgetB 3 (gadgetTuple K U) = gadgetScore K U + 4`. -/
theorem subspaceScore_gadgetTuple_eq (K : Type*) [Field K] (U : Submodule K (Fin 4 → K)) :
    subspaceScore gadgetB 3 (gadgetTuple K U) = gadgetScore K U + 4 := by
  have hOut := outputSum_gadgetTuple K U
  have hS1 : Module.finrank K (S1 K) = 2 := finrank_S1_eq_two K
  have hS2 : Module.finrank K (S2 K) = 2 := finrank_S2_eq_two K
  have h0 : gadgetTuple K U 0 = U := rfl
  have h1 : gadgetTuple K U 1 = S1 K := rfl
  have h2 : gadgetTuple K U 2 = S2 K := rfl
  have h3 : gadgetTuple K U 3 = ⊥ := rfl
  have h4 : gadgetTuple K U 4 = ⊥ := rfl
  have h5 : gadgetTuple K U 5 = ⊥ := rfl
  unfold subspaceScore gadgetScore
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  rw [finrank_congr_submodule h0, finrank_congr_submodule h1, finrank_congr_submodule h2,
    finrank_congr_submodule h3, finrank_congr_submodule h4, finrank_congr_submodule h5,
    finrank_congr_submodule hOut.1, finrank_congr_submodule hOut.2.1,
    finrank_congr_submodule hOut.2.2.1, finrank_congr_submodule hOut.2.2.2.1,
    finrank_congr_submodule hOut.2.2.2.2.1, finrank_congr_submodule hOut.2.2.2.2.2,
    finrank_bot, hS1, hS2]
  push_cast
  ring

/-- **Full-Tuple `L4 > L3` Separation via the Universal No-Pruning Lemma (Over EVERY Field `K`):**
On the reflexive partial order `gadgetB` with ambient subspaces `gadgetW K`, the non-graphic
assignment `gadgetTuple K (ellStar K)` achieves `subspaceScore = 5`, while EVERY admissible tuple
`U` (`∀ v, U v ≤ gadgetW K v`) whose `U 0` is graphic achieves `subspaceScore ≤ 4 < 5`. -/
theorem subspaceScore_L4_strictly_beats_all_graphic_tuples (K : Type*) [Field K] :
    (∀ v : Fin 6, gadgetTuple K (ellStar K) v ≤ gadgetW K v) ∧
    subspaceScore gadgetB 3 (gadgetTuple K (ellStar K)) = 5 ∧
    ∀ U : Fin 6 → Submodule K (Fin 4 → K),
      (∀ v : Fin 6, U v ≤ gadgetW K v) →
      IsGraphicSubspace K (U 0) →
      subspaceScore gadgetB 3 U ≤ 4 ∧
        subspaceScore gadgetB 3 U < subspaceScore gadgetB 3 (gadgetTuple K (ellStar K)) := by
  have hAdmStar : ∀ v : Fin 6, gadgetTuple K (ellStar K) v ≤ gadgetW K v := by
    intro v
    fin_cases v
    · exact ellStar_le_W4 K
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hStarScore : subspaceScore gadgetB 3 (gadgetTuple K (ellStar K)) = 5 := by
    rw [subspaceScore_gadgetTuple_eq K (ellStar K), gadgetScore_ellStar_eq_one K]
    norm_num
  refine ⟨hAdmStar, hStarScore, ?_⟩
  intro U hU hG
  let S : Finset (Fin 6) := {1, 2, 3, 4, 5}
  have hDeg : ∀ v ∈ S, (Finset.univ.filter (fun z : Fin 6 => gadgetB v z)).card ≤ 3 := by
    decide
  have hNP := no_pruning_lemma_finset gadgetB 3 (gadgetW K) U hU S hDeg
  have hEqTuple : (fun v : Fin 6 => if v ∈ S then gadgetW K v else U v) =
      gadgetTuple K (U 0) := by
    funext v
    fin_cases v <;> simp [S, gadgetW, gadgetTuple]
  rw [hEqTuple, subspaceScore_gadgetTuple_eq K (U 0)] at hNP
  have hLe0 := gadgetScore_le_zero_of_isGraphic K hG
  refine ⟨by omega, by omega⟩

end L4StrictSeparation

/-! ## Axiom Verification Guards for All Public Theorems -/

/--
info: 'DMLatticeBridgeAndL4.isTight_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isTight_empty

/--
info: 'DMLatticeBridgeAndL4.isTight_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isTight_univ

/--
info: 'DMLatticeBridgeAndL4.isTight_inter_and_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isTight_inter_and_union

/--
info: 'DMLatticeBridgeAndL4.L_span_inter_eq_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms L_span_inter_eq_inf

/--
info: 'DMLatticeBridgeAndL4.isTight_JStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isTight_JStar

/--
info: 'DMLatticeBridgeAndL4.isTight_JLess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isTight_JLess

/--
info: 'DMLatticeBridgeAndL4.mem_DMComp_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mem_DMComp_self

/--
info: 'DMLatticeBridgeAndL4.singleton_DMComp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms singleton_DMComp_iff

/--
info: 'DMLatticeBridgeAndL4.b_mul_card_le_finrank_K_sup_L_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms b_mul_card_le_finrank_K_sup_L_span

/--
info: 'DMLatticeBridgeAndL4.finrank_ker_sumMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ker_sumMap_eq

/--
info: 'DMLatticeBridgeAndL4.ker_sumMap_hits_target_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ker_sumMap_hits_target_iff

/--
info: 'DMLatticeBridgeAndL4.theoremB1_exact_dm_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms theoremB1_exact_dm_equivalence

/--
info: 'DMLatticeBridgeAndL4.dm_theorem_L2_singleton_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dm_theorem_L2_singleton_step

/--
info: 'DMLatticeBridgeAndL4.direct_sum_of_singleton_DMComp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_of_singleton_DMComp

/--
info: 'DMLatticeBridgeAndL4.nonZero_head_component_of_not_le_JLess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nonZero_head_component_of_not_le_JLess

/--
info: 'DMLatticeBridgeAndL4.trivial_tight_lattice_implies_all_pos_and_all_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trivial_tight_lattice_implies_all_pos_and_all_fail

/--
info: 'DMLatticeBridgeAndL4.aVal_eq_M3_row_of_c3Free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms aVal_eq_M3_row_of_c3Free

/--
info: 'DMLatticeBridgeAndL4.finrank_sup_add_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_sup_add_le_of_le

/--
info: 'DMLatticeBridgeAndL4.no_pruning_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_pruning_lemma

/--
info: 'DMLatticeBridgeAndL4.no_pruning_lemma_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_pruning_lemma_finset

/--
info: 'DMLatticeBridgeAndL4.isGraphic_le_W4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isGraphic_le_W4

/--
info: 'DMLatticeBridgeAndL4.finrank_W4_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_W4_eq_three

/--
info: 'DMLatticeBridgeAndL4.finrank_S1_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_S1_eq_two

/--
info: 'DMLatticeBridgeAndL4.finrank_S2_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_S2_eq_two

/--
info: 'DMLatticeBridgeAndL4.ellStar_le_W4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ellStar_le_W4

/--
info: 'DMLatticeBridgeAndL4.ellStar_le_S1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ellStar_le_S1

/--
info: 'DMLatticeBridgeAndL4.ellStar_le_S2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ellStar_le_S2

/--
info: 'DMLatticeBridgeAndL4.S1_inf_S2_eq_ellStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms S1_inf_S2_eq_ellStar

/--
info: 'DMLatticeBridgeAndL4.finrank_ellStar_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ellStar_eq_one

/--
info: 'DMLatticeBridgeAndL4.ellStar_no_pair_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ellStar_no_pair_diff

/--
info: 'DMLatticeBridgeAndL4.not_isGraphic_ellStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_isGraphic_ellStar

/--
info: 'DMLatticeBridgeAndL4.gadgetScore_ellStar_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gadgetScore_ellStar_eq_one

/--
info: 'DMLatticeBridgeAndL4.gadgetScore_le_zero_of_ne_ellStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gadgetScore_le_zero_of_ne_ellStar

/--
info: 'DMLatticeBridgeAndL4.gadgetScore_le_zero_of_isGraphic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gadgetScore_le_zero_of_isGraphic

/--
info: 'DMLatticeBridgeAndL4.L4_strictly_beats_L3_char_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms L4_strictly_beats_L3_char_free

/--
info: 'DMLatticeBridgeAndL4.subspaceScore_gadgetTuple_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms subspaceScore_gadgetTuple_eq

/--
info: 'DMLatticeBridgeAndL4.subspaceScore_L4_strictly_beats_all_graphic_tuples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspaceScore_L4_strictly_beats_all_graphic_tuples

end DMLatticeBridgeAndL4
