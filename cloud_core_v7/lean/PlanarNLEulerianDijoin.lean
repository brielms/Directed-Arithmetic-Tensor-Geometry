/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Relation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# DATG Core v7 — Compound Strike `S2`: Planar `NL` via Dual Eulerian Dijoins,
Tutte-46 All `2^69` Orientations, & Dominated-Core All-`k` Woodall Beyond Rank 4 / SSC

Standalone, pure-Mathlib formalization of Compound Strike `S2` for Directed Arithmetic Tensor
Geometry (DATG):

1. **Section 1 — Exact `T`-Join Duality, Parity Upgrade, & Exact SCC-Condensation Reduction:**
   - `eulerian_dijoin_iff_dicutFree_TJoin`, `eulerian_dicut_even_parity`, and
     `condensation_eulerian_dijoin_iff` for all finite multidigraphs.
2. **Section 2 — Parity-Upgraded Fractional Eulerian-Dijoin Duality, `F_2` Cycle-Space Kraft Bound,
   & `K_{3,2}` Sharp Separation:**
   - `bridgeless_oddGirth_in_eulerianPolytope`, `k32_parity_upgraded_farkas_gap`,
     `f2_cycle_space_missing_card`, and `f2_cycle_space_kraft_eulerian_dijoin`.
3. **Section 3 — Five Unconditional Zero-4CT Planar `NL` Theorems (`Thm 1.4A–E`) & Exact 46-Vertex
   Tutte Graph Theorem (`Thm 1.3`, ALL `2^69` Orientations):**
   - `odd_regular_dual_tauMC_lt_d_nl`, `bridgeless_tauDJ_lt_oddGirth_nl`,
     `two_spanning_trees_dual_eulerian_dijoin_nl`, `netBalanced_eulerian_component_dijoin`,
     `eulerian_bipartite_twoFactor_balanced_dijoin`, `bounded_directed_path_tjoin_nl`,
     `tutte_fragment_cuts_no_simultaneous_dicut`, and `tutte46_all_orientations_dicutFree_PM`.
4. **Section 4 — Master Dominated-Core All-`k` Weighted Woodall Theorem (`Thm 2.3`, `Cor 2.2`,
   `Cor 2.3A`, `Cor 2.3B`) & Two-Intersecting Arc-Dicut All-`k` Woodall (`Thm 2.4`):**
   - Self-contained Ghouila-Houri TU, cross-free signed-cut TU, and
     `crossing_tight_boxPoly_exists_int_min`, driving
     `woodall_all_k_of_dominated_tight_plus_uncrossed_nontight`,
     `woodall_all_k_of_tight_dominated_dicuts`,
     `woodall_all_k_of_singleton_cosingleton_nontight_min`,
     `woodall_all_k_of_crossFree_dominating_basis`, `dicut_domination_peel_redundancy`, and
     `woodall_all_k_of_two_intersecting_arc_dicuts`.
5. **Section 5 — Certified Concrete Structural Witnesses:**
   - `D12_nonSSC_rank5` (`|V| = 12, |A| = 29, τ_dc = 3`, non-SSC, `ρ = ρ^rev = 5 > 4`, explicit
     3-dijoin partition) and Stage 3 Super-Source Separation (`D_12^S + s*`, single-source SSC yet
     certified non-integral extreme point `z*` of `P_peel`).
-/

namespace DATG.Targets.PlanarNLEulerianDijoin

open Finset
open scoped BigOperators Matrix

/-! ## Section 1: Exact `T`-Join Duality, Parity Upgrade, & Exact SCC-Condensation Reduction -/

section Section1EulerianDijoins

/-- A finite loopless directed multigraph with vertex type `V` and arc type `A`. -/
structure MultiDigraph (V A : Type*) where
  /-- Tail (source) endpoint of each arc. -/
  tail : A → V
  /-- Head (target) endpoint of each arc. -/
  head : A → V
  /-- Every arc has distinct tail and head. -/
  loopless : ∀ a : A, tail a ≠ head a

/-- Arcs leaving a vertex subset `U`. -/
def outArcs {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.tail a ∈ U ∧ D.head a ∉ U

/-- Arcs entering a vertex subset `U`. -/
def inArcs {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.tail a ∉ U ∧ D.head a ∈ U

/-- Undirected cut `δ_D(U)` of all arcs crossing between `U` and `Uᶜ`. -/
def undirCut {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a =>
    (D.tail a ∈ U ∧ D.head a ∉ U) ∨ (D.tail a ∉ U ∧ D.head a ∈ U)

/-- Arcs with both endpoints inside `U`. -/
def innerArcs {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.tail a ∈ U ∧ D.head a ∈ U

/-- Undirected incidence degree of vertex `v` in an arc subset `S`. -/
def incDeg {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (S : Finset A) (v : V) : ℕ :=
  (S.filter fun a => D.tail a = v).card + (S.filter fun a => D.head a = v).card

/-- Set `Odd(D)` of vertices of odd total undirected incidence degree in `D`. -/
def oddVerts {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) : Finset V :=
  Finset.univ.filter fun v => incDeg D Finset.univ v % 2 = 1

/-- An arc subset `J` is Eulerian if every vertex has even incidence degree in `J`. -/
def IsEulerianSubgraph {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (J : Finset A) : Prop :=
  ∀ v : V, incDeg D J v % 2 = 0

/-- An arc subset `H` is a `T`-join if `deg_H(v) ≡ 1[v ∈ T] (mod 2)` for every vertex `v`. -/
def IsTJoin {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (T : Finset V) (H : Finset A) : Prop :=
  ∀ v : V, incDeg D H v % 2 = if v ∈ T then 1 else 0

/-- A proper nonempty vertex subset `U` is a directed-cut shore if no arcs enter `U`. -/
def IsDicutShore {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ inArcs D U = ∅

/-- Directed cut `δ⁺_D(U)` leaving a shore `U`. -/
def dicut {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  outArcs D U

/-- An arc subset `J` is a dijoin if it meets every directed cut of `D`. -/
def IsDijoin {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (J : Finset A) : Prop :=
  ∀ U : Finset V, IsDicutShore D U → (J ∩ dicut D U).Nonempty

/-- An arc subset `H` is dicut-free if it contains no directed cut of `D`. -/
def IsDicutFree {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (H : Finset A) : Prop :=
  ∀ U : Finset V, IsDicutShore D U → ¬ (dicut D U ⊆ H)

@[simp]
private lemma mem_outArcs {V A : Type*} [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} {a : A} :
    a ∈ outArcs D U ↔ D.tail a ∈ U ∧ D.head a ∉ U := by
  simp [outArcs]

@[simp]
private lemma mem_inArcs {V A : Type*} [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} {a : A} :
    a ∈ inArcs D U ↔ D.tail a ∉ U ∧ D.head a ∈ U := by
  simp [inArcs]

@[simp]
private lemma mem_dicut {V A : Type*} [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} {a : A} :
    a ∈ dicut D U ↔ D.tail a ∈ U ∧ D.head a ∉ U := by
  simp [dicut, outArcs]

@[simp]
private lemma mem_undirCut {V A : Type*} [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} {a : A} :
    a ∈ undirCut D U ↔ (D.tail a ∈ U ∧ D.head a ∉ U) ∨ (D.tail a ∉ U ∧ D.head a ∈ U) := by
  simp [undirCut]

@[simp]
private lemma mem_innerArcs {V A : Type*} [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} {a : A} :
    a ∈ innerArcs D U ↔ D.tail a ∈ U ∧ D.head a ∈ U := by
  simp [innerArcs]

private lemma undirCut_eq_dicut_of_inArcs_empty {V A : Type*} [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} (hin : inArcs D U = ∅) :
    undirCut D U = dicut D U := by
  ext a
  simp only [mem_undirCut, mem_dicut]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso
      have ha : a ∈ inArcs D U := mem_inArcs.mpr h
      rw [hin] at ha
      exact Finset.notMem_empty a ha
  · exact Or.inl

private lemma incDeg_union_of_disjoint {V A : Type*} [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) {S T : Finset A} (hdisj : Disjoint S T) (v : V) :
    incDeg D (S ∪ T) v = incDeg D S v + incDeg D T v := by
  unfold incDeg
  have hd1 := hdisj.mono (Finset.filter_subset (fun a => D.tail a = v) S)
    (Finset.filter_subset (fun a => D.tail a = v) T)
  have hd2 := hdisj.mono (Finset.filter_subset (fun a => D.head a = v) S)
    (Finset.filter_subset (fun a => D.head a = v) T)
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
  omega

private lemma incDeg_add_compl {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (J : Finset A) (v : V) :
    incDeg D J v + incDeg D Jᶜ v = incDeg D Finset.univ v := by
  rw [← incDeg_union_of_disjoint D disjoint_compl_right v, Finset.union_compl]

private lemma incDeg_symmDiff_mod_two {V A : Type*} [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (S T : Finset A) (v : V) :
    incDeg D (symmDiff S T) v % 2 = (incDeg D S v + incDeg D T v) % 2 := by
  have hpart : ∀ P : A → Prop, ∀ [DecidablePred P],
      ((symmDiff S T).filter P).card + 2 * ((S ∩ T).filter P).card =
        (S.filter P).card + (T.filter P).card := by
    intro P _
    have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
    have hT : T = (T \ S) ∪ (S ∩ T) := by
      rw [Finset.inter_comm]
      exact (Finset.sdiff_union_inter T S).symm
    have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
    have h1 : (S.filter P).card = ((S \ T).filter P).card + ((S ∩ T).filter P).card := by
      conv_lhs => rw [hS]
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        ((Finset.disjoint_sdiff_inter S T).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))]
    have h2 : (T.filter P).card = ((T \ S).filter P).card + ((S ∩ T).filter P).card := by
      conv_lhs => rw [hT]
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      refine ((Finset.disjoint_sdiff_inter T S).mono_right ?_).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.inter_comm]
    have hdisj_sd : Disjoint (S \ T) (T \ S) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have h3 : ((symmDiff S T).filter P).card =
        ((S \ T).filter P).card + ((T \ S).filter P).card := by
      rw [hsd, Finset.filter_union, Finset.card_union_of_disjoint]
      exact hdisj_sd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    omega
  have ht := hpart (fun a => D.tail a = v)
  have hh := hpart (fun a => D.head a = v)
  unfold incDeg
  omega

/-- Fundamental handshaking identity over any vertex subset `U`:
`∑_{v ∈ U} deg_S(v) = 2 |S ∩ E(U)| + |S ∩ δ_D(U)|`. -/
lemma sum_incDeg_eq_two_inner_add_cut {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (S : Finset A) (U : Finset V) :
    ∑ v ∈ U, incDeg D S v =
      2 * (S ∩ innerArcs D U).card + (S ∩ undirCut D U).card := by
  have hsum_map : ∀ f : A → V,
      ∑ v ∈ U, (S.filter fun a => f a = v).card = (S.filter fun a => f a ∈ U).card := by
    intro f
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S.filter fun a => f a ∈ U) (t := U)
      (g := f) (f := fun _ => (1 : ℕ)) (fun a ha => (Finset.mem_filter.mp ha).2)
    rw [Finset.card_eq_sum_ones, ← hfib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.card_eq_sum_ones]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨haS, hfv⟩ => ⟨⟨haS, hfv.symm ▸ hv⟩, hfv⟩, fun ⟨⟨haS, _⟩, hfv⟩ => ⟨haS, hfv⟩⟩
  have htail := hsum_map D.tail
  have hhead := hsum_map D.head
  have hsum_split : ∑ v ∈ U, incDeg D S v =
      (S.filter fun a => D.tail a ∈ U).card + (S.filter fun a => D.head a ∈ U).card := by
    unfold incDeg
    rw [Finset.sum_add_distrib, htail, hhead]
  rw [hsum_split]
  have ht_split : (S.filter fun a => D.tail a ∈ U).card =
      (S ∩ innerArcs D U).card + (S ∩ outArcs D U).card := by
    have heq : (S.filter fun a => D.tail a ∈ U) = (S ∩ innerArcs D U) ∪ (S ∩ outArcs D U) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, mem_innerArcs, mem_outArcs]
      by_cases h : D.head a ∈ U <;> tauto
    rw [heq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (mem_outArcs.mp (Finset.mem_inter.mp h2).2).2
      (mem_innerArcs.mp (Finset.mem_inter.mp h1).2).2
  have hh_split : (S.filter fun a => D.head a ∈ U).card =
      (S ∩ innerArcs D U).card + (S ∩ inArcs D U).card := by
    have heq : (S.filter fun a => D.head a ∈ U) = (S ∩ innerArcs D U) ∪ (S ∩ inArcs D U) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, mem_innerArcs, mem_inArcs]
      by_cases h : D.tail a ∈ U <;> tauto
    rw [heq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (mem_inArcs.mp (Finset.mem_inter.mp h2).2).1
      (mem_innerArcs.mp (Finset.mem_inter.mp h1).2).1
  have hcut_split : (S ∩ undirCut D U).card =
      (S ∩ outArcs D U).card + (S ∩ inArcs D U).card := by
    have heq : S ∩ undirCut D U = (S ∩ outArcs D U) ∪ (S ∩ inArcs D U) := by
      ext a
      simp only [Finset.mem_inter, Finset.mem_union, mem_undirCut, mem_outArcs, mem_inArcs]
      tauto
    rw [heq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (mem_inArcs.mp (Finset.mem_inter.mp h2).2).1
      (mem_outArcs.mp (Finset.mem_inter.mp h1).2).1
  omega

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.sum_incDeg_eq_two_inner_add_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_incDeg_eq_two_inner_add_cut

private lemma sum_incDeg_univ {V A : Type*} [Fintype V] [DecidableEq V]
    (D : MultiDigraph V A) (S : Finset A) :
    ∑ v : V, incDeg D S v = 2 * S.card := by
  have hsum_map : ∀ f : A → V,
      ∑ v : V, (S.filter fun a => f a = v).card = S.card := by
    intro f
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
      (g := f) (f := fun _ => (1 : ℕ)) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_eq_sum_ones, ← hfib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_eq_sum_ones]
  unfold incDeg
  rw [Finset.sum_add_distrib, hsum_map D.tail, hsum_map D.head]
  omega

/-- **Theorem 1.1A (`eulerian_dijoin_iff_dicutFree_TJoin`):**
Exact complement equivalence between Eulerian dijoins `J` and dicut-free `Odd(D)`-joins `Jᶜ`. -/
theorem eulerian_dijoin_iff_dicutFree_TJoin {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (J : Finset A) :
    (IsEulerianSubgraph D J ∧ IsDijoin D J) ↔
      (IsTJoin D (oddVerts D) Jᶜ ∧ IsDicutFree D Jᶜ) := by
  have hdeg : IsEulerianSubgraph D J ↔ IsTJoin D (oddVerts D) Jᶜ := by
    constructor <;> intro h v
    · have hadd := incDeg_add_compl D J v
      have hv := h v
      simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hodd <;> omega
    · have hadd := incDeg_add_compl D J v
      have hv := h v
      simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      split_ifs at hv <;> omega
  have hdj : IsDijoin D J ↔ IsDicutFree D Jᶜ := by
    constructor <;> intro h U hU
    · intro hsub
      obtain ⟨a, ha⟩ := h U hU
      rcases Finset.mem_inter.mp ha with ⟨haJ, haD⟩
      exact (Finset.mem_compl.mp (hsub haD)) haJ
    · by_contra hemp
      have hsub : dicut D U ⊆ Jᶜ := by
        intro a haD
        rw [Finset.mem_compl]
        intro haJ
        exact hemp ⟨a, Finset.mem_inter.mpr ⟨haJ, haD⟩⟩
      exact h U hU hsub
  exact and_congr hdeg hdj

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.eulerian_dijoin_iff_dicutFree_TJoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerian_dijoin_iff_dicutFree_TJoin

/-- **Lemma 1.2A (`eulerian_dicut_even_parity`):**
Every Eulerian subgraph crosses every directed cut an even number of times (hence meeting it
forces at least `2` crossing arcs). -/
lemma eulerian_dicut_even_parity {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) {J : Finset A}
    (hE : IsEulerianSubgraph D J) {U : Finset V} (hU : IsDicutShore D U) :
    (J ∩ dicut D U).card % 2 = 0 ∧ ((J ∩ dicut D U).Nonempty ↔ 2 ≤ (J ∩ dicut D U).card) := by
  have hsum := sum_incDeg_eq_two_inner_add_cut D J U
  rw [undirCut_eq_dicut_of_inArcs_empty hU.2.2] at hsum
  have heven_sum : (∑ v ∈ U, incDeg D J v) % 2 = 0 := by
    have h2 : ∀ s : Finset V, (∀ v ∈ s, incDeg D J v % 2 = 0) →
        (∑ v ∈ s, incDeg D J v) % 2 = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert x s hx ih =>
        intro hall
        rw [Finset.sum_insert hx]
        have h1 := hall x (Finset.mem_insert_self x s)
        have h2 := ih fun v hv => hall v (Finset.mem_insert_of_mem hv)
        omega
    exact h2 U fun v _ => hE v
  have hpar : (J ∩ dicut D U).card % 2 = 0 := by omega
  refine ⟨hpar, ?_⟩
  rw [← Finset.card_pos]
  omega

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.eulerian_dicut_even_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerian_dicut_even_parity

/-- Undirected single-step adjacency in `D` using arcs from `E`. -/
def UndirAdj {V A : Type*} (D : MultiDigraph V A) (E : Finset A) (x y : V) : Prop :=
  ∃ a ∈ E, (D.tail a = x ∧ D.head a = y) ∨ (D.tail a = y ∧ D.head a = x)

/-- Undirected reachability in `(V, E)`. -/
def UndirReach {V A : Type*} (D : MultiDigraph V A) (E : Finset A) : V → V → Prop :=
  Relation.ReflTransGen (UndirAdj D E)

private lemma undirAdj_symm {V A : Type*} {D : MultiDigraph V A} {E : Finset A} {x y : V}
    (h : UndirAdj D E x y) : UndirAdj D E y x := by
  rcases h with ⟨a, ha, h1 | h2⟩
  · exact ⟨a, ha, Or.inr h1⟩
  · exact ⟨a, ha, Or.inl h2⟩

private lemma undirReach_symm {V A : Type*} {D : MultiDigraph V A} {E : Finset A} {x y : V}
    (h : UndirReach D E x y) : UndirReach D E y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (undirAdj_symm hstep)).trans ih

private lemma undirReach_mono {V A : Type*} {D : MultiDigraph V A} {E₁ E₂ : Finset A}
    (hsub : E₁ ⊆ E₂) {x y : V} (h : UndirReach D E₁ x y) : UndirReach D E₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨a, ha, hdir⟩
    exact ih.tail ⟨a, hsub ha, hdir⟩

private lemma incDeg_singleton_mod_two {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (a : A) (w : V) :
    incDeg D {a} w % 2 =
      ((if w = D.tail a then 1 else 0) + (if w = D.head a then 1 else 0)) % 2 := by
  unfold incDeg
  have h1 : (({a} : Finset A).filter fun e => D.tail e = w).card =
      if w = D.tail a then 1 else 0 := by
    by_cases h : w = D.tail a
    · subst h; simp [Finset.filter_singleton]
    · simp [Finset.filter_singleton, h, Ne.symm h]
  have h2 : (({a} : Finset A).filter fun e => D.head e = w).card =
      if w = D.head a then 1 else 0 := by
    by_cases h : w = D.head a
    · subst h; simp [Finset.filter_singleton]
    · simp [Finset.filter_singleton, h, Ne.symm h]
  rw [h1, h2]

/-- Walk-toggling lemma: whenever `u` reaches `v` in `(V, E)`, there exists `F ⊆ E` toggling
the degree parity precisely at `{u, v}` (and at no vertices if `u = v`). -/
lemma exists_pair_tjoin_of_undirReach {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) {E : Finset A} {u v : V} (h : UndirReach D E u v) :
    ∃ F : Finset A, F ⊆ E ∧
      ∀ w : V, incDeg D F w % 2 = ((if w = u then 1 else 0) + (if w = v then 1 else 0)) % 2 := by
  classical
  induction h with
  | refl =>
    refine ⟨∅, Finset.empty_subset E, fun w => ?_⟩
    simp only [incDeg, Finset.filter_empty, Finset.card_empty, add_zero, Nat.zero_mod]
    split_ifs <;> omega
  | @tail x y _ hstep ih =>
    obtain ⟨F, hFE, hFdeg⟩ := ih
    rcases hstep with ⟨a, haE, ⟨hax, hay⟩ | ⟨hay, hax⟩⟩
    · refine ⟨symmDiff F {a}, ?_, fun w => ?_⟩
      · intro e he
        rcases Finset.mem_symmDiff.mp he with ⟨heF, _⟩ | ⟨heA, _⟩
        · exact hFE heF
        · rw [Finset.mem_singleton.mp heA]; exact haE
      · rw [incDeg_symmDiff_mod_two, Nat.add_mod, hFdeg w, incDeg_singleton_mod_two, hax, hay]
        split_ifs <;> omega
    · refine ⟨symmDiff F {a}, ?_, fun w => ?_⟩
      · intro e he
        rcases Finset.mem_symmDiff.mp he with ⟨heF, _⟩ | ⟨heA, _⟩
        · exact hFE heF
        · rw [Finset.mem_singleton.mp heA]; exact haE
      · rw [incDeg_symmDiff_mod_two, Nat.add_mod, hFdeg w, incDeg_singleton_mod_two, hax, hay]
        split_ifs <;> omega

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.exists_pair_tjoin_of_undirReach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_pair_tjoin_of_undirReach

/-- Every even-sized set `S` of vertices mutually reachable inside `(V, E)` admits an `S`-join
`F ⊆ E`. -/
lemma exists_tjoin_of_connected_even {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (E : Finset A) :
    ∀ (n : ℕ) (S : Finset V), S.card = 2 * n →
      (∀ u ∈ S, ∀ v ∈ S, UndirReach D E u v) →
      ∃ F : Finset A, F ⊆ E ∧ IsTJoin D S F := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    refine ⟨∅, Finset.empty_subset E, fun v => ?_⟩
    simp [incDeg]
  | succ k ih =>
    intro S hcard hconn
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huS⟩ := hne
    have hcard_er : (S.erase u).card = 2 * k + 1 := by
      rw [Finset.card_erase_of_mem huS]; omega
    obtain ⟨v, hv_er⟩ := Finset.card_pos.mp (show 0 < (S.erase u).card by omega)
    have hvu : v ≠ u := (Finset.mem_erase.mp hv_er).1
    have hvS : v ∈ S := (Finset.mem_erase.mp hv_er).2
    let S' : Finset V := (S.erase u).erase v
    have hS'_card : S'.card = 2 * k := by
      rw [Finset.card_erase_of_mem hv_er, hcard_er]; omega
    have hS'_sub : S' ⊆ S := (Finset.erase_subset v _).trans (Finset.erase_subset u S)
    obtain ⟨F₁, hF₁E, hF₁deg⟩ := exists_pair_tjoin_of_undirReach D (hconn u huS v hvS)
    obtain ⟨F₂, hF₂E, hF₂tj⟩ :=
      ih S' hS'_card (fun x hx y hy => hconn x (hS'_sub hx) y (hS'_sub hy))
    refine ⟨symmDiff F₁ F₂, ?_, fun w => ?_⟩
    · intro e he
      rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hF₁E h1
      · exact hF₂E h2
    · rw [incDeg_symmDiff_mod_two, Nat.add_mod, hF₁deg w, hF₂tj w]
      by_cases hwu : w = u
      · subst hwu
        have hnotS' : w ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        simp [huS, hnotS', Ne.symm hvu]
      · by_cases hwv : w = v
        · subst hwv
          have hnotS' : w ∉ S' := fun h => (Finset.mem_erase.mp h).1 rfl
          simp [hvS, hnotS', hvu]
        · have hmem : w ∈ S' ↔ w ∈ S := by
            simp [S', Finset.mem_erase, hwu, hwv]
          simp only [hwu, hwv, hmem, ↓reduceIte]
          split_ifs <;> omega

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.exists_tjoin_of_connected_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tjoin_of_connected_even

/-- Directed reachability in `D`. -/
def DirReach {V A : Type*} (D : MultiDigraph V A) : V → V → Prop :=
  Relation.ReflTransGen fun x y => ∃ a : A, D.tail a = x ∧ D.head a = y

/-- Mutual directed reachability equivalence relation defining strongly connected components. -/
def sccSetoid {V A : Type*} (D : MultiDigraph V A) : Setoid V where
  r u v := DirReach D u v ∧ DirReach D v u
  iseqv :=
    { refl := fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      symm := fun ⟨h1, h2⟩ => ⟨h2, h1⟩
      trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨h1.trans h3, h4.trans h2⟩ }

/-- Vertex type of the SCC condensation multidigraph `Cond(D)`. -/
def SCC {V A : Type*} (D : MultiDigraph V A) : Type _ :=
  Quotient (sccSetoid D)

/-- Fintype instance on strongly connected components of a finite multidigraph. -/
noncomputable instance instFintypeSCC {V A : Type*} [Fintype V] (D : MultiDigraph V A) :
    Fintype (SCC D) :=
  open scoped Classical in
  Quotient.fintype (sccSetoid D)

/-- Canonical projection from vertices of `D` to their strongly connected component. -/
def sccOf {V A : Type*} (D : MultiDigraph V A) (v : V) : SCC D :=
  Quotient.mk (sccSetoid D) v

/-- Inter-SCC arcs of `D` (preserving all parallel arcs across distinct SCCs). -/
abbrev InterArc {V A : Type*} (D : MultiDigraph V A) : Type _ :=
  {a : A // sccOf D (D.tail a) ≠ sccOf D (D.head a)}

/-- The SCC condensation multidigraph `Cond(D)` on `SCC D` with arcs `InterArc D`. -/
def condensation {V A : Type*} (D : MultiDigraph V A) : MultiDigraph (SCC D) (InterArc D) where
  tail a := sccOf D (D.tail a.1)
  head a := sccOf D (D.head a.1)
  loopless a := a.2

private lemma dirReach_closed_of_inArcs_empty {V A : Type*} [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} (hin : inArcs D U = ∅) {x y : V}
    (hreach : DirReach D x y) (hy : y ∈ U) : x ∈ U := by
  induction hreach with
  | refl => exact hy
  | @tail u v _ hstep ih =>
    apply ih
    rcases hstep with ⟨a, hta, hha⟩
    by_contra hu
    have ha : a ∈ inArcs D U := mem_inArcs.mpr ⟨hta.symm ▸ hu, hha.symm ▸ hy⟩
    rw [hin] at ha
    exact Finset.notMem_empty a ha

/-- Condensation is always acyclic: no two distinct SCCs mutually reach each other. -/
theorem condensation_acyclic {V A : Type*} (D : MultiDigraph V A) {c₁ c₂ : SCC D}
    (h12 : DirReach (condensation D) c₁ c₂) (h21 : DirReach (condensation D) c₂ c₁) :
    c₁ = c₂ := by
  have hlift : ∀ {x y : SCC D}, DirReach (condensation D) x y →
      ∀ u v : V, sccOf D u = x → sccOf D v = y → DirReach D u v := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro u v hu hv
      have hrel : (sccSetoid D).r u v := Quotient.exact (hu.trans hv.symm)
      exact hrel.1
    | @tail p q _ hstep ih =>
      intro u v hu hv
      rcases hstep with ⟨a, ha_t, ha_h⟩
      have hup : DirReach D u (D.tail a.1) := ih u (D.tail a.1) hu ha_t
      have hstep' : DirReach D (D.tail a.1) (D.head a.1) :=
        Relation.ReflTransGen.single ⟨a.1, rfl, rfl⟩
      have hqv : (sccSetoid D).r (D.head a.1) v := Quotient.exact (ha_h.trans hv.symm)
      exact (hup.trans hstep').trans hqv.1
  obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
  exact Quotient.sound ⟨hlift h12 u v rfl rfl, hlift h21 v u rfl rfl⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.condensation_acyclic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms condensation_acyclic

/-- **Theorem 1.1B (`condensation_eulerian_dijoin_iff`):**
Exact SCC-condensation reduction for Eulerian dijoins on ALL finite multidigraphs `D`:
`D` admits an Eulerian dijoin if and only if its acyclic condensation `Cond(D)` does. -/
theorem condensation_eulerian_dijoin_iff {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) :
    open scoped Classical in
    (∃ J : Finset A, IsEulerianSubgraph D J ∧ IsDijoin D J) ↔
      (∃ J' : Finset (InterArc D), IsEulerianSubgraph (condensation D) J' ∧
        IsDijoin (condensation D) J') := by
  classical
  -- Helper: pull back a condensation shore `Ũ` to `V`.
  let pullShore : Finset (SCC D) → Finset V := fun U' =>
    Finset.univ.filter fun v => sccOf D v ∈ U'
  have hpull_shore : ∀ U' : Finset (SCC D), IsDicutShore (condensation D) U' →
      IsDicutShore D (pullShore U') := by
    intro U' ⟨hne, hne_u, hin⟩
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hne
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩⟩
    · intro heq
      apply hne_u
      ext c
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c
      have hv : v ∈ pullShore U' := heq ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rcases mem_inArcs.mp ha with ⟨ht_not, hh_mem⟩
      have ht_not' : sccOf D (D.tail a) ∉ U' := fun h =>
        ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hh_mem' : sccOf D (D.head a) ∈ U' := (Finset.mem_filter.mp hh_mem).2
      have hne_scc : sccOf D (D.tail a) ≠ sccOf D (D.head a) := fun h => ht_not' (h ▸ hh_mem')
      have ha_in : (⟨a, hne_scc⟩ : InterArc D) ∈ inArcs (condensation D) U' :=
        mem_inArcs.mpr ⟨ht_not', hh_mem'⟩
      rw [hin] at ha_in
      exact Finset.notMem_empty _ ha_in
  -- Helper: push forward a shore `U` of `D` to `SCC D`.
  let pushShore : Finset V → Finset (SCC D) := fun U => U.image (sccOf D)
  have hpush_mem : ∀ {U : Finset V}, inArcs D U = ∅ →
      ∀ v : V, sccOf D v ∈ pushShore U ↔ v ∈ U := by
    intro U hin v
    simp only [pushShore, Finset.mem_image]
    constructor
    · rintro ⟨w, hwU, hwv⟩
      have hrel : (sccSetoid D).r w v := Quotient.exact hwv
      exact dirReach_closed_of_inArcs_empty hin hrel.2 hwU
    · intro hvU; exact ⟨v, hvU, rfl⟩
  have hpush_shore : ∀ U : Finset V, IsDicutShore D U →
      IsDicutShore (condensation D) (pushShore U) := by
    intro U ⟨hne, hne_u, hin⟩
    refine ⟨hne.image _, ?_, ?_⟩
    · intro heq
      apply hne_u
      ext v
      simp only [Finset.mem_univ, iff_true]
      rw [← hpush_mem hin v, heq]
      exact Finset.mem_univ _
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rcases mem_inArcs.mp ha with ⟨ht, hh⟩
      change sccOf D (D.tail a.1) ∉ pushShore U at ht
      change sccOf D (D.head a.1) ∈ pushShore U at hh
      rw [hpush_mem hin] at ht hh
      have haD : a.1 ∈ inArcs D U := mem_inArcs.mpr ⟨ht, hh⟩
      rw [hin] at haD
      exact Finset.notMem_empty _ haD
  constructor
  · -- Forward projection: `J' := J ∩ InterArc D`.
    rintro ⟨J, hJE, hJdj⟩
    let J' : Finset (InterArc D) := Finset.univ.filter fun a => a.1 ∈ J
    refine ⟨J', ?_, ?_⟩
    · intro c
      let C : Finset V := Finset.univ.filter fun v => sccOf D v = c
      have hdeg_eq : incDeg (condensation D) J' c = (J ∩ undirCut D C).card := by
        have hdisj : Disjoint (J'.filter fun a => (condensation D).tail a = c)
            (J'.filter fun a => (condensation D).head a = c) := by
          refine Finset.disjoint_filter.mpr fun a _ ht hh => a.2 (ht.trans hh.symm)
        unfold incDeg
        rw [← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
        · intro a ha
          rcases Finset.mem_union.mp ha with h1 | h2
          · rcases Finset.mem_filter.mp h1 with ⟨haJ', htc⟩
            have haJ : a.1 ∈ J := (Finset.mem_filter.mp haJ').2
            refine Finset.mem_inter.mpr ⟨haJ, mem_undirCut.mpr (Or.inl ⟨?_, ?_⟩)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc⟩
            · intro hh; exact a.2 (htc.trans (Finset.mem_filter.mp hh).2.symm)
          · rcases Finset.mem_filter.mp h2 with ⟨haJ', hhc⟩
            have haJ : a.1 ∈ J := (Finset.mem_filter.mp haJ').2
            refine Finset.mem_inter.mpr ⟨haJ, mem_undirCut.mpr (Or.inr ⟨?_, ?_⟩)⟩
            · intro ht; exact a.2 ((Finset.mem_filter.mp ht).2.trans hhc.symm)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhc⟩
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro a ha
          rcases Finset.mem_inter.mp ha with ⟨haJ, hacut⟩
          rcases mem_undirCut.mp hacut with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have htc : sccOf D (D.tail a) = c := (Finset.mem_filter.mp ht).2
            have hhc : sccOf D (D.head a) ≠ c := fun h =>
              hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hne : sccOf D (D.tail a) ≠ sccOf D (D.head a) := fun h => hhc (h.symm.trans htc)
            refine ⟨⟨a, hne⟩, Finset.mem_union_left _ ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haJ⟩, htc⟩
          · have hhc : sccOf D (D.head a) = c := (Finset.mem_filter.mp hh).2
            have htc : sccOf D (D.tail a) ≠ c := fun h =>
              ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hne : sccOf D (D.tail a) ≠ sccOf D (D.head a) := fun h => htc (h.trans hhc)
            refine ⟨⟨a, hne⟩, Finset.mem_union_right _ ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haJ⟩, hhc⟩
      rw [hdeg_eq]
      have hsum := sum_incDeg_eq_two_inner_add_cut D J C
      have heven : (∑ v ∈ C, incDeg D J v) % 2 = 0 := by
        have h2 : ∀ s : Finset V, (∀ v ∈ s, incDeg D J v % 2 = 0) →
            (∑ v ∈ s, incDeg D J v) % 2 = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert x s hx ih =>
            intro hall; rw [Finset.sum_insert hx]
            have h1 := hall x (Finset.mem_insert_self x s)
            have h2 := ih fun v hv => hall v (Finset.mem_insert_of_mem hv)
            omega
        exact h2 C fun v _ => hJE v
      omega
    · intro U' hU'
      obtain ⟨a, ha⟩ := hJdj (pullShore U') (hpull_shore U' hU')
      rcases Finset.mem_inter.mp ha with ⟨haJ, hadc⟩
      rcases mem_dicut.mp hadc with ⟨ht, hh⟩
      have ht' : sccOf D (D.tail a) ∈ U' := (Finset.mem_filter.mp ht).2
      have hh' : sccOf D (D.head a) ∉ U' := fun h =>
        hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne : sccOf D (D.tail a) ≠ sccOf D (D.head a) := fun h => hh' (h ▸ ht')
      exact ⟨⟨a, hne⟩, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haJ⟩, mem_dicut.mpr ⟨ht', hh'⟩⟩⟩
  · -- Backward lifting: inside each SCC `c`, find an `S_c`-join in `intraArcs c`.
    rintro ⟨J', hJ'E, hJ'dj⟩
    let Jinter : Finset A := J'.image Subtype.val
    let compVerts : SCC D → Finset V := fun c => Finset.univ.filter fun v => sccOf D v = c
    let intraArcs : SCC D → Finset A := fun c => innerArcs D (compVerts c)
    -- Every two vertices in `compVerts c` are undirectedly reachable via `intraArcs c`.
    have hcomp_conn : ∀ (c : SCC D) (u : V), u ∈ compVerts c →
        ∀ (v : V), v ∈ compVerts c → UndirReach D (intraArcs c) u v := by
      intro c u hu v hv
      have huc : sccOf D u = c := (Finset.mem_filter.mp hu).2
      have hvc : sccOf D v = c := (Finset.mem_filter.mp hv).2
      have hrel : (sccSetoid D).r u v := Quotient.exact (huc.trans hvc.symm)
      -- Every vertex along a directed path from `u` to `v` stays inside `compVerts c`!
      have hwalk : ∀ {x y : V}, DirReach D x y →
          DirReach D u x → DirReach D y v → UndirReach D (intraArcs c) x y := by
        intro x y hxy
        induction hxy with
        | refl => intro _ _; exact Relation.ReflTransGen.refl
        | @tail p q hpq hstep ih =>
          intro hup hqv
          rcases hstep with ⟨a, hta, hha⟩
          have hpv : DirReach D p v := (Relation.ReflTransGen.single ⟨a, hta, hha⟩).trans hqv
          have hpc : sccOf D p = c := by
            have : (sccSetoid D).r p u := ⟨hpv.trans hrel.2, hup.trans hpq⟩
            exact (Quotient.sound this).trans huc
          have hqc : sccOf D q = c := by
            have : (sccSetoid D).r q u := ⟨hqv.trans hrel.2,
              (hup.trans hpq).trans (Relation.ReflTransGen.single ⟨a, hta, hha⟩)⟩
            exact (Quotient.sound this).trans huc
          have ha_intra : a ∈ intraArcs c := mem_innerArcs.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta.symm ▸ hpc⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hha.symm ▸ hqc⟩⟩
          exact (ih hup hpv).tail ⟨a, ha_intra, Or.inl ⟨hta, hha⟩⟩
      exact hwalk hrel.1 Relation.ReflTransGen.refl Relation.ReflTransGen.refl
    -- Inside each SCC `c`, the odd-degree vertices of `Jinter` have even cardinality.
    have hex_lift : ∀ c : SCC D, ∃ Fc : Finset A,
        Fc ⊆ intraArcs c ∧
        IsTJoin D ((compVerts c).filter fun v => incDeg D Jinter v % 2 = 1) Fc := by
      intro c
      let Sc : Finset V := (compVerts c).filter fun v => incDeg D Jinter v % 2 = 1
      have hsum_cut := sum_incDeg_eq_two_inner_add_cut D Jinter (compVerts c)
      -- `Jinter ∩ undirCut D (compVerts c)` has cardinality `incDeg (condensation D) J' c` (even!).
      have hcut_eq : (Jinter ∩ undirCut D (compVerts c)).card = incDeg (condensation D) J' c := by
        have hdisj : Disjoint (J'.filter fun a => (condensation D).tail a = c)
            (J'.filter fun a => (condensation D).head a = c) :=
          Finset.disjoint_filter.mpr fun a _ ht hh => a.2 (ht.trans hh.symm)
        unfold incDeg
        rw [← Finset.card_union_of_disjoint hdisj]
        symm
        refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
        · intro a ha
          rcases Finset.mem_union.mp ha with h1 | h2
          · rcases Finset.mem_filter.mp h1 with ⟨haJ', htc⟩
            refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haJ',
              mem_undirCut.mpr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc⟩, ?_⟩)⟩
            intro hh; exact a.2 (htc.trans (Finset.mem_filter.mp hh).2.symm)
          · rcases Finset.mem_filter.mp h2 with ⟨haJ', hhc⟩
            refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haJ',
              mem_undirCut.mpr (Or.inr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhc⟩⟩)⟩
            intro ht; exact a.2 ((Finset.mem_filter.mp ht).2.trans hhc.symm)
        · intro a₁ _ a₂ _ h; exact Subtype.ext h
        · intro a ha
          rcases Finset.mem_inter.mp ha with ⟨haJi, hacut⟩
          rcases Finset.mem_image.mp haJi with ⟨a', ha'J', rfl⟩
          rcases mem_undirCut.mp hacut with ⟨ht, _⟩ | ⟨_, hh⟩
          · exact ⟨a', Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨ha'J', (Finset.mem_filter.mp ht).2⟩), rfl⟩
          · exact ⟨a', Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨ha'J', (Finset.mem_filter.mp hh).2⟩), rfl⟩
      have hsum_even : (∑ v ∈ compVerts c, incDeg D Jinter v) % 2 = 0 := by
        have hJc := hJ'E c
        omega
      have hSc_even : Sc.card % 2 = 0 := by
        have hmod : ∀ s : Finset V,
            (s.filter fun v => incDeg D Jinter v % 2 = 1).card % 2 =
              (∑ v ∈ s, incDeg D Jinter v) % 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ih =>
            rw [Finset.filter_insert, Finset.sum_insert hx]
            split_ifs with hodd
            · rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1)]
              omega
            · omega
        rw [hmod (compVerts c), hsum_even]
      exact exists_tjoin_of_connected_even D (intraArcs c) (Sc.card / 2) Sc (by omega)
        (fun u hu v hv => hcomp_conn c u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1)
    choose F hF_sub hF_tj using hex_lift
    let J : Finset A := Jinter ∪ Finset.univ.biUnion F
    have hdisj_inter : Disjoint Jinter (Finset.univ.biUnion F) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_image.mp ha1 with ⟨a', _, rfl⟩
      rcases Finset.mem_biUnion.mp ha2 with ⟨c, _, haFc⟩
      have hmem := mem_innerArcs.mp (hF_sub c haFc)
      exact a'.2 ((Finset.mem_filter.mp hmem.1).2.trans (Finset.mem_filter.mp hmem.2).2.symm)
    refine ⟨J, ?_, ?_⟩
    · intro v
      rw [incDeg_union_of_disjoint D hdisj_inter v]
      let cv : SCC D := sccOf D v
      -- Only `F cv` can contain arcs incident to `v`.
      have hbi_eq : incDeg D (Finset.univ.biUnion F) v = incDeg D (F cv) v := by
        unfold incDeg
        congr 1
        · congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨c, haFc⟩, ht⟩
            have hc : c = cv :=
              (Finset.mem_filter.mp (mem_innerArcs.mp (hF_sub c haFc)).1).2.symm.trans
                (congrArg (sccOf D) ht)
            exact ⟨hc ▸ haFc, ht⟩
          · rintro ⟨haF, ht⟩; exact ⟨⟨cv, haF⟩, ht⟩
        · congr 1; ext a
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨c, haFc⟩, hh⟩
            have hc : c = cv :=
              (Finset.mem_filter.mp (mem_innerArcs.mp (hF_sub c haFc)).2).2.symm.trans
                (congrArg (sccOf D) hh)
            exact ⟨hc ▸ haFc, hh⟩
          · rintro ⟨haF, hh⟩; exact ⟨⟨cv, haF⟩, hh⟩
      rw [hbi_eq]
      have htj := hF_tj cv v
      have hv_comp : v ∈ compVerts cv := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
      simp only [Finset.mem_filter, hv_comp, true_and] at htj
      split_ifs at htj <;> omega
    · intro U hU
      obtain ⟨a, ha⟩ := hJ'dj (pushShore U) (hpush_shore U hU)
      rcases Finset.mem_inter.mp ha with ⟨haJ', hadc⟩
      rcases mem_dicut.mp hadc with ⟨ht, hh⟩
      change sccOf D (D.tail a.1) ∈ pushShore U at ht
      change sccOf D (D.head a.1) ∉ pushShore U at hh
      rw [hpush_mem hU.2.2] at ht hh
      exact ⟨a.1, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ haJ'), mem_dicut.mpr ⟨ht, hh⟩⟩⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.condensation_eulerian_dijoin_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms condensation_eulerian_dijoin_iff

end Section1EulerianDijoins

/-! ## Section 2: Fractional Eulerian-Dijoin Duality, `F_2` Kraft Bound, & `K_{3,2}` Gap -/

section Section2FractionalDualityAndKraft

/-- Every bridgeless multidigraph has odd-cut connectivity at least `3`. -/
lemma bridgeless_oddCut_ge_three {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A)
    (hbr : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 2 ≤ (undirCut D U).card)
    (U : Finset V) (hodd : (undirCut D U).card % 2 = 1) :
    3 ≤ (undirCut D U).card := by
  have hne : U.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp [undirCut] at hodd
  have hnu : U ≠ Finset.univ := by
    intro hu
    subst hu
    simp [undirCut] at hodd
  have h2 := hbr U hne hnu
  omega

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.bridgeless_oddCut_ge_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bridgeless_oddCut_ge_three

/-- **Theorem 1.2B(2)–(3) (`bridgeless_oddGirth_in_eulerianPolytope`):**
If every odd undirected cut of `D` has size `≥ g0` (`3 ≤ g0`), then the uniform vector
`y = (1 - 1 / g0) · 1_A` satisfies EVERY Barahona–Grötschel / Edmonds–Johnson odd-cut inequality
of `P_Eul(D)`, AND achieves the parity-upgraded lower bound `y(δ⁺(U)) ≥ 2` on every directed cut
of size `≥ 3`. -/
theorem bridgeless_oddGirth_in_eulerianPolytope {V A : Type*} [Fintype A] [DecidableEq V]
    [DecidableEq A] (D : MultiDigraph V A) (g0 : ℕ) (hg0 : 3 ≤ g0)
    (hodd : ∀ U : Finset V, (undirCut D U).card % 2 = 1 → g0 ≤ (undirCut D U).card) :
    (∀ (U : Finset V) (F : Finset A), F ⊆ undirCut D U → F.card % 2 = 1 →
      ((1 - (1 : ℚ) / g0) * F.card) - ((1 - (1 : ℚ) / g0) * (undirCut D U \ F).card) ≤
        (F.card : ℚ) - 1) ∧
    (∀ U : Finset V, 3 ≤ (dicut D U).card →
      (2 : ℚ) ≤ (1 - (1 : ℚ) / g0) * (dicut D U).card) := by
  have hg0_pos : (0 : ℚ) < (g0 : ℚ) := by positivity
  have hg0_ge3 : (3 : ℚ) ≤ (g0 : ℚ) := by exact_mod_cast hg0
  have halpha_le1 : 1 - (1 : ℚ) / g0 ≤ 1 := by
    have : (0 : ℚ) ≤ (1 : ℚ) / g0 := by positivity
    linarith
  have halpha_ge : (2 : ℚ) / 3 ≤ 1 - (1 : ℚ) / g0 := by
    have h1 : (1 : ℚ) / g0 ≤ (1 : ℚ) / 3 :=
      one_div_le_one_div_of_le (by norm_num) hg0_ge3
    linarith
  constructor
  · intro U F hFsub hFodd
    have hcard_le : F.card ≤ (undirCut D U).card := Finset.card_le_card hFsub
    have hsd_card : (undirCut D U \ F).card = (undirCut D U).card - F.card :=
      Finset.card_sdiff_of_subset hFsub
    by_cases heq : F.card = (undirCut D U).card
    · have hcut_odd : (undirCut D U).card % 2 = 1 := heq ▸ hFodd
      have hge : g0 ≤ F.card := heq ▸ hodd U hcut_odd
      have hgeQ : (g0 : ℚ) ≤ (F.card : ℚ) := by exact_mod_cast hge
      have hsd0 : (undirCut D U \ F).card = 0 := by omega
      rw [hsd0, Nat.cast_zero, mul_zero, sub_zero]
      have hdiv : (1 : ℚ) ≤ (F.card : ℚ) / (g0 : ℚ) := (one_le_div hg0_pos).mpr hgeQ
      have hrew : (1 - (1 : ℚ) / g0) * (F.card : ℚ) = (F.card : ℚ) - (F.card : ℚ) / (g0 : ℚ) := by
        ring
      linarith
    · have hlt : F.card < (undirCut D U).card := lt_of_le_of_ne hcard_le heq
      have hsd_ge1 : (1 : ℚ) ≤ ((undirCut D U \ F).card : ℚ) := by
        exact_mod_cast (show 1 ≤ (undirCut D U \ F).card by omega)
      have hF_ge1 : (1 : ℚ) ≤ (F.card : ℚ) := by exact_mod_cast (show 1 ≤ F.card by omega)
      have halpha_nn : (0 : ℚ) ≤ 1 - (1 : ℚ) / g0 := by linarith
      nlinarith
  · intro U h3
    have h3Q : (3 : ℚ) ≤ ((dicut D U).card : ℚ) := by exact_mod_cast h3
    nlinarith

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.bridgeless_oddGirth_in_eulerianPolytope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bridgeless_oddGirth_in_eulerianPolytope

/-- Complete bipartite orientation `K_{3,2}` (dual of the digon triangle `K_3^{↔}`):
3 sources `{0, 1, 2}` of out-degree 2, 2 sinks `{3, 4}` of in-degree 3. -/
def K32 : MultiDigraph (Fin 5) (Fin 3 × Fin 2) where
  tail a := a.1.castAdd 2
  head a := a.2.natAdd 3
  loopless a := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega

/-- **Theorem 1.2B(4) (`k32_parity_upgraded_farkas_gap`):**
Sharp separation at `τ_dc = 2` on `K_{3,2}`:
1. Every source singleton `{a_i}` (`i : Fin 3`) is a dicut shore of size `2`, and every dicut of
   `K_{3,2}` has size `≥ 2`.
2. Every Eulerian subgraph `J` of `K_{3,2}` satisfies `∑ i : Fin 3, |J ∩ δ⁺({a_i})| ≤ 4`.
3. Consequently `K_{3,2}` admits NO Eulerian dijoin, and every convex combination `y` of Eulerian
   subgraphs satisfies `∑ i : Fin 3, y(δ⁺({a_i})) ≤ 4` (hence `min_i y(δ⁺({a_i})) ≤ 4/3 < 2`),
   while the naive relaxation `y = (1/2) · 1_A` satisfies `y(δ⁺(U)) ≥ 1` on every dicut. -/
theorem k32_parity_upgraded_farkas_gap :
    (∀ i : Fin 3, IsDicutShore K32 {i.castAdd 2} ∧ (dicut K32 {i.castAdd 2}).card = 2) ∧
    (∀ U : Finset (Fin 5), IsDicutShore K32 U → 2 ≤ (dicut K32 U).card) ∧
    (∀ J : Finset (Fin 3 × Fin 2), IsEulerianSubgraph K32 J →
      ∑ i : Fin 3, (J ∩ dicut K32 {i.castAdd 2}).card ≤ 4) ∧
    (∀ J : Finset (Fin 3 × Fin 2), IsEulerianSubgraph K32 J → ¬ IsDijoin K32 J) ∧
    (∀ (ι : Finset (Finset (Fin 3 × Fin 2))) (lam : Finset (Fin 3 × Fin 2) → ℚ),
      (∀ J ∈ ι, IsEulerianSubgraph K32 J) → (∀ J ∈ ι, 0 ≤ lam J) → (∑ J ∈ ι, lam J = 1) →
      ∃ i : Fin 3,
        (∑ a ∈ dicut K32 {i.castAdd 2}, ∑ J ∈ ι, if a ∈ J then lam J else 0) ≤ (4 : ℚ) / 3) ∧
    (∀ U : Finset (Fin 5), IsDicutShore K32 U →
      (1 : ℚ) ≤ ∑ _a ∈ dicut K32 U, ((1 : ℚ) / 2)) := by
  have hsrc : ∀ i : Fin 3, IsDicutShore K32 {i.castAdd 2} ∧ (dicut K32 {i.castAdd 2}).card = 2 := by
    intro i
    fin_cases i <;> constructor
    · refine ⟨Finset.singleton_nonempty _, by decide, by decide⟩
    · decide
    · refine ⟨Finset.singleton_nonempty _, by decide, by decide⟩
    · decide
    · refine ⟨Finset.singleton_nonempty _, by decide, by decide⟩
    · decide
  have htau2 : ∀ U : Finset (Fin 5), IsDicutShore K32 U → 2 ≤ (dicut K32 U).card := by
    intro U ⟨hne, hnu, hin⟩
    have hback : ∀ (i : Fin 3) (j : Fin 2), j.natAdd 3 ∈ U → i.castAdd 2 ∈ U := by
      intro i j hj
      by_contra hi
      have ha : (i, j) ∈ inArcs K32 U := mem_inArcs.mpr ⟨hi, hj⟩
      rw [hin] at ha
      exact Finset.notMem_empty _ ha
    -- Case split on whether any sink `{3, 4}` lies in `U`.
    by_cases hsink : (3 : Fin 5) ∈ U ∨ (4 : Fin 5) ∈ U
    · have hall_src : ∀ i : Fin 3, i.castAdd 2 ∈ U := by
        intro i
        rcases hsink with h3 | h4
        · exact hback i 0 h3
        · exact hback i 1 h4
      have hmiss : (3 : Fin 5) ∉ U ∨ (4 : Fin 5) ∉ U := by
        by_contra hboth
        push Not at hboth
        apply hnu
        ext v
        simp only [Finset.mem_univ, iff_true]
        fin_cases v
        · exact hall_src 0
        · exact hall_src 1
        · exact hall_src 2
        · exact hboth.1
        · exact hboth.2
      rcases hmiss with hm3 | hm4
      · have hsub : ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2)) ⊆ dicut K32 U := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> exact mem_dicut.mpr ⟨hall_src _, hm3⟩
        have h3 := Finset.card_le_card hsub
        have hcard3 : ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2)).card = 3 := by decide
        omega
      · have hsub : ({(0, 1), (1, 1), (2, 1)} : Finset (Fin 3 × Fin 2)) ⊆ dicut K32 U := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> exact mem_dicut.mpr ⟨hall_src _, hm4⟩
        have h3 := Finset.card_le_card hsub
        have hcard3 : ({(0, 1), (1, 1), (2, 1)} : Finset (Fin 3 × Fin 2)).card = 3 := by decide
        omega
    · push Not at hsink
      obtain ⟨u, huU⟩ := hne
      have hu_src : ∃ i : Fin 3, u = i.castAdd 2 := by
        fin_cases u
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact (hsink.1 huU).elim
        · exact (hsink.2 huU).elim
      obtain ⟨i, rfl⟩ := hu_src
      have hsub : ({(i, 0), (i, 1)} : Finset (Fin 3 × Fin 2)) ⊆ dicut K32 U := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact mem_dicut.mpr ⟨huU, hsink.1⟩
        · exact mem_dicut.mpr ⟨huU, hsink.2⟩
      have h2 := Finset.card_le_card hsub
      have hcard2 : ({(i, 0), (i, 1)} : Finset (Fin 3 × Fin 2)).card = 2 := by
        rw [Finset.card_pair]
        intro h
        have hv : (0 : Fin 2) = 1 := congrArg Prod.snd h
        exact absurd hv (by decide)
      omega
  have hsum4 : ∀ J : Finset (Fin 3 × Fin 2), IsEulerianSubgraph K32 J →
      ∑ i : Fin 3, (J ∩ dicut K32 {i.castAdd 2}).card ≤ 4 := by
    intro J hE
    have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun i => J ∩ dicut K32 {i.castAdd 2}) := by
      intro i _ j _ hij
      change Disjoint (J ∩ dicut K32 {i.castAdd 2}) (J ∩ dicut K32 {j.castAdd 2})
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := Finset.mem_singleton.mp (mem_dicut.mp (Finset.mem_inter.mp ha1).2).1
      have h2 := Finset.mem_singleton.mp (mem_dicut.mp (Finset.mem_inter.mp ha2).2).1
      have heq : i.castAdd 2 = j.castAdd 2 := h1.symm.trans h2
      apply hij
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    have hsum_eq_card : ∑ i : Fin 3, (J ∩ dicut K32 {i.castAdd 2}).card = J.card := by
      rw [← Finset.card_biUnion hdisj]
      congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, mem_dicut,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hJ, _⟩; exact hJ
      · intro hJ
        refine ⟨i, hJ, rfl, ?_⟩
        intro h
        have hv := congrArg Fin.val h
        simp only [K32, Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
    -- Also `J.card = incDeg K32 J 3 + incDeg K32 J 4`.
    have hcard_sinks : J.card = incDeg K32 J 3 + incDeg K32 J 4 := by
      have ht0 : ∀ v : Fin 5, v = 3 ∨ v = 4 → (J.filter fun a => K32.tail a = v).card = 0 := by
        intro v hv
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _ heq
        have hval := congrArg Fin.val heq
        rcases hv with rfl | rfl <;> (simp only [K32, Fin.val_castAdd] at hval; omega)
      have h3 : incDeg K32 J 3 = (J.filter fun a => a.2 = 0).card := by
        unfold incDeg
        rw [ht0 3 (Or.inl rfl), zero_add]
        congr 1; ext ⟨i, j⟩
        have hiff : j.natAdd 3 = (3 : Fin 5) ↔ j = 0 := by fin_cases j <;> decide
        rw [Finset.mem_filter, Finset.mem_filter]
        exact and_congr_right fun _ => hiff
      have h4 : incDeg K32 J 4 = (J.filter fun a => a.2 = 1).card := by
        unfold incDeg
        rw [ht0 4 (Or.inr rfl), zero_add]
        congr 1; ext ⟨i, j⟩
        have hiff : j.natAdd 3 = (4 : Fin 5) ↔ j = 1 := by fin_cases j <;> decide
        rw [Finset.mem_filter, Finset.mem_filter]
        exact and_congr_right fun _ => hiff
      rw [h3, h4, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun a _ h0 h1 => by
        rw [h0] at h1; exact absurd h1 (by decide))]
      congr 1; ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter]
      fin_cases j <;> simp
    have hdeg_le3 : ∀ v : Fin 5, v = 3 ∨ v = 4 → incDeg K32 J v ≤ 3 := by
      intro v hv
      have hle : incDeg K32 J v ≤ incDeg K32 Finset.univ v := by
        unfold incDeg
        exact Nat.add_le_add
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J)))
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J)))
      rcases hv with rfl | rfl
      · have h3 : incDeg K32 Finset.univ 3 = 3 := by decide
        omega
      · have h4 : incDeg K32 Finset.univ 4 = 3 := by decide
        omega
    have he3 := hE 3
    have he4 := hE 4
    have hl3 := hdeg_le3 3 (Or.inl rfl)
    have hl4 := hdeg_le3 4 (Or.inr rfl)
    omega
  have hno_eul_dj : ∀ J : Finset (Fin 3 × Fin 2), IsEulerianSubgraph K32 J → ¬ IsDijoin K32 J := by
    intro J hE hdj
    have hge2 : ∀ i : Fin 3, 2 ≤ (J ∩ dicut K32 {i.castAdd 2}).card := fun i =>
      (eulerian_dicut_even_parity K32 hE (hsrc i).1).2.mp (hdj _ (hsrc i).1)
    have hsum6 : 6 ≤ ∑ i : Fin 3, (J ∩ dicut K32 {i.castAdd 2}).card := by
      calc 6 = ∑ _i : Fin 3, 2 := by decide
        _ ≤ ∑ i : Fin 3, (J ∩ dicut K32 {i.castAdd 2}).card :=
            Finset.sum_le_sum fun i _ => hge2 i
    have h4 := hsum4 J hE
    omega
  have hfarkas : ∀ (ι : Finset (Finset (Fin 3 × Fin 2))) (lam : Finset (Fin 3 × Fin 2) → ℚ),
      (∀ J ∈ ι, IsEulerianSubgraph K32 J) → (∀ J ∈ ι, 0 ≤ lam J) → (∑ J ∈ ι, lam J = 1) →
      ∃ i : Fin 3,
        (∑ a ∈ dicut K32 {i.castAdd 2}, ∑ J ∈ ι, if a ∈ J then lam J else 0) ≤ (4 : ℚ) / 3 := by
    intro ι lam hE hnn hsum1
    have htot : ∑ i : Fin 3, ∑ a ∈ dicut K32 {i.castAdd 2},
        ∑ J ∈ ι, (if a ∈ J then lam J else 0) ≤ 4 := by
      have hswap : ∑ i : Fin 3, ∑ a ∈ dicut K32 {i.castAdd 2},
          ∑ J ∈ ι, (if a ∈ J then lam J else 0) =
          ∑ J ∈ ι, lam J * (∑ i : Fin 3, ((J ∩ dicut K32 {i.castAdd 2}).card : ℚ)) := by
        calc ∑ i : Fin 3, ∑ a ∈ dicut K32 {i.castAdd 2}, ∑ J ∈ ι, (if a ∈ J then lam J else 0)
            = ∑ i : Fin 3, ∑ J ∈ ι, ∑ a ∈ dicut K32 {i.castAdd 2},
                (if a ∈ J then lam J else 0) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ J ∈ ι, ∑ i : Fin 3, ∑ a ∈ dicut K32 {i.castAdd 2},
                (if a ∈ J then lam J else 0) :=
                Finset.sum_comm
          _ = ∑ J ∈ ι, lam J * (∑ i : Fin 3, ((J ∩ dicut K32 {i.castAdd 2}).card : ℚ)) := by
                refine Finset.sum_congr rfl fun J _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                have hflt : (dicut K32 {i.castAdd 2}).filter (fun a => a ∈ J) =
                    J ∩ dicut K32 {i.castAdd 2} := by
                  ext a; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
                rw [hflt]
      rw [hswap]
      calc ∑ J ∈ ι, lam J * (∑ i : Fin 3, ((J ∩ dicut K32 {i.castAdd 2}).card : ℚ))
          ≤ ∑ J ∈ ι, lam J * 4 := by
            refine Finset.sum_le_sum fun J hJ => ?_
            have h4J : (∑ i : Fin 3, ((J ∩ dicut K32 {i.castAdd 2}).card : ℚ)) ≤ 4 := by
              exact_mod_cast hsum4 J (hE J hJ)
            exact mul_le_mul_of_nonneg_left h4J (hnn J hJ)
        _ = (∑ J ∈ ι, lam J) * 4 := (Finset.sum_mul _ _ _).symm
        _ = 4 := by rw [hsum1, one_mul]
    by_contra hall
    push Not at hall
    have hsum_gt : ∑ _i : Fin 3, ((4 : ℚ) / 3) <
        ∑ i : Fin 3, ∑ a ∈ dicut K32 {i.castAdd 2}, ∑ J ∈ ι, (if a ∈ J then lam J else 0) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
    have h4eq : (∑ _i : Fin 3, ((4 : ℚ) / 3)) = 4 := by norm_num
    linarith
  have hnaive : ∀ U : Finset (Fin 5), IsDicutShore K32 U →
      (1 : ℚ) ≤ ∑ _a ∈ dicut K32 U, ((1 : ℚ) / 2) := by
    intro U hU
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (2 : ℚ) ≤ ((dicut K32 U).card : ℚ) := by exact_mod_cast htau2 U hU
    linarith
  exact ⟨hsrc, htau2, hsum4, hno_eul_dj, hfarkas, hnaive⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.k32_parity_upgraded_farkas_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k32_parity_upgraded_farkas_gap

/-- The `𝔽₂` cycle space `Z(D)` of all Eulerian subgraphs of `D`. -/
noncomputable def cycleSpace {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) : Finset (Finset A) :=
  open scoped Classical in
  Finset.univ.filter (IsEulerianSubgraph D)

/-- A minimal directed cut shore (bond): nonempty directed cut whose two shores `U` and `Uᶜ`
are each undirectedly connected internally. -/
def IsMinimalDicutShore {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Prop :=
  IsDicutShore D U ∧
  (dicut D U).Nonempty ∧
  (∀ u ∈ U, ∀ v ∈ U, UndirReach D (innerArcs D U) u v) ∧
  (∀ u ∈ Uᶜ, ∀ v ∈ Uᶜ, UndirReach D (innerArcs D Uᶜ) u v)

private lemma card_evenSubsets {A : Type*} {K : Finset A} (hne : K.Nonempty) :
    (K.powerset.filter fun S => S.card % 2 = 0).card = 2 ^ (K.card - 1) := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  let K' := K.erase e₀
  have hK' : (K'.powerset).card = 2 ^ (K.card - 1) := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem he₀]
  rw [← hK']
  symm
  refine Finset.card_bij (fun T _ => if T.card % 2 = 0 then T else insert e₀ T) ?_ ?_ ?_
  · intro T hT
    have hTsub : T ⊆ K' := Finset.mem_powerset.mp hT
    have he₀_not : e₀ ∉ T := fun h => (Finset.notMem_erase e₀ K) (hTsub h)
    have hTK : T ⊆ K := hTsub.trans (Finset.erase_subset e₀ K)
    rw [Finset.mem_filter, Finset.mem_powerset]
    split_ifs with hev
    · exact ⟨hTK, hev⟩
    · refine ⟨Finset.insert_subset he₀ hTK, ?_⟩
      rw [Finset.card_insert_of_notMem he₀_not]
      omega
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : e₀ ∉ T₁ := fun h => (Finset.notMem_erase e₀ K) (Finset.mem_powerset.mp hT₁ h)
    have h2 : e₀ ∉ T₂ := fun h => (Finset.notMem_erase e₀ K) (Finset.mem_powerset.mp hT₂ h)
    split_ifs at heq with c1 c2
    · exact heq
    · exfalso; exact h1 (heq.symm ▸ Finset.mem_insert_self e₀ T₂)
    · exfalso; exact h2 (heq ▸ Finset.mem_insert_self e₀ T₁)
    · ext x
      by_cases hx : x = e₀
      · subst hx; simp [h1, h2]
      · have := Finset.ext_iff.mp heq x
        simpa [Finset.mem_insert, hx] using this
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hSev⟩
    have hSK : S ⊆ K := Finset.mem_powerset.mp hSpow
    by_cases heS : e₀ ∈ S
    · refine ⟨S.erase e₀, Finset.mem_powerset.mpr (Finset.erase_subset_erase e₀ hSK), ?_⟩
      have hodd : (S.erase e₀).card % 2 ≠ 0 := by
        rw [Finset.card_erase_of_mem heS]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e₀, heS⟩
        omega
      simp [hodd, Finset.insert_erase heS]
    · refine ⟨S, Finset.mem_powerset.mpr (fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => heS (h ▸ hx), hSK hx⟩), ?_⟩
      simp [hSev]

/-- **Theorem 1.2C(1) (`f2_cycle_space_missing_card`):**
Exact `𝔽₂` linear-subspace index identity: for every minimal directed cut `K = δ⁺(U)`,
`2^(|K| - 1) · |{J ∈ Z(D) : J ∩ K = ∅}| = |Z(D)|`. -/
theorem f2_cycle_space_missing_card {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    [DecidableEq A] (D : MultiDigraph V A) {U : Finset V} (hM : IsMinimalDicutShore D U) :
    2 ^ ((dicut D U).card - 1) * ((cycleSpace D).filter fun J => Disjoint J (dicut D U)).card =
      (cycleSpace D).card := by
  classical
  let K := dicut D U
  let Z := cycleSpace D
  let EvenK := K.powerset.filter fun S => S.card % 2 = 0
  have hZ_symm : ∀ {J₁ J₂ : Finset A}, J₁ ∈ Z → J₂ ∈ Z → symmDiff J₁ J₂ ∈ Z := by
    intro J₁ J₂ h1 h2
    have hE1 : IsEulerianSubgraph D J₁ := (Finset.mem_filter.mp h1).2
    have hE2 : IsEulerianSubgraph D J₂ := (Finset.mem_filter.mp h2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩
    rw [incDeg_symmDiff_mod_two, Nat.add_mod, hE1 v, hE2 v]
  -- Step 1: Every even-sized subset `S ⊆ K` is realized as `Z_S ∩ K` for some `Z_S ∈ Z`.
  have hsurj : ∀ S ∈ EvenK, ∃ J ∈ Z, J ∩ K = S := by
    have hpair : ∀ e₁ ∈ K, ∀ e₂ ∈ K, e₁ ≠ e₂ → ∃ J ∈ Z, J ∩ K = {e₁, e₂} := by
      intro e₁ he₁ e₂ he₂ hne
      have ht₁ : D.tail e₁ ∈ U := (mem_dicut.mp he₁).1
      have ht₂ : D.tail e₂ ∈ U := (mem_dicut.mp he₂).1
      have hh₁ : D.head e₁ ∈ Uᶜ := Finset.mem_compl.mpr (mem_dicut.mp he₁).2
      have hh₂ : D.head e₂ ∈ Uᶜ := Finset.mem_compl.mpr (mem_dicut.mp he₂).2
      obtain ⟨F₁, hF₁sub, hF₁deg⟩ :=
        exists_pair_tjoin_of_undirReach D (hM.2.2.1 _ ht₁ _ ht₂)
      obtain ⟨F₂, hF₂sub, hF₂deg⟩ :=
        exists_pair_tjoin_of_undirReach D (hM.2.2.2 _ hh₁ _ hh₂)
      have hdisj1K : Disjoint F₁ K := by
        rw [Finset.disjoint_left]
        intro a ha1 haK
        exact (mem_dicut.mp haK).2 (mem_innerArcs.mp (hF₁sub ha1)).2
      have hdisj2K : Disjoint F₂ K := by
        rw [Finset.disjoint_left]
        intro a ha2 haK
        exact (Finset.mem_compl.mp (mem_innerArcs.mp (hF₂sub ha2)).1) (mem_dicut.mp haK).1
      let J0 : Finset A := symmDiff (symmDiff F₁ F₂) (symmDiff {e₁} {e₂})
      refine ⟨J0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => ?_⟩, ?_⟩
      · have h1 := incDeg_symmDiff_mod_two D (symmDiff F₁ F₂) (symmDiff {e₁} {e₂}) v
        have h2 := incDeg_symmDiff_mod_two D F₁ F₂ v
        have h3 := incDeg_symmDiff_mod_two D {e₁} {e₂} v
        have hd1 := hF₁deg v
        have hd2 := hF₂deg v
        have hs1 := incDeg_singleton_mod_two D e₁ v
        have hs2 := incDeg_singleton_mod_two D e₂ v
        change incDeg D (symmDiff (symmDiff F₁ F₂) (symmDiff {e₁} {e₂})) v % 2 = 0
        split_ifs at hd1 hd2 hs1 hs2 <;> omega
      · ext a
        have h1 : a ∈ F₁ → a ∉ K := fun h => Finset.disjoint_left.mp hdisj1K h
        have h2 : a ∈ F₂ → a ∉ K := fun h => Finset.disjoint_left.mp hdisj2K h
        simp only [J0, Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, haK⟩
          have hn1 : a ∉ F₁ := fun h => h1 h haK
          have hn2 : a ∉ F₂ := fun h => h2 h haK
          tauto
        · rintro (rfl | rfl)
          · have hn1 : a ∉ F₁ := fun h => h1 h he₁
            have hn2 : a ∉ F₂ := fun h => h2 h he₁
            exact ⟨Or.inr ⟨Or.inl ⟨rfl, hne⟩, by tauto⟩, he₁⟩
          · have hn1 : a ∉ F₁ := fun h => h1 h he₂
            have hn2 : a ∉ F₂ := fun h => h2 h he₂
            exact ⟨Or.inr ⟨Or.inr ⟨rfl, Ne.symm hne⟩, by tauto⟩, he₂⟩
    have hind : ∀ (n : ℕ) (S : Finset A), S ⊆ K → S.card = 2 * n → ∃ J ∈ Z, J ∩ K = S := by
      intro n
      induction n with
      | zero =>
        intro S _ hcard
        have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hS
        exact ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [incDeg]⟩, by simp⟩
      | succ m ih =>
        intro S hSK hcard
        obtain ⟨e₁, he₁S⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
        have hcard1 : (S.erase e₁).card = 2 * m + 1 := by
          rw [Finset.card_erase_of_mem he₁S]; omega
        obtain ⟨e₂, he₂er⟩ := Finset.card_pos.mp (show 0 < (S.erase e₁).card by omega)
        have hne : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂er).1
        have he₂S : e₂ ∈ S := (Finset.mem_erase.mp he₂er).2
        let S' := (S.erase e₁).erase e₂
        have hS'K : S' ⊆ K :=
          ((Finset.erase_subset e₂ _).trans (Finset.erase_subset e₁ S)).trans hSK
        have hS'card : S'.card = 2 * m := by rw [Finset.card_erase_of_mem he₂er, hcard1]; omega
        obtain ⟨J₁, hJ₁Z, hJ₁K⟩ := hpair e₁ (hSK he₁S) e₂ (hSK he₂S) (Ne.symm hne)
        obtain ⟨J₂, hJ₂Z, hJ₂K⟩ := ih S' hS'K hS'card
        refine ⟨symmDiff J₁ J₂, hZ_symm hJ₁Z hJ₂Z, ?_⟩
        ext a
        have hmem1 : a ∈ J₁ ∩ K ↔ a = e₁ ∨ a = e₂ := by rw [hJ₁K]; simp
        have hmem2 : a ∈ J₂ ∩ K ↔ a ∈ S' := by rw [hJ₂K]
        simp only [Finset.mem_inter, Finset.mem_symmDiff] at hmem1 hmem2 ⊢
        by_cases haK : a ∈ K
        · have h1 : a ∈ J₁ ↔ a = e₁ ∨ a = e₂ := by simpa [haK] using hmem1
          have h2 : a ∈ J₂ ↔ a ∈ S' := by simpa [haK] using hmem2
          simp only [haK, and_true, h1, h2, S', Finset.mem_erase]
          by_cases h1a : a = e₁
          · subst h1a; simp [he₁S, Ne.symm hne]
          · by_cases h2a : a = e₂
            · subst h2a; simp [he₂S, hne]
            · simp [h1a, h2a]
        · simp only [haK, and_false, false_iff]
          exact fun haS => haK (hSK haS)
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hSev⟩
    exact hind (S.card / 2) S (Finset.mem_powerset.mp hSpow) (by omega)
  -- Step 2: Every fiber `{J ∈ Z | J ∩ K = S}` has the same size as `{J ∈ Z | Disjoint J K}`.
  have hfiber_card : ∀ S ∈ EvenK,
      (Z.filter fun J => J ∩ K = S).card = (Z.filter fun J => Disjoint J K).card := by
    intro S hS
    obtain ⟨J₀, hJ₀Z, hJ₀K⟩ := hsurj S hS
    symm
    refine Finset.card_bij (fun J _ => symmDiff J J₀) ?_ ?_ ?_
    · intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨hJZ, hJdisj⟩
      refine Finset.mem_filter.mpr ⟨hZ_symm hJZ hJ₀Z, ?_⟩
      ext a
      have ha_not : a ∈ K → a ∉ J := fun haK haJ => Finset.disjoint_left.mp hJdisj haJ haK
      have h0 : a ∈ J₀ ∩ K ↔ a ∈ S := by rw [hJ₀K]
      simp only [Finset.mem_inter, Finset.mem_symmDiff] at h0 ⊢
      constructor
      · rintro ⟨hmem, haK⟩
        have hnJ := ha_not haK
        exact h0.mp ⟨by tauto, haK⟩
      · intro haS
        obtain ⟨haJ₀, haK⟩ := h0.mpr haS
        exact ⟨Or.inr ⟨haJ₀, ha_not haK⟩, haK⟩
    · intro J₁ _ J₂ _ heq
      have := congrArg (fun X => symmDiff X J₀) heq
      simpa [symmDiff_symmDiff_cancel_right] using this
    · intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨hJZ, hJK⟩
      refine ⟨symmDiff J J₀, Finset.mem_filter.mpr ⟨hZ_symm hJZ hJ₀Z, ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]
        intro a ha haK
        have h1 : a ∈ J ↔ a ∈ S := by
          have := Finset.ext_iff.mp hJK a
          simpa [Finset.mem_inter, haK] using this
        have h2 : a ∈ J₀ ↔ a ∈ S := by
          have := Finset.ext_iff.mp hJ₀K a
          simpa [Finset.mem_inter, haK] using this
        rw [Finset.mem_symmDiff, h1, h2] at ha
        tauto
      · exact symmDiff_symmDiff_cancel_right J₀ J
  -- Step 3: Partition `Z` by `J ↦ J ∩ K` into `EvenK` fibers.
  have hmaps : ∀ J ∈ Z, J ∩ K ∈ EvenK := by
    intro J hJ
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    exact (eulerian_dicut_even_parity D (Finset.mem_filter.mp hJ).2 hM.1).1
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart]
  have hsum_const : ∑ S ∈ EvenK, (Z.filter fun J => J ∩ K = S).card =
      EvenK.card * (Z.filter fun J => Disjoint J K).card := by
    calc ∑ S ∈ EvenK, (Z.filter fun J => J ∩ K = S).card
        = ∑ _S ∈ EvenK, (Z.filter fun J => Disjoint J K).card :=
          Finset.sum_congr rfl hfiber_card
      _ = EvenK.card * (Z.filter fun J => Disjoint J K).card := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [hsum_const, card_evenSubsets hM.2.1]

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.f2_cycle_space_missing_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms f2_cycle_space_missing_card

/-- **Theorem 1.2C(2) (`f2_cycle_space_kraft_eulerian_dijoin`):**
If a dominating family `𝒟` of minimal directed cut shores satisfies the Kraft inequality
`∑_{U ∈ 𝒟} 2^(1 - |δ⁺(U)|) < 1`, then `D` unconditionally admits an Eulerian dijoin (and in fact
at least `(1 - ∑_{U ∈ 𝒟} 2^(1 - |δ⁺(U)|)) · |Z(D)|` of them). -/
theorem f2_cycle_space_kraft_eulerian_dijoin {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    [DecidableEq A] (D : MultiDigraph V A) (𝒟 : Finset (Finset V))
    (h𝒟_min : ∀ U ∈ 𝒟, IsMinimalDicutShore D U)
    (h𝒟_dom : ∀ U : Finset V, IsDicutShore D U → ∃ M ∈ 𝒟, dicut D M ⊆ dicut D U)
    (hkraft : ∑ M ∈ 𝒟, ((1 : ℚ) / (2 : ℚ) ^ ((dicut D M).card - 1)) < 1) :
    open scoped Classical in
    (∃ J : Finset A, IsEulerianSubgraph D J ∧ IsDijoin D J) ∧
    (1 - ∑ M ∈ 𝒟, ((1 : ℚ) / (2 : ℚ) ^ ((dicut D M).card - 1))) * ((cycleSpace D).card : ℚ) ≤
      (((cycleSpace D).filter (IsDijoin D)).card : ℚ) := by
  classical
  let Z := cycleSpace D
  let Bad := Z.filter fun J => ¬ IsDijoin D J
  let Good := Z.filter fun J => IsDijoin D J
  have hZ_pos : 0 < Z.card := Finset.card_pos.mpr
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [incDeg]⟩⟩
  have hBad_sub : Bad ⊆ 𝒟.biUnion fun M => Z.filter fun J => Disjoint J (dicut D M) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJZ, hnot_dj⟩
    unfold IsDijoin at hnot_dj
    push Not at hnot_dj
    obtain ⟨U, hU, hemp⟩ := hnot_dj
    obtain ⟨M, hM𝒟, hMsub⟩ := h𝒟_dom U hU
    refine Finset.mem_biUnion.mpr ⟨M, hM𝒟, Finset.mem_filter.mpr ⟨hJZ, ?_⟩⟩
    rw [Finset.disjoint_left]
    intro a haJ haM
    have hmem : a ∈ J ∩ dicut D U := Finset.mem_inter.mpr ⟨haJ, hMsub haM⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty a hmem
  have hBad_le : (Bad.card : ℚ) ≤
      (∑ M ∈ 𝒟, ((1 : ℚ) / (2 : ℚ) ^ ((dicut D M).card - 1))) * (Z.card : ℚ) := by
    have h1 : Bad.card ≤ ∑ M ∈ 𝒟, (Z.filter fun J => Disjoint J (dicut D M)).card :=
      (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    have h1Q : (Bad.card : ℚ) ≤
        ∑ M ∈ 𝒟, ((Z.filter fun J => Disjoint J (dicut D M)).card : ℚ) := by
      exact_mod_cast h1
    have hterm : ∀ M ∈ 𝒟, ((Z.filter fun J => Disjoint J (dicut D M)).card : ℚ) =
        ((1 : ℚ) / (2 : ℚ) ^ ((dicut D M).card - 1)) * (Z.card : ℚ) := by
      intro M hM
      have hidx := f2_cycle_space_missing_card D (h𝒟_min M hM)
      have hidxQ : (2 : ℚ) ^ ((dicut D M).card - 1) *
          ((Z.filter fun J => Disjoint J (dicut D M)).card : ℚ) = (Z.card : ℚ) := by
        exact_mod_cast hidx
      have hpow_ne : ((2 : ℚ) ^ ((dicut D M).card - 1)) ≠ 0 := by positivity
      field_simp [hpow_ne]
      linarith
    calc (Bad.card : ℚ)
        ≤ ∑ M ∈ 𝒟, ((Z.filter fun J => Disjoint J (dicut D M)).card : ℚ) := h1Q
      _ = ∑ M ∈ 𝒟, ((1 : ℚ) / (2 : ℚ) ^ ((dicut D M).card - 1)) * (Z.card : ℚ) :=
          Finset.sum_congr rfl hterm
      _ = (∑ M ∈ 𝒟, ((1 : ℚ) / (2 : ℚ) ^ ((dicut D M).card - 1))) * (Z.card : ℚ) :=
          (Finset.sum_mul _ _ _).symm
  have hsplit : Good.card + Bad.card = Z.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not Z Z (IsDijoin D)),
      Finset.filter_union_filter_not_eq]
  have hsplitQ : (Good.card : ℚ) + (Bad.card : ℚ) = (Z.card : ℚ) := by exact_mod_cast hsplit
  have hGood_lb : (1 - ∑ M ∈ 𝒟, ((1 : ℚ) / (2 : ℚ) ^ ((dicut D M).card - 1))) * (Z.card : ℚ) ≤
      (Good.card : ℚ) := by linarith
  have hGood_pos : 0 < Good.card := by
    have hZ_posQ : (0 : ℚ) < (Z.card : ℚ) := by exact_mod_cast hZ_pos
    have hposQ : (0 : ℚ) < (Good.card : ℚ) := by nlinarith
    exact_mod_cast hposQ
  obtain ⟨J, hJ⟩ := Finset.card_pos.mp hGood_pos
  rcases Finset.mem_filter.mp hJ with ⟨hJZ, hJdj⟩
  exact ⟨⟨J, (Finset.mem_filter.mp hJZ).2, hJdj⟩, hGood_lb⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.f2_cycle_space_kraft_eulerian_dijoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms f2_cycle_space_kraft_eulerian_dijoin

end Section2FractionalDualityAndKraft

/-! ## Section 3: Five Zero-4CT Planar `NL` Theorems & Exact 46-Vertex Tutte Graph Theorem -/

section Section3Zero4CTPlanarNLAndTutte46

/-- An arc subset `H` is a matching if every vertex has incidence degree at most `1` in `H`. -/
def IsMatching {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (H : Finset A) : Prop :=
  ∀ v : V, incDeg D H v ≤ 1

/-- An arc subset `H` is a perfect matching if every vertex has incidence degree `1` in `H`. -/
def IsPerfectMatching {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (H : Finset A) : Prop :=
  ∀ v : V, incDeg D H v = 1

/-- Membership of a fractional vector `y : A → ℝ` in the convex hull of perfect matchings. -/
def InConvHullPM {V A : Type*} [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (y : A → ℝ) : Prop :=
  ∃ (ι : Finset (Finset A)) (lam : Finset A → ℝ),
    (∀ H ∈ ι, IsPerfectMatching D H) ∧
    (∀ H ∈ ι, 0 ≤ lam H) ∧
    (∑ H ∈ ι, lam H = 1) ∧
    (∀ a : A, ∑ H ∈ ι, (if a ∈ H then lam H else 0) = y a)

/-- Membership of a fractional vector `y : A → ℝ` in the convex hull of `T`-joins. -/
def InConvHullTJoin {V A : Type*} [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (T : Finset V) (y : A → ℝ) : Prop :=
  ∃ (ι : Finset (Finset A)) (lam : Finset A → ℝ),
    (∀ H ∈ ι, IsTJoin D T H) ∧
    (∀ H ∈ ι, 0 ≤ lam H) ∧
    (∑ H ∈ ι, lam H = 1) ∧
    (∀ a : A, ∑ H ∈ ι, (if a ∈ H then lam H else 0) = y a)

private lemma exists_mem_weight_lt_of_convHull {A : Type*} [Fintype A] [DecidableEq A]
    {ι : Finset (Finset A)} {lam : Finset A → ℝ} {y w : A → ℝ} {B : ℝ}
    (hnn : ∀ H ∈ ι, 0 ≤ lam H) (hsum1 : ∑ H ∈ ι, lam H = 1)
    (hy : ∀ a : A, ∑ H ∈ ι, (if a ∈ H then lam H else 0) = y a)
    (hlt : ∑ a : A, w a * y a < B) :
    ∃ H ∈ ι, ∑ a ∈ H, w a < B := by
  have havg : ∑ H ∈ ι, lam H * (∑ a ∈ H, w a) = ∑ a : A, w a * y a := by
    calc ∑ H ∈ ι, lam H * (∑ a ∈ H, w a)
        = ∑ H ∈ ι, ∑ a : A, if a ∈ H then lam H * w a else 0 := by
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            congr 1; ext a; simp
      _ = ∑ a : A, ∑ H ∈ ι, if a ∈ H then lam H * w a else 0 := Finset.sum_comm
      _ = ∑ a : A, w a * ∑ H ∈ ι, (if a ∈ H then lam H else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun H _ => by split_ifs <;> ring
      _ = ∑ a : A, w a * y a := Finset.sum_congr rfl fun a _ => by rw [hy a]
  by_contra hall
  push Not at hall
  have hge : B ≤ ∑ H ∈ ι, lam H * (∑ a ∈ H, w a) := by
    calc B = (∑ H ∈ ι, lam H) * B := by rw [hsum1, one_mul]
      _ = ∑ H ∈ ι, lam H * B := Finset.sum_mul _ _ _
      _ ≤ ∑ H ∈ ι, lam H * (∑ a ∈ H, w a) :=
          Finset.sum_le_sum fun H hH => mul_le_mul_of_nonneg_left (hall H hH) (hnn H hH)
  linarith

private lemma incDeg_mono {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) {S T : Finset A} (hsub : S ⊆ T) (v : V) :
    incDeg D S v ≤ incDeg D T v := by
  unfold incDeg
  exact Nat.add_le_add
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
    (Finset.card_le_card (Finset.filter_subset_filter _ hsub))

/-- **Theorem 1.4A (`odd_regular_dual_tauMC_lt_d_nl`):**
All-odd-`d` matching-dicut transversal theorem (zero 4CT): if `D` is odd-`d`-regular,
`(1 / d) · 1_A` lies in the convex hull of perfect matchings of `D`, and a nonnegative weight
`w : A → ℝ` hits every matching directed cut (`w(K) ≥ 1`) with total weight `∑ w < d`, then `D`
admits a dicut-free perfect matching `H` (and Eulerian dijoin `Hᶜ`). -/
theorem odd_regular_dual_tauMC_lt_d_nl {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) {d : ℕ} (hd : 1 ≤ d) (hd_odd : d % 2 = 1)
    (hreg : ∀ v : V, incDeg D Finset.univ v = d)
    (hconv : InConvHullPM D (fun _ => (1 : ℝ) / d))
    (w : A → ℝ) (hw_nn : ∀ a : A, 0 ≤ w a)
    (hw_hit : ∀ U : Finset V, IsDicutShore D U → IsMatching D (dicut D U) →
      1 ≤ ∑ a ∈ dicut D U, w a)
    (hw_tot : ∑ a : A, w a < (d : ℝ)) :
    ∃ H : Finset A, IsPerfectMatching D H ∧ IsDicutFree D H ∧
      IsEulerianSubgraph D Hᶜ ∧ IsDijoin D Hᶜ := by
  rcases hconv with ⟨ι, lam, hpm, hnn, hsum1, hy⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlt : ∑ a : A, w a * ((1 : ℝ) / d) < 1 := by
    rw [← Finset.sum_mul]
    have h1 : (∑ a : A, w a) * ((1 : ℝ) / d) = (∑ a : A, w a) / d := by ring
    rw [h1, div_lt_one hd_pos]
    exact hw_tot
  obtain ⟨H, hHι, hHw⟩ := exists_mem_weight_lt_of_convHull hnn hsum1 hy hlt
  have hHpm : IsPerfectMatching D H := hpm H hHι
  have hHdf : IsDicutFree D H := by
    intro U hU hsub
    have hmatch : IsMatching D (dicut D U) := fun v =>
      (incDeg_mono D hsub v).trans (le_of_eq (hHpm v))
    have hge1 : 1 ≤ ∑ a ∈ dicut D U, w a := hw_hit U hU hmatch
    have hleH : ∑ a ∈ dicut D U, w a ≤ ∑ a ∈ H, w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hw_nn a
    linarith
  have hHtj : IsTJoin D (oddVerts D) H := by
    intro v
    have hv_odd : v ∈ oddVerts D := by
      simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and, hreg v, hd_odd]
    simp only [hv_odd, ↓reduceIte, hHpm v]
  have hcomp : IsEulerianSubgraph D Hᶜ ∧ IsDijoin D Hᶜ := by
    have hiff := eulerian_dijoin_iff_dicutFree_TJoin D Hᶜ
    rw [compl_compl] at hiff
    exact hiff.mpr ⟨hHtj, hHdf⟩
  exact ⟨H, hHpm, hHdf, hcomp.1, hcomp.2⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.odd_regular_dual_tauMC_lt_d_nl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms odd_regular_dual_tauMC_lt_d_nl

/-- **Theorem 1.4B (`bridgeless_tauDJ_lt_oddGirth_nl`):**
If `(1 / g0) · 1_A` lies in the convex hull of `Odd(D)`-joins and `D` admits a dijoin `J0` of
size `< g0`, then `D` admits an Eulerian dijoin `J ⊇ J0`. -/
theorem bridgeless_tauDJ_lt_oddGirth_nl {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) {g0 : ℕ} (hg0 : 0 < g0)
    (hconv : InConvHullTJoin D (oddVerts D) (fun _ => (1 : ℝ) / g0))
    (J0 : Finset A) (hJ0_dj : IsDijoin D J0) (hJ0_lt : J0.card < g0) :
    ∃ J : Finset A, J0 ⊆ J ∧ IsEulerianSubgraph D J ∧ IsDijoin D J := by
  rcases hconv with ⟨ι, lam, htj, hnn, hsum1, hy⟩
  let w : A → ℝ := fun a => if a ∈ J0 then 1 else 0
  have hg0_pos : (0 : ℝ) < (g0 : ℝ) := by positivity
  have hlt : ∑ a : A, w a * ((1 : ℝ) / g0) < 1 := by
    rw [← Finset.sum_mul]
    have hsumw : ∑ a : A, w a = (J0.card : ℝ) := by
      simp [w]
    rw [hsumw]
    have hcard_lt : (J0.card : ℝ) < (g0 : ℝ) := by exact_mod_cast hJ0_lt
    have hrew : (J0.card : ℝ) * ((1 : ℝ) / g0) = (J0.card : ℝ) / g0 := by ring
    rw [hrew, div_lt_one hg0_pos]
    exact hcard_lt
  obtain ⟨H, hHι, hHw⟩ := exists_mem_weight_lt_of_convHull hnn hsum1 hy hlt
  have hinter_eq : ∑ a ∈ H, w a = ((H ∩ J0).card : ℝ) := by
    dsimp only [w]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter]
  rw [hinter_eq] at hHw
  have hcard0 : (H ∩ J0).card = 0 := by
    have : (H ∩ J0).card < 1 := by exact_mod_cast hHw
    omega
  have hsub : J0 ⊆ Hᶜ := by
    intro a haJ0
    rw [Finset.mem_compl]
    intro haH
    have hpos : 0 < (H ∩ J0).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haH, haJ0⟩⟩
    omega
  have hdj : IsDijoin D Hᶜ := fun U hU => by
    obtain ⟨a, ha⟩ := hJ0_dj U hU
    rcases Finset.mem_inter.mp ha with ⟨haJ0, haU⟩
    exact ⟨a, Finset.mem_inter.mpr ⟨hsub haJ0, haU⟩⟩
  have hE : IsEulerianSubgraph D Hᶜ := by
    intro v
    have hadd := incDeg_add_compl D H v
    have hv := htj H hHι v
    simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    split_ifs at hv <;> omega
  exact ⟨Hᶜ, hsub, hE, hdj⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.bridgeless_tauDJ_lt_oddGirth_nl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bridgeless_tauDJ_lt_oddGirth_nl

/-- An arc subset `T` spans `V` undirectedly if every pair of vertices is connected in `(V, T)`. -/
def IsSpanningConnected {V A : Type*} (D : MultiDigraph V A) (T : Finset A) : Prop :=
  ∀ u v : V, UndirReach D T u v

private lemma undirReach_crosses_cut {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) {T : Finset A} {U : Finset V} {u v : V}
    (hreach : UndirReach D T u v) (hu : u ∈ U) (hv : v ∉ U) :
    (T ∩ undirCut D U).Nonempty := by
  induction hreach with
  | refl => exact (hv hu).elim
  | @tail x y _ hstep ih =>
    by_cases hx : x ∈ U
    · rcases hstep with ⟨a, haT, ⟨hax, hay⟩ | ⟨hay, hax⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨haT, mem_undirCut.mpr (Or.inl ⟨hax.symm ▸ hx, hay.symm ▸ hv⟩)⟩⟩
      · exact ⟨a, Finset.mem_inter.mpr
          ⟨haT, mem_undirCut.mpr (Or.inr ⟨hay.symm ▸ hv, hax.symm ▸ hx⟩)⟩⟩
    · exact ih hx

/-- **Theorem 1.4C (`two_spanning_trees_dual_eulerian_dijoin_nl`):**
Jaeger 2-Spanning-Tree Supereulerian Planar `NL` (zero 4CT, zero Grötzsch): any multidigraph
with two edge-disjoint spanning connected subgraphs (in particular two disjoint spanning trees)
`T1, T2` admits a connected spanning Eulerian subgraph `J = T1 ∪ F` (`F ⊆ T2`) intersecting EVERY
nonempty proper cut — hence an Eulerian dijoin for EVERY orientation. -/
theorem two_spanning_trees_dual_eulerian_dijoin_nl {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (T1 T2 : Finset A)
    (hdisj : Disjoint T1 T2) (hT1 : IsSpanningConnected D T1) (hT2 : IsSpanningConnected D T2) :
    ∃ F : Finset A, F ⊆ T2 ∧
      IsEulerianSubgraph D (T1 ∪ F) ∧
      IsSpanningConnected D (T1 ∪ F) ∧
      (∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ((T1 ∪ F) ∩ undirCut D U).Nonempty) ∧
      IsDijoin D (T1 ∪ F) := by
  let S : Finset V := Finset.univ.filter fun v => incDeg D T1 v % 2 = 1
  have hS_even : S.card % 2 = 0 := by
    have hmod : ∀ s : Finset V,
        (s.filter fun v => incDeg D T1 v % 2 = 1).card % 2 = (∑ v ∈ s, incDeg D T1 v) % 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.filter_insert, Finset.sum_insert hx]
        split_ifs with hodd
        · rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1)]
          omega
        · omega
    rw [hmod Finset.univ, sum_incDeg_univ D T1]
    omega
  obtain ⟨F, hFT2, hFtj⟩ := exists_tjoin_of_connected_even D T2 (S.card / 2) S (by omega)
    (fun u _ v _ => hT2 u v)
  have hdisjF : Disjoint T1 F := hdisj.mono_right hFT2
  have hE : IsEulerianSubgraph D (T1 ∪ F) := by
    intro v
    rw [incDeg_union_of_disjoint D hdisjF v]
    have hv := hFtj v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    split_ifs at hv <;> omega
  have hconn : IsSpanningConnected D (T1 ∪ F) := fun u v =>
    undirReach_mono Finset.subset_union_left (hT1 u v)
  have hcut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
      ((T1 ∪ F) ∩ undirCut D U).Nonempty := by
    intro U hne hnu
    obtain ⟨u, hu⟩ := hne
    have hex : ∃ v : V, v ∉ U := by
      by_contra hall
      push Not at hall
      apply hnu
      ext v
      simp [hall v]
    obtain ⟨v, hv⟩ := hex
    exact undirReach_crosses_cut D (hconn u v) hu hv
  have hdj : IsDijoin D (T1 ∪ F) := by
    intro U hU
    rw [← undirCut_eq_dicut_of_inArcs_empty hU.2.2]
    exact hcut U hU.1 hU.2.1
  exact ⟨F, hFT2, hE, hconn, hcut, hdj⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.two_spanning_trees_dual_eulerian_dijoin_nl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_spanning_trees_dual_eulerian_dijoin_nl

/-- Undirected connected component of `x` in `(V, J)`. -/
noncomputable def undirComp {V A : Type*} [Fintype V]
    (D : MultiDigraph V A) (J : Finset A) (x : V) : Finset V :=
  open scoped Classical in
  Finset.univ.filter (UndirReach D J x)

private lemma sum_outArcs_sub_inArcs {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (w : A → ℝ) (U : Finset V) :
    ∑ v ∈ U, (∑ a ∈ outArcs D {v}, w a - ∑ a ∈ inArcs D {v}, w a) =
      ∑ a ∈ outArcs D U, w a - ∑ a ∈ inArcs D U, w a := by
  classical
  have hout_v : ∀ v : V, outArcs D {v} = Finset.univ.filter fun a => D.tail a = v := by
    intro v; ext a
    simp only [mem_outArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h2 => D.loopless a (h.trans h2.symm)⟩⟩
  have hin_v : ∀ v : V, inArcs D {v} = Finset.univ.filter fun a => D.head a = v := by
    intro v; ext a
    simp only [mem_inArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun h1 => D.loopless a (h1.trans h.symm), h⟩⟩
  have hsum_f : ∀ f : A → V,
      ∑ v ∈ U, ∑ a ∈ Finset.univ.filter (fun a => f a = v), w a =
        ∑ a ∈ Finset.univ.filter (fun a => f a ∈ U), w a := by
    intro f
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun a => f a ∈ U) (t := U) (g := f) (f := w)
      (fun a ha => (Finset.mem_filter.mp ha).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun v hv => ?_
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.symm ▸ hv, h⟩, fun h => h.2⟩
  rw [Finset.sum_sub_distrib]
  simp_rw [hout_v, hin_v]
  rw [hsum_f D.tail, hsum_f D.head]
  have ht_eq : (Finset.univ.filter fun a => D.tail a ∈ U) = innerArcs D U ∪ outArcs D U := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_innerArcs, mem_outArcs]
    by_cases h : D.head a ∈ U <;> tauto
  have hh_eq : (Finset.univ.filter fun a => D.head a ∈ U) = innerArcs D U ∪ inArcs D U := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_innerArcs, mem_inArcs]
    by_cases h : D.tail a ∈ U <;> tauto
  have hdt : Disjoint (innerArcs D U) (outArcs D U) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    exact (mem_outArcs.mp h2).2 (mem_innerArcs.mp h1).2
  have hdh : Disjoint (innerArcs D U) (inArcs D U) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    exact (mem_inArcs.mp h2).1 (mem_innerArcs.mp h1).1
  rw [ht_eq, hh_eq, Finset.sum_union hdt, Finset.sum_union hdh]
  ring

/-- **Theorem 1.4D(1) (`netBalanced_eulerian_component_dijoin`):**
General Net-Balanced Component Criterion (all weakly connected digraphs): if `w : A → ℝ` is
strictly positive and every connected component of `(V, J)` has zero net `w`-divergence, then
every Eulerian subgraph `J` is an Eulerian dijoin. -/
theorem netBalanced_eulerian_component_dijoin {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hconn : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty)
    (w : A → ℝ) (hw : ∀ a : A, 0 < w a)
    (J : Finset A) (hE : IsEulerianSubgraph D J)
    (hbal : ∀ x : V,
      ∑ v ∈ undirComp D J x, (∑ a ∈ outArcs D {v}, w a - ∑ a ∈ inArcs D {v}, w a) = 0) :
    IsEulerianSubgraph D J ∧ IsDijoin D J := by
  classical
  refine ⟨hE, fun U hU => ?_⟩
  by_contra hemp
  have hno_cross : ∀ a ∈ J, D.tail a ∈ U ↔ D.head a ∈ U := by
    intro a haJ
    constructor
    · intro ht
      by_contra hh
      exact hemp ⟨a, Finset.mem_inter.mpr ⟨haJ, mem_dicut.mpr ⟨ht, hh⟩⟩⟩
    · intro hh
      by_contra ht
      have hain : a ∈ inArcs D U := mem_inArcs.mpr ⟨ht, hh⟩
      rw [hU.2.2] at hain
      exact Finset.notMem_empty a hain
  have hcomp_sub : ∀ x ∈ U, undirComp D J x ⊆ U := by
    intro x hx y hy
    have hreach : UndirReach D J x y := (Finset.mem_filter.mp hy).2
    clear hy
    induction hreach with
    | refl => exact hx
    | @tail p q _ hstep ih =>
      rcases hstep with ⟨a, haJ, ⟨hap, haq⟩ | ⟨haq, hap⟩⟩
      · exact haq ▸ (hno_cross a haJ).mp (hap.symm ▸ ih)
      · exact haq ▸ (hno_cross a haJ).mpr (hap.symm ▸ ih)
  let compsU : Finset (Finset V) := U.image (undirComp D J)
  have hcomps_disj : (compsU : Set (Finset V)).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
    change Disjoint (undirComp D J x₁) (undirComp D J x₂)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 : UndirReach D J x₁ z := (Finset.mem_filter.mp hz1).2
    have h2 : UndirReach D J x₂ z := (Finset.mem_filter.mp hz2).2
    have h12 : UndirReach D J x₁ x₂ := h1.trans (undirReach_symm h2)
    apply hne
    ext y
    simp only [undirComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hy => (undirReach_symm h12).trans hy, fun hy => h12.trans hy⟩
  have hU_eq : U = compsU.biUnion id := by
    ext v
    simp only [compsU, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hv
      exact ⟨undirComp D J v, ⟨v, hv, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩⟩
    · rintro ⟨_, ⟨x, hxU, rfl⟩, hv⟩
      exact hcomp_sub x hxU hv
  let β : V → ℝ := fun v => ∑ a ∈ outArcs D {v}, w a - ∑ a ∈ inArcs D {v}, w a
  have hsum_zero : ∑ v ∈ U, β v = 0 := by
    conv_lhs => rw [hU_eq]
    rw [Finset.sum_biUnion hcomps_disj]
    refine Finset.sum_eq_zero fun C hC => ?_
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    exact hbal x
  have hsum_pos : 0 < ∑ v ∈ U, β v := by
    dsimp only [β]
    rw [sum_outArcs_sub_inArcs, hU.2.2, Finset.sum_empty, sub_zero]
    exact Finset.sum_pos (fun a _ => hw a) (hconn U hU)
  linarith

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.netBalanced_eulerian_component_dijoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms netBalanced_eulerian_component_dijoin

/-- **Theorem 1.4D(2) (`eulerian_bipartite_twoFactor_balanced_dijoin`):**
Every 2-factor `J` (even disconnected!) of a weakly connected bipartite multidigraph whose two
color classes carry constant opposite net balances `+c` and `-c` is an Eulerian dijoin. -/
theorem eulerian_bipartite_twoFactor_balanced_dijoin {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hconn : ∀ U : Finset V, IsDicutShore D U → (dicut D U).Nonempty)
    (color : V → Bool) (hbip : ∀ a : A, color (D.tail a) ≠ color (D.head a))
    (c : ℤ)
    (hbal_c : ∀ v : V,
      ((outArcs D {v}).card : ℤ) - ((inArcs D {v}).card : ℤ) = if color v then c else -c)
    (J : Finset A) (h2f : ∀ v : V, incDeg D J v = 2) :
    IsEulerianSubgraph D J ∧ IsDijoin D J := by
  classical
  have hE : IsEulerianSubgraph D J := fun v => by rw [h2f v]
  refine netBalanced_eulerian_component_dijoin D hconn (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
    J hE fun x => ?_
  let C := undirComp D J x
  let Ctrue := C.filter fun v => color v = true
  let Cfalse := C.filter fun v => color v = false
  -- Every `J`-arc touching `C` has both endpoints in `C` and opposite colors.
  have hJ_closed : ∀ a ∈ J, (D.tail a ∈ C ↔ D.head a ∈ C) := by
    intro a haJ
    simp only [C, undirComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ht => ht.tail ⟨a, haJ, Or.inl ⟨rfl, rfl⟩⟩,
           fun hh => hh.tail ⟨a, haJ, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hcount : ∀ b : Bool,
      2 * (C.filter fun v => color v = b).card = (J ∩ innerArcs D C).card := by
    intro b
    have hsum_deg : ∑ v ∈ C.filter (fun v => color v = b), incDeg D J v =
        2 * (C.filter fun v => color v = b).card := by
      simp [h2f, mul_comm]
    rw [← hsum_deg]
    -- Each arc `a ∈ J ∩ innerArcs D C` has exactly one endpoint with `color = b`.
    have h1 : ∀ f : A → V,
        ∑ v ∈ C.filter (fun v => color v = b), (J.filter fun a => f a = v).card =
          (J.filter fun a => f a ∈ C ∧ color (f a) = b).card := by
      intro f
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := J.filter fun a => f a ∈ C ∧ color (f a) = b)
        (t := C.filter fun v => color v = b) (g := f) (f := fun _ => (1 : ℕ))
        (fun a ha => Finset.mem_filter.mpr (Finset.mem_filter.mp ha).2)
      rw [Finset.card_eq_sum_ones, ← hfib]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.card_eq_sum_ones]
      congr 1; ext a
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨haJ, hfv⟩ => ⟨⟨haJ, hfv.symm ▸ (Finset.mem_filter.mp hv).1,
        hfv.symm ▸ (Finset.mem_filter.mp hv).2⟩, hfv⟩, fun ⟨⟨haJ, _⟩, hfv⟩ => ⟨haJ, hfv⟩⟩
    unfold incDeg
    rw [Finset.sum_add_distrib, h1 D.tail, h1 D.head]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, mem_innerArcs]
      constructor
      · rintro (⟨haJ, htC, _⟩ | ⟨haJ, hhC, _⟩)
        · exact ⟨haJ, htC, (hJ_closed a haJ).mp htC⟩
        · exact ⟨haJ, (hJ_closed a haJ).mpr hhC, hhC⟩
      · rintro ⟨haJ, htC, hhC⟩
        have hne := hbip a
        cases ht : color (D.tail a) <;> cases hh : color (D.head a) <;> cases b <;>
          simp_all
    · refine Finset.disjoint_filter.mpr fun a _ h1 h2 => hbip a (h1.2.trans h2.2.symm)
  have hcard_eq : Ctrue.card = Cfalse.card := by
    have ht := hcount true
    have hf := hcount false
    change (C.filter fun v => color v = true).card = (C.filter fun v => color v = false).card
    omega
  have hpart : C = Ctrue ∪ Cfalse := by
    ext v; simp only [Ctrue, Cfalse, Finset.mem_union, Finset.mem_filter]
    cases color v <;> simp
  have hdisj : Disjoint Ctrue Cfalse :=
    Finset.disjoint_filter.mpr fun v _ ht hf => by rw [ht] at hf; exact Bool.noConfusion hf
  have hrew : ∀ v : V, (∑ _a ∈ outArcs D {v}, (1 : ℝ)) - (∑ _a ∈ inArcs D {v}, (1 : ℝ)) =
      if color v then (c : ℝ) else -(c : ℝ) := by
    intro v
    have hZ := hbal_c v
    have hR : ((outArcs D {v}).card : ℝ) - ((inArcs D {v}).card : ℝ) =
        ((if color v then c else -c : ℤ) : ℝ) := by exact_mod_cast hZ
    simpa [Finset.sum_const, nsmul_eq_mul] using hR
  simp_rw [hrew]
  change ∑ v ∈ C, (if color v then (c : ℝ) else -(c : ℝ)) = 0
  rw [hpart, Finset.sum_union hdisj]
  have hst : ∑ v ∈ Ctrue, (if color v then (c : ℝ) else -(c : ℝ)) =
      (Ctrue.card : ℝ) * (c : ℝ) := by
    calc ∑ v ∈ Ctrue, (if color v then (c : ℝ) else -(c : ℝ))
        = ∑ _v ∈ Ctrue, (c : ℝ) := Finset.sum_congr rfl fun v hv => by
            simp [(Finset.mem_filter.mp hv).2]
      _ = (Ctrue.card : ℝ) * (c : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsf : ∑ v ∈ Cfalse, (if color v then (c : ℝ) else -(c : ℝ)) =
      -(Cfalse.card : ℝ) * (c : ℝ) := by
    calc ∑ v ∈ Cfalse, (if color v then (c : ℝ) else -(c : ℝ))
        = ∑ _v ∈ Cfalse, -(c : ℝ) := Finset.sum_congr rfl fun v hv => by
            simp [(Finset.mem_filter.mp hv).2]
      _ = -(Cfalse.card : ℝ) * (c : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hst, hsf, hcard_eq]
  ring

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.eulerian_bipartite_twoFactor_balanced_dijoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerian_bipartite_twoFactor_balanced_dijoin

/-- Predicate asserting that a list of arcs forms a head-to-tail directed walk in `D`. -/
def IsDirWalk {V A : Type*} (D : MultiDigraph V A) : List A → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => D.head a = D.tail b ∧ IsDirWalk D (b :: rest)

/-- An arc set `P` is a directed path (walk) in `D` if it is the arc set of a directed walk. -/
def IsDirectedPath {V A : Type*} (D : MultiDigraph V A) (P : Finset A) : Prop :=
  ∃ L : List A, (∀ a : A, a ∈ P ↔ a ∈ L) ∧ IsDirWalk D L

private lemma directedPath_inter_dicut_card_le_one {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A) {P : Finset A}
    (hP : IsDirectedPath D P) {U : Finset V} (hU : IsDicutShore D U) :
    (P ∩ dicut D U).card ≤ 1 := by
  rcases hP with ⟨L, hPL, hchain⟩
  have hPeq : P = L.toFinset := by ext a; simp [hPL]
  rw [hPeq]
  clear hPL hPeq
  -- Once a directed walk enters `Uᶜ`, it can never re-enter `U`.
  have hstay_out : ∀ (x : A) (rest : List A), IsDirWalk D (x :: rest) →
      D.tail x ∉ U → ∀ b ∈ x :: rest, b ∉ dicut D U := by
    intro x rest
    induction rest generalizing x with
    | nil =>
      intro _ htx b hb hdc
      have hbx : b = x := List.mem_singleton.mp hb
      exact htx (hbx ▸ (mem_dicut.mp hdc).1)
    | cons y ys ih =>
      intro hch htx b hb
      have hhead_out : D.head x ∉ U := by
        intro hh
        have hin : x ∈ inArcs D U := mem_inArcs.mpr ⟨htx, hh⟩
        rw [hU.2.2] at hin
        exact Finset.notMem_empty x hin
      rcases List.mem_cons.mp hb with rfl | hbrest
      · intro hdc; exact htx (mem_dicut.mp hdc).1
      · exact ih y hch.2 (hch.1 ▸ hhead_out) b hbrest
  induction L with
  | nil => simp
  | cons a rest ih =>
    by_cases haD : a ∈ dicut D U
    · have hhead_out : D.head a ∉ U := (mem_dicut.mp haD).2
      have hrest_none : ∀ b ∈ rest, b ∉ dicut D U := by
        cases rest with
        | nil => intro _ h; exact (List.not_mem_nil h).elim
        | cons y ys => exact hstay_out y ys hchain.2 (hchain.1 ▸ hhead_out)
      have hsub : (a :: rest).toFinset ∩ dicut D U ⊆ {a} := by
        intro b hb
        rcases Finset.mem_inter.mp hb with ⟨hbL, hbD⟩
        rcases List.mem_cons.mp (List.mem_toFinset.mp hbL) with rfl | hbr
        · exact Finset.mem_singleton_self b
        · exact (hrest_none b hbr hbD).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hch' : IsDirWalk D rest := by
        cases rest with
        | nil => trivial
        | cons y ys => exact hchain.2
      have heq : (a :: rest).toFinset ∩ dicut D U = rest.toFinset ∩ dicut D U := by
        ext b
        simp only [Finset.mem_inter, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨rfl | hbr, hbD⟩
          · exact (haD hbD).elim
          · exact ⟨hbr, hbD⟩
        · rintro ⟨hbr, hbD⟩
          exact ⟨Or.inr hbr, hbD⟩
      rw [heq]
      exact ih hch'

/-- **Theorem 1.4E (`bounded_directed_path_tjoin_nl`):**
Directed-Path Zig-Zag `T`-Join Theorem: if `τ_dc(D) ≥ g` and an `Odd(D)`-join `H` is covered by
`r < g` directed paths, then `H` is dicut-free and `Hᶜ` is an Eulerian dijoin. -/
theorem bounded_directed_path_tjoin_nl {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) {g r : ℕ}
    (htau : ∀ U : Finset V, IsDicutShore D U → g ≤ (dicut D U).card)
    (hr : r < g) (P : Fin r → Finset A) (hP : ∀ i : Fin r, IsDirectedPath D (P i))
    (H : Finset A) (hH_sub : H ⊆ Finset.univ.biUnion P)
    (hH_tj : IsTJoin D (oddVerts D) H) :
    IsEulerianSubgraph D Hᶜ ∧ IsDijoin D Hᶜ := by
  have hH_df : IsDicutFree D H := by
    intro U hU hsub
    have h1 : (dicut D U).card ≤ (H ∩ dicut D U).card :=
      Finset.card_le_card fun a ha => Finset.mem_inter.mpr ⟨hsub ha, ha⟩
    have h2 : H ∩ dicut D U ⊆ Finset.univ.biUnion fun i : Fin r => P i ∩ dicut D U := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨haH, haD⟩
      rcases Finset.mem_biUnion.mp (hH_sub haH) with ⟨i, _, haPi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨haPi, haD⟩⟩
    have h3 : (H ∩ dicut D U).card ≤ ∑ i : Fin r, (P i ∩ dicut D U).card :=
      (Finset.card_le_card h2).trans Finset.card_biUnion_le
    have h4 : ∑ i : Fin r, (P i ∩ dicut D U).card ≤ r := by
      calc ∑ i : Fin r, (P i ∩ dicut D U).card
          ≤ ∑ _i : Fin r, 1 :=
            Finset.sum_le_sum fun i _ => directedPath_inter_dicut_card_le_one D (hP i) hU
        _ = r := by simp
    have h5 := htau U hU
    omega
  have hiff := eulerian_dijoin_iff_dicutFree_TJoin D Hᶜ
  rw [compl_compl] at hiff
  exact hiff.mpr ⟨hH_tj, hH_df⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.bounded_directed_path_tjoin_nl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bounded_directed_path_tjoin_nl

/-! ### Exact 46-Vertex Tutte Graph Theorem (`Thm 1.3`, ALL `2^69` Orientations) -/

/-- Orient an undirected multigraph `(V, edge)` via a Boolean sign vector `o : A → Bool`. -/
def orientDigraph {V A : Type*} (edge : A → V × V) (hnl : ∀ a : A, (edge a).1 ≠ (edge a).2)
    (o : A → Bool) : MultiDigraph V A where
  tail a := if o a then (edge a).1 else (edge a).2
  head a := if o a then (edge a).2 else (edge a).1
  loopless a := by
    cases ho : o a
    · exact Ne.symm (hnl a)
    · exact hnl a

/-- The 21 edges of the certified 15-vertex triangle-free Tutte fragment `T_15`
(ports `a = 7`, `b = 10`, `c = 0`). -/
def t15Edge (i : Fin 21) : Fin 15 × Fin 15 :=
  match i.val with
  | 0  => (0, 4)
  | 1  => (0, 9)
  | 2  => (1, 5)
  | 3  => (1, 9)
  | 4  => (1, 13)
  | 5  => (2, 8)
  | 6  => (2, 10)
  | 7  => (2, 13)
  | 8  => (3, 6)
  | 9  => (3, 7)
  | 10 => (3, 11)
  | 11 => (4, 5)
  | 12 => (4, 11)
  | 13 => (5, 12)
  | 14 => (6, 8)
  | 15 => (6, 14)
  | 16 => (7, 8)
  | 17 => (9, 10)
  | 18 => (11, 12)
  | 19 => (12, 14)
  | _  => (13, 14)

/-- The 69 edges of the 46-vertex, 3-connected, triangle-free, non-Hamiltonian cubic planar
Tutte graph `Tutte46` (`F_0 : 0..14`, `F_1 : 15..29`, `F_2 : 30..44`, central vertex `u_0 = 45`). -/
def tutte46Edge (e : Fin 69) : Fin 46 × Fin 46 :=
  if h0 : e.val < 21 then
    let p := t15Edge ⟨e.val, h0⟩
    (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  else if e.val = 21 then (45, 7)
  else if h1 : e.val < 43 then
    let p := t15Edge ⟨e.val - 22, by omega⟩
    (⟨15 + p.1.val, by omega⟩, ⟨15 + p.2.val, by omega⟩)
  else if e.val = 43 then (45, 22)
  else if h2 : e.val < 65 then
    let p := t15Edge ⟨e.val - 44, by omega⟩
    (⟨30 + p.1.val, by omega⟩, ⟨30 + p.2.val, by omega⟩)
  else if e.val = 65 then (45, 37)
  else if e.val = 66 then (10, 15)
  else if e.val = 67 then (25, 30)
  else (40, 0)

private lemma tutte46Edge_loopless (e : Fin 69) : (tutte46Edge e).1 ≠ (tutte46Edge e).2 := by
  have h : (List.finRange 69).all (fun e => decide ((tutte46Edge e).1 ≠ (tutte46Edge e).2)) =
      true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h e (List.mem_finRange e))

/-- The 46-vertex Tutte graph equipped with an arbitrary orientation `o : Fin 69 → Bool`
(spanning all `2^69` orientations simultaneously). -/
def tutte46Digraph (o : Fin 69 → Bool) : MultiDigraph (Fin 46) (Fin 69) :=
  orientDigraph tutte46Edge tutte46Edge_loopless o

/-- Helper: undirected incidence degree of an oriented graph is orientation-independent. -/
private lemma incDeg_orientDigraph {V A : Type*} [DecidableEq V]
    (edge : A → V × V) (hnl : ∀ a : A, (edge a).1 ≠ (edge a).2) (o : A → Bool)
    (S : Finset A) (v : V) :
    incDeg (orientDigraph edge hnl o) S v =
      (S.filter fun a => (edge a).1 = v ∨ (edge a).2 = v).card := by
  classical
  unfold incDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext a
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    cases ho : o a
    · simp only [orientDigraph, ho, Bool.false_eq_true, ↓reduceIte]; tauto
    · simp only [orientDigraph, ho, ↓reduceIte]; tauto
  · refine Finset.disjoint_filter.mpr fun a _ ht hh =>
      (orientDigraph edge hnl o).loopless a (ht.trans hh.symm)

private lemma card_filter_toFinset_of_nodup {A : Type*} [DecidableEq A]
    {L : List A} (hnd : L.Nodup) (P : A → Prop) [DecidablePred P] :
    (L.toFinset.filter P).card = (L.filter fun a => decide (P a)).length := by
  have heq : L.toFinset.filter P = (L.filter fun a => decide (P a)).toFinset := by
    ext a; simp [List.mem_toFinset]
  rw [heq, List.toFinset_card_of_nodup (hnd.filter _)]

/-- `Tutte46` is 3-regular (cubic) under EVERY one of its `2^69` orientations. -/
theorem tutte46_is_cubic (o : Fin 69 → Bool) (v : Fin 46) :
    incDeg (tutte46Digraph o) Finset.univ v = 3 := by
  rw [tutte46Digraph, incDeg_orientDigraph]
  have huniv : (Finset.univ : Finset (Fin 69)) = (List.finRange 69).toFinset := by
    ext e; simp
  rw [huniv, card_filter_toFinset_of_nodup (List.nodup_finRange 69)]
  have hall : (List.finRange 46).all
      (fun u => ((List.finRange 69).filter
        (fun a => decide ((tutte46Edge a).1 = u ∨ (tutte46Edge a).2 = u))).length == 3) = true := by
    decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hall v (List.mem_finRange v))

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.tutte46_is_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tutte46_is_cubic

/-- The 4 isolated-cycle cut shores `S_0, S_1, S_3, S_4` inside fragment `F_0` of `Tutte46`. -/
def tutteS0 : Finset (Fin 46) := ({3, 4, 5, 6, 7, 8, 11, 12, 14} : List (Fin 46)).toFinset
/-- Isolated cycle `S_1 = {4, 5, 11, 12}` in fragment `F_0`. -/
def tutteS1 : Finset (Fin 46) := ({4, 5, 11, 12} : List (Fin 46)).toFinset
/-- Isolated cycle `S_3 = {3, 6, 7, 8}` in fragment `F_0`. -/
def tutteS3 : Finset (Fin 46) := ({3, 6, 7, 8} : List (Fin 46)).toFinset
/-- Isolated cycle `S_4 = {2, 3, 6, 7, 8, 13, 14}` in fragment `F_0`. -/
def tutteS4 : Finset (Fin 46) := ({2, 3, 6, 7, 8, 13, 14} : List (Fin 46)).toFinset

/-- **Theorem 1.3(a) (`tutte_fragment_cuts_no_simultaneous_dicut`):**
Exact algebraic 3-cut / 4-cut orientation contradiction on `T_15 + e_a`: for EVERY orientation
`o : Fin 69 → Bool` of `Tutte46`, the three isolated-cycle cuts `S_0, S_1, S_3` (and hence the
4-cut family `{S_0, S_1, S_3, S_4}`) CANNOT all be directed cuts simultaneously!
- If `e_a = (45, 7)` leaves `a = 7`, then `δ⁺(S_0)` forces `4 → 0` (OUT of `S_1`) while
  `δ⁺(S_3)` forces `3 → 11` (INTO `S_1`); symmetrically when `e_a` enters `a = 7`. -/
theorem tutte_fragment_cuts_no_simultaneous_dicut (o : Fin 69 → Bool) :
    ¬ ((IsDicutShore (tutte46Digraph o) tutteS0 ∨ IsDicutShore (tutte46Digraph o) tutteS0ᶜ) ∧
       (IsDicutShore (tutte46Digraph o) tutteS1 ∨ IsDicutShore (tutte46Digraph o) tutteS1ᶜ) ∧
       (IsDicutShore (tutte46Digraph o) tutteS3 ∨ IsDicutShore (tutte46Digraph o) tutteS3ᶜ)) := by
  rintro ⟨h0, h1, h3⟩
  have hmem_in : ∀ (S : Finset (Fin 46)) (e : Fin 69),
      (tutte46Digraph o).tail e ∉ S → (tutte46Digraph o).head e ∈ S →
      ¬ IsDicutShore (tutte46Digraph o) S := by
    intro S e ht hh hS
    have ha : e ∈ inArcs (tutte46Digraph o) S := mem_inArcs.mpr ⟨ht, hh⟩
    rw [hS.2.2] at ha
    exact Finset.notMem_empty e ha
  have hmem_out : ∀ (S : Finset (Fin 46)) (e : Fin 69),
      (tutte46Digraph o).tail e ∈ S → (tutte46Digraph o).head e ∉ S →
      ¬ IsDicutShore (tutte46Digraph o) Sᶜ := by
    intro S e ht hh hSc
    have ha : e ∈ inArcs (tutte46Digraph o) Sᶜ :=
      mem_inArcs.mpr ⟨by simpa using ht, Finset.mem_compl.mpr hh⟩
    rw [hSc.2.2] at ha
    exact Finset.notMem_empty e ha
  have he21 : tutte46Edge 21 = (45, 7) := by decide
  have he0 : tutte46Edge 0 = (0, 4) := by decide
  have he10 : tutte46Edge 10 = (3, 11) := by decide
  -- Membership facts for vertices `{0, 3, 4, 7, 11, 45}` in `S_0, S_1, S_3`:
  have h7_S0 : (7 : Fin 46) ∈ tutteS0 := by decide
  have h45_S0 : (45 : Fin 46) ∉ tutteS0 := by decide
  have h4_S0 : (4 : Fin 46) ∈ tutteS0 := by decide
  have h0_S0 : (0 : Fin 46) ∉ tutteS0 := by decide
  have h7_S3 : (7 : Fin 46) ∈ tutteS3 := by decide
  have h45_S3 : (45 : Fin 46) ∉ tutteS3 := by decide
  have h3_S3 : (3 : Fin 46) ∈ tutteS3 := by decide
  have h11_S3 : (11 : Fin 46) ∉ tutteS3 := by decide
  have h4_S1 : (4 : Fin 46) ∈ tutteS1 := by decide
  have h0_S1 : (0 : Fin 46) ∉ tutteS1 := by decide
  have h11_S1 : (11 : Fin 46) ∈ tutteS1 := by decide
  have h3_S1 : (3 : Fin 46) ∉ tutteS1 := by decide
  cases ho21 : o 21 <;> cases ho0 : o 0 <;> cases ho10 : o 10
  · -- `o 21 = false` (`7 → 45`), `o 0 = false` (`4 → 0`), `o 10 = false` (`11 → 3`):
    -- `e21` leaves `S_3` and `e10` enters `S_3`!
    rcases h3 with h3a | h3b
    · exact hmem_in tutteS3 10 (by simp [tutte46Digraph, orientDigraph, ho10, he10, h11_S3])
        (by simp [tutte46Digraph, orientDigraph, ho10, he10, h3_S3]) h3a
    · exact hmem_out tutteS3 21 (by simp [tutte46Digraph, orientDigraph, ho21, he21, h7_S3])
        (by simp [tutte46Digraph, orientDigraph, ho21, he21, h45_S3]) h3b
  · -- `o 21 = false` (`7 → 45`), `o 0 = false` (`4 → 0`), `o 10 = true` (`3 → 11`):
    -- `e0` leaves `S_1` (`4 → 0`) and `e10` enters `S_1` (`3 → 11`)!
    rcases h1 with h1a | h1b
    · exact hmem_in tutteS1 10 (by simp [tutte46Digraph, orientDigraph, ho10, he10, h3_S1])
        (by simp [tutte46Digraph, orientDigraph, ho10, he10, h11_S1]) h1a
    · exact hmem_out tutteS1 0 (by simp [tutte46Digraph, orientDigraph, ho0, he0, h4_S1])
        (by simp [tutte46Digraph, orientDigraph, ho0, he0, h0_S1]) h1b
  · -- `o 21 = false` (`7 → 45`), `o 0 = true` (`0 → 4`): `S_0` has `7 → 45` out and `0 → 4` in!
    rcases h0 with h0a | h0b
    · exact hmem_in tutteS0 0 (by simp [tutte46Digraph, orientDigraph, ho0, he0, h0_S0])
        (by simp [tutte46Digraph, orientDigraph, ho0, he0, h4_S0]) h0a
    · exact hmem_out tutteS0 21 (by simp [tutte46Digraph, orientDigraph, ho21, he21, h7_S0])
        (by simp [tutte46Digraph, orientDigraph, ho21, he21, h45_S0]) h0b
  · -- `o 21 = false` (`7 → 45`), `o 0 = true` (`0 → 4`): same contradiction on `S_0`!
    rcases h0 with h0a | h0b
    · exact hmem_in tutteS0 0 (by simp [tutte46Digraph, orientDigraph, ho0, he0, h0_S0])
        (by simp [tutte46Digraph, orientDigraph, ho0, he0, h4_S0]) h0a
    · exact hmem_out tutteS0 21 (by simp [tutte46Digraph, orientDigraph, ho21, he21, h7_S0])
        (by simp [tutte46Digraph, orientDigraph, ho21, he21, h45_S0]) h0b
  · -- `o 21 = true` (`45 → 7`), `o 0 = false` (`4 → 0`): `S_0` has `45 → 7` in and `4 → 0` out!
    rcases h0 with h0a | h0b
    · exact hmem_in tutteS0 21 (by simp [tutte46Digraph, orientDigraph, ho21, he21, h45_S0])
        (by simp [tutte46Digraph, orientDigraph, ho21, he21, h7_S0]) h0a
    · exact hmem_out tutteS0 0 (by simp [tutte46Digraph, orientDigraph, ho0, he0, h4_S0])
        (by simp [tutte46Digraph, orientDigraph, ho0, he0, h0_S0]) h0b
  · -- `o 21 = true` (`45 → 7`), `o 0 = false` (`4 → 0`): same contradiction on `S_0`!
    rcases h0 with h0a | h0b
    · exact hmem_in tutteS0 21 (by simp [tutte46Digraph, orientDigraph, ho21, he21, h45_S0])
        (by simp [tutte46Digraph, orientDigraph, ho21, he21, h7_S0]) h0a
    · exact hmem_out tutteS0 0 (by simp [tutte46Digraph, orientDigraph, ho0, he0, h4_S0])
        (by simp [tutte46Digraph, orientDigraph, ho0, he0, h0_S0]) h0b
  · -- `o 21 = true` (`45 → 7`), `o 0 = true` (`0 → 4`), `o 10 = false` (`11 → 3`):
    -- `e0` enters `S_1` (`0 → 4`) and `e10` leaves `S_1` (`11 → 3`)!
    rcases h1 with h1a | h1b
    · exact hmem_in tutteS1 0 (by simp [tutte46Digraph, orientDigraph, ho0, he0, h0_S1])
        (by simp [tutte46Digraph, orientDigraph, ho0, he0, h4_S1]) h1a
    · exact hmem_out tutteS1 10 (by simp [tutte46Digraph, orientDigraph, ho10, he10, h11_S1])
        (by simp [tutte46Digraph, orientDigraph, ho10, he10, h3_S1]) h1b
  · -- `o 21 = true` (`45 → 7`), `o 0 = true` (`0 → 4`), `o 10 = true` (`3 → 11`):
    -- `e21` enters `S_3` (`45 → 7`) and `e10` leaves `S_3` (`3 → 11`)!
    rcases h3 with h3a | h3b
    · exact hmem_in tutteS3 21 (by simp [tutte46Digraph, orientDigraph, ho21, he21, h45_S3])
        (by simp [tutte46Digraph, orientDigraph, ho21, he21, h7_S3]) h3a
    · exact hmem_out tutteS3 10 (by simp [tutte46Digraph, orientDigraph, ho10, he10, h3_S3])
        (by simp [tutte46Digraph, orientDigraph, ho10, he10, h11_S3]) h3b

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.tutte_fragment_cuts_no_simultaneous_dicut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tutte_fragment_cuts_no_simultaneous_dicut

/-- Explicit 23-edge matching lists for the 3 globally glued matchings `H_0, H_1, H_3` on
`Tutte46` (`M^(i)|_{F_0} ⊔ conn_b[0]|_{F_1} ⊔ conn_c[0]|_{F_2} ⊔ {e_{a_0}, (b_1, c_2)}`). -/
private def tutteH0List : List (Fin 69) :=
  [0, 2, 5, 8, 17, 18, 20, 21, 23, 24, 29, 31, 34, 36, 41, 46, 51, 52, 56, 60, 61, 63, 67]

private def tutteH1List : List (Fin 69) :=
  [0, 2, 7, 10, 14, 17, 19, 21, 23, 24, 29, 31, 34, 36, 41, 46, 51, 52, 56, 60, 61, 63, 67]

private def tutteH3List : List (Fin 69) :=
  [0, 4, 5, 10, 13, 15, 17, 21, 23, 24, 29, 31, 34, 36, 41, 46, 51, 52, 56, 60, 61, 63, 67]

/-- Fast computable path validator checking that `(vs, es)` is a valid path in `Tutte46 \ H`. -/
private def checkTuttePath (H : List (Fin 69)) : List (Fin 46) → List (Fin 69) → Bool
  | [], [] => true
  | [_], [] => true
  | u :: v :: vs, e :: es =>
      let p := tutte46Edge e
      !(e ∈ H) && ((p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) &&
        checkTuttePath H (v :: vs) es
  | _, _ => false

private lemma undirReach_of_checkTuttePath (o : Fin 69 → Bool) (H : List (Fin 69)) :
    ∀ (vs : List (Fin 46)) (es : List (Fin 69)),
      checkTuttePath H vs es = true →
      ∀ u ∈ vs, ∀ v ∈ vs, UndirReach (tutte46Digraph o) H.toFinsetᶜ u v := by
  intro vs
  induction vs with
  | nil => intro _ _ u hu; exact (List.not_mem_nil hu).elim
  | cons x xs ih =>
    intro es hchk
    cases xs with
    | nil =>
      intro u hu v hv
      have hu' : u = x := List.mem_singleton.mp hu
      have hv' : v = x := List.mem_singleton.mp hv
      subst hu'; subst hv'; exact Relation.ReflTransGen.refl
    | cons y ys =>
      cases es with
      | nil => simp [checkTuttePath] at hchk
      | cons e erest =>
        simp only [checkTuttePath, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
          beq_iff_eq, decide_eq_false_iff_not] at hchk
        rcases hchk with ⟨⟨hnotH, hxy_or⟩, htail⟩
        have hadj_xy : UndirAdj (tutte46Digraph o) H.toFinsetᶜ x y := by
          refine ⟨e, Finset.mem_compl.mpr (by simpa [List.mem_toFinset] using hnotH), ?_⟩
          simp only [tutte46Digraph, orientDigraph]
          cases ho : o e <;> rcases hxy_or with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        have hreach_xy : UndirReach (tutte46Digraph o) H.toFinsetᶜ x y :=
          Relation.ReflTransGen.single hadj_xy
        have hrest := ih erest htail
        intro u hu v hv
        rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
        · exact Relation.ReflTransGen.refl
        · exact hreach_xy.trans (hrest y (List.mem_cons_self) v hv')
        · exact (hrest u hu' y (List.mem_cons_self)).trans (undirReach_symm hreach_xy)
        · exact hrest u hu' v hv'

private lemma tutte_matching_dicutFree_of_twoComps (o : Fin 69 → Bool)
    (H : List (Fin 69)) (S : Finset (Fin 46))
    (vin vout : List (Fin 46)) (ein eout : List (Fin 69))
    (hnd : H.Nodup)
    (hpm_chk : (List.finRange 46).all (fun v =>
      (H.filter (fun a => decide ((tutte46Edge a).1 = v ∨ (tutte46Edge a).2 = v))).length == 1) =
      true)
    (hpin : checkTuttePath H vin ein = true)
    (hpout : checkTuttePath H vout eout = true)
    (hcov_in : (List.finRange 46).all (fun v => !decide (v ∈ S) || decide (v ∈ vin)) = true)
    (hcov_out : (List.finRange 46).all (fun v => decide (v ∈ S) || decide (v ∈ vout)) = true)
    (hS_not : ¬ (IsDicutShore (tutte46Digraph o) S ∨ IsDicutShore (tutte46Digraph o) Sᶜ)) :
    IsPerfectMatching (tutte46Digraph o) H.toFinset ∧
    IsDicutFree (tutte46Digraph o) H.toFinset := by
  have hpm : IsPerfectMatching (tutte46Digraph o) H.toFinset := by
    intro v
    rw [tutte46Digraph, incDeg_orientDigraph, card_filter_toFinset_of_nodup hnd]
    exact beq_iff_eq.mp (List.all_eq_true.mp hpm_chk v (List.mem_finRange v))
  have hconn_in : ∀ u ∈ S, ∀ v ∈ S, UndirReach (tutte46Digraph o) H.toFinsetᶜ u v := by
    intro u hu v hv
    have hu' : u ∈ vin := by
      have h := List.all_eq_true.mp hcov_in u (List.mem_finRange u)
      simpa [hu] using h
    have hv' : v ∈ vin := by
      have h := List.all_eq_true.mp hcov_in v (List.mem_finRange v)
      simpa [hv] using h
    exact undirReach_of_checkTuttePath o H vin ein hpin u hu' v hv'
  have hconn_out : ∀ u ∉ S, ∀ v ∉ S, UndirReach (tutte46Digraph o) H.toFinsetᶜ u v := by
    intro u hu v hv
    have hu' : u ∈ vout := by
      have h := List.all_eq_true.mp hcov_out u (List.mem_finRange u)
      simpa [hu] using h
    have hv' : v ∈ vout := by
      have h := List.all_eq_true.mp hcov_out v (List.mem_finRange v)
      simpa [hv] using h
    exact undirReach_of_checkTuttePath o H vout eout hpout u hu' v hv'
  refine ⟨hpm, fun U hU hsub => ?_⟩
  -- Since `undirCut D U = dicut D U ⊆ H`, no edge of `Hᶜ` crosses `U`.
  have hno_cross : ∀ x y : Fin 46, UndirReach (tutte46Digraph o) H.toFinsetᶜ x y →
      x ∈ U → y ∈ U := by
    intro x y hreach hx
    by_contra hy
    obtain ⟨a, ha⟩ := undirReach_crosses_cut (tutte46Digraph o) hreach hx hy
    rcases Finset.mem_inter.mp ha with ⟨haHc, hacut⟩
    rw [undirCut_eq_dicut_of_inArcs_empty hU.2.2] at hacut
    exact (Finset.mem_compl.mp haHc) (hsub hacut)
  -- Therefore `U` is either `S` or `Sᶜ`, contradicting `hS_not`!
  by_cases hUin : ∃ x ∈ S, x ∈ U
  · rcases hUin with ⟨x, hxS, hxU⟩
    have hS_sub_U : S ⊆ U := fun y hyS => hno_cross x y (hconn_in x hxS y hyS) hxU
    by_cases hUout : ∃ z ∉ S, z ∈ U
    · rcases hUout with ⟨z, hzS, hzU⟩
      apply hU.2.1
      ext y
      simp only [Finset.mem_univ, iff_true]
      by_cases hyS : y ∈ S
      · exact hS_sub_U hyS
      · exact hno_cross z y (hconn_out z hzS y hyS) hzU
    · push Not at hUout
      have hUeq : U = S := by
        ext y
        exact ⟨fun hyU => by by_contra hyS; exact hUout y hyS hyU, fun hyS => hS_sub_U hyS⟩
      exact hS_not (Or.inl (hUeq ▸ hU))
  · push Not at hUin
    obtain ⟨z, hzU⟩ := hU.1
    have hz_out : z ∉ S := fun hzS => hUin z hzS hzU
    have hUeq : U = Sᶜ := by
      ext y
      rw [Finset.mem_compl]
      exact ⟨fun hyU hyS => hUin y hyS hyU,
             fun hyS => hno_cross z y (hconn_out z hz_out y hyS) hzU⟩
    exact hS_not (Or.inr (hUeq ▸ hU))

/-- **Theorem 1.3 (`tutte46_all_orientations_dicutFree_PM` — ALL `2^69` Orientations!):**
For EVERY ONE of the `2^69` orientations `o : Fin 69 → Bool` of the 46-vertex, 69-edge,
3-connected, triangle-free, non-Hamiltonian cubic planar Tutte graph `Tutte46`, there exists a
**dicut-free perfect matching** `H` of `Tutte46` — and hence an **Eulerian dijoin** `Hᶜ`
(certifying `vec_chi(Tutte46*) ≤ 2` with zero monochromatic facial triangles for all `2^69`
orientations!). -/
theorem tutte46_all_orientations_dicutFree_PM (o : Fin 69 → Bool) :
    ∃ H : Finset (Fin 69),
      IsPerfectMatching (tutte46Digraph o) H ∧
      IsDicutFree (tutte46Digraph o) H ∧
      IsEulerianSubgraph (tutte46Digraph o) Hᶜ ∧
      IsDijoin (tutte46Digraph o) Hᶜ := by
  have hfinish : ∀ H : Finset (Fin 69),
      IsPerfectMatching (tutte46Digraph o) H → IsDicutFree (tutte46Digraph o) H →
      ∃ H' : Finset (Fin 69),
        IsPerfectMatching (tutte46Digraph o) H' ∧ IsDicutFree (tutte46Digraph o) H' ∧
        IsEulerianSubgraph (tutte46Digraph o) H'ᶜ ∧ IsDijoin (tutte46Digraph o) H'ᶜ := by
    intro H hpm hdf
    have htj : IsTJoin (tutte46Digraph o) (oddVerts (tutte46Digraph o)) H := by
      intro v
      have hv_odd : v ∈ oddVerts (tutte46Digraph o) := by
        simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and, tutte46_is_cubic o v]
      simp only [hv_odd, ↓reduceIte, hpm v]
    have hiff := eulerian_dijoin_iff_dicutFree_TJoin (tutte46Digraph o) Hᶜ
    rw [compl_compl] at hiff
    have ⟨hE, hdj⟩ := hiff.mpr ⟨htj, hdf⟩
    exact ⟨H, hpm, hdf, hE, hdj⟩
  by_cases hS0 : IsDicutShore (tutte46Digraph o) tutteS0 ∨ IsDicutShore (tutte46Digraph o) tutteS0ᶜ
  · by_cases hS1 :
        IsDicutShore (tutte46Digraph o) tutteS1 ∨ IsDicutShore (tutte46Digraph o) tutteS1ᶜ
    · have hS3 :
          ¬ (IsDicutShore (tutte46Digraph o) tutteS3 ∨ IsDicutShore (tutte46Digraph o) tutteS3ᶜ) :=
        fun h3 => tutte_fragment_cuts_no_simultaneous_dicut o ⟨hS0, hS1, h3⟩
      have ⟨hpm, hdf⟩ := tutte_matching_dicutFree_of_twoComps o tutteH3List tutteS3
        [3, 6, 8, 7]
        [0, 9, 1, 5, 4, 11, 12, 14, 13, 2, 10, 15, 19, 20, 27, 26, 18, 21, 29, 28, 16,
          24, 25, 17, 23, 22, 45, 37, 33, 41, 42, 35, 34, 30, 39, 31, 43, 44, 36, 38, 32, 40]
        [8, 14, 16]
        [1, 3, 2, 11, 12, 18, 19, 20, 7, 6, 66, 22, 33, 35, 40, 32, 30, 37, 42, 26, 25, 39, 28,
          27, 38, 43, 65, 53, 54, 62, 57, 55, 44, 45, 47, 48, 64, 59, 58, 49, 50]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hS3
      exact hfinish _ hpm hdf
    · have ⟨hpm, hdf⟩ := tutte_matching_dicutFree_of_twoComps o tutteH1List tutteS1
        [4, 5, 12, 11]
        [0, 9, 1, 13, 14, 6, 3, 7, 8, 2, 10, 15, 19, 20, 27, 26, 18, 21, 29, 28, 16,
          24, 25, 17, 23, 22, 45, 37, 33, 41, 42, 35, 34, 30, 39, 31, 43, 44, 36, 38, 32, 40]
        [11, 13, 18]
        [1, 3, 4, 20, 15, 8, 9, 16, 5, 6, 66, 22, 33, 35, 40, 32, 30, 37, 42, 26, 25, 39, 28,
          27, 38, 43, 65, 53, 54, 62, 57, 55, 44, 45, 47, 48, 64, 59, 58, 49, 50]
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hS1
      exact hfinish _ hpm hdf
  · have ⟨hpm, hdf⟩ := tutte_matching_dicutFree_of_twoComps o tutteH0List tutteS0
      [3, 7, 8, 6, 14, 12, 5, 4, 11]
      [0, 9, 1, 13, 2, 10, 15, 19, 20, 27, 26, 18, 21, 29, 28, 16,
        24, 25, 17, 23, 22, 45, 37, 33, 41, 42, 35, 34, 30, 39, 31, 43, 44, 36, 38, 32, 40]
      [9, 16, 14, 15, 19, 13, 11, 12]
      [1, 3, 4, 7, 6, 66, 22, 33, 35, 40, 32, 30, 37, 42, 26, 25, 39, 28,
        27, 38, 43, 65, 53, 54, 62, 57, 55, 44, 45, 47, 48, 64, 59, 58, 49, 50]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hS0
    exact hfinish _ hpm hdf

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.tutte46_all_orientations_dicutFree_PM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tutte46_all_orientations_dicutFree_PM

end Section3Zero4CTPlanarNLAndTutte46

/-! ## Section 4: Master Dominated-Core All-`k` Weighted Woodall & Two-Intersecting Splitting -/

section Section4DominatedCoreAllKWoodall

/-! ### 4.1 Self-Contained Ghouila-Houri TU, Cross-Free Signed-Cut TU, & Crossing-Tight BoxPoly -/

/-- A matrix over `ℤ` is totally unimodular if every square submatrix has determinant in
`{-1, 0, 1}`. -/
def IsTotallyUnimodular {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → R) (c : Fin k → C), (M.submatrix r c).det ∈ ({-1, 0, 1} : Set ℤ)

/-- Ghouila-Houri equitable row-signing condition on an integer matrix. -/
def HasEquitableRowSigning {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ (S : Finset R), S.Nonempty →
    ∃ ε : R → ℤ,
      (∀ r ∈ S, ε r = 1 ∨ ε r = -1) ∧
      ∀ c : C, (∑ r ∈ S, ε r * M r c) ∈ ({-1, 0, 1} : Set ℤ)

private lemma mem_pm_one_zero_iff (z : ℤ) :
    z ∈ ({-1, 0, 1} : Set ℤ) ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma mul_mem_pm_one_zero {a b : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Set ℤ)) (hb : b ∈ ({-1, 0, 1} : Set ℤ)) :
    a * b ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mem_pm_one_zero_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private lemma neg_one_pow_mem_pm_one_zero (n : ℕ) :
    ((-1 : ℤ) ^ n) ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, pow_mul]; norm_num
  · rw [pow_succ, pow_mul]; norm_num

private lemma zero_of_even_mem_pm_one_zero {z : ℤ} (hz : z ∈ ({-1, 0, 1} : Set ℤ))
    (h2 : (2 : ℤ) ∣ z) : z = 0 := by
  rw [mem_pm_one_zero_iff] at hz
  rcases hz with rfl | rfl | rfl <;> omega

/-- Stacking `M` with the identity matrix `I_C`. -/
noncomputable def augmentId {R C : Type*} (M : Matrix R C ℤ) : Matrix (R ⊕ C) C ℤ :=
  open scoped Classical in
  fun
  | Sum.inl r, c => M r c
  | Sum.inr c', c => if c' = c then 1 else 0

private lemma isTotallyUnimodular_augmentId {R C : Type*} {M : Matrix R C ℤ}
    (hM : IsTotallyUnimodular M) : IsTotallyUnimodular (augmentId M) := by
  classical
  intro k
  induction k with
  | zero => intro r c; simp
  | succ n ih =>
    intro r c
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (augmentId M).submatrix r c
    change B.det ∈ ({-1, 0, 1} : Set ℤ)
    by_cases hall : ∀ i : Fin (n + 1), ∃ r' : R, r i = Sum.inl r'
    · choose r' hr' using hall
      have hB : B = M.submatrix r' c := by
        ext i j; simp [B, augmentId, hr' i]
      rw [hB]; exact hM (n + 1) r' c
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      cases hri : r i₀ with
      | inl r₀ => exact (hi₀ r₀ hri).elim
      | inr c₀ =>
        by_cases hex : ∃ j₀ : Fin (n + 1), c j₀ = c₀
        · obtain ⟨j₀, hj₀⟩ := hex
          by_cases huniq : ∀ j : Fin (n + 1), c j = c₀ → j = j₀
          · rw [Matrix.det_succ_row B i₀]
            have hsingle :
                ∑ j : Fin (n + 1), (-1 : ℤ) ^ (i₀.val + j.val) * B i₀ j *
                    (B.submatrix i₀.succAbove j.succAbove).det =
                  (-1 : ℤ) ^ (i₀.val + j₀.val) * B i₀ j₀ *
                    (B.submatrix i₀.succAbove j₀.succAbove).det := by
              refine Finset.sum_eq_single j₀ (fun j _ hne => ?_)
                (fun h => absurd (Finset.mem_univ j₀) h)
              have hcj : c j ≠ c₀ := fun hc => hne (huniq j hc)
              have hzero : B i₀ j = 0 := by simp [B, augmentId, hri, Ne.symm hcj]
              simp [hzero]
            rw [hsingle]
            have h1 : B i₀ j₀ = 1 := by simp [B, augmentId, hri, hj₀]
            rw [h1, mul_one]
            exact mul_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero _) (ih _ _)
          · push Not at huniq
            obtain ⟨j₁, hj₁, hne⟩ := huniq
            have hcol_eq : Bᵀ j₁ = Bᵀ j₀ := by ext i; simp [B, hj₁, hj₀]
            have hdet0 : B.det = 0 := by
              rw [← Matrix.det_transpose]; exact Matrix.det_zero_of_row_eq hne hcol_eq
            rw [hdet0]; simp
        · push Not at hex
          have hrow0 : ∀ j : Fin (n + 1), B i₀ j = 0 := fun j => by
            simp [B, augmentId, hri, Ne.symm (hex j)]
          rw [Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0]; simp

private lemma adjugate_zero_eq_minor {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) :
    B.adjugate 0 i = (-1 : ℤ) ^ i.val * (B.submatrix i.succAbove Fin.succ).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i]
  have hsingle :
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (i.val + j.val) * (B.updateRow i (Pi.single 0 1)) i j *
          ((B.updateRow i (Pi.single 0 1)).submatrix i.succAbove j.succAbove).det =
        (-1 : ℤ) ^ (i.val + (0 : Fin (n + 1)).val) *
          (B.updateRow i (Pi.single 0 1)) i 0 *
          ((B.updateRow i (Pi.single 0 1)).submatrix i.succAbove
            (0 : Fin (n + 1)).succAbove).det := by
    refine Finset.sum_eq_single 0 (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ 0) h)
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne]
  rw [hsingle]
  have h1 : (B.updateRow i (Pi.single 0 1)) i 0 = 1 := by simp [Matrix.updateRow_self]
  have hsub : (B.updateRow i (Pi.single 0 1)).submatrix i.succAbove (0 : Fin (n + 1)).succAbove =
      B.submatrix i.succAbove Fin.succ := by
    ext k l; simp [Matrix.submatrix_apply, Fin.succAbove_zero]
  rw [h1, hsub]; simp

/-- Self-contained Ghouila-Houri sufficiency theorem over `ℤ`. -/
private lemma isTotallyUnimodular_of_equitableRowSigning {R C : Type*} {M : Matrix R C ℤ}
    (hM : HasEquitableRowSigning M) : IsTotallyUnimodular M := by
  classical
  intro k
  induction k with
  | zero => intro r c; simp
  | succ n ih =>
    intro r c
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix r c
    change B.det ∈ ({-1, 0, 1} : Set ℤ)
    by_cases hdet0 : B.det = 0
    · rw [hdet0]; simp
    · have hr_inj : Function.Injective r := by
        intro i j hij
        by_contra hne
        exact hdet0 (Matrix.det_zero_of_row_eq hne (by ext l; simp [B, hij]))
      let u : Fin (n + 1) → ℤ := fun i => B.adjugate 0 i
      have hu_mem : ∀ i : Fin (n + 1), u i ∈ ({-1, 0, 1} : Set ℤ) := fun i => by
        dsimp only [u]; rw [adjugate_zero_eq_minor]
        exact mul_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero i.val) (ih _ _)
      have huB : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), u i * B i j =
          if (0 : Fin (n + 1)) = j then B.det else 0 := fun j => by
        have hmul := congrFun (congrFun (Matrix.adjugate_mul B) 0) j
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, u] using hmul
      let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => u i ≠ 0
      have hI_ne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hu0 : ∀ i : Fin (n + 1), u i = 0 := fun i => by
          by_contra hne
          have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hemp] at hmem; exact Finset.notMem_empty i hmem
        have h0 := huB 0; simp [hu0] at h0; exact hdet0 h0.symm
      obtain ⟨ε, hε_pm, hε_sum⟩ := hM (I.image r) (hI_ne.image r)
      let e : Fin (n + 1) → ℤ := fun i => if i ∈ I then ε (r i) else 0
      let v : Fin (n + 1) → ℤ := fun j => ∑ i : Fin (n + 1), e i * B i j
      have hv_mem : ∀ j : Fin (n + 1), v j ∈ ({-1, 0, 1} : Set ℤ) := fun j => by
        have heq : v j = ∑ x ∈ I.image r, ε x * M x (c j) := by
          rw [Finset.sum_image (fun a _ b _ hab => hr_inj hab)]
          dsimp only [v, e, B]
          simp only [ite_mul, zero_mul, Matrix.submatrix_apply, Finset.sum_ite_mem,
            Finset.univ_inter]
        rw [heq]; exact hε_sum (c j)
      have hmod2_i : ∀ i : Fin (n + 1), (2 : ℤ) ∣ (e i - u i) := fun i => by
        by_cases hi : i ∈ I
        · have hu_ne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hu_pm : u i = -1 ∨ u i = 1 := by
            have := (mem_pm_one_zero_iff (u i)).mp (hu_mem i); tauto
          have he_pm : e i = 1 ∨ e i = -1 := by
            simp only [e, hi, ite_true]; exact hε_pm (r i) (Finset.mem_image_of_mem r hi)
          rcases hu_pm with hu1 | hu1 <;> rcases he_pm with he1 | he1 <;> rw [hu1, he1] <;> norm_num
        · have hu0 : u i = 0 := by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [e, hi, hu0]
      have hv_zero : ∀ j : Fin (n + 1), j ≠ 0 → v j = 0 := fun j hj => by
        apply zero_of_even_mem_pm_one_zero (hv_mem j)
        have hdiff : v j - ∑ i : Fin (n + 1), u i * B i j =
            ∑ i : Fin (n + 1), (e i - u i) * B i j := by
          dsimp only [v]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have huBj : ∑ i : Fin (n + 1), u i * B i j = 0 := by simpa [Ne.symm hj] using huB j
        rw [huBj, sub_zero] at hdiff; rw [hdiff]
        exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hmod2_i i) (B i j)
      have hkey : ∀ i : Fin (n + 1), B.det * e i = v 0 * u i := fun i => by
        have h1 : ∑ j : Fin (n + 1), v j * B.adjugate j i = v 0 * u i := by
          rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hv_zero j hj])
            (fun h => absurd (Finset.mem_univ 0) h)]
        have h2 : ∑ j : Fin (n + 1), v j * B.adjugate j i = B.det * e i := by
          calc ∑ j : Fin (n + 1), v j * B.adjugate j i
              = ∑ j : Fin (n + 1), ∑ l : Fin (n + 1), e l * (B l j * B.adjugate j i) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp only [v]; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ l : Fin (n + 1), e l * ∑ j : Fin (n + 1), B l j * B.adjugate j i := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
            _ = ∑ l : Fin (n + 1), e l * (if l = i then B.det else 0) := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  have hmul := congrFun (congrFun (Matrix.mul_adjugate B) l) i
                  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
                    congrArg (e l * ·) hmul
            _ = B.det * e i := by
                  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl])
                    (fun h => absurd (Finset.mem_univ i) h)]
                  simp [mul_comm]
        linarith
      obtain ⟨i₀, hi₀⟩ := hI_ne
      have hk0 := hkey i₀
      have he0 : e i₀ = 1 ∨ e i₀ = -1 := by
        simp only [e, hi₀, ite_true]; exact hε_pm (r i₀) (Finset.mem_image_of_mem r hi₀)
      have hu0 : u i₀ = -1 ∨ u i₀ = 1 := by
        have hne := (Finset.mem_filter.mp hi₀).2
        have := (mem_pm_one_zero_iff (u i₀)).mp (hu_mem i₀); tauto
      have hv0 := (mem_pm_one_zero_iff (v 0)).mp (hv_mem 0)
      rw [mem_pm_one_zero_iff]
      rcases he0 with he | he <;> rcases hu0 with hu | hu <;>
        rcases hv0 with hv | hv | hv <;> rw [he, hu, hv] at hk0 <;> omega

/-- Compact box-constrained polyhedron `{x : C → ℝ | l ≤ x ≤ u ∧ L ≤ M x ≤ U}`. -/
def BoxPoly {R C : Type*} [Fintype C] (M : Matrix R C ℤ)
    (l u : C → ℤ) (L U : R → ℤ) : Set (C → ℝ) :=
  {x | (∀ c : C, (l c : ℝ) ≤ x c ∧ x c ≤ (u c : ℝ)) ∧
       (∀ r : R, (L r : ℝ) ≤ (∑ c : C, (M r c : ℝ) * x c) ∧
                 (∑ c : C, (M r c : ℝ) * x c) ≤ (U r : ℝ))}

private lemma isCompact_boxPoly {R C : Type*} [Fintype C]
    (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) :
    IsCompact (BoxPoly M l u L U) := by
  have hsub : BoxPoly M l u L U ⊆ Set.univ.pi (fun c : C => Set.Icc (l c : ℝ) (u c : ℝ)) :=
    fun x hx c _ => hx.1 c
  have hclosed_box : IsClosed {x : C → ℝ | ∀ c : C, (l c : ℝ) ≤ x c ∧ x c ≤ (u c : ℝ)} := by
    have : {x : C → ℝ | ∀ c : C, (l c : ℝ) ≤ x c ∧ x c ≤ (u c : ℝ)} =
        ⋂ c : C, ({x : C → ℝ | (l c : ℝ) ≤ x c} ∩ {x : C → ℝ | x c ≤ (u c : ℝ)}) := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun c =>
      (isClosed_le continuous_const (continuous_apply c)).inter
        (isClosed_le (continuous_apply c) continuous_const)
  have hclosed_row : IsClosed {x : C → ℝ | ∀ r : R,
      (L r : ℝ) ≤ (∑ c : C, (M r c : ℝ) * x c) ∧
      (∑ c : C, (M r c : ℝ) * x c) ≤ (U r : ℝ)} := by
    have : {x : C → ℝ | ∀ r : R,
        (L r : ℝ) ≤ (∑ c : C, (M r c : ℝ) * x c) ∧
        (∑ c : C, (M r c : ℝ) * x c) ≤ (U r : ℝ)} =
        ⋂ r : R, ({x : C → ℝ | (L r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c} ∩
                  {x : C → ℝ | ∑ c : C, (M r c : ℝ) * x c ≤ (U r : ℝ)}) := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun r => ?_
    have hcont : Continuous (fun x : C → ℝ => ∑ c : C, (M r c : ℝ) * x c) :=
      continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  exact (isCompact_univ_pi fun c => isCompact_Icc).of_isClosed_subset
    (hclosed_box.inter hclosed_row) hsub

/-- Extreme-point trivial-kernel attainment for any compact `BoxPoly`. -/
private lemma boxPoly_exists_min_trivial_tight_kernel {R C : Type*} [Finite R] [Fintype C]
    (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) (w : C → ℝ)
    (hne : (BoxPoly M l u L U).Nonempty) :
    ∃ xStar ∈ BoxPoly M l u L U,
      (∀ x ∈ BoxPoly M l u L U, ∑ c : C, w c * xStar c ≤ ∑ c : C, w c * x c) ∧
      ∀ d : C → ℝ,
        (∀ c : C, (xStar c = (l c : ℝ) ∨ xStar c = (u c : ℝ)) → d c = 0) →
        (∀ r : R, ((∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ)) ∨
                   (∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ))) →
          ∑ c : C, (M r c : ℝ) * d c = 0) →
        d = 0 := by
  classical
  let _instFR : Fintype R := Fintype.ofFinite R
  let P := BoxPoly M l u L U
  let obj : (C → ℝ) → ℝ := fun x => ∑ c : C, w c * x c
  have hcont_obj : Continuous obj :=
    continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
  obtain ⟨x₀, hx₀P, hx₀min⟩ :=
    (isCompact_boxPoly M l u L U).exists_isMinOn hne hcont_obj.continuousOn
  let m : ℝ := obj x₀
  let Pmin : Set (C → ℝ) := {x | x ∈ P ∧ obj x = m}
  let val : ((C ⊕ C) ⊕ (R ⊕ R)) → (C → ℝ) → ℝ
    | Sum.inl (Sum.inl c), x => -x c
    | Sum.inl (Sum.inr c), x => x c
    | Sum.inr (Sum.inl r), x => -(∑ c : C, (M r c : ℝ) * x c)
    | Sum.inr (Sum.inr r), x => ∑ c : C, (M r c : ℝ) * x c
  let rhs : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ
    | Sum.inl (Sum.inl c) => -(l c : ℝ)
    | Sum.inl (Sum.inr c) => (u c : ℝ)
    | Sum.inr (Sum.inl r) => -(L r : ℝ)
    | Sum.inr (Sum.inr r) => (U r : ℝ)
  have hmem_P_iff : ∀ x : C → ℝ, x ∈ P ↔ ∀ α, val α x ≤ rhs α := by
    intro x
    constructor
    · intro hx α; rcases α with (c | c) | (r | r)
      · exact neg_le_neg (hx.1 c).1
      · exact (hx.1 c).2
      · exact neg_le_neg (hx.2 r).1
      · exact (hx.2 r).2
    · intro h
      refine ⟨fun c => ⟨?_, h (Sum.inl (Sum.inr c))⟩, fun r => ⟨?_, h (Sum.inr (Sum.inr r))⟩⟩
      · linarith [h (Sum.inl (Sum.inl c))]
      · linarith [h (Sum.inr (Sum.inl r))]
  have hval_add : ∀ α x d, val α (fun c => x c + d c) = val α x + val α d := by
    intro α x d; rcases α with (c | c) | (r | r)
    · simp [val]; ring
    · simp [val]
    · simp only [val, mul_add, Finset.sum_add_distrib]; ring
    · simp only [val, mul_add, Finset.sum_add_distrib]
  have hval_smul : ∀ α (t : ℝ) d, val α (fun c => t * d c) = t * val α d := by
    intro α t d; rcases α with (c | c) | (r | r)
    · simp only [val]; ring
    · rfl
    · simp only [val, mul_neg]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · simp only [val, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  let tight (x : C → ℝ) : Finset ((C ⊕ C) ⊕ (R ⊕ R)) :=
    Finset.univ.filter fun α => val α x = rhs α
  let N_max : ℕ := Fintype.card ((C ⊕ C) ⊕ (R ⊕ R))
  obtain ⟨xStar, hxStar_min, hxStar_card⟩ :=
    Nat.findGreatest_spec (P := fun k => ∃ x ∈ Pmin, (tight x).card = k)
      (m := (tight x₀).card) (Finset.card_le_univ _) ⟨x₀, ⟨hx₀P, rfl⟩, rfl⟩
  have hxStar_max : ∀ x ∈ Pmin, (tight x).card ≤ (tight xStar).card := fun x hx => by
    rw [hxStar_card]
    exact Nat.le_findGreatest (Finset.card_le_univ _) ⟨x, hx, rfl⟩
  have hker_tight : ∀ d : C → ℝ, (∀ α ∈ tight xStar, val α d = 0) → d = 0 := by
    intro d hd_tight
    by_contra hd_ne
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, d c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd_ne (funext hall)
    let d₁ : C → ℝ := if 0 < d c₀ then d else fun c => -d c
    have hd₁_pos : 0 < d₁ c₀ := by
      dsimp only [d₁]; split_ifs with h
      · exact h
      · linarith [lt_of_le_of_ne (not_lt.mp h) hc₀]
    have hd₁_tight : ∀ α ∈ tight xStar, val α d₁ = 0 := by
      intro α hα; dsimp only [d₁]; split_ifs
      · exact hd_tight α hα
      · have hneg := hval_smul α (-1) d
        have hfun : (fun c => -d c) = (fun c => (-1 : ℝ) * d c) := by funext c; ring
        rw [hfun, hneg, hd_tight α hα, mul_zero]
    have hobj_d₁ : obj d₁ = 0 := by
      let nonTight := Finset.univ.filter fun α => α ∉ tight xStar
      have hslack_pos : ∀ α ∈ nonTight, 0 < rhs α - val α xStar := by
        intro α hα
        have hle := (hmem_P_iff xStar).mp hxStar_min.1 α
        have hne' : val α xStar ≠ rhs α := fun heq =>
          (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ α, heq⟩)
        linarith [lt_of_le_of_ne hle hne']
      let ε : ℝ := if hnt : nonTight.Nonempty then
          nonTight.inf' hnt (fun α => (rhs α - val α xStar) / (|val α d₁| + 1))
        else 1
      have hε_pos : 0 < ε := by
        dsimp only [ε]; split_ifs with hnt
        · rw [Finset.lt_inf'_iff]; intro α hα; exact div_pos (hslack_pos α hα) (by positivity)
        · norm_num
      have hpm_mem : ∀ s : ℝ, |s| ≤ ε → (fun c => xStar c + s * d₁ c) ∈ P := by
        intro s hs; rw [hmem_P_iff]; intro α; rw [hval_add, hval_smul]
        by_cases hα : α ∈ tight xStar
        · rw [hd₁_tight α hα, mul_zero, add_zero]
          exact le_of_eq (Finset.mem_filter.mp hα).2
        · have hα_nt : α ∈ nonTight := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
          have hnt : nonTight.Nonempty := ⟨α, hα_nt⟩
          have hε_le : ε ≤ (rhs α - val α xStar) / (|val α d₁| + 1) := by
            dsimp only [ε]; simp only [hnt, dite_true]; exact Finset.inf'_le _ hα_nt
          have hden : 0 < |val α d₁| + 1 := by positivity
          have h1 : |s| * (|val α d₁| + 1) ≤ rhs α - val α xStar := by
            have := (le_div_iff₀ hden).mp (hs.trans hε_le); linarith
          have h2 : s * val α d₁ ≤ |s| * |val α d₁| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          nlinarith [abs_nonneg s]
      have hplus : m ≤ obj (fun c => xStar c + ε * d₁ c) :=
        hx₀min (hpm_mem ε (by rw [abs_of_pos hε_pos]))
      have hminus : m ≤ obj (fun c => xStar c + (-ε) * d₁ c) :=
        hx₀min (hpm_mem (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
      have hlin_obj : ∀ s : ℝ, obj (fun c => xStar c + s * d₁ c) = m + s * obj d₁ := by
        intro s
        have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
        dsimp only [obj]
        calc ∑ c, w c * (xStar c + s * d₁ c)
            = (∑ c, w c * xStar c) + s * (∑ c, w c * d₁ c) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = m + s * ∑ c, w c * d₁ c := by rw [hxStar_m]
      rw [hlin_obj ε] at hplus; rw [hlin_obj (-ε)] at hminus; nlinarith
    let appr := Finset.univ.filter fun α => α ∉ tight xStar ∧ 0 < val α d₁
    have happr_ne : appr.Nonempty := by
      refine ⟨Sum.inl (Sum.inr c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd₁_pos⟩⟩
      intro ht; have := hd₁_tight (Sum.inl (Sum.inr c₀)) ht; dsimp only [val] at this; linarith
    let ratio : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ := fun α => (rhs α - val α xStar) / val α d₁
    obtain ⟨αStar, hαStar_mem, hαStar_min⟩ := appr.exists_min_image ratio happr_ne
    let tStar : ℝ := ratio αStar
    have htStar_pos : 0 < tStar := by
      rcases (Finset.mem_filter.mp hαStar_mem).2 with ⟨hnot, hpos⟩
      have hle := (hmem_P_iff xStar).mp hxStar_min.1 αStar
      have hne' : val αStar xStar ≠ rhs αStar := fun heq =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      exact div_pos (by linarith [lt_of_le_of_ne hle hne']) hpos
    let x' : C → ℝ := fun c => xStar c + tStar * d₁ c
    have hx'_P : x' ∈ P := by
      rw [hmem_P_iff]; intro α; rw [hval_add, hval_smul]
      by_cases hα : α ∈ tight xStar
      · rw [hd₁_tight α hα, mul_zero, add_zero]; exact le_of_eq (Finset.mem_filter.mp hα).2
      · by_cases hpos : 0 < val α d₁
        · have hmem : α ∈ appr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα, hpos⟩
          have := (le_div_iff₀ hpos).mp (hαStar_min α hmem); linarith
        · have hle0 : val α d₁ ≤ 0 := not_lt.mp hpos
          have hbase := (hmem_P_iff xStar).mp hxStar_min.1 α; nlinarith
    have hx'_min : x' ∈ Pmin := by
      refine ⟨hx'_P, ?_⟩
      have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
      have hd₁_0 : ∑ c : C, w c * d₁ c = 0 := hobj_d₁
      dsimp only [obj, x']
      calc ∑ c, w c * (xStar c + tStar * d₁ c)
          = (∑ c, w c * xStar c) + tStar * (∑ c, w c * d₁ c) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = m + tStar * 0 := by rw [hxStar_m, hd₁_0]
        _ = m := by ring
    have htight_sub : tight xStar ⊆ tight x' := by
      intro α hα; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul, hd₁_tight α hα, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hα).2
    have hαStar_tight : αStar ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul]
      have hpos : 0 < val αStar d₁ := (Finset.mem_filter.mp hαStar_mem).2.2
      dsimp only [tStar, ratio]; rw [div_mul_cancel₀ _ (ne_of_gt hpos)]; ring
    have hcard_lt : (tight xStar).card < (tight x').card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨htight_sub, fun heq => (Finset.mem_filter.mp hαStar_mem).2.1 (heq ▸ hαStar_tight)⟩)
    exact absurd (hxStar_max x' hx'_min) (not_le.mpr hcard_lt)
  refine ⟨xStar, hxStar_min.1, fun x hx => ?_, fun d hdc hdr => ?_⟩
  · change obj xStar ≤ obj x; rw [hxStar_min.2]; exact hx₀min hx
  · apply hker_tight
    intro α hα
    have heq := (Finset.mem_filter.mp hα).2
    rcases α with (c | c) | (r | r)
    · have hc : xStar c = (l c : ℝ) := by dsimp only [val, rhs] at heq; linarith
      simp [val, hdc c (Or.inl hc)]
    · have hc : xStar c = (u c : ℝ) := heq
      simp [val, hdc c (Or.inr hc)]
    · have hr : ∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ) := by
        dsimp only [val, rhs] at heq; linarith
      simp [val, hdr r (Or.inl hr)]
    · have hr : ∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ) := heq
      simp [val, hdr r (Or.inr hr)]

private lemma exists_nonsingular_row_subset {ι C : Type*} [Finite ι] [Fintype C]
    (row : ι → C → ℝ)
    (hker : ∀ d : C → ℝ, (∀ i : ι, ∑ c : C, row i c * d c = 0) → d = 0) :
    ∃ (f : Fin (Fintype.card C) → ι),
      (Matrix.of fun k j => row (f k) ((Fintype.equivFin C).symm j)).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℝ (Set.range row) = ⊤ := by
    by_contra hne
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range row))
    have hW_ne : W ≠ ⊥ := by
      intro hbot; apply hne
      have htop : Submodule.span ℝ (Set.range row) ⊔ W = ⊤ := hcompl.codisjoint.eq_top
      rw [hbot, sup_bot_eq] at htop; exact htop
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall; push Not at hall
      exact hW_ne (le_antisymm (fun w hw => (Submodule.mem_bot ℝ).mpr (hall w hw)) bot_le)
    let projW : (C → ℝ) →ₗ[ℝ] W := Submodule.projectionOnto _ _ hcompl.symm
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, w₀ c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw₀_ne (funext hall)
    let φ : (C → ℝ) →ₗ[ℝ] ℝ := ((LinearMap.proj c₀).comp W.subtype).comp projW
    let d : C → ℝ := fun c => φ (Pi.single c 1)
    have hφ_eq : ∀ v : C → ℝ, φ v = ∑ c : C, v c * d c := fun v => by
      have hv : v = ∑ c : C, v c • Pi.single c (1 : ℝ) := by
        ext c'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; refine Finset.sum_congr rfl fun c _ => by simp [d]
    have hd_zero : d = 0 := by
      apply hker; intro i; rw [← hφ_eq (row i)]
      have hmem : row i ∈ Submodule.span ℝ (Set.range row) := Submodule.subset_span ⟨i, rfl⟩
      have hproj0 : projW (row i) = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨row i, hmem⟩
      simp [φ, hproj0]
    have hφw₀ : φ w₀ = w₀ c₀ := by
      have hprojw : projW w₀ = ⟨w₀, hw₀W⟩ :=
        Submodule.projectionOnto_apply_left hcompl.symm ⟨w₀, hw₀W⟩
      simp [φ, hprojw]
    have h0 : φ w₀ = 0 := by rw [hφ_eq w₀, hd_zero]; simp
    exact hc₀ (hφw₀.symm.trans h0)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range row)
  rw [hspan] at ht_span
  have hrange_t : Set.range ((↑) : t → C → ℝ) = t := Subtype.range_coe
  let b : Module.Basis t ℝ (C → ℝ) := Module.Basis.mk ht_li (by rw [hrange_t, ht_span])
  have ht_fin : Set.Finite t := (Set.finite_range row).subset ht_sub
  let _instFin : Fintype t := ht_fin.fintype
  have hcard : Fintype.card t = Fintype.card C := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ (C → ℝ) = Fintype.card C := Module.finrank_pi ℝ
    linarith
  let et : Fin (Fintype.card C) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ k : Fin (Fintype.card C), ∃ i : ι, row i = (et k).1 := fun k => ht_sub (et k).2
  choose f hf using hpre
  refine ⟨f, ?_⟩
  let e := (Fintype.equivFin C).symm
  let B : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
    Matrix.of fun k j => row (f k) (e j)
  intro hdet0
  have hdetT : Bᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hlin : ∑ k : Fin (Fintype.card C), v k • (et k).1 = 0 := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hc := congrFun hv_mul (e.symm c)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply,
      Equiv.apply_symm_apply, Pi.zero_apply] at hc
    calc ∑ k, v k * (et k).1 c
        = ∑ k, row (f k) c * v k := Finset.sum_congr rfl fun k _ => by rw [← hf k, mul_comm]
      _ = 0 := hc
  have hli_f : LinearIndependent ℝ (fun k : Fin (Fintype.card C) => (et k).1) :=
    ht_li.comp et et.injective
  exact hv_ne (funext fun k => (Fintype.linearIndependent_iff.mp hli_f v hlin) k)

/-- Self-contained TU box-polyhedron integer attainment (Hoffman–Kruskal / Cramer). -/
private lemma tu_box_polytope_exists_int_min {R C : Type*} [Finite R] [Fintype C]
    {M : Matrix R C ℤ} (hM : IsTotallyUnimodular M)
    (l u : C → ℤ) (L U : R → ℤ) (w : C → ℝ)
    (hne : (BoxPoly M l u L U).Nonempty) :
    ∃ z : C → ℤ,
      (fun c => (z c : ℝ)) ∈ BoxPoly M l u L U ∧
      ∀ x ∈ BoxPoly M l u L U, ∑ c : C, w c * (z c : ℝ) ≤ ∑ c : C, w c * x c := by
  classical
  obtain ⟨xStar, hxStarP, hxStar_min, hker⟩ :=
    boxPoly_exists_min_trivial_tight_kernel M l u L U w hne
  let tightIdx := {α : R ⊕ C //
    match α with
    | Sum.inl r => (∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ)) ∨
                   (∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ))
    | Sum.inr c => xStar c = (l c : ℝ) ∨ xStar c = (u c : ℝ)}
  let rhsInt : tightIdx → ℤ := fun i =>
    match i.1 with
    | Sum.inl r => if ∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ) then L r else U r
    | Sum.inr c => if xStar c = (l c : ℝ) then l c else u c
  have htight_eq : ∀ i : tightIdx,
      ∑ c : C, ((augmentId M i.1 c : ℤ) : ℝ) * xStar c = (rhsInt i : ℝ) := by
    rintro ⟨r | c₀, hi⟩
    · simp only [augmentId, rhsInt]
      split_ifs with hL
      · exact hL
      · exact hi.resolve_left hL
    · simp only [augmentId, rhsInt, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      split_ifs with hl
      · exact hl
      · exact hi.resolve_left hl
  have hrow_ker : ∀ d : C → ℝ,
      (∀ i : tightIdx, ∑ c : C, ((augmentId M i.1 c : ℤ) : ℝ) * d c = 0) → d = 0 := by
    intro d hd
    apply hker d
    · intro c₀ hc₀
      have hi := hd ⟨Sum.inr c₀, hc₀⟩
      simpa [augmentId] using hi
    · intro r hr
      exact hd ⟨Sum.inl r, hr⟩
  obtain ⟨f, hdet_real_ne⟩ := exists_nonsingular_row_subset
    (fun (i : tightIdx) (c : C) => ((augmentId M i.1 c : ℤ) : ℝ)) hrow_ker
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let B_int : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℤ :=
    (augmentId M).submatrix (fun k => (f k).1) e
  have hB_map : B_int.map (Int.cast : ℤ → ℝ) =
      Matrix.of (fun k j => ((augmentId M (f k).1 (e j) : ℤ) : ℝ)) := by
    ext k j; simp [B_int]
  have hdet_int_ne : B_int.det ≠ 0 := by
    intro h0; apply hdet_real_ne; rw [← hB_map]
    change ((Int.castRingHom ℝ).mapMatrix B_int).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hdet_pm : B_int.det = -1 ∨ B_int.det = 1 := by
    have := (mem_pm_one_zero_iff B_int.det).mp (isTotallyUnimodular_augmentId hM _ _ _); tauto
  let b_int : Fin (Fintype.card C) → ℤ := fun k => rhsInt (f k)
  let z_fin : Fin (Fintype.card C) → ℤ := fun j =>
    B_int.det * ∑ k : Fin (Fintype.card C), B_int.adjugate j k * b_int k
  have hxStar_eq_z : ∀ j : Fin (Fintype.card C), xStar (e j) = (z_fin j : ℝ) := fun j => by
    have hBx : ∀ k, ∑ l', (B_int k l' : ℝ) * xStar (e l') = (b_int k : ℝ) := fun k => by
      have h1 := htight_eq (f k); rw [← Equiv.sum_comp e] at h1; simpa [B_int, b_int] using h1
    have hmul : (B_int.det : ℝ) * xStar (e j) =
        ∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by
      calc (B_int.det : ℝ) * xStar (e j)
          = ∑ l', (if j = l' then (B_int.det : ℝ) else 0) * xStar (e l') := by
              rw [Finset.sum_eq_single j (fun l' _ hl => by simp [Ne.symm hl])
                (fun h => absurd (Finset.mem_univ j) h)]; simp
        _ = ∑ l', (∑ k, (B_int.adjugate j k : ℝ) * (B_int k l' : ℝ)) * xStar (e l') := by
              refine Finset.sum_congr rfl fun l' _ => ?_
              have hadj := congrArg (Int.cast : ℤ → ℝ)
                (congrFun (congrFun (Matrix.adjugate_mul B_int) j) l')
              simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
                congrArg (· * xStar (e l')) hadj.symm
        _ = ∑ k, (B_int.adjugate j k : ℝ) * ∑ l', (B_int k l' : ℝ) * xStar (e l') := by
              simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ) :=
              Finset.sum_congr rfl fun k _ => by rw [hBx k]
    have hsq : (B_int.det : ℝ) * (B_int.det : ℝ) = 1 := by
      rcases hdet_pm with h | h <;> rw [h] <;> norm_num
    calc xStar (e j)
        = (B_int.det : ℝ) * ((B_int.det : ℝ) * xStar (e j)) := by rw [← mul_assoc, hsq, one_mul]
      _ = (B_int.det : ℝ) * ∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by rw [hmul]
      _ = (z_fin j : ℝ) := by simp [z_fin]
  let z : C → ℤ := fun c => z_fin (e.symm c)
  have hfun_eq : (fun c => (z c : ℝ)) = xStar := funext fun c => by
    simpa [z] using (hxStar_eq_z (e.symm c)).symm
  exact ⟨z, hfun_eq ▸ hxStarP, fun x hx => by
    have hpt : ∀ c, (z c : ℝ) = xStar c := congrFun hfun_eq
    simp_rw [hpt]; exact hxStar_min x hx⟩

/-- Two subsets `U, W ⊆ V` cross if all four Venn regions are nonempty. -/
def Crosses {V : Type*} [Fintype V] [DecidableEq V] (U W : Finset V) : Prop :=
  (U ∩ W).Nonempty ∧ U ∪ W ≠ Finset.univ ∧ ¬ U ⊆ W ∧ ¬ W ⊆ U

/-- A family `ℱ` of vertex subsets is a crossing family if closed under `∩` and `∪` of
crossing pairs. -/
def IsCrossingFamily {V : Type*} [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, Crosses U W → U ∩ W ∈ ℱ ∧ U ∪ W ∈ ℱ

/-- A family `ℱ` of subsets of `V` is cross-free if no two members cross. -/
def IsCrossFree {V : Type*} [Fintype V] [DecidableEq V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W ∨ U ∪ W = Finset.univ

/-- A family `ℱ` of finite sets is laminar if every pair is nested or disjoint. -/
def IsLaminar {V : Type*} (ℱ : Finset (Finset V)) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W

private lemma not_crosses_iff {V : Type*} [Fintype V] [DecidableEq V] (U W : Finset V) :
    ¬ Crosses U W ↔ U ⊆ W ∨ W ⊆ U ∨ Disjoint U W ∨ U ∪ W = Finset.univ := by
  rw [Crosses, Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]; tauto

private lemma isCrossFree_iff_no_crossing {V : Type*} [Fintype V] [DecidableEq V]
    (ℱ : Finset (Finset V)) :
    IsCrossFree ℱ ↔ ∀ U ∈ ℱ, ∀ W ∈ ℱ, ¬ Crosses U W := by
  simp only [IsCrossFree, not_crosses_iff]

private lemma crosses_symm {V : Type*} [Fintype V] [DecidableEq V] {U W : Finset V}
    (h : Crosses U W) : Crosses W U := by
  rcases h with ⟨hinter, hunion, h1, h2⟩
  exact ⟨by simpa [Finset.inter_comm] using hinter, by simpa [Finset.union_comm] using hunion,
    h2, h1⟩

private lemma not_crosses_inter_of_not_crosses {V : Type*} [Fintype V] [DecidableEq V]
    {X Y Z : Finset V} (hXY : Crosses X Y) (hZY : ¬ Crosses Z Y) (hZX : ¬ Crosses Z X) :
    ¬ Crosses Z (X ∩ Y) := by
  rw [not_crosses_iff] at hZY hZX ⊢
  rcases hZX with hZXsub | hXZsub | hZXdisj | hZXuniv
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exact Or.inl (Finset.subset_inter hZXsub hZYsub)
    · exact Or.inr (Or.inl (Finset.inter_subset_right.trans hYZsub))
    · exact Or.inr (Or.inr (Or.inl (hZYdisj.mono_right Finset.inter_subset_right)))
    · exfalso; apply hXY.2.1; rw [Finset.eq_univ_iff_forall]; intro v
      rcases Finset.mem_union.mp (hZYuniv ▸ Finset.mem_univ v) with h | h
      · exact Finset.mem_union_left Y (hZXsub h)
      · exact Finset.mem_union_right X h
  · exact Or.inr (Or.inl (Finset.inter_subset_left.trans hXZsub))
  · exact Or.inr (Or.inr (Or.inl (hZXdisj.mono_right Finset.inter_subset_left)))
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exfalso; apply hXY.2.1; rw [Finset.eq_univ_iff_forall]; intro v
      rcases Finset.mem_union.mp (hZXuniv ▸ Finset.mem_univ v) with h | h
      · exact Finset.mem_union_right X (hZYsub h)
      · exact Finset.mem_union_left Y h
    · exact Or.inr (Or.inl (Finset.inter_subset_right.trans hYZsub))
    · exact Or.inr (Or.inr (Or.inl (hZYdisj.mono_right Finset.inter_subset_right)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [Finset.union_inter_distrib_left, hZXuniv, hZYuniv, Finset.inter_univ]

private lemma not_crosses_union_of_not_crosses {V : Type*} [Fintype V] [DecidableEq V]
    {X Y Z : Finset V} (hXY : Crosses X Y) (hZY : ¬ Crosses Z Y) (hZX : ¬ Crosses Z X) :
    ¬ Crosses Z (X ∪ Y) := by
  rw [not_crosses_iff] at hZY hZX ⊢
  rcases hZX with hZXsub | hXZsub | hZXdisj | hZXuniv
  · exact Or.inl (hZXsub.trans Finset.subset_union_left)
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exact (hXY.2.2.1 (hXZsub.trans hZYsub)).elim
    · exact Or.inr (Or.inl (Finset.union_subset hXZsub hYZsub))
    · exfalso; rcases hXY.1 with ⟨v, hv⟩
      exact Finset.disjoint_left.mp hZYdisj (hXZsub (Finset.mem_inter.mp hv).1)
        (Finset.mem_inter.mp hv).2
    · refine Or.inr (Or.inr (Or.inr ?_)); rw [Finset.eq_univ_iff_forall]; intro v
      rcases Finset.mem_union.mp (hZYuniv ▸ Finset.mem_univ v) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  · rcases hZY with hZYsub | hYZsub | hZYdisj | hZYuniv
    · exact Or.inl (hZYsub.trans Finset.subset_union_right)
    · exfalso; rcases hXY.1 with ⟨v, hv⟩
      exact Finset.disjoint_left.mp hZXdisj (hYZsub (Finset.mem_inter.mp hv).2)
        (Finset.mem_inter.mp hv).1
    · exact Or.inr (Or.inr (Or.inl (Finset.disjoint_union_right.mpr ⟨hZXdisj, hZYdisj⟩)))
    · refine Or.inr (Or.inr (Or.inr ?_)); rw [Finset.eq_univ_iff_forall]; intro v
      rcases Finset.mem_union.mp (hZYuniv ▸ Finset.mem_univ v) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)
  · refine Or.inr (Or.inr (Or.inr ?_)); rw [Finset.eq_univ_iff_forall]; intro v
    rcases Finset.mem_union.mp (hZXuniv ▸ Finset.mem_univ v) with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)

private lemma exists_crossFree_span_basis {V A : Type*} [Fintype V] [DecidableEq V]
    (𝒯 : Finset (Finset V)) (h𝒯 : IsCrossingFamily 𝒯) (row : Finset V → A → ℝ)
    (hmod : ∀ U ∈ 𝒯, ∀ W ∈ 𝒯, Crosses U W →
      ∀ a : A, row (U ∩ W) a + row (U ∪ W) a = row U a + row W a) :
    ∃ ℒ : Finset (Finset V),
      ℒ ⊆ 𝒯 ∧ IsCrossFree ℒ ∧
      Submodule.span ℝ (row '' (ℒ : Set (Finset V))) =
        Submodule.span ℝ (row '' (𝒯 : Set (Finset V))) := by
  classical
  let Good : Finset (Finset (Finset V)) :=
    𝒯.powerset.filter fun ℒ =>
      IsCrossFree ℒ ∧ LinearIndependent ℝ (fun U : {U : Finset V // U ∈ ℒ} => row U.1)
  have hemp_good : (∅ : Finset (Finset V)) ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset 𝒯), ?_, ?_⟩
    · intro U hU; exact (Finset.notMem_empty U hU).elim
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
  · have hX_not_mem : X ∉ ℒ := fun hmem => hX_nospan (Submodule.subset_span ⟨X, hmem, rfl⟩)
    have hX_nocross : ∀ Y ∈ ℒ, ¬ Crosses X Y := fun Y hY hc => by
      have hpos : 0 < crossCount X := Finset.card_pos.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, hc⟩⟩
      omega
    have hins_cf : IsCrossFree (insert X ℒ) := by
      rw [isCrossFree_iff_no_crossing]; intro U hU W hW
      rcases Finset.mem_insert.mp hU with rfl | hUℒ <;>
        rcases Finset.mem_insert.mp hW with rfl | hWℒ
      · intro hc; exact hc.2.2.1 Finset.Subset.rfl
      · exact hX_nocross W hWℒ
      · intro hc; exact hX_nocross U hUℒ (crosses_symm hc)
      · exact (isCrossFree_iff_no_crossing ℒ).mp hℒ_cf U hUℒ W hWℒ
    have hins_li : LinearIndependent ℝ
        (fun U : {U : Finset V // U ∈ insert X ℒ} => row U.1) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      let xSub : {U : Finset V // U ∈ insert X ℒ} := ⟨X, Finset.mem_insert_self X ℒ⟩
      have hcoeff0 : g xSub = 0 := by
        by_contra hgx
        have hsum_eq : g xSub • row X = -(∑ U ∈ Finset.univ.erase xSub, g U • row U.1) := by
          have h1 := Finset.add_sum_erase Finset.univ (fun U => g U • row U.1)
            (Finset.mem_univ xSub)
          rw [hg] at h1; exact eq_neg_of_add_eq_zero_left h1
        apply hX_nospan
        have hrow_eq : row X = (g xSub)⁻¹ • (-(∑ U ∈ Finset.univ.erase xSub, g U • row U.1)) := by
          rw [← hsum_eq, inv_smul_smul₀ hgx]
        rw [hrow_eq]
        refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun U hU => ?_))
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hUℒ : U.1 ∈ ℒ := (Finset.mem_insert.mp U.2).resolve_left
          (fun hEq => (Finset.mem_erase.mp hU).1 (Subtype.ext hEq))
        exact ⟨U.1, hUℒ, rfl⟩
      have hsum_rest : ∑ U : {U : Finset V // U ∈ ℒ},
          g ⟨U.1, Finset.mem_insert_of_mem U.2⟩ • row U.1 = 0 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun U => g U • row U.1)
          (Finset.mem_univ xSub)
        rw [hcoeff0, zero_smul, zero_add] at h1; rw [← hg, ← h1]; symm
        refine Finset.sum_bij (fun U hU => ⟨U.1, (Finset.mem_insert.mp U.2).resolve_left
          (fun hEq => (Finset.mem_erase.mp hU).1 (Subtype.ext hEq))⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun U _ => ⟨⟨U.1, Finset.mem_insert_of_mem U.2⟩,
            Finset.mem_erase.mpr ⟨fun hEq => hX_not_mem ((Subtype.mk.inj hEq) ▸ U.2),
              Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      have hrest0 := Fintype.linearIndependent_iff.mp hℒ_li _ hsum_rest
      intro U
      by_cases hUX : U = xSub
      · rw [hUX]; exact hcoeff0
      · exact hrest0 ⟨U.1, (Finset.mem_insert.mp U.2).resolve_left
          (fun hEq => hUX (Subtype.ext hEq))⟩
    have hcard_le := hℒ_max (insert X ℒ) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hX𝒯 hℒ_sub), hins_cf, hins_li⟩)
    rw [Finset.card_insert_of_notMem hX_not_mem] at hcard_le; omega
  · obtain ⟨Y, hY_flt⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    rcases Finset.mem_filter.mp hY_flt with ⟨hYℒ, hXY⟩
    have hY𝒯 : Y ∈ 𝒯 := hℒ_sub hYℒ
    obtain ⟨hI𝒯, hU𝒯⟩ := h𝒯 X hX𝒯 Y hY𝒯 hXY
    have hrow_add : row (X ∩ Y) + row (X ∪ Y) = row X + row Y := funext (hmod X hX𝒯 Y hY𝒯 hXY)
    have hY_span : row Y ∈ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) :=
      Submodule.subset_span ⟨Y, hYℒ, rfl⟩
    have hor_bad : row (X ∩ Y) ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) ∨
        row (X ∪ Y) ∉ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) := by
      by_contra hboth; push Not at hboth; apply hX_nospan
      have hX_eq : row X = (row (X ∩ Y) + row (X ∪ Y)) - row Y := by
        ext a; have := congrFun hrow_add a; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
        linarith
      rw [hX_eq]; exact Submodule.sub_mem _ (Submodule.add_mem _ hboth.1 hboth.2) hY_span
    have hcount_inter : crossCount (X ∩ Y) < crossCount X := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro Z hZ; rcases Finset.mem_filter.mp hZ with ⟨hZℒ, hIZ⟩
        refine Finset.mem_filter.mpr ⟨hZℒ, ?_⟩; by_contra hXZ
        exact not_crosses_inter_of_not_crosses hXY
          ((isCrossFree_iff_no_crossing ℒ).mp hℒ_cf Z hZℒ Y hYℒ)
          (fun hc => hXZ (crosses_symm hc)) (crosses_symm hIZ)
      · intro heq
        have hY_in : Y ∈ ℒ.filter (fun Z => Crosses (X ∩ Y) Z) := heq.symm ▸ hY_flt
        exact (Finset.mem_filter.mp hY_in).2.2.2.1 Finset.inter_subset_right
    have hcount_union : crossCount (X ∪ Y) < crossCount X := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro Z hZ; rcases Finset.mem_filter.mp hZ with ⟨hZℒ, hUZ⟩
        refine Finset.mem_filter.mpr ⟨hZℒ, ?_⟩; by_contra hXZ
        exact not_crosses_union_of_not_crosses hXY
          ((isCrossFree_iff_no_crossing ℒ).mp hℒ_cf Z hZℒ Y hYℒ)
          (fun hc => hXZ (crosses_symm hc)) (crosses_symm hUZ)
      · intro heq
        have hY_in : Y ∈ ℒ.filter (fun Z => Crosses (X ∪ Y) Z) := heq.symm ▸ hY_flt
        exact (Finset.mem_filter.mp hY_in).2.2.2.2 Finset.subset_union_right
    rcases hor_bad with hI_bad | hU_bad
    · exact absurd (hX_min (X ∩ Y) (Finset.mem_filter.mpr ⟨hI𝒯, hI_bad⟩)) (not_le.mpr hcount_inter)
    · exact absurd (hX_min (X ∪ Y) (Finset.mem_filter.mpr ⟨hU𝒯, hU_bad⟩)) (not_le.mpr hcount_union)

private def laminarDepth {V : Type*} [DecidableEq V] (𝒮 : Finset (Finset V)) (U : Finset V) : ℕ :=
  (𝒮.filter fun W => U ⊂ W).card

private lemma laminar_alternating_vertex_sum {V : Type*} [DecidableEq V] (𝒮 : Finset (Finset V))
    (hlam : IsLaminar 𝒮) (v : V) :
    ∑ U ∈ 𝒮, (-1 : ℤ) ^ (laminarDepth 𝒮 U) * (if v ∈ U then 1 else 0) =
      if (𝒮.filter fun U => v ∈ U).card % 2 = 1 then 1 else 0 := by
  let C : Finset (Finset V) := 𝒮.filter fun U => v ∈ U
  have hrew : ∑ U ∈ 𝒮, (-1 : ℤ) ^ (laminarDepth 𝒮 U) * (if v ∈ U then 1 else 0) =
      ∑ U ∈ C, (-1 : ℤ) ^ (laminarDepth 𝒮 U) := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, C]
  rw [hrew]
  have htot : ∀ U ∈ C, ∀ W ∈ C, U ≠ W → U ⊂ W ∨ W ⊂ U := by
    intro U hU W hW hne
    rcases Finset.mem_filter.mp hU with ⟨hU𝒮, hvU⟩
    rcases Finset.mem_filter.mp hW with ⟨hW𝒮, hvW⟩
    rcases hlam U hU𝒮 W hW𝒮 with hsub | hsub | hdisj
    · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
    · exact (Finset.disjoint_left.mp hdisj hvU hvW).elim
  have hdepth_eq : ∀ U ∈ C, laminarDepth 𝒮 U = (C.filter fun W => U ⊂ W).card := by
    intro U hU; dsimp only [laminarDepth]; congr 1; ext W
    simp only [Finset.mem_filter, C]
    exact ⟨fun ⟨hW, hUW⟩ => ⟨⟨hW, hUW.1 (Finset.mem_filter.mp hU).2⟩, hUW⟩,
           fun ⟨⟨hW, _⟩, hUW⟩ => ⟨hW, hUW⟩⟩
  rw [Finset.sum_congr rfl fun U hU => by rw [hdepth_eq U hU]]
  suffices hchain : ∀ (n : ℕ) (K : Finset (Finset V)), K.card = n →
      (∀ U ∈ K, ∀ W ∈ K, U ≠ W → U ⊂ W ∨ W ⊂ U) →
      ∑ U ∈ K, (-1 : ℤ) ^ ((K.filter fun W => U ⊂ W).card) =
        if K.card % 2 = 1 then 1 else 0 from hchain C.card C rfl htot
  intro n
  induction n with
  | zero => intro K hK _; rw [Finset.card_eq_zero.mp hK]; simp
  | succ k ih =>
    intro K hK hKtot
    obtain ⟨M, hMK, hMmax_card⟩ := K.exists_max_image Finset.card (Finset.card_pos.mp (by omega))
    have hMmax : ∀ U ∈ K, U ≠ M → U ⊂ M := fun U hUK hne => by
      rcases hKtot U hUK M hMK hne with hUM | hMU
      · exact hUM
      · have hlt := Finset.card_lt_card hMU; have hle := hMmax_card U hUK; omega
    let K' := K.erase M
    have hK'_card : K'.card = k := by rw [Finset.card_erase_of_mem hMK, hK]; rfl
    have hM_depth0 : (K.filter fun W => M ⊂ W).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro W hWK hMW; exact absurd (Finset.card_lt_card hMW) (not_lt.mpr (hMmax_card W hWK))
    have hstep_depth : ∀ U ∈ K', (K.filter fun W => U ⊂ W).card =
        (K'.filter fun W => U ⊂ W).card + 1 := fun U hU => by
      have hUM : U ⊂ M := hMmax U (Finset.mem_of_mem_erase hU) (Finset.ne_of_mem_erase hU)
      have hflt : K.filter (fun W => U ⊂ W) = insert M (K'.filter fun W => U ⊂ W) := by
        ext W; simp only [Finset.mem_filter, Finset.mem_insert, K', Finset.mem_erase]
        constructor
        · rintro ⟨hWK, hUW⟩; by_cases hWM : W = M
          · exact Or.inl hWM
          · exact Or.inr ⟨⟨hWM, hWK⟩, hUW⟩
        · rintro (rfl | ⟨⟨_, hWK⟩, hUW⟩)
          · exact ⟨hMK, hUM⟩
          · exact ⟨hWK, hUW⟩
      rw [hflt, Finset.card_insert_of_notMem (fun h =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)]
    rw [← Finset.add_sum_erase K _ hMK, hM_depth0, pow_zero]
    have hsum_neg : ∑ U ∈ K', (-1 : ℤ) ^ ((K.filter fun W => U ⊂ W).card) =
        -(∑ U ∈ K', (-1 : ℤ) ^ ((K'.filter fun W => U ⊂ W).card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU => by rw [hstep_depth U hU, pow_succ]; ring
    rw [hsum_neg, ih K' hK'_card (fun U hU W hW =>
      hKtot U (Finset.mem_of_mem_erase hU) W (Finset.mem_of_mem_erase hW)), hK'_card, hK]
    split_ifs <;> omega

/-- Signed cut incidence entry `1[tail a ∈ U] - 1[head a ∈ U]`. -/
def signedCut {V A : Type*} [DecidableEq V] (arc : A → V × V) (U : Finset V) (a : A) : ℤ :=
  (if (arc a).1 ∈ U then 1 else 0) - (if (arc a).2 ∈ U then 1 else 0)

/-- Signed cut incidence matrix for a family `ℱ` of vertex subsets. -/
def signedCutMatrix {V A : Type*} [DecidableEq V] (ℱ : Finset (Finset V)) (arc : A → V × V) :
    Matrix {U : Finset V // U ∈ ℱ} A ℤ :=
  fun U a => signedCut arc U.1 a

private lemma signedCut_modularity {V A : Type*} [DecidableEq V]
    (arc : A → V × V) (U W : Finset V) (a : A) :
    signedCut arc (U ∩ W) a + signedCut arc (U ∪ W) a =
      signedCut arc U a + signedCut arc W a := by
  dsimp only [signedCut]
  by_cases h1 : (arc a).1 ∈ U <;> by_cases h2 : (arc a).1 ∈ W <;>
    by_cases h3 : (arc a).2 ∈ U <;> by_cases h4 : (arc a).2 ∈ W <;>
    simp [h1, h2, h3, h4]

private lemma signedCut_compl {V A : Type*} [Fintype V] [DecidableEq V]
    (arc : A → V × V) (U : Finset V) (a : A) :
    signedCut arc (Finset.univ \ U) a = -signedCut arc U a := by
  dsimp only [signedCut]
  by_cases h1 : (arc a).1 ∈ U <;> by_cases h2 : (arc a).2 ∈ U <;> simp [h1, h2]

private lemma signedCut_eq_dicut_of_inArcs_empty {V A : Type*} [Fintype A]
    [DecidableEq V] [DecidableEq A]
    {D : MultiDigraph V A} {U : Finset V} (hin : inArcs D U = ∅) (a : A) :
    signedCut (fun b => (D.tail b, D.head b)) U a = if a ∈ dicut D U then 1 else 0 := by
  dsimp only [signedCut]
  by_cases hs : D.tail a ∈ U <;> by_cases ht : D.head a ∈ U
  · simp [hs, ht, dicut, mem_outArcs]
  · simp [hs, ht, dicut, mem_outArcs]
  · exfalso
    have ha : a ∈ inArcs D U := mem_inArcs.mpr ⟨hs, ht⟩
    rw [hin] at ha; exact Finset.notMem_empty a ha
  · simp [hs, ht, dicut, mem_outArcs]

/-- Every cross-free signed-cut matrix is totally unimodular (Ghouila-Houri). -/
private lemma crossFree_signedCut_isTotallyUnimodular {V A : Type*} [Fintype V] [DecidableEq V]
    (ℱ : Finset (Finset V)) (hcf : IsCrossFree ℱ) (arc : A → V × V) :
    IsTotallyUnimodular (signedCutMatrix ℱ arc) := by
  classical
  apply isTotallyUnimodular_of_equitableRowSigning
  intro S _
  by_cases hV : Nonempty V
  · rcases hV with ⟨r₀⟩
    let norm : Finset V → Finset V := fun U => if r₀ ∈ U then Finset.univ \ U else U
    let sgn : Finset V → ℤ := fun U => if r₀ ∈ U then -1 else 1
    have hnorm_lam : ∀ U ∈ ℱ, ∀ W ∈ ℱ,
        norm U ⊆ norm W ∨ norm W ⊆ norm U ∨ Disjoint (norm U) (norm W) := by
      intro U hU W hW
      rcases hcf U hU W hW with hUW | hWU | hdisj | huniv
      · dsimp only [norm]; by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ↓reduceIte]
          exact Or.inr (Or.inl (Finset.sdiff_subset_sdiff Finset.Subset.rfl hUW))
        · exact (h2 (hUW h1)).elim
        · simp only [h1, h2, ↓reduceIte]
          exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxU hxW =>
            (Finset.mem_sdiff.mp hxW).2 (hUW hxU)))
        · simp only [h1, h2, ↓reduceIte]; exact Or.inl hUW
      · dsimp only [norm]; by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ↓reduceIte]
          exact Or.inl (Finset.sdiff_subset_sdiff Finset.Subset.rfl hWU)
        · simp only [h1, h2, ↓reduceIte]
          exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxU hxW =>
            (Finset.mem_sdiff.mp hxU).2 (hWU hxW)))
        · exact (h1 (hWU h2)).elim
        · simp only [h1, h2, ↓reduceIte]; exact Or.inr (Or.inl hWU)
      · dsimp only [norm]; by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · exact (Finset.disjoint_left.mp hdisj h1 h2).elim
        · simp only [h1, h2, ↓reduceIte]
          exact Or.inr (Or.inl fun x hxW => Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hxU => Finset.disjoint_left.mp hdisj hxU hxW⟩)
        · simp only [h1, h2, ↓reduceIte]
          exact Or.inl fun x hxU => Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hxW => Finset.disjoint_left.mp hdisj hxU hxW⟩
        · simp only [h1, h2, ↓reduceIte]; exact Or.inr (Or.inr hdisj)
      · dsimp only [norm]
        have hmem_or : ∀ x : V, x ∈ U ∨ x ∈ W := fun x => by
          simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ↓reduceIte]
          refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hx1 hx2 => ?_))
          rcases hmem_or x with hU' | hW'
          · exact (Finset.mem_sdiff.mp hx1).2 hU'
          · exact (Finset.mem_sdiff.mp hx2).2 hW'
        · simp only [h1, h2, ↓reduceIte]
          refine Or.inl fun x hx1 => ?_
          rcases hmem_or x with hU' | hW'
          · exact ((Finset.mem_sdiff.mp hx1).2 hU').elim
          · exact hW'
        · simp only [h1, h2, ↓reduceIte]
          refine Or.inr (Or.inl fun x hx2 => ?_)
          rcases hmem_or x with hU' | hW'
          · exact hU'
          · exact ((Finset.mem_sdiff.mp hx2).2 hW').elim
        · exfalso; rcases hmem_or r₀ with h | h <;> tauto
    have hsgn_cut : ∀ (U : Finset V) (a : A),
        signedCut arc U a = sgn U * signedCut arc (norm U) a := fun U a => by
      dsimp only [sgn, norm]; split_ifs
      · rw [signedCut_compl]; ring
      · ring
    let Spaired := S.filter fun U => ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1
    let Ssingle := S.filter fun U => ¬ ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1
    let ℒ : Finset (Finset V) := Ssingle.image fun U => norm U.1
    have hℒ_lam : IsLaminar ℒ := fun X hX Y hY => by
      rcases Finset.mem_image.mp hX with ⟨U, _, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨W, _, rfl⟩
      exact hnorm_lam U.1 U.2 W.1 W.2
    have hcomp_of_norm_eq : ∀ {U U' : {U : Finset V // U ∈ ℱ}},
        U' ≠ U → norm U'.1 = norm U.1 → U'.1 = Finset.univ \ U.1 := by
      intro U U' hne hnorm_eq; dsimp only [norm] at hnorm_eq
      by_cases h1 : r₀ ∈ U'.1 <;> by_cases h2 : r₀ ∈ U.1
      · simp only [h1, h2, ↓reduceIte] at hnorm_eq
        exfalso; apply hne; apply Subtype.ext; ext x
        have hx := Finset.ext_iff.mp hnorm_eq x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx; tauto
      · simp only [h1, h2, ↓reduceIte] at hnorm_eq
        ext x; have hx := Finset.ext_iff.mp hnorm_eq x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢; tauto
      · simp only [h1, h2, ↓reduceIte] at hnorm_eq; exact hnorm_eq
      · simp only [h1, h2, ↓reduceIte] at hnorm_eq; exact (hne (Subtype.ext hnorm_eq)).elim
    let ε : {U : Finset V // U ∈ ℱ} → ℤ := fun U =>
      if U ∈ Spaired then 1 else sgn U.1 * (-1 : ℤ) ^ (laminarDepth ℒ (norm U.1))
    refine ⟨ε, fun U _ => ?_, fun a => ?_⟩
    · dsimp only [ε]; split_ifs
      · exact Or.inl rfl
      · have hp := (mem_pm_one_zero_iff ((-1 : ℤ) ^ laminarDepth ℒ (norm U.1))).mp
          (neg_one_pow_mem_pm_one_zero _)
        have hne : (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) ≠ 0 := by positivity
        dsimp only [sgn]; split_ifs <;> rcases hp with h | h | h <;> simp [h] at hne ⊢
    · rw [← Finset.sum_filter_add_sum_filter_not S
        (fun U => ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1)]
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
          rw [hg_eq]; exact Finset.mem_filter.mpr ⟨hU'S, ⟨U, hUS, hne.symm, hnorm.symm⟩⟩
        refine Finset.sum_involution (fun U _ => g U) ?_ ?_ ?_ ?_
        · intro U hU; obtain ⟨_, hgS, _, hgval⟩ := hg_pair U hU
          simp only [ε, hU, hgS, ↓reduceIte, one_mul, signedCutMatrix, hgval, signedCut_compl]
          ring
        · intro U hU _; exact (hg_pair U hU).2.2.1
        · intro U hU; exact (hg_pair U hU).2.1
        · intro U hU
          obtain ⟨_, hgS, _, hgval⟩ := hg_pair U hU
          obtain ⟨_, _, _, hggval⟩ := hg_pair (g U) hgS
          apply Subtype.ext; rw [hggval, hgval]; ext x; simp
      change (∑ U ∈ Spaired, ε U * signedCutMatrix ℱ arc U a) +
          (∑ U ∈ Ssingle, ε U * signedCutMatrix ℱ arc U a) ∈ ({-1, 0, 1} : Set ℤ)
      rw [hzero_p, zero_add]
      have hinj : ∀ U₁ ∈ Ssingle, ∀ U₂ ∈ Ssingle, norm U₁.1 = norm U₂.1 → U₁ = U₂ := by
        intro U₁ hU₁ U₂ hU₂ heq; by_contra hne
        exact (Finset.mem_filter.mp hU₁).2
          ⟨U₂, (Finset.mem_filter.mp hU₂).1, Ne.symm hne, heq.symm⟩
      have hsingle_rew : ∑ U ∈ Ssingle, ε U * signedCutMatrix ℱ arc U a =
          (∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).1 ∈ L then 1 else 0)) -
          (∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).2 ∈ L then 1 else 0)) := by
        dsimp only [ℒ]
        rw [Finset.sum_image hinj, Finset.sum_image hinj, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hnotp : U ∉ Spaired := fun hp =>
          (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hp).2
        simp only [ε, hnotp, ↓reduceIte, signedCutMatrix]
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
              (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) *
                (if (arc a).2 ∈ norm U.1 then 1 else 0) := by
                rw [hsgn_sq, one_mul]; ring
      rw [hsingle_rew, laminar_alternating_vertex_sum ℒ hℒ_lam (arc a).1,
        laminar_alternating_vertex_sum ℒ hℒ_lam (arc a).2]
      split_ifs <;> decide
  · exact ⟨fun _ => 1, fun _ _ => Or.inl rfl, fun a => (hV ⟨(arc a).1⟩).elim⟩

/-- **Crossing-Tight Box-Polyhedron Integrality Theorem (`crossing_tight_boxPoly_exists_int_min`):**
For any `arc : A → V × V`, any family `ℱ`, integer bounds `l, u, L, U`, and real objective `w`,
if at every point `x ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U` the tight rows form a crossing
family, then `w · x` attains its minimum at an **integer** vector `z : A → ℤ`. -/
theorem crossing_tight_boxPoly_exists_int_min {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] (ℱ : Finset (Finset V)) (arc : A → V × V)
    (l u : A → ℤ) (L U : {X : Finset V // X ∈ ℱ} → ℤ) (w : A → ℝ)
    (hne : (BoxPoly (signedCutMatrix ℱ arc) l u L U).Nonempty)
    (htight_cross : open scoped Classical in
      ∀ x ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U,
        IsCrossingFamily (ℱ.filter fun X =>
          ∃ hX : X ∈ ℱ,
            (∑ a : A, (signedCut arc X a : ℝ) * x a = (L ⟨X, hX⟩ : ℝ)) ∨
            (∑ a : A, (signedCut arc X a : ℝ) * x a = (U ⟨X, hX⟩ : ℝ)))) :
    ∃ z : A → ℤ,
      (fun a => (z a : ℝ)) ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U ∧
      ∀ x ∈ BoxPoly (signedCutMatrix ℱ arc) l u L U,
        ∑ a : A, w a * (z a : ℝ) ≤ ∑ a : A, w a * x a := by
  classical
  obtain ⟨xStar, hxStarP, hxStar_min, hker⟩ :=
    boxPoly_exists_min_trivial_tight_kernel (signedCutMatrix ℱ arc) l u L U w hne
  let 𝒯 : Finset (Finset V) := ℱ.filter fun X =>
    ∃ hX : X ∈ ℱ,
      (∑ a : A, (signedCut arc X a : ℝ) * xStar a = (L ⟨X, hX⟩ : ℝ)) ∨
      (∑ a : A, (signedCut arc X a : ℝ) * xStar a = (U ⟨X, hX⟩ : ℝ))
  have h𝒯_cross : IsCrossingFamily 𝒯 := htight_cross xStar hxStarP
  let row : Finset V → A → ℝ := fun X a => (signedCut arc X a : ℝ)
  have hmod : ∀ X ∈ 𝒯, ∀ Y ∈ 𝒯, Crosses X Y →
      ∀ a : A, row (X ∩ Y) a + row (X ∪ Y) a = row X a + row Y a := fun X _ Y _ _ a => by
    dsimp only [row]; exact_mod_cast signedCut_modularity arc X Y a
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
    · have ⟨hlo, hhi⟩ := hxStarP.1 a; dsimp only [l', u']
      constructor <;> (split_ifs <;> linarith)
    · have hX𝒯 := Finset.mem_filter.mp (hℒ_sub X.2)
      rcases hX𝒯.2 with ⟨_, heqL | heqU⟩
      · simp only [signedCutMatrix, rhsL, heqL, ↓reduceIte, le_rfl, and_self]
      · dsimp only [rhsL, signedCutMatrix]; split_ifs with hL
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
        have ⟨hlo, hhi⟩ := hz_box.1 a; dsimp only [l', u'] at hlo hhi
        have hzeq : (z a : ℝ) = xStar a := by
          rcases ha with h1 | h2 <;> (split_ifs at hlo hhi <;> linarith)
        simp [d, hzeq]
      · intro r hr
        have hr𝒯 : r.1 ∈ 𝒯 := Finset.mem_filter.mpr ⟨r.2, ⟨r.2, hr⟩⟩
        have hmem_span : row r.1 ∈ Submodule.span ℝ (row '' (ℒ : Set (Finset V))) := by
          rw [hℒ_span]; exact Submodule.subset_span ⟨r.1, hr𝒯, rfl⟩
        let φ : (A → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun v => ∑ a : A, v a * d a
            map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring }
        have hφ_ker : Submodule.span ℝ (row '' (ℒ : Set (Finset V))) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨X, hXℒ, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          have hzX := hz_box.2 ⟨X, hXℒ⟩; have hxX := hxStar_in_sub.2 ⟨X, hXℒ⟩
          have hz_eqX : ∑ a : A, (signedCut arc X a : ℝ) * (z a : ℝ) = (rhsL ⟨X, hXℒ⟩ : ℝ) :=
            le_antisymm hzX.2 hzX.1
          have hx_eqX : ∑ a : A, (signedCut arc X a : ℝ) * xStar a = (rhsL ⟨X, hXℒ⟩ : ℝ) :=
            le_antisymm hxX.2 hxX.1
          change ∑ a : A, (signedCut arc X a : ℝ) * ((z a : ℝ) - xStar a) = 0
          simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
        exact hφ_ker hmem_span
    funext a
    have ha := congrFun hd_zero a
    simp only [d, Pi.zero_apply] at ha; linarith
  exact ⟨z, hz_eq.symm ▸ hxStarP, fun x hx => by
    have hpt : ∀ a, (z a : ℝ) = xStar a := congrFun hz_eq
    simp_rw [hpt]; exact hxStar_min x hx⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.crossing_tight_boxPoly_exists_int_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossing_tight_boxPoly_exists_int_min

/-! ### 4.2 Exact Redundancy Lemma & Master Dominated-Core All-`k` Weighted Woodall Theorems -/

/-- Total arc capacity `w(δ⁺(U))` leaving a vertex subset `U`. -/
def cutCap {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (w : A → ℕ) (U : Finset V) : ℕ :=
  ∑ a ∈ dicut D U, w a

/-- Existence of a `k`-dijoin packing into arc capacities `w : A → ℕ`. -/
def HasDijoinPacking {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) : Prop :=
  ∃ J : Fin k → Finset A,
    (∀ i : Fin k, IsDijoin D (J i)) ∧
    ∀ a : A, (∑ i : Fin k, if a ∈ J i then 1 else 0) ≤ w a

/-- Finite family of all directed-cut shores of `D`. -/
noncomputable def dicutShores {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) : Finset (Finset V) :=
  open scoped Classical in Finset.univ.filter (IsDicutShore D)

private lemma mem_dicutShores {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {U : Finset V} :
    U ∈ dicutShores D ↔ IsDicutShore D U := by
  classical
  simp [dicutShores]

private lemma isDicutShore_inter {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {X Y : Finset V} (hX : IsDicutShore D X) (hY : IsDicutShore D Y)
    (hne : (X ∩ Y).Nonempty) : IsDicutShore D (X ∩ Y) := by
  refine ⟨hne, fun heq => hX.2.1 (Finset.eq_univ_of_forall fun v =>
    (Finset.mem_inter.mp (heq ▸ Finset.mem_univ v)).1), ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
  rcases mem_inArcs.mp ha with ⟨ht, hh⟩
  rcases Finset.mem_inter.mp hh with ⟨hhX, hhY⟩
  have htX : D.tail a ∈ X := by
    by_contra h; have haX : a ∈ inArcs D X := mem_inArcs.mpr ⟨h, hhX⟩
    rw [hX.2.2] at haX; exact Finset.notMem_empty a haX
  have htY : D.tail a ∈ Y := by
    by_contra h; have haY : a ∈ inArcs D Y := mem_inArcs.mpr ⟨h, hhY⟩
    rw [hY.2.2] at haY; exact Finset.notMem_empty a haY
  exact ht (Finset.mem_inter.mpr ⟨htX, htY⟩)

private lemma isDicutShore_union {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    {D : MultiDigraph V A} {X Y : Finset V} (hX : IsDicutShore D X) (hY : IsDicutShore D Y)
    (hnu : X ∪ Y ≠ Finset.univ) : IsDicutShore D (X ∪ Y) := by
  refine ⟨hX.1.mono Finset.subset_union_left, hnu, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
  rcases mem_inArcs.mp ha with ⟨ht, hh⟩
  rcases Finset.mem_union.mp hh with hhX | hhY
  · have htX : D.tail a ∈ X := by
      by_contra h; have haX : a ∈ inArcs D X := mem_inArcs.mpr ⟨h, hhX⟩
      rw [hX.2.2] at haX; exact Finset.notMem_empty a haX
    exact ht (Finset.mem_union_left Y htX)
  · have htY : D.tail a ∈ Y := by
      by_contra h; have haY : a ∈ inArcs D Y := mem_inArcs.mpr ⟨h, hhY⟩
      rw [hY.2.2] at haY; exact Finset.notMem_empty a haY
    exact ht (Finset.mem_union_right X htY)

private lemma cutCap_modularity {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (w : A → ℕ) {X Y : Finset V}
    (hX : IsDicutShore D X) (hY : IsDicutShore D Y) (hcross : Crosses X Y) :
    cutCap D w (X ∩ Y) + cutCap D w (X ∪ Y) = cutCap D w X + cutCap D w Y := by
  classical
  have hI := isDicutShore_inter hX hY hcross.1
  have hU := isDicutShore_union hX hY hcross.2.1
  have hZ : ∀ U : Finset V, inArcs D U = ∅ →
      (cutCap D w U : ℤ) = ∑ a : A, signedCut (fun b => (D.tail b, D.head b)) U a * (w a : ℤ) := by
    intro U hin
    simp_rw [signedCut_eq_dicut_of_inArcs_empty hin, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp [cutCap]
  have hsum : ((cutCap D w (X ∩ Y) + cutCap D w (X ∪ Y) : ℕ) : ℤ) =
      ((cutCap D w X + cutCap D w Y : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, hZ _ hI.2.2, hZ _ hU.2.2, hZ _ hX.2.2, hZ _ hY.2.2,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_mul, ← add_mul, signedCut_modularity]
  exact_mod_cast hsum

/-- **Exact Redundancy Lemma (`dicut_domination_peel_redundancy`):**
For any `0 ≤ x ≤ w` and any positive-arc cut domination `δ⁺_{A_+}(M) ⊆ δ⁺_{A_+}(U)`, BOTH the
lower peeling bound (`x(δ⁺(M)) ≤ x(δ⁺(U))`) and the upper peeling residual bound
(`(w - x)(δ⁺(M)) ≤ (w - x)(δ⁺(U))`) propagate automatically from `M` to `U`. -/
theorem dicut_domination_peel_redundancy {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (w : A → ℕ) (x : A → ℝ)
    (hx : ∀ a : A, 0 ≤ x a ∧ x a ≤ (w a : ℝ))
    {M U : Finset V}
    (hdom : (dicut D M).filter (fun a => 0 < w a) ⊆ (dicut D U).filter (fun a => 0 < w a)) :
    (∑ a ∈ dicut D M, x a ≤ ∑ a ∈ dicut D U, x a) ∧
    ((cutCap D w M : ℝ) - ∑ a ∈ dicut D M, x a ≤ (cutCap D w U : ℝ) - ∑ a ∈ dicut D U, x a) := by
  have hzero : ∀ a : A, w a = 0 → x a = 0 := fun a h0 => by
    have ⟨hlo, hhi⟩ := hx a; rw [h0, Nat.cast_zero] at hhi; linarith
  have hflt_x : ∀ S : Finset A, ∑ a ∈ S, x a = ∑ a ∈ S.filter (fun a => 0 < w a), x a := by
    intro S; rw [← Finset.sum_filter_add_sum_filter_not S (fun a => 0 < w a)]
    have h0 : ∑ a ∈ S.filter (fun a => ¬ 0 < w a), x a = 0 :=
      Finset.sum_eq_zero fun a ha => hzero a (Nat.eq_zero_of_not_pos (Finset.mem_filter.mp ha).2)
    linarith
  have hflt_rem : ∀ S : Finset A,
      ∑ a ∈ S, ((w a : ℝ) - x a) = ∑ a ∈ S.filter (fun a => 0 < w a), ((w a : ℝ) - x a) := by
    intro S; rw [← Finset.sum_filter_add_sum_filter_not S (fun a => 0 < w a)]
    have h0 : ∑ a ∈ S.filter (fun a => ¬ 0 < w a), ((w a : ℝ) - x a) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hw0 : w a = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp ha).2
        rw [hw0, Nat.cast_zero, hzero a hw0, sub_zero]
    linarith
  refine ⟨?_, ?_⟩
  · rw [hflt_x (dicut D M), hflt_x (dicut D U)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hdom fun a _ _ => (hx a).1
  · have hrew : ∀ W : Finset V, (cutCap D w W : ℝ) - ∑ a ∈ dicut D W, x a =
        ∑ a ∈ dicut D W, ((w a : ℝ) - x a) := fun W => by
      simp [cutCap, Finset.sum_sub_distrib]
    rw [hrew M, hrew U, hflt_rem (dicut D M), hflt_rem (dicut D U)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hdom fun a _ _ => by linarith [(hx a).2]

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.dicut_domination_peel_redundancy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dicut_domination_peel_redundancy

/-- **Theorem 2.3 (`woodall_all_k_of_dominated_tight_plus_uncrossed_nontight`):**
Master Dominated-Core All-`k` Weighted Woodall Theorem (ALL `k ≥ 1`, ALL capacities `w : A → ℕ`,
arbitrary rank `ρ ≥ 5`, outside Schrijver SSC):
if a subfamily `ℱ` of dicut shores dominates every dicut on positive-weight arcs, its tight core
`{M ∈ ℱ | w(δ⁺(M)) = k}` is crossing-closed, and its non-tight fringe `{M ∈ ℱ | w(δ⁺(M)) > k}`
crosses no element of `ℱ`, then `HasDijoinPacking D w k`. -/
theorem woodall_all_k_of_dominated_tight_plus_uncrossed_nontight {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) :
    ∀ (k : ℕ) (w : A → ℕ), 1 ≤ k →
      (∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U) →
      ∀ (ℱ : Finset (Finset V)), (∀ M ∈ ℱ, IsDicutShore D M) →
      (∀ U : Finset V, IsDicutShore D U → ∃ M ∈ ℱ,
        (dicut D M).filter (fun a => 0 < w a) ⊆ (dicut D U).filter (fun a => 0 < w a)) →
      (∀ X ∈ ℱ, ∀ Y ∈ ℱ, cutCap D w X = k → cutCap D w Y = k → Crosses X Y →
        (X ∩ Y ∈ ℱ ∧ cutCap D w (X ∩ Y) = k) ∧ (X ∪ Y ∈ ℱ ∧ cutCap D w (X ∪ Y) = k)) →
      (∀ X ∈ ℱ, k < cutCap D w X → ∀ Y ∈ ℱ, ¬ Crosses X Y) →
      HasDijoinPacking D w k := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ m ih =>
    intro w _ hcap ℱ hℱ_sub hdom ht_cross hnt_uncross
    by_cases hm0 : m = 0
    · subst hm0
      let J : Finset A := Finset.univ.filter fun a => 0 < w a
      refine ⟨fun _ => J, fun _ U hU => ?_, fun a => ?_⟩
      · have hpos : 0 < ∑ a ∈ dicut D U, w a := hcap U hU
        obtain ⟨a, ha, hwpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        exact ⟨a, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, Nat.pos_of_ne_zero hwpos⟩, ha⟩⟩
      · change (∑ _ : Fin 1, if a ∈ J then 1 else 0) ≤ w a
        rw [Fin.sum_univ_one]
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> omega
    · -- Truncate capacities to `w₀(a) := min (w a) (m + 1)`.
      let w₀ : A → ℕ := fun a => min (w a) (m + 1)
      have hw₀_le : ∀ a : A, w₀ a ≤ w a := fun a => Nat.min_le_left _ _
      have hw₀_le_k : ∀ a : A, w₀ a ≤ m + 1 := fun a => Nat.min_le_right _ _
      have hw₀_pos_iff : ∀ a : A, 0 < w₀ a ↔ 0 < w a := fun a => by
        dsimp only [w₀]; omega
      have hcap₀ : ∀ U : Finset V, IsDicutShore D U → m + 1 ≤ cutCap D w₀ U := fun U hU => by
        by_cases hbig : ∃ a ∈ dicut D U, m + 1 ≤ w a
        · obtain ⟨a, ha, hwa⟩ := hbig
          have h1 : w₀ a ≤ ∑ b ∈ dicut D U, w₀ b :=
            Finset.single_le_sum (f := w₀) (fun _ _ => Nat.zero_le _) ha
          have hwa0 : w₀ a = m + 1 := Nat.min_eq_right hwa
          change m + 1 ≤ ∑ b ∈ dicut D U, w₀ b; omega
        · push Not at hbig
          have heq : cutCap D w₀ U = cutCap D w U := Finset.sum_congr rfl fun a ha =>
            Nat.min_eq_left (le_of_lt (hbig a ha))
          rw [heq]; exact hcap U hU
      have htight_eq₀ : ∀ U : Finset V, cutCap D w U = m + 1 → cutCap D w₀ U = m + 1 := by
        intro U hU
        have heq : cutCap D w₀ U = cutCap D w U := Finset.sum_congr rfl fun a ha => by
          have hle : w a ≤ cutCap D w U :=
            Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) ha
          exact Nat.min_eq_left (by omega)
        omega
      have hcap₀_le : ∀ U : Finset V, cutCap D w₀ U ≤ cutCap D w U := fun U =>
        Finset.sum_le_sum fun a _ => hw₀_le a
      have hdom₀ : ∀ U : Finset V, IsDicutShore D U → ∃ M ∈ ℱ,
          (dicut D M).filter (fun a => 0 < w₀ a) ⊆ (dicut D U).filter (fun a => 0 < w₀ a) := by
        intro U hU; obtain ⟨M, hM, hsub⟩ := hdom U hU
        refine ⟨M, hM, fun a ha => ?_⟩
        rcases Finset.mem_filter.mp ha with ⟨haM, hpos⟩
        have haU := hsub (Finset.mem_filter.mpr ⟨haM, (hw₀_pos_iff a).mp hpos⟩)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haU).1, hpos⟩
      have hnt₀ : ∀ X ∈ ℱ, m + 1 < cutCap D w₀ X → ∀ Y ∈ ℱ, ¬ Crosses X Y :=
        fun X hX hgt Y hY => hnt_uncross X hX (lt_of_lt_of_le hgt (hcap₀_le X)) Y hY
      have ht₀ : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, cutCap D w₀ X = m + 1 → cutCap D w₀ Y = m + 1 →
          Crosses X Y →
          (X ∩ Y ∈ ℱ ∧ cutCap D w₀ (X ∩ Y) = m + 1) ∧
          (X ∪ Y ∈ ℱ ∧ cutCap D w₀ (X ∪ Y) = m + 1) := by
        intro X hX Y hY _ _ hcross
        have hXeq : cutCap D w X = m + 1 := by
          have hge := hcap X (hℱ_sub X hX)
          by_contra hne
          exact hnt_uncross X hX (by omega) Y hY hcross
        have hYeq : cutCap D w Y = m + 1 := by
          have hge := hcap Y (hℱ_sub Y hY)
          by_contra hne
          exact hnt_uncross Y hY (by omega) X hX (crosses_symm hcross)
        obtain ⟨⟨hI, hIeq⟩, ⟨hU, hUeq⟩⟩ := ht_cross X hX Y hY hXeq hYeq hcross
        exact ⟨⟨hI, htight_eq₀ _ hIeq⟩, ⟨hU, htight_eq₀ _ hUeq⟩⟩
      -- Peeling `BoxPoly` on `ℱ`: `0 ≤ x a ≤ min (w₀ a) 1`, `1 ≤ x(δ⁺(M)) ≤ w₀(δ⁺(M)) - m`.
      let arc : A → V × V := fun a => (D.tail a, D.head a)
      let uBox : A → ℤ := fun a => (min (w₀ a) 1 : ℕ)
      let L : {M : Finset V // M ∈ ℱ} → ℤ := fun _ => 1
      let Uhi : {M : Finset V // M ∈ ℱ} → ℤ := fun M => (cutCap D w₀ M.1 : ℤ) - (m : ℤ)
      have hcut_eq : ∀ (M : {M : Finset V // M ∈ ℱ}) (x : A → ℝ),
          ∑ a : A, (signedCutMatrix ℱ arc M a : ℝ) * x a = ∑ a ∈ dicut D M.1, x a := by
        intro M x
        calc ∑ a : A, (signedCutMatrix ℱ arc M a : ℝ) * x a
            = ∑ a : A, if a ∈ dicut D M.1 then x a else 0 :=
              Finset.sum_congr rfl fun a _ => by
                dsimp only [signedCutMatrix, arc]
                rw [signedCut_eq_dicut_of_inArcs_empty (hℱ_sub M.1 M.2).2.2 a]
                split_ifs <;> simp
          _ = ∑ a ∈ dicut D M.1, x a := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hne : (BoxPoly (signedCutMatrix ℱ arc) (fun _ => 0) uBox L Uhi).Nonempty := by
        let xStar : A → ℝ := fun a => (w₀ a : ℝ) / ((m + 1 : ℕ) : ℝ)
        have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        refine ⟨xStar, fun a => ⟨by simp only [Int.cast_zero]; dsimp only [xStar]; positivity, ?_⟩,
          fun M => ?_⟩
        · dsimp only [xStar, uBox]
          by_cases hw0 : w₀ a = 0
          · simp [hw0]
          · have h1 : min (w₀ a) 1 = 1 := Nat.min_eq_right (by omega)
            rw [h1, Nat.cast_one, Int.cast_one, div_le_one hden]
            exact_mod_cast hw₀_le_k a
        · rw [hcut_eq M xStar]
          have hsum : ∑ a ∈ dicut D M.1, xStar a = (cutCap D w₀ M.1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            simp [xStar, cutCap, div_eq_mul_inv, ← Finset.sum_mul]
          rw [hsum]
          have hc_R : ((m + 1 : ℕ) : ℝ) ≤ (cutCap D w₀ M.1 : ℝ) := by
            exact_mod_cast hcap₀ M.1 (hℱ_sub M.1 M.2)
          refine ⟨?_, ?_⟩
          · rw [show (L M : ℝ) = 1 from by simp [L], one_le_div hden]; exact hc_R
          · rw [div_le_iff₀ hden]
            have hU_cast : (Uhi M : ℝ) = (cutCap D w₀ M.1 : ℝ) - (m : ℝ) := by simp [Uhi]
            have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hU_cast, hm_cast]; have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
      -- Crossing-tight uncrossing: any crossing tight pair MUST lie in the tight core!
      have htight_cross : open scoped Classical in
          ∀ x ∈ BoxPoly (signedCutMatrix ℱ arc) (fun _ => 0) uBox L Uhi,
            IsCrossingFamily (ℱ.filter fun X =>
              ∃ hX : X ∈ ℱ,
                (∑ a : A, (signedCut arc X a : ℝ) * x a = (L ⟨X, hX⟩ : ℝ)) ∨
                (∑ a : A, (signedCut arc X a : ℝ) * x a = (Uhi ⟨X, hX⟩ : ℝ))) := by
        intro x hxP X hX Y hY hcross
        have hXℱ : X ∈ ℱ := (Finset.mem_filter.mp hX).1
        have hYℱ : Y ∈ ℱ := (Finset.mem_filter.mp hY).1
        have hXeq : cutCap D w₀ X = m + 1 := by
          have hge := hcap₀ X (hℱ_sub X hXℱ)
          by_contra hne; exact hnt₀ X hXℱ (by omega) Y hYℱ hcross
        have hYeq : cutCap D w₀ Y = m + 1 := by
          have hge := hcap₀ Y (hℱ_sub Y hYℱ)
          by_contra hne; exact hnt₀ Y hYℱ (by omega) X hXℱ (crosses_symm hcross)
        obtain ⟨⟨hIℱ, hIeq⟩, ⟨hUℱ, hUeq⟩⟩ := ht₀ X hXℱ Y hYℱ hXeq hYeq hcross
        have htight_of_cap : ∀ (Z : Finset V) (hZℱ : Z ∈ ℱ), cutCap D w₀ Z = m + 1 →
            Z ∈ ℱ.filter fun W => ∃ hW : W ∈ ℱ,
              (∑ a : A, (signedCut arc W a : ℝ) * x a = (L ⟨W, hW⟩ : ℝ)) ∨
              (∑ a : A, (signedCut arc W a : ℝ) * x a = (Uhi ⟨W, hW⟩ : ℝ)) := by
          intro Z hZℱ hZeq
          have hZbox := hxP.2 ⟨Z, hZℱ⟩
          have hL1 : (L ⟨Z, hZℱ⟩ : ℝ) = 1 := by simp [L]
          have hU1 : (Uhi ⟨Z, hZℱ⟩ : ℝ) = 1 := by
            simp only [Uhi, hZeq, Int.cast_sub, Int.cast_natCast]; push_cast; ring
          have heq1 : ∑ a : A, (signedCut arc Z a : ℝ) * x a = (L ⟨Z, hZℱ⟩ : ℝ) := by
            have h1 := hZbox.1; have h2 := hZbox.2
            change (L ⟨Z, hZℱ⟩ : ℝ) ≤ ∑ a : A, (signedCut arc Z a : ℝ) * x a at h1
            change ∑ a : A, (signedCut arc Z a : ℝ) * x a ≤ (Uhi ⟨Z, hZℱ⟩ : ℝ) at h2
            linarith
          exact Finset.mem_filter.mpr ⟨hZℱ, ⟨hZℱ, Or.inl heq1⟩⟩
        exact ⟨htight_of_cap (X ∩ Y) hIℱ hIeq, htight_of_cap (X ∪ Y) hUℱ hUeq⟩
      obtain ⟨z, hzP, _⟩ := crossing_tight_boxPoly_exists_int_min ℱ arc
        (fun _ => 0) uBox L Uhi (fun _ => 0) hne htight_cross
      have hz01 : ∀ a : A, (z a = 0 ∨ z a = 1) ∧ (z a = 1 → 0 < w₀ a) := fun a => by
        have hlo : (0 : ℝ) ≤ (z a : ℝ) := by simpa using (hzP.1 a).1
        have hhi : (z a : ℝ) ≤ (uBox a : ℝ) := (hzP.1 a).2
        have hloZ : 0 ≤ z a := by exact_mod_cast hlo
        have hhiZ : z a ≤ uBox a := by exact_mod_cast hhi
        dsimp only [uBox] at hhiZ
        refine ⟨by omega, fun h1 => by omega⟩
      let J₁ : Finset A := Finset.univ.filter fun a => z a = 1
      let w' : A → ℕ := fun a => w₀ a - if a ∈ J₁ then 1 else 0
      have hJ₁_sum : ∀ S : Finset A, ∑ a ∈ S, (z a : ℝ) = ((J₁ ∩ S).card : ℝ) := fun S => by
        have h1 : ∀ a ∈ S, (z a : ℝ) = if a ∈ J₁ then (1 : ℝ) else 0 := fun a _ => by
          simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases (hz01 a).1 with h | h <;> simp [h]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast congrArg Finset.card
          (show S.filter (fun a => a ∈ J₁) = J₁ ∩ S by
            ext a; simp [Finset.mem_filter, Finset.mem_inter, and_comm])
      have hJ₁_bounds : ∀ M ∈ ℱ,
          1 ≤ (J₁ ∩ dicut D M).card ∧ (J₁ ∩ dicut D M).card + m ≤ cutCap D w₀ M := by
        intro M hM
        have hrow := hzP.2 ⟨M, hM⟩
        rw [hcut_eq ⟨M, hM⟩, hJ₁_sum] at hrow
        have h1 : (1 : ℝ) ≤ ((J₁ ∩ dicut D M).card : ℝ) := by simpa [L] using hrow.1
        have h2 : ((J₁ ∩ dicut D M).card : ℝ) ≤ (cutCap D w₀ M : ℝ) - (m : ℝ) := by
          simpa [Uhi] using hrow.2
        have h1N : 1 ≤ (J₁ ∩ dicut D M).card := by exact_mod_cast h1
        have h2N : (J₁ ∩ dicut D M).card + m ≤ cutCap D w₀ M := by
          have : (((J₁ ∩ dicut D M).card + m : ℕ) : ℝ) ≤ (cutCap D w₀ M : ℝ) := by
            rw [Nat.cast_add]; linarith
          exact_mod_cast this
        exact ⟨h1N, h2N⟩
      have hJ₁_dj : IsDijoin D J₁ := fun U hU => by
        obtain ⟨M, hMℱ, hsub⟩ := hdom₀ U hU
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hJ₁_bounds M hMℱ).1)
        rcases Finset.mem_inter.mp ha with ⟨haJ₁, haM⟩
        have hwpos : 0 < w₀ a := (hz01 a).2 (Finset.mem_filter.mp haJ₁).2
        have haU := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨haM, hwpos⟩))).1
        exact ⟨a, Finset.mem_inter.mpr ⟨haJ₁, haU⟩⟩
      have hcut_w' : ∀ U : Finset V, cutCap D w' U + (J₁ ∩ dicut D U).card = cutCap D w₀ U := by
        intro U
        have hcard : (J₁ ∩ dicut D U).card = ∑ a ∈ dicut D U, if a ∈ J₁ then 1 else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext a; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
        rw [hcard, cutCap, cutCap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [w']
        by_cases ha : a ∈ J₁
        · have hpos : 0 < w₀ a := (hz01 a).2 (Finset.mem_filter.mp ha).2
          simp only [ha, ↓reduceIte]; omega
        · simp [ha]
      have hdom' : ∀ U : Finset V, IsDicutShore D U → ∃ M ∈ ℱ,
          (dicut D M).filter (fun a => 0 < w' a) ⊆ (dicut D U).filter (fun a => 0 < w' a) := by
        intro U hU; obtain ⟨M, hMℱ, hsub⟩ := hdom₀ U hU
        refine ⟨M, hMℱ, fun a ha => ?_⟩
        rcases Finset.mem_filter.mp ha with ⟨haM, hpos'⟩
        have hpos₀ : 0 < w₀ a := by dsimp only [w'] at hpos'; omega
        have haU := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨haM, hpos₀⟩))).1
        exact Finset.mem_filter.mpr ⟨haU, hpos'⟩
      have hcap' : ∀ U : Finset V, IsDicutShore D U → m ≤ cutCap D w' U := by
        intro U hU; obtain ⟨M, hMℱ, hsub⟩ := hdom₀ U hU
        have hz_boxR : ∀ a : A, 0 ≤ (z a : ℝ) ∧ (z a : ℝ) ≤ (w₀ a : ℝ) := fun a => by
          rcases (hz01 a).1 with h0 | h1
          · rw [h0]; simp
          · have hpos : 0 < w₀ a := (hz01 a).2 h1
            rw [h1]; exact ⟨by norm_num, by exact_mod_cast hpos⟩
        have hred := (dicut_domination_peel_redundancy D w₀ (fun a => (z a : ℝ)) hz_boxR hsub).2
        rw [hJ₁_sum (dicut D M), hJ₁_sum (dicut D U)] at hred
        have hM_le := hcut_w' M
        have hU_le := hcut_w' U
        have hMm := (hJ₁_bounds M hMℱ).2
        have hU_R : (m : ℝ) ≤ (cutCap D w' U : ℝ) := by
          have h1 : (cutCap D w' M : ℝ) = (cutCap D w₀ M : ℝ) - ((J₁ ∩ dicut D M).card : ℝ) := by
            have : ((cutCap D w' M + (J₁ ∩ dicut D M).card : ℕ) : ℝ) = (cutCap D w₀ M : ℝ) := by
              exact_mod_cast hM_le
            rw [Nat.cast_add] at this; linarith
          have h2 : (cutCap D w' U : ℝ) = (cutCap D w₀ U : ℝ) - ((J₁ ∩ dicut D U).card : ℝ) := by
            have : ((cutCap D w' U + (J₁ ∩ dicut D U).card : ℕ) : ℝ) = (cutCap D w₀ U : ℝ) := by
              exact_mod_cast hU_le
            rw [Nat.cast_add] at this; linarith
          have h3 : (m : ℝ) ≤ (cutCap D w' M : ℝ) :=
            by exact_mod_cast (show m ≤ cutCap D w' M by omega)
          linarith
        exact_mod_cast hU_R
      have htight_drop : ∀ M ∈ ℱ, cutCap D w₀ M = m + 1 → cutCap D w' M = m := by
        intro M hM hMeq
        have ⟨h1, h2⟩ := hJ₁_bounds M hM
        have hc := hcut_w' M
        omega
      have hnt' : ∀ X ∈ ℱ, m < cutCap D w' X → ∀ Y ∈ ℱ, ¬ Crosses X Y := by
        intro X hX hgt Y hY
        have hXgt₀ : m + 1 < cutCap D w₀ X := by
          have hge := hcap₀ X (hℱ_sub X hX)
          by_contra hle
          have heq : cutCap D w₀ X = m + 1 := by omega
          have := htight_drop X hX heq
          omega
        exact hnt₀ X hX hXgt₀ Y hY
      have ht' : ∀ X ∈ ℱ, ∀ Y ∈ ℱ, cutCap D w' X = m → cutCap D w' Y = m → Crosses X Y →
          (X ∩ Y ∈ ℱ ∧ cutCap D w' (X ∩ Y) = m) ∧ (X ∪ Y ∈ ℱ ∧ cutCap D w' (X ∪ Y) = m) := by
        intro X hX Y hY _ _ hcross
        have hX₀ : cutCap D w₀ X = m + 1 := by
          have hge := hcap₀ X (hℱ_sub X hX)
          by_contra hne; exact hnt₀ X hX (by omega) Y hY hcross
        have hY₀ : cutCap D w₀ Y = m + 1 := by
          have hge := hcap₀ Y (hℱ_sub Y hY)
          by_contra hne; exact hnt₀ Y hY (by omega) X hX (crosses_symm hcross)
        obtain ⟨⟨hI, hI₀⟩, ⟨hU, hU₀⟩⟩ := ht₀ X hX Y hY hX₀ hY₀ hcross
        exact ⟨⟨hI, htight_drop _ hI hI₀⟩, ⟨hU, htight_drop _ hU hU₀⟩⟩
      obtain ⟨J', hJ'_dj, hJ'_load⟩ :=
        ih w' (by omega) hcap' ℱ hℱ_sub hdom' ht' hnt'
      refine ⟨Fin.cases J₁ J', fun i => ?_, fun a => ?_⟩
      · refine Fin.cases hJ₁_dj hJ'_dj i
      · rw [Fin.sum_univ_succ]
        have h0 : (Fin.cases J₁ J' : Fin (m + 1) → Finset A) 0 = J₁ := rfl
        have hs : ∀ i : Fin m, (Fin.cases J₁ J' : Fin (m + 1) → Finset A) i.succ = J' i :=
          fun _ => rfl
        simp_rw [h0, hs]
        have hload' := hJ'_load a
        have hle := hw₀_le a
        dsimp only [w'] at hload'
        by_cases ha : a ∈ J₁
        · have hpos : 0 < w₀ a := (hz01 a).2 (Finset.mem_filter.mp ha).2
          simp only [ha, ↓reduceIte] at hload' ⊢; omega
        · simp only [ha, ↓reduceIte] at hload' ⊢; omega

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.woodall_all_k_of_dominated_tight_plus_uncrossed_nontight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms woodall_all_k_of_dominated_tight_plus_uncrossed_nontight

/-- **Corollary 2.2 (`woodall_all_k_of_tight_dominated_dicuts`):**
If every directed cut is dominated on positive-weight arcs by a tight directed cut (`w(δ⁺(M)) = k`),
then `HasDijoinPacking D w k` holds for ALL `k ≥ 1` with arbitrary crossing tight cuts. -/
theorem woodall_all_k_of_tight_dominated_dicuts {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hcap : ∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U)
    (htdom : ∀ U : Finset V, IsDicutShore D U →
      ∃ M : Finset V, IsDicutShore D M ∧ cutCap D w M = k ∧
        (dicut D M).filter (fun a => 0 < w a) ⊆ (dicut D U).filter (fun a => 0 < w a)) :
    HasDijoinPacking D w k := by
  let ℱ : Finset (Finset V) := (dicutShores D).filter fun M => cutCap D w M = k
  refine woodall_all_k_of_dominated_tight_plus_uncrossed_nontight D k w hk hcap ℱ ?_ ?_ ?_ ?_
  · intro M hM; exact mem_dicutShores.mp (Finset.mem_filter.mp hM).1
  · intro U hU; obtain ⟨M, hM, hMk, hsub⟩ := htdom U hU
    exact ⟨M, Finset.mem_filter.mpr ⟨mem_dicutShores.mpr hM, hMk⟩, hsub⟩
  · intro X hX Y hY hXk hYk hcross
    have hXs : IsDicutShore D X := mem_dicutShores.mp (Finset.mem_filter.mp hX).1
    have hYs : IsDicutShore D Y := mem_dicutShores.mp (Finset.mem_filter.mp hY).1
    have hIs := isDicutShore_inter hXs hYs hcross.1
    have hUs := isDicutShore_union hXs hYs hcross.2.1
    have hmod := cutCap_modularity D w hXs hYs hcross
    have hIge := hcap _ hIs
    have hUge := hcap _ hUs
    have hIk : cutCap D w (X ∩ Y) = k := by omega
    have hUk : cutCap D w (X ∪ Y) = k := by omega
    exact ⟨⟨Finset.mem_filter.mpr ⟨mem_dicutShores.mpr hIs, hIk⟩, hIk⟩,
           ⟨Finset.mem_filter.mpr ⟨mem_dicutShores.mpr hUs, hUk⟩, hUk⟩⟩
  · intro X hX hgt
    have hXk : cutCap D w X = k := (Finset.mem_filter.mp hX).2
    omega

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.woodall_all_k_of_tight_dominated_dicuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms woodall_all_k_of_tight_dominated_dicuts

private lemma not_crosses_of_card_one_or_compl_one {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} (h : X.card = 1 ∨ Xᶜ.card = 1) : ¬ Crosses X Y := by
  rw [not_crosses_iff]
  rcases h with h1 | hc1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    by_cases hx : x ∈ Y
    · exact Or.inl (Finset.singleton_subset_iff.mpr hx)
    · exact Or.inr (Or.inr (Or.inl (Finset.disjoint_singleton_left.mpr hx)))
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    have hmem : ∀ v : V, v ∈ X ↔ v ≠ x := fun v => by
      have h1 : v ∈ Xᶜ ↔ v = x := by rw [hx, Finset.mem_singleton]
      rw [Finset.mem_compl] at h1; tauto
    by_cases hxY : x ∈ Y
    · refine Or.inr (Or.inr (Or.inr ?_))
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hvx : v = x
      · exact Or.inr (hvx ▸ hxY)
      · exact Or.inl ((hmem v).mpr hvx)
    · refine Or.inr (Or.inl fun v hv => (hmem v).mpr fun hvx => hxY (hvx ▸ hv))

/-- **Corollary 2.3A (`woodall_all_k_of_singleton_cosingleton_nontight_min`):**
Breaks strictly past Rank 4 (`ρ ≥ 5`) AND outside Schrijver (1982) source–sink connectedness for
ALL `k ≥ 1`: if every directed cut is dominated either by a tight dicut (`w(δ⁺(M)) = k`) or by a
singleton/co-singleton dicut (`|M| = 1 ∨ |Mᶜ| = 1`), then `HasDijoinPacking D w k`. -/
theorem woodall_all_k_of_singleton_cosingleton_nontight_min {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hcap : ∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U)
    (hmin : ∀ U : Finset V, IsDicutShore D U →
      (∃ M : Finset V, IsDicutShore D M ∧ cutCap D w M = k ∧
        (dicut D M).filter (fun a => 0 < w a) ⊆ (dicut D U).filter (fun a => 0 < w a)) ∨
      (∃ M : Finset V, IsDicutShore D M ∧ (M.card = 1 ∨ Mᶜ.card = 1) ∧
        (dicut D M).filter (fun a => 0 < w a) ⊆ (dicut D U).filter (fun a => 0 < w a))) :
    HasDijoinPacking D w k := by
  let ℱ : Finset (Finset V) :=
    (dicutShores D).filter fun M => cutCap D w M = k ∨ M.card = 1 ∨ Mᶜ.card = 1
  refine woodall_all_k_of_dominated_tight_plus_uncrossed_nontight D k w hk hcap ℱ ?_ ?_ ?_ ?_
  · intro M hM; exact mem_dicutShores.mp (Finset.mem_filter.mp hM).1
  · intro U hU
    rcases hmin U hU with ⟨M, hM, hMk, hsub⟩ | ⟨M, hM, hMsc, hsub⟩
    · exact ⟨M, Finset.mem_filter.mpr ⟨mem_dicutShores.mpr hM, Or.inl hMk⟩, hsub⟩
    · exact ⟨M, Finset.mem_filter.mpr ⟨mem_dicutShores.mpr hM, Or.inr hMsc⟩, hsub⟩
  · intro X hX Y hY hXk hYk hcross
    have hXs : IsDicutShore D X := mem_dicutShores.mp (Finset.mem_filter.mp hX).1
    have hYs : IsDicutShore D Y := mem_dicutShores.mp (Finset.mem_filter.mp hY).1
    have hIs := isDicutShore_inter hXs hYs hcross.1
    have hUs := isDicutShore_union hXs hYs hcross.2.1
    have hmod := cutCap_modularity D w hXs hYs hcross
    have hIge := hcap _ hIs
    have hUge := hcap _ hUs
    have hIk : cutCap D w (X ∩ Y) = k := by omega
    have hUk : cutCap D w (X ∪ Y) = k := by omega
    exact ⟨⟨Finset.mem_filter.mpr ⟨mem_dicutShores.mpr hIs, Or.inl hIk⟩, hIk⟩,
           ⟨Finset.mem_filter.mpr ⟨mem_dicutShores.mpr hUs, Or.inl hUk⟩, hUk⟩⟩
  · intro X hX hgt Y _
    have hdisj := (Finset.mem_filter.mp hX).2
    have hsc : X.card = 1 ∨ Xᶜ.card = 1 := hdisj.resolve_left (by omega)
    exact not_crosses_of_card_one_or_compl_one hsc

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.woodall_all_k_of_singleton_cosingleton_nontight_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms woodall_all_k_of_singleton_cosingleton_nontight_min

/-- **Corollary 2.3B (`woodall_all_k_of_crossFree_dominating_basis`):**
Any multidigraph whose dicuts are dominated on positive-weight arcs by a cross-free subfamily `ℱ`
admits a `k`-dijoin packing for ALL `k ≥ 1`. -/
theorem woodall_all_k_of_crossFree_dominating_basis {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hcap : ∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U)
    (ℱ : Finset (Finset V)) (hℱ_sub : ∀ M ∈ ℱ, IsDicutShore D M)
    (hℱ_cf : IsCrossFree ℱ)
    (hdom : ∀ U : Finset V, IsDicutShore D U → ∃ M ∈ ℱ,
      (dicut D M).filter (fun a => 0 < w a) ⊆ (dicut D U).filter (fun a => 0 < w a)) :
    HasDijoinPacking D w k :=
  woodall_all_k_of_dominated_tight_plus_uncrossed_nontight D k w hk hcap ℱ hℱ_sub hdom
    (fun X hX Y hY _ _ hc => ((isCrossFree_iff_no_crossing ℱ).mp hℱ_cf X hX Y hY hc).elim)
    (fun X hX _ Y hY => (isCrossFree_iff_no_crossing ℱ).mp hℱ_cf X hX Y hY)

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.woodall_all_k_of_crossFree_dominating_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms woodall_all_k_of_crossFree_dominating_basis

/-! ### 4.3 Two-Intersecting Supermodular `k`-Splitting & Non-TU All-`k` Woodall (`Thm 2.4`) -/

/-- An intersecting family of subsets of `E`: nonempty sets closed under `∩` and `∪` of
intersecting pairs. -/
def IsIntersectingFamily {E : Type*} [DecidableEq E] (ℱ : Finset (Finset E)) : Prop :=
  (∀ X ∈ ℱ, X.Nonempty) ∧
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty → A ∩ B ∈ ℱ ∧ A ∪ B ∈ ℱ

/-- Two pairwise-disjoint families of sets of size `≥ k` admit an exact `k`-splitting via
bipartite Ghouila-Houri TU (`ε = +1` on `K₁`, `ε = -1` on `K₂`). -/
private lemma two_disjoint_families_k_splitting {E : Type*} [Finite E] :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (K₁ K₂ : Finset (Finset E)),
        (K₁ : Set (Finset E)).PairwiseDisjoint id →
        (K₂ : Set (Finset E)).PairwiseDisjoint id →
        (∀ M ∈ K₁, k ≤ M.card) → (∀ M ∈ K₂, k ≤ M.card) →
        ∃ col : E → Fin k,
          (∀ M ∈ K₁, ∀ j : Fin k, ∃ e ∈ M, col e = j) ∧
          (∀ M ∈ K₂, ∀ j : Fin k, ∃ e ∈ M, col e = j) := by
  classical
  let _instFE : Fintype E := Fintype.ofFinite E
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro _ K₁ K₂ hD₁ hD₂ hc₁ hc₂
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨fun _ => 0, fun M hM j => ?_, fun M hM j => ?_⟩
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hc₁ M hM))
        exact ⟨e, he, Fin.ext (by omega)⟩
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hc₂ M hM))
        exact ⟨e, he, Fin.ext (by omega)⟩
    · let R := {M : Finset E // M ∈ K₁} ⊕ {M : Finset E // M ∈ K₂}
      let rowSet : R → Finset E
        | Sum.inl M => M.1
        | Sum.inr M => M.1
      let A : Matrix R E ℤ := fun r e => if e ∈ rowSet r then 1 else 0
      have hTU : IsTotallyUnimodular A := by
        apply isTotallyUnimodular_of_equitableRowSigning
        intro S _
        let ε : R → ℤ := fun
          | Sum.inl _ => 1
          | Sum.inr _ => -1
        refine ⟨ε, fun r _ => by cases r <;> simp [ε], fun e => ?_⟩
        let S₁ := S.filter fun r => match r with | Sum.inl _ => True | Sum.inr _ => False
        let S₂ := S.filter fun r => match r with | Sum.inl _ => False | Sum.inr _ => True
        have hpart : S = S₁ ∪ S₂ := by
          ext r; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
          cases r <;> simp
        have hdisjS : Disjoint S₁ S₂ :=
          Finset.disjoint_filter.mpr fun r _ h1 h2 => by cases r <;> simp at h1 h2
        have hsum1 : ∑ r ∈ S₁, ε r * A r e =
            ((S₁.filter fun r => e ∈ rowSet r).card : ℤ) := by
          have hrew : ∀ r ∈ S₁, ε r * A r e = if e ∈ rowSet r then (1 : ℤ) else 0 := fun r hr => by
            cases r with
            | inl _ => simp [ε, A]
            | inr _ => exfalso; exact (Finset.mem_filter.mp hr).2
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            mul_one]
        have hsum2 : ∑ r ∈ S₂, ε r * A r e =
            -((S₂.filter fun r => e ∈ rowSet r).card : ℤ) := by
          have hrew : ∀ r ∈ S₂, ε r * A r e = if e ∈ rowSet r then (-1 : ℤ) else 0 := fun r hr => by
            cases r with
            | inl _ => exfalso; exact (Finset.mem_filter.mp hr).2
            | inr _ => simp [ε, A]
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
        have hc1_le : (S₁.filter fun r => e ∈ rowSet r).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
          rcases Finset.mem_filter.mp hr₁ with ⟨hr₁S, he₁⟩
          rcases Finset.mem_filter.mp hr₂ with ⟨hr₂S, he₂⟩
          cases r₁ with
          | inr _ => exfalso; exact (Finset.mem_filter.mp hr₁S).2
          | inl M₁ =>
            cases r₂ with
            | inr _ => exfalso; exact (Finset.mem_filter.mp hr₂S).2
            | inl M₂ =>
              by_contra hne
              have hneM : M₁.1 ≠ M₂.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
              exact Finset.disjoint_left.mp (hD₁ M₁.2 M₂.2 hneM) he₁ he₂
        have hc2_le : (S₂.filter fun r => e ∈ rowSet r).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
          rcases Finset.mem_filter.mp hr₁ with ⟨hr₁S, he₁⟩
          rcases Finset.mem_filter.mp hr₂ with ⟨hr₂S, he₂⟩
          cases r₁ with
          | inl _ => exfalso; exact (Finset.mem_filter.mp hr₁S).2
          | inr M₁ =>
            cases r₂ with
            | inl _ => exfalso; exact (Finset.mem_filter.mp hr₂S).2
            | inr M₂ =>
              by_contra hne
              have hneM : M₁.1 ≠ M₂.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
              exact Finset.disjoint_left.mp (hD₂ M₁.2 M₂.2 hneM) he₁ he₂
        rw [hpart, Finset.sum_union hdisjS, hsum1, hsum2, mem_pm_one_zero_iff]
        omega
      let L : R → ℤ := fun _ => 1
      let U : R → ℤ := fun r => ((rowSet r).card : ℤ) - (m : ℤ)
      have hrow_sum : ∀ (r : R) (x : E → ℝ),
          ∑ e : E, (A r e : ℝ) * x e = ∑ e ∈ rowSet r, x e := fun r x => by
        calc ∑ e : E, (A r e : ℝ) * x e
            = ∑ e : E, if e ∈ rowSet r then x e else 0 :=
              Finset.sum_congr rfl fun e _ => by dsimp only [A]; split_ifs <;> simp
          _ = ∑ e ∈ rowSet r, x e := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hne : (BoxPoly A (fun _ => 0) (fun _ => 1) L U).Nonempty := by
        let xStar : E → ℝ := fun _ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
        have hden : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        refine ⟨xStar, fun _ => ⟨by simp only [Int.cast_zero]; dsimp only [xStar]; positivity, ?_⟩,
          fun r => ?_⟩
        · dsimp only [xStar]; rw [Int.cast_one, div_le_one hden]
          exact_mod_cast Nat.succ_pos m
        · rw [hrow_sum]
          have hcard : m + 1 ≤ (rowSet r).card := by
            cases r with
            | inl M => exact hc₁ M.1 M.2
            | inr M => exact hc₂ M.1 M.2
          have hcardR : ((m + 1 : ℕ) : ℝ) ≤ ((rowSet r).card : ℝ) := by exact_mod_cast hcard
          have hsum : ∑ _e ∈ rowSet r, xStar _e = ((rowSet r).card : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            simp [xStar, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          rw [hsum]
          refine ⟨?_, ?_⟩
          · rw [show (L r : ℝ) = 1 from by simp [L], one_le_div hden]; exact hcardR
          · rw [div_le_iff₀ hden]
            have hU_R : (U r : ℝ) = ((rowSet r).card : ℝ) - (m : ℝ) := by simp [U]
            have hm_R : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
            rw [hU_R, hm_R]; have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
      obtain ⟨z, hzP, _⟩ := tu_box_polytope_exists_int_min hTU (fun _ => 0) (fun _ => 1) L U
        (fun _ => 0) hne
      have hz01 : ∀ e : E, z e = 0 ∨ z e = 1 := fun e => by
        have hlo : (0 : ℤ) ≤ z e := by
          exact_mod_cast (show (0 : ℝ) ≤ (z e : ℝ) by simpa using (hzP.1 e).1)
        have hhi : z e ≤ 1 := by
          exact_mod_cast (show (z e : ℝ) ≤ 1 by simpa using (hzP.1 e).2)
        omega
      let C₁ : Finset E := Finset.univ.filter fun e => z e = 1
      have hC₁_sum : ∀ M : Finset E, ∑ e ∈ M, (z e : ℝ) = ((M ∩ C₁).card : ℝ) := fun M => by
        have h1 : ∀ e ∈ M, (z e : ℝ) = if e ∈ C₁ then (1 : ℝ) else 0 := fun e _ => by
          simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz01 e with h | h <;> simp [h]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter]
      have hC₁_row : ∀ r : R, 1 ≤ (rowSet r ∩ C₁).card ∧ m ≤ (rowSet r \ C₁).card := fun r => by
        have hrow := hzP.2 r
        rw [hrow_sum, hC₁_sum] at hrow
        have h1R : (1 : ℝ) ≤ ((rowSet r ∩ C₁).card : ℝ) := by simpa [L] using hrow.1
        have h1 : 1 ≤ (rowSet r ∩ C₁).card := by exact_mod_cast h1R
        have h2R : ((rowSet r ∩ C₁).card : ℝ) ≤ ((rowSet r).card : ℝ) - (m : ℝ) := by
          simpa [U] using hrow.2
        have h2 : (rowSet r ∩ C₁).card + m ≤ (rowSet r).card := by
          have : (((rowSet r ∩ C₁).card + m : ℕ) : ℝ) ≤ ((rowSet r).card : ℝ) := by
            rw [Nat.cast_add]; linarith
          exact_mod_cast this
        have hsplit := Finset.card_sdiff_add_card_inter (rowSet r) C₁
        omega
      let K₁' := K₁.image fun M => M \ C₁
      let K₂' := K₂.image fun M => M \ C₁
      have hD₁' : (K₁' : Set (Finset E)).PairwiseDisjoint id := by
        intro X hX Y hY hne
        rcases Finset.mem_image.mp hX with ⟨M₁, hM₁, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨M₂, hM₂, rfl⟩
        have hneM : M₁ ≠ M₂ := fun h => hne (h ▸ rfl)
        exact (hD₁ hM₁ hM₂ hneM).mono Finset.sdiff_subset Finset.sdiff_subset
      have hD₂' : (K₂' : Set (Finset E)).PairwiseDisjoint id := by
        intro X hX Y hY hne
        rcases Finset.mem_image.mp hX with ⟨M₁, hM₁, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨M₂, hM₂, rfl⟩
        have hneM : M₁ ≠ M₂ := fun h => hne (h ▸ rfl)
        exact (hD₂ hM₁ hM₂ hneM).mono Finset.sdiff_subset Finset.sdiff_subset
      have hc₁' : ∀ X ∈ K₁', m ≤ X.card := fun X hX => by
        rcases Finset.mem_image.mp hX with ⟨M, hM, rfl⟩
        exact (hC₁_row (Sum.inl ⟨M, hM⟩)).2
      have hc₂' : ∀ X ∈ K₂', m ≤ X.card := fun X hX => by
        rcases Finset.mem_image.mp hX with ⟨M, hM, rfl⟩
        exact (hC₁_row (Sum.inr ⟨M, hM⟩)).2
      obtain ⟨col', hcol₁', hcol₂'⟩ := ih (by omega) K₁' K₂' hD₁' hD₂' hc₁' hc₂'
      let col : E → Fin (m + 1) := fun e => if e ∈ C₁ then 0 else (col' e).succ
      refine ⟨col, fun M hM j => ?_, fun M hM j => ?_⟩
      · refine Fin.cases ?_ (fun j' => ?_) j
        · obtain ⟨e, he⟩ := Finset.card_pos.mp
            (lt_of_lt_of_le Nat.zero_lt_one (hC₁_row (Sum.inl ⟨M, hM⟩)).1)
          rcases Finset.mem_inter.mp he with ⟨heM, heC⟩
          exact ⟨e, heM, by simp [col, heC]⟩
        · obtain ⟨e, he, hcj⟩ := hcol₁' (M \ C₁) (Finset.mem_image_of_mem _ hM) j'
          rcases Finset.mem_sdiff.mp he with ⟨heM, henot⟩
          exact ⟨e, heM, by simp [col, henot, hcj]⟩
      · refine Fin.cases ?_ (fun j' => ?_) j
        · obtain ⟨e, he⟩ := Finset.card_pos.mp
            (lt_of_lt_of_le Nat.zero_lt_one (hC₁_row (Sum.inr ⟨M, hM⟩)).1)
          rcases Finset.mem_inter.mp he with ⟨heM, heC⟩
          exact ⟨e, heM, by simp [col, heC]⟩
        · obtain ⟨e, he, hcj⟩ := hcol₂' (M \ C₁) (Finset.mem_image_of_mem _ hM) j'
          rcases Finset.mem_sdiff.mp he with ⟨heM, henot⟩
          exact ⟨e, heM, by simp [col, henot, hcj]⟩

/-- **Two-Intersecting Families `k`-Splitting (`two_intersecting_families_k_splitting`):**
Every union of two intersecting families `ℱ₁, ℱ₂` whose sets all have cardinality `≥ k` (`k ≥ 1`)
admits a `k`-coloring `col : E → Fin k` hitting every `X ∈ ℱ₁ ∪ ℱ₂` with all `k` colors. -/
theorem two_intersecting_families_k_splitting {E : Type*} [Finite E] [DecidableEq E]
    (ℱ₁ ℱ₂ : Finset (Finset E)) (k : ℕ) (hk : 1 ≤ k)
    (hF1 : IsIntersectingFamily ℱ₁) (hF2 : IsIntersectingFamily ℱ₂)
    (hcard1 : ∀ X ∈ ℱ₁, k ≤ X.card) (hcard2 : ∀ X ∈ ℱ₂, k ≤ X.card) :
    ∃ col : E → Fin k,
      ∀ X ∈ ℱ₁ ∪ ℱ₂, ∀ j : Fin k, ∃ e ∈ X, col e = j := by
  let minOf : Finset (Finset E) → Finset (Finset E) := fun ℱ =>
    ℱ.filter fun M => ∀ Y ∈ ℱ, Y ⊆ M → Y = M
  have hmin_disj : ∀ ℱ : Finset (Finset E), IsIntersectingFamily ℱ →
      (minOf ℱ : Set (Finset E)).PairwiseDisjoint id := by
    intro ℱ hF M₁ hM₁ M₂ hM₂ hne
    rcases Finset.mem_filter.mp hM₁ with ⟨hM₁F, hmin₁⟩
    rcases Finset.mem_filter.mp hM₂ with ⟨hM₂F, hmin₂⟩
    change Disjoint M₁ M₂
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hI : M₁ ∩ M₂ ∈ ℱ := (hF.2 M₁ hM₁F M₂ hM₂F ⟨e, Finset.mem_inter.mpr ⟨he1, he2⟩⟩).1
    have heq1 := hmin₁ (M₁ ∩ M₂) hI Finset.inter_subset_left
    have heq2 := hmin₂ (M₁ ∩ M₂) hI Finset.inter_subset_right
    exact hne (heq1.symm.trans heq2)
  have hmin_dom : ∀ ℱ : Finset (Finset E), ∀ X ∈ ℱ, ∃ M ∈ minOf ℱ, M ⊆ X := by
    intro ℱ X hX
    let cand := ℱ.filter fun Y => Y ⊆ X
    obtain ⟨M, hMc, hMmin⟩ := cand.exists_min_image Finset.card
      ⟨X, Finset.mem_filter.mpr ⟨hX, Finset.Subset.rfl⟩⟩
    rcases Finset.mem_filter.mp hMc with ⟨hMF, hMX⟩
    refine ⟨M, Finset.mem_filter.mpr ⟨hMF, fun Y hYF hYM => ?_⟩, hMX⟩
    exact Finset.eq_of_subset_of_card_le hYM
      (hMmin Y (Finset.mem_filter.mpr ⟨hYF, hYM.trans hMX⟩))
  obtain ⟨col, hc1, hc2⟩ := two_disjoint_families_k_splitting k hk (minOf ℱ₁) (minOf ℱ₂)
    (hmin_disj ℱ₁ hF1) (hmin_disj ℱ₂ hF2)
    (fun M hM => hcard1 M (Finset.mem_filter.mp hM).1)
    (fun M hM => hcard2 M (Finset.mem_filter.mp hM).1)
  refine ⟨col, fun X hX j => ?_⟩
  rcases Finset.mem_union.mp hX with h1 | h2
  · obtain ⟨M, hM, hMX⟩ := hmin_dom ℱ₁ X h1
    obtain ⟨e, heM, hec⟩ := hc1 M hM j
    exact ⟨e, hMX heM, hec⟩
  · obtain ⟨M, hM, hMX⟩ := hmin_dom ℱ₂ X h2
    obtain ⟨e, heM, hec⟩ := hc2 M hM j
    exact ⟨e, hMX heM, hec⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.two_intersecting_families_k_splitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_intersecting_families_k_splitting

/-- **Theorem 2.4 (`woodall_all_k_of_two_intersecting_arc_dicuts`):**
Non-TU All-`k` Woodall via two-intersecting arc-dicut `k`-splitting: if the directed cuts of `D`
are dominated by the union `ℱ₁ ∪ ℱ₂` of two intersecting arc families whose sets all have size
`≥ k` (`k ≥ 1`), then `A` partitions into `k` disjoint dijoins. -/
theorem woodall_all_k_of_two_intersecting_arc_dicuts {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (k : ℕ) (hk : 1 ≤ k)
    (ℱ₁ ℱ₂ : Finset (Finset A))
    (hI₁ : IsIntersectingFamily ℱ₁) (hI₂ : IsIntersectingFamily ℱ₂)
    (hsz₁ : ∀ X ∈ ℱ₁, k ≤ X.card) (hsz₂ : ∀ X ∈ ℱ₂, k ≤ X.card)
    (hdom : ∀ U : Finset V, IsDicutShore D U → ∃ X ∈ ℱ₁ ∪ ℱ₂, X ⊆ dicut D U) :
    HasDijoinPacking D (fun _ => 1) k := by
  obtain ⟨col, hcol⟩ := two_intersecting_families_k_splitting ℱ₁ ℱ₂ k hk hI₁ hI₂ hsz₁ hsz₂
  refine ⟨fun i => Finset.univ.filter fun a => col a = i, fun i U hU => ?_, fun a => ?_⟩
  · obtain ⟨X, hX, hXsub⟩ := hdom U hU
    obtain ⟨a, haX, hacol⟩ := hcol X hX i
    exact ⟨a, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hacol⟩, hXsub haX⟩⟩
  · simp

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.woodall_all_k_of_two_intersecting_arc_dicuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms woodall_all_k_of_two_intersecting_arc_dicuts

end Section4DominatedCoreAllKWoodall

/-!
## Section 5 — Certified Concrete Structural Witnesses

Kernel-verified witnesses establishing strict separation beyond Rank 4 (`ρ = ρ^rev = 5`) and
outside Schrijver (1982) source–sink connectedness (`D12_nonSSC_rank5`), as well as the Stage 3
Super-Source Separation (`D13_superSource + s*`: single-source SSC yet `z*` is a feasible
half-integral extreme point of the peeling polytope `P_peel`).
-/

section Section5CertifiedWitnesses

/-! ### 5.1 General Packing Lower Bound & Arborescence-Based Dijoin Certifier -/

private lemma le_cutCap_of_hasDijoinPacking {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} {w : A → ℕ} {k : ℕ}
    (hpack : HasDijoinPacking D w k) :
    ∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U := by
  rcases hpack with ⟨J, hJ_dj, hJ_load⟩
  intro U hU
  have hhit : ∀ i : Fin k, 1 ≤ ∑ a ∈ dicut D U, if a ∈ J i then 1 else 0 := fun i => by
    obtain ⟨a, ha⟩ := hJ_dj i U hU
    rcases Finset.mem_inter.mp ha with ⟨haJ, haU⟩
    have h1 : (if a ∈ J i then 1 else 0) ≤
        ∑ b ∈ dicut D U, if b ∈ J i then 1 else 0 :=
      Finset.single_le_sum (f := fun b => if b ∈ J i then 1 else 0) (fun _ _ => Nat.zero_le _) haU
    simpa [haJ] using h1
  calc k = ∑ _i : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, ∑ a ∈ dicut D U, if a ∈ J i then 1 else 0 :=
        Finset.sum_le_sum fun i _ => hhit i
    _ = ∑ a ∈ dicut D U, ∑ i : Fin k, if a ∈ J i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ dicut D U, w a := Finset.sum_le_sum fun a _ => hJ_load a
    _ = cutCap D w U := rfl

private def AugStep {V A : Type*} (D : MultiDigraph V A) (J : Finset A) (u v : V) : Prop :=
  (∃ a : A, D.tail a = u ∧ D.head a = v) ∨ (∃ a ∈ J, D.head a = u ∧ D.tail a = v)

private def AugReach {V A : Type*} (D : MultiDigraph V A) (J : Finset A) : V → V → Prop :=
  Relation.ReflTransGen (AugStep D J)

private lemma augReach_of_dirReach {V A : Type*} {D : MultiDigraph V A} {J : Finset A}
    {u v : V} (h : DirReach D u v) : AugReach D J u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (Or.inl hstep)

private lemma isDijoin_of_augReach_all {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} {J : Finset A}
    (hreach : ∀ u v : V, AugReach D J u v) : IsDijoin D J := by
  intro U hU
  obtain ⟨u₀, hu₀⟩ := hU.1
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ∉ U := by
    by_contra hall
    push Not at hall
    exact hU.2.1 (Finset.eq_univ_of_forall hall)
  suffices hstep : ∀ {x y : V}, AugReach D J x y → x ∉ U → y ∈ U →
      (J ∩ dicut D U).Nonempty from hstep (hreach v₀ u₀) hv₀ hu₀
  intro x y hxy
  induction hxy with
  | refl => intro hnot hmem; exact (hnot hmem).elim
  | @tail y z _ hyz ih =>
    intro hx hz
    by_cases hy : y ∈ U
    · exact ih hx hy
    · rcases hyz with ⟨a, ht, hh⟩ | ⟨a, haJ, hh, ht⟩
      · exfalso
        have ha : a ∈ inArcs D U := mem_inArcs.mpr ⟨ht ▸ hy, hh ▸ hz⟩
        rw [hU.2.2] at ha
        exact Finset.notMem_empty a ha
      · exact ⟨a, Finset.mem_inter.mpr ⟨haJ, mem_outArcs.mpr ⟨ht ▸ hz, hh ▸ hy⟩⟩⟩

private def reachRootIn {n m : ℕ} (tail head : Fin m → Fin n) (inJ : Fin m → Bool)
    (isOut : Bool) (r : Fin n) (tab : Fin n → Fin n × Fin m × Bool) : ℕ → Fin n → Bool
  | 0, v => decide (v = r)
  | fuel + 1, v =>
    if v = r then true
    else
      let e := tab v
      let p := e.1
      let a := e.2.1
      let isRev := e.2.2
      let edgeOk :=
        if isOut then
          if isRev then inJ a && decide (head a = p) && decide (tail a = v)
          else decide (tail a = p) && decide (head a = v)
        else
          if isRev then inJ a && decide (head a = v) && decide (tail a = p)
          else decide (tail a = v) && decide (head a = p)
      edgeOk && reachRootIn tail head inJ isOut r tab fuel p

private lemma dirReach_of_reachRootIn {n m : ℕ} {D : MultiDigraph (Fin n) (Fin m)}
    {r : Fin n} {tab : Fin n → Fin n × Fin m × Bool} :
    ∀ (fuel : ℕ) (v : Fin n),
      reachRootIn D.tail D.head (fun _ => false) true r tab fuel v = true →
      DirReach D r v
  | 0, v, h => by
      have hvr : v = r := of_decide_eq_true h
      rw [hvr]; exact Relation.ReflTransGen.refl
  | fuel + 1, v, h => by
      by_cases hvr : v = r
      · rw [hvr]; exact Relation.ReflTransGen.refl
      · simp only [reachRootIn, hvr, ↓reduceIte, Bool.and_eq_true] at h
        rcases h with ⟨hedge, hrec⟩
        cases hrev : (tab v).2.2
        · simp only [hrev, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hedge
          exact Relation.ReflTransGen.tail
            (dirReach_of_reachRootIn fuel (tab v).1 hrec)
            ⟨(tab v).2.1, hedge.1, hedge.2⟩
        · simp [hrev] at hedge

private lemma augReach_out_of_reachRootIn {n m : ℕ} {D : MultiDigraph (Fin n) (Fin m)}
    {inJ : Fin m → Bool} {r : Fin n} {tab : Fin n → Fin n × Fin m × Bool} :
    ∀ (fuel : ℕ) (v : Fin n),
      reachRootIn D.tail D.head inJ true r tab fuel v = true →
      AugReach D (Finset.univ.filter fun a => inJ a = true) r v
  | 0, v, h => by
      have hvr : v = r := of_decide_eq_true h
      rw [hvr]; exact Relation.ReflTransGen.refl
  | fuel + 1, v, h => by
      by_cases hvr : v = r
      · rw [hvr]; exact Relation.ReflTransGen.refl
      · simp only [reachRootIn, hvr, ↓reduceIte, Bool.and_eq_true] at h
        rcases h with ⟨hedge, hrec⟩
        have hprev := augReach_out_of_reachRootIn fuel (tab v).1 hrec
        cases hrev : (tab v).2.2
        · simp only [hrev, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hedge
          exact Relation.ReflTransGen.tail hprev (Or.inl ⟨(tab v).2.1, hedge.1, hedge.2⟩)
        · simp only [hrev, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hedge
          exact Relation.ReflTransGen.tail hprev
            (Or.inr ⟨(tab v).2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge.1.1⟩,
              hedge.1.2, hedge.2⟩)

private lemma augReach_in_of_reachRootIn {n m : ℕ} {D : MultiDigraph (Fin n) (Fin m)}
    {inJ : Fin m → Bool} {r : Fin n} {tab : Fin n → Fin n × Fin m × Bool} :
    ∀ (fuel : ℕ) (v : Fin n),
      reachRootIn D.tail D.head inJ false r tab fuel v = true →
      AugReach D (Finset.univ.filter fun a => inJ a = true) v r
  | 0, v, h => by
      have hvr : v = r := of_decide_eq_true h
      rw [hvr]; exact Relation.ReflTransGen.refl
  | fuel + 1, v, h => by
      by_cases hvr : v = r
      · rw [hvr]; exact Relation.ReflTransGen.refl
      · simp only [reachRootIn, hvr, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨hedge, hrec⟩
        have hnext := augReach_in_of_reachRootIn fuel (tab v).1 hrec
        cases hrev : (tab v).2.2
        · simp only [hrev, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hedge
          exact Relation.ReflTransGen.head (Or.inl ⟨(tab v).2.1, hedge.1, hedge.2⟩) hnext
        · simp only [hrev, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hedge
          exact Relation.ReflTransGen.head
            (Or.inr ⟨(tab v).2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge.1.1⟩,
              hedge.1.2, hedge.2⟩) hnext

private lemma isDijoin_of_arborescences {n m : ℕ} {D : MultiDigraph (Fin n) (Fin m)}
    (inJ : Fin m → Bool) (r : Fin n) (outTab inTab : Fin n → Fin n × Fin m × Bool)
    (hout : ∀ v : Fin n, reachRootIn D.tail D.head inJ true r outTab n v = true)
    (hin : ∀ v : Fin n, reachRootIn D.tail D.head inJ false r inTab n v = true) :
    IsDijoin D (Finset.univ.filter fun a => inJ a = true) :=
  isDijoin_of_augReach_all fun u v =>
    Relation.ReflTransGen.trans
      (augReach_in_of_reachRootIn n u (hin u))
      (augReach_out_of_reachRootIn n v (hout v))

private lemma isDijoin_of_dirOut_and_inArb {n m : ℕ} {D : MultiDigraph (Fin n) (Fin m)}
    (inJ : Fin m → Bool) (r : Fin n) (inTab : Fin n → Fin n × Fin m × Bool)
    (hout : ∀ v : Fin n, DirReach D r v)
    (hin : ∀ v : Fin n, reachRootIn D.tail D.head inJ false r inTab n v = true) :
    IsDijoin D (Finset.univ.filter fun a => inJ a = true) :=
  isDijoin_of_augReach_all fun u v =>
    Relation.ReflTransGen.trans
      (augReach_in_of_reachRootIn n u (hin u))
      (augReach_of_dirReach (hout v))

private lemma isDicutShore_of_mem_dec {n m : ℕ} {D : MultiDigraph (Fin n) (Fin m)}
    {U : Finset (Fin n)} (u₀ v₀ : Fin n) (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∉ U)
    (hin : ∀ a : Fin m, ¬ (D.tail a ∉ U ∧ D.head a ∈ U)) :
    IsDicutShore D U := by
  refine ⟨⟨u₀, hu₀⟩, fun h => hv₀ (h ▸ Finset.mem_univ v₀), ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  exact hin a (mem_inArcs.mp ha)

/-! ### 5.2 Witness 1: `D12_nonSSC_rank5` (`|V| = 12, |A| = 29, τ = 3`, Non-SSC, Rank 5) -/

private def d12Arc (a : Fin 29) : Fin 12 × Fin 12 :=
  match a.val with
  | 0 => (0, 6) | 1 => (0, 7) | 2 => (0, 8)
  | 3 => (1, 6) | 4 => (1, 6) | 5 => (1, 6) | 6 => (1, 6)
  | 7 => (2, 7) | 8 => (2, 7) | 9 => (2, 7) | 10 => (2, 7)
  | 11 => (3, 8) | 12 => (3, 8) | 13 => (3, 8) | 14 => (3, 8)
  | 15 => (6, 9) | 16 => (7, 9) | 17 => (8, 9)
  | 18 => (9, 10) | 19 => (9, 11) | 20 => (9, 11)
  | 21 => (4, 11) | 22 => (4, 11) | 23 => (4, 11) | 24 => (4, 11)
  | 25 => (5, 10) | 26 => (5, 10) | 27 => (5, 10) | 28 => (5, 11)
  | _ => (0, 6)

/-- 12-vertex, 29-arc unweighted multidigraph `D12_nonSSC_rank5` with `τ_dc = 3`, modular ranks
`ρ = ρ^rev = 5 > 4`, NOT source–sink connected (source `4` cannot reach sink `10`), yet admitting
an exact 3-dijoin partition. -/
def D12_nonSSC_rank5 : MultiDigraph (Fin 12) (Fin 29) where
  tail a := (d12Arc a).1
  head a := (d12Arc a).2
  loopless := by decide

/-- Vertex divergence `d⁺(v) - d⁻(v)` in `D12_nonSSC_rank5`. -/
def D12_nonSSC_rank5_div (v : Fin 12) : ℤ :=
  ((outArcs D12_nonSSC_rank5 {v}).card : ℤ) - ((inArcs D12_nonSSC_rank5 {v}).card : ℤ)

/-- Forward modular rank `ρ(3, D12_nonSSC_rank5, 1) = (∑_v (div(v) mod 3)) / 3`. -/
def D12_nonSSC_rank5_rho : ℤ :=
  (∑ v : Fin 12, D12_nonSSC_rank5_div v % 3) / 3

/-- Reverse modular rank `ρ(3, D12_nonSSC_rank5^rev, 1) = (∑_v ((-div(v)) mod 3)) / 3`. -/
def D12_nonSSC_rank5_rhoRev : ℤ :=
  (∑ v : Fin 12, (-D12_nonSSC_rank5_div v) % 3) / 3

private def d12Color (a : Fin 29) : Fin 3 :=
  match a.val with
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 1
  | 7 => 0 | 8 => 1 | 9 => 2 | 10 => 0
  | 11 => 0 | 12 => 1 | 13 => 2 | 14 => 0
  | 15 => 0 | 16 => 1 | 17 => 2
  | 18 => 0 | 19 => 1 | 20 => 2
  | 21 => 0 | 22 => 1 | 23 => 2 | 24 => 0
  | 25 => 1 | 26 => 2 | 27 => 1 | 28 => 0
  | _ => 0

private def d12OutTab0 (v : Fin 12) : Fin 12 × Fin 29 × Bool :=
  match v.val with
  | 0 => (0, 0, false) | 1 => (6, 3, true) | 2 => (7, 7, true) | 3 => (8, 11, true)
  | 4 => (11, 21, true) | 5 => (11, 28, true) | 6 => (0, 0, false) | 7 => (0, 1, false)
  | 8 => (0, 2, false) | 9 => (6, 15, false) | 10 => (9, 18, false) | 11 => (9, 19, false)
  | _ => (0, 0, false)

private def d12InTab0 (v : Fin 12) : Fin 12 × Fin 29 × Bool :=
  match v.val with
  | 0 => (0, 0, false) | 1 => (6, 3, false) | 2 => (7, 7, false) | 3 => (8, 11, false)
  | 4 => (11, 21, false) | 5 => (10, 25, false) | 6 => (0, 0, true) | 7 => (9, 16, false)
  | 8 => (9, 17, false) | 9 => (6, 15, true) | 10 => (9, 18, true) | 11 => (5, 28, true)
  | _ => (0, 0, false)

private def d12OutTab1 (v : Fin 12) : Fin 12 × Fin 29 × Bool :=
  match v.val with
  | 0 => (0, 0, false) | 1 => (6, 4, true) | 2 => (7, 8, true) | 3 => (8, 12, true)
  | 4 => (11, 22, true) | 5 => (10, 25, true) | 6 => (0, 0, false) | 7 => (0, 1, false)
  | 8 => (0, 2, false) | 9 => (6, 15, false) | 10 => (9, 18, false) | 11 => (9, 19, false)
  | _ => (0, 0, false)

private def d12InTab1 (v : Fin 12) : Fin 12 × Fin 29 × Bool :=
  match v.val with
  | 0 => (0, 0, false) | 1 => (6, 3, false) | 2 => (7, 7, false) | 3 => (8, 11, false)
  | 4 => (11, 21, false) | 5 => (11, 28, false) | 6 => (9, 15, false) | 7 => (0, 1, true)
  | 8 => (9, 17, false) | 9 => (7, 16, true) | 10 => (5, 25, true) | 11 => (9, 19, true)
  | _ => (0, 0, false)

private def d12OutTab2 (v : Fin 12) : Fin 12 × Fin 29 × Bool :=
  match v.val with
  | 0 => (0, 0, false) | 1 => (6, 5, true) | 2 => (7, 9, true) | 3 => (8, 13, true)
  | 4 => (11, 23, true) | 5 => (10, 26, true) | 6 => (0, 0, false) | 7 => (0, 1, false)
  | 8 => (0, 2, false) | 9 => (6, 15, false) | 10 => (9, 18, false) | 11 => (9, 19, false)
  | _ => (0, 0, false)

private def d12InTab2 (v : Fin 12) : Fin 12 × Fin 29 × Bool :=
  match v.val with
  | 0 => (0, 0, false) | 1 => (6, 3, false) | 2 => (7, 7, false) | 3 => (8, 11, false)
  | 4 => (11, 21, false) | 5 => (11, 28, false) | 6 => (9, 15, false) | 7 => (9, 16, false)
  | 8 => (0, 2, true) | 9 => (8, 17, true) | 10 => (5, 26, true) | 11 => (9, 20, true)
  | _ => (0, 0, false)

/-- **Certified Rank-5 Non-SSC Witness (`d12_nonSSC_rank5_certified`):**
`D12_nonSSC_rank5` (`|V| = 12, |A| = 29`) has:
1. Non-SSC separation: `4` is a source, `10` is a sink, and `¬ DirReach D12_nonSSC_rank5 4 10`;
2. Strict rank-5 separation: `ρ = ρ^rev = 5 > 4`;
3. Exact `τ_dc = 3` (attained at `{0}`);
4. Exact 3-dijoin partition (`HasDijoinPacking D12_nonSSC_rank5 (fun _ => 1) 3`). -/
theorem d12_nonSSC_rank5_certified :
    (inArcs D12_nonSSC_rank5 {4} = ∅ ∧ outArcs D12_nonSSC_rank5 {10} = ∅ ∧
      ¬ DirReach D12_nonSSC_rank5 4 10) ∧
    (D12_nonSSC_rank5_rho = 5 ∧ D12_nonSSC_rank5_rhoRev = 5) ∧
    ((∀ U : Finset (Fin 12), IsDicutShore D12_nonSSC_rank5 U →
        3 ≤ (dicut D12_nonSSC_rank5 U).card) ∧
      IsDicutShore D12_nonSSC_rank5 {0} ∧ (dicut D12_nonSSC_rank5 {0}).card = 3) ∧
    HasDijoinPacking D12_nonSSC_rank5 (fun _ => 1) 3 := by
  have hpack : HasDijoinPacking D12_nonSSC_rank5 (fun _ => 1) 3 := by
    refine ⟨fun c => Finset.univ.filter fun a => decide (d12Color a = c) = true, fun c => ?_, ?_⟩
    · fin_cases c
      · exact isDijoin_of_arborescences (fun a => decide (d12Color a = 0)) 0
          d12OutTab0 d12InTab0 (by decide) (by decide)
      · exact isDijoin_of_arborescences (fun a => decide (d12Color a = 1)) 0
          d12OutTab1 d12InTab1 (by decide) (by decide)
      · exact isDijoin_of_arborescences (fun a => decide (d12Color a = 2)) 0
          d12OutTab2 d12InTab2 (by decide) (by decide)
    · intro a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three]
      revert a; decide
  have htau : ∀ U : Finset (Fin 12), IsDicutShore D12_nonSSC_rank5 U →
      3 ≤ (dicut D12_nonSSC_rank5 U).card := fun U hU => by
    have hle := le_cutCap_of_hasDijoinPacking hpack U hU
    simpa [cutCap] using hle
  have hnotReach : ¬ DirReach D12_nonSSC_rank5 4 10 := by
    let R : Finset (Fin 12) := {4, 11}
    have hclosed : ∀ a : Fin 29,
        D12_nonSSC_rank5.tail a ∈ R → D12_nonSSC_rank5.head a ∈ R := by
      intro a; simp only [R, Finset.mem_insert, Finset.mem_singleton]; revert a; decide
    have hinv : ∀ {u v : Fin 12}, DirReach D12_nonSSC_rank5 u v → u ∈ R → v ∈ R := by
      intro u v h
      induction h with
      | refl => exact id
      | tail _ hstep ih =>
        intro hu
        rcases hstep with ⟨a, ht, hh⟩
        exact hh ▸ hclosed a (ht ▸ ih hu)
    intro hreach
    have h10 : (10 : Fin 12) ∈ R := hinv hreach (by decide)
    exact absurd h10 (by decide)
  have hsrc4 : inArcs D12_nonSSC_rank5 {4} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a; simp only [mem_inArcs, Finset.mem_singleton]; revert a; decide
  have hsnk10 : outArcs D12_nonSSC_rank5 {10} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a; simp only [mem_outArcs, Finset.mem_singleton]; revert a; decide
  have hshore0 : IsDicutShore D12_nonSSC_rank5 {0} :=
    isDicutShore_of_mem_dec 0 1 (by simp) (by simp) (by
      intro a; simp only [Finset.mem_singleton]; revert a; decide)
  have hcut0 : (dicut D12_nonSSC_rank5 {0}).card = 3 := by
    have heq : dicut D12_nonSSC_rank5 {0} = {0, 1, 2} := by
      ext a
      simp only [dicut, mem_outArcs, Finset.mem_insert, Finset.mem_singleton]
      revert a; decide
    rw [heq]; decide
  have hdiv_eq : ∀ v : Fin 12, D12_nonSSC_rank5_div v =
      ((∑ a : Fin 29, if D12_nonSSC_rank5.tail a = v then 1 else 0 : ℕ) : ℤ) -
      ((∑ a : Fin 29, if D12_nonSSC_rank5.head a = v then 1 else 0 : ℕ) : ℤ) := fun v => by
    have hout : (outArcs D12_nonSSC_rank5 {v}).card =
        ∑ a : Fin 29, if D12_nonSSC_rank5.tail a = v then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext a
      simp only [mem_outArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hh => D12_nonSSC_rank5.loopless a (h.trans hh.symm)⟩⟩
    have hin : (inArcs D12_nonSSC_rank5 {v}).card =
        ∑ a : Fin 29, if D12_nonSSC_rank5.head a = v then 1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext a
      simp only [mem_inArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun ht => D12_nonSSC_rank5.loopless a (ht.trans h.symm), h⟩⟩
    simp only [D12_nonSSC_rank5_div, hout, hin]
  have hrho : D12_nonSSC_rank5_rho = 5 := by
    dsimp only [D12_nonSSC_rank5_rho]; simp_rw [hdiv_eq]; decide
  have hrhoRev : D12_nonSSC_rank5_rhoRev = 5 := by
    dsimp only [D12_nonSSC_rank5_rhoRev]; simp_rw [hdiv_eq]; decide
  exact ⟨⟨hsrc4, hsnk10, hnotReach⟩, ⟨hrho, hrhoRev⟩,
    ⟨htau, hshore0, hcut0⟩, hpack⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.d12_nonSSC_rank5_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d12_nonSSC_rank5_certified

/-! ### 5.3 Certified Witness 2: Stage 3 Super-Source Separation (`D13_superSource + s*`) -/

private def d13Arc (a : Fin 24) : Fin 13 × Fin 13 :=
  match a.val with
  | 0 => (0, 1) | 1 => (0, 6) | 2 => (11, 6) | 3 => (2, 3)
  | 4 => (2, 8) | 5 => (7, 8) | 6 => (4, 5) | 7 => (4, 10)
  | 8 => (9, 10) | 9 => (12, 0) | 10 => (12, 2) | 11 => (12, 4)
  | 12 => (0, 5) | 13 => (2, 1) | 14 => (4, 3) | 15 => (7, 6)
  | 16 => (9, 8) | 17 => (11, 10) | 18 => (1, 8) | 19 => (3, 10)
  | 20 => (5, 6) | 21 => (0, 7) | 22 => (2, 9) | 23 => (4, 11)
  | _ => (0, 1)

/-- 13-vertex, 24-arc Stage 3 Super-Source digraph `D_12^S + s*` (super-source `12` feeding
`0, 2, 4`, with 12 weight-1 arcs `0..11` and 12 weight-0 arcs `12..23`). -/
def D13_superSource : MultiDigraph (Fin 13) (Fin 24) where
  tail a := (d13Arc a).1
  head a := (d13Arc a).2
  loopless := by decide

/-- Capacity vector `w_stage3`: weight `1` on arcs `0..11`, weight `0` on arcs `12..23`. -/
def w_stage3 (a : Fin 24) : ℕ := if a.val < 12 then 1 else 0

/-- Peeling polytope `P_peel(D13_superSource, w_stage3, 2)`. -/
def P_peel_stage3 : Set (Fin 24 → ℝ) :=
  {x | (∀ a : Fin 24, 0 ≤ x a ∧ x a ≤ (w_stage3 a : ℝ)) ∧
       ∀ U : Finset (Fin 13), IsDicutShore D13_superSource U →
         1 ≤ (∑ a ∈ dicut D13_superSource U, x a) ∧
         (∑ a ∈ dicut D13_superSource U, x a) ≤
           (cutCap D13_superSource w_stage3 U : ℝ) - 1}

private def zStar2 (a : Fin 24) : ℕ :=
  match a.val with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0
  | 4 => 1 | 5 => 1 | 6 => 0 | 7 => 2
  | 8 => 0 | 9 => 0 | 10 => 2 | 11 => 1
  | _ => 0

/-- Half-integral extreme point `z* = (1/2, 1/2, 1/2, 0, 1/2, 1/2, 0, 1, 0, 0, 1, 1/2)` on `0..11`
and `0` on `12..23`. -/
noncomputable def zStar_stage3 (a : Fin 24) : ℝ := (zStar2 a : ℝ) / 2

private def d13FwdOut (v : Fin 13) : Fin 13 × Fin 24 × Bool :=
  match v.val with
  | 0 => (12, 9, false) | 1 => (0, 0, false) | 2 => (12, 10, false) | 3 => (2, 3, false)
  | 4 => (12, 11, false) | 5 => (0, 12, false) | 6 => (0, 1, false) | 7 => (0, 21, false)
  | 8 => (2, 4, false) | 9 => (2, 22, false) | 10 => (4, 7, false) | 11 => (4, 23, false)
  | 12 => (12, 0, false) | _ => (12, 0, false)

private def inL1 (a : Fin 24) : Bool :=
  a.val == 1 || a.val == 4 || a.val == 7 || a.val == 10

private def inL2 (a : Fin 24) : Bool :=
  a.val == 0 || a.val == 2 || a.val == 5 || a.val == 7 || a.val == 10 || a.val == 11

private def inR1 (a : Fin 24) : Bool :=
  a.val == 0 || a.val == 2 || a.val == 3 || a.val == 4 || a.val == 6 || a.val == 8 || a.val == 9

private def inR2 (a : Fin 24) : Bool :=
  a.val == 1 || a.val == 3 || a.val == 5 || a.val == 6 || a.val == 8 || a.val == 9 || a.val == 11

private def inI1 (a : Fin 24) : Bool :=
  a.val == 0 || a.val == 2 || a.val == 3 || a.val == 4 || a.val == 7 || a.val == 9

private def inI2 (a : Fin 24) : Bool :=
  a.val == 1 || a.val == 5 || a.val == 6 || a.val == 8 || a.val == 10 || a.val == 11

private def d13InL1 (v : Fin 13) : Fin 13 × Fin 24 × Bool :=
  match v.val with
  | 0 => (7, 21, false) | 1 => (8, 18, false) | 2 => (12, 10, true) | 3 => (10, 19, false)
  | 4 => (11, 23, false) | 5 => (6, 20, false) | 6 => (0, 1, true) | 7 => (8, 5, false)
  | 8 => (2, 4, true) | 9 => (8, 16, false) | 10 => (4, 7, true) | 11 => (6, 2, false)
  | 12 => (12, 0, false) | _ => (12, 0, false)

private def d13InL2 (v : Fin 13) : Fin 13 × Fin 24 × Bool :=
  match v.val with
  | 0 => (6, 1, false) | 1 => (0, 0, true) | 2 => (12, 10, true) | 3 => (10, 19, false)
  | 4 => (12, 11, true) | 5 => (6, 20, false) | 6 => (11, 2, true) | 7 => (6, 15, false)
  | 8 => (7, 5, true) | 9 => (10, 8, false) | 10 => (4, 7, true) | 11 => (10, 17, false)
  | 12 => (12, 0, false) | _ => (12, 0, false)

private def d13InR1 (v : Fin 13) : Fin 13 × Fin 24 × Bool :=
  match v.val with
  | 0 => (12, 9, true) | 1 => (0, 0, true) | 2 => (1, 13, false) | 3 => (2, 3, true)
  | 4 => (3, 14, false) | 5 => (4, 6, true) | 6 => (11, 2, true) | 7 => (8, 5, false)
  | 8 => (2, 4, true) | 9 => (8, 16, false) | 10 => (9, 8, true) | 11 => (10, 17, false)
  | 12 => (12, 0, false) | _ => (12, 0, false)

private def d13InR2 (v : Fin 13) : Fin 13 × Fin 24 × Bool :=
  match v.val with
  | 0 => (12, 9, true) | 1 => (8, 18, false) | 2 => (8, 4, false) | 3 => (2, 3, true)
  | 4 => (12, 11, true) | 5 => (4, 6, true) | 6 => (0, 1, true) | 7 => (6, 15, false)
  | 8 => (7, 5, true) | 9 => (8, 16, false) | 10 => (9, 8, true) | 11 => (6, 2, false)
  | 12 => (12, 0, false) | _ => (12, 0, false)

private def d13InI1 (v : Fin 13) : Fin 13 × Fin 24 × Bool :=
  match v.val with
  | 0 => (12, 9, true) | 1 => (0, 0, true) | 2 => (1, 13, false) | 3 => (2, 3, true)
  | 4 => (3, 14, false) | 5 => (6, 20, false) | 6 => (11, 2, true) | 7 => (8, 5, false)
  | 8 => (2, 4, true) | 9 => (8, 16, false) | 10 => (4, 7, true) | 11 => (10, 17, false)
  | 12 => (12, 0, false) | _ => (12, 0, false)

private def d13InI2 (v : Fin 13) : Fin 13 × Fin 24 × Bool :=
  match v.val with
  | 0 => (5, 12, false) | 1 => (8, 18, false) | 2 => (12, 10, true) | 3 => (10, 19, false)
  | 4 => (12, 11, true) | 5 => (4, 6, true) | 6 => (0, 1, true) | 7 => (6, 15, false)
  | 8 => (7, 5, true) | 9 => (8, 16, false) | 10 => (9, 8, true) | 11 => (6, 2, false)
  | 12 => (12, 0, false) | _ => (12, 0, false)

/-- **Certified Stage 3 Super-Source Separation (`stage3_superSource_separation_certified`):**
The 13-vertex, 24-arc digraph `D13_superSource = D_12^S + s*` is single-source SSC (`12` is the
unique source and reaches every vertex), has exact `τ_dc = 2` (attained at `{6}ᶜ`), admits an
integral 2-dijoin packing, YET its peeling polytope `P_peel_stage3` has a feasible **non-integral
extreme point** `zStar_stage3` (`zStar_stage3 0 = 1/2`), proving that single-source SSC alone does
NOT force integrality of `P_peel`. -/
theorem stage3_superSource_separation_certified :
    (inArcs D13_superSource {12} = ∅ ∧
      (∀ v : Fin 13, v ≠ 12 → (inArcs D13_superSource {v}).Nonempty) ∧
      (∀ v : Fin 13, DirReach D13_superSource 12 v)) ∧
    ((∀ U : Finset (Fin 13), IsDicutShore D13_superSource U →
        2 ≤ cutCap D13_superSource w_stage3 U) ∧
      IsDicutShore D13_superSource ({6}ᶜ) ∧ cutCap D13_superSource w_stage3 ({6}ᶜ) = 2) ∧
    HasDijoinPacking D13_superSource w_stage3 2 ∧
    zStar_stage3 ∈ P_peel_stage3 ∧
    (∀ n : ℤ, zStar_stage3 0 ≠ (n : ℝ)) ∧
    (∀ x ∈ P_peel_stage3, ∀ y ∈ P_peel_stage3,
      (∀ a : Fin 24, (x a + y a) / 2 = zStar_stage3 a) →
      x = zStar_stage3 ∧ y = zStar_stage3) := by
  have hsrc12 : inArcs D13_superSource {12} = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a; simp only [mem_inArcs, Finset.mem_singleton]; revert a; decide
  have hreach12 : ∀ v : Fin 13, DirReach D13_superSource 12 v := fun v =>
    dirReach_of_reachRootIn 13 v
      ((show ∀ u : Fin 13,
        reachRootIn D13_superSource.tail D13_superSource.head (fun _ => false)
          true 12 d13FwdOut 13 u = true by decide) v)
  have huniq_src : ∀ v : Fin 13, v ≠ 12 → (inArcs D13_superSource {v}).Nonempty := by
    have hex : ∀ v : Fin 13, v ≠ 12 →
        ∃ a : Fin 24, D13_superSource.tail a ≠ v ∧ D13_superSource.head a = v := by decide
    intro v hv
    obtain ⟨a, ht, hh⟩ := hex v hv
    exact ⟨a, mem_inArcs.mpr ⟨by simpa using ht, by simpa using hh⟩⟩
  let L1 : Finset (Fin 24) := Finset.univ.filter fun a => inL1 a = true
  let L2 : Finset (Fin 24) := Finset.univ.filter fun a => inL2 a = true
  let R1 : Finset (Fin 24) := Finset.univ.filter fun a => inR1 a = true
  let R2 : Finset (Fin 24) := Finset.univ.filter fun a => inR2 a = true
  let I1 : Finset (Fin 24) := Finset.univ.filter fun a => inI1 a = true
  let I2 : Finset (Fin 24) := Finset.univ.filter fun a => inI2 a = true
  have hL1 : IsDijoin D13_superSource L1 :=
    isDijoin_of_dirOut_and_inArb inL1 12 d13InL1 hreach12 (by decide)
  have hL2 : IsDijoin D13_superSource L2 :=
    isDijoin_of_dirOut_and_inArb inL2 12 d13InL2 hreach12 (by decide)
  have hR1 : IsDijoin D13_superSource R1 :=
    isDijoin_of_dirOut_and_inArb inR1 12 d13InR1 hreach12 (by decide)
  have hR2 : IsDijoin D13_superSource R2 :=
    isDijoin_of_dirOut_and_inArb inR2 12 d13InR2 hreach12 (by decide)
  have hI1 : IsDijoin D13_superSource I1 :=
    isDijoin_of_dirOut_and_inArb inI1 12 d13InI1 hreach12 (by decide)
  have hI2 : IsDijoin D13_superSource I2 :=
    isDijoin_of_dirOut_and_inArb inI2 12 d13InI2 hreach12 (by decide)
  have hpack2 : HasDijoinPacking D13_superSource w_stage3 2 := by
    refine ⟨fun i => if i = 0 then I1 else I2, fun i => ?_, fun a => ?_⟩
    · fin_cases i
      · exact hI1
      · exact hI2
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
        I1, I2, Finset.mem_filter, Finset.mem_univ, true_and]
      revert a; decide
  have htau2 : ∀ U : Finset (Fin 13), IsDicutShore D13_superSource U →
      2 ≤ cutCap D13_superSource w_stage3 U :=
    le_cutCap_of_hasDijoinPacking hpack2
  have hcap_eq_card : ∀ U : Finset (Fin 13),
      cutCap D13_superSource w_stage3 U =
        ((dicut D13_superSource U).filter (fun a => a.val < 12)).card := fun U => by
    simp only [cutCap, w_stage3, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hU4_shore : IsDicutShore D13_superSource ({6}ᶜ) :=
    isDicutShore_of_mem_dec 0 6 (by simp) (by simp) (by
      intro a; simp only [Finset.mem_compl, Finset.mem_singleton]; revert a; decide)
  have hU4_pos : (dicut D13_superSource ({6}ᶜ)).filter (fun a => a.val < 12) = {1, 2} := by
    ext a
    simp only [dicut, mem_outArcs, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton]
    revert a; decide
  have hU4_cap : cutCap D13_superSource w_stage3 ({6}ᶜ) = 2 := by
    rw [hcap_eq_card, hU4_pos]; decide
  have hz_mem : zStar_stage3 ∈ P_peel_stage3 := by
    have hbox_nat : ∀ a : Fin 24, zStar2 a ≤ 2 * w_stage3 a := by decide
    have hbox : ∀ a : Fin 24, 0 ≤ zStar_stage3 a ∧ zStar_stage3 a ≤ (w_stage3 a : ℝ) := fun a => by
      have hle : (zStar2 a : ℝ) ≤ 2 * (w_stage3 a : ℝ) := by exact_mod_cast hbox_nat a
      dsimp only [zStar_stage3]
      exact ⟨by positivity, by linarith⟩
    have h2L_nat : ∀ a : Fin 24,
        zStar2 a = (if inL1 a = true then 1 else 0) + (if inL2 a = true then 1 else 0) := by decide
    have h2L : ∀ a : Fin 24, 2 * zStar_stage3 a =
        (if a ∈ L1 then (1 : ℝ) else 0) + (if a ∈ L2 then (1 : ℝ) else 0) := fun a => by
      have hR : (zStar2 a : ℝ) =
          (if inL1 a = true then (1 : ℝ) else 0) + (if inL2 a = true then (1 : ℝ) else 0) := by
        exact_mod_cast h2L_nat a
      simp only [zStar_stage3, L1, L2, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have h2R_nat : ∀ a : Fin 24,
        2 * w_stage3 a = zStar2 a +
          ((if inR1 a = true then 1 else 0) + (if inR2 a = true then 1 else 0)) := by decide
    have h2R : ∀ a : Fin 24, 2 * ((w_stage3 a : ℝ) - zStar_stage3 a) =
        (if a ∈ R1 then (1 : ℝ) else 0) + (if a ∈ R2 then (1 : ℝ) else 0) := fun a => by
      have hR : 2 * (w_stage3 a : ℝ) = (zStar2 a : ℝ) +
          ((if inR1 a = true then (1 : ℝ) else 0) + (if inR2 a = true then (1 : ℝ) else 0)) := by
        exact_mod_cast h2R_nat a
      simp only [zStar_stage3, R1, R2, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have hind_ge1 : ∀ (J : Finset (Fin 24)) (U : Finset (Fin 13)),
        IsDijoin D13_superSource J → IsDicutShore D13_superSource U →
        (1 : ℝ) ≤ ∑ a ∈ dicut D13_superSource U, if a ∈ J then (1 : ℝ) else 0 := by
      intro J U hJ hU
      obtain ⟨a, ha⟩ := hJ U hU
      rcases Finset.mem_inter.mp ha with ⟨haJ, haU⟩
      have h1 : (if a ∈ J then (1 : ℝ) else 0) ≤
          ∑ b ∈ dicut D13_superSource U, if b ∈ J then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun b => if b ∈ J then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) haU
      simpa [haJ] using h1
    refine ⟨hbox, fun U hU => ⟨?_, ?_⟩⟩
    · have hsum : 2 * ∑ a ∈ dicut D13_superSource U, zStar_stage3 a =
          (∑ a ∈ dicut D13_superSource U, if a ∈ L1 then (1 : ℝ) else 0) +
          (∑ a ∈ dicut D13_superSource U, if a ∈ L2 then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => h2L a
      have h1 := hind_ge1 L1 U hL1 hU
      have h2 := hind_ge1 L2 U hL2 hU
      linarith
    · have hsum : 2 * ((cutCap D13_superSource w_stage3 U : ℝ) -
            ∑ a ∈ dicut D13_superSource U, zStar_stage3 a) =
          (∑ a ∈ dicut D13_superSource U, if a ∈ R1 then (1 : ℝ) else 0) +
          (∑ a ∈ dicut D13_superSource U, if a ∈ R2 then (1 : ℝ) else 0) := by
        have hrew : (cutCap D13_superSource w_stage3 U : ℝ) -
            ∑ a ∈ dicut D13_superSource U, zStar_stage3 a =
            ∑ a ∈ dicut D13_superSource U, ((w_stage3 a : ℝ) - zStar_stage3 a) := by
          simp [cutCap, Finset.sum_sub_distrib]
        rw [hrew, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => h2R a
      have h1 := hind_ge1 R1 U hR1 hU
      have h2 := hind_ge1 R2 U hR2 hU
      linarith
  have hz_nonint : ∀ n : ℤ, zStar_stage3 0 ≠ (n : ℝ) := by
    intro n h
    have h1 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by
      have hz0 : zStar_stage3 0 = 1 / 2 := by norm_num [zStar_stage3, zStar2]
      push_cast; linarith
    have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
    omega
  have hz_ext : ∀ x ∈ P_peel_stage3, ∀ y ∈ P_peel_stage3,
      (∀ a : Fin 24, (x a + y a) / 2 = zStar_stage3 a) →
      x = zStar_stage3 ∧ y = zStar_stage3 := by
    intro x hx y hy hmid
    have hlock0 : ∀ a : Fin 24, zStar2 a = 0 → x a = 0 := fun a hz0 => by
      have h0 : zStar_stage3 a = 0 := by simp [zStar_stage3, hz0]
      linarith [(hx.1 a).1, (hy.1 a).1, hmid a]
    have hlock1 : ∀ a : Fin 24, w_stage3 a = 1 → zStar2 a = 2 → x a = 1 :=
      fun a hw1 hz2 => by
        have h1 : zStar_stage3 a = 1 := by simp [zStar_stage3, hz2]
        have hx1 : x a ≤ 1 := by simpa [hw1] using (hx.1 a).2
        have hy1 : y a ≤ 1 := by simpa [hw1] using (hy.1 a).2
        linarith [hmid a]
    have hx3 : x 3 = 0 := hlock0 3 (by decide)
    have hx6 : x 6 = 0 := hlock0 6 (by decide)
    have hx8 : x 8 = 0 := hlock0 8 (by decide)
    have hx9 : x 9 = 0 := hlock0 9 (by decide)
    have hx7 : x 7 = 1 := hlock1 7 (by decide) (by decide)
    have hx10 : x 10 = 1 := hlock1 10 (by decide) (by decide)
    have hsum_pos : ∀ (f : Fin 24 → ℝ), f ∈ P_peel_stage3 → ∀ U : Finset (Fin 13),
        ∑ a ∈ dicut D13_superSource U, f a =
          ∑ a ∈ (dicut D13_superSource U).filter (fun a => a.val < 12), f a := by
      intro f hf U
      rw [← Finset.sum_filter_add_sum_filter_not (dicut D13_superSource U) (fun a => a.val < 12)]
      have h0 : ∑ a ∈ (dicut D13_superSource U).filter (fun a => ¬ a.val < 12), f a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have hge : ¬ a.val < 12 := (Finset.mem_filter.mp ha).2
          have hw0 : w_stage3 a = 0 := by simp [w_stage3, hge]
          have hhi : f a ≤ 0 := by simpa [hw0] using (hf.1 a).2
          linarith [(hf.1 a).1]
      linarith
    have htight_lo : ∀ (U : Finset (Fin 13)) (S : Finset (Fin 24)),
        IsDicutShore D13_superSource U →
        (dicut D13_superSource U).filter (fun a => a.val < 12) = S →
        (∑ a ∈ S, zStar2 a) = 2 → ∑ a ∈ S, x a = 1 := by
      intro U S hU hS hvalN
      have hval : ∑ a ∈ S, zStar_stage3 a = 1 := by
        have hR : (∑ a ∈ S, (zStar2 a : ℝ)) = 2 := by exact_mod_cast hvalN
        have hsum : ∑ a ∈ S, zStar_stage3 a = (∑ a ∈ S, (zStar2 a : ℝ)) / 2 := by
          simp only [zStar_stage3, div_eq_mul_inv, ← Finset.sum_mul]
        linarith
      have hlo_x : 1 ≤ ∑ a ∈ S, x a := by rw [← hS, ← hsum_pos x hx U]; exact (hx.2 U hU).1
      have hlo_y : 1 ≤ ∑ a ∈ S, y a := by rw [← hS, ← hsum_pos y hy U]; exact (hy.2 U hU).1
      have havg : (∑ a ∈ S, x a + ∑ a ∈ S, y a) / 2 = ∑ a ∈ S, zStar_stage3 a := by
        rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [← div_eq_mul_inv]; exact hmid a
      linarith
    have htight_hi : ∀ (U : Finset (Fin 13)) (S : Finset (Fin 24)),
        IsDicutShore D13_superSource U →
        (dicut D13_superSource U).filter (fun a => a.val < 12) = S →
        (∑ a ∈ S, zStar2 a) + 2 = 2 * S.card → ∑ a ∈ S, x a = (S.card : ℝ) - 1 := by
      intro U S hU hS hvalN
      have hval : ∑ a ∈ S, zStar_stage3 a = (S.card : ℝ) - 1 := by
        have hR : (∑ a ∈ S, (zStar2 a : ℝ)) + 2 = 2 * (S.card : ℝ) := by exact_mod_cast hvalN
        have hsum : ∑ a ∈ S, zStar_stage3 a = (∑ a ∈ S, (zStar2 a : ℝ)) / 2 := by
          simp only [zStar_stage3, div_eq_mul_inv, ← Finset.sum_mul]
        linarith
      have hc : cutCap D13_superSource w_stage3 U = S.card := by rw [hcap_eq_card, hS]
      have hhi_x : ∑ a ∈ S, x a ≤ (S.card : ℝ) - 1 := by
        rw [← hc, ← hS, ← hsum_pos x hx U]; exact (hx.2 U hU).2
      have hhi_y : ∑ a ∈ S, y a ≤ (S.card : ℝ) - 1 := by
        rw [← hc, ← hS, ← hsum_pos y hy U]; exact (hy.2 U hU).2
      have havg : (∑ a ∈ S, x a + ∑ a ∈ S, y a) / 2 = ∑ a ∈ S, zStar_stage3 a := by
        rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [← div_eq_mul_inv]; exact hmid a
      linarith
    have hU1_sh : IsDicutShore D13_superSource {0, 1, 2, 3, 4, 5, 12} :=
      isDicutShore_of_mem_dec 0 6 (by simp) (by simp) (by
        intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; revert a; decide)
    have hU1_pos : (dicut D13_superSource {0, 1, 2, 3, 4, 5, 12}).filter (fun a => a.val < 12) =
        {1, 4, 7} := by
      ext a
      simp only [dicut, mem_outArcs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      revert a; decide
    have hU2_sh : IsDicutShore D13_superSource {0, 1, 2, 7, 8, 9, 12} :=
      isDicutShore_of_mem_dec 0 6 (by simp) (by simp) (by
        intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; revert a; decide)
    have hU2_pos : (dicut D13_superSource {0, 1, 2, 7, 8, 9, 12}).filter (fun a => a.val < 12) =
        {1, 3, 8, 11} := by
      ext a
      simp only [dicut, mem_outArcs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      revert a; decide
    have hU3_sh : IsDicutShore D13_superSource {2, 12} :=
      isDicutShore_of_mem_dec 2 0 (by simp) (by simp) (by
        intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; revert a; decide)
    have hU3_pos : (dicut D13_superSource {2, 12}).filter (fun a => a.val < 12) =
        {3, 4, 9, 11} := by
      ext a
      simp only [dicut, mem_outArcs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      revert a; decide
    have hU5_sh : IsDicutShore D13_superSource ({8}ᶜ) :=
      isDicutShore_of_mem_dec 0 8 (by simp) (by simp) (by
        intro a; simp only [Finset.mem_compl, Finset.mem_singleton]; revert a; decide)
    have hU5_pos : (dicut D13_superSource ({8}ᶜ)).filter (fun a => a.val < 12) = {4, 5} := by
      ext a
      simp only [dicut, mem_outArcs, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_singleton]
      revert a; decide
    have hU6_sh : IsDicutShore D13_superSource {0, 4, 5, 12} :=
      isDicutShore_of_mem_dec 0 6 (by simp) (by simp) (by
        intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; revert a; decide)
    have hU6_pos : (dicut D13_superSource {0, 4, 5, 12}).filter (fun a => a.val < 12) =
        {0, 1, 7, 10} := by
      ext a
      simp only [dicut, mem_outArcs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      revert a; decide
    have hU1 := htight_hi _ _ hU1_sh hU1_pos (by decide)
    have hU2 := htight_lo _ _ hU2_sh hU2_pos (by decide)
    have hU3 := htight_lo _ _ hU3_sh hU3_pos (by decide)
    have hU4 := htight_lo _ _ hU4_shore hU4_pos (by decide)
    have hU5 := htight_lo _ _ hU5_sh hU5_pos (by decide)
    have hU6 := htight_hi _ _ hU6_sh hU6_pos (by decide)
    norm_num at hU1 hU2 hU3 hU4 hU5 hU6
    have hx1 : x 1 = 1 / 2 := by linarith
    have hx4 : x 4 = 1 / 2 := by linarith
    have hx11 : x 11 = 1 / 2 := by linarith
    have hx2 : x 2 = 1 / 2 := by linarith
    have hx5 : x 5 = 1 / 2 := by linarith
    have hx0 : x 0 = 1 / 2 := by linarith
    have hz0_hi : ∀ a : Fin 24, ¬ a.val < 12 → zStar2 a = 0 := by decide
    have hx_eq : x = zStar_stage3 := by
      funext a
      by_cases hlt : a.val < 12
      · rcases a with ⟨n, hn⟩
        dsimp only at hlt
        have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
            n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl
        · change x 0 = _; rw [hx0]; norm_num [zStar_stage3, zStar2]
        · change x 1 = _; rw [hx1]; norm_num [zStar_stage3, zStar2]
        · change x 2 = _; rw [hx2]; norm_num [zStar_stage3, zStar2]
        · change x 3 = _; rw [hx3]; norm_num [zStar_stage3, zStar2]
        · change x 4 = _; rw [hx4]; norm_num [zStar_stage3, zStar2]
        · change x 5 = _; rw [hx5]; norm_num [zStar_stage3, zStar2]
        · change x 6 = _; rw [hx6]; norm_num [zStar_stage3, zStar2]
        · change x 7 = _; rw [hx7]; norm_num [zStar_stage3, zStar2]
        · change x 8 = _; rw [hx8]; norm_num [zStar_stage3, zStar2]
        · change x 9 = _; rw [hx9]; norm_num [zStar_stage3, zStar2]
        · change x 10 = _; rw [hx10]; norm_num [zStar_stage3, zStar2]
        · change x 11 = _; rw [hx11]; norm_num [zStar_stage3, zStar2]
      · have h0 : zStar2 a = 0 := hz0_hi a hlt
        rw [hlock0 a h0]; simp [zStar_stage3, h0]
    refine ⟨hx_eq, funext fun a => ?_⟩
    have hxa : x a = zStar_stage3 a := congrFun hx_eq a
    linarith [hmid a]
  exact ⟨⟨hsrc12, huniq_src, hreach12⟩, ⟨htau2, hU4_shore, hU4_cap⟩,
    hpack2, hz_mem, hz_nonint, hz_ext⟩

/--
info: 'DATG.Targets.PlanarNLEulerianDijoin.stage3_superSource_separation_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stage3_superSource_separation_certified

end Section5CertifiedWitnesses

end DATG.Targets.PlanarNLEulerianDijoin
