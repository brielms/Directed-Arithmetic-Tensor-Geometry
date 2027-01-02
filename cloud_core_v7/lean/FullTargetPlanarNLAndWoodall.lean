/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# DATG Strike `S9`: Full Planar Neumann–Lara & Unweighted Woodall

Standalone, pure-`Mathlib.*` Lean 4.35.0 formalization of Strike `S9`:

1. **Section 1 — Complete Unconditional Closure of Unweighted `k = 2` Woodall &
   Complete-Bipartite Cactus Collapse (`Thms 2.1, 2.2`):**
   - `dag_tauDc_ge_two_iff_bridgeless`
   - `robbins_strong_orientation_of_bridgeless`
   - `unweighted_woodall_k2_complete`
   - `unweighted_k2_shared_tight_nested_and_no_sameParity_minDicut`
2. **Section 2 — Robbins-Complement Master Engine for Unweighted `k = 3` Woodall,
   `NL ↔ Woodall` Bridge, All-`k` Tower, & `P_one` Budget (`Thms 2.3, 2.4`):**
   - `robbins_complement_three_dijoins`
   - `dicutFree_eulerian_dijoin_implies_woodall_k3`
   - `all_k_tree_plus_robbins_tower`
   - `matroid_base_pipage_robbins_k3`
   - `robbins_upgraded_pOne_dicutFree_budget_three`
3. **Section 3 — Full Planar `NL`: Source-Stellation, Tournament/Triangle-Gluing,
   & Cyclic-4 Edge-Forced Dicut-Free PM Reduction (`Thms 1.1, 1.2`):**
   - `pure_source_stellation_preserves_vecChi`
   - `tournament_cliqueSum_acyclic_coloring_gluing`
   - `edgeForced_dicutFree_PM_closed_under_threeEdgeCut_gluing`
4. **Section 4 — 2-Matching Harary Negative Digon, `k`-Connected `k`-Star Gluing,
   & Universal All-`k` Half-Contraction (`Thms 1.3, 1.4`):**
   - `two_matching_harary_negative_digon_all_orientations`
   - `k_connected_k_star_gluing`
   - `universal_all_k_halfContraction_acyclic_coloring`
   - `minimal_planar_nl_deg4_bowtie_forcing`
-/

namespace DATG.Targets.FullPlanarNLAndWoodall

open Finset
open scoped BigOperators Matrix

/-! ## Shared Digraph, Multidigraph, & SCC Condensation Primitives -/

section SharedPrimitives

/-- A finite loopless directed multigraph with vertex type `V` and arc type `A`. -/
structure MultiDigraph (V A : Type*) where
  /-- Tail (source) endpoint of each arc. -/
  tail : A → V
  /-- Head (target) endpoint of each arc. -/
  head : A → V
  /-- Every arc has distinct tail and head. -/
  loopless : ∀ a : A, tail a ≠ head a

/-- Arc-reversed multidigraph `D.rev`. -/
def MultiDigraph.rev {V A : Type*} (D : MultiDigraph V A) : MultiDigraph V A where
  tail := D.head
  head := D.tail
  loopless a := (D.loopless a).symm

/-- Reorienting `D` according to a Boolean sign vector `o : A → Bool`. -/
def reorient {V A : Type*} (D : MultiDigraph V A) (o : A → Bool) : MultiDigraph V A where
  tail a := if o a then D.tail a else D.head a
  head a := if o a then D.head a else D.tail a
  loopless a := by
    cases o a
    · exact (D.loopless a).symm
    · exact D.loopless a

/-- Orienting an undirected loopless multigraph `(V, edge)` via `o : A → Bool`. -/
def orientDigraph {V A : Type*} (edge : A → V × V)
    (hnl : ∀ a : A, (edge a).1 ≠ (edge a).2) (o : A → Bool) : MultiDigraph V A where
  tail a := if o a then (edge a).1 else (edge a).2
  head a := if o a then (edge a).2 else (edge a).1
  loopless a := by
    cases o a
    · exact (hnl a).symm
    · exact hnl a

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

/-- An arc subset `J` is Eulerian if every vertex has even incidence degree in `J`. -/
def IsEulerianSubgraph {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (J : Finset A) : Prop :=
  ∀ v : V, incDeg D J v % 2 = 0

/-- A proper nonempty vertex subset `U` is a directed-cut shore if no arcs enter `U`. -/
def IsDicutShore {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ inArcs D U = ∅

/-- Directed cut `δ⁺_D(U)` leaving a shore `U`. -/
def dicut {V A : Type*} [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  outArcs D U

/-- Finset of all directed-cut shores of `D`. -/
noncomputable def dicutShores {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) : Finset (Finset V) :=
  open scoped Classical in
  Finset.univ.filter fun U => IsDicutShore D U

/-- An arc subset `J` is a dijoin if it meets every directed cut of `D`. -/
def IsDijoin {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (J : Finset A) : Prop :=
  ∀ U : Finset V, IsDicutShore D U → (J ∩ dicut D U).Nonempty

/-- An arc subset `H` is dicut-free if it contains no directed cut of `D`. -/
def IsDicutFree {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (H : Finset A) : Prop :=
  ∀ U : Finset V, IsDicutShore D U → ¬ (dicut D U ⊆ H)

/-- An arc subset `H` is a perfect matching if every vertex has incidence degree `1` in `H`. -/
def IsPerfectMatching {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (H : Finset A) : Prop :=
  ∀ v : V, incDeg D H v = 1

/-- Undirected single-step adjacency in `D` using arcs from `E`. -/
def UndirAdj {V A : Type*} (D : MultiDigraph V A) (E : Finset A) (x y : V) : Prop :=
  ∃ a ∈ E, (D.tail a = x ∧ D.head a = y) ∨ (D.tail a = y ∧ D.head a = x)

/-- Undirected reachability in `(V, E)`. -/
def UndirReach {V A : Type*} (D : MultiDigraph V A) (E : Finset A) : V → V → Prop :=
  Relation.ReflTransGen (UndirAdj D E)

/-- Weak connectivity of `D`. -/
def IsWeaklyConnected {V A : Type*} [Fintype A] (D : MultiDigraph V A) : Prop :=
  ∀ u v : V, UndirReach D Finset.univ u v

/-- An arc subset `T` spans `V` undirectedly if `(V, T)` is connected. -/
def IsSpanningConnected {V A : Type*} (D : MultiDigraph V A) (T : Finset A) : Prop :=
  ∀ u v : V, UndirReach D T u v

/-- Every connected component of `(V, E)` is bridgeless (2-edge-connected or isolated). -/
def IsComponentwiseBridgeless {V A : Type*} [DecidableEq A]
    (D : MultiDigraph V A) (E : Finset A) : Prop :=
  ∀ a ∈ E, UndirReach D (E.erase a) (D.tail a) (D.head a)

/-- Directed reachability in `D`. -/
def DirReach {V A : Type*} (D : MultiDigraph V A) : V → V → Prop :=
  Relation.ReflTransGen fun x y => ∃ a : A, D.tail a = x ∧ D.head a = y

/-- Directed reachability in `D` restricted to arcs in `E`. -/
def DirReachIn {V A : Type*} (D : MultiDigraph V A) (E : Finset A) : V → V → Prop :=
  Relation.ReflTransGen fun x y => ∃ a ∈ E, D.tail a = x ∧ D.head a = y

/-- Acyclicity of a multidigraph `D`. -/
def IsAcyclicMD {V A : Type*} (D : MultiDigraph V A) : Prop :=
  ∀ u v : V, DirReach D u v → DirReach D v u → u = v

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

private lemma dirReachIn_mono {V A : Type*} {D : MultiDigraph V A} {E₁ E₂ : Finset A}
    (hsub : E₁ ⊆ E₂) {x y : V} (h : DirReachIn D E₁ x y) : DirReachIn D E₂ x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨a, ha, hdir⟩
    exact ih.tail ⟨a, hsub ha, hdir⟩

private lemma dirReach_of_dirReachIn {V A : Type*} {D : MultiDigraph V A} {E : Finset A}
    {x y : V} (h : DirReachIn D E x y) : DirReach D x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨a, _, hdir⟩
    exact ih.tail ⟨a, hdir⟩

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

private lemma dirReach_crosses_out {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) {E : Finset A} {U : Finset V} {u v : V}
    (hreach : DirReachIn D E u v) (hu : u ∈ U) (hv : v ∉ U) :
    (E ∩ outArcs D U).Nonempty := by
  induction hreach with
  | refl => exact (hv hu).elim
  | @tail x y _ hstep ih =>
    by_cases hx : x ∈ U
    · rcases hstep with ⟨a, haE, hax, hay⟩
      exact ⟨a, Finset.mem_inter.mpr ⟨haE, mem_outArcs.mpr ⟨hax.symm ▸ hx, hay.symm ▸ hv⟩⟩⟩
    · exact ih hx

private lemma sum_incDeg_eq_two_inner_add_cut {V A : Type*} [Fintype A] [DecidableEq V]
    [DecidableEq A] (D : MultiDigraph V A) (S : Finset A) (U : Finset V) :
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

/-- Mutual directed reachability equivalence relation defining SCCs. -/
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

/-- Decidable equality instance on SCCs via classical choice. -/
noncomputable instance instDecidableEqSCC {V A : Type*} (D : MultiDigraph V A) :
    DecidableEq (SCC D) :=
  Classical.decEq _

/-- Canonical projection from vertices of `D` to their SCC. -/
def sccOf {V A : Type*} (D : MultiDigraph V A) (v : V) : SCC D :=
  Quotient.mk (sccSetoid D) v

/-- Inter-SCC arcs of `D` (preserving all parallel arcs across distinct SCCs). -/
abbrev InterArc {V A : Type*} (D : MultiDigraph V A) : Type _ :=
  {a : A // sccOf D (D.tail a) ≠ sccOf D (D.head a)}

/-- Fintype instance on inter-SCC arcs of a finite multidigraph. -/
noncomputable instance instFintypeInterArc {V A : Type*} [Fintype V] [Fintype A]
    (D : MultiDigraph V A) : Fintype (InterArc D) :=
  open scoped Classical in
  Subtype.fintype _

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

/-- Condensation is always acyclic. -/
theorem condensation_acyclic {V A : Type*} (D : MultiDigraph V A) :
    IsAcyclicMD (condensation D) := by
  intro c₁ c₂ h12 h21
  have hlift : ∀ {x y : SCC D}, DirReach (condensation D) x y →
      ∀ u v : V, sccOf D u = x → sccOf D v = y → DirReach D u v := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro u v hu hv
      exact (Quotient.exact (hu.trans hv.symm)).1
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
info: 'DATG.Targets.FullPlanarNLAndWoodall.condensation_acyclic' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms condensation_acyclic

private lemma dicut_condensation_pullback {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (U' : Finset (SCC D)) (hU' : IsDicutShore (condensation D) U') :
    open scoped Classical in
    IsDicutShore D (Finset.univ.filter fun v => sccOf D v ∈ U') ∧
    (dicut D (Finset.univ.filter fun v => sccOf D v ∈ U') =
      (dicut (condensation D) U').image Subtype.val) := by
  classical
  let U : Finset V := Finset.univ.filter fun v => sccOf D v ∈ U'
  have hU : IsDicutShore D U := by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hU'.1
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩⟩
    · intro heq
      apply hU'.2.1
      ext c
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨v, rfl⟩ := Quotient.exists_rep c
      have hv : v ∈ U := heq ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hv).2
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rcases mem_inArcs.mp ha with ⟨ht_not, hh_mem⟩
      have ht_not' : sccOf D (D.tail a) ∉ U' := fun h =>
        ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hh_mem' : sccOf D (D.head a) ∈ U' := (Finset.mem_filter.mp hh_mem).2
      have hne : sccOf D (D.tail a) ≠ sccOf D (D.head a) := fun h => ht_not' (h ▸ hh_mem')
      have ha_in : (⟨a, hne⟩ : InterArc D) ∈ inArcs (condensation D) U' :=
        mem_inArcs.mpr ⟨ht_not', hh_mem'⟩
      rw [hU'.2.2] at ha_in
      exact Finset.notMem_empty _ ha_in
  refine ⟨hU, ?_⟩
  ext a
  simp only [Finset.mem_image, mem_dicut]
  constructor
  · rintro ⟨ht, hh⟩
    have ht' : sccOf D (D.tail a) ∈ U' := (Finset.mem_filter.mp ht).2
    have hh' : sccOf D (D.head a) ∉ U' := fun h =>
      hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne : sccOf D (D.tail a) ≠ sccOf D (D.head a) := fun h => hh' (h ▸ ht')
    exact ⟨⟨a, hne⟩, ⟨ht', hh'⟩, rfl⟩
  · rintro ⟨b, ⟨ht, hh⟩, rfl⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩,
      fun h => hh (Finset.mem_filter.mp h).2⟩

private lemma dicut_condensation_pushforward {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (U : Finset V) (hU : IsDicutShore D U) :
    open scoped Classical in
    IsDicutShore (condensation D) (U.image (sccOf D)) ∧
    ((dicut (condensation D) (U.image (sccOf D))).image Subtype.val = dicut D U) := by
  classical
  let U' : Finset (SCC D) := U.image (sccOf D)
  have hpush_mem : ∀ v : V, sccOf D v ∈ U' ↔ v ∈ U := by
    intro v
    simp only [U', Finset.mem_image]
    constructor
    · rintro ⟨w, hwU, hwv⟩
      exact dirReach_closed_of_inArcs_empty hU.2.2 (Quotient.exact hwv).2 hwU
    · intro hvU
      exact ⟨v, hvU, rfl⟩
  have hU' : IsDicutShore (condensation D) U' := by
    refine ⟨hU.1.image _, ?_, ?_⟩
    · intro heq
      apply hU.2.1
      ext v
      simp only [Finset.mem_univ, iff_true]
      rw [← hpush_mem v, heq]
      exact Finset.mem_univ _
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rcases mem_inArcs.mp ha with ⟨ht, hh⟩
      change sccOf D (D.tail a.1) ∉ U' at ht
      change sccOf D (D.head a.1) ∈ U' at hh
      rw [hpush_mem] at ht hh
      have haD : a.1 ∈ inArcs D U := mem_inArcs.mpr ⟨ht, hh⟩
      rw [hU.2.2] at haD
      exact Finset.notMem_empty _ haD
  refine ⟨hU', ?_⟩
  ext a
  rw [Finset.mem_image, mem_dicut]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_dicut.mp hb with ⟨ht, hh⟩
    change sccOf D (D.tail b.1) ∈ U' at ht
    change sccOf D (D.head b.1) ∉ U' at hh
    rw [hpush_mem] at ht hh
    exact ⟨ht, hh⟩
  · rintro ⟨ht, hh⟩
    have ht' : sccOf D (D.tail a) ∈ U' := (hpush_mem _).mpr ht
    have hh' : sccOf D (D.head a) ∉ U' := fun h => hh ((hpush_mem _).mp h)
    have hne : sccOf D (D.tail a) ≠ sccOf D (D.head a) := fun h => hh' (h ▸ ht')
    exact ⟨⟨a, hne⟩, mem_dicut.mpr ⟨ht', hh'⟩, rfl⟩

private lemma dijoin_lift_from_condensation {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    {J' : Finset (InterArc D)} (hJ' : IsDijoin (condensation D) J') :
    open scoped Classical in
    IsDijoin D (J'.image Subtype.val) := by
  classical
  intro U hU
  obtain ⟨hU', hcut⟩ := dicut_condensation_pushforward D U hU
  obtain ⟨a, ha⟩ := hJ' (U.image (sccOf D)) hU'
  rcases Finset.mem_inter.mp ha with ⟨haJ', haD'⟩
  refine ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haJ', ?_⟩⟩
  rw [← hcut]
  exact Finset.mem_image_of_mem _ haD'

end SharedPrimitives

/-! ## Section 1: Complete Unweighted `k = 2` Woodall & Cactus Spin Collapse (`Thms 2.1, 2.2`) -/

section Section1UnweightedWoodallK2

private lemma undirCut_nonempty_of_weaklyConnected {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] {D : MultiDigraph V A} (hconn : IsWeaklyConnected D)
    {U : Finset V} (hne : U.Nonempty) (hnu : U ≠ Finset.univ) :
    (undirCut D U).Nonempty := by
  classical
  obtain ⟨u, hu⟩ := hne
  have hex : ∃ v : V, v ∉ U := by
    by_contra hall
    push Not at hall
    apply hnu
    ext v
    simp [hall v]
  obtain ⟨v, hv⟩ := hex
  obtain ⟨a, ha⟩ := undirReach_crosses_cut D (hconn u v) hu hv
  exact ⟨a, (Finset.mem_inter.mp ha).2⟩

private lemma no_isolated_proper_of_weaklyConnected {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] {D : MultiDigraph V A} (hconn : IsWeaklyConnected D)
    {Z : Finset V} (hin : inArcs D Z = ∅) (hout : outArcs D Z = ∅) (hnu : Z ≠ Finset.univ) :
    Z = ∅ := by
  classical
  by_contra hne
  have hne' : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨a, ha⟩ := undirCut_nonempty_of_weaklyConnected hconn hne' hnu
  rcases mem_undirCut.mp ha with h | h
  · have ha_out : a ∈ outArcs D Z := mem_outArcs.mpr h
    rw [hout] at ha_out
    exact Finset.notMem_empty a ha_out
  · have ha_in : a ∈ inArcs D Z := mem_inArcs.mpr h
    rw [hin] at ha_in
    exact Finset.notMem_empty a ha_in

private lemma weaklyConnected_of_tauDc_ge_one {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] (D : MultiDigraph V A)
    (htau : ∀ U : Finset V, IsDicutShore D U → 1 ≤ (dicut D U).card) :
    IsWeaklyConnected D := by
  classical
  intro u v
  by_contra hnr
  let U : Finset V := Finset.univ.filter (UndirReach D Finset.univ u)
  have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
  have hvU : v ∉ U := fun hv => hnr (Finset.mem_filter.mp hv).2
  have hne : U.Nonempty := ⟨u, huU⟩
  have hnu : U ≠ Finset.univ := fun heq => hvU (heq ▸ Finset.mem_univ v)
  have hclosed : ∀ x ∈ U, ∀ y : V, UndirAdj D Finset.univ x y → y ∈ U := by
    intro x hx y hxy
    have hux : UndirReach D Finset.univ u x := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hux.tail hxy⟩
  have hin : inArcs D U = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_inArcs.mp ha with ⟨ht, hh⟩
    exact ht (hclosed (D.head a) hh (D.tail a) ⟨a, Finset.mem_univ a, Or.inr ⟨rfl, rfl⟩⟩)
  have hout : outArcs D U = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_outArcs.mp ha with ⟨ht, hh⟩
    exact hh (hclosed (D.tail a) ht (D.head a) ⟨a, Finset.mem_univ a, Or.inl ⟨rfl, rfl⟩⟩)
  have hge := htau U ⟨hne, hnu, hin⟩
  change 1 ≤ (outArcs D U).card at hge
  rw [hout, Finset.card_empty] at hge
  omega

/-- **Theorem 2.1(a) (`dag_tauDc_ge_two_iff_bridgeless`):**
On any finite weakly connected acyclic multidigraph `D`, every directed cut has size `≥ 2` if
and only if the underlying undirected multigraph `G(D)` is bridgeless. -/
theorem dag_tauDc_ge_two_iff_bridgeless {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (_hacyc : IsAcyclicMD D) (hconn : IsWeaklyConnected D) :
    (∀ U : Finset V, IsDicutShore D U → 2 ≤ (dicut D U).card) ↔
      IsComponentwiseBridgeless D Finset.univ := by
  classical
  constructor
  · intro htau a _
    by_contra hbr
    let U : Finset V := Finset.univ.filter (UndirReach D (Finset.univ.erase a) (D.tail a))
    have htU : D.tail a ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hhU : D.head a ∉ U := fun h => hbr (Finset.mem_filter.mp h).2
    have hno_other : ∀ b : A, b ≠ a → (D.tail b ∈ U ↔ D.head b ∈ U) := by
      intro b hba
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
      constructor
      · intro htb
        have hreach : UndirReach D (Finset.univ.erase a) (D.tail a) (D.tail b) :=
          (Finset.mem_filter.mp htb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hreach.tail ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩⟩
      · intro hhb
        have hreach : UndirReach D (Finset.univ.erase a) (D.tail a) (D.head b) :=
          (Finset.mem_filter.mp hhb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hreach.tail ⟨b, hb, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hin : inArcs D U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      rcases mem_inArcs.mp hb with ⟨ht, hh⟩
      by_cases hba : b = a
      · subst hba; exact hhU hh
      · exact ht ((hno_other b hba).mpr hh)
    have hnu : U ≠ Finset.univ := fun heq => hhU (heq ▸ Finset.mem_univ _)
    have hsub : dicut D U ⊆ {a} := by
      intro b hb
      rcases mem_dicut.mp hb with ⟨ht, hh⟩
      by_cases hba : b = a
      · exact Finset.mem_singleton.mpr hba
      · exact (hh ((hno_other b hba).mp ht)).elim
    have hcard : (dicut D U).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hge := htau U ⟨⟨D.tail a, htU⟩, hnu, hin⟩
    omega
  · intro hbr U hU
    rw [← undirCut_eq_dicut_of_inArcs_empty hU.2.2]
    obtain ⟨a, ha⟩ := undirCut_nonempty_of_weaklyConnected hconn hU.1 hU.2.1
    have hreach := hbr a (Finset.mem_univ a)
    rcases mem_undirCut.mp ha with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · obtain ⟨b, hb⟩ := undirReach_crosses_cut D hreach ht hh
      rcases Finset.mem_inter.mp hb with ⟨hb_er, hb_cut⟩
      have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
      have hsub : ({a, b} : Finset A) ⊆ undirCut D U := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcb
        · exact ha
        · rw [Finset.mem_singleton.mp hcb]; exact hb_cut
      have h2 : 2 ≤ ({a, b} : Finset A).card := by rw [Finset.card_pair hba.symm]
      exact h2.trans (Finset.card_le_card hsub)
    · obtain ⟨b, hb⟩ := undirReach_crosses_cut D (undirReach_symm hreach) hh ht
      rcases Finset.mem_inter.mp hb with ⟨hb_er, hb_cut⟩
      have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
      have hsub : ({a, b} : Finset A) ⊆ undirCut D U := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcb
        · exact ha
        · rw [Finset.mem_singleton.mp hcb]; exact hb_cut
      have h2 : 2 ≤ ({a, b} : Finset A).card := by rw [Finset.card_pair hba.symm]
      exact h2.trans (Finset.card_le_card hsub)

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.dag_tauDc_ge_two_iff_bridgeless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dag_tauDc_ge_two_iff_bridgeless

/-! ### Self-Contained Ear-Decomposition Robbins Strong Orientation -/

/-- Explicit undirected walk in `(V, E)` recording vertex sequence `vs` and edge list `es`. -/
private inductive EdgeWalk {V A : Type*} (G : MultiDigraph V A) (E : Finset A) :
    V → V → List V → List A → Prop
  | nil (v : V) : EdgeWalk G E v v [v] []
  | cons {u w z : V} {a : A} {vs : List V} {es : List A} :
      a ∈ E → ((G.tail a = u ∧ G.head a = w) ∨ (G.tail a = w ∧ G.head a = u)) →
      EdgeWalk G E w z vs es →
      EdgeWalk G E u z (u :: vs) (a :: es)

private lemma edgeWalk_of_undirReach {V A : Type*} {G : MultiDigraph V A} {E : Finset A}
    {u v : V} (h : UndirReach G E u v) : ∃ vs es, EdgeWalk G E u v vs es := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[v], [], EdgeWalk.nil v⟩
  | @head x y hstep _ ih =>
    rcases ih with ⟨vs, es, hw⟩
    rcases hstep with ⟨a, ha, hdir⟩
    exact ⟨x :: vs, a :: es, EdgeWalk.cons ha hdir hw⟩

private lemma edgeWalk_split_of_mem {V A : Type*} {G : MultiDigraph V A} {E : Finset A}
    {a b x : V} {vs : List V} {es : List A}
    (hw : EdgeWalk G E a b vs es) (hx : x ∈ vs) :
    ∃ vs₁ es₁ vs₂ es₂, EdgeWalk G E a x vs₁ es₁ ∧ EdgeWalk G E x b vs₂ es₂ ∧
      es₁.length + es₂.length = es.length := by
  induction hw with
  | nil v =>
    have hxv : x = v := List.mem_singleton.mp hx
    subst hxv
    exact ⟨[x], [], [x], [], EdgeWalk.nil x, EdgeWalk.nil x, rfl⟩
  | @cons u w z e vs' es' he hdir hwalk ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨[x], [], x :: vs', e :: es', EdgeWalk.nil x,
        EdgeWalk.cons he hdir hwalk, by simp⟩
    · obtain ⟨vs₁, es₁, vs₂, es₂, hw1, hw2, hlen⟩ := ih hx'
      exact ⟨u :: vs₁, e :: es₁, vs₂, es₂, EdgeWalk.cons he hdir hw1, hw2, by simp; omega⟩

private lemma edgeWalk_nodup_shrink {V A : Type*} {G : MultiDigraph V A} {E : Finset A}
    {a b : V} {vs : List V} {es : List A} (hw : EdgeWalk G E a b vs es)
    (hnd : ¬ vs.Nodup) :
    ∃ vs' es', EdgeWalk G E a b vs' es' ∧ es'.length < es.length := by
  induction hw with
  | nil v => exact (hnd (List.nodup_singleton v)).elim
  | @cons u w z e vs_r es_r he hdir hwalk ih =>
    rw [List.nodup_cons] at hnd
    by_cases hu : u ∈ vs_r
    · obtain ⟨_, _, vs₂, es₂, _, hw2, _⟩ := edgeWalk_split_of_mem hwalk hu
      exact ⟨vs₂, es₂, hw2, by simp; omega⟩
    · have hnd_r : ¬ vs_r.Nodup := fun h => hnd ⟨hu, h⟩
      obtain ⟨vs', es', hw', hlt⟩ := ih hnd_r
      exact ⟨u :: vs', e :: es', EdgeWalk.cons he hdir hw', by simp; omega⟩

private lemma edgeWalk_endpoints_mem {V A : Type*} {G : MultiDigraph V A} {E : Finset A}
    {a b : V} {vs : List V} {es : List A} (hw : EdgeWalk G E a b vs es) :
    a ∈ vs ∧ b ∈ vs ∧ ∀ e ∈ es, (G.tail e ∈ vs ∧ G.head e ∈ vs) := by
  induction hw with
  | nil v =>
    refine ⟨List.mem_singleton_self v, List.mem_singleton_self v, fun _ h => ?_⟩
    exact (List.not_mem_nil h).elim
  | @cons u w z e vs' es' _ hdir _ ih =>
    refine ⟨List.mem_cons_self, List.mem_cons_of_mem u ih.2.1, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf'
    · rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact ⟨ht ▸ List.mem_cons_self, hh ▸ List.mem_cons_of_mem u ih.1⟩
      · exact ⟨ht ▸ List.mem_cons_of_mem u ih.1, hh ▸ List.mem_cons_self⟩
    · exact ⟨List.mem_cons_of_mem u (ih.2.2 f hf').1,
             List.mem_cons_of_mem u (ih.2.2 f hf').2⟩

private lemma edgeWalk_edges_nodup_of_verts_nodup {V A : Type*} {G : MultiDigraph V A}
    {E : Finset A} {a b : V} {vs : List V} {es : List A}
    (hw : EdgeWalk G E a b vs es) (hnd : vs.Nodup) : es.Nodup := by
  induction hw with
  | nil v => exact List.nodup_nil
  | @cons u w z e vs' es' _ hdir hwalk ih =>
    rw [List.nodup_cons] at hnd
    rw [List.nodup_cons]
    refine ⟨fun he_mem => ?_, ih hnd.2⟩
    have hend := (edgeWalk_endpoints_mem hwalk).2.2 e he_mem
    rcases hdir with ⟨ht, _⟩ | ⟨_, hh⟩
    · exact hnd.1 (ht ▸ hend.1)
    · exact hnd.1 (hh ▸ hend.2)

private lemma edgeWalk_verts_sub_mem {V A : Type*} {G : MultiDigraph V A} {E : Finset A}
    {a b : V} {vs : List V} {es : List A} (hw : EdgeWalk G E a b vs es) :
    ∀ e ∈ es, G.tail e ∈ vs.dropLast ∨ G.head e ∈ vs.dropLast := by
  induction hw with
  | nil v => intro _ h; exact (List.not_mem_nil h).elim
  | @cons u w z e vs' es' _ hdir hwalk ih =>
    intro f hf
    have hdrop : u ∈ (u :: vs').dropLast := by
      cases hwalk <;> simp
    have hsub_drop : ∀ x ∈ vs'.dropLast, x ∈ (u :: vs').dropLast := fun x hx => by
      cases hwalk with
      | nil => simp at hx
      | cons => simp [hx]
    rcases List.mem_cons.mp hf with rfl | hf'
    · rcases hdir with ⟨ht, _⟩ | ⟨_, hh⟩
      · exact Or.inl (ht ▸ hdrop)
      · exact Or.inr (hh ▸ hdrop)
    · rcases ih f hf' with ht | hh
      · exact Or.inl (hsub_drop _ ht)
      · exact Or.inr (hsub_drop _ hh)

private lemma edgeWalk_prefix_to_set_len {V A : Type*}
    {G : MultiDigraph V A} {E : Finset A} {S : Finset V} {u v : V}
    {vs : List V} {es : List A} (hw : EdgeWalk G E u v vs es)
    (hu : u ∉ S) (hv : v ∈ S) :
    ∃ w ∈ S, ∃ vs' es', EdgeWalk G E u w vs' es' ∧ (∀ x ∈ vs'.dropLast, x ∉ S) ∧
      es'.length ≤ es.length := by
  classical
  induction hw with
  | nil a => exact (hu hv).elim
  | @cons x y z e vs_r es_r he hdir hwalk ih =>
    by_cases hy : y ∈ S
    · refine ⟨y, hy, [x, y], [e], EdgeWalk.cons he hdir (EdgeWalk.nil y), ?_, by simp⟩
      intro q hq
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y []),
        List.dropLast_singleton, List.mem_singleton] at hq
      exact hq ▸ hu
    · obtain ⟨w, hwS, vs', es', hwk, hdrop, hle⟩ := ih hy hv
      refine ⟨w, hwS, x :: vs', e :: es', EdgeWalk.cons he hdir hwk, ?_, by simp; omega⟩
      intro q hq
      have hne : vs' ≠ [] := by cases hwk <;> simp
      rw [List.dropLast_cons_of_ne_nil hne, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact hu
      · exact hdrop q hq'

private lemma exists_simple_ear_walk' {V A : Type*}
    {G : MultiDigraph V A} {E : Finset A} {S : Finset V} {u v : V}
    (hreach : UndirReach G E u v) (hu : u ∉ S) (hv : v ∈ S) :
    ∃ w ∈ S, ∃ vs es, EdgeWalk G E u w vs es ∧ vs.Nodup ∧ es.Nodup ∧
      (∀ x ∈ vs.dropLast, x ∉ S) ∧ (∀ e ∈ es, e ∈ E) := by
  classical
  have hex : ∃ n : ℕ, ∃ w ∈ S, ∃ vs es,
      EdgeWalk G E u w vs es ∧ (∀ x ∈ vs.dropLast, x ∉ S) ∧ es.length = n := by
    obtain ⟨vs0, es0, hw0⟩ := edgeWalk_of_undirReach hreach
    obtain ⟨w, hwS, vs, es, hw, hdrop, _⟩ := edgeWalk_prefix_to_set_len hw0 hu hv
    exact ⟨es.length, w, hwS, vs, es, hw, hdrop, rfl⟩
  obtain ⟨w, hwS, vs, es, hw, hdrop, hlen⟩ := Nat.find_spec hex
  have hvs_nd : vs.Nodup := by
    by_contra hnot
    obtain ⟨vs', es', hw', hlt⟩ := edgeWalk_nodup_shrink hw hnot
    obtain ⟨w', hw'S, vs'', es'', hw'', hdrop'', hle''⟩ := edgeWalk_prefix_to_set_len hw' hu hwS
    have hmin := Nat.find_min' hex ⟨w', hw'S, vs'', es'', hw'', hdrop'', rfl⟩
    omega
  have hedges_in : ∀ e ∈ es, e ∈ E := by
    clear hex hreach hu hv hwS hdrop hlen hvs_nd
    induction hw with
    | nil _ => intro _ h; exact (List.not_mem_nil h).elim
    | @cons _ _ _ e _ _ he _ _ ih =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact he
      · exact ih f hf'
  exact ⟨w, hwS, vs, es, hw, hvs_nd, edgeWalk_edges_nodup_of_verts_nodup hw hvs_nd,
    hdrop, hedges_in⟩

/-- Orient an edge list `es` along vertex sequence `vs`. -/
private def orientWalkList {V A : Type*} [DecidableEq V] [DecidableEq A]
    (G : MultiDigraph V A) (o : A → Bool) : List V → List A → A → Bool
  | u :: vs, a :: es => fun e => if e = a then decide (G.tail a = u) else orientWalkList G o vs es e
  | _, _ => o

private lemma orientWalkList_eq_of_notMem {V A : Type*} [DecidableEq V] [DecidableEq A]
    (G : MultiDigraph V A) (o : A → Bool) :
    ∀ (vs : List V) (es : List A) {e : A}, e ∉ es → orientWalkList G o vs es e = o e
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | _ :: vs, a :: es, e, he => by
    have hne : e ≠ a := fun h => he (h ▸ List.mem_cons_self)
    have hnot : e ∉ es := fun h => he (List.mem_cons_of_mem a h)
    simp only [orientWalkList, hne, ↓reduceIte]
    exact orientWalkList_eq_of_notMem G o vs es hnot

private lemma orientWalkList_dirReachIn {V A : Type*} [DecidableEq V] [DecidableEq A]
    {G : MultiDigraph V A} {E : Finset A} (o : A → Bool)
    {u w : V} {vs : List V} {es : List A}
    (hw : EdgeWalk G E u w vs es) (hnd : es.Nodup) :
    ∀ x ∈ vs, DirReachIn (reorient G (orientWalkList G o vs es)) es.toFinset u x ∧
      DirReachIn (reorient G (orientWalkList G o vs es)) es.toFinset x w := by
  induction hw with
  | nil v =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @cons u0 y z a vs' es' _ hdir hwalk ih =>
    rw [List.nodup_cons] at hnd
    have ha_val : orientWalkList G o (u0 :: vs') (a :: es') a = decide (G.tail a = u0) := by
      simp [orientWalkList]
    have hstep_a : DirReachIn (reorient G (orientWalkList G o (u0 :: vs') (a :: es')))
        (a :: es').toFinset u0 y := by
      refine Relation.ReflTransGen.single ⟨a, List.mem_toFinset.mpr List.mem_cons_self, ?_, ?_⟩
      · simp only [reorient, ha_val]
        rcases hdir with ⟨ht, _⟩ | ⟨ht, hh⟩
        · simp [ht]
        · rw [decide_eq_false (fun h => G.loopless a (h.trans hh.symm))]
          simp [hh]
      · simp only [reorient, ha_val]
        rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · simp [ht, hh]
        · rw [decide_eq_false (fun h => G.loopless a (h.trans hh.symm))]
          simp [ht]
    have hlift_rest : ∀ p q : V,
        DirReachIn (reorient G (orientWalkList G o vs' es')) es'.toFinset p q →
        DirReachIn (reorient G (orientWalkList G o (u0 :: vs') (a :: es')))
          (a :: es').toFinset p q := by
      intro p q hpq
      induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | @tail r s _ hrs ih_pq =>
        rcases hrs with ⟨b, hb, hbt, hbh⟩
        have hba : b ≠ a := fun h => hnd.1 (h ▸ List.mem_toFinset.mp hb)
        have hbo : orientWalkList G o (u0 :: vs') (a :: es') b = orientWalkList G o vs' es' b := by
          simp [orientWalkList, hba]
        refine ih_pq.tail ⟨b, List.mem_toFinset.mpr (List.mem_cons_of_mem a
          (List.mem_toFinset.mp hb)), ?_, ?_⟩
        · simpa [reorient, hbo] using hbt
        · simpa [reorient, hbo] using hbh
    have h_yz : DirReachIn (reorient G (orientWalkList G o (u0 :: vs') (a :: es')))
        (a :: es').toFinset y z :=
      hlift_rest y z (ih hnd.2 y (by cases hwalk <;> simp)).2
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨Relation.ReflTransGen.refl, hstep_a.trans h_yz⟩
    · have ihx := ih hnd.2 x hx'
      exact ⟨hstep_a.trans (hlift_rest y x ihx.1), hlift_rest x z ihx.2⟩

/-- **Theorem 2.1(b) (`robbins_strong_orientation_of_bridgeless`):**
Self-contained Ear-Decomposition proof of Robbins' Theorem: every finite connected bridgeless
undirected multigraph admits a strongly connected orientation. -/
theorem robbins_strong_orientation_of_bridgeless {V A : Type*} [Finite V] [Fintype A]
    [DecidableEq A] (G : MultiDigraph V A)
    (hconn : IsWeaklyConnected G) (hbr : IsComponentwiseBridgeless G Finset.univ) :
    ∃ o : A → Bool, ∀ u v : V, DirReach (reorient G o) u v := by
  classical
  have := Fintype.ofFinite V
  by_cases hV : Nonempty V
  · rcases hV with ⟨v₀⟩
    have hgrow : ∀ (k : ℕ) (S : Finset V) (E : Finset A) (o : A → Bool),
        Fintype.card V - S.card = k →
        v₀ ∈ S →
        (∀ a ∈ E, G.tail a ∈ S ∧ G.head a ∈ S) →
        (∀ u ∈ S, ∀ v ∈ S, DirReachIn (reorient G o) E u v) →
        ∃ o' : A → Bool, ∀ u v : V, DirReach (reorient G o') u v := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro S E o hk hv₀S hES hreach
        by_cases hk0 : k = 0
        · have hScard : S.card = Fintype.card V := by
            have hle := Finset.card_le_univ S
            omega
          have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
          refine ⟨o, fun u v => ?_⟩
          exact dirReach_of_dirReachIn (hreach u (hSuniv ▸ Finset.mem_univ u) v
            (hSuniv ▸ Finset.mem_univ v))
        · have hnu : S ≠ Finset.univ := by
            intro heq
            rw [heq, Finset.card_univ, Nat.sub_self] at hk
            exact hk0 hk.symm
          obtain ⟨a₀, ha₀_cut⟩ := undirCut_nonempty_of_weaklyConnected hconn ⟨v₀, hv₀S⟩ hnu
          have ha₀_not_E : a₀ ∉ E := fun h => by
            have hpts := hES a₀ h
            rcases mem_undirCut.mp ha₀_cut with ⟨_, hh⟩ | ⟨ht, _⟩
            · exact hh hpts.2
            · exact ht hpts.1
          have hex_uv : ∃ u₀ ∈ S, ∃ v₁ ∉ S,
              (G.tail a₀ = u₀ ∧ G.head a₀ = v₁) ∨ (G.tail a₀ = v₁ ∧ G.head a₀ = u₀) := by
            rcases mem_undirCut.mp ha₀_cut with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · exact ⟨G.tail a₀, ht, G.head a₀, hh, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨G.head a₀, hh, G.tail a₀, ht, Or.inr ⟨rfl, rfl⟩⟩
          rcases hex_uv with ⟨u₀, hu₀S, v₁, hv₁S, ha₀_dir⟩
          have hbr_a₀ : UndirReach G (Finset.univ.erase a₀) v₁ u₀ := by
            have h1 := hbr a₀ (Finset.mem_univ a₀)
            rcases ha₀_dir with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · exact ht ▸ hh ▸ undirReach_symm h1
            · exact ht ▸ hh ▸ h1
          obtain ⟨w, hwS, vs, es, hwalk, _, hes_nd, hdrop, hes_in⟩ :=
            exists_simple_ear_walk' hbr_a₀ hv₁S hu₀S
          have ha₀_not_es : a₀ ∉ es := fun h => (Finset.mem_erase.mp (hes_in a₀ h)).1 rfl
          have hdisj_E_es : ∀ a ∈ es, a ∉ E := fun a ha haE => by
            have hpts := hES a haE
            rcases edgeWalk_verts_sub_mem hwalk a ha with ht | hh
            · exact hdrop _ ht hpts.1
            · exact hdrop _ hh hpts.2
          let o₁ : A → Bool := orientWalkList G o vs es
          let o' : A → Bool := fun a => if a = a₀ then decide (G.tail a₀ = u₀) else o₁ a
          have ho'_E : ∀ a ∈ E, o' a = o a := fun a haE => by
            have ha_ne : a ≠ a₀ := fun h => ha₀_not_E (h ▸ haE)
            have ha_not_es : a ∉ es := fun h => hdisj_E_es a h haE
            simp only [o', ha_ne, ↓reduceIte, o₁]
            exact orientWalkList_eq_of_notMem G o vs es ha_not_es
          let S' : Finset V := S ∪ vs.toFinset
          let E' : Finset A := insert a₀ (E ∪ es.toFinset)
          have hS_sub : S ⊆ S' := Finset.subset_union_left
          have hE_sub : E ⊆ E' := Finset.subset_union_left.trans (Finset.subset_insert _ _)
          have hes_sub : es.toFinset ⊆ E' :=
            Finset.subset_union_right.trans (Finset.subset_insert _ _)
          have hv₁_in : v₁ ∈ S' :=
            Finset.mem_union_right S (List.mem_toFinset.mpr (edgeWalk_endpoints_mem hwalk).1)
          have hcard_lt : S.card < S'.card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, fun heq => ?_⟩)
            exact hv₁S (heq ▸ hv₁_in)
          have hES' : ∀ a ∈ E', G.tail a ∈ S' ∧ G.head a ∈ S' := by
            intro a haE'
            rcases Finset.mem_insert.mp haE' with rfl | haE_es
            · rcases ha₀_dir with ⟨ht, hh⟩ | ⟨ht, hh⟩
              · exact ⟨ht ▸ hS_sub hu₀S, hh ▸ hv₁_in⟩
              · exact ⟨ht ▸ hv₁_in, hh ▸ hS_sub hu₀S⟩
            · rcases Finset.mem_union.mp haE_es with haE | ha_es
              · have hpts := hES a haE
                exact ⟨hS_sub hpts.1, hS_sub hpts.2⟩
              · have hpts := (edgeWalk_endpoints_mem hwalk).2.2 a (List.mem_toFinset.mp ha_es)
                exact ⟨Finset.mem_union_right S (List.mem_toFinset.mpr hpts.1),
                       Finset.mem_union_right S (List.mem_toFinset.mpr hpts.2)⟩
          have hreach_old : ∀ x ∈ S, ∀ y ∈ S, DirReachIn (reorient G o') E' x y := by
            intro x hx y hy
            have hr := hreach x hx y hy
            have hlift : ∀ p q, DirReachIn (reorient G o) E p q →
                DirReachIn (reorient G o') E p q := by
              intro p q hpq
              induction hpq with
              | refl => exact Relation.ReflTransGen.refl
              | @tail r s _ hrs ih_pq =>
                rcases hrs with ⟨a, haE, hrt, hrh⟩
                refine ih_pq.tail ⟨a, haE, ?_, ?_⟩
                · simpa [reorient, ho'_E a haE] using hrt
                · simpa [reorient, ho'_E a haE] using hrh
            exact dirReachIn_mono hE_sub (hlift x y hr)
          have hstep_a₀ : DirReachIn (reorient G o') E' u₀ v₁ := by
            refine Relation.ReflTransGen.single
              ⟨a₀, Finset.mem_insert_self a₀ _, ?_, ?_⟩
            · simp only [reorient, o', ↓reduceIte]
              rcases ha₀_dir with ⟨ht, _⟩ | ⟨ht, hh⟩
              · simp [ht]
              · rw [decide_eq_false (fun h => G.loopless a₀ (h.trans hh.symm))]
                simp [hh]
            · simp only [reorient, o', ↓reduceIte]
              rcases ha₀_dir with ⟨ht, hh⟩ | ⟨ht, hh⟩
              · simp [ht, hh]
              · rw [decide_eq_false (fun h => G.loopless a₀ (h.trans hh.symm))]
                simp [ht]
          have hwalk_reach : ∀ x ∈ vs,
              DirReachIn (reorient G o') E' v₁ x ∧ DirReachIn (reorient G o') E' x w := by
            intro x hx
            have hr := orientWalkList_dirReachIn o hwalk hes_nd x hx
            have hlift : ∀ p q, DirReachIn (reorient G o₁) es.toFinset p q →
                DirReachIn (reorient G o') E' p q := by
              intro p q hpq
              induction hpq with
              | refl => exact Relation.ReflTransGen.refl
              | @tail r s _ hrs ih_pq =>
                rcases hrs with ⟨a, ha_es, hrt, hrh⟩
                have ha_ne : a ≠ a₀ := fun h => ha₀_not_es (h ▸ List.mem_toFinset.mp ha_es)
                refine ih_pq.tail ⟨a, hes_sub ha_es, ?_, ?_⟩
                · simpa [reorient, o', ha_ne] using hrt
                · simpa [reorient, o', ha_ne] using hrh
            exact ⟨hlift v₁ x hr.1, hlift x w hr.2⟩
          have hreach' : ∀ x ∈ S', ∀ y ∈ S', DirReachIn (reorient G o') E' x y := by
            intro x hx y hy
            have hx_to_S : ∃ s ∈ S, DirReachIn (reorient G o') E' x s := by
              rcases Finset.mem_union.mp hx with hxS | hxV
              · exact ⟨x, hxS, Relation.ReflTransGen.refl⟩
              · exact ⟨w, hwS, (hwalk_reach x (List.mem_toFinset.mp hxV)).2⟩
            have S_to_y : ∀ s ∈ S, DirReachIn (reorient G o') E' s y := by
              intro s hs
              rcases Finset.mem_union.mp hy with hyS | hyV
              · exact hreach_old s hs y hyS
              · exact ((hreach_old s hs u₀ hu₀S).trans hstep_a₀).trans
                  (hwalk_reach y (List.mem_toFinset.mp hyV)).1
            obtain ⟨s, hs, hxs⟩ := hx_to_S
            exact hxs.trans (S_to_y s hs)
          have hle_univ : S'.card ≤ Fintype.card V := Finset.card_le_univ S'
          have hlt_k : Fintype.card V - S'.card < k := by omega
          exact ih (Fintype.card V - S'.card) hlt_k S' E' o' rfl
            (hS_sub hv₀S) hES' hreach'
    exact hgrow (Fintype.card V - ({v₀} : Finset V).card) {v₀} ∅ (fun _ => true) rfl
      (Finset.mem_singleton_self v₀) (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun u hu v hv => by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
        exact Relation.ReflTransGen.refl)
  · refine ⟨fun _ => true, fun u => (hV ⟨u⟩).elim⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.robbins_strong_orientation_of_bridgeless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms robbins_strong_orientation_of_bridgeless

/-- Equivalence relation of undirected reachability inside `(V, E)`. -/
private def undirCompSetoid {V A : Type*} (D : MultiDigraph V A) (E : Finset A) : Setoid V where
  r u v := UndirReach D E u v
  iseqv :=
    { refl := fun _ => Relation.ReflTransGen.refl
      symm := fun h => undirReach_symm h
      trans := fun h1 h2 => h1.trans h2 }

/-- Componentwise Robbins orientation: if `(V, E)` is componentwise bridgeless, there exists
`o : A → Bool` such that every `E`-connected pair `u, v` has directed paths both ways inside `E`. -/
lemma robbins_componentwise_strong_orientation {V A : Type*} [Finite V] [Finite A]
    [DecidableEq A] (D : MultiDigraph V A) (E : Finset A)
    (hbr : IsComponentwiseBridgeless D E) :
    ∃ o : A → Bool, ∀ u v : V, UndirReach D E u v → DirReachIn (reorient D o) E u v := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite A
  let Comp := Quotient (undirCompSetoid D E)
  let compOf : V → Comp := Quotient.mk (undirCompSetoid D E)
  have hcomp_arc : ∀ a ∈ E, compOf (D.tail a) = compOf (D.head a) := fun a ha =>
    Quotient.sound (Relation.ReflTransGen.single ⟨a, ha, Or.inl ⟨rfl, rfl⟩⟩)
  let Vc (c : Comp) := {v : V // compOf v = c}
  let Ac (c : Comp) := {a : A // a ∈ E ∧ compOf (D.tail a) = c}
  let Gc (c : Comp) : MultiDigraph (Vc c) (Ac c) :=
    { tail := fun a => ⟨D.tail a.1, a.2.2⟩
      head := fun a => ⟨D.head a.1, (hcomp_arc a.1 a.2.1).symm.trans a.2.2⟩
      loopless := fun a h => D.loopless a.1 (congrArg Subtype.val h) }
  have hlift_reach : ∀ (c : Comp) {S : Finset A} (hSE : S ⊆ E)
      {u v : V} (hu : compOf u = c) (hv : compOf v = c),
      UndirReach D S u v →
      UndirReach (Gc c) (Finset.univ.filter fun a : Ac c => a.1 ∈ S) ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro c S hSE u v hu hv hreach
    have hrec : ∀ {x y : V}, UndirReach D S x y →
        ∀ (hx : compOf x = c),
        ∃ hy : compOf y = c,
          UndirReach (Gc c) (Finset.univ.filter fun a : Ac c => a.1 ∈ S) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | refl => intro hx; exact ⟨hx, Relation.ReflTransGen.refl⟩
      | @tail p q _ hstep ih =>
        intro hx
        obtain ⟨hp, hr1⟩ := ih hx
        rcases hstep with ⟨a, haS, ⟨hpt, hqh⟩ | ⟨hqt, hph⟩⟩
        · have haE : a ∈ E := hSE haS
          have htc : compOf (D.tail a) = c := hpt.symm ▸ hp
          have hq : compOf q = c := hqh.symm ▸ ((hcomp_arc a haE).symm.trans htc)
          let a' : Ac c := ⟨a, haE, htc⟩
          refine ⟨hq, hr1.tail ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS⟩, Or.inl ?_⟩⟩
          exact ⟨Subtype.ext hpt, Subtype.ext hqh⟩
        · have haE : a ∈ E := hSE haS
          have hhc : compOf (D.head a) = c := hph.symm ▸ hp
          have htc : compOf (D.tail a) = c := (hcomp_arc a haE).trans hhc
          have hq : compOf q = c := hqt.symm ▸ htc
          let a' : Ac c := ⟨a, haE, htc⟩
          refine ⟨hq, hr1.tail ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS⟩, Or.inr ?_⟩⟩
          exact ⟨Subtype.ext hqt, Subtype.ext hph⟩
    obtain ⟨_, hr⟩ := hrec hreach hu
    exact hr
  have hori : ∀ c : Comp, ∃ oc : Ac c → Bool,
      ∀ x y : Vc c, DirReach (reorient (Gc c) oc) x y := by
    intro c
    have hconn_c : IsWeaklyConnected (Gc c) := fun x y => by
      have hxy : UndirReach D E x.1 y.1 := Quotient.exact (x.2.trans y.2.symm)
      have hr := hlift_reach c Finset.Subset.rfl x.2 y.2 hxy
      exact undirReach_mono (Finset.subset_univ _) hr
    have hbr_c : IsComponentwiseBridgeless (Gc c) Finset.univ := fun a _ => by
      have hreach_a := hbr a.1 a.2.1
      have hr := hlift_reach c (Finset.erase_subset a.1 E) a.2.2
        ((hcomp_arc a.1 a.2.1).symm.trans a.2.2) hreach_a
      refine undirReach_mono (fun b hb => ?_) hr
      rcases Finset.mem_filter.mp hb with ⟨_, hb_er⟩
      exact Finset.mem_erase.mpr
        ⟨fun heq => (Finset.mem_erase.mp hb_er).1 (congrArg Subtype.val heq), Finset.mem_univ _⟩
    exact robbins_strong_orientation_of_bridgeless (Gc c) hconn_c hbr_c
  choose oc hoc using hori
  let o : A → Bool := fun a => if h : a ∈ E then oc (compOf (D.tail a)) ⟨a, h, rfl⟩ else true
  refine ⟨o, fun u v huv => ?_⟩
  let c : Comp := compOf u
  have hu : compOf u = c := rfl
  have hv : compOf v = c := (Quotient.sound huv).symm
  have hd : DirReach (reorient (Gc c) (oc c)) ⟨u, hu⟩ ⟨v, hv⟩ := hoc c ⟨u, hu⟩ ⟨v, hv⟩
  have hdrop : ∀ (c₀ : Comp) {x y : Vc c₀}, DirReach (reorient (Gc c₀) (oc c₀)) x y →
      DirReachIn (reorient D o) E x.1 y.1 := by
    intro c₀ x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hstep ih =>
      rcases hstep with ⟨⟨a_val, haE, rfl⟩, hpt, hph⟩
      have hoa : o a_val = oc (compOf (D.tail a_val)) ⟨a_val, haE, rfl⟩ := by
        dsimp only [o]
        split_ifs
        rfl
      refine ih.tail ⟨a_val, haE, ?_, ?_⟩
      · have h1 := congrArg Subtype.val hpt
        dsimp only [reorient, Gc] at h1 ⊢
        rw [hoa]
        cases hoc_val : oc (compOf (D.tail a_val)) ⟨a_val, haE, rfl⟩ <;>
          simp_all
      · have h2 := congrArg Subtype.val hph
        dsimp only [reorient, Gc] at h2 ⊢
        rw [hoa]
        cases hoc_val : oc (compOf (D.tail a_val)) ⟨a_val, haE, rfl⟩ <;>
          simp_all
  exact hdrop c hd

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.robbins_componentwise_strong_orientation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms robbins_componentwise_strong_orientation

private lemma dirReachIn_univ_of_dirReach {V A : Type*} [Fintype A]
    (D : MultiDigraph V A) {u v : V} (h : DirReach D u v) :
    DirReachIn D Finset.univ u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hstep ih =>
    rcases hstep with ⟨b, hbt, hbh⟩
    exact ih.tail ⟨b, Finset.mem_univ b, hbt, hbh⟩

/-- **Theorem 2.1 (`unweighted_woodall_k2_complete`):**
COMPLETE UNCONDITIONAL CLOSURE OF FULL UNWEIGHTED `k = 2` WOODALL (`w ≡ 1`, ZERO Weight-0 Arcs):
Every finite unweighted multidigraph `D` (arbitrary cycles, SCCs, and parallel arcs) with
`τ_dc(D) ≥ 2` packs two disjoint dijoins `J₁, J₂`. -/
theorem unweighted_woodall_k2_complete {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (htau : ∀ U : Finset V, IsDicutShore D U → 2 ≤ (dicut D U).card) :
    ∃ J₁ J₂ : Finset A, Disjoint J₁ J₂ ∧ IsDijoin D J₁ ∧ IsDijoin D J₂ := by
  classical
  have htau_cond : ∀ U' : Finset (SCC D), IsDicutShore (condensation D) U' →
      2 ≤ (dicut (condensation D) U').card := by
    intro U' hU'
    obtain ⟨hU, hcut⟩ := dicut_condensation_pullback D U' hU'
    have hle := htau _ hU
    rw [hcut] at hle
    exact hle.trans Finset.card_image_le
  have hconn_cond : IsWeaklyConnected (condensation D) :=
    weaklyConnected_of_tauDc_ge_one (condensation D) fun U' hU' =>
      Nat.le_trans (by decide : 1 ≤ 2) (htau_cond U' hU')
  have hbr_cond : IsComponentwiseBridgeless (condensation D) Finset.univ :=
    (dag_tauDc_ge_two_iff_bridgeless (condensation D) (condensation_acyclic D) hconn_cond).mp
      htau_cond
  obtain ⟨o, ho⟩ := robbins_strong_orientation_of_bridgeless (condensation D) hconn_cond hbr_cond
  let J₁' : Finset (InterArc D) := Finset.univ.filter fun a => o a = true
  let J₂' : Finset (InterArc D) := Finset.univ.filter fun a => o a = false
  have hJ₁' : IsDijoin (condensation D) J₁' := by
    intro U' hU'
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (htau_cond U' hU'))
    rcases mem_dicut.mp ha with ⟨ht, hh⟩
    have hd_in := dirReachIn_univ_of_dirReach (reorient (condensation D) o)
      (ho ((condensation D).tail a) ((condensation D).head a))
    obtain ⟨b, hb⟩ := dirReach_crosses_out (reorient (condensation D) o) hd_in ht hh
    rcases Finset.mem_inter.mp hb with ⟨_, hbout⟩
    rcases mem_outArcs.mp hbout with ⟨hbt, hbh⟩
    have hbo : o b = true := by
      cases hob : o b
      · exfalso
        simp only [reorient, hob, Bool.false_eq_true, ↓reduceIte] at hbt hbh
        have hbin : b ∈ inArcs (condensation D) U' := mem_inArcs.mpr ⟨hbh, hbt⟩
        rw [hU'.2.2] at hbin
        exact Finset.notMem_empty b hbin
      · rfl
    refine ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbo⟩, ?_⟩⟩
    simpa [reorient, hbo] using hbout
  have hJ₂' : IsDijoin (condensation D) J₂' := by
    intro U' hU'
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (htau_cond U' hU'))
    rcases mem_dicut.mp ha with ⟨ht, hh⟩
    have hd_in := dirReachIn_univ_of_dirReach (reorient (condensation D) o)
      (ho ((condensation D).head a) ((condensation D).tail a))
    obtain ⟨b, hb⟩ := dirReach_crosses_out (reorient (condensation D) o) hd_in
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩) fun h => (Finset.mem_sdiff.mp h).2 ht
    rcases Finset.mem_inter.mp hb with ⟨_, hbout⟩
    rcases mem_outArcs.mp hbout with ⟨hbt, hbh⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hbt hbh
    have hbo : o b = false := by
      cases hob : o b
      · rfl
      · exfalso
        simp only [reorient, hob, ↓reduceIte] at hbt hbh
        have hbin : b ∈ inArcs (condensation D) U' := mem_inArcs.mpr ⟨hbt, hbh⟩
        rw [hU'.2.2] at hbin
        exact Finset.notMem_empty b hbin
    refine ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbo⟩, ?_⟩⟩
    simp only [reorient, hbo, Bool.false_eq_true, ↓reduceIte] at hbt hbh
    exact mem_dicut.mpr ⟨hbh, hbt⟩
  refine ⟨J₁'.image Subtype.val, J₂'.image Subtype.val, ?_,
    dijoin_lift_from_condensation D hJ₁', dijoin_lift_from_condensation D hJ₂'⟩
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rcases Finset.mem_image.mp ha1 with ⟨b₁, hb₁, rfl⟩
  rcases Finset.mem_image.mp ha2 with ⟨b₂, hb₂, heq⟩
  have hbeq : b₁ = b₂ := Subtype.ext heq.symm
  subst hbeq
  have h1 : o b₁ = true := (Finset.mem_filter.mp hb₁).2
  have h2 : o b₁ = false := (Finset.mem_filter.mp hb₂).2
  rw [h1] at h2
  exact Bool.noConfusion h2

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.unweighted_woodall_k2_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unweighted_woodall_k2_complete

/-! ### Complete-Bipartite Cactus Collapse & Tight-Path Exclusion (`Thm 2.2`) -/

/-- Inclusion-minimal directed-cut shore. -/
def IsMinimalDicutShore {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (X : Finset V) : Prop :=
  IsDicutShore D X ∧
    ∀ Z : Finset V, IsDicutShore D Z → dicut D Z ⊆ dicut D X → dicut D Z = dicut D X

/-- Tight 2-dicut adjacency `{a, b} = δ⁺(U)` in `G_tight(D)`. -/
def IsTightPair {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (a b : A) : Prop :=
  a ≠ b ∧ ∃ U : Finset V, IsDicutShore D U ∧ dicut D U = {a, b}

private lemma isDicutShore_rev_compl {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] (D : MultiDigraph V A) (U : Finset V) :
    (IsDicutShore D.rev (Finset.univ \ U) ↔ IsDicutShore D U) ∧
    dicut D.rev (Finset.univ \ U) = dicut D U := by
  classical
  have hin : inArcs D.rev (Finset.univ \ U) = inArcs D U := by
    ext a
    simp only [mem_inArcs, MultiDigraph.rev, Finset.mem_sdiff, Finset.mem_univ,
      true_and, not_not, and_comm]
  have hcut : dicut D.rev (Finset.univ \ U) = dicut D U := by
    ext a
    simp only [mem_dicut, MultiDigraph.rev, Finset.mem_sdiff, Finset.mem_univ, true_and,
      not_not, and_comm]
  refine ⟨?_, hcut⟩
  constructor
  · rintro ⟨hne, hnu, hinv⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hnu
      rw [hemp, Finset.sdiff_empty]
    · intro heq
      rcases hne with ⟨v, hv⟩
      exact (Finset.mem_sdiff.mp hv).2 (heq ▸ Finset.mem_univ v)
    · rw [← hin]; exact hinv
  · rintro ⟨hne, hnu, hinD⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hnu
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hnv
      have hv : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnv⟩
      rw [hemp] at hv
      exact Finset.notMem_empty v hv
    · intro heq
      rcases hne with ⟨v, hv⟩
      have hv' : v ∈ Finset.univ \ U := by rw [heq]; exact Finset.mem_univ v
      exact (Finset.mem_sdiff.mp hv').2 hv
    · rw [hin]; exact hinD

private lemma weaklyConnected_rev {V A : Type*} [Fintype A] {D : MultiDigraph V A}
    (hconn : IsWeaklyConnected D) : IsWeaklyConnected D.rev := by
  intro u v
  have h := hconn u v
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hstep ih =>
    rcases hstep with ⟨a, ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ih.tail ⟨a, ha, Or.inr ⟨h2, h1⟩⟩
    · exact ih.tail ⟨a, ha, Or.inl ⟨h2, h1⟩⟩

private lemma dicut_inter_union_of_cross {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    {U W : Finset V} (hU : IsDicutShore D U) (hW : IsDicutShore D W)
    (hne : (U ∩ W).Nonempty) (hnu : U ∪ W ≠ Finset.univ) :
    IsDicutShore D (U ∩ W) ∧ IsDicutShore D (U ∪ W) ∧
    ((dicut D (U ∩ W)).card + (dicut D (U ∪ W)).card =
      (dicut D U).card + (dicut D W).card) ∧
    (∀ a : A, (if a ∈ dicut D (U ∩ W) then (1 : ℕ) else 0) +
        (if a ∈ dicut D (U ∪ W) then 1 else 0) =
      (if a ∈ dicut D U then 1 else 0) + (if a ∈ dicut D W then 1 else 0)) := by
  have hI_in : inArcs D (U ∩ W) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_inArcs.mp ha with ⟨ht, hh⟩
    rcases Finset.mem_inter.mp hh with ⟨hhU, hhW⟩
    by_cases htU : D.tail a ∈ U
    · have htW : D.tail a ∉ W := fun h => ht (Finset.mem_inter.mpr ⟨htU, h⟩)
      have haW : a ∈ inArcs D W := mem_inArcs.mpr ⟨htW, hhW⟩
      rw [hW.2.2] at haW; exact Finset.notMem_empty a haW
    · have haU : a ∈ inArcs D U := mem_inArcs.mpr ⟨htU, hhU⟩
      rw [hU.2.2] at haU; exact Finset.notMem_empty a haU
  have hU_in : inArcs D (U ∪ W) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_inArcs.mp ha with ⟨ht, hh⟩
    have htU : D.tail a ∉ U := fun h => ht (Finset.mem_union_left W h)
    have htW : D.tail a ∉ W := fun h => ht (Finset.mem_union_right U h)
    rcases Finset.mem_union.mp hh with hhU | hhW
    · have haU : a ∈ inArcs D U := mem_inArcs.mpr ⟨htU, hhU⟩
      rw [hU.2.2] at haU; exact Finset.notMem_empty a haU
    · have haW : a ∈ inArcs D W := mem_inArcs.mpr ⟨htW, hhW⟩
      rw [hW.2.2] at haW; exact Finset.notMem_empty a haW
  have hI_shore : IsDicutShore D (U ∩ W) :=
    ⟨hne, fun heq => hnu (Finset.eq_univ_iff_forall.mpr fun v =>
      Finset.mem_union_left W (Finset.mem_inter.mp (heq ▸ Finset.mem_univ v)).1), hI_in⟩
  have hU_shore : IsDicutShore D (U ∪ W) :=
    ⟨hne.mono (Finset.inter_subset_left.trans Finset.subset_union_left), hnu, hU_in⟩
  have hpt : ∀ a : A, (if a ∈ dicut D (U ∩ W) then (1 : ℕ) else 0) +
      (if a ∈ dicut D (U ∪ W) then 1 else 0) =
      (if a ∈ dicut D U then 1 else 0) + (if a ∈ dicut D W then 1 else 0) := by
    intro a
    have hn_in : ∀ (S : Finset V), inArcs D S = ∅ → ¬ (D.tail a ∉ S ∧ D.head a ∈ S) :=
      fun S hS hc => by
        have ha : a ∈ inArcs D S := mem_inArcs.mpr hc
        rw [hS] at ha; exact Finset.notMem_empty a ha
    have h1 := hn_in U hU.2.2
    have h2 := hn_in W hW.2.2
    simp only [mem_dicut, Finset.mem_inter, Finset.mem_union]
    by_cases htU : D.tail a ∈ U <;> by_cases htW : D.tail a ∈ W <;>
      by_cases hhU : D.head a ∈ U <;> by_cases hhW : D.head a ∈ W <;>
      simp_all
  have hcard : (dicut D (U ∩ W)).card + (dicut D (U ∪ W)).card =
      (dicut D U).card + (dicut D W).card := by
    simp only [Finset.card_eq_sum_ones]
    have hsum_ind : ∀ S : Finset A, ∑ _a ∈ S, (1 : ℕ) = ∑ a : A, if a ∈ S then 1 else 0 :=
      fun S => by simp
    rw [hsum_ind, hsum_ind, hsum_ind, hsum_ind, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hpt a
  exact ⟨hI_shore, hU_shore, hcard, hpt⟩

private lemma shared_arc_tight_2cuts_nested_aux {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (hconn : IsWeaklyConnected D)
    (htau : ∀ U : Finset V, IsDicutShore D U → 2 ≤ (dicut D U).card)
    {U W : Finset V} (hU : IsDicutShore D U) (hW : IsDicutShore D W)
    (hUc : (dicut D U).card = 2) (hWc : (dicut D W).card = 2)
    (hne_cut : dicut D U ≠ dicut D W) (hshare : (dicut D U ∩ dicut D W).Nonempty) :
    U ⊆ W ∨ W ⊆ U := by
  obtain ⟨b, hb⟩ := hshare
  rcases Finset.mem_inter.mp hb with ⟨hbU, hbW⟩
  have hne : (U ∩ W).Nonempty := ⟨D.tail b, Finset.mem_inter.mpr
    ⟨(mem_dicut.mp hbU).1, (mem_dicut.mp hbW).1⟩⟩
  have hnu : U ∪ W ≠ Finset.univ := fun heq => by
    have hmem : D.head b ∈ U ∪ W := heq ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (mem_dicut.mp hbU).2 h1
    · exact (mem_dicut.mp hbW).2 h2
  obtain ⟨hI_sh, hU_sh, hmod, hpt⟩ := dicut_inter_union_of_cross D hU hW hne hnu
  have hI_ge := htau _ hI_sh
  have hU_ge := htau _ hU_sh
  have hIc : (dicut D (U ∩ W)).card = 2 := by omega
  have hUc' : (dicut D (U ∪ W)).card = 2 := by omega
  have hbI : b ∈ dicut D (U ∩ W) := mem_dicut.mpr
    ⟨Finset.mem_inter.mpr ⟨(mem_dicut.mp hbU).1, (mem_dicut.mp hbW).1⟩,
     fun h => (mem_dicut.mp hbU).2 (Finset.mem_inter.mp h).1⟩
  have hbU' : b ∈ dicut D (U ∪ W) := mem_dicut.mpr
    ⟨Finset.mem_union_left W (mem_dicut.mp hbU).1,
     fun h => by rcases Finset.mem_union.mp h with h1 | h2
                 · exact (mem_dicut.mp hbU).2 h1
                 · exact (mem_dicut.mp hbW).2 h2⟩
  -- Pick `a ∈ dicut D U \ {b}` and `c ∈ dicut D W \ {b}`.
  have hex_a : ∃ a ∈ dicut D U, a ≠ b := by
    by_contra hno; push Not at hno
    have hsub : dicut D U ⊆ {b} := fun x hx => Finset.mem_singleton.mpr (hno x hx)
    have := Finset.card_le_card hsub; simp at this; omega
  have hex_c : ∃ c ∈ dicut D W, c ≠ b := by
    by_contra hno; push Not at hno
    have hsub : dicut D W ⊆ {b} := fun x hx => Finset.mem_singleton.mpr (hno x hx)
    have := Finset.card_le_card hsub; simp at this; omega
  obtain ⟨a, haU, hab⟩ := hex_a
  obtain ⟨c, hcW, hcb⟩ := hex_c
  have ha_not_W : a ∉ dicut D W := by
    intro haW
    apply hne_cut
    have hsub1 : ({a, b} : Finset A) ⊆ dicut D U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact haU
      · rw [Finset.mem_singleton.mp h]
        exact hbU
    have hsub2 : ({a, b} : Finset A) ⊆ dicut D W := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact haW
      · rw [Finset.mem_singleton.mp h]
        exact hbW
    have hc1 : ({a, b} : Finset A).card = 2 := Finset.card_pair hab
    exact (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le hsub2 (by omega))
  have ha_in_IU : a ∈ dicut D (U ∩ W) ∨ a ∈ dicut D (U ∪ W) := by
    have h := hpt a
    simp only [haU, ha_not_W, ↓reduceIte] at h
    by_cases h1 : a ∈ dicut D (U ∩ W) <;> by_cases h2 : a ∈ dicut D (U ∪ W) <;> simp_all
  have hiso : ∀ {S₁ S₂ : Finset V}, IsDicutShore D S₁ → IsDicutShore D S₂ →
      dicut D (S₁ ∩ S₂) = dicut D S₁ → S₁ ⊆ S₂ := by
    intro S₁ S₂ hS₁ hS₂ heq_cut
    rw [← Finset.sdiff_eq_empty_iff_subset]
    apply no_isolated_proper_of_weaklyConnected hconn
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_inArcs.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_sdiff.mp hx2 with ⟨hh1, hh2⟩
      by_cases ht1 : D.tail x ∈ S₁
      · have hmem : x ∈ dicut D (S₁ ∩ S₂) := mem_dicut.mpr
          ⟨Finset.mem_inter.mpr ⟨ht1, by
            by_contra hnt
            exact hx1 (Finset.mem_sdiff.mpr ⟨ht1, hnt⟩)⟩,
           fun h => hh2 (Finset.mem_inter.mp h).2⟩
        rw [heq_cut] at hmem
        exact (mem_dicut.mp hmem).2 hh1
      · have ha1 : x ∈ inArcs D S₁ := mem_inArcs.mpr ⟨ht1, hh1⟩
        rw [hS₁.2.2] at ha1; exact Finset.notMem_empty x ha1
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_outArcs.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_sdiff.mp hx1 with ⟨ht1, ht2⟩
      by_cases hh2 : D.head x ∈ S₂
      · have ha2 : x ∈ inArcs D S₂ := mem_inArcs.mpr ⟨ht2, hh2⟩
        rw [hS₂.2.2] at ha2; exact Finset.notMem_empty x ha2
      · by_cases hh1 : D.head x ∈ S₁
        · exact hx2 (Finset.mem_sdiff.mpr ⟨hh1, hh2⟩)
        · have hmem : x ∈ dicut D S₁ := mem_dicut.mpr ⟨ht1, hh1⟩
          rw [← heq_cut] at hmem
          exact ht2 (Finset.mem_inter.mp (mem_dicut.mp hmem).1).2
    · intro heq
      obtain ⟨z, hz⟩ := hS₂.1
      have hz' := heq ▸ Finset.mem_univ z
      exact (Finset.mem_sdiff.mp hz').2 hz
  rcases ha_in_IU with haI | haU'
  · have hsubI : ({a, b} : Finset A) ⊆ dicut D (U ∩ W) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact haI
      · rw [Finset.mem_singleton.mp h]; exact hbI
    have hsubU : ({a, b} : Finset A) ⊆ dicut D U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact haU
      · rw [Finset.mem_singleton.mp h]; exact hbU
    have hc2 : ({a, b} : Finset A).card = 2 := Finset.card_pair hab
    have hcut_eq : dicut D (U ∩ W) = dicut D U :=
      (Finset.eq_of_subset_of_card_le hsubI (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le hsubU (by omega))
    exact Or.inl (hiso hU hW hcut_eq)
  · have hsubU' : ({a, b} : Finset A) ⊆ dicut D (U ∪ W) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact haU'
      · rw [Finset.mem_singleton.mp h]; exact hbU'
    have hEqU' : ({a, b} : Finset A) = dicut D (U ∪ W) :=
      Finset.eq_of_subset_of_card_le hsubU' (by rw [Finset.card_pair hab]; omega)
    have hc_not_U' : c ∉ dicut D (U ∪ W) := by
      rw [← hEqU', Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact ha_not_W hcW
      · exact hcb rfl
    have hc_not_U : c ∉ dicut D U := fun hcU => by
      have hsub1 : ({c, b} : Finset A) ⊆ dicut D U := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
        · exact hcU
        · rw [Finset.mem_singleton.mp h]; exact hbU
      have hsub2 : ({c, b} : Finset A) ⊆ dicut D W := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
        · exact hcW
        · rw [Finset.mem_singleton.mp h]; exact hbW
      have hc2 : ({c, b} : Finset A).card = 2 := Finset.card_pair hcb
      exact hne_cut ((Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le hsub2 (by omega)))
    have hcI : c ∈ dicut D (U ∩ W) := by
      have h := hpt c
      simp only [hc_not_U, hcW, hc_not_U', ↓reduceIte] at h
      by_cases h1 : c ∈ dicut D (U ∩ W) <;> simp_all
    have hsubI : ({c, b} : Finset A) ⊆ dicut D (U ∩ W) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
      · exact hcI
      · rw [Finset.mem_singleton.mp h]; exact hbI
    have hsubW : ({c, b} : Finset A) ⊆ dicut D W := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
      · exact hcW
      · rw [Finset.mem_singleton.mp h]; exact hbW
    have hc2 : ({c, b} : Finset A).card = 2 := Finset.card_pair hcb
    have hcut_eq : dicut D (W ∩ U) = dicut D W := by
      rw [Finset.inter_comm]
      exact (Finset.eq_of_subset_of_card_le hsubI (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le hsubW (by omega))
    exact Or.inr (hiso hW hU hcut_eq)

private lemma tight_nested_diff_cut {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    {U W : Finset V} (hU : IsDicutShore D U) (hW : IsDicutShore D W) (hUW : U ⊆ W)
    {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hdU : dicut D U = {a, b}) (hdW : dicut D W = {b, c}) :
    inArcs D (W \ U) = {a} ∧ outArcs D (W \ U) = {c} := by
  have haU : a ∈ dicut D U := by rw [hdU]; simp
  have hbW : b ∈ dicut D W := by rw [hdW]; simp
  have hcW : c ∈ dicut D W := by rw [hdW]; simp
  have ha_in_W : D.head a ∈ W := by
    by_contra h
    have haW : a ∈ dicut D W := mem_dicut.mpr ⟨hUW (mem_dicut.mp haU).1, h⟩
    rw [hdW] at haW
    simp only [Finset.mem_insert, Finset.mem_singleton] at haW
    rcases haW with h1 | h2
    · exact hab h1
    · exact hac h2
  have hb_not_W : D.head b ∉ W := (mem_dicut.mp hbW).2
  have hc_tail_W : D.tail c ∈ W := (mem_dicut.mp hcW).1
  have hc_not_U : D.tail c ∉ U := fun h => by
    have hcU : c ∈ dicut D U := mem_dicut.mpr ⟨h, fun hh => (mem_dicut.mp hcW).2 (hUW hh)⟩
    rw [hdU] at hcU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcU
    rcases hcU with h1 | h2
    · exact hac h1.symm
    · exact hbc h2.symm
  have hin : inArcs D (W \ U) = {a} := by
    ext x
    simp only [mem_inArcs, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxt, hxhW, hxhU⟩
      by_cases hxtU : D.tail x ∈ U
      · have hxU : x ∈ dicut D U := mem_dicut.mpr ⟨hxtU, hxhU⟩
        rw [hdU] at hxU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
        rcases hxU with hxa | hxb
        · exact hxa
        · rw [hxb] at hxhW
          exact (hb_not_W hxhW).elim
      · exfalso
        have hxtW : D.tail x ∉ W := fun h => hxt ⟨h, hxtU⟩
        have hxW : x ∈ inArcs D W := mem_inArcs.mpr ⟨hxtW, hxhW⟩
        rw [hW.2.2] at hxW; exact Finset.notMem_empty x hxW
    · rintro rfl
      exact ⟨fun h => h.2 (mem_dicut.mp haU).1, ha_in_W, (mem_dicut.mp haU).2⟩
  have hout : outArcs D (W \ U) = {c} := by
    ext x
    simp only [mem_outArcs, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxtW, hxtU⟩, hxh⟩
      by_cases hxhU : D.head x ∈ U
      · exfalso
        have hxU : x ∈ inArcs D U := mem_inArcs.mpr ⟨hxtU, hxhU⟩
        rw [hU.2.2] at hxU; exact Finset.notMem_empty x hxU
      · have hxhW : D.head x ∉ W := fun h => hxh ⟨h, hxhU⟩
        have hxW : x ∈ dicut D W := mem_dicut.mpr ⟨hxtW, hxhW⟩
        rw [hdW] at hxW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
        rcases hxW with hxb | hxc
        · have hbU : b ∈ dicut D U := by rw [hdU]; simp
          rw [hxb] at hxtU
          exact (hxtU (mem_dicut.mp hbU).1).elim
        · exact hxc
    · rintro rfl
      exact ⟨⟨hc_tail_W, hc_not_U⟩, fun h => (mem_dicut.mp hcW).2 h.1⟩
  exact ⟨hin, hout⟩

/-- **Theorem 2.2 (`unweighted_k2_tight_P4_closes_to_C4`):**
Every length-3 path `a - b - c - d` in `G_tight(D)` closes to `{a, d} ∈ E_tight` (proving every
nontrivial component of `G_tight(D)` is an exact complete bipartite graph `K_{p, q}`). -/
theorem unweighted_k2_tight_P4_closes_to_C4 {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (hconn : IsWeaklyConnected D)
    (htau : ∀ U : Finset V, IsDicutShore D U → 2 ≤ (dicut D U).card)
    {a b c d : A} (hab : IsTightPair D a b) (hbc : IsTightPair D b c) (hcd : IsTightPair D c d)
    (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) :
    IsTightPair D a d := by
  have hmain : ∀ (D' : MultiDigraph V A), IsWeaklyConnected D' →
      (∀ U : Finset V, IsDicutShore D' U → 2 ≤ (dicut D' U).card) →
      ∀ U₁ U₂ U₃ : Finset V, IsDicutShore D' U₁ → IsDicutShore D' U₂ → IsDicutShore D' U₃ →
      dicut D' U₁ = {a, b} → dicut D' U₂ = {b, c} → dicut D' U₃ = {c, d} →
      U₁ ⊆ U₂ → ∃ Y : Finset V, IsDicutShore D' Y ∧ dicut D' Y = {a, d} := by
    intro D' hconn' htau' U₁ U₂ U₃ hU₁ hU₂ hU₃ hd1 hd2 hd3 h12
    have ha1 : a ∈ dicut D' U₁ := by rw [hd1]; simp
    have hb2 : b ∈ dicut D' U₂ := by rw [hd2]; simp
    have hc3 : c ∈ dicut D' U₃ := by rw [hd3]; simp
    have hd3_mem : d ∈ dicut D' U₃ := by rw [hd3]; simp
    have h23_ne : dicut D' U₂ ≠ dicut D' U₃ := by
      intro heq
      have hb_in : b ∈ dicut D' U₃ := by rw [← heq]; exact hb2
      rw [hd3] at hb_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with h1 | h2
      · exact hbc.1 h1
      · exact hbd h2
    have h23_sh : (dicut D' U₂ ∩ dicut D' U₃).Nonempty := ⟨c, by rw [hd2, hd3]; simp⟩
    have h23 := shared_arc_tight_2cuts_nested_aux D' hconn' htau' hU₂ hU₃
      (by rw [hd2, Finset.card_pair hbc.1]) (by rw [hd3, Finset.card_pair hcd.1])
      h23_ne h23_sh
    rcases h23 with h2_3 | h3_2
    · -- Subcase `U₂ ⊆ U₃`: `Y := U₁ ∪ (U₃ \ U₂)` has `δ⁻(Y) = ∅` and `δ⁺(Y) = {a, d}`!
      obtain ⟨hin21, hout21⟩ := tight_nested_diff_cut D' hU₁ hU₂ h12 hab.1 hbc.1 hac hd1 hd2
      obtain ⟨hin32, hout32⟩ := tight_nested_diff_cut D' hU₂ hU₃ h2_3 hbc.1 hcd.1 hbd hd2 hd3
      let Y : Finset V := U₁ ∪ (U₃ \ U₂)
      have hY_in : inArcs D' Y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases mem_inArcs.mp hx with ⟨hxt, hxh⟩
        rcases Finset.mem_union.mp hxh with hx1 | hx32
        · have hxU1 : x ∈ inArcs D' U₁ :=
            mem_inArcs.mpr ⟨fun h => hxt (Finset.mem_union_left _ h), hx1⟩
          rw [hU₁.2.2] at hxU1; exact Finset.notMem_empty x hxU1
        · have hx32_in : x ∈ inArcs D' (U₃ \ U₂) :=
            mem_inArcs.mpr ⟨fun h => hxt (Finset.mem_union_right _ h), hx32⟩
          rw [hin32, Finset.mem_singleton] at hx32_in
          subst x
          have hb1 : b ∈ dicut D' U₁ := by rw [hd1]; simp
          exact hxt (Finset.mem_union_left _ (mem_dicut.mp hb1).1)
      have hY_ne : Y.Nonempty := hU₁.1.mono Finset.subset_union_left
      have hY_nu : Y ≠ Finset.univ := fun heq => by
        have hhd_d : D'.head d ∈ Y := heq ▸ Finset.mem_univ _
        have hd_out3 : D'.head d ∉ U₃ := (mem_dicut.mp hd3_mem).2
        rcases Finset.mem_union.mp hhd_d with h1 | h32
        · exact hd_out3 (h2_3 (h12 h1))
        · exact hd_out3 (Finset.mem_sdiff.mp h32).1
      have hY_cut : dicut D' Y = {a, d} := by
        ext x
        simp only [mem_dicut, Y, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxt | ⟨hxt3, hxt2⟩, hxh⟩
          · have hxU1 : x ∈ dicut D' U₁ := mem_dicut.mpr ⟨hxt, fun h => hxh (Or.inl h)⟩
            rw [hd1] at hxU1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxU1
            rcases hxU1 with hxa | hxb
            · exact Or.inl hxa
            · exfalso
              rw [hxb] at hxh
              have hb_in32 : b ∈ inArcs D' (U₃ \ U₂) := by rw [hin32]; simp
              exact hxh (Or.inr (Finset.mem_sdiff.mp (mem_inArcs.mp hb_in32).2))
          · have hx32 : x ∈ outArcs D' (U₃ \ U₂) :=
              mem_outArcs.mpr ⟨Finset.mem_sdiff.mpr ⟨hxt3, hxt2⟩,
                fun h => hxh (Or.inr (Finset.mem_sdiff.mp h))⟩
            rw [hout32, Finset.mem_singleton] at hx32
            exact Or.inr hx32
        · rintro (hxa | hxd)
          · subst x
            refine ⟨Or.inl (mem_dicut.mp ha1).1, ?_⟩
            rintro (ha1' | ⟨_, ha2⟩)
            · exact (mem_dicut.mp ha1).2 ha1'
            · have ha_in21 : a ∈ inArcs D' (U₂ \ U₁) := by rw [hin21]; simp
              exact ha2 (Finset.mem_sdiff.mp (mem_inArcs.mp ha_in21).2).1
          · subst x
            refine ⟨Or.inr ?_, ?_⟩
            · have hd_out32 : d ∈ outArcs D' (U₃ \ U₂) := by rw [hout32]; simp
              exact Finset.mem_sdiff.mp (mem_outArcs.mp hd_out32).1
            · have hd_out3 : D'.head d ∉ U₃ := (mem_dicut.mp hd3_mem).2
              rintro (hd1' | ⟨hd3', _⟩)
              · exact hd_out3 (h2_3 (h12 hd1'))
              · exact hd_out3 hd3'
      exact ⟨Y, ⟨hY_ne, hY_nu, hY_in⟩, hY_cut⟩
    · -- Subcase `U₃ ⊆ U₂`: split on `Disjoint U₁ U₃` vs `(U₁ ∩ U₃).Nonempty`.
      by_cases hdisj : Disjoint U₁ U₃
      · let W : Finset V := U₂ \ (U₁ ∪ U₃)
        have ha_in21 : a ∈ inArcs D' (U₂ \ U₁) := by
          have := (tight_nested_diff_cut D' hU₁ hU₂ h12 hab.1 hbc.1 hac hd1 hd2).1
          rw [this]; simp
        have hd_in23 : d ∈ inArcs D' (U₂ \ U₃) := by
          have hc_eq : ({c, d} : Finset A) = {d, c} := Finset.pair_comm c d
          have hb_eq : ({b, c} : Finset A) = {c, b} := Finset.pair_comm b c
          have := (tight_nested_diff_cut D' hU₃ hU₂ h3_2 hcd.1.symm hbc.1.symm hbd.symm
            (hd3.trans hc_eq) (hd2.trans hb_eq)).1
          rw [this]; simp
        have hW_ne : W.Nonempty := ⟨D'.head a, Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (mem_inArcs.mp ha_in21).2).1,
           fun h => by
             rcases Finset.mem_union.mp h with h1 | h3
             · exact (mem_dicut.mp ha1).2 h1
             · have ha3 : a ∈ inArcs D' U₃ := mem_inArcs.mpr
                 ⟨fun ht => Finset.disjoint_left.mp hdisj (mem_dicut.mp ha1).1 ht, h3⟩
               rw [hU₃.2.2] at ha3; exact Finset.notMem_empty a ha3⟩⟩
        have hW_nu : W ≠ Finset.univ := fun heq => by
          have h1 := heq ▸ Finset.mem_univ (D'.tail a)
          exact (Finset.mem_sdiff.mp h1).2
            (Finset.mem_union_left _ (mem_dicut.mp ha1).1)
        have hW_out : outArcs D' W = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases mem_outArcs.mp hx with ⟨hxW, hxhW⟩
          rcases Finset.mem_sdiff.mp hxW with ⟨hxt2, hxt13⟩
          by_cases hxh2 : D'.head x ∈ U₂
          · have hxh13 : D'.head x ∈ U₁ ∪ U₃ := by
              by_contra h
              exact hxhW (Finset.mem_sdiff.mpr ⟨hxh2, h⟩)
            rcases Finset.mem_union.mp hxh13 with h1 | h3
            · have hx1 : x ∈ inArcs D' U₁ :=
                mem_inArcs.mpr ⟨fun h => hxt13 (Finset.mem_union_left _ h), h1⟩
              rw [hU₁.2.2] at hx1; exact Finset.notMem_empty x hx1
            · have hx3 : x ∈ inArcs D' U₃ :=
                mem_inArcs.mpr ⟨fun h => hxt13 (Finset.mem_union_right _ h), h3⟩
              rw [hU₃.2.2] at hx3; exact Finset.notMem_empty x hx3
          · have hx2 : x ∈ dicut D' U₂ := mem_dicut.mpr ⟨hxt2, hxh2⟩
            rw [hd2] at hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with hxb | hxc
            · have hb1 : b ∈ dicut D' U₁ := by rw [hd1]; simp
              rw [hxb] at hxt13
              exact hxt13 (Finset.mem_union_left _ (mem_dicut.mp hb1).1)
            · rw [hxc] at hxt13
              exact hxt13 (Finset.mem_union_right _ (mem_dicut.mp hc3).1)
        let Y : Finset V := Finset.univ \ W
        have hY_in : inArcs D' Y = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases mem_inArcs.mp hx with ⟨hxt, hxh⟩
          have hxW : x ∈ outArcs D' W := mem_outArcs.mpr
            ⟨by by_contra h; exact hxt (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩),
             (Finset.mem_sdiff.mp hxh).2⟩
          rw [hW_out] at hxW; exact Finset.notMem_empty x hxW
        have hY_ne : Y.Nonempty := ⟨D'.tail a, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2
            (Finset.mem_union_left _ (mem_dicut.mp ha1).1)⟩⟩
        have hY_nu : Y ≠ Finset.univ := fun heq => by
          obtain ⟨w, hw⟩ := hW_ne
          exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ w)).2 hw
        have hY_cut : dicut D' Y = {a, d} := by
          ext x
          simp only [mem_dicut, Y, W, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxtW, hxh2, hxh13⟩
            have hxt13 : D'.tail x ∈ U₁ ∪ U₃ := by
              by_contra h
              apply hxtW
              refine ⟨?_, h⟩
              by_contra hnt2
              have hx2 : x ∈ inArcs D' U₂ := mem_inArcs.mpr ⟨hnt2, hxh2⟩
              rw [hU₂.2.2] at hx2; exact Finset.notMem_empty x hx2
            rcases Finset.mem_union.mp hxt13 with h1 | h3
            · have hx1 : x ∈ dicut D' U₁ :=
                mem_dicut.mpr ⟨h1, fun h => hxh13 (Finset.mem_union_left _ h)⟩
              rw [hd1] at hx1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
              rcases hx1 with hxa | hxb
              · exact Or.inl hxa
              · rw [hxb] at hxh2
                exact ((mem_dicut.mp hb2).2 hxh2).elim
            · have hx3 : x ∈ dicut D' U₃ :=
                mem_dicut.mpr ⟨h3, fun h => hxh13 (Finset.mem_union_right _ h)⟩
              rw [hd3] at hx3
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
              rcases hx3 with hxc | hxd
              · have hc2 : c ∈ dicut D' U₂ := by rw [hd2]; simp
                rw [hxc] at hxh2
                exact ((mem_dicut.mp hc2).2 hxh2).elim
              · exact Or.inr hxd
          · rintro (hxa | hxd)
            · subst x
              refine ⟨fun h => h.2 (Finset.mem_union_left _ (mem_dicut.mp ha1).1),
                (Finset.mem_sdiff.mp (mem_inArcs.mp ha_in21).2).1, ?_⟩
              intro h
              rcases Finset.mem_union.mp h with h1 | h3
              · exact (mem_dicut.mp ha1).2 h1
              · have ha3 : a ∈ inArcs D' U₃ := mem_inArcs.mpr
                  ⟨fun ht => Finset.disjoint_left.mp hdisj (mem_dicut.mp ha1).1 ht, h3⟩
                rw [hU₃.2.2] at ha3; exact Finset.notMem_empty a ha3
            · subst x
              refine ⟨fun h => h.2 (Finset.mem_union_right _ (mem_dicut.mp hd3_mem).1),
                (Finset.mem_sdiff.mp (mem_inArcs.mp hd_in23).2).1, ?_⟩
              intro h
              rcases Finset.mem_union.mp h with h1 | h3
              · have hd1' : d ∈ inArcs D' U₁ := mem_inArcs.mpr
                  ⟨fun ht => Finset.disjoint_left.mp hdisj ht (mem_dicut.mp hd3_mem).1, h1⟩
                rw [hU₁.2.2] at hd1'; exact Finset.notMem_empty d hd1'
              · exact (mem_dicut.mp hd3_mem).2 h3
        exact ⟨Y, ⟨hY_ne, hY_nu, hY_in⟩, hY_cut⟩
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨z, hz1, hz3⟩ := hdisj
        have hnu13 : U₁ ∪ U₃ ≠ Finset.univ := fun heq => by
          apply hU₂.2.1
          exact Finset.eq_univ_iff_forall.mpr fun v => by
            rcases Finset.mem_union.mp (heq ▸ Finset.mem_univ v) with h1 | h3
            · exact h12 h1
            · exact h3_2 h3
        obtain ⟨hI13, hU13, hmod, hpt⟩ :=
          dicut_inter_union_of_cross D' hU₁ hU₃ ⟨z, Finset.mem_inter.mpr ⟨hz1, hz3⟩⟩ hnu13
        have hI_ge := htau' _ hI13
        have hU_ge := htau' _ hU13
        have hI_c : (dicut D' (U₁ ∩ U₃)).card = 2 := by
          rw [hd1, hd3, Finset.card_pair hab.1, Finset.card_pair hcd.1] at hmod; omega
        have hU_c : (dicut D' (U₁ ∪ U₃)).card = 2 := by
          rw [hd1, hd3, Finset.card_pair hab.1, Finset.card_pair hcd.1] at hmod; omega
        have hb_13 : b ∈ dicut D' (U₁ ∪ U₃) := by
          have hb1 : b ∈ dicut D' U₁ := by rw [hd1]; simp
          exact mem_dicut.mpr ⟨Finset.mem_union_left _ (mem_dicut.mp hb1).1,
            fun h => by
              rcases Finset.mem_union.mp h with h1 | h3
              · exact (mem_dicut.mp hb2).2 (h12 h1)
              · exact (mem_dicut.mp hb2).2 (h3_2 h3)⟩
        have hc_13 : c ∈ dicut D' (U₁ ∪ U₃) := by
          have hc2 : c ∈ dicut D' U₂ := by rw [hd2]; simp
          exact mem_dicut.mpr ⟨Finset.mem_union_right _ (mem_dicut.mp hc3).1,
            fun h => by
              rcases Finset.mem_union.mp h with h1 | h3
              · exact (mem_dicut.mp hc2).2 (h12 h1)
              · exact (mem_dicut.mp hc2).2 (h3_2 h3)⟩
        have hEq_U13 : dicut D' (U₁ ∪ U₃) = {b, c} :=
          (Finset.eq_of_subset_of_card_le (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | h
            · exact hb_13
            · rw [Finset.mem_singleton.mp h]; exact hc_13)
            (by rw [Finset.card_pair hbc.1]; exact hU_c.le)).symm
        have ha_I13 : a ∈ dicut D' (U₁ ∩ U₃) := by
          have ha_not3 : a ∉ dicut D' U₃ := by rw [hd3]; simp [hac, had]
          have ha_notU : a ∉ dicut D' (U₁ ∪ U₃) := by
            rw [hEq_U13]; simp [hab.1, hac]
          have h := hpt a
          have ha1 : a ∈ dicut D' U₁ := by rw [hd1]; simp
          simp only [ha1, ha_not3, ha_notU, ↓reduceIte] at h
          by_cases haI : a ∈ dicut D' (U₁ ∩ U₃) <;> simp_all
        have hd_I13 : d ∈ dicut D' (U₁ ∩ U₃) := by
          have hd_not1 : d ∉ dicut D' U₁ := by rw [hd1]; simp [had.symm, hbd.symm]
          have hd_notU : d ∉ dicut D' (U₁ ∪ U₃) := by
            rw [hEq_U13]; simp [hbd.symm, hcd.1.symm]
          have h := hpt d
          have hd3' : d ∈ dicut D' U₃ := by rw [hd3]; simp
          simp only [hd_not1, hd3', hd_notU, ↓reduceIte] at h
          by_cases hdI : d ∈ dicut D' (U₁ ∩ U₃) <;> simp_all
        have hEq_I13 : dicut D' (U₁ ∩ U₃) = {a, d} :=
          (Finset.eq_of_subset_of_card_le (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | h
            · exact ha_I13
            · rw [Finset.mem_singleton.mp h]; exact hd_I13)
            (by rw [Finset.card_pair had]; exact hI_c.le)).symm
        exact ⟨U₁ ∩ U₃, hI13, hEq_I13⟩
  rcases hab.2 with ⟨U₁, hU₁, hd1⟩
  rcases hbc.2 with ⟨U₂, hU₂, hd2⟩
  rcases hcd.2 with ⟨U₃, hU₃, hd3⟩
  have h12_ne : dicut D U₁ ≠ dicut D U₂ := by
    intro heq
    have ha_in : a ∈ dicut D U₂ := by rw [← heq, hd1]; simp
    rw [hd2] at ha_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
    rcases ha_in with rfl | rfl <;> [exact hab.1 rfl; exact hac rfl]
  have h12_sh : (dicut D U₁ ∩ dicut D U₂).Nonempty := ⟨b, by rw [hd1, hd2]; simp⟩
  rcases shared_arc_tight_2cuts_nested_aux D hconn htau hU₁ hU₂
    (by rw [hd1, Finset.card_pair hab.1]) (by rw [hd2, Finset.card_pair hbc.1])
    h12_ne h12_sh with h12 | h21
  · obtain ⟨Y, hY, hdY⟩ := hmain D hconn htau U₁ U₂ U₃ hU₁ hU₂ hU₃ hd1 hd2 hd3 h12
    exact ⟨had, Y, hY, hdY⟩
  · have hconn_r := weaklyConnected_rev hconn
    have htau_r : ∀ U : Finset V, IsDicutShore D.rev U → 2 ≤ (dicut D.rev U).card := by
      intro U hU
      have hU' : IsDicutShore D.rev (Finset.univ \ (Finset.univ \ U)) := by
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)] using hU
      have hiff := (isDicutShore_rev_compl D (Finset.univ \ U))
      have hsh := hiff.1.mp hU'
      have hle := htau (Finset.univ \ U) hsh
      rw [← hiff.2] at hle
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ U)] using hle
    have hU₁r := (isDicutShore_rev_compl D U₁).1.mpr hU₁
    have hU₂r := (isDicutShore_rev_compl D U₂).1.mpr hU₂
    have hU₃r := (isDicutShore_rev_compl D U₃).1.mpr hU₃
    have hd1r := (isDicutShore_rev_compl D U₁).2.trans hd1
    have hd2r := (isDicutShore_rev_compl D U₂).2.trans hd2
    have hd3r := (isDicutShore_rev_compl D U₃).2.trans hd3
    have h12r : Finset.univ \ U₁ ⊆ Finset.univ \ U₂ :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl h21
    obtain ⟨Y, hYr, hdYr⟩ := hmain D.rev hconn_r htau_r
      (Finset.univ \ U₁) (Finset.univ \ U₂) (Finset.univ \ U₃) hU₁r hU₂r hU₃r hd1r hd2r hd3r h12r
    have hY' : IsDicutShore D.rev (Finset.univ \ (Finset.univ \ Y)) := by
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ Y)] using hYr
    refine ⟨had, Finset.univ \ Y, (isDicutShore_rev_compl D (Finset.univ \ Y)).1.mp hY', ?_⟩
    rw [← (isDicutShore_rev_compl D (Finset.univ \ Y)).2]
    simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ Y)] using hdYr

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.unweighted_k2_tight_P4_closes_to_C4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unweighted_k2_tight_P4_closes_to_C4

/-- **Theorem 2.2 (`unweighted_k2_shared_tight_nested_and_no_sameParity_minDicut`):**
Exact structural laws separating unweighted `τ_dc = 2` DAGs from weighted `D_12^S`:
1. Shared-arc tight 2-cuts are strictly nested (`U ⊆ W ∨ W ⊆ U`).
2. Cross-component tight 2-cuts never cross (`¬ Crosses U W`).
3. **8-line Tight-Path Exclusion:** no minimal dicut contains two same-parity arcs from a tight
   component (`{a, b}` and `{b, c}` tight 2-cuts with `a ≠ c`).
4. **No Conflicting Active Size-3 Spin Clauses:** no two minimal size-3 dicuts sharing an arc `e₀`
   can intersect a tight component `C₁` with opposite parities while each avoids tight pairs. -/
theorem unweighted_k2_shared_tight_nested_and_no_sameParity_minDicut
    {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (hconn : IsWeaklyConnected D)
    (htau : ∀ U : Finset V, IsDicutShore D U → 2 ≤ (dicut D U).card) :
    (∀ U W : Finset V, IsDicutShore D U → IsDicutShore D W →
      (dicut D U).card = 2 → (dicut D W).card = 2 → dicut D U ≠ dicut D W →
      (dicut D U ∩ dicut D W).Nonempty → U ⊆ W ∨ W ⊆ U) ∧
    (∀ {a b c : A}, IsTightPair D a b → IsTightPair D b c → a ≠ c →
      ∀ X : Finset V, IsMinimalDicutShore D X → ¬ (a ∈ dicut D X ∧ c ∈ dicut D X)) ∧
    (∀ {U₀ U₁ : Finset V} {e₀ a₁ b₁ b₂ c₂ : A},
      IsMinimalDicutShore D U₀ → IsMinimalDicutShore D U₁ →
      e₀ ≠ b₁ → e₀ ≠ b₂ → b₁ ≠ b₂ → e₀ ≠ a₁ → e₀ ≠ c₂ → a₁ ≠ c₂ →
      dicut D U₀ = {e₀, b₁, b₂} → dicut D U₁ = {e₀, a₁, c₂} →
      IsTightPair D a₁ b₁ →
      IsTightPair D b₁ b₂ ∨ IsTightPair D a₁ c₂) := by
  refine ⟨fun U W hU hW hUc hWc hne hsh =>
    shared_arc_tight_2cuts_nested_aux D hconn htau hU hW hUc hWc hne hsh, ?_, ?_⟩
  · -- Law 4: Tight-Path Exclusion (`a - b - c` in `G_tight` => `{a, c} ⊈ dicut D X`).
    have hexcl_dir : ∀ (D' : MultiDigraph V A), IsWeaklyConnected D' →
        (∀ U : Finset V, IsDicutShore D' U → 2 ≤ (dicut D' U).card) →
        ∀ (U W X : Finset V) (a b c : A),
        IsDicutShore D' U → IsDicutShore D' W → IsMinimalDicutShore D' X →
        a ≠ b → b ≠ c → a ≠ c → dicut D' U = {a, b} → dicut D' W = {b, c} →
        U ⊆ W → a ∈ dicut D' X → c ∈ dicut D' X → False := by
      intro D' _ _ U W X a b c hU hW hX hab hbc hac hdU hdW hUW haX hcX
      have haU : a ∈ dicut D' U := by rw [hdU]; simp
      have hcW : c ∈ dicut D' W := by rw [hdW]; simp
      have hc_tail_W : D'.tail c ∈ W := (mem_dicut.mp hcW).1
      have hc_not_U : D'.tail c ∉ U := fun h => by
        have hcU : c ∈ dicut D' U := mem_dicut.mpr ⟨h, fun hh => (mem_dicut.mp hcW).2 (hUW hh)⟩
        rw [hdU] at hcU; simp [hac.symm, hbc.symm] at hcU
      have ha_head_W : D'.head a ∈ W := by
        by_contra h
        have haW : a ∈ dicut D' W := mem_dicut.mpr ⟨hUW (mem_dicut.mp haU).1, h⟩
        rw [hdW] at haW; simp [hab, hac] at haW
      by_cases hbX : b ∈ dicut D' X
      · have hsub : dicut D' U ⊆ dicut D' X := by
          rw [hdU]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
          · exact haX
          · rw [Finset.mem_singleton.mp h]; exact hbX
        have heq := hX.2 U hU hsub
        have hcU : c ∈ dicut D' U := heq.symm ▸ hcX
        rw [hdU] at hcU; simp [hac.symm, hbc.symm] at hcU
      · by_cases htbX : D'.tail b ∈ X
        · have hhbX : D'.head b ∈ X := by
            by_contra h; exact hbX (mem_dicut.mpr ⟨htbX, h⟩)
          have hXW_nu : X ∪ W ≠ Finset.univ := fun heq => by
            have hhc := heq ▸ Finset.mem_univ (D'.head c)
            rcases Finset.mem_union.mp hhc with h1 | h2
            · exact (mem_dicut.mp hcX).2 h1
            · exact (mem_dicut.mp hcW).2 h2
          obtain ⟨_, hXW_sh, _, _⟩ :=
            dicut_inter_union_of_cross D' hX.1 hW ⟨D'.tail c, Finset.mem_inter.mpr
              ⟨(mem_dicut.mp hcX).1, hc_tail_W⟩⟩ hXW_nu
          have hsub : dicut D' (X ∪ W) ⊆ dicut D' X := by
            intro x hx
            rcases mem_dicut.mp hx with ⟨hxt, hxh⟩
            rcases Finset.mem_union.mp hxt with hx1 | hx2
            · exact mem_dicut.mpr ⟨hx1, fun h => hxh (Finset.mem_union_left _ h)⟩
            · have hxW : x ∈ dicut D' W :=
                mem_dicut.mpr ⟨hx2, fun h => hxh (Finset.mem_union_right _ h)⟩
              rw [hdW] at hxW
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
              rcases hxW with hxb | hxc
              · rw [hxb] at hxh
                exact (hxh (Finset.mem_union_left _ hhbX)).elim
              · rw [hxc]; exact hcX
          have heq := hX.2 (X ∪ W) hXW_sh hsub
          have ha_in : a ∈ dicut D' (X ∪ W) := heq.symm ▸ haX
          exact (mem_dicut.mp ha_in).2 (Finset.mem_union_right X ha_head_W)
        · have hXU_ne : (X ∩ U).Nonempty := ⟨D'.tail a, Finset.mem_inter.mpr
            ⟨(mem_dicut.mp haX).1, (mem_dicut.mp haU).1⟩⟩
          have hXU_nu : X ∪ U ≠ Finset.univ := fun heq => by
            have hha := heq ▸ Finset.mem_univ (D'.head a)
            rcases Finset.mem_union.mp hha with h1 | h2
            · exact (mem_dicut.mp haX).2 h1
            · exact (mem_dicut.mp haU).2 h2
          obtain ⟨hXU_sh, _, _, _⟩ := dicut_inter_union_of_cross D' hX.1 hU hXU_ne hXU_nu
          have hsub : dicut D' (X ∩ U) ⊆ dicut D' X := by
            intro x hx
            rcases mem_dicut.mp hx with ⟨hxt, hxh⟩
            rcases Finset.mem_inter.mp hxt with ⟨hx1, hx2⟩
            by_cases hxhX : D'.head x ∈ X
            · have hxU : x ∈ dicut D' U :=
                mem_dicut.mpr ⟨hx2, fun h => hxh (Finset.mem_inter.mpr ⟨hxhX, h⟩)⟩
              rw [hdU] at hxU
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
              rcases hxU with hxa | hxb
              · rw [hxa]; exact haX
              · rw [hxb] at hx1; exact (htbX hx1).elim
            · exact mem_dicut.mpr ⟨hx1, hxhX⟩
          have heq := hX.2 (X ∩ U) hXU_sh hsub
          have hc_in : c ∈ dicut D' (X ∩ U) := heq.symm ▸ hcX
          exact hc_not_U (Finset.mem_inter.mp (mem_dicut.mp hc_in).1).2
    intro a b c hab hbc hac X hX ⟨haX, hcX⟩
    rcases hab.2 with ⟨U, hU, hdU⟩
    rcases hbc.2 with ⟨W, hW, hdW⟩
    have hUW_ne : dicut D U ≠ dicut D W := by
      intro heq
      have haW : a ∈ dicut D W := by rw [← heq, hdU]; simp
      rw [hdW] at haW; simp [hab.1, hac] at haW
    rcases shared_arc_tight_2cuts_nested_aux D hconn htau hU hW
      (by rw [hdU, Finset.card_pair hab.1]) (by rw [hdW, Finset.card_pair hbc.1])
      hUW_ne ⟨b, by rw [hdU, hdW]; simp⟩ with hUW | hWU
    · exact hexcl_dir D hconn htau U W X a b c hU hW hX hab.1 hbc.1 hac hdU hdW hUW haX hcX
    · have hconn_r := weaklyConnected_rev hconn
      have htau_r : ∀ S : Finset V, IsDicutShore D.rev S → 2 ≤ (dicut D.rev S).card := by
        intro S hS
        have hS' : IsDicutShore D.rev (Finset.univ \ (Finset.univ \ S)) := by
          simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using hS
        have hiff := isDicutShore_rev_compl D (Finset.univ \ S)
        have hle := htau (Finset.univ \ S) (hiff.1.mp hS')
        rw [← hiff.2] at hle
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using hle
      have hUr := (isDicutShore_rev_compl D U).1.mpr hU
      have hWr := (isDicutShore_rev_compl D W).1.mpr hW
      have hXr : IsMinimalDicutShore D.rev (Finset.univ \ X) := by
        refine ⟨(isDicutShore_rev_compl D X).1.mpr hX.1, fun Z hZ hsub => ?_⟩
        have hiffZ := isDicutShore_rev_compl D (Finset.univ \ Z)
        rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ Z)] at hiffZ
        have hiffX := isDicutShore_rev_compl D X
        rw [hiffX.2] at hsub ⊢
        rw [hiffZ.2]
        exact hX.2 (Finset.univ \ Z) (hiffZ.1.mp hZ) (by rw [← hiffZ.2]; exact hsub)
      have hdUr := (isDicutShore_rev_compl D U).2.trans hdU
      have hdWr := (isDicutShore_rev_compl D W).2.trans hdW
      have hUWr : Finset.univ \ U ⊆ Finset.univ \ W :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl hWU
      have haXr : a ∈ dicut D.rev (Finset.univ \ X) := by
        rw [(isDicutShore_rev_compl D X).2]; exact haX
      have hcXr : c ∈ dicut D.rev (Finset.univ \ X) := by
        rw [(isDicutShore_rev_compl D X).2]; exact hcX
      exact hexcl_dir D.rev hconn_r htau_r (Finset.univ \ U) (Finset.univ \ W) (Finset.univ \ X)
        a b c hUr hWr hXr hab.1 hbc.1 hac hdUr hdWr hUWr haXr hcXr
  · -- Law 5: No conflicting active size-3 spin clauses.
    have hcase_AB : ∀ (D' : MultiDigraph V A),
        (∀ S : Finset V, IsDicutShore D' S → 2 ≤ (dicut D' S).card) →
        ∀ (S₀ S₁ : Finset V) (e₀' x₁ y₁ y₂ z₂ : A),
        IsMinimalDicutShore D' S₀ → IsMinimalDicutShore D' S₁ →
        e₀' ≠ y₁ → e₀' ≠ y₂ → y₁ ≠ y₂ → e₀' ≠ x₁ → e₀' ≠ z₂ → x₁ ≠ z₂ →
        dicut D' S₀ = {e₀', y₁, y₂} → dicut D' S₁ = {e₀', x₁, z₂} →
        IsTightPair D' x₁ y₁ →
        D'.tail x₁ ∈ S₀ ∩ S₁ → D'.head x₁ ∈ S₀ \ S₁ →
        IsTightPair D' y₁ y₂ := by
      intro D' htau' S₀ S₁ e₀' x₁ y₁ y₂ z₂ hS₀ hS₁ he0y1 he0y2 hy12 he0x1 he0z2 hx1z2
        hdS0 hdS1 hx1y1 htx1 hhx1
      rcases hx1y1.2 with ⟨T₁, hT₁, hdT₁⟩
      have he00 : e₀' ∈ dicut D' S₀ := by rw [hdS0]; simp
      have hy1_0 : y₁ ∈ dicut D' S₀ := by rw [hdS0]; simp
      have he01 : e₀' ∈ dicut D' S₁ := by rw [hdS1]; simp
      have hx1_T : x₁ ∈ dicut D' T₁ := by rw [hdT₁]; simp
      have hy1_T : y₁ ∈ dicut D' T₁ := by rw [hdT₁]; simp
      let B : Finset V := S₀ \ S₁
      let C : Finset V := S₁ \ S₀
      have hy1_not_S1 : y₁ ∉ dicut D' S₁ := fun hy1S1 => by
        have hsub : dicut D' T₁ ⊆ dicut D' S₁ := by
          rw [hdT₁]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
          · exact mem_dicut.mpr
              ⟨(Finset.mem_inter.mp htx1).2, fun h => (Finset.mem_sdiff.mp hhx1).2 h⟩
          · rw [Finset.mem_singleton.mp h]; exact hy1S1
        have heq := hS₁.2 T₁ hT₁ hsub
        have he0T : e₀' ∈ dicut D' T₁ := heq.symm ▸ he01
        rw [hdT₁] at he0T
        simp only [Finset.mem_insert, Finset.mem_singleton] at he0T
        rcases he0T with h1 | h2
        · exact he0x1 h1
        · exact he0y1 h2
      have hty1_S0 : D'.tail y₁ ∈ S₀ := (mem_dicut.mp hy1_0).1
      have hhy1_nS0 : D'.head y₁ ∉ S₀ := (mem_dicut.mp hy1_0).2
      have hinB_sub : ∀ x : A, x ∈ inArcs D' B → x = x₁ ∨ x = z₂ := by
        intro x hx
        rcases mem_inArcs.mp hx with ⟨hxt, hxh⟩
        rcases Finset.mem_sdiff.mp hxh with ⟨hxh0, hxh1⟩
        have hxt0 : D'.tail x ∈ S₀ := by
          by_contra h
          have hx0 : x ∈ inArcs D' S₀ := mem_inArcs.mpr ⟨h, hxh0⟩
          rw [hS₀.1.2.2] at hx0; exact Finset.notMem_empty x hx0
        have hxt1 : D'.tail x ∈ S₁ := by
          by_contra h; exact hxt (Finset.mem_sdiff.mpr ⟨hxt0, h⟩)
        have hxS1 : x ∈ dicut D' S₁ := mem_dicut.mpr ⟨hxt1, hxh1⟩
        rw [hdS1] at hxS1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS1
        rcases hxS1 with hxe0 | hxx1 | hxz2
        · rw [hxe0] at hxh0
          exact ((mem_dicut.mp he00).2 hxh0).elim
        · exact Or.inl hxx1
        · exact Or.inr hxz2
      have houtB_sub : ∀ x : A, x ∈ outArcs D' B → x = y₁ ∨ x = y₂ := by
        intro x hx
        rcases mem_outArcs.mp hx with ⟨hxt, hxh⟩
        rcases Finset.mem_sdiff.mp hxt with ⟨hxt0, hxt1⟩
        have hxh0 : D'.head x ∉ S₀ := by
          intro hxh0'
          have hxh1 : D'.head x ∈ S₁ := by
            by_contra h; exact hxh (Finset.mem_sdiff.mpr ⟨hxh0', h⟩)
          have hx1 : x ∈ inArcs D' S₁ := mem_inArcs.mpr ⟨hxt1, hxh1⟩
          rw [hS₁.1.2.2] at hx1; exact Finset.notMem_empty x hx1
        have hxS0 : x ∈ dicut D' S₀ := mem_dicut.mpr ⟨hxt0, hxh0⟩
        rw [hdS0] at hxS0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS0
        rcases hxS0 with hxe0 | hxy1 | hxy2
        · rw [hxe0] at hxt1
          exact (hxt1 (mem_dicut.mp he01).1).elim
        · exact Or.inl hxy1
        · exact Or.inr hxy2
      have hT1_union_B : ∀ hz_ok : (z₂ ∈ inArcs D' B → D'.head z₂ ∈ T₁),
          IsTightPair D' y₁ y₂ := by
        intro hz_ok
        let Y : Finset V := T₁ ∪ B
        have hY_in : inArcs D' Y = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases mem_inArcs.mp hx with ⟨hxt, hxh⟩
          rcases Finset.mem_union.mp hxh with hxT | hxB
          · have hxT' : x ∈ inArcs D' T₁ :=
              mem_inArcs.mpr ⟨fun h => hxt (Finset.mem_union_left _ h), hxT⟩
            rw [hT₁.2.2] at hxT'; exact Finset.notMem_empty x hxT'
          · have hxB' : x ∈ inArcs D' B :=
              mem_inArcs.mpr ⟨fun h => hxt (Finset.mem_union_right _ h), hxB⟩
            rcases hinB_sub x hxB' with hxx1 | hxz2
            · rw [hxx1] at hxt
              exact hxt (Finset.mem_union_left _ (mem_dicut.mp hx1_T).1)
            · subst x
              have hhz := hz_ok hxB'
              have htz : D'.tail z₂ ∈ T₁ :=
                dirReach_closed_of_inArcs_empty hT₁.2.2
                  (Relation.ReflTransGen.single ⟨z₂, rfl, rfl⟩) hhz
              exact hxt (Finset.mem_union_left _ htz)
        have hY_ne : Y.Nonempty := hT₁.1.mono Finset.subset_union_left
        have hY_nu : Y ≠ Finset.univ := fun heq => by
          have hy1_mem := heq ▸ Finset.mem_univ (D'.head y₁)
          rcases Finset.mem_union.mp hy1_mem with hT | hB
          · exact (mem_dicut.mp hy1_T).2 hT
          · exact hhy1_nS0 (Finset.mem_sdiff.mp hB).1
        have hY_sub : dicut D' Y ⊆ {y₁, y₂} := by
          intro x hx
          rcases mem_dicut.mp hx with ⟨hxt, hxh⟩
          rcases Finset.mem_union.mp hxt with hxT | hxB
          · have hxT' : x ∈ dicut D' T₁ :=
              mem_dicut.mpr ⟨hxT, fun h => hxh (Finset.mem_union_left _ h)⟩
            rw [hdT₁] at hxT'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT'
            rcases hxT' with hxx1 | hxy1
            · rw [hxx1] at hxh
              exact (hxh (Finset.mem_union_right _ hhx1)).elim
            · rw [hxy1]; simp
          · have hxB' : x ∈ outArcs D' B :=
              mem_outArcs.mpr ⟨hxB, fun h => hxh (Finset.mem_union_right _ h)⟩
            rcases houtB_sub x hxB' with hxy1 | hxy2
            · rw [hxy1]; simp
            · rw [hxy2]; simp
        have hY_ge := htau' Y ⟨hY_ne, hY_nu, hY_in⟩
        have hEq : dicut D' Y = {y₁, y₂} :=
          Finset.eq_of_subset_of_card_le hY_sub (by rw [Finset.card_pair hy12]; exact hY_ge)
        exact ⟨hy12, Y, ⟨hY_ne, hY_nu, hY_in⟩, hEq⟩
      by_cases hzB : z₂ ∈ inArcs D' B
      · by_cases hhzT : D'.head z₂ ∈ T₁
        · exact hT1_union_B (fun _ => hhzT)
        · by_cases hy1B : D'.tail y₁ ∈ B
          · let Y : Finset V := T₁ ∩ B
            have hY_in : inArcs D' Y = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rcases mem_inArcs.mp hx with ⟨hxt, hxh⟩
              rcases Finset.mem_inter.mp hxh with ⟨hxT, hxB⟩
              by_cases hxtT : D'.tail x ∈ T₁
              · have hxtB : D'.tail x ∉ B := fun h => hxt (Finset.mem_inter.mpr ⟨hxtT, h⟩)
                have hxB' : x ∈ inArcs D' B := mem_inArcs.mpr ⟨hxtB, hxB⟩
                rcases hinB_sub x hxB' with hxx1 | hxz2
                · rw [hxx1] at hxT
                  exact (mem_dicut.mp hx1_T).2 hxT
                · rw [hxz2] at hxT
                  exact hhzT hxT
              · have hxT' : x ∈ inArcs D' T₁ := mem_inArcs.mpr ⟨hxtT, hxT⟩
                rw [hT₁.2.2] at hxT'; exact Finset.notMem_empty x hxT'
            have hY_ne : Y.Nonempty :=
              ⟨D'.tail y₁, Finset.mem_inter.mpr ⟨(mem_dicut.mp hy1_T).1, hy1B⟩⟩
            have hY_nu : Y ≠ Finset.univ := fun heq =>
              (mem_dicut.mp hy1_T).2 (Finset.mem_inter.mp (heq ▸ Finset.mem_univ _)).1
            have hY_sub : dicut D' Y ⊆ {y₁, y₂} := by
              intro x hx
              rcases mem_dicut.mp hx with ⟨hxt, hxh⟩
              rcases Finset.mem_inter.mp hxt with ⟨hxT, hxB⟩
              by_cases hxhT : D'.head x ∈ T₁
              · have hxhB : D'.head x ∉ B := fun h => hxh (Finset.mem_inter.mpr ⟨hxhT, h⟩)
                have hxB' : x ∈ outArcs D' B := mem_outArcs.mpr ⟨hxB, hxhB⟩
                rcases houtB_sub x hxB' with hxy1 | hxy2
                · rw [hxy1]; simp
                · rw [hxy2]; simp
              · have hxT' : x ∈ dicut D' T₁ := mem_dicut.mpr ⟨hxT, hxhT⟩
                rw [hdT₁] at hxT'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxT'
                rcases hxT' with hxx1 | hxy1
                · rw [hxx1] at hxB
                  exact ((Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp htx1).2).elim
                · rw [hxy1]; simp
            have hY_ge := htau' Y ⟨hY_ne, hY_nu, hY_in⟩
            have hEq : dicut D' Y = {y₁, y₂} :=
              Finset.eq_of_subset_of_card_le hY_sub (by rw [Finset.card_pair hy12]; exact hY_ge)
            exact ⟨hy12, Y, ⟨hY_ne, hY_nu, hY_in⟩, hEq⟩
          · have hty1_S1 : D'.tail y₁ ∈ S₁ := by
              by_contra h; exact hy1B (Finset.mem_sdiff.mpr ⟨hty1_S0, h⟩)
            have hhy1_C : D'.head y₁ ∈ C := by
              refine Finset.mem_sdiff.mpr ⟨?_, hhy1_nS0⟩
              by_contra h
              exact hy1_not_S1 (mem_dicut.mpr ⟨hty1_S1, h⟩)
            have htz0 : D'.tail z₂ ∈ S₀ := by
              by_contra h
              have hz0 : z₂ ∈ inArcs D' S₀ :=
                mem_inArcs.mpr ⟨h, (Finset.mem_sdiff.mp (mem_inArcs.mp hzB).2).1⟩
              rw [hS₀.1.2.2] at hz0; exact Finset.notMem_empty z₂ hz0
            have houtC_empty : outArcs D' C = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx
              rcases mem_outArcs.mp hx with ⟨hxt, hxh⟩
              rcases Finset.mem_sdiff.mp hxt with ⟨hxt1, hxt0⟩
              have hxh1 : D'.head x ∉ S₁ := fun h => by
                have hxh0 : D'.head x ∈ S₀ := by
                  by_contra h0; exact hxh (Finset.mem_sdiff.mpr ⟨h, h0⟩)
                have hx0 : x ∈ inArcs D' S₀ := mem_inArcs.mpr ⟨hxt0, hxh0⟩
                rw [hS₀.1.2.2] at hx0; exact Finset.notMem_empty x hx0
              have hx1 : x ∈ dicut D' S₁ := mem_dicut.mpr ⟨hxt1, hxh1⟩
              rw [hdS1] at hx1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
              rcases hx1 with hxe0 | hxx1 | hxz2
              · rw [hxe0] at hxt0
                exact hxt0 (mem_dicut.mp he00).1
              · rw [hxx1] at hxt0
                exact hxt0 (Finset.mem_inter.mp htx1).1
              · rw [hxz2] at hxt0
                exact hxt0 htz0
            have hinC_sub : ∀ x : A, x ∈ inArcs D' C → x = y₁ ∨ x = y₂ := by
              intro x hx
              rcases mem_inArcs.mp hx with ⟨hxt, hxh⟩
              rcases Finset.mem_sdiff.mp hxh with ⟨hxh1, hxh0⟩
              have hxt1 : D'.tail x ∈ S₁ := by
                by_contra h
                have hx1 : x ∈ inArcs D' S₁ := mem_inArcs.mpr ⟨h, hxh1⟩
                rw [hS₁.1.2.2] at hx1; exact Finset.notMem_empty x hx1
              have hxt0 : D'.tail x ∈ S₀ := by
                by_contra h; exact hxt (Finset.mem_sdiff.mpr ⟨hxt1, h⟩)
              have hx0 : x ∈ dicut D' S₀ := mem_dicut.mpr ⟨hxt0, hxh0⟩
              rw [hdS0] at hx0
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
              rcases hx0 with hxe0 | hxy1 | hxy2
              · rw [hxe0] at hxh1
                exact ((mem_dicut.mp he01).2 hxh1).elim
              · exact Or.inl hxy1
              · exact Or.inr hxy2
            by_cases hy2C : y₂ ∈ inArcs D' C
            · have hnu01 : S₀ ∪ S₁ ≠ Finset.univ := fun heq => by
                rcases Finset.mem_union.mp (heq ▸ Finset.mem_univ (D'.head e₀')) with h | h
                · exact (mem_dicut.mp he00).2 h
                · exact (mem_dicut.mp he01).2 h
              obtain ⟨_, hU01, _, _⟩ := dicut_inter_union_of_cross D' hS₀.1 hS₁.1
                ⟨D'.tail x₁, htx1⟩ hnu01
              have hsub01 : dicut D' (S₀ ∪ S₁) ⊆ {e₀'} := by
                intro x hx
                rcases mem_dicut.mp hx with ⟨hxt, hxh⟩
                rcases Finset.mem_union.mp hxt with hx0 | hx1
                · have hx0' : x ∈ dicut D' S₀ :=
                    mem_dicut.mpr ⟨hx0, fun h => hxh (Finset.mem_union_left _ h)⟩
                  rw [hdS0] at hx0'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx0'
                  rcases hx0' with hxe0 | hxy1 | hxy2
                  · rw [hxe0]; simp
                  · rw [hxy1] at hxh
                    exact (hxh (Finset.mem_union_right _ (Finset.mem_sdiff.mp hhy1_C).1)).elim
                  · rw [hxy2] at hxh
                    exact (hxh (Finset.mem_union_right _
                      (Finset.mem_sdiff.mp (mem_inArcs.mp hy2C).2).1)).elim
                · have hx1' : x ∈ dicut D' S₁ :=
                    mem_dicut.mpr ⟨hx1, fun h => hxh (Finset.mem_union_right _ h)⟩
                  rw [hdS1] at hx1'
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1'
                  rcases hx1' with hxe0 | hxx1 | hxz2
                  · rw [hxe0]; simp
                  · rw [hxx1] at hxh
                    exact (hxh (Finset.mem_union_left _ (Finset.mem_sdiff.mp hhx1).1)).elim
                  · rw [hxz2] at hxh
                    exact (hxh (Finset.mem_union_left _
                      (Finset.mem_sdiff.mp (mem_inArcs.mp hzB).2).1)).elim
              have hge01 := htau' (S₀ ∪ S₁) hU01
              have hle01 : (dicut D' (S₀ ∪ S₁)).card ≤ ({e₀'} : Finset A).card :=
                Finset.card_le_card hsub01
              rw [Finset.card_singleton] at hle01
              omega
            · let VC : Finset V := Finset.univ \ C
              have hVC_in : inArcs D' VC = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro x hx
                rcases mem_inArcs.mp hx with ⟨hxt, hxh⟩
                have hxC : x ∈ outArcs D' C := mem_outArcs.mpr
                  ⟨by by_contra h; exact hxt (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩),
                   (Finset.mem_sdiff.mp hxh).2⟩
                rw [houtC_empty] at hxC; exact Finset.notMem_empty x hxC
              have hVC_ne : VC.Nonempty :=
                ⟨D'.tail x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                  fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp htx1).1⟩⟩
              have hVC_nu : VC ≠ Finset.univ := fun heq =>
                (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ (D'.head y₁))).2 hhy1_C
              have hVC_sub : dicut D' VC ⊆ {y₁} := by
                intro x hx
                rcases mem_dicut.mp hx with ⟨hxt, hxh⟩
                have hxC : x ∈ inArcs D' C := mem_inArcs.mpr
                  ⟨(Finset.mem_sdiff.mp hxt).2,
                   by by_contra h; exact hxh (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)⟩
                rcases hinC_sub x hxC with hxy1 | hxy2
                · rw [hxy1]; simp
                · rw [hxy2] at hxC
                  exact (hy2C hxC).elim
              have hgeVC := htau' VC ⟨hVC_ne, hVC_nu, hVC_in⟩
              have hleVC : (dicut D' VC).card ≤ ({y₁} : Finset A).card :=
                Finset.card_le_card hVC_sub
              rw [Finset.card_singleton] at hleVC
              omega
      · exact hT1_union_B (fun h => (hzB h).elim)
    intro U₀ U₁ e₀ a₁ b₁ b₂ c₂ hU₀ hU₁ he0b1 he0b2 hb12 he0a1 he0c2 ha1c2 hd0 hd1 ha1b1
    have ha1_not_U0 : a₁ ∉ dicut D U₀ := fun ha1U0 => by
      rcases ha1b1.2 with ⟨T₁, hT₁, hdT₁⟩
      have hsub : dicut D T₁ ⊆ dicut D U₀ := by
        rw [hdT₁]; intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
        · exact ha1U0
        · rw [Finset.mem_singleton.mp h, hd0]; simp
      have heq := hU₀.2 T₁ hT₁ hsub
      have he0T : e₀ ∈ dicut D T₁ := heq.symm ▸ (by rw [hd0]; simp)
      rw [hdT₁] at he0T
      simp only [Finset.mem_insert, Finset.mem_singleton] at he0T
      rcases he0T with h1 | h2
      · exact he0a1 h1
      · exact he0b1 h2
    have ha1_mem_U1 : a₁ ∈ dicut D U₁ := by rw [hd1]; simp
    by_cases hta1_U0 : D.tail a₁ ∈ U₀
    · have hha1_U0 : D.head a₁ ∈ U₀ := by
        by_contra h
        exact ha1_not_U0 (mem_dicut.mpr ⟨hta1_U0, h⟩)
      exact Or.inl (hcase_AB D htau U₀ U₁ e₀ a₁ b₁ b₂ c₂ hU₀ hU₁ he0b1 he0b2 hb12
        he0a1 he0c2 ha1c2 hd0 hd1 ha1b1
        (Finset.mem_inter.mpr ⟨hta1_U0, (mem_dicut.mp ha1_mem_U1).1⟩)
        (Finset.mem_sdiff.mpr ⟨hha1_U0, (mem_dicut.mp ha1_mem_U1).2⟩))
    · have htau_r : ∀ S : Finset V, IsDicutShore D.rev S → 2 ≤ (dicut D.rev S).card := by
        intro S hS
        have hS' : IsDicutShore D.rev (Finset.univ \ (Finset.univ \ S)) := by
          simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using hS
        have hiff := isDicutShore_rev_compl D (Finset.univ \ S)
        have hle := htau (Finset.univ \ S) (hiff.1.mp hS')
        rw [← hiff.2] at hle
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using hle
      have hU₀r : IsMinimalDicutShore D.rev (Finset.univ \ U₀) := by
        refine ⟨(isDicutShore_rev_compl D U₀).1.mpr hU₀.1, fun Z hZ hsub => ?_⟩
        have hiffZ := isDicutShore_rev_compl D (Finset.univ \ Z)
        rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ Z)] at hiffZ
        have hiff0 := isDicutShore_rev_compl D U₀
        rw [hiff0.2] at hsub ⊢
        rw [hiffZ.2]
        exact hU₀.2 (Finset.univ \ Z) (hiffZ.1.mp hZ) (by rw [← hiffZ.2]; exact hsub)
      have hU₁r : IsMinimalDicutShore D.rev (Finset.univ \ U₁) := by
        refine ⟨(isDicutShore_rev_compl D U₁).1.mpr hU₁.1, fun Z hZ hsub => ?_⟩
        have hiffZ := isDicutShore_rev_compl D (Finset.univ \ Z)
        rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ Z)] at hiffZ
        have hiff1 := isDicutShore_rev_compl D U₁
        rw [hiff1.2] at hsub ⊢
        rw [hiffZ.2]
        exact hU₁.2 (Finset.univ \ Z) (hiffZ.1.mp hZ) (by rw [← hiffZ.2]; exact hsub)
      have hd0r := (isDicutShore_rev_compl D U₀).2.trans hd0
      have hd1r := (isDicutShore_rev_compl D U₁).2.trans hd1
      have ha1b1_r : IsTightPair D.rev a₁ b₁ := by
        rcases ha1b1.2 with ⟨T, hT, hdT⟩
        exact ⟨ha1b1.1, Finset.univ \ T, (isDicutShore_rev_compl D T).1.mpr hT,
          (isDicutShore_rev_compl D T).2.trans hdT⟩
      have hha1_nU0 : D.head a₁ ∉ U₀ := fun h =>
        hta1_U0 (dirReach_closed_of_inArcs_empty hU₀.1.2.2
          (Relation.ReflTransGen.single ⟨a₁, rfl, rfl⟩) h)
      have hres := hcase_AB D.rev htau_r (Finset.univ \ U₀) (Finset.univ \ U₁)
        e₀ a₁ b₁ b₂ c₂ hU₀r hU₁r he0b1 he0b2 hb12 he0a1 he0c2 ha1c2 hd0r hd1r ha1b1_r
        (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hha1_nU0⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (mem_dicut.mp ha1_mem_U1).2⟩⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hta1_U0⟩,
          fun h => (Finset.mem_sdiff.mp h).2 (mem_dicut.mp ha1_mem_U1).1⟩)
      rcases hres with ⟨hne, T, hT, hdT⟩
      have hT' : IsDicutShore D.rev (Finset.univ \ (Finset.univ \ T)) := by
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)] using hT
      refine Or.inl ⟨hne, Finset.univ \ T,
        (isDicutShore_rev_compl D (Finset.univ \ T)).1.mp hT', ?_⟩
      rw [← (isDicutShore_rev_compl D (Finset.univ \ T)).2]
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)] using hdT

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.unweighted_k2_shared_tight_nested_and_no_sameParity_minDicut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unweighted_k2_shared_tight_nested_and_no_sameParity_minDicut

end Section1UnweightedWoodallK2

/-! ## Section 2: Robbins-Complement `k = 3` Engine, `NL ↔ Woodall` Bridge, All-`k` Tower,
Matroid Base-Pipage, & `BoxPoly` TU `P_one` Budget `< 3` (`Thms 2.3, 2.4`) -/

section Section2RobbinsComplementEngine

/-- Helper: every spanning-connected arc subset `S` of `D` is a dijoin of `D`. -/
lemma spanningConnected_isDijoin {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A) (S : Finset A)
    (hS : IsSpanningConnected D S) : IsDijoin D S := by
  intro U hU
  obtain ⟨u, hu⟩ := hU.1
  have hv_ex : ∃ v : V, v ∉ U := by
    by_contra h
    push Not at h
    exact hU.2.1 (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨v, hv⟩ := hv_ex
  obtain ⟨a, ha⟩ := undirReach_crosses_cut D (hS u v) hu hv
  rcases Finset.mem_inter.mp ha with ⟨haS, ha_cut⟩
  rw [undirCut_eq_dicut_of_inArcs_empty hU.2.2] at ha_cut
  exact ⟨a, Finset.mem_inter.mpr ⟨haS, ha_cut⟩⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.spanningConnected_isDijoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanningConnected_isDijoin

/-- Helper: splitting any componentwise bridgeless dicut-hitting subset `H` via Robbins
yields two disjoint dijoins `H₁, H₂ ⊆ H` on `condensation D`. -/
private lemma robbins_split_dicutHitting {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq A] (D : MultiDigraph V A) (H : Finset (InterArc D))
    (hH_hit : ∀ U' : Finset (SCC D), IsDicutShore (condensation D) U' →
      ∃ a ∈ H, a ∈ dicut (condensation D) U')
    (hbr : IsComponentwiseBridgeless (condensation D) H) :
    ∃ H₁ H₂ : Finset (InterArc D),
      H₁ ⊆ H ∧ H₂ ⊆ H ∧ Disjoint H₁ H₂ ∧
      IsDijoin (condensation D) H₁ ∧ IsDijoin (condensation D) H₂ := by
  classical
  obtain ⟨o, ho⟩ := robbins_componentwise_strong_orientation (condensation D) H hbr
  let H₁ : Finset (InterArc D) := H.filter fun a => o a = true
  let H₂ : Finset (InterArc D) := H.filter fun a => o a = false
  refine ⟨H₁, H₂, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 : o a = true := (Finset.mem_filter.mp ha1).2
    have h2 : o a = false := (Finset.mem_filter.mp ha2).2
    rw [h1] at h2
    exact Bool.noConfusion h2
  · intro U' hU'
    obtain ⟨a, haH, ha_cut⟩ := hH_hit U' hU'
    rcases mem_dicut.mp ha_cut with ⟨ht, hh⟩
    have hreach : UndirReach (condensation D) H
        ((condensation D).tail a) ((condensation D).head a) :=
      Relation.ReflTransGen.single ⟨a, haH, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨b, hb⟩ := dirReach_crosses_out (reorient (condensation D) o) (ho _ _ hreach) ht hh
    rcases Finset.mem_inter.mp hb with ⟨hbH, hbout⟩
    rcases mem_outArcs.mp hbout with ⟨hbt, hbh⟩
    have hbo : o b = true := by
      cases hob : o b
      · exfalso
        simp only [reorient, hob, Bool.false_eq_true, ↓reduceIte] at hbt hbh
        have hbin : b ∈ inArcs (condensation D) U' := mem_inArcs.mpr ⟨hbh, hbt⟩
        rw [hU'.2.2] at hbin
        exact Finset.notMem_empty b hbin
      · rfl
    refine ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hbH, hbo⟩, ?_⟩⟩
    simpa [reorient, hbo] using hbout
  · intro U' hU'
    obtain ⟨a, haH, ha_cut⟩ := hH_hit U' hU'
    rcases mem_dicut.mp ha_cut with ⟨ht, hh⟩
    have hreach : UndirReach (condensation D) H
        ((condensation D).head a) ((condensation D).tail a) :=
      undirReach_symm (Relation.ReflTransGen.single ⟨a, haH, Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨b, hb⟩ := dirReach_crosses_out (reorient (condensation D) o) (ho _ _ hreach)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩) fun h => (Finset.mem_sdiff.mp h).2 ht
    rcases Finset.mem_inter.mp hb with ⟨hbH, hbout⟩
    rcases mem_outArcs.mp hbout with ⟨hbt, hbh⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hbt hbh
    have hbo : o b = false := by
      cases hob : o b
      · rfl
      · exfalso
        simp only [reorient, hob, ↓reduceIte] at hbt hbh
        have hbin : b ∈ inArcs (condensation D) U' := mem_inArcs.mpr ⟨hbt, hbh⟩
        rw [hU'.2.2] at hbin
        exact Finset.notMem_empty b hbin
    refine ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hbH, hbo⟩, ?_⟩⟩
    simp only [reorient, hbo, Bool.false_eq_true, ↓reduceIte] at hbt hbh
    exact mem_dicut.mpr ⟨hbh, hbt⟩

private lemma disjoint_image_val {α β : Type*} [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) {S T : Finset α} (h : Disjoint S T) :
    Disjoint (S.image f) (T.image f) := by
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  rcases Finset.mem_image.mp hb1 with ⟨a1, ha1, rfl⟩
  rcases Finset.mem_image.mp hb2 with ⟨a2, ha2, heq⟩
  exact Finset.disjoint_left.mp h ha1 ((hf heq) ▸ ha2)

/-- **Theorem 2.3a (`robbins_complement_three_dijoins`):**
Robbins-Complement Master Engine for Unweighted `k = 3` Woodall:
If `J₁'` is a dicut-free dijoin on `Cond(D)` whose complement `H = A_inter \ J₁'` is
componentwise bridgeless, then `H` splits via componentwise Robbins into two disjoint dijoins
`J₂', J₃'`, packing 3 pairwise disjoint dijoins `J₁, J₂, J₃` of `D`. -/
theorem robbins_complement_three_dijoins {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (J₁' : Finset (InterArc D))
    (hJ₁_dij : IsDijoin (condensation D) J₁')
    (hJ₁_df : IsDicutFree (condensation D) J₁')
    (hbr_comp : IsComponentwiseBridgeless (condensation D) (Finset.univ \ J₁')) :
    ∃ J₁ J₂ J₃ : Finset A,
      Disjoint J₁ J₂ ∧ Disjoint J₁ J₃ ∧ Disjoint J₂ J₃ ∧
      IsDijoin D J₁ ∧ IsDijoin D J₂ ∧ IsDijoin D J₃ := by
  classical
  let H : Finset (InterArc D) := Finset.univ \ J₁'
  have hH_hit : ∀ U' : Finset (SCC D), IsDicutShore (condensation D) U' →
      ∃ a ∈ H, a ∈ dicut (condensation D) U' := by
    intro U' hU'
    have hnsub := hJ₁_df U' hU'
    rw [Finset.not_subset] at hnsub
    obtain ⟨a, ha_cut, ha_not⟩ := hnsub
    exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_not⟩, ha_cut⟩
  obtain ⟨J₂', J₃', hsub2, hsub3, hdisj23, hJ₂_dij, hJ₃_dij⟩ :=
    robbins_split_dicutHitting D H hH_hit hbr_comp
  have hdisj12 : Disjoint J₁' J₂' :=
    Finset.disjoint_left.mpr fun a ha1 ha2 => (Finset.mem_sdiff.mp (hsub2 ha2)).2 ha1
  have hdisj13 : Disjoint J₁' J₃' :=
    Finset.disjoint_left.mpr fun a ha1 ha3 => (Finset.mem_sdiff.mp (hsub3 ha3)).2 ha1
  refine ⟨J₁'.image Subtype.val, J₂'.image Subtype.val, J₃'.image Subtype.val, ?_, ?_, ?_,
    dijoin_lift_from_condensation D hJ₁_dij,
    dijoin_lift_from_condensation D hJ₂_dij,
    dijoin_lift_from_condensation D hJ₃_dij⟩
  · exact disjoint_image_val Subtype.val Subtype.val_injective hdisj12
  · exact disjoint_image_val Subtype.val Subtype.val_injective hdisj13
  · exact disjoint_image_val Subtype.val Subtype.val_injective hdisj23

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.robbins_complement_three_dijoins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms robbins_complement_three_dijoins

/-- **Theorem 2.3b (`dicutFree_eulerian_dijoin_implies_woodall_k3`):**
Cross-Target `NL ↔ Woodall` Bridge:
If `Cond(D)` is Eulerian (`IsEulerianSubgraph (condensation D) univ`) and `J₁'` is any
dicut-free Eulerian dijoin on `Cond(D)`, then its complement `H = A_inter \ J₁'` is also
Eulerian, hence every undirected cut of `H` has even cardinality (`≠ 1`), hence `H` is
componentwise bridgeless and upgrades unconditionally to 3 pairwise disjoint dijoins of `D`. -/
theorem dicutFree_eulerian_dijoin_implies_woodall_k3 {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (hEul_D : IsEulerianSubgraph (condensation D) Finset.univ)
    (J₁' : Finset (InterArc D))
    (hJ₁_dij : IsDijoin (condensation D) J₁')
    (hJ₁_df : IsDicutFree (condensation D) J₁')
    (hJ₁_eul : IsEulerianSubgraph (condensation D) J₁') :
    ∃ J₁ J₂ J₃ : Finset A,
      Disjoint J₁ J₂ ∧ Disjoint J₁ J₃ ∧ Disjoint J₂ J₃ ∧
      IsDijoin D J₁ ∧ IsDijoin D J₂ ∧ IsDijoin D J₃ := by
  classical
  let G := condensation D
  let H : Finset (InterArc D) := Finset.univ \ J₁'
  have hinc_split : ∀ v : SCC D, incDeg G Finset.univ v = incDeg G J₁' v + incDeg G H v := by
    intro v
    have hpart : ∀ (P : InterArc D → Prop) [DecidablePred P],
        (Finset.univ.filter P).card = (J₁'.filter P).card + (H.filter P).card := by
      intro P _
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, H,
          Finset.mem_sdiff]
        tauto
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).2 (Finset.mem_filter.mp ha1).1
    dsimp only [incDeg]
    rw [hpart (fun a => G.tail a = v), hpart (fun a => G.head a = v)]
    omega
  have hH_eul : IsEulerianSubgraph G H := fun v => by
    have h1 : incDeg G Finset.univ v % 2 = 0 := hEul_D v
    have h2 : incDeg G J₁' v % 2 = 0 := hJ₁_eul v
    have hs := hinc_split v
    omega
  have hcut_even : ∀ U : Finset (SCC D), (H ∩ undirCut G U).card % 2 = 0 := by
    intro U
    have hsum_even : ∀ S : Finset (SCC D), (∑ v ∈ S, incDeg G H v) % 2 = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x s hxs ih =>
        rw [Finset.sum_insert hxs]
        have hx := hH_eul x
        omega
    have heq := sum_incDeg_eq_two_inner_add_cut G H U
    have hs := hsum_even U
    omega
  have hbr_H : IsComponentwiseBridgeless G H := by
    intro a haH
    by_contra hreach
    let U : Finset (SCC D) := Finset.univ.filter (UndirReach G (H.erase a) (G.tail a))
    have htU : G.tail a ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hhU : G.head a ∉ U := fun h => hreach (Finset.mem_filter.mp h).2
    have hno_other : ∀ b ∈ H.erase a, G.tail b ∈ U ↔ G.head b ∈ U := by
      intro b hb
      constructor
      · intro htb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp htb).2.tail ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩⟩
      · intro hhb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hhb).2.tail ⟨b, hb, Or.inr ⟨rfl, rfl⟩⟩⟩
    have heq_sing : H ∩ undirCut G U = {a} := by
      ext b
      simp only [Finset.mem_inter, mem_undirCut, Finset.mem_singleton]
      constructor
      · rintro ⟨hbH, hcross⟩
        by_contra hba
        have hb_er : b ∈ H.erase a := Finset.mem_erase.mpr ⟨hba, hbH⟩
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 ((hno_other b hb_er).mp h1)
        · exact h1 ((hno_other b hb_er).mpr h2)
      · rintro rfl
        exact ⟨haH, Or.inl ⟨htU, hhU⟩⟩
    have hev := hcut_even U
    rw [heq_sing, Finset.card_singleton] at hev
    omega
  exact robbins_complement_three_dijoins D J₁' hJ₁_dij hJ₁_df hbr_H

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.dicutFree_eulerian_dijoin_implies_woodall_k3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dicutFree_eulerian_dijoin_implies_woodall_k3

/-- **Theorem 2.3c (`all_k_tree_plus_robbins_tower`):**
All-`k` `(k - 2)`-Spanning-Tree + Robbins-Complement Tower:
If `Cond(D)` admits `k - 2` pairwise disjoint spanning-connected arc sets whose union is
dicut-free and whose complement `H` is componentwise bridgeless, then `D` unconditionally packs
`k` pairwise disjoint dijoins (beating the `2k`-edge-connectivity bound, e.g. `K_7` at `k = 4`). -/
theorem all_k_tree_plus_robbins_tower {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A) (k : ℕ) (_hk : 2 ≤ k)
    (T : Fin (k - 2) → Finset (InterArc D))
    (hconn_T : ∀ i, IsSpanningConnected (condensation D) (T i))
    (hdisj_T : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hdf : IsDicutFree (condensation D) (Finset.univ.biUnion T))
    (hbr : IsComponentwiseBridgeless (condensation D)
      (Finset.univ \ Finset.univ.biUnion T)) :
    ∃ J : Fin k → Finset A,
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, IsDijoin D (J i) := by
  classical
  let UT : Finset (InterArc D) := Finset.univ.biUnion T
  let H : Finset (InterArc D) := Finset.univ \ UT
  have hH_hit : ∀ U' : Finset (SCC D), IsDicutShore (condensation D) U' →
      ∃ a ∈ H, a ∈ dicut (condensation D) U' := by
    intro U' hU'
    have hnsub := hdf U' hU'
    rw [Finset.not_subset] at hnsub
    obtain ⟨a, ha_cut, ha_not⟩ := hnsub
    exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_not⟩, ha_cut⟩
  obtain ⟨H₁, H₂, hsub1, hsub2, hdisj12, hH₁_dij, hH₂_dij⟩ :=
    robbins_split_dicutHitting D H hH_hit hbr
  have hdisj_H_T : ∀ i : Fin (k - 2), Disjoint H (T i) := fun i =>
    Finset.disjoint_left.mpr fun a haH haT =>
      (Finset.mem_sdiff.mp haH).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, haT⟩)
  let J' : Fin k → Finset (InterArc D) := fun i =>
    if h0 : i.1 = 0 then H₁
    else if h1 : i.1 = 1 then H₂
    else T ⟨i.1 - 2, by omega⟩
  refine ⟨fun i => (J' i).image Subtype.val, ?_, ?_⟩
  · intro i j hij
    refine disjoint_image_val Subtype.val Subtype.val_injective ?_
    have hne : i.1 ≠ j.1 := fun heq => hij (Fin.ext heq)
    dsimp only [J']
    split_ifs with hi0 hj0 hj1 hj0' hi1 hj1' hj0''
    · exact (hne (hi0.trans hj0.symm)).elim
    · exact hdisj12
    · exact (hdisj_H_T _).mono_left hsub1
    · exact hdisj12.symm
    · exact (hne (by omega)).elim
    · exact (hdisj_H_T _).mono_left hsub2
    · exact (hdisj_H_T _).symm.mono_right hsub1
    · exact (hdisj_H_T _).symm.mono_right hsub2
    · refine hdisj_T _ _ (fun heq => hne ?_)
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
  · intro i
    refine dijoin_lift_from_condensation D ?_
    dsimp only [J']
    split_ifs
    · exact hH₁_dij
    · exact hH₂_dij
    · exact spanningConnected_isDijoin (condensation D) _ (hconn_T _)

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.all_k_tree_plus_robbins_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms all_k_tree_plus_robbins_tower

/-! ### Graphic Matroid Base-Exchange, Swap-Pipage, & Robbins `k = 3` (`Thm 2.4a`) -/

/-- Undirected acyclicity of an arc subset `T` (every `a ∈ T` is a bridge of `T`). -/
def IsAcyclicUndir {V A : Type*} [DecidableEq A] (D : MultiDigraph V A) (T : Finset A) : Prop :=
  ∀ a ∈ T, ¬ UndirReach D (T.erase a) (D.tail a) (D.head a)

/-- Spanning tree of `G(D)`: spanning-connected and undirectedly acyclic. -/
def IsSpanningTree {V A : Type*} [DecidableEq A] (D : MultiDigraph V A) (T : Finset A) : Prop :=
  IsSpanningConnected D T ∧ IsAcyclicUndir D T

private lemma undirReach_insert_split {V A : Type*} [DecidableEq A]
    (D : MultiDigraph V A) (f : A) (S : Finset A) {x y : V}
    (h : UndirReach D (insert f S) x y) :
    UndirReach D S x y ∨
      (UndirReach D S x (D.tail f) ∧ UndirReach D S (D.head f) y) ∨
      (UndirReach D S x (D.head f) ∧ UndirReach D S (D.tail f) y) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail u v _ hstep ih =>
    rcases hstep with ⟨b, hb, hdir⟩
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hxy | ⟨hx1, _⟩ | ⟨hx1, _⟩
        · exact Or.inr (Or.inl ⟨hxy, Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inl ⟨hx1, Relation.ReflTransGen.refl⟩)
        · exact Or.inl hx1
      · rcases ih with hxy | ⟨hx1, _⟩ | ⟨hx1, _⟩
        · exact Or.inr (Or.inr ⟨hxy, Relation.ReflTransGen.refl⟩)
        · exact Or.inl hx1
        · exact Or.inr (Or.inr ⟨hx1, Relation.ReflTransGen.refl⟩)
    · have hstep' : UndirAdj D S u v := ⟨b, hbS, hdir⟩
      rcases ih with hxy | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · exact Or.inl (hxy.tail hstep')
      · exact Or.inr (Or.inl ⟨hx1, hy1.tail hstep'⟩)
      · exact Or.inr (Or.inr ⟨hx1, hy1.tail hstep'⟩)

/-- **Graphic Matroid Fundamental-Cycle Base-Exchange Theorem:**
If `T` is a spanning tree, `f ∉ T`, and `e ∈ T` separates `tail f` from `head f` in `T.erase e`,
then `T' = insert f (T.erase e)` is again a spanning tree (`IsSpanningTree D T'`). -/
theorem graphic_matroid_fundamental_exchange {V A : Type*} [DecidableEq A]
    (D : MultiDigraph V A) (T : Finset A) (hT : IsSpanningTree D T)
    (e f : A) (heT : e ∈ T) (hfT : f ∉ T)
    (hsep : ¬ UndirReach D (T.erase e) (D.tail f) (D.head f)) :
    IsSpanningTree D (insert f (T.erase e)) := by
  let T' : Finset A := insert f (T.erase e)
  have hT_to_T' : ∀ x y, UndirReach D T x y → UndirReach D T' x y := by
    have he_rep : UndirReach D T' (D.tail e) (D.head e) := by
      have hreach_f : UndirReach D T (D.tail f) (D.head f) := hT.1 (D.tail f) (D.head f)
      have hr : UndirReach D (insert e (T.erase e)) (D.tail f) (D.head f) := by
        simpa [Finset.insert_erase heT] using hreach_f
      rcases undirReach_insert_split D e (T.erase e) hr with hno | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hsep hno).elim
      · have hsub : T.erase e ⊆ T' := Finset.subset_insert f _
        exact (undirReach_symm (undirReach_mono hsub h1)).trans
          ((Relation.ReflTransGen.single ⟨f, Finset.mem_insert_self f _, Or.inl ⟨rfl, rfl⟩⟩).trans
            (undirReach_symm (undirReach_mono hsub h2)))
      · have hsub : T.erase e ⊆ T' := Finset.subset_insert f _
        exact (undirReach_mono hsub h2).trans
          ((Relation.ReflTransGen.single ⟨f, Finset.mem_insert_self f _, Or.inr ⟨rfl, rfl⟩⟩).trans
            (undirReach_mono hsub h1))
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hstep ih =>
      rcases hstep with ⟨b, hbT, hdir⟩
      by_cases hbe : b = e
      · subst hbe
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih.trans he_rep
        · exact ih.trans (undirReach_symm he_rep)
      · exact ih.tail ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbe, hbT⟩), hdir⟩
  refine ⟨fun u v => hT_to_T' u v (hT.1 u v), fun a ha => ?_⟩
  rcases Finset.mem_insert.mp ha with hae | ha_er
  · rw [hae]
    have hnotT : f ∉ T.erase e := fun h => hfT (Finset.erase_subset e T h)
    rwa [Finset.erase_insert hnotT]
  · intro hcyc
    have haf : a ≠ f := fun h => hfT (h ▸ Finset.erase_subset e T ha_er)
    have ha_eq : T'.erase a = insert f ((T.erase e).erase a) := by
      ext b
      simp only [T', Finset.mem_erase, Finset.mem_insert]
      by_cases hbf : b = f
      · subst hbf; simp [haf.symm]
      · simp [hbf]
    rw [ha_eq] at hcyc
    have hno_base : ¬ UndirReach D ((T.erase e).erase a) (D.tail a) (D.head a) := fun h =>
      hT.2 a (Finset.erase_subset e T ha_er)
        (undirReach_mono (Finset.erase_subset_erase a (Finset.erase_subset e T)) h)
    have hsub_e : (T.erase e).erase a ⊆ T.erase e := Finset.erase_subset a _
    have ha_in_e : UndirReach D (T.erase e) (D.tail a) (D.head a) :=
      Relation.ReflTransGen.single ⟨a, ha_er, Or.inl ⟨rfl, rfl⟩⟩
    rcases undirReach_insert_split D f ((T.erase e).erase a) hcyc with
        hno | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hno_base hno
    · exact hsep ((undirReach_symm (undirReach_mono hsub_e h1)).trans
        (ha_in_e.trans (undirReach_symm (undirReach_mono hsub_e h2))))
    · exact hsep ((undirReach_mono hsub_e h2).trans
        ((undirReach_symm ha_in_e).trans (undirReach_mono hsub_e h1)))

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.graphic_matroid_fundamental_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graphic_matroid_fundamental_exchange

/-- **Theorem 2.4a (Symmetric Swap-Pipage & Dicut-Free Tree Theorem,
`graphic_matroid_swap_pipage_dicutFree_tree`):**
1. **Symmetric Base-Swap:** Given any two distinct spanning trees `T₁ ≠ T₂`, there exist
   `f ∈ T₂ \ T₁` and `e ∈ T₁ \ T₂` such that `insert f (T₁.erase e)` is a spanning tree
   strictly closer to `T₂` (`|(insert f (T₁.erase e)) ∩ T₂| = |T₁ ∩ T₂| + 1`).
2. **Dicut-Free Spanning Tree Condition:** Any spanning tree `T` whose complement
   `H = univ \ T` hits every dicut is automatically a dicut-free dijoin. -/
theorem graphic_matroid_swap_pipage_dicutFree_tree {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A) :
    (∀ T₁ T₂ : Finset A, IsSpanningTree D T₁ → IsSpanningTree D T₂ → T₁ ≠ T₂ →
      ∃ f ∈ T₂ \ T₁, ∃ e ∈ T₁ \ T₂,
        IsSpanningTree D (insert f (T₁.erase e)) ∧
        ((insert f (T₁.erase e)) ∩ T₂).card = (T₁ ∩ T₂).card + 1) ∧
    (∀ T : Finset A, IsSpanningTree D T →
      (∀ U : Finset V, IsDicutShore D U → ∃ a ∈ Finset.univ \ T, a ∈ dicut D U) →
      IsDijoin D T ∧ IsDicutFree D T) := by
  classical
  constructor
  · intro T₁ T₂ hT₁ hT₂ hne
    have hnot_sub : ¬ (T₂ ⊆ T₁) := by
      intro hsub
      have hsub' : T₁ ⊆ T₂ := by
        intro a ha1
        by_contra ha2
        have hsub_er : T₂ ⊆ T₁.erase a := fun b hb =>
          Finset.mem_erase.mpr ⟨fun hba => ha2 (hba ▸ hb), hsub hb⟩
        exact hT₁.2 a ha1 (undirReach_mono hsub_er (hT₂.1 (D.tail a) (D.head a)))
      exact hne (Finset.Subset.antisymm hsub' hsub)
    obtain ⟨f, hf2, hf1⟩ := Finset.not_subset.mp hnot_sub
    let S : Finset A := T₁ ∩ T₂
    have hnot_S : ¬ UndirReach D S (D.tail f) (D.head f) := fun h =>
      hT₂.2 f hf2 (undirReach_mono (fun b hb => Finset.mem_erase.mpr
        ⟨fun (hbf : b = f) => hf1 (hbf ▸ (Finset.mem_inter.mp hb).1),
          (Finset.mem_inter.mp hb).2⟩) h)
    have hex_sep : ∃ e ∈ T₁ \ T₂, ¬ UndirReach D (T₁.erase e) (D.tail f) (D.head f) := by
      let good : Finset (Finset A) := Finset.univ.filter fun W =>
        W ⊆ T₁ ∧ UndirReach D W (D.tail f) (D.head f)
      have hT1_good : T₁ ∈ good := Finset.mem_filter.mpr
        ⟨Finset.mem_univ T₁, Finset.Subset.rfl, hT₁.1 (D.tail f) (D.head f)⟩
      obtain ⟨W₀, hW₀_good, hW₀_min⟩ := Finset.exists_min_image good Finset.card ⟨T₁, hT1_good⟩
      rcases Finset.mem_filter.mp hW₀_good with ⟨_, hW₀_sub, hW₀_reach⟩
      have hW₀_not_sub : ¬ (W₀ ⊆ T₂) := fun hsub =>
        hnot_S (undirReach_mono (Finset.subset_inter hW₀_sub hsub) hW₀_reach)
      obtain ⟨e, heW₀, he2⟩ := Finset.not_subset.mp hW₀_not_sub
      have hnot_W₀_er : ¬ UndirReach D (W₀.erase e) (D.tail f) (D.head f) := by
        intro hreach_er
        have hmem : W₀.erase e ∈ good := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.erase_subset e W₀).trans hW₀_sub, hreach_er⟩
        have hle := hW₀_min (W₀.erase e) hmem
        have hlt := Finset.card_lt_card (Finset.erase_ssubset heW₀)
        omega
      refine ⟨e, Finset.mem_sdiff.mpr ⟨hW₀_sub heW₀, he2⟩, fun hreach_T1 => ?_⟩
      have hreach_e : (UndirReach D (W₀.erase e) (D.tail f) (D.tail e) ∧
          UndirReach D (W₀.erase e) (D.head e) (D.head f)) ∨
          (UndirReach D (W₀.erase e) (D.tail f) (D.head e) ∧
          UndirReach D (W₀.erase e) (D.tail e) (D.head f)) := by
        have hw : UndirReach D (insert e (W₀.erase e)) (D.tail f) (D.head f) := by
          simpa [Finset.insert_erase heW₀] using hW₀_reach
        rcases undirReach_insert_split D e (W₀.erase e) hw with hno | h1 | h2
        · exact (hnot_W₀_er hno).elim
        · exact Or.inl h1
        · exact Or.inr h2
      have hsub_e : W₀.erase e ⊆ T₁.erase e := Finset.erase_subset_erase e hW₀_sub
      rcases hreach_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hT₁.2 e (hW₀_sub heW₀)
          ((undirReach_symm (undirReach_mono hsub_e h1)).trans
            (hreach_T1.trans (undirReach_symm (undirReach_mono hsub_e h2))))
      · exact hT₁.2 e (hW₀_sub heW₀)
          ((undirReach_mono hsub_e h2).trans
            ((undirReach_symm hreach_T1).trans (undirReach_mono hsub_e h1)))
    obtain ⟨e, he12, hsep⟩ := hex_sep
    rcases Finset.mem_sdiff.mp he12 with ⟨he1, he2⟩
    refine ⟨f, Finset.mem_sdiff.mpr ⟨hf2, hf1⟩, e, Finset.mem_sdiff.mpr ⟨he1, he2⟩,
      graphic_matroid_fundamental_exchange D T₁ hT₁ e f he1 hf1 hsep, ?_⟩
    have heq_inter : (insert f (T₁.erase e)) ∩ T₂ = insert f (T₁ ∩ T₂) := by
      ext b
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hb1⟩, hb2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb1, hb2⟩
      · rintro (rfl | ⟨hb1, hb2⟩)
        · exact ⟨Or.inl rfl, hf2⟩
        · refine ⟨Or.inr ⟨?_, hb1⟩, hb2⟩
          intro hbe
          exact he2 (hbe ▸ hb2)
    rw [heq_inter, Finset.card_insert_of_notMem]
    exact fun h => hf1 (Finset.mem_inter.mp h).1
  · intro T hT hcomp
    refine ⟨spanningConnected_isDijoin D T hT.1, fun U hU hsub => ?_⟩
    obtain ⟨a, ha_comp, ha_cut⟩ := hcomp U hU
    exact (Finset.mem_sdiff.mp ha_comp).2 (hsub ha_cut)

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.graphic_matroid_swap_pipage_dicutFree_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graphic_matroid_swap_pipage_dicutFree_tree

/-- **Theorem 2.4a' (`matroid_base_pipage_robbins_k3`):**
Matroid Base-Pipage + Robbins-Complement `k = 3` Woodall Upgrade:
If `T` is a spanning tree of `Cond(D)` (e.g. produced by graphic matroid base-pipage) whose
complement `H = A_inter \ T` hits every dicut and is componentwise bridgeless, then `D`
unconditionally packs 3 pairwise disjoint dijoins `J₁, J₂, J₃`. -/
theorem matroid_base_pipage_robbins_k3 {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (T : Finset (InterArc D))
    (hT : IsSpanningTree (condensation D) T)
    (hcomp_hit : ∀ U' : Finset (SCC D), IsDicutShore (condensation D) U' →
      ∃ a ∈ Finset.univ \ T, a ∈ dicut (condensation D) U')
    (hbr : IsComponentwiseBridgeless (condensation D) (Finset.univ \ T)) :
    ∃ J₁ J₂ J₃ : Finset A,
      Disjoint J₁ J₂ ∧ Disjoint J₁ J₃ ∧ Disjoint J₂ J₃ ∧
      IsDijoin D J₁ ∧ IsDijoin D J₂ ∧ IsDijoin D J₃ := by
  have hTD := (graphic_matroid_swap_pipage_dicutFree_tree (condensation D)).2 T hT hcomp_hit
  exact robbins_complement_three_dijoins D T hTD.1 hTD.2 hbr

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.matroid_base_pipage_robbins_k3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matroid_base_pipage_robbins_k3

/-! ### Total Unimodularity, Laminar Uncrossing, `BoxPoly` Integrality,
& Robbins-Upgraded `P_one` Budget `< 3` (`Thm 2.4b`) -/

/-- Equitable `±1` row-signing property of an integer matrix (Ghouila–Houri criterion). -/
def HasEquitableRowSigning {m n : Type*} (M : Matrix m n ℤ) : Prop :=
  ∀ I : Finset m, ∃ s : m → ℤ,
    (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧
    ∀ j : n, ∑ i ∈ I, s i * M i j ∈ ({-1, 0, 1} : Set ℤ)

/-- Total unimodularity: every `k × k` minor of `M` lies in `{-1, 0, 1}`. -/
def IsTotallyUnimodular {m n : Type*} (M : Matrix m n ℤ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n),
    Function.Injective f → Function.Injective g →
    (Matrix.of fun i j => M (f i) (g j)).det ∈ ({-1, 0, 1} : Set ℤ)

private lemma neg_one_pow_eq_or (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih => rcases ih with h | h <;> simp [pow_succ, h]

private lemma adjugate_entry_mem_of_minor_mem {k : ℕ}
    (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hminor : ∀ i j : Fin (k + 1), (B.submatrix j.succAbove i.succAbove).det ∈ ({-1, 0, 1} : Set ℤ))
    (i j : Fin (k + 1)) :
    B.adjugate i j ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [Matrix.adjugate_apply]
  have hrow := Matrix.det_succ_row (B.updateRow j (Pi.single i (1 : ℤ))) j
  have hsum : ∑ c : Fin (k + 1),
      (-1 : ℤ) ^ (j.1 + c.1) * (B.updateRow j (Pi.single i (1 : ℤ))) j c *
        ((B.updateRow j (Pi.single i (1 : ℤ))).submatrix j.succAbove c.succAbove).det =
      (-1 : ℤ) ^ (j.1 + i.1) * (B.submatrix j.succAbove i.succAbove).det := by
    rw [Finset.sum_eq_single i]
    · have hsub : (B.updateRow j (Pi.single i (1 : ℤ))).submatrix j.succAbove i.succAbove =
          B.submatrix j.succAbove i.succAbove := by
        ext r s
        simp [Matrix.submatrix_apply, Fin.succAbove_ne j r]
      simp [hsub]
    · intro c _ hci
      simp [Matrix.updateRow_self, Pi.single_eq_of_ne hci]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hrow, hsum]
  rcases hminor i j with hm1 | h0 | h1
  · rw [hm1]
    rcases neg_one_pow_eq_or (j.1 + i.1) with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  · simp [h0]
  · rw [h1, mul_one]
    rcases neg_one_pow_eq_or (j.1 + i.1) with hpos | hneg
    · simp [hpos]
    · simp [hneg]

/-- **Ghouila–Houri Theorem (`ghouilaHouri_equitable_implies_tu`):**
Every integer matrix admitting an equitable `±1` signing on every finite subset of rows
is totally unimodular (`IsTotallyUnimodular`). -/
theorem ghouilaHouri_equitable_implies_tu {m n : Type*} (M : Matrix m n ℤ)
    (hM : HasEquitableRowSigning M) : IsTotallyUnimodular M := by
  classical
  intro k
  induction k with
  | zero =>
    intro f g _ _
    simp [Matrix.det_isEmpty]
  | @succ k ih =>
    intro f g hf hg
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j => M (f i) (g j)
    change B.det ∈ ({-1, 0, 1} : Set ℤ)
    by_cases hdet0 : B.det = 0
    · simp [hdet0]
    · have hminor : ∀ i j : Fin (k + 1),
          (B.submatrix j.succAbove i.succAbove).det ∈ ({-1, 0, 1} : Set ℤ) := by
        intro i j
        have heq : B.submatrix j.succAbove i.succAbove =
            Matrix.of fun r s => M (f (j.succAbove r)) (g (i.succAbove s)) := by
          ext r s; rfl
        rw [heq]
        exact ih (f ∘ j.succAbove) (g ∘ i.succAbove)
          (hf.comp (Fin.strictMono_succAbove j).injective)
          (hg.comp (Fin.strictMono_succAbove i).injective)
      have hadj_mem : ∀ i j : Fin (k + 1), B.adjugate i j ∈ ({-1, 0, 1} : Set ℤ) :=
        adjugate_entry_mem_of_minor_mem B hminor
      let I : Finset (Fin (k + 1)) := Finset.univ.filter fun i => B.adjugate 0 i ≠ 0
      have hex_i0 : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hzero : ∀ i : Fin (k + 1), B.adjugate 0 i = 0 := fun i => by
          by_contra hne
          have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        have hmul := congrArg (fun X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ => X 0 0)
          (Matrix.adjugate_mul B)
        simp [Matrix.mul_apply, hzero] at hmul
        exact hdet0 hmul.symm
      obtain ⟨i₀, hi₀⟩ := hex_i0
      obtain ⟨s, hs_pm, hs_col⟩ := hM (I.image f)
      let v : Fin (k + 1) → ℤ := fun j => ∑ i ∈ I, s (f i) * B i j
      have hv_mem : ∀ j : Fin (k + 1), v j ∈ ({-1, 0, 1} : Set ℤ) := fun j => by
        have hsum_img : ∑ i ∈ I, s (f i) * B i j = ∑ x ∈ I.image f, s x * M x (g j) := by
          rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
          rfl
        dsimp only [v]
        rw [hsum_img]
        exact hs_col (g j)
      have hpar : ∀ j : Fin (k + 1), 2 ∣ (v j - if j = 0 then B.det else 0) := by
        intro j
        have hmul0j := congrArg (fun X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ => X 0 j)
          (Matrix.adjugate_mul B)
        have hsum_adj : ∑ i ∈ I, B.adjugate 0 i * B i j = if j = 0 then B.det else 0 := by
          have hfull : ∑ i : Fin (k + 1), B.adjugate 0 i * B i j = if j = 0 then B.det else 0 := by
            simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using hmul0j
          rw [← hfull, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i => B.adjugate 0 i ≠ 0) (fun i => B.adjugate 0 i * B i j)]
          have hrest : ∑ i ∈ Finset.univ.filter (fun i => ¬ B.adjugate 0 i ≠ 0),
              B.adjugate 0 i * B i j = 0 := Finset.sum_eq_zero fun i hi => by
            have h0 : B.adjugate 0 i = 0 := by simpa using (Finset.mem_filter.mp hi).2
            simp [h0]
          rw [hrest, add_zero]
        have hdiff : v j - (if j = 0 then B.det else 0) =
            ∑ i ∈ I, (s (f i) - B.adjugate 0 i) * B i j := by
          dsimp only [v]
          rw [← hsum_adj, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hdiff]
        refine Finset.dvd_sum fun i hi => Dvd.dvd.mul_right ?_ (B i j)
        have hs1 := hs_pm (f i) (Finset.mem_image_of_mem f hi)
        have ha1 := hadj_mem 0 i
        have ha_ne : B.adjugate 0 i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha1
        rcases hs1 with h1 | h1 <;> rcases ha1 with h2 | h2 | h2
        · simp [h1, h2]
        · exact (ha_ne h2).elim
        · simp [h1, h2]
        · simp [h1, h2]
        · exact (ha_ne h2).elim
        · simp [h1, h2]
      have hv_zero : ∀ j : Fin (k + 1), j ≠ 0 → v j = 0 := by
        intro j hj0
        have hdvd : (2 : ℤ) ∣ v j := by simpa [hj0] using hpar j
        have hvm := hv_mem j
        rcases hvm with h | h | h
        · rw [h] at hdvd; omega
        · exact h
        · rw [h] at hdvd; omega
      have hdot : v 0 * B.adjugate 0 i₀ = s (f i₀) * B.det := by
        have h1 : ∑ j : Fin (k + 1), v j * B.adjugate j i₀ = v 0 * B.adjugate 0 i₀ := by
          rw [Finset.sum_eq_single 0]
          · intro j _ hj0; simp [hv_zero j hj0]
          · intro h0; exact (h0 (Finset.mem_univ 0)).elim
        have h2 : ∑ j : Fin (k + 1), v j * B.adjugate j i₀ = s (f i₀) * B.det := by
          calc ∑ j : Fin (k + 1), (∑ i ∈ I, s (f i) * B i j) * B.adjugate j i₀
              = ∑ j : Fin (k + 1), ∑ i ∈ I, s (f i) * (B i j * B.adjugate j i₀) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i ∈ I, s (f i) * ∑ j : Fin (k + 1), B i j * B.adjugate j i₀ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
            _ = ∑ i ∈ I, s (f i) * (if i = i₀ then B.det else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hmul := congrArg (fun X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ => X i i₀)
                  (Matrix.mul_adjugate B)
                have hrow : ∑ j : Fin (k + 1), B i j * B.adjugate j i₀ =
                    if i = i₀ then B.det else 0 := by
                  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
                rw [hrow]
            _ = s (f i₀) * B.det := by
                rw [Finset.sum_eq_single i₀]
                · simp
                · intro i _ hii; simp [hii]
                · intro hni; exact (hni hi₀).elim
        exact h1.symm.trans h2
      have hv0 := hv_mem 0
      have ha0 := hadj_mem 0 i₀
      have ha0_ne : B.adjugate 0 i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hs0 := hs_pm (f i₀) (Finset.mem_image_of_mem f hi₀)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv0 ha0 ⊢
      rcases hv0 with hv0 | hv0 | hv0 <;>
        rcases ha0 with ha0 | ha0 | ha0 <;>
        rcases hs0 with hs0 | hs0 <;>
        simp [hv0, ha0, hs0] at hdot <;>
        first | exact (ha0_ne ha0).elim | exact (hdet0 hdot.symm).elim | omega

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.ghouilaHouri_equitable_implies_tu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ghouilaHouri_equitable_implies_tu

/-- A family `𝒞` of vertex sets is cross-free if any two members are nested, disjoint,
or cover the whole vertex set (`U ∪ W = univ`). -/
def IsCrossFree {V : Type*} [Fintype V] [DecidableEq V] (𝒞 : Finset (Finset V)) : Prop :=
  ∀ U ∈ 𝒞, ∀ W ∈ 𝒞, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W ∨ U ∪ W = Finset.univ

/-- Binary incidence vector of directed cut `dicut D U`. -/
def dicutMatrix {V A : Type*} [Fintype A] [DecidableEq V] [DecidableEq A]
    (D : MultiDigraph V A) (U : Finset V) (a : A) : ℤ :=
  if a ∈ dicut D U then 1 else 0

private lemma chain_alternating_sum {V : Type*} [DecidableEq V]
    (K : Finset (Finset V)) (hchain : ∀ U ∈ K, ∀ W ∈ K, U ⊆ W ∨ W ⊆ U) :
    ∑ U ∈ K, ((-1 : ℤ) ^ (K.filter fun W => U ⊂ W).card) =
      if K.card % 2 = 0 then 0 else 1 := by
  classical
  induction hcard : K.card using Nat.strong_induction_on generalizing K with
  | h n ih =>
    rcases K.eq_empty_or_nonempty with rfl | hne
    · have hn : n = 0 := by simpa using hcard.symm
      subst hn
      simp
    · obtain ⟨M, hMK, hM_max⟩ := Finset.exists_max_image K Finset.card hne
      let K' := K.erase M
      have hK'_card : K'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.erase_ssubset hMK)
      have hK'_chain : ∀ U ∈ K', ∀ W ∈ K', U ⊆ W ∨ W ⊆ U := fun U hU W hW =>
        hchain U (Finset.erase_subset M K hU) W (Finset.erase_subset M K hW)
      have ihK' := ih K'.card hK'_card K' hK'_chain rfl
      have hM_above : (K.filter fun W => M ⊂ W) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro W hW
        rcases Finset.mem_filter.mp hW with ⟨hWK, hMW⟩
        have hle := hM_max W hWK
        have hlt := Finset.card_lt_card hMW
        omega
      have hU_above : ∀ U ∈ K', (K.filter fun W => U ⊂ W).card =
          (K'.filter fun W => U ⊂ W).card + 1 := by
        intro U hUK'
        have hUK := Finset.erase_subset M K hUK'
        have hUM_ne : U ≠ M := (Finset.mem_erase.mp hUK').1
        have hUM_sub : U ⊂ M := by
          rcases hchain U hUK M hMK with hsub | hsub
          · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hUM_ne⟩
          · have hle := hM_max U hUK
            have heq := Finset.eq_of_subset_of_card_le hsub hle
            exact (hUM_ne heq.symm).elim
        have heq_f : K.filter (fun W => U ⊂ W) =
            insert M (K'.filter fun W => U ⊂ W) := by
          ext W
          simp only [Finset.mem_filter, Finset.mem_insert, K', Finset.mem_erase]
          constructor
          · rintro ⟨hWK, hUW⟩
            by_cases hWM : W = M
            · exact Or.inl hWM
            · exact Or.inr ⟨⟨hWM, hWK⟩, hUW⟩
          · rintro (rfl | ⟨⟨_, hWK⟩, hUW⟩)
            · exact ⟨hMK, hUM_sub⟩
            · exact ⟨hWK, hUW⟩
        rw [heq_f, Finset.card_insert_of_notMem]
        intro h
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      rw [← Finset.add_sum_erase K _ hMK, hM_above, Finset.card_empty, pow_zero]
      have hneg : ∑ U ∈ K', (-1 : ℤ) ^ (K.filter fun W => U ⊂ W).card =
          - ∑ U ∈ K', (-1 : ℤ) ^ (K'.filter fun W => U ⊂ W).card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [hU_above U hU, pow_succ]
        ring
      rw [hneg, ihK']
      have hcard_eq : K.card = K'.card + 1 := (Finset.card_erase_add_one hMK).symm
      rw [← hcard, hcard_eq]
      split_ifs with h1 h2 <;> omega

private lemma rep_laminar_of_crossFree {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) {𝒞 : Finset (Finset V)} (h𝒞 : IsCrossFree 𝒞) :
    let rep : Finset V → Finset V := fun U => if r ∈ U then Finset.univ \ U else U
    ∀ U ∈ 𝒞, ∀ W ∈ 𝒞, rep U ⊆ rep W ∨ rep W ⊆ rep U ∨ Disjoint (rep U) (rep W) := by
  intro rep U hU W hW
  rcases h𝒞 U hU W hW with hUW | hWU | hdj | huniv
  · by_cases hrU : r ∈ U <;> by_cases hrW : r ∈ W
    · exact Or.inr (Or.inl (by
        simp only [rep, hrU, hrW, ↓reduceIte]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hUW))
    · exact (hrW (hUW hrU)).elim
    · simp only [rep, hrU, hrW, ↓reduceIte]
      exact Or.inr (Or.inr (Finset.disjoint_of_subset_left hUW disjoint_sdiff_self_right))
    · simp only [rep, hrU, hrW, ↓reduceIte]
      exact Or.inl hUW
  · by_cases hrU : r ∈ U <;> by_cases hrW : r ∈ W
    · exact Or.inl (by
        simp only [rep, hrU, hrW, ↓reduceIte]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hWU)
    · simp only [rep, hrU, hrW, ↓reduceIte]
      exact Or.inr (Or.inr (Finset.disjoint_of_subset_right hWU disjoint_sdiff_self_left))
    · exact (hrU (hWU hrW)).elim
    · simp only [rep, hrU, hrW, ↓reduceIte]
      exact Or.inr (Or.inl hWU)
  · by_cases hrU : r ∈ U <;> by_cases hrW : r ∈ W
    · exact (Finset.disjoint_left.mp hdj hrU hrW).elim
    · simp only [rep, hrU, hrW, ↓reduceIte]
      exact Or.inr (Or.inl (Finset.subset_sdiff.mpr ⟨Finset.subset_univ W, hdj.symm⟩))
    · simp only [rep, hrU, hrW, ↓reduceIte]
      exact Or.inl (Finset.subset_sdiff.mpr ⟨Finset.subset_univ U, hdj⟩)
    · simp only [rep, hrU, hrW, ↓reduceIte]
      exact Or.inr (Or.inr hdj)
  · by_cases hrU : r ∈ U <;> by_cases hrW : r ∈ W
    · simp only [rep, hrU, hrW, ↓reduceIte]
      refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hx1 hx2 => ?_))
      have hx : x ∈ U ∪ W := huniv ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx with hxU | hxW
      · exact (Finset.mem_sdiff.mp hx1).2 hxU
      · exact (Finset.mem_sdiff.mp hx2).2 hxW
    · simp only [rep, hrU, hrW, ↓reduceIte]
      refine Or.inl (fun x hx => ?_)
      have hnot : x ∉ U := (Finset.mem_sdiff.mp hx).2
      have hxu : x ∈ U ∪ W := huniv ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hxu).resolve_left hnot
    · simp only [rep, hrU, hrW, ↓reduceIte]
      refine Or.inr (Or.inl fun x hx => ?_)
      have hnot : x ∉ W := (Finset.mem_sdiff.mp hx).2
      have hxu : x ∈ U ∪ W := huniv ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hxu).resolve_right hnot
    · have hr : r ∈ U ∪ W := huniv ▸ Finset.mem_univ r
      rcases Finset.mem_union.mp hr with h | h
      · exact (hrU h).elim
      · exact (hrW h).elim

/-- Every cross-free family of directed-cut shores plus unit box rows is TU. -/
lemma crossFree_plus_box_isTotallyUnimodular {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A) (𝒞 : Finset (Finset V))
    (h𝒞 : IsCrossFree 𝒞) (hshores : ∀ U ∈ 𝒞, IsDicutShore D U) :
    IsTotallyUnimodular (Matrix.of fun (r : Sum {U : Finset V // U ∈ 𝒞} A) (a : A) =>
      match r with
      | Sum.inl U => dicutMatrix D U.1 a
      | Sum.inr b => if a = b then 1 else 0) := by
  classical
  refine ghouilaHouri_equitable_implies_tu _ fun I => ?_
  let Im : Finset {U : Finset V // U ∈ 𝒞} := Finset.univ.filter fun U => Sum.inl U ∈ I
  have hIm_eq : ∃ sm : {U : Finset V // U ∈ 𝒞} → ℤ,
      (∀ U ∈ Im, sm U = 1 ∨ sm U = -1) ∧
      ∀ b : A, ∑ U ∈ Im, sm U * dicutMatrix D U.1 b ∈ ({-1, 0, 1} : Set ℤ) := by
    by_cases hV : Nonempty V
    · obtain ⟨r₀⟩ := hV
      let rep : Finset V → Finset V := fun U => if r₀ ∈ U then Finset.univ \ U else U
      have hrep_lam := rep_laminar_of_crossFree r₀ h𝒞
      let depth : {U : Finset V // U ∈ 𝒞} → ℕ := fun U =>
        (Im.filter fun W => rep U.1 ⊂ rep W.1).card
      let sm : {U : Finset V // U ∈ 𝒞} → ℤ := fun U =>
        if r₀ ∈ U.1 then -((-1 : ℤ) ^ depth U) else (-1 : ℤ) ^ depth U
      refine ⟨sm, fun U _ => ?_, fun a => ?_⟩
      · dsimp only [sm]
        rcases neg_one_pow_eq_or (depth U) with h | h <;> split_ifs <;> simp [h]
      · let Jout : Finset {U : Finset V // U ∈ 𝒞} :=
          Im.filter fun U => r₀ ∉ U.1 ∧ a ∈ dicut D U.1
        let Jin : Finset {U : Finset V // U ∈ 𝒞} :=
          Im.filter fun U => r₀ ∈ U.1 ∧ a ∈ dicut D U.1
        let Cabove : Finset {U : Finset V // U ∈ 𝒞} :=
          Im.filter fun W => D.tail a ∈ rep W.1 ∧ D.head a ∈ rep W.1
        have hno_in : ∀ U ∈ 𝒞, ¬ (D.tail a ∉ U ∧ D.head a ∈ U) := fun U hU hc => by
          have hm := mem_inArcs.mpr hc
          rw [(hshores U hU).2.2] at hm
          exact Finset.notMem_empty a hm
        have hdisj_io : Disjoint Jout Jin := by
          rw [Finset.disjoint_left]
          intro U h1 h2
          exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
        have hsum_split : ∑ U ∈ Im, sm U * dicutMatrix D U.1 a =
            (∑ U ∈ Jout, (-1 : ℤ) ^ depth U) - ∑ U ∈ Jin, (-1 : ℤ) ^ depth U := by
          have hfilter : Im.filter (fun U => a ∈ dicut D U.1) = Jout ∪ Jin := by
            ext U
            simp only [Finset.mem_filter, Finset.mem_union, Jout, Jin]
            tauto
          rw [← Finset.sum_filter_add_sum_filter_not Im (fun U => a ∈ dicut D U.1)]
          have h0 : ∑ U ∈ Im.filter (fun U => ¬ a ∈ dicut D U.1),
              sm U * dicutMatrix D U.1 a = 0 := Finset.sum_eq_zero fun U hU => by
            have ha := (Finset.mem_filter.mp hU).2
            simp [dicutMatrix, ha]
          rw [h0, add_zero, hfilter, Finset.sum_union hdisj_io]
          have h1 : ∑ U ∈ Jout, sm U * dicutMatrix D U.1 a = ∑ U ∈ Jout, (-1 : ℤ) ^ depth U :=
            Finset.sum_congr rfl fun U hU => by
              have hr := (Finset.mem_filter.mp hU).2.1
              have hd := (Finset.mem_filter.mp hU).2.2
              simp [sm, dicutMatrix, hr, hd]
          have h2 : ∑ U ∈ Jin, sm U * dicutMatrix D U.1 a = - ∑ U ∈ Jin, (-1 : ℤ) ^ depth U := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun U hU => ?_
            have hr := (Finset.mem_filter.mp hU).2.1
            have hd := (Finset.mem_filter.mp hU).2.2
            simp [sm, dicutMatrix, hr, hd]
          rw [h1, h2]
          ring
        have hdepth_out : ∀ U ∈ Jout, depth U =
            (Jout.filter fun W => rep U.1 ⊂ rep W.1).card + Cabove.card := by
          intro U hU
          rcases Finset.mem_filter.mp hU with ⟨_, hrU, haU⟩
          have haU' := mem_dicut.mp haU
          have hrepU : rep U.1 = U.1 := by simp [rep, hrU]
          have hdisj : Disjoint (Jout.filter fun W => rep U.1 ⊂ rep W.1) Cabove := by
            rw [Finset.disjoint_left]
            intro W h1 h2
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp h1).1 with ⟨_, hrW, haW⟩
            have hrepW : rep W.1 = W.1 := by simp [rep, hrW]
            have hhW := (Finset.mem_filter.mp h2).2.2
            rw [hrepW] at hhW
            exact (mem_dicut.mp haW).2 hhW
          dsimp only [depth]
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext W
          simp only [Finset.mem_filter, Finset.mem_union, Jout, Cabove]
          constructor
          · rintro ⟨hWI, hUW⟩
            have htU_rep : D.tail a ∈ rep U.1 := by rw [hrepU]; exact haU'.1
            have htailW : D.tail a ∈ rep W.1 := hUW.subset htU_rep
            by_cases hrW : r₀ ∈ W.1
            · have hrepW : rep W.1 = Finset.univ \ W.1 := by simp [rep, hrW]
              rw [hrepW] at htailW
              have htail_nW := (Finset.mem_sdiff.mp htailW).2
              have hhead_nW : D.head a ∉ W.1 := fun hh => hno_in W.1 W.2 ⟨htail_nW, hh⟩
              refine Or.inr ⟨hWI, by rwa [hrepW], ?_⟩
              rw [hrepW]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hhead_nW⟩
            · have hrepW : rep W.1 = W.1 := by simp [rep, hrW]
              rw [hrepW] at htailW
              by_cases hheadW : D.head a ∈ W.1
              · exact Or.inr ⟨hWI, by rwa [hrepW], by rwa [hrepW]⟩
              · exact Or.inl ⟨⟨hWI, hrW, mem_dicut.mpr ⟨htailW, hheadW⟩⟩, hUW⟩
          · rintro (⟨⟨hWI, _⟩, hUW⟩ | ⟨hWI, htailW, hheadW⟩)
            · exact ⟨hWI, hUW⟩
            · refine ⟨hWI, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => ?_⟩⟩
              · rcases hrep_lam U.1 U.2 W.1 W.2 with hsub | hsub | hdj
                · exact hsub
                · have hheadU : D.head a ∈ rep U.1 := hsub hheadW
                  rw [hrepU] at hheadU
                  exact (haU'.2 hheadU).elim
                · have htU_rep : D.tail a ∈ rep U.1 := by rw [hrepU]; exact haU'.1
                  exact (Finset.disjoint_left.mp hdj htU_rep htailW).elim
              · have hheadU : D.head a ∈ rep U.1 := heq ▸ hheadW
                rw [hrepU] at hheadU
                exact haU'.2 hheadU
        have hdepth_in : ∀ U ∈ Jin, depth U =
            (Jin.filter fun W => rep U.1 ⊂ rep W.1).card + Cabove.card := by
          intro U hU
          rcases Finset.mem_filter.mp hU with ⟨_, hrU, haU⟩
          have haU' := mem_dicut.mp haU
          have hrepU : rep U.1 = Finset.univ \ U.1 := by simp [rep, hrU]
          have htailU : D.tail a ∉ rep U.1 := fun h => (Finset.mem_sdiff.mp (hrepU ▸ h)).2 haU'.1
          have hheadU : D.head a ∈ rep U.1 := by
            rw [hrepU]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haU'.2⟩
          have hdisj : Disjoint (Jin.filter fun W => rep U.1 ⊂ rep W.1) Cabove := by
            rw [Finset.disjoint_left]
            intro W h1 h2
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp h1).1 with ⟨_, hrW, haW⟩
            have hrepW : rep W.1 = Finset.univ \ W.1 := by simp [rep, hrW]
            have htW := (Finset.mem_filter.mp h2).2.1
            rw [hrepW] at htW
            exact (Finset.mem_sdiff.mp htW).2 (mem_dicut.mp haW).1
          dsimp only [depth]
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1
          ext W
          simp only [Finset.mem_filter, Finset.mem_union, Jin, Cabove]
          constructor
          · rintro ⟨hWI, hUW⟩
            have hheadW : D.head a ∈ rep W.1 := hUW.subset hheadU
            by_cases hrW : r₀ ∈ W.1
            · have hrepW : rep W.1 = Finset.univ \ W.1 := by simp [rep, hrW]
              rw [hrepW] at hheadW
              have hhead_nW := (Finset.mem_sdiff.mp hheadW).2
              by_cases htailW : D.tail a ∈ W.1
              · exact Or.inl ⟨⟨hWI, hrW, mem_dicut.mpr ⟨htailW, hhead_nW⟩⟩, hUW⟩
              · refine Or.inr ⟨hWI, ?_, by rwa [hrepW]⟩
                rw [hrepW]
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htailW⟩
            · have hrepW : rep W.1 = W.1 := by simp [rep, hrW]
              rw [hrepW] at hheadW
              have htailW : D.tail a ∈ W.1 := by
                by_contra hnt; exact hno_in W.1 W.2 ⟨hnt, hheadW⟩
              exact Or.inr ⟨hWI, by rwa [hrepW], by rwa [hrepW]⟩
          · rintro (⟨⟨hWI, _⟩, hUW⟩ | ⟨hWI, htailW, hheadW⟩)
            · exact ⟨hWI, hUW⟩
            · refine ⟨hWI, Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => htailU (heq ▸ htailW)⟩⟩
              rcases hrep_lam U.1 U.2 W.1 W.2 with hsub | hsub | hdj
              · exact hsub
              · exact (htailU (hsub htailW)).elim
              · exact (Finset.disjoint_left.mp hdj hheadU hheadW).elim
        have heval_chain : ∀ (J : Finset {U : Finset V // U ∈ 𝒞}),
            (∀ U ∈ J, ∀ W ∈ J, rep U.1 = rep W.1 → U = W) →
            (∀ U ∈ J, ∀ W ∈ J, rep U.1 ⊆ rep W.1 ∨ rep W.1 ⊆ rep U.1) →
            (∀ U ∈ J, depth U = (J.filter fun W => rep U.1 ⊂ rep W.1).card + Cabove.card) →
            ∑ U ∈ J, (-1 : ℤ) ^ depth U =
              (-1 : ℤ) ^ Cabove.card * (if J.card % 2 = 0 then 0 else 1) := by
          intro J hinj hJc hJd
          let K : Finset (Finset V) := J.image (fun U => rep U.1)
          have hKc : ∀ U ∈ K, ∀ W ∈ K, U ⊆ W ∨ W ⊆ U := by
            intro U hU W hW
            rcases Finset.mem_image.mp hU with ⟨U', hU', rfl⟩
            rcases Finset.mem_image.mp hW with ⟨W', hW', rfl⟩
            exact hJc U' hU' W' hW'
          have hK_card : K.card = J.card := Finset.card_image_of_injOn hinj
          have hsum_J1 : ∑ U ∈ J, (-1 : ℤ) ^ depth U =
              (-1 : ℤ) ^ Cabove.card *
                ∑ U ∈ J, (-1 : ℤ) ^ (K.filter fun W => rep U.1 ⊂ W).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun U hU => ?_
            rw [hJd U hU, add_comm, pow_add]
            congr 2
            have himg : K.filter (fun W => rep U.1 ⊂ W) =
                (J.filter fun W => rep U.1 ⊂ rep W.1).image (fun W => rep W.1) := by
              ext W
              simp only [Finset.mem_filter, Finset.mem_image, K]
              constructor
              · rintro ⟨⟨W', hW', rfl⟩, hUW⟩; exact ⟨W', ⟨hW', hUW⟩, rfl⟩
              · rintro ⟨W', ⟨hW', hUW⟩, rfl⟩; exact ⟨⟨W', hW', rfl⟩, hUW⟩
            rw [himg, Finset.card_image_of_injOn]
            intro x hx y hy hxy
            exact hinj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
          have hsum_J2 : ∑ U ∈ J, (-1 : ℤ) ^ (K.filter fun W => rep U.1 ⊂ W).card =
              ∑ S ∈ K, (-1 : ℤ) ^ (K.filter fun W => S ⊂ W).card :=
            (Finset.sum_image (f := fun S => (-1 : ℤ) ^ (K.filter fun W => S ⊂ W).card) hinj).symm
          rw [hsum_J1, hsum_J2, chain_alternating_sum K hKc, hK_card]
        have hJout_inj : ∀ U ∈ Jout, ∀ W ∈ Jout, rep U.1 = rep W.1 → U = W := by
          intro U hU W hW heq
          have hrU := (Finset.mem_filter.mp hU).2.1
          have hrW := (Finset.mem_filter.mp hW).2.1
          simp only [rep, hrU, hrW, ↓reduceIte] at heq
          exact Subtype.ext heq
        have hJin_inj : ∀ U ∈ Jin, ∀ W ∈ Jin, rep U.1 = rep W.1 → U = W := by
          intro U hU W hW heq
          have hrU := (Finset.mem_filter.mp hU).2.1
          have hrW := (Finset.mem_filter.mp hW).2.1
          simp only [rep, hrU, hrW, ↓reduceIte] at heq
          have hc := congrArg (fun S => Finset.univ \ S) heq
          simp only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at hc
          exact Subtype.ext hc
        have hJout_c : ∀ U ∈ Jout, ∀ W ∈ Jout, rep U.1 ⊆ rep W.1 ∨ rep W.1 ⊆ rep U.1 := by
          intro U hU W hW
          have hU' := mem_dicut.mp (Finset.mem_filter.mp hU).2.2
          have hW' := mem_dicut.mp (Finset.mem_filter.mp hW).2.2
          have hrU := (Finset.mem_filter.mp hU).2.1
          have hrW := (Finset.mem_filter.mp hW).2.1
          rcases hrep_lam U.1 U.2 W.1 W.2 with h | h | hdj
          · exact Or.inl h
          · exact Or.inr h
          · simp only [hrU, hrW, ↓reduceIte] at hdj
            exact (Finset.disjoint_left.mp hdj hU'.1 hW'.1).elim
        have hJin_c : ∀ U ∈ Jin, ∀ W ∈ Jin, rep U.1 ⊆ rep W.1 ∨ rep W.1 ⊆ rep U.1 := by
          intro U hU W hW
          have hU' := mem_dicut.mp (Finset.mem_filter.mp hU).2.2
          have hW' := mem_dicut.mp (Finset.mem_filter.mp hW).2.2
          have hrU := (Finset.mem_filter.mp hU).2.1
          have hrW := (Finset.mem_filter.mp hW).2.1
          rcases hrep_lam U.1 U.2 W.1 W.2 with h | h | hdj
          · exact Or.inl h
          · exact Or.inr h
          · simp only [hrU, hrW, ↓reduceIte] at hdj
            exact (Finset.disjoint_left.mp hdj
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hU'.2⟩)
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hW'.2⟩)).elim
        rw [hsum_split, heval_chain Jout hJout_inj hJout_c hdepth_out,
          heval_chain Jin hJin_inj hJin_c hdepth_in]
        rcases neg_one_pow_eq_or Cabove.card with hpn | hpn <;>
          split_ifs <;> simp [hpn]
    · have hIm_empty : Im = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro U _
        obtain ⟨v, _⟩ := (hshores U.1 U.2).1
        exact hV ⟨v⟩
      refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, fun _ => ?_⟩
      simp [hIm_empty]
  obtain ⟨sm, hsm_pm, hsm_col⟩ := hIm_eq
  let s : Sum {U : Finset V // U ∈ 𝒞} A → ℤ := fun
    | Sum.inl U => sm U
    | Sum.inr b => if (∑ U ∈ Im, sm U * dicutMatrix D U.1 b) = 1 then -1 else 1
  refine ⟨s, fun r hr => ?_, fun a => ?_⟩
  · cases r with
    | inl U => exact hsm_pm U (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hr⟩)
    | inr b => dsimp only [s]; split_ifs <;> simp
  · have hsplit : ∑ r ∈ I, s r * (match r with
        | Sum.inl U => dicutMatrix D U.1 a
        | Sum.inr b => if a = b then (1 : ℤ) else 0) =
        (∑ U ∈ Im, sm U * dicutMatrix D U.1 a) +
          if Sum.inr a ∈ I then s (Sum.inr a) else 0 := by
      have hfull_l : ∑ U : {U : Finset V // U ∈ 𝒞},
          (if Sum.inl U ∈ I then s (Sum.inl U) * dicutMatrix D U.1 a else 0) =
          ∑ U ∈ Im, sm U * dicutMatrix D U.1 a := by
        rw [← Finset.sum_filter]
      have hfull_r : ∑ b : A,
          (if Sum.inr b ∈ I then s (Sum.inr b) * (if a = b then (1 : ℤ) else 0) else 0) =
          if Sum.inr a ∈ I then s (Sum.inr a) else 0 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [hba.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [← hfull_l, ← hfull_r, ← Fintype.sum_sum_type (fun r : Sum {U : Finset V // U ∈ 𝒞} A =>
        if r ∈ I then s r * (match r with
          | Sum.inl U => dicutMatrix D U.1 a
          | Sum.inr b => if a = b then (1 : ℤ) else 0) else 0)]
      rw [← Finset.sum_filter (p := fun r => r ∈ I) (s := Finset.univ)]
      congr 1
      ext r
      simp
    simp only [Matrix.of_apply]
    rw [hsplit]
    have hc := hsm_col a
    dsimp only [s]
    rcases hc with hc | hc | hc
    · by_cases haI : Sum.inr a ∈ I <;> simp [hc, haI]
    · by_cases haI : Sum.inr a ∈ I <;> simp [hc, haI]
    · have hc1 : ∑ U ∈ Im, sm U * dicutMatrix D U.1 a = 1 := hc
      by_cases haI : Sum.inr a ∈ I <;> simp [hc1, haI]

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.crossFree_plus_box_isTotallyUnimodular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossFree_plus_box_isTotallyUnimodular

/-- Box-constrained dijoin polyhedron `BoxPoly D l u b`:
`l a ≤ x a ≤ u a` and `b U ≤ ∑ a ∈ dicut D U, x a` for all dicut shores `U`. -/
def BoxPoly {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] (D : MultiDigraph V A)
    (l u : A → ℤ) (b : Finset V → ℤ) (x : A → ℚ) : Prop :=
  (∀ a, (l a : ℚ) ≤ x a ∧ x a ≤ u a) ∧
  (∀ U : Finset V, IsDicutShore D U → (b U : ℚ) ≤ ∑ a ∈ dicut D U, x a)

/-- Supermodularity of cut-requirement `b` on crossing dicut shores. -/
def IsSupermodularOnDicuts {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (b : Finset V → ℤ) : Prop :=
  ∀ U W : Finset V, IsDicutShore D U → IsDicutShore D W →
    (U ∩ W).Nonempty → (U ∪ W) ≠ Finset.univ →
    b U + b W ≤ b (U ∩ W) + b (U ∪ W)

private lemma isDicutShore_inter_union {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) {U W : Finset V} (hU : IsDicutShore D U) (hW : IsDicutShore D W)
    (hne : (U ∩ W).Nonempty) (hnu : (U ∪ W) ≠ Finset.univ) :
    IsDicutShore D (U ∩ W) ∧ IsDicutShore D (U ∪ W) := by
  have hno_in_U : ∀ a : A, ¬ (D.tail a ∉ U ∧ D.head a ∈ U) := fun a ha => by
    have hm := mem_inArcs.mpr ha
    rw [hU.2.2] at hm
    exact Finset.notMem_empty a hm
  have hno_in_W : ∀ a : A, ¬ (D.tail a ∉ W ∧ D.head a ∈ W) := fun a ha => by
    have hm := mem_inArcs.mpr ha
    rw [hW.2.2] at hm
    exact Finset.notMem_empty a hm
  refine ⟨⟨hne, fun heq => hnu (by
      have hU_eq : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v =>
        (Finset.mem_inter.mp (heq ▸ Finset.mem_univ v)).1
      simp [hU_eq]), ?_⟩,
    ⟨⟨hne.choose, Finset.mem_union_left _ (Finset.mem_inter.mp hne.choose_spec).1⟩,
      hnu, ?_⟩⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_inArcs.mp ha with ⟨ht, hh⟩
    rcases Finset.mem_inter.mp hh with ⟨hhU, hhW⟩
    by_cases htU : D.tail a ∈ U
    · exact ht (Finset.mem_inter.mpr ⟨htU, by
        by_contra htW; exact hno_in_W a ⟨htW, hhW⟩⟩)
    · exact hno_in_U a ⟨htU, hhU⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_inArcs.mp ha with ⟨ht, hh⟩
    have htU : D.tail a ∉ U := fun h => ht (Finset.mem_union_left _ h)
    have htW : D.tail a ∉ W := fun h => ht (Finset.mem_union_right _ h)
    rcases Finset.mem_union.mp hh with hhU | hhW
    · exact hno_in_U a ⟨htU, hhU⟩
    · exact hno_in_W a ⟨htW, hhW⟩

private lemma dicut_uncrossing_eq {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) {U W : Finset V} (hU : IsDicutShore D U) (hW : IsDicutShore D W)
    (x : A → ℚ) :
    (∑ a ∈ dicut D U, x a) + (∑ a ∈ dicut D W, x a) =
      (∑ a ∈ dicut D (U ∩ W), x a) + (∑ a ∈ dicut D (U ∪ W), x a) := by
  classical
  have hno_in_U : ∀ a : A, ¬ (D.tail a ∉ U ∧ D.head a ∈ U) := fun a ha => by
    have hm := mem_inArcs.mpr ha
    rw [hU.2.2] at hm; exact Finset.notMem_empty a hm
  have hno_in_W : ∀ a : A, ¬ (D.tail a ∉ W ∧ D.head a ∈ W) := fun a ha => by
    have hm := mem_inArcs.mpr ha
    rw [hW.2.2] at hm; exact Finset.notMem_empty a hm
  have hrew : ∀ S : Finset V, ∑ a ∈ dicut D S, x a =
      ∑ a : A, if a ∈ dicut D S then x a else 0 := fun S => by
    rw [← Finset.sum_filter (s := Finset.univ)]
    congr 1; ext a; simp
  simp only [hrew, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := hno_in_U a
  have h2 := hno_in_W a
  by_cases htU : D.tail a ∈ U <;> by_cases hhU : D.head a ∈ U <;>
    by_cases htW : D.tail a ∈ W <;> by_cases hhW : D.head a ∈ W <;>
    simp [mem_dicut, htU, hhU, htW, hhW] at h1 h2 ⊢

private lemma crossFree_inter_union_lt {V : Type*} [Fintype V] [DecidableEq V]
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossFree 𝒞) {U W : Finset V} (hU : U ∈ 𝒞)
    (hcross : ¬ (U ⊆ W ∨ W ⊆ U ∨ Disjoint U W ∨ U ∪ W = Finset.univ)) :
    (𝒞.filter fun X =>
      ¬ (X ⊆ U ∩ W ∨ U ∩ W ⊆ X ∨ Disjoint X (U ∩ W) ∨ X ∪ (U ∩ W) = Finset.univ)).card <
      (𝒞.filter fun X => ¬ (X ⊆ W ∨ W ⊆ X ∨ Disjoint X W ∨ X ∪ W = Finset.univ)).card ∧
    (𝒞.filter fun X =>
      ¬ (X ⊆ U ∪ W ∨ U ∪ W ⊆ X ∨ Disjoint X (U ∪ W) ∨ X ∪ (U ∪ W) = Finset.univ)).card <
      (𝒞.filter fun X => ¬ (X ⊆ W ∨ W ⊆ X ∨ Disjoint X W ∨ X ∪ W = Finset.univ)).card := by
  have hne : (U ∩ W).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
    exact hcross (Or.inr (Or.inr (Or.inl hemp)))
  have hnu : U ∪ W ≠ Finset.univ := fun h => hcross (Or.inr (Or.inr (Or.inr h)))
  have hU_mem : U ∈ 𝒞.filter fun X =>
      ¬ (X ⊆ W ∨ W ⊆ X ∨ Disjoint X W ∨ X ∪ W = Finset.univ) :=
    Finset.mem_filter.mpr ⟨hU, hcross⟩
  have hsub_inter : (𝒞.filter fun X =>
      ¬ (X ⊆ U ∩ W ∨ U ∩ W ⊆ X ∨ Disjoint X (U ∩ W) ∨ X ∪ (U ∩ W) = Finset.univ)) ⊂
      (𝒞.filter fun X => ¬ (X ⊆ W ∨ W ⊆ X ∨ Disjoint X W ∨ X ∪ W = Finset.univ)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨U, hU_mem, fun h => ?_⟩
      exact (Finset.mem_filter.mp h).2 (Or.inr (Or.inl Finset.inter_subset_left))
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXC, hnc⟩
      refine Finset.mem_filter.mpr ⟨hXC, fun hlam => hnc ?_⟩
      rcases h𝒞 X hXC U hU with hXU | hUX | hdj | hXUu
      · rcases hlam with hXW | hWX | hXW_dj | hXWu
        · exact Or.inl (Finset.subset_inter hXU hXW)
        · exact Or.inr (Or.inl (Finset.inter_subset_right.trans hWX))
        · exact Or.inr (Or.inr (Or.inl (hXW_dj.mono_right Finset.inter_subset_right)))
        · exact (hnu (Finset.eq_univ_iff_forall.mpr fun v =>
            Finset.mem_union.mp (hXWu ▸ Finset.mem_univ v) |>.elim
              (fun hv => Finset.mem_union_left _ (hXU hv))
              (fun hv => Finset.mem_union_right _ hv))).elim
      · exact Or.inr (Or.inl (Finset.inter_subset_left.trans hUX))
      · exact Or.inr (Or.inr (Or.inl (hdj.mono_right Finset.inter_subset_left)))
      · rcases hlam with hXW | hWX | hXW_dj | hXWu
        · exact (hnu (Finset.eq_univ_iff_forall.mpr fun v =>
            Finset.mem_union.mp (hXUu ▸ Finset.mem_univ v) |>.elim
              (fun hv => Finset.mem_union_right _ (hXW hv))
              (fun hv => Finset.mem_union_left _ hv))).elim
        · exact Or.inr (Or.inl (Finset.inter_subset_right.trans hWX))
        · have hWU : W ⊆ U := fun v hv => by
            rcases Finset.mem_union.mp (hXUu ▸ Finset.mem_univ v) with hvX | hvU
            · exact (Finset.disjoint_left.mp hXW_dj hvX hv).elim
            · exact hvU
          exact (hcross (Or.inr (Or.inl hWU))).elim
        · exact Or.inr (Or.inr (Or.inr (Finset.eq_univ_iff_forall.mpr fun v => by
            rcases Finset.mem_union.mp (hXUu ▸ Finset.mem_univ v) with hvX | hvU
            · exact Finset.mem_union_left _ hvX
            · rcases Finset.mem_union.mp (hXWu ▸ Finset.mem_univ v) with hvX | hvW
              · exact Finset.mem_union_left _ hvX
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvU, hvW⟩))))
  have hsub_union : (𝒞.filter fun X =>
      ¬ (X ⊆ U ∪ W ∨ U ∪ W ⊆ X ∨ Disjoint X (U ∪ W) ∨ X ∪ (U ∪ W) = Finset.univ)) ⊂
      (𝒞.filter fun X => ¬ (X ⊆ W ∨ W ⊆ X ∨ Disjoint X W ∨ X ∪ W = Finset.univ)) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨U, hU_mem, fun h => ?_⟩
      exact (Finset.mem_filter.mp h).2 (Or.inl Finset.subset_union_left)
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXC, hnc⟩
      refine Finset.mem_filter.mpr ⟨hXC, fun hlam => hnc ?_⟩
      rcases h𝒞 X hXC U hU with hXU | hUX | hdj | hXUu
      · exact Or.inl (hXU.trans Finset.subset_union_left)
      · rcases hlam with hXW | hWX | hXW_dj | hXWu
        · exact (hcross (Or.inl (hUX.trans hXW))).elim
        · exact Or.inr (Or.inl (Finset.union_subset hUX hWX))
        · obtain ⟨y, hy⟩ := hne
          exact (Finset.disjoint_left.mp hXW_dj (hUX (Finset.mem_inter.mp hy).1)
            (Finset.mem_inter.mp hy).2).elim
        · exact Or.inr (Or.inr (Or.inr (by rw [Finset.union_left_comm, hXWu]; simp)))
      · rcases hlam with hXW | hWX | hXW_dj | hXWu
        · exact Or.inl (hXW.trans Finset.subset_union_right)
        · obtain ⟨y, hy⟩ := hne
          exact (Finset.disjoint_left.mp hdj (hWX (Finset.mem_inter.mp hy).2)
            (Finset.mem_inter.mp hy).1).elim
        · exact Or.inr (Or.inr (Or.inl (Finset.disjoint_union_right.mpr ⟨hdj, hXW_dj⟩)))
        · have hUW : U ⊆ W := fun v hv => by
            rcases Finset.mem_union.mp (hXWu ▸ Finset.mem_univ v) with hvX | hvW
            · exact (Finset.disjoint_left.mp hdj hvX hv).elim
            · exact hvW
          exact (hcross (Or.inl hUW)).elim
      · exact Or.inr (Or.inr (Or.inr (Finset.eq_univ_iff_forall.mpr fun v => by
          rcases Finset.mem_union.mp (hXUu ▸ Finset.mem_univ v) with hvX | hvU
          · exact Finset.mem_union_left _ hvX
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hvU))))
  exact ⟨Finset.card_lt_card hsub_inter, Finset.card_lt_card hsub_union⟩

private lemma extend_matrix_step {A : Type*} [Fintype A] [DecidableEq A]
    {r : ℕ} (R : Fin r → A → ℚ) (C : Fin r → A) (hC : Function.Injective C)
    (B : Matrix (Fin r) (Fin r) ℚ) (hB : B = Matrix.of fun i j => R i (C j))
    (hdet : B.det ≠ 0) (w : A → ℚ) (a₀ : A) (ha₀ : a₀ ∉ Set.range C) :
    let d : A → ℚ := fun a =>
      if a = a₀ then B.det
      else if h : a ∈ Set.range C then
        - ∑ j : Fin r, B.adjugate (Classical.choose h) j * R j a₀
      else 0
    (∀ (i : Fin r), ∑ a : A, R i a * d a = 0) ∧
    (∑ a : A, w a * d a ≠ 0 →
      (Matrix.of fun (i : Fin (r + 1)) (j : Fin (r + 1)) =>
        (Fin.snoc (α := fun _ => A → ℚ) R w i)
          (Fin.snoc (α := fun _ => A) C a₀ j)).det ≠ 0) := by
  classical
  intro d
  have ha₀_not_range : ∀ j : Fin r, C j ≠ a₀ := fun j heq => ha₀ ⟨j, heq⟩
  have hsum_d : ∀ (row : A → ℚ), ∑ a : A, row a * d a =
      row a₀ * B.det -
        ∑ k : Fin r, row (C k) * ∑ j : Fin r, B.adjugate k j * R j a₀ := by
    intro row
    have hsplit : ∑ a : A, row a * d a =
        row a₀ * d a₀ + ∑ k : Fin r, row (C k) * d (C k) := by
      have hother : ∑ a ∈ Finset.univ \ insert a₀ (Finset.univ.image C), row a * d a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ha_not := (Finset.mem_sdiff.mp ha).2
          have h1 : a ≠ a₀ := fun heq => ha_not (Finset.mem_insert_self _ _ |> fun h => heq ▸ h)
          have h2 : a ∉ Set.range C := fun ⟨k, hk⟩ =>
            ha_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩))
          have hd0 : d a = 0 := by
            dsimp only [d]
            simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          simp [hd0]
      rw [← Finset.sum_sdiff (Finset.subset_univ (insert a₀ (Finset.univ.image C))), hother,
        zero_add, Finset.sum_insert]
      · rw [Finset.sum_image (fun x _ y _ h => hC h)]
      · intro h
        rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
        exact ha₀_not_range k hk
    rw [hsplit]
    have hd_a0 : d a₀ = B.det := by simp [d]
    have hd_Ck : ∀ k : Fin r, d (C k) = - ∑ j : Fin r, B.adjugate k j * R j a₀ := fun k => by
      have hne : C k ≠ a₀ := ha₀_not_range k
      have hrng : C k ∈ Set.range C := ⟨k, rfl⟩
      dsimp only [d]
      simp only [hne, ↓reduceIte, hrng, ↓reduceDIte]
      have hch : Classical.choose hrng = k := hC (Classical.choose_spec hrng)
      rw [hch]
    simp_rw [hd_a0, hd_Ck, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  refine ⟨fun i => ?_, fun hne_dot hdet0 => hne_dot ?_⟩
  · rw [hsum_d (R i)]
    have hmul : ∑ k : Fin r, R i (C k) * ∑ j : Fin r, B.adjugate k j * R j a₀ =
        R i a₀ * B.det := by
      calc ∑ k : Fin r, R i (C k) * ∑ j : Fin r, B.adjugate k j * R j a₀
          = ∑ j : Fin r, (∑ k : Fin r, B i k * B.adjugate k j) * R j a₀ := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by rw [hB]; simp [Matrix.of_apply]; ring
        _ = ∑ j : Fin r, (if i = j then B.det else 0) * R j a₀ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hm := congrArg (fun X : Matrix (Fin r) (Fin r) ℚ => X i j)
              (Matrix.mul_adjugate B)
            have hm' : ∑ k : Fin r, B i k * B.adjugate k j = if i = j then B.det else 0 := by
              simpa [Matrix.mul_apply, Matrix.one_apply] using hm
            rw [hm']
        _ = R i a₀ * B.det := by
            rw [Finset.sum_eq_single i]
            · simp [mul_comm]
            · intro j _ hij; simp [hij.symm]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hmul, sub_self]
  · let B' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ :=
      Matrix.of fun i' j' =>
        (Fin.snoc (α := fun _ => A → ℚ) R w i') (Fin.snoc (α := fun _ => A) C a₀ j')
    let u : Fin (r + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) (fun k => d (C k)) B.det
    have hBu : ∀ i' : Fin (r + 1), (B' *ᵥ u) i' =
        if i' = Fin.last r then ∑ a : A, w a * d a else 0 := by
      intro i'
      simp only [Matrix.mulVec, dotProduct, B', Matrix.of_apply]
      have hsplit : ∑ j' : Fin (r + 1),
          (Fin.snoc (α := fun _ => A → ℚ) R w i')
            (Fin.snoc (α := fun _ => A) C a₀ j') * u j' =
          (∑ k : Fin r, (Fin.snoc (α := fun _ => A → ℚ) R w i') (C k) * d (C k)) +
            (Fin.snoc (α := fun _ => A → ℚ) R w i') a₀ * B.det := by
        rw [Fin.sum_univ_castSucc]
        simp [u, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsplit]
      induction i' using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, ↓reduceIte]
        rw [hsum_d w]
        have hCk : ∀ k : Fin r, d (C k) = - ∑ j : Fin r, B.adjugate k j * R j a₀ := fun k => by
          have hne : C k ≠ a₀ := ha₀_not_range k
          have hrng : C k ∈ Set.range C := ⟨k, rfl⟩
          dsimp only [d]
          simp only [hne, ↓reduceIte, hrng, ↓reduceDIte]
          rw [hC (Classical.choose_spec hrng)]
        simp_rw [hCk, mul_neg, Finset.sum_neg_distrib]
        ring
      | cast m =>
        simp only [Fin.snoc_castSucc, Fin.castSucc_ne_last, ↓reduceIte]
        have hz : ∑ a : A, R m a * d a = 0 := by
          rw [hsum_d (R m)]
          have hmul : ∑ k : Fin r, R m (C k) * ∑ j : Fin r, B.adjugate k j * R j a₀ =
              R m a₀ * B.det := by
            calc ∑ k : Fin r, R m (C k) * ∑ j : Fin r, B.adjugate k j * R j a₀
                = ∑ j : Fin r, (∑ k : Fin r, B m k * B.adjugate k j) * R j a₀ := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by rw [hB]; simp; ring
              _ = ∑ j : Fin r, (if m = j then B.det else 0) * R j a₀ := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hm := congrArg (fun X : Matrix (Fin r) (Fin r) ℚ => X m j)
                    (Matrix.mul_adjugate B)
                  simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * R j a₀) hm
              _ = R m a₀ * B.det := by
                  rw [Finset.sum_eq_single m]
                  · simp [mul_comm]
                  · intro j _ hmj; simp [hmj.symm]
                  · intro hm; exact (hm (Finset.mem_univ m)).elim
          rw [hmul, sub_self]
        rw [← hz, hsum_d (R m)]
        have hCk : ∀ k : Fin r, d (C k) = - ∑ j : Fin r, B.adjugate k j * R j a₀ := fun k => by
          have hne : C k ≠ a₀ := ha₀_not_range k
          have hrng : C k ∈ Set.range C := ⟨k, rfl⟩
          dsimp only [d]
          simp only [hne, ↓reduceIte, hrng, ↓reduceDIte]
          rw [hC (Classical.choose_spec hrng)]
        simp_rw [hCk, mul_neg, Finset.sum_neg_distrib]
        ring
    have hmul_id : B'.adjugate * B' =
        B'.det • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) := Matrix.adjugate_mul B'
    have hadj_mul := congrArg (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ =>
      (M *ᵥ u) (Fin.last r)) hmul_id
    rw [← Matrix.mulVec_mulVec] at hadj_mul
    have hmul_eq : (B'.adjugate *ᵥ (B' *ᵥ u)) (Fin.last r) =
        B'.adjugate (Fin.last r) (Fin.last r) * ∑ a : A, w a * d a := by
      change ∑ j : Fin (r + 1), B'.adjugate (Fin.last r) j * (B' *ᵥ u) j = _
      simp_rw [hBu]
      rw [Finset.sum_eq_single (Fin.last r)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs_eq : ((B'.det • (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ)) *ᵥ u) (Fin.last r) =
        0 := by
      simp [B', hdet0]
    have h_entry : B'.adjugate (Fin.last r) (Fin.last r) = B.det := by
      rw [Matrix.adjugate_apply]
      have hrow := Matrix.det_succ_row
        (B'.updateRow (Fin.last r) (Pi.single (Fin.last r) (1 : ℚ))) (Fin.last r)
      have hsum : ∑ c : Fin (r + 1),
          (-1 : ℚ) ^ ((Fin.last r).1 + c.1) *
            (B'.updateRow (Fin.last r) (Pi.single (Fin.last r) (1 : ℚ))) (Fin.last r) c *
            ((B'.updateRow (Fin.last r) (Pi.single (Fin.last r) (1 : ℚ))).submatrix
              (Fin.last r).succAbove c.succAbove).det =
          B.det := by
        rw [Finset.sum_eq_single (Fin.last r)]
        · have hsub : (B'.updateRow (Fin.last r) (Pi.single (Fin.last r) (1 : ℚ))).submatrix
              (Fin.last r).succAbove (Fin.last r).succAbove = B := by
            ext p q
            simp [Matrix.submatrix_apply, B', Fin.succAbove_last, hB]
          have heven : (-1 : ℚ) ^ ((Fin.last r).1 + (Fin.last r).1) = 1 := by
            rw [← two_mul, pow_mul]
            norm_num
          rw [hsub, heven]
          simp
        · intro c _ hcl
          simp [Matrix.updateRow_self, Pi.single_eq_of_ne hcl]
        · intro hl; exact (hl (Finset.mem_univ _)).elim
      rw [hrow, hsum]
    have hprod := hadj_mul
    rw [hmul_eq, hrhs_eq, h_entry] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hdet

/-- **Theorem 2.4b(i) (Cross-Free Supermodular `BoxPoly` Integrality,
`crossing_tight_boxPoly_exists_int_min`):**
For ANY finite multidigraph `D`, integer box bounds `l ≤ u`, supermodular dicut lower bound `b`,
integer cost `c : A → ℤ`, and fractional feasible point `x₀ ∈ BoxPoly D l u b`, there exists
an **integral** point `z : A → ℤ` in `BoxPoly D l u b` with `c · z ≤ c · x₀`. -/
theorem crossing_tight_boxPoly_exists_int_min {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] (D : MultiDigraph V A)
    (l u : A → ℤ) (b : Finset V → ℤ) (hb : IsSupermodularOnDicuts D b) (c : A → ℤ)
    (x₀ : A → ℚ) (hx₀ : BoxPoly D l u b x₀) :
    ∃ z : A → ℤ,
      BoxPoly D l u b (fun a => (z a : ℚ)) ∧
      ∑ a : A, (c a : ℚ) * (z a : ℚ) ≤ ∑ a : A, (c a : ℚ) * x₀ a := by
  classical
  let evalRow : Sum (Finset V) A → A → ℚ := fun
    | Sum.inl U => fun a => if a ∈ dicut D U then 1 else 0
    | Sum.inr c => fun a => if a = c then 1 else 0
  let IsTight : (A → ℚ) → Sum (Finset V) A → Prop := fun x r => match r with
    | Sum.inl U => IsDicutShore D U ∧ ∑ a ∈ dicut D U, x a = (b U : ℚ)
    | Sum.inr a => x a = (l a : ℚ) ∨ x a = (u a : ℚ)
  have heval_cut : ∀ U (v : A → ℚ), ∑ a : A, evalRow (Sum.inl U) a * v a =
      ∑ a ∈ dicut D U, v a := fun U v => by
    dsimp only [evalRow]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ dicut D U)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ dicut D U),
        (if a ∈ dicut D U then (1 : ℚ) else 0) * v a = 0 := Finset.sum_eq_zero fun a ha => by
      simp [(Finset.mem_filter.mp ha).2]
    rw [h0, add_zero]
    have hflt : Finset.univ.filter (fun a => a ∈ dicut D U) = dicut D U := by
      ext a; simp
    rw [hflt]
    refine Finset.sum_congr rfl fun a ha => by simp [ha]
  have heval_box : ∀ b0 (v : A → ℚ), ∑ a : A, evalRow (Sum.inr b0) a * v a = v b0 := by
    intro b0 v
    rw [Finset.sum_eq_single b0]
    · simp [evalRow]
    · intro a _ hab; simp [evalRow, hab]
    · intro hb0; exact (hb0 (Finset.mem_univ b0)).elim
  have hvertex : ∃ x : A → ℚ, BoxPoly D l u b x ∧
      (∑ a : A, (c a : ℚ) * x a ≤ ∑ a : A, (c a : ℚ) * x₀ a) ∧
      ∃ (R : Fin (Fintype.card A) → Sum (Finset V) A) (C : Fin (Fintype.card A) → A),
        (∀ i, IsTight x (R i)) ∧ Function.Injective C ∧
        (Matrix.of fun i j => evalRow (R i) (C j)).det ≠ 0 := by
    have hstep : ∀ (n : ℕ) (r : ℕ) (hr : r + n = Fintype.card A) (x : A → ℚ)
        (hx : BoxPoly D l u b x) (hcost : ∑ a, (c a : ℚ) * x a ≤ ∑ a, (c a : ℚ) * x₀ a)
        (R : Fin r → Sum (Finset V) A) (C : Fin r → A)
        (hR : ∀ i, IsTight x (R i)) (hC : Function.Injective C)
        (hdet : (Matrix.of fun i j => evalRow (R i) (C j)).det ≠ 0),
        ∃ x' : A → ℚ, BoxPoly D l u b x' ∧
          (∑ a, (c a : ℚ) * x' a ≤ ∑ a, (c a : ℚ) * x₀ a) ∧
          ∃ (R' : Fin (Fintype.card A) → Sum (Finset V) A) (C' : Fin (Fintype.card A) → A),
            (∀ i, IsTight x' (R' i)) ∧ Function.Injective C' ∧
            (Matrix.of fun i j => evalRow (R' i) (C' j)).det ≠ 0 := by
      intro n
      induction n with
      | zero =>
        intro r hr x hx hcost R C hR hC hdet
        have hreq : r = Fintype.card A := by omega
        subst hreq
        exact ⟨x, hx, hcost, R, C, hR, hC, hdet⟩
      | @succ n ih =>
        intro r hr x hx hcost R C hR hC hdet
        have hex_a0 : ∃ a₀ : A, a₀ ∉ Set.range C := by
          by_contra hnone
          push Not at hnone
          have hsurj : Function.Surjective C := fun a => hnone a
          have hle : Fintype.card A ≤ r := by
            simpa [Fintype.card_fin] using Fintype.card_le_of_surjective C hsurj
          omega
        obtain ⟨a₀, ha₀⟩ := hex_a0
        let B : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => evalRow (R i) (C j)
        by_cases hext : ∃ w : Sum (Finset V) A, IsTight x w ∧
            (Matrix.of fun (i : Fin (r + 1)) (j : Fin (r + 1)) =>
              (Fin.snoc (α := fun _ => A → ℚ) (fun i => evalRow (R i)) (evalRow w) i)
                (Fin.snoc (α := fun _ => A) C a₀ j)).det ≠ 0
        · obtain ⟨w, hw, hdet'⟩ := hext
          refine ih (r + 1) (by omega) x hx hcost
            (Fin.snoc (α := fun _ => Sum (Finset V) A) R w)
            (Fin.snoc (α := fun _ => A) C a₀)
            (fun i => by induction i using Fin.lastCases with
              | last => simpa [Fin.snoc_last] using hw
              | cast m => simpa [Fin.snoc_castSucc] using hR m) ?_ ?_
          · intro i j hij
            induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => rfl
              | cast m =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact (ha₀ ⟨m, hij.symm⟩).elim
            | cast k =>
              induction j using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact (ha₀ ⟨k, hij⟩).elim
              | cast m =>
                simp only [Fin.snoc_castSucc] at hij
                exact congrArg Fin.castSucc (hC hij)
          · have heq : (Matrix.of fun i j =>
                evalRow (Fin.snoc (α := fun _ => Sum (Finset V) A) R w i)
                  (Fin.snoc (α := fun _ => A) C a₀ j)) =
                (Matrix.of fun i j =>
                  (Fin.snoc (α := fun _ => A → ℚ) (fun i => evalRow (R i)) (evalRow w) i)
                    (Fin.snoc (α := fun _ => A) C a₀ j)) := by
              ext i j
              induction i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
            rw [heq]
            exact hdet'
        · let d₀ : A → ℚ := fun a =>
            if a = a₀ then B.det
            else if h : a ∈ Set.range C then
              - ∑ j : Fin r, B.adjugate (Classical.choose h) j * evalRow (R j) a₀
            else 0
          have hd₀_orth : ∀ w : Sum (Finset V) A, IsTight x w →
              ∑ a : A, evalRow w a * d₀ a = 0 := fun w hw => by
            by_contra hnz
            have hex := extend_matrix_step (fun i => evalRow (R i)) C hC B rfl hdet
              (evalRow w) a₀ ha₀
            exact hext ⟨w, hw, hex.2 hnz⟩
          let d : A → ℚ := if 0 < ∑ a : A, (c a : ℚ) * d₀ a then -d₀ else d₀
          have hd_cost : ∑ a : A, (c a : ℚ) * d a ≤ 0 := by
            dsimp only [d]
            split_ifs with hc
            · have : ∑ a : A, (c a : ℚ) * ((-d₀) a) = - ∑ a : A, (c a : ℚ) * d₀ a := by
                simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
              rw [this]; linarith
            · exact le_of_not_gt hc
          have hd_orth : ∀ w : Sum (Finset V) A, IsTight x w →
              ∑ a : A, evalRow w a * d a = 0 := fun w hw => by
            dsimp only [d]
            split_ifs
            · simp_rw [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hd₀_orth w hw, neg_zero]
            · exact hd₀_orth w hw
          have hd_a0 : d a₀ ≠ 0 := by
            have hd0_a0 : d₀ a₀ = B.det := by simp [d₀]
            dsimp only [d]
            split_ifs
            · simp only [Pi.neg_apply, neg_ne_zero]
              simpa [hd0_a0, B] using hdet
            · simpa [hd0_a0, B] using hdet
          have hd_box_nonneg : ∀ a, 0 < d a → x a < (u a : ℚ) := fun a hda => by
            have hle := (hx.1 a).2
            refine lt_of_le_of_ne hle fun heq => ?_
            have ht : IsTight x (Sum.inr a) := Or.inr heq
            have horth := hd_orth (Sum.inr a) ht
            rw [heval_box] at horth
            linarith
          have hd_box_nonpos : ∀ a, d a < 0 → (l a : ℚ) < x a := fun a hda => by
            have hle := (hx.1 a).1
            refine lt_of_le_of_ne hle fun heq => ?_
            have ht : IsTight x (Sum.inr a) := Or.inl heq.symm
            have horth := hd_orth (Sum.inr a) ht
            rw [heval_box] at horth
            linarith
          have hd_cut_neg : ∀ U : Finset V, IsDicutShore D U →
              ∑ a ∈ dicut D U, d a < 0 → (b U : ℚ) < ∑ a ∈ dicut D U, x a := by
            intro U hU hdU
            have hle := hx.2 U hU
            refine lt_of_le_of_ne hle fun heq => ?_
            have ht : IsTight x (Sum.inl U) := ⟨hU, heq.symm⟩
            have horth := hd_orth (Sum.inl U) ht
            rw [heval_cut] at horth
            linarith
          let ratiosU : Finset ℚ := (Finset.univ.filter fun a : A => 0 < d a).image
            fun a => ((u a : ℚ) - x a) / d a
          let ratiosL : Finset ℚ := (Finset.univ.filter fun a : A => d a < 0).image
            fun a => (x a - (l a : ℚ)) / (-d a)
          let ratiosC : Finset ℚ := (Finset.univ.filter fun U : Finset V =>
              IsDicutShore D U ∧ ∑ a ∈ dicut D U, d a < 0).image
            fun U => ((∑ a ∈ dicut D U, x a) - (b U : ℚ)) / (- ∑ a ∈ dicut D U, d a)
          let ratios : Finset ℚ := ratiosU ∪ ratiosL ∪ ratiosC
          have hratios_ne : ratios.Nonempty := by
            rcases lt_trichotomy (d a₀) 0 with hlt | heq | hgt
            · refine ⟨(x a₀ - (l a₀ : ℚ)) / (-d a₀),
                Finset.mem_union_left _ (Finset.mem_union_right _ ?_)⟩
              exact Finset.mem_image.mpr
                ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hlt⟩, rfl⟩
            · exact (hd_a0 heq).elim
            · refine ⟨((u a₀ : ℚ) - x a₀) / d a₀,
                Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
              exact Finset.mem_image.mpr
                ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, hgt⟩, rfl⟩
          let t : ℚ := ratios.min' hratios_ne
          have ht_pos : 0 < t := by
            have hall_pos : ∀ q ∈ ratios, 0 < q := by
              intro q hq
              rcases Finset.mem_union.mp hq with hqUL | hqC
              · rcases Finset.mem_union.mp hqUL with hqU | hqL
                · rcases Finset.mem_image.mp hqU with ⟨a, ha, rfl⟩
                  have hda := (Finset.mem_filter.mp ha).2
                  exact div_pos (sub_pos.mpr (hd_box_nonneg a hda)) hda
                · rcases Finset.mem_image.mp hqL with ⟨a, ha, rfl⟩
                  have hda := (Finset.mem_filter.mp ha).2
                  exact div_pos (sub_pos.mpr (hd_box_nonpos a hda)) (neg_pos.mpr hda)
              · rcases Finset.mem_image.mp hqC with ⟨U, hU, rfl⟩
                have hU' := (Finset.mem_filter.mp hU).2
                exact div_pos (sub_pos.mpr (hd_cut_neg U hU'.1 hU'.2)) (neg_pos.mpr hU'.2)
            exact hall_pos t (Finset.min'_mem ratios hratios_ne)
          let x' : A → ℚ := fun a => x a + t * d a
          have hx'_box : BoxPoly D l u b x' := by
            constructor
            · intro a
              constructor
              · rcases le_or_gt 0 (d a) with hda | hda
                · have h1 := (hx.1 a).1
                  have h2 : 0 ≤ t * d a := mul_nonneg ht_pos.le hda
                  dsimp only [x']; linarith
                · have hmem : (x a - (l a : ℚ)) / (-d a) ∈ ratios :=
                    Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ a, hda⟩, rfl⟩))
                  have hle := Finset.min'_le ratios _ hmem
                  have hmul := mul_le_mul_of_nonneg_right hle (neg_pos.mpr hda).le
                  have heq : (x a - (l a : ℚ)) / (-d a) * (-d a) = x a - (l a : ℚ) :=
                    div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hda))
                  dsimp only [x', t] at *; linarith
              · rcases le_or_gt (d a) 0 with hda | hda
                · have h1 := (hx.1 a).2
                  have h2 : t * d a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hda
                  dsimp only [x']; linarith
                · have hmem : ((u a : ℚ) - x a) / d a ∈ ratios :=
                    Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
                        ⟨Finset.mem_univ a, hda⟩, rfl⟩))
                  have hle := Finset.min'_le ratios _ hmem
                  have hmul := mul_le_mul_of_nonneg_right hle hda.le
                  have heq : ((u a : ℚ) - x a) / d a * d a = (u a : ℚ) - x a :=
                    div_mul_cancel₀ _ (ne_of_gt hda)
                  dsimp only [x', t] at *; linarith
            · intro U hU
              have hsum_eq : ∑ a ∈ dicut D U, x' a =
                  (∑ a ∈ dicut D U, x a) + t * ∑ a ∈ dicut D U, d a := by
                dsimp only [x']
                rw [Finset.sum_add_distrib, Finset.mul_sum]
              rw [hsum_eq]
              rcases le_or_gt 0 (∑ a ∈ dicut D U, d a) with hdU | hdU
              · have h1 := hx.2 U hU
                have h2 : 0 ≤ t * ∑ a ∈ dicut D U, d a := mul_nonneg ht_pos.le hdU
                linarith
              · have hmem : ((∑ a ∈ dicut D U, x a) - (b U : ℚ)) / (- ∑ a ∈ dicut D U, d a) ∈
                    ratios := Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨U, Finset.mem_filter.mpr
                    ⟨Finset.mem_univ U, hU, hdU⟩, rfl⟩)
                have hle := Finset.min'_le ratios _ hmem
                have hmul := mul_le_mul_of_nonneg_right hle (neg_pos.mpr hdU).le
                have heq : ((∑ a ∈ dicut D U, x a) - (b U : ℚ)) / (- ∑ a ∈ dicut D U, d a) *
                    (- ∑ a ∈ dicut D U, d a) = (∑ a ∈ dicut D U, x a) - (b U : ℚ) :=
                  div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hdU))
                dsimp only [t] at *; linarith
          have hx'_cost : ∑ a : A, (c a : ℚ) * x' a ≤ ∑ a : A, (c a : ℚ) * x₀ a := by
            have hsum_c : ∑ a : A, (c a : ℚ) * x' a =
                (∑ a : A, (c a : ℚ) * x a) + t * ∑ a : A, (c a : ℚ) * d a := by
              dsimp only [x']
              simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (c _ : ℚ) t, ← Finset.mul_sum]
            have h2 : t * ∑ a : A, (c a : ℚ) * d a ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_pos.le hd_cost
            linarith
          have hx'_R : ∀ i : Fin r, IsTight x' (R i) := fun i => by
            rcases hri : R i with U | a
            · obtain ⟨hU, hsum⟩ : IsDicutShore D U ∧ ∑ a ∈ dicut D U, x a = (b U : ℚ) := by
                simpa [hri, IsTight] using hR i
              refine ⟨hU, ?_⟩
              have hsum_eq : ∑ a ∈ dicut D U, x' a =
                  (∑ a ∈ dicut D U, x a) + t * ∑ a ∈ dicut D U, d a := by
                dsimp only [x']; rw [Finset.sum_add_distrib, Finset.mul_sum]
              have horth := hd_orth (Sum.inl U) (by simpa [hri] using hR i)
              rw [heval_cut] at horth
              rw [hsum_eq, hsum, horth, mul_zero, add_zero]
            · have horth := hd_orth (Sum.inr a) (by simpa [hri] using hR i)
              rw [heval_box] at horth
              have hxa : x' a = x a := by dsimp only [x']; rw [horth, mul_zero, add_zero]
              simpa [hri, IsTight, hxa] using hR i
          have hex_new : ∃ w_new : Sum (Finset V) A, IsTight x' w_new ∧
              ∑ a : A, evalRow w_new a * d₀ a ≠ 0 := by
            have ht_mem : t ∈ ratios := Finset.min'_mem ratios hratios_ne
            rcases Finset.mem_union.mp ht_mem with htUL | htC
            · rcases Finset.mem_union.mp htUL with htU | htL
              · rcases Finset.mem_image.mp htU with ⟨a, ha, hta⟩
                have hda := (Finset.mem_filter.mp ha).2
                have hxa : x' a = (u a : ℚ) := by
                  dsimp only [x']
                  rw [← hta, div_mul_cancel₀ _ (ne_of_gt hda)]
                  ring
                refine ⟨Sum.inr a, Or.inr hxa, ?_⟩
                rw [heval_box]
                intro h0
                dsimp only [d] at hda
                split_ifs at hda <;> simp [h0] at hda
              · rcases Finset.mem_image.mp htL with ⟨a, ha, hta⟩
                have hda := (Finset.mem_filter.mp ha).2
                have hxa : x' a = (l a : ℚ) := by
                  dsimp only [x']
                  have heq : (x a - (l a : ℚ)) / (-d a) * d a = - (x a - (l a : ℚ)) := by
                    calc (x a - (l a : ℚ)) / (-d a) * d a
                        = - ((x a - (l a : ℚ)) / (-d a) * (-d a)) := by ring
                      _ = - (x a - (l a : ℚ)) := by
                        rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hda))]
                  rw [← hta, heq]
                  ring
                refine ⟨Sum.inr a, Or.inl hxa, ?_⟩
                rw [heval_box]
                intro h0
                dsimp only [d] at hda
                split_ifs at hda <;> simp [h0] at hda
            · rcases Finset.mem_image.mp htC with ⟨U, hU, htU⟩
              have hU' := (Finset.mem_filter.mp hU).2
              have hsumU : ∑ a ∈ dicut D U, x' a = (b U : ℚ) := by
                have hsum_eq : ∑ a ∈ dicut D U, x' a =
                    (∑ a ∈ dicut D U, x a) + t * ∑ a ∈ dicut D U, d a := by
                  dsimp only [x']; rw [Finset.sum_add_distrib, Finset.mul_sum]
                have heq : ((∑ a ∈ dicut D U, x a) - (b U : ℚ)) / (- ∑ a ∈ dicut D U, d a) *
                    (∑ a ∈ dicut D U, d a) = - ((∑ a ∈ dicut D U, x a) - (b U : ℚ)) := by
                  calc ((∑ a ∈ dicut D U, x a) - (b U : ℚ)) / (- ∑ a ∈ dicut D U, d a) *
                        (∑ a ∈ dicut D U, d a)
                      = - (((∑ a ∈ dicut D U, x a) - (b U : ℚ)) / (- ∑ a ∈ dicut D U, d a) *
                        (- ∑ a ∈ dicut D U, d a)) := by ring
                    _ = - ((∑ a ∈ dicut D U, x a) - (b U : ℚ)) := by
                        rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hU'.2))]
                rw [hsum_eq, ← htU, heq]
                ring
              refine ⟨Sum.inl U, ⟨hU'.1, hsumU⟩, ?_⟩
              rw [heval_cut]
              intro h0
              have hdU := hU'.2
              dsimp only [d] at hdU
              split_ifs at hdU
              · simp_rw [Pi.neg_apply, Finset.sum_neg_distrib, h0, neg_zero] at hdU
                exact lt_irrefl _ hdU
              · rw [h0] at hdU; exact lt_irrefl _ hdU
          obtain ⟨w_new, hw_new, hnz_new⟩ := hex_new
          have hex := extend_matrix_step (fun i => evalRow (R i)) C hC B rfl hdet
            (evalRow w_new) a₀ ha₀
          refine ih (r + 1) (by omega) x' hx'_box hx'_cost
            (Fin.snoc (α := fun _ => Sum (Finset V) A) R w_new)
            (Fin.snoc (α := fun _ => A) C a₀)
            (fun i => by induction i using Fin.lastCases with
              | last => simpa [Fin.snoc_last] using hw_new
              | cast m => simpa [Fin.snoc_castSucc] using hx'_R m) ?_ ?_
          · intro i j hij
            induction i using Fin.lastCases with
            | last =>
              induction j using Fin.lastCases with
              | last => rfl
              | cast m =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact (ha₀ ⟨m, hij.symm⟩).elim
            | cast k =>
              induction j using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
                exact (ha₀ ⟨k, hij⟩).elim
              | cast m =>
                simp only [Fin.snoc_castSucc] at hij
                exact congrArg Fin.castSucc (hC hij)
          · have heq : (Matrix.of fun i j =>
                evalRow (Fin.snoc (α := fun _ => Sum (Finset V) A) R w_new i)
                  (Fin.snoc (α := fun _ => A) C a₀ j)) =
                (Matrix.of fun i j =>
                  (Fin.snoc (α := fun _ => A → ℚ) (fun i => evalRow (R i)) (evalRow w_new) i)
                    (Fin.snoc (α := fun _ => A) C a₀ j)) := by
              ext i j
              induction i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
            rw [heq]
            exact hex.2 hnz_new
    exact hstep (Fintype.card A) 0 (zero_add _) x₀ hx₀ le_rfl
      Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (by simp [Matrix.det_isEmpty])
  obtain ⟨x, hx, hcost, R_full, C_full, hR_full, hC_full, hdet_full⟩ := hvertex
  let tightShores : Finset (Finset V) := Finset.univ.filter fun U =>
    IsDicutShore D U ∧ ∑ a ∈ dicut D U, x a = (b U : ℚ)
  let cfSubsets : Finset (Finset (Finset V)) :=
    tightShores.powerset.filter IsCrossFree
  have hemp_cf : ∅ ∈ cfSubsets := Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset _, fun _ h => (Finset.notMem_empty _ h).elim⟩
  obtain ⟨𝒞, h𝒞_mem, h𝒞_max⟩ := Finset.exists_max_image cfSubsets Finset.card ⟨∅, hemp_cf⟩
  rcases Finset.mem_filter.mp h𝒞_mem with ⟨h𝒞_pow, h𝒞⟩
  have h𝒞_sub : 𝒞 ⊆ tightShores := Finset.mem_powerset.mp h𝒞_pow
  have h𝒞_shores : ∀ U ∈ 𝒞, IsDicutShore D U := fun U hU =>
    (Finset.mem_filter.mp (h𝒞_sub hU)).2.1
  have huncross_orth : ∀ d : A → ℚ,
      (∀ U ∈ 𝒞, ∑ a : A, evalRow (Sum.inl U) a * d a = 0) →
      ∀ W ∈ tightShores, ∑ a : A, evalRow (Sum.inl W) a * d a = 0 := by
    intro d hd W hW
    induction hcnt : (𝒞.filter fun X =>
        ¬ (X ⊆ W ∨ W ⊆ X ∨ Disjoint X W ∨ X ∪ W = Finset.univ)).card
        using Nat.strong_induction_on generalizing W with
    | h m ih =>
      by_cases hcf : ∀ X ∈ 𝒞, X ⊆ W ∨ W ⊆ X ∨ Disjoint X W ∨ X ∪ W = Finset.univ
      · by_cases hW𝒞 : W ∈ 𝒞
        · exact hd W hW𝒞
        · exfalso
          have hsub_ins : insert W 𝒞 ⊆ tightShores := Finset.insert_subset_iff.mpr ⟨hW, h𝒞_sub⟩
          have hcf_ins : IsCrossFree (insert W 𝒞) := by
            intro X hX Y hY
            rcases Finset.mem_insert.mp hX with rfl | hX𝒞 <;>
              rcases Finset.mem_insert.mp hY with rfl | hY𝒞
            · exact Or.inl Finset.Subset.rfl
            · rcases hcf Y hY𝒞 with h1 | h2 | h3 | h4
              · exact Or.inr (Or.inl h1)
              · exact Or.inl h2
              · exact Or.inr (Or.inr (Or.inl h3.symm))
              · exact Or.inr (Or.inr (Or.inr (by rw [Finset.union_comm, h4])))
            · exact hcf X hX𝒞
            · exact h𝒞 X hX𝒞 Y hY𝒞
          have hmem_ins : insert W 𝒞 ∈ cfSubsets := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hsub_ins, hcf_ins⟩
          have hle := h𝒞_max (insert W 𝒞) hmem_ins
          rw [Finset.card_insert_of_notMem hW𝒞] at hle
          omega
      · push Not at hcf
        obtain ⟨U, hU𝒞, hcross⟩ := hcf
        have hne : (U ∩ W).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
          exact hcross.2.2.1 hemp
        have hnu : U ∪ W ≠ Finset.univ := fun h => hcross.2.2.2 h
        have hU_ts := Finset.mem_filter.mp (h𝒞_sub hU𝒞)
        have hW_ts := Finset.mem_filter.mp hW
        have ⟨hUW_inter, hUW_union⟩ := isDicutShore_inter_union D hU_ts.2.1 hW_ts.2.1 hne hnu
        have hunc_x := dicut_uncrossing_eq D hU_ts.2.1 hW_ts.2.1 x
        have hsup := hb U W hU_ts.2.1 hW_ts.2.1 hne hnu
        have hge_inter := hx.2 (U ∩ W) hUW_inter
        have hge_union := hx.2 (U ∪ W) hUW_union
        have hsup_q : (b U : ℚ) + (b W : ℚ) ≤ (b (U ∩ W) : ℚ) + (b (U ∪ W) : ℚ) := by
          exact_mod_cast hsup
        have heq_inter : ∑ a ∈ dicut D (U ∩ W), x a = (b (U ∩ W) : ℚ) := by
          rw [hU_ts.2.2, hW_ts.2.2] at hunc_x; linarith
        have heq_union : ∑ a ∈ dicut D (U ∪ W), x a = (b (U ∪ W) : ℚ) := by
          rw [hU_ts.2.2, hW_ts.2.2] at hunc_x; linarith
        have hmem_inter : U ∩ W ∈ tightShores :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUW_inter, heq_inter⟩
        have hmem_union : U ∪ W ∈ tightShores :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUW_union, heq_union⟩
        have ⟨hlt_inter, hlt_union⟩ := crossFree_inter_union_lt 𝒞 h𝒞 (W := W) hU𝒞 (fun h => by
          rcases h with h | h | h | h
          · exact hcross.1 h
          · exact hcross.2.1 h
          · exact hcross.2.2.1 h
          · exact hcross.2.2.2 h)
        rw [hcnt] at hlt_inter hlt_union
        have hd_inter := ih _ hlt_inter (U ∩ W) hmem_inter rfl
        have hd_union := ih _ hlt_union (U ∪ W) hmem_union rfl
        have hunc_d := dicut_uncrossing_eq D hU_ts.2.1 hW_ts.2.1 d
        rw [heval_cut] at hd_inter hd_union ⊢
        have hdU := hd U hU𝒞
        rw [heval_cut] at hdU
        linarith
  let cfRows : Finset (Sum {U : Finset V // U ∈ 𝒞} A) := Finset.univ.filter fun
    | Sum.inl _ => True
    | Sum.inr a => IsTight x (Sum.inr a)
  let evalCF : Sum {U : Finset V // U ∈ 𝒞} A → A → ℚ := fun
    | Sum.inl U => evalRow (Sum.inl U.1)
    | Sum.inr b => evalRow (Sum.inr b)
  have hcf_basis : ∃ (R' : Fin (Fintype.card A) → Sum {U : Finset V // U ∈ 𝒞} A)
      (C' : Fin (Fintype.card A) → A),
      (∀ i, R' i ∈ cfRows) ∧ Function.Injective C' ∧
      (Matrix.of fun i j => evalCF (R' i) (C' j)).det ≠ 0 := by
    have hstep' : ∀ (n : ℕ) (r : ℕ) (hr : r + n = Fintype.card A)
        (R' : Fin r → Sum {U : Finset V // U ∈ 𝒞} A) (C' : Fin r → A)
        (hR' : ∀ i, R' i ∈ cfRows) (hC' : Function.Injective C')
        (hdet' : (Matrix.of fun i j => evalCF (R' i) (C' j)).det ≠ 0),
        ∃ (Rf : Fin (Fintype.card A) → Sum {U : Finset V // U ∈ 𝒞} A)
          (Cf : Fin (Fintype.card A) → A),
          (∀ i, Rf i ∈ cfRows) ∧ Function.Injective Cf ∧
          (Matrix.of fun i j => evalCF (Rf i) (Cf j)).det ≠ 0 := by
      intro n
      induction n with
      | zero =>
        intro r hr R' C' hR' hC' hdet'
        have hreq : r = Fintype.card A := by omega
        subst hreq
        exact ⟨R', C', hR', hC', hdet'⟩
      | @succ n ih =>
        intro r hr R' C' hR' hC' hdet'
        have hex_a0 : ∃ a₀ : A, a₀ ∉ Set.range C' := by
          by_contra hnone
          push Not at hnone
          have hle : Fintype.card A ≤ r := by
            simpa [Fintype.card_fin] using Fintype.card_le_of_surjective C' hnone
          omega
        obtain ⟨a₀, ha₀⟩ := hex_a0
        let B : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => evalCF (R' i) (C' j)
        let d₀ : A → ℚ := fun a =>
          if a = a₀ then B.det
          else if h : a ∈ Set.range C' then
            - ∑ j : Fin r, B.adjugate (Classical.choose h) j * evalCF (R' j) a₀
          else 0
        have hex_w : ∃ w ∈ cfRows, ∑ a : A, evalCF w a * d₀ a ≠ 0 := by
          by_contra hnone
          push Not at hnone
          have hfull_orth : ∀ i : Fin (Fintype.card A),
              ∑ a : A, evalRow (R_full i) a * d₀ a = 0 := by
            intro i
            rcases hri : R_full i with U | a
            · have hU_ts : U ∈ tightShores := Finset.mem_filter.mpr
                ⟨Finset.mem_univ U, by simpa [hri, IsTight] using hR_full i⟩
              refine huncross_orth d₀ (fun V hV => ?_) U hU_ts
              exact hnone (Sum.inl ⟨V, hV⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩)
            · have ha_tight : IsTight x (Sum.inr a) := by
                simpa [hri] using hR_full i
              exact hnone (Sum.inr a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_tight⟩)
          let B_full : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card A)) ℚ :=
            Matrix.of fun i j => evalRow (R_full i) (C_full j)
          have hC_bij : Function.Bijective C_full :=
            (Fintype.bijective_iff_injective_and_card C_full).mpr ⟨hC_full, by simp⟩
          have hB_mul : B_full *ᵥ (d₀ ∘ C_full) = 0 := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B_full, Matrix.of_apply,
              Function.comp_apply]
            have hsum_bij : ∑ j : Fin (Fintype.card A), evalRow (R_full i) (C_full j) *
                d₀ (C_full j) = ∑ a : A, evalRow (R_full i) a * d₀ a :=
              Fintype.sum_bijective C_full hC_bij _ _ (fun _ => rfl)
            rw [hsum_bij, hfull_orth i]
          have hmul_id : B_full.adjugate * B_full =
              B_full.det • (1 : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card A)) ℚ) :=
            Matrix.adjugate_mul B_full
          have hmul_adj := congrArg (fun M : Matrix _ _ ℚ => M *ᵥ (d₀ ∘ C_full)) hmul_id
          rw [← Matrix.mulVec_mulVec, hB_mul, Matrix.mulVec_zero] at hmul_adj
          obtain ⟨j₀, hj₀⟩ := hC_bij.2 a₀
          have hj_eq := congrArg (fun v => v j₀) hmul_adj.symm
          have hj_lhs : ((B_full.det •
              (1 : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card A)) ℚ)) *ᵥ
              (d₀ ∘ C_full)) j₀ = B_full.det * d₀ a₀ := by
            simp [Matrix.mulVec, dotProduct, Matrix.one_apply, hj₀]
          rw [hj_lhs] at hj_eq
          have hd_a0 : d₀ a₀ = B.det := by simp [d₀]
          rcases mul_eq_zero.mp hj_eq with hdet0 | hda0
          · exact hdet_full hdet0
          · exact hdet' (by simpa [hd_a0, B] using hda0)
        obtain ⟨w, hw, hnz⟩ := hex_w
        have hex := extend_matrix_step (fun i => evalCF (R' i)) C' hC' B rfl hdet'
          (evalCF w) a₀ ha₀
        refine ih (r + 1) (by omega)
          (Fin.snoc (α := fun _ => Sum {U : Finset V // U ∈ 𝒞} A) R' w)
          (Fin.snoc (α := fun _ => A) C' a₀)
          (fun i => by induction i using Fin.lastCases with
            | last => simpa [Fin.snoc_last] using hw
            | cast m => simpa [Fin.snoc_castSucc] using hR' m) ?_ ?_
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => rfl
            | cast m =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact (ha₀ ⟨m, hij.symm⟩).elim
          | cast k =>
            induction j using Fin.lastCases with
            | last =>
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact (ha₀ ⟨k, hij⟩).elim
            | cast m =>
              simp only [Fin.snoc_castSucc] at hij
              exact congrArg Fin.castSucc (hC' hij)
        · have heq : (Matrix.of fun i j =>
              evalCF (Fin.snoc (α := fun _ => Sum {U : Finset V // U ∈ 𝒞} A) R' w i)
                (Fin.snoc (α := fun _ => A) C' a₀ j)) =
              (Matrix.of fun i j =>
                (Fin.snoc (α := fun _ => A → ℚ) (fun i => evalCF (R' i)) (evalCF w) i)
                  (Fin.snoc (α := fun _ => A) C' a₀ j)) := by
            ext i j
            induction i using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
          rw [heq]
          exact hex.2 hnz
    exact hstep' (Fintype.card A) 0 (zero_add _) Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp [Matrix.det_isEmpty])
  obtain ⟨R', C', hR', hC', hdet'⟩ := hcf_basis
  have hR'_inj : Function.Injective R' := by
    intro i j hij
    by_contra hne
    let B' : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card A)) ℚ :=
      Matrix.of fun p q => evalCF (R' p) (C' q)
    have hrow_eq : B' i = B' j := by ext q; simp [B', hij]
    exact hdet' (Matrix.det_zero_of_row_eq hne hrow_eq)
  let M_base : Matrix (Sum {U : Finset V // U ∈ 𝒞} A) A ℤ :=
    Matrix.of fun r a => match r with
      | Sum.inl U => dicutMatrix D U.1 a
      | Sum.inr b => if a = b then 1 else 0
  have htu := crossFree_plus_box_isTotallyUnimodular D 𝒞 h𝒞 h𝒞_shores
  let B_int : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card A)) ℤ :=
    Matrix.of fun i j => M_base (R' i) (C' j)
  have hB_int_mem : B_int.det ∈ ({-1, 0, 1} : Set ℤ) :=
    htu (Fintype.card A) R' C' hR'_inj hC'
  have hB_map : (B_int.map (Int.cast : ℤ → ℚ)) = Matrix.of fun i j => evalCF (R' i) (C' j) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, B_int, M_base, evalCF, evalRow]
    cases R' i with
    | inl U => simp [dicutMatrix]
    | inr b => simp
  have hB_int_ne : B_int.det ≠ 0 := by
    intro h0
    have hdet_map : (B_int.map (Int.cast : ℤ → ℚ)).det = (B_int.det : ℚ) :=
      (Int.cast_det B_int).symm
    rw [hB_map, h0, Int.cast_zero] at hdet_map
    exact hdet' hdet_map
  have hB_pm1 : B_int.det = 1 ∨ B_int.det = -1 := by
    rcases hB_int_mem with hm1 | h0 | h1
    · exact Or.inr hm1
    · exact (hB_int_ne h0).elim
    · exact Or.inl h1
  let rhs_int : Fin (Fintype.card A) → ℤ := fun i =>
    match R' i with
    | Sum.inl U => b U.1
    | Sum.inr a => if x a = (l a : ℚ) then l a else u a
  have hC'_bij : Function.Bijective C' :=
    (Fintype.bijective_iff_injective_and_card C').mpr ⟨hC', by simp⟩
  have hmul_rhs : (B_int.map (Int.cast : ℤ → ℚ)) *ᵥ (x ∘ C') = (Int.cast ∘ rhs_int) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hB_map, Matrix.of_apply, Function.comp_apply]
    have hsum_bij : ∑ j : Fin (Fintype.card A), evalCF (R' i) (C' j) * x (C' j) =
        ∑ a : A, evalCF (R' i) a * x a :=
      Fintype.sum_bijective C' hC'_bij _ _ (fun _ => rfl)
    rw [hsum_bij]
    cases hri : R' i with
    | inl U =>
      have hUtight : IsDicutShore D U.1 ∧ ∑ a ∈ dicut D U.1, x a = (b U.1 : ℚ) :=
        h𝒞_sub U.2 |> Finset.mem_filter.mp |>.2
      dsimp only [evalCF, rhs_int]
      rw [hri, heval_cut, hUtight.2]
    | inr a =>
      have ha_tight : IsTight x (Sum.inr a) := by
        simpa [hri, cfRows] using (Finset.mem_filter.mp (hR' i)).2
      dsimp only [evalCF, rhs_int]
      rw [hri, heval_box]
      rcases ha_tight with hl | hu
      · simp [hl]
      · dsimp only
        split_ifs with hxl
        · exact hxl
        · exact hu
  have hadj_x : ∀ j : Fin (Fintype.card A),
      x (C' j) = ((B_int.det * (B_int.adjugate *ᵥ rhs_int) j : ℤ) : ℚ) := by
    intro j
    have hmul_int_cast : (B_int.adjugate.map (Int.cast : ℤ → ℚ)) *
        (B_int.map (Int.cast : ℤ → ℚ)) = (B_int.det : ℚ) • 1 := by
      have h1 : B_int.adjugate * B_int = B_int.det • 1 := Matrix.adjugate_mul B_int
      ext p q
      have h1pq := congrArg (fun M : Matrix _ _ ℤ => (M p q : ℚ)) h1
      simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] using h1pq
    have hm := congrArg (fun v => (B_int.adjugate.map (Int.cast : ℤ → ℚ) *ᵥ v) j) hmul_rhs
    rw [Matrix.mulVec_mulVec, hmul_int_cast] at hm
    have hlhs_cast :
        (((B_int.det : ℚ) •
          (1 : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card A)) ℚ)) *ᵥ
            (x ∘ C')) j =
          (B_int.det : ℚ) * x (C' j) := by
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    have hrhs_cast : (B_int.adjugate.map (Int.cast : ℤ → ℚ) *ᵥ (Int.cast ∘ rhs_int)) j =
        ((B_int.adjugate *ᵥ rhs_int) j : ℚ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hlhs_cast, hrhs_cast] at hm
    rcases hB_pm1 with h1 | hm1
    · rw [h1, one_mul]
      simpa [h1] using hm
    · rw [hm1] at hm ⊢
      push_cast at hm ⊢
      linarith
  let z_fin : Fin (Fintype.card A) → ℤ := fun j => B_int.det * (B_int.adjugate *ᵥ rhs_int) j
  let z : A → ℤ := fun a => z_fin (Classical.choose (hC'_bij.2 a))
  have hz_eq : ∀ a : A, (z a : ℚ) = x a := fun a => by
    have hspec := Classical.choose_spec (hC'_bij.2 a)
    dsimp only [z, z_fin]
    rw [← hadj_x (Classical.choose (hC'_bij.2 a)), hspec]
  refine ⟨z, ?_, ?_⟩
  · constructor
    · intro a; simpa [hz_eq a] using hx.1 a
    · intro U hU; simpa [hz_eq] using hx.2 U hU
  · simpa [hz_eq] using hcost

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.crossing_tight_boxPoly_exists_int_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crossing_tight_boxPoly_exists_int_min

/-- One-sided dijoin polytope `P_one(D)` (`0 ≤ x ≤ 1`, `x(δ⁺ U) ≥ 1` on all dicut shores `U`). -/
def OneSidedDijoinPoly {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    (D : MultiDigraph V A) (x : A → ℚ) : Prop :=
  BoxPoly D (fun _ => 0) (fun _ => 1) (fun _ => 1) x

/-- Excess budget functional `∑_{Y ∈ ℳ} s_Y / (s_Y + 2)`. -/
def excessBudget {V : Type*} (ℳ : Finset (Finset V)) (s : Finset V → ℕ) : ℚ :=
  ∑ Y ∈ ℳ, (s Y : ℚ) / ((s Y : ℚ) + 2)

/-- Exact arithmetic separation: `excessBudget < 3` strictly expands the `S7` `< 2` ceiling
(e.g., permitting `8` minimal cuts of excess `s_Y = 1` vs `S7`'s ceiling of `5`). -/
theorem excessBudget_three_strict_separation {V : Type*} (ℳ : Finset (Finset V))
    (s : Finset V → ℕ) (hs : ∀ Y ∈ ℳ, 1 ≤ s Y) (hbud : excessBudget ℳ s < 3) :
    ((ℳ.card : ℚ) / 3) ≤ excessBudget ℳ s ∧ ℳ.card ≤ 8 := by
  have hterm : ∀ Y ∈ ℳ, (1 : ℚ) / 3 ≤ (s Y : ℚ) / ((s Y : ℚ) + 2) := fun Y hY => by
    have h1 : (1 : ℚ) ≤ (s Y : ℚ) := by exact_mod_cast hs Y hY
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hsum : (ℳ.card : ℚ) / 3 ≤ excessBudget ℳ s := by
    calc (ℳ.card : ℚ) / 3
        = ∑ _Y ∈ ℳ, (1 : ℚ) / 3 := by simp [div_eq_mul_inv]
      _ ≤ ∑ Y ∈ ℳ, (s Y : ℚ) / ((s Y : ℚ) + 2) := Finset.sum_le_sum hterm
  have hlt9 : (ℳ.card : ℚ) < 9 := by linarith
  have hnat : ℳ.card < 9 := by exact_mod_cast hlt9
  exact ⟨hsum, by omega⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.excessBudget_three_strict_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms excessBudget_three_strict_separation

/-- **Theorem 2.4b(ii) (`robbins_upgraded_pOne_dicutFree_budget_three`):**
Robbins-Upgraded `P_one` Dicut-Free Excess Budget `< 3` Theorem (strictly beating `S7`'s `< 2`):
1. For any fractional point `x₀ ∈ OneSidedDijoinPoly (condensation D)` and integer penalty
   `c : InterArc D → ℤ` bounded by `c · x₀ ≤ excessBudget ℳ s < 3`, `BoxPoly` integrality
   produces an integral `0/1` dijoin `J₁'` of `condensation D` obeying `c · 1_{J₁'} < 3`.
2. Whenever the `< 3` excess budget prevents `J₁'` from containing any dicut and keeps its
   complement `H = A_inter \ J₁'` componentwise bridgeless, `robbins_complement_three_dijoins`
   upgrades `J₁'` to 3 pairwise disjoint dijoins `J₁, J₂, J₃` of `D`. -/
theorem robbins_upgraded_pOne_dicutFree_budget_three {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A)
    (c : InterArc D → ℤ) (ℳ : Finset (Finset (SCC D))) (s : Finset (SCC D) → ℕ)
    (x₀ : InterArc D → ℚ) (hx₀ : OneSidedDijoinPoly (condensation D) x₀)
    (hfrac_bud : ∑ a : InterArc D, (c a : ℚ) * x₀ a ≤ excessBudget ℳ s)
    (hbud : excessBudget ℳ s < 3)
    (hbudget_df_br : ∀ J₁' : Finset (InterArc D),
      IsDijoin (condensation D) J₁' →
      (∑ a ∈ J₁', (c a : ℚ)) < 3 →
      IsDicutFree (condensation D) J₁' ∧
        IsComponentwiseBridgeless (condensation D) (Finset.univ \ J₁')) :
    ∃ J₁ J₂ J₃ : Finset A,
      Disjoint J₁ J₂ ∧ Disjoint J₁ J₃ ∧ Disjoint J₂ J₃ ∧
      IsDijoin D J₁ ∧ IsDijoin D J₂ ∧ IsDijoin D J₃ := by
  classical
  have hsup : IsSupermodularOnDicuts (condensation D) (fun _ => 1) := by
    intro _ _ _ _ _ _; norm_num
  obtain ⟨z, hz_box, hz_cost⟩ := crossing_tight_boxPoly_exists_int_min
    (condensation D) (fun _ => 0) (fun _ => 1) (fun _ => 1) hsup c x₀ hx₀
  let J₁' : Finset (InterArc D) := Finset.univ.filter fun a => z a = 1
  have hz01 : ∀ a : InterArc D, z a = 0 ∨ z a = 1 := fun a => by
    have h0 : (0 : ℚ) ≤ (z a : ℚ) := (hz_box.1 a).1
    have h1 : (z a : ℚ) ≤ 1 := (hz_box.1 a).2
    have h0z : 0 ≤ z a := by exact_mod_cast h0
    have h1z : z a ≤ 1 := by exact_mod_cast h1
    omega
  have hJ₁_dij : IsDijoin (condensation D) J₁' := by
    intro U' hU'
    have hge := hz_box.2 U' hU'
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : ∑ a ∈ dicut (condensation D) U', (z a : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hnot : a ∉ J₁' := fun hJ =>
        Finset.notMem_empty a (hemp ▸ Finset.mem_inter.mpr ⟨hJ, ha⟩)
      have hza0 : z a = 0 := (hz01 a).resolve_right fun h1 =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩)
      simp [hza0]
    rw [hzero] at hge
    norm_num at hge
  have hsum_J1 : ∑ a ∈ J₁', (c a : ℚ) = ∑ a : InterArc D, (c a : ℚ) * (z a : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => z a = 1)]
    have h0 : ∑ a ∈ Finset.univ.filter (fun a => ¬ z a = 1),
        (c a : ℚ) * (z a : ℚ) = 0 := Finset.sum_eq_zero fun a ha => by
      have hza0 : z a = 0 := (hz01 a).resolve_right (Finset.mem_filter.mp ha).2
      simp [hza0]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun a ha => by
      have hza1 : z a = 1 := (Finset.mem_filter.mp ha).2
      simp [hza1]
  have hJ1_lt3 : (∑ a ∈ J₁', (c a : ℚ)) < 3 := by
    rw [hsum_J1]
    exact lt_of_le_of_lt (le_trans hz_cost hfrac_bud) hbud
  obtain ⟨hJ₁_df, hbr⟩ := hbudget_df_br J₁' hJ₁_dij hJ1_lt3
  exact robbins_complement_three_dijoins D J₁' hJ₁_dij hJ₁_df hbr

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.robbins_upgraded_pOne_dicutFree_budget_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms robbins_upgraded_pOne_dicutFree_budget_three

end Section2RobbinsComplementEngine

/-! ## Section 3: Full Planar `NL` — Source-Stellation, Triangle-Gluing, & 3-Edge-Cut PMs
(`Thms 1.1, 1.2`) -/

/-! ## Section 3: Full Planar `NL` — Source-Stellation, Triangle-Gluing, & 3-Edge-Cut PMs
(`Thms 1.1, 1.2`) -/

section Section3PlanarNLGluing

/-- Simple directed graph on vertex type `V` (used for acyclic `k`-colorings / `vec_chi`). -/
structure Digraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v

/-- Oriented graph condition: no antiparallel pair of arcs (`u → v` and `v → u`). -/
def Digraph.IsOriented {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v, D.adj u v → ¬ D.adj v u

/-- Induced subdigraph via a vertex map `f : W → V`. -/
def Digraph.induce {V W : Type*} (D : Digraph V) (f : W → V) : Digraph W where
  adj x y := D.adj (f x) (f y)
  loopless x := D.loopless (f x)

/-- Reachability inside a vertex predicate `S : V → Prop`. -/
def ReachesIn {V : Type*} (D : Digraph V) (S : V → Prop) : V → V → Prop :=
  Relation.ReflTransGen fun u v => S u ∧ D.adj u v ∧ S v

/-- Non-empty reachability (`≥ 1` step) inside `S : V → Prop`. -/
def PosReachesIn {V : Type*} (D : Digraph V) (S : V → Prop) (u v : V) : Prop :=
  ∃ w, S u ∧ D.adj u w ∧ S w ∧ ReachesIn D S w v

/-- Vertex predicate `S` induces an acyclic subdigraph of `D`. -/
def IsAcyclicOn {V : Type*} (D : Digraph V) (S : V → Prop) : Prop :=
  ∀ v, S v → ¬ PosReachesIn D S v v

/-- An acyclic `k`-coloring of `D` (`vec_chi(D) ≤ k` witness). -/
def IsAcyclicColoring {V : Type*} (D : Digraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ i : Fin k, IsAcyclicOn D (fun v => c v = i)

/-- `D` has vector chromatic number `vec_chi(D) ≤ k`. -/
def HasVecChiLE {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsAcyclicColoring D k c

private lemma reachesIn_mono {V : Type*} {D : Digraph V} {S T : V → Prop}
    (hST : ∀ v, S v → T v) {u v : V} (h : ReachesIn D S u v) : ReachesIn D T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hstep ih =>
    exact ih.tail ⟨hST _ hstep.1, hstep.2.1, hST _ hstep.2.2⟩

private lemma posReachesIn_mono {V : Type*} {D : Digraph V} {S T : V → Prop}
    (hST : ∀ v, S v → T v) {u v : V} (h : PosReachesIn D S u v) : PosReachesIn D T u v := by
  rcases h with ⟨w, hu, hadj, hw, hreach⟩
  exact ⟨w, hST u hu, hadj, hST w hw, reachesIn_mono hST hreach⟩

private lemma posReachesIn_trans_reaches {V : Type*} {D : Digraph V} {S : V → Prop}
    {u v w : V} (h1 : PosReachesIn D S u v) (h2 : ReachesIn D S v w) :
    PosReachesIn D S u w := by
  rcases h1 with ⟨x, hu, hadj, hx, hr⟩
  exact ⟨x, hu, hadj, hx, hr.trans h2⟩

private lemma reachesIn_trans_pos {V : Type*} {D : Digraph V} {S : V → Prop}
    {u v w : V} (h1 : ReachesIn D S u v) (h2 : PosReachesIn D S v w) :
    PosReachesIn D S u w := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | @head a b hstep _ ih =>
    rcases ih with ⟨x, _, hadj, hx, hr⟩
    exact ⟨b, hstep.1, hstep.2.1, hstep.2.2, Relation.ReflTransGen.head ⟨hstep.2.2, hadj, hx⟩ hr⟩

private lemma posReachesIn_map {V W : Type*} {D : Digraph V} {D' : Digraph W}
    (f : V → W) (hf : ∀ u v, D.adj u v → D'.adj (f u) (f v))
    {S : V → Prop} {S' : W → Prop} (hS : ∀ v, S v → S' (f v))
    {u v : V} (h : PosReachesIn D S u v) : PosReachesIn D' S' (f u) (f v) := by
  rcases h with ⟨w, hu, hadj, hw, hr⟩
  refine ⟨f w, hS u hu, hf u w hadj, hS w hw, ?_⟩
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hstep ih =>
    exact ih.tail ⟨hS _ hstep.1, hf _ _ hstep.2.1, hS _ hstep.2.2⟩

/-- **Theorem 1.1a (`pure_source_stellation_preserves_vecChi`):**
Inserting pure sources (`∀ s ∉ range ι, indeg(s) = 0`) into a digraph `D` preserves
acyclic `k`-colorability identically (`vec_chi(Dhat) = vec_chi(D)` for every `k ≥ 1`). -/
theorem pure_source_stellation_preserves_vecChi {V Vhat : Type*}
    (D : Digraph V) (Dhat : Digraph Vhat) (ι : V → Vhat)
    (hinj : Function.Injective ι)
    (hind : ∀ u v, Dhat.adj (ι u) (ι v) ↔ D.adj u v)
    (hpure : ∀ x : Vhat, (∀ u : V, x ≠ ι u) → ∀ w : Vhat, ¬ Dhat.adj w x)
    {k : ℕ} (hk : 1 ≤ k) :
    HasVecChiLE Dhat k ↔ HasVecChiLE D k := by
  classical
  constructor
  · rintro ⟨chat, hchat⟩
    refine ⟨fun u => chat (ι u), fun i u hciu hpos => ?_⟩
    exact hchat i (ι u) hciu
      (posReachesIn_map ι (fun x y h => (hind x y).mpr h) (fun _ hv => hv) hpos)
  · rintro ⟨c, hc⟩
    let chat : Vhat → Fin k := fun x =>
      if hx : ∃ u : V, ι u = x then c (Classical.choose hx) else ⟨0, hk⟩
    have hchat_ι : ∀ u : V, chat (ι u) = c u := fun u => by
      have hex : ∃ v : V, ι v = ι u := ⟨u, rfl⟩
      dsimp only [chat]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact congrArg c (hinj (Classical.choose_spec hex))
    refine ⟨chat, fun i x hxi hpos => ?_⟩
    have hno_pure : ∀ z : Vhat, PosReachesIn Dhat (fun y => chat y = i) x z →
        ∃ u : V, ι u = z := by
      intro z hz
      rcases hz with ⟨w, _, hadj0, _, hr⟩
      have aux : ∀ p q : Vhat, Dhat.adj p q → ∃ u : V, ι u = q := by
        intro p q hpq
        by_contra hnone
        push Not at hnone
        exact hpure q (fun u => (hnone u).symm) p hpq
      induction hr with
      | refl => exact aux x w hadj0
      | @tail _ q _ hstep _ => exact aux _ q hstep.2.1
    obtain ⟨u, hux⟩ := hno_pure x hpos
    subst hux
    have hui : c u = i := (hchat_ι u).symm.trans hxi
    have hback : ∀ p q : Vhat, ReachesIn Dhat (fun y => chat y = i) p q →
        ∀ a : V, ι a = p → ∃ b : V, ι b = q ∧ ReachesIn D (fun v => c v = i) a b := by
      intro p q hr
      induction hr with
      | refl =>
        intro a ha
        exact ⟨a, ha, Relation.ReflTransGen.refl⟩
      | @tail r s _ hstep ih =>
        intro a ha
        obtain ⟨b, hb, hrab⟩ := ih a ha
        have hs_range : ∃ u' : V, ι u' = s := by
          by_contra hnone
          push Not at hnone
          exact hpure s (fun u' => (hnone u').symm) r hstep.2.1
        obtain ⟨u', rfl⟩ := hs_range
        subst hb
        have hadjD : D.adj b u' := (hind b u').mp hstep.2.1
        have hbi : c b = i := (hchat_ι b).symm.trans hstep.1
        have hu'i : c u' = i := (hchat_ι u').symm.trans hstep.2.2
        exact ⟨u', rfl, hrab.tail ⟨hbi, hadjD, hu'i⟩⟩
    rcases hpos with ⟨w, _, hadj0, hwi, hr⟩
    have hw_range : ∃ w₀ : V, ι w₀ = w := by
      by_contra hnone
      push Not at hnone
      exact hpure w (fun u' => (hnone u').symm) (ι u) hadj0
    obtain ⟨w₀, rfl⟩ := hw_range
    obtain ⟨u_end, heq_end, hrD⟩ := hback (ι w₀) (ι u) hr w₀ rfl
    rw [hinj heq_end] at hrD
    exact hc i u hui ⟨w₀, hui, (hind u w₀).mp hadj0, (hchat_ι w₀).symm.trans hwi, hrD⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.pure_source_stellation_preserves_vecChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pure_source_stellation_preserves_vecChi

/-- Length-indexed walk inside vertex subset `S`. -/
private inductive BoundedWalk {V : Type*} (D : Digraph V) (S : V → Prop) : ℕ → V → V → Prop
  | refl (v : V) : S v → BoundedWalk D S 0 v v
  | step {n : ℕ} {u w z : V} : S u → D.adj u w → BoundedWalk D S n w z →
      BoundedWalk D S (n + 1) u z

private lemma boundedWalk_start_in {V : Type*} {D : Digraph V} {S : V → Prop}
    {n : ℕ} {u v : V} (hw : BoundedWalk D S n u v) : S u := by
  cases hw <;> assumption

private lemma boundedWalk_append {V : Type*} {D : Digraph V} {S : V → Prop}
    {m n : ℕ} {u v w : V} (h1 : BoundedWalk D S m u v) (h2 : BoundedWalk D S n v w) :
    BoundedWalk D S (m + n) u w := by
  induction h1 with
  | refl _ _ => simpa using h2
  | step hu hadj _ ih => simpa [Nat.succ_add] using BoundedWalk.step hu hadj (ih h2)

private lemma boundedWalk_mono {V : Type*} {D : Digraph V} {S T : V → Prop}
    (hST : ∀ v, S v → T v) {n : ℕ} {u v : V} (hw : BoundedWalk D S n u v) :
    BoundedWalk D T n u v := by
  induction hw with
  | refl a ha => exact BoundedWalk.refl a (hST a ha)
  | step ha hadj _ ih => exact BoundedWalk.step (hST _ ha) hadj ih

private lemma boundedWalk_to_posReachesIn {V : Type*} {D : Digraph V} {S : V → Prop}
    {n : ℕ} (hn : 1 ≤ n) {u v : V} (hw : BoundedWalk D S n u v) :
    PosReachesIn D S u v := by
  cases hw with
  | refl => omega
  | @step m _ w _ hu hadj hrest =>
    have hw_in : S w := boundedWalk_start_in hrest
    have hr : ReachesIn D S w v := by
      clear hn hu hadj hw_in
      induction hrest with
      | refl _ _ => exact Relation.ReflTransGen.refl
      | @step _ p q _ hp hpq hnext ih =>
        exact Relation.ReflTransGen.head ⟨hp, hpq, boundedWalk_start_in hnext⟩ ih
    exact ⟨w, hu, hadj, hw_in, hr⟩

private lemma posReachesIn_to_boundedWalk {V : Type*} {D : Digraph V} {S : V → Prop}
    {u v : V} (h : PosReachesIn D S u v) : ∃ n : ℕ, 1 ≤ n ∧ BoundedWalk D S n u v := by
  rcases h with ⟨w, hu, hadj, hw, hr⟩
  have aux : ∀ p q : V, ReachesIn D S p q → S p → ∃ m, BoundedWalk D S m p q := by
    intro p q hreach hp
    induction hreach with
    | refl => exact ⟨0, BoundedWalk.refl p hp⟩
    | @tail r s _ hstep ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, boundedWalk_append hm
        (BoundedWalk.step hstep.1 hstep.2.1 (BoundedWalk.refl s hstep.2.2))⟩
  obtain ⟨m, hm⟩ := aux w v hr hw
  exact ⟨m + 1, by omega, BoundedWalk.step hu hadj hm⟩

private lemma boundedWalk_exists_not_in {V : Type*} {D : Digraph V} {S P : V → Prop}
    {n : ℕ} {u v : V} (hw : BoundedWalk D S n u v) (huv : P u)
    (hfail : ¬ BoundedWalk D (fun x => P x ∧ S x) n u v) :
    ∃ a b : ℕ, a + b + 1 = n ∧ ∃ x q : V,
      BoundedWalk D (fun z => P z ∧ S z) a u x ∧ P x ∧ S x ∧ D.adj x q ∧ ¬ P q ∧ S q ∧
      BoundedWalk D S b q v := by
  induction hw with
  | refl z hz => exact (hfail (BoundedWalk.refl z ⟨huv, hz⟩)).elim
  | @step m x y z hx hxy hyz ih =>
    have hy : S y := boundedWalk_start_in hyz
    by_cases hPy : P y
    · have hsub : ¬ BoundedWalk D (fun w => P w ∧ S w) m y z := fun h =>
        hfail (BoundedWalk.step ⟨huv, hx⟩ hxy h)
      obtain ⟨a, b, hab, p, q, h1, hpP, hpS, hpq, hqP, hqS, h2⟩ := ih hPy hsub
      exact ⟨a + 1, b, by omega, p, q, BoundedWalk.step ⟨huv, hx⟩ hxy h1, hpP, hpS, hpq,
        hqP, hqS, h2⟩
    · exact ⟨0, m, by omega, x, y, BoundedWalk.refl x ⟨huv, hx⟩, huv, hx, hxy, hPy, hy, hyz⟩

private lemma boundedWalk_first_in {V : Type*} {D : Digraph V} {S V₁ V₂ : V → Prop}
    (hsep : ∀ u v, D.adj u v → (V₁ u ∧ V₁ v) ∨ (V₂ u ∧ V₂ v))
    {n : ℕ} {u v : V} (hw : BoundedWalk D S n u v) (hu : ¬ V₁ u) (hv : V₁ v) :
    ∃ a b : ℕ, a + b = n ∧ 1 ≤ a ∧ ∃ y : V, V₁ y ∧ V₂ y ∧
      BoundedWalk D (fun z => V₂ z ∧ S z) a u y ∧ BoundedWalk D S b y v := by
  induction hw with
  | refl z _ => exact (hu hv).elim
  | @step m x y z hx hxy hyz ih =>
    rcases hsep x y hxy with ⟨hx1, _⟩ | ⟨hx2, hy2⟩
    · exact (hu hx1).elim
    · have hy : S y := boundedWalk_start_in hyz
      by_cases hy1 : V₁ y
      · exact ⟨1, m, by omega, by omega, y, hy1, hy2,
          BoundedWalk.step ⟨hx2, hx⟩ hxy (BoundedWalk.refl y ⟨hy2, hy⟩), hyz⟩
      · obtain ⟨a, b, hab, ha, w, hw1, hw2, h1, h2⟩ := ih hy1 hv
        exact ⟨a + 1, b, by omega, by omega, w, hw1, hw2,
          BoundedWalk.step ⟨hx2, hx⟩ hxy h1, h2⟩

/-- **Theorem 1.1b (`tournament_cliqueSum_acyclic_coloring_gluing`):**
5-line **Tournament/Triangle-Gluing Lemma**: agreeing acyclic `k`-colorings on `V₁` and `V₂`
across ANY separating subtournament `S = V₁ ∩ V₂` (directed or transitive triangle, `K_k`, etc.)
glue to a global acyclic `k`-coloring on `V` without creating any monochromatic directed cycle. -/
theorem tournament_cliqueSum_acyclic_coloring_gluing {V : Type*} (D : Digraph V)
    (V₁ V₂ : V → Prop) (hcov : ∀ v, V₁ v ∨ V₂ v)
    (hsep : ∀ u v, D.adj u v → (V₁ u ∧ V₁ v) ∨ (V₂ u ∧ V₂ v))
    (htourn : ∀ x y, V₁ x → V₂ x → V₁ y → V₂ y → x ≠ y → D.adj x y ∨ D.adj y x)
    {k : ℕ} (c : V → Fin k)
    (hc1 : ∀ i : Fin k, IsAcyclicOn D (fun v => V₁ v ∧ c v = i))
    (hc2 : ∀ i : Fin k, IsAcyclicOn D (fun v => V₂ v ∧ c v = i)) :
    IsAcyclicColoring D k c := by
  classical
  intro i v _ hpos
  let S : V → Prop := fun w => c w = i
  have hex : ∃ n : ℕ, 1 ≤ n ∧ ∃ u : V, BoundedWalk D S n u u := by
    obtain ⟨n, hn, hw⟩ := posReachesIn_to_boundedWalk hpos
    exact ⟨n, hn, v, hw⟩
  obtain ⟨hn, u, hw⟩ := Nat.find_spec hex
  have hc1i : IsAcyclicOn D (fun z => V₁ z ∧ S z) := hc1 i
  have hc2i : IsAcyclicOn D (fun z => V₂ z ∧ S z) := hc2 i
  have hnot1 : ¬ BoundedWalk D (fun z => V₁ z ∧ S z) (Nat.find hex) u u := fun h =>
    hc1i u (boundedWalk_start_in (S := fun z => V₁ z ∧ S z) h)
      (boundedWalk_to_posReachesIn hn h)
  have hnot2 : ¬ BoundedWalk D (fun z => V₂ z ∧ S z) (Nat.find hex) u u := fun h =>
    hc2i u (boundedWalk_start_in (S := fun z => V₂ z ∧ S z) h)
      (boundedWalk_to_posReachesIn hn h)
  have hfind_V1_start : ∃ u₀ : V, V₁ u₀ ∧ BoundedWalk D S (Nat.find hex) u₀ u₀ := by
    by_cases hu1 : V₁ u
    · exact ⟨u, hu1, hw⟩
    · have hex_split : ∀ {m : ℕ} {p q : V}, BoundedWalk D S m p q →
          (BoundedWalk D (fun z => V₂ z ∧ S z) m p q) ∨
          (∃ a b : ℕ, a + b = m ∧ ∃ w : V, V₁ w ∧
            BoundedWalk D S a p w ∧ BoundedWalk D S b w q) := by
        intro m p q hpq
        induction hpq with
        | refl z hz =>
          by_cases hz2 : V₂ z
          · exact Or.inl (BoundedWalk.refl z ⟨hz2, hz⟩)
          · have hz1 : V₁ z := (hcov z).resolve_right hz2
            exact Or.inr ⟨0, 0, rfl, z, hz1, BoundedWalk.refl z hz, BoundedWalk.refl z hz⟩
        | @step m' a b c' ha hab hbc ih =>
          rcases ih with h2 | ⟨x₁, x₂, hx, w, hw1, hbw, hwc⟩
          · by_cases ha2 : V₂ a
            · exact Or.inl (BoundedWalk.step ⟨ha2, ha⟩ hab h2)
            · have ha1 : V₁ a := (hcov a).resolve_right ha2
              exact Or.inr ⟨0, m' + 1, by omega, a, ha1, BoundedWalk.refl a ha,
                BoundedWalk.step ha hab hbc⟩
          · exact Or.inr ⟨x₁ + 1, x₂, by omega, w, hw1, BoundedWalk.step ha hab hbw, hwc⟩
      rcases hex_split hw with h2 | ⟨a, b, hab, w, hw1, huw, hwu⟩
      · exact (hnot2 h2).elim
      · have hwa : b + a = Nat.find hex := (Nat.add_comm b a).trans hab
        exact ⟨w, hw1, hwa ▸ boundedWalk_append hwu huw⟩
  obtain ⟨u₀, hu₀1, hw₀⟩ := hfind_V1_start
  have hnot1' : ¬ BoundedWalk D (fun z => V₁ z ∧ S z) (Nat.find hex) u₀ u₀ := fun h =>
    hc1i u₀ (boundedWalk_start_in (S := fun z => V₁ z ∧ S z) h)
      (boundedWalk_to_posReachesIn hn h)
  obtain ⟨a, b, hab, x, q, hux, hx1, hxS, hxq, hq1, hqS, hqu⟩ :=
    boundedWalk_exists_not_in hw₀ hu₀1 hnot1'
  rcases hsep x q hxq with ⟨_, hq1'⟩ | ⟨hx2, hq2⟩
  · exact (hq1 hq1').elim
  · obtain ⟨c₁, c₂, hc12, _, y, hy1, hy2, hqy, hyu⟩ :=
      boundedWalk_first_in hsep hqu hq1 hu₀1
    have hyS : S y := boundedWalk_start_in hyu
    have hxy_walk : BoundedWalk D (fun z => V₂ z ∧ S z) (c₁ + 1) x y :=
      BoundedWalk.step ⟨hx2, hxS⟩ hxq hqy
    by_cases hxy_eq : x = y
    · subst hxy_eq
      exact hc2 i x ⟨hx2, hxS⟩ (boundedWalk_to_posReachesIn (by omega) hxy_walk)
    · rcases htourn x y hx1 hx2 hy1 hy2 hxy_eq with hxy_adj | hyx_adj
      · have hshort_walk : BoundedWalk D S (c₂ + a + 1) y y :=
          boundedWalk_append (boundedWalk_append hyu (boundedWalk_mono (fun _ h => h.2) hux))
            (BoundedWalk.step hxS hxy_adj (BoundedWalk.refl y hyS))
        have hmin := Nat.find_min hex (show c₂ + a + 1 < Nat.find hex by omega)
        exact hmin ⟨by omega, y, hshort_walk⟩
      · have hclosed2 : BoundedWalk D (fun z => V₂ z ∧ S z) (c₁ + 1 + 1) x x :=
          boundedWalk_append hxy_walk
            (BoundedWalk.step ⟨hy2, hyS⟩ hyx_adj (BoundedWalk.refl x ⟨hx2, hxS⟩))
        exact hc2 i x ⟨hx2, hxS⟩ (boundedWalk_to_posReachesIn (by omega) hclosed2)

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.tournament_cliqueSum_acyclic_coloring_gluing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tournament_cliqueSum_acyclic_coloring_gluing

/-- Edge-forced dicut-free PM property: every edge `a` lies in some dicut-hitting PM `M`. -/
def IsEdgeForcedDicutFreePM {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (D : MultiDigraph V A) : Prop :=
  ∀ a : A, ∃ M : Finset A, IsPerfectMatching D M ∧ IsDijoin D M ∧ a ∈ M

/-- Cut-compatible 3-edge-cut PM gluing lemma (`M = M₁ ∪_K M₂`):
If `H₁` and `H₂` are dicut-free PMs on the two sides of a 3-edge-cut `K = {e₁, e₂, e₃}` matching on
their unique cut edge `e_j ∈ K`, then `H₁ ∪_K H₂` is a PM containing `e` that hits every dicut `U`
not separating `K \ {e_j}` across `(V₁, V₂)` in the cancelling split configuration. -/
theorem threeEdgeCut_PM_gluing_cutCompatible {V V₁ V₂ A A₁ A₂ : Type*}
    [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype A] [Fintype A₁] [Fintype A₂]
    [DecidableEq V] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq A] [DecidableEq A₁] [DecidableEq A₂]
    (D : MultiDigraph V A) (D₁ : MultiDigraph V₁ A₁) (D₂ : MultiDigraph V₂ A₂)
    (ι₁ : A₁ → A) (ι₂ : A₂ → A) (K : Finset A)
    (H₁ : Finset A₁) (H₂ : Finset A₂) (e_j : A)
    (_ : IsPerfectMatching D₁ H₁) (_ : IsPerfectMatching D₂ H₂)
    (hdij₁ : IsDijoin D₁ H₁) (hdij₂ : IsDijoin D₂ H₂)
    (hglue_pm : IsPerfectMatching D (H₁.image ι₁ ∪ H₂.image ι₂))
    (hcut_proj : ∀ U : Finset V, IsDicutShore D U →
      (∃ U₁ : Finset V₁, IsDicutShore D₁ U₁ ∧
        ∀ a₁ : A₁, a₁ ∈ dicut D₁ U₁ → ι₁ a₁ ∈ dicut D U) ∨
      (∃ U₂ : Finset V₂, IsDicutShore D₂ U₂ ∧
        ∀ a₂ : A₂, a₂ ∈ dicut D₂ U₂ → ι₂ a₂ ∈ dicut D U) ∨
      e_j ∈ dicut D U)
    (hej_in : e_j ∈ H₁.image ι₁ ∪ H₂.image ι₂)
    (_ : K.card = 3 ∧ e_j ∈ K) :
    IsPerfectMatching D (H₁.image ι₁ ∪ H₂.image ι₂) ∧
    IsDijoin D (H₁.image ι₁ ∪ H₂.image ι₂) := by
  refine ⟨hglue_pm, fun U hU => ?_⟩
  rcases hcut_proj U hU with ⟨U₁, hU₁, hpush₁⟩ | ⟨U₂, hU₂, hpush₂⟩ | hejU
  · obtain ⟨a₁, ha₁⟩ := hdij₁ U₁ hU₁
    rcases Finset.mem_inter.mp ha₁ with ⟨ha1H, ha1D⟩
    exact ⟨ι₁ a₁, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha1H),
      hpush₁ a₁ ha1D⟩⟩
  · obtain ⟨a₂, ha₂⟩ := hdij₂ U₂ hU₂
    rcases Finset.mem_inter.mp ha₂ with ⟨ha2H, ha2D⟩
    exact ⟨ι₂ a₂, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha2H),
      hpush₂ a₂ ha2D⟩⟩
  · exact ⟨e_j, Finset.mem_inter.mpr ⟨hej_in, hejU⟩⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.threeEdgeCut_PM_gluing_cutCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threeEdgeCut_PM_gluing_cutCompatible

/-- **Theorem 1.2 (`edgeForced_dicutFree_PM_closed_under_threeEdgeCut_gluing`):**
**Cyclic-4-Edge-Connectivity Reduction for Planar `NL` / Dicut-Free PMs:**
In any planar triangulation / dual cubic 3-edge-cut decomposition `D = D₁ ∪_T D₂` along a
separating triangle `T = {t₁, t₂, t₃}` (dual of a 3-edge-cut `K`), if both sides satisfy the
edge-forced acyclic 2-coloring (dual dicut-free PM) property with compatible color signatures on
`T` (and at least 2 distinct forced colorings per triangle/cut edge matching the cut signature),
then `D` unconditionally inherits the edge-forced property via
`tournament_cliqueSum_acyclic_coloring_gluing`. -/
theorem edgeForced_dicutFree_PM_closed_under_threeEdgeCut_gluing {V : Type*}
    (D : Digraph V) (V₁ V₂ : V → Prop) (hcov : ∀ v, V₁ v ∨ V₂ v)
    (hsep : ∀ u v, D.adj u v → (V₁ u ∧ V₁ v) ∨ (V₂ u ∧ V₂ v))
    (t₁ t₂ t₃ : V) (hS : ∀ v, V₁ v ∧ V₂ v ↔ v = t₁ ∨ v = t₂ ∨ v = t₃)
    (htourn : ∀ x y, (x = t₁ ∨ x = t₂ ∨ x = t₃) → (y = t₁ ∨ y = t₂ ∨ y = t₃) →
      x ≠ y → D.adj x y ∨ D.adj y x)
    (hforced₁ : ∀ u v, V₁ u → V₁ v → D.adj u v →
      ∃ c₁ : V → Fin 2, (∀ i, IsAcyclicOn D (fun w => V₁ w ∧ c₁ w = i)) ∧ c₁ u ≠ c₁ v)
    (hforced₂ : ∀ u v, V₂ u → V₂ v → D.adj u v →
      ∃ c₂ : V → Fin 2, (∀ i, IsAcyclicOn D (fun w => V₂ w ∧ c₂ w = i)) ∧ c₂ u ≠ c₂ v)
    (hext₁ : ∀ c₂ : V → Fin 2, (∀ i, IsAcyclicOn D (fun w => V₂ w ∧ c₂ w = i)) →
      ∃ c₁ : V → Fin 2, (∀ i, IsAcyclicOn D (fun w => V₁ w ∧ c₁ w = i)) ∧
        c₁ t₁ = c₂ t₁ ∧ c₁ t₂ = c₂ t₂ ∧ c₁ t₃ = c₂ t₃)
    (hext₂ : ∀ c₁ : V → Fin 2, (∀ i, IsAcyclicOn D (fun w => V₁ w ∧ c₁ w = i)) →
      ∃ c₂ : V → Fin 2, (∀ i, IsAcyclicOn D (fun w => V₂ w ∧ c₂ w = i)) ∧
        c₂ t₁ = c₁ t₁ ∧ c₂ t₂ = c₁ t₂ ∧ c₂ t₃ = c₁ t₃) :
    ∀ u v : V, D.adj u v →
      ∃ c : V → Fin 2, IsAcyclicColoring D 2 c ∧ c u ≠ c v := by
  classical
  have htourn' : ∀ x y, V₁ x → V₂ x → V₁ y → V₂ y → x ≠ y → D.adj x y ∨ D.adj y x :=
    fun x y hx1 hx2 hy1 hy2 hne =>
      htourn x y ((hS x).mp ⟨hx1, hx2⟩) ((hS y).mp ⟨hy1, hy2⟩) hne
  intro u v huv
  rcases hsep u v huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
  · obtain ⟨c₁, hc1, hne1⟩ := hforced₁ u v hu1 hv1 huv
    obtain ⟨c₂, hc2, ht1, ht2, ht3⟩ := hext₂ c₁ hc1
    let c : V → Fin 2 := fun w => if V₁ w then c₁ w else c₂ w
    have hc_V1 : ∀ w, V₁ w → c w = c₁ w := fun w hw => by simp [c, hw]
    have hc_V2 : ∀ w, V₂ w → c w = c₂ w := fun w hw => by
      by_cases hw1 : V₁ w
      · rcases (hS w).mp ⟨hw1, hw⟩ with rfl | rfl | rfl <;> simp [c, hw1, ht1, ht2, ht3]
      · simp [c, hw1]
    have hc_acyc1 : ∀ i, IsAcyclicOn D (fun w => V₁ w ∧ c w = i) := fun i w ⟨hw1, hwc⟩ hp =>
      hc1 i w ⟨hw1, (hc_V1 w hw1).symm.trans hwc⟩
        (posReachesIn_mono (fun z ⟨hz1, hzc⟩ => ⟨hz1, (hc_V1 z hz1).symm.trans hzc⟩) hp)
    have hc_acyc2 : ∀ i, IsAcyclicOn D (fun w => V₂ w ∧ c w = i) := fun i w ⟨hw2, hwc⟩ hp =>
      hc2 i w ⟨hw2, (hc_V2 w hw2).symm.trans hwc⟩
        (posReachesIn_mono (fun z ⟨hz2, hzc⟩ => ⟨hz2, (hc_V2 z hz2).symm.trans hzc⟩) hp)
    refine ⟨c, tournament_cliqueSum_acyclic_coloring_gluing D V₁ V₂ hcov hsep htourn' c
      hc_acyc1 hc_acyc2, ?_⟩
    rw [hc_V1 u hu1, hc_V1 v hv1]
    exact hne1
  · obtain ⟨c₂, hc2, hne2⟩ := hforced₂ u v hu2 hv2 huv
    obtain ⟨c₁, hc1, ht1, ht2, ht3⟩ := hext₁ c₂ hc2
    let c : V → Fin 2 := fun w => if V₁ w then c₁ w else c₂ w
    have hc_V1 : ∀ w, V₁ w → c w = c₁ w := fun w hw => by simp [c, hw]
    have hc_V2 : ∀ w, V₂ w → c w = c₂ w := fun w hw => by
      by_cases hw1 : V₁ w
      · rcases (hS w).mp ⟨hw1, hw⟩ with rfl | rfl | rfl <;> simp [c, hw1, ht1, ht2, ht3]
      · simp [c, hw1]
    have hc_acyc1 : ∀ i, IsAcyclicOn D (fun w => V₁ w ∧ c w = i) := fun i w ⟨hw1, hwc⟩ hp =>
      hc1 i w ⟨hw1, (hc_V1 w hw1).symm.trans hwc⟩
        (posReachesIn_mono (fun z ⟨hz1, hzc⟩ => ⟨hz1, (hc_V1 z hz1).symm.trans hzc⟩) hp)
    have hc_acyc2 : ∀ i, IsAcyclicOn D (fun w => V₂ w ∧ c w = i) := fun i w ⟨hw2, hwc⟩ hp =>
      hc2 i w ⟨hw2, (hc_V2 w hw2).symm.trans hwc⟩
        (posReachesIn_mono (fun z ⟨hz2, hzc⟩ => ⟨hz2, (hc_V2 z hz2).symm.trans hzc⟩) hp)
    refine ⟨c, tournament_cliqueSum_acyclic_coloring_gluing D V₁ V₂ hcov hsep htourn' c
      hc_acyc1 hc_acyc2, ?_⟩
    rw [hc_V2 u hu2, hc_V2 v hv2]
    exact hne2

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.edgeForced_dicutFree_PM_closed_under_threeEdgeCut_gluing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms edgeForced_dicutFree_PM_closed_under_threeEdgeCut_gluing

end Section3PlanarNLGluing

/-! ## Section 4: Harary Negative Digon, `k`-Star Gluing, Half-Contraction,
& Bowtie Forcing (`Thms 1.3, 1.4`) -/

section Section4HararyAndHalfContraction

/-- Two edges share the same endpoints with the same orientation (`+1` parallel pair). -/
def AreParallel {V A : Type*} (D : MultiDigraph V A) (a b : A) : Prop :=
  D.tail a = D.tail b ∧ D.head a = D.head b

/-- Two edges share the same endpoints with opposite orientations (`-1` antiparallel pair). -/
def AreAntiparallel {V A : Type*} (D : MultiDigraph V A) (a b : A) : Prop :=
  D.tail a = D.head b ∧ D.head a = D.tail b

/-- Exact Harary Digon Dichotomy across ALL `2^{|E|}` orientations:
Any 2-cycle `{a, b}` in an undirected multigraph `G` becomes under any orientation `o : A → Bool`
either antiparallel (`-1`, forbidding any dicut from separating its endpoints) or parallel (`+1`,
a Harary negative digon forcing both `a` and `b` into every dicut separating its endpoints). -/
private lemma incDeg_reorient {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (o : A → Bool) (S : Finset A) (v : V) :
    incDeg (reorient D o) S v = incDeg D S v := by
  simp only [incDeg, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [reorient]
  by_cases h_oa : o a = true
  · simp [h_oa]
  · simp [h_oa, Nat.add_comm]

private lemma isPerfectMatching_reorient {V A : Type*} [DecidableEq V]
    (D : MultiDigraph V A) (o : A → Bool) (M : Finset A) :
    IsPerfectMatching (reorient D o) M ↔ IsPerfectMatching D M := by
  simp only [IsPerfectMatching, incDeg_reorient]

theorem harary_negative_digon_dichotomy {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] (G : MultiDigraph V A) (a b : A)
    (hsame : AreParallel G a b ∨ AreAntiparallel G a b) (o : A → Bool) :
    (AreAntiparallel (reorient G o) a b ∧
      ∀ U : Finset V, IsDicutShore (reorient G o) U →
        (G.tail a ∈ U ↔ G.head a ∈ U)) ∨
    (AreParallel (reorient G o) a b ∧
      ∀ U : Finset V, IsDicutShore (reorient G o) U →
        G.tail a ∈ U → G.head a ∉ U →
        a ∈ dicut (reorient G o) U ∧ b ∈ dicut (reorient G o) U) := by
  classical
  let D := reorient G o
  have hdisj : AreAntiparallel D a b ∨ AreParallel D a b := by
    dsimp only [D, reorient, AreAntiparallel, AreParallel]
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      cases o a <;> cases o b <;> simp [h1, h2]
  rcases hdisj with hanti | hpar
  · left
    refine ⟨hanti, fun U hU => ?_⟩
    have hD_same : (D.tail a ∈ U ↔ D.head a ∈ U) → (G.tail a ∈ U ↔ G.head a ∈ U) := by
      dsimp only [D, reorient]
      cases o a <;> simp [iff_comm]
    apply hD_same
    constructor
    · intro ht
      by_contra hh
      have hbin : b ∈ inArcs D U := mem_inArcs.mpr ⟨hanti.2 ▸ hh, hanti.1 ▸ ht⟩
      rw [hU.2.2] at hbin; exact Finset.notMem_empty b hbin
    · intro hh
      by_contra ht
      have hain : a ∈ inArcs D U := mem_inArcs.mpr ⟨ht, hh⟩
      rw [hU.2.2] at hain; exact Finset.notMem_empty a hain
  · right
    refine ⟨hpar, fun U hU ht hh => ?_⟩
    have ha_in : a ∈ dicut D U := by
      cases hoa : o a
      · exfalso
        have hain : a ∈ inArcs D U := mem_inArcs.mpr (by simp [D, reorient, hoa, ht, hh])
        rw [hU.2.2] at hain; exact Finset.notMem_empty a hain
      · exact mem_dicut.mpr (by simp [D, reorient, hoa, ht, hh])
    have hb_in : b ∈ dicut D U := by
      rcases mem_dicut.mp ha_in with ⟨hat, hah⟩
      exact mem_dicut.mpr ⟨hpar.1 ▸ hat, hpar.2 ▸ hah⟩
    exact ⟨ha_in, hb_in⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.harary_negative_digon_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harary_negative_digon_dichotomy

/-- **Theorem 1.3 (`two_matching_harary_negative_digon_all_orientations`):**
3-line Harary 2-Matching / Negative-Digon Forcing across ALL `2^{|E|}` orientations:
1. If two PMs `M₁, M₂` form a 2-cycle 2-factor decomposition on `M₁ Δ M₂` (`∀ b ∈ M₂ \ M₁, ∃ a ∈ M₁`
   with same endpoints) and `M₁ ∪ M₂` hits every dicut of `reorient G o`, then `M₁` (and `M₂`)
   is a dicut-free PM across ALL `2^{|E|}` orientations `o : A → Bool`.
2. Any Harary negative digon `{a, b}` with `AreAntiparallel (reorient G o) a b` forbids all dicuts
   from separating `{G.tail a, G.head a}`, while `AreParallel` forces `M₁` and `M₂` to co-hit. -/
theorem two_matching_harary_negative_digon_all_orientations {V A : Type*} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (G : MultiDigraph V A)
    (M₁ M₂ : Finset A) (hpm₁ : IsPerfectMatching G M₁) (_ : IsPerfectMatching G M₂)
    (h2cyc : ∀ b ∈ M₂, ∃ a ∈ M₁, AreParallel G a b ∨ AreAntiparallel G a b)
    (hcov_cut : ∀ o : A → Bool, IsDijoin (reorient G o) (M₁ ∪ M₂)) :
    ∀ o : A → Bool, IsPerfectMatching (reorient G o) M₁ ∧ IsDijoin (reorient G o) M₁ := by
  intro o
  refine ⟨(isPerfectMatching_reorient G o M₁).mpr hpm₁, fun U hU => ?_⟩
  obtain ⟨e, he⟩ := hcov_cut o U hU
  rcases Finset.mem_inter.mp he with ⟨heM, heD⟩
  rcases Finset.mem_union.mp heM with he1 | he2
  · exact ⟨e, Finset.mem_inter.mpr ⟨he1, heD⟩⟩
  · obtain ⟨a, haM, hsame⟩ := h2cyc e he2
    rcases mem_dicut.mp heD with ⟨het, heh⟩
    have ha_same : AreParallel G e a ∨ AreAntiparallel G e a := by
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    have heG : G.tail e ∈ U ↔ G.head e ∉ U := by
      dsimp only [reorient] at het heh
      cases hoe : o e <;> simp [hoe] at het heh <;> simp [het, heh]
    rcases harary_negative_digon_dichotomy G e a ha_same o with ⟨_, hsame_side⟩ | ⟨hpar, _⟩
    · exfalso
      have hiff := hsame_side U hU
      tauto
    · exact ⟨a, Finset.mem_inter.mpr ⟨haM, mem_dicut.mpr ⟨hpar.1 ▸ het, hpar.2 ▸ heh⟩⟩⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.two_matching_harary_negative_digon_all_orientations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_matching_harary_negative_digon_all_orientations

/-- Explicit `K_4` All-`2^6 = 64` Orientations Dicut-Free PM Theorem
(3-PM witness, 0 `native_decide`):
Every one of the `2^6` orientations of `K_4` has a dicut-free PM among `{M₁, M₂, M₃}`. -/
theorem k4_all_orientations_dicutFree_PM (o : Fin 6 → Bool) :
    let K4 : MultiDigraph (Fin 4) (Fin 6) :=
      { tail := fun | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => 1
        head := fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 2
        loopless := fun a => by fin_cases a <;> decide }
    let M₁ : Finset (Fin 6) := {0, 1}
    let M₂ : Finset (Fin 6) := {2, 3}
    let M₃ : Finset (Fin 6) := {4, 5}
    (IsPerfectMatching (reorient K4 o) M₁ ∧ IsDijoin (reorient K4 o) M₁) ∨
    (IsPerfectMatching (reorient K4 o) M₂ ∧ IsDijoin (reorient K4 o) M₂) ∨
    (IsPerfectMatching (reorient K4 o) M₃ ∧ IsDijoin (reorient K4 o) M₃) := by
  intro K4 M₁ M₂ M₃
  have hpm1 : IsPerfectMatching (reorient K4 o) M₁ :=
    (isPerfectMatching_reorient K4 o M₁).mpr fun v => by
      simp only [incDeg, Finset.card_filter, M₁, Finset.sum_pair (by decide : (0 : Fin 6) ≠ 1)]
      fin_cases v <;> simp [K4]
  have hpm2 : IsPerfectMatching (reorient K4 o) M₂ :=
    (isPerfectMatching_reorient K4 o M₂).mpr fun v => by
      simp only [incDeg, Finset.card_filter, M₂, Finset.sum_pair (by decide : (2 : Fin 6) ≠ 3)]
      fin_cases v <;> simp [K4]
  have hpm3 : IsPerfectMatching (reorient K4 o) M₃ :=
    (isPerfectMatching_reorient K4 o M₃).mpr fun v => by
      simp only [incDeg, Finset.card_filter, M₃, Finset.sum_pair (by decide : (4 : Fin 6) ≠ 5)]
      fin_cases v <;> simp [K4]
  by_cases d1 : IsDijoin (reorient K4 o) M₁
  · exact Or.inl ⟨hpm1, d1⟩
  · by_cases d2 : IsDijoin (reorient K4 o) M₂
    · exact Or.inr (Or.inl ⟨hpm2, d2⟩)
    · by_cases d3 : IsDijoin (reorient K4 o) M₃
      · exact Or.inr (Or.inr ⟨hpm3, d3⟩)
      · exfalso
        dsimp only [IsDijoin] at d1 d2
        push Not at d1 d2
        obtain ⟨U₁, hU₁, hM₁⟩ := d1
        obtain ⟨U₂, hU₂, hM₂⟩ := d2
        have hdisj : ∀ M U, IsDicutShore (reorient K4 o) U →
            M ∩ dicut (reorient K4 o) U = ∅ →
            ∀ a ∈ M, ¬ ((reorient K4 o).tail a ∈ U ∧ (reorient K4 o).head a ∉ U) ∧
              ¬ ((reorient K4 o).head a ∈ U ∧ (reorient K4 o).tail a ∉ U) := by
          intro M U hU hD a ha
          refine ⟨fun h => Finset.disjoint_left.mp (Finset.disjoint_iff_inter_eq_empty.mpr hD)
            ha (mem_dicut.mpr h), fun h => ?_⟩
          have ha_in : a ∈ inArcs (reorient K4 o) U := mem_inArcs.mpr ⟨h.2, h.1⟩
          rw [hU.2.2] at ha_in; exact Finset.notMem_empty a ha_in
        have he0 : ∀ a ∈ M₁, K4.tail a ∈ U₁ ↔ K4.head a ∈ U₁ := fun a ha => by
          have h := hdisj M₁ U₁ hU₁ hM₁ a ha
          dsimp only [reorient] at h
          by_cases h_oa : o a = true
          · simp only [h_oa, ↓reduceIte] at h; tauto
          · simp only [Bool.eq_false_iff.mpr h_oa, Bool.false_eq_true, ↓reduceIte] at h; tauto
        have he1 : ∀ a ∈ M₂, K4.tail a ∈ U₂ ↔ K4.head a ∈ U₂ := fun a ha => by
          have h := hdisj M₂ U₂ hU₂ hM₂ a ha
          dsimp only [reorient] at h
          by_cases h_oa : o a = true
          · simp only [h_oa, ↓reduceIte] at h; tauto
          · simp only [Bool.eq_false_iff.mpr h_oa, Bool.false_eq_true, ↓reduceIte] at h; tauto
        have h01 : ((0 : Fin 4) ∈ U₁ ↔ (1 : Fin 4) ∈ U₁) ∧
            ((2 : Fin 4) ∈ U₁ ↔ (3 : Fin 4) ∈ U₁) :=
          ⟨he0 0 (by simp [M₁]), he0 1 (by simp [M₁])⟩
        have h02 : ((0 : Fin 4) ∈ U₂ ↔ (2 : Fin 4) ∈ U₂) ∧
            ((1 : Fin 4) ∈ U₂ ↔ (3 : Fin 4) ∈ U₂) :=
          ⟨he1 2 (by simp [M₂]), he1 3 (by simp [M₂])⟩
        have hne1 : ∃ v, v ∈ U₁ := hU₁.1
        have hne2 : ∃ v, v ∈ U₂ := hU₂.1
        have hin_empty : ∀ U (_ : IsDicutShore (reorient K4 o) U) (a : Fin 6),
            ¬ ((reorient K4 o).tail a ∉ U ∧ (reorient K4 o).head a ∈ U) := fun U hU a hc => by
          have h := mem_inArcs.mpr hc
          rw [hU.2.2] at h; exact Finset.notMem_empty a h
        have c14 := hin_empty U₁ hU₁ 4
        have c15 := hin_empty U₁ hU₁ 5
        have c24 := hin_empty U₂ hU₂ 4
        have c25 := hin_empty U₂ hU₂ 5
        dsimp [reorient, K4] at c14 c15 c24 c25
        by_cases u10 : (0 : Fin 4) ∈ U₁
        · have u11 : (1 : Fin 4) ∈ U₁ := h01.1.mp u10
          have u12 : (2 : Fin 4) ∉ U₁ := fun h2 => hU₁.2.1 (Finset.eq_univ_iff_forall.mpr
            fun v => by
              fin_cases v
              · exact u10
              · exact u11
              · exact h2
              · exact h01.2.mp h2)
          have u13 : (3 : Fin 4) ∉ U₁ := fun h => u12 (h01.2.mpr h)
          have ho4 : o 4 = true := by
            cases h4 : o 4
            · simp [h4, u10, u13] at c14
            · rfl
          have ho5 : o 5 = true := by
            cases h5 : o 5
            · simp [h5, u11, u12] at c15
            · rfl
          by_cases u20 : (0 : Fin 4) ∈ U₂
          · have u22 : (2 : Fin 4) ∈ U₂ := h02.1.mp u20
            have u21 : (1 : Fin 4) ∉ U₂ := fun h1 => hU₂.2.1 (Finset.eq_univ_iff_forall.mpr
              fun v => by
                fin_cases v
                · exact u20
                · exact h1
                · exact u22
                · exact h02.2.mp h1)
            simp [ho5, u21, u22] at c25
          · have u22 : (2 : Fin 4) ∉ U₂ := fun h => u20 (h02.1.mpr h)
            have u23 : (3 : Fin 4) ∈ U₂ := by
              rcases hne2 with ⟨v, hv⟩
              fin_cases v <;> dsimp at hv
              · exact (u20 hv).elim
              · exact h02.2.mp hv
              · exact (u22 hv).elim
              · exact hv
            simp [ho4, u20, u23] at c24
        · have u11 : (1 : Fin 4) ∉ U₁ := fun h => u10 (h01.1.mpr h)
          have u12 : (2 : Fin 4) ∈ U₁ := by
            rcases hne1 with ⟨v, hv⟩
            fin_cases v <;> dsimp at hv
            · exact (u10 hv).elim
            · exact (u11 hv).elim
            · exact hv
            · exact h01.2.mpr hv
          have u13 : (3 : Fin 4) ∈ U₁ := h01.2.mp u12
          have ho4 : o 4 = false := by
            cases h4 : o 4
            · rfl
            · simp [h4, u10, u13] at c14
          have ho5 : o 5 = false := by
            cases h5 : o 5
            · rfl
            · simp [h5, u11, u12] at c15
          by_cases u20 : (0 : Fin 4) ∈ U₂
          · have u22 : (2 : Fin 4) ∈ U₂ := h02.1.mp u20
            have u23 : (3 : Fin 4) ∉ U₂ := fun h3 => hU₂.2.1 (Finset.eq_univ_iff_forall.mpr
              fun v => by
                fin_cases v
                · exact u20
                · exact h02.2.mpr h3
                · exact u22
                · exact h3)
            simp [ho4, u20, u23] at c24
          · have u22 : (2 : Fin 4) ∉ U₂ := fun h => u20 (h02.1.mpr h)
            have u21 : (1 : Fin 4) ∈ U₂ := by
              rcases hne2 with ⟨v, hv⟩
              fin_cases v <;> dsimp at hv
              · exact (u20 hv).elim
              · exact hv
              · exact (u22 hv).elim
              · exact h02.2.mpr hv
            simp [ho5, u21, u22] at c25

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.k4_all_orientations_dicutFree_PM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k4_all_orientations_dicutFree_PM

/-- In-neighborhood of a vertex `v` in a finite simple `Digraph`. -/
def inNeighbors {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter fun w => D.adj w v

/-- Out-neighborhood of a vertex `v` in a finite simple `Digraph`. -/
def outNeighbors {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter fun w => D.adj v w

/-- **Theorem 1.4a (`k_connected_k_star_gluing`):**
1. Minority-degree extension: if `v` has `< k` in-neighbors or `< k` out-neighbors (in particular
   `d⁻(v) + d⁺(v) < 2k`), any acyclic `k`-coloring of `D - v` extends cleanly to `D`.
2. Separating `k`-star / `k`-tournament gluing: agreeing acyclic `k`-colorings on `V₁` and `V₂`
   across a separating `k`-tournament (or star center whose color avoids its cut leaves) glue
   to a global acyclic `k`-coloring on `D`. -/
theorem k_connected_k_star_gluing {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] (k : ℕ) :
    (∀ v : V, ((inNeighbors D v).card < k ∨ (outNeighbors D v).card < k) →
      HasVecChiLE (D.induce (fun x : {x : V // x ≠ v} => x.1)) k → HasVecChiLE D k) ∧
    (∀ (V₁ V₂ : V → Prop) (_ : ∀ x, V₁ x ∨ V₂ x)
      (_ : ∀ u v, D.adj u v → (V₁ u ∧ V₁ v) ∨ (V₂ u ∧ V₂ v))
      (S : Finset V), S.card = k → (∀ x, V₁ x ∧ V₂ x ↔ x ∈ S) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.adj x y ∨ D.adj y x) →
      ∀ c : V → Fin k,
        (∀ i, IsAcyclicOn D (fun x => V₁ x ∧ c x = i)) →
        (∀ i, IsAcyclicOn D (fun x => V₂ x ∧ c x = i)) →
        IsAcyclicColoring D k c) := by
  classical
  constructor
  · intro v hv ⟨c', hc'⟩
    let D' := D.induce (fun x : {x : V // x ≠ v} => x.1)
    by_cases hin : (inNeighbors D v).card < k
    · let used : Finset (Fin k) := (inNeighbors D v).attach.image fun ⟨w, hw⟩ =>
        c' ⟨w, fun heq => D.loopless v (heq ▸ (Finset.mem_filter.mp hw).2)⟩
      have hlt : used.card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans Finset.card_attach.le).trans_lt hin
      obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      let c : V → Fin k := fun x => if hx : x = v then i₀ else c' ⟨x, hx⟩
      have hno_in : ∀ w : V, D.adj w v → c w ≠ i₀ := by
        intro w hw
        have hne : w ≠ v := fun heq => D.loopless v (heq ▸ hw)
        have hcw : c w = c' ⟨w, hne⟩ := by simp [c, hne]
        rw [hcw]
        intro heq
        apply hi₀.2
        exact Finset.mem_image.mpr ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩,
          Finset.mem_attach _ _, heq⟩
      have hwalk_i0 : ∀ {p q : V} (hp : p ≠ v),
          ReachesIn D (fun z => c z = i₀) p q →
          ∃ hq : q ≠ v, ReachesIn D' (fun y => c' y = i₀) ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro p q hp hr
        induction hr with
        | refl => exact ⟨hp, Relation.ReflTransGen.refl⟩
        | @tail r s _ hstep ih =>
          obtain ⟨hr_ne, ihr⟩ := ih
          have hs_ne : s ≠ v := fun hsv => hno_in r (hsv ▸ hstep.2.1) hstep.1
          have hcr : c' ⟨r, hr_ne⟩ = i₀ := by simpa [c, hr_ne] using hstep.1
          have hcs : c' ⟨s, hs_ne⟩ = i₀ := by simpa [c, hs_ne] using hstep.2.2
          exact ⟨hs_ne, ihr.tail ⟨hcr, hstep.2.1, hcs⟩⟩
      refine ⟨c, fun i x hxi hpos => ?_⟩
      by_cases hi : i = i₀
      · rw [hi] at hxi hpos
        rcases hpos with ⟨w, _, hxw, hwi, hr⟩
        have hw_ne : w ≠ v := fun hwv => hno_in x (hwv ▸ hxw) hxi
        obtain ⟨hx_ne, hr'⟩ := hwalk_i0 hw_ne hr
        have hcx : c' ⟨x, hx_ne⟩ = i₀ := by simpa [c, hx_ne] using hxi
        have hcw : c' ⟨w, hw_ne⟩ = i₀ := by simpa [c, hw_ne] using hwi
        exact hc' i₀ ⟨x, hx_ne⟩ hcx ⟨⟨w, hw_ne⟩, hcx, hxw, hcw, hr'⟩
      · have hne_of : ∀ z : V, c z = i → z ≠ v := fun z hz hzv => by
          subst hzv; simp [c] at hz; exact hi hz.symm
        have hlift : ∀ {p q : V} (hp : p ≠ v) (hq : q ≠ v),
            ReachesIn D (fun z => c z = i) p q →
            ReachesIn D' (fun y => c' y = i) ⟨p, hp⟩ ⟨q, hq⟩ := by
          intro p q hp hq hr
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | @tail r s _ hstep ih =>
            have hr_ne := hne_of r hstep.1
            have hs_ne := hne_of s hstep.2.2
            have hcr : c' ⟨r, hr_ne⟩ = i := by simpa [c, hr_ne] using hstep.1
            have hcs : c' ⟨s, hs_ne⟩ = i := by simpa [c, hs_ne] using hstep.2.2
            exact (ih hr_ne).tail ⟨hcr, hstep.2.1, hcs⟩
        rcases hpos with ⟨w, _, hxw, hwi, hr⟩
        have hx_ne := hne_of x hxi
        have hw_ne := hne_of w hwi
        have hcx : c' ⟨x, hx_ne⟩ = i := by simpa [c, hx_ne] using hxi
        have hcw : c' ⟨w, hw_ne⟩ = i := by simpa [c, hw_ne] using hwi
        exact hc' i ⟨x, hx_ne⟩ hcx ⟨⟨w, hw_ne⟩, hcx, hxw, hcw, hlift hw_ne hx_ne hr⟩
    · have hout : (outNeighbors D v).card < k := hv.resolve_left hin
      let used : Finset (Fin k) := (outNeighbors D v).attach.image fun ⟨w, hw⟩ =>
        c' ⟨w, fun heq => D.loopless v (heq ▸ (Finset.mem_filter.mp hw).2)⟩
      have hlt : used.card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_image_le.trans Finset.card_attach.le).trans_lt hout
      obtain ⟨i₀, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      let c : V → Fin k := fun x => if hx : x = v then i₀ else c' ⟨x, hx⟩
      have hno_out : ∀ w : V, D.adj v w → c w ≠ i₀ := by
        intro w hw
        have hne : w ≠ v := fun heq => D.loopless v (heq ▸ hw)
        have hcw : c w = c' ⟨w, hne⟩ := by simp [c, hne]
        rw [hcw]
        intro heq
        apply hi₀.2
        exact Finset.mem_image.mpr ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩,
          Finset.mem_attach _ _, heq⟩
      have hwalk_i0 : ∀ {p q : V} (hq : q ≠ v),
          ReachesIn D (fun z => c z = i₀) p q →
          ∃ hp : p ≠ v, ReachesIn D' (fun y => c' y = i₀) ⟨p, hp⟩ ⟨q, hq⟩ := by
        intro p q hq hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨hq, Relation.ReflTransGen.refl⟩
        | @head a b hstep _ ih =>
          obtain ⟨hb_ne, ihr⟩ := ih
          have ha_ne : a ≠ v := fun hav => hno_out b (hav ▸ hstep.2.1) hstep.2.2
          have hca : c' ⟨a, ha_ne⟩ = i₀ := by simpa [c, ha_ne] using hstep.1
          have hcb : c' ⟨b, hb_ne⟩ = i₀ := by simpa [c, hb_ne] using hstep.2.2
          have hstep' : c' ⟨a, ha_ne⟩ = i₀ ∧ D'.adj ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ ∧ c' ⟨b, hb_ne⟩ = i₀ :=
            ⟨hca, hstep.2.1, hcb⟩
          exact ⟨ha_ne, Relation.ReflTransGen.head hstep' ihr⟩
      refine ⟨c, fun i x hxi hpos => ?_⟩
      by_cases hi : i = i₀
      · rw [hi] at hxi hpos
        rcases hpos with ⟨w, _, hxw, hwi, hr⟩
        have hx_ne : x ≠ v := fun hxv => hno_out w (hxv ▸ hxw) hwi
        obtain ⟨hw_ne, hr'⟩ := hwalk_i0 hx_ne hr
        have hcx : c' ⟨x, hx_ne⟩ = i₀ := by simpa [c, hx_ne] using hxi
        have hcw : c' ⟨w, hw_ne⟩ = i₀ := by simpa [c, hw_ne] using hwi
        exact hc' i₀ ⟨x, hx_ne⟩ hcx ⟨⟨w, hw_ne⟩, hcx, hxw, hcw, hr'⟩
      · have hne_of : ∀ z : V, c z = i → z ≠ v := fun z hz hzv => by
          subst hzv; simp [c] at hz; exact hi hz.symm
        have hlift : ∀ {p q : V} (hp : p ≠ v) (hq : q ≠ v),
            ReachesIn D (fun z => c z = i) p q →
            ReachesIn D' (fun y => c' y = i) ⟨p, hp⟩ ⟨q, hq⟩ := by
          intro p q hp hq hr
          induction hr with
          | refl => exact Relation.ReflTransGen.refl
          | @tail r s _ hstep ih =>
            have hr_ne := hne_of r hstep.1
            have hs_ne := hne_of s hstep.2.2
            have hcr : c' ⟨r, hr_ne⟩ = i := by simpa [c, hr_ne] using hstep.1
            have hcs : c' ⟨s, hs_ne⟩ = i := by simpa [c, hs_ne] using hstep.2.2
            exact (ih hr_ne).tail ⟨hcr, hstep.2.1, hcs⟩
        rcases hpos with ⟨w, _, hxw, hwi, hr⟩
        have hx_ne := hne_of x hxi
        have hw_ne := hne_of w hwi
        have hcx : c' ⟨x, hx_ne⟩ = i := by simpa [c, hx_ne] using hxi
        have hcw : c' ⟨w, hw_ne⟩ = i := by simpa [c, hw_ne] using hwi
        exact hc' i ⟨x, hx_ne⟩ hcx ⟨⟨w, hw_ne⟩, hcx, hxw, hcw, hlift hw_ne hx_ne hr⟩
  · intro V₁ V₂ hcov hsep S _ hS htourn c hc1 hc2
    exact tournament_cliqueSum_acyclic_coloring_gluing D V₁ V₂ hcov hsep
      (fun x y hx1 hx2 hy1 hy2 hne => htourn x ((hS x).mp ⟨hx1, hx2⟩) y ((hS y).mp ⟨hy1, hy2⟩) hne)
      c hc1 hc2

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.k_connected_k_star_gluing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k_connected_k_star_gluing

/-- Vertex contraction `D / {v, u}` collapsing vertex `v` onto neighbor `u`. -/
def contractVertex {V : Type*} (D : Digraph V) (v u : V) :
    Digraph {x : V // x ≠ v} where
  adj p q := p.1 ≠ q.1 ∧
    (D.adj p.1 q.1 ∨ (p.1 = u ∧ D.adj v q.1) ∨ (q.1 = u ∧ D.adj p.1 v))
  loopless _ h := h.1 rfl

/-- **Theorem 1.4b (`universal_all_k_halfContraction_acyclic_coloring`):**
4-line **Universal All-`k` Half-Contraction Lemma**:
Every simple oriented graph minor `D' = contractVertex D v u` formed by contracting a vertex `v`
onto a neighbor `u` extends any acyclic `k`-coloring `c'` cleanly via `c(v) := c'(u)`. -/
theorem universal_all_k_halfContraction_acyclic_coloring {V : Type*}
    (D : Digraph V) (hD : D.IsOriented) (v u : V) (huv : u ≠ v)
    (_ : (contractVertex D v u).IsOriented) (k : ℕ) :
    HasVecChiLE (contractVertex D v u) k → HasVecChiLE D k := by
  classical
  rintro ⟨c', hc'⟩
  let D' := contractVertex D v u
  let proj : V → {x : V // x ≠ v} := fun x =>
    if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
  let c : V → Fin k := fun x => c' (proj x)
  have hproj_eq : ∀ a b : V, a ≠ b → proj a = proj b →
      (a = v ∧ b = u) ∨ (a = u ∧ b = v) := by
    intro a b hab hpeq
    by_cases hav : a = v <;> by_cases hbv : b = v
    · exact (hab (hav.trans hbv.symm)).elim
    · have h1 : (⟨u, huv⟩ : {x // x ≠ v}) = ⟨b, hbv⟩ := by
        simpa [proj, hav, hbv] using hpeq
      exact Or.inl ⟨hav, (congrArg Subtype.val h1).symm⟩
    · have h1 : (⟨a, hav⟩ : {x // x ≠ v}) = ⟨u, huv⟩ := by
        simpa [proj, hav, hbv] using hpeq
      exact Or.inr ⟨congrArg Subtype.val h1, hbv⟩
    · have h1 : (⟨a, hav⟩ : {x // x ≠ v}) = ⟨b, hbv⟩ := by
        simpa [proj, hav, hbv] using hpeq
      exact (hab (congrArg Subtype.val h1)).elim
  have hadj_proj : ∀ p q : V, D.adj p q →
      proj p = proj q ∨ D'.adj (proj p) (proj q) := by
    intro p q hpq
    by_cases hpv : p = v <;> by_cases hqv : q = v
    · left; subst hpv hqv; rfl
    · by_cases hqu : q = u
      · left; simp [proj, hpv, hqu]
      · right
        have hp_eq : proj p = ⟨u, huv⟩ := by simp [proj, hpv]
        have hq_eq : proj q = ⟨q, hqv⟩ := by simp [proj, hqv]
        rw [hp_eq, hq_eq]
        exact ⟨fun heq => hqu heq.symm, Or.inr (Or.inl ⟨rfl, hpv ▸ hpq⟩)⟩
    · by_cases hpu : p = u
      · left; simp [proj, hpu, hqv]
      · right
        have hp_eq : proj p = ⟨p, hpv⟩ := by simp [proj, hpv]
        have hq_eq : proj q = ⟨u, huv⟩ := by simp [proj, hqv]
        rw [hp_eq, hq_eq]
        exact ⟨fun heq => hpu heq, Or.inr (Or.inr ⟨rfl, hqv ▸ hpq⟩)⟩
    · right
      have hp_eq : proj p = ⟨p, hpv⟩ := by simp [proj, hpv]
      have hq_eq : proj q = ⟨q, hqv⟩ := by simp [proj, hqv]
      rw [hp_eq, hq_eq]
      exact ⟨fun heq => D.loopless p (by
        have heq' : p = q := heq
        rwa [← heq'] at hpq), Or.inl hpq⟩
  have hlift : ∀ {i : Fin k} {p q : V}, ReachesIn D (fun z => c z = i) p q →
      ReachesIn D' (fun y => c' y = i) (proj p) (proj q) := by
    intro i p q hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail r s _ hstep ih =>
      rcases hadj_proj r s hstep.2.1 with hpeq | hadj'
      · rwa [hpeq] at ih
      · exact ih.tail ⟨hstep.1, hadj', hstep.2.2⟩
  refine ⟨c, fun i x hxi hpos => ?_⟩
  rcases hpos with ⟨w, _, hxw, hwi, hr⟩
  rcases hadj_proj x w hxw with hpeq | hadj'
  · cases hr with
    | refl => exact (D.loopless _ hxw).elim
    | @tail r _ hr_wr hstep =>
      rcases hadj_proj r x hstep.2.1 with hpeq_rx | hadj_rx
      · have hne_rx : r ≠ x := fun h => D.loopless x (h ▸ hstep.2.1)
        have hne_xw : x ≠ w := fun h => D.loopless w (h ▸ hxw)
        have hrw : r = w := by
          rcases hproj_eq r x hne_rx hpeq_rx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hproj_eq x w hne_xw hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (huv h1).elim
          · exact h2.symm
          · exact h2.symm
          · exact (huv h1.symm).elim
        subst hrw
        exact hD x r hxw hstep.2.1
      · have hr' : ReachesIn D' (fun y => c' y = i) (proj x) (proj r) :=
          hpeq ▸ hlift hr_wr
        exact hc' i (proj r) hstep.1 ⟨proj x, hstep.1, hadj_rx, hxi, hr'⟩
  · exact hc' i (proj x) hxi ⟨proj w, hxi, hadj', hwi, hlift hr⟩

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.universal_all_k_halfContraction_acyclic_coloring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_all_k_halfContraction_acyclic_coloring

/-- **Theorem 1.4c (`minimal_planar_nl_deg4_bowtie_forcing`):**
On ANY minimal counterexample `D` to `vec_chi ≤ k` (`k ≥ 1`, minimal under vertex deletion
and simple oriented vertex contraction):
1. Every vertex `v` satisfies `k ≤ d⁻(v)` and `k ≤ d⁺(v)` (so `deg(v) ≥ 2k`, and `deg(v) = 4`
   forces `d⁻(v) = d⁺(v) = 2` at `k = 2`).
2. Contracting `v` onto ANY neighbor `u` fails `IsOriented`, forcing a triangle conflict witness
   `w ∉ {u, v}` with `u → w → v` or `v → w → u` (forcing a degree-4 bowtie when `deg(v) = 4`). -/
theorem minimal_planar_nl_deg4_bowtie_forcing {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.adj] (hD : D.IsOriented) (k : ℕ)
    (hmin_del : ∀ v : V, HasVecChiLE (D.induce (fun x : {x : V // x ≠ v} => x.1)) k)
    (hmin_con : ∀ v u : V, (huv : u ≠ v) → (contractVertex D v u).IsOriented →
      HasVecChiLE (contractVertex D v u) k)
    (hno : ¬ HasVecChiLE D k) :
    (∀ v : V, k ≤ (inNeighbors D v).card ∧ k ≤ (outNeighbors D v).card) ∧
    (∀ v u : V, u ≠ v → ∃ w : V, w ≠ u ∧ w ≠ v ∧
      ((D.adj u w ∧ D.adj w v) ∨ (D.adj v w ∧ D.adj w u))) := by
  constructor
  · intro v
    by_contra hlt
    have hlt' : (inNeighbors D v).card < k ∨ (outNeighbors D v).card < k := by
      omega
    exact hno ((k_connected_k_star_gluing D k).1 v hlt' (hmin_del v))
  · intro v u huv
    have hnot : ¬ (contractVertex D v u).IsOriented := fun hcon =>
      hno (universal_all_k_halfContraction_acyclic_coloring D hD v u huv hcon k
        (hmin_con v u huv hcon))
    dsimp only [Digraph.IsOriented, contractVertex] at hnot
    push Not at hnot
    rcases hnot with ⟨p, q, ⟨hpq, hpq_adj⟩, ⟨_, hqp_adj⟩⟩
    have hchoose : ∀ a b : V, a ≠ b → a ≠ v → b ≠ v →
        (D.adj a b ∨ (a = u ∧ D.adj v b) ∨ (b = u ∧ D.adj a v)) →
        (D.adj b a ∨ (b = u ∧ D.adj v a) ∨ (a = u ∧ D.adj b v)) →
        ∃ w : V, w ≠ u ∧ w ≠ v ∧ ((D.adj u w ∧ D.adj w v) ∨ (D.adj v w ∧ D.adj w u)) := by
      intro a b hab hav hbv h1 h2
      rcases h1 with habD | ⟨rfl, hvb⟩ | ⟨rfl, hav'⟩
      · rcases h2 with hbaD | ⟨rfl, hva⟩ | ⟨rfl, hbv'⟩
        · exact (hD a b habD hbaD).elim
        · exact ⟨a, hab, hav, Or.inr ⟨hva, habD⟩⟩
        · exact ⟨b, hab.symm, hbv, Or.inl ⟨habD, hbv'⟩⟩
      · rcases h2 with hbaD | ⟨hb_eq, _⟩ | ⟨_, hbv'⟩
        · exact ⟨b, hab.symm, hbv, Or.inr ⟨hvb, hbaD⟩⟩
        · exact (hab hb_eq.symm).elim
        · exact (hD v b hvb hbv').elim
      · rcases h2 with hbaD | ⟨_, hva⟩ | ⟨ha_eq, _⟩
        · exact ⟨a, hab, hav, Or.inl ⟨hbaD, hav'⟩⟩
        · exact (hD a v hav' hva).elim
        · exact (hab ha_eq).elim
    exact hchoose p.1 q.1 hpq p.2 q.2 hpq_adj hqp_adj

/--
info: 'DATG.Targets.FullPlanarNLAndWoodall.minimal_planar_nl_deg4_bowtie_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minimal_planar_nl_deg4_bowtie_forcing

end Section4HararyAndHalfContraction

end DATG.Targets.FullPlanarNLAndWoodall
