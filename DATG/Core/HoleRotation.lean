import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# DATG.Core.HoleRotation — Directed Acyclic Coloring, Hole-Rotation & Quasi-Kernels

This module formalizes the core directed coloring, kernel, hole-rotation, and
slot-burning engine for Directed Arithmetic Tensor Geometry (DATG):

1. **Foundations**: Loopless finite digraphs (digons allowed), asymmetric arc subgraphs,
   acyclic subsets and colorings, Richardson's kernel-perfectness theorem for asymmetric
   DAGs, Chvátal–Lovász existence of quasi-kernels, and the Target Lemma.
2. **Universal Hole-Rotation & Cyclic Lap-Rotation**: Hole-colorings, unconditional
   hole-moves across tight semidegree sides, and exact cyclic lap-rotation word dynamics.
3. **All-`k` Asymmetric Hole-Rotation `k`-Coloring & Lovász `4/5`-Brooks**:
   Zero-exception acyclic `k`-coloring (`k ≥ 2`) under hereditary semidegree or total-degree
   bounds, plus the Lovász potential `4/5`-Brooks bound.
4. **Hole-Mobility Digraph `M(D)` & `(2,2)`-Directed-Cactus Structure**:
   Universal Mobile-Cycle Obstruction, Transitive-Triangle `(2⁺, 2⁺, 2⁻)` Exclusion,
   Acyclic-Cut Reducibility, Chordless Mobile-Cycle Rigidity, `(2,2)`-Directed-Cactus
   Structure Theorem, and `1`-Apex Degree-`≤ 4` Closure.
5. **Independent Support Principle, Deficiency Matching & Localized Trimming**:
   General `c ≥ 1/2` Independent Support Principle via simplex compactness, Hall-saturated
   forward-optimized matchings, and all-`t ≥ 2` Localized Trimming Inequality.
6. **Flagship `ES-QK` & `NL => ES-QK` Corollaries**:
   Unconditional all-`t ≥ 3` Erdős–Székely closure (cardinality, weighted `≤ 1/2`, full
   coverage), `Δ⁻ ≤ 4 ⇒ q₂ ≤ n/2`, `Δ⁻ ≤ 3 ⇒ v_QK ≤ 1/2`, general `r`-slot-burning bounds,
   and the Fractional Dichromatic `⇒ ES-QK` coverage, membership, and cardinality bridges.
-/

namespace DATG.Core.HoleRotation

open scoped BigOperators Classical

/-! ## Section 1: Digraphs, Asymmetric Subgraphs, Acyclicity, Kernels & Target Lemma -/

/-- A simple loopless digraph (digons / symmetric 2-cycles are allowed). -/
structure Digraph (V : Type*) where
  /-- Directed adjacency predicate `u → v`. -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v, ¬ adj v v

namespace Digraph

variable {V : Type*}

/-- The asymmetric arc subgraph obtained by deleting both directions of every digon. -/
def asym (D : Digraph V) : Digraph V where
  adj u v := D.adj u v ∧ ¬ D.adj v u
  loopless v h := D.loopless v h.1

/-- The arc-reversed digraph. -/
def rev (D : Digraph V) : Digraph V where
  adj u v := D.adj v u
  loopless v := D.loopless v

/-- Induced subdigraph on a subtype `P : V → Prop`. -/
def induce (D : Digraph V) (P : V → Prop) : Digraph {v // P v} where
  adj u v := D.adj u.1 v.1
  loopless v := D.loopless v.1

/-- An oriented graph (loopless and digon-free). -/
def IsOriented (D : Digraph V) : Prop :=
  ∀ u v, D.adj u v → ¬ D.adj v u

/-- Sink-free digraph: every vertex has at least one out-neighbor. -/
def IsSinkFree (D : Digraph V) : Prop :=
  ∀ v, ∃ u, D.adj v u

/-- Underlying undirected adjacency. -/
def undirAdj (D : Digraph V) (u v : V) : Prop :=
  D.adj u v ∨ D.adj v u

lemma asym_isOriented (D : Digraph V) : D.asym.IsOriented := by
  intro u v huv hvu
  exact huv.2 hvu.1

lemma rev_isOriented {D : Digraph V} (hD : D.IsOriented) : D.rev.IsOriented := by
  intro u v huv hvu
  exact hD v u huv hvu

lemma undirAdj_symm {D : Digraph V} {u v : V} (h : D.undirAdj u v) : D.undirAdj v u :=
  h.symm

lemma undirAdj_irrefl (D : Digraph V) (v : V) : ¬ D.undirAdj v v := by
  rintro (h | h) <;> exact D.loopless v h

lemma asym_adj_imp {D : Digraph V} {u v : V} (h : D.asym.adj u v) : D.adj u v :=
  h.1

lemma asym_eq_self_of_isOriented {D : Digraph V} (hD : D.IsOriented) :
    ∀ u v, D.asym.adj u v ↔ D.adj u v := by
  intro u v
  exact ⟨fun h => h.1, fun h => ⟨h, hD u v h⟩⟩

/-! ### Neighborhoods and Degrees -/

/-- Out-neighbors of `v` lying inside `S`. -/
noncomputable def outNbrsOn (D : Digraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun u => D.adj v u)

/-- In-neighbors of `v` lying inside `S`. -/
noncomputable def inNbrsOn (D : Digraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun u => D.adj u v)

/-- Undirected neighbors of `v` lying inside `S`. -/
noncomputable def undirNbrsOn (D : Digraph V) (S : Finset V) (v : V) : Finset V :=
  S.filter (fun u => D.undirAdj v u)

/-- Out-degree of `v` inside `S`. -/
noncomputable def outDegOn (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  (D.outNbrsOn S v).card

/-- In-degree of `v` inside `S`. -/
noncomputable def inDegOn (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  (D.inNbrsOn S v).card

/-- Undirected degree of `v` inside `S`. -/
noncomputable def totDegOn (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  (D.undirNbrsOn S v).card

/-- Global out-neighbors of `v`. -/
noncomputable def outNbrs [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  D.outNbrsOn Finset.univ v

/-- Global in-neighbors of `v`. -/
noncomputable def inNbrs [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  D.inNbrsOn Finset.univ v

/-- Global undirected neighbors of `v`. -/
noncomputable def undirNbrs [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  D.undirNbrsOn Finset.univ v

/-- Global out-degree of `v`. -/
noncomputable def outDeg [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  D.outDegOn Finset.univ v

/-- Global in-degree of `v`. -/
noncomputable def inDeg [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  D.inDegOn Finset.univ v

/-- Global undirected total degree of `v`. -/
noncomputable def totDeg [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  D.totDegOn Finset.univ v

/-- Set-level out-neighborhood of `X` inside `S`. -/
noncomputable def outNbrsOnSet (D : Digraph V) (S X : Finset V) : Finset V :=
  S.filter (fun u => ∃ x ∈ X, D.adj x u)

/-- Set-level in-neighborhood of `X` inside `S`. -/
noncomputable def inNbrsOnSet (D : Digraph V) (S X : Finset V) : Finset V :=
  S.filter (fun u => ∃ x ∈ X, D.adj u x)

/-- Set-level open undirected neighborhood `N(X) \ X` inside `S`. -/
noncomputable def undirNbrsOnSet (D : Digraph V) (S X : Finset V) : Finset V :=
  (S \ X).filter (fun u => ∃ x ∈ X, D.undirAdj x u)

/-- Closed in-neighborhood `B_S(X) = (S ∩ X) ∪ I_S(X)` inside `S`. -/
noncomputable def closedInOn (D : Digraph V) (S X : Finset V) : Finset V :=
  (S ∩ X) ∪ D.inNbrsOnSet S X

/-- Iterated `t`-step closed in-neighborhood `B_S^t(X)` inside `S`. -/
noncomputable def iterClosedInOn (D : Digraph V) (S : Finset V) : ℕ → Finset V → Finset V
  | 0, X => S ∩ X
  | t + 1, X => D.closedInOn S (D.iterClosedInOn S t X)

/-- Global set-level out-neighborhood `O(X)`. -/
noncomputable def outNbrsSet [Fintype V] (D : Digraph V) (X : Finset V) : Finset V :=
  D.outNbrsOnSet Finset.univ X

/-- Global set-level in-neighborhood `I(X)`. -/
noncomputable def inNbrsSet [Fintype V] (D : Digraph V) (X : Finset V) : Finset V :=
  D.inNbrsOnSet Finset.univ X

/-- Global set-level open undirected neighborhood `N(X) \ X`. -/
noncomputable def undirNbrsSet [Fintype V] (D : Digraph V) (X : Finset V) : Finset V :=
  D.undirNbrsOnSet Finset.univ X

/-- Global closed in-neighborhood `B(X) = X ∪ I(X)`. -/
noncomputable def closedIn [Fintype V] (D : Digraph V) (X : Finset V) : Finset V :=
  D.closedInOn Finset.univ X

/-- Global `t`-step closed in-neighborhood `B^t(X)`. -/
noncomputable def iterClosedIn [Fintype V] (D : Digraph V) (t : ℕ) (X : Finset V) : Finset V :=
  D.iterClosedInOn Finset.univ t X

lemma mem_outNbrsOn {D : Digraph V} {S : Finset V} {v u : V} :
    u ∈ D.outNbrsOn S v ↔ u ∈ S ∧ D.adj v u := by
  simp [outNbrsOn]

lemma mem_inNbrsOn {D : Digraph V} {S : Finset V} {v u : V} :
    u ∈ D.inNbrsOn S v ↔ u ∈ S ∧ D.adj u v := by
  simp [inNbrsOn]

lemma mem_undirNbrsOn {D : Digraph V} {S : Finset V} {v u : V} :
    u ∈ D.undirNbrsOn S v ↔ u ∈ S ∧ D.undirAdj v u := by
  simp [undirNbrsOn]

lemma outNbrsOn_rev (D : Digraph V) (S : Finset V) (v : V) :
    D.rev.outNbrsOn S v = D.inNbrsOn S v := rfl

lemma inNbrsOn_rev (D : Digraph V) (S : Finset V) (v : V) :
    D.rev.inNbrsOn S v = D.outNbrsOn S v := rfl

lemma outDegOn_rev (D : Digraph V) (S : Finset V) (v : V) :
    D.rev.outDegOn S v = D.inDegOn S v := rfl

lemma inDegOn_rev (D : Digraph V) (S : Finset V) (v : V) :
    D.rev.inDegOn S v = D.outDegOn S v := rfl

lemma outNbrsOn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    D.outNbrsOn S₁ v ⊆ D.outNbrsOn S₂ v :=
  Finset.filter_subset_filter _ h

lemma inNbrsOn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    D.inNbrsOn S₁ v ⊆ D.inNbrsOn S₂ v :=
  Finset.filter_subset_filter _ h

lemma undirNbrsOn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    D.undirNbrsOn S₁ v ⊆ D.undirNbrsOn S₂ v :=
  Finset.filter_subset_filter _ h

lemma outDegOn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    D.outDegOn S₁ v ≤ D.outDegOn S₂ v :=
  Finset.card_le_card (D.outNbrsOn_mono h v)

lemma inDegOn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    D.inDegOn S₁ v ≤ D.inDegOn S₂ v :=
  Finset.card_le_card (D.inNbrsOn_mono h v)

lemma totDegOn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    D.totDegOn S₁ v ≤ D.totDegOn S₂ v :=
  Finset.card_le_card (D.undirNbrsOn_mono h v)

lemma undirNbrsOn_eq_union (D : Digraph V) (S : Finset V) (v : V) :
    D.undirNbrsOn S v = D.outNbrsOn S v ∪ D.inNbrsOn S v := by
  ext u
  unfold undirNbrsOn outNbrsOn inNbrsOn undirAdj
  simp only [Finset.mem_filter, Finset.mem_union]
  tauto

lemma totDegOn_eq_add_of_oriented {D : Digraph V} (hD : D.IsOriented) (S : Finset V) (v : V) :
    D.totDegOn S v = D.outDegOn S v + D.inDegOn S v := by
  unfold totDegOn outDegOn inDegOn
  rw [D.undirNbrsOn_eq_union S v, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact hD v u (D.mem_outNbrsOn.mp hu1).2 (D.mem_inNbrsOn.mp hu2).2

lemma sum_outDegOn_eq_sum_inDegOn (D : Digraph V) (S : Finset V) :
    ∑ v ∈ S, D.outDegOn S v = ∑ v ∈ S, D.inDegOn S v := by
  simp only [outDegOn, inDegOn, outNbrsOn, inNbrsOn, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

lemma mem_closedInOn {D : Digraph V} {S X : Finset V} {u : V} :
    u ∈ D.closedInOn S X ↔ u ∈ S ∧ (u ∈ X ∨ ∃ x ∈ X, D.adj u x) := by
  simp [closedInOn, inNbrsOnSet, and_or_left]

lemma mem_closedIn [Fintype V] {D : Digraph V} {X : Finset V} {u : V} :
    u ∈ D.closedIn X ↔ u ∈ X ∨ ∃ x ∈ X, D.adj u x := by
  simp [closedIn, mem_closedInOn]

lemma subset_closedInOn {D : Digraph V} {S X : Finset V} (hX : X ⊆ S) :
    X ⊆ D.closedInOn S X := by
  intro u hu
  exact D.mem_closedInOn.mpr ⟨hX hu, Or.inl hu⟩

lemma closedInOn_subset {D : Digraph V} (S X : Finset V) :
    D.closedInOn S X ⊆ S := by
  intro u hu
  exact (D.mem_closedInOn.mp hu).1

lemma closedInOn_mono {D : Digraph V} {S₁ S₂ X₁ X₂ : Finset V}
    (hS : S₁ ⊆ S₂) (hX : X₁ ⊆ X₂) :
    D.closedInOn S₁ X₁ ⊆ D.closedInOn S₂ X₂ := by
  intro u hu
  rcases D.mem_closedInOn.mp hu with ⟨huS, huX | ⟨x, hx, hadj⟩⟩
  · exact D.mem_closedInOn.mpr ⟨hS huS, Or.inl (hX huX)⟩
  · exact D.mem_closedInOn.mpr ⟨hS huS, Or.inr ⟨x, hX hx, hadj⟩⟩

lemma iterClosedInOn_subset {D : Digraph V} (S : Finset V) :
    ∀ t X, D.iterClosedInOn S t X ⊆ S
  | 0, _ => Finset.inter_subset_left
  | t + 1, X => D.closedInOn_subset S (D.iterClosedInOn S t X)

lemma iterClosedInOn_mono {D : Digraph V} {S₁ S₂ X₁ X₂ : Finset V}
    (hS : S₁ ⊆ S₂) (hX : X₁ ⊆ X₂) :
    ∀ t, D.iterClosedInOn S₁ t X₁ ⊆ D.iterClosedInOn S₂ t X₂
  | 0 => Finset.inter_subset_inter hS hX
  | t + 1 => D.closedInOn_mono hS (D.iterClosedInOn_mono hS hX t)

lemma iterClosedInOn_succ_subset {D : Digraph V} (S : Finset V) (t : ℕ) (X : Finset V) :
    D.iterClosedInOn S t X ⊆ D.iterClosedInOn S (t + 1) X :=
  D.subset_closedInOn (D.iterClosedInOn_subset S t X)

lemma iterClosedInOn_mono_step {D : Digraph V} (S : Finset V) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (X : Finset V) :
    D.iterClosedInOn S t₁ X ⊆ D.iterClosedInOn S t₂ X := by
  induction ht with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (D.iterClosedInOn_succ_subset S _ X)

lemma iterClosedIn_zero [Fintype V] (D : Digraph V) (X : Finset V) :
    D.iterClosedIn 0 X = X := by
  simp [iterClosedIn, iterClosedInOn]

lemma iterClosedIn_one [Fintype V] (D : Digraph V) (X : Finset V) :
    D.iterClosedIn 1 X = D.closedIn X := by
  simp [iterClosedIn, iterClosedInOn, closedIn]

lemma iterClosedIn_succ [Fintype V] (D : Digraph V) (t : ℕ) (X : Finset V) :
    D.iterClosedIn (t + 1) X = D.closedIn (D.iterClosedIn t X) := rfl

lemma iterClosedIn_mono [Fintype V] {D : Digraph V} {X₁ X₂ : Finset V}
    (hX : X₁ ⊆ X₂) (t : ℕ) :
    D.iterClosedIn t X₁ ⊆ D.iterClosedIn t X₂ :=
  D.iterClosedInOn_mono Finset.Subset.rfl hX t

lemma iterClosedIn_mono_step [Fintype V] (D : Digraph V) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (X : Finset V) :
    D.iterClosedIn t₁ X ⊆ D.iterClosedIn t₂ X :=
  D.iterClosedInOn_mono_step Finset.univ ht X

/-! ### Acyclicity and Directed Colorings -/

/-- Step relation restricted to a finite vertex subset `S`. -/
def stepIn (D : Digraph V) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ D.adj x y

/-- A subset `S` induces a directed acyclic subgraph (no directed closed walks). -/
def IsAcyclic (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v, ¬ Relation.TransGen (D.stepIn S) v v

/-- An independent set (no internal arcs). -/
def IsIndep (D : Digraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ D.adj u v

/-- An acyclic `k`-coloring on a subset `S`. -/
def IsAcyclicColoringOn (D : Digraph V) (S : Finset V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ i : Fin k, D.IsAcyclic (S.filter (fun v => c v = i))

/-- A global acyclic `k`-coloring of `D`. -/
def IsAcyclicColoring [Fintype V] (D : Digraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  D.IsAcyclicColoringOn Finset.univ k c

private lemma transGen_mono {r s : V → V → Prop} (h : ∀ a b, r a b → s a b) {a b : V}
    (hr : Relation.TransGen r a b) : Relation.TransGen s a b := by
  induction hr with
  | single hab => exact Relation.TransGen.single (h _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (h _ _ hbc)

lemma IsAcyclic.mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (hA : D.IsAcyclic S₂) : D.IsAcyclic S₁ := by
  intro v hv
  exact hA v (transGen_mono (fun _ _ hxy => ⟨h hxy.1, h hxy.2.1, hxy.2.2⟩) hv)

lemma isAcyclic_of_sub {D₁ D₂ : Digraph V} (hle : ∀ u v, D₁.adj u v → D₂.adj u v)
    {S : Finset V} (hA : D₂.IsAcyclic S) : D₁.IsAcyclic S := by
  intro v hv
  exact hA v (transGen_mono (fun _ _ hxy => ⟨hxy.1, hxy.2.1, hle _ _ hxy.2.2⟩) hv)

lemma isAcyclic_empty (D : Digraph V) : D.IsAcyclic ∅ := by
  intro v hv
  cases hv with
  | single h => exact Finset.notMem_empty _ h.1
  | tail _ h => exact Finset.notMem_empty _ h.2.1

lemma isAcyclic_of_isIndep {D : Digraph V} {S : Finset V} (hI : D.IsIndep S) :
    D.IsAcyclic S := by
  intro v hv
  cases hv with
  | single h => exact hI _ h.1 _ h.2.1 h.2.2
  | tail _ h => exact hI _ h.1 _ h.2.1 h.2.2

lemma isAcyclic_rev_iff (D : Digraph V) (S : Finset V) :
    D.rev.IsAcyclic S ↔ D.IsAcyclic S := by
  have flip_step : ∀ {r : V → V → Prop} {a b : V},
      Relation.TransGen r a b → Relation.TransGen (fun x y => r y x) b a := by
    intro r a b h
    induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.trans (Relation.TransGen.single hbc) ih
  constructor <;> intro hA v hv
  · exact hA v (transGen_mono (fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩) (flip_step hv))
  · exact hA v (transGen_mono (fun _ _ h => ⟨h.2.1, h.1, h.2.2⟩) (flip_step hv))

private lemma transGen_first_step {r : V → V → Prop} {a b : V}
    (h : Relation.TransGen r a b) : ∃ c, r a c := by
  induction h with
  | single hab => exact ⟨_, hab⟩
  | tail _ _ ih => exact ih

lemma isAcyclic_insert_of_no_out {D : Digraph V} {S : Finset V} {v : V}
    (hA : D.IsAcyclic S) (hout : ∀ u ∈ S, ¬ D.adj v u) :
    D.IsAcyclic (insert v S) := by
  have no_out_ins : ∀ {x y : V}, D.stepIn (insert v S) x y → x ≠ v := by
    intro x y hxy hx
    subst hx
    rcases Finset.mem_insert.mp hxy.2.1 with hEq | hyS
    · rw [hEq] at hxy; exact D.loopless _ hxy.2.2
    · exact hout y hyS hxy.2.2
  have lift : ∀ {a b : V}, Relation.TransGen (D.stepIn (insert v S)) a b →
      b ≠ v → Relation.TransGen (D.stepIn S) a b := by
    intro a b h hb
    induction h with
    | single hab =>
      have ha : _ ≠ v := no_out_ins hab
      exact Relation.TransGen.single
        ⟨(Finset.mem_insert.mp hab.1).resolve_left ha,
          (Finset.mem_insert.mp hab.2.1).resolve_left hb, hab.2.2⟩
    | tail _ hbc ih =>
      have hmid : _ ≠ v := no_out_ins hbc
      exact Relation.TransGen.tail (ih hmid)
        ⟨(Finset.mem_insert.mp hbc.1).resolve_left hmid,
          (Finset.mem_insert.mp hbc.2.1).resolve_left hb, hbc.2.2⟩
  intro x hx
  obtain ⟨_, hstep⟩ := transGen_first_step hx
  exact hA x (lift hx (no_out_ins hstep))

lemma isAcyclic_insert_of_no_in {D : Digraph V} {S : Finset V} {v : V}
    (hA : D.IsAcyclic S) (hin : ∀ u ∈ S, ¬ D.adj u v) :
    D.IsAcyclic (insert v S) := by
  rw [← D.isAcyclic_rev_iff]
  exact D.rev.isAcyclic_insert_of_no_out ((D.isAcyclic_rev_iff S).mpr hA) hin

/-- Every nonempty finite acyclic vertex set has a sink (a vertex with no internal out-arc). -/
lemma exists_sink_of_isAcyclic {D : Digraph V} {S : Finset V}
    (hS : S.Nonempty) (hA : D.IsAcyclic S) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ D.adj x y := by
  by_contra h
  push Not at h
  choose f hfS hfadj using h
  rcases hS with ⟨x0, hx0⟩
  let seq : ℕ → {v // v ∈ S} := fun n =>
    Nat.rec ⟨x0, hx0⟩ (fun _ cur => ⟨f cur.1 cur.2, hfS cur.1 cur.2⟩) n
  have hstep : ∀ n, D.stepIn S (seq n).1 (seq (n + 1)).1 := fun n =>
    ⟨(seq n).2, hfS (seq n).1 (seq n).2, hfadj (seq n).1 (seq n).2⟩
  have hreach : ∀ i j, i < j → Relation.TransGen (D.stepIn S) (seq i).1 (seq j).1 := by
    intro i j hij
    induction hij with
    | refl => exact Relation.TransGen.single (hstep i)
    | step _ ih => exact Relation.TransGen.tail ih (hstep _)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hcyc := hreach i j hlt
    rw [heq] at hcyc
    exact hA (seq j).1 hcyc
  · have hcyc := hreach j i hgt
    rw [heq] at hcyc
    exact hA (seq j).1 hcyc

/-- Every oriented subset of maximum undirected degree `≤ 1` is acyclic. -/
lemma isAcyclic_of_totDegOn_le_one {D : Digraph V} (hD : D.IsOriented) {S : Finset V}
    (hdeg : ∀ v ∈ S, D.totDegOn S v ≤ 1) : D.IsAcyclic S := by
  intro v hv
  cases hv with
  | single h => exact D.loopless v h.2.2
  | @tail u _ hvu huv =>
    have hfirst : ∃ w, D.stepIn S v w := transGen_first_step hvu
    rcases hfirst with ⟨w, hw⟩
    have hw_mem : w ∈ D.undirNbrsOn S v := D.mem_undirNbrsOn.mpr ⟨hw.2.1, Or.inl hw.2.2⟩
    have hu_mem : u ∈ D.undirNbrsOn S v := D.mem_undirNbrsOn.mpr ⟨huv.1, Or.inr huv.2.2⟩
    have hwu : w ≠ u := by
      rintro rfl
      exact hD v w hw.2.2 huv.2.2
    have hcard : 2 ≤ D.totDegOn S v := by
      have hsub : ({w, u} : Finset V) ⊆ D.undirNbrsOn S v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hw_mem
        · rw [Finset.mem_singleton.mp hx]; exact hu_mem
      calc 2 = ({w, u} : Finset V).card := (Finset.card_pair hwu).symm
        _ ≤ D.totDegOn S v := Finset.card_le_card hsub
    have hle := hdeg v hw.1
    omega

/-- Characterizing `TransGen` by finite directed walks of positive length. -/
lemma transGen_iff_exists_walk {r : V → V → Prop} {a b : V} :
    Relation.TransGen r a b ↔
      ∃ (k : ℕ) (f : ℕ → V), 0 < k ∧ f 0 = a ∧ f k = b ∧ ∀ i < k, r (f i) (f (i + 1)) := by
  constructor
  · intro h
    induction h with
    | @single y hab =>
      refine ⟨1, fun i => if i = 0 then a else y, Nat.one_pos, rfl, rfl, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst this
      simpa using hab
    | @tail y z _ hyz ih =>
      rcases ih with ⟨k, f, hk, hf0, hfk, hstep⟩
      refine ⟨k + 1, fun i => if i ≤ k then f i else z, by omega, ?_, ?_, ?_⟩
      · simp
        exact hf0
      · simp
      · intro i hi
        by_cases hik : i < k
        · have h1 : i ≤ k := by omega
          have h2 : i + 1 ≤ k := by omega
          simp only [h1, h2, ↓reduceIte]
          exact hstep i hik
        · have hik' : i = k := by omega
          subst hik'
          simp only [le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega]
          rw [hfk]
          exact hyz
  · rintro ⟨k, f, hk, rfl, rfl, hstep⟩
    suffices ∀ m, 0 < m → m ≤ k → Relation.TransGen r (f 0) (f m) from this k hk le_rfl
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        exact Relation.TransGen.single (hstep 0 (by omega))
      · exact Relation.TransGen.tail (ih (by omega) (by omega)) (hstep m (by omega))

/-- Cut-vertex acyclicity gluing: if `A ∩ B ⊆ {x}` and there are no arcs between
`A \ B` and `B \ A`, then acyclicity on `A` and `B` implies acyclicity on `A ∪ B`. -/
lemma isAcyclic_union_of_cut {D : Digraph V} {A B : Finset V} {x : V}
    (hinter : ∀ y, y ∈ A → y ∈ B → y = x)
    (hcross : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ D.undirAdj a b)
    (hA : D.IsAcyclic A) (hB : D.IsAcyclic B) :
    D.IsAcyclic (A ∪ B) := by
  by_contra hnot
  unfold IsAcyclic at hnot
  push Not at hnot
  have hex : ∃ k > 0, ∃ f : ℕ → V, f k = f 0 ∧ ∀ i < k, D.stepIn (A ∪ B) (f i) (f (i + 1)) := by
    rcases hnot with ⟨v, hv⟩
    rcases (transGen_iff_exists_walk).mp hv with ⟨k, f, hk, hf0, hfk, hstep⟩
    exact ⟨k, hk, f, hfk.trans hf0.symm, hstep⟩
  let k := Nat.find hex
  rcases Nat.find_spec hex with ⟨hk_pos, f, hfk, hstep⟩
  have hk_min : ∀ m < k, 0 < m →
      ¬ ∃ g : ℕ → V, g m = g 0 ∧ ∀ i < m, D.stepIn (A ∪ B) (g i) (g (i + 1)) :=
    fun m hmk hm0 hg => Nat.find_min hex hmk ⟨hm0, hg⟩
  by_cases hsubA : ∀ i < k, f i ∈ A
  · apply hA (f 0)
    rw [transGen_iff_exists_walk]
    refine ⟨k, f, hk_pos, rfl, hfk, fun i hi => ?_⟩
    have hi1 : f (i + 1) ∈ A := by
      by_cases hlt : i + 1 < k
      · exact hsubA (i + 1) hlt
      · have : i + 1 = k := by omega
        rw [this, hfk]; exact hsubA 0 hk_pos
    exact ⟨hsubA i hi, hi1, (hstep i hi).2.2⟩
  by_cases hsubB : ∀ i < k, f i ∈ B
  · apply hB (f 0)
    rw [transGen_iff_exists_walk]
    refine ⟨k, f, hk_pos, rfl, hfk, fun i hi => ?_⟩
    have hi1 : f (i + 1) ∈ B := by
      by_cases hlt : i + 1 < k
      · exact hsubB (i + 1) hlt
      · have : i + 1 = k := by omega
        rw [this, hfk]; exact hsubB 0 hk_pos
    exact ⟨hsubB i hi, hi1, (hstep i hi).2.2⟩
  push Not at hsubA hsubB
  rcases hsubA with ⟨ib, hib, hfb_notA⟩
  rcases hsubB with ⟨ia, hia, hfa_notB⟩
  have hiab : ia ≠ ib := by
    rintro rfl
    exact hfb_notA ((Finset.mem_union.mp (hstep ia hia).1).resolve_right hfa_notB)
  let fp : ℕ → V := fun n => f (n % k)
  have hfp_step : ∀ n, D.stepIn (A ∪ B) (fp n) (fp (n + 1)) := by
    intro n
    have hlt : n % k < k := Nat.mod_lt n hk_pos
    by_cases hlast : n % k + 1 < k
    · have hmod : (n + 1) % k = n % k + 1 := by
        conv_lhs => rw [← Nat.div_add_mod n k]
        rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
      simp only [fp, hmod]
      exact hstep (n % k) hlt
    · have hlast' : n % k + 1 = k := by omega
      have hmod : (n + 1) % k = 0 := by
        have hdm := Nat.div_add_mod n k
        have hmul : n + 1 = k * (n / k + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
      simp only [fp, hmod]
      have hs := hstep (n % k) hlt
      rw [hlast', hfk] at hs
      exact hs
  have hfp_in : ∀ n, fp n ∈ A ∪ B := fun n => (hfp_step n).1
  have hfp_ia : fp ia ∈ A ∧ fp ia ∉ B := by
    have hmem : fp ia ∈ A ∪ B := hfp_in ia
    have hmod : ia % k = ia := Nat.mod_eq_of_lt hia
    simp only [fp, hmod] at hmem ⊢
    exact ⟨(Finset.mem_union.mp hmem).resolve_right hfa_notB, hfa_notB⟩
  let ib' : ℕ := if ia < ib then ib else ib + k
  have hib'_gt : ia < ib' := by
    dsimp only [ib']
    split_ifs <;> omega
  have hib'_lt : ib' < ia + k := by
    dsimp only [ib']
    split_ifs <;> omega
  have hfp_ib' : fp ib' ∈ B ∧ fp ib' ∉ A := by
    have hmod : ib' % k = ib := by
      dsimp only [ib']
      split_ifs
      · exact Nat.mod_eq_of_lt hib
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hib]
    have hmem : fp ib' ∈ A ∪ B := hfp_in ib'
    simp only [fp, hmod] at hmem ⊢
    exact ⟨(Finset.mem_union.mp hmem).resolve_left hfb_notA, hfb_notA⟩
  have hfp_iak : fp (ia + k) ∈ A ∧ fp (ia + k) ∉ B := by
    have hmod : (ia + k) % k = ia % k := Nat.add_mod_right ia k
    simpa [fp, hmod] using hfp_ia
  -- Find first visit to `B` after `ia` (must be `x`), and first visit to `A` after `ib'` (`x`).
  have hex1 : ∃ d, ia < ia + d ∧ fp (ia + d) ∈ B := ⟨ib' - ia, by omega, by
    simpa [show ia + (ib' - ia) = ib' by omega] using hfp_ib'.1⟩
  let d1 := Nat.find hex1
  have hd1_spec := Nat.find_spec hex1
  have hd1_pos : 0 < d1 := by omega
  have hd1_le : ia + d1 ≤ ib' := by
    by_contra hgt
    have := Nat.find_min hex1 (show ib' - ia < d1 by omega)
    exact this ⟨by omega, by simpa [show ia + (ib' - ia) = ib' by omega] using hfp_ib'.1⟩
  have hprev1_notB : fp (ia + d1 - 1) ∉ B := by
    by_cases h1 : d1 = 1
    · simpa [h1] using hfp_ia.2
    · intro hBmem
      have := Nat.find_min hex1 (show d1 - 1 < d1 by omega)
      exact this ⟨by omega, by simpa [show ia + (d1 - 1) = ia + d1 - 1 by omega] using hBmem⟩
  have hprev1_A : fp (ia + d1 - 1) ∈ A :=
    (Finset.mem_union.mp (hfp_in (ia + d1 - 1))).resolve_right hprev1_notB
  have ht1_A : fp (ia + d1) ∈ A := by
    by_contra hnotA
    have hs := hfp_step (ia + d1 - 1)
    rw [show ia + d1 - 1 + 1 = ia + d1 by omega] at hs
    exact hcross _ hprev1_A hprev1_notB _ hd1_spec.2 hnotA (Or.inl hs.2.2)
  have ht1_eq : fp (ia + d1) = x := hinter _ ht1_A hd1_spec.2
  have ht1_lt : ia + d1 < ib' := by
    rcases lt_or_eq_of_le hd1_le with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at ht1_A; exact hfp_ib'.2 ht1_A
  have hex2 : ∃ d, ib' < ib' + d ∧ fp (ib' + d) ∈ A := ⟨ia + k - ib', by omega, by
    simpa [show ib' + (ia + k - ib') = ia + k by omega] using hfp_iak.1⟩
  let d2 := Nat.find hex2
  have hd2_spec := Nat.find_spec hex2
  have hd2_pos : 0 < d2 := by omega
  have hd2_le : ib' + d2 ≤ ia + k := by
    by_contra hgt
    have := Nat.find_min hex2 (show ia + k - ib' < d2 by omega)
    exact this ⟨by omega, by simpa [show ib' + (ia + k - ib') = ia + k by omega] using hfp_iak.1⟩
  have hprev2_notA : fp (ib' + d2 - 1) ∉ A := by
    by_cases h1 : d2 = 1
    · simpa [h1] using hfp_ib'.2
    · intro hAmem
      have := Nat.find_min hex2 (show d2 - 1 < d2 by omega)
      exact this ⟨by omega, by simpa [show ib' + (d2 - 1) = ib' + d2 - 1 by omega] using hAmem⟩
  have hprev2_B : fp (ib' + d2 - 1) ∈ B :=
    (Finset.mem_union.mp (hfp_in (ib' + d2 - 1))).resolve_left hprev2_notA
  have ht2_B : fp (ib' + d2) ∈ B := by
    by_contra hnotB
    have hs := hfp_step (ib' + d2 - 1)
    rw [show ib' + d2 - 1 + 1 = ib' + d2 by omega] at hs
    exact hcross _ hd2_spec.2 hnotB _ hprev2_B hprev2_notA (Or.inr hs.2.2)
  have ht2_eq : fp (ib' + d2) = x := hinter _ hd2_spec.2 ht2_B
  have ht2_lt : ib' + d2 < ia + k := by
    rcases lt_or_eq_of_le hd2_le with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at ht2_B; exact hfp_iak.2 ht2_B
  let t1 := ia + d1
  let t2 := ib' + d2
  have hm_pos : 0 < t2 - t1 := by omega
  have hm_lt : t2 - t1 < k := by omega
  refine hk_min (t2 - t1) hm_lt hm_pos ⟨fun i => fp (t1 + i), ?_, fun i _ => ?_⟩
  · dsimp only
    rw [show t1 + (t2 - t1) = t2 by omega, Nat.add_zero]
    exact ht2_eq.trans ht1_eq.symm
  · simpa [Nat.add_assoc] using hfp_step (t1 + i)

lemma isAcyclicColoringOn_mono {D : Digraph V} {S₁ S₂ : Finset V} {k : ℕ} {c : V → Fin k}
    (h : S₁ ⊆ S₂) (hc : D.IsAcyclicColoringOn S₂ k c) : D.IsAcyclicColoringOn S₁ k c :=
  fun i => (hc i).mono (Finset.filter_subset_filter _ h)

lemma isAcyclicColoringOn_rev_iff (D : Digraph V) (S : Finset V) (k : ℕ) (c : V → Fin k) :
    D.rev.IsAcyclicColoringOn S k c ↔ D.IsAcyclicColoringOn S k c :=
  forall_congr' (fun _ => D.isAcyclic_rev_iff _)

lemma isAcyclicColoringOn_comp_equiv {D : Digraph V} {S : Finset V} {k : ℕ} {c : V → Fin k}
    (e : Fin k ≃ Fin k) (hc : D.IsAcyclicColoringOn S k c) :
    D.IsAcyclicColoringOn S k (e ∘ c) := by
  intro i
  have hfilt : S.filter (fun v => (e ∘ c) v = i) = S.filter (fun v => c v = e.symm i) := by
    ext v
    simp [Function.comp, e.eq_symm_apply]
  rw [hfilt]
  exact hc (e.symm i)

lemma exists_acyclicColoringOn_of_cut {D : Digraph V} {A B : Finset V} {x : V} {k : ℕ}
    (hinter : ∀ y, y ∈ A → y ∈ B → y = x)
    (hcross : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ D.undirAdj a b)
    (hA : ∃ cA : V → Fin k, D.IsAcyclicColoringOn A k cA)
    (hB : ∃ cB : V → Fin k, D.IsAcyclicColoringOn B k cB) :
    ∃ c : V → Fin k, D.IsAcyclicColoringOn (A ∪ B) k c := by
  rcases hA with ⟨cA, hcA⟩
  rcases hB with ⟨cB, hcB⟩
  let e : Fin k ≃ Fin k := Equiv.swap (cB x) (cA x)
  let cB' : V → Fin k := e ∘ cB
  have hcB' : D.IsAcyclicColoringOn B k cB' := D.isAcyclicColoringOn_comp_equiv e hcB
  have hagree : cB' x = cA x := by simp [cB', e]
  let c : V → Fin k := fun v => if v ∈ A then cA v else cB' v
  refine ⟨c, fun i => ?_⟩
  have hdecomp : (A ∪ B).filter (fun v => c v = i) =
      A.filter (fun v => cA v = i) ∪ B.filter (fun v => cB' v = i) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, c]
    by_cases hvA : v ∈ A
    · simp only [hvA, ↓reduceIte, true_or, true_and]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨hvB, h⟩)
        · exact h
        · have hvx : v = x := hinter v hvA hvB
          subst hvx; rw [← hagree]; exact h
    · simp only [hvA, ↓reduceIte, false_or, false_and]
  rw [hdecomp]
  refine D.isAcyclic_union_of_cut (x := x) ?_ ?_ (hcA i) (hcB' i)
  · intro y hyA hyB
    exact hinter y (Finset.mem_filter.mp hyA).1 (Finset.mem_filter.mp hyB).1
  · intro a haA haNotB b hbB hbNotA
    have haA' : a ∈ A := (Finset.mem_filter.mp haA).1
    have hbB' : b ∈ B := (Finset.mem_filter.mp hbB).1
    have haNotB' : a ∉ B := by
      intro haB
      have hax : a = x := hinter a haA' haB
      subst hax
      exact haNotB (Finset.mem_filter.mpr ⟨haB, hagree.trans (Finset.mem_filter.mp haA).2⟩)
    have hbNotA' : b ∉ A := by
      intro hbA
      have hbx : b = x := hinter b hbA hbB'
      subst hbx
      exact hbNotA (Finset.mem_filter.mpr ⟨hbA, hagree.symm.trans (Finset.mem_filter.mp hbB).2⟩)
    exact hcross a haA' haNotB' b hbB' hbNotA'

/-! ### Kernels, Kernel-Perfect Sets, Richardson's Theorem & Target Lemma -/

/-- `K` is a kernel of `D` restricted to `S`. -/
def IsKernelOn (D : Digraph V) (S K : Finset V) : Prop :=
  K ⊆ S ∧ D.IsIndep K ∧ S ⊆ D.closedInOn S K

/-- `K` is a global kernel of `D`. -/
def IsKernel [Fintype V] (D : Digraph V) (K : Finset V) : Prop :=
  D.IsKernelOn Finset.univ K

/-- `T` is kernel-perfect in `D`: every subset `U ⊆ T` induces a subdigraph with a kernel. -/
def IsKernelPerfect (D : Digraph V) (T : Finset V) : Prop :=
  ∀ U ⊆ T, ∃ K, D.IsKernelOn U K

/-- `Q` is a `t`-step quasi-kernel of `D` restricted to `S`. -/
def IsQuasiKernelOn (D : Digraph V) (S : Finset V) (t : ℕ) (Q : Finset V) : Prop :=
  Q ⊆ S ∧ D.IsIndep Q ∧ S ⊆ D.iterClosedInOn S t Q

/-- `Q` is a global `t`-step quasi-kernel of `D`. -/
def IsQuasiKernel [Fintype V] (D : Digraph V) (t : ℕ) (Q : Finset V) : Prop :=
  D.IsQuasiKernelOn Finset.univ t Q

lemma isKernelOn_iff_quasiKernelOn_one (D : Digraph V) (S K : Finset V) :
    D.IsKernelOn S K ↔ D.IsQuasiKernelOn S 1 K := by
  constructor <;> rintro ⟨hsub, hind, habs⟩
  · refine ⟨hsub, hind, ?_⟩
    simpa [iterClosedInOn, Finset.inter_eq_right.mpr hsub] using habs
  · refine ⟨hsub, hind, ?_⟩
    simpa [iterClosedInOn, Finset.inter_eq_right.mpr hsub] using habs

lemma isQuasiKernel_mono_step [Fintype V] {D : Digraph V} {t₁ t₂ : ℕ} {Q : Finset V}
    (ht : t₁ ≤ t₂) (hQ : D.IsQuasiKernel t₁ Q) : D.IsQuasiKernel t₂ Q :=
  ⟨hQ.1, hQ.2.1, hQ.2.2.trans (D.iterClosedIn_mono_step ht Q)⟩

/-- Every finite subset whose asymmetric part is acyclic admits a kernel (even with digons). -/
theorem exists_kernelOn_of_asym_isAcyclic (D : Digraph V) (S : Finset V)
    (hA : D.asym.IsAcyclic S) : ∃ K, D.IsKernelOn S K := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hxS, hxsink⟩ := D.asym.exists_sink_of_isAcyclic hne hA
      let S' : Finset V := S.filter (fun y => y ≠ x ∧ ¬ D.adj y x)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hx_not_S' : x ∉ S' := by simp [S']
      have hcard_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card ⟨hS'_sub, fun h => hx_not_S' (h hxS)⟩
      obtain ⟨K', hK'_sub, hK'_ind, hK'_abs⟩ := ih S'.card hcard_lt S' (hA.mono hS'_sub) rfl
      refine ⟨insert x K', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hxS (hK'_sub.trans hS'_sub)
      · intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | huK
        · rcases Finset.mem_insert.mp hv with rfl | hvK
          · exact D.loopless _ hadj
          · have hvS' := Finset.mem_filter.mp (hK'_sub hvK)
            have hvu : D.adj v u := by
              by_contra hnot
              exact hxsink v hvS'.1 ⟨hadj, hnot⟩
            exact hvS'.2.2 hvu
        · rcases Finset.mem_insert.mp hv with rfl | hvK
          · exact (Finset.mem_filter.mp (hK'_sub huK)).2.2 hadj
          · exact hK'_ind u huK v hvK hadj
      · intro z hzS
        by_cases hzx : z = x
        · subst hzx
          exact D.mem_closedInOn.mpr ⟨hzS, Or.inl (Finset.mem_insert_self z K')⟩
        · by_cases hzx_adj : D.adj z x
          · exact D.mem_closedInOn.mpr
              ⟨hzS, Or.inr ⟨x, Finset.mem_insert_self x K', hzx_adj⟩⟩
          · have hzS' : z ∈ S' := Finset.mem_filter.mpr ⟨hzS, hzx, hzx_adj⟩
            exact D.closedInOn_mono hS'_sub (Finset.subset_insert x K') (hK'_abs hzS')
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
        Finset.empty_subset _⟩

/-- **Richardson's Kernel-Perfectness Theorem for Asymmetric DAGs**:
every subset `T` whose asymmetric arc subgraph is acyclic is kernel-perfect in `D`. -/
theorem Richardson_asym_dag_kp (D : Digraph V) (T : Finset V)
    (hA : D.asym.IsAcyclic T) : D.IsKernelPerfect T :=
  fun U hUT => D.exists_kernelOn_of_asym_isAcyclic U (hA.mono hUT)

/-- **Chvátal–Lovász Existence Theorem**: every finite induced subdigraph has a 2-step QK. -/
theorem exists_quasiKernelOn_two (D : Digraph V) (S : Finset V) :
    ∃ Q, D.IsQuasiKernelOn S 2 Q := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x, hxS⟩
      let S' : Finset V := S.filter (fun y => y ≠ x ∧ ¬ D.adj y x)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hx_not_S' : x ∉ S' := by simp [S']
      have hcard_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card ⟨hS'_sub, fun h => hx_not_S' (h hxS)⟩
      obtain ⟨R, hR_sub, hR_ind, hR_abs⟩ := ih S'.card hcard_lt S' rfl
      have hR_subS : R ⊆ S := hR_sub.trans hS'_sub
      by_cases hxr : ∃ r ∈ R, D.adj x r
      · rcases hxr with ⟨r, hrR, hxr_adj⟩
        refine ⟨R, hR_subS, hR_ind, ?_⟩
        intro z hzS
        have hxB1 : x ∈ D.iterClosedInOn S 1 R := by
          rw [iterClosedInOn, D.mem_closedInOn]
          exact ⟨hxS, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hR_subS hrR, hrR⟩, hxr_adj⟩⟩
        by_cases hzx : z = x
        · subst hzx
          exact D.iterClosedInOn_succ_subset S 1 R hxB1
        · by_cases hzx_adj : D.adj z x
          · rw [iterClosedInOn, D.mem_closedInOn]
            exact ⟨hzS, Or.inr ⟨x, hxB1, hzx_adj⟩⟩
          · have hzS' : z ∈ S' := Finset.mem_filter.mpr ⟨hzS, hzx, hzx_adj⟩
            exact D.iterClosedInOn_mono hS'_sub Finset.Subset.rfl 2 (hR_abs hzS')
      · push Not at hxr
        refine ⟨insert x R, Finset.insert_subset hxS hR_subS, ?_, ?_⟩
        · intro u hu v hv hadj
          rcases Finset.mem_insert.mp hu with rfl | huR
          · rcases Finset.mem_insert.mp hv with rfl | hvR
            · exact D.loopless _ hadj
            · exact hxr v hvR hadj
          · rcases Finset.mem_insert.mp hv with rfl | hvR
            · exact (Finset.mem_filter.mp (hR_sub huR)).2.2 hadj
            · exact hR_ind u huR v hvR hadj
        · intro z hzS
          have hxB0 : x ∈ D.iterClosedInOn S 0 (insert x R) :=
            Finset.mem_inter.mpr ⟨hxS, Finset.mem_insert_self x R⟩
          have hxB1 : x ∈ D.iterClosedInOn S 1 (insert x R) :=
            D.iterClosedInOn_succ_subset S 0 (insert x R) hxB0
          by_cases hzx : z = x
          · rw [hzx]
            exact D.iterClosedInOn_succ_subset S 1 (insert x R) hxB1
          · by_cases hzx_adj : D.adj z x
            · rw [iterClosedInOn, D.mem_closedInOn]
              exact ⟨hzS, Or.inr ⟨x, hxB1, hzx_adj⟩⟩
            · have hzS' : z ∈ S' := Finset.mem_filter.mpr ⟨hzS, hzx, hzx_adj⟩
              exact D.iterClosedInOn_mono hS'_sub (Finset.subset_insert x R) 2 (hR_abs hzS')
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
        Finset.empty_subset _⟩

/-- **Target Lemma (Extension Form)**: given any 2-QK `R` of `D[V \ B(T)]` and any kernel `K`
of `D[T \ I(R)]`, their union `Q = K ∪ R` is a 2-QK of `D` satisfying `T ⊆ B(Q)` and
`Disjoint Q (I(T) \ T)`. -/
theorem target_lemma_extend [Fintype V] (D : Digraph V) (T R K : Finset V)
    (hR : D.IsQuasiKernelOn (Finset.univ \ D.closedIn T) 2 R)
    (hK : D.IsKernelOn (T \ D.inNbrsSet R) K) :
    D.IsQuasiKernel 2 (K ∪ R) ∧
      T ⊆ D.closedIn (K ∪ R) ∧
      Disjoint (K ∪ R) (D.inNbrsSet T \ T) := by
  rcases hR with ⟨hR_sub, hR_ind, hR_abs⟩
  rcases hK with ⟨hK_sub, hK_ind, hK_abs⟩
  have hK_T : K ⊆ T := hK_sub.trans Finset.sdiff_subset
  have hind : D.IsIndep (K ∪ R) := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huK | huR
    · rcases Finset.mem_union.mp hv with hvK | hvR
      · exact hK_ind u huK v hvK hadj
      · have hu_notI : u ∉ D.inNbrsSet R := (Finset.mem_sdiff.mp (hK_sub huK)).2
        exact hu_notI (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨v, hvR, hadj⟩⟩)
    · rcases Finset.mem_union.mp hv with hvK | hvR
      · have hu_notB : u ∉ D.closedIn T := (Finset.mem_sdiff.mp (hR_sub huR)).2
        exact hu_notB (D.mem_closedIn.mpr (Or.inr ⟨v, hK_T hvK, hadj⟩))
      · exact hR_ind u huR v hvR hadj
  have hT_cov : T ⊆ D.closedIn (K ∪ R) := by
    intro t htT
    by_cases htIR : t ∈ D.inNbrsSet R
    · rcases (Finset.mem_filter.mp htIR).2 with ⟨r, hrR, htr⟩
      exact D.mem_closedIn.mpr (Or.inr ⟨r, Finset.mem_union_right K hrR, htr⟩)
    · have htU : t ∈ T \ D.inNbrsSet R := Finset.mem_sdiff.mpr ⟨htT, htIR⟩
      have hcov := hK_abs htU
      exact D.closedInOn_mono (Finset.subset_univ _) (Finset.subset_union_left) hcov
  have hdisj : Disjoint (K ∪ R) (D.inNbrsSet T \ T) := by
    rw [Finset.disjoint_left]
    intro u huKR huIT
    rcases Finset.mem_sdiff.mp huIT with ⟨huI, huNotT⟩
    rcases Finset.mem_union.mp huKR with huK | huR
    · exact huNotT (hK_T huK)
    · have hu_notB : u ∉ D.closedIn T := (Finset.mem_sdiff.mp (hR_sub huR)).2
      rcases (Finset.mem_filter.mp huI).2 with ⟨t, htT, hut⟩
      exact hu_notB (D.mem_closedIn.mpr (Or.inr ⟨t, htT, hut⟩))
  have hall : Finset.univ ⊆ D.iterClosedIn 2 (K ∪ R) := by
    intro v _
    by_cases hvB : v ∈ D.closedIn T
    · rcases D.mem_closedIn.mp hvB with hvT | ⟨t, htT, hvt⟩
      · have hv1 : v ∈ D.iterClosedIn 1 (K ∪ R) := by
          rw [D.iterClosedIn_one]; exact hT_cov hvT
        exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) (K ∪ R) hv1
      · have ht1 : t ∈ D.iterClosedIn 1 (K ∪ R) := by
          rw [D.iterClosedIn_one]; exact hT_cov htT
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨t, ht1, hvt⟩
    · have hvRem : v ∈ Finset.univ \ D.closedIn T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩
      exact D.iterClosedInOn_mono (Finset.subset_univ _) Finset.subset_union_right 2 (hR_abs hvRem)
  exact ⟨⟨Finset.subset_univ _, hind, hall⟩, hT_cov, hdisj⟩

/-- **Target Lemma**: for every kernel-perfect subset `T`, there exists a classical 2-QK `Q`
covering `T` directly (`T ⊆ B(Q)`) and avoiding all external predecessors `I(T) \ T`. -/
theorem target_lemma [Fintype V] (D : Digraph V) (T : Finset V) (hT : D.IsKernelPerfect T) :
    ∃ Q, D.IsQuasiKernel 2 Q ∧ T ⊆ D.closedIn Q ∧ Disjoint Q (D.inNbrsSet T \ T) := by
  obtain ⟨R, hR⟩ := D.exists_quasiKernelOn_two (Finset.univ \ D.closedIn T)
  obtain ⟨K, hK⟩ := hT (T \ D.inNbrsSet R) Finset.sdiff_subset
  exact ⟨K ∪ R, D.target_lemma_extend T R K hR hK⟩

/-! ## Section 2: Universal Hole-Rotation & Cyclic Lap-Rotation Engine -/

/-- A valid hole-move step `u ⇝ v` inside `(S, k)`: moving the hole from `u` to `v`
is unconditionally valid across a tight `k`-element out- or in-neighborhood of `u`. -/
def IsHoleStepOn (D : Digraph V) (S : Finset V) (k : ℕ) (u v : V) : Prop :=
  (D.adj u v ∧ D.outDegOn S u = k) ∨ (D.adj v u ∧ D.inDegOn S u = k)

lemma hole_coloring_out_surj {D : Digraph V} {S : Finset V} {k : ℕ} {v : V} {c : V → Fin k}
    (hno : ¬ ∃ c' : V → Fin k, D.IsAcyclicColoringOn S k c')
    (hv : v ∈ S) (hc : D.IsAcyclicColoringOn (S.erase v) k c) :
    ∀ a : Fin k, ∃ u ∈ D.outNbrsOn S v, c u = a := by
  intro a
  by_contra h
  push Not at h
  let c' : V → Fin k := Function.update c v a
  apply hno
  refine ⟨c', fun i => ?_⟩
  by_cases hia : i = a
  · subst hia
    have hfilt : S.filter (fun x => c' x = i) =
        insert v ((S.erase v).filter (fun x => c x = i)) := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [c', hv]
      · simp [c', hxv]
    rw [hfilt]
    refine D.isAcyclic_insert_of_no_out (hc i) ?_
    intro u hu hadj
    have hu' := Finset.mem_filter.mp hu
    exact h u (D.mem_outNbrsOn.mpr ⟨(Finset.mem_erase.mp hu'.1).2, hadj⟩) hu'.2
  · have hfilt : S.filter (fun x => c' x = i) = (S.erase v).filter (fun x => c x = i) := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [c', Ne.symm hia]
      · simp [c', hxv]
    rw [hfilt]
    exact hc i

lemma hole_coloring_in_surj {D : Digraph V} {S : Finset V} {k : ℕ} {v : V} {c : V → Fin k}
    (hno : ¬ ∃ c' : V → Fin k, D.IsAcyclicColoringOn S k c')
    (hv : v ∈ S) (hc : D.IsAcyclicColoringOn (S.erase v) k c) :
    ∀ a : Fin k, ∃ u ∈ D.inNbrsOn S v, c u = a := by
  have hno' : ¬ ∃ c' : V → Fin k, D.rev.IsAcyclicColoringOn S k c' := by
    rintro ⟨c', hc'⟩
    exact hno ⟨c', (D.isAcyclicColoringOn_rev_iff S k c').mp hc'⟩
  exact D.rev.hole_coloring_out_surj hno' hv ((D.isAcyclicColoringOn_rev_iff _ k c).mpr hc)

lemma hole_coloring_out_inj {D : Digraph V} {S : Finset V} {k : ℕ} {v : V} {c : V → Fin k}
    (hno : ¬ ∃ c' : V → Fin k, D.IsAcyclicColoringOn S k c')
    (hv : v ∈ S) (hc : D.IsAcyclicColoringOn (S.erase v) k c)
    (hdeg : D.outDegOn S v = k) :
    Set.InjOn c (D.outNbrsOn S v) := by
  have hsurj := D.hole_coloring_out_surj hno hv hc
  have himg : (D.outNbrsOn S v).image c = Finset.univ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    exact hsurj a
  have hcard : ((D.outNbrsOn S v).image c).card = (D.outNbrsOn S v).card := by
    rw [himg, Finset.card_univ, Fintype.card_fin]
    exact hdeg.symm
  exact Finset.injOn_of_card_image_eq hcard

lemma hole_coloring_in_inj {D : Digraph V} {S : Finset V} {k : ℕ} {v : V} {c : V → Fin k}
    (hno : ¬ ∃ c' : V → Fin k, D.IsAcyclicColoringOn S k c')
    (hv : v ∈ S) (hc : D.IsAcyclicColoringOn (S.erase v) k c)
    (hdeg : D.inDegOn S v = k) :
    Set.InjOn c (D.inNbrsOn S v) := by
  have hno' : ¬ ∃ c' : V → Fin k, D.rev.IsAcyclicColoringOn S k c' := by
    rintro ⟨c', hc'⟩
    exact hno ⟨c', (D.isAcyclicColoringOn_rev_iff S k c').mp hc'⟩
  exact D.rev.hole_coloring_out_inj hno' hv ((D.isAcyclicColoringOn_rev_iff _ k c).mpr hc) hdeg

/-- **Universal Hole-Move Lemma**: moving the hole from `v` to `u` across any tight
hole-step `v ⇝ u` preserves acyclic `k`-colorability. -/
lemma hole_move {D : Digraph V} {S : Finset V} {k : ℕ} {v u : V} {c : V → Fin k}
    (hno : ¬ ∃ c' : V → Fin k, D.IsAcyclicColoringOn S k c')
    (hv : v ∈ S) (hu : u ∈ S) (hc : D.IsAcyclicColoringOn (S.erase v) k c)
    (hstep : D.IsHoleStepOn S k v u) :
    D.IsAcyclicColoringOn (S.erase u) k (Function.update c v (c u)) := by
  have huv_ne : u ≠ v := by
    rintro rfl
    rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ <;> exact D.loopless u h
  let c' : V → Fin k := Function.update c v (c u)
  intro i
  by_cases hi : i = c u
  · subst hi
    have hfilt : (S.erase u).filter (fun x => c' x = c u) =
        insert v (((S.erase v).erase u).filter (fun x => c x = c u)) := by
      ext x
      by_cases hxv : x = v
      · subst hxv
        simp [c', hv, huv_ne.symm]
      · by_cases hxu : x = u
        · subst hxu; simp [c', hxv]
        · simp [c', hxv, hxu]
    rw [hfilt]
    have hbase : D.IsAcyclic (((S.erase v).erase u).filter (fun x => c x = c u)) :=
      (hc (c u)).mono (Finset.filter_subset_filter _ (Finset.erase_subset u _))
    rcases hstep with ⟨hadj, hdeg⟩ | ⟨hadj, hdeg⟩
    · refine D.isAcyclic_insert_of_no_out hbase ?_
      intro w hw hvw
      have hw' := Finset.mem_filter.mp hw
      have hw_ne_u : w ≠ u := (Finset.mem_erase.mp hw'.1).1
      have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw'.1).2).2
      have hinj := D.hole_coloring_out_inj hno hv hc hdeg
      exact hw_ne_u (hinj (D.mem_outNbrsOn.mpr ⟨hwS, hvw⟩)
        (D.mem_outNbrsOn.mpr ⟨hu, hadj⟩) hw'.2)
    · refine D.isAcyclic_insert_of_no_in hbase ?_
      intro w hw hwv
      have hw' := Finset.mem_filter.mp hw
      have hw_ne_u : w ≠ u := (Finset.mem_erase.mp hw'.1).1
      have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw'.1).2).2
      have hinj := D.hole_coloring_in_inj hno hv hc hdeg
      exact hw_ne_u (hinj (D.mem_inNbrsOn.mpr ⟨hwS, hwv⟩)
        (D.mem_inNbrsOn.mpr ⟨hu, hadj⟩) hw'.2)
  · have hfilt : (S.erase u).filter (fun x => c' x = i) =
        ((S.erase v).erase u).filter (fun x => c x = i) := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [c', Ne.symm hi]
      · by_cases hxu : x = u
        · subst hxu; simp [c', hxv]
        · simp [c', hxv, hxu]
    rw [hfilt]
    exact (hc i).mono (Finset.filter_subset_filter _ (Finset.erase_subset u _))

/-! ### Cyclic Indexing and Exact Lap-Rotation Word Dynamics -/

/-- Next cyclic index on `Fin ℓ`. -/
def cycNext {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩

/-- Previous cyclic index on `Fin ℓ`. -/
def cycPrev {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.val + ℓ - 1) % ℓ, Nat.mod_lt _ hℓ⟩

lemma cycNext_cycPrev {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) :
    cycNext hℓ (cycPrev hℓ i) = i := by
  apply Fin.ext
  simp only [cycNext, cycPrev]
  by_cases hi : i.val = 0
  · have : (i.val + ℓ - 1) % ℓ = ℓ - 1 := by
      rw [hi, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [this, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self, hi]
  · have : (i.val + ℓ - 1) % ℓ = i.val - 1 := by
      have h1 : i.val + ℓ - 1 = (i.val - 1) + ℓ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

lemma cycPrev_cycNext {ℓ : ℕ} (hℓ : 0 < ℓ) (i : Fin ℓ) :
    cycPrev hℓ (cycNext hℓ i) = i := by
  apply Fin.ext
  simp only [cycNext, cycPrev]
  by_cases hi : i.val + 1 = ℓ
  · rw [hi, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : i.val + 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.val + 1 + ℓ - 1 = i.val + ℓ := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma cycNext_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) :
    cycNext (by omega) i ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [cycNext] at hval
  by_cases h : i.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt h] at hval; omega
  · have h1 : i.val + 1 = ℓ := by omega
    rw [h1, Nat.mod_self] at hval; omega

lemma cycPrev_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) :
    cycPrev (by omega) i ≠ i := by
  intro heq
  have := congrArg (cycNext (by omega)) heq
  rw [cycNext_cycPrev] at this
  exact cycNext_ne_self hℓ i this.symm

lemma cycPrev_ne_cycNext {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) :
    cycPrev (by omega) i ≠ cycNext (by omega) i := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [cycPrev, cycNext] at hval
  by_cases hi0 : i.val = 0
  · have h1 : (i.val + ℓ - 1) % ℓ = ℓ - 1 := by
      rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val + 1) % ℓ = 1 := by
      rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hil : i.val + 1 = ℓ
    · have h1 : (i.val + ℓ - 1) % ℓ = i.val - 1 := by
        rw [show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hil, Nat.mod_self] at hval
      omega
    · have h1 : (i.val + ℓ - 1) % ℓ = i.val - 1 := by
        rw [show i.val + ℓ - 1 = (i.val - 1) + ℓ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.val + 1) % ℓ = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      omega

/-- Iterated hole-walk along a cycle `C : Fin ℓ → V` starting from coloring `c₀` (hole at `C 0`). -/
noncomputable def lapWalk {ℓ k : ℕ} (hℓ : 0 < ℓ) (C : Fin ℓ → V) (c₀ : V → Fin k) :
    ℕ → (V → Fin k)
  | 0 => c₀
  | t + 1 =>
    let cur := lapWalk hℓ C c₀ t
    let p : Fin ℓ := ⟨t % ℓ, Nat.mod_lt t hℓ⟩
    Function.update cur (C p) (cur (C (cycNext hℓ p)))

lemma lapWalk_isColoring {D : Digraph V} {S : Finset V} {ℓ k : ℕ} (hℓ : 0 < ℓ)
    {C : Fin ℓ → V} {c₀ : V → Fin k}
    (hno : ¬ ∃ c : V → Fin k, D.IsAcyclicColoringOn S k c)
    (hmem : ∀ i, C i ∈ S)
    (hstep : ∀ i, D.IsHoleStepOn S k (C i) (C (cycNext hℓ i)))
    (hc₀ : D.IsAcyclicColoringOn (S.erase (C ⟨0, hℓ⟩)) k c₀) :
    ∀ t : ℕ, D.IsAcyclicColoringOn (S.erase (C ⟨t % ℓ, Nat.mod_lt t hℓ⟩)) k (lapWalk hℓ C c₀ t)
  | 0 => by simpa [lapWalk] using hc₀
  | t + 1 => by
    have ih := D.lapWalk_isColoring hℓ hno hmem hstep hc₀ t
    let p : Fin ℓ := ⟨t % ℓ, Nat.mod_lt t hℓ⟩
    have hm := D.hole_move hno (hmem p) (hmem (cycNext hℓ p)) ih (hstep p)
    have hmod : cycNext hℓ p = ⟨(t + 1) % ℓ, Nat.mod_lt (t + 1) hℓ⟩ := by
      apply Fin.ext
      simp only [cycNext, p]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← hmod]
    exact hm

lemma lapWalk_outside {ℓ k : ℕ} (hℓ : 0 < ℓ) (C : Fin ℓ → V) (c₀ : V → Fin k)
    {x : V} (hx : x ∉ Set.range C) : ∀ t : ℕ, lapWalk hℓ C c₀ t x = c₀ x
  | 0 => rfl
  | t + 1 => by
    simp only [lapWalk]
    have hne : x ≠ C ⟨t % ℓ, Nat.mod_lt t hℓ⟩ := fun h => hx ⟨_, h.symm⟩
    rw [Function.update_of_ne hne]
    exact lapWalk_outside hℓ C c₀ hx t

/-- Exact closed-form cyclic-shift formula for every colored vertex on `C` at step `t`. -/
lemma lapWalk_on_cycle {ℓ k : ℕ} (hℓ : 3 ≤ ℓ) {C : Fin ℓ → V} (hC : Function.Injective C)
    (c₀ : V → Fin k) :
    let hℓ0 : 0 < ℓ := by omega
    let m : ℕ := ℓ - 1
    let hm : 0 < m := by omega
    let w : Fin m → Fin k := fun r => c₀ (C ⟨r.val + 1, by omega⟩)
    ∀ (t : ℕ) (j : Fin ℓ), j.val ≠ t % ℓ →
      lapWalk hℓ0 C c₀ t (C j) =
        if j.val < t % ℓ then w ⟨(t / ℓ + j.val) % m, Nat.mod_lt _ hm⟩
        else w ⟨(t / ℓ + j.val - 1) % m, Nat.mod_lt _ hm⟩ := by
  intro hℓ0 m hm w t
  induction t with
  | zero =>
    intro j hj
    have hj_pos : 0 < j.val := by simp at hj; omega
    have hnot : ¬ (j.val < 0 % ℓ) := by simp
    simp only [lapWalk, hnot, ↓reduceIte, Nat.zero_div, Nat.zero_add]
    have hlt : j.val - 1 < m := by omega
    have hmod : (j.val - 1) % m = j.val - 1 := Nat.mod_eq_of_lt hlt
    dsimp only [w]
    congr 2
    apply Fin.ext
    simp only [hmod]
    omega
  | succ t ih =>
    intro j hj
    simp only [lapWalk]
    let p : Fin ℓ := ⟨t % ℓ, Nat.mod_lt t hℓ0⟩
    have hnext_ne : (cycNext hℓ0 p).val ≠ t % ℓ := by
      have hne := cycNext_ne_self (by omega : 2 ≤ ℓ) p
      intro hval
      exact hne (Fin.ext hval)
    by_cases hlast : t % ℓ + 1 < ℓ
    · have hmod_succ : (t + 1) % ℓ = t % ℓ + 1 := by
        conv_lhs => rw [← Nat.div_add_mod t ℓ]
        rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
      have hdiv_succ : (t + 1) / ℓ = t / ℓ := by
        conv_lhs => rw [← Nat.div_add_mod t ℓ]
        rw [add_assoc, Nat.mul_add_div hℓ0, Nat.div_eq_of_lt hlast, Nat.add_zero]
      by_cases hjp : j = p
      · subst hjp
        rw [Function.update_self]
        have hnv : (cycNext hℓ0 p).val = t % ℓ + 1 := by
          simp only [cycNext, p, Nat.mod_eq_of_lt hlast]
        have hval := ih (cycNext hℓ0 p) hnext_ne
        have hnotlt : ¬ ((cycNext hℓ0 p).val < t % ℓ) := by rw [hnv]; omega
        simp only [hnotlt, ↓reduceIte] at hval
        rw [hval]
        have hlt_p : p.val < (t + 1) % ℓ := by simp only [p, hmod_succ]; omega
        simp only [hlt_p, ↓reduceIte, hdiv_succ]
        dsimp only [w]
        congr 2
        apply Fin.ext
        simp only [hnv, p]
        rw [← Nat.add_assoc, Nat.add_sub_cancel]
      · have hneC : C j ≠ C p := fun h => hjp (hC h)
        rw [Function.update_of_ne hneC]
        have hj_ne_t : j.val ≠ t % ℓ := fun h => hjp (Fin.ext h)
        have hval := ih j hj_ne_t
        rw [hval, hmod_succ, hdiv_succ]
        have hj_ne_succ : j.val ≠ t % ℓ + 1 := by rwa [hmod_succ] at hj
        have hiff : j.val < t % ℓ ↔ j.val < t % ℓ + 1 := by omega
        by_cases hlt : j.val < t % ℓ
        · simp only [hlt, hiff.mp hlt, ↓reduceIte]
        · simp only [hlt, mt hiff.mpr hlt, ↓reduceIte]
    · have hlast' : t % ℓ + 1 = ℓ := by
        have := Nat.mod_lt t hℓ0; omega
      have hmod_succ : (t + 1) % ℓ = 0 := by
        have hdm := Nat.div_add_mod t ℓ
        have hmul : t + 1 = ℓ * (t / ℓ + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_mod_right]
      have hdiv_succ : (t + 1) / ℓ = t / ℓ + 1 := by
        have hdm := Nat.div_add_mod t ℓ
        have hmul : t + 1 = ℓ * (t / ℓ + 1) := by rw [mul_add, mul_one]; omega
        rw [hmul, Nat.mul_div_right _ hℓ0]
      have hj_pos : 0 < j.val := by rw [hmod_succ] at hj; omega
      have hnotlt_succ : ¬ (j.val < (t + 1) % ℓ) := by rw [hmod_succ]; omega
      by_cases hjp : j = p
      · subst hjp
        rw [Function.update_self]
        have hnext0 : (cycNext hℓ0 p).val = 0 := by
          simp only [cycNext, p, hlast', Nat.mod_self]
        have hnext_lt : (cycNext hℓ0 p).val < t % ℓ := by rw [hnext0]; omega
        have hval := ih (cycNext hℓ0 p) hnext_ne
        simp only [hnext_lt, ↓reduceIte] at hval
        rw [hval]
        simp only [hnotlt_succ, ↓reduceIte, hdiv_succ, hnext0]
        dsimp only [w]
        congr 2
        apply Fin.ext
        simp only [p, m]
        have htm : t % ℓ = ℓ - 1 := by omega
        have heq : t / ℓ + 1 + t % ℓ - 1 = t / ℓ + (ℓ - 1) := by
          rw [htm, Nat.add_right_comm, Nat.add_sub_cancel]
        rw [heq, Nat.add_zero, Nat.add_mod_right]
        rfl
      · have hneC : C j ≠ C p := fun h => hjp (hC h)
        rw [Function.update_of_ne hneC]
        have hj_lt_t : j.val < t % ℓ := by
          have : j.val ≠ t % ℓ := fun h => hjp (Fin.ext h)
          have := j.isLt
          omega
        have hval := ih j (by omega)
        simp only [hj_lt_t, ↓reduceIte] at hval
        rw [hval]
        simp only [hnotlt_succ, ↓reduceIte, hdiv_succ]
        dsimp only [w]
        congr 2
        apply Fin.ext
        have heq : t / ℓ + 1 + j.val - 1 = t / ℓ + j.val := by
          rw [Nat.add_right_comm, Nat.add_sub_cancel]
        simp only [heq]

/-- Specialized closed form for the next cycle neighbor `C (cycNext r)` at lap `q`, hole `r`. -/
lemma lapWalk_next_eq {ℓ k : ℕ} (hℓ : 3 ≤ ℓ) {C : Fin ℓ → V} (hC : Function.Injective C)
    (c₀ : V → Fin k) (q : ℕ) (r : Fin ℓ) :
    let hℓ0 : 0 < ℓ := by omega
    let m : ℕ := ℓ - 1
    let hm : 0 < m := by omega
    let w : Fin m → Fin k := fun a => c₀ (C ⟨a.val + 1, by omega⟩)
    lapWalk hℓ0 C c₀ (q * ℓ + r.val) (C (cycNext hℓ0 r)) =
      w ⟨(q + r.val) % m, Nat.mod_lt _ hm⟩ := by
  intro hℓ0 m hm w
  have hmod : (q * ℓ + r.val) % ℓ = r.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hdiv : (q * ℓ + r.val) / ℓ = q := by
    rw [mul_comm, Nat.mul_add_div hℓ0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hne : (cycNext hℓ0 r).val ≠ (q * ℓ + r.val) % ℓ := by
    rw [hmod]
    intro h
    exact cycNext_ne_self (by omega) r (Fin.ext h)
  have hval := lapWalk_on_cycle hℓ hC c₀ (q * ℓ + r.val) (cycNext hℓ0 r) hne
  rw [hval, hmod, hdiv]
  by_cases hlt : r.val + 1 < ℓ
  · have hnv : (cycNext hℓ0 r).val = r.val + 1 := Nat.mod_eq_of_lt hlt
    rw [hnv]
    simp only [show ¬ (r.val + 1 < r.val) by omega, ↓reduceIte, w, m]
    congr 2
  · have hr : r.val + 1 = ℓ := by omega
    have hnv : (cycNext hℓ0 r).val = 0 := by simp [cycNext, hr]
    rw [hnv]
    simp only [show 0 < r.val by omega, ↓reduceIte, Nat.add_zero, w]
    congr 2
    apply Fin.ext
    have hrm : r.val = m := by omega
    simp only [hrm, m, Nat.add_mod_right]

/-- Specialized closed form for the previous cycle neighbor `C (cycPrev r)` at lap `q`, hole `r`. -/
lemma lapWalk_prev_eq {ℓ k : ℕ} (hℓ : 3 ≤ ℓ) {C : Fin ℓ → V} (hC : Function.Injective C)
    (c₀ : V → Fin k) (q : ℕ) (r : Fin ℓ) :
    let hℓ0 : 0 < ℓ := by omega
    let m : ℕ := ℓ - 1
    let hm : 0 < m := by omega
    let w : Fin m → Fin k := fun a => c₀ (C ⟨a.val + 1, by omega⟩)
    lapWalk hℓ0 C c₀ (q * ℓ + r.val) (C (cycPrev hℓ0 r)) =
      w ⟨(q + r.val + m - 1) % m, Nat.mod_lt _ hm⟩ := by
  intro hℓ0 m hm w
  have hmod : (q * ℓ + r.val) % ℓ = r.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hdiv : (q * ℓ + r.val) / ℓ = q := by
    rw [mul_comm, Nat.mul_add_div hℓ0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hne : (cycPrev hℓ0 r).val ≠ (q * ℓ + r.val) % ℓ := by
    rw [hmod]
    intro h
    exact cycPrev_ne_self (by omega) r (Fin.ext h)
  have hval := lapWalk_on_cycle hℓ hC c₀ (q * ℓ + r.val) (cycPrev hℓ0 r) hne
  rw [hval, hmod, hdiv]
  by_cases hr0 : r.val = 0
  · have hpv : (cycPrev hℓ0 r).val = m := by
      simp only [cycPrev, hr0, Nat.zero_add, m]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hpv, hr0]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero, w, m]
  · have hpv : (cycPrev hℓ0 r).val = r.val - 1 := by
      simp only [cycPrev]
      rw [show r.val + ℓ - 1 = (r.val - 1) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hpv]
    simp only [show r.val - 1 < r.val by omega, ↓reduceIte, w]
    congr 2
    apply Fin.ext
    have heq : q + r.val + m - 1 = (q + (r.val - 1)) + m := by omega
    simp only [heq, m, Nat.add_mod_right]

/-- **Rule (R1 — Single-Side Pinning)**: If some cycle vertex `C r` has a `k`-element side `N`
(out- or in-neighborhood) meeting `range C` in a single vertex `C j` (`j ≠ r`), then the
initial circular word `w` on `C` is constant. -/
lemma lapWalk_single_pinned_const {D : Digraph V} {S : Finset V} {ℓ k : ℕ} (hℓ : 3 ≤ ℓ)
    {C : Fin ℓ → V} (hC : Function.Injective C) {c₀ : V → Fin k}
    (hno : ¬ ∃ c : V → Fin k, D.IsAcyclicColoringOn S k c)
    (hmem : ∀ i, C i ∈ S)
    (hstep : ∀ i, D.IsHoleStepOn S k (C i) (C (cycNext (by omega) i)))
    (hc₀ : D.IsAcyclicColoringOn (S.erase (C ⟨0, by omega⟩)) k c₀)
    {r j : Fin ℓ} (hjr : j ≠ r) {N : Finset V}
    (hN_side : N = D.outNbrsOn S (C r) ∨ N = D.inNbrsOn S (C r))
    (hN_card : N.card = k)
    (hCj_mem : C j ∈ N)
    (hN_inter : ∀ x ∈ N, x ∈ Set.range C → x = C j) :
    ∀ a b : Fin (ℓ - 1), c₀ (C ⟨a.val + 1, by omega⟩) = c₀ (C ⟨b.val + 1, by omega⟩) := by
  let hℓ0 : 0 < ℓ := by omega
  let m : ℕ := ℓ - 1
  let hm : 0 < m := by omega
  let w : Fin m → Fin k := fun a => c₀ (C ⟨a.val + 1, by omega⟩)
  let t : ℕ → ℕ := fun q => q * ℓ + r.val
  have ht_mod : ∀ q, t q % ℓ = r.val := fun q => by
    simp only [t, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have ht_div : ∀ q, t q / ℓ = q := fun q => by
    dsimp only [t]
    rw [mul_comm, Nat.mul_add_div hℓ0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have hcol : ∀ q, D.IsAcyclicColoringOn (S.erase (C r)) k (lapWalk hℓ0 C c₀ (t q)) := by
    intro q
    have hc := D.lapWalk_isColoring hℓ0 hno hmem hstep hc₀ (t q)
    have hr_eq : (⟨t q % ℓ, Nat.mod_lt (t q) hℓ0⟩ : Fin ℓ) = r := Fin.ext (ht_mod q)
    rwa [hr_eq] at hc
  have hsurj : ∀ q (a : Fin k), ∃ x ∈ N, lapWalk hℓ0 C c₀ (t q) x = a := by
    intro q a
    rcases hN_side with rfl | rfl
    · exact D.hole_coloring_out_surj hno (hmem r) (hcol q) a
    · exact D.hole_coloring_in_surj hno (hmem r) (hcol q) a
  have hinj : ∀ q, Set.InjOn (lapWalk hℓ0 C c₀ (t q)) N := by
    intro q
    rcases hN_side with rfl | rfl
    · exact D.hole_coloring_out_inj hno (hmem r) (hcol q) hN_card
    · exact D.hole_coloring_in_inj hno (hmem r) (hcol q) hN_card
  have hconst_q : ∀ q₁ q₂, lapWalk hℓ0 C c₀ (t q₁) (C j) = lapWalk hℓ0 C c₀ (t q₂) (C j) := by
    intro q₁ q₂
    by_contra hne
    obtain ⟨x, hxN, hxval⟩ := hsurj q₁ (lapWalk hℓ0 C c₀ (t q₂) (C j))
    have hx_ne : x ≠ C j := by
      rintro rfl; exact hne hxval
    have hx_out : x ∉ Set.range C := fun hmemC => hx_ne (hN_inter x hxN hmemC)
    have hsame : lapWalk hℓ0 C c₀ (t q₂) x = lapWalk hℓ0 C c₀ (t q₁) x := by
      rw [lapWalk_outside hℓ0 C c₀ hx_out (t q₂), lapWalk_outside hℓ0 C c₀ hx_out (t q₁)]
    exact hx_ne (hinj q₂ hxN hCj_mem (hsame.trans hxval))
  let off : ℕ := if j.val < r.val then j.val else j.val - 1
  have hformula : ∀ q, lapWalk hℓ0 C c₀ (t q) (C j) = w ⟨(q + off) % m, Nat.mod_lt _ hm⟩ := by
    intro q
    have hjne : j.val ≠ t q % ℓ := by
      rw [ht_mod q]
      exact fun h => hjr (Fin.ext h)
    have hval := lapWalk_on_cycle hℓ hC c₀ (t q) j hjne
    rw [hval, ht_mod q, ht_div q]
    by_cases hlt : j.val < r.val
    · simp only [hlt, ↓reduceIte, off, w, m]
    · simp only [hlt, ↓reduceIte, off, w, m]
      congr 2
      apply Fin.ext
      have hjpos : 0 < j.val := by omega
      have : q + j.val - 1 = q + (j.val - 1) := by omega
      simp only [this]
  intro a b
  let q₁ : ℕ := a.val + (m - off % m)
  let q₂ : ℕ := b.val + (m - off % m)
  have hidx : ∀ u : Fin m, (u.val + (m - off % m) + off) % m = u.val := by
    intro u
    have hdm := Nat.div_add_mod off m
    have hlt : off % m < m := Nat.mod_lt off hm
    have hmul : (off / m + 1) * m = m * (off / m) + m := by ring
    have heq : u.val + (m - off % m) + off = u.val + (off / m + 1) * m := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
  have h1 : w a = lapWalk hℓ0 C c₀ (t q₁) (C j) := by
    rw [hformula q₁]; congr 1; exact Fin.ext (hidx a).symm
  have h2 : w b = lapWalk hℓ0 C c₀ (t q₂) (C j) := by
    rw [hformula q₂]; congr 1; exact Fin.ext (hidx b).symm
  exact h1.trans ((hconst_q q₁ q₂).trans h2.symm)

/-- **Rule (R2 — Two-Side Alternation)**: If some cycle vertex `C r` has a `k`-element side `N`
meeting `range C` in precisely its two cycle neighbors `C (cycPrev r)` and `C (cycNext r)`,
then the circular word length `ℓ - 1` is even (equivalently `ℓ` is odd). -/
lemma lapWalk_two_pinned_even {D : Digraph V} {S : Finset V} {ℓ k : ℕ} (hℓ : 3 ≤ ℓ)
    {C : Fin ℓ → V} (hC : Function.Injective C) {c₀ : V → Fin k}
    (hno : ¬ ∃ c : V → Fin k, D.IsAcyclicColoringOn S k c)
    (hmem : ∀ i, C i ∈ S)
    (hstep : ∀ i, D.IsHoleStepOn S k (C i) (C (cycNext (by omega) i)))
    (hc₀ : D.IsAcyclicColoringOn (S.erase (C ⟨0, by omega⟩)) k c₀)
    {r : Fin ℓ} {N : Finset V}
    (hN_side : N = D.outNbrsOn S (C r) ∨ N = D.inNbrsOn S (C r))
    (hN_card : N.card = k)
    (hprev_mem : C (cycPrev (by omega) r) ∈ N)
    (hnext_mem : C (cycNext (by omega) r) ∈ N)
    (hN_inter : ∀ x ∈ N, x ∈ Set.range C →
      x = C (cycPrev (by omega) r) ∨ x = C (cycNext (by omega) r)) :
    Even (ℓ - 1) := by
  let hℓ0 : 0 < ℓ := by omega
  let m : ℕ := ℓ - 1
  let hm : 0 < m := by omega
  let w : Fin m → Fin k := fun a => c₀ (C ⟨a.val + 1, by omega⟩)
  let t : ℕ → ℕ := fun q => q * ℓ + r.val
  have ht_mod : ∀ q, t q % ℓ = r.val := fun q => by
    simp only [t, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hcol : ∀ q, D.IsAcyclicColoringOn (S.erase (C r)) k (lapWalk hℓ0 C c₀ (t q)) := by
    intro q
    have hc := D.lapWalk_isColoring hℓ0 hno hmem hstep hc₀ (t q)
    have hr_eq : (⟨t q % ℓ, Nat.mod_lt (t q) hℓ0⟩ : Fin ℓ) = r := Fin.ext (ht_mod q)
    rwa [hr_eq] at hc
  have hsurj : ∀ q (a : Fin k), ∃ x ∈ N, lapWalk hℓ0 C c₀ (t q) x = a := by
    intro q a
    rcases hN_side with rfl | rfl
    · exact D.hole_coloring_out_surj hno (hmem r) (hcol q) a
    · exact D.hole_coloring_in_surj hno (hmem r) (hcol q) a
  have hinj : ∀ q, Set.InjOn (lapWalk hℓ0 C c₀ (t q)) N := by
    intro q
    rcases hN_side with rfl | rfl
    · exact D.hole_coloring_out_inj hno (hmem r) (hcol q) hN_card
    · exact D.hole_coloring_in_inj hno (hmem r) (hcol q) hN_card
  let α : Fin k := lapWalk hℓ0 C c₀ (t 0) (C (cycPrev hℓ0 r))
  let β : Fin k := lapWalk hℓ0 C c₀ (t 0) (C (cycNext hℓ0 r))
  have hpn_ne : C (cycPrev hℓ0 r) ≠ C (cycNext hℓ0 r) :=
    fun h => cycPrev_ne_cycNext hℓ r (hC h)
  have hαβ : α ≠ β := fun h => hpn_ne (hinj 0 hprev_mem hnext_mem h)
  have hin_pair : ∀ q u, u ∈ N → (u = C (cycPrev hℓ0 r) ∨ u = C (cycNext hℓ0 r)) →
      lapWalk hℓ0 C c₀ (t q) u = α ∨ lapWalk hℓ0 C c₀ (t q) u = β := by
    intro q u huN huC
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hxN, hxval⟩ := hsurj 0 (lapWalk hℓ0 C c₀ (t q) u)
    have hx_ne_prev : x ≠ C (cycPrev hℓ0 r) := by
      rintro rfl; exact hnot.1 hxval.symm
    have hx_ne_next : x ≠ C (cycNext hℓ0 r) := by
      rintro rfl; exact hnot.2 hxval.symm
    have hx_out : x ∉ Set.range C := by
      intro hmemC
      rcases hN_inter x hxN hmemC with h | h
      · exact hx_ne_prev h
      · exact hx_ne_next h
    have hx_ne_u : x ≠ u := by
      rcases huC with rfl | rfl
      · exact hx_ne_prev
      · exact hx_ne_next
    have hsame : lapWalk hℓ0 C c₀ (t q) x = lapWalk hℓ0 C c₀ (t 0) x := by
      rw [lapWalk_outside hℓ0 C c₀ hx_out (t q), lapWalk_outside hℓ0 C c₀ hx_out (t 0)]
    exact hx_ne_u (hinj q hxN huN (hsame.trans hxval))
  have hstep_w : ∀ n : ℕ,
      (w ⟨n % m, Nat.mod_lt _ hm⟩ = α ∨ w ⟨n % m, Nat.mod_lt _ hm⟩ = β) ∧
      w ⟨n % m, Nat.mod_lt _ hm⟩ ≠ w ⟨(n + 1) % m, Nat.mod_lt _ hm⟩ := by
    intro n
    let q : ℕ := n + (m - r.val % m) + 1
    have hdm := Nat.div_add_mod r.val m
    have hlt := Nat.mod_lt r.val hm
    have hmul1 : (r.val / m + 1) * m = m * (r.val / m) + m := by ring
    have hmul2 : (r.val / m + 2) * m = m * (r.val / m) + m + m := by ring
    have hprev_idx : (q + r.val + m - 1) % m = n % m := by
      have heq : q + r.val + m - 1 = n + (r.val / m + 2) * m := by
        dsimp only [q]; omega
      rw [heq, Nat.add_mul_mod_self_right]
    have hnext_idx : (q + r.val) % m = (n + 1) % m := by
      have heq : q + r.val = (n + 1) + (r.val / m + 1) * m := by
        dsimp only [q]; omega
      rw [heq, Nat.add_mul_mod_self_right]
    have hprev_eq : lapWalk hℓ0 C c₀ (t q) (C (cycPrev hℓ0 r)) =
        w ⟨n % m, Nat.mod_lt _ hm⟩ := by
      rw [lapWalk_prev_eq hℓ hC c₀ q r]
      congr 1; exact Fin.ext hprev_idx
    have hnext_eq : lapWalk hℓ0 C c₀ (t q) (C (cycNext hℓ0 r)) =
        w ⟨(n + 1) % m, Nat.mod_lt _ hm⟩ := by
      rw [lapWalk_next_eq hℓ hC c₀ q r]
      congr 1; exact Fin.ext hnext_idx
    refine ⟨?_, ?_⟩
    · rw [← hprev_eq]
      exact hin_pair q (C (cycPrev hℓ0 r)) hprev_mem (Or.inl rfl)
    · rw [← hprev_eq, ← hnext_eq]
      exact fun heq => hpn_ne (hinj q hprev_mem hnext_mem heq)
  let a0 : Fin k := w ⟨0, hm⟩
  let a1 : Fin k := if a0 = α then β else α
  have ha0_in : a0 = α ∨ a0 = β := by
    simpa [a0] using (hstep_w 0).1
  have ha01 : a0 ≠ a1 := by
    rcases ha0_in with h | h <;> simp [a1, h, hαβ, hαβ.symm]
  have halt : ∀ n : ℕ, w ⟨n % m, Nat.mod_lt _ hm⟩ = if Even n then a0 else a1 := by
    intro n
    induction n with
    | zero => simp [a0]
    | succ n ih =>
      have hcur := (hstep_w n).2
      have hnext_in := (hstep_w (n + 1)).1
      rw [ih] at hcur
      by_cases hn : Even n
      · have hnot : ¬ Even (n + 1) := by
          rw [Nat.even_add_one]; exact not_not.mpr hn
        simp only [hn, ↓reduceIte] at hcur
        simp only [hnot, ↓reduceIte]
        rcases ha0_in with ha | ha <;> rcases hnext_in with hn1 | hn1
        · exact False.elim (hcur (ha.trans hn1.symm))
        · simp [a1, ha, hn1]
        · simp [a1, ha, hαβ.symm, hn1]
        · exact False.elim (hcur (ha.trans hn1.symm))
      · have hev : Even (n + 1) := by
          rw [Nat.even_add_one]; exact hn
        simp only [hn, ↓reduceIte] at hcur
        simp only [hev, ↓reduceIte]
        rcases ha0_in with ha | ha <;> rcases hnext_in with hn1 | hn1
        · rw [hn1, ha]
        · exfalso; apply hcur; simp [a1, ha, hn1]
        · exfalso; apply hcur; simp [a1, ha, hαβ.symm, hn1]
        · rw [hn1, ha]
  have hm_eq := halt m
  have hm_mod : (⟨m % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.mod_self m)
  rw [hm_mod] at hm_eq
  by_contra hodd
  have hodd' : ¬ Even m := hodd
  simp only [hodd', ↓reduceIte] at hm_eq
  exact ha01 hm_eq

/-! ## Section 3: All-`k` Asymmetric Hole-Rotation `k`-Coloring & Lovász `4/5`-Brooks -/

/-- Simple undirected path in `T : Finset V`. -/
def IsUndirPath (D : Digraph V) (T : Finset V) (L : List V) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∈ T) ∧
    ∀ (i : ℕ) (hi : i + 1 < L.length), D.undirAdj L[i] L[i + 1]

/-- Undirected reachability inside `T : Finset V`. -/
def undirReach (D : Digraph V) (T : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ D.undirAdj x y) u v

/-- A simple undirected walk with endpoints `u` and `v` can be shortened to a simple path. -/
lemma exists_undirPath_of_undirReach {D : Digraph V} {T : Finset V} {u v : V}
    (hu : u ∈ T) (hreach : D.undirReach T u v) :
    ∃ L : List V, D.IsUndirPath T L ∧ ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = v := by
  -- First build any walk (possibly with repeated vertices).
  have hwalk : ∃ L : List V, (∀ x ∈ L, x ∈ T) ∧
      (∀ i (hi : i + 1 < L.length), D.undirAdj L[i] L[i + 1]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = v := by
    induction hreach with
    | refl =>
      refine ⟨[u], by simp [hu], ?_, List.cons_ne_nil _ _, rfl, rfl⟩
      intro i hi; simp at hi
    | @tail b c _ hbc ih =>
      rcases ih with ⟨L, hLT, hLadj, hLne, hLhd, hLlast⟩
      refine ⟨L ++ [c], ?_, ?_, List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _),
        ?_, by simp⟩
      · intro x hx
        rcases List.mem_append.mp hx with hxL | hxc
        · exact hLT x hxL
        · rw [List.mem_singleton.mp hxc]; exact hbc.2.1
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < L.length
        · have hiL : i < L.length := by omega
          rw [List.getElem_append_left hiL, List.getElem_append_left hilt]
          exact hLadj i hilt
        · have hi_eq : i + 1 = L.length := by omega
          have hiL : i < L.length := by omega
          rw [List.getElem_append_left hiL, List.getElem_append_right (by omega)]
          have hidx0 : i + 1 - L.length = 0 := by omega
          simp only [hidx0, List.getElem_singleton]
          have hlast_eq : L[i] = L.getLast hLne := by
            rw [List.getLast_eq_getElem]
            congr 1; omega
          rw [hlast_eq, hLlast]
          exact hbc.2.2
      · rw [List.head_append_of_ne_nil hLne]
        exact hLhd
  -- Minimize length among walks from `u` to `v`.
  have hex : ∃ n, ∃ L : List V, L.length = n ∧ (∀ x ∈ L, x ∈ T) ∧
      (∀ i (hi : i + 1 < L.length), D.undirAdj L[i] L[i + 1]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = v := by
    rcases hwalk with ⟨L, h1, h2, h3⟩
    exact ⟨L.length, L, rfl, h1, h2, h3⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨L, hLlen, hLT, hLadj, hLne, hLhd, hLlast⟩
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hshort : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → L[i] = L[j] → False := by
      intro i j hi hj hlt heq
      let L' : List V := L.take (i + 1) ++ L.drop (j + 1)
      have htake_len : (L.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      have hdrop_len : (L.drop (j + 1)).length = L.length - (j + 1) := List.length_drop
      have hL'_len : L'.length < n := by
        simp only [L', List.length_append, htake_len, hdrop_len]; omega
      have htake_ne : L.take (i + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
      have hL'_ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
      have hL'_T : ∀ x ∈ L', x ∈ T := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hLT x (List.mem_of_mem_take h1)
        · exact hLT x (List.mem_of_mem_drop h2)
      have hL'_hd : L'.head hL'_ne = u := by
        rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero,
          List.getElem_take, ← List.head_eq_getElem_zero hLne]
        exact hLhd
      have hL'_last : L'.getLast hL'_ne = v := by
        by_cases hdrop : L.drop (j + 1) = []
        · have hj_last : j + 1 = L.length := by
            have := congrArg List.length hdrop; rw [hdrop_len, List.length_nil] at this; omega
          have hL'_eq : L' = L.take (i + 1) := by simp [L', hdrop]
          have hL'_pos : 0 < L'.length := List.length_pos_of_ne_nil hL'_ne
          rw [List.getLast_eq_getElem]
          have hidx : L'[L'.length - 1]'(by omega) = L[i] := by
            simp only [L', hdrop, List.append_nil, List.getElem_take]
            congr 1; simp only [htake_len]; omega
          rw [hidx, heq, ← hLlast, List.getLast_eq_getElem]
          congr 1; omega
        · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop]
          exact hLlast
      have hL'_adj : ∀ k (hk : k + 1 < L'.length), D.undirAdj L'[k] L'[k + 1] := by
        intro k hk
        have hk_bound : k + 1 < i + 1 + (L.length - (j + 1)) := by
          simpa only [L', List.length_append, htake_len, hdrop_len] using hk
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by rw [htake_len]; omega),
            List.getElem_append_left (by rw [htake_len]; omega),
            List.getElem_take, List.getElem_take]
          exact hLadj k (by omega)
        · by_cases hk2 : k = i
          · subst hk2
            rw [List.getElem_append_left (by rw [htake_len]; omega),
              List.getElem_append_right (by rw [htake_len]),
              List.getElem_take, List.getElem_drop]
            have hsub : k + 1 - (L.take (k + 1)).length = 0 := by rw [htake_len]; omega
            simp only [hsub, Nat.add_zero]
            rw [heq]
            exact hLadj j (by omega)
          · have hge : (L.take (i + 1)).length ≤ k := by rw [htake_len]; omega
            rw [List.getElem_append_right hge,
              List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            convert hLadj (j + 1 + (k - (L.take (i + 1)).length)) (by omega) using 2
            omega
      exact Nat.find_min hex hL'_len ⟨L', rfl, hL'_T, hL'_adj, hL'_ne, hL'_hd, hL'_last⟩
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne_ij
    have hne_val : i ≠ j := fun h => hne_ij (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact hshort i j hi hj hlt heq
    · exact hshort j i hj hi hgt heq.symm
  exact ⟨L, ⟨hnodup, hLT, hLadj⟩, hLne, hLhd, hLlast⟩

/-- Every induced-minimal non-`k`-colorable subset `S` is `2`-connected in `U(D)`:
deleting any single vertex `v₀ ∈ S` leaves `S.erase v₀` undirected-connected. -/
lemma two_connected_of_minimal_obstruction {D : Digraph V} {S : Finset V} {k : ℕ}
    (hno : ¬ ∃ c : V → Fin k, D.IsAcyclicColoringOn S k c)
    (hmin : ∀ S' : Finset V, S' ⊂ S → ∃ c : V → Fin k, D.IsAcyclicColoringOn S' k c)
    {v₀ : V} (hv₀ : v₀ ∈ S) :
    ∀ u ∈ S.erase v₀, ∀ w ∈ S.erase v₀, D.undirReach (S.erase v₀) u w := by
  intro u hu w hw
  by_contra hnot
  let T := S.erase v₀
  let A' := T.filter (fun x => D.undirReach T u x)
  let B' := T \ A'
  let A := insert v₀ A'
  let B := insert v₀ B'
  have huA' : u ∈ A' := Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
  have hwB' : w ∈ B' := Finset.mem_sdiff.mpr ⟨hw, fun h => hnot (Finset.mem_filter.mp h).2⟩
  have hv₀_notA' : v₀ ∉ A' := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hv₀_notB' : v₀ ∉ B' := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hAB_union : A ∪ B = S := by
    ext x
    simp only [A, B, A', B', T, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_erase]
    by_cases hx : x = v₀
    · subst hx; simp [hv₀]
    · simp only [hx, false_or, ne_eq, not_false_eq_true, true_and]
      tauto
  have hinter : ∀ y, y ∈ A → y ∈ B → y = v₀ := by
    intro y hyA hyB
    by_contra hyv₀
    have hyA' : y ∈ A' := (Finset.mem_insert.mp hyA).resolve_left hyv₀
    have hyB' : y ∈ B' := (Finset.mem_insert.mp hyB).resolve_left hyv₀
    exact (Finset.mem_sdiff.mp hyB').2 hyA'
  have hcross : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ D.undirAdj a b := by
    intro a haA haNotB b hbB hbNotA hadj
    have hav₀ : a ≠ v₀ := fun h => haNotB (h ▸ Finset.mem_insert_self v₀ B')
    have hbv₀ : b ≠ v₀ := fun h => hbNotA (h ▸ Finset.mem_insert_self v₀ A')
    have haA' : a ∈ A' := (Finset.mem_insert.mp haA).resolve_left hav₀
    have hbB' : b ∈ B' := (Finset.mem_insert.mp hbB).resolve_left hbv₀
    have hreach_a : D.undirReach T u a := (Finset.mem_filter.mp haA').2
    have hreach_b : D.undirReach T u b :=
      Relation.ReflTransGen.tail hreach_a ⟨(Finset.mem_filter.mp haA').1,
        (Finset.mem_sdiff.mp hbB').1, hadj⟩
    exact (Finset.mem_sdiff.mp hbB').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hbB').1, hreach_b⟩)
  have hA_ssub : A ⊂ S := by
    refine ⟨?_, fun hsub => ?_⟩
    · intro x hx
      rw [← hAB_union]; exact Finset.mem_union_left B hx
    · have hwA : w ∈ A := hsub (Finset.mem_erase.mp hw).2
      have hwv₀ : w ≠ v₀ := (Finset.mem_erase.mp hw).1
      exact (Finset.mem_sdiff.mp hwB').2 ((Finset.mem_insert.mp hwA).resolve_left hwv₀)
  have hB_ssub : B ⊂ S := by
    refine ⟨?_, fun hsub => ?_⟩
    · intro x hx
      rw [← hAB_union]; exact Finset.mem_union_right A hx
    · have huB : u ∈ B := hsub (Finset.mem_erase.mp hu).2
      have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp hu).1
      exact (Finset.mem_sdiff.mp ((Finset.mem_insert.mp huB).resolve_left huv₀)).2 huA'
  have hcol := D.exists_acyclicColoringOn_of_cut hinter hcross (hmin A hA_ssub) (hmin B hB_ssub)
  rw [hAB_union] at hcol
  exact hno hcol

/-- Shortest-chord-free cycle through `v₀` and two of its out-neighbors in a `2`-connected
oriented subdigraph `S`. -/
lemma exists_shortest_out_chordfree_cycle {D : Digraph V} {S : Finset V} {v₀ : V}
    (hv₀ : v₀ ∈ S) (hdeg : 2 ≤ D.outDegOn S v₀)
    (hconn : ∀ u ∈ S.erase v₀, ∀ w ∈ S.erase v₀, D.undirReach (S.erase v₀) u w) :
    ∃ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V),
      Function.Injective C ∧
      C ⟨0, by omega⟩ = v₀ ∧
      (∀ i, C i ∈ S) ∧
      D.adj (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) ∧
      D.adj (C ⟨0, by omega⟩) (C ⟨ℓ - 1, by omega⟩) ∧
      (∀ i, D.undirAdj (C i) (C (cycNext (by omega) i))) ∧
      (∀ i : Fin ℓ, 2 ≤ i.val → i.val ≤ ℓ - 2 → ¬ D.adj (C ⟨0, by omega⟩) (C i)) ∧
      (∀ i j : Fin ℓ, 1 ≤ i.val → i.val + 2 ≤ j.val → ¬ D.undirAdj (C i) (C j)) := by
  let T := S.erase v₀
  have hex : ∃ n, 2 ≤ n ∧ ∃ L : List V, L.length = n ∧ D.IsUndirPath T L ∧
      ∃ (hne : L ≠ []), L.head hne ∈ D.outNbrsOn S v₀ ∧ L.getLast hne ∈ D.outNbrsOn S v₀ := by
    unfold outDegOn at hdeg
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.outNbrsOn S v₀).card)
    have huT : u ∈ T := Finset.mem_erase.mpr
      ⟨fun h => D.loopless v₀ (h ▸ (D.mem_outNbrsOn.mp hu).2), (D.mem_outNbrsOn.mp hu).1⟩
    have hwT : w ∈ T := Finset.mem_erase.mpr
      ⟨fun h => D.loopless v₀ (h ▸ (D.mem_outNbrsOn.mp hw).2), (D.mem_outNbrsOn.mp hw).1⟩
    obtain ⟨L, hLp, hLne, hLhd, hLlast⟩ := D.exists_undirPath_of_undirReach huT (hconn u huT w hwT)
    have hlen2 : 2 ≤ L.length := by
      by_contra hlt
      have hlen1 : L.length = 1 := by
        have := List.length_pos_of_ne_nil hLne; omega
      have h1 : L.head hLne = L[0] := List.head_eq_getElem_zero hLne
      have h2 : L.getLast hLne = L[0] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      exact huw (hLhd.symm.trans (h1.trans (h2.symm.trans hLlast)))
    exact ⟨L.length, hlen2, L, rfl, hLp, hLne, hLhd.symm ▸ hu, hLlast.symm ▸ hw⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨hn2, L, hLlen, ⟨hLnodup, hLT, hLadj⟩, hLne, hLhd, hLlast⟩
  let ℓ : ℕ := n + 1
  have hℓ : 3 ≤ ℓ := by omega
  let hℓ0 : 0 < ℓ := by omega
  let C : Fin ℓ → V := fun i =>
    if hi : i.val = 0 then v₀ else L[i.val - 1]'(by omega)
  have hC0 : C ⟨0, by omega⟩ = v₀ := by simp [C]
  have hCpos : ∀ (i : Fin ℓ) (hi : 0 < i.val), C i = L[i.val - 1]'(by omega) := by
    intro i hi
    have hne0 : i.val ≠ 0 := by omega
    simp only [C, hne0, ↓reduceDIte]
  have hC_inj : Function.Injective C := by
    intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso
      rw [hCpos j (by omega)] at hij
      simp only [C, hi0, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (hLT _ (hij ▸ List.getElem_mem (by omega)))).1 rfl
    · exfalso
      rw [hCpos i (by omega)] at hij
      simp only [C, hj0, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (hLT _ (hij.symm ▸ List.getElem_mem (by omega)))).1 rfl
    · rw [hCpos i (by omega), hCpos j (by omega)] at hij
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have hsub : i.val - 1 = j.val - 1 :=
        congrArg Fin.val (@hinj ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij)
      exact Fin.ext (by omega)
  have hC_mem : ∀ i, C i ∈ S := by
    intro i
    by_cases hi0 : i.val = 0
    · simp only [C, hi0, ↓reduceDIte]; exact hv₀
    · rw [hCpos i (by omega)]
      exact (Finset.mem_erase.mp (hLT _ (List.getElem_mem (by omega)))).2
  have hC01 : D.adj (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) := by
    rw [hC0, hCpos ⟨1, by omega⟩ (show 0 < 1 by omega)]
    have : L[0]'(by omega) = L.head hLne := (List.head_eq_getElem_zero hLne).symm
    simpa [this] using (D.mem_outNbrsOn.mp hLhd).2
  have hC0last : D.adj (C ⟨0, by omega⟩) (C ⟨ℓ - 1, by omega⟩) := by
    rw [hC0, hCpos ⟨ℓ - 1, by omega⟩ (show 0 < ℓ - 1 by omega)]
    have : L[ℓ - 1 - 1]'(by omega) = L.getLast hLne := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    simpa [this] using (D.mem_outNbrsOn.mp hLlast).2
  have hC_adj : ∀ i, D.undirAdj (C i) (C (cycNext hℓ0 i)) := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hℓ0⟩ := Fin.ext hi0
      have hnext1 : cycNext hℓ0 i = ⟨1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext, hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnext1, hi_eq]; exact Or.inl hC01
    · by_cases hilast : i.val + 1 = ℓ
      · have hi_eq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hnext0 : cycNext hℓ0 i = ⟨0, hℓ0⟩ := by
          apply Fin.ext; simp [cycNext, hilast]
        rw [hnext0, hi_eq]; exact Or.inr hC0last
      · have hnext_val : (cycNext hℓ0 i).val = i.val + 1 := by
          simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hCpos i (by omega), hCpos (cycNext hℓ0 i) (by omega)]
        have heq : (cycNext hℓ0 i).val - 1 = (i.val - 1) + 1 := by omega
        simp only [heq]
        exact hLadj (i.val - 1) (by omega)
  have hno_int : ∀ i : Fin ℓ, 2 ≤ i.val → i.val ≤ ℓ - 2 → ¬ D.adj (C ⟨0, by omega⟩) (C i) := by
    intro i hi2 hile hadj
    let L' := L.take i.val
    have hL'_len : L'.length = i.val := by simp [L']; omega
    have hL'_lt : L'.length < n := by omega
    have hL'_ne : L' ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    refine Nat.find_min hex hL'_lt ⟨by omega, L', rfl, ⟨?_, ?_, ?_⟩, hL'_ne, ?_, ?_⟩
    · exact hLnodup.take
    · intro x hx; exact hLT x (List.mem_of_mem_take hx)
    · intro k hk
      rw [List.getElem_take, List.getElem_take]
      exact hLadj k (by omega)
    · rw [List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hLne]
      exact hLhd
    · rw [List.getLast_eq_getElem, List.getElem_take]
      have hidx : L'.length - 1 = i.val - 1 := by omega
      simp only [hidx]
      rw [hC0, hCpos i (by omega)] at hadj
      exact D.mem_outNbrsOn.mpr ⟨(Finset.mem_erase.mp (hLT _ (List.getElem_mem (by omega)))).2, hadj⟩
  have hind : ∀ i j : Fin ℓ, 1 ≤ i.val → i.val + 2 ≤ j.val → ¬ D.undirAdj (C i) (C j) := by
    intro i j hi1 hij hadj
    let L' := L.take i.val ++ L.drop (j.val - 1)
    have htake_len : (L.take i.val).length = i.val := by rw [List.length_take]; omega
    have hdrop_len : (L.drop (j.val - 1)).length = L.length - (j.val - 1) := List.length_drop
    have hL'_len : L'.length < n := by
      simp only [L', List.length_append, htake_len, hdrop_len]; omega
    have htake_ne : L.take i.val ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hdrop_ne : L.drop (j.val - 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hL'_ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
    have hL'_nodup : L'.Nodup := by
      rw [List.nodup_append]
      refine ⟨hLnodup.take, hLnodup.drop, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨p, hp, hap⟩ := List.getElem_of_mem ha
      obtain ⟨q, hq, hbq⟩ := List.getElem_of_mem hb
      rw [List.getElem_take] at hap
      rw [List.getElem_drop] at hbq
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have hidx : p = j.val - 1 + q :=
        congrArg Fin.val (@hinj ⟨p, by omega⟩ ⟨j.val - 1 + q, by omega⟩ (hap.trans hbq.symm))
      omega
    refine Nat.find_min hex hL'_len ⟨by simp only [L', List.length_append, htake_len, hdrop_len]; omega,
      L', rfl, ⟨hL'_nodup, ?_, ?_⟩, hL'_ne, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hLT x (List.mem_of_mem_take h1)
      · exact hLT x (List.mem_of_mem_drop h2)
    · intro k hk
      have hk_bound : k + 1 < i.val + (L.length - (j.val - 1)) := by
        simpa only [L', List.length_append, htake_len, hdrop_len] using hk
      by_cases hk1 : k + 1 < i.val
      · rw [List.getElem_append_left (by rw [htake_len]; omega),
          List.getElem_append_left (by rw [htake_len]; omega),
          List.getElem_take, List.getElem_take]
        exact hLadj k (by omega)
      · by_cases hk2 : k + 1 = i.val
        · rw [List.getElem_append_left (by rw [htake_len]; omega),
            List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_take, List.getElem_drop]
          have hsub : k + 1 - (L.take i.val).length = 0 := by rw [htake_len]; omega
          simp only [hsub, Nat.add_zero]
          have hki : k = i.val - 1 := by omega
          simp only [hki]
          rw [hCpos i (by omega), hCpos j (by omega)] at hadj
          exact hadj
        · have hge : (L.take i.val).length ≤ k := by rw [htake_len]; omega
          rw [List.getElem_append_right hge, List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
          convert hLadj (j.val - 1 + (k - (L.take i.val).length)) (by omega) using 2
          omega
    · rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero,
        List.getElem_take, ← List.head_eq_getElem_zero hLne]
      exact hLhd
    · rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]
      exact hLlast
  exact ⟨ℓ, hℓ, C, hC_inj, hC0, hC_mem, hC01, hC0last, hC_adj, hno_int, hind⟩

/-- **Theorem 2.1 (All-`k` Asymmetric Hole-Rotation `k`-Coloring — Zero Brooks Exceptions, `∀ k ≥ 2`)**:
For every integer `k ≥ 2` and finite digraph `D` (digons allowed), if every nonempty subset `S`
satisfies either `min(d⁻_H, d⁺_H) ≤ k - 1` at some vertex, OR `Δ⁻_H ≤ k`, OR `Δ⁺_H ≤ k`, OR
`Δ(U(H)) ≤ 2k` (where `H = D.asym`), then `D.asym` admits an acyclic `k`-coloring on any target `U`. -/
theorem all_k_asymmetric_hole_rotation_coloringOn (D : Digraph V) (U : Finset V) (k : ℕ)
    (hk : 2 ≤ k)
    (hcond : ∀ S : Finset V, S ⊆ U → S.Nonempty →
      (∃ v ∈ S, min (D.asym.inDegOn S v) (D.asym.outDegOn S v) ≤ k - 1) ∨
      (∀ v ∈ S, D.asym.inDegOn S v ≤ k) ∨
      (∀ v ∈ S, D.asym.outDegOn S v ≤ k) ∨
      (∀ v ∈ S, D.asym.totDegOn S v ≤ 2 * k)) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoringOn U k c := by
  let H := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  by_contra hfail
  have hex : ∃ n, ∃ S : Finset V, S ⊆ U ∧ S.card = n ∧
      ¬ ∃ c : V → Fin k, H.IsAcyclicColoringOn S k c :=
    ⟨U.card, U, Finset.Subset.rfl, rfl, hfail⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨S, hSU, hScard, hno⟩
  have hmin : ∀ S' : Finset V, S' ⊂ S → ∃ c : V → Fin k, H.IsAcyclicColoringOn S' k c := by
    intro S' hssub
    by_contra hnot
    exact Nat.find_min hex (by rw [← hScard]; exact Finset.card_lt_card hssub)
      ⟨S', hssub.subset.trans hSU, rfl, hnot⟩
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hno ⟨fun _ => ⟨0, by omega⟩, fun i => by
      simpa using H.isAcyclic_empty⟩
  -- Step 1: Every vertex in `S` has `outDegOn ≥ k` and `inDegOn ≥ k`.
  have hge : ∀ v ∈ S, k ≤ H.outDegOn S v ∧ k ≤ H.inDegOn S v := by
    intro v hv
    obtain ⟨c, hc⟩ := hmin (S.erase v) (Finset.erase_ssubset hv)
    constructor
    · have hsurj := H.hole_coloring_out_surj hno hv hc
      have himg : (H.outNbrsOn S v).image c = Finset.univ := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hsurj a
      calc k = (Finset.univ : Finset (Fin k)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ = ((H.outNbrsOn S v).image c).card := by rw [himg]
        _ ≤ (H.outNbrsOn S v).card := Finset.card_image_le
    · have hsurj := H.hole_coloring_in_surj hno hv hc
      have himg : (H.inNbrsOn S v).image c = Finset.univ := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hsurj a
      calc k = (Finset.univ : Finset (Fin k)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ = ((H.inNbrsOn S v).image c).card := by rw [himg]
        _ ≤ (H.inNbrsOn S v).card := Finset.card_image_le
  -- Exact `k`-regularity on both sides.
  have hreg : ∀ v ∈ S, H.outDegOn S v = k ∧ H.inDegOn S v = k := by
    rcases hcond S hSU hS_ne with ⟨v, hv, hmin_deg⟩ | hΔin | hΔout | hΔtot
    · exfalso; have h2 := hge v hv; dsimp only [H] at h2; simp only [min_le_iff] at hmin_deg; omega
    · have hin_eq : ∀ v ∈ S, H.inDegOn S v = k := fun v hv => le_antisymm (hΔin v hv) (hge v hv).2
      have hsum : ∑ v ∈ S, H.outDegOn S v = ∑ v ∈ S, k := by
        rw [H.sum_outDegOn_eq_sum_inDegOn S]
        exact Finset.sum_congr rfl (fun v hv => hin_eq v hv)
      have hout_eq : ∀ v ∈ S, H.outDegOn S v = k := by
        intro v hv
        by_contra hne
        have hgt : k < H.outDegOn S v := by have := (hge v hv).1; omega
        have hlt : ∑ u ∈ S, k < ∑ u ∈ S, H.outDegOn S u :=
          Finset.sum_lt_sum (fun u hu => (hge u hu).1) ⟨v, hv, hgt⟩
        omega
      exact fun v hv => ⟨hout_eq v hv, hin_eq v hv⟩
    · have hout_eq : ∀ v ∈ S, H.outDegOn S v = k := fun v hv => le_antisymm (hΔout v hv) (hge v hv).1
      have hsum : ∑ v ∈ S, H.inDegOn S v = ∑ v ∈ S, k := by
        rw [← H.sum_outDegOn_eq_sum_inDegOn S]
        exact Finset.sum_congr rfl (fun v hv => hout_eq v hv)
      have hin_eq : ∀ v ∈ S, H.inDegOn S v = k := by
        intro v hv
        by_contra hne
        have hgt : k < H.inDegOn S v := by have := (hge v hv).2; omega
        have hlt : ∑ u ∈ S, k < ∑ u ∈ S, H.inDegOn S u :=
          Finset.sum_lt_sum (fun u hu => (hge u hu).2) ⟨v, hv, hgt⟩
        omega
      exact fun v hv => ⟨hout_eq v hv, hin_eq v hv⟩
    · intro v hv
      have htot := H.totDegOn_eq_add_of_oriented hH_ori S v
      have h1 : H.totDegOn S v ≤ 2 * k := hΔtot v hv
      have h2 := hge v hv
      omega
  -- Step 2 & 3: Pick `v₀ ∈ S`, use 2-connectivity to extract shortest chord-free cycle `C`.
  rcases hS_ne with ⟨v₀, hv₀⟩
  have hconn := H.two_connected_of_minimal_obstruction hno hmin hv₀
  obtain ⟨ℓ, hℓ, C, hC_inj, hC0, hC_mem, hC01, hC0last, hC_adj, hno_int, hind⟩ :=
    H.exists_shortest_out_chordfree_cycle hv₀ (by rw [(hreg v₀ hv₀).1]; exact hk) hconn
  let hℓ0 : 0 < ℓ := by omega
  have hstep : ∀ i, H.IsHoleStepOn S k (C i) (C (cycNext hℓ0 i)) := by
    intro i
    rcases hC_adj i with h | h
    · exact Or.inl ⟨h, (hreg _ (hC_mem i)).1⟩
    · exact Or.inr ⟨h, (hreg _ (hC_mem i)).2⟩
  obtain ⟨c₀, hc₀⟩ := hmin (S.erase (C ⟨0, hℓ0⟩)) (Finset.erase_ssubset (hC_mem ⟨0, hℓ0⟩))
  -- The initial word `w` is NOT constant since `C 1` and `C (ℓ-1)` are distinct out-neighbors of `C 0`.
  have hnot_const : ¬ (∀ a b : Fin (ℓ - 1),
      c₀ (C ⟨a.val + 1, by omega⟩) = c₀ (C ⟨b.val + 1, by omega⟩)) := by
    intro hconst
    have h1_last := hconst ⟨0, by omega⟩ ⟨ℓ - 2, by omega⟩
    have hidx1 : (⟨0 + 1, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ := Fin.ext rfl
    have hidx2 : (⟨ℓ - 2 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2] at h1_last
    have hinj := H.hole_coloring_out_inj hno (hC_mem ⟨0, hℓ0⟩) hc₀ (hreg _ (hC_mem ⟨0, hℓ0⟩)).1
    have heqC := hinj (H.mem_outNbrsOn.mpr ⟨hC_mem ⟨1, by omega⟩, hC01⟩)
      (H.mem_outNbrsOn.mpr ⟨hC_mem ⟨ℓ - 1, by omega⟩, hC0last⟩) h1_last
    have hfin : (1 : ℕ) = ℓ - 1 := congrArg Fin.val (hC_inj heqC)
    omega
  -- Rule (R1) forbids any single-pinned side.
  have hno_R1 : ∀ {r j : Fin ℓ} {N : Finset V}, j ≠ r →
      (N = H.outNbrsOn S (C r) ∨ N = H.inNbrsOn S (C r)) →
      C j ∈ N → (∀ x ∈ N, x ∈ Set.range C → x = C j) → False := by
    intro r j N hjr hside hmemN hinter
    have hcard : N.card = k := by
      rcases hside with rfl | rfl
      · exact (hreg _ (hC_mem r)).1
      · exact (hreg _ (hC_mem r)).2
    exact hnot_const (H.lapWalk_single_pinned_const hℓ hC_inj hno hC_mem hstep hc₀ hjr hside
      hcard hmemN hinter)
  -- Step 4: Case split `ℓ = 3` vs `ℓ ≥ 4`.
  by_cases hℓ3 : ℓ = 3
  · have hadj12 : H.undirAdj (C ⟨1, by omega⟩) (C ⟨2, by omega⟩) := by
      have := hC_adj ⟨1, by omega⟩
      have hnext : cycNext hℓ0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        apply Fin.ext; simp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rwa [hnext] at this
    rcases hadj12 with h12 | h21
    · refine hno_R1 (r := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
        (N := H.outNbrsOn S (C ⟨1, by omega⟩))
        (by intro h; have : (2 : ℕ) = 1 := congrArg Fin.val h; omega)
        (Or.inl rfl) (H.mem_outNbrsOn.mpr ⟨hC_mem _, h12⟩) ?_
      rintro x hx ⟨q, rfl⟩
      have hadj := (H.mem_outNbrsOn.mp hx).2
      have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 := by omega
      rcases hq with hq0 | hq1 | hq2
      · have : q = ⟨0, by omega⟩ := Fin.ext hq0
        rw [this] at hadj; exact False.elim (hH_ori _ _ hC01 hadj)
      · have : q = ⟨1, by omega⟩ := Fin.ext hq1
        rw [this] at hadj; exact False.elim (H.loopless _ hadj)
      · exact congrArg C (Fin.ext hq2)
    · have hC02 : H.adj (C ⟨0, by omega⟩) (C ⟨2, by omega⟩) := by
        have hidx : (⟨ℓ - 1, by omega⟩ : Fin ℓ) = ⟨2, by omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [hidx] at hC0last
      refine hno_R1 (r := ⟨2, by omega⟩) (j := ⟨1, by omega⟩)
        (N := H.outNbrsOn S (C ⟨2, by omega⟩))
        (by intro h; have : (1 : ℕ) = 2 := congrArg Fin.val h; omega)
        (Or.inl rfl) (H.mem_outNbrsOn.mpr ⟨hC_mem _, h21⟩) ?_
      rintro x hx ⟨q, rfl⟩
      have hadj := (H.mem_outNbrsOn.mp hx).2
      have hq : q.val = 0 ∨ q.val = 1 ∨ q.val = 2 := by omega
      rcases hq with hq0 | hq1 | hq2
      · have : q = ⟨0, by omega⟩ := Fin.ext hq0
        rw [this] at hadj; exact False.elim (hH_ori _ _ hC02 hadj)
      · exact congrArg C (Fin.ext hq1)
      · have : q = ⟨2, by omega⟩ := Fin.ext hq2
        rw [this] at hadj; exact False.elim (H.loopless _ hadj)
  · have hℓ4 : 4 ≤ ℓ := by omega
    -- `C 1` cannot point to `C 2` (else Rule R1 on `outNbrs (C 1)`), so `C 2 → C 1`.
    have h21 : H.adj (C ⟨2, by omega⟩) (C ⟨1, by omega⟩) := by
      have hadj : H.undirAdj (C ⟨1, by omega⟩) (C ⟨2, by omega⟩) := by
        have := hC_adj ⟨1, by omega⟩
        have hnext : cycNext hℓ0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
          apply Fin.ext; simp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rwa [hnext] at this
      rcases hadj with h12 | h21
      · exfalso
        refine hno_R1 (r := ⟨1, by omega⟩) (j := ⟨2, by omega⟩)
          (N := H.outNbrsOn S (C ⟨1, by omega⟩))
          (by intro h; have : (2 : ℕ) = 1 := congrArg Fin.val h; omega)
          (Or.inl rfl) (H.mem_outNbrsOn.mpr ⟨hC_mem _, h12⟩) ?_
        rintro x hx ⟨q, rfl⟩
        have hqadj := (H.mem_outNbrsOn.mp hx).2
        by_cases hq0 : q.val = 0
        · rw [(Fin.ext hq0 : q = ⟨0, by omega⟩)] at hqadj
          exact False.elim (hH_ori _ _ hC01 hqadj)
        · by_cases hq1 : q.val = 1
          · rw [(Fin.ext hq1 : q = ⟨1, by omega⟩)] at hqadj
            exact False.elim (H.loopless _ hqadj)
          · by_cases hq2 : q.val = 2
            · exact congrArg C (Fin.ext hq2)
            · exact False.elim (hind ⟨1, by omega⟩ q (by dsimp only; omega) (by dsimp only; omega) (Or.inl hqadj))
      · exact h21
    -- Symmetrically `C (ℓ-2) → C (ℓ-1)`.
    have hlast_in : H.adj (C ⟨ℓ - 2, by omega⟩) (C ⟨ℓ - 1, by omega⟩) := by
      have hadj : H.undirAdj (C ⟨ℓ - 2, by omega⟩) (C ⟨ℓ - 1, by omega⟩) := by
        have := hC_adj ⟨ℓ - 2, by omega⟩
        have hnext : cycNext hℓ0 ⟨ℓ - 2, by omega⟩ = ⟨ℓ - 1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]
          rw [show ℓ - 2 + 1 = ℓ - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        rwa [hnext] at this
      rcases hadj with hfwd | hbwd
      · exact hfwd
      · exfalso
        refine hno_R1 (r := ⟨ℓ - 1, by omega⟩) (j := ⟨ℓ - 2, by omega⟩)
          (N := H.outNbrsOn S (C ⟨ℓ - 1, by omega⟩))
          (by intro h; have : ℓ - 2 = ℓ - 1 := congrArg Fin.val h; omega)
          (Or.inl rfl) (H.mem_outNbrsOn.mpr ⟨hC_mem _, hbwd⟩) ?_
        rintro x hx ⟨q, rfl⟩
        have hqadj := (H.mem_outNbrsOn.mp hx).2
        by_cases hq0 : q.val = 0
        · rw [(Fin.ext hq0 : q = ⟨0, by omega⟩)] at hqadj
          exact False.elim (hH_ori _ _ hC0last hqadj)
        · by_cases hqlast : q.val = ℓ - 1
          · rw [(Fin.ext hqlast : q = ⟨ℓ - 1, by omega⟩)] at hqadj
            exact False.elim (H.loopless _ hqadj)
          · by_cases hql2 : q.val = ℓ - 2
            · exact congrArg C (Fin.ext hql2)
            · exact False.elim (hind q ⟨ℓ - 1, by omega⟩ (by omega) (by dsimp only; omega) (Or.inr hqadj))
    -- Rule (R2) at `C 1` forces `Even (ℓ - 1)`.
    have heven_m : Even (ℓ - 1) := by
      have hprev1 : cycPrev hℓ0 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; simp only [cycPrev]
        rw [show 1 + ℓ - 1 = ℓ by omega, Nat.mod_self]
      have hnext1 : cycNext hℓ0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      refine H.lapWalk_two_pinned_even hℓ hC_inj hno hC_mem hstep hc₀
        (r := ⟨1, by omega⟩) (N := H.inNbrsOn S (C ⟨1, by omega⟩)) (Or.inr rfl)
        (hreg _ (hC_mem _)).2
        (by rw [hprev1]; exact H.mem_inNbrsOn.mpr ⟨hC_mem _, hC01⟩)
        (by rw [hnext1]; exact H.mem_inNbrsOn.mpr ⟨hC_mem _, h21⟩) ?_
      rintro x hx ⟨q, rfl⟩
      have hqadj := (H.mem_inNbrsOn.mp hx).2
      rw [hprev1, hnext1]
      by_cases hq0 : q.val = 0
      · exact Or.inl (congrArg C (Fin.ext hq0))
      · by_cases hq1 : q.val = 1
        · rw [(Fin.ext hq1 : q = ⟨1, by omega⟩)] at hqadj
          exact False.elim (H.loopless _ hqadj)
        · by_cases hq2 : q.val = 2
          · exact Or.inr (congrArg C (Fin.ext hq2))
          · exact False.elim (hind ⟨1, by omega⟩ q (by dsimp only; omega) (by dsimp only; omega) (Or.inr hqadj))
    -- Interior path `C 1, ..., C (ℓ-1)` strictly alternates directions by Rule (R1) on in-neighbors.
    have halt : ∀ r (hr : 1 ≤ r) (hr2 : r ≤ ℓ - 2),
        (Odd r → H.adj (C ⟨r + 1, by omega⟩) (C ⟨r, by omega⟩)) ∧
        (Even r → H.adj (C ⟨r, by omega⟩) (C ⟨r + 1, by omega⟩)) := by
      intro r
      induction r with
      | zero => intro hr; omega
      | succ r ih =>
        intro hr hr2
        by_cases hr0 : r = 0
        · subst hr0
          refine ⟨fun _ => h21, fun hev => False.elim (by exact (Nat.not_even_one) hev)⟩
        · have ih' := ih (by omega) (by omega)
          have hadj_next : H.undirAdj (C ⟨r + 1, by omega⟩) (C ⟨r + 2, by omega⟩) := by
            have := hC_adj ⟨r + 1, by omega⟩
            have hnx : cycNext hℓ0 ⟨r + 1, by omega⟩ = ⟨r + 2, by omega⟩ := by
              apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
            rwa [hnx] at this
          have hint_in : ∀ q : Fin ℓ, H.adj (C q) (C ⟨r + 1, by omega⟩) →
              q.val = r ∨ q.val = r + 2 := by
            intro q hqadj
            by_cases hq0 : q.val = 0
            · rw [(Fin.ext hq0 : q = ⟨0, by omega⟩)] at hqadj
              exact False.elim (hno_int ⟨r + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hqadj)
            · by_cases hqr : q.val = r
              · exact Or.inl hqr
              · by_cases hqr1 : q.val = r + 1
                · rw [(Fin.ext hqr1 : q = ⟨r + 1, by omega⟩)] at hqadj
                  exact False.elim (H.loopless _ hqadj)
                · by_cases hqr2 : q.val = r + 2
                  · exact Or.inr hqr2
                  · exfalso
                    by_cases hlt : q.val < r
                    · exact hind q ⟨r + 1, by omega⟩ (by omega) (by dsimp only; omega) (Or.inl hqadj)
                    · exact hind ⟨r + 1, by omega⟩ q (by dsimp only; omega) (by dsimp only; omega) (Or.inr hqadj)
          constructor
          · intro hodd_s
            have hev_r : Even r := by rcases hodd_s with ⟨t, ht⟩; exact ⟨t, by omega⟩
            have hprev_in : H.adj (C ⟨r, by omega⟩) (C ⟨r + 1, by omega⟩) := ih'.2 hev_r
            rcases hadj_next with hfwd | hbwd
            · exfalso
              refine hno_R1 (r := ⟨r + 1, by omega⟩) (j := ⟨r, by omega⟩)
                (N := H.inNbrsOn S (C ⟨r + 1, by omega⟩))
                (by intro h; have : r = r + 1 := congrArg Fin.val h; omega)
                (Or.inr rfl) (H.mem_inNbrsOn.mpr ⟨hC_mem _, hprev_in⟩) ?_
              rintro x hx ⟨q, rfl⟩
              rcases hint_in q (H.mem_inNbrsOn.mp hx).2 with hq | hq
              · exact congrArg C (Fin.ext hq)
              · rw [(Fin.ext hq : q = ⟨r + 2, by omega⟩)] at hx
                exact False.elim (hH_ori _ _ hfwd (H.mem_inNbrsOn.mp hx).2)
            · exact hbwd
          · intro hev_s
            have hodd_r : Odd r := by rcases hev_s with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
            have hprev_out : H.adj (C ⟨r + 1, by omega⟩) (C ⟨r, by omega⟩) := ih'.1 hodd_r
            rcases hadj_next with hfwd | hbwd
            · exact hfwd
            · exfalso
              refine hno_R1 (r := ⟨r + 1, by omega⟩) (j := ⟨r + 2, by omega⟩)
                (N := H.inNbrsOn S (C ⟨r + 1, by omega⟩))
                (by intro h; have : r + 2 = r + 1 := congrArg Fin.val h; omega)
                (Or.inr rfl) (H.mem_inNbrsOn.mpr ⟨hC_mem _, hbwd⟩) ?_
              rintro x hx ⟨q, rfl⟩
              rcases hint_in q (H.mem_inNbrsOn.mp hx).2 with hq | hq
              · rw [(Fin.ext hq : q = ⟨r, by omega⟩)] at hx
                exact False.elim (hH_ori _ _ hprev_out (H.mem_inNbrsOn.mp hx).2)
              · exact congrArg C (Fin.ext hq)
    have hodd_last : Odd (ℓ - 2) := by
      rcases heven_m with ⟨d, hd⟩
      refine ⟨d - 1, ?_⟩; omega
    have hcontra := (halt (ℓ - 2) (by omega) le_rfl).1 hodd_last
    have hidx : (⟨ℓ - 2 + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at hcontra
    exact hH_ori _ _ hlast_in hcontra

/-- Global form of Theorem 2.1 on `Finset.univ`. -/
theorem all_k_asymmetric_hole_rotation_coloring [Fintype V] (D : Digraph V) (k : ℕ)
    (hk : 2 ≤ k)
    (hcond : ∀ S : Finset V, S.Nonempty →
      (∃ v ∈ S, min (D.asym.inDegOn S v) (D.asym.outDegOn S v) ≤ k - 1) ∨
      (∀ v ∈ S, D.asym.inDegOn S v ≤ k) ∨
      (∀ v ∈ S, D.asym.outDegOn S v ≤ k) ∨
      (∀ v ∈ S, D.asym.totDegOn S v ≤ 2 * k)) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoring k c :=
  D.all_k_asymmetric_hole_rotation_coloringOn Finset.univ k hk (fun S _ hne => hcond S hne)

/-- Specialization of Theorem 2.1: `Δ⁻(D_asym[U]) ≤ k ⇒` acyclic `k`-coloring on `U` (`k ≥ 2`). -/
theorem asym_coloringOn_of_inDegOn_le (D : Digraph V) (U : Finset V) (k : ℕ) (hk : 2 ≤ k)
    (hΔ : ∀ v ∈ U, D.asym.inDegOn U v ≤ k) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoringOn U k c :=
  D.all_k_asymmetric_hole_rotation_coloringOn U k hk fun _ hSU _ =>
    Or.inr (Or.inl fun v hv => (D.asym.inDegOn_mono hSU v).trans (hΔ v (hSU hv)))

/-- Specialization of Theorem 2.1: `Δ⁻(D_asym) ≤ k ⇒` acyclic `k`-coloring (`k ≥ 2`). -/
theorem asym_coloring_of_inDeg_le [Fintype V] (D : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    (hΔ : ∀ v, D.asym.inDeg v ≤ k) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoring k c :=
  D.asym_coloringOn_of_inDegOn_le Finset.univ k hk (fun v _ => hΔ v)

/-- Specialization of Theorem 2.1: `Δ⁺(D_asym) ≤ k ⇒` acyclic `k`-coloring (`k ≥ 2`). -/
theorem asym_coloring_of_outDeg_le [Fintype V] (D : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    (hΔ : ∀ v, D.asym.outDeg v ≤ k) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoring k c :=
  D.all_k_asymmetric_hole_rotation_coloring k hk fun S _ =>
    Or.inr (Or.inr (Or.inl fun v _ => (D.asym.outDegOn_mono (Finset.subset_univ S) v).trans (hΔ v)))

/-- Specialization of Theorem 2.1: `Δ(U(D_asym[U])) ≤ 2k ⇒` acyclic `k`-coloring on `U` (`k ≥ 2`). -/
theorem asym_coloringOn_of_totDegOn_le (D : Digraph V) (U : Finset V) (k : ℕ) (hk : 2 ≤ k)
    (hΔ : ∀ v ∈ U, D.asym.totDegOn U v ≤ 2 * k) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoringOn U k c :=
  D.all_k_asymmetric_hole_rotation_coloringOn U k hk fun _ hSU _ =>
    Or.inr (Or.inr (Or.inr fun v hv => (D.asym.totDegOn_mono hSU v).trans (hΔ v (hSU hv))))

/-- Specialization of Theorem 2.1: `Δ(U(D_asym)) ≤ 2k ⇒` acyclic `k`-coloring (`k ≥ 2`). -/
theorem asym_coloring_of_totDeg_le [Fintype V] (D : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    (hΔ : ∀ v, D.asym.totDeg v ≤ 2 * k) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoring k c :=
  D.asym_coloringOn_of_totDegOn_le Finset.univ k hk (fun v _ => hΔ v)

/-- **Kernel-Perfect `k`-Partition**: every subset `U` with `Δ⁻(D_asym[U]) ≤ k` (`k ≥ 2`)
partitions into `k` kernel-perfect sets of `D` (digons allowed!). -/
theorem kp_partition_of_inDegOn_le (D : Digraph V) (U : Finset V) (k : ℕ) (hk : 2 ≤ k)
    (hΔ : ∀ v ∈ U, D.asym.inDegOn U v ≤ k) :
    ∃ c : V → Fin k, ∀ i : Fin k, D.IsKernelPerfect (U.filter (fun v => c v = i)) := by
  obtain ⟨c, hc⟩ := D.asym_coloringOn_of_inDegOn_le U k hk hΔ
  exact ⟨c, fun i => D.Richardson_asym_dag_kp _ (hc i)⟩

/-- Helper for Lovász potential: removing a vertex `v ∈ A` drops the internal degree sum by
`2 * totDegOn A v`. -/
private lemma sum_totDegOn_erase (H : Digraph V) (A : Finset V) {v : V} (hv : v ∈ A) :
    ∑ u ∈ A, H.totDegOn A u =
      ∑ u ∈ A.erase v, H.totDegOn (A.erase v) u + 2 * H.totDegOn A v := by
  have h1 : ∑ u ∈ A, H.totDegOn A u =
      H.totDegOn A v + ∑ u ∈ A.erase v, H.totDegOn A u := by
    rw [← Finset.add_sum_erase _ _ hv]
  have h2 : ∑ u ∈ A.erase v, H.totDegOn A u =
      ∑ u ∈ A.erase v, H.totDegOn (A.erase v) u + H.totDegOn A v := by
    have hsplit : ∀ u ∈ A.erase v,
        H.totDegOn A u = H.totDegOn (A.erase v) u + if H.undirAdj v u then 1 else 0 := by
      intro u hu
      have hne : u ≠ v := (Finset.mem_erase.mp hu).1
      unfold totDegOn undirNbrsOn
      by_cases hadj : H.undirAdj v u
      · have heq : A.filter (fun w => H.undirAdj u w) =
            insert v ((A.erase v).filter (fun w => H.undirAdj u w)) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          by_cases hwv : w = v
          · subst hwv; simp [hv, H.undirAdj_symm hadj]
          · simp [hwv]
        rw [heq, Finset.card_insert_of_notMem (by simp), if_pos_helper hadj]
      · have heq : A.filter (fun w => H.undirAdj u w) =
            (A.erase v).filter (fun w => H.undirAdj u w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase]
          by_cases hwv : w = v
          · subst hwv; simp [show ¬ H.undirAdj u w from fun h => hadj h.symm]
          · simp [hwv]
        rw [heq]
        simp only [hadj, ↓reduceIte, Nat.add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    have hcard : H.totDegOn A v = ∑ u ∈ A.erase v, if H.undirAdj v u then 1 else 0 := by
      unfold totDegOn undirNbrsOn
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Finset.add_sum_erase _ _ hv]
      simp [H.undirAdj_irrefl v]
    exact hcard.symm
  omega
where
  if_pos_helper {P : Prop} [Decidable P] (h : P) : (if P then 1 else 0) = 1 := by
    simp [h]

/-- **Theorem 2.2 (Lovász–Hole-Rotation `4/5`-Brooks Bound, `∀ k ≥ 2`)**:
If `Δ(U(D_asym)) ≤ 5 ⌊k/2⌋ + 2 (k mod 2) - 1`, then `D_asym` admits an acyclic `k`-coloring. -/
theorem lovasz_four_fifths_brooks [Fintype V] (D : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    (hΔ : ∀ v, D.asym.totDeg v ≤ 5 * (k / 2) + 2 * (k % 2) - 1) :
    ∃ c : V → Fin k, D.asym.IsAcyclicColoring k c := by
  let H := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  let m : ℕ := k / 2
  let s : ℕ := k % 2
  let B : ℕ := m + s
  have hB_pos : 0 < B := by omega
  have h2ms : 2 * m + s = k := by omega
  let cap : Fin B → ℕ := fun a => if a.val < m then 4 else 1
  let wt : Fin B → ℕ := fun a => if a.val < m then 2 else 5
  have hwt_cap : ∀ a : Fin B, wt a * (cap a + 1) = 10 := by
    intro a; dsimp only [wt, cap]; split_ifs <;> rfl
  have hwt_pos : ∀ a : Fin B, 0 < wt a := by
    intro a; dsimp only [wt]; split_ifs <;> omega
  have hsum_cap : ∑ a : Fin B, (cap a + 1) = 5 * m + 2 * s := by
    have hsplit : ∑ a : Fin B, (cap a + 1) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin B => a.val < m), 5 +
        ∑ a ∈ Finset.univ.filter (fun a : Fin B => ¬ a.val < m), 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin B => a.val < m)]
      congr 1
      · refine Finset.sum_congr rfl (fun a ha => ?_)
        have hlt : a.val < m := (Finset.mem_filter.mp ha).2
        simp [cap, hlt]
      · refine Finset.sum_congr rfl (fun a ha => ?_)
        have hge : ¬ a.val < m := (Finset.mem_filter.mp ha).2
        simp [cap, hge]
    rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcard1 : (Finset.univ.filter (fun a : Fin B => a.val < m)).card = m := by
      let emb : Fin m → Fin B := fun i => ⟨i.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun i j h =>
        Fin.ext (congrArg (Fin.val : Fin B → ℕ) h)
      have heq : Finset.univ.filter (fun a : Fin B => a.val < m) =
          (Finset.univ : Finset (Fin m)).image emb := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        constructor
        · intro hlt; exact ⟨⟨a.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [heq, Finset.card_image_of_injective Finset.univ hemb_inj,
        Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.filter (fun a : Fin B => ¬ a.val < m)).card = s := by
      have htot : (Finset.univ.filter (fun a : Fin B => a.val < m)).card +
          (Finset.univ.filter (fun a : Fin B => ¬ a.val < m)).card =
          (Finset.univ : Finset (Fin B)).card := by
        simp only [Finset.card_eq_sum_ones]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ _ _
      rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [hcard1, hcard2]; ring
  let blk (f : V → Fin B) (a : Fin B) : Finset V := Finset.univ.filter (fun u => f u = a)
  let pot (f : V → Fin B) : ℕ :=
    ∑ a : Fin B, wt a * ∑ u ∈ blk f a, H.totDegOn (blk f a) u
  have hex_pot : ∃ p, ∃ f : V → Fin B, pot f = p :=
    ⟨pot (fun _ => ⟨0, hB_pos⟩), fun _ => ⟨0, hB_pos⟩, rfl⟩
  obtain ⟨f, hf_pot⟩ := Nat.find_spec hex_pot
  have hf_min : ∀ f' : V → Fin B, pot f ≤ pot f' := by
    intro f'
    rw [hf_pot]
    exact Nat.find_min' hex_pot ⟨f', rfl⟩
  -- At a potential minimizer, every vertex respects its block capacity.
  have hgood : ∀ v : V, H.totDegOn (blk f (f v)) v ≤ cap (f v) := by
    intro v
    by_contra hbad
    have hge : cap (f v) + 1 ≤ H.totDegOn (blk f (f v)) v := by omega
    have hsum_deg : ∑ a : Fin B, H.totDegOn (blk f a) v = H.totDeg v := by
      have hpart : ∀ u ∈ H.undirNbrs v, ∃! a : Fin B, u ∈ H.undirNbrsOn (blk f a) v := by
        intro u hu
        refine ⟨f u, H.mem_undirNbrsOn.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩,
          (H.mem_undirNbrsOn.mp hu).2⟩, ?_⟩
        intro a ha
        exact ((Finset.mem_filter.mp (H.mem_undirNbrsOn.mp ha).1).2).symm
      have hbiU : Finset.univ.biUnion (fun a : Fin B => H.undirNbrsOn (blk f a) v) =
          H.undirNbrs v := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, undirNbrs, mem_undirNbrsOn,
          blk, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hadj⟩ => hadj, fun hadj => ⟨f u, rfl, hadj⟩⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin B)))
          (fun a => H.undirNbrsOn (blk f a) v) := by
        intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun u hua hub =>
          hab (((Finset.mem_filter.mp (H.mem_undirNbrsOn.mp hua).1).2).symm.trans
            (Finset.mem_filter.mp (H.mem_undirNbrsOn.mp hub).1).2)
      calc ∑ a : Fin B, H.totDegOn (blk f a) v
          = (Finset.univ.biUnion (fun a : Fin B => H.undirNbrsOn (blk f a) v)).card :=
              (Finset.card_biUnion hdisj).symm
        _ = (H.undirNbrs v).card := by rw [hbiU]
        _ = H.totDeg v := rfl
    -- Pigeonhole: some `b ≠ f v` has `totDegOn (blk f b) v ≤ cap b`.
    have hex_b : ∃ b : Fin B, b ≠ f v ∧ H.totDegOn (blk f b) v ≤ cap b := by
      by_contra hnone
      push Not at hnone
      have hsum_other :
          ∑ b ∈ Finset.univ.erase (f v), (cap b + 1) ≤
            ∑ b ∈ Finset.univ.erase (f v), H.totDegOn (blk f b) v :=
        Finset.sum_le_sum (fun b hb => hnone b (Finset.mem_erase.mp hb).1)
      have hsum_all :
          ∑ b : Fin B, (cap b + 1) ≤ ∑ b : Fin B, H.totDegOn (blk f b) v := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f v)),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (f v))]
        omega
      rw [hsum_cap, hsum_deg] at hsum_all
      have hΔv : H.totDeg v ≤ 5 * m + 2 * s - 1 := hΔ v
      omega
    rcases hex_b with ⟨b, hbfv, hb_le⟩
    let a := f v
    let f' := Function.update f v b
    have hblk_a : blk f' a = (blk f a).erase v := by
      ext u
      by_cases huv : u = v
      · subst huv; simp [blk, f', hbfv, a]
      · simp [blk, f', huv]
    have hblk_b : blk f' b = insert v (blk f b) := by
      ext u
      by_cases huv : u = v
      · subst huv; simp [blk, f']
      · simp [blk, f', huv]
    have hblk_other : ∀ c : Fin B, c ≠ a → c ≠ b → blk f' c = blk f c := by
      intro c hca hcb
      ext u
      by_cases huv : u = v
      · subst huv; simp [blk, f', Ne.symm hcb, Ne.symm hca, a]
      · simp [blk, f', huv]
    have hva : v ∈ blk f a := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    have hvb_not : v ∉ blk f b := by simp [blk, Ne.symm hbfv]
    have hdeg_a := H.sum_totDegOn_erase (blk f a) hva
    have hdeg_b := H.sum_totDegOn_erase (insert v (blk f b)) (Finset.mem_insert_self v _)
    rw [Finset.erase_insert hvb_not] at hdeg_b
    have htot_ins : H.totDegOn (insert v (blk f b)) v = H.totDegOn (blk f b) v := by
      unfold totDegOn undirNbrsOn
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hadj⟩
        · exact False.elim (H.undirAdj_irrefl _ hadj)
        · exact ⟨hu, hadj⟩
      · rintro ⟨hu, hadj⟩; exact ⟨Or.inr hu, hadj⟩
    rw [htot_ins] at hdeg_b
    -- Compare potentials `pot f'` and `pot f`.
    let term (g : V → Fin B) (c : Fin B) : ℕ :=
      wt c * ∑ u ∈ blk g c, H.totDegOn (blk g c) u
    have hpot_split : ∀ g : V → Fin B,
        pot g = term g a + term g b + ∑ c ∈ (Finset.univ.erase a).erase b, term g c := by
      intro g
      dsimp only [pot, term]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hbfv, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ hb_in, add_assoc]
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, term f' c =
        ∑ c ∈ (Finset.univ.erase a).erase b, term f c := by
      refine Finset.sum_congr rfl (fun c hc => ?_)
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp only [term, hblk_other c hca hcb]
    have hterm_a : term f a = term f' a + wt a * (2 * H.totDegOn (blk f a) v) := by
      simp only [term, hblk_a, hdeg_a, mul_add]
    have hterm_b : term f' b = term f b + wt b * (2 * H.totDegOn (blk f b) v) := by
      simp only [term, hblk_b, hdeg_b, mul_add]
    have hwb_lt : wt b * H.totDegOn (blk f b) v < wt a * H.totDegOn (blk f a) v := by
      have h1 : wt a * (cap a + 1) ≤ wt a * H.totDegOn (blk f a) v := Nat.mul_le_mul_left _ hge
      have h2 : wt b * H.totDegOn (blk f b) v ≤ wt b * cap b := Nat.mul_le_mul_left _ hb_le
      have h3 : wt b * cap b + wt b = 10 := by
        have := hwt_cap b; rw [mul_add, mul_one] at this; exact this
      have h4 : wt a * (cap a + 1) = 10 := hwt_cap a
      have h5 := hwt_pos b
      omega
    have hlt_pot : pot f' < pot f := by
      rw [hpot_split f', hpot_split f, hrest, hterm_a, hterm_b]
      have : wt b * (2 * H.totDegOn (blk f b) v) < wt a * (2 * H.totDegOn (blk f a) v) := by
        have hcomm1 : wt b * (2 * H.totDegOn (blk f b) v) = 2 * (wt b * H.totDegOn (blk f b) v) := by
          ring
        have hcomm2 : wt a * (2 * H.totDegOn (blk f a) v) = 2 * (wt a * H.totDegOn (blk f a) v) := by
          ring
        omega
      omega
    exact absurd (hf_min f') (by omega)
  -- Color each capacity-4 block with 2 colors via Theorem 2.1, and the capacity-1 block with 1 color.
  have hcol_block : ∀ a : Fin B, a.val < m →
      ∃ c : V → Fin 2, H.IsAcyclicColoringOn (blk f a) 2 c := by
    intro a ha
    refine D.asym_coloringOn_of_totDegOn_le (blk f a) 2 le_rfl (fun v hv => ?_)
    have hfv : f v = a := (Finset.mem_filter.mp hv).2
    have hle := hgood v
    rw [hfv] at hle
    simp only [cap, ha, ↓reduceIte] at hle
    exact hle
  choose cblk hcblk using hcol_block
  let col : V → Fin k := fun v =>
    if hv : (f v).val < m then
      ⟨2 * (f v).val + (cblk (f v) hv v).val, by have := (cblk (f v) hv v).isLt; omega⟩
    else
      ⟨2 * m, by have := (f v).isLt; omega⟩
  refine ⟨col, fun i => ?_⟩
  by_cases hi : i.val < 2 * m
  · let a : Fin B := ⟨i.val / 2, by omega⟩
    have ha : a.val < m := by simp only [a]; omega
    let r : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
    refine (hcblk a ha r).mono ?_
    intro v hv
    have hcol_v : col v = i := (Finset.mem_filter.mp hv).2
    by_cases hfv : (f v).val < m
    · simp only [col, hfv, ↓reduceDIte] at hcol_v
      have hval : 2 * (f v).val + (cblk (f v) hfv v).val = i.val := congrArg Fin.val hcol_v
      have hlt2 : (cblk (f v) hfv v).val < 2 := (cblk (f v) hfv v).isLt
      have hfa : f v = a := Fin.ext (by simp only [a]; omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfa⟩, ?_⟩
      have hceq : cblk a ha v = cblk (f v) hfv v := by
        have helper : ∀ (b1 b2 : Fin B) (hb1 : b1.val < m) (hb2 : b2.val < m),
            b1 = b2 → cblk b1 hb1 v = cblk b2 hb2 v := by
          intro b1 b2 _ _ h; subst h; rfl
        exact helper a (f v) ha hfv hfa.symm
      rw [hceq]
      exact Fin.ext (by simp only [r]; omega)
    · exfalso
      simp only [col, hfv, ↓reduceDIte] at hcol_v
      have hval : 2 * m = i.val := congrArg Fin.val hcol_v
      omega
  · -- Remaining color `2 * m` is inside the capacity-1 block (when `s = 1`).
    have hs1 : s = 1 := by omega
    let a : Fin B := ⟨m, by omega⟩
    have hblk_acyc : H.IsAcyclic (blk f a) := by
      refine H.isAcyclic_of_totDegOn_le_one hH_ori (fun v hv => ?_)
      have hfv : f v = a := (Finset.mem_filter.mp hv).2
      have hle := hgood v
      rw [hfv] at hle
      simp only [cap, a, lt_irrefl, ↓reduceIte] at hle
      exact hle
    refine hblk_acyc.mono ?_
    intro v hv
    have hcol_v : col v = i := (Finset.mem_filter.mp hv).2
    by_cases hfv : (f v).val < m
    · exfalso
      simp only [col, hfv, ↓reduceDIte] at hcol_v
      have hval : 2 * (f v).val + (cblk (f v) hfv v).val = i.val := congrArg Fin.val hcol_v
      have hlt2 : (cblk (f v) hfv v).val < 2 := (cblk (f v) hfv v).isLt
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, Fin.ext ?_⟩
      have := (f v).isLt
      simp only [a]; omega

/-- Ceiling form of Theorem 2.2: `vec_chi(D_asym) ≤ ⌈2 (Δ(U(D_asym)) + 1) / 5⌉`. -/
theorem lovasz_four_fifths_brooks_ceil [Fintype V] (D : Digraph V) (Δ : ℕ)
    (hΔ : ∀ v, D.asym.totDeg v ≤ Δ) :
    ∃ c : V → Fin ((2 * (Δ + 1) + 4) / 5),
      D.asym.IsAcyclicColoring ((2 * (Δ + 1) + 4) / 5) c := by
  let k := (2 * (Δ + 1) + 4) / 5
  by_cases hΔ1 : Δ ≤ 1
  · have hk1 : k = 1 := by dsimp only [k]; omega
    refine ⟨fun _ => ⟨0, by omega⟩, fun i => ?_⟩
    refine (D.asym.isAcyclic_of_totDegOn_le_one D.asym_isOriented (fun v _ => ?_)).mono
      (Finset.filter_subset _ _)
    exact (hΔ v).trans hΔ1
  · have hk2 : 2 ≤ k := by dsimp only [k]; omega
    refine D.lovasz_four_fifths_brooks k hk2 (fun v => (hΔ v).trans ?_)
    dsimp only [k]
    omega

/-! ## Section 4: Hole-Mobility Digraph `M(D)` & `(2,2)`-Directed-Cactus Structure (`Neon #7`) -/

/-- Minimal 3-dichromatic (vertex-3-dicritical) oriented graph: oriented, not acyclically
2-colorable, yet every vertex-deleted subdigraph is acyclically 2-colorable. -/
def IsMinimal3Dicritical [Fintype V] (D : Digraph V) : Prop :=
  D.IsOriented ∧
  (¬ ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c) ∧
  (∀ v : V, ∃ c : V → Fin 2, D.IsAcyclicColoringOn (Finset.univ.erase v) 2 c)

lemma isMinimal3Dicritical_rev [Fintype V] {D : Digraph V} (hD : D.IsMinimal3Dicritical) :
    D.rev.IsMinimal3Dicritical := by
  refine ⟨D.rev_isOriented hD.1, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact hD.2.1 ⟨c, (D.isAcyclicColoringOn_rev_iff _ 2 c).mp hc⟩
  · intro v
    obtain ⟨c, hc⟩ := hD.2.2 v
    exact ⟨c, (D.isAcyclicColoringOn_rev_iff _ 2 c).mpr hc⟩

lemma isMinimal3Dicritical_deg_ge_two [Fintype V] {D : Digraph V} (hD : D.IsMinimal3Dicritical)
    (v : V) : 2 ≤ D.outDeg v ∧ 2 ≤ D.inDeg v := by
  obtain ⟨c, hc⟩ := hD.2.2 v
  constructor
  · have hsurj := D.hole_coloring_out_surj hD.2.1 (Finset.mem_univ v) hc
    have himg : (D.outNbrs v).image c = Finset.univ := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hsurj a
    calc 2 = (Finset.univ : Finset (Fin 2)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = ((D.outNbrs v).image c).card := by rw [himg]
      _ ≤ (D.outNbrs v).card := Finset.card_image_le
  · have hsurj := D.hole_coloring_in_surj hD.2.1 (Finset.mem_univ v) hc
    have himg : (D.inNbrs v).image c = Finset.univ := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hsurj a
    calc 2 = (Finset.univ : Finset (Fin 2)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = ((D.inNbrs v).image c).card := by rw [himg]
      _ ≤ (D.inNbrs v).card := Finset.card_image_le

/-- The Hole-Mobility Digraph `M(D)` arc relation `u ⇝ v`: either `u → v` with `d⁺(u) = 2`,
or `v → u` with `d⁻(u) = 2`. -/
def mobileStep [Fintype V] (D : Digraph V) (u v : V) : Prop :=
  D.IsHoleStepOn Finset.univ 2 u v

/-- The active 2-element neighborhood of a mobile step `u ⇝ v` in an oriented graph. -/
noncomputable def activeSet [Fintype V] (D : Digraph V) (u v : V) : Finset V :=
  if D.adj u v then D.outNbrs u else D.inNbrs u

/-- A simple undirected cycle `C : Fin ℓ → V` (`ℓ ≥ 3`) inside `S : Finset V`. -/
def IsSimpleCycleOn (D : Digraph V) (S : Finset V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  Function.Injective C ∧ (∀ i, C i ∈ S) ∧
    ∀ i, D.undirAdj (C i) (C (cycNext (by omega) i))

/-- A mobile cycle in `M(D)`: a simple cycle whose cyclic steps all belong to `M(D)`. -/
def IsMobileCycle [Fintype V] (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  Function.Injective C ∧ ∀ i, D.mobileStep (C i) (C (cycNext (by omega) i))

/-- Type A (externally pinned) vertex `C i` on a mobile cycle `C`: its active 2-set is not
contained in `range C`. -/
def IsTypeA [Fintype V] (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) (i : Fin ℓ) : Prop :=
  ∃ x ∈ D.activeSet (C i) (C (cycNext (by omega) i)), x ∉ Set.range C

/-- Type B (internally forced) vertex `C j` on a mobile cycle `C`: `C j` has a 2-element out-
or in-neighborhood contained in `range C`. -/
def IsTypeB [Fintype V] (D : Digraph V) {ℓ : ℕ} (C : Fin ℓ → V) (j : Fin ℓ) : Prop :=
  (D.outDeg (C j) = 2 ∧ ∀ x ∈ D.outNbrs (C j), x ∈ Set.range C) ∨
  (D.inDeg (C j) = 2 ∧ ∀ x ∈ D.inNbrs (C j), x ∈ Set.range C)

/-- A chordless cycle: the only undirected edges among vertices of `C` are cycle edges. -/
def IsChordlessCycle (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  ∀ i j : Fin ℓ, D.undirAdj (C i) (C j) →
    j = cycNext (by omega) i ∨ i = cycNext (by omega) j

/-- A directed cycle: all edges along `C` point forward, or all point backward. -/
def IsDirectedCycle (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  (∀ i, D.adj (C i) (C (cycNext (by omega) i))) ∨
  (∀ i, D.adj (C (cycNext (by omega) i)) (C i))

/-- The set `V_{(2,2)}` of doubly-free vertices (`d⁺ = d⁻ = 2`). -/
noncomputable def V22 [Fintype V] (D : Digraph V) : Finset V :=
  Finset.univ.filter (fun v => D.outDeg v = 2 ∧ D.inDeg v = 2)

/-- **Theorem 1.1 (`Neon #7`) — Universal Mobile-Cycle Obstruction**:
In any minimal 3-dichromatic oriented graph `D`, no mobile cycle `C` in `M(D)` can contain
both a Type A (externally pinned) vertex and a Type B (internally forced) vertex. -/
theorem universal_mobile_cycle_obstruction [Fintype V] (D : Digraph V)
    (hD : D.IsMinimal3Dicritical) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {C : Fin ℓ → V}
    (hC : D.IsMobileCycle hℓ C) :
    ¬ ((∃ i, D.IsTypeA hℓ C i) ∧ (∃ j, D.IsTypeB C j)) := by
  rintro ⟨⟨i, x, hx_act, hx_out⟩, ⟨j, hjB⟩⟩
  let hℓ0 : 0 < ℓ := by omega
  let m : ℕ := ℓ - 1
  let hm : 0 < m := by omega
  obtain ⟨c₀, hc₀⟩ := hD.2.2 (C ⟨0, hℓ0⟩)
  -- At vertex `C i`, its active 2-set `N_i` meets `range C` ONLY at `C (cycNext i)`.
  have hstep_i := hC.2 i
  let N_i : Finset V := D.activeSet (C i) (C (cycNext hℓ0 i))
  have hNi_props : (N_i = D.outNbrs (C i) ∨ N_i = D.inNbrs (C i)) ∧
      N_i.card = 2 ∧ C (cycNext hℓ0 i) ∈ N_i := by
    rcases hstep_i with ⟨hadj, hdeg⟩ | ⟨hadj, hdeg⟩
    · have hEq : N_i = D.outNbrs (C i) := by simp [N_i, activeSet, hadj]
      exact ⟨Or.inl hEq, by rw [hEq]; exact hdeg,
        by rw [hEq]; exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    · have hnot : ¬ D.adj (C i) (C (cycNext hℓ0 i)) := fun h => hD.1 _ _ hadj h
      have hEq : N_i = D.inNbrs (C i) := by simp [N_i, activeSet, hnot]
      exact ⟨Or.inr hEq, by rw [hEq]; exact hdeg,
        by rw [hEq]; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  have hx_ne_next : x ≠ C (cycNext hℓ0 i) := fun h => hx_out ⟨cycNext hℓ0 i, h.symm⟩
  have hNi_eq : N_i = {C (cycNext hℓ0 i), x} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hNi_props.2.2
      · rw [Finset.mem_singleton.mp hu]; exact hx_act
    · rw [Finset.card_pair hx_ne_next.symm, hNi_props.2.1]
  have hNi_inter : ∀ u ∈ N_i, u ∈ Set.range C → u = C (cycNext hℓ0 i) := by
    intro u hu huC
    rw [hNi_eq] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rfl
    · rw [Finset.mem_singleton.mp hu] at huC
      exact False.elim (hx_out huC)
  -- Rule (R1) forces the circular word `w` on `C` to be constant!
  have hconst := D.lapWalk_single_pinned_const hℓ hC.1 hD.2.1 (fun _ => Finset.mem_univ _)
    hC.2 hc₀ (cycNext_ne_self (by omega) i) hNi_props.1 hNi_props.2.1 hNi_props.2.2 hNi_inter
  -- Now move the hole to the Type B vertex `C j` at step `t = j.val`.
  have hcol_j : D.IsAcyclicColoringOn (Finset.univ.erase (C j)) 2 (lapWalk hℓ0 C c₀ j.val) := by
    have hc := D.lapWalk_isColoring hℓ0 hD.2.1 (fun _ => Finset.mem_univ _) hC.2 hc₀ j.val
    have hj_eq : (⟨j.val % ℓ, Nat.mod_lt j.val hℓ0⟩ : Fin ℓ) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rwa [hj_eq] at hc
  -- Every `C r` (`r ≠ j`) carries the SAME color `c₀ (C 1)` at step `j.val`!
  have hall_same : ∀ r : Fin ℓ, r ≠ j →
      lapWalk hℓ0 C c₀ j.val (C r) = c₀ (C ⟨1, by omega⟩) := by
    intro r hrj
    have hrne : r.val ≠ j.val % ℓ := by
      rw [Nat.mod_eq_of_lt j.isLt]; exact fun h => hrj (Fin.ext h)
    rw [lapWalk_on_cycle hℓ hC.1 c₀ j.val r hrne]
    split_ifs
    · exact hconst ⟨(j.val / ℓ + r.val) % m, Nat.mod_lt _ hm⟩ ⟨0, hm⟩
    · exact hconst ⟨(j.val / ℓ + r.val - 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hm⟩
  -- Contradict injectivity of `lapWalk j.val` on the Type B 2-set `T_j ⊆ range C`.
  rcases hjB with ⟨hdeg, hsub⟩ | ⟨hdeg, hsub⟩
  · have hcard2 : (D.outNbrs (C j)).card = 2 := hdeg
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.outNbrs (C j)).card)
    obtain ⟨ru, rfl⟩ := hsub u hu
    obtain ⟨rv, rfl⟩ := hsub v hv
    have hru_ne : ru ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_outNbrsOn.mp hu).2)
    have hrv_ne : rv ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_outNbrsOn.mp hv).2)
    have heq_col := (hall_same ru hru_ne).trans (hall_same rv hrv_ne).symm
    exact huv (D.hole_coloring_out_inj hD.2.1 (Finset.mem_univ (C j)) hcol_j hdeg hu hv heq_col)
  · have hcard2 : (D.inNbrs (C j)).card = 2 := hdeg
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.inNbrs (C j)).card)
    obtain ⟨ru, rfl⟩ := hsub u hu
    obtain ⟨rv, rfl⟩ := hsub v hv
    have hru_ne : ru ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_inNbrsOn.mp hu).2)
    have hrv_ne : rv ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_inNbrsOn.mp hv).2)
    have heq_col := (hall_same ru hru_ne).trans (hall_same rv hrv_ne).symm
    exact huv (D.hole_coloring_in_inj hD.2.1 (Finset.mem_univ (C j)) hcol_j hdeg hu hv heq_col)

/-- **Corollary 1.1a (`Neon #7`) — Transitive-Triangle `(2⁺, 2⁺, 2⁻)` Exclusion**:
No minimal 3-dichromatic oriented graph contains a transitive triangle `a → b → c, a → c`
with `(d⁺(a), d⁺(b), d⁻(c)) = (2, 2, 2)` or `(d⁺(a), d⁻(b), d⁻(c)) = (2, 2, 2)`.
In particular, `d⁺(a) = 2 ∧ d⁻(c) = 2` forces `d⁺(b) ≥ 3, d⁻(b) ≥ 3, d(b) ≥ 6`. -/
theorem transitive_triangle_exclusion [Fintype V] (D : Digraph V)
    (hD : D.IsMinimal3Dicritical) {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hac : D.adj a c) :
    ¬ (D.outDeg a = 2 ∧ D.outDeg b = 2 ∧ D.inDeg c = 2) ∧
    ¬ (D.outDeg a = 2 ∧ D.inDeg b = 2 ∧ D.inDeg c = 2) ∧
    (D.outDeg a = 2 → D.inDeg c = 2 → 3 ≤ D.outDeg b ∧ 3 ≤ D.inDeg b ∧ 6 ≤ D.totDeg b) := by
  have h1 : ∀ (G : Digraph V), G.IsMinimal3Dicritical →
      ∀ {x y z : V}, G.adj x y → G.adj y z → G.adj x z →
      ¬ (G.outDeg x = 2 ∧ G.outDeg y = 2 ∧ G.inDeg z = 2) := by
    intro G hG x y z hxy hyz hxz ⟨hdx, hdy, hdz⟩
    have hxy_ne : x ≠ y := fun h => G.loopless x (h ▸ hxy)
    have hyz_ne : y ≠ z := fun h => G.loopless y (h ▸ hyz)
    have hxz_ne : x ≠ z := fun h => G.loopless x (h ▸ hxz)
    let C : Fin 3 → V := ![x, y, z]
    have hC_inj : Function.Injective C := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [C] at hij ⊢
      · exact False.elim (hxy_ne hij)
      · exact False.elim (hxz_ne hij)
      · exact False.elim (hxy_ne hij.symm)
      · exact False.elim (hyz_ne hij)
      · exact False.elim (hxz_ne hij.symm)
      · exact False.elim (hyz_ne hij.symm)
    have hC_mob : G.IsMobileCycle (le_refl 3) C := by
      refine ⟨hC_inj, fun i => ?_⟩
      fin_cases i
      · exact Or.inl ⟨hxy, hdx⟩
      · exact Or.inl ⟨hyz, hdy⟩
      · exact Or.inr ⟨hxz, hdz⟩
    have hA : G.IsTypeA (le_refl 3) C 1 := by
      have hact : G.activeSet (C 1) (C (cycNext (by omega) 1)) = G.outNbrs y := by
        have hnx : cycNext (by omega : 0 < 3) 1 = 2 := Fin.ext (by simp [cycNext])
        simp [activeSet, hnx, C, hyz]
      rw [IsTypeA, hact]
      have hdy' : (G.outNbrs y).card = 2 := hdy
      obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (G.outNbrs y).card) z
      refine ⟨w, hw, ?_⟩
      rintro ⟨i, hi⟩
      have hwy : G.adj y w := (G.mem_outNbrsOn.mp hw).2
      fin_cases i
      · have hxw : x = w := hi
        exact hG.1 x y hxy (hxw ▸ hwy)
      · have hyw : y = w := hi
        exact G.loopless y (hyw ▸ hwy)
      · have hzw : z = w := hi
        exact hne hzw.symm
    have hB : G.IsTypeB C 0 := by
      refine Or.inl ⟨hdx, fun w hw => ?_⟩
      have hdx' : (G.outNbrs x).card = 2 := hdx
      have hsub : ({y, z} : Finset V) ⊆ G.outNbrs x := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact G.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxy⟩
        · rw [Finset.mem_singleton.mp hu]; exact G.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxz⟩
      have heq : ({y, z} : Finset V) = G.outNbrs x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hyz_ne, hdx'])
      have hwx : w ∈ G.outNbrs x := hw
      rw [← heq] at hwx
      rcases Finset.mem_insert.mp hwx with rfl | hwx
      · exact ⟨1, rfl⟩
      · rw [Finset.mem_singleton.mp hwx]; exact ⟨2, rfl⟩
    exact G.universal_mobile_cycle_obstruction hG (le_refl 3) hC_mob ⟨⟨1, hA⟩, ⟨0, hB⟩⟩
  have hclause1 := h1 D hD hab hbc hac
  have hclause2 : ¬ (D.outDeg a = 2 ∧ D.inDeg b = 2 ∧ D.inDeg c = 2) := by
    rintro ⟨ha, hb, hc⟩
    exact h1 D.rev (D.isMinimal3Dicritical_rev hD) hbc hab hac ⟨hc, hb, ha⟩
  refine ⟨hclause1, hclause2, fun ha hc => ?_⟩
  have hge := D.isMinimal3Dicritical_deg_ge_two hD b
  have hbo : 3 ≤ D.outDeg b := by
    by_contra hlt; exact hclause1 ⟨ha, by omega, hc⟩
  have hbi : 3 ≤ D.inDeg b := by
    by_contra hlt; exact hclause2 ⟨ha, by omega, hc⟩
  have htot := D.totDegOn_eq_add_of_oriented hD.1 Finset.univ b
  exact ⟨hbo, hbi, by unfold totDeg outDeg inDeg at *; omega⟩

/-- **Lemma 1.2A (`Neon #7`) — Acyclic-Cut Reducibility**:
No minimal 3-dichromatic oriented graph contains a nonempty disjoint pair `A ⊔ B` of
acyclic sets with `O(A) ⊆ A ∪ B` and `I(B) ⊆ A ∪ B`. -/
lemma acyclic_cut_reducibility [Fintype V] (D : Digraph V) (hD : D.IsMinimal3Dicritical)
    {A B : Finset V} (hne : (A ∪ B).Nonempty) (hdisj : Disjoint A B)
    (hA : D.IsAcyclic A) (hB : D.IsAcyclic B)
    (hOA : ∀ a ∈ A, ∀ y, D.adj a y → y ∈ A ∨ y ∈ B)
    (hIB : ∀ b ∈ B, ∀ x, D.adj x b → x ∈ A ∨ x ∈ B) : False := by
  rcases hne with ⟨v₀, hv₀⟩
  obtain ⟨c₀, hc₀⟩ := hD.2.2 v₀
  have hrem : D.IsAcyclicColoringOn (Finset.univ \ (A ∪ B)) 2 c₀ := by
    refine D.isAcyclicColoringOn_mono ?_ hc₀
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hv₀), Finset.mem_univ x⟩
  let c : V → Fin 2 := fun v =>
    if v ∈ A then 0 else if v ∈ B then 1 else c₀ v
  apply hD.2.1
  refine ⟨c, fun i => ?_⟩
  fin_cases i
  · -- Color 0: every arc from `A` inside color 0 stays in `A`!
    let S0 := Finset.univ.filter (fun v => c v = 0)
    have hclosedA : ∀ u v, D.stepIn S0 u v → u ∈ A → v ∈ A := by
      intro u v huv huA
      rcases hOA u huA v huv.2.2 with hvA | hvB
      · exact hvA
      · exfalso
        have hv0 : c v = 0 := (Finset.mem_filter.mp huv.2.1).2
        have hvNotA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
        simp only [c, hvNotA, hvB, ↓reduceIte] at hv0
        exact absurd hv0 (by decide)
    have hreachA : ∀ u v, Relation.TransGen (D.stepIn S0) u v → u ∈ A →
        Relation.TransGen (D.stepIn A) u v := by
      intro u v h
      induction h with
      | single huv =>
        intro huA
        exact Relation.TransGen.single ⟨huA, hclosedA _ _ huv huA, huv.2.2⟩
      | @tail y z huy hyz ih =>
        intro huA
        have htr := ih huA
        have hyA : y ∈ A := by
          cases htr with
          | single h => exact h.2.1
          | tail _ h => exact h.2.1
        exact Relation.TransGen.tail htr ⟨hyA, hclosedA _ _ hyz hyA, hyz.2.2⟩
    intro v hv
    by_cases hvA : v ∈ A
    · exact hA v (hreachA v v hv hvA)
    · -- No vertex on the cycle can lie in `A` (else returning to `v` would force `v ∈ A`),
      -- and no vertex lies in `B` (since `B` is colored 1).
      have hlift : ∀ x y, Relation.TransGen (D.stepIn S0) x y →
          (∀ w, (w = x ∨ Relation.TransGen (D.stepIn S0) x w) →
            (w = y ∨ Relation.TransGen (D.stepIn S0) w y) → w ∉ A) →
          Relation.TransGen (D.stepIn ((Finset.univ \ (A ∪ B)).filter (fun z => c₀ z = 0))) x y := by
        intro x y h
        induction h with
        | @single y hxy =>
          intro hnoA
          have hxNotA : x ∉ A := hnoA x (Or.inl rfl) (Or.inr (Relation.TransGen.single hxy))
          have hyNotA : y ∉ A := hnoA y (Or.inr (Relation.TransGen.single hxy)) (Or.inl rfl)
          have hxNotB : x ∉ B := by
            intro hxB; have := (Finset.mem_filter.mp hxy.1).2
            simp only [c, hxNotA, hxB, ↓reduceIte] at this; exact absurd this (by decide)
          have hyNotB : y ∉ B := by
            intro hyB; have := (Finset.mem_filter.mp hxy.2.1).2
            simp only [c, hyNotA, hyB, ↓reduceIte] at this; exact absurd this (by decide)
          have hx0 : c₀ x = 0 := by
            have := (Finset.mem_filter.mp hxy.1).2; simpa [c, hxNotA, hxNotB] using this
          have hy0 : c₀ y = 0 := by
            have := (Finset.mem_filter.mp hxy.2.1).2; simpa [c, hyNotA, hyNotB] using this
          exact Relation.TransGen.single
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                by simp [hxNotA, hxNotB]⟩, hx0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy0⟩, hxy.2.2⟩
        | @tail y z hxy hyz ih =>
          intro hnoA
          have h1 := ih (fun w hxw hwy => hnoA w hxw (Or.inr (by
            rcases hwy with rfl | hwy
            · exact Relation.TransGen.single hyz
            · exact hwy.tail hyz)))
          have hyNotA : y ∉ A := hnoA y (Or.inr hxy) (Or.inr (Relation.TransGen.single hyz))
          have hzNotA : z ∉ A := hnoA z (Or.inr (hxy.tail hyz)) (Or.inl rfl)
          have hyNotB : y ∉ B := by
            intro hyB; have := (Finset.mem_filter.mp hyz.1).2
            simp only [c, hyNotA, hyB, ↓reduceIte] at this; exact absurd this (by decide)
          have hzNotB : z ∉ B := by
            intro hzB; have := (Finset.mem_filter.mp hyz.2.1).2
            simp only [c, hzNotA, hzB, ↓reduceIte] at this; exact absurd this (by decide)
          have hy0 : c₀ y = 0 := by
            have := (Finset.mem_filter.mp hyz.1).2; simpa [c, hyNotA, hyNotB] using this
          have hz0 : c₀ z = 0 := by
            have := (Finset.mem_filter.mp hyz.2.1).2; simpa [c, hzNotA, hzNotB] using this
          exact Relation.TransGen.tail h1
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
                by simp [hzNotA, hzNotB]⟩, hz0⟩, hyz.2.2⟩
      exact hrem 0 v (hlift v v hv fun w _ hwv hwA => by
        rcases hwv with rfl | hwv
        · exact hvA hwA
        · have htr := hreachA w v hwv hwA
          have : v ∈ A := by
            cases htr with
            | single h => exact h.2.1
            | tail _ h => exact h.2.1
          exact hvA this)
  · -- Color 1: dual argument (every arc into `B` inside color 1 comes from `B`).
    let S1 := Finset.univ.filter (fun v => c v = 1)
    have hclosedB : ∀ u v, D.stepIn S1 u v → v ∈ B → u ∈ B := by
      intro u v huv hvB
      rcases hIB v hvB u huv.2.2 with huA | huB
      · exfalso
        have hu1 : c u = 1 := (Finset.mem_filter.mp huv.1).2
        simp only [c, huA, ↓reduceIte] at hu1
        exact absurd hu1 (by decide)
      · exact huB
    have hreachB : ∀ u v, Relation.TransGen (D.stepIn S1) u v → v ∈ B →
        Relation.TransGen (D.stepIn B) u v := by
      intro u v h
      induction h with
      | single huv =>
        intro hvB
        exact Relation.TransGen.single ⟨hclosedB _ _ huv hvB, hvB, huv.2.2⟩
      | @tail y z huy hyz ih =>
        intro hzB
        have hyB : y ∈ B := hclosedB _ _ hyz hzB
        exact Relation.TransGen.tail (ih hyB) ⟨hyB, hzB, hyz.2.2⟩
    intro v hv
    by_cases hvB : v ∈ B
    · exact hB v (hreachB v v hv hvB)
    · have hlift : ∀ x y, Relation.TransGen (D.stepIn S1) x y →
          (∀ w, (w = x ∨ Relation.TransGen (D.stepIn S1) x w) →
            (w = y ∨ Relation.TransGen (D.stepIn S1) w y) → w ∉ B) →
          Relation.TransGen (D.stepIn ((Finset.univ \ (A ∪ B)).filter (fun z => c₀ z = 1))) x y := by
        intro x y h
        induction h with
        | @single y hxy =>
          intro hnoB
          have hxNotB : x ∉ B := hnoB x (Or.inl rfl) (Or.inr (Relation.TransGen.single hxy))
          have hyNotB : y ∉ B := hnoB y (Or.inr (Relation.TransGen.single hxy)) (Or.inl rfl)
          have hxNotA : x ∉ A := by
            intro hxA; have := (Finset.mem_filter.mp hxy.1).2
            simp only [c, hxA, ↓reduceIte] at this; exact absurd this (by decide)
          have hyNotA : y ∉ A := by
            intro hyA; have := (Finset.mem_filter.mp hxy.2.1).2
            simp only [c, hyA, ↓reduceIte] at this; exact absurd this (by decide)
          have hx1 : c₀ x = 1 := by
            have := (Finset.mem_filter.mp hxy.1).2; simpa [c, hxNotA, hxNotB] using this
          have hy1 : c₀ y = 1 := by
            have := (Finset.mem_filter.mp hxy.2.1).2; simpa [c, hyNotA, hyNotB] using this
          exact Relation.TransGen.single
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                by simp [hxNotA, hxNotB]⟩, hx1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy1⟩, hxy.2.2⟩
        | @tail y z hxy hyz ih =>
          intro hnoB
          have h1 := ih (fun w hxw hwy => hnoB w hxw (Or.inr (by
            rcases hwy with rfl | hwy
            · exact Relation.TransGen.single hyz
            · exact hwy.tail hyz)))
          have hyNotB : y ∉ B := hnoB y (Or.inr hxy) (Or.inr (Relation.TransGen.single hyz))
          have hzNotB : z ∉ B := hnoB z (Or.inr (hxy.tail hyz)) (Or.inl rfl)
          have hyNotA : y ∉ A := by
            intro hyA; have := (Finset.mem_filter.mp hyz.1).2
            simp only [c, hyA, ↓reduceIte] at this; exact absurd this (by decide)
          have hzNotA : z ∉ A := by
            intro hzA; have := (Finset.mem_filter.mp hyz.2.1).2
            simp only [c, hzA, ↓reduceIte] at this; exact absurd this (by decide)
          have hy1 : c₀ y = 1 := by
            have := (Finset.mem_filter.mp hyz.1).2; simpa [c, hyNotA, hyNotB] using this
          have hz1 : c₀ z = 1 := by
            have := (Finset.mem_filter.mp hyz.2.1).2; simpa [c, hzNotA, hzNotB] using this
          exact Relation.TransGen.tail h1
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
                by simp [hzNotA, hzNotB]⟩, hz1⟩, hyz.2.2⟩
      exact hrem 1 v (hlift v v hv fun w hvw _ hwB => by
        rcases hvw with rfl | hvw
        · exact hvB hwB
        · have htr := hreachB v w hvw hwB
          obtain ⟨_, hstep⟩ := transGen_first_step htr
          exact hvB hstep.1)

/-- **Theorem 1.2 (`Neon #7`) — Universal Chordless Mobile-Cycle Rigidity**:
In any minimal 3-dichromatic oriented graph `D`, every chordless mobile cycle in `M(D)` is
a directed cycle in `D`. -/
theorem chordless_mobile_cycle_rigidity [Fintype V] (D : Digraph V)
    (hD : D.IsMinimal3Dicritical) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {C : Fin ℓ → V}
    (hC : D.IsMobileCycle hℓ C) (hchord : D.IsChordlessCycle hℓ C) :
    D.IsDirectedCycle hℓ C := by
  let hℓ0 : 0 < ℓ := by omega
  by_contra hnot
  unfold IsDirectedCycle at hnot
  push Not at hnot
  rcases hnot with ⟨⟨j0, hj0⟩, ⟨i0, hi0⟩⟩
  have hstep_dir : ∀ i : Fin ℓ,
      D.adj (C i) (C (cycNext hℓ0 i)) ∨ D.adj (C (cycNext hℓ0 i)) (C i) := fun i =>
    (hC.2 i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hfwd_i : D.adj (C i0) (C (cycNext hℓ0 i0)) := (hstep_dir i0).resolve_right hi0
  have hbwd_j : D.adj (C (cycNext hℓ0 j0)) (C j0) := (hstep_dir j0).resolve_left hj0
  -- Find a transition index `s` where `prev s ← s → next s` (a cycle-source).
  have hex_s : ∃ s : Fin ℓ,
      D.adj (C s) (C (cycPrev hℓ0 s)) ∧ D.adj (C s) (C (cycNext hℓ0 s)) := by
    let P (t : ℕ) : Prop := D.adj (C ⟨(j0.val + t) % ℓ, Nat.mod_lt _ hℓ0⟩)
      (C (cycNext hℓ0 ⟨(j0.val + t) % ℓ, Nat.mod_lt _ hℓ0⟩))
    have hex_t : ∃ t, P t := by
      refine ⟨ℓ + i0.val - j0.val, ?_⟩
      dsimp only [P]
      have hmod : (j0.val + (ℓ + i0.val - j0.val)) % ℓ = i0.val := by
        have heq : j0.val + (ℓ + i0.val - j0.val) = i0.val + ℓ := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
      have hfin : (⟨(j0.val + (ℓ + i0.val - j0.val)) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = i0 :=
        Fin.ext hmod
      simpa [hfin] using hfwd_i
    let t := Nat.find hex_t
    have ht_spec : P t := Nat.find_spec hex_t
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0] at ht_spec
      dsimp only [P] at ht_spec
      have hfin : (⟨(j0.val + 0) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = j0 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt j0.isLt])
      rw [hfin] at ht_spec
      exact hj0 ht_spec
    have hprev_not : ¬ P (t - 1) := Nat.find_min hex_t (by omega)
    let s : Fin ℓ := ⟨(j0.val + t) % ℓ, Nat.mod_lt _ hℓ0⟩
    let sp : Fin ℓ := ⟨(j0.val + (t - 1)) % ℓ, Nat.mod_lt _ hℓ0⟩
    have hsp_next : cycNext hℓ0 sp = s := by
      apply Fin.ext
      simp only [cycNext, sp, s]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hsp_eq : sp = cycPrev hℓ0 s := by
      rw [← hsp_next, cycPrev_cycNext]
    have hbwd_sp : D.adj (C s) (C sp) := by
      rw [← hsp_next]
      exact (hstep_dir sp).resolve_left hprev_not
    exact ⟨s, hsp_eq ▸ hbwd_sp, ht_spec⟩
  rcases hex_s with ⟨s, hs_prev, hs_next⟩
  -- `C s` is Type B (`outDeg (C s) = 2` and `outNbrs (C s) = {C (prev s), C (next s)} ⊆ range C`).
  have hs_deg : D.outDeg (C s) = 2 := by
    rcases hC.2 s with ⟨_, hd⟩ | ⟨hbwd, _⟩
    · exact hd
    · exact False.elim (hD.1 _ _ hs_next hbwd)
  have hs_B : D.IsTypeB C s := by
    refine Or.inl ⟨hs_deg, fun x hx => ?_⟩
    have hsub : ({C (cycPrev hℓ0 s), C (cycNext hℓ0 s)} : Finset V) ⊆ D.outNbrs (C s) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hs_prev⟩
      · rw [Finset.mem_singleton.mp hu]
        exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hs_next⟩
    have hne : C (cycPrev hℓ0 s) ≠ C (cycNext hℓ0 s) :=
      fun h => cycPrev_ne_cycNext hℓ s (hC.1 h)
    have hs_deg' : (D.outNbrs (C s)).card = 2 := hs_deg
    have heq : ({C (cycPrev hℓ0 s), C (cycNext hℓ0 s)} : Finset V) = D.outNbrs (C s) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hs_deg'])
    rw [← heq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨cycPrev hℓ0 s, rfl⟩
    · rw [Finset.mem_singleton.mp hx]; exact ⟨cycNext hℓ0 s, rfl⟩
  -- By Theorem 1.1, NO vertex `C i` is Type A!
  have hno_A : ∀ i : Fin ℓ, ∀ x ∈ D.activeSet (C i) (C (cycNext hℓ0 i)), x ∈ Set.range C := by
    intro i x hx
    by_contra hxout
    exact D.universal_mobile_cycle_obstruction hD hℓ hC ⟨⟨i, x, hx, hxout⟩, ⟨s, hs_B⟩⟩
  -- Chordlessness forces every forward vertex to have `O(C i) = {C (prev i), C (next i)}`
  -- and every backward vertex to have `I(C i) = {C (prev i), C (next i)}`.
  have hfwd_out : ∀ i : Fin ℓ, D.adj (C i) (C (cycNext hℓ0 i)) →
      ∀ y, D.adj (C i) y → y = C (cycPrev hℓ0 i) ∨ y = C (cycNext hℓ0 i) := by
    intro i hfi y hy
    have hy_act : y ∈ D.activeSet (C i) (C (cycNext hℓ0 i)) := by
      simp only [activeSet, hfi, ↓reduceIte]
      exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hy⟩
    obtain ⟨q, rfl⟩ := hno_A i y hy_act
    rcases hchord i q (Or.inl hy) with hq | hq
    · exact Or.inr (congrArg C hq)
    · exact Or.inl (congrArg C (by rw [hq, cycPrev_cycNext]))
  have hbwd_in : ∀ i : Fin ℓ, D.adj (C (cycNext hℓ0 i)) (C i) →
      ∀ x, D.adj x (C i) → x = C (cycPrev hℓ0 i) ∨ x = C (cycNext hℓ0 i) := by
    intro i hbi x hx
    have hnot : ¬ D.adj (C i) (C (cycNext hℓ0 i)) := fun h => hD.1 _ _ hbi h
    have hx_act : x ∈ D.activeSet (C i) (C (cycNext hℓ0 i)) := by
      simp only [activeSet, hnot, ↓reduceIte]
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨q, rfl⟩ := hno_A i x hx_act
    rcases hchord i q (Or.inr hx) with hq | hq
    · exact Or.inr (congrArg C hq)
    · exact Or.inl (congrArg C (by rw [hq, cycPrev_cycNext]))
  -- Also every forward vertex actually sends arcs to BOTH `C (prev i)` and `C (next i)`.
  have hfwd_both : ∀ i : Fin ℓ, D.adj (C i) (C (cycNext hℓ0 i)) →
      D.adj (C i) (C (cycPrev hℓ0 i)) := by
    intro i hfi
    have hdeg : D.outDeg (C i) = 2 := by
      rcases hC.2 i with ⟨_, hd⟩ | ⟨hb, _⟩
      · exact hd
      · exact False.elim (hD.1 _ _ hfi hb)
    have hdeg' : (D.outNbrs (C i)).card = 2 := hdeg
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (D.outNbrs (C i)).card)
      (C (cycNext hℓ0 i))
    have hwi := (D.mem_outNbrsOn.mp hw).2
    rcases hfwd_out i hfi w hwi with rfl | rfl
    · exact hwi
    · exact False.elim (hne rfl)
  have hbwd_both : ∀ i : Fin ℓ, D.adj (C (cycNext hℓ0 i)) (C i) →
      D.adj (C (cycPrev hℓ0 i)) (C i) := by
    intro i hbi
    have hdeg : D.inDeg (C i) = 2 := by
      rcases hC.2 i with ⟨hf, _⟩ | ⟨_, hd⟩
      · exact False.elim (hD.1 _ _ hbi hf)
      · exact hd
    have hdeg' : (D.inNbrs (C i)).card = 2 := hdeg
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (D.inNbrs (C i)).card)
      (C (cycNext hℓ0 i))
    have hwi := (D.mem_inNbrsOn.mp hw).2
    rcases hbwd_in i hbi w hwi with rfl | rfl
    · exact hwi
    · exact False.elim (hne rfl)
  -- Partition `range C` into sources `A` and sinks `B` and contradict Lemma 1.2A!
  let A := (Finset.univ.filter (fun i : Fin ℓ => D.adj (C i) (C (cycNext hℓ0 i)))).image C
  let B := (Finset.univ.filter (fun i : Fin ℓ => D.adj (C (cycNext hℓ0 i)) (C i))).image C
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_image.mp hvA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hvB with ⟨j, hj, hij⟩
    have := hC.1 hij
    subst this
    exact hD.1 _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hOA : ∀ a ∈ A, ∀ y, D.adj a y → y ∈ B := by
    intro a ha y hay
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hfi := (Finset.mem_filter.mp hi).2
    rcases hfwd_out i hfi y hay with rfl | rfl
    · refine Finset.mem_image.mpr ⟨cycPrev hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [cycNext_cycPrev]
      exact hfwd_both i hfi
    · refine Finset.mem_image.mpr ⟨cycNext hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hstep_dir (cycNext hℓ0 i)).resolve_left fun hf_nx =>
        hD.1 _ _ hfi (by simpa [cycPrev_cycNext] using hfwd_both (cycNext hℓ0 i) hf_nx)
  have hIB : ∀ b ∈ B, ∀ x, D.adj x b → x ∈ A := by
    intro b hb x hxb
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    have hbi := (Finset.mem_filter.mp hi).2
    rcases hbwd_in i hbi x hxb with rfl | rfl
    · refine Finset.mem_image.mpr ⟨cycPrev hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [cycNext_cycPrev]
      exact hbwd_both i hbi
    · refine Finset.mem_image.mpr ⟨cycNext hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hstep_dir (cycNext hℓ0 i)).resolve_right fun hb_nx =>
        hD.1 _ _ hbi (by simpa [cycPrev_cycNext] using hbwd_both (cycNext hℓ0 i) hb_nx)
  have hA_ind : D.IsIndep A := fun a ha y hy hay =>
    Finset.disjoint_left.mp hdisj hy (hOA a ha y hay)
  have hB_ind : D.IsIndep B := fun x hx b hb hxb =>
    Finset.disjoint_right.mp hdisj hx (hIB b hb x hxb)
  have hne : (A ∪ B).Nonempty := ⟨C s, Finset.mem_union_left B
    (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_next⟩, rfl⟩)⟩
  exact D.acyclic_cut_reducibility hD hne hdisj (D.isAcyclic_of_isIndep hA_ind)
    (D.isAcyclic_of_isIndep hB_ind)
    (fun a ha y hay => Or.inr (hOA a ha y hay))
    (fun b hb x hxb => Or.inl (hIB b hb x hxb))

/-- **Theorem 1.3 (`Neon #7`) — The `(2,2)`-Directed-Cactus Structure Theorem**:
In EVERY minimal 3-dichromatic oriented graph `D`, the induced subdigraph `D[V_{(2,2)}]`
contains zero non-directed cycles. -/
theorem two_two_directed_cactus [Fintype V] (D : Digraph V) (hD : D.IsMinimal3Dicritical) :
    ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V),
      D.IsSimpleCycleOn D.V22 hℓ C → D.IsDirectedCycle hℓ C := by
  by_contra hnot
  push Not at hnot
  have hex' : ∃ ℓ, ∃ (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V),
      D.IsSimpleCycleOn D.V22 hℓ C ∧ ¬ D.IsDirectedCycle hℓ C := by
    rcases hnot with ⟨ℓ, hℓ, C, hcyc, hnd⟩; exact ⟨ℓ, hℓ, C, hcyc, hnd⟩
  let ℓ := Nat.find hex'
  rcases Nat.find_spec hex' with ⟨hℓ, C, ⟨hC_inj, hC_V22, hC_adj⟩, hC_nd⟩
  let hℓ0 : 0 < ℓ := by omega
  have hmin : ∀ m < ℓ, ∀ (hm : 3 ≤ m) (C' : Fin m → V),
      D.IsSimpleCycleOn D.V22 hm C' → D.IsDirectedCycle hm C' := by
    intro m hmlt hm C' hC'
    by_contra hnd'
    exact Nat.find_min hex' hmlt ⟨hm, C', hC', hnd'⟩
  have hmob_V22 : ∀ {m : ℕ} (hm : 3 ≤ m) (C' : Fin m → V),
      D.IsSimpleCycleOn D.V22 hm C' → D.IsMobileCycle hm C' := by
    intro m hm C' ⟨hinj, hV22, hadj⟩
    refine ⟨hinj, fun i => ?_⟩
    have hdeg := (Finset.mem_filter.mp (hV22 i)).2
    rcases hadj i with h | h
    · exact Or.inl ⟨h, hdeg.1⟩
    · exact Or.inr ⟨h, hdeg.2⟩
  -- If `C` were chordless, Theorem 1.2 gives an immediate contradiction!
  by_cases hchord : D.IsChordlessCycle hℓ C
  · exact hC_nd (D.chordless_mobile_cycle_rigidity hD hℓ (hmob_V22 hℓ C ⟨hC_inj, hC_V22, hC_adj⟩) hchord)
  -- Otherwise `C` has a chord `C p → C q` (not adjacent along `C`).
  unfold IsChordlessCycle at hchord
  push Not at hchord
  rcases hchord with ⟨p0, q0, hadj_pq, hq_ne_next, hp_ne_next⟩
  -- Orient the chord as `x → y` (`C p → C q`).
  have hex_chord : ∃ p q : Fin ℓ, D.adj (C p) (C q) ∧
      q ≠ cycNext hℓ0 p ∧ p ≠ cycNext hℓ0 q := by
    rcases hadj_pq with h | h
    · exact ⟨p0, q0, h, hq_ne_next, hp_ne_next⟩
    · exact ⟨q0, p0, h, hp_ne_next, hq_ne_next⟩
  rcases hex_chord with ⟨p, q, hchord_adj, hq_ne_next, hp_ne_next⟩
  have hpq_ne : p ≠ q := fun h => D.loopless _ (h ▸ hchord_adj)
  -- Cyclically reindex `C` so that `C' 0 = C q` (`y`) and `C' (r + 1) = C p` (`x`).
  let rot : Fin ℓ → V := fun i => C ⟨(q.val + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩
  have hrot_inj : Function.Injective rot := by
    intro i j hij
    have hval := congrArg Fin.val (hC_inj hij)
    simp only at hval
    have h1 : (q.val + i.val) % ℓ = (q.val + j.val) % ℓ := hval
    apply Fin.ext
    have hq_lt := q.isLt
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    by_cases hqi : q.val + i.val < ℓ <;> by_cases hqj : q.val + j.val < ℓ
    · rw [Nat.mod_eq_of_lt hqi, Nat.mod_eq_of_lt hqj] at h1; omega
    · rw [Nat.mod_eq_of_lt hqi,
        show q.val + j.val = (q.val + j.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt hqj,
        show q.val + i.val = (q.val + i.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [show q.val + i.val = (q.val + i.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show q.val + j.val = (q.val + j.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hrot_V22 : ∀ i, rot i ∈ D.V22 := fun i => hC_V22 _
  have hrot_adj : ∀ i, D.undirAdj (rot i) (rot (cycNext hℓ0 i)) := by
    intro i
    dsimp only [rot]
    have hnext : (⟨(q.val + (cycNext hℓ0 i).val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) =
        cycNext hℓ0 ⟨(q.val + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩ := by
      apply Fin.ext
      simp only [cycNext]
      rw [Nat.add_mod q.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod _ 1, Nat.mod_mod,
        ← Nat.add_mod, add_assoc]
    rw [hnext]
    exact hC_adj _
  let d : ℕ := (p.val + ℓ - q.val) % ℓ
  have hd_lt : d < ℓ := Nat.mod_lt _ hℓ0
  have hd_eq : rot ⟨d, hd_lt⟩ = C p := by
    dsimp only [rot, d]
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : q.val + (p.val + ℓ - q.val) = p.val + ℓ := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have h01 : d = 0 ∨ d = 1 := by omega
    rcases h01 with h0 | h1
    · have : C p = C q := by
        rw [← hd_eq]; dsimp only [rot]; congr 1
        exact Fin.ext (by simp [h0, Nat.mod_eq_of_lt q.isLt])
      exact hpq_ne (hC_inj this)
    · have : C p = C (cycNext hℓ0 q) := by
        rw [← hd_eq]; dsimp only [rot]; congr 1
        exact Fin.ext (by simp [h1, cycNext, ℓ])
      exact hp_ne_next (hC_inj this)
  have hd_le : d ≤ ℓ - 2 := by
    by_contra hgt
    have hdlast : d = ℓ - 1 := by omega
    have : C q = C (cycNext hℓ0 p) := by
      have hp_eq : C p = rot ⟨ℓ - 1, by omega⟩ := by
        rw [← hd_eq]; congr 1; exact Fin.ext hdlast
      have hq_rot : C q = rot ⟨0, hℓ0⟩ := by simp [rot, Nat.mod_eq_of_lt q.isLt]
      have hval : (q.val + (ℓ - 1)) % ℓ = p.val := congrArg Fin.val (hC_inj hp_eq.symm)
      have : (p.val + 1) % ℓ = q.val := by
        rw [← hval, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : q.val + (ℓ - 1) + 1 = q.val + ℓ := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
      exact congrArg C (Fin.ext this.symm)
    exact hq_ne_next (hC_inj this)
  -- `r := d - 1 ≥ 1`, `s := ℓ - d - 1 ≥ 1`, chord `rot d → rot 0`.
  have hchord_rot : D.adj (rot ⟨d, hd_lt⟩) (rot ⟨0, hℓ0⟩) := by
    rw [hd_eq]; simpa [rot, Nat.mod_eq_of_lt q.isLt] using hchord_adj
  -- Subcycle `C₁` on `rot 0, rot 1, ..., rot d` (length `d + 1`, `3 ≤ d + 1 < ℓ`).
  let C1 : Fin (d + 1) → V := fun i => rot ⟨i.val, by omega⟩
  have hC1_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ d + 1) C1 := by
    refine ⟨fun i j h => Fin.ext (by have := congrArg Fin.val (hrot_inj h); exact this),
      fun i => hrot_V22 _, fun i => ?_⟩
    by_cases hil : i.val + 1 < d + 1
    · have hnx : cycNext (by omega : 0 < d + 1) i = ⟨i.val + 1, hil⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt hil
      rw [hnx]; dsimp only [C1]
      have hnx' : (⟨i.val + 1, by omega⟩ : Fin ℓ) = cycNext hℓ0 ⟨i.val, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hnx']; exact hrot_adj _
    · have hi_d : i = ⟨d, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hnx0 : cycNext (by omega : 0 < d + 1) i = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [cycNext, show i.val + 1 = d + 1 by omega]
      rw [hnx0]
      have hC1i : C1 i = rot ⟨d, hd_lt⟩ := by rw [hi_d]
      rw [hC1i]
      exact Or.inl hchord_rot
  have hC1_dir : D.IsDirectedCycle (by omega : 3 ≤ d + 1) C1 := hmin (d + 1) (by omega) _ C1 hC1_cyc
  have hC1_fwd : ∀ i : Fin d, D.adj (rot ⟨i.val, by omega⟩) (rot ⟨i.val + 1, by omega⟩) := by
    rcases hC1_dir with hfwd | hbwd
    · intro i
      have hstep := hfwd ⟨i.val, by omega⟩
      have hnx : cycNext (by omega : 0 < d + 1) ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at hstep; exact hstep
    · exfalso
      have hstep := hbwd ⟨d, by omega⟩
      have hnx : cycNext (by omega : 0 < d + 1) ⟨d, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [cycNext]
      rw [hnx] at hstep
      exact hD.1 _ _ hchord_rot hstep
  -- Subcycle `C₂` on `rot 0, rot (ℓ-1), ..., rot d` (length `ℓ - d + 1`, `3 ≤ ℓ - d + 1 < ℓ`).
  let m2 : ℕ := ℓ - d + 1
  let bIdx (j : ℕ) : Fin ℓ := ⟨(ℓ - j) % ℓ, Nat.mod_lt _ hℓ0⟩
  let C2 : Fin m2 → V := fun j => rot (bIdx j.val)
  have hbIdx0 : bIdx 0 = ⟨0, hℓ0⟩ := Fin.ext (by simp [bIdx])
  have hbIdx_pos : ∀ j, 1 ≤ j → j ≤ ℓ - d → (bIdx j).val = ℓ - j := by
    intro j hj1 hj2; simp only [bIdx]; exact Nat.mod_eq_of_lt (by omega)
  have hbIdx_last : bIdx (ℓ - d) = ⟨d, hd_lt⟩ := Fin.ext (by
    dsimp only; rw [hbIdx_pos _ (by omega) le_rfl]; omega)
  have hC2_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ m2) C2 := by
    refine ⟨?_, fun j => hrot_V22 _, fun j => ?_⟩
    · intro i j hij
      have heq := congrArg Fin.val (hrot_inj hij)
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · rw [hi0, hbIdx0, hbIdx_pos j.val (by omega) (by omega)] at heq
        simp only at heq; omega
      · rw [hj0, hbIdx0, hbIdx_pos i.val (by omega) (by omega)] at heq
        simp only at heq; omega
      · rw [hbIdx_pos i.val (by omega) (by omega), hbIdx_pos j.val (by omega) (by omega)] at heq
        exact Fin.ext (by omega)
    · by_cases hjl : j.val + 1 < m2
      · have hnx : (cycNext (by omega : 0 < m2) j).val = j.val + 1 := Nat.mod_eq_of_lt hjl
        dsimp only [C2]; rw [hnx]
        have hstep_b : cycNext hℓ0 (bIdx (j.val + 1)) = bIdx j.val := by
          apply Fin.ext
          simp only [cycNext]
          rw [hbIdx_pos (j.val + 1) (by omega) (by omega)]
          by_cases hj0 : j.val = 0
          · rw [hj0, hbIdx0]; simp [show ℓ - 1 + 1 = ℓ by omega]
          · rw [hbIdx_pos j.val (by omega) (by omega), show ℓ - (j.val + 1) + 1 = ℓ - j.val by omega,
              Nat.mod_eq_of_lt (by omega)]
        rw [← hstep_b]
        exact (hrot_adj (bIdx (j.val + 1))).symm
      · have hj_last : j.val = ℓ - d := by omega
        have hnx0 : (cycNext (by omega : 0 < m2) j).val = 0 := by
          simp [cycNext, show j.val + 1 = m2 by omega]
        dsimp only [C2]; rw [hj_last, hnx0, hbIdx_last, hbIdx0]
        exact Or.inl hchord_rot
  have hC2_dir : D.IsDirectedCycle (by omega : 3 ≤ m2) C2 := hmin m2 (by omega) _ C2 hC2_cyc
  have hC2_fwd : ∀ j : Fin (ℓ - d), D.adj (rot (bIdx j.val)) (rot (bIdx (j.val + 1))) := by
    rcases hC2_dir with hfwd | hbwd
    · intro j
      have hstep := hfwd ⟨j.val, by omega⟩
      have hnx : cycNext (by omega : 0 < m2) ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at hstep; exact hstep
    · exfalso
      have hstep := hbwd ⟨ℓ - d, by omega⟩
      have hnx : cycNext (by omega : 0 < m2) ⟨ℓ - d, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [cycNext, show ℓ - d + 1 = m2 by omega]
      rw [hnx] at hstep
      dsimp only [C2] at hstep
      rw [hbIdx_last, hbIdx0] at hstep
      exact hD.1 _ _ hchord_rot hstep
  -- Key claim: `rot 1` has NO out-neighbor in `range rot` other than `rot 2`!
  have hrot1_no_chord : ∀ z : Fin ℓ, D.adj (rot ⟨1, by omega⟩) (rot z) → z.val = 2 := by
    intro z hadj
    by_cases hz0 : z.val = 0
    · rw [(Fin.ext hz0 : z = ⟨0, hℓ0⟩)] at hadj
      exact False.elim (hD.1 _ _ (hC1_fwd ⟨0, by omega⟩) hadj)
    · by_cases hz1 : z.val = 1
      · rw [(Fin.ext hz1 : z = ⟨1, by omega⟩)] at hadj
        exact False.elim (D.loopless _ hadj)
      · by_cases hz2 : z.val = 2
        · exact hz2
        · by_cases hzd : z.val ≤ d
          · -- Short non-directed cycle `(rot 1, rot 2, ..., rot z)` of length `z.val` (`3 ≤ z ≤ d < ℓ`).
            exfalso
            let K : Fin z.val → V := fun i => rot ⟨i.val + 1, by omega⟩
            have hK_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ z.val) K := by
              refine ⟨fun i j h => Fin.ext (by
                  have heq : i.val + 1 = j.val + 1 := congrArg Fin.val (hrot_inj h); omega),
                fun i => hrot_V22 _, fun i => ?_⟩
              by_cases hil : i.val + 1 < z.val
              · have hnx : cycNext (by omega : 0 < z.val) i = ⟨i.val + 1, hil⟩ := by
                  apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt hil
                rw [hnx]; dsimp only [K]
                exact Or.inl (hC1_fwd ⟨i.val + 1, by omega⟩)
              · have hi_last : i = ⟨z.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                have hnx0 : cycNext (by omega : 0 < z.val) i = ⟨0, by omega⟩ := by
                  apply Fin.ext; simp [cycNext, show i.val + 1 = z.val by omega]
                rw [hnx0]
                have hKi : K i = rot z := by
                  rw [hi_last]; dsimp only [K]; congr 1; exact Fin.ext (by dsimp only; omega)
                rw [hKi]
                exact Or.inr hadj
            rcases hmin z.val (by omega) (by omega) K hK_cyc with hfwd | hbwd
            · have hlast := hfwd ⟨z.val - 1, by omega⟩
              have hnx : cycNext (by omega : 0 < z.val) ⟨z.val - 1, by omega⟩ = ⟨0, by omega⟩ := by
                apply Fin.ext; simp [cycNext, show z.val - 1 + 1 = z.val by omega]
              rw [hnx] at hlast; dsimp only [K] at hlast
              have hz_eq : (⟨z.val - 1 + 1, by omega⟩ : Fin ℓ) = z := Fin.ext (by dsimp only; omega)
              rw [hz_eq] at hlast
              exact hD.1 _ _ hadj hlast
            · have hfirst := hbwd ⟨0, by omega⟩
              have hnx : cycNext (by omega : 0 < z.val) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
                apply Fin.ext; simp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
              rw [hnx] at hfirst; dsimp only [K] at hfirst
              exact hD.1 _ _ (hC1_fwd ⟨1, by omega⟩) hfirst
          · -- `d < z.val < ℓ`, so `z = bIdx j` with `j = ℓ - z.val` (`1 ≤ j ≤ ℓ - d - 1`).
            -- Short non-directed cycle `(rot 0, rot 1, b_j, b_{j-1}, ..., b_1)` of length `j + 2 < ℓ`!
            exfalso
            let jj : ℕ := ℓ - z.val
            have hjj1 : 1 ≤ jj := by omega
            have hjj_le : jj ≤ ℓ - d - 1 := by omega
            have hbj_eq : bIdx jj = z := Fin.ext (by rw [hbIdx_pos jj hjj1 (by omega)]; omega)
            let K : Fin (jj + 2) → V := fun i =>
              if i.val = 0 then rot ⟨0, hℓ0⟩
              else if i.val = 1 then rot ⟨1, by omega⟩
              else rot (bIdx (jj + 2 - i.val))
            have hK_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ jj + 2) K := by
              refine ⟨?_, ?_, ?_⟩
              · intro i1 i2 h12
                dsimp only [K] at h12
                by_cases h10 : i1.val = 0 <;> by_cases h20 : i2.val = 0
                · exact Fin.ext (h10.trans h20.symm)
                · by_cases h21 : i2.val = 1
                  · simp only [h10, h21, ↓reduceIte] at h12
                    have : (0 : ℕ) = 1 := congrArg Fin.val (hrot_inj h12); omega
                  · simp only [h10, h20, h21, ↓reduceIte] at h12
                    have hval : (0 : ℕ) = (bIdx (jj + 2 - i2.val)).val :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i2.val) (by omega) (by omega)] at hval; omega
                · by_cases h11 : i1.val = 1
                  · simp only [h20, h11, ↓reduceIte] at h12
                    have : (1 : ℕ) = 0 := congrArg Fin.val (hrot_inj h12); omega
                  · simp only [h10, h20, h11, ↓reduceIte] at h12
                    have hval : (bIdx (jj + 2 - i1.val)).val = 0 :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i1.val) (by omega) (by omega)] at hval; omega
                · by_cases h11 : i1.val = 1 <;> by_cases h21 : i2.val = 1
                  · exact Fin.ext (h11.trans h21.symm)
                  · simp only [h20, h11, h21, ↓reduceIte] at h12
                    have hval : (1 : ℕ) = (bIdx (jj + 2 - i2.val)).val :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i2.val) (by omega) (by omega)] at hval; omega
                  · simp only [h10, h11, h21, ↓reduceIte] at h12
                    have hval : (bIdx (jj + 2 - i1.val)).val = 1 :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i1.val) (by omega) (by omega)] at hval; omega
                  · simp only [h10, h20, h11, h21, ↓reduceIte] at h12
                    have hval : (bIdx (jj + 2 - i1.val)).val = (bIdx (jj + 2 - i2.val)).val :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i1.val) (by omega) (by omega),
                      hbIdx_pos (jj + 2 - i2.val) (by omega) (by omega)] at hval
                    exact Fin.ext (by omega)
              · intro i; dsimp only [K]; split_ifs <;> exact hrot_V22 _
              · intro i
                by_cases hi0 : i.val = 0
                · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨1, by omega⟩ := by
                    apply Fin.ext; simp only [cycNext, hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hnx]; simp only [K, hi0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
                  exact Or.inl (hC1_fwd ⟨0, by omega⟩)
                · by_cases hi1 : i.val = 1
                  · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨2, by omega⟩ := by
                      apply Fin.ext; simp only [cycNext, hi1]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hnx]; simp only [K, hi1, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega,
                      show (2 : ℕ) ≠ 1 by omega, show jj + 2 - 2 = jj by omega, hbj_eq]
                    exact Or.inl hadj
                  · by_cases hilast : i.val + 1 = jj + 2
                    · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨0, by omega⟩ := by
                        apply Fin.ext; simp only [cycNext, hilast, Nat.mod_self]
                      rw [hnx]; simp only [K, hi0, hi1, ↓reduceIte, show jj + 2 - i.val = 1 by omega]
                      have h01 := hC2_fwd ⟨0, by omega⟩
                      rw [hbIdx0] at h01
                      exact Or.inr h01
                    · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨i.val + 1, by omega⟩ := by
                        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
                      rw [hnx]; simp only [K, hi0, hi1, ↓reduceIte, show i.val + 1 ≠ 0 by omega,
                        show i.val + 1 ≠ 1 by omega]
                      have hstep := hC2_fwd ⟨jj + 2 - (i.val + 1), by omega⟩
                      have hidx : jj + 2 - (i.val + 1) + 1 = jj + 2 - i.val := by omega
                      rw [hidx] at hstep
                      exact Or.inr hstep
            rcases hmin (jj + 2) (by omega) (by omega) K hK_cyc with hfwd | hbwd
            · have hlast := hfwd ⟨jj + 1, by omega⟩
              have hnx : cycNext (by omega : 0 < jj + 2) ⟨jj + 1, by omega⟩ = ⟨0, by omega⟩ := by
                apply Fin.ext; simp only [cycNext, show jj + 1 + 1 = jj + 2 by omega, Nat.mod_self]
              rw [hnx] at hlast
              simp only [K, show jj + 1 ≠ 0 by omega, show jj + 1 ≠ 1 by omega,
                show jj + 2 - (jj + 1) = 1 by omega, ↓reduceIte] at hlast
              have h01 := hC2_fwd ⟨0, by omega⟩
              rw [hbIdx0] at h01
              exact hD.1 _ _ h01 hlast
            · have hfirst := hbwd ⟨0, by omega⟩
              have hnx : cycNext (by omega : 0 < jj + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
                apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [hnx] at hfirst
              simp only [K, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hfirst
              exact hD.1 _ _ (hC1_fwd ⟨0, by omega⟩) hfirst
  -- Finally, on the mobile cycle `rot`: `rot 0` is Type B and `rot 1` is Type A!
  have hrot_mob : D.IsMobileCycle hℓ rot := hmob_V22 hℓ rot ⟨hrot_inj, hrot_V22, hrot_adj⟩
  have hrot0_B : D.IsTypeB rot ⟨0, hℓ0⟩ := by
    have hdeg := (Finset.mem_filter.mp (hrot_V22 ⟨0, hℓ0⟩)).2.1
    have hdeg' : (D.outNbrs (rot ⟨0, hℓ0⟩)).card = 2 := hdeg
    have h01 : D.adj (rot ⟨0, hℓ0⟩) (rot ⟨1, by omega⟩) := hC1_fwd ⟨0, by omega⟩
    have h0b1 : D.adj (rot ⟨0, hℓ0⟩) (rot ⟨ℓ - 1, by omega⟩) := by
      have h := hC2_fwd ⟨0, by omega⟩
      rw [hbIdx0] at h
      have hb1 : bIdx 1 = ⟨ℓ - 1, by omega⟩ := Fin.ext (hbIdx_pos 1 le_rfl (by omega))
      rwa [hb1] at h
    have hne : rot ⟨1, by omega⟩ ≠ rot ⟨ℓ - 1, by omega⟩ := by
      intro heq; have : (1 : ℕ) = ℓ - 1 := congrArg Fin.val (hrot_inj heq); omega
    refine Or.inl ⟨hdeg, fun x hx => ?_⟩
    have hsub : ({rot ⟨1, by omega⟩, rot ⟨ℓ - 1, by omega⟩} : Finset V) ⊆
        D.outNbrs (rot ⟨0, hℓ0⟩) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, h01⟩
      · rw [Finset.mem_singleton.mp hu]; exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, h0b1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hdeg'])
    rw [← heq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · rw [Finset.mem_singleton.mp hx]; exact ⟨⟨ℓ - 1, by omega⟩, rfl⟩
  have hrot1_A : D.IsTypeA hℓ rot ⟨1, by omega⟩ := by
    have h12 : D.adj (rot ⟨1, by omega⟩) (rot ⟨2, by omega⟩) := hC1_fwd ⟨1, by omega⟩
    have hnx : cycNext hℓ0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
    have hact : D.activeSet (rot ⟨1, by omega⟩) (rot (cycNext hℓ0 ⟨1, by omega⟩)) =
        D.outNbrs (rot ⟨1, by omega⟩) := by
      rw [hnx]; simp [activeSet, h12]
    rw [IsTypeA, hact]
    have hdeg := (Finset.mem_filter.mp (hrot_V22 ⟨1, by omega⟩)).2.1
    have hdeg' : (D.outNbrs (rot ⟨1, by omega⟩)).card = 2 := hdeg
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne
      (by omega : 1 < (D.outNbrs (rot ⟨1, by omega⟩)).card) (rot ⟨2, by omega⟩)
    refine ⟨w, hw, ?_⟩
    rintro ⟨z, rfl⟩
    have hz2 := hrot1_no_chord z (D.mem_outNbrsOn.mp hw).2
    exact hne (congrArg rot (Fin.ext hz2))
  exact D.universal_mobile_cycle_obstruction hD hℓ hrot_mob ⟨⟨⟨1, by omega⟩, hrot1_A⟩, ⟨⟨0, hℓ0⟩, hrot0_B⟩⟩

/-- **Cactus Minimum-Degree Lemma (10-line theta-graph proof)**:
Every nonempty oriented graph on `K : Finset V` containing zero non-directed cycles has a
vertex of internal undirected degree `≤ 2`. -/
lemma exists_deg_le_two_of_no_nondirected_cycle {D : Digraph V} (hD : D.IsOriented)
    {K : Finset V} (hK : K.Nonempty)
    (hno : ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V),
      D.IsSimpleCycleOn K hℓ C → D.IsDirectedCycle hℓ C) :
    ∃ u ∈ K, D.totDegOn K u ≤ 2 := by
  by_contra hall
  push Not at hall
  -- Choose a longest simple undirected path `P` in `K`.
  have hex_len : ∃ n, ∀ L : List V, D.IsUndirPath K L → L.length ≤ n := by
    refine ⟨K.card, fun L ⟨hnodup, hLK, _⟩ => ?_⟩
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card (fun x hx => hLK x (List.mem_toFinset.mp hx))
  have hex_path : ∃ L : List V, D.IsUndirPath K L ∧ L ≠ [] := by
    rcases hK with ⟨u, hu⟩
    exact ⟨[u], ⟨List.nodup_singleton u, by simp [hu], fun i hi => by simp at hi⟩,
      List.cons_ne_nil _ _⟩
  -- Pick maximum path length `N` via `Nat.find` on upper bounds.
  let N := Nat.find hex_len
  have hN_ub : ∀ L : List V, D.IsUndirPath K L → L.length ≤ N := Nat.find_spec hex_len
  have hN_pos : 1 ≤ N := by
    rcases hex_path with ⟨L, hLp, hLne⟩
    exact (List.length_pos_of_ne_nil hLne).trans_le (hN_ub L hLp)
  have hN_att : ∃ L : List V, D.IsUndirPath K L ∧ L.length = N := by
    by_contra hnone
    push Not at hnone
    exact Nat.find_min hex_len (show N - 1 < N by omega) fun L hLp => by
      have := hN_ub L hLp; have := hnone L hLp; omega
  rcases hN_att with ⟨P, ⟨hP_nodup, hPK, hPadj⟩, hPlen⟩
  let m : ℕ := N - 1
  have hm_lt : m < P.length := by omega
  let vm : V := P[m]'hm_lt
  have hvm_K : vm ∈ K := hPK vm (List.getElem_mem hm_lt)
  -- Every neighbor `w ∈ K` of `vm` must lie in `P` (otherwise `P ++ [w]` is a longer path!).
  have hnbr_in_P : ∀ w ∈ D.undirNbrsOn K vm, ∃ i : Fin N, P[i.val]'(by omega) = w := by
    intro w hw
    have hwK : w ∈ K := (D.mem_undirNbrsOn.mp hw).1
    have hwadj : D.undirAdj vm w := (D.mem_undirNbrsOn.mp hw).2
    have hwP : w ∈ P := by
      by_contra hwNotP
      let P' := P ++ [w]
      have hP'_path : D.IsUndirPath K P' := by
        refine ⟨by rw [List.nodup_append]; exact ⟨hP_nodup, List.nodup_singleton w,
          fun a ha b hb hab => by rw [List.mem_singleton.mp hb] at hab; exact hwNotP (hab ▸ ha)⟩,
          fun x hx => by
            rcases List.mem_append.mp hx with h | h
            · exact hPK x h
            · rw [List.mem_singleton.mp h]; exact hwK,
          fun i hi => ?_⟩
        simp only [P', List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < P.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          exact hPadj i hilt
        · have hi_eq : i = m := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [show i + 1 - P.length = 0 by omega, List.getElem_singleton]
          simpa [hi_eq, vm] using hwadj
      have hle := hN_ub P' hP'_path
      simp only [P', List.length_append, List.length_singleton, hPlen] at hle
      omega
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hwP
    exact ⟨⟨i, by omega⟩, heq⟩
  -- Map `undirNbrsOn K vm` injectively into `{0, ..., m - 1}`; since degree ≥ 3, pick `i < j < m - 1`.
  let idxSet : Finset (Fin N) := Finset.univ.filter (fun i => P[i.val]'(by omega) ∈ D.undirNbrsOn K vm)
  have hidx_card : 3 ≤ idxSet.card := by
    have himg : idxSet.image (fun i : Fin N => P[i.val]'(by omega)) = D.undirNbrsOn K vm := by
      ext w
      simp only [Finset.mem_image, idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw; obtain ⟨i, hi⟩ := hnbr_in_P w hw; exact ⟨i, hi.symm ▸ hw, hi⟩
    have hle : (D.undirNbrsOn K vm).card ≤ idxSet.card := by
      rw [← himg]; exact Finset.card_image_le
    have h3 : 3 ≤ D.totDegOn K vm := by have := hall vm hvm_K; omega
    exact h3.trans hle
  have hm_ge3 : 3 ≤ m := by
    have hsub : idxSet ⊆ Finset.univ.erase ⟨m, by omega⟩ := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ i⟩
      have hmem := (Finset.mem_filter.mp hi).2
      have hEqP : P[i.val]'(by omega) = vm := by simp [heq, vm]
      rw [hEqP] at hmem
      exact D.undirAdj_irrefl vm (D.mem_undirNbrsOn.mp hmem).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hcard_er : 2 ≤ (idxSet.erase ⟨m - 1, by omega⟩).card := by
    have := Finset.card_erase_le (s := idxSet) (a := ⟨m - 1, by omega⟩)
    have hge := Finset.pred_card_le_card_erase (s := idxSet) (a := ⟨m - 1, by omega⟩)
    omega
  obtain ⟨i1, hi1, j1, hj1, hij1⟩ := Finset.one_lt_card.mp (by omega : 1 < (idxSet.erase ⟨m - 1, by omega⟩).card)
  have hi_ne_m : i1.val ≠ m := by
    intro h; have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2
    exact D.undirAdj_irrefl vm (by simpa [h, vm] using (D.mem_undirNbrsOn.mp hmem).2)
  have hj_ne_m : j1.val ≠ m := by
    intro h; have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2
    exact D.undirAdj_irrefl vm (by simpa [h, vm] using (D.mem_undirNbrsOn.mp hmem).2)
  have hi_ne_m1 : i1.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hi1).1 (Fin.ext h)
  have hj_ne_m1 : j1.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hj1).1 (Fin.ext h)
  let i : ℕ := min i1.val j1.val
  let j : ℕ := max i1.val j1.val
  have hij_lt : i < j := by
    have : i1.val ≠ j1.val := fun h => hij1 (Fin.ext h)
    dsimp only [i, j]; omega
  have hj_lt_m1 : j < m - 1 := by
    have := i1.isLt; have := j1.isLt; dsimp only [j]; omega
  have hi_adj : D.undirAdj vm (P[i]'(by omega)) := by
    dsimp only [i]
    rcases min_cases i1.val j1.val with ⟨h, _⟩ | ⟨h, _⟩
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2).2
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2).2
  have hj_adj : D.undirAdj vm (P[j]'(by omega)) := by
    dsimp only [j]
    rcases max_cases i1.val j1.val with ⟨h, _⟩ | ⟨h, _⟩
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2).2
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2).2
  have hP_inj := List.nodup_iff_injective_getElem.mp hP_nodup
  have hP_get : ∀ {a b : ℕ} (ha : a < P.length) (hb : b < P.length),
      a = b → P[a]'ha = P[b]'hb := fun _ _ h => by subst h; rfl
  -- Build the three theta cycles `C₁`, `C₂`, `C₃`.
  -- `C₃`: `[P[i], ..., P[m]]` (length `m - i + 1 ≥ 4`).
  let C3 : Fin (m - i + 1) → V := fun t => P[i + t.val]'(by omega)
  have hC3_dir : D.IsDirectedCycle (by omega : 3 ≤ m - i + 1) C3 := by
    refine hno (m - i + 1) (by omega) C3 ⟨?_, fun t => hPK _ (List.getElem_mem _), fun t => ?_⟩
    · intro a b hab
      have heq : i + a.val = i + b.val :=
        congrArg Fin.val (@hP_inj ⟨i + a.val, by omega⟩ ⟨i + b.val, by omega⟩ hab)
      exact Fin.ext (by omega)
    · by_cases htl : t.val + 1 < m - i + 1
      · have hnx : (cycNext (by omega : 0 < m - i + 1) t).val = t.val + 1 := Nat.mod_eq_of_lt htl
        dsimp only [C3]
        rw [hP_get (by omega) (by omega) (show i + (cycNext _ t).val = (i + t.val) + 1 by omega)]
        exact hPadj (i + t.val) (by omega)
      · have ht_eq : i + t.val = m := by omega
        have hnx0 : (cycNext (by omega : 0 < m - i + 1) t).val = 0 := by
          simp [cycNext, show t.val + 1 = m - i + 1 by omega]
        dsimp only [C3]
        rw [hP_get (by omega) hm_lt ht_eq,
          hP_get (by omega) (by omega) (show i + (cycNext _ t).val = i by omega)]
        exact hi_adj
  -- `C₂`: `[P[j], ..., P[m]]` (length `m - j + 1 ≥ 3`).
  let C2 : Fin (m - j + 1) → V := fun t => P[j + t.val]'(by omega)
  have hC2_dir : D.IsDirectedCycle (by omega : 3 ≤ m - j + 1) C2 := by
    refine hno (m - j + 1) (by omega) C2 ⟨?_, fun t => hPK _ (List.getElem_mem _), fun t => ?_⟩
    · intro a b hab
      have heq : j + a.val = j + b.val :=
        congrArg Fin.val (@hP_inj ⟨j + a.val, by omega⟩ ⟨j + b.val, by omega⟩ hab)
      exact Fin.ext (by omega)
    · by_cases htl : t.val + 1 < m - j + 1
      · have hnx : (cycNext (by omega : 0 < m - j + 1) t).val = t.val + 1 := Nat.mod_eq_of_lt htl
        dsimp only [C2]
        rw [hP_get (by omega) (by omega) (show j + (cycNext _ t).val = (j + t.val) + 1 by omega)]
        exact hPadj (j + t.val) (by omega)
      · have ht_eq : j + t.val = m := by omega
        have hnx0 : (cycNext (by omega : 0 < m - j + 1) t).val = 0 := by
          simp [cycNext, show t.val + 1 = m - j + 1 by omega]
        dsimp only [C2]
        rw [hP_get (by omega) hm_lt ht_eq,
          hP_get (by omega) (by omega) (show j + (cycNext _ t).val = j by omega)]
        exact hj_adj
  -- `C₁`: `[P[i], ..., P[j], P[m]]` (length `j - i + 2 ≥ 3`).
  let C1 : Fin (j - i + 2) → V := fun t =>
    if t.val ≤ j - i then P[i + t.val]'(by omega) else vm
  have hC1_dir : D.IsDirectedCycle (by omega : 3 ≤ j - i + 2) C1 := by
    refine hno (j - i + 2) (by omega) C1 ⟨?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [C1] at hab
      by_cases ha : a.val ≤ j - i <;> by_cases hb : b.val ≤ j - i
      · simp only [ha, hb, ↓reduceIte] at hab
        have heq : i + a.val = i + b.val :=
          congrArg Fin.val (@hP_inj ⟨i + a.val, by omega⟩ ⟨i + b.val, by omega⟩ hab)
        exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceIte] at hab
        have heq : i + a.val = m :=
          congrArg Fin.val (@hP_inj ⟨i + a.val, by omega⟩ ⟨m, hm_lt⟩ hab)
        omega
      · simp only [ha, hb, ↓reduceIte] at hab
        have heq : m = i + b.val :=
          congrArg Fin.val (@hP_inj ⟨m, hm_lt⟩ ⟨i + b.val, by omega⟩ hab)
        omega
      · exact Fin.ext (by omega)
    · intro t; dsimp only [C1]; split_ifs
      · exact hPK _ (List.getElem_mem _)
      · exact hvm_K
    · intro t
      by_cases htl : t.val < j - i
      · have hnx : cycNext (by omega : 0 < j - i + 2) t = ⟨t.val + 1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx]
        simp only [C1, show t.val ≤ j - i by omega, show t.val + 1 ≤ j - i by omega, ↓reduceIte]
        rw [hP_get (by omega) (by omega) (show i + (t.val + 1) = (i + t.val) + 1 by omega)]
        exact hPadj (i + t.val) (by omega)
      · by_cases hteq : t.val = j - i
        · have hnx : cycNext (by omega : 0 < j - i + 2) t = ⟨j - i + 1, by omega⟩ := by
            apply Fin.ext; simp only [cycNext, hteq]; exact Nat.mod_eq_of_lt (by omega)
          rw [hnx]
          simp only [C1, show t.val ≤ j - i by omega, show ¬ (j - i + 1 ≤ j - i) by omega,
            ↓reduceIte]
          rw [hP_get (by omega) (by omega) (show i + t.val = j by omega)]
          exact hj_adj.symm
        · have hnx : cycNext (by omega : 0 < j - i + 2) t = ⟨0, by omega⟩ := by
            apply Fin.ext; simp only [cycNext, show t.val + 1 = j - i + 2 by omega, Nat.mod_self]
          rw [hnx]
          simp only [C1, show ¬ (t.val ≤ j - i) by omega, Nat.zero_le, ↓reduceIte, Nat.add_zero]
          exact hi_adj
  -- Compare orientations of `C₁`, `C₂`, `C₃`: `C₁` and `C₂` force opposite orientations on `(P[j], vm)`!
  rcases hC3_dir with h3f | h3b
  · have hi_fwd : D.adj (P[i]'(by omega)) (P[i + 1]'(by omega)) := by
      have h := h3f ⟨0, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h; simpa [C3] using h
    have hj_fwd : D.adj (P[j]'(by omega)) (P[j + 1]'(by omega)) := by
      have h := h3f ⟨j - i, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h
      simpa [C3, show i + (j - i) = j by omega, show i + (j - i + 1) = j + 1 by omega] using h
    have h1_j_to_m : D.adj (P[j]'(by omega)) vm := by
      rcases hC1_dir with h1f | h1b
      · have h := h1f ⟨j - i, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        simpa [C1, show i + (j - i) = j by omega] using h
      · exfalso
        have h := h1b ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hi_fwd (by simpa [C1, show 1 ≤ j - i by omega] using h)
    have h2_m_to_j : D.adj vm (P[j]'(by omega)) := by
      rcases hC2_dir with h2f | h2b
      · have h := h2f ⟨m - j, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨m - j, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.mod_self]
        rw [hnx] at h
        simpa [C2, show j + (m - j) = m by omega, vm] using h
      · exfalso
        have h := h2b ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hj_fwd (by simpa [C2] using h)
    exact hD _ _ h1_j_to_m h2_m_to_j
  · have hi_bwd : D.adj (P[i + 1]'(by omega)) (P[i]'(by omega)) := by
      have h := h3b ⟨0, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h; simpa [C3] using h
    have hj_bwd : D.adj (P[j + 1]'(by omega)) (P[j]'(by omega)) := by
      have h := h3b ⟨j - i, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h
      simpa [C3, show i + (j - i) = j by omega, show i + (j - i + 1) = j + 1 by omega] using h
    have h1_m_to_j : D.adj vm (P[j]'(by omega)) := by
      rcases hC1_dir with h1f | h1b
      · exfalso
        have h := h1f ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hi_bwd (by simpa [C1, show 1 ≤ j - i by omega] using h)
      · have h := h1b ⟨j - i, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        simpa [C1, show i + (j - i) = j by omega] using h
    have h2_j_to_m : D.adj (P[j]'(by omega)) vm := by
      rcases hC2_dir with h2f | h2b
      · exfalso
        have h := h2f ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hj_bwd (by simpa [C2] using h)
      · have h := h2b ⟨m - j, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨m - j, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.mod_self]
        rw [hnx] at h
        simpa [C2, show j + (m - j) = m by omega, vm] using h
    exact hD _ _ h1_m_to_j h2_j_to_m

/-- **Corollary 1.3a (`Neon #7`) — Unconditional `1`-Apex Degree-`≤ 4` Closure**:
Every finite oriented graph `D` having at most one vertex of undirected degree `≥ 5`
satisfies `vec_chi(D) ≤ 2` (with arbitrarily many directed triangles, planar or non-planar). -/
theorem one_apex_deg_le_four_dichromatic_le_two [Fintype V] (D : Digraph V)
    (hD : D.IsOriented) (hapex : ∃ v₀ : V, ∀ v : V, v ≠ v₀ → D.totDeg v ≤ 4) :
    ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c := by
  by_contra hfail
  have hex : ∃ n, ∃ S : Finset V, S.card = n ∧ ¬ ∃ c : V → Fin 2, D.IsAcyclicColoringOn S 2 c :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, hfail⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨S, hScard, hno⟩
  have hmin : ∀ S' : Finset V, S' ⊂ S → ∃ c : V → Fin 2, D.IsAcyclicColoringOn S' 2 c := by
    intro S' hssub
    by_contra hnot
    exact Nat.find_min hex (by rw [← hScard]; exact Finset.card_lt_card hssub) ⟨S', rfl, hnot⟩
  -- Transfer to the induced digraph `G := D.induce (· ∈ S)` which is `IsMinimal3Dicritical`.
  let G : Digraph {v // v ∈ S} := D.induce (· ∈ S)
  have hlift_acyc : ∀ (T : Finset {v // v ∈ S}),
      G.IsAcyclic T ↔ D.IsAcyclic (T.image Subtype.val) := by
    intro T
    constructor <;> intro hA
    · intro v hv
      obtain ⟨w, hwT, rfl⟩ : ∃ w ∈ T, w.1 = v := by
        obtain ⟨_, hstep⟩ := transGen_first_step hv
        rcases Finset.mem_image.mp hstep.1 with ⟨w, hwT, rfl⟩
        exact ⟨w, hwT, rfl⟩
      apply hA w
      have lift_tr : ∀ a b, Relation.TransGen (D.stepIn (T.image Subtype.val)) a b →
          ∀ (x y : {v // v ∈ S}), x.1 = a → y.1 = b → Relation.TransGen (G.stepIn T) x y := by
        intro a b h
        induction h with
        | single hab =>
          intro x y hx hy
          have hxT : x ∈ T := by
            rcases Finset.mem_image.mp hab.1 with ⟨x', hx', hxx'⟩
            rwa [Subtype.ext (hx.trans hxx'.symm)]
          have hyT : y ∈ T := by
            rcases Finset.mem_image.mp hab.2.1 with ⟨y', hy', hyy'⟩
            rwa [Subtype.ext (hy.trans hyy'.symm)]
          exact Relation.TransGen.single ⟨hxT, hyT, by simpa [G, induce, hx, hy] using hab.2.2⟩
        | @tail y z _ hyz ih =>
          intro x w' hx hw'
          rcases Finset.mem_image.mp hyz.1 with ⟨ym, hymT, hym_eq⟩
          have hzT : w' ∈ T := by
            rcases Finset.mem_image.mp hyz.2.1 with ⟨z', hz', hzz'⟩
            rwa [Subtype.ext (hw'.trans hzz'.symm)]
          exact Relation.TransGen.tail (ih x ym hx hym_eq)
            ⟨hymT, hzT, by simpa [G, induce, hym_eq, hw'] using hyz.2.2⟩
      exact lift_tr w.1 w.1 hv w w rfl rfl
    · intro x hx
      apply hA x.1
      have lift_tr : ∀ a b, Relation.TransGen (G.stepIn T) a b →
          Relation.TransGen (D.stepIn (T.image Subtype.val)) a.1 b.1 := by
        intro a b h
        induction h with
        | single hab =>
          exact Relation.TransGen.single ⟨Finset.mem_image_of_mem _ hab.1,
            Finset.mem_image_of_mem _ hab.2.1, hab.2.2⟩
        | tail _ hbc ih =>
          exact Relation.TransGen.tail ih ⟨Finset.mem_image_of_mem _ hbc.1,
            Finset.mem_image_of_mem _ hbc.2.1, hbc.2.2⟩
      exact lift_tr x x hx
  have hG_min3 : G.IsMinimal3Dicritical := by
    refine ⟨fun u v h1 h2 => hD u.1 v.1 h1 h2, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      apply hno
      refine ⟨fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0, fun i => ?_⟩
      have hfilt : S.filter (fun v => (if hv : v ∈ S then c ⟨v, hv⟩ else 0) = i) =
          (Finset.univ.filter (fun u : {v // v ∈ S} => c u = i)).image Subtype.val := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, hcv⟩; simp only [hv, ↓reduceDIte] at hcv; exact ⟨⟨v, hv⟩, hcv, rfl⟩
        · rintro ⟨⟨v, hv⟩, hcv, rfl⟩; exact ⟨hv, by simp [hv, hcv]⟩
      rw [hfilt, ← hlift_acyc]
      exact hc i
    · intro u
      obtain ⟨c, hc⟩ := hmin (S.erase u.1) (Finset.erase_ssubset u.2)
      refine ⟨fun x => c x.1, fun i => ?_⟩
      rw [hlift_acyc]
      refine (hc i).mono ?_
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_filter.mp hx
      have hne : x.1 ≠ u.1 := fun h => by
        have hxu : x ≠ u := by simpa [Finset.mem_erase] using hx'.1
        exact hxu (Subtype.ext h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, x.2⟩, hx'.2⟩
  -- Degree in `G` is at most ambient degree in `D`.
  have hG_deg_le : ∀ u : {v // v ∈ S}, G.totDeg u ≤ D.totDeg u.1 := by
    intro u
    unfold totDeg totDegOn undirNbrsOn
    have hsub : (Finset.univ.filter (fun w : {v // v ∈ S} => G.undirAdj u w)).image Subtype.val ⊆
        Finset.univ.filter (fun w => D.undirAdj u.1 w) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    calc (Finset.univ.filter (fun w : {v // v ∈ S} => G.undirAdj u w)).card
        = ((Finset.univ.filter (fun w : {v // v ∈ S} => G.undirAdj u w)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (Finset.univ.filter (fun w => D.undirAdj u.1 w)).card := Finset.card_le_card hsub
  rcases hapex with ⟨v₀, hv₀_deg⟩
  let K : Finset {v // v ∈ S} := Finset.univ.filter (fun u => u.1 ≠ v₀)
  have hK_sub_V22 : K ⊆ G.V22 := by
    intro u hu
    have hne : u.1 ≠ v₀ := (Finset.mem_filter.mp hu).2
    have hge := G.isMinimal3Dicritical_deg_ge_two hG_min3 u
    have hle : G.totDeg u ≤ 4 := (hG_deg_le u).trans (hv₀_deg u.1 hne)
    have htot := G.totDegOn_eq_add_of_oriented hG_min3.1 Finset.univ u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by unfold totDeg outDeg inDeg at *; omega⟩
  have hK_ne : K.Nonempty := by
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      exact hno ⟨fun _ => 0, fun _ => by simpa using D.isAcyclic_empty⟩
    rcases hS_ne with ⟨u0, hu0⟩
    have hge := G.isMinimal3Dicritical_deg_ge_two hG_min3 ⟨u0, hu0⟩
    have hcard_out : 2 ≤ (G.outNbrs ⟨u0, hu0⟩).card := hge.1
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne
      (by omega : 1 < (G.outNbrs ⟨u0, hu0⟩).card) ⟨u0, hu0⟩
    by_cases hw0 : w.1 = v₀
    · obtain ⟨w2, hw2, hne2⟩ := Finset.exists_mem_ne
        (by omega : 1 < (G.outNbrs ⟨u0, hu0⟩).card) w
      refine ⟨w2, Finset.mem_filter.mpr ⟨Finset.mem_univ w2, fun h => hne2 (Subtype.ext (h.trans hw0.symm))⟩⟩
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0⟩⟩
  have hK_no_nd : ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (C : Fin ℓ → {v // v ∈ S}),
      G.IsSimpleCycleOn K hℓ C → G.IsDirectedCycle hℓ C :=
    fun ℓ hℓ C ⟨hinj, hmem, hadj⟩ =>
      G.two_two_directed_cactus hG_min3 ℓ hℓ C ⟨hinj, fun i => hK_sub_V22 (hmem i), hadj⟩
  obtain ⟨u, huK, hu_deg2⟩ := G.exists_deg_le_two_of_no_nondirected_cycle hG_min3.1 hK_ne hK_no_nd
  -- At most one vertex (`v₀`) lies outside `K`, so `G.totDeg u ≤ G.totDegOn K u + 1 ≤ 3 < 4`!
  have hcard_out : (Finset.univ \ K).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    have ha' : a.1 = v₀ := by
      have := (Finset.mem_sdiff.mp ha).2
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact this
    have hb' : b.1 = v₀ := by
      have := (Finset.mem_sdiff.mp hb).2
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact this
    exact Subtype.ext (ha'.trans hb'.symm)
  have hG_u_le3 : G.totDeg u ≤ 3 := by
    have hsplit : G.undirNbrs u ⊆ G.undirNbrsOn K u ∪ (Finset.univ \ K) := by
      intro w hw
      by_cases hwK : w ∈ K
      · exact Finset.mem_union_left _ (G.mem_undirNbrsOn.mpr ⟨hwK, (G.mem_undirNbrsOn.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwK⟩)
    calc G.totDeg u = (G.undirNbrs u).card := rfl
      _ ≤ (G.undirNbrsOn K u ∪ (Finset.univ \ K)).card := Finset.card_le_card hsplit
      _ ≤ (G.undirNbrsOn K u).card + (Finset.univ \ K).card := Finset.card_union_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add hu_deg2 hcard_out
      _ = 3 := rfl
  have hge := G.isMinimal3Dicritical_deg_ge_two hG_min3 u
  have htot := G.totDegOn_eq_add_of_oriented hG_min3.1 Finset.univ u
  unfold totDeg at hG_u_le3
  unfold outDeg inDeg at hge
  omega

/-! ## Section 5: Independent Support Principle, Deficiency Matching & Localized Trimming -/

/-- A probability distribution supported on a finite set `F`. -/
def IsProbDist {α : Type*} (F : Finset α) (μ : α → ℝ) : Prop :=
  (∀ x ∈ F, 0 ≤ μ x) ∧ (∀ x ∉ F, μ x = 0) ∧ ∑ x ∈ F, μ x = 1

/-- The finset of all `t`-step quasi-kernels of `D`. -/
noncomputable def qkFinset [Fintype V] (D : Digraph V) (t : ℕ) : Finset (Finset V) :=
  Finset.univ.filter (fun Q => D.IsQuasiKernel t Q)

lemma mem_qkFinset [Fintype V] {D : Digraph V} {t : ℕ} {Q : Finset V} :
    Q ∈ D.qkFinset t ↔ D.IsQuasiKernel t Q := by
  simp [qkFinset]

lemma qkFinset_nonempty [Fintype V] (D : Digraph V) {t : ℕ} (ht : 2 ≤ t) :
    (D.qkFinset t).Nonempty := by
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
  exact ⟨Q, D.mem_qkFinset.mpr (D.isQuasiKernel_mono_step ht hQ)⟩

/-- Elementary quadratic inequality for `(max 0 ·)²`: unconditionally for all `a, d, ε : ℝ`,
`(max 0 (a + ε * d))² ≤ (max 0 a + ε * d)²`. -/
private lemma max_zero_add_sq_le (a d ε : ℝ) :
    (max (0 : ℝ) (a + ε * d)) ^ 2 ≤ (max (0 : ℝ) a + ε * d) ^ 2 := by
  by_cases h : a + ε * d ≤ 0
  · rw [max_eq_left h, zero_pow (by norm_num)]
    exact sq_nonneg _
  · have hpos : 0 < a + ε * d := lt_of_not_ge h
    rw [max_eq_right (le_of_lt hpos)]
    have hle : a ≤ max (0 : ℝ) a := le_max_right 0 a
    nlinarith

/-- **Independent Support Principle (`Astra #114 §3`, generalized to all `c ≥ 1/2`)**:
Let `F` be a nonempty family of independent sets of `D` and `c ≥ 1/2`. If for every
independent set `S` there is a distribution `ν` on `F` with marginal load `≤ c` on `S`,
then there is a SINGLE global distribution `μ` on `F` with marginal load `≤ c` on ALL of `V`. -/
theorem indep_support_principle [Fintype V] (D : Digraph V) (F : Finset (Finset V))
    (hF_ne : F.Nonempty) (hF_ind : ∀ Q ∈ F, D.IsIndep Q)
    {c : ℝ} (hc : (1 : ℝ) / 2 ≤ c)
    (htrace : ∀ S : Finset V, D.IsIndep S →
      ∃ ν : Finset V → ℝ, IsProbDist F ν ∧
        ∀ s ∈ S, ∑ Q ∈ F, (if s ∈ Q then ν Q else 0) ≤ c) :
    ∃ μ : Finset V → ℝ, IsProbDist F μ ∧
      ∀ v : V, ∑ Q ∈ F, (if v ∈ Q then μ Q else 0) ≤ c := by
  let ι := {Q : Finset V // Q ∈ F}
  let Δ : Set (ι → ℝ) := {μ | (∀ i : ι, 0 ≤ μ i) ∧ ∑ i : ι, μ i = 1}
  have hΔ_closed : IsClosed Δ := by
    have hEq : Δ = (⋂ i : ι, {μ : ι → ℝ | (0 : ℝ) ≤ μ i}) ∩
        {μ : ι → ℝ | ∑ i : ι, μ i = 1} := by
      ext μ; simp [Δ]
    rw [hEq]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    intro μ hμ i _
    refine ⟨hμ.1 i, ?_⟩
    calc μ i ≤ ∑ j : ι, μ j :=
          Finset.single_le_sum (fun j _ => hμ.1 j) (Finset.mem_univ i)
      _ = 1 := hμ.2
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi (fun _ : ι => isCompact_Icc)).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := by
    rcases hF_ne with ⟨Q0, hQ0⟩
    refine ⟨fun i => if i = ⟨Q0, hQ0⟩ then 1 else 0, fun i => ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · dsimp only
      rw [Finset.sum_ite_eq' Finset.univ (⟨Q0, hQ0⟩ : ι) (fun _ => (1 : ℝ))]
      simp
  let load (μ : ι → ℝ) (v : V) : ℝ := ∑ i : ι, if v ∈ i.1 then μ i else 0
  let obj (μ : ι → ℝ) : ℝ := ∑ v : V, (max (0 : ℝ) (load μ v - c)) ^ 2
  have hload_cont : ∀ v : V, Continuous (fun μ : ι → ℝ => load μ v) := by
    intro v
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases hv : v ∈ i.1
    · simpa [hv] using continuous_apply i
    · simpa [hv] using continuous_const
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun v _ =>
      ((continuous_const.max ((hload_cont v).sub continuous_const)).pow 2)
  obtain ⟨μs, hμs_mem, hμs_min⟩ := hΔ_comp.exists_isMinOn hΔ_ne hobj_cont.continuousOn
  have hsum_attach : ∀ (μ : ι → ℝ) (v : V),
      ∑ Q ∈ F, (if v ∈ Q then (if hQ : Q ∈ F then μ ⟨Q, hQ⟩ else 0) else 0) = load μ v := by
    intro μ v
    rw [← Finset.sum_attach F]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]
  -- If `∀ v, load μs v ≤ c`, we are done!
  by_cases hall : ∀ v : V, load μs v ≤ c
  · refine ⟨fun Q => if hQ : Q ∈ F then μs ⟨Q, hQ⟩ else 0, ⟨?_, ?_, ?_⟩, fun v => ?_⟩
    · intro Q hQ; simp only [hQ, ↓reduceDIte]; exact hμs_mem.1 ⟨Q, hQ⟩
    · intro Q hQ; simp [hQ]
    · rw [← Finset.sum_attach F]
      calc ∑ i ∈ F.attach, (if hQ : i.1 ∈ F then μs ⟨i.1, hQ⟩ else 0)
          = ∑ i : ι, μs i := Finset.sum_congr rfl fun i _ => by simp [i.2]
        _ = 1 := hμs_mem.2
    · rw [hsum_attach]; exact hall v
  -- Otherwise `S := {v | c < load μs v}` is nonempty and independent!
  exfalso
  push Not at hall
  rcases hall with ⟨v0, hv0⟩
  let w : V → ℝ := fun v => max (0 : ℝ) (load μs v - c)
  let S : Finset V := Finset.univ.filter (fun v => c < load μs v)
  have hw_nonneg : ∀ v : V, 0 ≤ w v := fun v => le_max_left 0 _
  have hw_pos : 0 < w v0 := lt_max_of_lt_right (by linarith)
  have hS_ind : D.IsIndep S := by
    intro u hu v hv hadj
    have hu_gt : c < load μs u := (Finset.mem_filter.mp hu).2
    have hv_gt : c < load μs v := (Finset.mem_filter.mp hv).2
    have hpair : ∀ i : ι,
        (if u ∈ i.1 then μs i else 0) + (if v ∈ i.1 then μs i else 0) ≤ μs i := by
      intro i
      have hnon : 0 ≤ μs i := hμs_mem.1 i
      by_cases hui : u ∈ i.1
      · have hvi : v ∉ i.1 := fun h => hF_ind i.1 i.2 u hui v h hadj
        simp only [hui, hvi, ↓reduceIte, add_zero, le_refl]
      · by_cases hvi : v ∈ i.1
        · simp only [hui, hvi, ↓reduceIte, zero_add, le_refl]
        · simp only [hui, hvi, ↓reduceIte, add_zero, hnon]
    have hsum_uv : load μs u + load μs v ≤ 1 := by
      calc load μs u + load μs v
          = ∑ i : ι, ((if u ∈ i.1 then μs i else 0) + (if v ∈ i.1 then μs i else 0)) :=
              (Finset.sum_add_distrib).symm
        _ ≤ ∑ i : ι, μs i := Finset.sum_le_sum fun i _ => hpair i
        _ = 1 := hμs_mem.2
    linarith
  obtain ⟨ν_ext, hν_prob, hν_le⟩ := htrace S hS_ind
  let ν : ι → ℝ := fun i => ν_ext i.1
  have hν_mem : ν ∈ Δ := by
    refine ⟨fun i => hν_prob.1 i.1 i.2, ?_⟩
    have hEq : ∑ i : ι, ν i = ∑ Q ∈ F, ν_ext Q := Finset.sum_attach F ν_ext
    rw [hEq, hν_prob.2.2]
  have hν_load : ∀ s ∈ S, load ν s ≤ c := by
    intro s hs
    have hEq : load ν s = ∑ Q ∈ F, (if s ∈ Q then ν_ext Q else 0) :=
      Finset.sum_attach F (fun Q => if s ∈ Q then ν_ext Q else 0)
    rw [hEq]
    exact hν_le s hs
  -- Lower bound the linear decrease `δ := ∑ v, w v * (load μs v - load ν v) ≥ ∑ v, (w v)² > 0`.
  have hterm_ge : ∀ v : V, (w v) ^ 2 ≤ w v * (load μs v - load ν v) := by
    intro v
    by_cases hvS : v ∈ S
    · have hgt : c < load μs v := (Finset.mem_filter.mp hvS).2
      have hw_eq : w v = load μs v - c := max_eq_right (by linarith)
      have hle : load ν v ≤ c := hν_load v hvS
      nlinarith
    · have hle : load μs v ≤ c := by
        have := (Finset.mem_filter.not.mp hvS)
        simp only [Finset.mem_univ, true_and, not_lt] at this
        exact this
      have hw0 : w v = 0 := max_eq_left (by linarith)
      simp [hw0]
  let δ : ℝ := ∑ v : V, w v * (load μs v - load ν v)
  let M : ℝ := ∑ v : V, (load ν v - load μs v) ^ 2
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hδ_pos : 0 < δ := by
    have hsq_pos : 0 < ∑ v : V, (w v) ^ 2 :=
      Finset.sum_pos' (fun v _ => sq_nonneg (w v)) ⟨v0, Finset.mem_univ v0, by positivity⟩
    have hle : ∑ v : V, (w v) ^ 2 ≤ δ := Finset.sum_le_sum fun v _ => hterm_ge v
    linarith
  -- Convex combination `μ_ε = (1 - ε) μs + ε ν ∈ Δ` strictly lowers `obj`!
  let ε : ℝ := min 1 (δ / (M + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left 1 _
  have hε_bound : ε * M ≤ δ := by
    have hle_div : ε ≤ δ / (M + 1) := min_le_right 1 _
    have h1 : ε * (M + 1) ≤ δ := (le_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp hle_div
    nlinarith
  let με : ι → ℝ := fun i => (1 - ε) * μs i + ε * ν i
  have hμε_mem : με ∈ Δ := by
    refine ⟨fun i => ?_, ?_⟩
    · have h1 := hμs_mem.1 i
      have h2 := hν_mem.1 i
      nlinarith
    · calc ∑ i : ι, ((1 - ε) * μs i + ε * ν i)
          = (1 - ε) * ∑ i : ι, μs i + ε * ∑ i : ι, ν i := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 - ε) * 1 + ε * 1 := by rw [hμs_mem.2, hν_mem.2]
        _ = 1 := by ring
  have hload_με : ∀ v : V, load με v = load μs v + ε * (load ν v - load μs v) := by
    intro v
    have hlin : ∀ i : ι,
        (if v ∈ i.1 then (1 - ε) * μs i + ε * ν i else 0) =
        (1 - ε) * (if v ∈ i.1 then μs i else 0) + ε * (if v ∈ i.1 then ν i else 0) := by
      intro i; split_ifs <;> ring
    dsimp only [load, με]
    rw [Finset.sum_congr rfl (fun i _ => hlin i), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hobj_lt : obj με < obj μs := by
    have hsum_le : obj με ≤
        ∑ v : V, ((w v) ^ 2 + 2 * ε * w v * (load ν v - load μs v) +
          ε ^ 2 * (load ν v - load μs v) ^ 2) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hload_με v]
      have hsub : load μs v + ε * (load ν v - load μs v) - c =
          (load μs v - c) + ε * (load ν v - load μs v) := by ring
      rw [hsub]
      calc (max (0 : ℝ) ((load μs v - c) + ε * (load ν v - load μs v))) ^ 2
          ≤ (w v + ε * (load ν v - load μs v)) ^ 2 := max_zero_add_sq_le _ _ _
        _ = (w v) ^ 2 + 2 * ε * w v * (load ν v - load μs v) +
              ε ^ 2 * (load ν v - load μs v) ^ 2 := by ring
    have hexpand : ∑ v : V, ((w v) ^ 2 + 2 * ε * w v * (load ν v - load μs v) +
          ε ^ 2 * (load ν v - load μs v) ^ 2) = obj μs - 2 * ε * δ + ε ^ 2 * M := by
      have hneg : ∑ v : V, 2 * ε * w v * (load ν v - load μs v) = -(2 * ε * δ) := by
        dsimp only [δ]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hneg, ← Finset.mul_sum]
      ring
    rw [hexpand] at hsum_le
    nlinarith
  exact not_lt_of_ge (hμs_min hμε_mem) hobj_lt

/-! ### Deficiency Maximizer, Forward-Optimized Hall Matching & All-`t ≥ 2` Localized Trimming -/

/-- A deficiency maximizer `S` maximizes `|S| - |N(S)|` over all independent sets. -/
def IsDeficiencyMax [Fintype V] (D : Digraph V) (S : Finset V) : Prop :=
  D.IsIndep S ∧ ∀ S' : Finset V, D.IsIndep S' →
    (S'.card : ℤ) - (D.undirNbrsSet S').card ≤ (S.card : ℤ) - (D.undirNbrsSet S).card

lemma exists_deficiency_max [Fintype V] (D : Digraph V) :
    ∃ S : Finset V, D.IsDeficiencyMax S := by
  let inds : Finset (Finset V) := Finset.univ.filter (fun S => D.IsIndep S)
  have hne : inds.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun _ h => False.elim (Finset.notMem_empty _ h)⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ :=
    Finset.exists_max_image inds (fun T => (T.card : ℤ) - (D.undirNbrsSet T).card) hne
  exact ⟨S, (Finset.mem_filter.mp hS_mem).2, fun S' hS' =>
    hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩

lemma deficiency_max_props [Fintype V] {D : Digraph V} {S : Finset V}
    (hS : D.IsDeficiencyMax S) :
    let C := D.undirNbrsSet S
    let H := Finset.univ \ (S ∪ C)
    Disjoint S C ∧
    C.card ≤ S.card ∧
    H.card + C.card + S.card = Fintype.card V ∧
    (∀ I : Finset V, I ⊆ H → D.IsIndep I → 2 * I.card ≤ H.card) := by
  intro C H
  have hdisj : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro s hs hc
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2 hs
  have hC_le_S : C.card ≤ S.card := by
    have h0 := hS.2 ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
    have hemp : D.undirNbrsSet ∅ = ∅ := by
      ext u; simp [undirNbrsSet, undirNbrsOnSet]
    rw [hemp] at h0
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at h0
    change (0 : ℤ) ≤ (S.card : ℤ) - (C.card : ℤ) at h0
    omega
  have hpart : H.card + C.card + S.card = Fintype.card V := by
    have hU : (S ∪ C).card = S.card + C.card := Finset.card_union_of_disjoint hdisj
    have hH : H.card = Fintype.card V - (S ∪ C).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hle : (S ∪ C).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    omega
  refine ⟨hdisj, hC_le_S, hpart, fun I hIH hI_ind => ?_⟩
  have hno_SI : ∀ s ∈ S, ∀ u ∈ I, ¬ D.undirAdj s u := by
    intro s hs u hu hadj
    have huH := Finset.mem_sdiff.mp (hIH hu)
    have hu_notS : u ∉ S := fun h => huH.2 (Finset.mem_union_left C h)
    have huC : u ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notS⟩, ⟨s, hs, hadj⟩⟩
    exact huH.2 (Finset.mem_union_right S huC)
  have hSI_disj : Disjoint S I := by
    rw [Finset.disjoint_left]
    intro s hs hsI
    exact (Finset.mem_sdiff.mp (hIH hsI)).2 (Finset.mem_union_left C hs)
  have hSI_ind : D.IsIndep (S ∪ I) := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huS | huI <;> rcases Finset.mem_union.mp hv with hvS | hvI
    · exact hS.1 u huS v hvS hadj
    · exact hno_SI u huS v hvI (Or.inl hadj)
    · exact hno_SI v hvS u huI (Or.inr hadj)
    · exact hI_ind u huI v hvI hadj
  have hnbr_sub : D.undirNbrsSet (S ∪ I) ⊆ C ∪ (H \ I) := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hu_notSI := (Finset.mem_sdiff.mp hu'.1).2
    have hu_notS : u ∉ S := fun h => hu_notSI (Finset.mem_union_left I h)
    have hu_notI : u ∉ I := fun h => hu_notSI (Finset.mem_union_right S h)
    by_cases huC : u ∈ C
    · exact Finset.mem_union_left _ huC
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hu_notI⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun h => by
        rcases Finset.mem_union.mp h with hS' | hC'
        · exact hu_notS hS'
        · exact huC hC'⟩
  have hnbr_card : (D.undirNbrsSet (S ∪ I)).card ≤ C.card + (H.card - I.card) := by
    have h1 := Finset.card_le_card hnbr_sub
    have h2 := Finset.card_union_le C (H \ I)
    have h3 : (H \ I).card = H.card - I.card := Finset.card_sdiff_of_subset hIH
    omega
  have hmax := hS.2 (S ∪ I) hSI_ind
  rw [Finset.card_union_of_disjoint hSI_disj] at hmax
  change ((S.card + I.card : ℕ) : ℤ) - ((D.undirNbrsSet (S ∪ I)).card : ℤ) ≤
    (S.card : ℤ) - (C.card : ℤ) at hmax
  have hI_le_H : I.card ≤ H.card := Finset.card_le_card hIH
  omega

/-- **Hall-Saturated Forward-Optimized Matching (`Astra #114 §2 (1)`)**:
For any deficiency maximizer `S` with `C = N(S)`, there exists an injection `m : C ↪ S`
matching every `c ∈ C` to an undirected neighbor `m c ∈ S` such that every free vertex
`j ∈ J = S \ m(C)` only sends arcs into `G = {c ∈ C | m c → c}`, thereby giving every
`c ∈ O(J)` at least two distinct incoming arcs from `S` (`j → c` and `m c → c`). -/
theorem exists_optimized_matching [Fintype V] {D : Digraph V} {S : Finset V}
    (hS : D.IsDeficiencyMax S) :
    let C := D.undirNbrsSet S
    ∃ m : V → V,
      Set.InjOn m C ∧
      (∀ c ∈ C, m c ∈ S ∧ D.undirAdj (m c) c) ∧
      (∀ j ∈ S \ C.image m, ∀ c : V, D.adj j c →
        c ∈ C ∧ m c ∈ S ∧ m c ≠ j ∧ D.adj (m c) c) := by
  intro C
  -- Step 1: Verify Hall's condition from `C` into `S` via deficiency maximality.
  let t : {c // c ∈ C} → Finset {s // s ∈ S} := fun c =>
    Finset.univ.filter (fun s => D.undirAdj s.1 c.1)
  have hHall : ∀ X : Finset {c // c ∈ C}, X.card ≤ (X.biUnion t).card := by
    intro X
    let Xv : Finset V := X.image Subtype.val
    let NS : Finset V := (X.biUnion t).image Subtype.val
    have hXv_sub : Xv ⊆ C := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩; exact c.2
    have hNS_sub : NS ⊆ S := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩; exact s.2
    let S' : Finset V := S \ NS
    have hS'_ind : D.IsIndep S' := fun u hu v hv =>
      hS.1 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv)
    have hnbr_sub : D.undirNbrsSet S' ⊆ C \ Xv := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      rcases hu'.2 with ⟨s, hsS', hsu⟩
      have hsS : s ∈ S := (Finset.mem_sdiff.mp hsS').1
      have hsNotNS : s ∉ NS := (Finset.mem_sdiff.mp hsS').2
      have huNotS : u ∉ S := fun huS => by
        rcases hsu with h | h
        · exact hS.1 s hsS u huS h
        · exact hS.1 u huS s hsS h
      have huC : u ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huNotS⟩, ⟨s, hsS, hsu⟩⟩
      refine Finset.mem_sdiff.mpr ⟨huC, fun huXv => hsNotNS ?_⟩
      rcases Finset.mem_image.mp huXv with ⟨c, hcX, hcu⟩
      refine Finset.mem_image.mpr ⟨⟨s, hsS⟩, Finset.mem_biUnion.mpr ⟨c, hcX, ?_⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu.symm ▸ hsu⟩
    have hS'_card : S'.card = S.card - NS.card := Finset.card_sdiff_of_subset hNS_sub
    have hCX_card : (C \ Xv).card = C.card - Xv.card := Finset.card_sdiff_of_subset hXv_sub
    have hnbr_le : (D.undirNbrsSet S').card ≤ C.card - Xv.card := by
      rw [← hCX_card]; exact Finset.card_le_card hnbr_sub
    have hmax : (S'.card : ℤ) - ((D.undirNbrsSet S').card : ℤ) ≤ (S.card : ℤ) - (C.card : ℤ) :=
      hS.2 S' hS'_ind
    have hNS_le : NS.card ≤ S.card := Finset.card_le_card hNS_sub
    have hXv_le : Xv.card ≤ C.card := Finset.card_le_card hXv_sub
    have hXv_eq : Xv.card = X.card := Finset.card_image_of_injective X Subtype.val_injective
    have hNS_eq : NS.card = (X.biUnion t).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    omega
  obtain ⟨m0, hm0_inj, hm0_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  -- Step 2: Maximize forward pairs `G(m) = {c ∈ C | m c → c}` among all saturating matchings.
  let Matchings : Finset ({c // c ∈ C} → {s // s ∈ S}) :=
    Finset.univ.filter (fun f => Function.Injective f ∧ ∀ c, D.undirAdj (f c).1 c.1)
  have hM_ne : Matchings.Nonempty := ⟨m0, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hm0_inj, fun c => (Finset.mem_filter.mp (hm0_mem c)).2⟩⟩
  let score (f : {c // c ∈ C} → {s // s ∈ S}) : ℕ :=
    (Finset.univ.filter (fun c : {c // c ∈ C} => D.adj (f c).1 c.1)).card
  obtain ⟨mf, hmf_mem, hmf_max⟩ := Finset.exists_max_image Matchings score hM_ne
  have hmf_spec := (Finset.mem_filter.mp hmf_mem).2
  let m : V → V := fun v => if hv : v ∈ C then (mf ⟨v, hv⟩).1 else v
  refine ⟨m, ?_, ?_, ?_⟩
  · intro c1 hc1 c2 hc2 heq
    have hc1' : c1 ∈ C := Finset.mem_coe.mp hc1
    have hc2' : c2 ∈ C := Finset.mem_coe.mp hc2
    simp only [m, hc1', hc2', ↓reduceDIte] at heq
    exact congrArg Subtype.val (hmf_spec.1 (Subtype.ext heq))
  · intro c hc
    simp only [m, hc, ↓reduceDIte]
    exact ⟨(mf ⟨c, hc⟩).2, hmf_spec.2 ⟨c, hc⟩⟩
  · intro j hj c hjc
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
    have hjNotImg : j ∉ C.image m := (Finset.mem_sdiff.mp hj).2
    have hcNotS : c ∉ S := fun hcS => hS.1 j hjS c hcS hjc
    have hcC : c ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcNotS⟩, ⟨j, hjS, Or.inl hjc⟩⟩
    have hmcS : m c ∈ S := by simp only [m, hcC, ↓reduceDIte]; exact (mf ⟨c, hcC⟩).2
    have hmc_ne_j : m c ≠ j := fun h => hjNotImg (Finset.mem_image.mpr ⟨c, hcC, h⟩)
    refine ⟨hcC, hmcS, hmc_ne_j, ?_⟩
    by_contra hnot_fwd
    -- Replace `mf ⟨c, hcC⟩` by `⟨j, hjS⟩` to strictly increase `score`!
    let mf' : {x // x ∈ C} → {s // s ∈ S} := fun x => if x = ⟨c, hcC⟩ then ⟨j, hjS⟩ else mf x
    have hmf'_inj : Function.Injective mf' := by
      intro x1 x2 heq
      by_cases h1 : x1 = ⟨c, hcC⟩ <;> by_cases h2 : x2 = ⟨c, hcC⟩
      · exact h1.trans h2.symm
      · exfalso
        simp only [mf', h1, h2, ↓reduceIte] at heq
        exact hjNotImg (Finset.mem_image.mpr ⟨x2.1, x2.2, by
          simp only [m, x2.2, ↓reduceDIte]; exact (congrArg Subtype.val heq).symm⟩)
      · exfalso
        simp only [mf', h1, h2, ↓reduceIte] at heq
        exact hjNotImg (Finset.mem_image.mpr ⟨x1.1, x1.2, by
          simp only [m, x1.2, ↓reduceDIte]; exact congrArg Subtype.val heq⟩)
      · simp only [mf', h1, h2, ↓reduceIte] at heq
        exact hmf_spec.1 heq
    have hmf'_adj : ∀ x : {x // x ∈ C}, D.undirAdj (mf' x).1 x.1 := by
      intro x
      by_cases hx : x = ⟨c, hcC⟩
      · subst hx; simp only [mf', ↓reduceIte]; exact Or.inl hjc
      · simp only [mf', hx, ↓reduceIte]; exact hmf_spec.2 x
    have hmf'_in : mf' ∈ Matchings := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmf'_inj, hmf'_adj⟩
    have hsub : Finset.univ.filter (fun x : {x // x ∈ C} => D.adj (mf x).1 x.1) ⊂
        Finset.univ.filter (fun x : {x // x ∈ C} => D.adj (mf' x).1 x.1) := by
      refine ⟨fun x hx => ?_, fun hsup => ?_⟩
      · have hx_adj : D.adj (mf x).1 x.1 := (Finset.mem_filter.mp hx).2
        have hx_ne : x ≠ ⟨c, hcC⟩ := by
          rintro rfl
          apply hnot_fwd
          simpa only [m, hcC, ↓reduceDIte] using hx_adj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp only [mf', hx_ne, ↓reduceIte]; exact hx_adj⟩
      · have hc_in : ⟨c, hcC⟩ ∈ Finset.univ.filter (fun x : {x // x ∈ C} => D.adj (mf' x).1 x.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [mf', ↓reduceIte]; exact hjc⟩
        have hc_old := (Finset.mem_filter.mp (hsup hc_in)).2
        apply hnot_fwd
        simpa only [m, hcC, ↓reduceDIte] using hc_old
    have hlt : score mf < score mf' := Finset.card_lt_card hsub
    exact absurd (hmf_max mf' hmf'_in) (by omega)

/-- Helper: preserving `I(R) = I(Q)` preserves all outside `k`-step absorption
(`B^k(Q) \ Q ⊆ B^k(R)`) for every `k ≥ 1`. -/
lemma iterClosedIn_sdiff_subset [Fintype V] {D : Digraph V} {R Q : Finset V}
    (hI : D.inNbrsSet R = D.inNbrsSet Q) :
    ∀ k : ℕ, 1 ≤ k → D.iterClosedIn k Q \ Q ⊆ D.iterClosedIn k R := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvB, hvNotQ⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [D.iterClosedIn_one, D.mem_closedIn] at hvB ⊢
      rcases hvB with hvQ | ⟨q, hqQ, hvq⟩
      · exact False.elim (hvNotQ hvQ)
      · have hvIQ : v ∈ D.inNbrsSet Q := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hqQ, hvq⟩⟩
        rw [← hI] at hvIQ
        rcases (Finset.mem_filter.mp hvIQ).2 with ⟨r, hrR, hvr⟩
        exact Or.inr ⟨r, hrR, hvr⟩
    · rw [D.iterClosedIn_succ, D.mem_closedIn] at hvB ⊢
      rcases hvB with hvBk | ⟨w, hwBk, hvw⟩
      · exact Or.inl (ih (by omega) (Finset.mem_sdiff.mpr ⟨hvBk, hvNotQ⟩))
      · by_cases hwQ : w ∈ Q
        · have hvIQ : v ∈ D.inNbrsSet Q := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨w, hwQ, hvw⟩⟩
          rw [← hI] at hvIQ
          rcases (Finset.mem_filter.mp hvIQ).2 with ⟨r, hrR, hvr⟩
          have hr_Bk : r ∈ D.iterClosedIn k R := by
            have hr0 : r ∈ D.iterClosedIn 0 R := by rwa [D.iterClosedIn_zero]
            exact D.iterClosedIn_mono_step (Nat.zero_le k) R hr0
          exact Or.inr ⟨r, hr_Bk, hvr⟩
        · exact Or.inr ⟨w, ih (by omega) (Finset.mem_sdiff.mpr ⟨hwBk, hwQ⟩), hvw⟩

/-- **Generalized All-`t ≥ 2` Localized Trimming Inequality (`Astra #114 (2)` & `Neon #8 (1.11)`)**:
For any deficiency maximizer `S`, optimized matching `m : C ↪ S`, horizon `t ≥ 2`, and
`Q ∈ QK_t(D)`, there exists `P ⊆ Q` with `P ∈ QK_t(D)` satisfying
`|P| + |J_hit| + |L \ B(Q)| + |G ∩ (B^{t-1}(Q) \ B(Q))| ≤ |Q ∩ H| + |S|`. -/
theorem localized_trimming [Fintype V] {D : Digraph V} {S : Finset V}
    (hS : D.IsDeficiencyMax S) {m : V → V}
    (hm_inj : Set.InjOn m (D.undirNbrsSet S))
    (hm_adj : ∀ c ∈ D.undirNbrsSet S, m c ∈ S ∧ D.undirAdj (m c) c)
    {t : ℕ} (ht : 2 ≤ t) {Q : Finset V} (hQ : D.IsQuasiKernel t Q) :
    let C := D.undirNbrsSet S
    let H := Finset.univ \ (S ∪ C)
    let G := C.filter (fun c => D.adj (m c) c)
    let L := C \ G
    let J := S \ C.image m
    let Jhit := J ∩ D.inNbrsSet (D.iterClosedIn (t - 1) Q)
    ∃ P : Finset V, P ⊆ Q ∧ D.IsQuasiKernel t P ∧
      P.card + Jhit.card + (L \ D.closedIn Q).card +
        (G ∩ (D.iterClosedIn (t - 1) Q \ D.closedIn Q)).card ≤
      (Q ∩ H).card + S.card := by
  intro C H G L J Jhit
  have hprops := D.deficiency_max_props hS
  have hdisj_SC : Disjoint S C := hprops.1
  -- Retain `Q \ S`, `X = Q ∩ m(L)`, and an inclusion-minimal `Y ⊆ Q ∩ (S \ m(L))` keeping `I(R) = I(Q)`.
  let X : Finset V := Q ∩ L.image m
  let cand : Finset (Finset V) :=
    (Q ∩ (S \ L.image m)).powerset.filter (fun Y => D.inNbrsSet ((Q \ S) ∪ X ∪ Y) = D.inNbrsSet Q)
  have hcand_ne : cand.Nonempty := by
    refine ⟨Q ∩ (S \ L.image m), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩⟩
    congr 1
    ext v
    simp only [X, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  obtain ⟨Y, hY_mem, hY_min⟩ := Finset.exists_min_image cand Finset.card hcand_ne
  have hY_sub : Y ⊆ Q ∩ (S \ L.image m) := Finset.mem_powerset.mp (Finset.mem_filter.mp hY_mem).1
  let R : Finset V := (Q \ S) ∪ X ∪ Y
  have hI_eq : D.inNbrsSet R = D.inNbrsSet Q := (Finset.mem_filter.mp hY_mem).2
  have hRQ : R ⊆ Q := by
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | hvY
    · rcases Finset.mem_union.mp h1 with hvQS | hvX
      · exact (Finset.mem_sdiff.mp hvQS).1
      · exact (Finset.mem_inter.mp hvX).1
    · exact (Finset.mem_inter.mp (hY_sub hvY)).1
  -- Private predecessor `p(y) ∈ C` for each `y ∈ Y`.
  have hex_priv : ∀ y ∈ Y, ∃ c ∈ C, D.adj c y ∧ c ∉ D.inNbrsSet (R.erase y) := by
    intro y hyY
    have hy_sub : Y.erase y ⊆ Q ∩ (S \ L.image m) := (Finset.erase_subset y Y).trans hY_sub
    have hnot_eq : D.inNbrsSet ((Q \ S) ∪ X ∪ Y.erase y) ≠ D.inNbrsSet Q := by
      intro heq
      have hcard_lt : (Y.erase y).card < Y.card := Finset.card_erase_lt_of_mem hyY
      have hmem : Y.erase y ∈ cand :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hy_sub, heq⟩
      exact absurd (hY_min (Y.erase y) hmem) (by omega)
    have hsub_I : D.inNbrsSet ((Q \ S) ∪ X ∪ Y.erase y) ⊆ D.inNbrsSet R := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨z, hz, huz⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨z, ?_, huz⟩⟩
      rcases Finset.mem_union.mp hz with h1 | hzY
      · exact Finset.mem_union_left Y h1
      · exact Finset.mem_union_right _ (Finset.erase_subset y Y hzY)
    have hEq_er : R.erase y = (Q \ S) ∪ X ∪ Y.erase y := by
      have hy_not_left : y ∉ (Q \ S) ∪ X := by
        have hyS := (Finset.mem_inter.mp (hY_sub hyY)).2
        rcases Finset.mem_sdiff.mp hyS with ⟨hyS', hyNotL⟩
        intro hmem
        rcases Finset.mem_union.mp hmem with hQS | hX
        · exact (Finset.mem_sdiff.mp hQS).2 hyS'
        · exact hyNotL (Finset.mem_inter.mp hX).2
      ext z
      simp only [R, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hzy, h1 | hzY⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hzy, hzY⟩
      · rintro (h1 | ⟨hzy, hzY⟩)
        · exact ⟨fun h => hy_not_left (h ▸ Finset.mem_union.mpr h1), Or.inl h1⟩
        · exact ⟨hzy, Or.inr hzY⟩
    rw [← hEq_er, ← hI_eq] at hnot_eq
    have hex_c : ∃ c ∈ D.inNbrsSet R, c ∉ D.inNbrsSet (R.erase y) := by
      by_contra hnone; push Not at hnone
      exact hnot_eq (Finset.Subset.antisymm (by rw [hEq_er]; exact hsub_I) hnone)
    rcases hex_c with ⟨c, hcIR, hcNotEr⟩
    rcases (Finset.mem_filter.mp hcIR).2 with ⟨z, hzR, hcz⟩
    have hzy : z = y := by
      by_contra hne
      exact hcNotEr (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨z, Finset.mem_erase.mpr ⟨hne, hzR⟩, hcz⟩⟩)
    subst hzy
    have hyS : z ∈ S := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hY_sub hyY)).2).1
    have hcNotS : c ∉ S := fun hcS => hS.1 c hcS z hyS hcz
    have hcC : c ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcNotS⟩, ⟨z, hyS, Or.inr hcz⟩⟩
    exact ⟨c, hcC, hcz, hcNotEr⟩
  choose p hpC hp_adj hp_priv using hex_priv
  -- Bound `|R| ≤ |Q ∩ H| + |C ∩ B(Q)|` via three disjoint subsets of `C ∩ B(Q)`.
  let A1 : Finset V := Q ∩ C
  let A2 : Finset V := L.filter (fun c => m c ∈ X)
  let A3 : Finset V := Y.attach.image (fun y => p y.1 y.2)
  have hA1_sub : A1 ⊆ C ∩ D.closedIn Q := fun c hc =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).2, D.mem_closedIn.mpr (Or.inl (Finset.mem_inter.mp hc).1)⟩
  have hA2_adj : ∀ c ∈ A2, D.adj c (m c) := by
    intro c hc
    have hcL : c ∈ L := (Finset.mem_filter.mp hc).1
    have hcC : c ∈ C := (Finset.mem_sdiff.mp hcL).1
    have hnot_fwd : ¬ D.adj (m c) c := fun h =>
      (Finset.mem_sdiff.mp hcL).2 (Finset.mem_filter.mpr ⟨hcC, h⟩)
    exact (hm_adj c hcC).2.resolve_left hnot_fwd
  have hA2_sub : A2 ⊆ C ∩ D.closedIn Q := by
    intro c hc
    have hcC : c ∈ C := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1
    have hmcQ : m c ∈ Q := (Finset.mem_inter.mp (Finset.mem_filter.mp hc).2).1
    exact Finset.mem_inter.mpr ⟨hcC, D.mem_closedIn.mpr (Or.inr ⟨m c, hmcQ, hA2_adj c hc⟩)⟩
  have hA3_sub : A3 ⊆ C ∩ D.closedIn Q := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨y, hyY⟩, _, rfl⟩
    have hyQ : y ∈ Q := (Finset.mem_inter.mp (hY_sub hyY)).1
    exact Finset.mem_inter.mpr ⟨hpC y hyY, D.mem_closedIn.mpr (Or.inr ⟨y, hyQ, hp_adj y hyY⟩)⟩
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hQ.2.1 c (Finset.mem_inter.mp hc1).1 (m c)
      (Finset.mem_inter.mp (Finset.mem_filter.mp hc2).2).1 (hA2_adj c hc2)
  have hdisj13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc3
    rcases Finset.mem_image.mp hc3 with ⟨⟨y, hyY⟩, _, rfl⟩
    exact hQ.2.1 _ (Finset.mem_inter.mp hc1).1 y (Finset.mem_inter.mp (hY_sub hyY)).1 (hp_adj y hyY)
  have hdisj23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro c hc2 hc3
    rcases Finset.mem_image.mp hc3 with ⟨⟨y, hyY⟩, _, rfl⟩
    have hmcX : m (p y hyY) ∈ X := (Finset.mem_filter.mp hc2).2
    have hmc_ne_y : m (p y hyY) ≠ y := by
      intro heq
      have hyNotL := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hY_sub hyY)).2).2
      exact hyNotL (heq ▸ (Finset.mem_inter.mp hmcX).2)
    exact hp_priv y hyY (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨m (p y hyY), Finset.mem_erase.mpr ⟨hmc_ne_y, Finset.mem_union_left Y (Finset.mem_union_right _ hmcX)⟩,
        hA2_adj _ hc2⟩⟩)
  have hA2_card : A2.card = X.card := by
    have himg : A2.image m = X := by
      ext v
      simp only [Finset.mem_image, A2, X, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨c, ⟨_, hvX⟩, rfl⟩; exact hvX
      · rintro ⟨hvQ, hvImg⟩
        rcases hvImg with ⟨c, hcL, rfl⟩
        exact ⟨c, ⟨hcL, hvQ, ⟨c, hcL, rfl⟩⟩, rfl⟩
    rw [← himg]
    exact (Finset.card_image_of_injOn (hm_inj.mono fun c hc =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).1)).symm
  have hA3_card : A3.card = Y.card := by
    have hinj : Set.InjOn (fun y : {y // y ∈ Y} => p y.1 y.2) Y.attach := by
      intro y1 _ y2 _ heq
      dsimp only at heq
      by_contra hne
      have hne_val : y2.1 ≠ y1.1 := fun h => hne (Subtype.ext h.symm)
      exact hp_priv y1.1 y1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨y2.1, Finset.mem_erase.mpr ⟨hne_val, Finset.mem_union_right _ y2.2⟩,
          heq ▸ hp_adj y2.1 y2.2⟩⟩)
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach]
  have hCB_ge : A1.card + X.card + Y.card ≤ (C ∩ D.closedIn Q).card := by
    have hU : A1 ∪ A2 ∪ A3 ⊆ C ∩ D.closedIn Q :=
      Finset.union_subset (Finset.union_subset hA1_sub hA2_sub) hA3_sub
    have hcard_U : (A1 ∪ A2 ∪ A3).card = A1.card + A2.card + A3.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12]
    rw [← hA2_card, ← hA3_card, ← hcard_U]
    exact Finset.card_le_card hU
  have hR_le : R.card ≤ (Q ∩ H).card + (C ∩ D.closedIn Q).card := by
    have hR_sub : R ⊆ (Q ∩ H) ∪ A1 ∪ X ∪ Y := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | hvY
      · rcases Finset.mem_union.mp h1 with hvQS | hvX
        · rcases Finset.mem_sdiff.mp hvQS with ⟨hvQ, hvNotS⟩
          by_cases hvC : v ∈ C
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hvQ, hvC⟩)))
          · have hvH : v ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => by
              rcases Finset.mem_union.mp h with h1 | h2
              · exact hvNotS h1
              · exact hvC h2⟩
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hvQ, hvH⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvX)
      · exact Finset.mem_union_right _ hvY
    have h1 := Finset.card_le_card hR_sub
    have h2 := Finset.card_union_le ((Q ∩ H) ∪ A1 ∪ X) Y
    have h3 := Finset.card_union_le ((Q ∩ H) ∪ A1) X
    have h4 := Finset.card_union_le (Q ∩ H) A1
    omega
  -- Restore only unabsorbed elements of `Q \ R`: `P := R ∪ (Q \ B^t(R))`.
  let P : Finset V := R ∪ (Q \ D.iterClosedIn t R)
  have hPQ : P ⊆ Q := Finset.union_subset hRQ Finset.sdiff_subset
  have hVQ_sub : Finset.univ \ Q ⊆ D.iterClosedIn t R := by
    have h1 := D.iterClosedIn_sdiff_subset hI_eq t (by omega)
    intro v hv
    refine h1 (Finset.mem_sdiff.mpr ⟨hQ.2.2 (Finset.mem_univ v), (Finset.mem_sdiff.mp hv).2⟩)
  have hP_qk : D.IsQuasiKernel t P := by
    refine ⟨Finset.subset_univ _, fun u hu v hv => hQ.2.1 u (hPQ hu) v (hPQ hv), fun v _ => ?_⟩
    by_cases hvQ : v ∈ Q
    · by_cases hvBR : v ∈ D.iterClosedIn t R
      · exact D.iterClosedIn_mono Finset.subset_union_left t hvBR
      · have hvP : v ∈ P := Finset.mem_union_right R (Finset.mem_sdiff.mpr ⟨hvQ, hvBR⟩)
        have hv0 : v ∈ D.iterClosedIn 0 P := by rwa [D.iterClosedIn_zero]
        exact D.iterClosedIn_mono_step (Nat.zero_le t) P hv0
    · exact D.iterClosedIn_mono Finset.subset_union_left t
        (hVQ_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvQ⟩))
  -- Every `c ∈ C ∩ B^{t-1}(Q)` lies in `B^{t-1}(R)`.
  have hC_Bt1 : ∀ c ∈ C, c ∈ D.iterClosedIn (t - 1) Q → c ∈ D.iterClosedIn (t - 1) R := by
    intro c hcC hcB
    by_cases hcQ : c ∈ Q
    · have hcR : c ∈ R := Finset.mem_union_left Y (Finset.mem_union_left X
        (Finset.mem_sdiff.mpr ⟨hcQ, Finset.disjoint_right.mp hdisj_SC hcC⟩))
      have hc0 : c ∈ D.iterClosedIn 0 R := by rwa [D.iterClosedIn_zero]
      exact D.iterClosedIn_mono_step (Nat.zero_le _) R hc0
    · exact D.iterClosedIn_sdiff_subset hI_eq (t - 1) (by omega)
        (Finset.mem_sdiff.mpr ⟨hcB, hcQ⟩)
  -- Three pairwise disjoint saved subsets of `S` lie outside `Q \ B^t(R)`.
  let E1 : Finset V := L.image m
  let E2 : Finset V := (G ∩ D.iterClosedIn (t - 1) Q).image m
  let E3 : Finset V := Jhit
  have hE1_S : E1 ⊆ S := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨c, hcL, rfl⟩
    exact (hm_adj c (Finset.sdiff_subset hcL)).1
  have hE2_S : E2 ⊆ S := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨c, hcG, rfl⟩
    exact (hm_adj c (Finset.filter_subset _ _ (Finset.mem_inter.mp hcG).1)).1
  have hE3_S : E3 ⊆ S := Finset.inter_subset_left.trans Finset.sdiff_subset
  have hE12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨c1, hc1L, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨c2, hc2G, hEq⟩
    have hc1C : c1 ∈ C := (Finset.mem_sdiff.mp hc1L).1
    have hc2G' : c2 ∈ G := (Finset.mem_inter.mp hc2G).1
    have hc2C : c2 ∈ C := (Finset.mem_filter.mp hc2G').1
    have heq_c : c1 = c2 := hm_inj hc1C hc2C hEq.symm
    subst heq_c
    exact (Finset.mem_sdiff.mp hc1L).2 hc2G'
  have hE13 : Disjoint E1 E3 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs3
    rcases Finset.mem_image.mp hs1 with ⟨c, hcL, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs3).1).2
      (Finset.mem_image_of_mem m (Finset.sdiff_subset hcL))
  have hE23 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]
    intro s hs2 hs3
    rcases Finset.mem_image.mp hs2 with ⟨c, hcG, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hs3).1).2
      (Finset.mem_image_of_mem m (Finset.filter_subset _ _ (Finset.mem_inter.mp hcG).1))
  have hPR_sub : Q \ D.iterClosedIn t R ⊆ S \ (E1 ∪ E2 ∪ E3) := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huQ, huNotBt⟩
    have huS : u ∈ S := by
      by_contra huNotS
      have huR : u ∈ R := Finset.mem_union_left Y (Finset.mem_union_left X
        (Finset.mem_sdiff.mpr ⟨huQ, huNotS⟩))
      have hu0 : u ∈ D.iterClosedIn 0 R := by rwa [D.iterClosedIn_zero]
      exact huNotBt (D.iterClosedIn_mono_step (Nat.zero_le t) R hu0)
    refine Finset.mem_sdiff.mpr ⟨huS, fun huE => ?_⟩
    rcases Finset.mem_union.mp huE with hu12 | hu3
    · rcases Finset.mem_union.mp hu12 with hu1 | hu2
      · have huR : u ∈ R := Finset.mem_union_left Y (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨huQ, hu1⟩))
        have hu0 : u ∈ D.iterClosedIn 0 R := by rwa [D.iterClosedIn_zero]
        exact huNotBt (D.iterClosedIn_mono_step (Nat.zero_le t) R hu0)
      · rcases Finset.mem_image.mp hu2 with ⟨c, hc, rfl⟩
        rcases Finset.mem_inter.mp hc with ⟨hcG, hcBt1⟩
        have hcC : c ∈ C := (Finset.mem_filter.mp hcG).1
        have hmc_c : D.adj (m c) c := (Finset.mem_filter.mp hcG).2
        have hcR : c ∈ D.iterClosedIn (t - 1) R := hC_Bt1 c hcC hcBt1
        have hstep : m c ∈ D.iterClosedIn t R := by
          rw [show t = (t - 1) + 1 by omega, D.iterClosedIn_succ, D.mem_closedIn]
          exact Or.inr ⟨c, hcR, hmc_c⟩
        exact huNotBt hstep
    · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hu3).2).2 with ⟨c, hcBt1, huc⟩
      have hcNotS : c ∉ S := fun hcS => hS.1 u huS c hcS huc
      have hcC : c ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcNotS⟩, ⟨u, huS, Or.inl huc⟩⟩
      have hcR : c ∈ D.iterClosedIn (t - 1) R := hC_Bt1 c hcC hcBt1
      have hstep : u ∈ D.iterClosedIn t R := by
        rw [show t = (t - 1) + 1 by omega, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨c, hcR, huc⟩
      exact huNotBt hstep
  have hE1_card : E1.card = L.card :=
    Finset.card_image_of_injOn (hm_inj.mono Finset.sdiff_subset)
  have hE2_card : E2.card = (G ∩ D.iterClosedIn (t - 1) Q).card :=
    Finset.card_image_of_injOn (hm_inj.mono fun c hc =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp hc).1).1)
  have hE_union_card : (E1 ∪ E2 ∪ E3).card = E1.card + E2.card + E3.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hE13, hE23⟩),
      Finset.card_union_of_disjoint hE12]
  have hE_sub_S : E1 ∪ E2 ∪ E3 ⊆ S := Finset.union_subset (Finset.union_subset hE1_S hE2_S) hE3_S
  have hPR_card : (Q \ D.iterClosedIn t R).card + L.card +
      (G ∩ D.iterClosedIn (t - 1) Q).card + Jhit.card ≤ S.card := by
    have h1 := Finset.card_le_card hPR_sub
    rw [Finset.card_sdiff_of_subset hE_sub_S, hE_union_card, hE1_card, hE2_card] at h1
    have h2 : E1.card + E2.card + E3.card ≤ S.card := by
      rw [← hE_union_card]; exact Finset.card_le_card hE_sub_S
    rw [hE1_card, hE2_card] at h2
    dsimp only [E3] at h1 h2
    omega
  -- Partition identities on `C = L ⊔ G` and `B(Q) ⊆ B^{t-1}(Q)`.
  have hCB_split : (C ∩ D.closedIn Q).card = (L ∩ D.closedIn Q).card + (G ∩ D.closedIn Q).card := by
    have hEq : C ∩ D.closedIn Q = (L ∩ D.closedIn Q) ∪ (G ∩ D.closedIn Q) := by
      ext c; simp only [L, G, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [hEq, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc1).1).2 (Finset.mem_inter.mp hc2).1
  have hL_split : (L ∩ D.closedIn Q).card + (L \ D.closedIn Q).card = L.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun c hc1 hc2 =>
      (Finset.mem_sdiff.mp hc2).2 (Finset.mem_inter.mp hc1).2)]
    congr 1
    ext c; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hB1_sub_Bt1 : D.closedIn Q ⊆ D.iterClosedIn (t - 1) Q := by
    rw [← D.iterClosedIn_one]
    exact D.iterClosedIn_mono_step (by omega) Q
  have hG_split : (G ∩ D.closedIn Q).card +
      (G ∩ (D.iterClosedIn (t - 1) Q \ D.closedIn Q)).card =
      (G ∩ D.iterClosedIn (t - 1) Q).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext c
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hcG, hcB⟩ | ⟨hcG, hcBt, _⟩)
        · exact ⟨hcG, hB1_sub_Bt1 hcB⟩
        · exact ⟨hcG, hcBt⟩
      · rintro ⟨hcG, hcBt⟩
        by_cases hcB : c ∈ D.closedIn Q
        · exact Or.inl ⟨hcG, hcB⟩
        · exact Or.inr ⟨hcG, hcBt, hcB⟩
    · rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc2).2).2 (Finset.mem_inter.mp hc1).2
  have hP_card : P.card ≤ R.card + (Q \ D.iterClosedIn t R).card := Finset.card_union_le _ _
  refine ⟨P, hPQ, hP_qk, ?_⟩
  omega

/-! ## Section 6: Flagship `ES-QK` & `NL => ES-QK` Corollaries (`Astra #114` & `Neon #8 Thm 2.3`) -/

/-- **Unconditional Higher-Horizon Independent-Set Avoidance (`Neon #8 Thm 2.3(a1)`)**:
For every `t ≥ 3`, every finite sink-free digraph `D` (arbitrary degrees, digons allowed),
and every independent set `S`, there exists a `t`-QK `Q` completely disjoint from `S`. -/
theorem exists_qk_ge_three_disjoint_indep [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) (S : Finset V) (hS : D.IsIndep S) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ Disjoint Q S := by
  let T : Finset V := D.outNbrsSet S
  have hdisj_ST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs hT
    rcases (Finset.mem_filter.mp hT).2 with ⟨s', hs', hadj⟩
    exact hS s' hs' s hs hadj
  have hS_in_IT : S ⊆ D.inNbrsSet T := by
    intro s hs
    obtain ⟨u, hsu⟩ := hsf s
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨s, hs, hsu⟩⟩, hsu⟩⟩
  obtain ⟨R, hR_sub, hR_ind, hR_abs⟩ := D.exists_quasiKernelOn_two (Finset.univ \ D.closedIn T)
  obtain ⟨K, hK_sub, hK_ind, hK_abs⟩ := D.exists_quasiKernelOn_two (T \ D.inNbrsSet R)
  have hK_T : K ⊆ T := hK_sub.trans Finset.sdiff_subset
  let Q : Finset V := K ∪ R
  have hQ_ind : D.IsIndep Q := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huK | huR <;> rcases Finset.mem_union.mp hv with hvK | hvR
    · exact hK_ind u huK v hvK hadj
    · exact (Finset.mem_sdiff.mp (hK_sub huK)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨v, hvR, hadj⟩⟩)
    · exact (Finset.mem_sdiff.mp (hR_sub huR)).2
        (D.mem_closedIn.mpr (Or.inr ⟨v, hK_T hvK, hadj⟩))
    · exact hR_ind u huR v hvR hadj
  have hQ_disj : Disjoint Q S := by
    rw [Finset.disjoint_left]
    intro u huQ huS
    rcases Finset.mem_union.mp huQ with huK | huR
    · exact Finset.disjoint_left.mp hdisj_ST huS (hK_T huK)
    · have huIT := hS_in_IT huS
      rcases (Finset.mem_filter.mp huIT).2 with ⟨x, hxT, hux⟩
      exact (Finset.mem_sdiff.mp (hR_sub huR)).2 (D.mem_closedIn.mpr (Or.inr ⟨x, hxT, hux⟩))
  have hT_B2 : T ⊆ D.iterClosedIn 2 Q := by
    intro x hxT
    by_cases hxIR : x ∈ D.inNbrsSet R
    · rcases (Finset.mem_filter.mp hxIR).2 with ⟨r, hrR, hxr⟩
      have hx1 : x ∈ D.iterClosedIn 1 Q := by
        rw [D.iterClosedIn_one, D.mem_closedIn]
        exact Or.inr ⟨r, Finset.mem_union_right K hrR, hxr⟩
      exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q hx1
    · exact D.iterClosedInOn_mono (Finset.subset_univ _) Finset.subset_union_left 2
        (hK_abs (Finset.mem_sdiff.mpr ⟨hxT, hxIR⟩))
  have hQ_qk3 : D.IsQuasiKernel 3 Q := by
    refine ⟨Finset.subset_univ _, hQ_ind, fun v _ => ?_⟩
    by_cases hvB : v ∈ D.closedIn T
    · rcases D.mem_closedIn.mp hvB with hvT | ⟨x, hxT, hvx⟩
      · exact D.iterClosedIn_mono_step (by omega : 2 ≤ 3) Q (hT_B2 hvT)
      · change v ∈ D.iterClosedIn 3 Q
        rw [show (3 : ℕ) = 2 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨x, hT_B2 hxT, hvx⟩
    · have hv2 : v ∈ D.iterClosedIn 2 Q :=
        D.iterClosedInOn_mono (Finset.subset_univ _) Finset.subset_union_right 2
          (hR_abs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩))
      exact D.iterClosedIn_mono_step (by omega : 2 ≤ 3) Q hv2
  exact ⟨Q, D.isQuasiKernel_mono_step ht hQ_qk3, hQ_disj⟩

/-- **Unconditional Higher-Horizon `ES-QK` Cardinality Bound with Deficiency Slack (`Neon #8 (2.2)`)**:
For every `t ≥ 3` and every finite sink-free digraph `D` (digons allowed),
`2 * q_t(D) + def(D) ≤ n`. -/
theorem higher_horizon_es_qk_card_def [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧
      ∀ S : Finset V, D.IsIndep S →
        2 * Q.card + (S.card - (D.undirNbrsSet S).card) ≤ Fintype.card V := by
  obtain ⟨S, hS⟩ := D.exists_deficiency_max
  let C := D.undirNbrsSet S
  let H := Finset.univ \ (S ∪ C)
  have hprops := D.deficiency_max_props hS
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
  -- Choose minimal `Y ⊆ Q ∩ S` preserving `I((Q \ S) ∪ Y) = I(Q)`.
  let cand : Finset (Finset V) :=
    (Q ∩ S).powerset.filter (fun Y => D.inNbrsSet ((Q \ S) ∪ Y) = D.inNbrsSet Q)
  have hcand_ne : cand.Nonempty := by
    refine ⟨Q ∩ S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩⟩
    congr 1; exact Finset.sdiff_union_inter Q S
  obtain ⟨Y, hY_mem, hY_min⟩ := Finset.exists_min_image cand Finset.card hcand_ne
  have hY_sub : Y ⊆ Q ∩ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hY_mem).1
  let R : Finset V := (Q \ S) ∪ Y
  have hI_eq : D.inNbrsSet R = D.inNbrsSet Q := (Finset.mem_filter.mp hY_mem).2
  have hRQ : R ⊆ Q := Finset.union_subset Finset.sdiff_subset (hY_sub.trans Finset.inter_subset_left)
  -- Private predecessor `p(y) ∈ C \ Q` for each `y ∈ Y`.
  have hex_priv : ∀ y ∈ Y, ∃ c ∈ C, D.adj c y ∧ c ∉ D.inNbrsSet (R.erase y) := by
    intro y hyY
    have hy_not_QS : y ∉ Q \ S := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (hY_sub hyY)).2
    have hEq_er : R.erase y = (Q \ S) ∪ Y.erase y := by
      ext z; simp only [R, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hzy, h1 | h2⟩; exact Or.inl h1; exact Or.inr ⟨hzy, h2⟩
      · rintro (h1 | ⟨hzy, h2⟩)
        · exact ⟨fun h => hy_not_QS (h ▸ h1), Or.inl h1⟩
        · exact ⟨hzy, Or.inr h2⟩
    have hnot_eq : D.inNbrsSet (R.erase y) ≠ D.inNbrsSet R := by
      intro heq
      rw [hEq_er, hI_eq] at heq
      have hmem : Y.erase y ∈ cand := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset y Y).trans hY_sub), heq⟩
      exact absurd (hY_min (Y.erase y) hmem) (by have := Finset.card_erase_lt_of_mem hyY; omega)
    have hsub : D.inNbrsSet (R.erase y) ⊆ D.inNbrsSet R := fun u hu => by
      rcases (Finset.mem_filter.mp hu).2 with ⟨z, hz, huz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨z, Finset.erase_subset y R hz, huz⟩⟩
    have hex_c : ∃ c ∈ D.inNbrsSet R, c ∉ D.inNbrsSet (R.erase y) := by
      by_contra hnone; push Not at hnone
      exact hnot_eq (Finset.Subset.antisymm hsub hnone)
    rcases hex_c with ⟨c, hcIR, hcNotEr⟩
    rcases (Finset.mem_filter.mp hcIR).2 with ⟨z, hzR, hcz⟩
    have hzy : z = y := by
      by_contra hne
      exact hcNotEr (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨z, Finset.mem_erase.mpr ⟨hne, hzR⟩, hcz⟩⟩)
    subst hzy
    have hyS : z ∈ S := (Finset.mem_inter.mp (hY_sub hyY)).2
    have hcNotS : c ∉ S := fun hcS => hS.1 c hcS z hyS hcz
    exact ⟨c, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcNotS⟩, ⟨z, hyS, Or.inr hcz⟩⟩, hcz, hcNotEr⟩
  choose p hpC hp_adj hp_priv using hex_priv
  have hp_inj : Set.InjOn (fun y : {y // y ∈ Y} => p y.1 y.2) Y.attach := by
    intro y1 _ y2 _ heq
    dsimp only at heq
    by_contra hne
    have hne_val : y2.1 ≠ y1.1 := fun h => hne (Subtype.ext h.symm)
    exact hp_priv y1.1 y1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨y2.1, Finset.mem_erase.mpr ⟨hne_val, Finset.mem_union_right _ y2.2⟩,
        heq ▸ hp_adj y2.1 y2.2⟩⟩)
  have hdisj_QC : Disjoint (Q ∩ C) (Y.attach.image (fun y => p y.1 y.2)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc2 with ⟨⟨y, hyY⟩, _, rfl⟩
    exact hQ.2.1 _ (Finset.mem_inter.mp hc1).1 y (Finset.mem_inter.mp (hY_sub hyY)).1 (hp_adj y hyY)
  have hCY_le : (Q ∩ C).card + Y.card ≤ C.card := by
    have hU : (Q ∩ C) ∪ Y.attach.image (fun y => p y.1 y.2) ⊆ C :=
      Finset.union_subset Finset.inter_subset_right
        (fun c hc => by rcases Finset.mem_image.mp hc with ⟨⟨y, hyY⟩, _, rfl⟩; exact hpC y hyY)
    have h1 := Finset.card_le_card hU
    rw [Finset.card_union_of_disjoint hdisj_QC, Finset.card_image_of_injOn hp_inj, Finset.card_attach] at h1
    exact h1
  have hR_le : R.card ≤ (Q ∩ H).card + C.card := by
    have hsub : R ⊆ (Q ∩ H) ∪ (Q ∩ C) ∪ Y := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvQS | hvY
      · rcases Finset.mem_sdiff.mp hvQS with ⟨hvQ, hvNotS⟩
        by_cases hvC : v ∈ C
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvQ, hvC⟩))
        · have hvH : v ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · exact hvNotS h1
            · exact hvC h2⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvQ, hvH⟩))
      · exact Finset.mem_union_right _ hvY
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((Q ∩ H) ∪ (Q ∩ C)) Y
    have h3 := Finset.card_union_le (Q ∩ H) (Q ∩ C)
    omega
  -- `R` is already a 3-QK with zero add-backs!
  have hR_qk3 : D.IsQuasiKernel 3 R := by
    refine ⟨Finset.subset_univ _, fun u hu v hv => hQ.2.1 u (hRQ hu) v (hRQ hv), fun v _ => ?_⟩
    have hVQ : ∀ w, w ∉ Q → w ∈ D.iterClosedIn 2 R := fun w hw =>
      D.iterClosedIn_sdiff_subset hI_eq 2 (by omega)
        (Finset.mem_sdiff.mpr ⟨hQ.2.2 (Finset.mem_univ w), hw⟩)
    by_cases hvQ : v ∈ Q
    · obtain ⟨w, hvw⟩ := hsf v
      have hwNotQ : w ∉ Q := fun hwQ => hQ.2.1 v hvQ w hwQ hvw
      change v ∈ D.iterClosedIn 3 R
      rw [show (3 : ℕ) = 2 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
      exact Or.inr ⟨w, hVQ w hwNotQ, hvw⟩
    · exact D.iterClosedIn_mono_step (by omega : 2 ≤ 3) R (hVQ v hvQ)
  refine ⟨R, D.isQuasiKernel_mono_step ht hR_qk3, fun S' hS' => ?_⟩
  have hQH_half : 2 * (Q ∩ H).card ≤ H.card :=
    hprops.2.2.2 (Q ∩ H) Finset.inter_subset_right
      (fun u hu v hv => hQ.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
  have hdef_le : (S'.card : ℤ) - ((D.undirNbrsSet S').card : ℤ) ≤ (S.card : ℤ) - (C.card : ℤ) :=
    hS.2 S' hS'
  have hpart : H.card + C.card + S.card = Fintype.card V := hprops.2.2.1
  have hC_le_S : C.card ≤ S.card := hprops.2.1
  omega

/-- **Unconditional Higher-Horizon `ES-QK` Half-Cardinality (`Neon #8 Thm 2.3(a1)`)**:
For every `t ≥ 3` and every finite sink-free digraph `D`, `q_t(D) ≤ n / 2`. -/
theorem higher_horizon_es_qk_card [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨Q, hQ, hdef⟩ := D.higher_horizon_es_qk_card_def ht hsf
  have h0 := hdef ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
  exact ⟨Q, hQ, by omega⟩

/-- **Unconditional Higher-Horizon Weighted `ES-QK` (`v_{QK, t}(D) ≤ 1/2`, `∀ t ≥ 3`)**:
For every `t ≥ 3` and every finite sink-free digraph `D`, there is a probability distribution
over `t`-QKs assigning marginal load `≤ 1/2` to every vertex. -/
theorem higher_horizon_es_qk_weighted [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t)
    (hsf : D.IsSinkFree) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset t) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset t, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := by
  refine D.indep_support_principle (D.qkFinset t) (D.qkFinset_nonempty (by omega))
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) le_rfl (fun S hS => ?_)
  obtain ⟨Q0, hQ0, hdisj⟩ := D.exists_qk_ge_three_disjoint_indep ht hsf S hS
  have hQ0_mem : Q0 ∈ D.qkFinset t := D.mem_qkFinset.mpr hQ0
  refine ⟨fun Q => if Q = Q0 then 1 else 0, ⟨fun Q _ => by dsimp only; split_ifs <;> norm_num,
    fun Q hQ => by simp [show Q ≠ Q0 from fun h => hQ (h ▸ hQ0_mem)],
    by rw [Finset.sum_ite_eq' (D.qkFinset t) Q0 (fun _ => (1 : ℝ))]; simp [hQ0_mem]⟩,
    fun s hs => ?_⟩
  have hsNotQ0 : s ∉ Q0 := Finset.disjoint_right.mp hdisj hs
  have hzero : ∑ Q ∈ D.qkFinset t, (if s ∈ Q then (if Q = Q0 then (1 : ℝ) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    by_cases hQQ0 : Q = Q0
    · subst hQQ0; simp [hsNotQ0]
    · simp [hQQ0]
  rw [hzero]
  norm_num

/-- **Unconditional Higher-Horizon Full Coverage (`γ_{cov, t}(D) = 1`, `∀ t ≥ 3`)**:
Every `2`-QK of `D` is a `t`-QK covering all of `V` within `t - 1` steps. -/
theorem higher_horizon_es_qk_full_coverage [Fintype V] (D : Digraph V) {t : ℕ} (ht : 3 ≤ t) :
    ∃ Q : Finset V, D.IsQuasiKernel t Q ∧ D.iterClosedIn (t - 1) Q = Finset.univ := by
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
  refine ⟨Q, D.isQuasiKernel_mono_step (by omega) hQ, ?_⟩
  exact Finset.Subset.antisymm (Finset.subset_univ _)
    (hQ.2.2.trans (D.iterClosedIn_mono_step (by omega : 2 ≤ t - 1) Q))

/-- **All-`Δ⁻` `2`-Slot-Burning Cardinality Bound (`Neon #8 Thm 2.3(a2) (2.3)`)**:
For every finite sink-free digraph `D` (digons allowed, unbounded outdegree) with
`Δ⁻(D) ≤ Δ` (`Δ ≥ 4`), setting `k := Δ - 2 ≥ 2`, there exists a classical 2-QK `P` with
`k (k + 3) |P| ≤ (k² + k - 1) n`. -/
theorem two_slot_burning_es_qk_card [Fintype V] (D : Digraph V) {Δ : ℕ} (hΔ4 : 4 ≤ Δ)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ Δ) :
    let k := Δ - 2
    ∃ P : Finset V, D.IsQuasiKernel 2 P ∧
      k * (k + 3) * P.card ≤ (k ^ 2 + k - 1) * Fintype.card V := by
  intro k
  have hk2 : 2 ≤ k := by omega
  obtain ⟨S, hS⟩ := D.exists_deficiency_max
  let C := D.undirNbrsSet S
  let H := Finset.univ \ (S ∪ C)
  have hprops := D.deficiency_max_props hS
  obtain ⟨m, hm_inj, hm_adj, hm_two⟩ := D.exists_optimized_matching hS
  let G := C.filter (fun c => D.adj (m c) c)
  let J := S \ C.image m
  have hC_img_sub : C.image m ⊆ S := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨c, hcC, rfl⟩; exact (hm_adj c hcC).1
  have hS_eq : S.card = C.card + J.card := by
    have h1 : J.card = S.card - (C.image m).card := Finset.card_sdiff_of_subset hC_img_sub
    have h2 : (C.image m).card = C.card := Finset.card_image_of_injOn hm_inj
    have h3 : C.card ≤ S.card := hprops.2.1
    omega
  -- Every `c ∈ T := O(J)` burns 2 incoming slots in `S` (`j → c` and `m c → c`), leaving `≤ k` inside `T`.
  let T : Finset V := D.outNbrsSet J
  have hT_sub_C : T ⊆ C := by
    intro c hc
    rcases (Finset.mem_filter.mp hc).2 with ⟨j, hjJ, hjc⟩
    exact (hm_two j hjJ c hjc).1
  have hT_inDeg : ∀ c ∈ T, D.asym.inDegOn T c ≤ k := by
    intro c hcT
    rcases (Finset.mem_filter.mp hcT).2 with ⟨j, hjJ, hjc⟩
    obtain ⟨hcC, hmcS, hmc_ne_j, hmc_c⟩ := hm_two j hjJ c hjc
    have hjS : j ∈ S := (Finset.mem_sdiff.mp hjJ).1
    have hsub : D.asym.inNbrsOn T c ∪ {j, m c} ⊆ D.inNbrs c := by
      intro u hu
      rcases Finset.mem_union.mp hu with huT | hu2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.asym.mem_inNbrsOn.mp huT).2.1⟩
      · rcases Finset.mem_insert.mp hu2 with rfl | hu1
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hjc⟩
        · rw [Finset.mem_singleton.mp hu1]
          exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hmc_c⟩
    have hdisj : Disjoint (D.asym.inNbrsOn T c) {j, m c} := by
      rw [Finset.disjoint_left]
      intro u huT hu2
      have huC : u ∈ C := hT_sub_C (D.asym.mem_inNbrsOn.mp huT).1
      rcases Finset.mem_insert.mp hu2 with rfl | hu1
      · exact Finset.disjoint_left.mp hprops.1 hjS huC
      · rw [Finset.mem_singleton.mp hu1] at huC
        exact Finset.disjoint_left.mp hprops.1 hmcS huC
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hmc_ne_j.symm] at hcard
    have hΔc : (D.inNbrs c).card ≤ Δ := hΔ c
    unfold inDegOn
    omega
  -- Partition `T` into `k` kernel-perfect sets via Theorem 2.1!
  obtain ⟨col, hkp⟩ := D.kp_partition_of_inDegOn_le T k hk2 hT_inDeg
  let Jpart (i : Fin k) : Finset V :=
    J.filter (fun j => ∃ c ∈ T.filter (fun u => col u = i), D.adj j c)
  have hJ_cover : J.card ≤ ∑ i : Fin k, (Jpart i).card := by
    calc J.card ≤ (Finset.univ.biUnion Jpart).card := by
          refine Finset.card_le_card fun j hjJ => ?_
          obtain ⟨c, hjc⟩ := hsf j
          have hcT : c ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨j, hjJ, hjc⟩⟩
          exact Finset.mem_biUnion.mpr ⟨col c, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hjJ, ⟨c, Finset.mem_filter.mpr ⟨hcT, rfl⟩, hjc⟩⟩⟩
      _ ≤ ∑ i : Fin k, (Jpart i).card := Finset.card_biUnion_le
  -- Pigeonhole: some color class `i0` serves at least `|J| / k` demands (`k * |Jpart i0| ≥ |J|`).
  have hex_i0 : ∃ i0 : Fin k, J.card ≤ k * (Jpart i0).card := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ i : Fin k, k * (Jpart i).card < ∑ _i : Fin k, J.card := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i _ => hnone i)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    have : k * J.card ≤ k * ∑ i : Fin k, (Jpart i).card := Nat.mul_le_mul_left k hJ_cover
    omega
  rcases hex_i0 with ⟨i0, hi0⟩
  -- Apply Target Lemma to the kernel-perfect part `T_i0`, then Localized Trimming!
  obtain ⟨Q, hQ, hTi0_cov, _⟩ := D.target_lemma (T.filter (fun u => col u = i0)) (hkp i0)
  obtain ⟨P, _, hP_qk, htrim⟩ := D.localized_trimming hS hm_inj hm_adj (t := 2) le_rfl hQ
  have hJpart_sub : Jpart i0 ⊆ J ∩ D.inNbrsSet (D.iterClosedIn 1 Q) := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨c, hcT, hjc⟩
    refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨c, ?_, hjc⟩⟩⟩
    rw [D.iterClosedIn_one]
    exact hTi0_cov hcT
  have hJhit_ge : (Jpart i0).card ≤ (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card :=
    Finset.card_le_card hJpart_sub
  have hQH_half : 2 * (Q ∩ H).card ≤ H.card :=
    hprops.2.2.2 (Q ∩ H) Finset.inter_subset_right
      (fun u hu v hv => hQ.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
  -- Double-count arcs from `J` into `C`: each `c ∈ C` with a `J`-arc has `m c ∉ J` as one slot,
  -- leaving `≤ Δ - 1 = k + 1` incoming slots from `J`, hence `|J| ≤ (k + 1) |C|`.
  have hJ_le_kC : J.card ≤ (k + 1) * C.card := by
    have hsum_out : J.card ≤ ∑ j ∈ J, (C.filter (fun c => D.adj j c)).card := by
      calc J.card = ∑ _j ∈ J, 1 := by simp
        _ ≤ ∑ j ∈ J, (C.filter (fun c => D.adj j c)).card := by
            refine Finset.sum_le_sum fun j hjJ => ?_
            obtain ⟨c, hjc⟩ := hsf j
            exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨(hm_two j hjJ c hjc).1, hjc⟩⟩
    have hswap : ∑ j ∈ J, (C.filter (fun c => D.adj j c)).card =
        ∑ c ∈ C, (J.filter (fun j => D.adj j c)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hsum_in : ∑ c ∈ C, (J.filter (fun j => D.adj j c)).card ≤ ∑ _c ∈ C, (k + 1) := by
      refine Finset.sum_le_sum fun c hcC => ?_
      by_cases hne : (J.filter (fun j => D.adj j c)).Nonempty
      · rcases hne with ⟨j0, hj0⟩
        have hmc_c : D.adj (m c) c :=
          (hm_two j0 (Finset.mem_filter.mp hj0).1 c (Finset.mem_filter.mp hj0).2).2.2.2
        have hmc_notJ : m c ∉ J := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem m hcC)
        have hsub : insert (m c) (J.filter (fun j => D.adj j c)) ⊆ D.inNbrs c := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huJ
          · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hmc_c⟩
          · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huJ).2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun h => hmc_notJ (Finset.mem_filter.mp h).1)] at hcard
        have hΔc : (D.inNbrs c).card ≤ Δ := hΔ c
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]; omega
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_in
    omega
  -- Exact algebraic finish via `n = H + 2C + J`!
  refine ⟨P, hP_qk, ?_⟩
  have hP_2k : 2 * k * P.card ≤ k * H.card + 2 * k * C.card + (2 * k - 2) * J.card := by
    have htrim' : P.card + (Jpart i0).card ≤ (Q ∩ H).card + S.card := by
      change P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card + _ + _ ≤
        (Q ∩ H).card + S.card at htrim
      omega
    have h1 : 2 * k * P.card + 2 * k * (Jpart i0).card ≤
        2 * k * (Q ∩ H).card + 2 * k * S.card := by nlinarith
    have h2 : 2 * k * (Q ∩ H).card ≤ k * H.card := by nlinarith
    have h3 : 2 * J.card ≤ 2 * k * (Jpart i0).card := by nlinarith
    have h4 : 2 * k * S.card = 2 * k * C.card + 2 * k * J.card := by rw [hS_eq]; ring
    have h5 : (2 * k - 2) * J.card + 2 * J.card = 2 * k * J.card := by
      have : 2 * k - 2 + 2 = 2 * k := by omega
      calc (2 * k - 2) * J.card + 2 * J.card = (2 * k - 2 + 2) * J.card := by ring
        _ = 2 * k * J.card := by rw [this]
    omega
  have hn_eq : Fintype.card V = H.card + 2 * C.card + J.card := by
    have hpart : H.card + C.card + S.card = Fintype.card V := hprops.2.2.1
    omega
  -- Clean exact integer factorization:
  -- `2k((k² + k - 1)n) - k(k + 3)(kH + 2kC + (2k - 2)J) = k(k - 2)((k + 1)H + 2((k + 1)C - J)) ≥ 0`.
  let kz : ℤ := k
  let hz : ℤ := H.card
  let cz : ℤ := C.card
  let jz : ℤ := J.card
  let pz : ℤ := P.card
  let nz : ℤ := Fintype.card V
  have h1z : 2 * kz * pz ≤ kz * hz + 2 * kz * cz + (2 * kz - 2) * jz := by
    have hcast : ((2 * k * P.card : ℕ) : ℤ) ≤
        ((k * H.card + 2 * k * C.card + (2 * k - 2) * J.card : ℕ) : ℤ) := by
      exact_mod_cast hP_2k
    have hsub2 : ((2 * k - 2 : ℕ) : ℤ) = 2 * kz - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; rfl
    push_cast [hsub2] at hcast
    simpa only [kz, hz, cz, jz, pz] using hcast
  have h2z : jz ≤ (kz + 1) * cz := by
    have := (Int.ofNat_le.mpr hJ_le_kC)
    push_cast at this
    simpa only [kz, cz, jz] using this
  have h3z : nz = hz + 2 * cz + jz := by
    have := congrArg (Nat.cast (R := ℤ)) hn_eq
    push_cast at this
    simpa only [nz, hz, cz, jz] using this
  have hkz2 : (2 : ℤ) ≤ kz := Int.ofNat_le.mpr hk2
  have hhz0 : (0 : ℤ) ≤ hz := Nat.cast_nonneg _
  have hnonneg : 0 ≤ kz * (kz - 2) * ((kz + 1) * hz + 2 * ((kz + 1) * cz - jz)) :=
    mul_nonneg (mul_nonneg (by omega) (by omega))
      (add_nonneg (mul_nonneg (by omega) hhz0) (by linarith))
  have hmul_z : 2 * kz * (kz * (kz + 3) * pz) ≤ 2 * kz * ((kz ^ 2 + kz - 1) * nz) := by
    have hstep : kz * (kz + 3) * (2 * kz * pz) ≤
        kz * (kz + 3) * (kz * hz + 2 * kz * cz + (2 * kz - 2) * jz) :=
      mul_le_mul_of_nonneg_left h1z (mul_nonneg (by omega) (by omega))
    have hfac : 2 * kz * ((kz ^ 2 + kz - 1) * nz) -
        kz * (kz + 3) * (kz * hz + 2 * kz * cz + (2 * kz - 2) * jz) =
        kz * (kz - 2) * ((kz + 1) * hz + 2 * ((kz + 1) * cz - jz)) := by
      rw [h3z]; ring
    have heq_lhs : 2 * kz * (kz * (kz + 3) * pz) = kz * (kz + 3) * (2 * kz * pz) := by ring
    linarith
  have hgoal_z : kz * (kz + 3) * pz ≤ (kz ^ 2 + kz - 1) * nz :=
    le_of_mul_le_mul_left hmul_z (by omega : (0 : ℤ) < 2 * kz)
  refine Int.ofNat_le.mp ?_
  have hk_sq : 1 ≤ k ^ 2 + k := by nlinarith
  have hsub1 : ((k ^ 2 + k - 1 : ℕ) : ℤ) = kz ^ 2 + kz - 1 := by
    rw [Nat.cast_sub hk_sq]; push_cast; rfl
  push_cast [hsub1]
  simpa only [kz, pz, nz] using hgoal_z

/-- **`Astra #114` Headline #1 (`deltaIn_le_four_es_qk`)**:
Every finite sink-free digraph `D` (digons allowed, unbounded outdegree!) with `Δ⁻(D) ≤ 4`
admits a classical 2-step quasi-kernel `Q` of size `|Q| ≤ n / 2`. -/
theorem deltaIn_le_four_es_qk [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    (hΔ : ∀ v : V, D.inDeg v ≤ 4) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨Q, hQ, hcard⟩ := D.two_slot_burning_es_qk_card (Δ := 4) le_rfl hsf hΔ
  exact ⟨Q, hQ, by omega⟩

/-- **All-`Δ⁻` `1`-Slot-Burning Weighted Membership Bound (`Neon #8 Thm 2.3(a2) (2.4)`)**:
For every finite sink-free digraph `D` (digons allowed, unbounded outdegree) with
`Δ⁻(D) ≤ Δ` (`Δ ≥ 3`), there exists a probability distribution over classical 2-QKs
assigning marginal load `≤ 1 - 1 / (Δ - 1)` to every vertex. -/
theorem one_slot_burning_es_qk_weighted [Fintype V] (D : Digraph V) {Δ : ℕ} (hΔ3 : 3 ≤ Δ)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ Δ) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 - 1 / ((Δ : ℝ) - 1) := by
  let k : ℕ := Δ - 1
  have hk2 : 2 ≤ k := by omega
  have hk_cast : (k : ℝ) = (Δ : ℝ) - 1 := by
    have : 1 ≤ Δ := by omega
    simp only [k, Nat.cast_sub this, Nat.cast_one]
  have hc_ge : (1 : ℝ) / 2 ≤ 1 - 1 / ((Δ : ℝ) - 1) := by
    rw [← hk_cast]
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hdiv : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_r
    linarith
  refine D.indep_support_principle (D.qkFinset 2) (D.qkFinset_nonempty le_rfl)
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) hc_ge (fun S hS => ?_)
  -- Pick one out-neighbor per `s ∈ S`; its image `T` burns 1 incoming slot in `S`, leaving `≤ k = Δ - 1`!
  choose ex hex using hsf
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs hT
    rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  have hT_inDeg : ∀ y ∈ T, D.asym.inDegOn T y ≤ k := by
    intro y hyT
    rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
    have hsub : insert s (D.asym.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with hus | huT
      · rw [hus]; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex s⟩
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.asym.mem_inNbrsOn.mp huT).2.1⟩
    have hs_not : s ∉ D.asym.inNbrsOn T (ex s) := fun h =>
      Finset.disjoint_left.mp hdisj_ST hsS (D.asym.mem_inNbrsOn.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs_not] at hcard
    have hΔy : (D.inNbrs (ex s)).card ≤ Δ := hΔ (ex s)
    unfold inDegOn
    omega
  obtain ⟨col, hkp⟩ := D.kp_partition_of_inDegOn_le T k hk2 hT_inDeg
  have hex_Q : ∀ i : Fin k, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
      Disjoint Q (D.inNbrsSet (T.filter (fun u => col u = i)) \ T.filter (fun u => col u = i)) := by
    intro i
    obtain ⟨Q, hQ, _, hdisj⟩ := D.target_lemma (T.filter (fun u => col u = i)) (hkp i)
    exact ⟨Q, hQ, hdisj⟩
  choose Qk hQk_qk hQk_disj using hex_Q
  -- Push uniform law on `Fin k` forward along `i ↦ Qk i`.
  let μ : Finset V → ℝ := fun Q =>
    ((Finset.univ.filter (fun i : Fin k => Qk i = Q)).card : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hμ_prob : IsProbDist (D.qkFinset 2) μ := by
    refine ⟨fun Q _ => by positivity, fun Q hQ => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun i : Fin k => Qk i = Q) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro heq; exact hQ (D.mem_qkFinset.mpr (heq ▸ hQk_qk i))
      simp [μ, hemp]
    · have hsum_cards : ∑ Q ∈ D.qkFinset 2, (Finset.univ.filter (fun i : Fin k => Qk i = Q)).card =
          k := by
        have hpart : (D.qkFinset 2).biUnion (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) =
            Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨Qk i, D.mem_qkFinset.mpr (hQk_qk i), rfl⟩
        have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2))
            (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) := by
          intro Q1 _ Q2 _ hne
          exact Finset.disjoint_left.mpr fun i h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_fin]
      calc ∑ Q ∈ D.qkFinset 2, μ Q
          = (∑ Q ∈ D.qkFinset 2, ((Finset.univ.filter (fun i : Fin k => Qk i = Q)).card : ℝ)) /
              (k : ℝ) := by rw [← Finset.sum_div]
        _ = ((∑ Q ∈ D.qkFinset 2, (Finset.univ.filter (fun i : Fin k => Qk i = Q)).card : ℕ) : ℝ) /
              (k : ℝ) := by rw [← Nat.cast_sum]
        _ = (k : ℝ) / (k : ℝ) := by rw [hsum_cards]
        _ = 1 := div_self (ne_of_gt hk_pos)
  refine ⟨μ, hμ_prob, fun s hsS => ?_⟩
  -- For `i0 = col (ex s)`, `s ∉ Qk i0`, so `s` appears in at most `k - 1` of the `k` QKs!
  have hs_not_Qi0 : s ∉ Qk (col (ex s)) := by
    have hmem_T : ex s ∈ T.filter (fun u => col u = col (ex s)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ex hsS, rfl⟩
    have hs_in_diff : s ∈ D.inNbrsSet (T.filter (fun u => col u = col (ex s))) \
        T.filter (fun u => col u = col (ex s)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hmem_T, hex s⟩⟩,
        fun h => Finset.disjoint_left.mp hdisj_ST hsS (Finset.mem_filter.mp h).1⟩
    exact Finset.disjoint_right.mp (hQk_disj (col (ex s))) hs_in_diff
  have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then μ Q else 0) =
      ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) / (k : ℝ) := by
    have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
        (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) =
        Finset.univ.filter (fun i : Fin k => s ∈ Qk i) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨Q, ⟨_, hsQ⟩, rfl⟩; exact hsQ
      · intro hsQ; exact ⟨Qk i, ⟨D.mem_qkFinset.mpr (hQk_qk i), hsQ⟩, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)))
        (fun Q => Finset.univ.filter (fun i : Fin k => Qk i = Q)) := by
      intro Q1 _ Q2 _ hne
      exact Finset.disjoint_left.mpr fun i h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1
    have hcard := (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hpart)
    rw [← Nat.cast_sum]
    exact_mod_cast hcard
  have hcard_le : (Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card ≤ k - 1 := by
    have hsub : Finset.univ.filter (fun i : Fin k => s ∈ Qk i) ⊆ Finset.univ.erase (col (ex s)) := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨fun h => hs_not_Qi0 (h ▸ (Finset.mem_filter.mp hi).2),
        Finset.mem_univ i⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  rw [hload_eq, ← hk_cast]
  have hcast : ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) ≤ (k : ℝ) - 1 := by
    have h1 : 1 ≤ k := by omega
    have h2 : ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rwa [Nat.cast_sub h1, Nat.cast_one] at h2
  calc ((Finset.univ.filter (fun i : Fin k => s ∈ Qk i)).card : ℝ) / (k : ℝ)
      ≤ ((k : ℝ) - 1) / (k : ℝ) := div_le_div_of_nonneg_right hcast (le_of_lt hk_pos)
    _ = 1 - 1 / (k : ℝ) := by rw [sub_div, div_self (ne_of_gt hk_pos)]

/-- **`Astra #114` Headline #2 (`deltaIn_le_three_es_qk_weighted`)**:
Every finite sink-free digraph `D` (digons allowed, unbounded outdegree!) with `Δ⁻(D) ≤ 3`
satisfies weighted `v_QK(D) ≤ 1/2`. -/
theorem deltaIn_le_three_es_qk_weighted [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    (hΔ : ∀ v : V, D.inDeg v ≤ 3) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := by
  obtain ⟨μ, hprob, hload⟩ := D.one_slot_burning_es_qk_weighted (Δ := 3) le_rfl hsf hΔ
  refine ⟨μ, hprob, fun v => ?_⟩
  have hv := hload v
  norm_num at hv
  exact hv

/-! ### Fractional Acyclic Covers & The `NL => ES-QK` Bridges (`Neon #8 Thm 2.3(b)`) -/

/-- A digraph `H` admits a fractional acyclic cover of total weight `≤ θ` (`θ > 0`),
i.e. `vec_chi_f(H) ≤ θ`. -/
def HasFracAcyclicCover [Fintype V] (H : Digraph V) (θ : ℝ) : Prop :=
  0 < θ ∧ ∃ x : Finset V → ℝ,
    (∀ U : Finset V, 0 ≤ x U) ∧
    (∀ U : Finset V, 0 < x U → H.IsAcyclic U) ∧
    (∑ U : Finset V, x U ≤ θ) ∧
    (∀ v : V, 1 ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U)

/-- Every integral acyclic `k`-coloring (`k ≥ 1`) gives a fractional acyclic cover of weight `k`. -/
theorem hasFracAcyclicCover_of_isAcyclicColoring [Fintype V] {H : Digraph V} {k : ℕ}
    (hk : 1 ≤ k) {c : V → Fin k} (hc : H.IsAcyclicColoring k c) :
    H.HasFracAcyclicCover (k : ℝ) := by
  let cls (i : Fin k) : Finset V := Finset.univ.filter (fun v => c v = i)
  let x : Finset V → ℝ := fun U =>
    ((Finset.univ.filter (fun i : Fin k => cls i = U)).card : ℝ)
  refine ⟨by exact_mod_cast (by omega : 0 < k), x, fun U => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro U hpos
    have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin k => cls i = U)).card := by
      dsimp only [x] at hpos
      exact_mod_cast hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
    rw [← (Finset.mem_filter.mp hi).2]
    exact hc i
  · have hsum : ∑ U : Finset V, (Finset.univ.filter (fun i : Fin k => cls i = U)).card = k := by
      have hpart : (Finset.univ : Finset (Finset V)).biUnion
          (fun U => Finset.univ.filter (fun i : Fin k => cls i = U)) = Finset.univ := by
        ext i; simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset V)))
          (fun U => Finset.univ.filter (fun i : Fin k => cls i = U)) := by
        intro U1 _ U2 _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    have hcast : ∑ U : Finset V, x U = (k : ℝ) := by
      dsimp only [x]
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    exact le_of_eq hcast
  · intro v
    have hmem : cls (c v) ∈ Finset.univ.filter (fun U : Finset V => v ∈ U) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    have hge1 : (1 : ℝ) ≤ x (cls (c v)) := by
      have h1 : 1 ≤ (Finset.univ.filter (fun i : Fin k => cls i = cls (c v))).card :=
        Finset.card_pos.mpr ⟨c v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      dsimp only [x]
      exact_mod_cast h1
    exact hge1.trans (Finset.single_le_sum (fun U _ => (Nat.cast_nonneg _ : 0 ≤ x U)) hmem)

/-- **`NL => ES-QK` Coverage Distribution Bridge (`Neon #8 Thm 2.3(b)`)**:
If `D.asym` has a fractional acyclic cover of weight `≤ θ`, then there exists a probability
distribution `μ` over classical 2-QKs covering every vertex in `B(Q)` with probability `≥ 1/θ`
(so `γ_{cov, 2}(D) ≥ 1 / vec_chi_f(D_asym)`). -/
theorem nl_to_es_qk_coverage_dist [Fintype V] (D : Digraph V) {θ : ℝ}
    (hcov : D.asym.HasFracAcyclicCover θ) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, 1 / θ ≤ ∑ Q ∈ D.qkFinset 2, (if v ∈ D.closedIn Q then μ Q else 0) := by
  by_cases hV : Nonempty V
  · rcases hcov with ⟨hθ, x, hx_nonneg, hx_acyc, hx_sum, hx_cov⟩
    rcases hV with ⟨v0⟩
    have hS_pos : 0 < ∑ U : Finset V, x U := by
      have h1 : (1 : ℝ) ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v0 ∈ U), x U := hx_cov v0
      have h2 : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v0 ∈ U), x U ≤
          ∑ U : Finset V, x U :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun U _ _ => hx_nonneg U)
      linarith
    have hex_Q : ∀ U : Finset V, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
        (0 < x U → U ⊆ D.closedIn Q) := by
      intro U
      by_cases hpos : 0 < x U
      · obtain ⟨Q, hQ, hUcov, _⟩ := D.target_lemma U (D.Richardson_asym_dag_kp U (hx_acyc U hpos))
        exact ⟨Q, hQ, fun _ => hUcov⟩
      · obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
        exact ⟨Q, hQ, fun h => False.elim (hpos h)⟩
    choose Qof hQof_qk hQof_cov using hex_Q
    let tot : ℝ := ∑ U : Finset V, x U
    let μ : Finset V → ℝ := fun Q =>
      (∑ U ∈ Finset.univ.filter (fun U : Finset V => Qof U = Q), x U) / tot
    have hμ_prob : IsProbDist (D.qkFinset 2) μ := by
      refine ⟨fun Q _ => div_nonneg (Finset.sum_nonneg fun U _ => hx_nonneg U) (le_of_lt hS_pos),
        fun Q hQ => ?_, ?_⟩
      · have hemp : Finset.univ.filter (fun U : Finset V => Qof U = Q) = ∅ := by
          ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro heq; exact hQ (D.mem_qkFinset.mpr (heq ▸ hQof_qk U))
        simp [μ, hemp]
      · have hpart : (D.qkFinset 2).biUnion
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) = Finset.univ := by
          ext U
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨Qof U, D.mem_qkFinset.mpr (hQof_qk U), rfl⟩
        have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2))
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
          intro Q1 _ Q2 _ hne
          exact Finset.disjoint_left.mpr fun U h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
        exact div_self (ne_of_gt hS_pos)
    refine ⟨μ, hμ_prob, fun v => ?_⟩
    have hcov_eq : ∑ Q ∈ D.qkFinset 2, (if v ∈ D.closedIn Q then μ Q else 0) =
        (∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U) / tot := by
      have hpart : ((D.qkFinset 2).filter (fun Q => v ∈ D.closedIn Q)).biUnion
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) =
          Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)) := by
        ext U
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨Q, ⟨_, hvQ⟩, rfl⟩; exact hvQ
        · intro hvQ; exact ⟨Qof U, ⟨D.mem_qkFinset.mpr (hQof_qk U), hvQ⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => v ∈ D.closedIn Q)))
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
        intro Q1 _ Q2 _ hne
        exact Finset.disjoint_left.mpr fun U h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
    rw [hcov_eq]
    have hnum_ge : (1 : ℝ) ≤
        ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U := by
      have hsub : Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U) ⊆
          Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)) := by
        intro U hU
        rcases (Finset.mem_filter.mp hU).2 with ⟨hvU, hxpos⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ U, hQof_cov U hxpos hvU⟩
      have heq_pos : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U), x U := by
        symm
        refine Finset.sum_subset (fun U hU => Finset.mem_filter.mpr
          ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2.1⟩) (fun U hU hnot => ?_)
        have hvU := (Finset.mem_filter.mp hU).2
        have hle0 : x U ≤ 0 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hvU, lt_of_not_ge hgt⟩)
        exact le_antisymm hle0 (hx_nonneg U)
      calc (1 : ℝ) ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U := hx_cov v
        _ = ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U ∧ 0 < x U), x U := heq_pos
        _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => hx_nonneg U)
    calc 1 / θ ≤ 1 / tot := one_div_le_one_div_of_le hS_pos hx_sum
      _ ≤ (∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ D.closedIn (Qof U)), x U) / tot :=
          div_le_div_of_nonneg_right hnum_ge (le_of_lt hS_pos)
  · obtain ⟨Q0, hQ0⟩ := D.exists_quasiKernelOn_two Finset.univ
    have hQ0_mem : Q0 ∈ D.qkFinset 2 := D.mem_qkFinset.mpr hQ0
    refine ⟨fun Q => if Q = Q0 then 1 else 0,
      ⟨fun _ _ => by dsimp only; split_ifs <;> norm_num,
        fun Q hQ => by simp [show Q ≠ Q0 from fun h => hQ (h ▸ hQ0_mem)],
        by rw [Finset.sum_ite_eq' (D.qkFinset 2) Q0 (fun _ => (1 : ℝ))]; simp [hQ0_mem]⟩,
      fun v => False.elim (hV ⟨v⟩)⟩

/-- **`NL => ES-QK` Weighted Coverage Bridge (`Neon #8 Thm 2.3(b)`)**:
If `D.asym` admits a fractional acyclic cover of total weight `≤ θ`, then for EVERY
nonnegative vertex weight `f ≥ 0`, there exists a classical 2-QK `Q` with
`∑ v, f v ≤ θ * ∑ v ∈ B(Q), f v`. -/
theorem nl_to_es_qk_coverage_bridge [Fintype V] (D : Digraph V) {θ : ℝ}
    (hcov : D.asym.HasFracAcyclicCover θ) (f : V → ℝ) (hf : ∀ v : V, 0 ≤ f v) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v : V, f v ≤ θ * ∑ v ∈ D.closedIn Q, f v := by
  obtain ⟨μ, hμ_prob, hμ_cov⟩ := D.nl_to_es_qk_coverage_dist hcov
  have hθ : 0 < θ := hcov.1
  have havg : ∑ v : V, f v ≤
      ∑ Q ∈ D.qkFinset 2, μ Q * (θ * ∑ v ∈ D.closedIn Q, f v) := by
    have h1 : ∑ v : V, f v = ∑ v : V, f v * (θ * (1 / θ)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_one_div_cancel (ne_of_gt hθ), mul_one]
    rw [h1]
    calc ∑ v : V, f v * (θ * (1 / θ))
        ≤ ∑ v : V, f v * (θ * ∑ Q ∈ D.qkFinset 2, (if v ∈ D.closedIn Q then μ Q else 0)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hμ_cov v) (le_of_lt hθ)) (hf v)
      _ = ∑ v : V, ∑ Q ∈ D.qkFinset 2,
            (if v ∈ D.closedIn Q then μ Q * (θ * f v) else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> ring
      _ = ∑ Q ∈ D.qkFinset 2, ∑ v : V,
            (if v ∈ D.closedIn Q then μ Q * (θ * f v) else 0) := Finset.sum_comm
      _ = ∑ Q ∈ D.qkFinset 2, μ Q * (θ * ∑ v ∈ D.closedIn Q, f v) := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [← Finset.sum_filter, show Finset.univ.filter (fun v => v ∈ D.closedIn Q) =
            D.closedIn Q by ext v; simp, Finset.mul_sum, Finset.mul_sum]
  by_contra hnone
  push Not at hnone
  have hlt : ∑ Q ∈ D.qkFinset 2, μ Q * (θ * ∑ v ∈ D.closedIn Q, f v) <
      ∑ Q ∈ D.qkFinset 2, μ Q * (∑ v : V, f v) := by
    have hex_pos : ∃ Q ∈ D.qkFinset 2, 0 < μ Q := by
      by_contra hzero
      push Not at hzero
      have h0 : ∑ Q ∈ D.qkFinset 2, μ Q = 0 :=
        Finset.sum_eq_zero fun Q hQ => le_antisymm (hzero Q hQ) (hμ_prob.1 Q hQ)
      linarith [hμ_prob.2.2]
    rcases hex_pos with ⟨Q0, hQ0, hμ0⟩
    refine Finset.sum_lt_sum (fun Q hQ => ?_) ⟨Q0, hQ0, ?_⟩
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone Q (D.mem_qkFinset.mp hQ))) (hμ_prob.1 Q hQ)
    · exact mul_lt_mul_of_pos_left (hnone Q0 (D.mem_qkFinset.mp hQ0)) hμ0
  rw [← Finset.sum_mul, hμ_prob.2.2, one_mul] at hlt
  linarith

/-- **`NL => ES-QK` Weighted Membership Bridge (`Neon #8 Thm 2.3(b)`)**:
If `D` is sink-free and `D.asym` has a fractional acyclic cover of weight `≤ θ`, then
`v_{QK, 2}(D) ≤ max (1/2) (1 - 1/θ)`. -/
theorem nl_to_es_qk_membership_bridge [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    {θ : ℝ} (hcov : D.asym.HasFracAcyclicCover θ) :
    ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ max (1 / 2) (1 - 1 / θ) := by
  refine D.indep_support_principle (D.qkFinset 2) (D.qkFinset_nonempty le_rfl)
    (fun Q hQ => (D.mem_qkFinset.mp hQ).2.1) (le_max_left _ _) (fun S hS => ?_)
  by_cases hV : Nonempty V
  · rcases hcov with ⟨hθ, x, hx_nonneg, hx_acyc, hx_sum, hx_cov⟩
    rcases hV with ⟨v0⟩
    have hS_pos : 0 < ∑ U : Finset V, x U := by
      have h1 := hx_cov v0
      have h2 : ∑ U ∈ Finset.univ.filter (fun U : Finset V => v0 ∈ U), x U ≤
          ∑ U : Finset V, x U :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun U _ _ => hx_nonneg U)
      linarith
    choose ex hex using hsf
    let T : Finset V := S.image ex
    have hdisj_ST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro s hs hT
      rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
      exact hS s' hs' s hs (heq ▸ hex s')
    have hex_Q : ∀ U : Finset V, ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
        (0 < x U → Disjoint Q (D.inNbrsSet (U ∩ T) \ (U ∩ T))) := by
      intro U
      by_cases hpos : 0 < x U
      · obtain ⟨Q, hQ, _, hdisj⟩ :=
          D.target_lemma (U ∩ T) (D.Richardson_asym_dag_kp (U ∩ T)
            ((hx_acyc U hpos).mono Finset.inter_subset_left))
        exact ⟨Q, hQ, fun _ => hdisj⟩
      · obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn_two Finset.univ
        exact ⟨Q, hQ, fun h => False.elim (hpos h)⟩
    choose Qof hQof_qk hQof_disj using hex_Q
    let tot : ℝ := ∑ U : Finset V, x U
    let ν : Finset V → ℝ := fun Q =>
      (∑ U ∈ Finset.univ.filter (fun U : Finset V => Qof U = Q), x U) / tot
    have hν_prob : IsProbDist (D.qkFinset 2) ν := by
      refine ⟨fun Q _ => div_nonneg (Finset.sum_nonneg fun U _ => hx_nonneg U) (le_of_lt hS_pos),
        fun Q hQ => ?_, ?_⟩
      · have hemp : Finset.univ.filter (fun U : Finset V => Qof U = Q) = ∅ := by
          ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro heq; exact hQ (D.mem_qkFinset.mpr (heq ▸ hQof_qk U))
        simp [ν, hemp]
      · have hpart : (D.qkFinset 2).biUnion
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) = Finset.univ := by
          ext U
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨Qof U, D.mem_qkFinset.mpr (hQof_qk U), rfl⟩
        have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset 2))
            (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
          intro Q1 _ Q2 _ hne
          exact Finset.disjoint_left.mpr fun U h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
        exact div_self (ne_of_gt hS_pos)
    refine ⟨ν, hν_prob, fun s hsS => ?_⟩
    have hload_eq : ∑ Q ∈ D.qkFinset 2, (if s ∈ Q then ν Q else 0) =
        (∑ U ∈ Finset.univ.filter (fun U : Finset V => s ∈ Qof U), x U) / tot := by
      have hpart : ((D.qkFinset 2).filter (fun Q => s ∈ Q)).biUnion
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) =
          Finset.univ.filter (fun U : Finset V => s ∈ Qof U) := by
        ext U
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨Q, ⟨_, hsQ⟩, rfl⟩; exact hsQ
        · intro hsQ; exact ⟨Qof U, ⟨D.mem_qkFinset.mpr (hQof_qk U), hsQ⟩, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑((D.qkFinset 2).filter (fun Q => s ∈ Q)))
          (fun Q => Finset.univ.filter (fun U : Finset V => Qof U = Q)) := by
        intro Q1 _ Q2 _ hne
        exact Finset.disjoint_left.mpr fun U h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_biUnion hdisj, hpart]
    -- Every `U` with `ex s ∈ U` and `0 < x U` avoids `s` (`s ∉ Qof U`).
    have hdisj_omit : Disjoint (Finset.univ.filter (fun U : Finset V => s ∈ Qof U))
        (Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U)) := by
      rw [Finset.disjoint_left]
      intro U h1 h2
      have hsQ : s ∈ Qof U := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp h2).2 with ⟨hexU, hxpos⟩
      have hex_UT : ex s ∈ U ∩ T := Finset.mem_inter.mpr ⟨hexU, Finset.mem_image_of_mem ex hsS⟩
      have hs_in : s ∈ D.inNbrsSet (U ∩ T) \ (U ∩ T) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨ex s, hex_UT, hex s⟩⟩,
          fun h => Finset.disjoint_left.mp hdisj_ST hsS (Finset.mem_inter.mp h).2⟩
      exact Finset.disjoint_left.mp (hQof_disj U hxpos) hsQ hs_in
    have hsum_le : ∑ U ∈ Finset.univ.filter (fun U : Finset V => s ∈ Qof U), x U +
        ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U), x U ≤ tot := by
      rw [← Finset.sum_union hdisj_omit]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun U _ _ => hx_nonneg U)
    have homit_ge : (1 : ℝ) ≤
        ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U), x U := by
      have heq : ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U), x U =
          ∑ U ∈ Finset.univ.filter (fun U : Finset V => ex s ∈ U ∧ 0 < x U), x U := by
        symm
        refine Finset.sum_subset (fun U hU => Finset.mem_filter.mpr
          ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2.1⟩) (fun U hU hnot => ?_)
        have hle0 : x U ≤ 0 := by
          by_contra hgt
          exact hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2, lt_of_not_ge hgt⟩)
        exact le_antisymm hle0 (hx_nonneg U)
      rw [← heq]; exact hx_cov (ex s)
    rw [hload_eq]
    have h1 : (∑ U ∈ Finset.univ.filter (fun U : Finset V => s ∈ Qof U), x U) / tot ≤
        (tot - 1) / tot := div_le_div_of_nonneg_right (by linarith) (le_of_lt hS_pos)
    have h2 : (tot - 1) / tot = 1 - 1 / tot := by rw [sub_div, div_self (ne_of_gt hS_pos)]
    have h3 : 1 / θ ≤ 1 / tot := one_div_le_one_div_of_le hS_pos hx_sum
    have h4 : 1 - 1 / tot ≤ 1 - 1 / θ := by linarith
    exact (h1.trans (by rw [h2]; exact h4)).trans (le_max_right _ _)
  · obtain ⟨Q0, hQ0⟩ := D.exists_quasiKernelOn_two Finset.univ
    have hQ0_mem : Q0 ∈ D.qkFinset 2 := D.mem_qkFinset.mpr hQ0
    refine ⟨fun Q => if Q = Q0 then 1 else 0,
      ⟨fun _ _ => by dsimp only; split_ifs <;> norm_num,
        fun Q hQ => by simp [show Q ≠ Q0 from fun h => hQ (h ▸ hQ0_mem)],
        by rw [Finset.sum_ite_eq' (D.qkFinset 2) Q0 (fun _ => (1 : ℝ))]; simp [hQ0_mem]⟩,
      fun s => False.elim (hV ⟨s⟩)⟩

/-- **Flagship `NL => ES-QK` Unification (`Neon #8 Thm 2.3(b)`)**:
Whenever `vec_chi_f(D_asym) ≤ 2` (in particular whenever Neumann-Lara's `vec_chi(D) ≤ 2` holds!),
ALL THREE Erdős–Székely half-bounds hold simultaneously on `D`:
1. Cardinality: `∃ Q ∈ QK₂(D), 2 |Q| ≤ n`,
2. Weighted membership: `v_{QK, 2}(D) ≤ 1/2`,
3. Weighted coverage: `∀ f ≥ 0, ∃ Q ∈ QK₂(D), f(V) ≤ 2 f(B(Q))`. -/
theorem nl_le_two_implies_es_qk [Fintype V] (D : Digraph V) (hsf : D.IsSinkFree)
    {θ : ℝ} (hcov : D.asym.HasFracAcyclicCover θ) (hθ2 : θ ≤ 2) :
    (∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V) ∧
    (∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2) ∧
    (∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v : V, f v ≤ 2 * ∑ v ∈ D.closedIn Q, f v) := by
  -- (3) Weighted coverage with factor 2:
  have hpart3 : ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ ∑ v : V, f v ≤ 2 * ∑ v ∈ D.closedIn Q, f v := by
    intro f hf
    obtain ⟨Q, hQ, hle⟩ := D.nl_to_es_qk_coverage_bridge hcov f hf
    have hsum_nonneg : 0 ≤ ∑ v ∈ D.closedIn Q, f v := Finset.sum_nonneg fun v _ => hf v
    exact ⟨Q, hQ, hle.trans (mul_le_mul_of_nonneg_right hθ2 hsum_nonneg)⟩
  -- (2) Weighted membership ≤ 1/2:
  have hpart2 : ∃ μ : Finset V → ℝ, IsProbDist (D.qkFinset 2) μ ∧
      ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := by
    obtain ⟨μ, hprob, hload⟩ := D.nl_to_es_qk_membership_bridge hsf hcov
    have hmax_eq : max ((1 : ℝ) / 2) (1 - 1 / θ) = 1 / 2 := by
      refine max_eq_left ?_
      have hdiv : (1 : ℝ) / 2 ≤ 1 / θ := one_div_le_one_div_of_le hcov.1 hθ2
      linarith
    exact ⟨μ, hprob, fun v => hmax_eq ▸ hload v⟩
  -- (1) Cardinality `q₂ ≤ n / 2` via `hpart3` + `localized_trimming`:
  have hpart1 : ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
    obtain ⟨S, hS⟩ := D.exists_deficiency_max
    let C := D.undirNbrsSet S
    let H := Finset.univ \ (S ∪ C)
    have hprops := D.deficiency_max_props hS
    obtain ⟨m, hm_inj, hm_adj, _⟩ := D.exists_optimized_matching hS
    let J := S \ C.image m
    have hC_img_sub : C.image m ⊆ S := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨c, hcC, rfl⟩; exact (hm_adj c hcC).1
    have hS_eq : S.card = C.card + J.card := by
      have h1 : J.card = S.card - (C.image m).card := Finset.card_sdiff_of_subset hC_img_sub
      have h2 : (C.image m).card = C.card := Finset.card_image_of_injOn hm_inj
      have h3 : C.card ≤ S.card := hprops.2.1
      omega
    choose ex hex using hsf
    let f : V → ℝ := fun v => ((J.filter (fun j => ex j = v)).card : ℝ)
    obtain ⟨Q, hQ, hQcov⟩ := hpart3 f (fun _ => Nat.cast_nonneg _)
    have hsum_f : ∑ v : V, f v = (J.card : ℝ) := by
      have hpart : (Finset.univ : Finset V).biUnion (fun v => J.filter (fun j => ex j = v)) = J := by
        ext j; simp
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset V))
          (fun v => J.filter (fun j => ex j = v)) := by
        intro v1 _ v2 _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      dsimp only [f]
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hpart)
    have hsum_BQ : ∑ v ∈ D.closedIn Q, f v ≤
        ((J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (↑(D.closedIn Q))
          (fun v => J.filter (fun j => ex j = v)) := by
        intro v1 _ v2 _ hne
        exact Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsub : (D.closedIn Q).biUnion (fun v => J.filter (fun j => ex j = v)) ⊆
          J ∩ D.inNbrsSet (D.iterClosedIn 1 Q) := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨v, hvB, hjv⟩
        refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjv).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨v, ?_, ?_⟩⟩⟩
        · rw [D.iterClosedIn_one]; exact hvB
        · rw [← (Finset.mem_filter.mp hjv).2]; exact hex j
      dsimp only [f]
      have hnat : ∑ v ∈ D.closedIn Q, (J.filter (fun j => ex j = v)).card ≤
          (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card := by
        rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    have hJ_le : J.card ≤ 2 * (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card := by
      have hr : (J.card : ℝ) ≤ 2 * ((J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card : ℝ) := by
        linarith
      exact_mod_cast hr
    obtain ⟨P, _, hP_qk, htrim⟩ := D.localized_trimming hS hm_inj hm_adj (t := 2) le_rfl hQ
    have htrim' : P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card ≤
        (Q ∩ H).card + S.card := by
      change P.card + (J ∩ D.inNbrsSet (D.iterClosedIn 1 Q)).card + _ + _ ≤
        (Q ∩ H).card + S.card at htrim
      omega
    have hQH_half : 2 * (Q ∩ H).card ≤ H.card :=
      hprops.2.2.2 (Q ∩ H) Finset.inter_subset_right
        (fun u hu v hv => hQ.2.1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1)
    have hpart_n : H.card + C.card + S.card = Fintype.card V := hprops.2.2.1
    exact ⟨P, hP_qk, by omega⟩
  exact ⟨hpart1, hpart2, hpart3⟩

end Digraph
end DATG.Core.HoleRotation
