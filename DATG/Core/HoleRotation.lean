import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# DATG.Core.HoleRotation — Directed Acyclic Coloring, Hole-Rotation & Localized Trimming

Pure, maximum-generality directed coloring, kernel, hole-rotation, and trimming engine for
Directed Arithmetic Tensor Geometry (DATG) — zero target-specific corollaries:

1. **Foundations**: Loopless finite digraphs (digons allowed), asymmetric arc subgraphs,
   acyclic subsets and colorings, Richardson's kernel-perfectness theorem for asymmetric
   DAGs, Chvátal–Lovász existence of quasi-kernels, and the Target Lemma.
2. **Universal Hole-Rotation & Cyclic Lap-Rotation**: Hole-colorings, unconditional
   hole-moves across tight semidegree sides, and exact cyclic lap-rotation word dynamics.
3. **All-`k` Asymmetric Hole-Rotation `k`-Coloring & Lovász `4/5`-Brooks**:
   Zero-exception acyclic `k`-coloring (`k ≥ 2`) under hereditary semidegree or total-degree
   bounds, plus the Lovász potential `4/5`-Brooks bound.
4. **Independent Support Principle, Deficiency Matching & Localized Trimming**:
   General `c ≥ 1/2` Independent Support Principle via simplex compactness, Hall-saturated
   forward-optimized matchings, all-`t ≥ 2` Localized Trimming Inequality, and
   `HasFracAcyclicCover`.
5. **Bipartite & Cut Kernel-Perfection, Degenerate Coloring, & Brooks's Theorem**:
   Self-contained Richardson bipartite kernel-perfection (digons allowed), zero-entering
   kernel-perfect union gluing, `2k`-degenerate proper `(2k + 1)`-coloring under in-degree
   bounds, and Lovász's regular Brooks's Theorem (`Δ ≥ 3`, `|T| > Δ + 1`).
6. **Loop-Allowed Digraphs & Two-Color Hole-Rotation with Self-Loops**:
   `LoopDigraph` and the two-color hole-rotation lemma bounding uncolored holes by half the
   number of self-loops (`2 * h ≤ #loops`).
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

lemma transGen_first_step {r : V → V → Prop} {a b : V}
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

/-- **Independent Support Principle (generalized to all `c ≥ 1/2`)**:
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

/-- **Hall-Saturated Forward-Optimized Matching**:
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

/-- **Generalized All-`t ≥ 2` Localized Trimming Inequality**:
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


/-! ### Fractional Acyclic Covers -/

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



/-! ## Section 5: Bipartite & Cut Kernel-Perfection, Degenerate Coloring, & Brooks's Theorem -/

section KernelPerfectionAndBrooks

/-- **Bipartite Kernel-Perfection (Richardson's Theorem for Bipartite Digraphs, Digons Allowed):**
The union of any two independent sets in a finite loopless digraph (even with digons) is
hereditarily kernel-perfect. -/
theorem isKernelPerfect_of_bipartite [DecidableEq V]
    (D : Digraph V) {A B : Finset V}
    (hA : D.IsIndep A) (hB : D.IsIndep B) :
    D.IsKernelPerfect (A ∪ B) := by
  intro U hU
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases hsink : ∃ s ∈ U, ∀ u ∈ U, ¬ D.adj s u
    · obtain ⟨s, hs, hs_sink⟩ := hsink
      let U' : Finset V := U.filter (fun u => u ≠ s ∧ ¬ D.adj u s)
      have hsub : U' ⊆ U := Finset.filter_subset _ U
      have hs_not : s ∉ U' := by simp [U']
      have hlt : U'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hsub, fun heq => hs_not (heq ▸ hs)⟩)
      obtain ⟨K', hK'U', hK'I, hK'C⟩ := ih U'.card hlt U' (hsub.trans hU) rfl
      refine ⟨insert s K', Finset.insert_subset_iff.2 ⟨hs, hK'U'.trans hsub⟩, ?_, ?_⟩
      · intro x hx y hy hadj
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · rcases Finset.mem_insert.1 hy with rfl | hy'
          · exact D.loopless _ hadj
          · exact hs_sink y (hsub (hK'U' hy')) hadj
        · rcases Finset.mem_insert.1 hy with rfl | hy'
          · exact (Finset.mem_filter.1 (hK'U' hx')).2.2 hadj
          · exact hK'I x hx' y hy' hadj
      · intro u hu
        by_cases hu' : u ∈ U'
        · exact D.closedInOn_mono hsub (Finset.subset_insert s K') (hK'C hu')
        · by_cases hus : u = s
          · subst hus
            exact D.mem_closedInOn.2 ⟨hu, Or.inl (Finset.mem_insert_self u K')⟩
          · have hadj : D.adj u s := by
              by_contra hnot
              exact hu' (Finset.mem_filter.2 ⟨hu, hus, hnot⟩)
            exact D.mem_closedInOn.2 ⟨hu, Or.inr ⟨s, Finset.mem_insert_self s K', hadj⟩⟩
    · push Not at hsink
      refine ⟨A ∩ U, Finset.inter_subset_right, ?_, ?_⟩
      · intro x hx y hy hadj
        exact hA x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1 hadj
      · intro u hu
        by_cases huA : u ∈ A
        · exact D.mem_closedInOn.2 ⟨hu, Or.inl (Finset.mem_inter.2 ⟨huA, hu⟩)⟩
        · have huB : u ∈ B := (Finset.mem_union.1 (hU hu)).resolve_left huA
          obtain ⟨w, hwU, huw⟩ := hsink u hu
          have hwA : w ∈ A := by
            rcases Finset.mem_union.1 (hU hwU) with h | h
            · exact h
            · exact (hB u huB w h huw).elim
          exact D.mem_closedInOn.2 ⟨hu, Or.inr ⟨w, Finset.mem_inter.2 ⟨hwA, hwU⟩, huw⟩⟩

/-- **Zero-Entering Hereditary-KP Gluing Lemma (Digons Allowed!):**
    If `P` and `L` are both hereditarily kernel-perfect and there are ZERO arcs from `P` into `L`
    (even when digons exist elsewhere!), then `P ∪ L` is hereditarily kernel-perfect. -/
theorem isKernelPerfect_union_of_no_arcs_into [DecidableEq V]
    (D : Digraph V) {P L : Finset V}
    (hP : D.IsKernelPerfect P) (hL : D.IsKernelPerfect L)
    (hno : ∀ u ∈ P, ∀ v ∈ L, ¬ D.adj u v) :
    D.IsKernelPerfect (P ∪ L) := by
  intro W hW
  let W₁ : Finset V := W ∩ P
  let W₂ : Finset V := W \ P
  have hW₁_P : W₁ ⊆ P := Finset.inter_subset_right
  have hW₂_L : W₂ ⊆ L := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvNotP⟩
    exact (Finset.mem_union.mp (hW hvW)).resolve_left hvNotP
  obtain ⟨K₁, hK₁_W₁, hK₁_ind, hK₁_abs⟩ := hP W₁ hW₁_P
  let W₂' : Finset V := W₂.filter (fun v => ∀ u ∈ K₁, ¬ D.adj v u)
  obtain ⟨K₂, hK₂_W₂', hK₂_ind, hK₂_abs⟩ := hL W₂' ((Finset.filter_subset _ W₂).trans hW₂_L)
  have hK₁_W : K₁ ⊆ W := hK₁_W₁.trans Finset.inter_subset_left
  have hK₁_P : K₁ ⊆ P := hK₁_W₁.trans hW₁_P
  have hK₂_W₂ : K₂ ⊆ W₂ := hK₂_W₂'.trans (Finset.filter_subset _ W₂)
  have hK₂_W : K₂ ⊆ W := hK₂_W₂.trans Finset.sdiff_subset
  have hK₂_L : K₂ ⊆ L := hK₂_W₂.trans hW₂_L
  refine ⟨K₁ ∪ K₂, Finset.union_subset hK₁_W hK₂_W, ?_, ?_⟩
  · intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hK₁_ind u hu1 v hv1 hadj
    · exact hno u (hK₁_P hu1) v (hK₂_L hv2) hadj
    · exact (Finset.mem_filter.mp (hK₂_W₂' hu2)).2 v hv1 hadj
    · exact hK₂_ind u hu2 v hv2 hadj
  · intro w hw
    by_cases hwP : w ∈ P
    · have hw1 : w ∈ W₁ := Finset.mem_inter.mpr ⟨hw, hwP⟩
      exact D.closedInOn_mono Finset.inter_subset_left Finset.subset_union_left (hK₁_abs hw1)
    · have hw2 : w ∈ W₂ := Finset.mem_sdiff.mpr ⟨hw, hwP⟩
      by_cases hex : ∃ u ∈ K₁, D.adj w u
      · rcases hex with ⟨u, huK₁, hwu⟩
        exact D.mem_closedInOn.mpr ⟨hw, Or.inr ⟨u, Finset.mem_union_left K₂ huK₁, hwu⟩⟩
      · push Not at hex
        have hw2' : w ∈ W₂' := Finset.mem_filter.mpr ⟨hw2, hex⟩
        exact D.closedInOn_mono ((Finset.filter_subset _ W₂).trans Finset.sdiff_subset)
          Finset.subset_union_right (hK₂_abs hw2')


/-- **`2k`-Degenerate Proper `(2k + 1)`-Coloring of the Total Underlying Graph `U(D[T])`
    (Digons Allowed, Unbounded `Δ⁺`!):**
    If every vertex `v ∈ T` has `D.inDegOn T v ≤ k`, then `T` has a proper `(2k + 1)`-coloring
    into true independent sets (forbidding arcs in BOTH directions between same-colored vertices). -/
theorem exists_proper_coloring_of_inDegOn_le [DecidableEq V]
    (D : Digraph V) (T : Finset V) (k : ℕ)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ k) :
    ∃ col : V → Fin (2 * k + 1), ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hT : T.Nonempty
    · -- Average undirected degree is `≤ 2k`, so some `v₀ ∈ T` has `totDegOn T v₀ ≤ 2k`.
      have hsum_le : ∑ v ∈ T, D.totDegOn T v ≤ 2 * k * T.card := by
        have h1 : ∑ v ∈ T, D.totDegOn T v ≤ ∑ v ∈ T, (D.outDegOn T v + D.inDegOn T v) := by
          refine Finset.sum_le_sum fun v _ => ?_
          unfold Digraph.totDegOn Digraph.outDegOn
            Digraph.inDegOn
          rw [D.undirNbrsOn_eq_union T v]
          convert Finset.card_union_le (D.outNbrsOn T v) (D.inNbrsOn T v)
        rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn T] at h1
        have h2 : ∑ v ∈ T, D.inDegOn T v ≤ ∑ _v ∈ T, k := Finset.sum_le_sum fun v hv => hΔ v hv
        rw [Finset.sum_const, smul_eq_mul] at h2
        nlinarith
      have hex_v0 : ∃ v₀ ∈ T, D.totDegOn T v₀ ≤ 2 * k := by
        by_contra hnone
        push Not at hnone
        have hge : ∑ _v ∈ T, (2 * k + 1) ≤ ∑ v ∈ T, D.totDegOn T v :=
          Finset.sum_le_sum fun v hv => hnone v hv
        rw [Finset.sum_const, smul_eq_mul] at hge
        have hpos : 0 < T.card := Finset.card_pos.mpr hT
        nlinarith
      rcases hex_v0 with ⟨v₀, hv₀, hdeg_v0⟩
      let T' : Finset V := T.erase v₀
      have hT'_lt : T'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hv₀
      have hΔ' : ∀ v ∈ T', D.inDegOn T' v ≤ k := fun v hv =>
        (D.inDegOn_mono (Finset.erase_subset v₀ T) v).trans (hΔ v (Finset.erase_subset v₀ T hv))
      obtain ⟨col', hcol'⟩ := ih T'.card hT'_lt T' hΔ' rfl
      let used : Finset (Fin (2 * k + 1)) := (D.undirNbrsOn T v₀).image col'
      have hused_lt : used.card < (Finset.univ : Finset (Fin (2 * k + 1))).card := by
        calc
          used.card ≤ (D.undirNbrsOn T v₀).card := Finset.card_image_le
          _ = D.totDegOn T v₀ := rfl
          _ ≤ 2 * k := hdeg_v0
          _ < 2 * k + 1 := by omega
          _ = (Finset.univ : Finset (Fin (2 * k + 1))).card := by simp
      obtain ⟨c₀, -, hc₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let col : V → Fin (2 * k + 1) := Function.update col' v₀ c₀
      refine ⟨col, fun u hu v hv hadj => ?_⟩
      by_cases hu0 : u = v₀
      · subst hu0
        have hv_ne : v ≠ u := fun h => D.loopless u (h ▸ hadj)
        simp only [col, Function.update_self, Function.update_of_ne hv_ne]
        intro heq
        apply hc₀_not
        exact Finset.mem_image.mpr ⟨v, D.mem_undirNbrsOn.mpr ⟨hv, Or.inl hadj⟩, heq.symm⟩
      · by_cases hv0 : v = v₀
        · subst hv0
          simp only [col, Function.update_self, Function.update_of_ne hu0]
          intro heq
          apply hc₀_not
          exact Finset.mem_image.mpr ⟨u, D.mem_undirNbrsOn.mpr ⟨hu, Or.inr hadj⟩, heq⟩
        · simp only [col, Function.update_of_ne hu0, Function.update_of_ne hv0]
          exact hcol' u (Finset.mem_erase.mpr ⟨hu0, hu⟩) v (Finset.mem_erase.mpr ⟨hv0, hv⟩) hadj
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      exact ⟨fun _ => ⟨0, by omega⟩, fun _ hu => False.elim (Finset.notMem_empty _ hu)⟩

/-- Undirected simple walk of exact length `k` inside `S` on the underlying graph of `D`. -/
private def WalkLen (D : Digraph V) (S : Finset V) (k : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f k = v ∧ (∀ i ≤ k, f i ∈ S) ∧
    ∀ i < k, D.adj (f i) (f (i + 1)) ∨ D.adj (f (i + 1)) (f i)

private lemma undirReach_symm {D : Digraph V} {S : Finset V} {u v : V}
    (h : undirReach D S u v) : undirReach D S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

private lemma undirReach_mono {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : undirReach D S₁ u v) : undirReach D S₂ u v :=
  Relation.ReflTransGen.mono (fun _ _ hs => ⟨hsub hs.1, hsub hs.2.1, hs.2.2⟩) _ _ h

private lemma undirReach_iff_exists_walkLen {D : Digraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) : undirReach D S u v ↔ ∃ k, WalkLen D S k u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun _ hi => by omega⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨k, f, hf0, hfk, hfS, hfstep⟩
      refine ⟨k + 1, fun i => if i ≤ k then f i else c, by simp [hf0], by simp, fun i hi => ?_, fun i hi => ?_⟩
      · by_cases hik : i ≤ k
        · simp [hik, hfS i hik]
        · simp [hik, hbc.2.1]
      · by_cases hik : i < k
        · have h1 : i ≤ k := by omega
          have h2 : i + 1 ≤ k := by omega
          simp [h1, h2, hfstep i hik]
        · have hik' : i = k := by omega
          subst hik'
          simp only [le_refl, ↓reduceIte, show ¬ (i + 1 ≤ i) by omega, hfk]
          exact hbc.2.2
  · rintro ⟨k, f, hf0, hfk, hfS, hfstep⟩
    have hpref : ∀ m ≤ k, undirReach D S (f 0) (f m) := by
      intro m hm
      induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
        exact Relation.ReflTransGen.tail (ih (by omega))
          ⟨hfS m (by omega), hfS (m + 1) hm, hfstep m (by omega)⟩
    rw [← hf0, ← hfk]
    exact hpref k le_rfl

/-- Shortcut lemma: removing a subset `C ⊂ S` whose entire boundary in `S` is a single vertex `c ∈ S \ C`
preserves undirected reachability inside `S \ C`. -/
private lemma undirReach_avoid_component {D : Digraph V} {S C : Finset V} {c : V}
    (_hc : c ∈ S \ C)
    (hbdy : ∀ u ∈ C, ∀ v ∈ S, (D.adj u v ∨ D.adj v u) → v ∈ C ∨ v = c)
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hr : undirReach D S x y) :
    undirReach D (S \ C) x y := by
  obtain ⟨k, hw⟩ := (undirReach_iff_exists_walkLen (Finset.mem_sdiff.mp hx).1).mp hr
  clear hr
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rcases hw with ⟨f, hf0, hfk, hfS, hfstep⟩
    cases k with
    | zero =>
      have : x = y := hf0.symm.trans hfk
      rw [this]; exact Relation.ReflTransGen.refl
    | succ k' =>
      by_cases hf1C : f 1 ∈ C
      · have hxc : x = c := by
          have hadj : D.adj (f 1) x ∨ D.adj x (f 1) := by
            rw [← hf0]; exact (hfstep 0 (by omega)).symm
          exact (hbdy (f 1) hf1C x (Finset.mem_sdiff.mp hx).1 hadj).resolve_left
            (Finset.mem_sdiff.mp hx).2
        have hex_out : ∃ j, 1 ≤ j ∧ j ≤ k' + 1 ∧ f j ∉ C :=
          ⟨k' + 1, by omega, le_rfl, hfk.symm ▸ (Finset.mem_sdiff.mp hy).2⟩
        let j := Nat.find hex_out
        rcases Nat.find_spec hex_out with ⟨hj1, hjk, hfjNotC⟩
        have hj2 : 2 ≤ j := by
          by_contra hlt
          have hj1' : j = 1 := by omega
          exact hfjNotC (by change f j ∈ C; rw [hj1']; exact hf1C)
        have hprevC : f (j - 1) ∈ C := by
          by_contra hnot
          exact Nat.find_min hex_out (show j - 1 < j by omega) ⟨by omega, by omega, hnot⟩
        have hfjc : f j = c := by
          have hadj : D.adj (f (j - 1)) (f j) ∨ D.adj (f j) (f (j - 1)) := by
            simpa [show j - 1 + 1 = j by omega] using hfstep (j - 1) (by omega)
          exact (hbdy (f (j - 1)) hprevC (f j) (hfS j hjk) hadj).resolve_left hfjNotC
        have hrem : WalkLen D S (k' + 1 - j) x y := by
          refine ⟨fun i => f (j + i), by simp [hxc, hfjc], ?_, fun i hi => hfS (j + i) (by omega),
            fun i hi => by simpa [Nat.add_assoc] using hfstep (j + i) (by omega)⟩
          dsimp only; rw [show j + (k' + 1 - j) = k' + 1 by omega, hfk]
        exact ih (k' + 1 - j) (by omega) hx hrem
      · have hf1_SC : f 1 ∈ S \ C := Finset.mem_sdiff.mpr ⟨hfS 1 (by omega), hf1C⟩
        have hrem : WalkLen D S k' (f 1) y :=
          ⟨fun i => f (i + 1), rfl, hfk, fun i hi => hfS (i + 1) (by omega),
            fun i hi => hfstep (i + 1) (by omega)⟩
        have htail := ih k' (by omega) hf1_SC hrem
        exact Relation.ReflTransGen.head ⟨hx, hf1_SC, by rw [← hf0]; exact hfstep 0 (by omega)⟩ htail

/-- **Unified Reverse-Distance Greedy Coloring Extension (Lovász's Brooks Engine):**
Extends any proper `Δ`-coloring `col0` on `A ⊆ S` (`x ∈ S \ A`) to all of `S` whenever `S \ A` is
connected to `x`, every `v ∈ (S \ A).erase x` has `totDegOn S v ≤ Δ`, and `x` either has degree
`< Δ` in `S` or has two distinct identically-colored neighbors in `A`. -/
private lemma greedy_extend_to_root (D : Digraph V) {Δ : ℕ} (_hΔ : 1 ≤ Δ)
    (S : Finset V) {x : V} (hxS : x ∈ S) :
    ∀ (m : ℕ) (A : Finset V) (col0 : V → Fin Δ),
      A ⊆ S → x ∉ A → (S \ A).card = m →
      (∀ u ∈ A, ∀ v ∈ A, D.adj u v → col0 u ≠ col0 v) →
      (∀ v ∈ (S \ A).erase x, D.totDegOn S v ≤ Δ) →
      (∀ v ∈ S \ A, undirReach D (S \ A) v x) →
      (D.totDegOn S x < Δ ∨
        (D.totDegOn S x ≤ Δ ∧ ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧
          y ∈ D.undirNbrsOn S x ∧ z ∈ D.undirNbrsOn S x ∧ col0 y = col0 z)) →
      ∃ col : V → Fin Δ,
        (∀ u ∈ A, col u = col0 u) ∧
        ∀ u ∈ S, ∀ v ∈ S, D.adj u v → col u ≠ col v := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A col0 hAS hxA hm hpropA hdeg hconn hxfree
    have hxSA : x ∈ S \ A := Finset.mem_sdiff.mpr ⟨hxS, hxA⟩
    have hm1 : 1 ≤ m := by rw [← hm]; exact Finset.card_pos.mpr ⟨x, hxSA⟩
    by_cases hm_eq1 : m = 1
    · have hSA_eq : S \ A = {x} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hxSA, fun v hv => by
          by_contra hne
          have h2 : 2 ≤ (S \ A).card := by
            have hsub : ({v, x} : Finset V) ⊆ S \ A := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
              · exact hv
              · rw [Finset.mem_singleton.mp hz1]; exact hxSA
            calc 2 = ({v, x} : Finset V).card := (Finset.card_pair hne).symm
              _ ≤ (S \ A).card := Finset.card_le_card hsub
          omega⟩
      have hused_lt : ((D.undirNbrsOn S x).image col0).card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        rcases hxfree with hlt | ⟨hle, y, _, z, _, hyz, hyN, hzN, hcol_yz⟩
        · exact Finset.card_image_le.trans_lt hlt
        · have himg : (D.undirNbrsOn S x).image col0 ⊆ ((D.undirNbrsOn S x).erase y).image col0 := by
            intro c hc
            rcases Finset.mem_image.mp hc with ⟨u, huN, rfl⟩
            by_cases huy : u = y
            · subst huy
              exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hyz.symm, hzN⟩, hcol_yz.symm⟩
            · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huy, huN⟩, rfl⟩
          have hpos : 1 ≤ (D.undirNbrsOn S x).card := Finset.card_pos.mpr ⟨y, hyN⟩
          have hle1 : ((D.undirNbrsOn S x).image col0).card ≤ (D.undirNbrsOn S x).card - 1 := by
            calc ((D.undirNbrsOn S x).image col0).card
                ≤ (((D.undirNbrsOn S x).erase y).image col0).card := Finset.card_le_card himg
              _ ≤ ((D.undirNbrsOn S x).erase y).card := Finset.card_image_le
              _ = (D.undirNbrsOn S x).card - 1 := Finset.card_erase_of_mem hyN
          unfold Digraph.totDegOn at hle
          omega
      obtain ⟨cx, -, hcx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let col : V → Fin Δ := Function.update col0 x cx
      refine ⟨col, fun u huA => Function.update_of_ne (fun (h : u = x) => hxA (h ▸ huA)) _ _, fun u huS v hvS hadj => ?_⟩
      by_cases hux : u = x
      · subst hux
        have hvx : v ≠ u := fun h => D.loopless u (h ▸ hadj)
        simp only [col, Function.update_self, Function.update_of_ne hvx]
        intro heq; apply hcx_not
        exact Finset.mem_image.mpr ⟨v, D.mem_undirNbrsOn.mpr ⟨hvS, Or.inl hadj⟩, heq.symm⟩
      · by_cases hvx : v = x
        · subst hvx
          simp only [col, Function.update_self, Function.update_of_ne hux]
          intro heq; apply hcx_not
          exact Finset.mem_image.mpr ⟨u, D.mem_undirNbrsOn.mpr ⟨huS, Or.inr hadj⟩, heq⟩
        · have huA : u ∈ A := by
            by_contra hnot
            exact hux (Finset.mem_singleton.mp (hSA_eq ▸ Finset.mem_sdiff.mpr ⟨huS, hnot⟩))
          have hvA : v ∈ A := by
            by_contra hnot
            exact hvx (Finset.mem_singleton.mp (hSA_eq ▸ Finset.mem_sdiff.mpr ⟨hvS, hnot⟩))
          simp only [col, Function.update_of_ne hux, Function.update_of_ne hvx]
          exact hpropA u huA v hvA hadj
    · -- `m ≥ 2`: pick `w ∈ S \ A` maximizing graph distance to `x` inside `S \ A`!
      have hex_walk : ∀ v ∈ S \ A, ∃ k, WalkLen D (S \ A) k v x := fun v hv =>
        (undirReach_iff_exists_walkLen hv).mp (hconn v hv)
      let dist (v : V) : ℕ := if hv : v ∈ S \ A then Nat.find (hex_walk v hv) else 0
      have hdist_spec : ∀ v (hv : v ∈ S \ A), WalkLen D (S \ A) (dist v) v x := fun v hv => by
        simp only [dist, hv, ↓reduceDIte]; exact Nat.find_spec (hex_walk v hv)
      have hdist_min : ∀ v (hv : v ∈ S \ A) (k : ℕ), WalkLen D (S \ A) k v x → dist v ≤ k :=
        fun v hv k hk => by simp only [dist, hv, ↓reduceDIte]; exact Nat.find_min' (hex_walk v hv) hk
      have hdist_x : dist x = 0 := Nat.eq_zero_of_le_zero
        (hdist_min x hxSA 0 ⟨fun _ => x, rfl, rfl, fun _ _ => hxSA, fun _ hi => by omega⟩)
      obtain ⟨w, hwSA, hw_max⟩ := Finset.exists_max_image (S \ A) dist ⟨x, hxSA⟩
      have hwx : w ≠ x := by
        intro heq
        have hex_other : ∃ v ∈ S \ A, v ≠ x := by
          by_contra hnone; push Not at hnone
          have hsub : S \ A ⊆ {x} := fun v hv => Finset.mem_singleton.mpr (hnone v hv)
          have := Finset.card_le_card hsub; simp at this; omega
        rcases hex_other with ⟨v, hvSA, hvx⟩
        have hdv_pos : 0 < dist v := by
          by_contra h0
          have hdv0 : dist v = 0 := by omega
          rcases hdist_spec v hvSA with ⟨f, hf0, hfk, _, _⟩
          rw [hdv0] at hfk
          exact hvx (hf0.symm.trans hfk)
        have hle := hw_max v hvSA
        rw [heq, hdist_x] at hle
        omega
      have hdw_pos : 0 < dist w := by
        by_contra h0
        have hdw0 : dist w = 0 := by omega
        rcases hdist_spec w hwSA with ⟨f, hf0, hfk, _, _⟩
        rw [hdw0] at hfk
        exact hwx (hf0.symm.trans hfk)
      -- First step `u₀` of a shortest walk from `w` to `x` lies in `S \ A` (hence `u₀ ∉ A`)!
      rcases hdist_spec w hwSA with ⟨fw, hfw0, _, hfwS, hfwstep⟩
      let u₀ := fw 1
      have hu₀_SA : u₀ ∈ S \ A := hfwS 1 (by omega)
      have hu₀_N : u₀ ∈ D.undirNbrsOn S w :=
        D.mem_undirNbrsOn.mpr ⟨(Finset.mem_sdiff.mp hu₀_SA).1, by rw [← hfw0]; exact hfwstep 0 hdw_pos⟩
      have hu₀_notA : u₀ ∉ A := (Finset.mem_sdiff.mp hu₀_SA).2
      have hsub_nbr : D.undirNbrsOn A w ⊆ (D.undirNbrsOn S w).erase u₀ := by
        intro u hu
        rcases D.mem_undirNbrsOn.mp hu with ⟨huA, hadj⟩
        exact Finset.mem_erase.mpr ⟨fun h => hu₀_notA (h ▸ huA), D.mem_undirNbrsOn.mpr ⟨hAS huA, hadj⟩⟩
      have hw_deg : D.totDegOn S w ≤ Δ := hdeg w (Finset.mem_erase.mpr ⟨hwx, hwSA⟩)
      have hused_lt : ((D.undirNbrsOn A w).image col0).card < (Finset.univ : Finset (Fin Δ)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have hpos : 1 ≤ (D.undirNbrsOn S w).card := Finset.card_pos.mpr ⟨u₀, hu₀_N⟩
        calc ((D.undirNbrsOn A w).image col0).card
            ≤ (D.undirNbrsOn A w).card := Finset.card_image_le
          _ ≤ ((D.undirNbrsOn S w).erase u₀).card := Finset.card_le_card hsub_nbr
          _ = (D.undirNbrsOn S w).card - 1 := Finset.card_erase_of_mem hu₀_N
          _ < Δ := by unfold Digraph.totDegOn at hw_deg; omega
      obtain ⟨cw, -, hcw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
      let A' : Finset V := insert w A
      let col1 : V → Fin Δ := Function.update col0 w cw
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hwSA).1
      have hwNotA : w ∉ A := (Finset.mem_sdiff.mp hwSA).2
      have hA'S : A' ⊆ S := Finset.insert_subset hwS hAS
      have hxA' : x ∉ A' := fun h => by rcases Finset.mem_insert.mp h with h1 | h2; exact hwx h1.symm; exact hxA h2
      have hSA'_eq : S \ A' = (S \ A).erase w := by
        ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
      have hSA'_card : (S \ A').card = m - 1 := by
        rw [hSA'_eq, Finset.card_erase_of_mem hwSA, hm]
      have hpropA' : ∀ u ∈ A', ∀ v ∈ A', D.adj u v → col1 u ≠ col1 v := by
        intro u hu v hv hadj
        rcases Finset.mem_insert.mp hu with rfl | huA <;> rcases Finset.mem_insert.mp hv with rfl | hvA
        · exact False.elim (D.loopless _ hadj)
        · have hvne : v ≠ u := fun h => hwNotA (h ▸ hvA)
          simp only [col1, Function.update_self, Function.update_of_ne hvne]
          intro heq; apply hcw_not
          exact Finset.mem_image.mpr ⟨v, D.mem_undirNbrsOn.mpr ⟨hvA, Or.inl hadj⟩, heq.symm⟩
        · have hune : u ≠ v := fun h => hwNotA (h ▸ huA)
          simp only [col1, Function.update_self, Function.update_of_ne hune]
          intro heq; apply hcw_not
          exact Finset.mem_image.mpr ⟨u, D.mem_undirNbrsOn.mpr ⟨huA, Or.inr hadj⟩, heq⟩
        · have hune : u ≠ w := fun h => hwNotA (h ▸ huA)
          have hvne : v ≠ w := fun h => hwNotA (h ▸ hvA)
          simp only [col1, Function.update_of_ne hune, Function.update_of_ne hvne]
          exact hpropA u huA v hvA hadj
      have hconn' : ∀ v ∈ S \ A', undirReach D (S \ A') v x := by
        intro v hv
        rw [hSA'_eq] at hv ⊢
        rcases Finset.mem_erase.mp hv with ⟨hvw, hvSA⟩
        rcases hdist_spec v hvSA with ⟨fv, hfv0, hfvk, hfvS, hfvstep⟩
        have hfv_ne_w : ∀ i ≤ dist v, fv i ≠ w := by
          intro i hi hEq
          cases i with
          | zero => exact hvw (hfv0.symm.trans hEq)
          | succ i' =>
            have hrem : WalkLen D (S \ A) (dist v - (i' + 1)) w x := by
              refine ⟨fun j => fv (i' + 1 + j), by simp [hEq], ?_, fun j hj => hfvS _ (by omega),
                fun j hj => by simpa [Nat.add_assoc] using hfvstep (i' + 1 + j) (by omega)⟩
              dsimp only; rw [show i' + 1 + (dist v - (i' + 1)) = dist v by omega, hfvk]
            have hle1 : dist w ≤ dist v - (i' + 1) := hdist_min w hwSA _ hrem
            have hle2 : dist v ≤ dist w := hw_max v hvSA
            omega
        exact (undirReach_iff_exists_walkLen (Finset.mem_erase.mpr ⟨hvw, hvSA⟩)).mpr
          ⟨dist v, fv, hfv0, hfvk, fun i hi => Finset.mem_erase.mpr ⟨hfv_ne_w i hi, hfvS i hi⟩, hfvstep⟩
      have hxfree' : D.totDegOn S x < Δ ∨
          (D.totDegOn S x ≤ Δ ∧ ∃ y ∈ A', ∃ z ∈ A', y ≠ z ∧
            y ∈ D.undirNbrsOn S x ∧ z ∈ D.undirNbrsOn S x ∧ col1 y = col1 z) := by
        rcases hxfree with hlt | ⟨hle, y, hyA, z, hzA, hyz, hyN, hzN, hcyz⟩
        · exact Or.inl hlt
        · right
          have hyne : y ≠ w := fun h => hwNotA (h ▸ hyA)
          have hzne : z ≠ w := fun h => hwNotA (h ▸ hzA)
          refine ⟨hle, y, Finset.mem_insert_of_mem hyA, z, Finset.mem_insert_of_mem hzA,
            hyz, hyN, hzN, ?_⟩
          simp only [col1, Function.update_of_ne hyne, Function.update_of_ne hzne, hcyz]
      have hdeg' : ∀ v ∈ (S \ A').erase x, D.totDegOn S v ≤ Δ := fun v hv =>
        hdeg v (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1,
          (Finset.mem_erase.mp (hSA'_eq ▸ (Finset.mem_erase.mp hv).2)).2⟩)
      obtain ⟨col, hcol_A', hcol_prop⟩ :=
        ih (m - 1) (by omega) A' col1 hA'S hxA' hSA'_card hpropA' hdeg' hconn' hxfree'
      refine ⟨col, fun u huA => ?_, hcol_prop⟩
      rw [hcol_A' u (Finset.mem_insert_of_mem huA)]
      exact Function.update_of_ne (fun (h : u = w) => hwNotA (h ▸ huA)) _ _

/-- **Brooks' Theorem (Regular Case `Δ ≥ 3`, `|T| > Δ + 1`, Lovász 1975):**
Every connected `Δ`-regular induced underlying graph `U(D[T])` with `Δ ≥ 3` and `|T| > Δ + 1`
admits a proper `Δ`-coloring into independent sets of `D`. -/
theorem brooks_regular_coloring (D : Digraph V) {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (T : Finset V)
    (hconn : ∀ u ∈ T, ∀ v ∈ T, undirReach D T u v)
    (hreg : ∀ v ∈ T, D.totDegOn T v = Δ)
    (hgt : Δ + 1 < T.card) :
    ∃ col : V → Fin Δ, ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v := by
  have hΔ1 : 1 ≤ Δ := by omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  -- Helper: if `S` is connected and `C ⊂ S.erase c` is nonempty edge-closed in `S.erase c`,
  -- then `c` has a neighbor in `C`.
  have hex_bdy_nbr : ∀ (S : Finset V) (c : V) (C : Finset V),
      (∀ u ∈ S, ∀ v ∈ S, undirReach D S u v) →
      c ∈ S → C.Nonempty → C ⊆ S.erase c →
      (∀ u ∈ C, ∀ v ∈ S.erase c, (D.adj u v ∨ D.adj v u) → v ∈ C) →
      ∃ u ∈ C, D.adj u c ∨ D.adj c u := by
    intro S c C hSc hcS ⟨u₀, hu₀⟩ hCsub hCcl
    obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
      (undirReach_iff_exists_walkLen (Finset.mem_erase.mp (hCsub hu₀)).2).mp
        (hSc u₀ (Finset.mem_erase.mp (hCsub hu₀)).2 c hcS)
    have hex_out : ∃ i ≤ k, f i ∉ C :=
      ⟨k, le_rfl, fun h => (Finset.mem_erase.mp (hCsub h)).1 hfk⟩
    let i := Nat.find hex_out
    rcases Nat.find_spec hex_out with ⟨hik, hfiNotC⟩
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      exact hfiNotC (by change f i ∈ C; rw [hi0, hf0]; exact hu₀)
    have hprevC : f (i - 1) ∈ C := by
      by_contra hnot
      exact Nat.find_min hex_out (show i - 1 < i by omega) ⟨by omega, hnot⟩
    have hadj : D.adj (f (i - 1)) (f i) ∨ D.adj (f i) (f (i - 1)) := by
      simpa [show i - 1 + 1 = i by omega] using hfstep (i - 1) (by omega)
    have hfi_eq : f i = c := by
      by_contra hne
      exact hfiNotC (hCcl (f (i - 1)) hprevC (f i) (Finset.mem_erase.mpr ⟨hne, hfS i hik⟩) hadj)
    exact ⟨f (i - 1), hprevC, hfi_eq ▸ hadj⟩
  -- Case 1: `T` has a cut vertex `x ∈ T`.
  by_cases hcut : ∃ x ∈ T, ¬ (∀ u ∈ T.erase x, ∀ v ∈ T.erase x, undirReach D (T.erase x) u v)
  · rcases hcut with ⟨x, hxT, hnot_conn⟩
    push Not at hnot_conn
    rcases hnot_conn with ⟨u₀, hu₀, v₀, hv₀, huv_not⟩
    let C₁ : Finset V := (T.erase x).filter (fun w => undirReach D (T.erase x) u₀ w)
    let C₂ : Finset V := (T.erase x) \ C₁
    have hu₀C₁ : u₀ ∈ C₁ := Finset.mem_filter.mpr ⟨hu₀, Relation.ReflTransGen.refl⟩
    have hv₀C₂ : v₀ ∈ C₂ := Finset.mem_sdiff.mpr ⟨hv₀, fun h => huv_not (Finset.mem_filter.mp h).2⟩
    have hC₁_sub : C₁ ⊆ T.erase x := Finset.filter_subset _ _
    have hC₂_sub : C₂ ⊆ T.erase x := Finset.sdiff_subset
    have hC₁_cl : ∀ u ∈ C₁, ∀ v ∈ T.erase x, (D.adj u v ∨ D.adj v u) → v ∈ C₁ := by
      intro u hu v hv hadj
      exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2
        ⟨hC₁_sub hu, hv, hadj⟩⟩
    have hC₂_cl : ∀ u ∈ C₂, ∀ v ∈ T.erase x, (D.adj u v ∨ D.adj v u) → v ∈ C₂ := by
      intro u hu v hv hadj
      refine Finset.mem_sdiff.mpr ⟨hv, fun hvC₁ => ?_⟩
      exact (Finset.mem_sdiff.mp hu).2 (hC₁_cl v hvC₁ u (hC₂_sub hu) hadj.symm)
    obtain ⟨w₁, hw₁C₁, hw₁x⟩ := hex_bdy_nbr T x C₁ hconn hxT ⟨u₀, hu₀C₁⟩ hC₁_sub hC₁_cl
    obtain ⟨w₂, hw₂C₂, hw₂x⟩ := hex_bdy_nbr T x C₂ hconn hxT ⟨v₀, hv₀C₂⟩ hC₂_sub hC₂_cl
    let S₁ : Finset V := insert x C₁
    let S₂ : Finset V := insert x C₂
    have hS₁_sub : S₁ ⊆ T := Finset.insert_subset hxT (hC₁_sub.trans (Finset.erase_subset x T))
    have hS₂_sub : S₂ ⊆ T := Finset.insert_subset hxT (hC₂_sub.trans (Finset.erase_subset x T))
    have hS₁_eq : S₁ = T \ C₂ := by
      ext z; simp only [S₁, C₂, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hxT]
      · constructor
        · rintro (rfl | hz1)
          · exact False.elim (hzx rfl)
          · exact ⟨(Finset.mem_erase.mp (hC₁_sub hz1)).2, fun h => h.2 hz1⟩
        · rintro ⟨hzT, hnot⟩
          right; by_contra hnot1; exact hnot ⟨⟨hzx, hzT⟩, hnot1⟩
    have hS₂_eq : S₂ = T \ C₁ := by
      have hx_notC₁ : x ∉ C₁ := fun h => (Finset.mem_erase.mp (hC₁_sub h)).1 rfl
      ext z; simp only [S₂, C₂, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hxT, hx_notC₁]
      · simp [hzx]
    have hS₁_conn : ∀ v ∈ S₁, undirReach D S₁ v x := fun v hv => by
      rw [hS₁_eq] at hv ⊢
      refine undirReach_avoid_component (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₂_sub h)).1 rfl⟩)
        (fun u hu w hw hadj => by
          by_cases hwx : w = x
          · exact Or.inr hwx
          · exact Or.inl (hC₂_cl u hu w (Finset.mem_erase.mpr ⟨hwx, hw⟩) hadj))
        hv (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₂_sub h)).1 rfl⟩)
        (hconn v (Finset.mem_sdiff.mp hv).1 x hxT)
    have hS₂_conn : ∀ v ∈ S₂, undirReach D S₂ v x := fun v hv => by
      rw [hS₂_eq] at hv ⊢
      refine undirReach_avoid_component (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₁_sub h)).1 rfl⟩)
        (fun u hu w hw hadj => by
          by_cases hwx : w = x
          · exact Or.inr hwx
          · exact Or.inl (hC₁_cl u hu w (Finset.mem_erase.mpr ⟨hwx, hw⟩) hadj))
        hv (Finset.mem_sdiff.mpr ⟨hxT, fun h => (Finset.mem_erase.mp (hC₁_sub h)).1 rfl⟩)
        (hconn v (Finset.mem_sdiff.mp hv).1 x hxT)
    have hS₁_xdeg : D.totDegOn S₁ x < Δ := by
      have hsub : D.undirNbrsOn S₁ x ⊆ (D.undirNbrsOn T x).erase w₂ := by
        intro z hz
        rcases D.mem_undirNbrsOn.mp hz with ⟨hz1, hadj⟩
        refine Finset.mem_erase.mpr ⟨fun h => ?_, D.mem_undirNbrsOn.mpr ⟨hS₁_sub hz1, hadj⟩⟩
        rw [hS₁_eq] at hz1; exact (Finset.mem_sdiff.mp hz1).2 (h ▸ hw₂C₂)
      have hw₂N : w₂ ∈ D.undirNbrsOn T x :=
        D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp (hC₂_sub hw₂C₂)).2, hw₂x.symm⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw₂N] at hcard
      have hxΔ := hreg x hxT; unfold Digraph.totDegOn at hxΔ ⊢; omega
    have hS₂_xdeg : D.totDegOn S₂ x < Δ := by
      have hsub : D.undirNbrsOn S₂ x ⊆ (D.undirNbrsOn T x).erase w₁ := by
        intro z hz
        rcases D.mem_undirNbrsOn.mp hz with ⟨hz2, hadj⟩
        refine Finset.mem_erase.mpr ⟨fun h => ?_, D.mem_undirNbrsOn.mpr ⟨hS₂_sub hz2, hadj⟩⟩
        rw [hS₂_eq] at hz2; exact (Finset.mem_sdiff.mp hz2).2 (h ▸ hw₁C₁)
      have hw₁N : w₁ ∈ D.undirNbrsOn T x :=
        D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp (hC₁_sub hw₁C₁)).2, hw₁x.symm⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw₁N] at hcard
      have hxΔ := hreg x hxT; unfold Digraph.totDegOn at hxΔ ⊢; omega
    obtain ⟨col₁, _, hcol₁⟩ := greedy_extend_to_root D hΔ1 S₁ (Finset.mem_insert_self x C₁)
      S₁.card ∅ (fun _ => ⟨0, by omega⟩) (Finset.empty_subset _) (Finset.notMem_empty x)
      (by simp) (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun v hv => by
        have hvT : v ∈ T := hS₁_sub (by simpa using (Finset.mem_erase.mp hv).2)
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hS₁_sub)).trans (hreg v hvT).le)
      (fun v hv => by simpa using hS₁_conn v (by simpa using hv)) (Or.inl hS₁_xdeg)
    obtain ⟨col₂, _, hcol₂⟩ := greedy_extend_to_root D hΔ1 S₂ (Finset.mem_insert_self x C₂)
      S₂.card ∅ (fun _ => ⟨0, by omega⟩) (Finset.empty_subset _) (Finset.notMem_empty x)
      (by simp) (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun v hv => by
        have hvT : v ∈ T := hS₂_sub (by simpa using (Finset.mem_erase.mp hv).2)
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hS₂_sub)).trans (hreg v hvT).le)
      (fun v hv => by simpa using hS₂_conn v (by simpa using hv)) (Or.inl hS₂_xdeg)
    let σ : Equiv.Perm (Fin Δ) := Equiv.swap (col₂ x) (col₁ x)
    let col : V → Fin Δ := fun v => if v ∈ S₁ then col₁ v else σ (col₂ v)
    refine ⟨col, fun u huT v hvT hadj => ?_⟩
    by_cases hu1 : u ∈ S₁ <;> by_cases hv1 : v ∈ S₁
    · simp only [col, hu1, hv1, ↓reduceIte]; exact hcol₁ u hu1 v hv1 hadj
    · have hux : u = x := by
        rcases Finset.mem_insert.mp hu1 with rfl | huC₁
        · rfl
        · exfalso
          have hvx : v ≠ x := fun h => hv1 (h ▸ Finset.mem_insert_self x C₁)
          exact hv1 (Finset.mem_insert_of_mem (hC₁_cl u huC₁ v (Finset.mem_erase.mpr ⟨hvx, hvT⟩) (Or.inl hadj)))
      subst hux
      have hv2 : v ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨hvT, fun h => hv1 (Finset.mem_insert_of_mem h)⟩
      simp only [col, hu1, hv1, ↓reduceIte]
      rw [show col₁ u = σ (col₂ u) by simp [σ]]
      exact fun heq => hcol₂ u (Finset.mem_insert_self u C₂) v hv2 hadj (σ.injective heq)
    · have hvx : v = x := by
        rcases Finset.mem_insert.mp hv1 with rfl | hvC₁
        · rfl
        · exfalso
          have hux : u ≠ x := fun h => hu1 (h ▸ Finset.mem_insert_self x C₁)
          exact hu1 (Finset.mem_insert_of_mem (hC₁_cl v hvC₁ u (Finset.mem_erase.mpr ⟨hux, huT⟩) (Or.inr hadj)))
      subst hvx
      have hu2 : u ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨huT, fun h => hu1 (Finset.mem_insert_of_mem h)⟩
      simp only [col, hu1, hv1, ↓reduceIte]
      rw [show col₁ v = σ (col₂ v) by simp [σ]]
      exact fun heq => hcol₂ u hu2 v (Finset.mem_insert_self v C₂) hadj (σ.injective heq)
    · have hu2 : u ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨huT, fun h => hu1 (Finset.mem_insert_of_mem h)⟩
      have hv2 : v ∈ S₂ := by
        rw [hS₂_eq]; exact Finset.mem_sdiff.mpr ⟨hvT, fun h => hv1 (Finset.mem_insert_of_mem h)⟩
      simp only [col, hu1, hv1, ↓reduceIte]
      exact fun heq => hcol₂ u hu2 v hv2 hadj (σ.injective heq)
  · -- Case 2: `T` is 2-connected! Find a cherry `(x, y, z)` with `T \ {y, z}` connected.
    push Not at hcut
    have hex_cherry : ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧
        y ∈ D.undirNbrsOn T x ∧ z ∈ D.undirNbrsOn T x ∧
        ¬ D.adj y z ∧ ¬ D.adj z y ∧
        ∀ v ∈ T \ {y, z}, undirReach D (T \ {y, z}) v x := by
      obtain ⟨a, haT⟩ := hTne
      let T' : Finset V := T.erase a
      have hT'_conn : ∀ u ∈ T', ∀ v ∈ T', undirReach D T' u v := hcut a haT
      let IsSep (c : V) (C : Finset V) : Prop :=
        c ∈ T' ∧ C.Nonempty ∧ C ⊂ T'.erase c ∧
          ∀ u ∈ C, ∀ v ∈ T'.erase c, (D.adj u v ∨ D.adj v u) → v ∈ C
      by_cases hsep : ∃ c : V, ∃ C : Finset V, IsSep c C
      · -- Subcase 2b: `T' = T.erase a` has a cut vertex!
        let sepPairs : Finset (V × Finset V) := (T' ×ˢ T'.powerset).filter (fun p => IsSep p.1 p.2)
        have hsep_ne : sepPairs.Nonempty := by
          rcases hsep with ⟨c, C, hC⟩
          exact ⟨(c, C), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hC.1, Finset.mem_powerset.mpr (hC.2.2.1.subset.trans (Finset.erase_subset c T'))⟩, hC⟩⟩
        obtain ⟨⟨c₁, C₁⟩, hC₁_mem, hC₁_min⟩ := Finset.exists_min_image sepPairs (fun p => p.2.card) hsep_ne
        have hC₁ : IsSep c₁ C₁ := (Finset.mem_filter.mp hC₁_mem).2
        have hC₁_notcut : ∀ y ∈ C₁, ∀ u ∈ T'.erase y, ∀ v ∈ T'.erase y, undirReach D (T'.erase y) u v := by
          intro y hyC₁
          by_contra hnc; push Not at hnc
          have hyT' : y ∈ T' := (Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).2
          have hc₁_ne_y : c₁ ≠ y := (Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).1.symm
          have hc₁_Ty : c₁ ∈ T'.erase y := Finset.mem_erase.mpr ⟨hc₁_ne_y, hC₁.1⟩
          let D₀ : Finset V := (T'.erase y).filter (fun w => undirReach D (T'.erase y) c₁ w)
          let D₁ : Finset V := (T'.erase y) \ D₀
          have hD₁_ne : D₁.Nonempty := by
            rcases hnc with ⟨u, hu, v, hv, huv⟩
            by_cases hu0 : u ∈ D₀
            · refine ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun hv0 => huv ?_⟩⟩
              exact (undirReach_symm (Finset.mem_filter.mp hu0).2).trans (Finset.mem_filter.mp hv0).2
            · exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, hu0⟩⟩
          have hrest_in_D₀ : T' \ C₁ ⊆ D₀ := by
            intro w hw
            have hw_Ty : w ∈ T'.erase y :=
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hyC₁), (Finset.mem_sdiff.mp hw).1⟩
            refine Finset.mem_filter.mpr ⟨hw_Ty, undirReach_mono (fun z hz =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hz).2 (h ▸ hyC₁), (Finset.mem_sdiff.mp hz).1⟩) ?_⟩
            exact undirReach_avoid_component (Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl⟩)
              (fun u hu z hz hadj => by
                by_cases hzc : z = c₁
                · exact Or.inr hzc
                · exact Or.inl (hC₁.2.2.2 u hu z (Finset.mem_erase.mpr ⟨hzc, hz⟩) hadj))
              (Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl⟩)
              hw (hT'_conn c₁ hC₁.1 w (Finset.mem_sdiff.mp hw).1)
          have hD₁_sub : D₁ ⊆ C₁.erase y := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwTy, hwNot0⟩
            refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwTy).1, ?_⟩
            by_contra hnotC₁
            exact hwNot0 (hrest_in_D₀ (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwTy).2, hnotC₁⟩))
          have hD₁_sep : IsSep y D₁ := by
            refine ⟨hyT', hD₁_ne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩, ?_⟩
            · have hc₁_D₁ : c₁ ∈ D₁ := hEq.symm ▸ hc₁_Ty
              exact (Finset.mem_sdiff.mp hc₁_D₁).2 (Finset.mem_filter.mpr ⟨hc₁_Ty, Relation.ReflTransGen.refl⟩)
            · intro u hu v hv hadj
              refine Finset.mem_sdiff.mpr ⟨hv, fun hv0 => (Finset.mem_sdiff.mp hu).2 ?_⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
                Relation.ReflTransGen.tail (Finset.mem_filter.mp hv0).2 ⟨hv, (Finset.mem_sdiff.mp hu).1, hadj.symm⟩⟩
          have hD₁_mem : (y, D₁) ∈ sepPairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hyT', Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset y T'))⟩, hD₁_sep⟩
          have hle := hC₁_min (y, D₁) hD₁_mem
          have hlt : D₁.card < C₁.card := (Finset.card_le_card hD₁_sub).trans_lt (Finset.card_erase_lt_of_mem hyC₁)
          dsimp only at hle; omega
        -- Pick minimal `(c₂, C₂)` with `IsSep c₂ C₂`, `c₂ ∉ C₁`, `Disjoint C₁ C₂`.
        let sep2 : Finset (V × Finset V) :=
          sepPairs.filter (fun p => p.1 ∉ C₁ ∧ Disjoint C₁ p.2)
        have hsep2_ne : sep2.Nonempty := by
          let B₁ : Finset V := (T'.erase c₁) \ C₁
          have hB₁_ne : B₁.Nonempty := Finset.sdiff_nonempty.mpr fun h => hC₁.2.2.1.not_subset h
          have hB₁_sep : IsSep c₁ B₁ := by
            refine ⟨hC₁.1, hB₁_ne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩, ?_⟩
            · obtain ⟨u, hu⟩ := hC₁.2.1
              have huB₁ : u ∈ B₁ := hEq.symm ▸ hC₁.2.2.1.subset hu
              exact (Finset.mem_sdiff.mp huB₁).2 hu
            · intro u hu v hv hadj
              refine Finset.mem_sdiff.mpr ⟨hv, fun hvC₁ => ?_⟩
              exact (Finset.mem_sdiff.mp hu).2 (hC₁.2.2.2 v hvC₁ u (Finset.mem_sdiff.mp hu).1 hadj.symm)
          refine ⟨(c₁, B₁), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hC₁.1, Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset c₁ T'))⟩, hB₁_sep⟩,
            fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl, Finset.disjoint_sdiff⟩⟩
        obtain ⟨⟨c₂, C₂⟩, hC₂_mem, hC₂_min⟩ := Finset.exists_min_image sep2 (fun p => p.2.card) hsep2_ne
        have hC₂ : IsSep c₂ C₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hC₂_mem).1).2
        have hc₂_notC₁ : c₂ ∉ C₁ := (Finset.mem_filter.mp hC₂_mem).2.1
        have hdisj_C₁C₂ : Disjoint C₁ C₂ := (Finset.mem_filter.mp hC₂_mem).2.2
        have hc₁_notC₂ : c₁ ∉ C₂ := by
          intro hc₁C₂
          obtain ⟨u, huC₁, huc₁⟩ := hex_bdy_nbr T' c₁ C₁ hT'_conn hC₁.1 hC₁.2.1 hC₁.2.2.1.subset hC₁.2.2.2
          have hu_Tc₂ : u ∈ T'.erase c₂ := Finset.mem_erase.mpr
            ⟨fun h => hc₂_notC₁ (h ▸ huC₁), (Finset.mem_erase.mp (hC₁.2.2.1.subset huC₁)).2⟩
          exact Finset.disjoint_left.mp hdisj_C₁C₂ huC₁ (hC₂.2.2.2 c₁ hc₁C₂ u hu_Tc₂ huc₁.symm)
        have hC₂_notcut : ∀ z ∈ C₂, ∀ u ∈ T'.erase z, ∀ v ∈ T'.erase z, undirReach D (T'.erase z) u v := by
          intro z hzC₂
          by_contra hnc; push Not at hnc
          have hzT' : z ∈ T' := (Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).2
          have hc₂_ne_z : c₂ ≠ z := (Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).1.symm
          have hc₂_Tz : c₂ ∈ T'.erase z := Finset.mem_erase.mpr ⟨hc₂_ne_z, hC₂.1⟩
          let D₀ : Finset V := (T'.erase z).filter (fun w => undirReach D (T'.erase z) c₂ w)
          let D₁ : Finset V := (T'.erase z) \ D₀
          have hD₁_ne : D₁.Nonempty := by
            rcases hnc with ⟨u, hu, v, hv, huv⟩
            by_cases hu0 : u ∈ D₀
            · refine ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun hv0 => huv ?_⟩⟩
              exact (undirReach_symm (Finset.mem_filter.mp hu0).2).trans (Finset.mem_filter.mp hv0).2
            · exact ⟨u, Finset.mem_sdiff.mpr ⟨hu, hu0⟩⟩
          have hrest_in_D₀ : T' \ C₂ ⊆ D₀ := by
            intro w hw
            have hw_Tz : w ∈ T'.erase z :=
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hzC₂), (Finset.mem_sdiff.mp hw).1⟩
            refine Finset.mem_filter.mpr ⟨hw_Tz, undirReach_mono (fun q hq =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hzC₂), (Finset.mem_sdiff.mp hq).1⟩) ?_⟩
            exact undirReach_avoid_component (Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => (Finset.mem_erase.mp (hC₂.2.2.1.subset h)).1 rfl⟩)
              (fun u hu q hq hadj => by
                by_cases hqc : q = c₂
                · exact Or.inr hqc
                · exact Or.inl (hC₂.2.2.2 u hu q (Finset.mem_erase.mpr ⟨hqc, hq⟩) hadj))
              (Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => (Finset.mem_erase.mp (hC₂.2.2.1.subset h)).1 rfl⟩)
              hw (hT'_conn c₂ hC₂.1 w (Finset.mem_sdiff.mp hw).1)
          have hD₁_sub : D₁ ⊆ C₂.erase z := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwTz, hwNot0⟩
            refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwTz).1, ?_⟩
            by_contra hnotC₂
            exact hwNot0 (hrest_in_D₀ (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hwTz).2, hnotC₂⟩))
          have hD₁_sep : IsSep z D₁ := by
            refine ⟨hzT', hD₁_ne, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩, ?_⟩
            · have hc₂_D₁ : c₂ ∈ D₁ := hEq.symm ▸ hc₂_Tz
              exact (Finset.mem_sdiff.mp hc₂_D₁).2 (Finset.mem_filter.mpr ⟨hc₂_Tz, Relation.ReflTransGen.refl⟩)
            · intro u hu v hv hadj
              refine Finset.mem_sdiff.mpr ⟨hv, fun hv0 => (Finset.mem_sdiff.mp hu).2 ?_⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,
                Relation.ReflTransGen.tail (Finset.mem_filter.mp hv0).2 ⟨hv, (Finset.mem_sdiff.mp hu).1, hadj.symm⟩⟩
          have hD₁_mem : (z, D₁) ∈ sep2 := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨hzT', Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (Finset.erase_subset z T'))⟩, hD₁_sep⟩,
              Finset.disjoint_right.mp hdisj_C₁C₂ hzC₂,
              hdisj_C₁C₂.mono_right (hD₁_sub.trans (Finset.erase_subset z C₂))⟩
          have hle := hC₂_min (z, D₁) hD₁_mem
          have hlt : D₁.card < C₂.card := (Finset.card_le_card hD₁_sub).trans_lt (Finset.card_erase_lt_of_mem hzC₂)
          dsimp only at hle; omega
        -- Since `T` is 2-connected, `a` has neighbors `y ∈ C₁` and `z ∈ C₂`!
        have hex_a_nbr : ∀ c C, IsSep c C → ∃ y ∈ C, D.adj y a ∨ D.adj a y := by
          intro c C hC
          have hcT : c ∈ T := (Finset.mem_erase.mp hC.1).2
          have ha_Tc : a ∈ T.erase c := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hC.1).1.symm, haT⟩
          obtain ⟨u₀, hu₀⟩ := hC.2.1
          have hu₀_Tc : u₀ ∈ T.erase c :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hC.2.2.1.subset hu₀)).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp (hC.2.2.1.subset hu₀)).2).2⟩
          obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
            (undirReach_iff_exists_walkLen hu₀_Tc).mp (hcut c hcT u₀ hu₀_Tc a ha_Tc)
          have hex_out : ∃ i ≤ k, f i ∉ C :=
            ⟨k, le_rfl, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hC.2.2.1.subset h)).2).1 hfk⟩
          let i := Nat.find hex_out
          rcases Nat.find_spec hex_out with ⟨hik, hfiNotC⟩
          have hi_pos : 0 < i := by
            by_contra h0; have hi0 : i = 0 := by omega
            exact hfiNotC (by change f i ∈ C; rw [hi0, hf0]; exact hu₀)
          have hprevC : f (i - 1) ∈ C := by
            by_contra hnot
            exact Nat.find_min hex_out (show i - 1 < i by omega) ⟨by omega, hnot⟩
          have hadj : D.adj (f (i - 1)) (f i) ∨ D.adj (f i) (f (i - 1)) := by
            simpa [show i - 1 + 1 = i by omega] using hfstep (i - 1) (by omega)
          have hfi_a : f i = a := by
            by_contra hnea
            have hfi_Tc : f i ∈ T'.erase c :=
              Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hfS i hik)).1,
                Finset.mem_erase.mpr ⟨hnea, (Finset.mem_erase.mp (hfS i hik)).2⟩⟩
            exact hfiNotC (hC.2.2.2 (f (i - 1)) hprevC (f i) hfi_Tc hadj)
          exact ⟨f (i - 1), hprevC, hfi_a ▸ hadj⟩
        obtain ⟨y, hyC₁, hya⟩ := hex_a_nbr c₁ C₁ hC₁
        obtain ⟨z, hzC₂, hza⟩ := hex_a_nbr c₂ C₂ hC₂
        have hyT' : y ∈ T' := (Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).2
        have hzT' : z ∈ T' := (Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).2
        have hyT : y ∈ T := (Finset.mem_erase.mp hyT').2
        have hzT : z ∈ T := (Finset.mem_erase.mp hzT').2
        have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hdisj_C₁C₂ hyC₁ (h ▸ hzC₂)
        have hno_yz : ¬ D.adj y z ∧ ¬ D.adj z y := by
          have hz_Tc₁ : z ∈ T'.erase c₁ := Finset.mem_erase.mpr ⟨fun h => hc₁_notC₂ (h ▸ hzC₂), hzT'⟩
          exact ⟨fun h => Finset.disjoint_left.mp hdisj_C₁C₂ (hC₁.2.2.2 y hyC₁ z hz_Tc₁ (Or.inl h)) hzC₂,
            fun h => Finset.disjoint_left.mp hdisj_C₁C₂ (hC₁.2.2.2 y hyC₁ z hz_Tc₁ (Or.inr h)) hzC₂⟩
        -- Prove `T \ {y, z}` is connected!
        let Srem : Finset V := T \ {y, z}
        let M : Finset V := T' \ (C₁ ∪ C₂)
        have hc₁M : c₁ ∈ M := Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact (Finset.mem_erase.mp (hC₁.2.2.1.subset h1)).1 rfl
          · exact hc₁_notC₂ h2⟩
        have hc₂M : c₂ ∈ M := Finset.mem_sdiff.mpr ⟨hC₂.1, fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hc₂_notC₁ h1
          · exact (Finset.mem_erase.mp (hC₂.2.2.1.subset h2)).1 rfl⟩
        have hM_sub : M ⊆ Srem := fun v hv => by
          rcases Finset.mem_sdiff.mp hv with ⟨hvT', hvNot⟩
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hvT').2, fun h => ?_⟩
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact hvNot (Finset.mem_union_left C₂ hyC₁)
          · exact hvNot (Finset.mem_union_right C₁ (Finset.mem_singleton.mp h1 ▸ hzC₂))
        have hM_conn : ∀ u ∈ M, ∀ v ∈ M, undirReach D M u v := by
          have hT1_conn : ∀ u ∈ T' \ C₁, ∀ v ∈ T' \ C₁, undirReach D (T' \ C₁) u v := fun u hu v hv =>
            undirReach_avoid_component (Finset.mem_sdiff.mpr ⟨hC₁.1, fun h => (Finset.mem_erase.mp (hC₁.2.2.1.subset h)).1 rfl⟩)
              (fun p hp q hq hadj => by
                by_cases hqc : q = c₁; exact Or.inr hqc
                exact Or.inl (hC₁.2.2.2 p hp q (Finset.mem_erase.mpr ⟨hqc, hq⟩) hadj))
              hu hv (hT'_conn u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
          have hM_eq : M = (T' \ C₁) \ C₂ := by
            ext v; simp only [M, Finset.mem_sdiff, Finset.mem_union, not_or]; tauto
          intro u hu v hv
          rw [hM_eq] at hu hv ⊢
          refine undirReach_avoid_component
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hC₂.1, hc₂_notC₁⟩,
              fun h => (Finset.mem_erase.mp (hC₂.2.2.1.subset h)).1 rfl⟩)
            (fun p hp q hq hadj => by
              by_cases hqc : q = c₂; exact Or.inr hqc
              exact Or.inl (hC₂.2.2.2 p hp q (Finset.mem_erase.mpr ⟨hqc, (Finset.mem_sdiff.mp hq).1⟩) hadj))
            hu hv (hT1_conn u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
        have hreach_c1_in_Srem : ∀ v ∈ T' \ {y, z}, undirReach D Srem v c₁ := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvT', hvNotYZ⟩
          have hvy : v ≠ y := fun h => hvNotYZ (by rw [h]; exact Finset.mem_insert_self y _)
          have hvz : v ≠ z := fun h => hvNotYZ (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
          by_cases hvC₁ : v ∈ C₁
          · have hsub1 : insert c₁ (C₁.erase y) ⊆ Srem := by
              intro q hq
              rcases Finset.mem_insert.mp hq with rfl | hq1
              · exact hM_sub hc₁M
              · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hC₁.2.2.1.subset (Finset.mem_erase.mp hq1).2)).2).2, fun h => ?_⟩
                rcases Finset.mem_insert.mp h with rfl | h1
                · exact (Finset.mem_erase.mp hq1).1 rfl
                · exact Finset.disjoint_left.mp hdisj_C₁C₂ (Finset.mem_erase.mp hq1).2 (Finset.mem_singleton.mp h1 ▸ hzC₂)
            have hc₁_Ty : c₁ ∈ T'.erase y := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp (hC₁.2.2.1.subset hyC₁)).1.symm, hC₁.1⟩
            have hv_Ty : v ∈ T'.erase y := Finset.mem_erase.mpr ⟨hvy, hvT'⟩
            obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
              (undirReach_iff_exists_walkLen hv_Ty).mp (hC₁_notcut y hyC₁ v hv_Ty c₁ hc₁_Ty)
            have hex_c : ∃ i ≤ k, f i = c₁ := ⟨k, le_rfl, hfk⟩
            let i := Nat.find hex_c
            rcases Nat.find_spec hex_c with ⟨hik, hfic⟩
            have hall : ∀ j ≤ i, f j ∈ insert c₁ (C₁.erase y) := by
              intro j hj
              induction j with
              | zero => rw [hf0]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvy, hvC₁⟩)
              | succ j' ihj =>
                by_cases hEq : j' + 1 = i
                · rw [hEq, hfic]; exact Finset.mem_insert_self c₁ _
                · have hj'_ne : f j' ≠ c₁ := fun h => Nat.find_min hex_c (show j' < i by omega) ⟨by omega, h⟩
                  have hj'_C₁ : f j' ∈ C₁ := (Finset.mem_erase.mp ((Finset.mem_insert.mp (ihj (by omega))).resolve_left hj'_ne)).2
                  have hnext_ne : f (j' + 1) ≠ c₁ := fun h => Nat.find_min hex_c (show j' + 1 < i by omega) ⟨by omega, h⟩
                  have hnext_Tc₁ : f (j' + 1) ∈ T'.erase c₁ :=
                    Finset.mem_erase.mpr ⟨hnext_ne, (Finset.mem_erase.mp (hfS (j' + 1) (by omega))).2⟩
                  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp (hfS (j' + 1) (by omega))).1,
                      hC₁.2.2.2 (f j') hj'_C₁ (f (j' + 1)) hnext_Tc₁ (hfstep j' (by omega))⟩)
            have hreach_sub : undirReach D (insert c₁ (C₁.erase y)) v c₁ :=
              (undirReach_iff_exists_walkLen (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvy, hvC₁⟩))).mpr
                ⟨i, f, hf0, hfic, hall, fun j hj => hfstep j (by omega)⟩
            exact undirReach_mono hsub1 hreach_sub
          · by_cases hvC₂ : v ∈ C₂
            · have hsub2 : insert c₂ (C₂.erase z) ⊆ Srem := by
                intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hq2
                · exact hM_sub hc₂M
                · refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (hC₂.2.2.1.subset (Finset.mem_erase.mp hq2).2)).2).2, fun h => ?_⟩
                  rcases Finset.mem_insert.mp h with rfl | h1
                  · exact Finset.disjoint_left.mp hdisj_C₁C₂ hyC₁ (Finset.mem_erase.mp hq2).2
                  · exact (Finset.mem_erase.mp hq2).1 (Finset.mem_singleton.mp h1)
              have hc₂_Tz : c₂ ∈ T'.erase z := Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp (hC₂.2.2.1.subset hzC₂)).1.symm, hC₂.1⟩
              have hv_Tz : v ∈ T'.erase z := Finset.mem_erase.mpr ⟨hvz, hvT'⟩
              obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ :=
                (undirReach_iff_exists_walkLen hv_Tz).mp (hC₂_notcut z hzC₂ v hv_Tz c₂ hc₂_Tz)
              have hex_c : ∃ i ≤ k, f i = c₂ := ⟨k, le_rfl, hfk⟩
              let i := Nat.find hex_c
              rcases Nat.find_spec hex_c with ⟨hik, hfic⟩
              have hall : ∀ j ≤ i, f j ∈ insert c₂ (C₂.erase z) := by
                intro j hj
                induction j with
                | zero => rw [hf0]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvz, hvC₂⟩)
                | succ j' ihj =>
                  by_cases hEq : j' + 1 = i
                  · rw [hEq, hfic]; exact Finset.mem_insert_self c₂ _
                  · have hj'_ne : f j' ≠ c₂ := fun h => Nat.find_min hex_c (show j' < i by omega) ⟨by omega, h⟩
                    have hj'_C₂ : f j' ∈ C₂ := (Finset.mem_erase.mp ((Finset.mem_insert.mp (ihj (by omega))).resolve_left hj'_ne)).2
                    have hnext_ne : f (j' + 1) ≠ c₂ := fun h => Nat.find_min hex_c (show j' + 1 < i by omega) ⟨by omega, h⟩
                    have hnext_Tc₂ : f (j' + 1) ∈ T'.erase c₂ :=
                      Finset.mem_erase.mpr ⟨hnext_ne, (Finset.mem_erase.mp (hfS (j' + 1) (by omega))).2⟩
                    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                      ⟨(Finset.mem_erase.mp (hfS (j' + 1) (by omega))).1,
                        hC₂.2.2.2 (f j') hj'_C₂ (f (j' + 1)) hnext_Tc₂ (hfstep j' (by omega))⟩)
              have hreach_c2 : undirReach D Srem v c₂ := undirReach_mono hsub2
                ((undirReach_iff_exists_walkLen (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvz, hvC₂⟩))).mpr
                  ⟨i, f, hf0, hfic, hall, fun j hj => hfstep j (by omega)⟩)
              exact hreach_c2.trans (undirReach_mono hM_sub (hM_conn c₂ hc₂M c₁ hc₁M))
            · have hvM : v ∈ M := Finset.mem_sdiff.mpr ⟨hvT', fun h => by
                rcases Finset.mem_union.mp h with h1 | h2; exact hvC₁ h1; exact hvC₂ h2⟩
              exact undirReach_mono hM_sub (hM_conn v hvM c₁ hc₁M)
        -- Since `totDegOn T a = Δ ≥ 3`, `a` has a neighbor `w ∈ T' \ {y, z}`!
        have hex_w : ∃ w ∈ T' \ {y, z}, D.adj a w ∨ D.adj w a := by
          have hsub : D.undirNbrsOn T a \ {y, z} ⊆ T' \ {y, z} := by
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNot⟩
            rcases D.mem_undirNbrsOn.mp hwN with ⟨hwT, hadj⟩
            have hwa : w ≠ a := by rintro rfl; rcases hadj with h | h <;> exact D.loopless w h
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwa, hwT⟩, hwNot⟩
          have hpos : 0 < (D.undirNbrsOn T a \ {y, z}).card := by
            have h1 := Finset.card_sdiff_add_card_inter (D.undirNbrsOn T a) {y, z}
            have h2 : (D.undirNbrsOn T a ∩ {y, z}).card ≤ ({y, z} : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_right
            have h3 : ({y, z} : Finset V).card = 2 := Finset.card_pair hyz
            have h4 : (D.undirNbrsOn T a).card = Δ := hreg a haT
            omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          exact ⟨w, hsub hw, (D.mem_undirNbrsOn.mp (Finset.mem_sdiff.mp hw).1).2⟩
        rcases hex_w with ⟨w, hw, haw⟩
        have haSrem : a ∈ Srem := Finset.mem_sdiff.mpr ⟨haT, fun h => by
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact (Finset.mem_erase.mp hyT').1 rfl
          · exact (Finset.mem_erase.mp hzT').1 (Finset.mem_singleton.mp h1).symm⟩
        have hwSrem : w ∈ Srem := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2, (Finset.mem_sdiff.mp hw).2⟩
        have hc1_a : undirReach D Srem c₁ a :=
          (undirReach_symm (hreach_c1_in_Srem w hw)).trans
            (Relation.ReflTransGen.single ⟨hwSrem, haSrem, haw.symm⟩)
        refine ⟨a, haT, y, hyT, z, hzT, hyz,
          D.mem_undirNbrsOn.mpr ⟨hyT, hya.symm⟩, D.mem_undirNbrsOn.mpr ⟨hzT, hza.symm⟩,
          hno_yz.1, hno_yz.2, fun v hv => ?_⟩
        by_cases hva : v = a
        · rw [hva]; exact Relation.ReflTransGen.refl
        · have hv' : v ∈ T' \ {y, z} := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hva, (Finset.mem_sdiff.mp hv).1⟩, (Finset.mem_sdiff.mp hv).2⟩
          exact (hreach_c1_in_Srem v hv').trans hc1_a
      · -- Subcase 2a: `T' = T.erase a` is 2-connected! Pick non-neighbor `b` of `a` at distance 2.
        have hT'_2conn : ∀ c ∈ T', ∀ u ∈ T'.erase c, ∀ v ∈ T'.erase c, undirReach D (T'.erase c) u v := by
          intro c hcT'
          by_contra hnc; push Not at hnc
          rcases hnc with ⟨u, hu, v, hv, huv⟩
          let C : Finset V := (T'.erase c).filter (fun w => undirReach D (T'.erase c) u w)
          apply hsep
          refine ⟨c, C, hcT', ⟨u, Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩⟩,
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun hEq => ?_⟩,
            fun p hp q hq hadj => Finset.mem_filter.mpr ⟨hq,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hp).2 ⟨Finset.filter_subset _ _ hp, hq, hadj⟩⟩⟩
          exact huv (Finset.mem_filter.mp (hEq.symm ▸ hv)).2
        let NonNbrs : Finset V := T' \ D.undirNbrsOn T a
        have hNN_ne : NonNbrs.Nonempty := by
          have hpos : 0 < NonNbrs.card := by
            have h1 : NonNbrs.card + (T' ∩ D.undirNbrsOn T a).card = T'.card :=
              Finset.card_sdiff_add_card_inter T' (D.undirNbrsOn T a)
            have h2 : (T' ∩ D.undirNbrsOn T a).card ≤ (D.undirNbrsOn T a).card :=
              Finset.card_le_card Finset.inter_subset_right
            have h3 : T'.card = T.card - 1 := Finset.card_erase_of_mem haT
            have h4 : (D.undirNbrsOn T a).card = Δ := hreg a haT
            omega
          exact Finset.card_pos.mp hpos
        obtain ⟨b₀, hb₀⟩ := hNN_ne
        have hb₀T : b₀ ∈ T := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb₀).1).2
        obtain ⟨k, f, hf0, hfk, hfS, hfstep⟩ := (undirReach_iff_exists_walkLen haT).mp (hconn a haT b₀ hb₀T)
        have hex_nn : ∃ i ≤ k, f i ∈ NonNbrs := ⟨k, le_rfl, hfk.symm ▸ hb₀⟩
        let i := Nat.find hex_nn
        rcases Nat.find_spec hex_nn with ⟨hik, hfiNN⟩
        have hfiT' : f i ∈ T' := (Finset.mem_sdiff.mp hfiNN).1
        have hfi_ne_a : f i ≠ a := (Finset.mem_erase.mp hfiT').1
        have hfi_notN : f i ∉ D.undirNbrsOn T a := (Finset.mem_sdiff.mp hfiNN).2
        have hi2 : 2 ≤ i := by
          by_contra hlt
          have hcases : i = 0 ∨ i = 1 := by omega
          rcases hcases with hi0 | hi1
          · exact hfi_ne_a (by rw [hi0, hf0])
          · exact hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2,
              by rw [hi1, ← hf0]; exact hfstep 0 (by omega)⟩)
        let x := f (i - 1)
        let b := f i
        have hxNotNN : x ∉ NonNbrs := fun h => Nat.find_min hex_nn (show i - 1 < i by omega) ⟨by omega, h⟩
        have hxT : x ∈ T := hfS (i - 1) (by omega)
        have hxb : D.adj x b ∨ D.adj b x := by
          simpa [x, b, show i - 1 + 1 = i by omega] using hfstep (i - 1) (by omega)
        have hxa_ne : x ≠ a := by
          intro h; rw [h] at hxb
          exact hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, hxb⟩)
        have hxN_a : x ∈ D.undirNbrsOn T a := by
          by_contra hnot
          exact hxNotNN (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxa_ne, hxT⟩, hnot⟩)
        have hx_ne_b : x ≠ b := by
          intro h; rw [h] at hxb; rcases hxb with h1 | h1 <;> exact D.loopless b h1
        have hrem_eq : T \ {a, b} = T'.erase b := by
          ext v; simp only [T', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]; tauto
        refine ⟨x, hxT, a, haT, b, (Finset.mem_erase.mp hfiT').2, hfi_ne_a.symm,
          D.mem_undirNbrsOn.mpr ⟨haT, (D.mem_undirNbrsOn.mp hxN_a).2.symm⟩,
          D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, hxb⟩,
          fun h => hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, Or.inl h⟩),
          fun h => hfi_notN (D.mem_undirNbrsOn.mpr ⟨(Finset.mem_erase.mp hfiT').2, Or.inr h⟩),
          fun v hv => ?_⟩
        rw [hrem_eq] at hv ⊢
        exact hT'_2conn b hfiT' v hv x (Finset.mem_erase.mpr ⟨hx_ne_b, Finset.mem_erase.mpr ⟨hxa_ne, hxT⟩⟩)
    -- Apply `greedy_extend_to_root` with cherry `(x, y, z)` and `A = {y, z}`!
    rcases hex_cherry with ⟨x, hxT, y, hyT, z, hzT, hyz, hyN, hzN, hnoyz, hnozy, hrem_conn⟩
    have hx_notA : x ∉ ({y, z} : Finset V) := by
      intro h; rcases Finset.mem_insert.mp h with rfl | h1
      · rcases (D.mem_undirNbrsOn.mp hyN).2 with h | h <;> exact D.loopless x h
      · rw [Finset.mem_singleton.mp h1] at hzN
        rcases (D.mem_undirNbrsOn.mp hzN).2 with h | h <;> exact D.loopless z h
    have hA_sub : ({y, z} : Finset V) ⊆ T := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | h1
      · exact hyT
      · rw [Finset.mem_singleton.mp h1]; exact hzT
    obtain ⟨col, _, hcol⟩ := greedy_extend_to_root D hΔ1 T hxT (T \ {y, z}).card {y, z}
      (fun _ => ⟨0, by omega⟩) hA_sub hx_notA rfl
      (fun u hu v hv hadj => by
        rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
        · exact False.elim (D.loopless _ hadj)
        · exact False.elim (hnoyz (Finset.mem_singleton.mp hv1 ▸ hadj))
        · exact False.elim (hnozy (Finset.mem_singleton.mp hu1 ▸ hadj))
        · rw [Finset.mem_singleton.mp hu1, Finset.mem_singleton.mp hv1] at hadj
          exact False.elim (D.loopless z hadj))
      (fun v hv => (hreg v (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).1).le)
      hrem_conn
      (Or.inr ⟨(hreg x hxT).le, y, Finset.mem_insert_self y _, z,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self z), hyz, hyN, hzN, rfl⟩)
    exact ⟨col, hcol⟩


end KernelPerfectionAndBrooks

end Digraph

export Digraph (isKernelPerfect_of_bipartite isKernelPerfect_union_of_no_arcs_into
  exists_proper_coloring_of_inDegOn_le brooks_regular_coloring)

/-! ## Section 6: Loop-Allowed Digraphs & Two-Color Hole-Rotation with Self-Loops -/

section TwoColorLoops

/-- A directed graph on `α` allowing self-loops (counted once in each degree direction). -/
structure LoopDigraph (α : Type*) where
  /-- Directed adjacency `u → v` (loops `u → u` allowed). -/
  adj : α → α → Prop

namespace LoopDigraph

variable {α : Type*}

/-- In-neighbors of `v` inside `S`. -/
noncomputable def inNbrsOn (G : LoopDigraph α) (S : Finset α) (v : α) : Finset α :=
  S.filter (fun u => G.adj u v)

/-- Out-neighbors of `v` inside `S`. -/
noncomputable def outNbrsOn (G : LoopDigraph α) (S : Finset α) (v : α) : Finset α :=
  S.filter (fun u => G.adj v u)

/-- In-degree of `v` inside `S` (a loop at `v ∈ S` contributes `1`). -/
noncomputable def inDegOn (G : LoopDigraph α) (S : Finset α) (v : α) : ℕ :=
  (G.inNbrsOn S v).card

/-- Out-degree of `v` inside `S` (a loop at `v ∈ S` contributes `1`). -/
noncomputable def outDegOn (G : LoopDigraph α) (S : Finset α) (v : α) : ℕ :=
  (G.outNbrsOn S v).card

/-- Global in-degree of `v`. -/
noncomputable def inDeg [Fintype α] (G : LoopDigraph α) (v : α) : ℕ :=
  G.inDegOn Finset.univ v

/-- Step relation restricted to `S`. -/
def stepIn (G : LoopDigraph α) (S : Finset α) (x y : α) : Prop :=
  x ∈ S ∧ y ∈ S ∧ G.adj x y

/-- Acyclicity on `S` (forbids all directed closed walks of length `≥ 1`, including loops). -/
def IsAcyclic (G : LoopDigraph α) (S : Finset α) : Prop :=
  ∀ v, ¬ Relation.TransGen (G.stepIn S) v v

/-- Directed reachability `u ⇝ v` in `G`. -/
def Reaches (G : LoopDigraph α) (u v : α) : Prop :=
  Relation.ReflTransGen G.adj u v

/-- Underlying simple undirected adjacency (irreflexive, symmetric). -/
def undirSimple (G : LoopDigraph α) (u v : α) : Prop :=
  u ≠ v ∧ (G.adj u v ∨ G.adj v u)

/-- Undirected reachability inside `S` via `undirSimple`. -/
def undirReach (G : LoopDigraph α) (S : Finset α) (u v : α) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ G.undirSimple x y) u v

/-- Simple undirected path in `S` under `undirSimple`. -/
def IsSimplePath (G : LoopDigraph α) (S : Finset α) (L : List α) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∈ S) ∧ ∀ (i : ℕ) (hi : i + 1 < L.length), G.undirSimple L[i] L[i + 1]

/-- Vertices carrying a self-loop in `G`. -/
noncomputable def loops [Fintype α] (G : LoopDigraph α) : Finset α :=
  Finset.univ.filter (fun v => G.adj v v)

lemma mem_inNbrsOn {G : LoopDigraph α} {S : Finset α} {v u : α} :
    u ∈ G.inNbrsOn S v ↔ u ∈ S ∧ G.adj u v := by
  simp [inNbrsOn]

lemma mem_outNbrsOn {G : LoopDigraph α} {S : Finset α} {v u : α} :
    u ∈ G.outNbrsOn S v ↔ u ∈ S ∧ G.adj v u := by
  simp [outNbrsOn]

lemma mem_loops [Fintype α] {G : LoopDigraph α} {v : α} :
    v ∈ G.loops ↔ G.adj v v := by
  simp [loops]

lemma sum_outDegOn_eq_sum_inDegOn (G : LoopDigraph α) (S : Finset α) :
    ∑ v ∈ S, G.outDegOn S v = ∑ v ∈ S, G.inDegOn S v := by
  simp only [outDegOn, inDegOn, outNbrsOn, inNbrsOn, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

lemma undirSimple_symm {G : LoopDigraph α} {u v : α} (h : G.undirSimple u v) : G.undirSimple v u :=
  ⟨h.1.symm, h.2.symm⟩

lemma isAcyclic_mono {G : LoopDigraph α} {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂)
    (hA : G.IsAcyclic S₂) : G.IsAcyclic S₁ := by
  intro v hv
  have hlift : ∀ {a b}, Relation.TransGen (G.stepIn S₁) a b → Relation.TransGen (G.stepIn S₂) a b := by
    intro a b hab
    induction hab with
    | single hxy => exact Relation.TransGen.single ⟨h hxy.1, h hxy.2.1, hxy.2.2⟩
    | tail _ hbc ih => exact Relation.TransGen.tail ih ⟨h hbc.1, h hbc.2.1, hbc.2.2⟩
  exact hA v (hlift hv)

lemma isAcyclic_empty (G : LoopDigraph α) : G.IsAcyclic ∅ := by
  intro v hv
  cases hv with
  | single h => exact Finset.notMem_empty _ h.1
  | tail _ h => exact Finset.notMem_empty _ h.2.1

/-- If `S` is `G`-acyclic and `v` has no `G`-in-neighbor in `insert v S` (in particular no loop),
then `insert v S` is `G`-acyclic. -/
lemma isAcyclic_insert_of_no_in [DecidableEq α] {G : LoopDigraph α} {S : Finset α} {v : α}
    (hA : G.IsAcyclic S) (hin : ∀ u ∈ insert v S, ¬ G.adj u v) :
    G.IsAcyclic (insert v S) := by
  have no_in : ∀ {x y : α}, G.stepIn (insert v S) x y → y ≠ v := by
    intro x y hxy hy
    subst hy
    exact hin x hxy.1 hxy.2.2
  have lift : ∀ {a b : α}, Relation.TransGen (G.stepIn (insert v S)) a b →
      a ≠ v → Relation.TransGen (G.stepIn S) a b := by
    intro a b h ha
    induction h with
    | @single b hab =>
      have hb : b ≠ v := no_in hab
      exact Relation.TransGen.single
        ⟨(Finset.mem_insert.mp hab.1).resolve_left ha,
          (Finset.mem_insert.mp hab.2.1).resolve_left hb, hab.2.2⟩
    | @tail b c hpath hbc ih =>
      have hb : c ≠ v := no_in hbc
      have hmid : b ≠ v := by
        cases hpath with
        | single h1 => exact no_in h1
        | tail _ h1 => exact no_in h1
      exact Relation.TransGen.tail ih
        ⟨(Finset.mem_insert.mp hbc.1).resolve_left hmid,
          (Finset.mem_insert.mp hbc.2.1).resolve_left hb, hbc.2.2⟩
  intro x hx
  have hx_ne : x ≠ v := by
    cases hx with
    | single h => exact no_in h
    | tail _ h => exact no_in h
  exact hA x (lift hx hx_ne)

/-- If `S` is `G`-acyclic and `insert v S` is NOT `G`-acyclic, then either `v` has a loop
or there exist `r_in, r_out ∈ S` with `r_in → v → r_out` and `r_out ⇝ r_in` inside `S`. -/
lemma cycle_witness_of_not_isAcyclic_insert [DecidableEq α] {G : LoopDigraph α}
    {S : Finset α} {v : α} (hA : G.IsAcyclic S) (hnot : ¬ G.IsAcyclic (insert v S)) :
    G.adj v v ∨
      ∃ r_in ∈ S, ∃ r_out ∈ S, G.adj r_in v ∧ G.adj v r_out ∧
        Relation.ReflTransGen (G.stepIn S) r_out r_in := by
  by_cases hloop : G.adj v v
  · exact Or.inl hloop
  · right
    unfold IsAcyclic at hnot
    push Not at hnot
    rcases hnot with ⟨x, hx⟩
    have hv_cyc : Relation.TransGen (G.stepIn (insert v S)) v v := by
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := Digraph.transGen_iff_exists_walk.mp hx
      have hex_v : ∃ i < k, f i = v := by
        by_contra hnone
        push Not at hnone
        apply hA x
        rw [Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ?_⟩
        have h1 := hstep i hi
        have hfi_ne : f i ≠ v := hnone i hi
        have hfi1_ne : f (i + 1) ≠ v := by
          by_cases hlt : i + 1 < k
          · exact hnone (i + 1) hlt
          · have : i + 1 = k := by omega
            rw [this, hfk, ← hf0]; exact hnone 0 hk
        exact ⟨(Finset.mem_insert.mp h1.1).resolve_left hfi_ne,
          (Finset.mem_insert.mp h1.2.1).resolve_left hfi1_ne, h1.2.2⟩
      rcases hex_v with ⟨i₀, hi₀, hfi₀⟩
      let g : ℕ → α := fun t => f ((i₀ + t) % k)
      rw [Digraph.transGen_iff_exists_walk]
      refine ⟨k, g, hk, ?_, ?_, fun t _ => ?_⟩
      · simp [g, Nat.mod_eq_of_lt hi₀, hfi₀]
      · simp [g, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀, hfi₀]
      · have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
        by_cases hlast : (i₀ + t) % k + 1 < k
        · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
            have heq : i₀ + (t + 1) = (i₀ + t) + 1 := by omega
            rw [heq]
            conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
            rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
          simpa only [g, hmod] using hstep ((i₀ + t) % k) hlt
        · have hlast' : (i₀ + t) % k + 1 = k := by omega
          have hmod : (i₀ + (t + 1)) % k = 0 := by
            have hdm := Nat.div_add_mod (i₀ + t) k
            have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
            rw [hmul, Nat.mul_mod_right]
          have hs := hstep ((i₀ + t) % k) hlt
          rw [hlast', hfk, ← hf0] at hs
          simpa only [g, hmod] using hs
    have hex_len : ∃ k, 0 < k ∧ ∃ f : ℕ → α, f 0 = v ∧ f k = v ∧
        ∀ i < k, G.stepIn (insert v S) (f i) (f (i + 1)) := by
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := Digraph.transGen_iff_exists_walk.mp hv_cyc
      exact ⟨k, hk, f, hf0, hfk, hstep⟩
    let k := Nat.find hex_len
    rcases Nat.find_spec hex_len with ⟨hk_pos, f, hf0, hfk, hstep⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      have hs := hstep 0 (by omega)
      rw [hf0, show (0 : ℕ) + 1 = k by omega, hfk] at hs
      exact hloop hs.2.2
    have hno_mid : ∀ i, 0 < i → i < k → f i ≠ v := by
      intro i hi0 hik hfv
      exact Nat.find_min hex_len hik ⟨hi0, f, hf0, hfv, fun j hj => hstep j (by omega)⟩
    have hmem_S : ∀ i, 0 < i → i < k → f i ∈ S := fun i hi0 hik =>
      (Finset.mem_insert.mp (hstep i hik).1).resolve_left (hno_mid i hi0 hik)
    refine ⟨f (k - 1), hmem_S (k - 1) (by omega) (by omega),
      f 1, hmem_S 1 (by omega) (by omega), ?_, ?_, ?_⟩
    · have hs := hstep (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, hfk] at hs
      exact hs.2.2
    · have hs := hstep 0 (by omega)
      rw [hf0] at hs
      exact hs.2.2
    · suffices ∀ m, 1 ≤ m → m ≤ k - 1 → Relation.ReflTransGen (G.stepIn S) (f 1) (f m) from
        this (k - 1) (by omega) le_rfl
      intro m hm1 hmk
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.tail (ih (by omega) (by omega))
            ⟨hmem_S m (by omega) (by omega), hmem_S (m + 1) (by omega) (by omega),
              (hstep m (by omega)).2.2⟩

/-- Any undirected walk in `S` yields a list walk from `u` to `w` inside `S`. -/
lemma exists_undirWalk_of_undirReach {G : LoopDigraph α} {S : Finset α} {u w : α}
    (hu : u ∈ S) (hreach : G.undirReach S u w) :
    ∃ L : List α, (∀ x ∈ L, x ∈ S) ∧
      (∀ i (hi : i + 1 < L.length), G.undirSimple L[i] L[i + 1]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = w := by
  induction hreach with
  | refl => exact ⟨[u], by simp [hu], fun _ hi => by simp at hi, List.cons_ne_nil _ _, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨L, hLS, hLadj, hLne, hLhd, hLlast⟩
    refine ⟨L ++ [c], ?_, ?_, List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _),
      by rw [List.head_append_of_ne_nil hLne]; exact hLhd, by simp⟩
    · intro x hx
      rcases List.mem_append.mp hx with hxL | hxc
      · exact hLS x hxL
      · rw [List.mem_singleton.mp hxc]; exact hbc.2.1
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
        exact hLadj i hilt
      · have hi_eq : i + 1 = L.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [show i + 1 - L.length = 0 by omega, List.getElem_singleton]
        have hlast_eq : L[i]'(by omega) = L.getLast hLne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast_eq, hLlast]; exact hbc.2.2

/-- Any undirected walk in `S` from `u` to `w` can be shortened to an INDUCED simple path! -/
lemma exists_induced_simplePath_of_undirReach {G : LoopDigraph α} {S : Finset α} {u w : α}
    (hu : u ∈ S) (hreach : G.undirReach S u w) :
    ∃ L : List α, G.IsSimplePath S L ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i + 2 ≤ j → ¬ G.undirSimple L[i] L[j]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = w := by
  have hex : ∃ n, ∃ L : List α, L.length = n ∧ (∀ x ∈ L, x ∈ S) ∧
      (∀ i (hi : i + 1 < L.length), G.undirSimple L[i] L[i + 1]) ∧
      ∃ (hne : L ≠ []), L.head hne = u ∧ L.getLast hne = w := by
    rcases G.exists_undirWalk_of_undirReach hu hreach with ⟨L, h1, h2, h3⟩
    exact ⟨L.length, L, rfl, h1, h2, h3⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨L, hLlen, hLS, hLadj, hLne, hLhd, hLlast⟩
  have hnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hshort : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → L[i] = L[j] → False := by
      intro i j hi hj hlt heq
      let L' := L.take (i + 1) ++ L.drop (j + 1)
      have htake_len : (L.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
      have hdrop_len : (L.drop (j + 1)).length = L.length - (j + 1) := List.length_drop
      have hL'_lt : L'.length < n := by simp only [L', List.length_append, htake_len, hdrop_len]; omega
      have htake_ne : L.take (i + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
      have hL'_ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
      refine Nat.find_min hex hL'_lt ⟨L', rfl, ?_, ?_, hL'_ne, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hLS x (List.mem_of_mem_take h1)
        · exact hLS x (List.mem_of_mem_drop h2)
      · intro k hk
        have hk_b : k + 1 < i + 1 + (L.length - (j + 1)) := by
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
            simp only [show k + 1 - (L.take (k + 1)).length = 0 by rw [htake_len]; omega,
              Nat.add_zero, heq]
            exact hLadj j (by omega)
          · rw [List.getElem_append_right (by rw [htake_len]; omega),
              List.getElem_append_right (by rw [htake_len]; omega),
              List.getElem_drop, List.getElem_drop]
            convert hLadj (j + 1 + (k - (L.take (i + 1)).length)) (by omega) using 2; omega
      · rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.getElem_take,
          ← List.head_eq_getElem_zero hLne]
        exact hLhd
      · by_cases hdrop : L.drop (j + 1) = []
        · have hj_last : j + 1 = L.length := by
            have := congrArg List.length hdrop; rw [hdrop_len, List.length_nil] at this; omega
          rw [List.getLast_eq_getElem]
          have hidx : L'[L'.length - 1]'(by have := List.length_pos_of_ne_nil hL'_ne; omega) = L[i] := by
            simp only [L', hdrop, List.append_nil, List.getElem_take]
            congr 1; simp only [htake_len]; omega
          rw [hidx, heq, ← hLlast, List.getLast_eq_getElem]; congr 1; omega
        · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop]; exact hLlast
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hshort i j hi hj hlt heq
    · exact hshort j i hj hi hgt heq.symm
  have hind : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i + 2 ≤ j → ¬ G.undirSimple L[i] L[j] := by
    intro i j hi hj hij hadj
    let L' := L.take (i + 1) ++ L.drop j
    have htake_len : (L.take (i + 1)).length = i + 1 := by rw [List.length_take]; omega
    have hdrop_len : (L.drop j).length = L.length - j := List.length_drop
    have hL'_lt : L'.length < n := by simp only [L', List.length_append, htake_len, hdrop_len]; omega
    have htake_ne : L.take (i + 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hdrop_ne : L.drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
    have hL'_ne : L' ≠ [] := List.append_ne_nil_of_left_ne_nil htake_ne _
    refine Nat.find_min hex hL'_lt ⟨L', rfl, ?_, ?_, hL'_ne, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hLS z (List.mem_of_mem_take h1)
      · exact hLS z (List.mem_of_mem_drop h2)
    · intro k hk
      have hk_b : k + 1 < i + 1 + (L.length - j) := by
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
          simp only [show k + 1 - (L.take (k + 1)).length = 0 by rw [htake_len]; omega, Nat.add_zero]
          exact hadj
        · rw [List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_append_right (by rw [htake_len]; omega),
            List.getElem_drop, List.getElem_drop]
          convert hLadj (j + (k - (L.take (i + 1)).length)) (by omega) using 2; omega
    · rw [List.head_append_of_ne_nil htake_ne, List.head_eq_getElem_zero, List.getElem_take,
        ← List.head_eq_getElem_zero hLne]
      exact hLhd
    · rw [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop hdrop_ne]; exact hLlast
  exact ⟨L, ⟨hnodup, hLS, hLadj⟩, hind, hLne, hLhd, hLlast⟩

/-- In any finite connected simple graph on `U` (`2 ≤ U.card`), there exist two distinct non-cut vertices.
Proof: both endpoints of a longest simple path in `U` are non-cut vertices! -/
lemma exists_two_noncut_vertices [DecidableEq α] (G : LoopDigraph α) (U : Finset α)
    (hU2 : 2 ≤ U.card)
    (hconn : ∀ u ∈ U, ∀ w ∈ U, G.undirReach U u w) :
    ∃ x₁ ∈ U, ∃ x₂ ∈ U, x₁ ≠ x₂ ∧
      (∀ u ∈ U.erase x₁, ∀ w ∈ U.erase x₁, G.undirReach (U.erase x₁) u w) ∧
      (∀ u ∈ U.erase x₂, ∀ w ∈ U.erase x₂, G.undirReach (U.erase x₂) u w) := by
  have hex_len2 : ∃ L : List α, G.IsSimplePath U L ∧ 2 ≤ L.length := by
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    obtain ⟨L, hLp, _, hLne, hLhd, hLlast⟩ := G.exists_induced_simplePath_of_undirReach hu (hconn u hu w hw)
    have h2 : 2 ≤ L.length := by
      by_contra hlt
      have h1 : L.length = 1 := by have := List.length_pos_of_ne_nil hLne; omega
      have e1 : L.head hLne = L[0] := List.head_eq_getElem_zero hLne
      have e2 : L.getLast hLne = L[0] := by rw [List.getLast_eq_getElem]; congr 1; omega
      exact huw (hLhd.symm.trans (e1.trans (e2.symm.trans hLlast)))
    exact ⟨L, hLp, h2⟩
  have hlen_le : ∀ L : List α, G.IsSimplePath U L → L.length ≤ U.card := fun L hLp => by
    have hsub : L.toFinset ⊆ U := fun x hx => hLp.2.1 x (List.mem_toFinset.mp hx)
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hLp.1] at hcard
  let lens : Finset ℕ := (Finset.range (U.card + 1)).filter (fun m => ∃ L, G.IsSimplePath U L ∧ L.length = m)
  have hlens_ne : lens.Nonempty := by
    rcases hex_len2 with ⟨L, hLp, _⟩
    exact ⟨L.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hLp)), L, hLp, rfl⟩⟩
  obtain ⟨mMax, hmMax_mem, hmMax⟩ := Finset.exists_max_image lens id hlens_ne
  rcases (Finset.mem_filter.mp hmMax_mem).2 with ⟨P, hPp, hPlen⟩
  have hP2 : 2 ≤ P.length := by
    rcases hex_len2 with ⟨L, hLp, hL2⟩
    have hLmem : L.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hLp)), L, hLp, rfl⟩
    have hle : L.length ≤ mMax := hmMax L.length hLmem
    omega
  have hPmax : ∀ L : List α, G.IsSimplePath U L → L.length ≤ P.length := fun L hLp => by
    have hLmem : L.length ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen_le L hLp)), L, hLp, rfl⟩
    have hle : L.length ≤ mMax := hmMax L.length hLmem
    omega
  have hhead_noncut : ∀ (L : List α) (hLp : G.IsSimplePath U L) (hL2 : 2 ≤ L.length)
      (hLmax : ∀ L', G.IsSimplePath U L' → L'.length ≤ L.length),
      ∀ u ∈ U.erase L[0], ∀ w ∈ U.erase L[0], G.undirReach (U.erase L[0]) u w := by
    intro L hLp hL2 hLmax
    let x := L[0]
    let y := L[1]
    have hxU : x ∈ U := hLp.2.1 x (List.getElem_mem _)
    have hy_ne : y ≠ x := fun h => by
      have hinj := List.nodup_iff_injective_getElem.mp hLp.1
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (@hinj ⟨1, by omega⟩ ⟨0, by omega⟩ h)
      omega
    have hL_reach : ∀ (i : ℕ) (hi : i < L.length), 1 ≤ i → G.undirReach (U.erase x) y L[i] := by
      intro i hi hi1
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases hi0 : i = 0
        · subst hi0; exact Relation.ReflTransGen.refl
        · have hi_ne : L[i]'(by omega) ≠ x := fun h => by
            have hinj := List.nodup_iff_injective_getElem.mp hLp.1
            have hval : i = 0 := congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨0, by omega⟩ h)
            omega
          have hi1_ne : L[i + 1] ≠ x := fun h => by
            have hinj := List.nodup_iff_injective_getElem.mp hLp.1
            have hval : i + 1 = 0 := congrArg Fin.val (@hinj ⟨i + 1, hi⟩ ⟨0, by omega⟩ h)
            omega
          exact Relation.ReflTransGen.tail (ih (by omega) (by omega))
            ⟨Finset.mem_erase.mpr ⟨hi_ne, hLp.2.1 _ (List.getElem_mem _)⟩,
              Finset.mem_erase.mpr ⟨hi1_ne, hLp.2.1 _ (List.getElem_mem _)⟩, hLp.2.2 i hi⟩
    have hall : ∀ u ∈ U.erase x, G.undirReach (U.erase x) y u := by
      let A : Finset α := (U.erase x).filter (fun u => G.undirReach (U.erase x) y u)
      let B : Finset α := (U.erase x) \ A
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨u₀, hu₀, hnoReach⟩
      have hu₀B : u₀ ∈ B := Finset.mem_sdiff.mpr ⟨hu₀, fun h => hnoReach (Finset.mem_filter.mp h).2⟩
      obtain ⟨W, hWp, _, hWne, hWhd, hWlast⟩ :=
        G.exists_induced_simplePath_of_undirReach hxU (hconn x hxU u₀ (Finset.mem_erase.mp hu₀).2)
      have hex_b : ∃ i, ∃ (hi : i < W.length), W[i] ∈ B :=
        ⟨W.length - 1, by have := List.length_pos_of_ne_nil hWne; omega, by
          rwa [← List.getLast_eq_getElem, hWlast]⟩
      let i₀ := Nat.find hex_b
      rcases Nat.find_spec hex_b with ⟨hi₀_lt, hWi₀_B⟩
      have hi₀_pos : 0 < i₀ := by
        by_contra h0
        have hi0 : i₀ = 0 := by omega
        have hW0_eq : W[0]'(by omega) = W[i₀] := by congr 1; exact hi0.symm
        have hW0_B : W[0]'(by omega) ∈ B := hW0_eq ▸ hWi₀_B
        have hW0 : W[0]'(by omega) = x := by rw [← List.head_eq_getElem_zero hWne]; exact hWhd
        rw [hW0] at hW0_B
        exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hW0_B).1).1 rfl
      let prev := W[i₀ - 1]'(by omega)
      let cur := W[i₀]
      have hadj_pc : G.undirSimple prev cur := by
        have h := hWp.2.2 (i₀ - 1) (by omega)
        simpa only [show i₀ - 1 + 1 = i₀ by omega] using h
      have hprev_notB : prev ∉ B := fun hB =>
        Nat.find_min hex_b (show i₀ - 1 < i₀ by omega) ⟨by omega, hB⟩
      have hprev_eq_x : prev = x := by
        by_contra hne
        have hprev_U' : prev ∈ U.erase x :=
          Finset.mem_erase.mpr ⟨hne, hWp.2.1 prev (List.getElem_mem _)⟩
        have hprev_A : prev ∈ A := by
          by_contra hnotA
          exact hprev_notB (Finset.mem_sdiff.mpr ⟨hprev_U', hnotA⟩)
        have hreach_cur : G.undirReach (U.erase x) y cur :=
          Relation.ReflTransGen.tail (Finset.mem_filter.mp hprev_A).2
            ⟨hprev_U', (Finset.mem_sdiff.mp hWi₀_B).1, hadj_pc⟩
        exact (Finset.mem_sdiff.mp hWi₀_B).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hWi₀_B).1, hreach_cur⟩)
      have hcur_notL : cur ∉ L := by
        intro hmem
        obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hmem
        by_cases hj0 : j = 0
        · subst hj0
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hWi₀_B).1).1 hLj.symm
        · exact (Finset.mem_sdiff.mp hWi₀_B).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hWi₀_B).1, by
              change G.undirReach (U.erase x) y cur; rw [← hLj]; exact hL_reach j hj (by omega)⟩)
      have hcons_simple : G.IsSimplePath U (cur :: L) := by
        refine ⟨List.nodup_cons.mpr ⟨hcur_notL, hLp.1⟩, fun z hz => ?_, fun i hi => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hzL
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hWi₀_B).1).2
          · exact hLp.2.1 z hzL
        · cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h1 : G.undirSimple x cur := hprev_eq_x ▸ hadj_pc
            exact G.undirSimple_symm h1
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hLp.2.2 i' (by simpa using hi)
      have hle := hLmax (cur :: L) hcons_simple
      simp only [List.length_cons] at hle
      omega
    have hsymm : ∀ {a b}, G.undirReach (U.erase x) a b → G.undirReach (U.erase x) b a := by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, G.undirSimple_symm hstep.2.2⟩ ih
    intro u hu w hw
    exact (hsymm (hall u hu)).trans (hall w hw)
  have hPrev_simple : G.IsSimplePath U P.reverse := by
    refine ⟨List.nodup_reverse.mpr hPp.1, fun z hz => hPp.2.1 z (List.mem_reverse.mp hz), fun i hi => ?_⟩
    simp only [List.length_reverse] at hi
    rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
    have h1 := G.undirSimple_symm (hPp.2.2 (P.length - 1 - (i + 1)) (by omega))
    convert h1 using 2; omega
  have hPrev_max : ∀ L', G.IsSimplePath U L' → L'.length ≤ P.reverse.length := fun L' hL' => by
    rw [List.length_reverse]; exact hPmax L' hL'
  have hx1_ne_x2 : P[0] ≠ P.reverse[0]'(by rw [List.length_reverse]; omega) := by
    rw [List.getElem_reverse (by rw [List.length_reverse]; omega)]
    intro h
    have hinj := List.nodup_iff_injective_getElem.mp hPp.1
    have hval : (0 : ℕ) = P.length - 1 := congrArg Fin.val (@hinj ⟨0, by omega⟩ ⟨P.length - 1, by omega⟩ h)
    omega
  exact ⟨P[0], hPp.2.1 _ (List.getElem_mem _),
    P.reverse[0]'(by rw [List.length_reverse]; omega),
    hPrev_simple.2.1 _ (List.getElem_mem _),
    hx1_ne_x2,
    hhead_noncut P hPp hP2 hPmax,
    hhead_noncut P.reverse hPrev_simple (by rw [List.length_reverse]; exact hP2) hPrev_max⟩

end LoopDigraph

/-- Helper: monotone map for `Relation.ReflTransGen`. -/
private lemma reflTransGen_mono {β : Type*} {r s : β → β → Prop}
    (h : ∀ a b, r a b → s a b) {a b : β} (hp : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b :=
  Relation.ReflTransGen.mono h a b hp

/-- Helper: cyclic lap-rotation contradiction showing a non-cut vertex `x ∈ U` MUST carry a self-loop. -/
private lemma noncut_has_loop_in_basin {α : Type*} [Fintype α]
    (G : LoopDigraph α) (Gb : Digraph α)
    (hGb_ori : Gb.IsOriented)
    (U : Finset α)
    (hreg : ∀ v ∈ U, G.inDegOn U v = 2 ∧ G.outDegOn U v = 2)
    (State : Type*)
    (colOf : State → α → Fin 2)
    (holeOf : State → α)
    (hMove_undir : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → G.undirSimple (holeOf st) y →
      ∃ st' : State, holeOf st' = y ∧
        ∀ z ∈ U.erase y, colOf st' z = if z = holeOf st then colOf st y else colOf st z)
    (hRule_nonblue : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
      ((G.adj y (holeOf st) ∧ ¬ Gb.adj y (holeOf st)) ∨
       (G.adj (holeOf st) y ∧ ¬ Gb.adj (holeOf st) y)) → colOf st y = 0)
    (hRule_loop : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
      G.adj (holeOf st) (holeOf st) → (G.adj y (holeOf st) ∨ G.adj (holeOf st) y) → colOf st y = 1)
    (hRule_diff : ∀ (st : State) (y₁ y₂ : α), holeOf st ∈ U → y₁ ∈ U → y₂ ∈ U →
      y₁ ≠ holeOf st → y₂ ≠ holeOf st → y₁ ≠ y₂ →
      ((G.adj y₁ (holeOf st) ∧ G.adj y₂ (holeOf st)) ∨
       (G.adj (holeOf st) y₁ ∧ G.adj (holeOf st) y₂)) → colOf st y₁ ≠ colOf st y₂)
    {x : α} (hxU : x ∈ U) (st₀ : State) (hst₀ : holeOf st₀ = x)
    (hconn_x : ∀ u ∈ U.erase x, ∀ w ∈ U.erase x, G.undirReach (U.erase x) u w) :
    G.adj x x := by
  by_contra hno_loop
  have hxin_card : (G.inNbrsOn U x).card = 2 := (hreg x hxU).1
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.inNbrsOn U x).card)
  have huU' : u ∈ U.erase x :=
    Finset.mem_erase.mpr ⟨fun h => hno_loop (h ▸ (G.mem_inNbrsOn.mp hu).2), (G.mem_inNbrsOn.mp hu).1⟩
  have hwU' : w ∈ U.erase x :=
    Finset.mem_erase.mpr ⟨fun h => hno_loop (h ▸ (G.mem_inNbrsOn.mp hw).2), (G.mem_inNbrsOn.mp hw).1⟩
  obtain ⟨P, ⟨hPnodup, hPU', hPadj⟩, hPind, hPne, hPhd, hPlast⟩ :=
    G.exists_induced_simplePath_of_undirReach huU' (hconn_x u huU' w hwU')
  have hP2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hPne; omega
    have e1 : P.head hPne = P[0] := List.head_eq_getElem_zero hPne
    have e2 : P.getLast hPne = P[0] := by rw [List.getLast_eq_getElem]; congr 1; omega
    exact huw (hPhd.symm.trans (e1.trans (e2.symm.trans hPlast)))
  let ℓ : ℕ := P.length + 1
  have hℓ : 3 ≤ ℓ := by omega
  let hℓ0 : 0 < ℓ := by omega
  let C : Fin ℓ → α := fun i => if hi : i.val = 0 then x else P[i.val - 1]'(by omega)
  have hC0 : C ⟨0, hℓ0⟩ = x := by simp [C]
  have hCpos : ∀ (i : Fin ℓ), 0 < i.val → C i = P[i.val - 1]'(by omega) := fun i hi => by
    simp only [C, show i.val ≠ 0 by omega, ↓reduceDIte]
  have hC_inj : Function.Injective C := by
    intro i j hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso; rw [hCpos j (by omega)] at hij; simp only [C, hi0, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (hPU' _ (hij ▸ List.getElem_mem _))).1 rfl
    · exfalso; rw [hCpos i (by omega)] at hij; simp only [C, hj0, ↓reduceDIte] at hij
      exact (Finset.mem_erase.mp (hPU' _ (hij.symm ▸ List.getElem_mem _))).1 rfl
    · rw [hCpos i (by omega), hCpos j (by omega)] at hij
      have hinj := List.nodup_iff_injective_getElem.mp hPnodup
      have hval : i.val - 1 = j.val - 1 :=
        congrArg Fin.val (@hinj ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ hij)
      exact Fin.ext (by omega)
  have hC_mem : ∀ i : Fin ℓ, C i ∈ U := fun i => by
    by_cases hi0 : i.val = 0
    · simp only [C, hi0, ↓reduceDIte]; exact hxU
    · rw [hCpos i (by omega)]; exact (Finset.mem_erase.mp (hPU' _ (List.getElem_mem _))).2
  have hC1_in : G.adj (C ⟨1, by omega⟩) x := by
    rw [hCpos ⟨1, by omega⟩ (by dsimp only; omega)]
    have hP0 : P[0]'(by omega) = u := (List.head_eq_getElem_zero hPne).symm.trans hPhd
    simpa only [hP0] using (G.mem_inNbrsOn.mp hu).2
  have hClast_in : G.adj (C ⟨ℓ - 1, by omega⟩) x := by
    rw [hCpos ⟨ℓ - 1, by omega⟩ (by dsimp only; omega)]
    have hPl : P[ℓ - 1 - 1]'(by omega) = w := by
      have : P.getLast hPne = P[ℓ - 1 - 1]'(by omega) := by rw [List.getLast_eq_getElem]; rfl
      exact this.symm.trans hPlast
    simpa only [hPl] using (G.mem_inNbrsOn.mp hw).2
  have hC_adj : ∀ i : Fin ℓ, G.undirSimple (C i) (C (Digraph.cycNext hℓ0 i)) := by
    intro i
    have hneC : C i ≠ C (Digraph.cycNext hℓ0 i) :=
      fun h => Digraph.cycNext_ne_self (by omega) i (hC_inj h).symm
    refine ⟨hneC, ?_⟩
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hℓ0⟩ := Fin.ext hi0
      have hnx : Digraph.cycNext hℓ0 i = ⟨1, by omega⟩ := by
        apply Fin.ext; simp only [Digraph.cycNext, hi0, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hi_eq, hC0, ← hi_eq, hnx]; exact Or.inr hC1_in
    · by_cases hilast : i.val + 1 = ℓ
      · have hi_eq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hnx : Digraph.cycNext hℓ0 i = ⟨0, hℓ0⟩ := by
          apply Fin.ext; simp [Digraph.cycNext, hilast]
        rw [hnx, hC0, hi_eq]; exact Or.inl hClast_in
      · have hnx_val : (Digraph.cycNext hℓ0 i).val = i.val + 1 := by
          simp only [Digraph.cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hCpos i (by omega), hCpos (Digraph.cycNext hℓ0 i) (by omega)]
        have heq : (Digraph.cycNext hℓ0 i).val - 1 = (i.val - 1) + 1 := by omega
        simp only [heq]
        exact (hPadj (i.val - 1) (by omega)).2
  -- Couple `Digraph.lapWalk` with `State` moves along `C`!
  let c₀ : α → Fin 2 := colOf st₀
  have hlap : ∀ t : ℕ, ∃ st : State,
      holeOf st = C ⟨t % ℓ, Nat.mod_lt t hℓ0⟩ ∧
      ∀ z ∈ U.erase (C ⟨t % ℓ, Nat.mod_lt t hℓ0⟩),
        colOf st z = Digraph.lapWalk hℓ0 C c₀ t z := by
    intro t
    induction t with
    | zero =>
      refine ⟨st₀, ?_, fun z _ => rfl⟩
      have h0 : (⟨0 % ℓ, Nat.mod_lt 0 hℓ0⟩ : Fin ℓ) = ⟨0, hℓ0⟩ := Fin.ext (Nat.zero_mod ℓ)
      rw [h0, hC0]; exact hst₀
    | succ t ih =>
      rcases ih with ⟨st, hhole, hcol⟩
      let p : Fin ℓ := ⟨t % ℓ, Nat.mod_lt t hℓ0⟩
      let p' : Fin ℓ := Digraph.cycNext hℓ0 p
      have hp'_eq : p' = ⟨(t + 1) % ℓ, Nat.mod_lt (t + 1) hℓ0⟩ := by
        apply Fin.ext; simp only [p', p, Digraph.cycNext]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      obtain ⟨st', hhole', hcol'⟩ :=
        hMove_undir st (C p') (hhole ▸ hC_mem p) (hC_mem p') (hhole ▸ hC_adj p)
      refine ⟨st', by rw [← hp'_eq]; exact hhole', fun z hz => ?_⟩
      rw [← hp'_eq] at hz
      have hzU : z ∈ U := (Finset.mem_erase.mp hz).2
      have hupd := hcol' z hz
      rw [hhole] at hupd
      rw [hupd]
      simp only [Digraph.lapWalk]
      by_cases hzp : z = C p
      · subst hzp
        rw [show (if C p = C p then colOf st (C p') else colOf st (C p)) = colOf st (C p') by simp]
        change colOf st (C p') = Function.update (Digraph.lapWalk hℓ0 C c₀ t) (C p)
          (Digraph.lapWalk hℓ0 C c₀ t (C p')) (C p)
        rw [Function.update_self]
        exact hcol (C p') (Finset.mem_erase.mpr ⟨(hC_adj p).1.symm, hC_mem p'⟩)
      · rw [show (if z = C p then colOf st (C p') else colOf st z) = colOf st z by simp [hzp]]
        change colOf st z = Function.update (Digraph.lapWalk hℓ0 C c₀ t) (C p)
          (Digraph.lapWalk hℓ0 C c₀ t (C p')) z
        rw [Function.update_of_ne hzp]
        exact hcol z (Finset.mem_erase.mpr ⟨hzp, hzU⟩)
  -- Alternating circular word `word : Fin (ℓ - 1) → Fin 2`.
  let m : ℕ := ℓ - 1
  have hm : 0 < m := by omega
  let word : Fin m → Fin 2 := fun a => c₀ (C ⟨a.val + 1, by omega⟩)
  have hword_alt : ∀ q : ℕ, word ⟨q % m, Nat.mod_lt _ hm⟩ ≠ word ⟨(q + 1) % m, Nat.mod_lt _ hm⟩ := by
    intro q
    let t := (q + 1) * ℓ + 0
    obtain ⟨st, hhole, hcol⟩ := hlap t
    have ht_mod : t % ℓ = 0 := by simp [t]
    have hCt : C ⟨t % ℓ, Nat.mod_lt t hℓ0⟩ = x := by
      rw [show (⟨t % ℓ, Nat.mod_lt t hℓ0⟩ : Fin ℓ) = ⟨0, hℓ0⟩ from Fin.ext ht_mod, hC0]
    rw [hCt] at hhole hcol
    have h1_ne : C ⟨1, by omega⟩ ≠ x := fun h => by
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (hC_inj (h.trans hC0.symm))
      omega
    have hl_ne : C ⟨ℓ - 1, by omega⟩ ≠ x := fun h => by
      have hval : ℓ - 1 = 0 := congrArg Fin.val (hC_inj (h.trans hC0.symm))
      omega
    have h1l_ne : C ⟨1, by omega⟩ ≠ C ⟨ℓ - 1, by omega⟩ := fun h => by
      have hval : (1 : ℕ) = ℓ - 1 := congrArg Fin.val (hC_inj h)
      omega
    have hdiff := hRule_diff st (C ⟨1, by omega⟩) (C ⟨ℓ - 1, by omega⟩)
      (hhole ▸ hxU) (hC_mem _) (hC_mem _) (hhole ▸ h1_ne) (hhole ▸ hl_ne) h1l_ne
      (Or.inl ⟨hhole ▸ hC1_in, hhole ▸ hClast_in⟩)
    rw [hcol _ (Finset.mem_erase.mpr ⟨h1_ne, hC_mem _⟩),
      hcol _ (Finset.mem_erase.mpr ⟨hl_ne, hC_mem _⟩)] at hdiff
    have hnext0 : Digraph.cycNext hℓ0 ⟨0, hℓ0⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; simp [Digraph.cycNext, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
    have hprev0 : Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩ = ⟨ℓ - 1, by omega⟩ := by
      apply Fin.ext; simp [Digraph.cycPrev, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
    have hval_next := Digraph.lapWalk_next_eq hℓ hC_inj c₀ (q + 1) ⟨0, hℓ0⟩
    have hval_prev := Digraph.lapWalk_prev_eq hℓ hC_inj c₀ (q + 1) ⟨0, hℓ0⟩
    dsimp only at hval_next hval_prev
    rw [hnext0] at hval_next
    rw [hprev0] at hval_prev
    dsimp only [t] at hdiff
    rw [hval_next, hval_prev] at hdiff
    have hidx1 : (q + 1 + 0) % m = (q + 1) % m := by simp
    have hidx2 : (q + 1 + 0 + m - 1) % m = q % m := by
      rw [show q + 1 + 0 + m - 1 = q + m by omega, Nat.add_mod_right]
    have hne' : word ⟨(q + 1) % m, Nat.mod_lt _ hm⟩ ≠ word ⟨q % m, Nat.mod_lt _ hm⟩ := by
      simpa only [word, m, hidx1, hidx2] using hdiff
    exact hne'.symm
  have hm_even : Even m := by
    let a0 := word ⟨0, hm⟩
    let a1 : Fin 2 := ⟨1 - a0.val, by omega⟩
    have ha01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; dsimp only [a1] at this; omega
    have hfin2 : ∀ z : Fin 2, z = a0 ∨ z = a1 := fun z => by
      by_cases h : z.val = a0.val
      · exact Or.inl (Fin.ext h)
      · right; apply Fin.ext; dsimp only [a1]; omega
    have halt : ∀ k : ℕ, word ⟨k % m, Nat.mod_lt _ hm⟩ = if Even k then a0 else a1 := by
      intro k
      induction k with
      | zero => simp [a0]
      | succ k ih =>
        have hcur := hword_alt k
        rw [ih] at hcur
        by_cases hk : Even k
        · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
          simp only [hk, hk1, ↓reduceIte] at hcur ⊢
          exact (hfin2 _).resolve_left hcur.symm
        · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
          simp only [hk, hk1, ↓reduceIte] at hcur ⊢
          exact (hfin2 _).resolve_right hcur.symm
    have hm0 := halt m
    have hmod : (⟨m % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.mod_self m)
    rw [hmod] at hm0
    by_contra hodd
    simp only [hodd, ↓reduceIte] at hm0
    exact ha01 hm0
  have hboth_colors : ∀ (r j : Fin ℓ), j ≠ r →
      Digraph.lapWalk hℓ0 C c₀ (0 * ℓ + r.val) (C j) ≠
      Digraph.lapWalk hℓ0 C c₀ (1 * ℓ + r.val) (C j) := by
    intro r j hjr
    have hmod0 : (0 * ℓ + r.val) % ℓ = r.val := by simp [Nat.mod_eq_of_lt r.isLt]
    have hmod1 : (1 * ℓ + r.val) % ℓ = r.val := by
      rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    have hdiv0 : (0 * ℓ + r.val) / ℓ = 0 := by simp [Nat.div_eq_of_lt r.isLt]
    have hdiv1 : (1 * ℓ + r.val) / ℓ = 1 := by
      rw [one_mul, add_comm, Nat.add_div_right _ hℓ0, Nat.div_eq_of_lt r.isLt]
    have hj_ne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
    have h0 := Digraph.lapWalk_on_cycle hℓ hC_inj c₀ (0 * ℓ + r.val) j (by rw [hmod0]; exact hj_ne)
    have h1 := Digraph.lapWalk_on_cycle hℓ hC_inj c₀ (1 * ℓ + r.val) j (by rw [hmod1]; exact hj_ne)
    dsimp only at h0 h1
    rw [h0, h1, hmod0, hmod1, hdiv0, hdiv1]
    by_cases hlt : j.val < r.val
    · simp only [hlt, ↓reduceIte, Nat.zero_add]
      simpa only [word, m, Nat.add_comm 1 j.val] using hword_alt j.val
    · simp only [hlt, ↓reduceIte, Nat.zero_add]
      have hjpos : 1 ≤ j.val := by omega
      have heq : 1 + j.val - 1 = (j.val - 1) + 1 := by omega
      simpa only [word, m, heq] using hword_alt (j.val - 1)
  have hC_in_Gb : ∀ (i j : Fin ℓ), i ≠ j → G.adj (C i) (C j) → Gb.adj (C i) (C j) := by
    intro i j hij hadj
    by_contra hnot
    have hdiff := hboth_colors i j hij.symm
    obtain ⟨st0, hh0, hcol0⟩ := hlap (0 * ℓ + i.val)
    obtain ⟨st1, hh1, hcol1⟩ := hlap (1 * ℓ + i.val)
    have hm0 : (0 * ℓ + i.val) % ℓ = i.val := by simp [Nat.mod_eq_of_lt i.isLt]
    have hm1 : (1 * ℓ + i.val) % ℓ = i.val := by rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    rw [show (⟨(0 * ℓ + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = i from Fin.ext hm0] at hh0 hcol0
    rw [show (⟨(1 * ℓ + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = i from Fin.ext hm1] at hh1 hcol1
    have hneC : C j ≠ C i := fun h => hij (hC_inj h).symm
    have hc0 := hRule_nonblue st0 (C j) (hh0 ▸ hC_mem i) (hC_mem j) (hh0 ▸ hneC) (Or.inr ⟨hh0 ▸ hadj, hh0 ▸ hnot⟩)
    have hc1 := hRule_nonblue st1 (C j) (hh1 ▸ hC_mem i) (hC_mem j) (hh1 ▸ hneC) (Or.inr ⟨hh1 ▸ hadj, hh1 ▸ hnot⟩)
    rw [hcol0 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc0
    rw [hcol1 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc1
    exact hdiff (hc0.trans hc1.symm)
  have hC_no_loop : ∀ r : Fin ℓ, ¬ G.adj (C r) (C r) := by
    intro r hloop
    let j := Digraph.cycNext hℓ0 r
    have hjr : j ≠ r := Digraph.cycNext_ne_self (by omega) r
    have hdiff := hboth_colors r j hjr
    obtain ⟨st0, hh0, hcol0⟩ := hlap (0 * ℓ + r.val)
    obtain ⟨st1, hh1, hcol1⟩ := hlap (1 * ℓ + r.val)
    have hm0 : (0 * ℓ + r.val) % ℓ = r.val := by simp [Nat.mod_eq_of_lt r.isLt]
    have hm1 : (1 * ℓ + r.val) % ℓ = r.val := by rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    rw [show (⟨(0 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm0] at hh0 hcol0
    rw [show (⟨(1 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm1] at hh1 hcol1
    have hneC : C j ≠ C r := fun h => hjr (hC_inj h)
    have hadj : G.adj (C j) (C r) ∨ G.adj (C r) (C j) := (hC_adj r).2.symm
    have hc0 := hRule_loop st0 (C j) (hh0 ▸ hC_mem r) (hC_mem j) (hh0 ▸ hneC) (hh0 ▸ hloop) (hh0 ▸ hadj)
    have hc1 := hRule_loop st1 (C j) (hh1 ▸ hC_mem r) (hC_mem j) (hh1 ▸ hneC) (hh1 ▸ hloop) (hh1 ▸ hadj)
    rw [hcol0 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc0
    rw [hcol1 (C j) (Finset.mem_erase.mpr ⟨hneC, hC_mem j⟩)] at hc1
    exact hdiff (hc0.trans hc1.symm)
  have hex_z : ∃ r : Fin ℓ, r.val ≠ 0 ∧
      ((G.adj (C (Digraph.cycPrev hℓ0 r)) (C r) ∧
        G.adj (C r) (C (Digraph.cycNext hℓ0 r))) ∨
       (G.adj (C (Digraph.cycNext hℓ0 r)) (C r) ∧
        G.adj (C r) (C (Digraph.cycPrev hℓ0 r)))) := by
    let dir (i : Fin ℓ) : Bool := decide (G.adj (C i) (C (Digraph.cycNext hℓ0 i)))
    have hdir_iff : ∀ i : Fin ℓ,
        (dir i = true → G.adj (C i) (C (Digraph.cycNext hℓ0 i))) ∧
        (dir i = false → G.adj (C (Digraph.cycNext hℓ0 i)) (C i)) := fun i =>
      ⟨fun h => of_decide_eq_true h, fun h => (hC_adj i).2.resolve_left (of_decide_eq_false h)⟩
    have hex_same : ∃ r : Fin ℓ, dir (Digraph.cycPrev hℓ0 r) = dir r := by
      by_contra hnone
      push Not at hnone
      have halt : ∀ k : ℕ, dir ⟨k % ℓ, Nat.mod_lt _ hℓ0⟩ =
          if Even k then dir ⟨0, hℓ0⟩ else !(dir ⟨0, hℓ0⟩) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          let r : Fin ℓ := ⟨(k + 1) % ℓ, Nat.mod_lt _ hℓ0⟩
          have hprev : Digraph.cycPrev hℓ0 r = ⟨k % ℓ, Nat.mod_lt _ hℓ0⟩ := by
            have hnx : Digraph.cycNext hℓ0 ⟨k % ℓ, Nat.mod_lt _ hℓ0⟩ = r := by
              apply Fin.ext; simp only [r, Digraph.cycNext]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [← hnx, Digraph.cycPrev_cycNext]
          have hne := hnone r
          rw [hprev, ih] at hne
          by_cases hk : Even k
          · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk
            simp only [hk, hk1, ↓reduceIte] at hne ⊢
            cases hd0 : dir ⟨0, hℓ0⟩ <;> cases hdr : dir r <;> simp_all
          · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
            simp only [hk, hk1, ↓reduceIte] at hne ⊢
            cases hd0 : dir ⟨0, hℓ0⟩ <;> cases hdr : dir r <;> simp_all
      have hℓ_odd : ¬ Even ℓ := by rcases hm_even with ⟨t, ht⟩; rintro ⟨s, hs⟩; omega
      have hcontra := halt ℓ
      have hmod : (⟨ℓ % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = ⟨0, hℓ0⟩ := Fin.ext (Nat.mod_self ℓ)
      rw [hmod] at hcontra
      simp only [hℓ_odd, ↓reduceIte] at hcontra
      cases hd0 : dir ⟨0, hℓ0⟩ <;> simp at hcontra
    rcases hex_same with ⟨r, hr_eq⟩
    have hr_ne0 : r.val ≠ 0 := by
      intro hr0
      have hr_fin : r = ⟨0, hℓ0⟩ := Fin.ext hr0
      subst hr_fin
      have hnext0 : Digraph.cycNext hℓ0 ⟨0, hℓ0⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; simp [Digraph.cycNext, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      have hprev0 : Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩ = ⟨ℓ - 1, by omega⟩ := by
        apply Fin.ext; simp [Digraph.cycPrev, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
      have hnx_prev : Digraph.cycNext hℓ0 (Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩) = ⟨0, hℓ0⟩ :=
        Digraph.cycNext_cycPrev hℓ0 ⟨0, hℓ0⟩
      have hd_prev : dir (Digraph.cycPrev hℓ0 ⟨0, hℓ0⟩) = true := by
        dsimp only [dir]; rw [hnx_prev, hprev0, hC0]; exact decide_eq_true hClast_in
      have hno_out : ¬ G.adj (C ⟨0, hℓ0⟩) (C ⟨1, by omega⟩) := fun hadj => by
        have h1 := hC_in_Gb ⟨0, hℓ0⟩ ⟨1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) hadj
        have h2 := hC_in_Gb ⟨1, by omega⟩ ⟨0, hℓ0⟩ (by intro h; have := congrArg Fin.val h; dsimp at this; omega) (by rwa [hC0])
        exact hGb_ori _ _ h1 h2
      have hd_0 : dir ⟨0, hℓ0⟩ = false := by
        dsimp only [dir]; rw [hnext0]; exact decide_eq_false hno_out
      rw [hd_prev, hd_0] at hr_eq
      cases hr_eq
    refine ⟨r, hr_ne0, ?_⟩
    have hnx_prev := Digraph.cycNext_cycPrev hℓ0 r
    cases hval : dir r
    · right
      rw [hval] at hr_eq
      exact ⟨(hdir_iff r).2 hval, by have := (hdir_iff _).2 hr_eq; rwa [hnx_prev] at this⟩
    · left
      rw [hval] at hr_eq
      exact ⟨by have := (hdir_iff _).1 hr_eq; rwa [hnx_prev] at this, (hdir_iff r).1 hval⟩
  rcases hex_z with ⟨r, hr_ne0, hz_edges⟩
  let rng : Finset α := Finset.univ.image C
  let IN_C : Finset α := G.inNbrsOn U (C r) ∩ rng
  let OUT_C : Finset α := G.outNbrsOn U (C r) ∩ rng
  have hIN_ge1 : 1 ≤ IN_C.card := by
    rcases hz_edges with ⟨hin, _⟩ | ⟨hin, _⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_inNbrsOn.mpr ⟨hC_mem _, hin⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_inNbrsOn.mpr ⟨hC_mem _, hin⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
  have hOUT_ge1 : 1 ≤ OUT_C.card := by
    rcases hz_edges with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_outNbrsOn.mpr ⟨hC_mem _, hout⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
    · exact Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
        ⟨G.mem_outNbrsOn.mpr ⟨hC_mem _, hout⟩, Finset.mem_image_of_mem C (Finset.mem_univ _)⟩⟩
  have hdisj_IO : Disjoint IN_C OUT_C := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hy1).2 with ⟨j, _, rfl⟩
    have h1 : G.adj (C j) (C r) := (G.mem_inNbrsOn.mp (Finset.mem_inter.mp hy1).1).2
    have h2 : G.adj (C r) (C j) := (G.mem_outNbrsOn.mp (Finset.mem_inter.mp hy2).1).2
    by_cases hjr : j = r
    · subst hjr; exact hC_no_loop j h1
    · exact hGb_ori _ _ (hC_in_Gb j r hjr h1) (hC_in_Gb r j (Ne.symm hjr) h2)
  have hunion_le3 : (IN_C ∪ OUT_C).card ≤ 3 := by
    let allowed : Finset α := {C ⟨0, hℓ0⟩, C (Digraph.cycPrev hℓ0 r),
      C (Digraph.cycNext hℓ0 r)}
    have hsub : IN_C ∪ OUT_C ⊆ allowed := by
      intro y hy
      have hy_rng : y ∈ rng := by
        rcases Finset.mem_union.mp hy with h | h <;> exact (Finset.mem_inter.mp h).2
      rcases Finset.mem_image.mp hy_rng with ⟨j, _, rfl⟩
      have hadj : G.adj (C j) (C r) ∨ G.adj (C r) (C j) := by
        rcases Finset.mem_union.mp hy with h | h
        · exact Or.inl (G.mem_inNbrsOn.mp (Finset.mem_inter.mp h).1).2
        · exact Or.inr (G.mem_outNbrsOn.mp (Finset.mem_inter.mp h).1).2
      have hjr : j ≠ r := by
        rintro rfl; rcases hadj with h | h <;> exact hC_no_loop j h
      by_cases hj0 : j.val = 0
      · rw [show j = ⟨0, hℓ0⟩ from Fin.ext hj0]; exact Finset.mem_insert_self _ _
      · by_cases hjp : j = Digraph.cycPrev hℓ0 r
        · rw [hjp]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · by_cases hjn : j = Digraph.cycNext hℓ0 r
          · rw [hjn]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exfalso
            have hne_prev : j.val + 1 ≠ r.val := by
              intro heq
              apply hjp; apply Fin.ext; simp only [Digraph.cycPrev]
              rw [show r.val + ℓ - 1 = j.val + ℓ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
            have hne_next : r.val + 1 ≠ j.val := by
              intro heq
              apply hjn; apply Fin.ext; simp only [Digraph.cycNext]
              rw [heq, Nat.mod_eq_of_lt j.isLt]
            have hne_val : j.val ≠ r.val := fun h => hjr (Fin.ext h)
            have hsimp : G.undirSimple (C j) (C r) := ⟨fun h => hjr (hC_inj h), hadj⟩
            rw [hCpos j (by omega), hCpos r (by omega)] at hsimp
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · exact hPind (j.val - 1) (r.val - 1) (by omega) (by omega) (by omega) hsimp
            · exact hPind (r.val - 1) (j.val - 1) (by omega) (by omega) (by omega)
                (G.undirSimple_symm hsimp)
    have hc : allowed.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
    exact (Finset.card_le_card hsub).trans hc
  have hIO_sum : IN_C.card + OUT_C.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj_IO]; exact hunion_le3
  have hContra_side : ∀ (N : Finset α),
      (N = G.inNbrsOn U (C r) ∨ N = G.outNbrsOn U (C r)) → (N ∩ rng).card = 1 → False := by
    intro N hN h1
    have hN_card : N.card = 2 := by
      rcases hN with rfl | rfl
      · exact (hreg _ (hC_mem r)).1
      · exact (hreg _ (hC_mem r)).2
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
    have hc_in : c ∈ N ∩ rng := by rw [hc]; exact Finset.mem_singleton_self c
    have hcN : c ∈ N := (Finset.mem_inter.mp hc_in).1
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hc_in).2 with ⟨j, _, rfl⟩
    have hN_sdiff : (N \ rng).card = 1 := by
      have := Finset.card_sdiff_add_card_inter N rng; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hN_sdiff
    have hy_mem : y ∈ N \ rng := by rw [hy]; exact Finset.mem_singleton_self y
    have hyN : y ∈ N := (Finset.mem_sdiff.mp hy_mem).1
    have hy_notRng : y ∉ rng := (Finset.mem_sdiff.mp hy_mem).2
    have hy_notRange : y ∉ Set.range C := fun ⟨k, hk⟩ =>
      hy_notRng (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    have hjr : j ≠ r := by
      rintro rfl
      rcases hN with rfl | rfl
      · exact hC_no_loop j (G.mem_inNbrsOn.mp hcN).2
      · exact hC_no_loop j (G.mem_outNbrsOn.mp hcN).2
    have hCj_ne : C j ≠ C r := fun h => hjr (hC_inj h)
    have hy_ne : y ≠ C r := fun h => hy_notRng (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ r))
    have hCj_ne_y : C j ≠ y := fun h => hy_notRng (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ j))
    have hyU : y ∈ U := by
      rcases hN with rfl | rfl
      · exact (G.mem_inNbrsOn.mp hyN).1
      · exact (G.mem_outNbrsOn.mp hyN).1
    have hside_adj : (G.adj (C j) (C r) ∧ G.adj y (C r)) ∨ (G.adj (C r) (C j) ∧ G.adj (C r) y) := by
      rcases hN with rfl | rfl
      · exact Or.inl ⟨(G.mem_inNbrsOn.mp hcN).2, (G.mem_inNbrsOn.mp hyN).2⟩
      · exact Or.inr ⟨(G.mem_outNbrsOn.mp hcN).2, (G.mem_outNbrsOn.mp hyN).2⟩
    obtain ⟨st0, hh0, hcol0⟩ := hlap (0 * ℓ + r.val)
    obtain ⟨st1, hh1, hcol1⟩ := hlap (1 * ℓ + r.val)
    have hm0 : (0 * ℓ + r.val) % ℓ = r.val := by simp [Nat.mod_eq_of_lt r.isLt]
    have hm1 : (1 * ℓ + r.val) % ℓ = r.val := by rw [one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
    rw [show (⟨(0 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm0] at hh0 hcol0
    rw [show (⟨(1 * ℓ + r.val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = r from Fin.ext hm1] at hh1 hcol1
    have hd0 := hRule_diff st0 (C j) y (hh0 ▸ hC_mem r) (hC_mem j) hyU (hh0 ▸ hCj_ne) (hh0 ▸ hy_ne) hCj_ne_y (hh0 ▸ hside_adj)
    have hd1 := hRule_diff st1 (C j) y (hh1 ▸ hC_mem r) (hC_mem j) hyU (hh1 ▸ hCj_ne) (hh1 ▸ hy_ne) hCj_ne_y (hh1 ▸ hside_adj)
    rw [hcol0 (C j) (Finset.mem_erase.mpr ⟨hCj_ne, hC_mem j⟩),
      hcol0 y (Finset.mem_erase.mpr ⟨hy_ne, hyU⟩),
      Digraph.lapWalk_outside hℓ0 C c₀ hy_notRange] at hd0
    rw [hcol1 (C j) (Finset.mem_erase.mpr ⟨hCj_ne, hC_mem j⟩),
      hcol1 y (Finset.mem_erase.mpr ⟨hy_ne, hyU⟩),
      Digraph.lapWalk_outside hℓ0 C c₀ hy_notRange] at hd1
    have hboth := hboth_colors r j hjr
    have heq_fin2 : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := fun a b c hac hbc => by
      apply Fin.ext; omega
    exact hboth (heq_fin2 _ _ _ hd0 hd1)
  by_cases h1 : IN_C.card = 1
  · exact hContra_side (G.inNbrsOn U (C r)) (Or.inl rfl) h1
  · exact hContra_side (G.outNbrsOn U (C r)) (Or.inr rfl) (by change OUT_C.card = 1; omega)

/-- **Two-Color Hole-Rotation Lemma with Self-Loops:**
Let `G` be a finite digraph with loops allowed (`Δ⁻(G) ≤ 2`), and `Gb ⊆ G` a spanning oriented
subgraph (loopless, digon-free). Among disjoint sets `R, B` with `G[R]` and `Gb[B]` acyclic,
maximizing first `|R|` and then `|B|`, the number of uncolored vertices `h = |V \ (R ∪ B)|`
satisfies `2 * h ≤ |{v | G.adj v v}|`. -/
theorem two_color_hole_rotation_loops {α : Type*} [Fintype α]
    (G : LoopDigraph α) (Gb : Digraph α)
    (hGb_ori : Gb.IsOriented)
    (hGb_sub : ∀ u v : α, Gb.adj u v → G.adj u v)
    (hΔ : ∀ v : α, G.inDeg v ≤ 2) :
    ∃ R B : Finset α,
      Disjoint R B ∧
      G.IsAcyclic R ∧
      Gb.IsAcyclic B ∧
      (∀ R' : Finset α, G.IsAcyclic R' → R'.card ≤ R.card) ∧
      2 * (Finset.univ \ (R ∪ B)).card ≤ G.loops.card := by
  let IsValid (R B : Finset α) : Prop := Disjoint R B ∧ G.IsAcyclic R ∧ Gb.IsAcyclic B
  let redCands : Finset (Finset α) := Finset.univ.filter G.IsAcyclic
  have hred_ne : redCands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.isAcyclic_empty⟩⟩
  obtain ⟨Rinit, hRinit_mem, hRinit_max⟩ := Finset.exists_max_image redCands Finset.card hred_ne
  let maxR : ℕ := Rinit.card
  have hmaxR : ∀ R' : Finset α, G.IsAcyclic R' → R'.card ≤ maxR := fun R' hR' =>
    hRinit_max R' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR'⟩)
  let pairCands : Finset (Finset α × Finset α) :=
    Finset.univ.filter (fun p => IsValid p.1 p.2 ∧ p.1.card = maxR)
  have hpair_ne : pairCands.Nonempty :=
    ⟨(Rinit, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨Finset.disjoint_empty_right Rinit, (Finset.mem_filter.mp hRinit_mem).2, Gb.isAcyclic_empty⟩, rfl⟩⟩
  obtain ⟨⟨R₀, B₀⟩, hRB₀_mem, hRB₀_max⟩ := Finset.exists_max_image pairCands (fun p => p.2.card) hpair_ne
  let maxB : ℕ := B₀.card
  let IsOpt (R B : Finset α) : Prop := IsValid R B ∧ R.card = maxR ∧ B.card = maxB
  have hOpt₀ : IsOpt R₀ B₀ := by
    have h := (Finset.mem_filter.mp hRB₀_mem).2
    exact ⟨h.1, h.2, rfl⟩
  have hOpt_maxB : ∀ R B, IsValid R B → R.card = maxR → B.card ≤ maxB := fun R B h hR =>
    hRB₀_max (R, B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hR⟩)
  let holes (R B : Finset α) : Finset α := Finset.univ \ (R ∪ B)
  have hGb_cycle_witness : ∀ {B : Finset α} {v : α}, Gb.IsAcyclic B → ¬ Gb.IsAcyclic (insert v B) →
      ∃ b_in ∈ B, ∃ b_out ∈ B, b_in ≠ b_out ∧ Gb.adj b_in v ∧ Gb.adj v b_out ∧
        Relation.ReflTransGen (Gb.stepIn B) b_out b_in := by
    intro B v hBA hnot
    let GbL : LoopDigraph α := ⟨Gb.adj⟩
    rcases GbL.cycle_witness_of_not_isAcyclic_insert hBA hnot with hloop | ⟨bi, hbi, bo, hbo, h1, h2, h3⟩
    · exact False.elim (Gb.loopless v hloop)
    · have hne : bi ≠ bo := by rintro rfl; exact hGb_ori v bi h2 h1
      exact ⟨bi, hbi, bo, hbo, hne, h1, h2, h3⟩
  have hHole_props : ∀ {R B : Finset α} {v : α}, IsOpt R B → v ∈ holes R B →
      (G.adj v v ∨ ∃ r_in ∈ R, ∃ r_out ∈ R, G.adj r_in v ∧ G.adj v r_out ∧
        Relation.ReflTransGen (G.stepIn R) r_out r_in) ∧
      (∃ b_in ∈ B, ∃ b_out ∈ B, b_in ≠ b_out ∧ Gb.adj b_in v ∧ Gb.adj v b_out ∧
        Relation.ReflTransGen (Gb.stepIn B) b_out b_in) := by
    intro R B v hOpt hvH
    have hv_notR : v ∉ R := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_left B h)
    have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
    have hnotR : ¬ G.IsAcyclic (insert v R) := by
      intro hA
      have hcard : (insert v R).card = maxR + 1 := by rw [Finset.card_insert_of_notMem hv_notR, hOpt.2.1]
      have hle := hmaxR (insert v R) hA
      omega
    have hnotB : ¬ Gb.IsAcyclic (insert v B) := by
      intro hA
      have hdisj : Disjoint R (insert v B) := Finset.disjoint_insert_right.mpr ⟨hv_notR, hOpt.1.1⟩
      have hcard : (insert v B).card = maxB + 1 := by rw [Finset.card_insert_of_notMem hv_notB, hOpt.2.2]
      have hle := hOpt_maxB R (insert v B) ⟨hdisj, hOpt.1.2.1, hA⟩ hOpt.2.1
      omega
    exact ⟨G.cycle_witness_of_not_isAcyclic_insert hOpt.1.2.1 hnotR,
      hGb_cycle_witness hOpt.1.2.2 hnotB⟩
  have hHole_in : ∀ {R B : Finset α} {v : α}, IsOpt R B → v ∈ holes R B →
      G.inDeg v = 2 ∧
      (∃ r_in ∈ insert v R, ∃ b_in ∈ B,
        G.inNbrsOn Finset.univ v = {r_in, b_in} ∧ Gb.adj b_in v ∧ r_in ≠ b_in) := by
    intro R B v hOpt hvH
    have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
    obtain ⟨hRed, b_in, hb_in, _, _, _, hGb_in, _, _⟩ := hHole_props hOpt hvH
    have hex_r : ∃ r_in ∈ insert v R, G.adj r_in v := by
      rcases hRed with hloop | ⟨r_in, hr_in, _, _, hadj, _, _⟩
      · exact ⟨v, Finset.mem_insert_self v R, hloop⟩
      · exact ⟨r_in, Finset.mem_insert_of_mem hr_in, hadj⟩
    rcases hex_r with ⟨r_in, hr_in, hGr_in⟩
    have hrb_ne : r_in ≠ b_in := by
      rintro rfl
      rcases Finset.mem_insert.mp hr_in with rfl | hrR
      · exact hv_notB hb_in
      · exact Finset.disjoint_left.mp hOpt.1.1 hrR hb_in
    have hpair_sub : ({r_in, b_in} : Finset α) ⊆ G.inNbrsOn Finset.univ v := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hGr_in⟩
      · rw [Finset.mem_singleton.mp hu1]
        exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hGb_sub _ _ hGb_in⟩
    have hcard_le : (G.inNbrsOn Finset.univ v).card ≤ ({r_in, b_in} : Finset α).card := by
      rw [Finset.card_pair hrb_ne]; exact hΔ v
    have heq := Finset.eq_of_subset_of_card_le hpair_sub hcard_le
    refine ⟨?_, r_in, hr_in, b_in, hb_in, heq.symm, hGb_in, hrb_ne⟩
    unfold LoopDigraph.inDeg LoopDigraph.inDegOn
    rw [← heq, Finset.card_pair hrb_ne]
  have hMove_in : ∀ {R B : Finset α} {v u : α}, IsOpt R B → v ∈ holes R B → u ≠ v → G.adj u v →
      u ∉ holes R B ∧
      let R' := if u ∈ R then insert v (R.erase u) else R
      let B' := if u ∈ R then B else insert v (B.erase u)
      IsOpt R' B' ∧ holes R' B' = insert u ((holes R B).erase v) := by
    intro R B v u hOpt hvH huv hadj
    obtain ⟨_, r_in, hr_in, b_in, hb_in, hin_eq, _, _⟩ := hHole_in hOpt hvH
    have hu_in : u ∈ ({r_in, b_in} : Finset α) := by
      rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, hadj⟩
    have hv_notR : v ∉ R := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_left B h)
    have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
    have hu_RB : u ∈ R ∨ u ∈ B := by
      rcases Finset.mem_insert.mp hu_in with rfl | hu1
      · exact Or.inl ((Finset.mem_insert.mp hr_in).resolve_left huv)
      · rw [Finset.mem_singleton.mp hu1]; exact Or.inr hb_in
    have hu_notH : u ∉ holes R B := fun h => by
      have := (Finset.mem_sdiff.mp h).2
      rcases hu_RB with hR | hB
      · exact this (Finset.mem_union_left B hR)
      · exact this (Finset.mem_union_right R hB)
    refine ⟨hu_notH, ?_⟩
    dsimp only
    by_cases huR : u ∈ R
    · simp only [huR, ↓reduceIte]
      have hu_eq_r : u = r_in := by
        rcases Finset.mem_insert.mp hu_in with h | hu1
        · exact h
        · rw [Finset.mem_singleton.mp hu1] at huR
          exact False.elim (Finset.disjoint_left.mp hOpt.1.1 huR hb_in)
      have hR'_acyc : G.IsAcyclic (insert v (R.erase u)) := by
        refine G.isAcyclic_insert_of_no_in (G.isAcyclic_mono (Finset.erase_subset u R) hOpt.1.2.1) ?_
        intro w hw hwu
        have hw_in : w ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ w, hwu⟩
        rcases Finset.mem_insert.mp hw_in with rfl | hw1
        · rw [← hu_eq_r] at hw
          rcases Finset.mem_insert.mp hw with h | h
          · exact huv h
          · exact (Finset.mem_erase.mp h).1 rfl
        · rw [Finset.mem_singleton.mp hw1] at hw
          rcases Finset.mem_insert.mp hw with rfl | h
          · exact hv_notB hb_in
          · exact Finset.disjoint_left.mp hOpt.1.1 (Finset.erase_subset u R h) hb_in
      have hdisj : Disjoint (insert v (R.erase u)) B :=
        Finset.disjoint_insert_left.mpr ⟨hv_notB, hOpt.1.1.mono_left (Finset.erase_subset u R)⟩
      have hcard : (insert v (R.erase u)).card = maxR := by
        rw [Finset.card_insert_of_notMem (fun h => hv_notR (Finset.erase_subset u R h)),
          Finset.card_erase_of_mem huR]
        have hpos : 0 < R.card := Finset.card_pos.mpr ⟨u, huR⟩
        have := hOpt.2.1; omega
      refine ⟨⟨⟨hdisj, hR'_acyc, hOpt.1.2.2⟩, hcard, hOpt.2.2⟩, ?_⟩
      ext z
      simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u
      · subst hzu; have hzNotB : z ∉ B := Finset.disjoint_left.mp hOpt.1.1 huR; simp [huv, hzNotB]
      · by_cases hzv : z = v
        · subst hzv; simp [hzu]
        · simp [hzu, hzv]
    · simp only [huR, ↓reduceIte]
      have huB : u ∈ B := hu_RB.resolve_left huR
      have hu_eq_b : u = b_in := by
        rcases Finset.mem_insert.mp hu_in with h | hu1
        · exfalso; rw [h] at huR
          exact huR ((Finset.mem_insert.mp hr_in).resolve_left (h ▸ huv))
        · exact Finset.mem_singleton.mp hu1
      have hB'_acyc : Gb.IsAcyclic (insert v (B.erase u)) := by
        refine Gb.isAcyclic_insert_of_no_in (hOpt.1.2.2.mono (Finset.erase_subset u B)) ?_
        intro w hw hwu
        have hw_in : w ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ w, hGb_sub _ _ hwu⟩
        rcases Finset.mem_insert.mp hw_in with rfl | hw1
        · rcases Finset.mem_insert.mp hr_in with rfl | hrR
          · exact hv_notB (Finset.erase_subset u B hw)
          · exact Finset.disjoint_left.mp hOpt.1.1 hrR (Finset.erase_subset u B hw)
        · rw [Finset.mem_singleton.mp hw1, ← hu_eq_b] at hw
          exact (Finset.mem_erase.mp hw).1 rfl
      have hdisj : Disjoint R (insert v (B.erase u)) :=
        Finset.disjoint_insert_right.mpr ⟨hv_notR, hOpt.1.1.mono_right (Finset.erase_subset u B)⟩
      have hcard : (insert v (B.erase u)).card = maxB := by
        rw [Finset.card_insert_of_notMem (fun h => hv_notB (Finset.erase_subset u B h)),
          Finset.card_erase_of_mem huB]
        have hpos : 0 < B.card := Finset.card_pos.mpr ⟨u, huB⟩
        have := hOpt.2.2; omega
      refine ⟨⟨⟨hdisj, hOpt.1.2.1, hB'_acyc⟩, hOpt.2.1, hcard⟩, ?_⟩
      ext z
      simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_erase]
      by_cases hzu : z = u
      · subst hzu; simp [huv, huR]
      · by_cases hzv : z = v
        · subst hzv; simp [hzu]
        · simp [hzu, hzv]
  let basin (v₀ : α) : Finset α := Finset.univ.filter (fun x => G.Reaches x v₀)
  have hbasin_pred : ∀ {v₀ x y : α}, y ∈ basin v₀ → G.adj x y → x ∈ basin v₀ := fun hy hxy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.head hxy (Finset.mem_filter.mp hy).2⟩
  have hbasin_reach : ∀ {v₀ : α}, v₀ ∈ holes R₀ B₀ → ∀ x ∈ basin v₀,
      (x ∈ holes R₀ B₀ → x = v₀) ∧
      ∃ R B : Finset α, IsOpt R B ∧ holes R B = insert x ((holes R₀ B₀).erase v₀) := by
    intro v₀ hv₀ x hx
    have hreach : G.Reaches x v₀ := (Finset.mem_filter.mp hx).2
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨fun _ => rfl, R₀, B₀, hOpt₀, by rw [Finset.insert_erase hv₀]⟩
    | @head a b hab hbv ih =>
      rcases ih (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbv⟩) with ⟨hb_eq, R, B, hOpt, hHoles⟩
      by_cases hab_eq : a = b
      · subst hab_eq; exact ⟨hb_eq, R, B, hOpt, hHoles⟩
      · have hbH : b ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self b _
        obtain ⟨ha_notH, hOpt', hHoles'⟩ := hMove_in hOpt hbH hab_eq hab
        have ha_not_er : a ∉ (holes R₀ B₀).erase v₀ := fun h =>
          ha_notH (by rw [hHoles]; exact Finset.mem_insert_of_mem h)
        have hHoles_eq : insert a ((holes R B).erase b) = insert a ((holes R₀ B₀).erase v₀) := by
          rw [hHoles, Finset.erase_insert]
          intro hb_er
          exact (Finset.mem_erase.mp hb_er).1 (hb_eq (Finset.mem_erase.mp hb_er).2)
        refine ⟨fun haH₀ => ?_, _, _, hOpt', hHoles'.trans hHoles_eq⟩
        by_contra hne
        exact ha_not_er (Finset.mem_erase.mpr ⟨hne, haH₀⟩)
  have hbasin_struct : ∀ {v₀ : α}, v₀ ∈ holes R₀ B₀ →
      let U := basin v₀
      (∀ v ∈ U, G.inDegOn U v = 2 ∧ G.outDegOn U v = 2) ∧
      (∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (G.stepIn U) x y) ∧
      3 ≤ U.card := by
    intro v₀ hv₀ U
    have hin_eq : ∀ v ∈ U, G.inDegOn U v = 2 := by
      intro v hvU
      obtain ⟨_, R, B, hOpt, hHoles⟩ := hbasin_reach hv₀ v hvU
      have hvH : v ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self v _
      have h2 := (hHole_in hOpt hvH).1
      have hsame : G.inNbrsOn U v = G.inNbrsOn Finset.univ v := by
        ext u; simp only [G.mem_inNbrsOn, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun huv => hbasin_pred hvU huv
      unfold LoopDigraph.inDegOn; rw [hsame]; exact h2
    have hout_ge : ∀ v ∈ U, 2 ≤ G.outDegOn U v := by
      intro v hvU
      obtain ⟨_, R, B, hOpt, hHoles⟩ := hbasin_reach hv₀ v hvU
      have hvH : v ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self v _
      have hv_notB : v ∉ B := fun h => (Finset.mem_sdiff.mp hvH).2 (Finset.mem_union_right R h)
      obtain ⟨hRed, b_in, _, b_out, hb_out, _, hGb_in, hGb_out, hGb_path⟩ := hHole_props hOpt hvH
      have hb_out_U : b_out ∈ U := by
        have h1 : G.Reaches b_out b_in := reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path
        have h2 : G.Reaches b_out v := Relation.ReflTransGen.tail h1 (hGb_sub _ _ hGb_in)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hvU).2⟩
      have hex_r : ∃ r_out ∈ insert v R, r_out ∈ U ∧ G.adj v r_out := by
        rcases hRed with hloop | ⟨r_in, _, r_out, hr_out, hGr_in, hGr_out, hGr_path⟩
        · exact ⟨v, Finset.mem_insert_self v R, hvU, hloop⟩
        · have h1 : G.Reaches r_out r_in := reflTransGen_mono (fun _ _ h => h.2.2) hGr_path
          have h2 : G.Reaches r_out v := Relation.ReflTransGen.tail h1 hGr_in
          exact ⟨r_out, Finset.mem_insert_of_mem hr_out,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hvU).2⟩, hGr_out⟩
      rcases hex_r with ⟨r_out, hr_out, hr_out_U, hGr_out⟩
      have hrb_ne : r_out ≠ b_out := by
        rintro rfl
        rcases Finset.mem_insert.mp hr_out with rfl | hrR
        · exact hv_notB hb_out
        · exact Finset.disjoint_left.mp hOpt.1.1 hrR hb_out
      have hsub : ({r_out, b_out} : Finset α) ⊆ G.outNbrsOn U v := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact G.mem_outNbrsOn.mpr ⟨hr_out_U, hGr_out⟩
        · rw [Finset.mem_singleton.mp hu1]; exact G.mem_outNbrsOn.mpr ⟨hb_out_U, hGb_sub _ _ hGb_out⟩
      calc 2 = ({r_out, b_out} : Finset α).card := (Finset.card_pair hrb_ne).symm
        _ ≤ G.outDegOn U v := Finset.card_le_card hsub
    have hreg : ∀ v ∈ U, G.inDegOn U v = 2 ∧ G.outDegOn U v = 2 := by
      have hsum : ∑ v ∈ U, G.outDegOn U v = ∑ _v ∈ U, 2 := by
        rw [G.sum_outDegOn_eq_sum_inDegOn U]
        exact Finset.sum_congr rfl fun v hv => hin_eq v hv
      intro v hv
      refine ⟨hin_eq v hv, ?_⟩
      by_contra hne
      have hgt : 2 < G.outDegOn U v := by have := hout_ge v hv; omega
      have hlt : ∑ _u ∈ U, 2 < ∑ u ∈ U, G.outDegOn U u :=
        Finset.sum_lt_sum (fun u hu => hout_ge u hu) ⟨v, hv, hgt⟩
      omega
    have hstrong : ∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (G.stepIn U) x y := by
      intro x hxU y hyU
      let S : Finset α := U.filter (fun z => Relation.ReflTransGen (G.stepIn U) x z)
      have hSU : S ⊆ U := Finset.filter_subset _ U
      have hS_out : ∀ z ∈ S, G.outDegOn S z = 2 := by
        intro z hzS
        have hsame : G.outNbrsOn S z = G.outNbrsOn U z := by
          ext w; simp only [G.mem_outNbrsOn]
          constructor
          · rintro ⟨hwS, hzw⟩; exact ⟨hSU hwS, hzw⟩
          · rintro ⟨hwU, hzw⟩
            exact ⟨Finset.mem_filter.mpr ⟨hwU,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp hzS).2 ⟨hSU hzS, hwU, hzw⟩⟩, hzw⟩
        unfold LoopDigraph.outDegOn; rw [hsame]; exact (hreg z (hSU hzS)).2
      have hS_in_le : ∀ z ∈ S, G.inDegOn S z ≤ 2 := fun z hzS => by
        rw [← (hreg z (hSU hzS)).1]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hSU)
      have hS_in : ∀ z ∈ S, G.inDegOn S z = 2 := by
        have hsum : ∑ z ∈ S, G.inDegOn S z = ∑ _z ∈ S, 2 := by
          rw [← G.sum_outDegOn_eq_sum_inDegOn S]
          exact Finset.sum_congr rfl fun z hz => hS_out z hz
        intro z hz
        by_contra hne
        have hlt1 : G.inDegOn S z < 2 := by have := hS_in_le z hz; omega
        have hlt : ∑ w ∈ S, G.inDegOn S w < ∑ _w ∈ S, 2 :=
          Finset.sum_lt_sum (fun w hw => hS_in_le w hw) ⟨z, hz, hlt1⟩
        omega
      have hS_pred : ∀ {w z : α}, z ∈ S → w ∈ U → G.adj w z → w ∈ S := by
        intro w z hzS hwU hwz
        have hsub : G.inNbrsOn S z ⊆ G.inNbrsOn U z := Finset.filter_subset_filter _ hSU
        have hcard : (G.inNbrsOn U z).card ≤ (G.inNbrsOn S z).card := by
          change G.inDegOn U z ≤ G.inDegOn S z
          rw [hS_in z hzS, (hreg z (hSU hzS)).1]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard
        exact (G.mem_inNbrsOn.mp (heq ▸ G.mem_inNbrsOn.mpr ⟨hwU, hwz⟩)).1
      have hv₀_S : v₀ ∈ S := by
        have hrx : G.Reaches x v₀ := (Finset.mem_filter.mp hxU).2
        have hstep : ∀ a, G.Reaches a v₀ → a ∈ S → v₀ ∈ S := by
          intro a hra haS
          induction hra using Relation.ReflTransGen.head_induction_on with
          | refl => exact haS
          | @head u w huw hwv ih =>
            have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩
            exact ih (Finset.mem_filter.mpr ⟨hwU,
              Relation.ReflTransGen.tail (Finset.mem_filter.mp haS).2 ⟨hSU haS, hwU, huw⟩⟩)
        exact hstep x hrx (Finset.mem_filter.mpr ⟨hxU, Relation.ReflTransGen.refl⟩)
      have hy_S : y ∈ S := by
        have hry : G.Reaches y v₀ := (Finset.mem_filter.mp hyU).2
        induction hry using Relation.ReflTransGen.head_induction_on with
        | refl => exact hv₀_S
        | @head u w huw hwv ih =>
          have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.head huw hwv⟩
          exact hS_pred (ih (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩)) huU huw
      exact (Finset.mem_filter.mp hy_S).2
    have hcard3 : 3 ≤ U.card := by
      obtain ⟨_, b_in, hb_in, b_out, hb_out, hne, hGb_in, _, hGb_path⟩ := hHole_props hOpt₀ hv₀
      have hv₀U : v₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Relation.ReflTransGen.refl⟩
      have hbi_U : b_in ∈ U := hbasin_pred hv₀U (hGb_sub _ _ hGb_in)
      have hbo_U : b_out ∈ U := by
        have h1 : G.Reaches b_out b_in := reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (Finset.mem_filter.mp hbi_U).2⟩
      have hbi_ne : b_in ≠ v₀ := fun h => (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_union_right R₀ (h ▸ hb_in))
      have hbo_ne : b_out ≠ v₀ := fun h => (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_union_right R₀ (h ▸ hb_out))
      have hsub : ({v₀, b_in, b_out} : Finset α) ⊆ U := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hv₀U
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact hbi_U
          · rw [Finset.mem_singleton.mp hz2]; exact hbo_U
      have hc3 : ({v₀, b_in, b_out} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hbi_ne.symm, hbo_ne.symm]
      calc 3 = ({v₀, b_in, b_out} : Finset α).card := hc3.symm
        _ ≤ U.card := Finset.card_le_card hsub
    exact ⟨hreg, hstrong, hcard3⟩
  have hbasin_disj : Set.PairwiseDisjoint (↑(holes R₀ B₀) : Set α) basin := by
    intro v₀ hv₀ v₁ hv₁ hne
    change Disjoint (basin v₀) (basin v₁)
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    have hstrong0 := (hbasin_struct hv₀).2.1
    have hv₀U : v₀ ∈ basin v₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Relation.ReflTransGen.refl⟩
    have hv₀_z : G.Reaches v₀ z := reflTransGen_mono (fun _ _ h => h.2.2) (hstrong0 v₀ hv₀U z hz0)
    have hv₀_in1 : v₀ ∈ basin v₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_z.trans (Finset.mem_filter.mp hz1).2⟩
    exact hne ((hbasin_reach hv₁ v₀ hv₀_in1).1 hv₀)
  have hbasin_two_loops : ∀ v₀ ∈ holes R₀ B₀, 2 ≤ (basin v₀ ∩ G.loops).card := by
    intro v₀ hv₀
    let U := basin v₀
    obtain ⟨hreg, hstrong, hcard3⟩ := hbasin_struct hv₀
    let Hrest : Finset α := (holes R₀ B₀).erase v₀
    have hU_disj_Hrest : Disjoint U Hrest := by
      rw [Finset.disjoint_left]
      intro z hzU hzH
      exact (Finset.mem_erase.mp hzH).1 ((hbasin_reach hv₀ z hzU).1 (Finset.mem_erase.mp hzH).2)
    have hOut_exhaust : ∀ {R B : Finset α} {x : α}, x ∈ U → IsOpt R B → holes R B = insert x Hrest →
        ∃ r_out ∈ insert x R, ∃ b_out ∈ B,
          G.outNbrsOn U x = {r_out, b_out} ∧ Gb.adj x b_out ∧ r_out ≠ b_out := by
      intro R B x hxU hOpt hHoles
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      have hx_notB : x ∉ B := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_right R h)
      obtain ⟨hRed, b_in, _, b_out, hb_out, _, hGb_in, hGb_out, hGb_path⟩ := hHole_props hOpt hxH
      have hb_out_U : b_out ∈ U := by
        have h1 : G.Reaches b_out b_in := reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path
        have h2 : G.Reaches b_out x := Relation.ReflTransGen.tail h1 (hGb_sub _ _ hGb_in)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hxU).2⟩
      have hex_r : ∃ r_out ∈ insert x R, r_out ∈ U ∧ G.adj x r_out := by
        rcases hRed with hloop | ⟨r_in, _, r_out, hr_out, hGr_in, hGr_out, hGr_path⟩
        · exact ⟨x, Finset.mem_insert_self x R, hxU, hloop⟩
        · have h1 : G.Reaches r_out r_in := reflTransGen_mono (fun _ _ h => h.2.2) hGr_path
          have h2 : G.Reaches r_out x := Relation.ReflTransGen.tail h1 hGr_in
          exact ⟨r_out, Finset.mem_insert_of_mem hr_out,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans (Finset.mem_filter.mp hxU).2⟩, hGr_out⟩
      rcases hex_r with ⟨r_out, hr_out, hr_out_U, hGr_out⟩
      have hrb_ne : r_out ≠ b_out := by
        rintro rfl
        rcases Finset.mem_insert.mp hr_out with rfl | hrR
        · exact hx_notB hb_out
        · exact Finset.disjoint_left.mp hOpt.1.1 hrR hb_out
      have hpair_sub : ({r_out, b_out} : Finset α) ⊆ G.outNbrsOn U x := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu1
        · exact G.mem_outNbrsOn.mpr ⟨hr_out_U, hGr_out⟩
        · rw [Finset.mem_singleton.mp hu1]; exact G.mem_outNbrsOn.mpr ⟨hb_out_U, hGb_sub _ _ hGb_out⟩
      have hcard_le : (G.outNbrsOn U x).card ≤ ({r_out, b_out} : Finset α).card := by
        rw [Finset.card_pair hrb_ne]; exact (hreg x hxU).2.le
      have heq := Finset.eq_of_subset_of_card_le hpair_sub hcard_le
      exact ⟨r_out, hr_out, b_out, hb_out, heq.symm, hGb_out, hrb_ne⟩
    have hMove_out : ∀ {R B : Finset α} {x y : α}, x ∈ U → y ∈ U → y ≠ x → G.adj x y →
        IsOpt R B → holes R B = insert x Hrest →
        let R' := if y ∈ R then insert x (R.erase y) else R
        let B' := if y ∈ R then B else insert x (B.erase y)
        IsOpt R' B' ∧ holes R' B' = insert y Hrest := by
      intro R B x y hxU hyU hyx hadj hOpt hHoles
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      have hx_notR : x ∉ R := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_left B h)
      have hx_notB : x ∉ B := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_right R h)
      have hy_notH : y ∉ holes R B := by
        rw [hHoles, Finset.mem_insert]
        rintro (rfl | hyHr)
        · exact hyx rfl
        · exact Finset.disjoint_left.mp hU_disj_Hrest hyU hyHr
      obtain ⟨r_out, hr_out, b_out, hb_out, hout_eq, _, _⟩ := hOut_exhaust hxU hOpt hHoles
      have hy_out : y ∈ ({r_out, b_out} : Finset α) := by
        rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hyU, hadj⟩
      have hy_RB : y ∈ R ∨ y ∈ B := by
        by_contra hnone; push Not at hnone
        exact hy_notH (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hnone.1, hnone.2]⟩)
      dsimp only
      by_cases hyR : y ∈ R
      · simp only [hyR, ↓reduceIte]
        have hy_eq_r : y = r_out := by
          rcases Finset.mem_insert.mp hy_out with h | h1
          · exact h
          · rw [Finset.mem_singleton.mp h1] at hyR
            exact False.elim (Finset.disjoint_left.mp hOpt.1.1 hyR hb_out)
        have hR'_acyc : G.IsAcyclic (insert x (R.erase y)) := by
          by_contra hnot
          rcases G.cycle_witness_of_not_isAcyclic_insert
            (G.isAcyclic_mono (Finset.erase_subset y R) hOpt.1.2.1) hnot with
            hloop | ⟨_, _, z, hz, hz_in, hxz, hz_path⟩
          · have hx_out : x ∈ ({r_out, b_out} : Finset α) := by
              rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hxU, hloop⟩
            rcases Finset.mem_insert.mp hx_out with h | h1
            · exact hyx (hy_eq_r.trans h.symm)
            · rw [Finset.mem_singleton.mp h1] at hx_notB; exact hx_notB hb_out
          · have hzU : z ∈ U := by
              have h1 : G.Reaches z x := Relation.ReflTransGen.tail
                (reflTransGen_mono (fun _ _ h => h.2.2) hz_path) hz_in
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (Finset.mem_filter.mp hxU).2⟩
            have hz_out : z ∈ ({r_out, b_out} : Finset α) := by
              rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hzU, hxz⟩
            rcases Finset.mem_insert.mp hz_out with rfl | h1
            · exact (Finset.mem_erase.mp hz).1 hy_eq_r.symm
            · rw [Finset.mem_singleton.mp h1] at hz
              exact Finset.disjoint_left.mp hOpt.1.1 (Finset.erase_subset y R hz) hb_out
        have hdisj : Disjoint (insert x (R.erase y)) B :=
          Finset.disjoint_insert_left.mpr ⟨hx_notB, hOpt.1.1.mono_left (Finset.erase_subset y R)⟩
        have hcard : (insert x (R.erase y)).card = maxR := by
          rw [Finset.card_insert_of_notMem (fun h => hx_notR (Finset.erase_subset y R h)),
            Finset.card_erase_of_mem hyR]
          have hpos : 0 < R.card := Finset.card_pos.mpr ⟨y, hyR⟩
          have := hOpt.2.1; omega
        refine ⟨⟨⟨hdisj, hR'_acyc, hOpt.1.2.2⟩, hcard, hOpt.2.2⟩, ?_⟩
        ext z
        have hmem_z : z ∈ holes R B ↔ z = x ∨ z ∈ Hrest := by rw [hHoles, Finset.mem_insert]
        simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_erase] at hmem_z ⊢
        by_cases hzy : z = y
        · subst hzy; have hzNotB : z ∉ B := Finset.disjoint_left.mp hOpt.1.1 hyR; simp [hyx, hzNotB]
        · by_cases hzx : z = x
          · subst hzx; simp [hzy, Finset.disjoint_left.mp hU_disj_Hrest hxU]
          · simp [hzy, hzx] at hmem_z ⊢; exact hmem_z
      · simp only [hyR, ↓reduceIte]
        have hyB : y ∈ B := hy_RB.resolve_left hyR
        have hy_eq_b : y = b_out := by
          rcases Finset.mem_insert.mp hy_out with h | h1
          · exfalso; rw [h] at hyR
            exact hyR ((Finset.mem_insert.mp hr_out).resolve_left (h ▸ hyx))
          · exact Finset.mem_singleton.mp h1
        have hB'_acyc : Gb.IsAcyclic (insert x (B.erase y)) := by
          by_contra hnot
          obtain ⟨_, _, z, hz, _, hGb_in, hGb_out, hGb_path⟩ :=
            hGb_cycle_witness (hOpt.1.2.2.mono (Finset.erase_subset y B)) hnot
          have hzU : z ∈ U := by
            have h1 : G.Reaches z x := Relation.ReflTransGen.tail
              (reflTransGen_mono (fun _ _ h => hGb_sub _ _ h.2.2) hGb_path) (hGb_sub _ _ hGb_in)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans (Finset.mem_filter.mp hxU).2⟩
          have hz_out : z ∈ ({r_out, b_out} : Finset α) := by
            rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hzU, hGb_sub _ _ hGb_out⟩
          rcases Finset.mem_insert.mp hz_out with rfl | h1
          · rcases Finset.mem_insert.mp hr_out with rfl | hrR
            · exact hx_notB (Finset.erase_subset y B hz)
            · exact Finset.disjoint_left.mp hOpt.1.1 hrR (Finset.erase_subset y B hz)
          · rw [Finset.mem_singleton.mp h1, ← hy_eq_b] at hz
            exact (Finset.mem_erase.mp hz).1 rfl
        have hdisj : Disjoint R (insert x (B.erase y)) :=
          Finset.disjoint_insert_right.mpr ⟨hx_notR, hOpt.1.1.mono_right (Finset.erase_subset y B)⟩
        have hcard : (insert x (B.erase y)).card = maxB := by
          rw [Finset.card_insert_of_notMem (fun h => hx_notB (Finset.erase_subset y B h)),
            Finset.card_erase_of_mem hyB]
          have hpos : 0 < B.card := Finset.card_pos.mpr ⟨y, hyB⟩
          have := hOpt.2.2; omega
        refine ⟨⟨⟨hdisj, hOpt.1.2.1, hB'_acyc⟩, hOpt.2.1, hcard⟩, ?_⟩
        ext z
        have hmem_z : z ∈ holes R B ↔ z = x ∨ z ∈ Hrest := by rw [hHoles, Finset.mem_insert]
        simp only [holes, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, Finset.mem_erase] at hmem_z ⊢
        by_cases hzy : z = y
        · subst hzy; simp [hyx, hyR]
        · by_cases hzx : z = x
          · subst hzx; simp [hzy, Finset.disjoint_left.mp hU_disj_Hrest hxU]
          · simp [hzy, hzx] at hmem_z ⊢; exact hmem_z
    -- Bundle basin optimal states into `State` and call `noncut_has_loop_in_basin`!
    let State := {p : Finset α × Finset α × α // IsOpt p.1 p.2.1 ∧ holes p.1 p.2.1 = insert p.2.2 Hrest}
    let colOf : State → α → Fin 2 := fun st z => if z ∈ st.1.1 then 0 else 1
    let holeOf : State → α := fun st => st.1.2.2
    have hMove_st : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → G.undirSimple (holeOf st) y →
        ∃ st' : State, holeOf st' = y ∧
          ∀ z ∈ U.erase y, colOf st' z = if z = holeOf st then colOf st y else colOf st z := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y hxU hyU hxy
      let R' : Finset α := if y ∈ R then insert x (R.erase y) else R
      let B' : Finset α := if y ∈ R then B else insert x (B.erase y)
      have hstep : IsOpt R' B' ∧ holes R' B' = insert y Hrest := by
        rcases hxy.2 with hfwd | hbwd
        · exact hMove_out hxU hyU hxy.1.symm hfwd hOpt hHoles
        · have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
          have h := hMove_in hOpt hxH hxy.1.symm hbwd
          have hH_er : insert y ((holes R B).erase x) = insert y Hrest := by
            rw [hHoles, Finset.erase_insert (Finset.disjoint_left.mp hU_disj_Hrest hxU)]
          exact ⟨h.2.1, h.2.2.trans hH_er⟩
      refine ⟨⟨(R', B', y), hstep⟩, rfl, fun z hz => ?_⟩
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hx_notR : x ∉ R := fun h => by
        have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
        exact (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_left B h)
      dsimp only [colOf, holeOf, R']
      by_cases hzx : z = x
      · subst hzx
        by_cases hyR : y ∈ R
        · simp [hyR]
        · simp [hyR, hx_notR]
      · by_cases hyR : y ∈ R
        · simp [hyR, hzx, hzy]
        · simp [hyR, hzx]
    have hRule_nb : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
        ((G.adj y (holeOf st) ∧ ¬ Gb.adj y (holeOf st)) ∨
         (G.adj (holeOf st) y ∧ ¬ Gb.adj (holeOf st) y)) → colOf st y = 0 := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y hxU hyU hyx hnb
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      dsimp only [colOf, holeOf] at hnb hyx ⊢
      rcases hnb with ⟨hyxG, hyxNotB⟩ | ⟨hxyG, hxyNotB⟩
      · obtain ⟨_, r_in, hr_in, b_in, _, hin_eq, hGb_in, _⟩ := hHole_in hOpt hxH
        have hy_in : y ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ y, hyxG⟩
        rcases Finset.mem_insert.mp hy_in with rfl | h1
        · simp [(Finset.mem_insert.mp hr_in).resolve_left hyx]
        · rw [Finset.mem_singleton.mp h1] at hyxNotB; exact False.elim (hyxNotB hGb_in)
      · obtain ⟨r_out, hr_out, b_out, _, hout_eq, hGb_out, _⟩ := hOut_exhaust hxU hOpt hHoles
        have hy_out : y ∈ ({r_out, b_out} : Finset α) := by
          rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hyU, hxyG⟩
        rcases Finset.mem_insert.mp hy_out with rfl | h1
        · simp [(Finset.mem_insert.mp hr_out).resolve_left hyx]
        · rw [Finset.mem_singleton.mp h1] at hxyNotB; exact False.elim (hxyNotB hGb_out)
    have hRule_lp : ∀ (st : State) (y : α), holeOf st ∈ U → y ∈ U → y ≠ holeOf st →
        G.adj (holeOf st) (holeOf st) → (G.adj y (holeOf st) ∨ G.adj (holeOf st) y) → colOf st y = 1 := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y hxU hyU hyx hloop hadj
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      have hx_notB : x ∉ B := fun h => (Finset.mem_sdiff.mp hxH).2 (Finset.mem_union_right R h)
      dsimp only [colOf, holeOf] at hyx hloop hadj ⊢
      rcases hadj with hyxG | hxyG
      · obtain ⟨_, r_in, _, b_in, hb_in, hin_eq, _, _⟩ := hHole_in hOpt hxH
        have hx_in : x ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ x, hloop⟩
        have hrx : x = r_in := (Finset.mem_insert.mp hx_in).resolve_right fun h1 =>
          hx_notB (Finset.mem_singleton.mp h1 ▸ hb_in)
        have hy_in : y ∈ ({r_in, b_in} : Finset α) := by
          rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ y, hyxG⟩
        rcases Finset.mem_insert.mp hy_in with rfl | h1
        · exact False.elim (hyx hrx.symm)
        · simp [Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp h1 ▸ hb_in)]
      · obtain ⟨r_out, _, b_out, hb_out, hout_eq, _, _⟩ := hOut_exhaust hxU hOpt hHoles
        have hx_out : x ∈ ({r_out, b_out} : Finset α) := by
          rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hxU, hloop⟩
        have hrx : x = r_out := (Finset.mem_insert.mp hx_out).resolve_right fun h1 =>
          hx_notB (Finset.mem_singleton.mp h1 ▸ hb_out)
        have hy_out : y ∈ ({r_out, b_out} : Finset α) := by
          rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hyU, hxyG⟩
        rcases Finset.mem_insert.mp hy_out with rfl | h1
        · exact False.elim (hyx hrx.symm)
        · simp [Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp h1 ▸ hb_out)]
    have hRule_df : ∀ (st : State) (y₁ y₂ : α), holeOf st ∈ U → y₁ ∈ U → y₂ ∈ U →
        y₁ ≠ holeOf st → y₂ ≠ holeOf st → y₁ ≠ y₂ →
        ((G.adj y₁ (holeOf st) ∧ G.adj y₂ (holeOf st)) ∨
         (G.adj (holeOf st) y₁ ∧ G.adj (holeOf st) y₂)) → colOf st y₁ ≠ colOf st y₂ := by
      intro ⟨⟨R, B, x⟩, hOpt, hHoles⟩ y₁ y₂ hxU hy₁U hy₂U hy₁x hy₂x h12 hside
      have hxH : x ∈ holes R B := by rw [hHoles]; exact Finset.mem_insert_self x Hrest
      dsimp only [colOf, holeOf] at hy₁x hy₂x hside ⊢
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨_, r_in, hr_in, b_in, hb_in, hin_eq, _, _⟩ := hHole_in hOpt hxH
        have hy1 : y₁ ∈ ({r_in, b_in} : Finset α) := by rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, h1⟩
        have hy2 : y₂ ∈ ({r_in, b_in} : Finset α) := by rw [← hin_eq]; exact G.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, h2⟩
        rcases Finset.mem_insert.mp hy1 with rfl | hy1' <;> rcases Finset.mem_insert.mp hy2 with rfl | hy2'
        · exact False.elim (h12 rfl)
        · simp [(Finset.mem_insert.mp hr_in).resolve_left hy₁x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy2' ▸ hb_in)]
        · simp [(Finset.mem_insert.mp hr_in).resolve_left hy₂x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy1' ▸ hb_in)]
        · exact False.elim (h12 ((Finset.mem_singleton.mp hy1').trans (Finset.mem_singleton.mp hy2').symm))
      · obtain ⟨r_out, hr_out, b_out, hb_out, hout_eq, _, _⟩ := hOut_exhaust hxU hOpt hHoles
        have hy1 : y₁ ∈ ({r_out, b_out} : Finset α) := by rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hy₁U, h1⟩
        have hy2 : y₂ ∈ ({r_out, b_out} : Finset α) := by rw [← hout_eq]; exact G.mem_outNbrsOn.mpr ⟨hy₂U, h2⟩
        rcases Finset.mem_insert.mp hy1 with rfl | hy1' <;> rcases Finset.mem_insert.mp hy2 with rfl | hy2'
        · exact False.elim (h12 rfl)
        · simp [(Finset.mem_insert.mp hr_out).resolve_left hy₁x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy2' ▸ hb_out)]
        · simp [(Finset.mem_insert.mp hr_out).resolve_left hy₂x,
            Finset.disjoint_right.mp hOpt.1.1 (Finset.mem_singleton.mp hy1' ▸ hb_out)]
        · exact False.elim (h12 ((Finset.mem_singleton.mp hy1').trans (Finset.mem_singleton.mp hy2').symm))
    have hU_conn : ∀ u ∈ U, ∀ w ∈ U, G.undirReach U u w := by
      intro u hu w hw
      have hdir := hstrong u hu w hw
      induction hdir with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        by_cases hEq : b = c
        · subst hEq; exact ih hbc.1
        · exact Relation.ReflTransGen.tail (ih hbc.1) ⟨hbc.1, hbc.2.1, hEq, Or.inl hbc.2.2⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, h12, hnc1, hnc2⟩ :=
      G.exists_two_noncut_vertices U (by dsimp only [U]; omega) hU_conn
    obtain ⟨_, R₁, B₁, hOpt₁, hH₁⟩ := hbasin_reach hv₀ x₁ hx₁
    obtain ⟨_, R₂, B₂, hOpt₂, hH₂⟩ := hbasin_reach hv₀ x₂ hx₂
    have hl1 : G.adj x₁ x₁ := noncut_has_loop_in_basin G Gb hGb_ori U hreg State colOf holeOf
      hMove_st hRule_nb hRule_lp hRule_df hx₁ ⟨(R₁, B₁, x₁), hOpt₁, hH₁⟩ rfl hnc1
    have hl2 : G.adj x₂ x₂ := noncut_has_loop_in_basin G Gb hGb_ori U hreg State colOf holeOf
      hMove_st hRule_nb hRule_lp hRule_df hx₂ ⟨(R₂, B₂, x₂), hOpt₂, hH₂⟩ rfl hnc2
    have hsub : ({x₁, x₂} : Finset α) ⊆ U ∩ G.loops := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact Finset.mem_inter.mpr ⟨hx₁, G.mem_loops.mpr hl1⟩
      · rw [Finset.mem_singleton.mp hz1]; exact Finset.mem_inter.mpr ⟨hx₂, G.mem_loops.mpr hl2⟩
    calc 2 = ({x₁, x₂} : Finset α).card := (Finset.card_pair h12).symm
      _ ≤ (U ∩ G.loops).card := Finset.card_le_card hsub
  refine ⟨R₀, B₀, hOpt₀.1.1, hOpt₀.1.2.1, hOpt₀.1.2.2, fun R' hR' => hOpt₀.2.1 ▸ hmaxR R' hR', ?_⟩
  have hdisj_loops : Set.PairwiseDisjoint (↑(holes R₀ B₀) : Set α) (fun v₀ => basin v₀ ∩ G.loops) :=
    fun a ha b hb hne => (hbasin_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc 2 * (holes R₀ B₀).card
      = ∑ _v₀ ∈ holes R₀ B₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v₀ ∈ holes R₀ B₀, (basin v₀ ∩ G.loops).card := Finset.sum_le_sum hbasin_two_loops
    _ = ((holes R₀ B₀).biUnion (fun v₀ => basin v₀ ∩ G.loops)).card :=
        (Finset.card_biUnion hdisj_loops).symm
    _ ≤ G.loops.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)

end TwoColorLoops

end DATG.Core.HoleRotation
