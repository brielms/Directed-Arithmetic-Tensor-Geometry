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
# DATG.Core.HoleRotation — Directed Acyclic Coloring, Hole-Rotation & Localized Trimming

Pure, maximum-generality directed coloring, kernel, hole-rotation, and trimming engine for
Directed Arithmetic Tensor Geometry (DATG) — zero target-specific `NL` or `ES-QK` corollaries:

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


end Digraph
end DATG.Core.HoleRotation
