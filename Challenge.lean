/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat

/-!
# DATG Flagship Challenge Specification (Pure Mathlib Statements Only)

Standalone, statement-only specification of **44 flagship theorems** verified by the `DATG` library,
expressed exclusively in minimal, textbook pure-Mathlib primitives with **zero `DATG` imports**.

An independent Lean 4.35 kernel comparator (`tools/verify_comparator.lean` + `comparator.json`)
verifies that:
1. `DATG.ChallengeSolutions` never imports `Challenge` (directly or transitively);
2. Every `Challenge.*` definition and theorem type in `Challenge.lean` matches the fresh
   `Lean.Kernel.Environment.replay` of `DATG.ChallengeSolutions` syntactically and structurally;
3. Every solution proof depends strictly on `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`).
-/

universe u

namespace Challenge

open scoped BigOperators Classical

/-- A loopless directed graph on vertex type `V` (digons `u → v` and `v → u` allowed). -/
structure Digraph (V : Type u) where
  adj : V → V → Prop
  loopless : ∀ v : V, ¬ adj v v

/-- An oriented graph: a loopless digraph with no digons (no pair of opposite arcs). -/
def Digraph.IsOriented {V : Type u} (D : Digraph V) : Prop :=
  ∀ u v : V, D.adj u v → ¬ D.adj v u

/-- Tournament: every pair of distinct vertices has a unique directed arc between them. -/
def Digraph.IsTournament {V : Type u} (D : Digraph V) : Prop :=
  ∀ u v : V, u ≠ v → (D.adj u v ∧ ¬ D.adj v u) ∨ (D.adj v u ∧ ¬ D.adj u v)

/-- Sink-free digraph: every vertex has at least one outgoing arc. -/
def Digraph.IsSinkFree {V : Type u} (D : Digraph V) : Prop :=
  ∀ v : V, ∃ u : V, D.adj v u

/-- Out-degree of vertex `v` in a finite digraph `D`. -/
noncomputable def Digraph.outDeg {V : Type u} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj v u).card

/-- Weighted out-degree `∑_{u : v → u} w u` of vertex `v` in a finite digraph `D`. -/
noncomputable def Digraph.wOutDeg {V : Type u} [Fintype V] (D : Digraph V) (w : V → ℝ) (v : V) : ℝ :=
  ∑ u ∈ Finset.univ.filter (fun u => D.adj v u), w u

/-- In-degree of vertex `v` in a finite digraph `D`. -/
noncomputable def Digraph.inDeg {V : Type u} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj u v).card

/-- Asymmetric in-degree of `v`: count of in-neighbors `u` with `u → v` and `¬ (v → u)`. -/
noncomputable def Digraph.asymInDeg {V : Type u} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj u v ∧ ¬ D.adj v u).card

/-- Exact `k`-step directed walk from `u` to `v`. -/
def Digraph.HasWalk {V : Type u} (D : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, D.adj u w ∧ D.HasWalk k w v

/-- `D` has no directed cycle (closed directed walk) of length `1 ≤ m ≤ q`. -/
def Digraph.IsQFree {V : Type u} (D : Digraph V) (q : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ q → ∀ v : V, ¬ D.HasWalk m v v

/-- Underlying undirected simple graph of a loopless digraph (`u ~ v` iff `u → v` or `v → u`). -/
def Digraph.underlying {V : Type u} (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- A `k`-tree: admits a simplicial elimination ordering where every vertex has `min i k`
earlier neighbors forming a clique. -/
def IsKTree {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ ord : Fin (Fintype.card V) ≃ V,
    ∀ i : Fin (Fintype.card V),
      (∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
        G.Adj (ord j₁) (ord i) → G.Adj (ord j₂) (ord i) → G.Adj (ord j₁) (ord j₂)) ∧
      (Finset.univ.filter (fun j : Fin (Fintype.card V) =>
        j < i ∧ G.Adj (ord j) (ord i))).card = min i.val k

/-- A partial `k`-tree (treewidth `≤ k`): spanning subgraph of a `k`-tree. -/
def IsPartialKTree {V : Type u} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, IsKTree H k ∧ G ≤ H

/-- A `2`-quasi-kernel of `D`: an independent set `K` reachable from every vertex in at most `2`
directed steps (`v ∈ K`, or `v → k`, or `v → u → k` for some `k ∈ K`). -/
def Digraph.IsQuasiKernel {V : Type u} (D : Digraph V) (K : Finset V) : Prop :=
  (∀ u ∈ K, ∀ v ∈ K, ¬ D.adj u v) ∧
  (∀ v : V, v ∈ K ∨ (∃ k ∈ K, D.adj v k) ∨ (∃ u : V, ∃ k ∈ K, D.adj v u ∧ D.adj u k))

/-- Directed arcs of `D`. -/
abbrev Arc {V : Type u} (D : Digraph V) : Type u :=
  {e : V × V // D.adj e.1 e.2}

/-- Canonical directed triangles of `D` (rooted at their least vertex under `Fintype.equivFin V`). -/
abbrev DirTri {V : Type u} [Fintype V] (D : Digraph V) : Type u :=
  {t : V × V × V //
    D.adj t.1 t.2.1 ∧ D.adj t.2.1 t.2.2 ∧ D.adj t.2.2 t.1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.1).1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.2).1}

/-- Directed triangle `t` contains arc `e`. -/
def triHasArc {V : Type u} [Fintype V] (D : Digraph V) (t : DirTri D) (e : Arc D) : Prop :=
  e.1 = (t.1.1, t.1.2.1) ∨ e.1 = (t.1.2.1, t.1.2.2) ∨ e.1 = (t.1.2.2, t.1.1)

/-- Directed-triangle transversal number `τ_{C₃}(D)`: minimum size of an arc set hitting every
directed triangle of `D`. -/
noncomputable def tauC3 {V : Type u} [Fintype V] (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Arc D), (∀ t : DirTri D, ∃ e ∈ C, triHasArc D t e) ∧ C.card = k}

/-- Directed-triangle packing number `ν_{C₃}(D)`: maximum size of a pairwise arc-disjoint family
of directed triangles of `D`. -/
noncomputable def nuC3 {V : Type u} [Fintype V] (D : Digraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset (DirTri D),
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → ∀ e : Arc D, ¬ (triHasArc D t₁ e ∧ triHasArc D t₂ e)) ∧
    P.card = k}

/-- An acyclic `k`-coloring of `D`: every color class induces an acyclic subdigraph (no directed
closed walk staying inside a single color class). -/
def Digraph.IsAcyclicColoring {V : Type u} (D : Digraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ i : Fin k, ∀ v : V,
    ¬ Relation.TransGen (fun x y => c x = i ∧ c y = i ∧ D.adj x y) v v

/-- An induced acyclic vertex subset `S` of `D`: no directed closed walk staying inside `S`. -/
def Digraph.IsAcyclic {V : Type u} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) v v

/-- Strict second out-neighborhood of `v`: vertices `w ≠ v` with `¬ (v → w)` reachable from `v`
by a directed `2`-step path `v → u → w`. -/
noncomputable def Digraph.secondOutN {V : Type u} [Fintype V] (D : Digraph V) (v : V) :
    Finset V :=
  Finset.univ.filter fun w => w ≠ v ∧ ¬ D.adj v w ∧ ∃ u : V, D.adj v u ∧ D.adj u w

/-- A directed walk in `D`: consecutive vertices in the list are joined by directed arcs. -/
def Digraph.IsDirWalk {V : Type u} (D : Digraph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: t => D.adj u v ∧ D.IsDirWalk (v :: t)

/-- A simple directed cycle in `D`: nonempty duplicate-free walk with a closing arc from last to
head (digons = directed `2`-cycles allowed). -/
def Digraph.IsDirCycle {V : Type u} (D : Digraph V) (c : List V) : Prop :=
  ∃ hne : c ≠ [], c.Nodup ∧ D.IsDirWalk c ∧ D.adj (c.getLast hne) (c.head hne)

/-- `D` contains `k` pairwise vertex-disjoint simple directed cycles. -/
def Digraph.HasKDisjointDirCycles {V : Type u} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ C : Fin k → List V,
    (∀ i : Fin k, D.IsDirCycle (C i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j

/-- A finite simple graph `G` is `k`-degenerate if every nonempty vertex subset `S` has a vertex
with at most `k` neighbors inside `S`. -/
def IsKDegenerate {V : Type u} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ z ∈ S, (S.filter fun u => G.Adj z u).card ≤ k

/-- `G` is `K₄`-free: contains no `4`-vertex clique. -/
def IsK4Free {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, s.card = 4 → ¬ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

/-- Undirected edges of a simple graph `G` represented as `2`-element cliques. -/
abbrev UndirEdge {V : Type u} (G : SimpleGraph V) : Type u :=
  {e : Finset V // e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v}

/-- Undirected triangles of a simple graph `G` represented as `3`-element cliques. -/
abbrev UndirTri {V : Type u} (G : SimpleGraph V) : Type u :=
  {t : Finset V // t.card = 3 ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v}

/-- Undirected triangle `t` contains undirected edge `e`. -/
def undirTriHasEdge {V : Type u} (G : SimpleGraph V) (t : UndirTri G) (e : UndirEdge G) : Prop :=
  e.1 ⊆ t.1

/-- Undirected triangle transversal number `τ(G)`: minimum size of an edge set hitting every
triangle of `G`. -/
noncomputable def tauUndir {V : Type u} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (UndirEdge G),
    (∀ t : UndirTri G, ∃ e ∈ C, undirTriHasEdge G t e) ∧ C.card = k}

/-- Undirected triangle packing number `ν(G)`: maximum size of a pairwise edge-disjoint family
of triangles of `G`. -/
noncomputable def nuUndir {V : Type u} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset (UndirTri G),
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
      ∀ e : UndirEdge G, ¬ (undirTriHasEdge G t₁ e ∧ undirTriHasEdge G t₂ e)) ∧
    P.card = k}

/-- Undirected triangle transversal number `τ(G, H)` restricted to a triangle family `H`. -/
noncomputable def tauUndirOn {V : Type u} (G : SimpleGraph V) (H : Finset (UndirTri G)) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (UndirEdge G),
    (∀ t ∈ H, ∃ e ∈ C, undirTriHasEdge G t e) ∧ C.card = k}

/-- Undirected triangle packing number `ν(G, H)` restricted to a triangle family `H`. -/
noncomputable def nuUndirOn {V : Type u} (G : SimpleGraph V) (H : Finset (UndirTri G)) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset (UndirTri G), P ⊆ H ∧
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
      ∀ e : UndirEdge G, ¬ (undirTriHasEdge G t₁ e ∧ undirTriHasEdge G t₂ e)) ∧
    P.card = k}

/-- Delete a finite set of directed arcs `F ⊆ V × V` from `D`. -/
def Digraph.deleteArcs {V : Type u} (D : Digraph V) (F : Finset (V × V)) : Digraph V where
  adj u v := D.adj u v ∧ (u, v) ∉ F
  loopless v h := D.loopless v h.1

/-- `F ⊆ V × V` is a feedback arc set of `D` if `D \ F` has no simple directed cycle. -/
def Digraph.IsFeedbackArcSet {V : Type u} (D : Digraph V) (F : Finset (V × V)) : Prop :=
  ∀ c : List V, ¬ (D.deleteArcs F).IsDirCycle c

/-- Minimum cardinality `β(D)` of a feedback arc set of `D`. -/
noncomputable def Digraph.fasNum {V : Type u} (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (V × V), D.IsFeedbackArcSet F ∧ F.card = k}

/-- Number `γ(D)` of unordered distinct non-adjacent vertex pairs in a finite digraph `D`. -/
noncomputable def Digraph.nonEdgeCount {V : Type u} [Fintype V] (D : Digraph V) : ℕ :=
  ((Finset.univ.powersetCard 2).filter fun e => ∀ u ∈ e, ∀ v ∈ e, ¬ D.adj u v).card

/-- Independence number `α(G)` of a finite simple graph `G`. -/
noncomputable def indepNum {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (Finset.univ.powerset.filter (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)).sup Finset.card

/-- Orthonormal representation of `G` in `ℝ^d`: unit vectors `u v` with `u x ⬝ᵥ u y = 0` for
distinct non-adjacent vertices `x, y`. -/
def IsOrthoRep {V : Type u} (G : SimpleGraph V) (d : ℕ) (u : V → Fin d → ℝ) : Prop :=
  (∀ v : V, u v ⬝ᵥ u v = 1) ∧ ∀ x y : V, x ≠ y → ¬ G.Adj x y → u x ⬝ᵥ u y = 0

/-- Lovász `ϑ`-function via orthonormal representations and unit handles `c ∈ ℝ^d`. -/
noncomputable def lovaszTheta {V : Type u} (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
    IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2}

/-- Predicate that `K : Finset V` is a clique of `G`. -/
def IsCliqueFinset {V : Type u} (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v

/-- Fractional clique cover number `χ̄_f(G)` of a finite simple graph `G`. -/
noncomputable def fracCliqueCover {V : Type u} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {s : ℝ | ∃ y : Finset V → ℝ,
    (∀ K : Finset V, 0 ≤ y K) ∧
    (∀ K : Finset V, ¬ IsCliqueFinset G K → y K = 0) ∧
    (∀ v : V, 1 ≤ ∑ K : Finset V, if v ∈ K then y K else 0) ∧
    s = ∑ K : Finset V, y K}

/-- Integer clique cover number `χ̄(G)` of a finite simple graph `G`. -/
noncomputable def cliqueCover {V : Type u} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ C : Fin m → Finset V,
    (∀ r : Fin m, IsCliqueFinset G (C r)) ∧ ∀ v : V, ∃ r : Fin m, v ∈ C r}

/-- The canonical 5-cycle `C₅` on `Fin 5`. -/
def graphC5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

/-- Proper `L`-list-coloring of a simple graph `G`. -/
def HasListColoring {V C : Type u} (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ c : V → C, (∀ v : V, c v ∈ L v) ∧ ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Orbit equivalence relation of a permutation `π : Equiv.Perm D`. -/
def permOrbitSetoid {D : Type u} (π : Equiv.Perm D) : Setoid D where
  r := π.SameCycle
  iseqv := ⟨fun x => Equiv.Perm.SameCycle.refl π x, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Finite combinatorial map / rotation system `(D, α, σ)` on dart set `D`. -/
structure CombMap (D : Type u) where
  α : Equiv.Perm D
  σ : Equiv.Perm D
  α_invol : ∀ d : D, α (α d) = d
  α_ne : ∀ d : D, α d ≠ d

/-- Face permutation `φ := σ⁻¹ * α` of a combinatorial map `M`. -/
def CombMap.φ {D : Type u} (M : CombMap D) : Equiv.Perm D := M.σ⁻¹ * M.α

/-- Vertices of `M` (cycles of `σ`). -/
abbrev CombMap.Vertex {D : Type u} (M : CombMap D) : Type u := Quotient (permOrbitSetoid M.σ)

/-- Connected-component setoid of `M` generated by `σ` and `α`. -/
def CombMap.compSetoid {D : Type u} (M : CombMap D) : Setoid D where
  r := Relation.EqvGen fun x y => y = M.σ x ∨ y = M.α x
  iseqv := Relation.EqvGen.is_equivalence _

/-- Planarity of a finite combinatorial map `M`: Euler characteristic `V - E + F = 2 C`. -/
noncomputable def CombMap.IsPlanar {D : Type u} [Fintype D] (M : CombMap D) : Prop :=
  (Fintype.card (Quotient (permOrbitSetoid M.σ)) : ℤ) -
  (Fintype.card (Quotient (permOrbitSetoid M.α)) : ℤ) +
  (Fintype.card (Quotient (permOrbitSetoid M.φ)) : ℤ) =
  2 * (Fintype.card (Quotient M.compSetoid) : ℤ)

/-- Underlying simple graph on the vertices of a combinatorial map `M`. -/
def CombMap.toSimpleGraph {D : Type u} (M : CombMap D) : SimpleGraph M.Vertex where
  Adj u v := u ≠ v ∧ ∃ d : D,
    Quotient.mk (permOrbitSetoid M.σ) d = u ∧
    Quotient.mk (permOrbitSetoid M.σ) (M.α d) = v
  symm := ⟨fun _ _ ⟨hne, d, h1, h2⟩ => ⟨hne.symm, M.α d, h2, by rwa [M.α_invol]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- An `A`-path in `G`: duplicate-free path of length `≥ 2` whose endpoints lie in `A` and whose
internal vertices all lie outside `A`. -/
def IsAPath {V : Type u} (G : SimpleGraph V) (A : Finset V) (p : List V) : Prop :=
  ∃ hne : p ≠ [],
    p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length ∧
    p.head hne ∈ A ∧ p.getLast hne ∈ A ∧
    ∀ v ∈ p.tail.dropLast, v ∉ A

/-- Maximum number of pairwise vertex-disjoint `A`-paths in `G`. -/
noncomputable def maxAPaths {V : Type u} (G : SimpleGraph V) (A : Finset V) : ℕ :=
  sSup {k : ℕ | ∃ P : Fin k → List V,
    (∀ i : Fin k, IsAPath G A (P i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j}

/-- Vertex-deleted subgraph `G - X` on `{v : V // v ∉ X}`. -/
def deleteVerts {V : Type u} (G : SimpleGraph V) (X : Finset V) : SimpleGraph {v : V // v ∉ X} where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h⟩

/-- Gallai's dual objective `|X| + ∑_{C ∈ comp(G - X)} ⌊|C ∩ A| / 2⌋`. -/
noncomputable def gallaiBound {V : Type u} [Fintype V] (G : SimpleGraph V) (A X : Finset V) : ℕ :=
  X.card + ∑ C : (deleteVerts G X).ConnectedComponent,
    (Finset.univ.filter fun x : {v : V // v ∉ X} =>
      (deleteVerts G X).connectedComponentMk x = C ∧ x.1 ∈ A).card / 2

/-- An `S`-path for a pairwise disjoint family `S : Fin r → Finset V`: duplicate-free path of
length `≥ 2` joining distinct parts `S i, S j` with no internal vertices in `⋃ S`. -/
def IsSPath {V : Type u} (G : SimpleGraph V) {r : ℕ} (S : Fin r → Finset V) (p : List V) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length ∧
    (∃ i j : Fin r, i ≠ j ∧ p.head hne ∈ S i ∧ p.getLast hne ∈ S j) ∧
    (∀ v ∈ p.tail.dropLast, ∀ i : Fin r, v ∉ S i)

/-- Maximum number of pairwise vertex-disjoint `S`-paths in `G`. -/
noncomputable def maxSPaths {V : Type u} (G : SimpleGraph V) {r : ℕ} (S : Fin r → Finset V) : ℕ :=
  sSup {k : ℕ | ∃ P : Fin k → List V,
    (∀ i : Fin k, IsSPath G S (P i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j}

/-- Mader boundary of `U` relative to terminal union `⋃ S` and separator `U₀`. -/
noncomputable def maderBoundary {V : Type u} (G : SimpleGraph V) {r : ℕ}
    (S : Fin r → Finset V) (U₀ U : Finset V) : Finset V :=
  U.filter fun v => (∃ i : Fin r, v ∈ S i) ∨ ∃ w : V, w ∉ U₀ ∧ w ∉ U ∧ G.Adj v w

/-- A Mader partition `(U₀, parts)` of `V` for `(G, S)`. -/
structure MaderPartition {V : Type u} [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (S : Fin r → Finset V) where
  U₀ : Finset V
  parts : Finset (Finset V)
  parts_disj : ∀ U₁ ∈ parts, ∀ U₂ ∈ parts, U₁ ≠ U₂ → Disjoint U₁ U₂
  disj_U₀ : ∀ U ∈ parts, Disjoint U₀ U
  cover : ∀ v : V, v ∈ U₀ ∨ ∃ U ∈ parts, v ∈ U
  blocks : ∀ p : List V, IsSPath G S p →
    (∃ v ∈ p, v ∈ U₀) ∨
    (∃ U ∈ parts, ∃ (i : ℕ) (hi : i + 1 < p.length), p[i] ∈ U ∧ p[i + 1] ∈ U)

/-- Objective value `|U₀| + ∑_{U ∈ parts} ⌊|B(U)| / 2⌋` of a Mader partition. -/
noncomputable def MaderPartition.val {V : Type u} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    {S : Fin r → Finset V} (P : MaderPartition G S) : ℕ :=
  P.U₀.card + ∑ U ∈ P.parts, (maderBoundary G S P.U₀ U).card / 2

/-- Induced bipartite vertex subset of a simple graph `G`. -/
def IsBipartiteSubset {V : Type u} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ col : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → col u ≠ col v

/-- Maximum cardinality `α_bip(G)` of an induced bipartite subgraph of a finite simple graph `G`. -/
noncomputable def maxBipartiteInduced {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset V).powerset.filter (IsBipartiteSubset G)).sup Finset.card

/-- Vertex-product-weighted feedback arc set number `β_w(D)`. -/
noncomputable def Digraph.weightedFAS {V : Type u} (D : Digraph V) (w : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ F : Finset (V × V), D.IsFeedbackArcSet F ∧ r = ∑ e ∈ F, w e.1 * w e.2}

/-- Vertex-product-weighted unordered non-edge deficit `γ_w(D)`. -/
noncomputable def Digraph.nonEdgeWeight {V : Type u} [Fintype V] (D : Digraph V) (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    if u ≠ v ∧ ¬ D.adj u v ∧ ¬ D.adj v u then w u * w v else 0

/-- Every parallel pair of square-middles `(u, v)` sharing a directed-square diagonal `(i, j)`
is non-adjacent in `D`. -/
def Digraph.ParallelNonadj {V : Type u} (D : Digraph V) : Prop :=
  ∀ u v : V, u ≠ v →
    (∃ i j : V,
      (∃ a : V, D.adj i a ∧ D.adj a j) ∧
      (∃ b : V, D.adj j b ∧ D.adj b i) ∧
      D.adj i u ∧ D.adj u j ∧ D.adj i v ∧ D.adj v j) →
    ¬ D.adj u v ∧ ¬ D.adj v u

/-- Every parallel pair of square-middles has no directed path of length `1` or `2` in either direction. -/
def Digraph.ParallelNoShortPath {V : Type u} (D : Digraph V) : Prop :=
  ∀ u v : V, u ≠ v →
    (∃ i j : V,
      (∃ a : V, D.adj i a ∧ D.adj a j) ∧
      (∃ b : V, D.adj j b ∧ D.adj b i) ∧
      D.adj i u ∧ D.adj u j ∧ D.adj i v ∧ D.adj v j) →
    ¬ D.adj u v ∧ ¬ D.adj v u ∧
      (∀ w : V, ¬ (D.adj u w ∧ D.adj w v)) ∧
      (∀ w : V, ¬ (D.adj v w ∧ D.adj w u))

/-- Fractional undirected triangle transversal number `τ*(G, H)` restricted to `H`. -/
noncomputable def tauStarUndirOn {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : Finset (UndirTri G)) : ℝ :=
  sInf {s : ℝ | ∃ x : UndirEdge G → ℝ,
    (∀ e : UndirEdge G, 0 ≤ x e) ∧
    (∀ t ∈ H, 1 ≤ ∑ e : UndirEdge G, if undirTriHasEdge G t e then x e else 0) ∧
    s = ∑ e : UndirEdge G, x e}

/-- Fractional undirected triangle packing number `ν*(G, H)` restricted to `H`. -/
noncomputable def nuStarUndirOn {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : Finset (UndirTri G)) : ℝ :=
  sSup {s : ℝ | ∃ y : UndirTri G → ℝ,
    (∀ t : UndirTri G, 0 ≤ y t) ∧
    (∀ t : UndirTri G, t ∉ H → y t = 0) ∧
    (∀ e : UndirEdge G, ∑ t ∈ H, (if undirTriHasEdge G t e then y t else 0) ≤ 1) ∧
    s = ∑ t ∈ H, y t}

/-- Directed-triangle packing number `ν_{C₃}(D, F)` restricted to a subfamily `F`. -/
noncomputable def nuC3On {V : Type u} [Fintype V] (D : Digraph V) (F : Finset (DirTri D)) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset (DirTri D), P ⊆ F ∧
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → ∀ e : Arc D, ¬ (triHasArc D t₁ e ∧ triHasArc D t₂ e)) ∧
    P.card = k}

/-- Fractional directed-triangle packing number `ν*_{C₃}(D, F)` restricted to `F`. -/
noncomputable def nuStarC3On {V : Type u} [Fintype V] (D : Digraph V)
    (F : Finset (DirTri D)) : ℝ :=
  sSup {s : ℝ | ∃ y : DirTri D → ℝ,
    (∀ t : DirTri D, 0 ≤ y t) ∧
    (∀ t : DirTri D, t ∉ F → y t = 0) ∧
    (∀ e : Arc D, ∑ t ∈ F, (if triHasArc D t e then y t else 0) ≤ 1) ∧
    s = ∑ t ∈ F, y t}

/-- Vertex-disjoint directed-cycle packing number `ν_cyc(D)`. -/
noncomputable def Digraph.vcycNum {V : Type u} (D : Digraph V) : ℕ :=
  sSup {k : ℕ | D.HasKDisjointDirCycles k}

/-- A feedback vertex set of `D` hitting every simple directed cycle. -/
def Digraph.IsFVS {V : Type u} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ c : List V, D.IsDirCycle c → ∃ v ∈ c, v ∈ S

/-- Minimum cardinality `τ_fvs(D)` of a feedback vertex set of `D`. -/
noncomputable def Digraph.fvsNum {V : Type u} (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, D.IsFVS S ∧ S.card = k}

/-- Fractional feedback vertex set / fractional directed-cycle packing value `p*(D) = ν_cyc*(D)`. -/
noncomputable def Digraph.nuCycStar {V : Type u} [Fintype V] (D : Digraph V) : ℝ :=
  sInf {s : ℝ | ∃ x : V → ℝ,
    (∀ v : V, 0 ≤ x v) ∧
    (∀ c : List V, D.IsDirCycle c → (1 : ℝ) ≤ ∑ v ∈ c.toFinset, x v) ∧
    s = ∑ v : V, x v}

/-- Explicit degree-only fractional gap threshold `η_d = 1 / (10 d² (1 + 18 d)^{⌊(d+1)/2⌋})`. -/
noncomputable def btGapEta (d : ℕ) : ℝ :=
  1 / (10 * (d : ℝ) ^ 2 * (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2))

/-- Fractional acyclic cover of weight at most `θ` (`vecChiF(D) ≤ θ`). -/
def Digraph.HasFracAcyclicCover {V : Type u} [Fintype V] (D : Digraph V) (θ : ℝ) : Prop :=
  0 < θ ∧ ∃ x : Finset V → ℝ,
    (∀ U : Finset V, 0 ≤ x U) ∧
    (∀ U : Finset V, 0 < x U → D.IsAcyclic U) ∧
    (∑ U : Finset V, x U ≤ θ) ∧
    (∀ v : V, 1 ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset V => v ∈ U), x U)

/-- `D` is `k`-dichoosable if every list assignment with `|L v| ≥ k` admits a coloring in which
every color class induces an acyclic subdigraph of `D`. -/
def Digraph.IsKDichoosable {V : Type u} (D : Digraph V) (k : ℕ) : Prop :=
  ∀ (C : Type u) (L : V → Finset C),
    (∀ v : V, k ≤ (L v).card) →
    ∃ c : V → C, (∀ v : V, c v ∈ L v) ∧
      ∀ a : C, ∀ v : V,
        ¬ Relation.TransGen (fun x y => c x = a ∧ c y = a ∧ D.adj x y) v v

/-! ## Flagship Challenge Theorems (44) -/

/-- **1. Caccetta–Häggkvist Upper Half-Plane & First Subdiagonal (All `q ≥ 1`, `1 ≤ d ≤ q + 1`):**
every finite nonempty `q`-cycle-free digraph with minimum out-degree `≥ d` satisfies
`q * d + 1 ≤ |V|`. -/
theorem ch_upper_half_plane_and_first_subdiagonal
    {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q + 1)
    (hQ : D.IsQFree q) (hdeg : ∀ v : V, d ≤ D.outDeg v) :
    q * d + 1 ≤ Fintype.card V := sorry

/-- **2. Continuous Real-Weighted Caccetta–Häggkvist Full Diagonal (All `q ≥ 1`, `0 < δ ≤ q`):**
for arbitrary real vertex weights `w v ≥ 1` (unbounded `w_max`) and weighted out-degree `≥ δ`,
`q * δ + (∑ v, (w v)^2) / (∑ v, w v) ≤ ∑ v, w v`. -/
theorem ch_real_weighted_diagonal_allQ
    {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : D.IsQFree q) {w : V → ℝ} (hw : ∀ v : V, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδq : δ ≤ (q : ℝ))
    (hdeg : ∀ v : V, δ ≤ D.wOutDeg w v) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / (∑ v : V, w v) ≤ ∑ v : V, w v := sorry

/-- **3. Unconditional Real-Weighted Caccetta–Häggkvist First Subdiagonal (All `q ≥ 1`, `0 < δ ≤ q + 1`):**
for arbitrary real vertex weights `w v ≥ 1` and weighted out-degree `≥ δ`,
`q * δ + 1 ≤ ∑ v, w v`. -/
theorem ch_real_weighted_first_subdiagonal_allQ
    {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : D.IsQFree q) {w : V → ℝ} (hw : ∀ v : V, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hdeg : ∀ v : V, δ ≤ D.wOutDeg w v) :
    (q : ℝ) * δ + 1 ≤ ∑ v : V, w v := sorry

/-- **4. Sharp Oriented Partial 3-Tree Tuza (`3τ ≤ 4ν`):**
every finite oriented partial `3`-tree satisfies `3 * tauC3 D ≤ 4 * nuC3 D`. -/
theorem tuza_oriented_partial_three_tree_four_thirds
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented) (h3 : IsPartialKTree D.underlying 3) :
    3 * tauC3 D ≤ 4 * nuC3 D := sorry

/-- **5. Multiplicity-`≤ 3` Oriented Tuza (`73τ ≤ 144ν`):**
every finite oriented graph in which every arc lies in at most `3` directed triangles satisfies
`73 * tauC3 D ≤ 144 * nuC3 D`. -/
theorem tuza_oriented_mult_le_three_144_73
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hmult : ∀ e : Arc D, (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card ≤ 3) :
    73 * tauC3 D ≤ 144 * nuC3 D := sorry

/-- **6. Sharp Oriented Exact-3-Regular Directed-Triangle Floor (`≥ 27`):**
every finite oriented graph with at least one directed triangle in which every active arc lies in
exactly `3` directed triangles has at least `27` directed triangles. -/
theorem tuza_oriented_exact_three_reg_ge_27
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hreg : ∀ e : Arc D,
      (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card = 0 ∨
      (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card = 3)
    (hne : Nonempty (DirTri D)) :
    27 ≤ Fintype.card (DirTri D) := sorry

/-- **7. Erdős–Székely Quasi-Kernels on Partial 3-Trees (Digons Allowed):**
every finite nonempty sink-free digraph whose underlying simple graph is a partial `3`-tree has a
`2`-quasi-kernel `K` with `2 * K.card ≤ Fintype.card V`. -/
theorem es_qk_partial_three_tree_half
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hsf : D.IsSinkFree) (h3 : IsPartialKTree D.underlying 3) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 2 * K.card ≤ Fintype.card V := sorry

/-- **8. Unconditional Erdős–Székely Quasi-Kernels for `Δ⁻ ≤ 6 ∧ Δ⁻_asym ≤ 5` (Digons Allowed):**
every finite nonempty sink-free digraph with `inDeg v ≤ 6` and `asymInDeg v ≤ 5` for all `v` has a
`2`-quasi-kernel `K` with `2 * K.card ≤ Fintype.card V`. -/
theorem es_qk_indegree_le_six_asym_le_five_half
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6)
    (hΔa : ∀ v : V, D.asymInDeg v ≤ 5) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 2 * K.card ≤ Fintype.card V := sorry

/-- **9. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 6` (Digons Allowed):**
every finite nonempty sink-free digraph with `inDeg v ≤ 6` for all `v` has a `2`-quasi-kernel `K`
with `346 * K.card ≤ 205 * Fintype.card V`. -/
theorem es_qk_indegree_le_six_bound
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 346 * K.card ≤ 205 * Fintype.card V := sorry

/-- **10. Neumann–Lara `2`-Dicolorability of Oriented Partial 3-Trees:**
every finite oriented partial `3`-tree admits an acyclic `2`-coloring. -/
theorem nl_oriented_partial_three_tree_two_dicolorable
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented) (h3 : IsPartialKTree D.underlying 3) :
    ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c := sorry

/-- **11. Universal Tournament `C₃`-Tuza Gap Below 2:**
there exists a single universal positive natural number `Q` such that every finite tournament `D`
(of arbitrary order and arbitrary score sequence) satisfies
`Q * tauC3 D + nuC3 D ≤ 2 * Q * nuC3 D`. -/
theorem tuza_tournament_universal_gap :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
        D.IsTournament →
        Q * tauC3 D + nuC3 D ≤ 2 * Q * nuC3 D := sorry

/-- **12. Multiplicity-`≤ 3` Oriented Tuza (`25τ ≤ 49ν`):**
every finite oriented graph in which every arc lies in at most `3` directed triangles satisfies
`25 * tauC3 D ≤ 49 * nuC3 D`. -/
theorem tuza_oriented_mult_le_three_49_25
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hmult : ∀ e : Arc D, (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card ≤ 3) :
    25 * tauC3 D ≤ 49 * nuC3 D := sorry

/-- **13. Oriented Exact-3-Regular Tuza (`50τ ≤ 93ν`):**
every finite oriented graph in which every active arc lies in exactly `3` directed triangles
satisfies `50 * tauC3 D ≤ 93 * nuC3 D`. -/
theorem tuza_oriented_exact_three_reg_93_50
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hreg : ∀ e : Arc D,
      (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card = 0 ∨
      (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card = 3) :
    50 * tauC3 D ≤ 93 * nuC3 D := sorry

/-- **14. Unrestricted Asymmetric-Indegree-`≤ 5` Erdős–Székely Quasi-Kernels (Digons Allowed, Zero Total-Indegree Cap):**
every finite sink-free digraph with `asymInDeg v ≤ 5` for all `v` (arbitrary digons, zero cap on
total in-degree or out-degree) has a `2`-quasi-kernel `K` with `2 * K.card ≤ Fintype.card V`. -/
theorem es_qk_asym_indegree_le_five_half
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔa : ∀ v : V, D.asymInDeg v ≤ 5) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 2 * K.card ≤ Fintype.card V := sorry

/-- **15. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 6` (`19|K| ≤ 10|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 6` for all `v` has a `2`-quasi-kernel `K` with
`19 * K.card ≤ 10 * Fintype.card V`. -/
theorem es_qk_indegree_le_six_ten_nineteenths
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 19 * K.card ≤ 10 * Fintype.card V := sorry

/-- **16. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 7` (`16|K| ≤ 9|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 7` for all `v` has a `2`-quasi-kernel `K` with
`16 * K.card ≤ 9 * Fintype.card V`. -/
theorem es_qk_indegree_le_seven_nine_sixteenths
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 7) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 16 * K.card ≤ 9 * Fintype.card V := sorry

/-- **17. Undirected Tuza on All `4`-Degenerate Simple Graphs (`τ ≤ 2ν`):**
every finite `4`-degenerate simple graph satisfies `tauUndir G ≤ 2 * nuUndir G`. -/
theorem tuza_undirected_four_degenerate
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h4 : IsKDegenerate G 4) :
    tauUndir G ≤ 2 * nuUndir G := sorry

/-- **18. Undirected Tuza on All `8`-Degenerate `K₄`-Free Simple Graphs (`τ ≤ 2ν`):**
every finite `8`-degenerate `K₄`-free simple graph satisfies `tauUndir G ≤ 2 * nuUndir G`. -/
theorem tuza_undirected_eight_degenerate_k4_free
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h8 : IsKDegenerate G 8) (hk4 : IsK4Free G) :
    tauUndir G ≤ 2 * nuUndir G := sorry

/-- **19. Global `K₄`-Free Undirected Fractional Tuza (`3ν* ≤ 5ν`):**
for every finite `K₄`-free simple graph `G` and every fractional triangle packing `y`,
`3 * ∑ t : UndirTri G, y t ≤ 5 * (nuUndir G : ℝ)`. -/
theorem tuza_undirected_k4_free_frac_five_thirds
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk4 : IsK4Free G) (y : UndirTri G → ℝ)
    (hy0 : ∀ t : UndirTri G, 0 ≤ y t)
    (hy1 : ∀ e : UndirEdge G,
      ∑ t ∈ Finset.univ.filter (fun t : UndirTri G => undirTriHasEdge G t e), y t ≤ 1) :
    3 * ∑ t : UndirTri G, y t ≤ 5 * (nuUndir G : ℝ) := sorry

/-- **20. Oriented Tuza Potential Rounding (`25τ ≤ 42τ*`):**
for every finite oriented graph `D` and every fractional directed-triangle transversal `x`,
`25 * (tauC3 D : ℝ) ≤ 42 * ∑ e : Arc D, x e`. -/
theorem tuza_oriented_potential_rounding_42_25
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented) (x : Arc D → ℝ)
    (hx0 : ∀ e : Arc D, 0 ≤ x e)
    (hx1 : ∀ t : DirTri D,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e : Arc D => triHasArc D t e), x e) :
    25 * (tauC3 D : ℝ) ≤ 42 * ∑ e : Arc D, x e := sorry

/-- **21. Multiplicity-`≤ 3` Oriented Tuza (`23τ ≤ 45ν`):**
every finite oriented graph in which every arc lies in at most `3` directed triangles satisfies
`23 * tauC3 D ≤ 45 * nuC3 D`. -/
theorem tuza_oriented_mult_le_three_45_23
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hmult : ∀ e : Arc D, (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card ≤ 3) :
    23 * tauC3 D ≤ 45 * nuC3 D := sorry

/-- **22. `α`-Packing-Dense Oriented Tuza Gap Below 2:**
for every `α > 0`, there exists `ε > 0` such that every finite oriented graph `D` with
`α * |V|^2 ≤ nuC3 D` satisfies `(tauC3 D : ℝ) ≤ (2 - ε) * (nuC3 D : ℝ)`. -/
theorem tuza_oriented_alpha_packing_dense_gap {α : ℝ} (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
        D.IsOriented →
        α * (Fintype.card V : ℝ) ^ 2 ≤ (nuC3 D : ℝ) →
        (tauC3 D : ℝ) ≤ (2 - ε) * (nuC3 D : ℝ) := sorry

/-- **23. Bermond–Thomassen `k = 2` (Digons Allowed):**
every finite nonempty digraph with `∀ v, 3 ≤ D.outDeg v` has `2` vertex-disjoint directed cycles. -/
theorem bt_bermond_thomassen_k2
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hdeg : ∀ v : V, 3 ≤ D.outDeg v) :
    D.HasKDisjointDirCycles 2 := sorry

/-- **24. All-`k` Bermond–Thomassen on Partial `3`-Trees (Digons Allowed):**
for every `k ≥ 1`, every finite nonempty digraph on a partial `3`-tree with
`∀ v, 2 * k - 1 ≤ D.outDeg v` has `k` vertex-disjoint directed cycles. -/
theorem bt_bermond_thomassen_allK_partial_three_tree
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (h3 : IsPartialKTree D.underlying 3) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : V, 2 * k - 1 ≤ D.outDeg v) :
    D.HasKDisjointDirCycles k := sorry

/-- **25. All-Degree Eulerian Sullivan Theorem:**
every finite nonempty Eulerian oriented graph `D` has a vertex `v` whose strict second
out-neighborhood has cardinality `≥ D.inDeg v`. -/
theorem snc_eulerian_sullivan_all_deg
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hOr : D.IsOriented) (hEul : ∀ v : V, D.inDeg v = D.outDeg v) :
    ∃ v : V, D.inDeg v ≤ (D.secondOutN v).card := sorry

/-- **26. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 6` (`1785|K| ≤ 926|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 6` for all `v` has a `2`-quasi-kernel `K` with
`1785 * K.card ≤ 926 * Fintype.card V`. -/
theorem es_qk_indegree_le_six_926_1785
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 1785 * K.card ≤ 926 * Fintype.card V := sorry

/-- **27. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 7` (`9071|K| ≤ 5040|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 7` for all `v` has a `2`-quasi-kernel `K` with
`9071 * K.card ≤ 5040 * Fintype.card V`. -/
theorem es_qk_indegree_le_seven_5040_9071
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 7) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 9071 * K.card ≤ 5040 * Fintype.card V := sorry

/-- **28. Nonplanar `Δ ≤ 5` Weighted Acyclic Subset (`5 ∑ w ≤ 12 ∑_{v ∈ S} w`, Zero 4CT/Borodin):**
every finite oriented graph `D` with `∀ v, D.inDeg v + D.outDeg v ≤ 5` and every nonnegative vertex
weight `w : V → ℝ` has an induced acyclic subset `S` with `5 * ∑ v : V, w v ≤ 12 * ∑ v ∈ S, w v`. -/
theorem nl_nonplanar_maxDeg_le_five_weighted_dag
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented) (hΔ : ∀ v : V, D.inDeg v + D.outDeg v ≤ 5)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ S : Finset V, D.IsAcyclic S ∧ 5 * ∑ v : V, w v ≤ 12 * ∑ v ∈ S, w v := sorry

/-- **29. Chudnovsky–Seymour–Sullivan Theorem (2008):**
every finite triangle-free oriented graph (`IsQFree 3`) with at least one non-adjacent vertex pair
(`0 < D.nonEdgeCount`) satisfies `D.fasNum < D.nonEdgeCount` (`β(D) < γ(D)`). -/
theorem css_triangle_free_fas_lt_nonEdge
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hQ : D.IsQFree 3) (hne : 0 < D.nonEdgeCount) :
    D.fasNum < D.nonEdgeCount := sorry

/-- **30. Lovász Sandwich Inequality & Exact Pentagon Capacity (`ϑ(C₅) = √5 < 5/2`):**
for every finite simple graph `G`, `α(G) ≤ ϑ(G) ≤ χ̄_f(G) ≤ χ̄(G)`, and for the 5-cycle `C₅`,
`ϑ(C₅) = √5 < 5 / 2 = χ̄_f(C₅)`. -/
theorem lovasz_sandwich_and_c5_theta :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (indepNum G : ℝ) ≤ lovaszTheta G ∧
      lovaszTheta G ≤ fracCliqueCover G ∧
      fracCliqueCover G ≤ (cliqueCover G : ℝ)) ∧
    (lovaszTheta graphC5 = Real.sqrt 5 ∧
      lovaszTheta graphC5 < (5 / 2 : ℝ) ∧
      fracCliqueCover graphC5 = (5 / 2 : ℝ)) := sorry

/-- **31. Planar 5-Choosability (Thomassen 1994), Galvin's Theorem (`χ'_ℓ = Δ`), & Dinitz's Conjecture:**
every finite planar combinatorial map is `5`-choosable, every finite bipartite simple graph of
maximum degree `≤ Δ` is `Δ`-list-edge-colorable, and every `n × n` grid with lists of size `≥ n`
admits a proper list coloring. -/
theorem planar_five_choosable_and_galvin_dinitz :
    (∀ {D : Type u} [Fintype D] (M : CombMap D), M.IsPlanar →
      ∀ {C : Type u} (L : M.Vertex → Finset C), (∀ v : M.Vertex, 5 ≤ (L v).card) →
      HasListColoring M.toSimpleGraph L) ∧
    (∀ {V C : Type u} [Fintype V] (G : SimpleGraph V) (Δ : ℕ),
      (∃ φ : V → Bool, ∀ u v : V, G.Adj u v → φ u ≠ φ v) →
      (∀ v : V, (Finset.univ.filter fun u : V => G.Adj v u).card ≤ Δ) →
      ∀ (L : UndirEdge G → Finset C), (∀ e : UndirEdge G, Δ ≤ (L e).card) →
      ∃ c : UndirEdge G → C,
        (∀ e : UndirEdge G, c e ∈ L e) ∧
        ∀ e₁ e₂ : UndirEdge G, e₁ ≠ e₂ → (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) → c e₁ ≠ c e₂) ∧
    (∀ {C : Type u} (n : ℕ) (L : Fin n → Fin n → Finset C),
      (∀ i j : Fin n, n ≤ (L i j).card) →
      ∃ f : Fin n → Fin n → C,
        (∀ i j : Fin n, f i j ∈ L i j) ∧
        (∀ i j₁ j₂ : Fin n, j₁ ≠ j₂ → f i j₁ ≠ f i j₂) ∧
        (∀ i₁ i₂ j : Fin n, i₁ ≠ i₂ → f i₁ j ≠ f i₂ j)) := sorry

/-- **32. Gallai's `A`-Paths Min-Max (1961) & Mader's `S`-Paths Min-Max (1978):**
for every finite simple graph `G`, both the maximum number of vertex-disjoint `A`-paths and the
maximum number of vertex-disjoint `S`-paths equal their exact dual partition minima. -/
theorem gallai_aPaths_and_mader_sPaths_minMax :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (A : Finset V),
      (∀ X : Finset V, maxAPaths G A ≤ gallaiBound G A X) ∧
      ∃ X : Finset V, maxAPaths G A = gallaiBound G A X) ∧
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {r : ℕ} (S : Fin r → Finset V),
      (∀ i j : Fin r, i ≠ j → Disjoint (S i) (S j)) →
      (∀ P : MaderPartition G S, maxSPaths G S ≤ P.val) ∧
      ∃ P : MaderPartition G S, maxSPaths G S = P.val) := sorry

/-- **33. Bermond–Thomassen `k = 3` (Lichiardopol–Pór–Sereni 2009, Digons Allowed):**
every finite nonempty digraph with `∀ v, 5 ≤ D.outDeg v` has `3` vertex-disjoint directed cycles. -/
theorem bt_bermond_thomassen_k3
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hdeg : ∀ v : V, 5 ≤ D.outDeg v) :
    D.HasKDisjointDirCycles 3 := sorry

/-- **34. Global Unconditional `K₄`-Free Undirected Tuza (`59τ ≤ 153ν`):**
every finite `K₄`-free simple graph `G` satisfies `59 * tauUndir G ≤ 153 * nuUndir G`. -/
theorem tuza_undirected_k4_free_global_153_59
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk4 : IsK4Free G) :
    59 * tauUndir G ≤ 153 * nuUndir G := sorry

/-- **35. Unconditional Cap-3 `K₄`-Free Undirected Tuza (`19τ ≤ 41ν`):**
every cap-3 triangle family `H` in a finite `K₄`-free simple graph `G` satisfies
`19 * tauUndirOn G H ≤ 41 * nuUndirOn G H`. -/
theorem tuza_undirected_k4_free_cap3_41_19
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk4 : IsK4Free G) (H : Finset (UndirTri G))
    (hcap : ∀ e : UndirEdge G, (H.filter fun t => undirTriHasEdge G t e).card ≤ 3) :
    19 * tauUndirOn G H ≤ 41 * nuUndirOn G H := sorry

/-- **36. Universal Weighted All-`q` Caccetta–Häggkvist (`100 q δ ≤ 127 W`, All `q ≥ 2`):**
for every `q ≥ 2`, every finite `q`-cycle-free digraph `D`, and every nonnegative vertex weight
`w : V → ℝ` with positive total weight `W = ∑ v, w v > 0` and weighted out-degree `≥ δ` on the
support of `w`, `100 * q * δ ≤ 127 * ∑ v, w v`. -/
theorem ch_universal_weighted_allQ_127_100
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) {q : ℕ}
    (hq : 2 ≤ q) (hQ : D.IsQFree q) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hW : 0 < ∑ v : V, w v) {δ : ℝ}
    (hdeg : ∀ v : V, 0 < w v → δ ≤ D.wOutDeg w v) :
    100 * (q : ℝ) * δ ≤ 127 * ∑ v : V, w v := sorry

/-- **37. Full Closure Erdős–Székely `Δ⁻ ≤ 6` (Digons Allowed, Zero `pOrd`):**
every finite sink-free digraph with `inDeg v ≤ 6` for all `v` (arbitrary digons, unbounded out-degree)
has a `2`-quasi-kernel `K` with `2 * K.card ≤ Fintype.card V`. -/
theorem es_qk_delta_le_six_exact_half
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 2 * K.card ≤ Fintype.card V := sorry

/-- **38. Global Zero-4CT Planar `H_{7,3}` Bipartite `3/7` & Unconditional `ES-QK` `4/7`:**
every finite planar combinatorial map has an induced bipartite subgraph covering at least `3/7` of
its vertices, and every sink-free digraph on it (arbitrary digons, unbounded `Δ⁻`) has a
`2`-quasi-kernel of size at most `4/7` of its vertices. -/
theorem planar_zero4CT_bipartite_three_sevenths_and_qk_four_sevenths
    {Dart : Type u} [Fintype Dart] [DecidableEq Dart] (M : CombMap Dart) (hP : M.IsPlanar) :
    3 * Fintype.card M.Vertex ≤ 7 * maxBipartiteInduced M.toSimpleGraph ∧
    ∀ (D : Digraph M.Vertex),
      (∀ u v : M.Vertex, D.adj u v → M.toSimpleGraph.Adj u v) →
      D.IsSinkFree →
      ∃ K : Finset M.Vertex, D.IsQuasiKernel K ∧ 7 * K.card ≤ 4 * Fintype.card M.Vertex := sorry

/-- **39. Global Unconditional Weighted CSS `15 β_w ≤ 11 γ_w`, `QFree(4)` `(3 - √5)/2`, & Correlated `2 β_w ≤ γ_w`:**
for every finite digraph and every nonnegative vertex weight `w ≥ 0`, `IsQFree 3` implies
`15 * weightedFAS ≤ 11 * nonEdgeWeight`, `IsQFree 4` implies
`2 * weightedFAS ≤ (3 - √5) * nonEdgeWeight`, and `IsQFree 3 ∧ ParallelNoShortPath` implies
`2 * weightedFAS ≤ nonEdgeWeight`. -/
theorem css_global_weighted_eleven_fifteenths_and_qfree4
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    (D.IsQFree 3 → 15 * D.weightedFAS w ≤ 11 * D.nonEdgeWeight w) ∧
    (D.IsQFree 4 → 2 * D.weightedFAS w ≤ (3 - Real.sqrt 5) * D.nonEdgeWeight w) ∧
    (D.IsQFree 3 → D.ParallelNoShortPath → 2 * D.weightedFAS w ≤ D.nonEdgeWeight w) := sorry

/-- **40. Parallel-Nonadjacent `CH(3)` (`3 δ⁺ + 1 ≤ |V|`):**
every finite nonempty triangle-free oriented digraph whose parallel square-middles are nonadjacent
satisfies `3 * r + 1 ≤ |V|` whenever every vertex has out-degree at least `r`. -/
theorem ch3_parallel_nonadj_three_outdeg_le
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hQ : D.IsQFree 3) (hPN : D.ParallelNonadj) {r : ℕ}
    (hdeg : ∀ v : V, r ≤ D.outDeg v) :
    3 * r + 1 ≤ Fintype.card V := sorry

/-- **41. Global Fractional Tuza `5 ν* ≤ 8 ν` (`K₄`-Free & Oriented) and Positive-Support `5 τ ≤ 12 ν`:**
every selected triangle family in a finite `K₄`-free simple graph and every selected directed-triangle
family in a finite oriented graph satisfies `5 * ν* ≤ 8 * ν`, and positive-support optimal covers
in `K₄`-free simple graphs satisfy `5 * τ ≤ 12 * ν`. -/
theorem tuza_fractional_eight_fifths_k4free_and_oriented :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsK4Free G → ∀ (H : Finset (UndirTri G)),
      5 * nuStarUndirOn G H ≤ 8 * (nuUndirOn G H : ℝ)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V),
      D.IsOriented → ∀ (F : Finset (DirTri D)),
      5 * nuStarC3On D F ≤ 8 * (nuC3On D F : ℝ)) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      IsK4Free G → ∀ (H : Finset (UndirTri G)) (x : UndirEdge G → ℝ),
      (∀ e : UndirEdge G, 0 ≤ x e) →
      (∀ t ∈ H, 1 ≤ ∑ e : UndirEdge G, if undirTriHasEdge G t e then x e else 0) →
      ∑ e : UndirEdge G, x e = tauStarUndirOn G H →
      (∀ t ∈ H, ∀ e : UndirEdge G, undirTriHasEdge G t e → 0 < x e) →
      5 * tauUndirOn G H ≤ 12 * nuUndirOn G H) := sorry

/-- **42. All-`k` Bermond–Thomassen (`MAD < 14`) & `k = 4` Digon Closure (Digons Allowed):**
unconditional all-`k` Bermond–Thomassen whenever every nonempty induced shadow has `< 7 |W|` edges,
plus `k = 4` Bermond–Thomassen whenever `δ⁺ ≥ 7` and `D` contains at least one digon. -/
theorem bt_allK_mad_lt_fourteen_and_k4_digon :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V),
      (∀ W : Finset V, W.Nonempty →
        ((Finset.univ.powersetCard 2).filter fun e =>
          e ⊆ W ∧ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ D.adj u v).card < 7 * W.card) →
      ∀ {k : ℕ}, 1 ≤ k → (∀ v : V, 2 * k - 1 ≤ D.outDeg v) →
      D.HasKDisjointDirCycles k) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V),
      (∀ v : V, 7 ≤ D.outDeg v) →
      (∃ x y : V, D.adj x y ∧ D.adj y x) →
      D.HasKDisjointDirCycles 4) := sorry

/-- **43. Bermond–Thomassen Fractional Gap Rigidity & Exact Integral Rounding:**
for every `d ≥ 2`, every finite nonempty digraph with `δ⁺(D) ≥ d` and
`2 * nuCycStar D ≤ d + 1 + btGapEta d` satisfies `2 * nuCycStar D = d + 1`,
`vcycNum D = (d + 1) / 2`, and `fvsNum D = d`. -/
theorem bt_fractional_gap_exact_integral_rounding
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ D.outDeg v)
    (hgap : 2 * D.nuCycStar ≤ (d : ℝ) + 1 + btGapEta d) :
    2 * D.nuCycStar = (d : ℝ) + 1 ∧
    D.vcycNum = (d + 1) / 2 ∧
    D.fvsNum = d := sorry

/-- **44. Neumann–Lara `Δ(D) ≤ 6` Below `5/2` (`13545/5419`, Given Proper Dir-Acyclic `5`-Coloring & `4/9` Core) and Unconditional Harutyunyan–Mohar `Δ(D) ≤ 4` `2`-Dichoosability:** -/
theorem nl_delta_le_six_below_five_halves_and_delta_four_two_dichoosable :
    (∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V),
      D.IsOriented → ∀ (c : V → Fin 5),
      (∀ u v : V, D.adj u v → c u ≠ c v) →
      (∀ i j : Fin 5, D.IsAcyclic (Finset.univ.filter fun v : V => c v = i ∨ c v = j)) →
      (∀ v : V, D.inDeg v + D.outDeg v ≤ 6) →
      (∀ S : Finset V,
        S ⊆ Finset.univ.filter (fun v : V =>
          D.inDeg v + D.outDeg v = 6 ∧
          3 ≤ ((Finset.univ.filter fun u => D.adj v u).image c).card ∧
          3 ≤ ((Finset.univ.filter fun u => D.adj u v).image c).card) →
        ∃ A : Finset V, A ⊆ S ∧ D.IsAcyclic A ∧ (4 / 9 : ℝ) * (S.card : ℝ) ≤ (A.card : ℝ)) →
      D.HasFracAcyclicCover (13545 / 5419) ∧ (13545 / 5419 : ℝ) < 5 / 2) ∧
    (∀ {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V),
      D.IsOriented → (∀ v : V, D.inDeg v + D.outDeg v ≤ 4) →
      D.IsKDichoosable 2) := sorry

end Challenge
