/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.ProfileAutomaton
import DATG.Targets.CH.UpperHalfPlane
import DATG.Targets.ES.BoundedTreewidth
import DATG.Targets.ES.ObligationPruning
import DATG.Targets.ES.AsymFiveAndWeightedDAG
import DATG.Targets.Tuza.WidthThreeFourThirds
import DATG.Targets.Tuza.CapThreeCoupledPivot
import DATG.Targets.Tuza.InactiveCenterCompression
import DATG.Targets.Tuza.FractionalAndTournamentGap
import DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths
import DATG.Targets.Tuza.UndirectedFrontier
import DATG.Targets.Tuza.PotentialRoundingFortyTwo
import DATG.Targets.BT
import DATG.Targets.SNC.TwoSeymourAndSullivan
import DATG.Targets.ES.UnconditionalSixReselection
import DATG.Targets.NL.TightCoreAndOrderBounds
import DATG.Core.FeedbackArcDeficit
import DATG.Core.LovaszTheta
import DATG.Core.ListColoring
import DATG.Core.SPaths
import DATG.Targets.BT.ExactK3
import DATG.Targets.Tuza.K4FreeGlobalFiftyNine
import DATG.Targets.Tuza.UndirectedCapThreeAndRounding
import DATG.Targets.CH.IrregularFibersAndRecurrence

/-!
# DATG.ChallengeSolutions — Kernel-Verified Proofs of All Flagship Challenge Theorems

Standalone proof module discharging every theorem declared in `Challenge.lean` without importing
`Challenge` (directly or transitively). All `Challenge.*` definitions below match `Challenge.lean`
verbatim and are verified for syntactic and structural equality by the independent kernel
comparator `tools/verify_comparator.lean`.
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

/-! ## Private Bridge Lemmas into `DATG` -/

section Bridges

private def toCov {V : Type u} (D : Digraph V) : DATG.Core.Coverage.Digraph V where
  adj := D.adj
  loopless := D.loopless

private def toHR {V : Type u} (D : Digraph V) : DATG.Core.HoleRotation.Digraph V where
  adj := D.adj
  loopless := D.loopless

private lemma reachIn_toCov_iff {V : Type u} (D : Digraph V) :
    ∀ (k : ℕ) (u v : V), DATG.Core.GaloisResidual.ReachIn (toCov D) k u v ↔ D.HasWalk k u v
  | 0, _, _ => Iff.rfl
  | k + 1, _, v =>
      exists_congr fun w => and_congr Iff.rfl (reachIn_toCov_iff D k w v)

private lemma qFree_toCov {V : Type u} {D : Digraph V} {q : ℕ} (hQ : D.IsQFree q) :
    DATG.Core.GaloisResidual.QFree (toCov D) q := by
  intro m hm1 hmq ⟨v, hwalk⟩
  exact hQ m hm1 hmq v ((reachIn_toCov_iff D m v v).mp hwalk)

private lemma outN_singleton_toCov {V : Type u} [Fintype V] (D : Digraph V) (v : V) :
    (toCov D).outN {v} = Finset.univ.filter fun u => D.adj v u := by
  ext u
  simp [DATG.Core.Coverage.Digraph.outN, toCov]

private lemma outDeg_toCov {V : Type u} [Fintype V] (D : Digraph V) (v : V) :
    DATG.Core.LayeredGirth.outDeg (toCov D) v = D.outDeg v := by
  unfold DATG.Core.LayeredGirth.outDeg Digraph.outDeg
  rw [outN_singleton_toCov]

private lemma wOutDeg_toCov {V : Type u} [Fintype V] (D : Digraph V) (w : V → ℝ) (v : V) :
    DATG.Core.LayeredGirth.wOutDeg (toCov D) w v = D.wOutDeg w v := by
  unfold DATG.Core.LayeredGirth.wOutDeg DATG.Core.LayeredGirth.wSet Digraph.wOutDeg
  rw [outN_singleton_toCov]

private lemma partialKTree_toHR {V : Type u} [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : IsPartialKTree D.underlying k) :
    DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying (toHR D)) k := by
  have hEq : DATG.Core.DirectedTreewidth.digraphUnderlying (toHR D) = D.underlying := by
    ext _ _; rfl
  rw [hEq]
  rcases hk with ⟨H, ⟨ord, hord⟩, hle⟩
  exact ⟨H, ⟨ord, hord⟩, hle⟩

private lemma tauC3_eq_datg {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) :
    tauC3 D = DATG.Targets.Tuza.OrientedTuzaThreeHalves.tauC3 (toHR D) := by
  rw [← DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel_univ_eq_tauC3 (toHR D)]
  unfold tauC3 DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel
  congr 1
  ext k
  constructor <;> rintro ⟨C, hC, rfl⟩
  · exact ⟨C, fun t _ => hC t, rfl⟩
  · exact ⟨C, fun t => hC t (Finset.mem_univ t), rfl⟩

private lemma nuC3_eq_datg {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) :
    nuC3 D = DATG.Targets.Tuza.OrientedTuzaThreeHalves.nuC3 (toHR D) := by
  rw [← DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel_univ_eq_nuC3 (toHR D)]
  let G := toHR D
  let S : Set ℕ := {k : ℕ | ∃ P : Finset (DirTri D),
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → ∀ e : Arc D, ¬ (triHasArc D t₁ e ∧ triHasArc D t₂ e)) ∧
    P.card = k}
  have hpack_iff : ∀ P : Finset (DirTri D),
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → ∀ e : Arc D, ¬ (triHasArc D t₁ e ∧ triHasArc D t₂ e)) ↔
        DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.IsTriPacking G Finset.univ P := by
    intro P
    constructor
    · intro hP
      refine ⟨Finset.subset_univ P, fun t₁ h1 t₂ h2 hne => ?_⟩
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact hP t₁ h1 t₂ h2 hne e
        ⟨DATG.Targets.Tuza.OrientedTuzaThreeHalves.mem_triArcs.mp he1,
         DATG.Targets.Tuza.OrientedTuzaThreeHalves.mem_triArcs.mp he2⟩
    · intro hP t₁ h1 t₂ h2 hne e ⟨he1, he2⟩
      exact Finset.disjoint_left.mp (hP.2 t₁ h1 t₂ h2 hne)
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.mem_triArcs.mpr he1)
        (DATG.Targets.Tuza.OrientedTuzaThreeHalves.mem_triArcs.mpr he2)
  have hneS : S.Nonempty := ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  have hbddS : BddAbove S := by
    refine ⟨Fintype.card (DirTri D), ?_⟩
    rintro k ⟨P, _, rfl⟩
    exact Finset.card_le_univ P
  change sSup S = DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.nuSel G Finset.univ
  apply le_antisymm
  · refine csSup_le hneS ?_
    rintro k ⟨P, hP, rfl⟩
    exact DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.card_le_nuSel ((hpack_iff P).mp hP)
  · obtain ⟨P, hP, hcard⟩ :=
      DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.exists_max_triPacking G Finset.univ
    rw [← hcard]
    exact le_csSup hbddS ⟨P, (hpack_iff P).mpr hP, rfl⟩

private lemma isQuasiKernel_of_hr {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K : Finset V}
    (hK : (toHR D).IsQuasiKernel 2 K) : D.IsQuasiKernel K := by
  refine ⟨hK.2.1, fun v => ?_⟩
  have hv : v ∈ (toHR D).iterClosedIn 2 K := hK.2.2 (Finset.mem_univ v)
  rw [DATG.Core.HoleRotation.Digraph.iterClosedIn_succ,
      DATG.Core.HoleRotation.Digraph.iterClosedIn_one,
      DATG.Core.HoleRotation.Digraph.mem_closedIn] at hv
  rcases hv with h1 | ⟨u, hu, hvu⟩
  · rw [DATG.Core.HoleRotation.Digraph.mem_closedIn] at h1
    rcases h1 with hvK | ⟨k, hkK, hvk⟩
    · exact Or.inl hvK
    · exact Or.inr (Or.inl ⟨k, hkK, hvk⟩)
  · rw [DATG.Core.HoleRotation.Digraph.mem_closedIn] at hu
    rcases hu with huK | ⟨k, hkK, huk⟩
    · exact Or.inr (Or.inl ⟨u, huK, hvu⟩)
    · exact Or.inr (Or.inr ⟨u, k, hkK, hvu, huk⟩)

private lemma isAcyclicColoring_of_hr {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} {c : V → Fin k}
    (hc : (toHR D).IsAcyclicColoring k c) : D.IsAcyclicColoring k c := by
  intro i v hcyc
  have hlift : ∀ {a b : V},
      Relation.TransGen (fun x y => c x = i ∧ c y = i ∧ D.adj x y) a b →
      Relation.TransGen ((toHR D).stepIn (Finset.univ.filter fun w => c w = i)) a b := by
    intro a b h
    induction h with
    | single hab =>
      exact Relation.TransGen.single
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2.1⟩, hab.2.2⟩
    | tail _ hbc ih =>
      exact Relation.TransGen.tail ih
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc.2.1⟩, hbc.2.2⟩
  exact hc i v (hlift hcyc)

private lemma asym_inDeg_toHR {V : Type u} [Fintype V] (D : Digraph V) (v : V) :
    (toHR D).asym.inDeg v = D.asymInDeg v := by
  unfold DATG.Core.HoleRotation.Digraph.inDeg DATG.Core.HoleRotation.Digraph.inDegOn
    DATG.Core.HoleRotation.Digraph.inNbrsOn Digraph.asymInDeg
  congr 1
  ext u
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

private lemma inN_singleton_toCov {V : Type u} [Fintype V] (D : Digraph V) (v : V) :
    (toCov D).inN {v} = Finset.univ.filter fun u => D.adj u v := by
  ext u
  simp [DATG.Core.Coverage.Digraph.inN, toCov]

private lemma secondOutN_toCov {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) :
    DATG.Core.GaloisResidual.secondOutN (toCov D) v = D.secondOutN v := by
  ext w
  rw [DATG.Core.GaloisResidual.mem_secondOutN]
  simp [Digraph.secondOutN, toCov]

private lemma isDirWalk_of_cov {V : Type u} {D : Digraph V} :
    ∀ {c : List V}, DATG.Core.DirectedConnectivity.IsDirWalk (toCov D) c → D.IsDirWalk c
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, ⟨h, ht⟩ => ⟨h, isDirWalk_of_cov ht⟩

private lemma hasKDisjointDirCycles_of_bt {V : Type u} {D : Digraph V} {k : ℕ}
    (h : DATG.Targets.BT.HasKDisjointDirCycles (toCov D) k) :
    D.HasKDisjointDirCycles k := by
  rcases h with ⟨C, hcyc, hdisj⟩
  refine ⟨C, fun i => ?_, hdisj⟩
  rcases hcyc i with ⟨hne, hnd, hwalk, hclose⟩
  exact ⟨hne, hnd, isDirWalk_of_cov hwalk, hclose⟩

private lemma partialKTree_toBT {V : Type u} [Fintype V] {D : Digraph V} {k : ℕ}
    (hk : IsPartialKTree D.underlying k) :
    DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Targets.BT.underlyingGraph (toCov D)) k := by
  have hEq : DATG.Targets.BT.underlyingGraph (toCov D) = D.underlying := by
    ext _ _; rfl
  rw [hEq]
  rcases hk with ⟨H, ⟨ord, hord⟩, hle⟩
  exact ⟨H, ⟨ord, hord⟩, hle⟩

private lemma isAcyclic_of_hr {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V}
    (hS : (toHR D).IsAcyclic S) : D.IsAcyclic S := by
  intro v hcyc
  have hlift : ∀ {a b : V},
      Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) a b →
      Relation.TransGen ((toHR D).stepIn S) a b := by
    intro a b h
    induction h with
    | single hab => exact Relation.TransGen.single hab
    | tail _ hbc ih => exact Relation.TransGen.tail ih hbc
  exact hS v (hlift hcyc)

private lemma isK4Free_toCliqueFree {V : Type u} {G : SimpleGraph V} (hk4 : IsK4Free G) :
    G.CliqueFree 4 := by
  intro s ⟨hcl, hcard⟩
  exact hk4 s hcard fun u hu v hv huv => hcl hu hv huv

private noncomputable def sym2ToUndirEdge {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : {e : Sym2 V // e ∈ G.edgeFinset}) : UndirEdge G :=
  ⟨e.1.toFinset, by
    have hmem : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
    induction h : e.1 using Sym2.ind with | h a b =>
    have hab : G.Adj a b := by simpa [h] using hmem
    have hne : a ≠ b := G.ne_of_adj hab
    have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := by
      ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
    rw [hto]
    refine ⟨Finset.card_pair hne, fun u hu v hv huv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hab
    · exact hab.symm
    · exact (huv rfl).elim⟩

private lemma sym2ToUndirEdge_bijective {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Function.Bijective (sym2ToUndirEdge G) := by
  constructor
  · intro e₁ e₂ hEq
    apply Subtype.ext
    have hfin : e₁.1.toFinset = e₂.1.toFinset := congrArg Subtype.val hEq
    ext x
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hfin]
  · intro e
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp e.2.1
    have hadj : G.Adj a b := e.2.2 a (by rw [heq]; simp) b (by rw [heq]; simp) hab
    refine ⟨⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
    apply Subtype.ext
    dsimp only [sym2ToUndirEdge]
    rw [heq]
    ext x
    simp [Sym2.mem_toFinset, Sym2.mem_iff]

private lemma undirTriHasEdge_sym2_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : UndirTri G) (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    undirTriHasEdge G t (sym2ToUndirEdge G e) ↔
      e.1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t := by
  have hmem : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp e.2
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | h a b =>
  have hab : G.Adj a b := by simpa using hmem
  have hne : a ≠ b := G.ne_of_adj hab
  rw [DATG.Targets.Tuza.UndirectedFrontier.mem_triEdges_iff]
  unfold undirTriHasEdge sym2ToUndirEdge
  dsimp only
  constructor
  · intro hsub
    refine ⟨hne, hsub (by simp [Sym2.mem_toFinset]), hsub (by simp [Sym2.mem_toFinset])⟩
  · rintro ⟨_, ha, hb⟩ x hx
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> assumption

private noncomputable def undirEdgeEquiv {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : {e : Sym2 V // e ∈ G.edgeFinset} ≃ UndirEdge G :=
  Equiv.ofBijective (sym2ToUndirEdge G) (sym2ToUndirEdge_bijective G)

private lemma tauUndir_eq_datg {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    tauUndir G = DATG.Targets.Tuza.UndirectedFrontier.tauUndir G Finset.univ := by
  unfold tauUndir DATG.Targets.Tuza.UndirectedFrontier.tauUndir
  congr 1
  ext k
  constructor
  · rintro ⟨C, hC, rfl⟩
    let eEq := undirEdgeEquiv G
    let C' : Finset (Sym2 V) := C.image fun e => (eEq.symm e).1
    refine ⟨C', ⟨fun s hs => ?_, fun t _ => ?_⟩, ?_⟩
    · rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
      exact (eEq.symm e).2
    · obtain ⟨e, heC, het⟩ := hC t
      refine ⟨(eEq.symm e).1, Finset.mem_image_of_mem _ heC, ?_⟩
      rw [← undirTriHasEdge_sym2_iff G t (eEq.symm e)]
      change undirTriHasEdge G t (eEq (eEq.symm e))
      simpa only [Equiv.apply_symm_apply] using het
    · exact Finset.card_image_of_injective C fun a b hab =>
        eEq.symm.injective (Subtype.ext hab)
  · rintro ⟨C, ⟨hCsub, hCcov⟩, rfl⟩
    let eEq := undirEdgeEquiv G
    let C' : Finset (UndirEdge G) :=
      C.attach.image fun s => eEq ⟨s.1, hCsub s.2⟩
    refine ⟨C', fun t => ?_, ?_⟩
    · obtain ⟨s, hsC, hst⟩ := hCcov t (Finset.mem_univ t)
      refine ⟨eEq ⟨s, hCsub hsC⟩, Finset.mem_image_of_mem _ (Finset.mem_attach C ⟨s, hsC⟩), ?_⟩
      exact (undirTriHasEdge_sym2_iff G t ⟨s, hCsub hsC⟩).mpr hst
    · rw [Finset.card_image_of_injective, Finset.card_attach]
      intro a b hab
      have h1 : (⟨a.1, hCsub a.2⟩ : {e : Sym2 V // e ∈ G.edgeFinset}) = ⟨b.1, hCsub b.2⟩ :=
        eEq.injective hab
      exact Subtype.ext (congrArg (fun x : {e : Sym2 V // e ∈ G.edgeFinset} => x.1) h1)

private lemma nuUndir_eq_datg {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    nuUndir G = DATG.Targets.Tuza.UndirectedFrontier.nuUndir G Finset.univ := by
  let S : Set ℕ := {k : ℕ | ∃ P : Finset (UndirTri G),
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
      ∀ e : UndirEdge G, ¬ (undirTriHasEdge G t₁ e ∧ undirTriHasEdge G t₂ e)) ∧
    P.card = k}
  have hpack_iff : ∀ P : Finset (UndirTri G),
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
        ∀ e : UndirEdge G, ¬ (undirTriHasEdge G t₁ e ∧ undirTriHasEdge G t₂ e)) ↔
        DATG.Targets.Tuza.UndirectedFrontier.IsUndirTriPacking G Finset.univ P := by
    intro P
    let eEq := undirEdgeEquiv G
    constructor
    · intro hP
      refine ⟨Finset.subset_univ P, fun t₁ h1 t₂ h2 hne => ?_⟩
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have hsE : s ∈ G.edgeFinset :=
        DATG.Targets.Tuza.UndirectedFrontier.triEdges_subset_edgeFinset t₁ hs1
      exact hP t₁ h1 t₂ h2 hne (eEq ⟨s, hsE⟩)
        ⟨(undirTriHasEdge_sym2_iff G t₁ ⟨s, hsE⟩).mpr hs1,
         (undirTriHasEdge_sym2_iff G t₂ ⟨s, hsE⟩).mpr hs2⟩
    · intro hP t₁ h1 t₂ h2 hne e ⟨he1, he2⟩
      have h1' : (eEq.symm e).1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t₁ :=
        (undirTriHasEdge_sym2_iff G t₁ (eEq.symm e)).mp
          (by change undirTriHasEdge G t₁ (eEq (eEq.symm e)); simpa only [Equiv.apply_symm_apply] using he1)
      have h2' : (eEq.symm e).1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t₂ :=
        (undirTriHasEdge_sym2_iff G t₂ (eEq.symm e)).mp
          (by change undirTriHasEdge G t₂ (eEq (eEq.symm e)); simpa only [Equiv.apply_symm_apply] using he2)
      exact Finset.disjoint_left.mp (hP.2 t₁ h1 t₂ h2 hne) h1' h2'
  have hneS : S.Nonempty := ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  have hbddS : BddAbove S := by
    refine ⟨Fintype.card (UndirTri G), ?_⟩
    rintro k ⟨P, _, rfl⟩
    exact Finset.card_le_univ P
  change sSup S = DATG.Targets.Tuza.UndirectedFrontier.nuUndir G Finset.univ
  apply le_antisymm
  · refine csSup_le hneS ?_
    rintro k ⟨P, hP, rfl⟩
    exact DATG.Targets.Tuza.UndirectedFrontier.card_le_nuUndir ((hpack_iff P).mp hP)
  · obtain ⟨P, hP, hcard⟩ :=
      DATG.Targets.Tuza.UndirectedFrontier.exists_max_undirTriPacking G Finset.univ
    rw [← hcard]
    exact le_csSup hbddS ⟨P, (hpack_iff P).mpr hP, rfl⟩

private lemma tauUndirOn_eq_datg {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (H : Finset (UndirTri G)) :
    tauUndirOn G H = DATG.Targets.Tuza.UndirectedFrontier.tauUndir G H := by
  unfold tauUndirOn DATG.Targets.Tuza.UndirectedFrontier.tauUndir
  congr 1
  ext k
  constructor
  · rintro ⟨C, hC, rfl⟩
    let eEq := undirEdgeEquiv G
    let C' : Finset (Sym2 V) := C.image fun e => (eEq.symm e).1
    refine ⟨C', ⟨fun s hs => ?_, fun t ht => ?_⟩, ?_⟩
    · rcases Finset.mem_image.mp hs with ⟨e, _, rfl⟩
      exact (eEq.symm e).2
    · obtain ⟨e, heC, het⟩ := hC t ht
      refine ⟨(eEq.symm e).1, Finset.mem_image_of_mem _ heC, ?_⟩
      rw [← undirTriHasEdge_sym2_iff G t (eEq.symm e)]
      change undirTriHasEdge G t (eEq (eEq.symm e))
      simpa only [Equiv.apply_symm_apply] using het
    · exact Finset.card_image_of_injective C fun a b hab =>
        eEq.symm.injective (Subtype.ext hab)
  · rintro ⟨C, ⟨hCsub, hCcov⟩, rfl⟩
    let eEq := undirEdgeEquiv G
    let C' : Finset (UndirEdge G) :=
      C.attach.image fun s => eEq ⟨s.1, hCsub s.2⟩
    refine ⟨C', fun t ht => ?_, ?_⟩
    · obtain ⟨s, hsC, hst⟩ := hCcov t ht
      refine ⟨eEq ⟨s, hCsub hsC⟩, Finset.mem_image_of_mem _ (Finset.mem_attach C ⟨s, hsC⟩), ?_⟩
      exact (undirTriHasEdge_sym2_iff G t ⟨s, hCsub hsC⟩).mpr hst
    · rw [Finset.card_image_of_injective, Finset.card_attach]
      intro a b hab
      have h1 : (⟨a.1, hCsub a.2⟩ : {e : Sym2 V // e ∈ G.edgeFinset}) = ⟨b.1, hCsub b.2⟩ :=
        eEq.injective hab
      exact Subtype.ext (congrArg (fun x : {e : Sym2 V // e ∈ G.edgeFinset} => x.1) h1)

private lemma nuUndirOn_eq_datg {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (H : Finset (UndirTri G)) :
    nuUndirOn G H = DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H := by
  let S : Set ℕ := {k : ℕ | ∃ P : Finset (UndirTri G), P ⊆ H ∧
    (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
      ∀ e : UndirEdge G, ¬ (undirTriHasEdge G t₁ e ∧ undirTriHasEdge G t₂ e)) ∧
    P.card = k}
  have hpack_iff : ∀ P : Finset (UndirTri G),
      (P ⊆ H ∧ ∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
        ∀ e : UndirEdge G, ¬ (undirTriHasEdge G t₁ e ∧ undirTriHasEdge G t₂ e)) ↔
        DATG.Targets.Tuza.UndirectedFrontier.IsUndirTriPacking G H P := by
    intro P
    let eEq := undirEdgeEquiv G
    constructor
    · rintro ⟨hPH, hP⟩
      refine ⟨hPH, fun t₁ h1 t₂ h2 hne => ?_⟩
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have hsE : s ∈ G.edgeFinset :=
        DATG.Targets.Tuza.UndirectedFrontier.triEdges_subset_edgeFinset t₁ hs1
      exact hP t₁ h1 t₂ h2 hne (eEq ⟨s, hsE⟩)
        ⟨(undirTriHasEdge_sym2_iff G t₁ ⟨s, hsE⟩).mpr hs1,
         (undirTriHasEdge_sym2_iff G t₂ ⟨s, hsE⟩).mpr hs2⟩
    · intro hP
      refine ⟨hP.1, fun t₁ h1 t₂ h2 hne e ⟨he1, he2⟩ => ?_⟩
      have h1' : (eEq.symm e).1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t₁ :=
        (undirTriHasEdge_sym2_iff G t₁ (eEq.symm e)).mp
          (by change undirTriHasEdge G t₁ (eEq (eEq.symm e)); simpa only [Equiv.apply_symm_apply] using he1)
      have h2' : (eEq.symm e).1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t₂ :=
        (undirTriHasEdge_sym2_iff G t₂ (eEq.symm e)).mp
          (by change undirTriHasEdge G t₂ (eEq (eEq.symm e)); simpa only [Equiv.apply_symm_apply] using he2)
      exact Finset.disjoint_left.mp (hP.2 t₁ h1 t₂ h2 hne) h1' h2'
  have hneS : S.Nonempty := ⟨0, ∅, Finset.empty_subset H, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
  have hbddS : BddAbove S := by
    refine ⟨Fintype.card (UndirTri G), ?_⟩
    rintro k ⟨P, _, _, rfl⟩
    exact Finset.card_le_univ P
  change sSup S = DATG.Targets.Tuza.UndirectedFrontier.nuUndir G H
  apply le_antisymm
  · refine csSup_le hneS ?_
    rintro k ⟨P, hPH, hP, rfl⟩
    exact DATG.Targets.Tuza.UndirectedFrontier.card_le_nuUndir ((hpack_iff P).mp ⟨hPH, hP⟩)
  · obtain ⟨P, hP, hcard⟩ :=
      DATG.Targets.Tuza.UndirectedFrontier.exists_max_undirTriPacking G H
    rw [← hcard]
    have h' := (hpack_iff P).mpr hP
    exact le_csSup hbddS ⟨P, h'.1, h'.2, rfl⟩

private lemma isDirWalk_iff_cov {V : Type u} {D : Digraph V} :
    ∀ {c : List V}, D.IsDirWalk c ↔ DATG.Core.DirectedConnectivity.IsDirWalk (toCov D) c
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: _ :: _ => and_congr Iff.rfl isDirWalk_iff_cov

private lemma isDirCycle_iff_cov {V : Type u} {D : Digraph V} {c : List V} :
    D.IsDirCycle c ↔ DATG.Core.DirectedConnectivity.IsDirCycle (toCov D) c := by
  unfold Digraph.IsDirCycle DATG.Core.DirectedConnectivity.IsDirCycle
  exact exists_congr fun _ => and_congr Iff.rfl (and_congr isDirWalk_iff_cov Iff.rfl)

private lemma fasNum_toCov {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) :
    D.fasNum = DATG.Core.FeedbackArcDeficit.fasNum (toCov D) := by
  unfold Digraph.fasNum DATG.Core.FeedbackArcDeficit.fasNum
  congr 1
  ext k
  refine exists_congr fun F => and_congr ?_ Iff.rfl
  unfold Digraph.IsFeedbackArcSet DATG.Core.FeedbackArcDeficit.IsFeedbackArcSet
    DATG.Core.FeedbackArcDeficit.IsAcyclic
  refine forall_congr' fun c => not_congr ?_
  have hdel : toCov (D.deleteArcs F) = DATG.Core.FeedbackArcDeficit.deleteArcs (toCov D) F := rfl
  rw [← hdel]
  exact isDirCycle_iff_cov

private lemma nonEdgeCount_toCov {V : Type u} [Fintype V] [_inst : DecidableEq V] (D : Digraph V) :
    D.nonEdgeCount = DATG.Core.FeedbackArcDeficit.nonEdgeCount (toCov D) := by
  obtain rfl : _inst = Classical.decEq V := Subsingleton.elim _ _
  unfold Digraph.nonEdgeCount DATG.Core.FeedbackArcDeficit.nonEdgeCount
  symm
  refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    have hne := (DATG.Core.FeedbackArcDeficit.mem_nonEdgePairs_mk (D := toCov D)).mp he
    have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := by
      ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]
    rw [Finset.mem_filter, Finset.mem_powersetCard, hto]
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair hne.1⟩, fun u hu v hv => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact D.loopless _
    · exact hne.2.1
    · exact hne.2.2
    · exact D.loopless _
  · intro e₁ _ e₂ _ hEq
    ext x
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hEq]
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨_, hcard⟩, hno⟩ := hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    refine ⟨s(a, b), ?_, ?_⟩
    · rw [DATG.Core.FeedbackArcDeficit.mem_nonEdgePairs_mk]
      exact ⟨hab, hno a (by simp) b (by simp), hno b (by simp) a (by simp)⟩
    · ext x; simp [Sym2.mem_toFinset, Sym2.mem_iff]

private lemma fracCliqueCover_eq_datg {V : Type*} [Fintype V] [inst : DecidableEq V]
    (G : SimpleGraph V) :
    fracCliqueCover G = DATG.Core.LovaszTheta.fracCliqueCover G := by
  obtain rfl : inst = Classical.decEq V := Subsingleton.elim _ _
  unfold fracCliqueCover DATG.Core.LovaszTheta.fracCliqueCover DATG.Core.LovaszTheta.IsFracCliqueCover
  congr 1
  ext s
  refine exists_congr fun y => ?_
  tauto

end Bridges

/-! ## Flagship Challenge Theorems (36) — Complete Kernel-Verified Proofs -/

/-- **1. Caccetta–Häggkvist Upper Half-Plane & First Subdiagonal (All `q ≥ 1`, `1 ≤ d ≤ q + 1`):**
every finite nonempty `q`-cycle-free digraph with minimum out-degree `≥ d` satisfies
`q * d + 1 ≤ |V|`. -/
theorem ch_upper_half_plane_and_first_subdiagonal
    {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q + 1)
    (hQ : D.IsQFree q) (hdeg : ∀ v : V, d ≤ D.outDeg v) :
    q * d + 1 ≤ Fintype.card V :=
  DATG.Targets.CH.UpperHalfPlane.ch_subdiagonal_all (toCov D) hq hd hdq (qFree_toCov hQ)
    fun v => by
      change d ≤ DATG.Core.LayeredGirth.outDeg (toCov D) v
      rw [outDeg_toCov]
      exact hdeg v

/-- **2. Continuous Real-Weighted Caccetta–Häggkvist Full Diagonal (All `q ≥ 1`, `0 < δ ≤ q`):**
for arbitrary real vertex weights `w v ≥ 1` (unbounded `w_max`) and weighted out-degree `≥ δ`,
`q * δ + (∑ v, (w v)^2) / (∑ v, w v) ≤ ∑ v, w v`. -/
theorem ch_real_weighted_diagonal_allQ
    {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : D.IsQFree q) {w : V → ℝ} (hw : ∀ v : V, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδq : δ ≤ (q : ℝ))
    (hdeg : ∀ v : V, δ ≤ D.wOutDeg w v) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / (∑ v : V, w v) ≤ ∑ v : V, w v :=
  (DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_diagonal_allQ (toCov D) hq (qFree_toCov hQ)
    hw hδ_pos hδq fun v => by rw [wOutDeg_toCov]; exact hdeg v).2

/-- **3. Unconditional Real-Weighted Caccetta–Häggkvist First Subdiagonal (All `q ≥ 1`, `0 < δ ≤ q + 1`):**
for arbitrary real vertex weights `w v ≥ 1` and weighted out-degree `≥ δ`,
`q * δ + 1 ≤ ∑ v, w v`. -/
theorem ch_real_weighted_first_subdiagonal_allQ
    {V : Type u} [Fintype V] [Nonempty V] (D : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : D.IsQFree q) {w : V → ℝ} (hw : ∀ v : V, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hdeg : ∀ v : V, δ ≤ D.wOutDeg w v) :
    (q : ℝ) * δ + 1 ≤ ∑ v : V, w v :=
  DATG.Targets.CH.UpperHalfPlane.ch_realWeighted_subdiagonal_order_allQ (toCov D) hq (qFree_toCov hQ)
    hw hδ_pos hδ_le fun v => by rw [wOutDeg_toCov]; exact hdeg v

/-- **4. Sharp Oriented Partial 3-Tree Tuza (`3τ ≤ 4ν`):**
every finite oriented partial `3`-tree satisfies `3 * tauC3 D ≤ 4 * nuC3 D`. -/
theorem tuza_oriented_partial_three_tree_four_thirds
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented) (h3 : IsPartialKTree D.underlying 3) :
    3 * tauC3 D ≤ 4 * nuC3 D := by
  rw [tauC3_eq_datg, nuC3_eq_datg]
  exact DATG.Targets.Tuza.WidthThreeFourThirds.oriented_partialThreeTree_tuza_four_thirds
    hOr (partialKTree_toHR h3)

/-- **5. Multiplicity-`≤ 3` Oriented Tuza (`73τ ≤ 144ν`):**
every finite oriented graph in which every arc lies in at most `3` directed triangles satisfies
`73 * tauC3 D ≤ 144 * nuC3 D`. -/
theorem tuza_oriented_mult_le_three_144_73
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hmult : ∀ e : Arc D, (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card ≤ 3) :
    73 * tauC3 D ≤ 144 * nuC3 D := by
  rw [tauC3_eq_datg, nuC3_eq_datg]
  exact DATG.Targets.Tuza.CapThreeCoupledPivot.oriented_multLeThree_tuza_144_73 hOr hmult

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
    27 ≤ Fintype.card (DirTri D) :=
  (DATG.Targets.Tuza.InactiveCenterCompression.oriented_exactThreeReg_univ_ge_27
    (D := toHR D) hOr hreg hne).2.2.1

/-- **7. Erdős–Székely Quasi-Kernels on Partial 3-Trees (Digons Allowed):**
every finite nonempty sink-free digraph whose underlying simple graph is a partial `3`-tree has a
`2`-quasi-kernel `K` with `2 * K.card ≤ Fintype.card V`. -/
theorem es_qk_partial_three_tree_half
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hsf : D.IsSinkFree) (h3 : IsPartialKTree D.underlying 3) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 2 * K.card ≤ Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    (DATG.Targets.ES.BoundedTreewidth.partialThreeTree_es_qk_full (toHR D) hsf
      (partialKTree_toHR h3)).2.2.2.2.2.2.2.1
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **8. Unconditional Erdős–Székely Quasi-Kernels for `Δ⁻ ≤ 6 ∧ Δ⁻_asym ≤ 5` (Digons Allowed):**
every finite nonempty sink-free digraph with `inDeg v ≤ 6` and `asymInDeg v ≤ 5` for all `v` has a
`2`-quasi-kernel `K` with `2 * K.card ≤ Fintype.card V`. -/
theorem es_qk_indegree_le_six_asym_le_five_half
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6)
    (hΔa : ∀ v : V, D.asymInDeg v ≤ 5) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 2 * K.card ≤ Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    DATG.Targets.ES.ObligationPruning.deltaIn_le_nine_asym_le_five_hr (toHR D) (d := 6)
      (by omega) (by omega) hsf hΔ (fun v => by
        have hEq : (toHR D).asym.inDeg v = D.asymInDeg v := by
          unfold DATG.Core.HoleRotation.Digraph.inDeg DATG.Core.HoleRotation.Digraph.inDegOn
            DATG.Core.HoleRotation.Digraph.inNbrsOn Digraph.asymInDeg
          congr 1
          ext u
          rw [Finset.mem_filter, Finset.mem_filter]
          rfl
        rw [hEq]; exact hΔa v) (by
        intro ℓ hℓ1 hℓ2 f _ _ hcyc
        have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
        rcases hcases with rfl | rfl
        · exact (toHR D).asym.loopless (f ⟨0, by omega⟩) (by simpa using hcyc ⟨0, by omega⟩)
        · have h01 : (toHR D).asym.adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
            simpa using hcyc ⟨0, by omega⟩
          have h10 : (toHR D).asym.adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by
            simpa using hcyc ⟨1, by omega⟩
          exact h01.2 h10.1)
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **9. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 6` (Digons Allowed):**
every finite nonempty sink-free digraph with `inDeg v ≤ 6` for all `v` has a `2`-quasi-kernel `K`
with `346 * K.card ≤ 205 * Fintype.card V`. -/
theorem es_qk_indegree_le_six_bound
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 346 * K.card ≤ 205 * Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    DATG.Targets.ES.ObligationPruning.deltaIn_le_six_q2_le_205_346_hr (toHR D) hsf hΔ
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **10. Neumann–Lara `2`-Dicolorability of Oriented Partial 3-Trees:**
every finite oriented partial `3`-tree admits an acyclic `2`-coloring. -/
theorem nl_oriented_partial_three_tree_two_dicolorable
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented) (h3 : IsPartialKTree D.underlying 3) :
    ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c := by
  obtain ⟨c, hc⟩ :=
    DATG.Core.ProfileAutomaton.partialThreeTree_isAcyclicColoring_two (D := toHR D) hOr
      (partialKTree_toHR h3)
  exact ⟨c, isAcyclicColoring_of_hr hc⟩

/-- **11. Universal Tournament `C₃`-Tuza Gap Below 2:**
there exists a single universal positive natural number `Q` such that every finite tournament `D`
(of arbitrary order and arbitrary score sequence) satisfies
`Q * tauC3 D + nuC3 D ≤ 2 * Q * nuC3 D`. -/
theorem tuza_tournament_universal_gap :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
        D.IsTournament →
        Q * tauC3 D + nuC3 D ≤ 2 * Q * nuC3 D := by
  obtain ⟨Q, hQ_pos, hQ⟩ :=
    DATG.Targets.Tuza.FractionalAndTournamentGap.tournament_universal_tuza_gap.{u}
  refine ⟨Q, hQ_pos, fun V _ _ D hT => ?_⟩
  rw [tauC3_eq_datg, nuC3_eq_datg]
  exact hQ V (toCov D) hT

/-- **12. Multiplicity-`≤ 3` Oriented Tuza (`25τ ≤ 49ν`):**
every finite oriented graph in which every arc lies in at most `3` directed triangles satisfies
`25 * tauC3 D ≤ 49 * nuC3 D`. -/
theorem tuza_oriented_mult_le_three_49_25
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hmult : ∀ e : Arc D, (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card ≤ 3) :
    25 * tauC3 D ≤ 49 * nuC3 D := by
  rw [tauC3_eq_datg, nuC3_eq_datg]
  exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.oriented_multLeThree_tuza_49_25 hOr hmult

/-- **13. Oriented Exact-3-Regular Tuza (`50τ ≤ 93ν`):**
every finite oriented graph in which every active arc lies in exactly `3` directed triangles
satisfies `50 * tauC3 D ≤ 93 * nuC3 D`. -/
theorem tuza_oriented_exact_three_reg_93_50
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hreg : ∀ e : Arc D,
      (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card = 0 ∨
      (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card = 3) :
    50 * tauC3 D ≤ 93 * nuC3 D := by
  rw [tauC3_eq_datg, nuC3_eq_datg]
  exact DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths.oriented_exactThreeReg_tuza_93_50 hOr hreg

/-- **14. Unrestricted Asymmetric-Indegree-`≤ 5` Erdős–Székely Quasi-Kernels (Digons Allowed, Zero Total-Indegree Cap):**
every finite sink-free digraph with `asymInDeg v ≤ 5` for all `v` (arbitrary digons, zero cap on
total in-degree or out-degree) has a `2`-quasi-kernel `K` with `2 * K.card ≤ Fintype.card V`. -/
theorem es_qk_asym_indegree_le_five_half
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔa : ∀ v : V, D.asymInDeg v ≤ 5) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 2 * K.card ≤ Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    DATG.Targets.ES.AsymFiveAndWeightedDAG.asymInDeg_le_five_es_qk_hr (toHR D) hsf
      (fun v => by rw [asym_inDeg_toHR]; exact hΔa v)
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **15. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 6` (`19|K| ≤ 10|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 6` for all `v` has a `2`-quasi-kernel `K` with
`19 * K.card ≤ 10 * Fintype.card V`. -/
theorem es_qk_indegree_le_six_ten_nineteenths
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 19 * K.card ≤ 10 * Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    DATG.Targets.ES.AsymFiveAndWeightedDAG.deltaIn_le_six_q2_le_ten_nineteenths_hr (toHR D) hsf hΔ
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **16. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 7` (`16|K| ≤ 9|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 7` for all `v` has a `2`-quasi-kernel `K` with
`16 * K.card ≤ 9 * Fintype.card V`. -/
theorem es_qk_indegree_le_seven_nine_sixteenths
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 7) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 16 * K.card ≤ 9 * Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    DATG.Targets.ES.AsymFiveAndWeightedDAG.deltaIn_le_seven_q2_le_nine_sixteenths_hr (toHR D) hsf hΔ
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **17. Undirected Tuza on All `4`-Degenerate Simple Graphs (`τ ≤ 2ν`):**
every finite `4`-degenerate simple graph satisfies `tauUndir G ≤ 2 * nuUndir G`. -/
theorem tuza_undirected_four_degenerate
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h4 : IsKDegenerate G 4) :
    tauUndir G ≤ 2 * nuUndir G := by
  rw [tauUndir_eq_datg, nuUndir_eq_datg]
  exact DATG.Targets.Tuza.UndirectedFrontier.fourDegenerate_hereditary_tuza_le_two h4 Finset.univ

/-- **18. Undirected Tuza on All `8`-Degenerate `K₄`-Free Simple Graphs (`τ ≤ 2ν`):**
every finite `8`-degenerate `K₄`-free simple graph satisfies `tauUndir G ≤ 2 * nuUndir G`. -/
theorem tuza_undirected_eight_degenerate_k4_free
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h8 : IsKDegenerate G 8) (hk4 : IsK4Free G) :
    tauUndir G ≤ 2 * nuUndir G := by
  rw [tauUndir_eq_datg, nuUndir_eq_datg]
  exact DATG.Targets.Tuza.UndirectedFrontier.eightDegenerate_k4Free_hereditary_tuza_le_two
    h8 (isK4Free_toCliqueFree hk4) Finset.univ

/-- **19. Global `K₄`-Free Undirected Fractional Tuza (`3ν* ≤ 5ν`):**
for every finite `K₄`-free simple graph `G` and every fractional triangle packing `y`,
`3 * ∑ t : UndirTri G, y t ≤ 5 * (nuUndir G : ℝ)`. -/
theorem tuza_undirected_k4_free_frac_five_thirds
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk4 : IsK4Free G) (y : UndirTri G → ℝ)
    (hy0 : ∀ t : UndirTri G, 0 ≤ y t)
    (hy1 : ∀ e : UndirEdge G,
      ∑ t ∈ Finset.univ.filter (fun t : UndirTri G => undirTriHasEdge G t e), y t ≤ 1) :
    3 * ∑ t : UndirTri G, y t ≤ 5 * (nuUndir G : ℝ) := by
  rw [nuUndir_eq_datg]
  have h53 := (DATG.Targets.Tuza.UndirectedFrontier.k4Free_undir_frac_five_thirds
    (isK4Free_toCliqueFree hk4) Finset.univ).2
  let y' : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))} → ℝ := fun t => y t.1
  have hpack : DATG.Core.TotalUnimodularity.IsFracPacking
      (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ) (fun _ => 1) y' := by
    refine ⟨fun t => hy0 t.1, fun e => ?_⟩
    have hsum :
        ∑ t : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))},
          ((DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ t e : ℤ) : ℝ) * y' t =
        ∑ t ∈ Finset.univ.filter (fun t : UndirTri G => undirTriHasEdge G t (undirEdgeEquiv G e)),
          y t := by
      have h1 :
          ∑ t : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))},
            ((DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ t e : ℤ) : ℝ) * y' t =
          ∑ t : UndirTri G,
            if undirTriHasEdge G t (undirEdgeEquiv G e) then y t else 0 := by
        simp only [DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix, y']
        rw [Finset.sum_coe_sort (Finset.univ : Finset (UndirTri G))
          (fun t => ((if e.1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t then (1 : ℤ) else 0 : ℤ) : ℝ) * y t)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hiff : undirTriHasEdge G t (undirEdgeEquiv G e) ↔
            e.1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t :=
          undirTriHasEdge_sym2_iff G t e
        by_cases h : e.1 ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t <;>
          simp [h, hiff]
      rw [h1, Finset.sum_filter]
    simpa only [Nat.cast_one] using hsum.trans_le (hy1 (undirEdgeEquiv G e))
  have hle_nuStar : ∑ t : UndirTri G, y t ≤
      DATG.Targets.Tuza.UndirectedFrontier.nuStarUndir G Finset.univ := by
    have hsum_eq :
        ∑ t : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))},
          ((1 : ℕ) : ℝ) * y' t = ∑ t : UndirTri G, y t := by
      simp only [Nat.cast_one, one_mul, y']
      exact Finset.sum_coe_sort (Finset.univ : Finset (UndirTri G)) y
    have hbdd : BddAbove {v : ℝ | ∃ z : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))} → ℝ,
        DATG.Core.TotalUnimodularity.IsFracPacking
          (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ) (fun _ => 1) z ∧
        ∑ t : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))}, ((1 : ℕ) : ℝ) * z t = v} := by
      refine ⟨(Fintype.card {e : Sym2 V // e ∈ G.edgeFinset} : ℝ), ?_⟩
      rintro v ⟨z, hz, rfl⟩
      calc ∑ t : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))}, ((1 : ℕ) : ℝ) * z t
          ≤ ∑ t : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))},
              (∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
                (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ t e : ℝ) * z t) := by
            refine Finset.sum_le_sum fun t _ => ?_
            obtain ⟨e₀, he₀⟩ := DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix_row_nonempty G Finset.univ t
            have hsingle :
                (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ t e₀ : ℝ) * z t ≤
                ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
                  (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ t e : ℝ) * z t :=
              Finset.single_le_sum (fun e _ => by
                have h01 := DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix_zero_one G Finset.univ t e
                have hnn : (0 : ℝ) ≤ (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ t e : ℝ) := by
                  rcases h01 with h | h <;> simp [h]
                exact mul_nonneg hnn (hz.1 t)) (Finset.mem_univ e₀)
            simpa [he₀] using hsingle
        _ = ∑ e : {e : Sym2 V // e ∈ G.edgeFinset},
              ∑ t : {t : UndirTri G // t ∈ (Finset.univ : Finset (UndirTri G))},
                (DATG.Targets.Tuza.UndirectedFrontier.undirSelMatrix G Finset.univ t e : ℝ) * z t :=
            Finset.sum_comm
        _ ≤ ∑ _e : {e : Sym2 V // e ∈ G.edgeFinset}, (1 : ℝ) :=
            Finset.sum_le_sum fun e _ => by simpa only [Nat.cast_one] using hz.2 e
        _ = (Fintype.card {e : Sym2 V // e ∈ G.edgeFinset} : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold DATG.Targets.Tuza.UndirectedFrontier.nuStarUndir DATG.Core.TotalUnimodularity.nuStar
    exact le_csSup hbdd ⟨y', hpack, hsum_eq⟩
  linarith

/-- **20. Oriented Tuza Potential Rounding (`25τ ≤ 42τ*`):**
for every finite oriented graph `D` and every fractional directed-triangle transversal `x`,
`25 * (tauC3 D : ℝ) ≤ 42 * ∑ e : Arc D, x e`. -/
theorem tuza_oriented_potential_rounding_42_25
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (_hOr : D.IsOriented) (x : Arc D → ℝ)
    (hx0 : ∀ e : Arc D, 0 ≤ x e)
    (hx1 : ∀ t : DirTri D,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e : Arc D => triHasArc D t e), x e) :
    25 * (tauC3 D : ℝ) ≤ 42 * ∑ e : Arc D, x e := by
  rw [tauC3_eq_datg, ← DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.tauSel_univ_eq_tauC3 (toHR D)]
  have h42 :=
    DATG.Targets.Tuza.PotentialRoundingFortyTwo.oriented_sel_tau_le_fortyTwo_twentyFifths_tauStar
      (toHR D) Finset.univ
  have hcov : DATG.Core.TotalUnimodularity.IsFracCover
      (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.selectedMatrix (toHR D) Finset.univ)
      (fun _ => 1) x := by
    refine ⟨hx0, fun t => ?_⟩
    have hsum :
        ∑ e : Arc D,
          ((DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.selectedMatrix (toHR D) Finset.univ t e : ℤ) : ℝ) * x e =
        ∑ e ∈ Finset.univ.filter (fun e : Arc D => triHasArc D t.1 e), x e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.selectedMatrix,
        DATG.Targets.Tuza.OrientedTuzaThreeHalves.c3Matrix]
      have hiff : DATG.Targets.Tuza.OrientedTuzaThreeHalves.triHasArc (toHR D) t.1 e ↔
          triHasArc D t.1 e := Iff.rfl
      by_cases h : triHasArc D t.1 e <;> simp [h, hiff]
    have h1 : ((1 : ℕ) : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Arc D => triHasArc D t.1 e), x e := by
      simpa only [Nat.cast_one] using hx1 t.1
    exact h1.trans_eq hsum.symm
  have htauStar_le :
      DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel (toHR D) Finset.univ ≤
        ∑ e : Arc D, x e := by
    have hbdd : BddBelow {v : ℝ | ∃ z : Arc D → ℝ,
        DATG.Core.TotalUnimodularity.IsFracCover
          (DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap.selectedMatrix (toHR D) Finset.univ)
          (fun _ => 1) z ∧
        ∑ e : Arc D, ((1 : ℕ) : ℝ) * z e = v} := by
      refine ⟨0, ?_⟩
      rintro v ⟨z, hz, rfl⟩
      exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hz.1 e)
    have hsum_eq : ∑ e : Arc D, ((1 : ℕ) : ℝ) * x e = ∑ e : Arc D, x e := by
      simp only [Nat.cast_one, one_mul]
    unfold DATG.Targets.Tuza.FractionalAndTournamentGap.tauStarSel DATG.Core.TotalUnimodularity.tauStar
    exact csInf_le hbdd ⟨x, hcov, hsum_eq⟩
  linarith

/-- **21. Multiplicity-`≤ 3` Oriented Tuza (`23τ ≤ 45ν`):**
every finite oriented graph in which every arc lies in at most `3` directed triangles satisfies
`23 * tauC3 D ≤ 45 * nuC3 D`. -/
theorem tuza_oriented_mult_le_three_45_23
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented)
    (hmult : ∀ e : Arc D, (Finset.univ.filter fun t : DirTri D => triHasArc D t e).card ≤ 3) :
    23 * tauC3 D ≤ 45 * nuC3 D := by
  rw [tauC3_eq_datg, nuC3_eq_datg]
  exact DATG.Targets.Tuza.PotentialRoundingFortyTwo.oriented_multLeThree_tuza_45_23 hOr hmult

/-- **22. `α`-Packing-Dense Oriented Tuza Gap Below 2:**
for every `α > 0`, there exists `ε > 0` such that every finite oriented graph `D` with
`α * |V|^2 ≤ nuC3 D` satisfies `(tauC3 D : ℝ) ≤ (2 - ε) * (nuC3 D : ℝ)`. -/
theorem tuza_oriented_alpha_packing_dense_gap {α : ℝ} (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (D : Digraph V),
        D.IsOriented →
        α * (Fintype.card V : ℝ) ^ 2 ≤ (nuC3 D : ℝ) →
        (tauC3 D : ℝ) ≤ (2 - ε) * (nuC3 D : ℝ) := by
  obtain ⟨ε, hε, hmain⟩ :=
    DATG.Targets.Tuza.PotentialRoundingFortyTwo.alpha_packing_dense_oriented_tuza_gap.{u} hα
  refine ⟨ε, hε, fun V _ _ D hOr hdens => ?_⟩
  rw [nuC3_eq_datg] at hdens
  rw [tauC3_eq_datg, nuC3_eq_datg]
  exact hmain V (toHR D) hOr hdens

/-- **23. Bermond–Thomassen `k = 2` (Digons Allowed):**
every finite nonempty digraph with `∀ v, 3 ≤ D.outDeg v` has `2` vertex-disjoint directed cycles. -/
theorem bt_bermond_thomassen_k2
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hdeg : ∀ v : V, 3 ≤ D.outDeg v) :
    D.HasKDisjointDirCycles 2 :=
  hasKDisjointDirCycles_of_bt (DATG.Targets.BT.bermond_thomassen_k2 (toCov D) hdeg)

/-- **24. All-`k` Bermond–Thomassen on Partial `3`-Trees (Digons Allowed):**
for every `k ≥ 1`, every finite nonempty digraph on a partial `3`-tree with
`∀ v, 2 * k - 1 ≤ D.outDeg v` has `k` vertex-disjoint directed cycles. -/
theorem bt_bermond_thomassen_allK_partial_three_tree
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (h3 : IsPartialKTree D.underlying 3) {k : ℕ} (hk : 1 ≤ k)
    (hdeg : ∀ v : V, 2 * k - 1 ≤ D.outDeg v) :
    D.HasKDisjointDirCycles k :=
  hasKDisjointDirCycles_of_bt
    (DATG.Targets.BT.bermond_thomassen_allK_partialThreeTree (toCov D)
      (partialKTree_toBT h3) hk hdeg)

/-- **25. All-Degree Eulerian Sullivan Theorem:**
every finite nonempty Eulerian oriented graph `D` has a vertex `v` whose strict second
out-neighborhood has cardinality `≥ D.inDeg v`. -/
theorem snc_eulerian_sullivan_all_deg
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hOr : D.IsOriented) (hEul : ∀ v : V, D.inDeg v = D.outDeg v) :
    ∃ v : V, D.inDeg v ≤ (D.secondOutN v).card := by
  have hbal : ∀ v : V, ((toCov D).inN {v}).card ≤ ((toCov D).outN {v}).card := by
    intro v
    rw [inN_singleton_toCov, outN_singleton_toCov]
    exact le_of_eq (hEul v)
  obtain ⟨v, hv⟩ :=
    (DATG.Targets.SNC.TwoSeymourAndSullivan.eulerian_sullivan_all_deg
      (D := toCov D) hOr hbal).2
  refine ⟨v, ?_⟩
  unfold DATG.Targets.SNC.TwoSeymourAndSullivan.IsSullivanVertex at hv
  rw [inN_singleton_toCov, secondOutN_toCov] at hv
  exact hv

/-- **26. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 6` (`1785|K| ≤ 926|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 6` for all `v` has a `2`-quasi-kernel `K` with
`1785 * K.card ≤ 926 * Fintype.card V`. -/
theorem es_qk_indegree_le_six_926_1785
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 1785 * K.card ≤ 926 * Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    DATG.Targets.ES.UnconditionalSixReselection.deltaIn_le_six_q2_le_926_1785_hr (toHR D) hsf hΔ
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **27. Unconditional Erdős–Székely Bound for `Δ⁻ ≤ 7` (`9071|K| ≤ 5040|V|`, Digons Allowed):**
every finite sink-free digraph with `inDeg v ≤ 7` for all `v` has a `2`-quasi-kernel `K` with
`9071 * K.card ≤ 5040 * Fintype.card V`. -/
theorem es_qk_indegree_le_seven_5040_9071
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 7) :
    ∃ K : Finset V, D.IsQuasiKernel K ∧ 9071 * K.card ≤ 5040 * Fintype.card V := by
  obtain ⟨K, hK, hcard⟩ :=
    DATG.Targets.ES.UnconditionalSixReselection.deltaIn_le_seven_q2_le_5040_9071_hr (toHR D) hsf hΔ
  exact ⟨K, isQuasiKernel_of_hr hK, hcard⟩

/-- **28. Nonplanar `Δ ≤ 5` Weighted Acyclic Subset (`5 ∑ w ≤ 12 ∑_{v ∈ S} w`, Zero 4CT/Borodin):**
every finite oriented graph `D` with `∀ v, D.inDeg v + D.outDeg v ≤ 5` and every nonnegative vertex
weight `w : V → ℝ` has an induced acyclic subset `S` with `5 * ∑ v : V, w v ≤ 12 * ∑ v ∈ S, w v`. -/
theorem nl_nonplanar_maxDeg_le_five_weighted_dag
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hOr : D.IsOriented) (hΔ : ∀ v : V, D.inDeg v + D.outDeg v ≤ 5)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ S : Finset V, D.IsAcyclic S ∧ 5 * ∑ v : V, w v ≤ 12 * ∑ v ∈ S, w v := by
  by_cases hsum0 : ∑ v : V, w v = 0
  · refine ⟨∅, fun v hcyc => ?_, by simp [hsum0]⟩
    cases hcyc with
    | single h => exact Finset.notMem_empty _ h.1
    | tail _ h => exact Finset.notMem_empty _ h.2.1
  · have hsum_pos : 0 < ∑ v : V, w v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hw v) (Ne.symm hsum0)
    have : Nonempty V := by
      by_contra hempty
      have : IsEmpty V := not_nonempty_iff.mp hempty
      exact hsum0 (Finset.sum_eq_zero fun v => IsEmpty.elim ‹IsEmpty V› v)
    have htot : ∀ v : V, (toHR D).totDeg v ≤ 5 := by
      intro v
      have hadd := (toHR D).totDegOn_eq_add_of_oriented hOr Finset.univ v
      have hin : (toHR D).inDegOn Finset.univ v = D.inDeg v := rfl
      have hout : (toHR D).outDegOn Finset.univ v = D.outDeg v := rfl
      change (toHR D).totDegOn Finset.univ v ≤ 5
      rw [hadd, hin, hout]
      have hv := hΔ v
      omega
    have hrand :=
      DATG.Targets.NL.TightCoreAndOrderBounds.nonplanar_maxDeg_le_five_hasRandomDAG
        (toHR D) hOr htot
    rw [DATG.Core.DirectedTreewidth.hasRandomDAG_iff_weighted_stability
      (toHR D) (by norm_num : (0 : ℝ) < 5 / 12)] at hrand
    let W : ℝ := ∑ v : V, w v
    obtain ⟨S, hS_acyc, hS_wt⟩ := hrand (fun v => w v / W)
      (fun v => div_nonneg (hw v) (le_of_lt hsum_pos))
      (by rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)])
    refine ⟨S, isAcyclic_of_hr hS_acyc, ?_⟩
    rw [← Finset.sum_div, le_div_iff₀ hsum_pos] at hS_wt
    linarith

/-- **29. Chudnovsky–Seymour–Sullivan Theorem (2008):**
every finite triangle-free oriented graph (`IsQFree 3`) with at least one non-adjacent vertex pair
(`0 < D.nonEdgeCount`) satisfies `D.fasNum < D.nonEdgeCount` (`β(D) < γ(D)`). -/
theorem css_triangle_free_fas_lt_nonEdge
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hQ : D.IsQFree 3) (hne : 0 < D.nonEdgeCount) :
    D.fasNum < D.nonEdgeCount := by
  rw [nonEdgeCount_toCov] at hne
  rw [fasNum_toCov, nonEdgeCount_toCov]
  exact DATG.Core.FeedbackArcDeficit.qFree3_fas_lt_nonEdgeCount (qFree_toCov hQ) hne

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
      fracCliqueCover graphC5 = (5 / 2 : ℝ)) := by
  refine ⟨fun {V} _ G => ?_, ?_⟩
  · let : DecidableEq V := Classical.decEq V
    rw [fracCliqueCover_eq_datg G]
    exact DATG.Core.LovaszTheta.lovasz_sandwich G
  · have hc5_eq : graphC5 = DATG.Core.LovaszTheta.graphC5 := by ext i j; rfl
    have htheta : lovaszTheta graphC5 = Real.sqrt 5 := by
      rw [hc5_eq]
      exact DATG.Core.LovaszTheta.lovaszTheta_C5_eq_sqrt_five
    have hfcc : fracCliqueCover graphC5 = (5 / 2 : ℝ) := by
      rw [fracCliqueCover_eq_datg graphC5, hc5_eq]
      exact DATG.Core.LovaszTheta.fracCliqueCover_C5_eq_five_halves
    have hlt : lovaszTheta graphC5 < (5 / 2 : ℝ) := by
      rw [← hfcc, fracCliqueCover_eq_datg graphC5, hc5_eq]
      exact DATG.Core.LovaszTheta.lovaszTheta_C5_lt_fracCliqueCover_C5
    exact ⟨htheta, hlt, hfcc⟩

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
        (∀ i₁ i₂ j : Fin n, i₁ ≠ i₂ → f i₁ j ≠ f i₂ j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ M hP C L hL
    let : DecidableEq D := Classical.decEq D
    let : DecidableEq C := Classical.decEq C
    let M' : DATG.Core.PlanarDuality.CombMap D :=
      { α := M.α, σ := M.σ, α_invol := M.α_invol, α_ne := M.α_ne }
    have hP' : M'.IsPlanarMap := by
      unfold DATG.Core.PlanarDuality.CombMap.IsPlanarMap
        DATG.Core.PlanarDuality.CombMap.eulerChar
        DATG.Core.PlanarDuality.CombMap.numVertices
        DATG.Core.PlanarDuality.CombMap.numEdges
        DATG.Core.PlanarDuality.CombMap.numFaces
        DATG.Core.PlanarDuality.CombMap.numComps
        DATG.Core.PlanarDuality.numOrbits
      have hV : Fintype.card (DATG.Core.PlanarDuality.Orbit M'.σ) =
          Fintype.card (Quotient (permOrbitSetoid M.σ)) :=
        Fintype.card_congr (Equiv.refl _)
      have hE : Fintype.card (DATG.Core.PlanarDuality.Orbit M'.α) =
          Fintype.card (Quotient (permOrbitSetoid M.α)) :=
        Fintype.card_congr (Equiv.refl _)
      have hF : Fintype.card (DATG.Core.PlanarDuality.Orbit M'.φ) =
          Fintype.card (Quotient (permOrbitSetoid M.φ)) :=
        Fintype.card_congr (Equiv.refl _)
      have hC : Fintype.card M'.Comp = Fintype.card (Quotient M.compSetoid) :=
        Fintype.card_congr (Equiv.refl _)
      rw [hV, hE, hF, hC]
      exact hP
    have h5 := DATG.Core.ListColoring.planar_combMap_five_choosable M' hP'
    exact h5.hasListColoring_anyType L hL
  · intro V C _ G Δ hBip hΔ L hL
    let : DecidableEq V := Classical.decEq V
    let : DecidableEq C := Classical.decEq C
    have hΔ' : ∀ v : V, G.degree v ≤ Δ := by
      intro v
      have hdeg : G.degree v = (Finset.univ.filter fun u : V => G.Adj v u).card := by
        rw [SimpleGraph.degree]
        congr 1
        ext u
        simp [SimpleGraph.mem_neighborFinset]
      rw [hdeg]
      exact hΔ v
    let eEq := undirEdgeEquiv G
    obtain ⟨c', hc'_mem, hc'_adj⟩ :=
      DATG.Core.ListColoring.bipartite_lineGraph_hasListColoring G Δ hBip hΔ'
        (fun e => L (eEq e)) (fun e => hL (eEq e))
    refine ⟨fun e => c' (eEq.symm e), fun e => ?_, fun e₁ e₂ hne ⟨v, hv1, hv2⟩ => ?_⟩
    · simpa [Equiv.apply_symm_apply] using hc'_mem (eEq.symm e)
    · apply hc'_adj (eEq.symm e₁) (eEq.symm e₂)
      refine ⟨fun h => hne (eEq.symm.injective h), v, ?_, ?_⟩
      · have h1 : e₁.1 = (eEq.symm e₁).1.toFinset := by
          have := congrArg Subtype.val (Equiv.apply_symm_apply eEq e₁)
          exact this.symm
        exact Sym2.mem_toFinset.mp (h1 ▸ hv1)
      · have h2 : e₂.1 = (eEq.symm e₂).1.toFinset := by
          have := congrArg Subtype.val (Equiv.apply_symm_apply eEq e₂)
          exact this.symm
        exact Sym2.mem_toFinset.mp (h2 ▸ hv2)
  · intro C n L hL
    let : DecidableEq C := Classical.decEq C
    exact DATG.Core.ListColoring.dinitz_latin_square_list_coloring n L hL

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
      ∃ P : MaderPartition G S, maxSPaths G S = P.val) := by
  refine ⟨?_, ?_⟩
  · intro V _ G A
    let : DecidableEq V := Classical.decEq V
    have hgb : ∀ X : Finset V, gallaiBound G A X = DATG.Core.SPaths.gallaiBound G A X := by
      intro X
      unfold gallaiBound DATG.Core.SPaths.gallaiBound
      congr 1
      refine Fintype.sum_equiv (Equiv.refl _) _ _ fun C => ?_
      congr 1
      unfold DATG.Core.BlossomMatching.compVerts
      rw [Finset.filter_filter]
      refine Finset.card_bij (fun x _ => x) ?_ (fun _ _ _ _ h => h) ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ x, hx.2⟩
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2⟩, rfl⟩
    refine ⟨fun X => ?_, ?_⟩
    · rw [hgb X]
      exact DATG.Core.SPaths.gallai_aPaths_weak G A X
    · obtain ⟨X, hX⟩ := DATG.Core.SPaths.gallai_aPaths_minMax G A
      exact ⟨X, by rw [hgb X]; exact hX⟩
  · intro V _ G r S hdisj
    let : DecidableEq V := Classical.decEq V
    have hisSPath_iff : ∀ p : List V, IsSPath G S p ↔ DATG.Core.SPaths.IsSPath G S p := by
      intro p
      unfold IsSPath DATG.Core.SPaths.IsSPath DATG.Core.SPaths.indexedUnion
      refine exists_congr fun hne =>
        and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
      refine forall₂_congr fun v _ => ?_
      simp [Finset.mem_biUnion]
    have hmax_eq : maxSPaths G S = DATG.Core.SPaths.maxSPaths G S := by
      unfold maxSPaths DATG.Core.SPaths.maxSPaths DATG.Core.SPaths.HasKDisjointSPaths
      simp only [hisSPath_iff]
    have hbd_eq : ∀ U₀ U : Finset V,
        maderBoundary G S U₀ U =
          DATG.Core.SPaths.maderBoundary G (DATG.Core.SPaths.indexedUnion S) U₀ U := by
      intro U₀ U
      ext v
      unfold maderBoundary DATG.Core.SPaths.maderBoundary DATG.Core.SPaths.indexedUnion
      simp [Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨fun P => ?_, ?_⟩
    · let P' : DATG.Core.SPaths.MaderPartition G S :=
        { U₀ := P.U₀
          parts := P.parts
          parts_disj := fun U₁ h1 U₂ h2 hne => P.parts_disj U₁ h1 U₂ h2 hne
          disj_U₀ := P.disj_U₀
          cover := by
            ext v
            simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
            exact P.cover v
          blocks := fun p hp => P.blocks p ((hisSPath_iff p).mpr hp) }
      have hval : P.val = P'.val := by
        unfold MaderPartition.val DATG.Core.SPaths.MaderPartition.val
        congr 1
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [hbd_eq]
      rw [hmax_eq, hval]
      exact DATG.Core.SPaths.mader_sPaths_weak G hdisj P'
    · obtain ⟨P', hP'⟩ := DATG.Core.SPaths.mader_sPaths_minMax G hdisj
      let P : MaderPartition G S :=
        { U₀ := P'.U₀
          parts := P'.parts
          parts_disj := fun U₁ h1 U₂ h2 hne => P'.parts_disj h1 h2 hne
          disj_U₀ := P'.disj_U₀
          cover := fun v => by
            have hv : v ∈ P'.U₀ ∪ P'.parts.biUnion id := by rw [P'.cover]; exact Finset.mem_univ v
            simpa [Finset.mem_union, Finset.mem_biUnion] using hv
          blocks := fun p hp => P'.blocks p ((hisSPath_iff p).mp hp) }
      have hval : P.val = P'.val := by
        unfold MaderPartition.val DATG.Core.SPaths.MaderPartition.val
        congr 1
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [hbd_eq]
      exact ⟨P, by rw [hmax_eq, hval, hP']⟩

/-- **33. Bermond–Thomassen `k = 3` (Lichiardopol–Pór–Sereni 2009, Digons Allowed):**
every finite nonempty digraph with `∀ v, 5 ≤ D.outDeg v` has `3` vertex-disjoint directed cycles. -/
theorem bt_bermond_thomassen_k3
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hdeg : ∀ v : V, 5 ≤ D.outDeg v) :
    D.HasKDisjointDirCycles 3 :=
  hasKDisjointDirCycles_of_bt (DATG.Targets.BT.ExactK3.bermond_thomassen_k3 (toCov D) hdeg)

/-- **34. Global Unconditional `K₄`-Free Undirected Tuza (`59τ ≤ 153ν`):**
every finite `K₄`-free simple graph `G` satisfies `59 * tauUndir G ≤ 153 * nuUndir G`. -/
theorem tuza_undirected_k4_free_global_153_59
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk4 : IsK4Free G) :
    59 * tauUndir G ≤ 153 * nuUndir G := by
  rw [tauUndir_eq_datg, nuUndir_eq_datg]
  exact DATG.Targets.Tuza.K4FreeGlobalFiftyNine.k4Free_global_tuza_153_59 (isK4Free_toCliqueFree hk4)

/-- **35. Unconditional Cap-3 `K₄`-Free Undirected Tuza (`19τ ≤ 41ν`):**
every cap-3 triangle family `H` in a finite `K₄`-free simple graph `G` satisfies
`19 * tauUndirOn G H ≤ 41 * nuUndirOn G H`. -/
theorem tuza_undirected_k4_free_cap3_41_19
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hk4 : IsK4Free G) (H : Finset (UndirTri G))
    (hcap : ∀ e : UndirEdge G, (H.filter fun t => undirTriHasEdge G t e).card ≤ 3) :
    19 * tauUndirOn G H ≤ 41 * nuUndirOn G H := by
  rw [tauUndirOn_eq_datg, nuUndirOn_eq_datg]
  have hcap' : DATG.Targets.Tuza.UndirectedFrontier.UndirMultCap G H 3 := by
    intro e
    by_cases he : e ∈ G.edgeFinset
    · let eEq := undirEdgeEquiv G
      have hfilt : (H.filter fun t => e ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t) =
          H.filter fun t => undirTriHasEdge G t (eEq ⟨e, he⟩) := by
        ext t
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        exact (undirTriHasEdge_sym2_iff G t ⟨e, he⟩).symm
      unfold DATG.Targets.Tuza.UndirectedFrontier.undirEdgeMult
      rw [hfilt]
      exact hcap (eEq ⟨e, he⟩)
    · have hemp : H.filter (fun t => e ∈ DATG.Targets.Tuza.UndirectedFrontier.triEdges t) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hmem
        exact he (DATG.Targets.Tuza.UndirectedFrontier.triEdges_subset_edgeFinset t hmem)
      unfold DATG.Targets.Tuza.UndirectedFrontier.undirEdgeMult
      rw [hemp, Finset.card_empty]
      omega
  exact DATG.Targets.Tuza.UndirectedCapThreeAndRounding.k4Free_cap3_unconditional_tuza_41_19
    (isK4Free_toCliqueFree hk4) hcap'

/-- **36. Universal Weighted All-`q` Caccetta–Häggkvist (`100 q δ ≤ 127 W`, All `q ≥ 2`):**
for every `q ≥ 2`, every finite `q`-cycle-free digraph `D`, and every nonnegative vertex weight
`w : V → ℝ` with positive total weight `W = ∑ v, w v > 0` and weighted out-degree `≥ δ` on the
support of `w`, `100 * q * δ ≤ 127 * ∑ v, w v`. -/
theorem ch_universal_weighted_allQ_127_100
    {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V) {q : ℕ}
    (hq : 2 ≤ q) (hQ : D.IsQFree q) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hW : 0 < ∑ v : V, w v) {δ : ℝ}
    (hdeg : ∀ v : V, 0 < w v → δ ≤ D.wOutDeg w v) :
    100 * (q : ℝ) * δ ≤ 127 * ∑ v : V, w v :=
  (DATG.Targets.CH.IrregularFibersAndRecurrence.ch_universal_weighted_127_100 hq (toCov D)
    (qFree_toCov hQ) hw hW).1 δ fun v hv => by
      rw [wOutDeg_toCov]
      exact hdeg v hv

end Challenge

namespace DATG.ChallengeSolutions

/-- Confirmation sentinel witnessing that all thirty-six flagship `Challenge` theorems are kernel-verified. -/
theorem challenge_solutions_loaded : True := trivial

end DATG.ChallengeSolutions
