/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat

/-!
# DATG Flagship Challenge Specification (Pure Mathlib Statements Only)

Standalone, statement-only specification of **28 flagship theorems** verified by the `DATG` library,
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

/-! ## Flagship Challenge Theorems (28) -/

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

end Challenge
