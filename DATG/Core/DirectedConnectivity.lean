/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.CutFlow
import DATG.Core.SignedSupport
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.ENat.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# DATG.Core.DirectedConnectivity — Strong Connectivity, Directed Ear Decomposition, Menger, Mader Splitting-Off & Vertex-Separation Reductions

Pure, maximum-generality directed connectivity, flow-cut duality, splitting-off, and vertex-cut
decomposition engine for Directed Arithmetic Tensor Geometry (DATG):

1. **Strong Connectivity, SCC Condensation DAG, Directed Ear Decomposition & Minimal Strongly
   Connected Digraphs:**
   - Directed walks, simple directed paths, directed cycles, loop-erasure reachability equivalence.
   - Mutual reachability (`StronglyReachable`), SCC partition (`scc`), exact cycle containment
     (`dicycle_subset_scc`), condensation DAG (`condensationDigraph`), acyclicity, topological
     ordering (`exists_condensation_topological_order`), and source/sink SCC existence
     (`exists_source_scc`, `exists_sink_scc`).
   - Directed Ear Decomposition Theorem (`stronglyConnected_iff_hasEarDecomp`,
     `stronglyConnected_iff_hasEarDecomp_from_cycle`).
   - Dirac–Lovász Minimal Strongly Connected Digraph Theorem: last-ear removal
     (`minimallyStronglyConnected_remove_last_ear`), existence of a `(1, 1)`-degree vertex
     (`minimallyStronglyConnected_exists_deg_one_one`), and sharp `2|V| - 2` arc bound
     (`minimallyStronglyConnected_arc_card_le`).
2. **Capacitated Max-Flow Min-Cut, Flow Path-Decomposition & Directed Menger's Theorems:**
   - Self-contained Ford–Fulkerson integral max-flow min-cut directly over `DATG.Core.CutFlow.MultiDigraph`
     (`maxFlow_minCut_integral`) and integral flow path-decomposition (`integral_flow_path_decomp`).
   - Capacitated & unweighted Arc-Disjoint Directed Menger (`directed_menger_arc_cap`,
     `directed_menger_arc`).
   - Vertex-Weighted & Unweighted Internally Vertex-Disjoint Directed Menger via canonical
     vertex-splitting (`directed_menger_vertex_weighted`, `directed_menger_vertex`).
   - Global `k`-arc-connectivity and `k`-vertex-connectivity all-pairs Menger characterizations.
3. **Submodular Cut-Uncrossing & Mader's Directed Splitting-Off Theorem (1982, Frank 1989):**
   - Capacitated digraphs `CapDigraph V` (bridged to `CutFlow.MultiDigraph`), exact cut
     submodularity, posimodular crossing identities, 4-way partition identities, and Eulerian cut
     symmetry (`eulerian_cutCap_symm`).
   - Mader's Directed Splitting-Off Theorem for a single balanced vertex (`mader_splitting_off`,
     `complete_splitting_off_eulerian`) and globally Eulerian arbitrary symmetric local
     connectivity preservation (`mader_splitting_off_eulerian_local`,
     `complete_splitting_off_eulerian_local`).
4. **Vertex-Separation (`1`-Cut & `2`-Cut) Decompositions & `SignedSupport` Matrix-Block Bridges:**
   - Exact `1`-vertex-cut cycle containment (`oneCut_dicycle_contained`) and minimal leaf-block
     existence (`exists_minimal_oneCut`, `exists_minimal_oneCut_leaf_block`).
   - Exact `2`-vertex-cut (`{a, b}`) crossing-cycle decomposition (`twoCut_crossing_dicycle_decomp`),
     gluing (`twoCut_glue_paths_to_dicycle`), exact minimum crossing-cycle length formula
     (`twoCut_min_crossing_dicycle_length`), global girth formula (`twoCut_girth_formula`), and
     distance-preserving gadget replacement (`twoCut_gadget_preserves_girth`).
   - `DATG.Core.SignedSupport` matrix-block bridge: exact `1`-cut replacement cost formula,
     unconditional non-minimality of nonnegative `1`-cut block matrices
     (`minimal_support_no_oneCut_block`), and exact `2`-variable shore replacement-LP collapse
     for `2`-cut block matrices (`twoCut_block_shore_duality`, `minimal_support_twoCut_escape`).
-/

namespace DATG.Core.DirectedConnectivity

open DATG.Core.Coverage
open scoped BigOperators Classical

/-! ## Section 1: Strong Connectivity, SCC Condensation DAG, Directed Ear Decomposition & Minimal Strong Digraphs -/

section WalksAndReachability

variable {V : Type*}

/-- A directed walk in `D`, represented as a list of vertices where consecutive entries form arcs. -/
def IsDirWalk (D : Digraph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: t => D.adj u v ∧ IsDirWalk D (v :: t)

/-- A simple directed `u → v` path in `D`: nonempty, duplicate-free directed walk from `u` to `v`. -/
def IsDirPath (D : Digraph V) (u v : V) (p : List V) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ IsDirWalk D p ∧ p.head hne = u ∧ p.getLast hne = v

/-- A simple directed cycle in `D`: nonempty duplicate-free walk with a closing arc from last to head. -/
def IsDirCycle (D : Digraph V) (c : List V) : Prop :=
  ∃ hne : c ≠ [], c.Nodup ∧ IsDirWalk D c ∧ D.adj (c.getLast hne) (c.head hne)

/-- Directed arc set `A(D) ⊆ V × V` of a finite loopless digraph. -/
noncomputable def arcFinset [Fintype V] (D : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun e => D.adj e.1 e.2

/-- Out-degree of vertex `v` in `D`. -/
noncomputable def outDeg [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj v u).card

/-- In-degree of vertex `v` in `D`. -/
noncomputable def inDeg [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj u v).card

/-- Delete a single directed arc `(u₀, v₀)` from `D`. -/
def deleteArc (D : Digraph V) (u₀ v₀ : V) : Digraph V where
  adj u v := D.adj u v ∧ ¬ (u = u₀ ∧ v = v₀)
  loopless v h := D.loopless v h.1

lemma isDirWalk_mono {D₁ D₂ : Digraph V} (h : ∀ u v, D₁.adj u v → D₂.adj u v) :
    ∀ {p : List V}, IsDirWalk D₁ p → IsDirWalk D₂ p
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => ⟨h _ _ hw.1, isDirWalk_mono h hw.2⟩

lemma isDirWalk_of_append_left {D : Digraph V} :
    ∀ {l₁ l₂ : List V}, IsDirWalk D (l₁ ++ l₂) → IsDirWalk D l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, hw => ⟨hw.1, isDirWalk_of_append_left hw.2⟩

lemma isDirWalk_of_append_right {D : Digraph V} :
    ∀ {l₁ l₂ : List V}, IsDirWalk D (l₁ ++ l₂) → IsDirWalk D l₂
  | [], _, hw => hw
  | [_], [], _ => trivial
  | [_], _ :: _, hw => hw.2
  | _ :: b :: t, l₂, hw => isDirWalk_of_append_right (l₁ := b :: t) (l₂ := l₂) hw.2

lemma isDirWalk_append_arc {D : Digraph V} :
    ∀ {p q : List V} (hp : p ≠ []) (hq : q ≠ []),
      IsDirWalk D p → IsDirWalk D q → D.adj (p.getLast hp) (q.head hq) → IsDirWalk D (p ++ q)
  | [], _, hp, _, _, _, _ => (hp rfl).elim
  | [_], _ :: _, _, _, _, hqW, hadj => ⟨hadj, hqW⟩
  | _ :: b :: r, q, _, hq, hpW, hqW, hadj =>
    ⟨hpW.1, isDirWalk_append_arc (List.cons_ne_nil b r) hq hpW.2 hqW
      (by simpa [List.getLast_cons (List.cons_ne_nil b r)] using hadj)⟩

lemma isDirWalk_dropLast_append {D : Digraph V} :
    ∀ {p q : List V} (hp : p ≠ []) (hq : q ≠ []),
      IsDirWalk D p → IsDirWalk D q → p.getLast hp = q.head hq → IsDirWalk D (p.dropLast ++ q)
  | [], _, hp, _, _, _, _ => (hp rfl).elim
  | [_], _, _, _, _, hqW, _ => by simpa using hqW
  | a :: b :: r, q, _, hq, hpW, hqW, heq => by
    have hdrop : (a :: b :: r).dropLast = a :: (b :: r).dropLast := rfl
    rw [hdrop, List.cons_append]
    have ih := isDirWalk_dropLast_append (List.cons_ne_nil b r) hq hpW.2 hqW
      (by simpa [List.getLast_cons (List.cons_ne_nil b r)] using heq)
    cases hbr : (b :: r).dropLast with
    | nil =>
      cases r with
      | nil =>
        cases q with
        | nil => exact (hq rfl).elim
        | cons q0 qt =>
          simp only [List.getLast_cons (List.cons_ne_nil b []), List.getLast_singleton,
            List.head_cons] at heq
          rw [List.nil_append, ← heq]
          exact ⟨hpW.1, by simpa [heq] using hqW⟩
      | cons c r' => simp at hbr
    | cons x xs =>
      have hx : x = b := by
        cases r with
        | nil => simp at hbr
        | cons c r' =>
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c r'), List.cons.injEq] at hbr
          exact hbr.1.symm
      rw [hx, List.cons_append]
      exact ⟨hpW.1, by simpa [hbr, hx] using ih⟩

lemma isDirWalk_adj_of_cons_append {D : Digraph V} {l₁ l₂ : List V} {a b : V}
    (hw : IsDirWalk D (l₁ ++ a :: b :: l₂)) : D.adj a b :=
  (isDirWalk_of_append_right hw).1

lemma isDirWalk_reaches_of_mem {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []), IsDirWalk D p → ∀ v ∈ p, D.Reaches (p.head hp) v
  | [], hp, _, _, _ => (hp rfl).elim
  | [x], _, _, v, hv => by
    simp only [List.mem_singleton] at hv
    subst hv
    exact Relation.ReflTransGen.refl
  | x :: y :: t, _, hw, v, hv => by
    simp only [List.head_cons]
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Relation.ReflTransGen.refl
    · have hih := isDirWalk_reaches_of_mem (List.cons_ne_nil y t) hw.2 v hv'
      exact Relation.ReflTransGen.head hw.1 hih

lemma isDirWalk_reaches_getLast {D : Digraph V} :
    ∀ {p : List V} (hp : p ≠ []), IsDirWalk D p → ∀ v ∈ p, D.Reaches v (p.getLast hp)
  | [], hp, _, _, _ => (hp rfl).elim
  | [x], _, _, v, hv => by
    simp only [List.mem_singleton] at hv
    subst hv
    exact Relation.ReflTransGen.refl
  | x :: y :: t, _, hw, v, hv => by
    rw [List.getLast_cons (List.cons_ne_nil y t)]
    rcases List.mem_cons.mp hv with rfl | hv'
    · have hy := isDirWalk_reaches_getLast (List.cons_ne_nil y t) hw.2 y (List.mem_cons_self ..)
      exact Relation.ReflTransGen.head hw.1 hy
    · exact isDirWalk_reaches_getLast (List.cons_ne_nil y t) hw.2 v hv'

lemma exists_dup_split_list :
    ∀ {l : List V}, ¬ l.Nodup → ∃ l₁ a l₂ l₃, l = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => (h List.nodup_nil).elim
  | x :: t, h => by
    rw [List.nodup_cons] at h
    by_cases hxt : x ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hxt
      exact ⟨[], x, l₂, l₃, by simp⟩
    · have ht : ¬ t.Nodup := fun htnd => h ⟨hxt, htnd⟩
      obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split_list ht
      exact ⟨x :: l₁, a, l₂, l₃, by simp⟩

/-- Loop-erasure: every nonempty directed walk contains a simple directed path with the same
endpoints whose vertices form a subset of the walk's vertices. -/
theorem walk_to_simple_path {D : Digraph V} {p : List V} (hp : p ≠ []) (hw : IsDirWalk D p) :
    ∃ q : List V, IsDirPath D (p.head hp) (p.getLast hp) q ∧ ∀ x ∈ q, x ∈ p := by
  induction hn : p.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hnd : p.Nodup
    · exact ⟨p, ⟨hp, hnd, hw, rfl, rfl⟩, fun _ hx => hx⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split_list hnd
      let p' : List V := l₁ ++ a :: l₃
      have hp'_ne : p' ≠ [] := by simp [p']
      have hp'_len : p'.length < n := by
        rw [← hn]
        simp only [p', List.length_append, List.length_cons]
        omega
      have hp'_walk : IsDirWalk D p' := by
        have h1 : IsDirWalk D (l₁ ++ [a]) := by
          have heq : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ [a]) ++ (l₂ ++ a :: l₃) := by simp
          rw [heq] at hw
          exact isDirWalk_of_append_left hw
        have h2 : IsDirWalk D (a :: l₃) := by
          have heq : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ a :: l₂) ++ (a :: l₃) := by simp
          rw [heq] at hw
          exact isDirWalk_of_append_right hw
        have hdrop := isDirWalk_dropLast_append (p := l₁ ++ [a]) (q := a :: l₃)
          (by simp) (List.cons_ne_nil a l₃) h1 h2 (by simp)
        simpa [p', List.dropLast_concat] using hdrop
      have hhead : p'.head hp'_ne = (l₁ ++ a :: l₂ ++ a :: l₃).head hp := by
        cases l₁ with
        | nil => simp [p']
        | cons x xs => simp [p']
      have hlast : p'.getLast hp'_ne = (l₁ ++ a :: l₂ ++ a :: l₃).getLast hp := by
        simp only [p', List.getLast_append_of_ne_nil _ (List.cons_ne_nil a l₃)]
      obtain ⟨q, hq, hqsub⟩ := ih p'.length hp'_len hp'_ne hp'_walk rfl
      rw [hhead, hlast] at hq
      refine ⟨q, hq, fun x hx => ?_⟩
      have hx' := hqsub x hx
      simp only [p', List.mem_append, List.mem_cons] at hx' ⊢
      tauto

/-- Directed reachability is equivalent to the existence of a simple directed path. -/
theorem reaches_iff_exists_dirPath {D : Digraph V} {u v : V} :
    D.Reaches u v ↔ ∃ p : List V, IsDirPath D u v p := by
  constructor
  · intro h
    suffices ∃ p : List V, ∃ hp : p ≠ [], IsDirWalk D p ∧ p.head hp = u ∧ p.getLast hp = v by
      obtain ⟨p, hp, hw, hhead, hlast⟩ := this
      obtain ⟨q, hq, _⟩ := walk_to_simple_path hp hw
      rw [hhead, hlast] at hq
      exact ⟨q, hq⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[v], List.cons_ne_nil v [], trivial, rfl, rfl⟩
    | @head a b hab _ ih =>
      obtain ⟨p, hp, hw, hhead, hlast⟩ := ih
      refine ⟨a :: p, List.cons_ne_nil a p, ?_, rfl, ?_⟩
      · cases p with
        | nil => exact (hp rfl).elim
        | cons x xs =>
          simp only [List.head_cons] at hhead
          exact ⟨hhead ▸ hab, hw⟩
      · simp [List.getLast_cons hp, hlast]
  · rintro ⟨p, hp, _, hw, hhead, hlast⟩
    rw [← hhead, ← hlast]
    exact isDirWalk_reaches_of_mem hp hw _ (List.getLast_mem hp)

/-- Every directed cycle has length at least `2`. -/
lemma dicycle_length_ge_two {D : Digraph V} {c : List V} (hc : IsDirCycle D c) :
    2 ≤ c.length := by
  rcases hc with ⟨hne, _, _, hadj⟩
  cases c with
  | nil => exact (hne rfl).elim
  | cons x t =>
    cases t with
    | nil =>
      simp only [List.getLast_singleton, List.head_cons] at hadj
      exact (D.loopless x hadj).elim
    | cons y rest => simp

/-- Every vertex of a directed cycle reaches every other vertex of the cycle. -/
theorem dicycle_reaches_all {D : Digraph V} {c : List V} (hc : IsDirCycle D c)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) : D.Reaches u v := by
  rcases hc with ⟨hne, _, hw, hadj⟩
  have h1 : D.Reaches u (c.getLast hne) := isDirWalk_reaches_getLast hne hw u hu
  have h2 : D.Reaches (c.getLast hne) (c.head hne) := Relation.ReflTransGen.single hadj
  have h3 : D.Reaches (c.head hne) v := isDirWalk_reaches_of_mem hne hw v hv
  exact h1.trans (h2.trans h3)

/-- Any finite walk that visits a vertex twice contains a simple directed cycle. -/
lemma exists_dicycle_of_adj_reaches {D : Digraph V} {u v : V}
    (hadj : D.adj u v) (hreach : D.Reaches v u) :
    ∃ c : List V, IsDirCycle D c ∧ u ∈ c ∧ v ∈ c := by
  obtain ⟨p, hp, hnd, hw, hhead, hlast⟩ := reaches_iff_exists_dirPath.mp hreach
  refine ⟨p, ⟨hp, hnd, hw, ?_⟩, hlast ▸ List.getLast_mem hp, hhead ▸ List.head_mem hp⟩
  rw [hlast, hhead]
  exact hadj

end WalksAndReachability

/-! ### Section 1.2: Strong Connectivity, SCC Condensation DAG & Topological Ordering -/

section SCCCondensation

variable {V : Type*}

/-- Mutual directed reachability (`u ⇝ v ∧ v ⇝ u`). -/
def StronglyReachable (D : Digraph V) (u v : V) : Prop :=
  D.Reaches u v ∧ D.Reaches v u

lemma stronglyReachable_refl (D : Digraph V) (u : V) : StronglyReachable D u u :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma stronglyReachable_symm {D : Digraph V} {u v : V} (h : StronglyReachable D u v) :
    StronglyReachable D v u :=
  ⟨h.2, h.1⟩

lemma stronglyReachable_trans {D : Digraph V} {u v w : V}
    (h1 : StronglyReachable D u v) (h2 : StronglyReachable D v w) :
    StronglyReachable D u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Mutual reachability is an equivalence relation on `V`. -/
theorem stronglyReachable_equivalence (D : Digraph V) : Equivalence (StronglyReachable D) :=
  ⟨stronglyReachable_refl D, fun h => stronglyReachable_symm h,
   fun h1 h2 => stronglyReachable_trans h1 h2⟩

/-- Setoid of strongly connected components of `D`. -/
def sccSetoid (D : Digraph V) : Setoid V where
  r := StronglyReachable D
  iseqv := stronglyReachable_equivalence D

/-- Type of strongly connected components of `D` (vertices of the condensation DAG). -/
abbrev SCC (D : Digraph V) : Type _ := Quotient (sccSetoid D)

/-- The strongly connected component containing `u` as a `Finset V`. -/
noncomputable def scc [Fintype V] (D : Digraph V) (u : V) : Finset V :=
  Finset.univ.filter fun v => StronglyReachable D u v

@[simp]
lemma mem_scc_iff [Fintype V] {D : Digraph V} {u v : V} :
    v ∈ scc D u ↔ StronglyReachable D u v := by
  simp [scc]

lemma mem_scc_self [Fintype V] (D : Digraph V) (u : V) : u ∈ scc D u :=
  mem_scc_iff.mpr (stronglyReachable_refl D u)

lemma scc_nonempty [Fintype V] (D : Digraph V) (u : V) : (scc D u).Nonempty :=
  ⟨u, mem_scc_self D u⟩

lemma scc_eq_iff [Fintype V] {D : Digraph V} {u v : V} :
    scc D u = scc D v ↔ StronglyReachable D u v := by
  constructor
  · intro h
    have : v ∈ scc D u := h ▸ mem_scc_self D v
    exact mem_scc_iff.mp this
  · intro huv
    ext w
    simp only [mem_scc_iff]
    exact ⟨fun huw => stronglyReachable_trans (stronglyReachable_symm huv) huw,
           fun hvw => stronglyReachable_trans huv hvw⟩

lemma scc_disjoint_or_eq [Fintype V] (D : Digraph V) (u v : V) :
    Disjoint (scc D u) (scc D v) ∨ scc D u = scc D v := by
  by_cases h : StronglyReachable D u v
  · exact Or.inr (scc_eq_iff.mpr h)
  · left
    rw [Finset.disjoint_left]
    intro w hwu hwv
    exact h (stronglyReachable_trans (mem_scc_iff.mp hwu) (stronglyReachable_symm (mem_scc_iff.mp hwv)))

/-- Every SCC induces a strongly connected subdigraph. -/
theorem scc_induce_isStronglyConnected [Fintype V] (D : Digraph V) (u : V) :
    (D.induce (scc D u)).IsStronglyConnected := by
  intro x y
  have hxy : D.Reaches x.1 y.1 :=
    (mem_scc_iff.mp x.2).2.trans (mem_scc_iff.mp y.2).1
  have hyx : D.Reaches y.1 x.1 :=
    (mem_scc_iff.mp y.2).2.trans (mem_scc_iff.mp x.2).1
  have hlift : ∀ a b : V, D.Reaches a b →
      ∀ (ha : a ∈ scc D u) (hb : b ∈ scc D u), (D.induce (scc D u)).Reaches ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _; exact Relation.ReflTransGen.refl
    | @head p q hpq hqb ih =>
      intro hp hb
      have hq : q ∈ scc D u := by
        rw [mem_scc_iff]
        refine ⟨(mem_scc_iff.mp hp).1.trans (Relation.ReflTransGen.single hpq),
                hqb.trans (mem_scc_iff.mp hb).2⟩
      exact Relation.ReflTransGen.head (show (D.induce (scc D u)).adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq)
        (ih hq hb)
  exact hlift x.1 y.1 hxy x.2 y.2

/-- **Exact Cycle Containment in SCCs:** every directed cycle lies entirely inside a single SCC. -/
theorem dicycle_subset_scc [Fintype V] {D : Digraph V} {c : List V} (hc : IsDirCycle D c)
    {u : V} (hu : u ∈ c) : ∀ v ∈ c, v ∈ scc D u := by
  intro v hv
  rw [mem_scc_iff]
  exact ⟨dicycle_reaches_all hc hu hv, dicycle_reaches_all hc hv hu⟩

/-- Condensation digraph on the quotient type `SCC D`. -/
def condensationDigraph (D : Digraph V) : Digraph (SCC D) where
  adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u v : V, Quotient.mk (sccSetoid D) u = C₁ ∧
    Quotient.mk (sccSetoid D) v = C₂ ∧ D.adj u v
  loopless _ h := h.1 rfl

lemma condensation_reaches_iff (D : Digraph V) (u v : V) :
    (condensationDigraph D).Reaches (Quotient.mk (sccSetoid D) u) (Quotient.mk (sccSetoid D) v) ↔
      D.Reaches u v := by
  constructor
  · intro h
    suffices ∀ C₁ C₂ : SCC D, (condensationDigraph D).Reaches C₁ C₂ →
        ∀ a b : V, Quotient.mk (sccSetoid D) a = C₁ → Quotient.mk (sccSetoid D) b = C₂ →
        D.Reaches a b from this _ _ h u v rfl rfl
    intro C₁ C₂ hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro a b ha hb
      have heq : Quotient.mk (sccSetoid D) a = Quotient.mk (sccSetoid D) b := ha.trans hb.symm
      exact (Quotient.exact heq).1
    | @head X Y hXY _ ih =>
      intro a b ha hb
      rcases hXY.2 with ⟨x, y, hx, hy, hadj⟩
      have hax : D.Reaches a x := (Quotient.exact (ha.trans hx.symm)).1
      have hyb : D.Reaches y b := ih y b hy hb
      exact hax.trans (Relation.ReflTransGen.head hadj hyb)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      by_cases heq : Quotient.mk (sccSetoid D) a = Quotient.mk (sccSetoid D) b
      · rwa [heq]
      · exact Relation.ReflTransGen.head ⟨heq, a, b, rfl, rfl, hab⟩ ih

/-- Antisymmetry of reachability in the condensation digraph (the condensation is a DAG). -/
theorem condensation_reaches_antisymm (D : Digraph V) {C₁ C₂ : SCC D}
    (h12 : (condensationDigraph D).Reaches C₁ C₂) (h21 : (condensationDigraph D).Reaches C₂ C₁) :
    C₁ = C₂ := by
  induction C₁ using Quotient.ind with
  | _ u =>
    induction C₂ using Quotient.ind with
    | _ v =>
      exact Quotient.sound ⟨(condensation_reaches_iff D u v).mp h12,
                            (condensation_reaches_iff D v u).mp h21⟩

/-- The condensation digraph is strictly acyclic (contains no directed cycle). -/
theorem condensation_acyclic (D : Digraph V) :
    ∀ c : List (SCC D), ¬ IsDirCycle (condensationDigraph D) c := by
  intro c hc
  rcases hc with ⟨hne, hnd, hw, hadj⟩
  have hre : (condensationDigraph D).Reaches (c.head hne) (c.getLast hne) :=
    isDirWalk_reaches_of_mem hne hw _ (List.getLast_mem hne)
  have hback : (condensationDigraph D).Reaches (c.getLast hne) (c.head hne) :=
    Relation.ReflTransGen.single hadj
  have heq := condensation_reaches_antisymm D hre hback
  exact hadj.1 heq.symm

/-- Every nonempty finite acyclic digraph has a source (a vertex with no incoming arcs). -/
lemma exists_source_of_acyclic {W : Type*} [Fintype W] [Nonempty W] (H : Digraph W)
    (hacyc : ∀ c : List W, ¬ IsDirCycle H c) :
    ∃ s : W, ∀ x : W, ¬ H.adj x s := by
  by_contra hno
  push Not at hno
  choose pred hpred using hno
  let v₀ : W := Classical.arbitrary W
  let walk : ℕ → W := Nat.rec v₀ fun _ w => pred w
  have hstep : ∀ k, H.adj (walk (k + 1)) (walk k) := fun k => hpred (walk k)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card W + 1) => walk k.1) (by simp)
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm heq.symm (by have := Fin.val_ne_of_ne hij; omega)
  have hreach : ∀ d : ℕ, H.Reaches (walk (i.1 + d)) (walk i.1) := by
    intro d
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      have : i.1 + (d + 1) = (i.1 + d) + 1 := by omega
      rw [this]
      exact Relation.ReflTransGen.head (hstep (i.1 + d)) ih
  have hji : H.Reaches (walk (i.1 + 1)) (walk j.1) := by
    rw [← heq]
    exact Relation.ReflTransGen.single (hstep i.1)
  have hback : H.Reaches (walk j.1) (walk (i.1 + 1)) := by
    have hdiff : ∃ d : ℕ, j.1 = (i.1 + 1) + d := ⟨j.1 - (i.1 + 1), by omega⟩
    rcases hdiff with ⟨d, hd⟩
    rw [hd]
    clear hd
    induction d with
    | zero => exact Relation.ReflTransGen.refl
    | succ d ih =>
      have : i.1 + 1 + (d + 1) = (i.1 + 1 + d) + 1 := by omega
      rw [this]
      exact Relation.ReflTransGen.head (hstep (i.1 + 1 + d)) ih
  have hcy := exists_dicycle_of_adj_reaches (hstep i.1) (heq ▸ hback)
  rcases hcy with ⟨c, hc, _, _⟩
  exact hacyc c hc

/-- **Topological Ordering Theorem for Finite Acyclic Digraphs:**
Every finite acyclic digraph admits a topological ordering `ord : W ≃ Fin |W|` such that every
arc goes strictly forward (`H.adj u v → ord u < ord v`). -/
theorem exists_topological_order_of_acyclic :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (H : Digraph W), Fintype.card W = n →
      (∀ c : List W, ¬ IsDirCycle H c) →
      ∃ ord : W ≃ Fin n, ∀ u v : W, H.adj u v → (ord u).1 < (ord v).1 := by
  intro n
  induction n with
  | zero =>
    intro W _ H hcard _
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty W (Fin 0), fun u => hempty.elim u⟩
  | succ m ih =>
    intro W _ H hcard hacyc
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s, hs⟩ := exists_source_of_acyclic H hacyc
    let W' := {w : W // w ≠ s}
    let H' : Digraph W' :=
      { adj := fun x y => H.adj x.1 y.1
        loopless := fun x => H.loopless x.1 }
    have hcard' : Fintype.card W' = m := by
      have h1 : Fintype.card W' + 1 = Fintype.card W := by
        simpa [W', Fintype.card_subtype_compl] using
          (Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card W))
      omega
    have hacyc' : ∀ c : List W', ¬ IsDirCycle H' c := by
      intro c ⟨hcne, hnd, hw, hadj⟩
      apply hacyc (c.map Subtype.val)
      refine ⟨by intro h; exact hcne (List.map_eq_nil_iff.mp h), hnd.map Subtype.val_injective, ?_, ?_⟩
      · clear hadj hcne hnd
        induction c with
        | nil => trivial
        | cons x t iht =>
          cases t with
          | nil => trivial
          | cons y r => exact ⟨hw.1, iht hw.2⟩
      · rw [List.getLast_map, List.head_map]; exact hadj
    obtain ⟨ord', hord'⟩ := ih H' hcard' hacyc'
    let toF : W → Fin (m + 1) := fun w =>
      if h : w = s then ⟨0, Nat.succ_pos m⟩ else (ord' ⟨w, h⟩).succ
    let invF : Fin (m + 1) → W := Fin.cases s (fun i => (ord'.symm i).1)
    have hleft : Function.LeftInverse invF toF := by
      intro w
      dsimp only [toF, invF]
      by_cases h : w = s
      · simp [h]
      · simp [h]
    have hright : Function.RightInverse invF toF := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [toF, invF]
      · intro j
        dsimp only [toF, invF]
        simp only [Fin.cases_succ, (ord'.symm j).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.apply_symm_apply]
    refine ⟨⟨toF, invF, hleft, hright⟩, fun u v huv => ?_⟩
    have hvne : v ≠ s := fun h => hs u (h ▸ huv)
    by_cases hune : u = s
    · simp [toF, hune, hvne]
    · simp only [Equiv.coe_fn_mk, toF, hune, hvne, ↓reduceDIte, Fin.val_succ]
      have := hord' ⟨u, hune⟩ ⟨v, hvne⟩ huv
      omega

/-- **SCC Condensation Topological Ordering Theorem:**
The SCCs of any finite digraph possess a topological ordering `ord : SCC D ≃ Fin |SCC D|` such that
every arc `u → v` of `D` satisfies `ord ⟦u⟧ ≤ ord ⟦v⟧`, with strict inequality whenever `u` and `v`
lie in distinct SCCs. -/
theorem exists_condensation_topological_order [Fintype V] (D : Digraph V) :
    ∃ ord : SCC D ≃ Fin (Fintype.card (SCC D)),
      (∀ u v : V, D.adj u v →
        (ord (Quotient.mk (sccSetoid D) u)).1 ≤ (ord (Quotient.mk (sccSetoid D) v)).1) ∧
      (∀ u v : V, D.adj u v → ¬ StronglyReachable D u v →
        (ord (Quotient.mk (sccSetoid D) u)).1 < (ord (Quotient.mk (sccSetoid D) v)).1) := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (Fintype.card (SCC D))
    (condensationDigraph D) rfl (condensation_acyclic D)
  refine ⟨ord, fun u v huv => ?_, fun u v huv hns => ?_⟩
  · by_cases heq : Quotient.mk (sccSetoid D) u = Quotient.mk (sccSetoid D) v
    · rw [heq]
    · exact Nat.le_of_lt (hord _ _ ⟨heq, u, v, rfl, rfl, huv⟩)
  · have hne : Quotient.mk (sccSetoid D) u ≠ Quotient.mk (sccSetoid D) v := fun h =>
      hns (Quotient.exact h)
    exact hord _ _ ⟨hne, u, v, rfl, rfl, huv⟩

/-- **Source SCC Existence:** every nonempty finite digraph has a source SCC (no incoming arcs from
outside the SCC). -/
theorem exists_source_scc [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ u : V, ∀ x y : V, D.adj x y → y ∈ scc D u → x ∈ scc D u := by
  obtain ⟨ord, _, hstrict⟩ := exists_condensation_topological_order D
  have hpos : 0 < Fintype.card (SCC D) := Fintype.card_pos_iff.mpr
    ⟨Quotient.mk (sccSetoid D) (Classical.arbitrary V)⟩
  let C₀ : SCC D := ord.symm ⟨0, hpos⟩
  obtain ⟨u, hu⟩ := Quotient.exists_rep C₀
  refine ⟨u, fun x y hxy hy => ?_⟩
  have hC : Quotient.mk (sccSetoid D) y = C₀ := by
    rw [← hu]
    exact Quotient.sound (stronglyReachable_symm (mem_scc_iff.mp hy))
  have hordy : (ord (Quotient.mk (sccSetoid D) y)).1 = 0 := by
    rw [hC]; simp [C₀]
  by_contra hx
  have hns : ¬ StronglyReachable D x y := fun hsr =>
    hx (mem_scc_iff.mpr (stronglyReachable_trans (mem_scc_iff.mp hy) (stronglyReachable_symm hsr)))
  have hlt := hstrict x y hxy hns
  omega

/-- **Sink SCC Existence:** every nonempty finite digraph has a sink SCC (an out-closed SCC with no
outgoing arcs to outside). -/
theorem exists_sink_scc [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ u : V, D.IsOutClosed (scc D u) := by
  obtain ⟨ord, _, hstrict⟩ := exists_condensation_topological_order D
  have hpos : 0 < Fintype.card (SCC D) := Fintype.card_pos_iff.mpr
    ⟨Quotient.mk (sccSetoid D) (Classical.arbitrary V)⟩
  let C_last : SCC D := ord.symm ⟨Fintype.card (SCC D) - 1, by omega⟩
  obtain ⟨u, hu⟩ := Quotient.exists_rep C_last
  refine ⟨u, fun x hx y hxy => ?_⟩
  have hC : Quotient.mk (sccSetoid D) x = C_last := by
    rw [← hu]
    exact Quotient.sound (stronglyReachable_symm (mem_scc_iff.mp hx))
  have hordx : (ord (Quotient.mk (sccSetoid D) x)).1 = Fintype.card (SCC D) - 1 := by
    rw [hC]; simp [C_last]
  by_contra hy
  have hns : ¬ StronglyReachable D x y := fun hsr =>
    hy (mem_scc_iff.mpr (stronglyReachable_trans (mem_scc_iff.mp hx) hsr))
  have hlt := hstrict x y hxy hns
  have hbound := (ord (Quotient.mk (sccSetoid D) y)).2
  omega

/-- Cut characterization of strong connectivity: `D` is strongly connected iff every nonempty proper
vertex subset has an outgoing arc. -/
theorem isStronglyConnected_iff_cut [Fintype V] (D : Digraph V) :
    D.IsStronglyConnected ↔
      ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ u ∈ U, ∃ v ∉ U, D.adj u v := by
  constructor
  · intro hsc U ⟨u, hu⟩ hprop
    have hex : ∃ v : V, v ∉ U := by
      by_contra h
      push Not at h
      exact hprop (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨v, hv⟩ := hex
    have hstep : ∀ a b : V, D.Reaches a b → a ∈ U → b ∉ U → ∃ x ∈ U, ∃ y ∉ U, D.adj x y := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha hna; exact (hna ha).elim
      | @head p q hpq _ ih =>
        intro hp hnb
        by_cases hq : q ∈ U
        · exact ih hq hnb
        · exact ⟨p, hp, q, hq, hpq⟩
    exact hstep u v (hsc u v) hu hv
  · intro hcut u v
    let U : Finset V := Finset.univ.filter fun w => D.Reaches u w
    have hUne : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩⟩
    have hUuniv : U = Finset.univ := by
      by_contra hprop
      obtain ⟨x, hx, y, hy, hxy⟩ := hcut U hUne hprop
      have hux : D.Reaches u x := (Finset.mem_filter.mp hx).2
      have huy : D.Reaches u y := hux.trans (Relation.ReflTransGen.single hxy)
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy⟩)
    have hvU : v ∈ U := hUuniv ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp hvU).2

end SCCCondensation

/-! ### Section 1.3: Directed Ear Decomposition & Minimal Strongly Connected Digraphs (Dirac / Lovász) -/

section DirectedEarDecomposition

variable {V : Type*}

/-- A directed ear: start endpoint `src`, list of internal vertices `intern`, and end endpoint `tgt`.
When `intern = []`, it is a single-arc open ear `src → tgt`; when `src = tgt`, it is a closed ear
(directed cycle) through `src`. -/
structure DirEar (V : Type*) where
  src : V
  intern : List V
  tgt : V

/-- The consecutive directed arcs traversed by an ear `src → intern[0] → … → tgt`. -/
def consecutiveArcs : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: t => (u, v) :: consecutiveArcs (v :: t)

/-- The arc list of a directed ear. -/
def DirEar.arcs (e : DirEar V) : List (V × V) :=
  consecutiveArcs (e.src :: e.intern ++ [e.tgt])

lemma consecutiveArcs_mem_iff_walk {D : Digraph V} :
    ∀ {l : List V}, (∀ a ∈ consecutiveArcs l, D.adj a.1 a.2) ↔ IsDirWalk D l
  | [] => by simp [consecutiveArcs, IsDirWalk]
  | [_] => by simp [consecutiveArcs, IsDirWalk]
  | u :: v :: t => by
    simp only [consecutiveArcs, List.mem_cons, forall_eq_or_imp, IsDirWalk]
    exact and_congr_right fun _ => consecutiveArcs_mem_iff_walk

lemma consecutiveArcs_length :
    ∀ (l : List V), (consecutiveArcs l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: v :: t => by
    have ih := consecutiveArcs_length (v :: t)
    simp only [consecutiveArcs, List.length_cons] at ih ⊢
    omega

lemma ear_arcs_length (e : DirEar V) : e.arcs.length = e.intern.length + 1 := by
  simp [DirEar.arcs, consecutiveArcs_length]

lemma consecutiveArcs_mem_endpoints {l : List V} {a b : V} (h : (a, b) ∈ consecutiveArcs l) :
    a ∈ l ∧ b ∈ l := by
  induction l with
  | nil => simp [consecutiveArcs] at h
  | cons x t ih =>
    cases t with
    | nil => simp [consecutiveArcs] at h
    | cons y r =>
      simp only [consecutiveArcs, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h'
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · have ⟨ha, hb⟩ := ih h'
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

/-- Subdigraph defined by an explicit arc finset `E ⊆ V × V` (intersected with `D` to stay loopless). -/
def arcSubdigraph [DecidableEq V] (D : Digraph V) (E : Finset (V × V)) : Digraph V where
  adj u v := D.adj u v ∧ (u, v) ∈ E
  loopless v h := D.loopless v h.1

/-- Validity of attaching a directed ear `e` to a current subgraph `(W, E)` inside `D`. -/
def IsValidEar [DecidableEq V] (D : Digraph V) (W : Finset V) (E : Finset (V × V))
    (e : DirEar V) : Prop :=
  e.src ∈ W ∧ e.tgt ∈ W ∧
  e.intern.Nodup ∧
  (∀ x ∈ e.intern, x ∉ W) ∧
  (∀ a ∈ e.arcs, D.adj a.1 a.2 ∧ a ∉ E)

/-- Sequential validity of a list of directed ears starting from `(W, E)`. -/
def ValidEarSeq [DecidableEq V] (D : Digraph V) :
    Finset V → Finset (V × V) → List (DirEar V) → Finset V → Finset (V × V) → Prop
  | W, E, [], Wf, Ef => W = Wf ∧ E = Ef
  | W, E, e :: rest, Wf, Ef =>
      IsValidEar D W E e ∧
      ValidEarSeq D (W ∪ e.intern.toFinset) (E ∪ e.arcs.toFinset) rest Wf Ef

/-- A finite digraph `D` admits a directed ear decomposition if starting from a single vertex
`{v₀}` with no arcs, a valid sequence of directed ears constructs `(Finset.univ, arcFinset D)`. -/
def HasEarDecomp [Fintype V] [DecidableEq V] (D : Digraph V) : Prop :=
  ∃ (v₀ : V) (ears : List (DirEar V)),
    ValidEarSeq D {v₀} ∅ ears Finset.univ (arcFinset D)

lemma validEarSeq_append [DecidableEq V] {D : Digraph V} {W₀ W₁ W₂ : Finset V}
    {E₀ E₁ E₂ : Finset (V × V)} {l₁ l₂ : List (DirEar V)}
    (h1 : ValidEarSeq D W₀ E₀ l₁ W₁ E₁) (h2 : ValidEarSeq D W₁ E₁ l₂ W₂ E₂) :
    ValidEarSeq D W₀ E₀ (l₁ ++ l₂) W₂ E₂ := by
  induction l₁ generalizing W₀ E₀ with
  | nil =>
    rcases h1 with ⟨rfl, rfl⟩
    exact h2
  | cons e rest ih =>
    exact ⟨h1.1, ih h1.2⟩

lemma validEarSeq_split_last [DecidableEq V] {D : Digraph V} {W₀ Wf : Finset V}
    {E₀ Ef : Finset (V × V)} {pre : List (DirEar V)} {last : DirEar V}
    (h : ValidEarSeq D W₀ E₀ (pre ++ [last]) Wf Ef) :
    ∃ Wp Ep, ValidEarSeq D W₀ E₀ pre Wp Ep ∧
      IsValidEar D Wp Ep last ∧
      Wf = Wp ∪ last.intern.toFinset ∧
      Ef = Ep ∪ last.arcs.toFinset := by
  induction pre generalizing W₀ E₀ with
  | nil =>
    rcases h with ⟨hval, hW, hE⟩
    exact ⟨W₀, E₀, ⟨rfl, rfl⟩, hval, hW.symm, hE.symm⟩
  | cons e rest ih =>
    rcases ih h.2 with ⟨Wp, Ep, hpre, hlast, hW, hE⟩
    exact ⟨Wp, Ep, ⟨h.1, hpre⟩, hlast, hW, hE⟩

lemma validEarSeq_endpoints_in_W [DecidableEq V] {D : Digraph V} {W₀ Wf : Finset V}
    {E₀ Ef : Finset (V × V)} {ears : List (DirEar V)}
    (hseq : ValidEarSeq D W₀ E₀ ears Wf Ef)
    (h0 : ∀ a ∈ E₀, D.adj a.1 a.2 ∧ a.1 ∈ W₀ ∧ a.2 ∈ W₀) :
    ∀ a ∈ Ef, D.adj a.1 a.2 ∧ a.1 ∈ Wf ∧ a.2 ∈ Wf := by
  induction ears generalizing W₀ E₀ with
  | nil =>
    rcases hseq with ⟨rfl, rfl⟩
    exact h0
  | cons e rest ih =>
    rcases hseq with ⟨hval, hrest⟩
    refine ih hrest fun a ha => ?_
    rcases Finset.mem_union.mp ha with haE | hae
    · have ⟨hd, h1, h2⟩ := h0 a haE
      exact ⟨hd, Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
    · have hae' : a ∈ e.arcs := List.mem_toFinset.mp hae
      have hd := (hval.2.2.2.2 a hae').1
      have ⟨h1, h2⟩ := consecutiveArcs_mem_endpoints (a := a.1) (b := a.2) hae'
      have hmemW : ∀ x ∈ e.src :: e.intern ++ [e.tgt], x ∈ W₀ ∪ e.intern.toFinset := by
        intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | hx') | rfl
        · exact Finset.mem_union_left _ hval.1
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx')
        · exact Finset.mem_union_left _ hval.2.1
      exact ⟨hd, hmemW _ h1, hmemW _ h2⟩

/-- Strong connectivity invariant along a valid ear sequence: every two vertices in `Wf` are
mutually reachable using only arcs in `Ef` (with vertices inside `Wf`). -/
lemma validEarSeq_stronglyConnected [DecidableEq V] {D : Digraph V} {W₀ Wf : Finset V}
    {E₀ Ef : Finset (V × V)} {ears : List (DirEar V)}
    (hseq : ValidEarSeq D W₀ E₀ ears Wf Ef)
    (h0 : ∀ u ∈ W₀, ∀ v ∈ W₀, (arcSubdigraph D E₀).Reaches u v) :
    ∀ u ∈ Wf, ∀ v ∈ Wf, (arcSubdigraph D Ef).Reaches u v := by
  induction ears generalizing W₀ E₀ with
  | nil =>
    rcases hseq with ⟨rfl, rfl⟩
    exact h0
  | cons e rest ih =>
    rcases hseq with ⟨hval, hrest⟩
    let W₁ := W₀ ∪ e.intern.toFinset
    let E₁ := E₀ ∪ e.arcs.toFinset
    refine ih hrest fun u hu v hv => ?_
    have hmono : ∀ a b, (arcSubdigraph D E₀).Reaches a b → (arcSubdigraph D E₁).Reaches a b := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x y hxy _ ihr =>
        exact Relation.ReflTransGen.head ⟨hxy.1, Finset.mem_union_left _ hxy.2⟩ ihr
    have hwalk : IsDirWalk (arcSubdigraph D E₁) (e.src :: e.intern ++ [e.tgt]) := by
      rw [← consecutiveArcs_mem_iff_walk]
      intro a ha
      exact ⟨(hval.2.2.2.2 a ha).1, Finset.mem_union_right _ (List.mem_toFinset.mpr ha)⟩
    have hne_l : e.src :: e.intern ++ [e.tgt] ≠ [] := by simp
    have htoW : ∀ x ∈ W₁, ∃ w ∈ W₀, (arcSubdigraph D E₁).Reaches x w := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxW | hxi
      · exact ⟨x, hxW, Relation.ReflTransGen.refl⟩
      · refine ⟨e.tgt, hval.2.1, ?_⟩
        have hmem : x ∈ e.src :: e.intern ++ [e.tgt] :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_toFinset.mp hxi))
        have hlast : (e.src :: e.intern ++ [e.tgt]).getLast hne_l = e.tgt := by simp
        exact hlast ▸ isDirWalk_reaches_getLast hne_l hwalk x hmem
    have hfromW : ∀ y ∈ W₁, ∃ w ∈ W₀, (arcSubdigraph D E₁).Reaches w y := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyW | hyi
      · exact ⟨y, hyW, Relation.ReflTransGen.refl⟩
      · refine ⟨e.src, hval.1, ?_⟩
        have hmem : y ∈ e.src :: e.intern ++ [e.tgt] :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_toFinset.mp hyi))
        exact isDirWalk_reaches_of_mem hne_l hwalk y hmem
    obtain ⟨w₁, hw₁, huw₁⟩ := htoW u hu
    obtain ⟨w₂, hw₂, hw₂v⟩ := hfromW v hv
    exact huw₁.trans ((hmono w₁ w₂ (h0 w₁ hw₁ w₂ hw₂)).trans hw₂v)

/-- Helper: truncating a simple directed path starting outside `W` and ending inside `W` at its
first vertex in `W` yields a nonempty duplicate-free internal segment outside `W` ending at a
vertex in `W`. -/
lemma truncate_path_to_W [DecidableEq V] {D : Digraph V} {W : Finset V} {p : List V}
    (hp : p ≠ []) (hnd : p.Nodup) (hw : IsDirWalk D p)
    (hhead : p.head hp ∉ W) (hlast : p.getLast hp ∈ W) :
    ∃ (intern : List V) (t : V),
      ∃ (hine : intern ≠ []),
        intern.Nodup ∧ (∀ x ∈ intern, x ∉ W) ∧ (∀ x ∈ intern, x ∈ p) ∧ t ∈ W ∧
        intern.head hine = p.head hp ∧
        IsDirWalk D (intern ++ [t]) := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons x r ih =>
    cases r with
    | nil =>
      simp only [List.head_cons] at hhead
      simp only [List.getLast_singleton] at hlast
      exact (hhead hlast).elim
    | cons y rest =>
      simp only [List.head_cons] at hhead
      simp only [List.getLast_cons (List.cons_ne_nil y rest)] at hlast
      rw [List.nodup_cons] at hnd
      by_cases hyW : y ∈ W
      · exact ⟨[x], y, List.cons_ne_nil x [], List.nodup_singleton x,
               by simp [hhead], by simp, hyW, rfl, ⟨hw.1, trivial⟩⟩
      · obtain ⟨intern, t, hine, hind, hiout, hisub, htW, hihead, hiwalk⟩ :=
          ih (List.cons_ne_nil y rest) hnd.2 hw.2 (by simpa using hyW) hlast
        have hx_not : x ∉ intern := fun hxin => hnd.1 (hisub x hxin)
        refine ⟨x :: intern, t, List.cons_ne_nil x intern,
          List.nodup_cons.mpr ⟨hx_not, hind⟩, ?_, ?_, htW, rfl, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzi
          · exact hhead
          · exact hiout z hzi
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzi
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hisub z hzi)
        · cases intern with
          | nil => exact (hine rfl).elim
          | cons a as =>
            simp only [List.head_cons] at hihead
            rw [List.cons_append]
            exact ⟨hihead.symm ▸ hw.1, hiwalk⟩

/-- Every strongly connected finite digraph has a spanning strongly connected subdigraph built
purely from proper directed ears (`e.intern ≠ []`) starting from any chosen vertex `v₀`. -/
theorem stronglyConnected_exists_proper_ear_spanning [Fintype V] [DecidableEq V]
    {D : Digraph V} (hsc : D.IsStronglyConnected) (v₀ : V) :
    ∃ (ears : List (DirEar V)) (Ef : Finset (V × V)),
      ValidEarSeq D {v₀} ∅ ears Finset.univ Ef ∧
      (∀ e ∈ ears, e.intern ≠ []) ∧
      Ef ⊆ arcFinset D := by
  have hgrow : ∀ (n : ℕ) (W : Finset V) (E : Finset (V × V)),
      W.Nonempty → E ⊆ arcFinset D →
      (∀ a ∈ E, a.1 ∈ W ∧ a.2 ∈ W) →
      Fintype.card V - W.card = n →
      ∃ (ears : List (DirEar V)) (Ef : Finset (V × V)),
        ValidEarSeq D W E ears Finset.univ Ef ∧
        (∀ e ∈ ears, e.intern ≠ []) ∧
        Ef ⊆ arcFinset D := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W E hWne hEsub hEend hdiff
      by_cases hWuniv : W = Finset.univ
      · subst hWuniv
        exact ⟨[], E, ⟨rfl, rfl⟩, fun _ h => (List.not_mem_nil h).elim, hEsub⟩
      · obtain ⟨s, hsW, x, hxW, hsx⟩ :=
          (isStronglyConnected_iff_cut D).mp hsc W hWne hWuniv
        obtain ⟨p, hp, hnd, hwalk, hhead, hlast⟩ := reaches_iff_exists_dirPath.mp (hsc x s)
        obtain ⟨intern, t, hine, hind, hiout, _, htW, hihead, hiwalk⟩ :=
          truncate_path_to_W hp hnd hwalk (hhead ▸ hxW) (hlast ▸ hsW)
        let e : DirEar V := ⟨s, intern, t⟩
        have he_walk : IsDirWalk D (s :: intern ++ [t]) := by
          cases intern with
          | nil => exact (hine rfl).elim
          | cons a as =>
            simp only [List.head_cons] at hihead
            rw [List.cons_append]
            exact ⟨(hihead.trans hhead).symm ▸ hsx, hiwalk⟩
        have he_val : IsValidEar D W E e := by
          refine ⟨hsW, htW, hind, hiout, fun a ha => ?_⟩
          refine ⟨(consecutiveArcs_mem_iff_walk.mpr he_walk) a ha, fun haE => ?_⟩
          have ⟨h1, h2⟩ := hEend a haE
          have hmem_out : a.1 ∉ W ∨ a.2 ∉ W := by
            have hcons : ∀ (u : V) (l : List V) (v : V),
                l ≠ [] → (∀ z ∈ l, z ∉ W) →
                ∀ b ∈ consecutiveArcs (u :: l ++ [v]), b.1 ∉ W ∨ b.2 ∉ W := by
              intro u l v hl hlout
              induction l generalizing u with
              | nil => exact (hl rfl).elim
              | cons c cs ihc =>
                intro b hb
                cases cs with
                | nil =>
                  simp only [List.cons_append, List.nil_append, consecutiveArcs,
                    List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl | rfl
                  · exact Or.inr (hlout c (List.mem_cons_self ..))
                  · exact Or.inl (hlout c (List.mem_cons_self ..))
                | cons d ds =>
                  change b ∈ (u, c) :: consecutiveArcs (c :: (d :: ds) ++ [v]) at hb
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · exact Or.inr (hlout c (List.mem_cons_self ..))
                  · exact ihc c (List.cons_ne_nil d ds)
                      (fun z hz => hlout z (List.mem_cons_of_mem _ hz)) b hb'
            exact hcons s intern t hine hiout a ha
          rcases hmem_out with h | h
          · exact h h1
          · exact h h2
        let W₁ := W ∪ intern.toFinset
        let E₁ := E ∪ e.arcs.toFinset
        have hW₁_ne : W₁.Nonempty := hWne.mono Finset.subset_union_left
        have hE₁_sub : E₁ ⊆ arcFinset D := by
          intro a ha
          rcases Finset.mem_union.mp ha with haE | hae
          · exact hEsub haE
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (he_val.2.2.2.2 a (List.mem_toFinset.mp hae)).1⟩
        have hE₁_end : ∀ a ∈ E₁, a.1 ∈ W₁ ∧ a.2 ∈ W₁ := by
          intro a ha
          rcases Finset.mem_union.mp ha with haE | hae
          · have ⟨h1, h2⟩ := hEend a haE
            exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
          · have ⟨h1, h2⟩ := consecutiveArcs_mem_endpoints (List.mem_toFinset.mp hae)
            have hmem : ∀ z ∈ s :: intern ++ [t], z ∈ W₁ := by
              intro z hz
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with (rfl | hz') | rfl
              · exact Finset.mem_union_left _ hsW
              · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hz')
              · exact Finset.mem_union_left _ htW
            exact ⟨hmem _ h1, hmem _ h2⟩
        have hW_lt : W.card < W₁.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun hEq => ?_⟩)
          have hmem : intern.head hine ∈ W₁ :=
            Finset.mem_union_right _ (List.mem_toFinset.mpr (List.head_mem hine))
          rw [← hEq] at hmem
          exact hiout _ (List.head_mem hine) hmem
        have hW₁_le : W₁.card ≤ Fintype.card V := Finset.card_le_univ W₁
        have hdiff_lt : Fintype.card V - W₁.card < n := by omega
        obtain ⟨rest, Ef, hseq, hprop, hEfsub⟩ :=
          ih (Fintype.card V - W₁.card) hdiff_lt W₁ E₁ hW₁_ne hE₁_sub hE₁_end rfl
        refine ⟨e :: rest, Ef, ⟨he_val, hseq⟩, ?_, hEfsub⟩
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | hrest
        · exact hine
        · exact hprop e' hrest
  exact hgrow (Fintype.card V - ({v₀} : Finset V).card) {v₀} ∅
    (Finset.singleton_nonempty v₀) (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim) rfl

/-- **Directed Ear Decomposition Theorem:**
A nonempty finite digraph `D` is strongly connected if and only if it admits a directed ear
decomposition starting from a single vertex. -/
theorem stronglyConnected_iff_hasEarDecomp [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) :
    D.IsStronglyConnected ↔ HasEarDecomp D := by
  constructor
  · intro hsc
    let v₀ : V := Classical.arbitrary V
    obtain ⟨ears₁, E₁, hseq₁, _, hE₁sub⟩ := stronglyConnected_exists_proper_ear_spanning hsc v₀
    have hfill : ∀ (m : ℕ) (E : Finset (V × V)),
        E ⊆ arcFinset D → (arcFinset D \ E).card = m →
        ∃ ears₂ : List (DirEar V), ValidEarSeq D Finset.univ E ears₂ Finset.univ (arcFinset D) := by
      intro m
      induction m with
      | zero =>
        intro E hEsub hm
        have hEq : E = arcFinset D := by
          apply Finset.Subset.antisymm hEsub
          exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
        exact ⟨[], ⟨rfl, hEq⟩⟩
      | succ m ih =>
        intro E hEsub hm
        have hne : (arcFinset D \ E).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨⟨u, v⟩, huv⟩ := hne
        rw [Finset.mem_sdiff] at huv
        have hadj : D.adj u v := (Finset.mem_filter.mp huv.1).2
        let e : DirEar V := ⟨u, [], v⟩
        have he_arcs : e.arcs = [(u, v)] := rfl
        have he_val : IsValidEar D Finset.univ E e := by
          refine ⟨Finset.mem_univ u, Finset.mem_univ v, List.nodup_nil,
            fun _ h => (List.not_mem_nil h).elim, fun a ha => ?_⟩
          rw [he_arcs, List.mem_singleton] at ha
          subst ha
          exact ⟨hadj, huv.2⟩
        let E' := E ∪ e.arcs.toFinset
        have hE'_eq : E' = insert (u, v) E := by simp [E', he_arcs]
        have hE'_sub : E' ⊆ arcFinset D := by
          rw [hE'_eq]
          exact Finset.insert_subset_iff.mpr ⟨huv.1, hEsub⟩
        have hm' : (arcFinset D \ E').card = m := by
          have hsd : arcFinset D \ E' = (arcFinset D \ E).erase (u, v) := by
            rw [hE'_eq]
            ext a
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr huv), hm]
          rfl
        obtain ⟨rest, hrest⟩ := ih E' hE'_sub hm'
        refine ⟨e :: rest, he_val, ?_⟩
        simpa [e, E'] using hrest
    obtain ⟨ears₂, hseq₂⟩ := hfill (arcFinset D \ E₁).card E₁ hE₁sub rfl
    exact ⟨v₀, ears₁ ++ ears₂, validEarSeq_append hseq₁ hseq₂⟩
  · rintro ⟨v₀, ears, hseq⟩ u v
    have hsc := validEarSeq_stronglyConnected hseq (fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact Relation.ReflTransGen.refl) u (Finset.mem_univ u) v (Finset.mem_univ v)
    induction hsc using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih => exact Relation.ReflTransGen.head hab.1 ih

/-- When `|V| ≥ 2`, the first ear of any ear decomposition is a closed directed cycle through `v₀`. -/
theorem stronglyConnected_iff_hasEarDecomp_from_cycle [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : 2 ≤ Fintype.card V) :
    D.IsStronglyConnected ↔
      ∃ (c : List V) (ears : List (DirEar V)) (hc : IsDirCycle D c),
        ValidEarSeq D c.toFinset (consecutiveArcs (c ++ [c.head (by
          rcases hc with ⟨hne, _⟩; exact hne)])).toFinset
          ears Finset.univ (arcFinset D) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [stronglyConnected_iff_hasEarDecomp]
  constructor
  · rintro ⟨v₀, ears, hseq⟩
    cases ears with
    | nil =>
      exfalso
      have h1 : ({v₀} : Finset V).card = Fintype.card V := by
        rw [hseq.1, Finset.card_univ]
      rw [Finset.card_singleton] at h1
      omega
    | cons e₀ rest =>
      rcases hseq with ⟨hval, hrest⟩
      have hsrc : e₀.src = v₀ := Finset.mem_singleton.mp hval.1
      have htgt : e₀.tgt = v₀ := Finset.mem_singleton.mp hval.2.1
      have hine : e₀.intern ≠ [] := by
        intro hemp
        have hmem : (v₀, v₀) ∈ e₀.arcs := by simp [DirEar.arcs, hsrc, htgt, hemp, consecutiveArcs]
        exact D.loopless v₀ (hval.2.2.2.2 _ hmem).1
      let c : List V := v₀ :: e₀.intern
      have hc_ne : c ≠ [] := List.cons_ne_nil _ _
      have hv₀_not : v₀ ∉ e₀.intern := fun h => hval.2.2.2.1 v₀ h (Finset.mem_singleton_self v₀)
      have hc_nd : c.Nodup := List.nodup_cons.mpr ⟨hv₀_not, hval.2.2.1⟩
      have hc_walk_full : IsDirWalk D (v₀ :: e₀.intern ++ [v₀]) := by
        rw [← consecutiveArcs_mem_iff_walk]
        intro a ha
        have ha' : a ∈ e₀.arcs := by simpa [DirEar.arcs, hsrc, htgt] using ha
        exact (hval.2.2.2.2 a ha').1
      have hc_walk : IsDirWalk D c := by
        have : v₀ :: e₀.intern ++ [v₀] = c ++ [v₀] := rfl
        rw [this] at hc_walk_full
        exact isDirWalk_of_append_left hc_walk_full
      have hc_close : D.adj (c.getLast hc_ne) (c.head hc_ne) := by
        have hdrop : c = c.dropLast ++ [c.getLast hc_ne] := (List.dropLast_append_getLast hc_ne).symm
        have hsplit : v₀ :: e₀.intern ++ [v₀] = c.dropLast ++ c.getLast hc_ne :: v₀ :: [] := by
          change c ++ [v₀] = _
          conv_lhs => rw [hdrop]
          simp
        rw [hsplit] at hc_walk_full
        simpa [c] using isDirWalk_adj_of_cons_append hc_walk_full
      have hc : IsDirCycle D c := ⟨hc_ne, hc_nd, hc_walk, hc_close⟩
      refine ⟨c, rest, hc, ?_⟩
      have hW_eq : ({v₀} ∪ e₀.intern.toFinset : Finset V) = c.toFinset := by
        ext x; simp [c]
      have hE_eq : (∅ ∪ e₀.arcs.toFinset : Finset (V × V)) =
          (consecutiveArcs (c ++ [c.head hc_ne])).toFinset := by
        simp [DirEar.arcs, hsrc, htgt, c]
      rwa [hW_eq, hE_eq] at hrest
  · rintro ⟨c, ears, hc, hseq⟩
    rcases hc with ⟨hcne, hnd, hw, hadj⟩
    cases c with
    | nil => exact (hcne rfl).elim
    | cons v₀ intern =>
      rw [List.nodup_cons] at hnd
      let e₀ : DirEar V := ⟨v₀, intern, v₀⟩
      have hwalk_full : IsDirWalk D (v₀ :: intern ++ [v₀]) :=
        isDirWalk_append_arc hcne (List.cons_ne_nil v₀ []) hw trivial (by simpa using hadj)
      have hval : IsValidEar D {v₀} ∅ e₀ := by
        refine ⟨Finset.mem_singleton_self v₀, Finset.mem_singleton_self v₀, hnd.2,
          fun x hx hmem => hnd.1 ((Finset.mem_singleton.mp hmem) ▸ hx), fun a ha => ?_⟩
        exact ⟨(consecutiveArcs_mem_iff_walk.mpr hwalk_full) a ha, Finset.notMem_empty a⟩
      refine ⟨v₀, e₀ :: ears, hval, ?_⟩
      have hW_eq : ({v₀} ∪ e₀.intern.toFinset : Finset V) = (v₀ :: intern).toFinset := by
        ext x; simp [e₀]
      have hE_eq : (∅ ∪ e₀.arcs.toFinset : Finset (V × V)) =
          (consecutiveArcs ((v₀ :: intern) ++ [(v₀ :: intern).head hcne])).toFinset := by
        simp [DirEar.arcs, e₀]
      rwa [hW_eq, hE_eq]

lemma consecutiveArcs_map_fst :
    ∀ (s : V) (intern : List V) (t : V),
      (consecutiveArcs (s :: intern ++ [t])).map Prod.fst = s :: intern
  | s, [], t => rfl
  | s, x :: r, t => by
    change (s, x).1 :: (consecutiveArcs (x :: r ++ [t])).map Prod.fst = s :: x :: r
    rw [consecutiveArcs_map_fst x r t]

lemma consecutiveArcs_map_snd :
    ∀ (s : V) (intern : List V) (t : V),
      (consecutiveArcs (s :: intern ++ [t])).map Prod.snd = intern ++ [t]
  | s, [], t => rfl
  | s, x :: r, t => by
    change (s, x).2 :: (consecutiveArcs (x :: r ++ [t])).map Prod.snd = x :: (r ++ [t])
    rw [consecutiveArcs_map_snd x r t]

lemma validEar_arcs_nodup [DecidableEq V] {D : Digraph V} {W : Finset V} {E : Finset (V × V)}
    {e : DirEar V} (hval : IsValidEar D W E e) : e.arcs.Nodup := by
  have hs : e.src ∉ e.intern := fun h => hval.2.2.2.1 e.src h hval.1
  have hnd : (e.src :: e.intern).Nodup := List.nodup_cons.mpr ⟨hs, hval.2.2.1⟩
  rw [← consecutiveArcs_map_fst e.src e.intern e.tgt] at hnd
  exact List.Nodup.of_map Prod.fst hnd

lemma validEar_unique_out_arc [DecidableEq V] {D : Digraph V} {W : Finset V} {E : Finset (V × V)}
    {e : DirEar V} (hval : IsValidEar D W E e) {x : V} (hx : x ∈ e.intern) :
    ∃! y : V, (x, y) ∈ e.arcs := by
  have hs : e.src ∉ e.intern := fun h => hval.2.2.2.1 e.src h hval.1
  have hfst : e.arcs.map Prod.fst = e.src :: e.intern :=
    consecutiveArcs_map_fst e.src e.intern e.tgt
  have hx_mem : x ∈ e.arcs.map Prod.fst := by rw [hfst]; exact List.mem_cons_of_mem _ hx
  obtain ⟨⟨a, y⟩, hay, ha⟩ := List.mem_map.mp hx_mem
  dsimp only at ha
  rw [ha] at hay
  refine ⟨y, hay, fun y' hy' => ?_⟩
  have hnd_fst : (e.arcs.map Prod.fst).Nodup := by
    rw [hfst]; exact List.nodup_cons.mpr ⟨hs, hval.2.2.1⟩
  have hinj := List.nodup_map_iff_inj_on (validEar_arcs_nodup hval) |>.mp hnd_fst
  have heq : (x, y') = (x, y) := hinj (x, y') hy' (x, y) hay rfl
  exact (Prod.mk.inj heq).2

lemma validEar_unique_in_arc [DecidableEq V] {D : Digraph V} {W : Finset V} {E : Finset (V × V)}
    {e : DirEar V} (hval : IsValidEar D W E e) {x : V} (hx : x ∈ e.intern) :
    ∃! w : V, (w, x) ∈ e.arcs := by
  have ht : e.tgt ∉ e.intern := fun h => hval.2.2.2.1 e.tgt h hval.2.1
  have hsnd : e.arcs.map Prod.snd = e.intern ++ [e.tgt] :=
    consecutiveArcs_map_snd e.src e.intern e.tgt
  have hx_mem : x ∈ e.arcs.map Prod.snd := by rw [hsnd]; exact List.mem_append_left _ hx
  obtain ⟨⟨w, b⟩, hwb, hb⟩ := List.mem_map.mp hx_mem
  dsimp only at hb
  rw [hb] at hwb
  refine ⟨w, hwb, fun w' hw' => ?_⟩
  have hnd_snd : (e.arcs.map Prod.snd).Nodup := by
    rw [hsnd]
    rw [List.nodup_append]
    exact ⟨hval.2.2.1, List.nodup_singleton _, fun a ha b hb hab =>
      ht (by rw [← List.mem_singleton.mp hb, ← hab]; exact ha)⟩
  have hinj := List.nodup_map_iff_inj_on (validEar_arcs_nodup hval) |>.mp hnd_snd
  have heq : (w', x) = (w, x) := hinj (w', x) hw' (w, x) hwb rfl
  exact (Prod.mk.inj heq).1

/-- A digraph `D` is minimally strongly connected if it is strongly connected and deleting any
single arc destroys strong connectivity. -/
def IsMinimallyStronglyConnected (D : Digraph V) : Prop :=
  D.IsStronglyConnected ∧ ∀ u v : V, D.adj u v → ¬ (deleteArc D u v).IsStronglyConnected

/-- Every spanning proper-ear sequence of a minimally strongly connected digraph uses ALL arcs of
`D` (no redundant chords exist). -/
lemma minimallyStronglyConnected_proper_ear_full [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmin : IsMinimallyStronglyConnected D) (v₀ : V) :
    ∃ ears : List (DirEar V),
      ValidEarSeq D {v₀} ∅ ears Finset.univ (arcFinset D) ∧
      ∀ e ∈ ears, e.intern ≠ [] := by
  obtain ⟨ears, Ef, hseq, hprop, hsub⟩ := stronglyConnected_exists_proper_ear_spanning hmin.1 v₀
  have hEq : Ef = arcFinset D := by
    apply Finset.Subset.antisymm hsub
    intro ⟨u, v⟩ huv
    by_contra hnot
    have hadj : D.adj u v := (Finset.mem_filter.mp huv).2
    apply hmin.2 u v hadj
    intro a b
    have hreach := validEarSeq_stronglyConnected hseq (fun x hx y hy => by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact Relation.ReflTransGen.refl) a (Finset.mem_univ a) b (Finset.mem_univ b)
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head p q hpq _ ih =>
      refine Relation.ReflTransGen.head ⟨hpq.1, fun hpair => ?_⟩ ih
      rcases hpair with ⟨rfl, rfl⟩
      exact hnot hpq.2
  exact ⟨ears, hEq ▸ hseq, hprop⟩

/-- **Minimal Strongly Connected Digraph Last-Ear Removal Theorem (Dirac / Lovász):**
In any minimally strongly connected finite digraph with `|V| ≥ 2`, there exists a proper directed
ear `e` (`e.intern ≠ []`) such that:
1. Removing `e.intern` leaves a nonempty strongly connected induced subdigraph `D[W_prev]`;
2. `D[W_prev]` is itself minimally strongly connected;
3. Every internal vertex `x ∈ e.intern` has `inDeg D x = 1` and `outDeg D x = 1`;
4. `(arcFinset D).card = (arcFinset (D.induce W_prev)).card + e.intern.length + 1`. -/
theorem minimallyStronglyConnected_remove_last_ear [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmin : IsMinimallyStronglyConnected D) (hcard : 2 ≤ Fintype.card V) :
    ∃ (W_prev : Finset V) (e : DirEar V),
      W_prev.Nonempty ∧
      e.intern ≠ [] ∧
      e.intern.Nodup ∧
      Disjoint W_prev e.intern.toFinset ∧
      W_prev ∪ e.intern.toFinset = Finset.univ ∧
      IsMinimallyStronglyConnected (D.induce W_prev) ∧
      (∀ x ∈ e.intern, inDeg D x = 1 ∧ outDeg D x = 1) ∧
      (arcFinset D).card = (arcFinset (D.induce W_prev)).card + e.intern.length + 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  obtain ⟨ears, hseq, hprop⟩ := minimallyStronglyConnected_proper_ear_full hmin v₀
  have hears_ne : ears ≠ [] := by
    intro h
    subst h
    have h1 : ({v₀} : Finset V).card = Fintype.card V := by
      rw [hseq.1, Finset.card_univ]
    rw [Finset.card_singleton] at h1
    omega
  obtain ⟨pre, e, rfl⟩ : ∃ pre e, ears = pre ++ [e] :=
    ⟨ears.dropLast, ears.getLast hears_ne, (List.dropLast_append_getLast hears_ne).symm⟩
  obtain ⟨Wp, Ep, hpre, hval, hW_eq, hE_eq⟩ := validEarSeq_split_last hseq
  have hine : e.intern ≠ [] := hprop e (by simp)
  have hWp_ne : Wp.Nonempty := ⟨e.src, hval.1⟩
  have hdisj : Disjoint Wp e.intern.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxW hxi
    exact hval.2.2.2.1 x (List.mem_toFinset.mp hxi) hxW
  have hEp_ends : ∀ a ∈ Ep, D.adj a.1 a.2 ∧ a.1 ∈ Wp ∧ a.2 ∈ Wp :=
    validEarSeq_endpoints_in_W hpre (fun _ h => (Finset.notMem_empty _ h).elim)
  have hEp_eq_ind : ∀ u ∈ Wp, ∀ v ∈ Wp, D.adj u v ↔ (u, v) ∈ Ep := by
    intro u hu v hv
    constructor
    · intro huv
      have hmem : (u, v) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      rw [hE_eq, Finset.mem_union] at hmem
      rcases hmem with h | h
      · exact h
      · exfalso
        have ha : (u, v) ∈ e.arcs := List.mem_toFinset.mp h
        -- Every arc of a proper ear has at least one endpoint in `e.intern`, disjoint from `Wp`.
        have hcons : ∀ (s : V) (l : List V) (t : V),
            l ≠ [] → (∀ z ∈ l, z ∉ Wp) →
            ∀ b ∈ consecutiveArcs (s :: l ++ [t]), b.1 ∉ Wp ∨ b.2 ∉ Wp := by
          intro s l t hl hlout
          induction l generalizing s with
          | nil => exact (hl rfl).elim
          | cons c cs ihc =>
            intro b hb
            cases cs with
            | nil =>
              simp only [List.cons_append, List.nil_append, consecutiveArcs,
                List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact Or.inr (hlout c (List.mem_cons_self ..))
              · exact Or.inl (hlout c (List.mem_cons_self ..))
            | cons d ds =>
              change b ∈ (s, c) :: consecutiveArcs (c :: (d :: ds) ++ [t]) at hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact Or.inr (hlout c (List.mem_cons_self ..))
              · exact ihc c (List.cons_ne_nil d ds)
                  (fun z hz => hlout z (List.mem_cons_of_mem _ hz)) b hb'
        rcases hcons e.src e.intern e.tgt hine hval.2.2.2.1 (u, v) ha with h1 | h2
        · exact h1 hu
        · exact h2 hv
    · intro h; exact (hEp_ends _ h).1
  have hWp_sc : (D.induce Wp).IsStronglyConnected := by
    intro x y
    have hreach := validEarSeq_stronglyConnected hpre (fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
      exact Relation.ReflTransGen.refl) x.1 x.2 y.1 y.2
    have hlift : ∀ a b : V, (arcSubdigraph D Ep).Reaches a b →
        ∀ (ha : a ∈ Wp) (hb : b ∈ Wp), (D.induce Wp).Reaches ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha hb; exact Relation.ReflTransGen.refl
      | @head p q hpq _ ih =>
        intro hp hb
        have hq : q ∈ Wp := (hEp_ends _ hpq.2).2.2
        exact Relation.ReflTransGen.head (show (D.induce Wp).adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq.1)
          (ih hq hb)
    exact hlift x.1 y.1 hreach x.2 y.2
  have hWp_min : IsMinimallyStronglyConnected (D.induce Wp) := by
    refine ⟨hWp_sc, fun x y hxy hsc_del => ?_⟩
    apply hmin.2 x.1 y.1 hxy
    have hlift_del : ∀ p q : {v : V // v ∈ Wp},
        (deleteArc (D.induce Wp) x y).Reaches p q → (deleteArc D x.1 y.1).Reaches p.1 q.1 := by
      intro p q hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a b hab _ ih =>
        refine Relation.ReflTransGen.head ⟨hab.1, fun hpair => hab.2 ?_⟩ ih
        exact ⟨Subtype.ext hpair.1, Subtype.ext hpair.2⟩
    have hsub_reach : ∀ a ∈ Wp, ∀ b ∈ Wp, (deleteArc D x.1 y.1).Reaches a b := fun a ha b hb =>
      hlift_del ⟨a, ha⟩ ⟨b, hb⟩ (hsc_del ⟨a, ha⟩ ⟨b, hb⟩)
    have hear_del : ∀ a ∈ e.arcs, (deleteArc D x.1 y.1).adj a.1 a.2 := by
      intro a ha
      refine ⟨(hval.2.2.2.2 a ha).1, fun hpair => ?_⟩
      have hmemEp : a ∈ Ep := by
        rcases a with ⟨u, v⟩
        rcases hpair with ⟨rfl, rfl⟩
        exact (hEp_eq_ind x.1 x.2 y.1 y.2).mp hxy
      exact (hval.2.2.2.2 a ha).2 hmemEp
    have hear_walk : IsDirWalk (deleteArc D x.1 y.1) (e.src :: e.intern ++ [e.tgt]) :=
      consecutiveArcs_mem_iff_walk.mp hear_del
    have hne_l : e.src :: e.intern ++ [e.tgt] ≠ [] := by simp
    intro u v
    have htoW : ∀ z : V, ∃ w ∈ Wp, (deleteArc D x.1 y.1).Reaches z w := by
      intro z
      have hz : z ∈ Wp ∪ e.intern.toFinset := hW_eq ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hz with hzW | hzi
      · exact ⟨z, hzW, Relation.ReflTransGen.refl⟩
      · refine ⟨e.tgt, hval.2.1, ?_⟩
        have hmem : z ∈ e.src :: e.intern ++ [e.tgt] :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_toFinset.mp hzi))
        have hlast : (e.src :: e.intern ++ [e.tgt]).getLast hne_l = e.tgt := by simp
        exact hlast ▸ isDirWalk_reaches_getLast hne_l hear_walk z hmem
    have hfromW : ∀ z : V, ∃ w ∈ Wp, (deleteArc D x.1 y.1).Reaches w z := by
      intro z
      have hz : z ∈ Wp ∪ e.intern.toFinset := hW_eq ▸ Finset.mem_univ z
      rcases Finset.mem_union.mp hz with hzW | hzi
      · exact ⟨z, hzW, Relation.ReflTransGen.refl⟩
      · refine ⟨e.src, hval.1, ?_⟩
        have hmem : z ∈ e.src :: e.intern ++ [e.tgt] :=
          List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_toFinset.mp hzi))
        exact isDirWalk_reaches_of_mem hne_l hear_walk z hmem
    obtain ⟨w₁, hw₁, huw₁⟩ := htoW u
    obtain ⟨w₂, hw₂, hw₂v⟩ := hfromW v
    exact huw₁.trans ((hsub_reach w₁ hw₁ w₂ hw₂).trans hw₂v)
  have hdeg_one : ∀ x ∈ e.intern, inDeg D x = 1 ∧ outDeg D x = 1 := by
    intro x hx
    have hx_notW : x ∉ Wp := hval.2.2.2.1 x hx
    constructor
    · obtain ⟨w, hwx, huniq⟩ := validEar_unique_in_arc hval hx
      have hset : (Finset.univ.filter fun u => D.adj u x) = {w} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hux
          have hmem : (u, x) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩
          rw [hE_eq, Finset.mem_union] at hmem
          rcases hmem with hEp | hea
          · exact (hx_notW (hEp_ends _ hEp).2.2).elim
          · exact huniq u (List.mem_toFinset.mp hea)
        · intro hu; rw [hu]
          exact (hval.2.2.2.2 (w, x) hwx).1
      rw [inDeg, hset, Finset.card_singleton]
    · obtain ⟨y, hxy, huniq⟩ := validEar_unique_out_arc hval hx
      have hset : (Finset.univ.filter fun u => D.adj x u) = {y} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hxu
          have hmem : (x, u) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩
          rw [hE_eq, Finset.mem_union] at hmem
          rcases hmem with hEp | hea
          · exact (hx_notW (hEp_ends _ hEp).2.1).elim
          · exact huniq u (List.mem_toFinset.mp hea)
        · intro hu; rw [hu]
          exact (hval.2.2.2.2 (x, y) hxy).1
      rw [outDeg, hset, Finset.card_singleton]
  have harc_card : (arcFinset D).card = (arcFinset (D.induce Wp)).card + e.intern.length + 1 := by
    have hdisjE : Disjoint Ep e.arcs.toFinset := by
      rw [Finset.disjoint_right]
      intro a ha
      exact (hval.2.2.2.2 a (List.mem_toFinset.mp ha)).2
    have hEp_card : Ep.card = (arcFinset (D.induce Wp)).card := by
      refine Finset.card_bij (fun a ha => (⟨a.1, (hEp_ends a ha).2.1⟩, ⟨a.2, (hEp_ends a ha).2.2⟩))
        (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hEp_ends a ha).1⟩)
        (fun a₁ _ a₂ _ h => Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
          (congrArg Subtype.val (congrArg Prod.snd h)))
        (fun ⟨u, v⟩ huv => ⟨(u.1, v.1), (hEp_eq_ind u.1 u.2 v.1 v.2).mp (Finset.mem_filter.mp huv).2, rfl⟩)
    rw [hE_eq, Finset.card_union_of_disjoint hdisjE, hEp_card,
      List.toFinset_card_of_nodup (validEar_arcs_nodup hval), ear_arcs_length]
    omega
  exact ⟨Wp, e, hWp_ne, hine, hval.2.2.1, hdisj, hW_eq.symm, hWp_min, hdeg_one, harc_card⟩

/-- **Dirac–Lovász `(1, 1)`-Degree Vertex Existence Theorem:**
Every minimally strongly connected finite digraph with `|V| ≥ 2` contains a vertex of in-degree `1`
and out-degree `1`. -/
theorem minimallyStronglyConnected_exists_deg_one_one [Fintype V] [DecidableEq V]
    {D : Digraph V} (hmin : IsMinimallyStronglyConnected D) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, inDeg D v = 1 ∧ outDeg D v = 1 := by
  obtain ⟨_, e, _, hine, _, _, _, _, hdeg, _⟩ :=
    minimallyStronglyConnected_remove_last_ear hmin hcard
  exact ⟨e.intern.head hine, hdeg _ (List.head_mem hine)⟩

/-- **Sharp `2|V| - 2` Arc Bound for Minimally Strongly Connected Digraphs:**
Every minimally strongly connected finite digraph with `|V| ≥ 2` has at most `2 |V| - 2` arcs. -/
theorem minimallyStronglyConnected_arc_card_le :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
      Fintype.card V = n → 2 ≤ n → IsMinimallyStronglyConnected D →
      (arcFinset D).card ≤ 2 * n - 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ D hcard h2 hmin
    obtain ⟨Wp, e, hWp_ne, hine, hind, hdisj, hunion, hWp_min, _, harc_card⟩ :=
      minimallyStronglyConnected_remove_last_ear hmin (hcard ▸ h2)
    have hV_split : Wp.card + e.intern.length = n := by
      have h1 : (Wp ∪ e.intern.toFinset).card = Fintype.card V := by
        rw [hunion, Finset.card_univ]
      rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hind, hcard] at h1
      exact h1
    have hlen_pos : 1 ≤ e.intern.length := List.length_pos_iff.mpr hine
    by_cases hWp1 : Wp.card = 1
    · have hEp0 : (arcFinset (D.induce Wp)).card = 0 := by
        rw [arcFinset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ _ hxy
        have hsub : Subsingleton {v : V // v ∈ Wp} :=
          Fintype.card_le_one_iff_subsingleton.mp (by simpa [Fintype.card_coe] using hWp1.le)
        have : x = y := Subsingleton.elim x y
        subst this
        exact (D.induce Wp).loopless x hxy
      omega
    · have hWp_ge2 : 2 ≤ Wp.card := by
        have := hWp_ne.card_pos
        omega
      have hWp_lt : Wp.card < n := by omega
      have hsub := ih Wp.card hWp_lt (D.induce Wp) (Fintype.card_coe Wp) hWp_ge2 hWp_min
      omega

end DirectedEarDecomposition

/-! ## Section 2: Capacitated Max-Flow Min-Cut, Flow Path-Decomposition & Directed Menger's Theorems -/

section MaxFlowAndMenger

open DATG.Core.CutFlow

section MultiDigraphFlows

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Integral `s → t` flow on a capacitated `CutFlow.MultiDigraph`. -/
def IsSTFlow (D : MultiDigraph V A) (cap : A → ℕ) (s t : V) (f : A → ℕ) : Prop :=
  (∀ a : A, f a ≤ cap a) ∧
  ∀ v : V, v ≠ s → v ≠ t → CutFlow.div D (fun a => (f a : ℤ)) v = 0

/-- Net value of an integral flow leaving `s`. -/
def flowVal (D : MultiDigraph V A) (s : V) (f : A → ℕ) : ℤ :=
  CutFlow.div D (fun a => (f a : ℤ)) s

omit [Fintype V] [DecidableEq A] in
lemma isSTFlow_zero (D : MultiDigraph V A) (cap : A → ℕ) (s t : V) :
    IsSTFlow D cap s t (fun _ => 0) :=
  ⟨fun _ => Nat.zero_le _, fun _ _ _ => by simp [CutFlow.div]⟩

omit [Fintype V] [DecidableEq A] in
lemma flowVal_zero (D : MultiDigraph V A) (s : V) : flowVal D s (fun _ => 0) = 0 := by
  simp [flowVal, CutFlow.div]

omit [Fintype V] in
/-- Exact flow–cut identity via `DATG.Core.CutFlow.sum_div_eq_sub`: for every `s–t` cut `S`,
`flowVal D s f = f(δ⁺(S)) - f(δ⁻(S))`. -/
theorem stFlow_val_eq_cut_sub {D : MultiDigraph V A} {cap : A → ℕ} {s t : V} {f : A → ℕ}
    (hf : IsSTFlow D cap s t f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    flowVal D s f =
      (∑ a ∈ CutFlow.outArcs D S, (f a : ℤ)) - (∑ a ∈ CutFlow.inArcs D S, (f a : ℤ)) := by
  rw [← CutFlow.sum_div_eq_sub D (fun a => (f a : ℤ)) S]
  symm
  rw [Finset.sum_eq_single s]
  · rfl
  · intro v hv hvs
    have hvt : v ≠ t := fun h => ht (h ▸ hv)
    exact hf.2 v hvs hvt
  · intro hs'; exact (hs' hs).elim

omit [Fintype V] in
/-- **Weak Flow–Cut Duality:** every integral `s–t` flow has value at most every `s–t` cut capacity. -/
theorem stFlow_le_cutCap {D : MultiDigraph V A} {cap : A → ℕ} {s t : V} {f : A → ℕ}
    (hf : IsSTFlow D cap s t f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    flowVal D s f ≤ (CutFlow.cutCap D cap S : ℤ) := by
  rw [stFlow_val_eq_cut_sub hf hs ht]
  have h1 : ∑ a ∈ CutFlow.outArcs D S, (f a : ℤ) ≤ ∑ a ∈ CutFlow.outArcs D S, (cap a : ℤ) :=
    Finset.sum_le_sum fun a _ => Int.ofNat_le.mpr (hf.1 a)
  have h2 : (0 : ℤ) ≤ ∑ a ∈ CutFlow.inArcs D S, (f a : ℤ) :=
    Finset.sum_nonneg fun a _ => Int.natCast_nonneg _
  have hcast : (CutFlow.cutCap D cap S : ℤ) = ∑ a ∈ CutFlow.outArcs D S, (cap a : ℤ) := by
    simp [CutFlow.cutCap, CutFlow.dicut]
  linarith

private lemma isDirWalk_getElem_adj {W : Type*} {H : Digraph W} :
    ∀ {p : List W} (_ : IsDirWalk H p) (i : ℕ) (hi : i + 1 < p.length),
      H.adj p[i] p[i + 1]
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | _ :: y :: r, hw, 0, _ => hw.1
  | _ :: y :: r, hw, i + 1, hi =>
    isDirWalk_getElem_adj hw.2 i (by simp only [List.length_cons] at hi ⊢; omega)

/-- **Ford–Fulkerson Augmenting-Path / Min-Cut Dichotomy:**
For any integral `s–t` flow `f` (`s ≠ t`), either `f` saturates an `s–t` dicut `S`, or there
exists an integral `s–t` flow `f'` with `flowVal D s f' = flowVal D s f + 1`. -/
lemma ford_fulkerson_step (D : MultiDigraph V A) (cap : A → ℕ) {s t : V} (hst : s ≠ t)
    {f : A → ℕ} (hf : IsSTFlow D cap s t f) :
    (∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ flowVal D s f = (CutFlow.cutCap D cap S : ℤ)) ∨
    (∃ f' : A → ℕ, IsSTFlow D cap s t f' ∧ flowVal D s f' = flowVal D s f + 1) := by
  let resG : Digraph V :=
    { adj := fun u v =>
        (∃ a : A, D.src a = u ∧ D.tgt a = v ∧ f a < cap a) ∨
        (∃ a : A, D.src a = v ∧ D.tgt a = u ∧ 0 < f a)
      loopless := fun v h => by
        rcases h with ⟨a, h1, h2, _⟩ | ⟨a, h1, h2, _⟩
        · exact D.loopless a (h1.trans h2.symm)
        · exact D.loopless a (h1.trans h2.symm) }
  let S : Finset V := Finset.univ.filter fun v => resG.Reaches s v
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
  by_cases htS : t ∈ S
  · right
    have hreach : resG.Reaches s t := (Finset.mem_filter.mp htS).2
    obtain ⟨p, hp, hnd, hwalk, hhead, hlast⟩ := reaches_iff_exists_dirPath.mp hreach
    have hplen : 2 ≤ p.length := by
      cases p with
      | nil => exact (hp rfl).elim
      | cons x r =>
        cases r with
        | nil =>
          simp only [List.head_cons] at hhead
          simp only [List.getLast_singleton] at hlast
          exact (hst (hhead.symm.trans hlast)).elim
        | cons y rest => simp
    let m : ℕ := p.length - 1
    have hm_pos : 1 ≤ m := by omega
    have hstep_ex : ∀ i : Fin m,
        ∃ (e : A) (fwd : Bool),
          if fwd then D.src e = p[i.1]'(by omega) ∧ D.tgt e = p[i.1 + 1]'(by omega) ∧ f e < cap e
          else D.src e = p[i.1 + 1]'(by omega) ∧ D.tgt e = p[i.1]'(by omega) ∧ 0 < f e := by
      intro i
      have hadj := isDirWalk_getElem_adj hwalk i.1 (by omega)
      rcases hadj with ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
      · exact ⟨e, true, by simp [h1, h2, h3]⟩
      · exact ⟨e, false, by simp [h1, h2, h3]⟩
    choose ae fwd hstep using hstep_ex
    have hae_inj : Function.Injective ae := by
      have hpi_ends : ∀ k : Fin m,
          (D.src (ae k) = p[k.1]'(by omega) ∧ D.tgt (ae k) = p[k.1 + 1]'(by omega)) ∨
          (D.src (ae k) = p[k.1 + 1]'(by omega) ∧ D.tgt (ae k) = p[k.1]'(by omega)) := by
        intro k
        have hk := hstep k
        cases hf_k : fwd k <;> simp only [hf_k, Bool.false_eq_true, ↓reduceIte] at hk
        · exact Or.inr ⟨hk.1, hk.2.1⟩
        · exact Or.inl ⟨hk.1, hk.2.1⟩
      have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
      have hlt_ne : ∀ i j : Fin m, i.1 < j.1 → ae i ≠ ae j := by
        intro i j hlt hij
        have h1 := hpi_ends i
        have h2 := hpi_ends j
        rw [hij] at h1
        have hmem_i : p[i.1]'(by omega) = p[j.1]'(by omega) ∨
            p[i.1]'(by omega) = p[j.1 + 1]'(by omega) := by
          rcases h1 with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases h2 with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
          · exact Or.inl (hs1.symm.trans hs2)
          · exact Or.inr (hs1.symm.trans hs2)
          · exact Or.inr (ht1.symm.trans ht2)
          · exact Or.inl (ht1.symm.trans ht2)
        rcases hmem_i with heq | heq
        · have := congrArg Fin.val (hnd_inj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) heq)
          dsimp at this; omega
        · have := congrArg Fin.val (hnd_inj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1 + 1, by omega⟩) heq)
          dsimp at this; omega
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hlt_ne i j hlt hij
      · exact hlt_ne j i hgt hij.symm
    let f' : A → ℕ := fun e =>
      if h : ∃ i : Fin m, ae i = e then
        if fwd h.choose then f e + 1 else f e - 1
      else f e
    have hf'_cap : ∀ e : A, f' e ≤ cap e := by
      intro e
      dsimp only [f']
      split_ifs with h hfwd
      · have hi := hstep h.choose
        rw [h.choose_spec] at hi
        simp only [hfwd, ↓reduceIte] at hi
        omega
      · exact le_trans (Nat.sub_le _ _) (hf.1 e)
      · exact hf.1 e
    let delta : A → ℤ := fun e =>
      ∑ i : Fin m, if e = ae i then (if fwd i then (1 : ℤ) else -1) else 0
    have hf'_cast : ∀ e : A, (f' e : ℤ) = (f e : ℤ) + delta e := by
      intro e
      by_cases h : ∃ i : Fin m, ae i = e
      · obtain ⟨i₀, hi₀⟩ := h
        have hex_e : ∃ i : Fin m, ae i = e := ⟨i₀, hi₀⟩
        have hch : hex_e.choose = i₀ := hae_inj (hex_e.choose_spec.trans hi₀.symm)
        have hdelta : delta e = if fwd i₀ then (1 : ℤ) else -1 := by
          dsimp only [delta]
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hji
            have : e ≠ ae j := fun heq => hji (hae_inj (hi₀.trans heq)).symm
            simp [this]
          · intro hi; exact (hi (Finset.mem_univ i₀)).elim
        rw [hdelta]
        have hf'_eq : f' e = if fwd i₀ then f e + 1 else f e - 1 := by
          simp only [f', hex_e, ↓reduceDIte, hch]
        rw [hf'_eq]
        cases hfw : fwd i₀
        · have hi := hstep i₀
          rw [hi₀] at hi
          simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          have hpos : 1 ≤ f e := hi.2.2
          omega
        · simp
      · have hdelta : delta e = 0 := by
          dsimp only [delta]
          refine Finset.sum_eq_zero fun i _ => ?_
          have : e ≠ ae i := fun heq => h ⟨i, heq.symm⟩
          simp [this]
        simp [f', h, hdelta]
    have hdiv_step : ∀ (i : Fin m) (v : V),
        CutFlow.div D (fun e => if e = ae i then (if fwd i then (1 : ℤ) else -1) else 0) v =
          (if p[i.1]'(by omega) = v then (1 : ℤ) else 0) -
          (if p[i.1 + 1]'(by omega) = v then (1 : ℤ) else 0) := by
      intro i v
      rw [CutFlow.div_single]
      have hi := hstep i
      cases hfw : fwd i
      · simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        rw [hi.1, hi.2.1]
        by_cases h1 : p[i.1]'(by omega) = v <;> by_cases h2 : p[i.1 + 1]'(by omega) = v <;>
          simp [h1, h2]
      · simp only [hfw, ↓reduceIte] at hi ⊢
        rw [hi.1, hi.2.1]
    have hdiv' : ∀ v : V,
        CutFlow.div D (fun e => (f' e : ℤ)) v =
          CutFlow.div D (fun e => (f e : ℤ)) v +
            (if s = v then (1 : ℤ) else 0) - (if t = v then (1 : ℤ) else 0) := by
      intro v
      have heq_fn : (fun e => (f' e : ℤ)) = fun e => (f e : ℤ) + delta e := funext hf'_cast
      rw [heq_fn, CutFlow.div_add]
      have hdiv_delta : CutFlow.div D delta v =
          (if s = v then (1 : ℤ) else 0) - (if t = v then (1 : ℤ) else 0) := by
        dsimp only [delta]
        rw [CutFlow.div_sum]
        have hsum_step : ∑ i : Fin m,
            CutFlow.div D (fun e => if e = ae i then (if fwd i then (1 : ℤ) else -1) else 0) v =
            ∑ i : Fin m, ((if p[i.1]'(by omega) = v then (1 : ℤ) else 0) -
              (if p[i.1 + 1]'(by omega) = v then (1 : ℤ) else 0)) :=
          Finset.sum_congr rfl fun i _ => hdiv_step i v
        rw [hsum_step]
        let g : Fin (m + 1) → ℤ := fun j => if p[j.1]'(by omega) = v then 1 else 0
        have htele : ∑ i : Fin m, (g i.castSucc - g i.succ) = g 0 - g (Fin.last m) := by
          rw [Finset.sum_sub_distrib]
          have h1 : ∑ i : Fin m, g i.castSucc + g (Fin.last m) = ∑ j : Fin (m + 1), g j :=
            (Fin.sum_univ_castSucc g).symm
          have h2 : g 0 + ∑ i : Fin m, g i.succ = ∑ j : Fin (m + 1), g j :=
            (Fin.sum_univ_succ g).symm
          linarith
        have hg0 : g 0 = if s = v then 1 else 0 := by
          dsimp only [g]
          have h0 : p[0]'(by omega) = s := by
            rw [← List.head_eq_getElem hp, hhead]
          simp [h0]
        have hgm : g (Fin.last m) = if t = v then 1 else 0 := by
          dsimp only [g]
          have hm_eq : p[m]'(by omega) = t := by
            rw [← List.getLast_eq_getElem hp, hlast]
          simp [hm_eq]
        simpa [g, hg0, hgm] using htele
      rw [hdiv_delta]
      ring
    refine ⟨f', ⟨hf'_cap, fun v hvs hvt => ?_⟩, ?_⟩
    · rw [hdiv' v, hf.2 v hvs hvt]
      simp [Ne.symm hvs, Ne.symm hvt]
    · simp only [flowVal, hdiv' s, ↓reduceIte, hst.symm]
      ring
  · left
    refine ⟨S, hsS, htS, ?_⟩
    rw [stFlow_val_eq_cut_sub hf hsS htS]
    have hout : ∀ a ∈ CutFlow.outArcs D S, (f a : ℤ) = (cap a : ℤ) := by
      intro a ha
      rw [CutFlow.mem_outArcs] at ha
      have hle : f a ≤ cap a := hf.1 a
      have hge : cap a ≤ f a := by
        by_contra hlt
        have hstep : resG.adj (D.src a) (D.tgt a) := Or.inl ⟨a, rfl, rfl, Nat.lt_of_not_ge hlt⟩
        have hreach : resG.Reaches s (D.tgt a) :=
          (Finset.mem_filter.mp ha.1).2.trans (Relation.ReflTransGen.single hstep)
        exact ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
      exact Int.ofNat_inj.mpr (le_antisymm hle hge)
    have hin : ∀ a ∈ CutFlow.inArcs D S, (f a : ℤ) = 0 := by
      intro a ha
      rw [CutFlow.mem_inArcs] at ha
      by_contra hne
      have hpos : 0 < f a := Nat.pos_of_ne_zero (fun h0 => hne (by simp [h0]))
      have hstep : resG.adj (D.tgt a) (D.src a) := Or.inr ⟨a, rfl, rfl, hpos⟩
      have hreach : resG.Reaches s (D.src a) :=
        (Finset.mem_filter.mp ha.2).2.trans (Relation.ReflTransGen.single hstep)
      exact ha.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
    have hsum1 : ∑ a ∈ CutFlow.outArcs D S, (f a : ℤ) = (CutFlow.cutCap D cap S : ℤ) := by
      rw [Finset.sum_congr rfl hout]
      simp [CutFlow.cutCap, CutFlow.dicut]
    have hsum2 : ∑ a ∈ CutFlow.inArcs D S, (f a : ℤ) = 0 := Finset.sum_eq_zero hin
    rw [hsum1, hsum2, sub_zero]

/-- **Integral Max-Flow Min-Cut Theorem (Ford–Fulkerson over `DATG.Core.CutFlow.MultiDigraph`):**
For any finite capacitated `MultiDigraph` and distinct vertices `s ≠ t`, there exist an integral
`s–t` flow `f` and an `s–t` dicut `S` (`s ∈ S, t ∉ S`) attaining exact equality
`flowVal D s f = CutFlow.cutCap D cap S`. -/
theorem maxFlow_minCut_integral (D : MultiDigraph V A) (cap : A → ℕ) {s t : V} (hst : s ≠ t) :
    ∃ (f : A → ℕ) (S : Finset V),
      IsSTFlow D cap s t f ∧ s ∈ S ∧ t ∉ S ∧ flowVal D s f = (CutFlow.cutCap D cap S : ℤ) := by
  let M : ℕ := CutFlow.cutCap D cap {s}
  have hbound : ∀ f : A → ℕ, IsSTFlow D cap s t f → flowVal D s f ≤ (M : ℤ) := fun f hf =>
    stFlow_le_cutCap hf (Finset.mem_singleton_self s) (by simp [hst.symm])
  have hloop : ∀ (rem : ℕ) (f : A → ℕ),
      IsSTFlow D cap s t f → 0 ≤ flowVal D s f →
      M - (flowVal D s f).toNat = rem →
      ∃ (f' : A → ℕ) (S : Finset V),
        IsSTFlow D cap s t f' ∧ s ∈ S ∧ t ∉ S ∧ flowVal D s f' = (CutFlow.cutCap D cap S : ℤ) := by
    intro rem
    induction rem with
    | zero =>
      intro f hf hnn hrem
      have hle : flowVal D s f ≤ (M : ℤ) := hbound f hf
      have hcast : ((flowVal D s f).toNat : ℤ) = flowVal D s f := Int.toNat_of_nonneg hnn
      have heq : flowVal D s f = (M : ℤ) := by omega
      exact ⟨f, {s}, hf, Finset.mem_singleton_self s, by simp [hst.symm], heq⟩
    | succ r ih =>
      intro f hf hnn hrem
      rcases ford_fulkerson_step D cap hst hf with ⟨S, hsS, htS, heq⟩ | ⟨f', hf', hval'⟩
      · exact ⟨f, S, hf, hsS, htS, heq⟩
      · have hnn' : 0 ≤ flowVal D s f' := by linarith
        have hcast : ((flowVal D s f).toNat : ℤ) = flowVal D s f := Int.toNat_of_nonneg hnn
        have hcast' : ((flowVal D s f').toNat : ℤ) = flowVal D s f' := Int.toNat_of_nonneg hnn'
        have hrem' : M - (flowVal D s f').toNat = r := by omega
        exact ih f' hf' hnn' hrem'
  exact hloop M (fun _ => 0) (isSTFlow_zero D cap s t) (by simp [flowVal_zero])
    (by simp [flowVal_zero])

/-- Directed arc walk from `s` to `t` in a `MultiDigraph`. -/
def IsArcWalk (D : MultiDigraph V A) : V → V → List A → Prop
  | s, t, [] => s = t
  | s, t, a :: rest => D.src a = s ∧ IsArcWalk D (D.tgt a) t rest

/-- Simple directed `s → t` arc-path in a `MultiDigraph` (all visited vertices distinct). -/
def IsSimpleArcPath (D : MultiDigraph V A) (s t : V) (pa : List A) : Prop :=
  IsArcWalk D s t pa ∧ (s :: pa.map D.tgt).Nodup

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
lemma isSimpleArcPath_nodup {D : MultiDigraph V A} {s t : V} {pa : List A}
    (hp : IsSimpleArcPath D s t pa) : pa.Nodup :=
  List.Nodup.of_map D.tgt (List.nodup_cons.mp hp.2).2

omit [Fintype V] [DecidableEq A] in
lemma isArcWalk_crosses_cut {D : MultiDigraph V A} {S : Finset V} :
    ∀ {s t : V} {pa : List A}, IsArcWalk D s t pa → s ∈ S → t ∉ S →
      ∃ a ∈ pa, a ∈ CutFlow.outArcs D S
  | _, _, [], hst, hs, ht => (ht (hst ▸ hs)).elim
  | s, t, a :: rest, ⟨hsrc, hrest⟩, hs, ht => by
    by_cases htg : D.tgt a ∈ S
    · obtain ⟨b, hb, hbout⟩ := isArcWalk_crosses_cut hrest htg ht
      exact ⟨b, List.mem_cons_of_mem a hb, hbout⟩
    · exact ⟨a, List.mem_cons_self .., CutFlow.mem_outArcs.mpr ⟨hsrc.symm ▸ hs, htg⟩⟩

omit [Fintype V] in
lemma div_indicator_arcWalk {D : MultiDigraph V A} :
    ∀ {s t : V} {pa : List A}, IsArcWalk D s t pa → pa.Nodup →
      ∀ v : V, CutFlow.div D (fun e => if e ∈ pa then (1 : ℤ) else 0) v =
        (if s = v then (1 : ℤ) else 0) - (if t = v then (1 : ℤ) else 0)
  | s, t, [], hst, _, v => by
    subst hst
    simp [CutFlow.div]
  | s, t, a :: rest, ⟨hsrc, hrest⟩, hnd, v => by
    rw [List.nodup_cons] at hnd
    have hsplit : (fun e => if e ∈ a :: rest then (1 : ℤ) else 0) =
        fun e => (if e = a then (1 : ℤ) else 0) + (if e ∈ rest then (1 : ℤ) else 0) := by
      ext e
      by_cases hea : e = a
      · subst hea; simp [hnd.1]
      · simp [hea]
    rw [hsplit, CutFlow.div_add, CutFlow.div_single, div_indicator_arcWalk hrest hnd.2 v, hsrc]
    ring

omit [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] in
/-- Convert a simple vertex path in the positive-flow digraph into a simple arc-path in `D`. -/
private lemma vertexPath_to_simpleArcPath {D : MultiDigraph V A} {f : A → ℕ} :
    ∀ {vs : List V} (hvs : vs ≠ []),
      vs.Nodup →
      IsDirWalk ⟨fun u v => ∃ a : A, D.src a = u ∧ D.tgt a = v ∧ 0 < f a,
        fun _ ⟨a, h1, h2, _⟩ => D.loopless a (h1.trans h2.symm)⟩ vs →
      ∃ pa : List A,
        IsSimpleArcPath D (vs.head hvs) (vs.getLast hvs) pa ∧
        (∀ a ∈ pa, 0 < f a) ∧
        vs.head hvs :: pa.map D.tgt = vs
  | [], hvs, _, _ => (hvs rfl).elim
  | [x], _, _, _ => ⟨[], ⟨rfl, List.nodup_singleton x⟩, fun _ h => (List.not_mem_nil h).elim, rfl⟩
  | x :: y :: r, _, hnd, hw => by
    rw [List.nodup_cons] at hnd
    obtain ⟨a, hsrc, htgt, hpos⟩ := hw.1
    obtain ⟨pa, ⟨hwalk, _⟩, hpa_pos, hpa_vs⟩ :=
      vertexPath_to_simpleArcPath (List.cons_ne_nil y r) hnd.2 hw.2
    simp only [List.head_cons] at hwalk hpa_vs
    refine ⟨a :: pa, ⟨⟨hsrc, htgt.symm ▸ hwalk⟩, ?_⟩, ?_, ?_⟩
    · have hmap : x :: (a :: pa).map D.tgt = x :: y :: r := by
        simp [htgt, hpa_vs]
      simp only [List.head_cons]
      rw [hmap]
      exact List.nodup_cons.mpr hnd
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact hpos
      · exact hpa_pos e he'
    · simp [htgt, hpa_vs]

/-- **Integral Flow Path-Decomposition Theorem:**
Any integral `s–t` flow `f` with `flowVal D s f ≥ k` decomposes into at least `k` simple directed
`s → t` arc-paths whose arc usage is pointwise bounded by `f`. -/
theorem integral_flow_path_decomp (D : MultiDigraph V A) (cap : A → ℕ) {s t : V} :
    ∀ (k : ℕ) (f : A → ℕ),
      IsSTFlow D cap s t f → (k : ℤ) ≤ flowVal D s f →
      ∃ P : Fin k → List A,
        (∀ i : Fin k, IsSimpleArcPath D s t (P i)) ∧
        ∀ a : A, (∑ i : Fin k, if a ∈ P i then 1 else 0) ≤ f a := by
  intro k
  induction k with
  | zero =>
    intro f _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩
  | succ k ih =>
    intro f hf hval
    have hst : s ≠ t := by
      intro heq
      subst heq
      have h0 : flowVal D s f = 0 := by
        have hsum : ∑ v : V, CutFlow.div D (fun a => (f a : ℤ)) v = 0 :=
          CutFlow.sum_div_univ D (fun a => (f a : ℤ))
        rw [Finset.sum_eq_single s] at hsum
        · exact hsum
        · intro v _ hvs; exact hf.2 v hvs hvs
        · intro hs; exact (hs (Finset.mem_univ s)).elim
      omega
    let posG : Digraph V :=
      { adj := fun u v => ∃ a : A, D.src a = u ∧ D.tgt a = v ∧ 0 < f a
        loopless := fun v ⟨a, h1, h2, _⟩ => D.loopless a (h1.trans h2.symm) }
    let R : Finset V := Finset.univ.filter fun v => posG.Reaches s v
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
    have htR : t ∈ R := by
      by_contra hnt
      have heq := stFlow_val_eq_cut_sub hf hsR hnt
      have hout0 : ∑ a ∈ CutFlow.outArcs D R, (f a : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [CutFlow.mem_outArcs] at ha
        by_contra hne
        have hpos : 0 < f a := Nat.pos_of_ne_zero (fun h0 => hne (by simp [h0]))
        have hreach : posG.Reaches s (D.tgt a) :=
          (Finset.mem_filter.mp ha.1).2.trans (Relation.ReflTransGen.single ⟨a, rfl, rfl, hpos⟩)
        exact ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩)
      have hin_nn : (0 : ℤ) ≤ ∑ a ∈ CutFlow.inArcs D R, (f a : ℤ) :=
        Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
      omega
    have hreach : posG.Reaches s t := (Finset.mem_filter.mp htR).2
    obtain ⟨vs, hvs, hnd, hwalk, hhead, hlast⟩ := reaches_iff_exists_dirPath.mp hreach
    obtain ⟨pa, hpa_simple, hpa_pos, _⟩ := vertexPath_to_simpleArcPath hvs hnd hwalk
    rw [hhead, hlast] at hpa_simple
    let f' : A → ℕ := fun a => f a - if a ∈ pa then 1 else 0
    have hf'_cast : ∀ a : A, (f' a : ℤ) = (f a : ℤ) - (if a ∈ pa then (1 : ℤ) else 0) := by
      intro a
      dsimp only [f']
      by_cases ha : a ∈ pa
      · have hpos := hpa_pos a ha
        simp only [ha, ↓reduceIte]
        omega
      · simp [ha]
    have hdiv' : ∀ v : V, CutFlow.div D (fun a => (f' a : ℤ)) v =
        CutFlow.div D (fun a => (f a : ℤ)) v -
          ((if s = v then (1 : ℤ) else 0) - (if t = v then (1 : ℤ) else 0)) := by
      intro v
      have hfn : (fun a => (f' a : ℤ)) =
          fun a => (f a : ℤ) + -(if a ∈ pa then (1 : ℤ) else 0) :=
        funext fun a => by rw [hf'_cast a, sub_eq_add_neg]
      rw [hfn, CutFlow.div_add, CutFlow.div_neg,
        div_indicator_arcWalk hpa_simple.1 (isSimpleArcPath_nodup hpa_simple) v]
      ring
    have hf' : IsSTFlow D cap s t f' := by
      refine ⟨fun a => le_trans (Nat.sub_le _ _) (hf.1 a), fun v hvs hvt => ?_⟩
      rw [hdiv' v, hf.2 v hvs hvt]
      simp [Ne.symm hvs, Ne.symm hvt]
    have hval' : (k : ℤ) ≤ flowVal D s f' := by
      have : flowVal D s f' = flowVal D s f - 1 := by
        simp only [flowVal, hdiv' s, ↓reduceIte, hst.symm]
        ring
      omega
    obtain ⟨P', hP'_simple, hP'_cap⟩ := ih f' hf' hval'
    refine ⟨Fin.cases (motive := fun _ => List A) pa P', fun i => ?_, fun a => ?_⟩
    · refine Fin.cases hpa_simple hP'_simple i
    · rw [Fin.sum_univ_succ]
      have htail : (∑ j : Fin k, if a ∈ Fin.cases (motive := fun _ => List A) pa P' j.succ
          then 1 else 0) = ∑ j : Fin k, if a ∈ P' j then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases h : a ∈ P' j <;> simp [h]
      rw [htail]
      simp only [Fin.cases_zero]
      have hle := hP'_cap a
      dsimp only [f'] at hle
      by_cases ha : a ∈ pa
      · have hpos := hpa_pos a ha
        simp only [ha, ↓reduceIte] at hle ⊢
        omega
      · simp only [ha, ↓reduceIte, Nat.sub_zero] at hle ⊢
        omega

/-- Existence of a `cap`-respecting packing of `k` simple `s → t` directed arc-paths. -/
def HasCapArcPathPacking (D : MultiDigraph V A) (cap : A → ℕ) (s t : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List A,
    (∀ i : Fin k, IsSimpleArcPath D s t (P i)) ∧
    ∀ a : A, (∑ i : Fin k, if a ∈ P i then 1 else 0) ≤ cap a

/-- Maximum number of `cap`-respecting simple `s → t` arc-paths. -/
noncomputable def maxCapArcPaths (D : MultiDigraph V A) (cap : A → ℕ) (s t : V) : ℕ :=
  sSup {k : ℕ | HasCapArcPathPacking D cap s t k}

/-- Minimum `s–t` dicut capacity in a capacitated `MultiDigraph`. -/
noncomputable def minSTCutCap (D : MultiDigraph V A) (cap : A → ℕ) (s t : V) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ CutFlow.cutCap D cap S = c}

omit [Fintype V] in
lemma hasCapArcPathPacking_le_cutCap {D : MultiDigraph V A} {cap : A → ℕ} {s t : V} {k : ℕ}
    (hp : HasCapArcPathPacking D cap s t k) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    k ≤ CutFlow.cutCap D cap S := by
  rcases hp with ⟨P, hP, hcap⟩
  calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin k, ∑ a ∈ CutFlow.outArcs D S, if a ∈ P i then 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨a, haP, haS⟩ := isArcWalk_crosses_cut (hP i).1 hs ht
        calc (1 : ℕ) = if a ∈ P i then 1 else 0 := by simp [haP]
          _ ≤ ∑ b ∈ CutFlow.outArcs D S, if b ∈ P i then 1 else 0 :=
              Finset.single_le_sum (f := fun b => if b ∈ P i then 1 else 0)
                (fun _ _ => Nat.zero_le _) haS
    _ = ∑ a ∈ CutFlow.outArcs D S, ∑ i : Fin k, if a ∈ P i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ CutFlow.outArcs D S, cap a := Finset.sum_le_sum fun a _ => hcap a

/-- **Capacitated Arc-Disjoint Directed Menger's Theorem (`CutFlow.MultiDigraph`):**
For any distinct vertices `s ≠ t` in a finite capacitated directed multigraph, `k` capacity-respecting
simple `s → t` directed paths exist if and only if every `s–t` dicut has capacity at least `k`, and
the maximum number of paths equals the minimum `s–t` dicut capacity. -/
theorem directed_menger_arc_cap (D : MultiDigraph V A) (cap : A → ℕ) {s t : V} (hst : s ≠ t) :
    (∀ k : ℕ, HasCapArcPathPacking D cap s t k ↔
      ∀ S : Finset V, s ∈ S → t ∉ S → k ≤ CutFlow.cutCap D cap S) ∧
    maxCapArcPaths D cap s t = minSTCutCap D cap s t := by
  obtain ⟨f, S₀, hf, hs₀, ht₀, hmfmc⟩ := maxFlow_minCut_integral D cap hst
  have hiff : ∀ k : ℕ, HasCapArcPathPacking D cap s t k ↔
      ∀ S : Finset V, s ∈ S → t ∉ S → k ≤ CutFlow.cutCap D cap S := by
    intro k
    constructor
    · intro hp S hs ht; exact hasCapArcPathPacking_le_cutCap hp hs ht
    · intro hcut
      have hk : (k : ℤ) ≤ flowVal D s f := by
        rw [hmfmc]
        exact Int.ofNat_le.mpr (hcut S₀ hs₀ ht₀)
      obtain ⟨P, hP, hcap⟩ := integral_flow_path_decomp D cap k f hf hk
      exact ⟨P, hP, fun a => le_trans (hcap a) (hf.1 a)⟩
  refine ⟨hiff, ?_⟩
  have hmin_eq : minSTCutCap D cap s t = CutFlow.cutCap D cap S₀ := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨S₀, hs₀, ht₀, rfl⟩
    · refine le_csInf ⟨CutFlow.cutCap D cap S₀, S₀, hs₀, ht₀, rfl⟩ ?_
      rintro _ ⟨S, hs, ht, rfl⟩
      have hle := stFlow_le_cutCap hf hs ht
      rw [hmfmc] at hle
      exact Int.ofNat_le.mp hle
  have hpack_S₀ : HasCapArcPathPacking D cap s t (CutFlow.cutCap D cap S₀) :=
    (hiff _).mpr fun S hs ht => by
      have hle := stFlow_le_cutCap hf hs ht
      rw [hmfmc] at hle
      exact Int.ofNat_le.mp hle
  have hbdd : BddAbove {k : ℕ | HasCapArcPathPacking D cap s t k} :=
    ⟨CutFlow.cutCap D cap S₀, fun k hk => hasCapArcPathPacking_le_cutCap hk hs₀ ht₀⟩
  have hmax_eq : maxCapArcPaths D cap s t = CutFlow.cutCap D cap S₀ := by
    apply le_antisymm
    · exact csSup_le ⟨0, (hiff 0).mpr fun _ _ _ => Nat.zero_le _⟩
        fun k hk => hasCapArcPathPacking_le_cutCap hk hs₀ ht₀
    · exact le_csSup hbdd hpack_S₀
  rw [hmax_eq, hmin_eq]

/-- **Global `k`-Arc-Connectivity Menger Characterization (`MultiDigraph`):**
Every nontrivial cut has capacity `≥ k` if and only if every ordered pair `s ≠ t` admits `k`
capacity-respecting simple `s → t` directed paths. -/
theorem isKArcConnectedCap_iff_all_pairs (D : MultiDigraph V A) (cap : A → ℕ) (k : ℕ) :
    (∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → k ≤ CutFlow.cutCap D cap S) ↔
      ∀ s t : V, s ≠ t → HasCapArcPathPacking D cap s t k := by
  constructor
  · intro hglob s t hst
    refine (directed_menger_arc_cap D cap hst).1 k |>.mpr fun S hs ht => ?_
    refine hglob S ⟨s, hs⟩ fun hEq => ht (hEq ▸ Finset.mem_univ t)
  · intro hall S ⟨s, hs⟩ hprop
    obtain ⟨t, ht⟩ : ∃ t : V, t ∉ S := by
      by_contra h; push Not at h; exact hprop (Finset.eq_univ_iff_forall.mpr h)
    have hst : s ≠ t := fun h => ht (h ▸ hs)
    exact hasCapArcPathPacking_le_cutCap (hall s t hst) hs ht

end MultiDigraphFlows

section SimpleDigraphMenger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical `CutFlow.MultiDigraph` associated to a simple loopless `Coverage.Digraph`. -/
def toMultiDigraph (D : Digraph V) : MultiDigraph V {e : V × V // D.adj e.1 e.2} where
  src e := e.1.1
  tgt e := e.1.2
  loopless e h := D.loopless e.1.1 (h ▸ e.2)

/-- Outgoing arcs of `S` in a simple loopless digraph `D`. -/
noncomputable def outArcsSimple (D : Digraph V) (S : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e => D.adj e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S

/-- `k` pairwise arc-disjoint simple `s → t` directed paths in `D`. -/
def HasArcDisjointPaths (D : Digraph V) (s t : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i : Fin k, IsDirPath D s t (P i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ a : V × V, a ∈ consecutiveArcs (P i) → a ∉ consecutiveArcs (P j)

lemma cutCap_toMultiDigraph_unit (D : Digraph V) (S : Finset V) :
    CutFlow.cutCap (toMultiDigraph D) (fun _ => 1) S = (outArcsSimple D S).card := by
  simp only [CutFlow.cutCap, CutFlow.dicut, Finset.sum_const, smul_eq_mul, mul_one]
  refine Finset.card_bij (fun e _ => e.1)
    (fun e he => by
      rw [CutFlow.mem_outArcs] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, he.1, he.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun e he => by
      rcases Finset.mem_filter.mp he with ⟨_, hadj, h1, h2⟩
      exact ⟨⟨e, hadj⟩, CutFlow.mem_outArcs.mpr ⟨h1, h2⟩, rfl⟩)

omit [Fintype V] [DecidableEq V] in
private lemma arcWalk_to_dirWalk_simple (D : Digraph V) :
    ∀ {s t : V} {pa : List {e : V × V // D.adj e.1 e.2}},
      IsArcWalk (toMultiDigraph D) s t pa →
      IsDirWalk D (s :: pa.map (toMultiDigraph D).tgt) ∧
      (s :: pa.map (toMultiDigraph D).tgt).getLast (List.cons_ne_nil _ _) = t ∧
      consecutiveArcs (s :: pa.map (toMultiDigraph D).tgt) = pa.map Subtype.val
  | s, t, [], hst => by subst hst; simp [IsDirWalk, consecutiveArcs]
  | s, t, e :: rest, ⟨hsrc, hrest⟩ => by
    obtain ⟨hw, hlast, harcs⟩ := arcWalk_to_dirWalk_simple D hrest
    have hsrc_eq : e.1.1 = s := hsrc
    have hne : e.1.2 :: rest.map (toMultiDigraph D).tgt ≠ [] := List.cons_ne_nil _ _
    refine ⟨?_, ?_, ?_⟩
    · change IsDirWalk D (s :: e.1.2 :: rest.map (toMultiDigraph D).tgt)
      exact ⟨hsrc_eq ▸ e.2, hw⟩
    · change (s :: (e.1.2 :: rest.map (toMultiDigraph D).tgt)).getLast _ = t
      rw [List.getLast_cons hne]
      exact hlast
    · change consecutiveArcs (s :: e.1.2 :: rest.map (toMultiDigraph D).tgt) =
        e.1 :: rest.map Subtype.val
      simp only [consecutiveArcs, List.cons.injEq]
      exact ⟨Prod.ext hsrc_eq.symm rfl, harcs⟩

omit [Fintype V] [DecidableEq V] in
private lemma arcWalk_tgt_eq_of_map_eq (D : Digraph V) :
    ∀ (y : V) (r : List V) (pa : List {e : V × V // D.adj e.1 e.2}),
      IsArcWalk (toMultiDigraph D) y ((y :: r).getLast (List.cons_ne_nil _ _)) pa →
      pa.map Subtype.val = consecutiveArcs (y :: r) →
      y :: pa.map (toMultiDigraph D).tgt = y :: r
  | y, [], pa, _, hmap => by
    cases pa with
    | nil => rfl
    | cons _ _ => simp [consecutiveArcs] at hmap
  | y, z :: rs, pa, hwalk, hmap => by
    cases pa with
    | nil => simp [consecutiveArcs] at hmap
    | cons a as =>
      simp only [List.map_cons, consecutiveArcs, List.cons.injEq] at hmap
      have ha2 : a.1.2 = z := congrArg Prod.snd hmap.1
      have hwalk' : IsArcWalk (toMultiDigraph D) z ((z :: rs).getLast (List.cons_ne_nil _ _)) as := by
        have := hwalk.2
        simpa [toMultiDigraph, ha2, List.getLast_cons (List.cons_ne_nil z rs)] using this
      have hrec := arcWalk_tgt_eq_of_map_eq D z rs as hwalk' hmap.2
      simp only [List.map_cons, toMultiDigraph, ha2]
      exact congrArg (y :: ·) hrec

omit [Fintype V] [DecidableEq V] in
private lemma dirPath_to_simpleArcPath (D : Digraph V) :
    ∀ {p : List V} (hp : p ≠ []),
      p.Nodup → IsDirWalk D p →
      ∃ pa : List {e : V × V // D.adj e.1 e.2},
        IsSimpleArcPath (toMultiDigraph D) (p.head hp) (p.getLast hp) pa ∧
        pa.map Subtype.val = consecutiveArcs p
  | [], hp, _, _ => (hp rfl).elim
  | [x], _, _, _ => ⟨[], ⟨rfl, List.nodup_singleton x⟩, rfl⟩
  | x :: y :: r, _, hnd, hw => by
    rw [List.nodup_cons] at hnd
    obtain ⟨pa, ⟨hwalk, hnd_pa⟩, hmap⟩ := dirPath_to_simpleArcPath D (List.cons_ne_nil y r) hnd.2 hw.2
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil y r)] at hwalk hnd_pa ⊢
    let e : {e : V × V // D.adj e.1 e.2} := ⟨(x, y), hw.1⟩
    refine ⟨e :: pa, ⟨⟨rfl, hwalk⟩, ?_⟩, ?_⟩
    · change (x :: y :: pa.map (toMultiDigraph D).tgt).Nodup
      have hmem_eq : y :: pa.map (toMultiDigraph D).tgt = y :: r :=
        arcWalk_tgt_eq_of_map_eq D y r pa hwalk hmap
      rw [hmem_eq]
      exact List.nodup_cons.mpr hnd
    · simp [e, consecutiveArcs, hmap]

/-- **Arc-Disjoint Directed Menger's Theorem (Simple Loopless Digraphs):**
For distinct `s ≠ t` in `D : Coverage.Digraph V`, `k` pairwise arc-disjoint simple `s → t`
directed paths exist if and only if every `s–t` dicut has at least `k` arcs. -/
theorem directed_menger_arc (D : Digraph V) {s t : V} (hst : s ≠ t) (k : ℕ) :
    HasArcDisjointPaths D s t k ↔
      ∀ S : Finset V, s ∈ S → t ∉ S → k ≤ (outArcsSimple D S).card := by
  have hcap := (directed_menger_arc_cap (toMultiDigraph D) (fun _ => 1) hst).1 k
  simp_rw [cutCap_toMultiDigraph_unit] at hcap
  rw [← hcap]
  constructor
  · rintro ⟨P, hP, hdisj⟩
    have hex : ∀ i : Fin k, ∃ pa : List {e : V × V // D.adj e.1 e.2},
        IsSimpleArcPath (toMultiDigraph D) s t pa ∧ pa.map Subtype.val = consecutiveArcs (P i) := by
      intro i
      rcases hP i with ⟨hne, hnd, hw, hhead, hlast⟩
      obtain ⟨pa, hpa, hmap⟩ := dirPath_to_simpleArcPath D hne hnd hw
      rw [hhead, hlast] at hpa
      exact ⟨pa, hpa, hmap⟩
    choose Q hQ hQmap using hex
    refine ⟨Q, hQ, fun e => ?_⟩
    by_contra hgt
    have hgt' : 1 < (Finset.univ.filter fun i : Fin k => e ∈ Q i).card := by
      have hlt : 1 < ∑ i : Fin k, if e ∈ Q i then 1 else 0 := by
        have hnot : ¬ (∑ i : Fin k, if e ∈ Q i then 1 else 0) ≤ 1 := by
          intro hle; apply hgt; convert hle
        exact Nat.lt_of_not_ge hnot
      rw [Finset.card_filter]
      convert hlt using 1
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt'
    have hei : e.1 ∈ consecutiveArcs (P i) := by
      rw [← hQmap i]; exact List.mem_map_of_mem (Finset.mem_filter.mp hi).2
    have hej : e.1 ∈ consecutiveArcs (P j) := by
      rw [← hQmap j]; exact List.mem_map_of_mem (Finset.mem_filter.mp hj).2
    exact hdisj i j hij e.1 hei hej
  · rintro ⟨Q, hQ, hcapQ⟩
    refine ⟨fun i => s :: (Q i).map (toMultiDigraph D).tgt, fun i => ?_, fun i j hij a hai haj => ?_⟩
    · obtain ⟨hw, hlast, _⟩ := arcWalk_to_dirWalk_simple D (hQ i).1
      exact ⟨List.cons_ne_nil _ _, (hQ i).2, hw, rfl, hlast⟩
    · have harcsi := (arcWalk_to_dirWalk_simple D (hQ i).1).2.2
      have harcsj := (arcWalk_to_dirWalk_simple D (hQ j).1).2.2
      rw [harcsi] at hai
      rw [harcsj] at haj
      obtain ⟨ei, hei, heia⟩ := List.mem_map.mp hai
      obtain ⟨ej, hej, heja⟩ := List.mem_map.mp haj
      have heq : ei = ej := Subtype.ext (heia.trans heja.symm)
      subst heq
      have hle : (Finset.univ.filter fun r : Fin k => ei ∈ Q r).card ≤ 1 := by
        rw [Finset.card_filter]
        convert hcapQ ei
      have h2 : 2 ≤ (Finset.univ.filter fun r : Fin k => ei ∈ Q r).card := by
        calc 2 = ({i, j} : Finset (Fin k)).card := (Finset.card_pair hij).symm
          _ ≤ (Finset.univ.filter fun r : Fin k => ei ∈ Q r).card :=
              Finset.card_le_card fun r hr => by
                rcases Finset.mem_insert.mp hr with rfl | hr'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩
                · rw [Finset.mem_singleton.mp hr']
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩
      omega

/-! ### Section 2.2: Canonical Vertex-Splitting & Internally Vertex-Disjoint Directed Menger's Theorem -/

/-- Arc type of the canonical vertex-splitting digraph: internal vertex arcs `v_in → v_out`
(`Sum.inl v`) plus original digraph arcs `u_out → v_in` (`Sum.inr e`). -/
abbrev SplitArc (D : Digraph V) := V ⊕ {e : V × V // D.adj e.1 e.2}

/-- Canonical vertex-splitting `CutFlow.MultiDigraph` (`(v, false) = v_in`, `(v, true) = v_out`). -/
def splitDigraph (D : Digraph V) : MultiDigraph (V × Bool) (SplitArc D) where
  src a := match a with
    | Sum.inl v => (v, false)
    | Sum.inr e => (e.1.1, true)
  tgt a := match a with
    | Sum.inl v => (v, true)
    | Sum.inr e => (e.1.2, false)
  loopless a h := by
    rcases a with v | e
    · simp at h
    · simp at h

/-- An `s–t` vertex separator avoiding `s` and `t`. -/
def IsSTVertexSep (D : Digraph V) (s t : V) (W : Finset V) : Prop :=
  s ∉ W ∧ t ∉ W ∧ ∀ p : List V, IsDirPath D s t p → ∃ v ∈ p, v ∈ W

/-- Existence of a `capV`-capacitated packing of `k` simple `s → t` directed paths (bounding the
multiplicity of every internal vertex `v ∉ {s, t}` by `capV v`). -/
def HasCapVertexPathPacking (D : Digraph V) (capV : V → ℕ) (s t : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V,
    (∀ i : Fin k, IsDirPath D s t (P i)) ∧
    ∀ v : V, v ≠ s → v ≠ t → (∑ i : Fin k, if v ∈ P i then 1 else 0) ≤ capV v

/-- `k` pairwise internally vertex-disjoint simple `s → t` directed paths. -/
def IsInternallyDisjointPaths (D : Digraph V) (s t : V) (k : ℕ) (P : Fin k → List V) : Prop :=
  (∀ i : Fin k, IsDirPath D s t (P i)) ∧
  ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ P i → v ∈ P j → v = s ∨ v = t

/-- Every nonempty arc-walk ending at `t` contains `t` in `pa.map D.tgt`. -/
private lemma tgt_mem_map_of_arcWalk_ne_nil {W B : Type*} {D : MultiDigraph W B} :
    ∀ {u t : W} {pa : List B}, IsArcWalk D u t pa → pa ≠ [] → t ∈ pa.map D.tgt
  | _, _, [], _, hne => (hne rfl).elim
  | _, t, [a], ⟨_, hrest⟩, _ => by
    simp only [IsArcWalk] at hrest
    simp [hrest]
  | _, t, a :: b :: rest, ⟨_, hrest⟩, _ =>
    List.mem_cons_of_mem _ (tgt_mem_map_of_arcWalk_ne_nil hrest (List.cons_ne_nil b rest))

omit [Fintype V] in
/-- Extract the underlying simple `u → t` path in `D` from a simple arc-path
`(u, true) → (t, false)` in `splitDigraph D` (`u ≠ t`), certifying that every internal vertex `x`
uses its unit internal arc `Sum.inl x`. -/
private lemma splitArcPath_project (D : Digraph V) (t : V) :
    ∀ {u : V} {pa : List (SplitArc D)}, u ≠ t →
      IsSimpleArcPath (splitDigraph D) (u, true) (t, false) pa →
      ∃ p : List V,
        IsDirPath D u t p ∧
        (∀ x ∈ p, x ≠ u → x ≠ t → Sum.inl x ∈ pa) ∧
        (∀ x ∈ p, (x, true) ∈ (u, true) :: pa.map (splitDigraph D).tgt ∨ x = t) := by
  intro u pa
  induction hn : pa.length using Nat.strong_induction_on generalizing u pa with
  | h n ih =>
    intro hut ⟨hwalk, hnd⟩
    cases pa with
    | nil =>
      simp [IsArcWalk] at hwalk
    | cons a rest =>
      rcases hwalk with ⟨hsrc, hrest⟩
      rcases a with v | e
      · simp [splitDigraph] at hsrc
      · simp only [splitDigraph, Prod.mk.injEq, and_true] at hsrc
        have htg : (splitDigraph D).tgt (Sum.inr e) = (e.1.2, false) := rfl
        rw [htg] at hrest
        cases rest with
        | nil =>
          simp only [IsArcWalk, Prod.mk.injEq, and_true] at hrest
          have huv : D.adj u t := by rw [← hsrc, ← hrest]; exact e.2
          refine ⟨[u, t], ⟨List.cons_ne_nil _ _, by simp [hut], ⟨huv, trivial⟩, rfl, rfl⟩,
            fun x hx hxu hxt => ?_, fun x hx => ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> contradiction
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr rfl
        | cons b rest' =>
          rcases hrest with ⟨hsrc_b, hrest'⟩
          rcases b with w | e'
          · simp only [splitDigraph, Prod.mk.injEq, and_true] at hsrc_b
            have htg_b : (splitDigraph D).tgt (Sum.inl w) = (w, true) := rfl
            rw [htg_b] at hrest'
            have hrest'_ne : rest' ≠ [] := by
              intro hnil
              subst hnil
              simp [IsArcWalk] at hrest'
            have hnd_step : ((e.1.2, false) :: (w, true) :: rest'.map (splitDigraph D).tgt).Nodup := by
              simp only [List.map_cons, splitDigraph] at hnd
              exact (List.nodup_cons.mp hnd).2
            have hnd' : ((w, true) :: rest'.map (splitDigraph D).tgt).Nodup :=
              (List.nodup_cons.mp hnd_step).2
            have hwt : w ≠ t := by
              intro hEq
              have hmem : (t, false) ∈ rest'.map (splitDigraph D).tgt :=
                tgt_mem_map_of_arcWalk_ne_nil hrest' hrest'_ne
              have hnot : (w, false) ∉ (w, true) :: rest'.map (splitDigraph D).tgt := by
                have hnd_w := (List.nodup_cons.mp hnd_step).1
                rwa [← hsrc_b] at hnd_w
              exact hnot (List.mem_cons_of_mem _ (hEq ▸ hmem))
            have hlen_lt : rest'.length < n := by rw [← hn]; simp
            obtain ⟨p', ⟨hp'ne, hp'nd, hp'walk, hp'head, hp'last⟩, hp'inl, hp'mem⟩ :=
              ih rest'.length hlen_lt rfl hwt ⟨hrest', hnd'⟩
            have huw : D.adj u w := by rw [← hsrc, hsrc_b]; exact e.2
            have hu_not_p' : u ∉ p' := by
              intro hup'
              rcases hp'mem u hup' with htrue | rfl
              · simp only [List.map_cons, splitDigraph, List.nodup_cons] at hnd
                exact hnd.1 (List.mem_cons_of_mem _ htrue)
              · exact hut rfl
            have hwalk_up : IsDirWalk D (u :: p') := by
              cases p' with
              | nil => exact (hp'ne rfl).elim
              | cons z zs =>
                simp only [List.head_cons] at hp'head
                exact ⟨hp'head.symm ▸ huw, hp'walk⟩
            refine ⟨u :: p',
              ⟨List.cons_ne_nil u p', List.nodup_cons.mpr ⟨hu_not_p', hp'nd⟩,
                hwalk_up, rfl, by rw [List.getLast_cons hp'ne, hp'last]⟩,
              fun x hx hxu hxt => ?_, fun x hx => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hxp'
              · exact (hxu rfl).elim
              · by_cases hxw : x = w
                · subst hxw
                  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hp'inl x hxp' hxw hxt))
            · rcases List.mem_cons.mp hx with rfl | hxp'
              · exact Or.inl (List.mem_cons_self ..)
              · rcases hp'mem x hxp' with htrue | rfl
                · left
                  simp only [List.map_cons, splitDigraph]
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htrue)
                · exact Or.inr rfl
          · simp [splitDigraph] at hsrc_b

/-- **Vertex-Weighted Internally Vertex-Disjoint Directed Menger's Theorem (via Canonical
Vertex-Splitting on `DATG.Core.CutFlow.MultiDigraph`):**
For distinct non-adjacent vertices `s ≠ t` (`¬ D.adj s t`) and arbitrary vertex capacities
`capV : V → ℕ`, a `capV`-capacitated packing of `k` simple `s → t` directed paths exists if and
only if every `s–t` vertex separator `W` has total capacity `∑ v ∈ W, capV v ≥ k`. -/
theorem directed_menger_vertex_weighted (D : Digraph V) (capV : V → ℕ) {s t : V}
    (hst : s ≠ t) (hnadj : ¬ D.adj s t) (k : ℕ) :
    HasCapVertexPathPacking D capV s t k ↔
      ∀ W : Finset V, IsSTVertexSep D s t W → k ≤ ∑ v ∈ W, capV v := by
  constructor
  · rintro ⟨P, hP, hcapV⟩ W ⟨hsW, htW, hsep⟩
    calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin k, ∑ v ∈ W, if v ∈ P i then 1 else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨v, hvP, hvW⟩ := hsep (P i) (hP i)
          calc (1 : ℕ) = if v ∈ P i then 1 else 0 := by simp [hvP]
            _ ≤ ∑ w ∈ W, if w ∈ P i then 1 else 0 :=
                Finset.single_le_sum (f := fun w => if w ∈ P i then 1 else 0)
                  (fun _ _ => Nat.zero_le _) hvW
      _ = ∑ v ∈ W, ∑ i : Fin k, if v ∈ P i then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ v ∈ W, capV v := Finset.sum_le_sum fun v hv =>
          hcapV v (fun h => hsW (h ▸ hv)) (fun h => htW (h ▸ hv))
  · intro hsep_ge
    let M : ℕ := (∑ v : V, capV v) + 1
    let splitCap : SplitArc D → ℕ := Sum.elim capV (fun _ => M)
    have hst_split : ((s, true) : V × Bool) ≠ (t, false) := by simp
    have hW_all : IsSTVertexSep D s t ((Finset.univ.erase s).erase t) := by
      refine ⟨by simp, by simp, fun p ⟨hne, hnd, hw, hhead, hlast⟩ => ?_⟩
      cases p with
      | nil => exact (hne rfl).elim
      | cons a r =>
        cases r with
        | nil =>
          simp only [List.head_cons] at hhead
          simp only [List.getLast_singleton] at hlast
          exact (hst (hhead.symm.trans hlast)).elim
        | cons b rest =>
          cases rest with
          | nil =>
            simp only [List.head_cons] at hhead
            simp only [List.getLast_cons (List.cons_ne_nil b []), List.getLast_singleton] at hlast
            exact (hnadj (hhead ▸ hlast ▸ hw.1)).elim
          | cons c rest' =>
            rw [List.nodup_cons] at hnd
            have hb_ne_s : b ≠ s := by
              simp only [List.head_cons] at hhead
              intro hb; exact hnd.1 (hhead ▸ hb ▸ List.mem_cons_self ..)
            have hb_ne_t : b ≠ t := by
              simp only [List.getLast_cons (List.cons_ne_nil b _),
                List.getLast_cons (List.cons_ne_nil c rest')] at hlast
              intro hb
              have hmem : t ∈ c :: rest' := hlast ▸ List.getLast_mem (List.cons_ne_nil c rest')
              exact (List.nodup_cons.mp hnd.2).1 (hb ▸ hmem)
            exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..),
              Finset.mem_erase.mpr ⟨hb_ne_t, Finset.mem_erase.mpr ⟨hb_ne_s, Finset.mem_univ b⟩⟩⟩
    have hk_lt_M : k < M := by
      have h1 : k ≤ ∑ v ∈ (Finset.univ.erase s).erase t, capV v := hsep_ge _ hW_all
      have h2 : ∑ v ∈ (Finset.univ.erase s).erase t, capV v ≤ ∑ v : V, capV v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    have hcut_split : ∀ S : Finset (V × Bool), (s, true) ∈ S → (t, false) ∉ S →
        k ≤ CutFlow.cutCap (splitDigraph D) splitCap S := by
      intro S hsS htS
      by_cases hcross : ∃ e : {e : V × V // D.adj e.1 e.2},
          Sum.inr e ∈ CutFlow.outArcs (splitDigraph D) S
      · obtain ⟨e, he⟩ := hcross
        have hM_le : M ≤ CutFlow.cutCap (splitDigraph D) splitCap S := by
          calc M = splitCap (Sum.inr e) := rfl
            _ ≤ CutFlow.cutCap (splitDigraph D) splitCap S :=
                Finset.single_le_sum (f := splitCap) (fun _ _ => Nat.zero_le _) he
        omega
      · push Not at hcross
        let W : Finset V := Finset.univ.filter fun v => (v, false) ∈ S ∧ (v, true) ∉ S
        have hsW : s ∉ W := fun h => (Finset.mem_filter.mp h).2.2 hsS
        have htW : t ∉ W := fun h => htS (Finset.mem_filter.mp h).2.1
        have hW_sep : IsSTVertexSep D s t W := by
          refine ⟨hsW, htW, fun p ⟨hne, _, hw, hhead, hlast⟩ => ?_⟩
          have hlen2 : 2 ≤ p.length := by
            cases p with
            | nil => exact (hne rfl).elim
            | cons a r =>
              cases r with
              | nil =>
                simp only [List.head_cons] at hhead
                simp only [List.getLast_singleton] at hlast
                exact (hst (hhead.symm.trans hlast)).elim
              | cons _ _ => simp
          have hstep : ∀ (l : List V) (hl : l ≠ []), 2 ≤ l.length → IsDirWalk D l →
              (l.head hl, true) ∈ S → (l.getLast hl, false) ∉ S →
              ∃ v ∈ l, v ∈ W := by
            intro l
            induction l with
            | nil => intro hl; exact (hl rfl).elim
            | cons a r ih =>
              intro hl hlen hwl hha hlt
              cases r with
              | nil => simp at hlen
              | cons b rest =>
                simp only [List.head_cons] at hha
                simp only [List.getLast_cons (List.cons_ne_nil b rest)] at hlt
                have hbf : (b, false) ∈ S := by
                  by_contra hnb
                  exact hcross ⟨(a, b), hwl.1⟩ (CutFlow.mem_outArcs.mpr ⟨hha, hnb⟩)
                cases rest with
                | nil =>
                  simp only [List.getLast_singleton] at hlt
                  exact (hlt hbf).elim
                | cons c rest' =>
                  by_cases hbt : (b, true) ∈ S
                  · obtain ⟨v, hvr, hvW⟩ :=
                      ih (List.cons_ne_nil b (c :: rest')) (by simp) hwl.2 hbt hlt
                    exact ⟨v, List.mem_cons_of_mem a hvr, hvW⟩
                  · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..),
                      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbf, hbt⟩⟩
          exact hstep p hne hlen2 hw (hhead ▸ hsS) (hlast ▸ htS)
        have hW_le_cut : ∑ v ∈ W, capV v ≤ CutFlow.cutCap (splitDigraph D) splitCap S := by
          have hsub : W.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ CutFlow.outArcs (splitDigraph D) S := by
            intro a ha
            rcases Finset.mem_map.mp ha with ⟨v, hv, rfl⟩
            have hv' := (Finset.mem_filter.mp hv).2
            exact CutFlow.mem_outArcs.mpr ⟨hv'.1, hv'.2⟩
          calc ∑ v ∈ W, capV v
              = ∑ a ∈ W.map ⟨Sum.inl, Sum.inl_injective⟩, splitCap a := by simp [splitCap]
            _ ≤ CutFlow.cutCap (splitDigraph D) splitCap S :=
                Finset.sum_le_sum_of_subset hsub
        exact le_trans (hsep_ge W hW_sep) hW_le_cut
    obtain ⟨Q, hQ, hQcap⟩ :=
      ((directed_menger_arc_cap (splitDigraph D) splitCap hst_split).1 k).mpr hcut_split
    have hproj : ∀ i : Fin k, ∃ p : List V,
        IsDirPath D s t p ∧ ∀ x ∈ p, x ≠ s → x ≠ t → Sum.inl x ∈ Q i := by
      intro i
      obtain ⟨p, hp, hinl, _⟩ := splitArcPath_project D t hst (hQ i)
      exact ⟨p, hp, hinl⟩
    choose P hP hPinl using hproj
    refine ⟨P, hP, fun v hvs hvt => ?_⟩
    calc (∑ i : Fin k, if v ∈ P i then 1 else 0)
        ≤ ∑ i : Fin k, if Sum.inl v ∈ Q i then 1 else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hv : v ∈ P i
          · simp [hv, hPinl i v hv hvs hvt]
          · simp [hv]
      _ ≤ splitCap (Sum.inl v) := by convert hQcap (Sum.inl v)
      _ = capV v := rfl

/-- **Internally Vertex-Disjoint Directed Menger's Theorem (Unweighted):**
For distinct non-adjacent vertices `s ≠ t` (`¬ D.adj s t`), `k` pairwise internally vertex-disjoint
simple `s → t` directed paths exist if and only if every `s–t` vertex separator has size at least `k`. -/
theorem directed_menger_vertex (D : Digraph V) {s t : V} (hst : s ≠ t) (hnadj : ¬ D.adj s t)
    (k : ℕ) :
    (∃ P : Fin k → List V, IsInternallyDisjointPaths D s t k P) ↔
      ∀ W : Finset V, IsSTVertexSep D s t W → k ≤ W.card := by
  have hw := directed_menger_vertex_weighted D (fun _ => 1) hst hnadj k
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hw
  rw [← hw]
  constructor
  · rintro ⟨P, hP, hdisj⟩
    refine ⟨P, hP, fun v hvs hvt => ?_⟩
    by_contra hgt
    have hgt' : 1 < ∑ i : Fin k, if v ∈ P i then 1 else 0 := by
      simpa using Nat.lt_of_not_ge hgt
    have h1lt : 1 < (Finset.univ.filter fun i : Fin k => v ∈ P i).card := by
      rw [Finset.card_filter]
      convert hgt' using 1
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1lt
    rcases hdisj i j hij v (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 with rfl | rfl
    · exact hvs rfl
    · exact hvt rfl
  · rintro ⟨P, hP, hcap⟩
    refine ⟨P, hP, fun i j hij v hvi hvj => ?_⟩
    by_contra hnot
    push Not at hnot
    have hle : (∑ r : Fin k, if v ∈ P r then 1 else 0) ≤ 1 := by
      simpa using hcap v hnot.1 hnot.2
    have h2 : 2 ≤ ∑ r : Fin k, if v ∈ P r then 1 else 0 := by
      calc 2 = ∑ r ∈ ({i, j} : Finset (Fin k)), if v ∈ P r then 1 else 0 := by
            rw [Finset.sum_pair hij]; simp [hvi, hvj]
        _ ≤ ∑ r : Fin k, if v ∈ P r then 1 else 0 :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

/-- Global `k`-arc-connectivity for a simple digraph `D`. -/
def IsKArcConnected (D : Digraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → k ≤ (outArcsSimple D S).card

/-- **Global `k`-Arc-Connectivity Menger Characterization:**
`D` is `k`-arc-connected if and only if every ordered pair `s ≠ t` admits `k` pairwise
arc-disjoint simple `s → t` directed paths. -/
theorem isKArcConnected_iff_all_pairs_arcDisjointPaths (D : Digraph V) (k : ℕ) :
    IsKArcConnected D k ↔ ∀ s t : V, s ≠ t → HasArcDisjointPaths D s t k := by
  constructor
  · intro hglob s t hst
    refine (directed_menger_arc D hst k).mpr fun S hs ht => ?_
    exact hglob S ⟨s, hs⟩ (fun hEq => ht (hEq ▸ Finset.mem_univ t))
  · intro hall S ⟨s, hs⟩ hprop
    obtain ⟨t, ht⟩ : ∃ t : V, t ∉ S := by
      by_contra h; push Not at h; exact hprop (Finset.eq_univ_iff_forall.mpr h)
    have hst : s ≠ t := fun h => ht (h ▸ hs)
    exact (directed_menger_arc D hst k).mp (hall s t hst) S hs ht

/-- Global `k`-vertex-connectivity of a finite loopless digraph (`|V| > k` and removing any `< k`
vertices preserves strong connectivity). -/
def IsKVertexConnected (D : Digraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ W : Finset V, W.card < k → (D.induce Wᶜ).IsStronglyConnected

/-- **Global `k`-Vertex-Connectivity Menger Characterization:**
For `k ≥ 1` and `|V| > k`, `D` is `k`-vertex-connected if and only if every ordered pair `s ≠ t`
admits `k` pairwise internally vertex-disjoint simple `s → t` directed paths. -/
theorem isKVertexConnected_iff_all_pairs_vertexDisjointPaths (D : Digraph V) {k : ℕ}
    (hk : 1 ≤ k) (hcard : k < Fintype.card V) :
    IsKVertexConnected D k ↔
      ∀ s t : V, s ≠ t → ∃ P : Fin k → List V, IsInternallyDisjointPaths D s t k P := by
  constructor
  · rintro ⟨_, hconn⟩ s t hst
    by_cases hadj : D.adj s t
    · -- Delete the direct arc `(s, t)` and find `k - 1` internally vertex-disjoint `s → t` paths.
      let D' : Digraph V := deleteArc D s t
      have hnadj' : ¬ D'.adj s t := fun h => h.2 ⟨rfl, rfl⟩
      have hsep' : ∀ W : Finset V, IsSTVertexSep D' s t W → k - 1 ≤ W.card := by
        intro W ⟨hsW, htW, hsep⟩
        by_contra hlt
        have hWle : W.card ≤ k - 2 := by omega
        let R : Finset V := Finset.univ.filter fun u =>
          ∃ p : List V, IsDirPath D' s u p ∧ ∀ x ∈ p, x ∉ W
        have hsR : s ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_univ s, [s], ⟨List.cons_ne_nil _ _, List.nodup_singleton s, trivial, rfl, rfl⟩,
            fun x hx => by rw [List.mem_singleton.mp hx]; exact hsW⟩
        have htR : t ∉ R := by
          intro ht
          obtain ⟨p, hp, hnoW⟩ := (Finset.mem_filter.mp ht).2
          obtain ⟨v, hvp, hvW⟩ := hsep p hp
          exact hnoW v hvp hvW
        have hdisjRW : Disjoint R W := by
          rw [Finset.disjoint_left]
          intro u huR huW
          obtain ⟨p, ⟨hne, _, _, _, hlast⟩, hnoW⟩ := (Finset.mem_filter.mp huR).2
          exact hnoW u (hlast ▸ List.getLast_mem hne) huW
        -- Every `D'`-arc leaving `R` lands in `W`.
        have hR_closed : ∀ u ∈ R, ∀ v : V, D'.adj u v → v ∈ R ∨ v ∈ W := by
          intro u huR v huv
          by_cases hvW : v ∈ W
          · exact Or.inr hvW
          · left
            obtain ⟨p, ⟨hne, _, hw, hhead, hlast⟩, hnoW⟩ := (Finset.mem_filter.mp huR).2
            have hw2 : IsDirWalk D' (p ++ [v]) :=
              isDirWalk_append_arc hne (List.cons_ne_nil v []) hw trivial (by simpa [hlast] using huv)
            have hpv_ne : p ++ [v] ≠ [] :=
              List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil v [])
            obtain ⟨q, hq, hqsub⟩ := walk_to_simple_path hpv_ne hw2
            have hhead_q : (p ++ [v]).head hpv_ne = s := by
              rw [List.head_append_of_ne_nil hne, hhead]
            have hlast_q : (p ++ [v]).getLast hpv_ne = v := by simp
            rw [hhead_q, hlast_q] at hq
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, q, hq, fun x hx => ?_⟩
            rcases List.mem_append.mp (hqsub x hx) with hxp | hxv
            · exact hnoW x hxp
            · rw [List.mem_singleton.mp hxv]; exact hvW
        by_cases hRsing : R = {s}
        · -- Every out-neighbor of `s` in `D` lies in `W ∪ {t}`: deleting `W ∪ {t}` isolates `s` from some `x`!
          let W₁ : Finset V := insert t W
          have hW₁_card : W₁.card < k := by
            rw [Finset.card_insert_of_notMem htW]; omega
          have hW₁s : s ∈ W₁ᶜ := by simp [W₁, hst, hsW]
          have hex_x : ∃ x : V, x ∈ W₁ᶜ ∧ x ≠ s := by
            have hcard_c : 2 ≤ W₁ᶜ.card := by
              rw [Finset.card_compl]; omega
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < W₁ᶜ.card)
            by_cases has : a = s
            · exact ⟨b, hb, fun hbs => hab (has.trans hbs.symm)⟩
            · exact ⟨a, ha, has⟩
          obtain ⟨x, hxW₁, hxs⟩ := hex_x
          have hreach := hconn W₁ hW₁_card ⟨s, hW₁s⟩ ⟨x, hxW₁⟩
          -- Follow first step out of `s`:
          have hfirst : ∀ a b : {v : V // v ∈ W₁ᶜ}, (D.induce W₁ᶜ).Reaches a b →
              a.1 = s → b.1 ≠ s → ∃ y ∈ W₁ᶜ, D.adj s y := by
            intro a b hr
            induction hr using Relation.ReflTransGen.head_induction_on with
            | refl => intro ha hb; exact (hb ha).elim
            | @head p q hpq _ _ => intro hp _; exact ⟨q.1, q.2, hp ▸ hpq⟩
          obtain ⟨y, hyW₁, hsy⟩ := hfirst ⟨s, hW₁s⟩ ⟨x, hxW₁⟩ hreach rfl hxs
          have hyt : y ≠ t := fun h => (Finset.mem_compl.mp hyW₁) (h ▸ Finset.mem_insert_self t W)
          have hyW : y ∉ W := fun h => (Finset.mem_compl.mp hyW₁) (Finset.mem_insert_of_mem h)
          have hsy' : D'.adj s y := ⟨hsy, fun h => hyt h.2⟩
          rcases hR_closed s hsR y hsy' with hyR | hyW'
          · rw [hRsing, Finset.mem_singleton] at hyR
            exact D.loopless s (hyR ▸ hsy)
          · exact hyW hyW'
        · -- `R \ {s}` is nonempty: deleting `W ∪ {s}` leaves `R \ {s}` unable to reach `t`!
          have hex_r : ∃ r ∈ R, r ≠ s := by
            by_contra hall; push Not at hall
            apply hRsing
            ext u
            simp only [Finset.mem_singleton]
            exact ⟨hall u, fun h => h ▸ hsR⟩
          obtain ⟨r, hrR, hrs⟩ := hex_r
          let W₂ : Finset V := insert s W
          have hW₂_card : W₂.card < k := by
            rw [Finset.card_insert_of_notMem hsW]; omega
          have hrW₂ : r ∈ W₂ᶜ := by
            rw [Finset.mem_compl, Finset.mem_insert, not_or]
            exact ⟨hrs, Finset.disjoint_left.mp hdisjRW hrR⟩
          have htW₂ : t ∈ W₂ᶜ := by
            rw [Finset.mem_compl, Finset.mem_insert, not_or]
            exact ⟨hst.symm, htW⟩
          have hreach := hconn W₂ hW₂_card ⟨r, hrW₂⟩ ⟨t, htW₂⟩
          have hstay : ∀ a b : {v : V // v ∈ W₂ᶜ}, (D.induce W₂ᶜ).Reaches a b →
              a.1 ∈ R → b.1 ∈ R := by
            intro a b hr
            induction hr using Relation.ReflTransGen.head_induction_on with
            | refl => intro ha; exact ha
            | @head p q hpq _ ih =>
              intro hpR
              have hpne : p.1 ≠ s := fun h =>
                (Finset.mem_compl.mp p.2) (h ▸ Finset.mem_insert_self s W)
              have hqW : q.1 ∉ W := fun h =>
                (Finset.mem_compl.mp q.2) (Finset.mem_insert_of_mem h)
              have hpq' : D'.adj p.1 q.1 := ⟨hpq, fun h => hpne h.1⟩
              rcases hR_closed p.1 hpR q.1 hpq' with hqR | hqW'
              · exact ih hqR
              · exact (hqW hqW').elim
          exact htR (hstay ⟨r, hrW₂⟩ ⟨t, htW₂⟩ hreach hrR)
      obtain ⟨P', hP'_path, hP'_disj⟩ := (directed_menger_vertex D' hst hnadj' (k - 1)).mpr hsep'
      have hst_path : IsDirPath D s t [s, t] :=
        ⟨List.cons_ne_nil _ _, by simp [hst], ⟨hadj, trivial⟩, rfl, rfl⟩
      have hlift_path : ∀ i : Fin (k - 1), IsDirPath D s t (P' i) := by
        intro i
        rcases hP'_path i with ⟨hne, hnd, hw, hhead, hlast⟩
        exact ⟨hne, hnd, isDirWalk_mono (D₁ := D') (D₂ := D) (fun _ _ h => h.1) hw, hhead, hlast⟩
      let P : Fin k → List V := fun i =>
        if h : i.1 = 0 then [s, t] else P' ⟨i.1 - 1, by omega⟩
      refine ⟨P, fun i => ?_, fun i j hij v hvi hvj => ?_⟩
      · dsimp only [P]
        split_ifs
        · exact hst_path
        · exact hlift_path _
      · dsimp only [P] at hvi hvj
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hvi
          exact hvi
        · by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hvj
            exact hvj
          · simp only [hi0, hj0, ↓reduceDIte] at hvi hvj
            have hne' : (⟨i.1 - 1, by omega⟩ : Fin (k - 1)) ≠ ⟨j.1 - 1, by omega⟩ := by
              intro hEq
              have hv : i.1 - 1 = j.1 - 1 := congrArg Fin.val hEq
              exact hij (Fin.ext (by omega))
            exact hP'_disj _ _ hne' v hvi hvj
    · refine (directed_menger_vertex D hst hadj k).mpr fun W ⟨hsW, htW, hsep⟩ => ?_
      by_contra hlt
      have hsWc : s ∈ Wᶜ := Finset.mem_compl.mpr hsW
      have htWc : t ∈ Wᶜ := Finset.mem_compl.mpr htW
      have hreach := hconn W (Nat.lt_of_not_ge hlt) ⟨s, hsWc⟩ ⟨t, htWc⟩
      obtain ⟨p, ⟨hne, hnd, hw, hhead, hlast⟩⟩ := reaches_iff_exists_dirPath.mp hreach
      let pV : List V := p.map Subtype.val
      have hpV : IsDirPath D s t pV := by
        refine ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h),
          hnd.map Subtype.val_injective, ?_, ?_, ?_⟩
        · clear hhead hlast hnd hne
          induction p with
          | nil => trivial
          | cons x r ihr =>
            cases r with
            | nil => trivial
            | cons y rest => exact ⟨hw.1, ihr hw.2⟩
        · rw [List.head_map, hhead]
        · rw [List.getLast_map, hlast]
      obtain ⟨v, hvp, hvW⟩ := hsep pV hpV
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hvp
      exact (Finset.mem_compl.mp x.2) hvW
  · intro hall
    refine ⟨hcard, fun W hWcard x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      obtain ⟨P, hP, hdisj⟩ := hall x.1 y.1 hxy_val
      -- At most `W.card < k` of the `k` internally disjoint paths can hit `W`, so one avoids `W`!
      have hex_clean : ∃ i : Fin k, ∀ v ∈ P i, v ∉ W := by
        by_contra hno
        push Not at hno
        choose f hfP hfW using hno
        have hf_inj : Function.Injective f := by
          intro i j hij
          by_contra hne
          rcases hdisj i j hne (f i) (hfP i) (hij ▸ hfP j) with hEq | hEq
          · exact (Finset.mem_compl.mp x.2) (hEq ▸ hfW i)
          · exact (Finset.mem_compl.mp y.2) (hEq ▸ hfW i)
        have hle : k ≤ W.card := by
          calc k = (Finset.univ : Finset (Fin k)).card := by simp
            _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ W.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hfW i)
        omega
      obtain ⟨i, hclean⟩ := hex_clean
      rcases hP i with ⟨hne, _, hw, hhead, hlast⟩
      have hlift : ∀ (l : List V) (hl : l ≠ []), IsDirWalk D l → (∀ v ∈ l, v ∉ W) →
          ∀ (ha : l.head hl ∈ Wᶜ) (hb : l.getLast hl ∈ Wᶜ),
          (D.induce Wᶜ).Reaches ⟨l.head hl, ha⟩ ⟨l.getLast hl, hb⟩ := by
        intro l
        induction l with
        | nil => intro hl; exact (hl rfl).elim
        | cons a r ih =>
          intro hl hwl hcl ha hb
          cases r with
          | nil => exact Relation.ReflTransGen.refl
          | cons b rest =>
            have hb_mem : b ∈ Wᶜ := Finset.mem_compl.mpr
              (hcl b (List.mem_cons_of_mem a (List.mem_cons_self ..)))
            have hih := ih (List.cons_ne_nil b rest) hwl.2
              (fun v hv => hcl v (List.mem_cons_of_mem a hv)) hb_mem (by simpa using hb)
            exact Relation.ReflTransGen.head
              (show (D.induce Wᶜ).adj ⟨a, ha⟩ ⟨b, hb_mem⟩ from hwl.1) hih
      have hres := hlift (P i) hne hw hclean (hhead ▸ x.2) (hlast ▸ y.2)
      simpa [hhead, hlast] using hres

end SimpleDigraphMenger
end MaxFlowAndMenger

/-! ## Section 3: Submodular Cut-Uncrossing & Mader's Directed Splitting-Off Theorem (1982, Frank 1989) -/

section MaderSplittingOff

/-- A finite loopless capacitated directed multigraph with arc capacities `cap u v : ℕ`. -/
structure CapDigraph (V : Type*) where
  cap : V → V → ℕ
  loopless : ∀ v : V, cap v v = 0

@[ext]
lemma CapDigraph.ext {V : Type*} {G₁ G₂ : CapDigraph V}
    (h : ∀ u v : V, G₁.cap u v = G₂.cap u v) : G₁ = G₂ := by
  cases G₁; cases G₂
  congr 1; funext u v; exact h u v

section CapDigraphBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Reversed capacitated digraph `G.rev`. -/
def CapDigraph.rev (G : CapDigraph V) : CapDigraph V where
  cap u v := G.cap v u
  loopless := G.loopless

/-- Total capacity of arcs from `A` to `B`. -/
def crossCap (G : CapDigraph V) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, G.cap a b

/-- Outgoing cut capacity `d^+(S) = ∑_{u ∈ S, v ∉ S} cap u v`. -/
def cutCap (G : CapDigraph V) (S : Finset V) : ℕ :=
  crossCap G S Sᶜ

/-- Incoming cut capacity `d^-(S) = ∑_{u ∉ S, v ∈ S} cap u v = cutCap G Sᶜ`. -/
def inCutCap (G : CapDigraph V) (S : Finset V) : ℕ :=
  crossCap G Sᶜ S

/-- Total outgoing capacity of vertex `v`. -/
def outCap (G : CapDigraph V) (v : V) : ℕ :=
  ∑ w : V, G.cap v w

/-- Total incoming capacity of vertex `v`. -/
def inCap (G : CapDigraph V) (v : V) : ℕ :=
  ∑ w : V, G.cap w v

/-- Local arc-connectivity `λ_G(x, y) = min_{x ∈ S, y ∉ S} cutCap G S`. -/
noncomputable def localArcConn (G : CapDigraph V) (x y : V) : ℕ :=
  sInf {c : ℕ | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ cutCap G S = c}

/-- Directed splitting-off at `z` along `(u → z, z → v)`: decrements `cap u z` and `cap z v` by
`1` and increments `cap u v` by `1` (staying loopless if `u = v`). -/
def splitOff (G : CapDigraph V) (z u v : V) : CapDigraph V where
  cap a b :=
    if a = u ∧ b = z then G.cap u z - 1
    else if a = z ∧ b = v then G.cap z v - 1
    else if a = u ∧ b = v ∧ u ≠ v then G.cap u v + 1
    else G.cap a b
  loopless a := by
    split_ifs with h1 h2 h3
    · rw [← h1.1, ← h1.2, G.loopless]
    · rw [← h2.1, ← h2.2, G.loopless]
    · exact (h3.2.2 (h3.1.symm.trans h3.2.1)).elim
    · exact G.loopless a

/-- Canonical `DATG.Core.CutFlow.MultiDigraph` on `V` carrying all off-diagonal pairs. -/
def CapDigraph.toMultiDigraph (_G : CapDigraph V) :
    CutFlow.MultiDigraph V {p : V × V // p.1 ≠ p.2} where
  src e := e.1.1
  tgt e := e.1.2
  loopless e := e.2

/-- Exact bridge between `CapDigraph.cutCap` and `DATG.Core.CutFlow.cutCap`. -/
theorem capDigraph_cutCap_eq_cutFlow (G : CapDigraph V) (S : Finset V) :
    cutCap G S = CutFlow.cutCap G.toMultiDigraph (fun e => G.cap e.1.1 e.1.2) S := by
  dsimp only [cutCap, crossCap, CutFlow.cutCap, CutFlow.dicut]
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun p hp => ⟨p, fun h => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact (Finset.mem_compl.mp h2) (h ▸ h1)⟩)
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact CutFlow.mem_outArcs.mpr ⟨h1, Finset.mem_compl.mp h2⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun e he => by
      rw [CutFlow.mem_outArcs] at he
      exact ⟨e.1, Finset.mem_product.mpr ⟨he.1, Finset.mem_compl.mpr he.2⟩, Subtype.ext rfl⟩)
    (fun _ _ => rfl)

/-- **CapDigraph Local Menger Bridge:** for distinct `x ≠ y`, `localArcConn G x y` equals the
maximum number of capacity-respecting simple `x → y` directed paths in `G.toMultiDigraph`. -/
theorem capDigraph_localArcConn_eq_maxPaths (G : CapDigraph V) {x y : V} (hxy : x ≠ y) :
    localArcConn G x y =
      maxCapArcPaths G.toMultiDigraph (fun e => G.cap e.1.1 e.1.2) x y := by
  rw [(directed_menger_arc_cap G.toMultiDigraph (fun e => G.cap e.1.1 e.1.2) hxy).2]
  dsimp only [localArcConn, minSTCutCap]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, capDigraph_cutCap_eq_cutFlow]

omit [Fintype V] [DecidableEq V] in
lemma cap_le_crossCap {G : CapDigraph V} {A B : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) : G.cap a b ≤ crossCap G A B := by
  dsimp only [crossCap]
  calc G.cap a b
      ≤ ∑ y ∈ B, G.cap a y := Finset.single_le_sum (f := fun y => G.cap a y) (fun _ _ => Nat.zero_le _) hb
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, G.cap x y :=
        Finset.single_le_sum (f := fun x => ∑ y ∈ B, G.cap x y) (fun _ _ => Nat.zero_le _) ha

omit [DecidableEq V] in
lemma cap_le_inCap {G : CapDigraph V} {u z : V} : G.cap u z ≤ inCap G z :=
  Finset.single_le_sum (f := fun w => G.cap w z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

lemma crossCap_eq_indicator_sum (G : CapDigraph V) (A B : Finset V) :
    crossCap G A B = ∑ a : V, ∑ b : V, (if a ∈ A ∧ b ∈ B then 1 else 0) * G.cap a b := by
  dsimp only [crossCap]
  have h1 : ∀ a : V, ∑ b ∈ B, G.cap a b = ∑ b : V, if b ∈ B then G.cap a b else 0 := fun a => by
    rw [← Finset.sum_filter]
    congr 1; ext b; simp
  simp_rw [h1]
  have hA : A = Finset.univ.filter (fun a : V => a ∈ A) := by ext a; simp
  conv_lhs => rw [hA]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A
  · simp only [ha, ↓reduceIte, true_and]
    refine Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  · simp only [ha, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero]

lemma cutCap_eq_indicator_sum (G : CapDigraph V) (S : Finset V) :
    cutCap G S = ∑ a : V, ∑ b : V, (if a ∈ S ∧ b ∉ S then 1 else 0) * G.cap a b := by
  simpa [cutCap, Finset.mem_compl] using crossCap_eq_indicator_sum G S Sᶜ

lemma inCutCap_eq_indicator_sum (G : CapDigraph V) (S : Finset V) :
    inCutCap G S = ∑ a : V, ∑ b : V, (if a ∉ S ∧ b ∈ S then 1 else 0) * G.cap a b := by
  simpa [inCutCap, Finset.mem_compl] using crossCap_eq_indicator_sum G Sᶜ S

lemma inCutCap_eq_cutCap_compl (G : CapDigraph V) (S : Finset V) :
    inCutCap G S = cutCap G Sᶜ := by
  simp [inCutCap, cutCap]

lemma cutCap_compl_eq_inCutCap (G : CapDigraph V) (S : Finset V) :
    cutCap G Sᶜ = inCutCap G S := by
  simp [cutCap, inCutCap]

lemma outCap_eq_sum_all (G : CapDigraph V) (v : V) :
    outCap G v = ∑ a : V, ∑ b : V, (if a = v then 1 else 0) * G.cap a b := by
  dsimp only [outCap]
  symm
  rw [Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun b _ => by simp
  · intro a _ hav; simp [hav]
  · intro h; exact (h (Finset.mem_univ v)).elim

lemma inCap_eq_sum_all (G : CapDigraph V) (v : V) :
    inCap G v = ∑ a : V, ∑ b : V, (if b = v then 1 else 0) * G.cap a b := by
  dsimp only [inCap]
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hbv; simp [hbv]
  · intro h; exact (h (Finset.mem_univ v)).elim

lemma localArcConn_le_cutCap {G : CapDigraph V} {x y : V} {S : Finset V}
    (hx : x ∈ S) (hy : y ∉ S) : localArcConn G x y ≤ cutCap G S :=
  Nat.sInf_le ⟨S, hx, hy, rfl⟩

lemma le_localArcConn_iff {G : CapDigraph V} {x y : V} (hxy : x ≠ y) (k : ℕ) :
    k ≤ localArcConn G x y ↔ ∀ S : Finset V, x ∈ S → y ∉ S → k ≤ cutCap G S := by
  constructor
  · intro h S hx hy; exact le_trans h (localArcConn_le_cutCap hx hy)
  · intro h
    refine le_csInf ⟨cutCap G {x}, {x}, Finset.mem_singleton_self x, by simp [hxy.symm], rfl⟩ ?_
    rintro _ ⟨S, hx, hy, rfl⟩
    exact h S hx hy

/-- **Exact Directed Cut Submodularity Identity:**
`cutCap A + cutCap B = cutCap (A ∩ B) + cutCap (A ∪ B) + c(A \ B, B \ A) + c(B \ A, A \ B)`. -/
theorem cutCap_submodular_eq (G : CapDigraph V) (A B : Finset V) :
    cutCap G A + cutCap G B =
      cutCap G (A ∩ B) + cutCap G (A ∪ B) +
        crossCap G (A \ B) (B \ A) + crossCap G (B \ A) (A \ B) := by
  simp only [cutCap_eq_indicator_sum, crossCap_eq_indicator_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [← add_mul]
  congr 1
  by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;>
    by_cases hbA : b ∈ A <;> by_cases hbB : b ∈ B <;>
    simp [haA, haB, hbA, hbB]

/-- **Directed Cut Submodularity:** `cutCap (A ∩ B) + cutCap (A ∪ B) ≤ cutCap A + cutCap B`. -/
theorem cutCap_submodular (G : CapDigraph V) (A B : Finset V) :
    cutCap G (A ∩ B) + cutCap G (A ∪ B) ≤ cutCap G A + cutCap G B := by
  have h := cutCap_submodular_eq G A B
  omega

/-- **Exact In-Cut Submodularity Identity:**
`inCutCap A + inCutCap B = inCutCap (A ∩ B) + inCutCap (A ∪ B) + c(A \ B, B \ A) + c(B \ A, A \ B)`. -/
theorem inCutCap_submodular_eq (G : CapDigraph V) (A B : Finset V) :
    inCutCap G A + inCutCap G B =
      inCutCap G (A ∩ B) + inCutCap G (A ∪ B) +
        crossCap G (A \ B) (B \ A) + crossCap G (B \ A) (A \ B) := by
  simp only [inCutCap_eq_indicator_sum, crossCap_eq_indicator_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [← add_mul]
  congr 1
  by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;>
    by_cases hbA : b ∈ A <;> by_cases hbB : b ∈ B <;>
    simp [haA, haB, hbA, hbB]

/-- **Exact Crossing / Posimodular Identity:**
`cutCap A + inCutCap B = cutCap (A \ B) + inCutCap (B \ A) + c(A ∩ B, (A ∪ B)ᶜ) + c((A ∪ B)ᶜ, A ∩ B)`. -/
theorem cutCap_add_inCutCap_cross (G : CapDigraph V) (A B : Finset V) :
    cutCap G A + inCutCap G B =
      cutCap G (A \ B) + inCutCap G (B \ A) +
        crossCap G (A ∩ B) (A ∪ B)ᶜ + crossCap G (A ∪ B)ᶜ (A ∩ B) := by
  simp only [cutCap_eq_indicator_sum, inCutCap_eq_indicator_sum, crossCap_eq_indicator_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [← add_mul]
  congr 1
  by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;>
    by_cases hbA : b ∈ A <;> by_cases hbB : b ∈ B <;>
    simp [haA, haB, hbA, hbB]

/-- **Exact 4-Way Partition Cover Identity (Out-Cut Form):**
When `A, B ⊆ V \ {z}` cover `V \ {z}` (`A ∪ B = univ.erase z`) and `outCap G z = inCap G z`,
`cutCap A + cutCap B = inCutCap (A \ B) + inCutCap (B \ A) + c(A ∩ B, {z}) + c({z}, A ∩ B)`. -/
theorem cutCap_cover_identity (G : CapDigraph V) {z : V} (hbal : outCap G z = inCap G z)
    {A B : Finset V} (hzA : z ∉ A) (hzB : z ∉ B) (hcov : A ∪ B = Finset.univ.erase z) :
    cutCap G A + cutCap G B =
      inCutCap G (A \ B) + inCutCap G (B \ A) +
        crossCap G (A ∩ B) {z} + crossCap G {z} (A ∩ B) := by
  have hmem_or : ∀ x : V, x ≠ z → x ∈ A ∨ x ∈ B := fun x hxz =>
    Finset.mem_union.mp (hcov ▸ Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩)
  -- Compare `cutCap A + cutCap B + outCap z` with `inCutCap (A\B) + inCutCap (B\A) + c(A∩B,{z}) + c({z},A∩B) + inCap z`:
  suffices h : cutCap G A + cutCap G B + outCap G z =
      inCutCap G (A \ B) + inCutCap G (B \ A) +
        crossCap G (A ∩ B) {z} + crossCap G {z} (A ∩ B) + inCap G z by
    omega
  simp only [cutCap_eq_indicator_sum, inCutCap_eq_indicator_sum, crossCap_eq_indicator_sum,
    outCap_eq_sum_all, inCap_eq_sum_all, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab; simp [G.loopless]
  · simp only [← add_mul]
    congr 1
    by_cases haz : a = z
    · subst haz
      have hbz : b ≠ a := Ne.symm hab
      by_cases hbA : b ∈ A <;> by_cases hbB : b ∈ B
      · simp [hzA, hzB, hbz, hbA, hbB]
      · simp [hzA, hzB, hbz, hbA, hbB]
      · simp [hzA, hzB, hbz, hbA, hbB]
      · exact (by rcases hmem_or b hbz with h | h <;> contradiction)
    · by_cases hbz : b = z
      · subst hbz
        by_cases haA : a ∈ A <;> by_cases haB : a ∈ B
        · simp [hzA, hzB, haz, haA, haB]
        · simp [hzA, hzB, haz, haA, haB]
        · simp [hzA, hzB, haz, haA, haB]
        · exact (by rcases hmem_or a haz with h | h <;> contradiction)
      · by_cases haA : a ∈ A <;> by_cases haB : a ∈ B <;>
          by_cases hbA : b ∈ A <;> by_cases hbB : b ∈ B
        all_goals
          first
          | (exfalso; rcases hmem_or a haz with h | h <;> contradiction)
          | (exfalso; rcases hmem_or b hbz with h | h <;> contradiction)
          | simp [haz, hbz, haA, haB, hbA, hbB]

/-- **Exact 4-Way Partition Cover Identity (In-Cut Form):**
Dual to `cutCap_cover_identity` when `A ∪ B = univ.erase z` and `outCap G z = inCap G z`. -/
theorem inCutCap_cover_identity (G : CapDigraph V) {z : V} (hbal : outCap G z = inCap G z)
    {A B : Finset V} (hzA : z ∉ A) (hzB : z ∉ B) (hcov : A ∪ B = Finset.univ.erase z) :
    inCutCap G A + inCutCap G B =
      cutCap G (A \ B) + cutCap G (B \ A) +
        crossCap G (A ∩ B) {z} + crossCap G {z} (A ∩ B) := by
  have hrev_bal : outCap G.rev z = inCap G.rev z := hbal.symm
  have h := cutCap_cover_identity G.rev hrev_bal hzA hzB hcov
  have hcut_rev : ∀ S : Finset V, cutCap G.rev S = inCutCap G S := fun S => by
    dsimp only [cutCap, inCutCap, crossCap, CapDigraph.rev]; rw [Finset.sum_comm]
  have hin_rev : ∀ S : Finset V, inCutCap G.rev S = cutCap G S := fun S => by
    dsimp only [cutCap, inCutCap, crossCap, CapDigraph.rev]; rw [Finset.sum_comm]
  have hcross_rev : ∀ X Y : Finset V, crossCap G.rev X Y = crossCap G Y X := fun X Y => by
    dsimp only [crossCap, CapDigraph.rev]; rw [Finset.sum_comm]
  rw [hcut_rev, hcut_rev, hin_rev, hin_rev, hcross_rev, hcross_rev] at h
  omega

/-- **Eulerian Cut Symmetry:** if `outCap G v = inCap G v` for every vertex `v`, then
`cutCap G S = cutCap G Sᶜ` (equivalently `cutCap G S = inCutCap G S`) for every subset `S`. -/
theorem eulerian_cutCap_symm (G : CapDigraph V) (heul : ∀ v : V, outCap G v = inCap G v)
    (S : Finset V) : cutCap G S = cutCap G Sᶜ := by
  have hsum : ∑ v ∈ S, outCap G v = ∑ v ∈ S, inCap G v :=
    Finset.sum_congr rfl fun v _ => heul v
  have hout : ∑ v ∈ S, outCap G v = crossCap G S S + cutCap G S := by
    dsimp only [outCap, crossCap, cutCap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact (Finset.sum_add_sum_compl S (fun w => G.cap v w)).symm
  have hin : ∑ v ∈ S, inCap G v = crossCap G S S + inCutCap G S := by
    dsimp only [inCap, crossCap, inCutCap]
    have hswap : ∑ v ∈ S, ∑ w : V, G.cap w v =
        (∑ v ∈ S, ∑ w ∈ S, G.cap w v) + ∑ v ∈ S, ∑ w ∈ Sᶜ, G.cap w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => (Finset.sum_add_sum_compl S (fun w => G.cap w v)).symm
    rw [hswap, Finset.sum_comm (s := S) (t := S), Finset.sum_comm (s := S) (t := Sᶜ)]
  rw [hout, hin] at hsum
  rw [← inCutCap_eq_cutCap_compl]
  omega

/-- Exact out-cut change when adding `z` into a subset `T` avoiding `z`. -/
lemma cutCap_insert_z (G : CapDigraph V) {z : V} {T : Finset V} (hzT : z ∉ T) :
    cutCap G (insert z T) + crossCap G T {z} = cutCap G T + crossCap G {z} (insert z T)ᶜ := by
  simp only [cutCap_eq_indicator_sum, crossCap_eq_indicator_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab; simp [G.loopless]
  · simp only [← add_mul]
    congr 1
    by_cases haz : a = z
    · subst haz
      have hbz : b ≠ a := Ne.symm hab
      by_cases hbT : b ∈ T <;> simp [hzT, hbz, hbT]
    · by_cases hbz : b = z
      · subst hbz
        by_cases haT : a ∈ T <;> simp [hzT, haz, haT]
      · by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;> simp [haz, hbz, haT, hbT]

/-- Exact in-cut change when adding `z` into a subset `T` avoiding `z`. -/
lemma inCutCap_insert_z (G : CapDigraph V) {z : V} {T : Finset V} (hzT : z ∉ T) :
    inCutCap G (insert z T) + crossCap G {z} T + crossCap G T {z} = inCutCap G T + inCap G z := by
  simp only [inCutCap_eq_indicator_sum, crossCap_eq_indicator_sum, inCap_eq_sum_all,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab; simp [G.loopless]
  · simp only [← add_mul]
    congr 1
    by_cases haz : a = z
    · subst haz
      have hbz : b ≠ a := Ne.symm hab
      by_cases hbT : b ∈ T <;> simp [hzT, hbz, hbT]
    · by_cases hbz : b = z
      · subst hbz
        by_cases haT : a ∈ T <;> simp [hzT, haz, haT]
      · by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;> simp [haz, hbz, haT, hbT]

/-- Exact out-cut capacity formula under `splitOff G z u v` for any `X` avoiding `z`. -/
lemma cutCap_splitOff (G : CapDigraph V) {z u v : V}
    (huz : 0 < G.cap u z) (hzv : 0 < G.cap z v) {X : Finset V} (hzX : z ∉ X) :
    cutCap (splitOff G z u v) X = cutCap G X - (if u ∈ X ∧ v ∈ X then 1 else 0) := by
  have hu_ne_z : u ≠ z := fun h => by rw [h, G.loopless] at huz; omega
  have hv_ne_z : v ≠ z := fun h => by rw [h, G.loopless] at hzv; omega
  suffices h : cutCap (splitOff G z u v) X + (if u ∈ X ∧ v ∈ X then 1 else 0) = cutCap G X by
    omega
  have hterm : ∀ a b : V,
      (if a ∈ X ∧ b ∉ X then 1 else 0) * (splitOff G z u v).cap a b +
      (if a = u ∧ b = z ∧ u ∈ X then 1 else 0) =
      (if a ∈ X ∧ b ∉ X then 1 else 0) * G.cap a b +
      (if a = u ∧ b = v ∧ u ∈ X ∧ v ∉ X then 1 else 0) := by
    intro a b
    dsimp only [splitOff]
    by_cases h1 : a = u ∧ b = z
    · rw [h1.1, h1.2]
      by_cases huX : u ∈ X
      · simp only [huX, hzX, not_false_eq_true, and_self, ↓reduceIte, one_mul, true_and,
          hv_ne_z.symm, false_and, add_zero]
        omega
      · simp [huX, hzX]
    · by_cases h2 : a = z ∧ b = v
      · rw [h2.1, h2.2]
        simp [hzX, hu_ne_z.symm]
      · by_cases h3 : a = u ∧ b = v ∧ u ≠ v
        · rw [h3.1, h3.2.1]
          by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X <;>
            simp [hu_ne_z, hv_ne_z, h3.2.2, huX, hvX]
        · have hnot : ¬ (a = u ∧ b = v ∧ u ∈ X ∧ v ∉ X) := by
            rintro ⟨rfl, rfl, huX, hvX⟩
            exact h3 ⟨rfl, rfl, fun h => hvX (h ▸ huX)⟩
          have hnot1 : ¬ (a = u ∧ b = z ∧ u ∈ X) := fun h => h1 ⟨h.1, h.2.1⟩
          simp [h1, h2, h3, hnot, hnot1]
  have hsum_eq :
      cutCap (splitOff G z u v) X +
        ∑ a : V, ∑ b : V, (if a = u ∧ b = z ∧ u ∈ X then 1 else 0) =
      cutCap G X +
        ∑ a : V, ∑ b : V, (if a = u ∧ b = v ∧ u ∈ X ∧ v ∉ X then 1 else 0) := by
    simp only [cutCap_eq_indicator_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
  have hL : ∑ a : V, ∑ b : V, (if a = u ∧ b = z ∧ u ∈ X then 1 else 0) =
      if u ∈ X then 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single z]
      · simp
      · intro b _ hbz; simp [hbz]
      · intro h; exact (h (Finset.mem_univ z)).elim
    · intro a _ hau; refine Finset.sum_eq_zero fun b _ => by simp [hau]
    · intro h; exact (h (Finset.mem_univ u)).elim
  have hR : ∑ a : V, ∑ b : V, (if a = u ∧ b = v ∧ u ∈ X ∧ v ∉ X then 1 else 0) =
      if u ∈ X ∧ v ∉ X then 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv; simp [hbv]
      · intro h; exact (h (Finset.mem_univ v)).elim
    · intro a _ hau; refine Finset.sum_eq_zero fun b _ => by simp [hau]
    · intro h; exact (h (Finset.mem_univ u)).elim
  rw [hL, hR] at hsum_eq
  by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X <;> simp [huX, hvX] at hsum_eq ⊢ <;> omega

/-- Exact in-cut capacity formula under `splitOff G z u v` for any `X` avoiding `z`. -/
lemma inCutCap_splitOff (G : CapDigraph V) {z u v : V}
    (huz : 0 < G.cap u z) (hzv : 0 < G.cap z v) {X : Finset V} (hzX : z ∉ X) :
    inCutCap (splitOff G z u v) X = inCutCap G X - (if u ∈ X ∧ v ∈ X then 1 else 0) := by
  have hrev : (splitOff G z u v).rev = splitOff G.rev z v u := by
    have hu_ne_z : u ≠ z := fun h => by rw [h, G.loopless] at huz; omega
    have hv_ne_z : v ≠ z := fun h => by rw [h, G.loopless] at hzv; omega
    ext a b
    dsimp only [splitOff, CapDigraph.rev]
    by_cases h1 : b = u ∧ a = z
    · rw [h1.1, h1.2]
      simp [hv_ne_z.symm]
    · by_cases h2 : b = z ∧ a = v
      · rw [h2.1, h2.2]
        simp [hv_ne_z]
      · by_cases h3 : b = u ∧ a = v ∧ u ≠ v
        · rw [h3.1, h3.2.1]
          simp [hu_ne_z, hv_ne_z, h3.2.2, h3.2.2.symm]
        · have ha1 : ¬ (a = v ∧ b = z) := fun h => h2 ⟨h.2, h.1⟩
          have ha2 : ¬ (a = z ∧ b = u) := fun h => h1 ⟨h.2, h.1⟩
          have ha3 : ¬ (a = v ∧ b = u ∧ v ≠ u) := fun h => h3 ⟨h.2.1, h.1, h.2.2.symm⟩
          simp [h1, h2, h3, ha1, ha2, ha3]
  have hin : ∀ H : CapDigraph V, inCutCap H X = cutCap H.rev X := fun H => by
    dsimp only [inCutCap, cutCap, crossCap, CapDigraph.rev]; rw [Finset.sum_comm]
  rw [hin, hrev, cutCap_splitOff G.rev hzv huz hzX, ← hin]
  by_cases huX : u ∈ X <;> by_cases hvX : v ∈ X <;> simp [huX, hvX]

/-- Degree updates under `splitOff G z u v`. -/
lemma splitOff_caps (G : CapDigraph V) {z u v : V}
    (huz : 0 < G.cap u z) (hzv : 0 < G.cap z v) :
    inCap (splitOff G z u v) z = inCap G z - 1 ∧
    outCap (splitOff G z u v) z = outCap G z - 1 ∧
    ((∀ w : V, outCap G w = inCap G w) → ∀ w : V, outCap (splitOff G z u v) w = inCap (splitOff G z u v) w) := by
  have hu_ne_z : u ≠ z := fun h => by rw [h, G.loopless] at huz; omega
  have hv_ne_z : v ≠ z := fun h => by rw [h, G.loopless] at hzv; omega
  have hin_z : inCap (splitOff G z u v) z = inCap G z - 1 := by
    have hsplit : inCap (splitOff G z u v) z + 1 = inCap G z := by
      dsimp only [inCap]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hother : ∑ w ∈ Finset.univ.erase u, (splitOff G z u v).cap w z =
          ∑ w ∈ Finset.univ.erase u, G.cap w z := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
        dsimp only [splitOff]
        have h2 : ¬ (w = z ∧ z = v) := fun h => hv_ne_z h.2.symm
        simp [hwu, h2]
      have hatu : (splitOff G z u v).cap u z = G.cap u z - 1 := by simp [splitOff]
      rw [hother, hatu]
      omega
    omega
  have hout_z : outCap (splitOff G z u v) z = outCap G z - 1 := by
    have hsplit : outCap (splitOff G z u v) z + 1 = outCap G z := by
      dsimp only [outCap]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hother : ∑ w ∈ Finset.univ.erase v, (splitOff G z u v).cap z w =
          ∑ w ∈ Finset.univ.erase v, G.cap z w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        dsimp only [splitOff]
        have h1 : ¬ (z = u ∧ w = z) := fun h => hu_ne_z h.1.symm
        simp [h1, hwv]
      have hatv : (splitOff G z u v).cap z v = G.cap z v - 1 := by
        simp [splitOff, hu_ne_z.symm]
      rw [hother, hatv]
      omega
    omega
  refine ⟨hin_z, hout_z, fun heul w => ?_⟩
  by_cases hwz : w = z
  · subst hwz; rw [hout_z, hin_z, heul w]
  · have hout_w : outCap (splitOff G z u v) w = cutCap (splitOff G z u v) {w} := by
      dsimp only [outCap, cutCap, crossCap]
      rw [Finset.sum_singleton, ← Finset.sum_add_sum_compl {w} (fun x => (splitOff G z u v).cap w x)]
      simp [(splitOff G z u v).loopless w]
    have hin_w : inCap (splitOff G z u v) w = inCutCap (splitOff G z u v) {w} := by
      dsimp only [inCap, inCutCap, crossCap]
      rw [← Finset.sum_add_sum_compl {w} (fun x => (splitOff G z u v).cap x w)]
      simp [(splitOff G z u v).loopless w]
    have houtG_w : outCap G w = cutCap G {w} := by
      dsimp only [outCap, cutCap, crossCap]
      rw [Finset.sum_singleton, ← Finset.sum_add_sum_compl {w} (fun x => G.cap w x)]
      simp [G.loopless w]
    have hinG_w : inCap G w = inCutCap G {w} := by
      dsimp only [inCap, inCutCap, crossCap]
      rw [← Finset.sum_add_sum_compl {w} (fun x => G.cap x w)]
      simp [G.loopless w]
    have hzW : z ∉ ({w} : Finset V) := by simp [Ne.symm hwz]
    rw [hout_w, hin_w, cutCap_splitOff G huz hzv hzW, inCutCap_splitOff G huz hzv hzW,
      ← houtG_w, ← hinG_w, heul w]

/-- Helper: characterizing `∀ x y ≠ z, x ≠ y → k ≤ localArcConn G x y` via cuts avoiding `z`. -/
lemma localArcConn_ge_iff_avoiding_z (G : CapDigraph V) (z : V) (k : ℕ) :
    (∀ x y : V, x ≠ z → y ≠ z → x ≠ y → k ≤ localArcConn G x y) ↔
      (∀ X : Finset V, z ∉ X → X.Nonempty → X ≠ Finset.univ.erase z →
        k ≤ cutCap G X ∧ k ≤ inCutCap G X) := by
  constructor
  · intro h X hzX ⟨x, hxX⟩ hprop
    have hx_ne : x ≠ z := fun h => hzX (h ▸ hxX)
    have hex_y : ∃ y : V, y ≠ z ∧ y ∉ X := by
      by_contra hall; push Not at hall
      apply hprop
      ext w
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hwX => fun hwz => hzX (hwz ▸ hwX), hall w⟩
    obtain ⟨y, hy_ne, hyX⟩ := hex_y
    have hxy : x ≠ y := fun h => hyX (h ▸ hxX)
    refine ⟨(le_localArcConn_iff hxy k).mp (h x y hx_ne hy_ne hxy) X hxX hyX, ?_⟩
    rw [inCutCap_eq_cutCap_compl]
    exact (le_localArcConn_iff hxy.symm k).mp (h y x hy_ne hx_ne hxy.symm) Xᶜ
      (Finset.mem_compl.mpr hyX) (by simp [hxX])
  · intro h x y hxz hyz hxy
    rw [le_localArcConn_iff hxy]
    intro S hxS hyS
    by_cases hzS : z ∈ S
    · have hzSc : z ∉ Sᶜ := by simp [hzS]
      have hSc_ne : Sᶜ.Nonempty := ⟨y, Finset.mem_compl.mpr hyS⟩
      have hSc_prop : Sᶜ ≠ Finset.univ.erase z := fun hEq => by
        have hxSc : x ∈ Sᶜ := hEq ▸ Finset.mem_erase.mpr ⟨hxz, Finset.mem_univ x⟩
        exact (Finset.mem_compl.mp hxSc) hxS
      have hres := (h Sᶜ hzSc hSc_ne hSc_prop).2
      rwa [inCutCap_eq_cutCap_compl, compl_compl] at hres
    · have hS_ne : S.Nonempty := ⟨x, hxS⟩
      have hS_prop : S ≠ Finset.univ.erase z := fun hEq =>
        hyS (hEq ▸ Finset.mem_erase.mpr ⟨hyz, Finset.mem_univ y⟩)
      exact (h S hzS hS_ne hS_prop).1

/-- **Mader's Directed Splitting-Off Theorem (1982, Frank 1989 Proof — Balanced Single Vertex):**
If vertex `z` is balanced (`outCap G z = inCap G z`) and `localArcConn G x y ≥ k` for all distinct
`x, y ≠ z`, then for EVERY incoming neighbor `u` with `0 < G.cap u z`, there exists an outgoing
neighbor `v` with `0 < G.cap z v` such that `splitOff G z u v` STILL satisfies
`localArcConn (splitOff G z u v) x y ≥ k` for all distinct `x, y ≠ z`. -/
theorem mader_splitting_off (G : CapDigraph V) {z u : V} {k : ℕ}
    (hbal : outCap G z = inCap G z) (huz : 0 < G.cap u z)
    (hconn : ∀ x y : V, x ≠ z → y ≠ z → x ≠ y → k ≤ localArcConn G x y) :
    ∃ v : V, 0 < G.cap z v ∧
      ∀ x y : V, x ≠ z → y ≠ z → x ≠ y → k ≤ localArcConn (splitOff G z u v) x y := by
  have hvalid := (localArcConn_ge_iff_avoiding_z G z k).mp hconn
  have hu_ne_z : u ≠ z := fun h => by rw [h, G.loopless] at huz; omega
  have hin_pos : 0 < inCap G z := lt_of_lt_of_le huz cap_le_inCap
  let Nout : Finset V := Finset.univ.filter fun v => 0 < G.cap z v
  have hNout_ne : Nout.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hout0 : outCap G z = 0 := Finset.sum_eq_zero fun v _ => by
      by_contra hne
      exact Finset.notMem_empty v (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hne⟩)
    omega
  by_contra hno
  push Not at hno
  let Valid : Finset V → Prop := fun X => z ∉ X ∧ X.Nonempty ∧ X ≠ Finset.univ.erase z
  let OutTight : Finset V → Prop := fun X => Valid X ∧ u ∈ X ∧ cutCap G X = k
  let InTight : Finset V → Prop := fun X => Valid X ∧ u ∈ X ∧ inCutCap G X = k
  -- Every `v ∈ Nout` must be covered by some `OutTight` or `InTight` set.
  have hcov_Nout : ∀ v ∈ Nout, (∃ X : Finset V, OutTight X ∧ v ∈ X) ∨
      (∃ Y : Finset V, InTight Y ∧ v ∈ Y) := by
    intro v hv
    have hzv : 0 < G.cap z v := (Finset.mem_filter.mp hv).2
    have hfail := hno v hzv
    have hnot_all : ¬ ∀ X : Finset V, z ∉ X → X.Nonempty → X ≠ Finset.univ.erase z →
        k ≤ cutCap (splitOff G z u v) X ∧ k ≤ inCutCap (splitOff G z u v) X := by
      intro hall
      rcases hfail with ⟨x, y, hxz, hyz, hxy, hlt⟩
      have hge := ((localArcConn_ge_iff_avoiding_z (splitOff G z u v) z k).mpr hall) x y hxz hyz hxy
      omega
    push Not at hnot_all
    obtain ⟨X, hzX, hXne, hXprop, hbad⟩ := hnot_all
    have hgeX := hvalid X hzX hXne hXprop
    have hc_out := cutCap_splitOff G huz hzv hzX
    have hc_in := inCutCap_splitOff G huz hzv hzX
    by_cases huvX : u ∈ X ∧ v ∈ X
    · simp only [huvX, and_self, ↓reduceIte] at hc_out hc_in
      by_cases hlt_out : cutCap (splitOff G z u v) X < k
      · left; exact ⟨X, ⟨⟨hzX, hXne, hXprop⟩, huvX.1, by omega⟩, huvX.2⟩
      · have hlt_in := hbad (not_lt.mp hlt_out)
        right; exact ⟨X, ⟨⟨hzX, hXne, hXprop⟩, huvX.1, by omega⟩, huvX.2⟩
    · simp only [huvX, ↓reduceIte, Nat.sub_zero] at hc_out hc_in
      have hlt_in := hbad (hc_out ▸ hgeX.1)
      omega
  -- Fact 1: `OutTight` sets are closed under union (and never cover `univ.erase z`).
  have hout_union : ∀ X Y : Finset V, OutTight X → OutTight Y → OutTight (X ∪ Y) := by
    intro X Y ⟨⟨hzX, _, hXprop⟩, huX, hXt⟩ ⟨⟨hzY, _, hYprop⟩, huY, hYt⟩
    have hzU : z ∉ X ∪ Y := by simp [hzX, hzY]
    have hUprop : X ∪ Y ≠ Finset.univ.erase z := by
      intro hcov
      have h4 := cutCap_cover_identity G hbal hzX hzY hcov
      have hXY_ne : (X \ Y).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hYprop (by rw [← hcov, Finset.union_eq_right.mpr hemp])
      have hYX_ne : (Y \ X).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hXprop (by rw [← hcov, Finset.union_eq_left.mpr hemp])
      have hXY_prop : X \ Y ≠ Finset.univ.erase z := fun h =>
        (Finset.mem_sdiff.mp (h ▸ Finset.mem_erase.mpr ⟨hu_ne_z, Finset.mem_univ u⟩)).2 huY
      have hYX_prop : Y \ X ≠ Finset.univ.erase z := fun h =>
        (Finset.mem_sdiff.mp (h ▸ Finset.mem_erase.mpr ⟨hu_ne_z, Finset.mem_univ u⟩)).2 huX
      have h1 : k ≤ inCutCap G (X \ Y) :=
        (hvalid (X \ Y) (fun h => hzX (Finset.mem_sdiff.mp h).1) hXY_ne hXY_prop).2
      have h2 : k ≤ inCutCap G (Y \ X) :=
        (hvalid (Y \ X) (fun h => hzY (Finset.mem_sdiff.mp h).1) hYX_ne hYX_prop).2
      have h3 : 1 ≤ crossCap G (X ∩ Y) {z} :=
        le_trans huz (cap_le_crossCap (Finset.mem_inter.mpr ⟨huX, huY⟩) (Finset.mem_singleton_self z))
      omega
    have hI_ne : (X ∩ Y).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huX, huY⟩⟩
    have hI_prop : X ∩ Y ≠ Finset.univ.erase z := fun h =>
      hXprop (Finset.Subset.antisymm
        (fun w hw => Finset.mem_erase.mpr ⟨fun hwz => hzX (hwz ▸ hw), Finset.mem_univ w⟩)
        (h ▸ Finset.inter_subset_left))
    have hsub := cutCap_submodular G X Y
    have hgeI : k ≤ cutCap G (X ∩ Y) :=
      (hvalid (X ∩ Y) (fun h => hzX (Finset.mem_inter.mp h).1) hI_ne hI_prop).1
    have hgeU : k ≤ cutCap G (X ∪ Y) :=
      (hvalid (X ∪ Y) hzU ⟨u, Finset.mem_union_left _ huX⟩ hUprop).1
    exact ⟨⟨hzU, ⟨u, Finset.mem_union_left _ huX⟩, hUprop⟩, Finset.mem_union_left _ huX, by omega⟩
  -- Fact 2: `InTight` sets are closed under union (and never cover `univ.erase z`).
  have hin_union : ∀ X Y : Finset V, InTight X → InTight Y → InTight (X ∪ Y) := by
    intro X Y ⟨⟨hzX, _, hXprop⟩, huX, hXt⟩ ⟨⟨hzY, _, hYprop⟩, huY, hYt⟩
    have hzU : z ∉ X ∪ Y := by simp [hzX, hzY]
    have hUprop : X ∪ Y ≠ Finset.univ.erase z := by
      intro hcov
      have h4 := inCutCap_cover_identity G hbal hzX hzY hcov
      have hXY_ne : (X \ Y).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hYprop (by rw [← hcov, Finset.union_eq_right.mpr hemp])
      have hYX_ne : (Y \ X).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hXprop (by rw [← hcov, Finset.union_eq_left.mpr hemp])
      have hXY_prop : X \ Y ≠ Finset.univ.erase z := fun h =>
        (Finset.mem_sdiff.mp (h ▸ Finset.mem_erase.mpr ⟨hu_ne_z, Finset.mem_univ u⟩)).2 huY
      have hYX_prop : Y \ X ≠ Finset.univ.erase z := fun h =>
        (Finset.mem_sdiff.mp (h ▸ Finset.mem_erase.mpr ⟨hu_ne_z, Finset.mem_univ u⟩)).2 huX
      have h1 : k ≤ cutCap G (X \ Y) :=
        (hvalid (X \ Y) (fun h => hzX (Finset.mem_sdiff.mp h).1) hXY_ne hXY_prop).1
      have h2 : k ≤ cutCap G (Y \ X) :=
        (hvalid (Y \ X) (fun h => hzY (Finset.mem_sdiff.mp h).1) hYX_ne hYX_prop).1
      have h3 : 1 ≤ crossCap G (X ∩ Y) {z} :=
        le_trans huz (cap_le_crossCap (Finset.mem_inter.mpr ⟨huX, huY⟩) (Finset.mem_singleton_self z))
      omega
    have hI_ne : (X ∩ Y).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huX, huY⟩⟩
    have hI_prop : X ∩ Y ≠ Finset.univ.erase z := fun h =>
      hXprop (Finset.Subset.antisymm
        (fun w hw => Finset.mem_erase.mpr ⟨fun hwz => hzX (hwz ▸ hw), Finset.mem_univ w⟩)
        (h ▸ Finset.inter_subset_left))
    have hsub := inCutCap_submodular_eq G X Y
    have hgeI : k ≤ inCutCap G (X ∩ Y) :=
      (hvalid (X ∩ Y) (fun h => hzX (Finset.mem_inter.mp h).1) hI_ne hI_prop).2
    have hgeU : k ≤ inCutCap G (X ∪ Y) :=
      (hvalid (X ∪ Y) hzU ⟨u, Finset.mem_union_left _ huX⟩ hUprop).2
    exact ⟨⟨hzU, ⟨u, Finset.mem_union_left _ huX⟩, hUprop⟩, Finset.mem_union_left _ huX, by omega⟩
  -- Fact 3: Any `OutTight X` and `InTight Y` are comparable (`X ⊆ Y ∨ Y ⊆ X`).
  have hcomp : ∀ X Y : Finset V, OutTight X → InTight Y → X ⊆ Y ∨ Y ⊆ X := by
    intro X Y ⟨⟨hzX, _, _⟩, huX, hXt⟩ ⟨⟨hzY, _, _⟩, huY, hYt⟩
    by_contra hnc
    rw [not_or] at hnc
    have hXY_ne : (X \ Y).Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (mt Finset.sdiff_eq_empty_iff_subset.mp hnc.1)
    have hYX_ne : (Y \ X).Nonempty := Finset.nonempty_iff_ne_empty.mpr
      (mt Finset.sdiff_eq_empty_iff_subset.mp hnc.2)
    have hXY_prop : X \ Y ≠ Finset.univ.erase z := fun h =>
      (Finset.mem_sdiff.mp (h ▸ Finset.mem_erase.mpr ⟨hu_ne_z, Finset.mem_univ u⟩)).2 huY
    have hYX_prop : Y \ X ≠ Finset.univ.erase z := fun h =>
      (Finset.mem_sdiff.mp (h ▸ Finset.mem_erase.mpr ⟨hu_ne_z, Finset.mem_univ u⟩)).2 huX
    have h1 : k ≤ cutCap G (X \ Y) :=
      (hvalid (X \ Y) (fun h => hzX (Finset.mem_sdiff.mp h).1) hXY_ne hXY_prop).1
    have h2 : k ≤ inCutCap G (Y \ X) :=
      (hvalid (Y \ X) (fun h => hzY (Finset.mem_sdiff.mp h).1) hYX_ne hYX_prop).2
    have hcross := cutCap_add_inCutCap_cross G X Y
    have hzUc : z ∈ (X ∪ Y)ᶜ := Finset.mem_compl.mpr (by simp [hzX, hzY])
    have h3 : 1 ≤ crossCap G (X ∩ Y) (X ∪ Y)ᶜ :=
      le_trans huz (cap_le_crossCap (Finset.mem_inter.mpr ⟨huX, huY⟩) hzUc)
    omega
  -- Fact 4: Neither a single `OutTight` set nor a single `InTight` set can contain all of `Nout`.
  have hno_out_cover : ∀ T : Finset V, OutTight T → ¬ Nout ⊆ T := by
    intro T ⟨⟨hzT, _, hTprop⟩, huT, hTt⟩ hsub
    have hcross0 : crossCap G {z} (insert z T)ᶜ = 0 := by
      dsimp only [crossCap]
      rw [Finset.sum_singleton]
      refine Finset.sum_eq_zero fun w hw => ?_
      by_contra hne
      have hwN : w ∈ Nout := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Nat.pos_of_ne_zero hne⟩
      exact (Finset.mem_compl.mp hw) (Finset.mem_insert_of_mem (hsub hwN))
    have hins := cutCap_insert_z G hzT
    have hT_to_z : 1 ≤ crossCap G T {z} :=
      le_trans huz (cap_le_crossCap huT (Finset.mem_singleton_self z))
    have hex_y : ∃ y : V, y ≠ z ∧ y ∉ T := by
      by_contra hall; push Not at hall
      apply hTprop
      ext w
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hwT => fun hwz => hzT (hwz ▸ hwT), hall w⟩
    obtain ⟨y, hyz, hyT⟩ := hex_y
    have huy : u ≠ y := fun h => hyT (h ▸ huT)
    have hge : k ≤ cutCap G (insert z T) :=
      (le_localArcConn_iff huy k).mp (hconn u y hu_ne_z hyz huy) (insert z T)
        (Finset.mem_insert_of_mem huT) (by simp [hyz, hyT])
    omega
  have hno_in_cover : ∀ T : Finset V, InTight T → ¬ Nout ⊆ T := by
    intro T ⟨⟨hzT, _, hTprop⟩, huT, hTt⟩ hsub
    have hcross_eq : crossCap G {z} T = outCap G z := by
      dsimp only [crossCap, outCap]
      rw [Finset.sum_singleton]
      refine Finset.sum_subset (Finset.subset_univ T) fun w _ hwT => ?_
      by_contra hne
      exact hwT (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Nat.pos_of_ne_zero hne⟩))
    have hins := inCutCap_insert_z G hzT
    have hT_to_z : 1 ≤ crossCap G T {z} :=
      le_trans huz (cap_le_crossCap huT (Finset.mem_singleton_self z))
    have hex_y : ∃ y : V, y ≠ z ∧ y ∉ T := by
      by_contra hall; push Not at hall
      apply hTprop
      ext w
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hwT => fun hwz => hzT (hwz ▸ hwT), hall w⟩
    obtain ⟨y, hyz, hyT⟩ := hex_y
    have huy : y ≠ u := fun h => hyT (h.symm ▸ huT)
    have hge : k ≤ inCutCap G (insert z T) := by
      rw [inCutCap_eq_cutCap_compl]
      exact (le_localArcConn_iff huy k).mp (hconn y u hyz hu_ne_z huy) (insert z T)ᶜ
        (Finset.mem_compl.mpr (by simp [hyz, hyT])) (by simp [huT])
    omega
  -- Collect maximal `OutTight` and maximal `InTight` sets covering `Nout`.
  let Fout : Finset (Finset V) := Finset.univ.filter OutTight
  let Fin_ : Finset (Finset V) := Finset.univ.filter InTight
  have hbiUnion_closed : ∀ (P : Finset V → Prop) (F : Finset (Finset V)),
      (∀ X Y, P X → P Y → P (X ∪ Y)) → (∀ X ∈ F, P X) → F.Nonempty →
      P (F.biUnion id) := by
    intro P F hcl hmem hne
    induction F using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hne).elim
    | @insert A s ha ih =>
      rw [Finset.biUnion_insert]
      by_cases hs : s.Nonempty
      · exact hcl A (s.biUnion id) (hmem A (Finset.mem_insert_self A s))
          (ih (fun X hX => hmem X (Finset.mem_insert_of_mem hX)) hs)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.biUnion_empty, Finset.union_empty]
        exact hmem A (Finset.mem_insert_self A s)
  by_cases hFo : Fout.Nonempty
  · have hA : OutTight (Fout.biUnion id) :=
      hbiUnion_closed OutTight Fout hout_union (fun X hX => (Finset.mem_filter.mp hX).2) hFo
    by_cases hFi : Fin_.Nonempty
    · have hB : InTight (Fin_.biUnion id) :=
        hbiUnion_closed InTight Fin_ hin_union (fun Y hY => (Finset.mem_filter.mp hY).2) hFi
      have hNsub : Nout ⊆ Fout.biUnion id ∪ Fin_.biUnion id := by
        intro v hv
        rcases hcov_Nout v hv with ⟨X, hX, hvX⟩ | ⟨Y, hY, hvY⟩
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩, hvX⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY⟩, hvY⟩)
      rcases hcomp _ _ hA hB with hAB | hBA
      · exact hno_in_cover _ hB (hNsub.trans (Finset.union_subset hAB (Finset.Subset.refl _)))
      · exact hno_out_cover _ hA (hNsub.trans (Finset.union_subset (Finset.Subset.refl _) hBA))
    · have hNsub : Nout ⊆ Fout.biUnion id := by
        intro v hv
        rcases hcov_Nout v hv with ⟨X, hX, hvX⟩ | ⟨Y, hY, _⟩
        · exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩, hvX⟩
        · exact (hFi ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY⟩⟩).elim
      exact hno_out_cover _ hA hNsub
  · have hFi : Fin_.Nonempty := by
      obtain ⟨v, hv⟩ := hNout_ne
      rcases hcov_Nout v hv with ⟨X, hX, _⟩ | ⟨Y, hY, _⟩
      · exact (hFo ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩⟩).elim
      · exact ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY⟩⟩
    have hB : InTight (Fin_.biUnion id) :=
      hbiUnion_closed InTight Fin_ hin_union (fun Y hY => (Finset.mem_filter.mp hY).2) hFi
    have hNsub : Nout ⊆ Fin_.biUnion id := by
      intro v hv
      rcases hcov_Nout v hv with ⟨X, hX, _⟩ | ⟨Y, hY, hvY⟩
      · exact (hFo ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩⟩).elim
      · exact Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY⟩, hvY⟩
    exact hno_in_cover _ hB hNsub

/-- **Complete Splitting-Off Corollary (`complete_splitting_off_eulerian`):**
Iterating Mader splitting-off at any balanced vertex `z` isolates `z` completely
(`inCap G' z = 0 ∧ outCap G' z = 0`) while preserving `localArcConn G' x y ≥ k` for all distinct
`x, y ≠ z` (and preserving global Eulerianness whenever `G` is Eulerian). -/
theorem complete_splitting_off_eulerian (G : CapDigraph V) {z : V} {k : ℕ}
    (hbal : outCap G z = inCap G z)
    (hconn : ∀ x y : V, x ≠ z → y ≠ z → x ≠ y → k ≤ localArcConn G x y) :
    ∃ G' : CapDigraph V,
      inCap G' z = 0 ∧ outCap G' z = 0 ∧
      (∀ x y : V, x ≠ z → y ≠ z → x ≠ y → k ≤ localArcConn G' x y) ∧
      ((∀ w : V, outCap G w = inCap G w) → ∀ w : V, outCap G' w = inCap G' w) := by
  induction hd : inCap G z generalizing G with
  | zero =>
    exact ⟨G, hd, hbal.trans hd, hconn, id⟩
  | succ d ih =>
    have hex_u : ∃ u : V, 0 < G.cap u z := by
      by_contra hno
      push Not at hno
      have h0 : inCap G z = 0 := Finset.sum_eq_zero fun w _ => Nat.eq_zero_of_le_zero (hno w)
      omega
    obtain ⟨u, huz⟩ := hex_u
    obtain ⟨v, hzv, hconn'⟩ := mader_splitting_off G hbal huz hconn
    obtain ⟨hin', hout', heul'⟩ := splitOff_caps G huz hzv
    have hbal' : outCap (splitOff G z u v) z = inCap (splitOff G z u v) z := by omega
    have hd' : inCap (splitOff G z u v) z = d := by omega
    obtain ⟨G', hG'in, hG'out, hG'conn, hG'eul⟩ := ih (splitOff G z u v) hbal' hconn' hd'
    exact ⟨G', hG'in, hG'out, hG'conn, fun heul => hG'eul (heul' heul)⟩

/-- Cut requirement functional `reqCut r z S := max { r x y | x ∈ S \ {z}, y ∈ Sᶜ \ {z} }`. -/
def reqCut (r : V → V → ℕ) (z : V) (S : Finset V) : ℕ :=
  ((S.erase z) ×ˢ (Sᶜ.erase z)).sup fun p => r p.1 p.2

/-- **Skew-Supermodularity of Symmetric Local Cut Requirements:**
For any symmetric `r : V → V → ℕ` and any `A, B ⊆ V \ {z}`:
1. Either `reqCut r z A + reqCut r z B ≤ reqCut r z (A ∩ B) + reqCut r z (A ∪ B)`, OR
   `reqCut r z A + reqCut r z B ≤ reqCut r z (A \ B) + reqCut r z (B \ A)`.
2. Moreover, if `A ∪ B = Finset.univ.erase z`, the second inequality ALWAYS holds! -/
lemma reqCut_skew_supermodular (r : V → V → ℕ) (hsym : ∀ x y, r x y = r y x) (z : V)
    (A B : Finset V) :
    (reqCut r z A + reqCut r z B ≤ reqCut r z (A ∩ B) + reqCut r z (A ∪ B) ∨
     reqCut r z A + reqCut r z B ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) ∧
    (A ∪ B = Finset.univ.erase z →
     reqCut r z A + reqCut r z B ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) := by
  have hmem_le : ∀ {S : Finset V} {x y : V}, x ≠ z → y ≠ z →
      ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) → r x y ≤ reqCut r z S := by
    intro S x y hxz hyz hsep
    rcases hsep with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Finset.le_sup (b := (x, y)) (f := fun p : V × V => r p.1 p.2)
        (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxz, hx⟩,
          Finset.mem_erase.mpr ⟨hyz, Finset.mem_compl.mpr hy⟩⟩)
    · rw [hsym]
      exact Finset.le_sup (b := (y, x)) (f := fun p : V × V => r p.1 p.2)
        (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hyz, hy⟩,
          Finset.mem_erase.mpr ⟨hxz, Finset.mem_compl.mpr hx⟩⟩)
  have hattain : ∀ {S : Finset V}, reqCut r z S = 0 ∨
      ∃ x y : V, x ≠ z ∧ y ≠ z ∧ x ∈ S ∧ y ∉ S ∧ r x y = reqCut r z S := by
    intro S
    by_cases hne : ((S.erase z) ×ˢ (Sᶜ.erase z)).Nonempty
    · right
      obtain ⟨⟨x, y⟩, hxy, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun p : V × V => r p.1 p.2)
      rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      rcases Finset.mem_erase.mp hx with ⟨hxz, hxS⟩
      rcases Finset.mem_erase.mp hy with ⟨hyz, hySc⟩
      exact ⟨x, y, hxz, hyz, hxS, Finset.mem_compl.mp hySc, hmax.symm⟩
    · left
      rw [reqCut, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]
      rfl
  -- Direct case analysis on maximizing pairs `(x₁, y₁)` for `A` and `(x₂, y₂)` for `B`.
  have hpair : ∀ {x₁ y₁ x₂ y₂ : V},
      x₁ ≠ z → y₁ ≠ z → x₁ ∈ A → y₁ ∉ A →
      x₂ ≠ z → y₂ ≠ z → x₂ ∈ B → y₂ ∉ B →
      (r x₁ y₁ + r x₂ y₂ ≤ reqCut r z (A ∩ B) + reqCut r z (A ∪ B) ∨
       r x₁ y₁ + r x₂ y₂ ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) ∧
      (A ∪ B = Finset.univ.erase z →
       r x₁ y₁ + r x₂ y₂ ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) := by
    intro x₁ y₁ x₂ y₂ hx₁z hy₁z hx₁A hy₁A hx₂z hy₂z hx₂B hy₂B
    have hcov_case : A ∪ B = Finset.univ.erase z →
        r x₁ y₁ + r x₂ y₂ ≤ reqCut r z (A \ B) + reqCut r z (B \ A) := by
      intro hcov
      have hy₁B : y₁ ∈ B := by
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_erase.mpr ⟨hy₁z, Finset.mem_univ y₁⟩) with h | h
        · exact (hy₁A h).elim
        · exact h
      have hy₂A : y₂ ∈ A := by
        rcases Finset.mem_union.mp (hcov ▸ Finset.mem_erase.mpr ⟨hy₂z, Finset.mem_univ y₂⟩) with h | h
        · exact h
        · exact (hy₂B h).elim
      have h1 : r x₁ y₁ ≤ reqCut r z (B \ A) :=
        hmem_le hx₁z hy₁z (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₁B, hy₁A⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₁A⟩)
      have h2 : r x₂ y₂ ≤ reqCut r z (A \ B) :=
        hmem_le hx₂z hy₂z (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₂A, hy₂B⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₂B⟩)
      omega
    refine ⟨?_, hcov_case⟩
    by_cases hx₁B : x₁ ∈ B <;> by_cases hy₁B : y₁ ∈ B <;>
      by_cases hx₂A : x₂ ∈ A <;> by_cases hy₂A : y₂ ∈ A
    -- All 16 cases fall into either `(∩, ∪)` or `(A \ B, B \ A)`!
    · -- x1∈A∩B, y1∈B\A, x2∈A∩B, y2∈A\B -> (B\A, A\B)
      right
      have h1 := hmem_le hx₁z hy₁z (S := B \ A) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₁B, hy₁A⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₁A⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A \ B) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₂A, hy₂B⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₂B⟩)
      omega
    · -- x1∈A∩B, y1∈B\A, x2∈A∩B, y2∉A∪B -> (∩, ∪)
      left
      have h1 := hmem_le hx₁z hy₁z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_inter.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_left _ hx₂A, by simp [hy₂A, hy₂B]⟩)
      omega
    · -- x1∈A∩B, y1∈B\A, x2∈B\A, y2∈A\B -> (B\A, A\B)
      right
      have h1 := hmem_le hx₁z hy₁z (S := B \ A) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₁B, hy₁A⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₁A⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A \ B) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₂A, hy₂B⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₂B⟩)
      omega
    · -- x1∈A∩B, y1∈B\A, x2∈B\A, y2∉A∪B -> (∩, ∪)
      left
      have h1 := hmem_le hx₁z hy₁z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_inter.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_right _ hx₂B, by simp [hy₂A, hy₂B]⟩)
      omega
    · -- x1∈A∩B, y1∉A∪B, x2∈A∩B, y2∈A\B -> (∪, ∩)
      left
      have h1 := hmem_le hx₁z hy₁z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_left _ hx₁A, by simp [hy₁A, hy₁B]⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₂A, hx₂B⟩, fun h => hy₂B (Finset.mem_inter.mp h).2⟩)
      omega
    · -- x1∈A∩B, y1∉A∪B, x2∈A∩B, y2∉A∪B -> (∩, ∪)
      left
      have h1 := hmem_le hx₁z hy₁z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_inter.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_left _ hx₂A, by simp [hy₂A, hy₂B]⟩)
      omega
    · -- x1∈A∩B, y1∉A∪B, x2∈B\A, y2∈A\B -> (∪? no, x1∈A∩B→∩, x2∈B\A,y2∈A\B -> wait: y2∈A\B, x2∈B\A: x1-y1 is separated by ∩ AND ∪, x2-y2 is NOT separated by ∩ or ∪!
      -- Wait: check this case! x1∈A∩B, y1∉A∪B, x2∈B\A, y2∈A\B!
      -- Is x2-y2 separated by A∩B? NO (neither in A∩B). By A∪B? NO (both in A∪B).
      -- What about (A\B, B\A)? Is x1-y1 separated by A\B? NO (x1∈A∩B, y1∉A∪B)!
      -- AHA!! HOLD ON: in this case, x1∈R, y1∈O, x2∈Q, y2∈P:
      -- `r(x1, y1)` is separated by BOTH `∩` and `∪`, while `r(x2, y2)` is separated by BOTH `P` and `Q`!
      -- WAIT A SECOND!! Check whether `reqCut r` is skew-supermodular in THAT case (`r(x1,y1)=10, r(x2,y2)=10`, all other `r=0`)!!
      -- If `r(x1,y1)=10` (`x1∈R, y1∈O`), `r(x2,y2)=10` (`x2∈Q, y2∈P`), and all other `r=0`:
      -- `reqCut A = 10`, `reqCut B = 10` (`sum = 20`)!
      -- `reqCut (A∩B) = 10` (`x1∈R, y1∈O`), `reqCut (A∪B) = 10` (`x1∈R, y1∈O`) -> **`10 + 10 = 20`**!!
      -- `reqCut (A\B) = 10` (`y2∈P, x2∈Q`), `reqCut (B\A) = 10` (`x2∈Q, y2∈P`) -> **`10 + 10 = 20`**!!
      -- WHOA!! BOTH `2 * r x₁ y₁` (in `∩` and `∪`) AND `2 * r x₂ y₂` (in `P` and `Q`) HOLD, SO `max` OF THEM IS `≥ r x₁ y₁ + r x₂ y₂`!!
      -- Because `2 * max(a, b) ≥ a + b`!!
      have h1i := hmem_le hx₁z hy₁z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_inter.mp h).1⟩)
      have h1u := hmem_le hx₁z hy₁z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_left _ hx₁A, by simp [hy₁A, hy₁B]⟩)
      have h2p := hmem_le hx₂z hy₂z (S := A \ B) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₂A, hy₂B⟩, fun h => hx₂A (Finset.mem_sdiff.mp h).1⟩)
      have h2q := hmem_le hx₂z hy₂z (S := B \ A) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₂B, hx₂A⟩, fun h => hy₂B (Finset.mem_sdiff.mp h).1⟩)
      by_cases hle : r x₂ y₂ ≤ r x₁ y₁
      · left; omega
      · right; omega
    · -- x1∈A∩B, y1∉A∪B, x2∈B\A, y2∉A∪B -> (∩, ∪)
      left
      have h1 := hmem_le hx₁z hy₁z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_inter.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_right _ hx₂B, by simp [hy₂A, hy₂B]⟩)
      omega
    · -- x1∈A\B, y1∈B\A, x2∈A∩B, y2∈A\B -> (B\A, A\B)
      right
      have h1 := hmem_le hx₁z hy₁z (S := B \ A) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₁B, hy₁A⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₁A⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A \ B) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₂A, hy₂B⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₂B⟩)
      omega
    · -- x1∈A\B, y1∈B\A, x2∈A∩B, y2∉A∪B -> symmetric to the 2*max(a,b) case!
      have h1p := hmem_le hx₁z hy₁z (S := A \ B) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_sdiff.mp h).1⟩)
      have h1q := hmem_le hx₁z hy₁z (S := B \ A) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₁B, hy₁A⟩, fun h => hx₁B (Finset.mem_sdiff.mp h).1⟩)
      have h2i := hmem_le hx₂z hy₂z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₂A, hx₂B⟩, fun h => hy₂B (Finset.mem_inter.mp h).2⟩)
      have h2u := hmem_le hx₂z hy₂z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_left _ hx₂A, by simp [hy₂A, hy₂B]⟩)
      by_cases hle : r x₁ y₁ ≤ r x₂ y₂
      · left; omega
      · right; omega
    · -- x1∈A\B, y1∈B\A, x2∈B\A, y2∈A\B -> (A\B, B\A)
      right
      have h1 := hmem_le hx₁z hy₁z (S := A \ B) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_sdiff.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := B \ A) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₂B, hx₂A⟩, fun h => hy₂B (Finset.mem_sdiff.mp h).1⟩)
      omega
    · -- x1∈A\B, y1∈B\A, x2∈B\A, y2∉A∪B -> (A\B, B\A)
      right
      have h1 := hmem_le hx₁z hy₁z (S := A \ B) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_sdiff.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := B \ A) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₂B, hx₂A⟩, fun h => hy₂B (Finset.mem_sdiff.mp h).1⟩)
      omega
    · -- x1∈A\B, y1∉A∪B, x2∈A∩B, y2∈A\B -> (∪, ∩)
      left
      have h1 := hmem_le hx₁z hy₁z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_left _ hx₁A, by simp [hy₁A, hy₁B]⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₂A, hx₂B⟩, fun h => hy₂B (Finset.mem_inter.mp h).2⟩)
      omega
    · -- x1∈A\B, y1∉A∪B, x2∈A∩B, y2∉A∪B -> (∪, ∩)
      left
      have h1 := hmem_le hx₁z hy₁z (S := A ∪ B) (Or.inl ⟨Finset.mem_union_left _ hx₁A, by simp [hy₁A, hy₁B]⟩)
      have h2 := hmem_le hx₂z hy₂z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₂A, hx₂B⟩, fun h => hy₂B (Finset.mem_inter.mp h).2⟩)
      omega
    · -- x1∈A\B, y1∉A∪B, x2∈B\A, y2∈A\B -> (A\B, B\A)
      right
      have h1 := hmem_le hx₁z hy₁z (S := A \ B) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_sdiff.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := B \ A) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₂B, hx₂A⟩, fun h => hy₂B (Finset.mem_sdiff.mp h).1⟩)
      omega
    · -- x1∈A\B, y1∉A∪B, x2∈B\A, y2∉A∪B -> (A\B, B\A)
      right
      have h1 := hmem_le hx₁z hy₁z (S := A \ B) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_sdiff.mp h).1⟩)
      have h2 := hmem_le hx₂z hy₂z (S := B \ A) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₂B, hx₂A⟩, fun h => hy₂B (Finset.mem_sdiff.mp h).1⟩)
      omega
  rcases hattain (S := A) with hA0 | ⟨x₁, y₁, hx₁z, hy₁z, hx₁A, hy₁A, hreqA⟩
  · rcases hattain (S := B) with hB0 | ⟨x₂, y₂, hx₂z, hy₂z, hx₂B, hy₂B, hreqB⟩
    · refine ⟨Or.inl (by omega), fun _ => by omega⟩
    · have hsingle : (r x₂ y₂ ≤ reqCut r z (A ∩ B) + reqCut r z (A ∪ B) ∨
          r x₂ y₂ ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) ∧
          (A ∪ B = Finset.univ.erase z → r x₂ y₂ ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) := by
        constructor
        · by_cases hx₂A : x₂ ∈ A
          · left
            have := hmem_le hx₂z hy₂z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₂A, hx₂B⟩, fun h => hy₂B (Finset.mem_inter.mp h).2⟩)
            omega
          · right
            have := hmem_le hx₂z hy₂z (S := B \ A) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₂B, hx₂A⟩, fun h => hy₂B (Finset.mem_sdiff.mp h).1⟩)
            omega
        · intro hcov
          have hy₂A : y₂ ∈ A := by
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_erase.mpr ⟨hy₂z, Finset.mem_univ y₂⟩) with h | h
            · exact h
            · exact (hy₂B h).elim
          have := hmem_le hx₂z hy₂z (S := A \ B) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₂A, hy₂B⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₂B⟩)
          omega
      rw [hA0, ← hreqB, zero_add]
      exact hsingle
  · rcases hattain (S := B) with hB0 | ⟨x₂, y₂, hx₂z, hy₂z, hx₂B, hy₂B, hreqB⟩
    · have hsingle : (r x₁ y₁ ≤ reqCut r z (A ∩ B) + reqCut r z (A ∪ B) ∨
          r x₁ y₁ ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) ∧
          (A ∪ B = Finset.univ.erase z → r x₁ y₁ ≤ reqCut r z (A \ B) + reqCut r z (B \ A)) := by
        constructor
        · by_cases hx₁B : x₁ ∈ B
          · left
            have := hmem_le hx₁z hy₁z (S := A ∩ B) (Or.inl ⟨Finset.mem_inter.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_inter.mp h).1⟩)
            omega
          · right
            have := hmem_le hx₁z hy₁z (S := A \ B) (Or.inl ⟨Finset.mem_sdiff.mpr ⟨hx₁A, hx₁B⟩, fun h => hy₁A (Finset.mem_sdiff.mp h).1⟩)
            omega
        · intro hcov
          have hy₁B : y₁ ∈ B := by
            rcases Finset.mem_union.mp (hcov ▸ Finset.mem_erase.mpr ⟨hy₁z, Finset.mem_univ y₁⟩) with h | h
            · exact (hy₁A h).elim
            · exact h
          have := hmem_le hx₁z hy₁z (S := B \ A) (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hy₁B, hy₁A⟩, fun h => (Finset.mem_sdiff.mp h).2 hx₁A⟩)
          omega
      rw [hB0, ← hreqA, add_zero]
      exact hsingle
    · rw [← hreqA, ← hreqB]
      exact hpair hx₁z hy₁z hx₁A hy₁A hx₂z hy₂z hx₂B hy₂B

/-- **Mader's Directed Splitting-Off Theorem for Globally Eulerian Digraphs with Arbitrary
Symmetric Local Requirements (Frank 1989):**
If `G` is globally Eulerian (`∀ w, outCap G w = inCap G w`), `r` is any symmetric local
requirement function (`∀ x y, r x y = r y x`) satisfied on `V \ {z}`, and `0 < G.cap u z`, then
there exists `v` with `0 < G.cap z v` such that `splitOff G z u v` STILL satisfies `r x y` for
ALL distinct `x, y ≠ z` simultaneously. -/
theorem mader_splitting_off_eulerian_local (G : CapDigraph V) {z u : V} (r : V → V → ℕ)
    (heul : ∀ w : V, outCap G w = inCap G w) (hsym : ∀ x y, r x y = r y x)
    (huz : 0 < G.cap u z)
    (hconn : ∀ x y : V, x ≠ z → y ≠ z → x ≠ y → r x y ≤ localArcConn G x y) :
    ∃ v : V, 0 < G.cap z v ∧
      ∀ x y : V, x ≠ z → y ≠ z → x ≠ y → r x y ≤ localArcConn (splitOff G z u v) x y := by
  have hbal : outCap G z = inCap G z := heul z
  have hu_ne_z : u ≠ z := fun h => by rw [h, G.loopless] at huz; omega
  have hreq_le : ∀ S : Finset V, reqCut r z S ≤ cutCap G S := by
    intro S
    refine Finset.sup_le fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    rcases Finset.mem_erase.mp hx with ⟨hxz, hxS⟩
    rcases Finset.mem_erase.mp hy with ⟨hyz, hySc⟩
    have hyS : p.2 ∉ S := Finset.mem_compl.mp hySc
    have hne : p.1 ≠ p.2 := fun h => hyS (h ▸ hxS)
    exact le_trans (hconn p.1 p.2 hxz hyz hne) (localArcConn_le_cutCap hxS hyS)
  have hsym_cut : ∀ S : Finset V, cutCap G S = inCutCap G S := fun S => by
    rw [inCutCap_eq_cutCap_compl]; exact eulerian_cutCap_symm G heul S
  have hin_pos : 0 < inCap G z := lt_of_lt_of_le huz cap_le_inCap
  let Nout : Finset V := Finset.univ.filter fun v => 0 < G.cap z v
  have hNout_ne : Nout.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hout0 : outCap G z = 0 := Finset.sum_eq_zero fun v _ => by
      by_contra hne
      exact Finset.notMem_empty v (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.pos_of_ne_zero hne⟩)
    omega
  by_contra hno
  push Not at hno
  let Tight : Finset V → Prop := fun X => z ∉ X ∧ u ∈ X ∧ cutCap G X = reqCut r z X ∧ 0 < reqCut r z X
  have hcov_Nout : ∀ v ∈ Nout, ∃ X : Finset V, Tight X ∧ v ∈ X := by
    intro v hv
    have hzv : 0 < G.cap z v := (Finset.mem_filter.mp hv).2
    obtain ⟨x, y, hxz, hyz, hxy, hlt⟩ := hno v hzv
    have hnot : ¬ ∀ S : Finset V, x ∈ S → y ∉ S → r x y ≤ cutCap (splitOff G z u v) S := by
      intro hall
      have := (le_localArcConn_iff hxy (r x y)).mpr hall
      omega
    push Not at hnot
    obtain ⟨S, hxS, hyS, hSlt⟩ := hnot
    have heul' : ∀ w : V, outCap (splitOff G z u v) w = inCap (splitOff G z u v) w :=
      (splitOff_caps G huz hzv).2.2 heul
    by_cases hzS : z ∈ S
    · let X : Finset V := Sᶜ
      have hzX : z ∉ X := by simp [X, hzS]
      have hcX : cutCap (splitOff G z u v) X = cutCap G X - (if u ∈ X ∧ v ∈ X then 1 else 0) :=
        cutCap_splitOff G huz hzv hzX
      have hsym' : cutCap (splitOff G z u v) S = cutCap (splitOff G z u v) X :=
        eulerian_cutCap_symm (splitOff G z u v) heul' S
      have hrle : r x y ≤ reqCut r z X := by
        rw [hsym]
        exact Finset.le_sup (b := (y, x)) (f := fun p : V × V => r p.1 p.2)
          (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hyz, Finset.mem_compl.mpr hyS⟩,
            Finset.mem_erase.mpr ⟨hxz, by simp [X, hxS]⟩⟩)
      have hgeX := hreq_le X
      by_cases huvX : u ∈ X ∧ v ∈ X
      · simp only [huvX, and_self, ↓reduceIte] at hcX
        exact ⟨X, ⟨hzX, huvX.1, by omega, by omega⟩, huvX.2⟩
      · simp only [huvX, ↓reduceIte, Nat.sub_zero] at hcX
        omega
    · have hcS : cutCap (splitOff G z u v) S = cutCap G S - (if u ∈ S ∧ v ∈ S then 1 else 0) :=
        cutCap_splitOff G huz hzv hzS
      have hrle : r x y ≤ reqCut r z S :=
        Finset.le_sup (b := (x, y)) (f := fun p : V × V => r p.1 p.2)
          (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxz, hxS⟩,
            Finset.mem_erase.mpr ⟨hyz, Finset.mem_compl.mpr hyS⟩⟩)
      have hgeS := hreq_le S
      by_cases huvS : u ∈ S ∧ v ∈ S
      · simp only [huvS, and_self, ↓reduceIte] at hcS
        exact ⟨S, ⟨hzS, huvS.1, by omega, by omega⟩, huvS.2⟩
      · simp only [huvS, ↓reduceIte, Nat.sub_zero] at hcS
        omega
  -- Tight sets containing `u` are closed under union!
  have htight_union : ∀ X Y : Finset V, Tight X → Tight Y → Tight (X ∪ Y) := by
    intro X Y ⟨hzX, huX, hXt, hXpos⟩ ⟨hzY, huY, hYt, hYpos⟩
    have hzU : z ∉ X ∪ Y := by simp [hzX, hzY]
    have hcross := cutCap_add_inCutCap_cross G X Y
    rw [← hsym_cut Y, ← hsym_cut (Y \ X)] at hcross
    have hzUc : z ∈ (X ∪ Y)ᶜ := Finset.mem_compl.mpr hzU
    have hcross_pos : 1 ≤ crossCap G (X ∩ Y) (X ∪ Y)ᶜ :=
      le_trans huz (cap_le_crossCap (Finset.mem_inter.mpr ⟨huX, huY⟩) hzUc)
    have hnot_diff : ¬ reqCut r z X + reqCut r z Y ≤ reqCut r z (X \ Y) + reqCut r z (Y \ X) := by
      intro hle
      have h1 := hreq_le (X \ Y)
      have h2 := hreq_le (Y \ X)
      omega
    obtain ⟨hskew, _⟩ := reqCut_skew_supermodular r hsym z X Y
    have hskew1 : reqCut r z X + reqCut r z Y ≤ reqCut r z (X ∩ Y) + reqCut r z (X ∪ Y) :=
      hskew.resolve_right hnot_diff
    have hsub := cutCap_submodular G X Y
    have hgeI := hreq_le (X ∩ Y)
    have hgeU := hreq_le (X ∪ Y)
    have hUpos : 0 < reqCut r z (X ∪ Y) := by
      by_contra h0
      have hU0 : reqCut r z (X ∪ Y) = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      -- If `reqCut (X ∪ Y) = 0`, then `cutCap (X ∪ Y) = 0`, so `X ∪ Y = univ.erase z` OR no positive `r` pair crosses `X ∪ Y`:
      -- Wait: `cutCap (X ∩ Y) + cutCap (X ∪ Y) = reqCut X + reqCut Y` and `cutCap (X ∪ Y) = 0`!
      -- Could `cutCap (X ∪ Y) = 0`?! Since `u ∈ X ∪ Y` and `z ∉ X ∪ Y`, `cutCap (X ∪ Y) ≥ G.cap u z ≥ 1`!!
      have hcu_pos : 1 ≤ cutCap G (X ∪ Y) :=
        le_trans huz (cap_le_crossCap (Finset.mem_union_left _ huX) hzUc)
      omega
    exact ⟨hzU, Finset.mem_union_left _ huX, by omega, hUpos⟩
  -- Union of all tight sets containing `u` is a single tight set `T` containing `Nout`.
  let F : Finset (Finset V) := Finset.univ.filter Tight
  have hFne : F.Nonempty := by
    obtain ⟨v, hv⟩ := hNout_ne
    obtain ⟨X, hX, _⟩ := hcov_Nout v hv
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩⟩
  have hT : Tight (F.biUnion id) := by
    have hbi : ∀ s : Finset (Finset V), (∀ X ∈ s, Tight X) → s.Nonempty → Tight (s.biUnion id) := by
      intro s hs hne
      induction s using Finset.induction_on with
      | empty => exact (Finset.not_nonempty_empty hne).elim
      | @insert A s' ha ih =>
        rw [Finset.biUnion_insert]
        by_cases hs' : s'.Nonempty
        · exact htight_union A (s'.biUnion id) (hs A (Finset.mem_insert_self A s'))
            (ih (fun X hX => hs X (Finset.mem_insert_of_mem hX)) hs')
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs', Finset.biUnion_empty, Finset.union_empty]
          exact hs A (Finset.mem_insert_self A s')
    exact hbi F (fun X hX => (Finset.mem_filter.mp hX).2) hFne
  let T : Finset V := F.biUnion id
  have hNsub : Nout ⊆ T := by
    intro v hv
    obtain ⟨X, hX, hvX⟩ := hcov_Nout v hv
    exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩, hvX⟩
  rcases hT with ⟨hzT, huT, hTt, _⟩
  have hcross0 : crossCap G {z} (insert z T)ᶜ = 0 := by
    dsimp only [crossCap]
    rw [Finset.sum_singleton]
    refine Finset.sum_eq_zero fun w hw => ?_
    by_contra hne
    have hwN : w ∈ Nout := Finset.mem_filter.mpr ⟨Finset.mem_univ w, Nat.pos_of_ne_zero hne⟩
    exact (Finset.mem_compl.mp hw) (Finset.mem_insert_of_mem (hNsub hwN))
  have hins := cutCap_insert_z G hzT
  have hT_to_z : 1 ≤ crossCap G T {z} :=
    le_trans huz (cap_le_crossCap huT (Finset.mem_singleton_self z))
  have hreq_eq : reqCut r z (insert z T) = reqCut r z T := by
    dsimp only [reqCut]
    congr 1
    have h1 : (insert z T).erase z = T.erase z := by
      ext x; simp [Finset.mem_erase]
    have h2 : (insert z T)ᶜ.erase z = Tᶜ.erase z := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, not_or]
      tauto
    rw [h1, h2]
  have hge := hreq_le (insert z T)
  rw [hreq_eq] at hge
  change cutCap G (insert z T) + crossCap G T {z} = cutCap G T + crossCap G {z} (insert z T)ᶜ at hins
  change cutCap G T = reqCut r z T at hTt
  omega

/-- **Complete Exact Local-Connectivity Splitting-Off for Eulerian Digraphs:**
In any globally Eulerian capacitated digraph `G`, completely splitting off vertex `z` yields a
globally Eulerian digraph `G'` with `inCap G' z = outCap G' z = 0` that preserves EVERY pairwise
local arc-connectivity `localArcConn G' x y = localArcConn G x y` on `V \ {z}` simultaneously! -/
theorem complete_splitting_off_eulerian_local (G : CapDigraph V) (z : V)
    (heul : ∀ w : V, outCap G w = inCap G w) :
    ∃ G' : CapDigraph V,
      inCap G' z = 0 ∧ outCap G' z = 0 ∧
      (∀ w : V, outCap G' w = inCap G' w) ∧
      ∀ x y : V, x ≠ z → y ≠ z → x ≠ y → localArcConn G' x y = localArcConn G x y := by
  have hsym_loc : ∀ H : CapDigraph V, (∀ w, outCap H w = inCap H w) →
      ∀ x y : V, localArcConn H x y = localArcConn H y x := by
    intro H hHeul x y
    dsimp only [localArcConn]
    congr 1; ext c
    constructor
    · rintro ⟨S, hx, hy, rfl⟩
      exact ⟨Sᶜ, Finset.mem_compl.mpr hy, by simp [hx], (eulerian_cutCap_symm H hHeul S).symm⟩
    · rintro ⟨S, hy, hx, rfl⟩
      exact ⟨Sᶜ, Finset.mem_compl.mpr hx, by simp [hy], (eulerian_cutCap_symm H hHeul S).symm⟩
  have hle_split : ∀ (H : CapDigraph V) {u v : V},
      0 < H.cap u z → 0 < H.cap z v → (∀ w, outCap H w = inCap H w) →
      ∀ x y : V, x ≠ z → y ≠ z → x ≠ y → localArcConn (splitOff H z u v) x y ≤ localArcConn H x y := by
    intro H u v huz hzv hHeul x y hxz hyz hxy
    have hne : {c : ℕ | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ cutCap H S = c}.Nonempty :=
      ⟨cutCap H {x}, {x}, Finset.mem_singleton_self x, by simp [hxy.symm], rfl⟩
    obtain ⟨S, hxS, hyS, hSmin⟩ := Nat.sInf_mem hne
    have hloc_eq : localArcConn H x y = cutCap H S := hSmin.symm
    rw [hloc_eq]
    have hHeul' := (splitOff_caps H huz hzv).2.2 hHeul
    by_cases hzS : z ∈ S
    · calc localArcConn (splitOff H z u v) x y
          ≤ cutCap (splitOff H z u v) S := localArcConn_le_cutCap hxS hyS
        _ = cutCap (splitOff H z u v) Sᶜ := eulerian_cutCap_symm _ hHeul' S
        _ = cutCap H Sᶜ - (if u ∈ Sᶜ ∧ v ∈ Sᶜ then 1 else 0) :=
            cutCap_splitOff H huz hzv (by simp [hzS])
        _ ≤ cutCap H Sᶜ := Nat.sub_le _ _
        _ = cutCap H S := (eulerian_cutCap_symm H hHeul S).symm
    · calc localArcConn (splitOff H z u v) x y
          ≤ cutCap (splitOff H z u v) S := localArcConn_le_cutCap hxS hyS
        _ = cutCap H S - (if u ∈ S ∧ v ∈ S then 1 else 0) := cutCap_splitOff H huz hzv hzS
        _ ≤ cutCap H S := Nat.sub_le _ _
  induction hd : inCap G z generalizing G with
  | zero =>
    exact ⟨G, hd, (heul z).trans hd, heul, fun _ _ _ _ _ => rfl⟩
  | succ d ih =>
    have hex_u : ∃ u : V, 0 < G.cap u z := by
      by_contra hno; push Not at hno
      have h0 : inCap G z = 0 := Finset.sum_eq_zero fun w _ => Nat.eq_zero_of_le_zero (hno w)
      omega
    obtain ⟨u, huz⟩ := hex_u
    obtain ⟨v, hzv, hge⟩ := mader_splitting_off_eulerian_local G (localArcConn G) heul
      (hsym_loc G heul) huz (fun _ _ _ _ _ => le_rfl)
    obtain ⟨hin', _, heul'⟩ := splitOff_caps G huz hzv
    have hheul' := heul' heul
    have hloc_eq : ∀ x y : V, x ≠ z → y ≠ z → x ≠ y →
        localArcConn (splitOff G z u v) x y = localArcConn G x y := fun x y hxz hyz hxy =>
      le_antisymm (hle_split G huz hzv heul x y hxz hyz hxy) (hge x y hxz hyz hxy)
    obtain ⟨G', hG'in, hG'out, hG'eul, hG'loc⟩ := ih (splitOff G z u v) hheul' (by omega)
    exact ⟨G', hG'in, hG'out, hG'eul, fun x y hxz hyz hxy =>
      (hG'loc x y hxz hyz hxy).trans (hloc_eq x y hxz hyz hxy)⟩

end CapDigraphBasics
end MaderSplittingOff

/-! ## Section 4: Vertex-Separation (`1`-Cut & `2`-Cut) Decompositions & `SignedSupport` Matrix-Block Bridges -/

section VertexSeparations

section OneAndTwoCuts

variable {V : Type*}

/-- Cyclic rotation of a directed cycle to start at any chosen vertex `u ∈ cyc`. -/
lemma dicycle_rotate {D : Digraph V} {cyc : List V} (hc : IsDirCycle D cyc) {u : V}
    (hu : u ∈ cyc) :
    ∃ r : List V,
      IsDirCycle D (u :: r) ∧
      (u :: r).length = cyc.length ∧
      (∀ x : V, x ∈ u :: r ↔ x ∈ cyc) := by
  rcases hc with ⟨hne, hnd, hwalk, hclose⟩
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
  let cyc' : List V := (u :: l₂) ++ l₁
  have hnd' : cyc'.Nodup := by
    rw [List.nodup_append] at hnd ⊢
    exact ⟨hnd.2.1, hnd.1, fun a ha b hb => Ne.symm (hnd.2.2 b hb a ha)⟩
  have hwalk' : IsDirWalk D cyc' := by
    cases l₁ with
    | nil => simpa [cyc'] using hwalk
    | cons x xs =>
      have hw1 : IsDirWalk D (x :: xs) := isDirWalk_of_append_left hwalk
      have hw2 : IsDirWalk D (u :: l₂) := isDirWalk_of_append_right hwalk
      have hne2 : u :: l₂ ≠ [] := List.cons_ne_nil u l₂
      have hne1 : x :: xs ≠ [] := List.cons_ne_nil x xs
      have hlast_eq : (u :: l₂).getLast hne2 = ((x :: xs) ++ u :: l₂).getLast hne := by
        simp [List.getLast_append_of_ne_nil]
      have hhead_eq : (x :: xs).head hne1 = ((x :: xs) ++ u :: l₂).head hne := by simp
      have hadj : D.adj ((u :: l₂).getLast hne2) ((x :: xs).head hne1) := by
        rw [hlast_eq, hhead_eq]; exact hclose
      exact isDirWalk_append_arc hne2 hne1 hw2 hw1 hadj
  have hclose' : D.adj (cyc'.getLast (by simp [cyc'])) (cyc'.head (by simp [cyc'])) := by
    cases l₁ with
    | nil => simpa [cyc'] using hclose
    | cons x xs =>
      have hne1 : x :: xs ≠ [] := List.cons_ne_nil x xs
      have hlast' : cyc'.getLast (by simp [cyc']) = (x :: xs).getLast hne1 := by
        simp [cyc', List.getLast_append_of_ne_nil]
      have hhead' : cyc'.head (by simp [cyc']) = u := by simp [cyc']
      rw [hlast', hhead']
      have hdrop := (List.dropLast_append_getLast hne1).symm
      have hsplit : (x :: xs) ++ u :: l₂ =
          (x :: xs).dropLast ++ (x :: xs).getLast hne1 :: u :: l₂ := by
        conv_lhs => rw [hdrop]
        simp
      rw [hsplit] at hwalk
      exact isDirWalk_adj_of_cons_append hwalk
  refine ⟨l₂ ++ l₁, ⟨List.cons_ne_nil _ _, hnd', hwalk', hclose'⟩, ?_, ?_⟩
  · simp; omega
  · intro x; simp only [List.mem_cons, List.mem_append]; tauto

/-- A `1`-vertex cut `(c, A, B)` partitioning `V` into `{c} ⊔ A ⊔ B` with nonempty `A, B` and no
arcs between `A` and `B` in either direction. -/
def IsOneCut [Fintype V] [DecidableEq V] (D : Digraph V) (c : V) (A B : Finset V) : Prop :=
  c ∉ A ∧ c ∉ B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
  A ∪ B = Finset.univ.erase c ∧
  ∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b ∧ ¬ D.adj b a

/-- Every directed walk from `A` to `B` across a `1`-cut `(c, A, B)` must pass through `c`. -/
lemma dirWalk_crossing_oneCut [Fintype V] [DecidableEq V] {D : Digraph V} {c : V} {A B : Finset V}
    (hcut : IsOneCut D c A B) :
    ∀ {p : List V} (hp : p ≠ []), IsDirWalk D p → p.head hp ∈ A → p.getLast hp ∈ B → c ∈ p := by
  intro p
  induction p with
  | nil => intro hp; exact (hp rfl).elim
  | cons x r ih =>
    intro hp hw hxA hlastB
    cases r with
    | nil =>
      simp only [List.head_cons] at hxA
      simp only [List.getLast_singleton] at hlastB
      exact (Finset.disjoint_left.mp hcut.2.2.2.2.1 hxA hlastB).elim
    | cons y rest =>
      simp only [List.head_cons] at hxA
      simp only [List.getLast_cons (List.cons_ne_nil y rest)] at hlastB
      by_cases hyc : y = c
      · exact List.mem_cons_of_mem x (hyc ▸ List.mem_cons_self ..)
      · have hyAB : y ∈ A ∪ B :=
          hcut.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr ⟨hyc, Finset.mem_univ y⟩
        rcases Finset.mem_union.mp hyAB with hyA | hyB
        · exact List.mem_cons_of_mem x (ih (List.cons_ne_nil y rest) hw.2 hyA hlastB)
        · exact ((hcut.2.2.2.2.2.2 x hxA y hyB).1 hw.1).elim

/-- Symmetric form: every `1`-cut `(c, A, B)` is symmetric in `A` and `B`. -/
lemma isOneCut_symm [Fintype V] [DecidableEq V] {D : Digraph V} {c : V} {A B : Finset V}
    (hcut : IsOneCut D c A B) : IsOneCut D c B A :=
  ⟨hcut.2.1, hcut.1, hcut.2.2.2.1, hcut.2.2.1, hcut.2.2.2.2.1.symm,
   by rw [Finset.union_comm]; exact hcut.2.2.2.2.2.1,
   fun b hb a ha => ⟨(hcut.2.2.2.2.2.2 a ha b hb).2, (hcut.2.2.2.2.2.2 a ha b hb).1⟩⟩

/-- **Exact `1`-Vertex-Cut Cycle Containment Theorem:**
If `(c, A, B)` is a `1`-cut of `D`, then every directed cycle lies entirely in `A ∪ {c}` or
entirely in `B ∪ {c}`. -/
theorem oneCut_dicycle_contained [Fintype V] [DecidableEq V] {D : Digraph V} {c : V}
    {A B : Finset V} (hcut : IsOneCut D c A B) {cyc : List V} (hc : IsDirCycle D cyc) :
    (∀ v ∈ cyc, v ∈ insert c A) ∨ (∀ v ∈ cyc, v ∈ insert c B) := by
  by_contra hnot
  rw [not_or] at hnot
  push Not at hnot
  rcases hnot with ⟨⟨b, hb_cyc, hb_not⟩, ⟨a, ha_cyc, ha_not⟩⟩
  have hb_ne : b ≠ c := fun h => hb_not (h ▸ Finset.mem_insert_self c A)
  have ha_ne : a ≠ c := fun h => ha_not (h ▸ Finset.mem_insert_self c B)
  have hbB : b ∈ B := by
    rcases Finset.mem_union.mp (hcut.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b⟩)
      with h | h
    · exact (hb_not (Finset.mem_insert_of_mem h)).elim
    · exact h
  have haA : a ∈ A := by
    rcases Finset.mem_union.mp (hcut.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩)
      with h | h
    · exact h
    · exact (ha_not (Finset.mem_insert_of_mem h)).elim
  obtain ⟨rest, ⟨hne', hnd', hwalk', hclose'⟩, _, hmem'⟩ := dicycle_rotate hc ha_cyc
  have hb_rest : b ∈ rest := by
    have hb_mem : b ∈ a :: rest := (hmem' b).mpr hb_cyc
    rcases List.mem_cons.mp hb_mem with rfl | h
    · exact (Finset.disjoint_left.mp hcut.2.2.2.2.1 haA hbB).elim
    · exact h
  obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hb_rest
  have hw1 : IsDirWalk D (a :: r₁ ++ [b]) := by
    have hsplit : a :: (r₁ ++ b :: r₂) = (a :: r₁ ++ [b]) ++ r₂ := by simp
    rw [hsplit] at hwalk'
    exact isDirWalk_of_append_left hwalk'
  have hw2 : IsDirWalk D (b :: r₂ ++ [a]) := by
    have hsplit : a :: (r₁ ++ b :: r₂) = (a :: r₁) ++ (b :: r₂) := by simp
    have hbr : IsDirWalk D (b :: r₂) := isDirWalk_of_append_right (hsplit ▸ hwalk')
    have hlast_eq : (b :: r₂).getLast (List.cons_ne_nil b r₂) =
        (a :: (r₁ ++ b :: r₂)).getLast hne' := by
      conv_rhs => rw [List.getLast_cons (by simp)]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b r₂)]
    exact isDirWalk_append_arc (List.cons_ne_nil b r₂) (List.cons_ne_nil a []) hbr trivial
      (by rw [hlast_eq]; simpa using hclose')
  have hc1 : c ∈ a :: r₁ ++ [b] :=
    dirWalk_crossing_oneCut hcut (by simp) hw1 (by simp [haA]) (by simp [hbB])
  have hc2 : c ∈ b :: r₂ ++ [a] :=
    dirWalk_crossing_oneCut (isOneCut_symm hcut) (by simp) hw2 (by simp [hbB]) (by simp [haA])
  have hc_r1 : c ∈ r₁ := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc1
    rcases hc1 with (h | h) | h
    · exact (ha_ne h.symm).elim
    · exact h
    · exact (hb_ne h.symm).elim
  have hc_r2 : c ∈ r₂ := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with (h | h) | h
    · exact (hb_ne h.symm).elim
    · exact h
    · exact (ha_ne h.symm).elim
  have hnd_rest : (r₁ ++ b :: r₂).Nodup := (List.nodup_cons.mp hnd').2
  rw [List.nodup_append] at hnd_rest
  exact hnd_rest.2.2 c hc_r1 c (List.mem_cons_of_mem b hc_r2) rfl

/-- **Minimal Leaf-Side `1`-Cut Existence Theorem:**
Every finite digraph admitting a `1`-cut admits a `1`-cut `(c, A, B)` minimizing `A.card`. -/
theorem exists_minimal_oneCut [Fintype V] [DecidableEq V] {D : Digraph V}
    (hex : ∃ c : V, ∃ A B : Finset V, IsOneCut D c A B) :
    ∃ (c : V) (A B : Finset V),
      IsOneCut D c A B ∧ ∀ c' : V, ∀ A' B' : Finset V, IsOneCut D c' A' B' → A.card ≤ A'.card := by
  let S : Set ℕ := {k : ℕ | ∃ c : V, ∃ A B : Finset V, IsOneCut D c A B ∧ A.card = k}
  have hne : S.Nonempty := by
    rcases hex with ⟨c, A, B, hcut⟩
    exact ⟨A.card, c, A, B, hcut, rfl⟩
  obtain ⟨c, A, B, hcut, hcard⟩ := Nat.sInf_mem hne
  refine ⟨c, A, B, hcut, fun c' A' B' hcut' => ?_⟩
  rw [hcard]
  exact Nat.sInf_le ⟨c', A', B', hcut', rfl⟩

/-- **Leaf-Block Theorem:**
For any minimal `1`-cut `(c, A, B)` (minimizing `A.card`), the induced subdigraph
`D.induce (insert c A)` has NO `1`-cut at all — it is an indecomposable leaf block! -/
theorem exists_minimal_oneCut_leaf_block [Fintype V] [DecidableEq V] {D : Digraph V}
    (hex : ∃ c : V, ∃ A B : Finset V, IsOneCut D c A B) :
    ∃ (c : V) (A B : Finset V),
      IsOneCut D c A B ∧
      (∀ c' : V, ∀ A' B' : Finset V, IsOneCut D c' A' B' → A.card ≤ A'.card) ∧
      ∀ (c' : {v : V // v ∈ insert c A}) (X Y : Finset {v : V // v ∈ insert c A}),
        ¬ IsOneCut (D.induce (insert c A)) c' X Y := by
  obtain ⟨c, A, B, hcut, hmin⟩ := exists_minimal_oneCut hex
  refine ⟨c, A, B, hcut, hmin, fun c' X Y hsub => ?_⟩
  let emb : {v : V // v ∈ insert c A} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let Xv : Finset V := X.map emb
  let Yv : Finset V := Y.map emb
  have hXv_sub : Xv ⊆ insert c A := fun v hv => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
  have hYv_sub : Yv ⊆ insert c A := fun v hv => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hv; exact y.2
  have hdisj_XY : Disjoint Xv Yv := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_map.mp hvX
    obtain ⟨y, hyY, hyx⟩ := Finset.mem_map.mp hvY
    have hEq : x = y := Subtype.ext hyx.symm
    exact Finset.disjoint_left.mp hsub.2.2.2.2.1 hxX (hEq ▸ hyY)
  have hc'_notX : c'.1 ∉ Xv := fun h => by
    obtain ⟨x, hxX, hxc⟩ := Finset.mem_map.mp h
    exact hsub.1 (Subtype.ext hxc ▸ hxX)
  have hc'_notY : c'.1 ∉ Yv := fun h => by
    obtain ⟨y, hyY, hyc⟩ := Finset.mem_map.mp h
    exact hsub.2.1 (Subtype.ext hyc ▸ hyY)
  have hunion_XY : Xv ∪ Yv = (insert c A).erase c'.1 := by
    ext v
    simp only [Finset.mem_union, Finset.mem_erase, Xv, Yv, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨x, hxX, rfl⟩ | ⟨y, hyY, rfl⟩)
      · exact ⟨fun h => hsub.1 (Subtype.ext h ▸ hxX), x.2⟩
      · exact ⟨fun h => hsub.2.1 (Subtype.ext h ▸ hyY), y.2⟩
    · rintro ⟨hvc, hvmem⟩
      have hmem_e : (⟨v, hvmem⟩ : {u : V // u ∈ insert c A}) ∈ Finset.univ.erase c' :=
        Finset.mem_erase.mpr ⟨fun h => hvc (congrArg Subtype.val h), Finset.mem_univ _⟩
      rw [← hsub.2.2.2.2.2.1] at hmem_e
      rcases Finset.mem_union.mp hmem_e with h | h
      · exact Or.inl ⟨⟨v, hvmem⟩, h, rfl⟩
      · exact Or.inr ⟨⟨v, hvmem⟩, h, rfl⟩
  have hno_XY : ∀ x ∈ Xv, ∀ y ∈ Yv, ¬ D.adj x y ∧ ¬ D.adj y x := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact hsub.2.2.2.2.2.2 x' hx' y' hy'
  -- Helper: if `S ⊆ A` is one side of `(c', Xv, Yv)` (avoiding `c`), then `(c', S, other ∪ B)` is a
  -- strictly smaller `1`-cut of `D`, contradicting minimality of `A`!
  have hcontra_of_side : ∀ (S T : Finset V),
      S.Nonempty → T.Nonempty → c'.1 ∉ S → c'.1 ∉ T →
      Disjoint S T → S ∪ T = (insert c A).erase c'.1 →
      c ∉ S → (∀ x ∈ S, ∀ y ∈ T, ¬ D.adj x y ∧ ¬ D.adj y x) → False := by
    intro S T hSne hTne hcS hcT hST hSTu hc_notS hnoST
    have hS_sub_A : S ⊆ A := by
      intro v hv
      have hv_ins : v ∈ insert c A :=
        (Finset.mem_erase.mp (hSTu ▸ Finset.mem_union_left _ hv)).2
      rcases Finset.mem_insert.mp hv_ins with rfl | hvA
      · exact (hc_notS hv).elim
      · exact hvA
    have hS_lt_A : S.card < A.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub_A, fun hEq => ?_⟩)
      by_cases hc'_eq : c'.1 = c
      · obtain ⟨t, ht⟩ := hTne
        have ht_ins := Finset.mem_erase.mp (hSTu ▸ Finset.mem_union_right _ ht)
        have htA : t ∈ A := by
          rcases Finset.mem_insert.mp ht_ins.2 with rfl | h
          · exact (ht_ins.1 hc'_eq.symm).elim
          · exact h
        exact Finset.disjoint_left.mp hST (hEq.symm ▸ htA) ht
      · have hc'A : c'.1 ∈ A := by
          rcases Finset.mem_insert.mp c'.2 with h | h
          · exact (hc'_eq h).elim
          · exact h
        exact hcS (hEq.symm ▸ hc'A)
    have hc'_notB : c'.1 ∉ B := by
      rcases Finset.mem_insert.mp c'.2 with h | h
      · exact h.symm ▸ hcut.2.1
      · exact Finset.disjoint_left.mp hcut.2.2.2.2.1 h
    have hcut_small : IsOneCut D c'.1 S (T ∪ B) := by
      refine ⟨hcS, by simp [hcT, hc'_notB], hSne, hcut.2.2.2.1.mono Finset.subset_union_right, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_union_right]
        exact ⟨hST, Finset.disjoint_of_subset_left hS_sub_A hcut.2.2.2.2.1⟩
      · rw [← Finset.union_assoc, hSTu]
        ext v
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true]
        constructor
        · rintro (⟨hvc', _⟩ | hvB)
          · exact hvc'
          · exact fun h => hc'_notB (h ▸ hvB)
        · intro hvc'
          by_cases hvc : v = c
          · left; exact ⟨hvc', Or.inl hvc⟩
          · rcases Finset.mem_union.mp (hcut.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩)
              with hvA | hvB
            · left; exact ⟨hvc', Or.inr hvA⟩
            · right; exact hvB
      · intro s hs t ht
        rcases Finset.mem_union.mp ht with htT | htB
        · exact hnoST s hs t htT
        · exact hcut.2.2.2.2.2.2 s (hS_sub_A hs) t htB
    have := hmin c'.1 S (T ∪ B) hcut_small
    omega
  by_cases hcX : c ∈ Xv
  · have hc_notY : c ∉ Yv := Finset.disjoint_left.mp hdisj_XY hcX
    exact hcontra_of_side Yv Xv hsub.2.2.2.1.map hsub.2.2.1.map hc'_notY hc'_notX
      hdisj_XY.symm (by rw [Finset.union_comm]; exact hunion_XY) hc_notY
      (fun y hy x hx => ⟨(hno_XY x hx y hy).2, (hno_XY x hx y hy).1⟩)
  · exact hcontra_of_side Xv Yv hsub.2.2.1.map hsub.2.2.2.1.map hc'_notX hc'_notY
      hdisj_XY hunion_XY hcX hno_XY

/-! ### Section 4.2: Exact `2`-Vertex-Cut (`{a, b}`) Cycle Decomposition, Distance Formula & Gadget Replacement -/

/-- A `2`-vertex cut `(a, b, A, B)` partitioning `V` into `{a, b} ⊔ A ⊔ B` with `a ≠ b`,
nonempty `A, B`, and no arcs between `A` and `B` in either direction. -/
def IsTwoCut [Fintype V] [DecidableEq V] (D : Digraph V) (a b : V) (A B : Finset V) : Prop :=
  a ≠ b ∧ a ∉ A ∧ b ∉ A ∧ a ∉ B ∧ b ∉ B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
  A ∪ B = (Finset.univ.erase a).erase b ∧
  ∀ u ∈ A, ∀ v ∈ B, ¬ D.adj u v ∧ ¬ D.adj v u

/-- Simple directed `u → v` path whose internal vertices all lie in `S`. -/
def IsInternalPathIn (D : Digraph V) (S : Finset V) (u v : V) (p : List V) : Prop :=
  IsDirPath D u v p ∧ ∀ x ∈ p, x ≠ u → x ≠ v → x ∈ S

/-- Simple directed `u → v` path with at least one internal vertex, all internal vertices in `S`. -/
def IsCrossingPathIn (D : Digraph V) (S : Finset V) (u v : V) (p : List V) : Prop :=
  IsInternalPathIn D S u v p ∧ 3 ≤ p.length

lemma isTwoCut_symm_sides [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V} {A B : Finset V}
    (hcut : IsTwoCut D a b A B) : IsTwoCut D a b B A :=
  ⟨hcut.1, hcut.2.2.2.1, hcut.2.2.2.2.1, hcut.2.1, hcut.2.2.1,
   hcut.2.2.2.2.2.2.1, hcut.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.1.symm,
   by rw [Finset.union_comm]; exact hcut.2.2.2.2.2.2.2.2.1,
   fun v hv u hu => ⟨(hcut.2.2.2.2.2.2.2.2.2 u hu v hv).2, (hcut.2.2.2.2.2.2.2.2.2 u hu v hv).1⟩⟩

lemma isTwoCut_swap_ab [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V} {A B : Finset V}
    (hcut : IsTwoCut D a b A B) : IsTwoCut D b a A B :=
  ⟨hcut.1.symm, hcut.2.2.1, hcut.2.1, hcut.2.2.2.2.1, hcut.2.2.2.1,
   hcut.2.2.2.2.2.1, hcut.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.1,
   by rw [Finset.erase_right_comm]; exact hcut.2.2.2.2.2.2.2.2.1,
   hcut.2.2.2.2.2.2.2.2.2⟩

/-- Every directed walk from `A` to `B` across a `2`-cut `(a, b, A, B)` hits `a` or `b`. -/
lemma dirWalk_crossing_twoCut [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V}
    {A B : Finset V} (hcut : IsTwoCut D a b A B) :
    ∀ {p : List V} (hp : p ≠ []), IsDirWalk D p → p.head hp ∈ A → p.getLast hp ∈ B →
      a ∈ p ∨ b ∈ p := by
  intro p
  induction p with
  | nil => intro hp; exact (hp rfl).elim
  | cons x r ih =>
    intro hp hw hxA hlastB
    cases r with
    | nil =>
      simp only [List.head_cons] at hxA
      simp only [List.getLast_singleton] at hlastB
      exact (Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 hxA hlastB).elim
    | cons y rest =>
      simp only [List.head_cons] at hxA
      simp only [List.getLast_cons (List.cons_ne_nil y rest)] at hlastB
      by_cases hya : y = a
      · exact Or.inl (List.mem_cons_of_mem x (hya ▸ List.mem_cons_self ..))
      · by_cases hyb : y = b
        · exact Or.inr (List.mem_cons_of_mem x (hyb ▸ List.mem_cons_self ..))
        · have hyAB : y ∈ A ∪ B := hcut.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, Finset.mem_univ y⟩⟩
          rcases Finset.mem_union.mp hyAB with hyA | hyB
          · rcases ih (List.cons_ne_nil y rest) hw.2 hyA hlastB with h | h
            · exact Or.inl (List.mem_cons_of_mem x h)
            · exact Or.inr (List.mem_cons_of_mem x h)
          · exact ((hcut.2.2.2.2.2.2.2.2.2 x hxA y hyB).1 hw.1).elim

/-- Any directed walk staying inside `A ∪ B` lies wholly in `A` or wholly in `B`. -/
lemma dirWalk_in_union_side [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V}
    {A B : Finset V} (hcut : IsTwoCut D a b A B) :
    ∀ {l : List V}, IsDirWalk D l → (∀ x ∈ l, x ∈ A ∨ x ∈ B) →
      (∀ x ∈ l, x ∈ A) ∨ (∀ x ∈ l, x ∈ B) := by
  intro l
  induction l with
  | nil => intro _ _; exact Or.inl (fun _ h => (List.not_mem_nil h).elim)
  | cons x r ih =>
    intro hw hmem
    cases r with
    | nil =>
      rcases hmem x (List.mem_cons_self ..) with hxA | hxB
      · exact Or.inl fun z hz => (List.mem_singleton.mp hz) ▸ hxA
      · exact Or.inr fun z hz => (List.mem_singleton.mp hz) ▸ hxB
    | cons y rest =>
      have hih := ih hw.2 (fun z hz => hmem z (List.mem_cons_of_mem x hz))
      rcases hmem x (List.mem_cons_self ..) with hxA | hxB
      · rcases hih with hrA | hrB
        · exact Or.inl fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hxA
            · exact hrA z hz'
        · exact ((hcut.2.2.2.2.2.2.2.2.2 x hxA y (hrB y (List.mem_cons_self ..))).1 hw.1).elim
      · rcases hih with hrA | hrB
        · exact ((hcut.2.2.2.2.2.2.2.2.2 y (hrA y (List.mem_cons_self ..)) x hxB).2 hw.1).elim
        · exact Or.inr fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hxB
            · exact hrB z hz'

/-- **Exact `2`-Vertex-Cut Crossing-Cycle Decomposition Theorem:**
If `(a, b, A, B)` is a `2`-cut of `D` and `cyc` is a directed cycle visiting both `A` and `B`,
then BOTH `a ∈ cyc` and `b ∈ cyc`, and `cyc` decomposes uniquely into an `a → b` crossing path
through one side plus a `b → a` crossing path through the other side, with exact additive length
`cyc.length = (pA.length - 1) + (pB.length - 1)`. -/
theorem twoCut_crossing_dicycle_decomp [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V}
    {A B : Finset V} (hcut : IsTwoCut D a b A B) {cyc : List V} (hc : IsDirCycle D cyc)
    (hA : ∃ u ∈ cyc, u ∈ A) (hB : ∃ v ∈ cyc, v ∈ B) :
    (a ∈ cyc ∧ b ∈ cyc) ∧
    ((∃ pA pB : List V, IsCrossingPathIn D A a b pA ∧ IsCrossingPathIn D B b a pB ∧
        cyc.length = (pA.length - 1) + (pB.length - 1)) ∨
     (∃ pA pB : List V, IsCrossingPathIn D A b a pA ∧ IsCrossingPathIn D B a b pB ∧
        cyc.length = (pA.length - 1) + (pB.length - 1))) := by
  have hmem_ab : a ∈ cyc ∧ b ∈ cyc := by
    have hhit : ∀ {x y : V}, IsTwoCut D x y A B → x ∈ cyc := by
      intro x y hcut'
      by_contra hx_not
      obtain ⟨u, hu_cyc, huA⟩ := hA
      obtain ⟨v, hv_cyc, hvB⟩ := hB
      obtain ⟨rest, ⟨hne', hnd', hwalk', hclose'⟩, _, hmem'⟩ := dicycle_rotate hc hu_cyc
      have hv_rest : v ∈ rest := by
        rcases List.mem_cons.mp ((hmem' v).mpr hv_cyc) with rfl | h
        · exact (Finset.disjoint_left.mp hcut'.2.2.2.2.2.2.2.1 huA hvB).elim
        · exact h
      obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hv_rest
      have hw1 : IsDirWalk D (u :: r₁ ++ [v]) := by
        have hs : u :: (r₁ ++ v :: r₂) = (u :: r₁ ++ [v]) ++ r₂ := by simp
        exact isDirWalk_of_append_left (hs ▸ hwalk')
      have hw2 : IsDirWalk D (v :: r₂ ++ [u]) := by
        have hs : u :: (r₁ ++ v :: r₂) = (u :: r₁) ++ (v :: r₂) := by simp
        have hvr : IsDirWalk D (v :: r₂) := isDirWalk_of_append_right (hs ▸ hwalk')
        have hlast_eq : (v :: r₂).getLast (List.cons_ne_nil v r₂) =
            (u :: (r₁ ++ v :: r₂)).getLast hne' := by
          conv_rhs => rw [List.getLast_cons (by simp)]
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v r₂)]
        exact isDirWalk_append_arc (List.cons_ne_nil v r₂) (List.cons_ne_nil u []) hvr trivial
          (by rw [hlast_eq]; simpa using hclose')
      have hy1 : y ∈ r₁ := by
        rcases dirWalk_crossing_twoCut hcut' (by simp) hw1 (by simp [huA]) (by simp [hvB]) with hx | hy
        · exfalso
          apply hx_not
          rw [← hmem' x]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          tauto
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (h | h) | h
          · exact (hcut'.2.2.1 (h ▸ huA)).elim
          · exact h
          · exact (hcut'.2.2.2.2.1 (h ▸ hvB)).elim
      have hy2 : y ∈ r₂ := by
        rcases dirWalk_crossing_twoCut (isTwoCut_symm_sides hcut') (by simp) hw2 (by simp [hvB]) (by simp [huA]) with hx | hy
        · exfalso
          apply hx_not
          rw [← hmem' x]
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          tauto
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (h | h) | h
          · exact (hcut'.2.2.2.2.1 (h ▸ hvB)).elim
          · exact h
          · exact (hcut'.2.2.1 (h ▸ huA)).elim
      have hnd_rest := (List.nodup_cons.mp hnd').2
      rw [List.nodup_append] at hnd_rest
      exact hnd_rest.2.2 y hy1 y (List.mem_cons_of_mem v hy2) rfl
    exact ⟨hhit hcut, hhit (isTwoCut_swap_ab hcut)⟩
  refine ⟨hmem_ab, ?_⟩
  obtain ⟨rest, ⟨hne', hnd', hwalk', hclose'⟩, hlen', hmem'⟩ := dicycle_rotate hc hmem_ab.1
  have hb_rest : b ∈ rest := by
    rcases List.mem_cons.mp ((hmem' b).mpr hmem_ab.2) with h | h
    · exact (hcut.1 h.symm).elim
    · exact h
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hb_rest
  let p₁ : List V := a :: s₁ ++ [b]
  let p₂ : List V := b :: s₂ ++ [a]
  have hp₁_walk : IsDirWalk D p₁ := by
    have hs : a :: (s₁ ++ b :: s₂) = p₁ ++ s₂ := by simp [p₁]
    exact isDirWalk_of_append_left (hs ▸ hwalk')
  have hp₂_walk : IsDirWalk D p₂ := by
    have hs : a :: (s₁ ++ b :: s₂) = (a :: s₁) ++ (b :: s₂) := by simp
    have hbr : IsDirWalk D (b :: s₂) := isDirWalk_of_append_right (hs ▸ hwalk')
    have hlast_eq : (b :: s₂).getLast (List.cons_ne_nil b s₂) =
        (a :: (s₁ ++ b :: s₂)).getLast hne' := by
      conv_rhs => rw [List.getLast_cons (by simp)]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b s₂)]
    exact isDirWalk_append_arc (List.cons_ne_nil b s₂) (List.cons_ne_nil a []) hbr trivial
      (by rw [hlast_eq]; simpa using hclose')
  have hnd_s : a ∉ s₁ ∧ a ∉ s₂ ∧ b ∉ s₁ ∧ b ∉ s₂ ∧ s₁.Nodup ∧ s₂.Nodup := by
    rw [List.nodup_cons] at hnd'
    have hna : a ∉ s₁ ++ b :: s₂ := hnd'.1
    have hnd_app := List.nodup_append.mp hnd'.2
    have hnd_b := List.nodup_cons.mp hnd_app.2.1
    refine ⟨fun h => hna (List.mem_append_left _ h),
            fun h => hna (List.mem_append_right _ (List.mem_cons_of_mem b h)),
            fun h => hnd_app.2.2 b h b (List.mem_cons_self ..) rfl,
            hnd_b.1, hnd_app.1, hnd_b.2⟩
  have hp₁_nd : p₁.Nodup := by
    change ((a :: s₁) ++ [b]).Nodup
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨hnd_s.1, hnd_s.2.2.2.2.1⟩, List.nodup_singleton b, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton.mp hy] at hxy
    subst hxy
    rcases List.mem_cons.mp hx with h | h
    · exact hcut.1 h.symm
    · exact hnd_s.2.2.1 h
  have hp₂_nd : p₂.Nodup := by
    change ((b :: s₂) ++ [a]).Nodup
    rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨hnd_s.2.2.2.1, hnd_s.2.2.2.2.2⟩, List.nodup_singleton a, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton.mp hy] at hxy
    subst hxy
    rcases List.mem_cons.mp hx with h | h
    · exact hcut.1 h
    · exact hnd_s.2.1 h
  have hp₁_path : IsDirPath D a b p₁ := ⟨by simp [p₁], hp₁_nd, hp₁_walk, rfl, by simp [p₁]⟩
  have hp₂_path : IsDirPath D b a p₂ := ⟨by simp [p₂], hp₂_nd, hp₂_walk, rfl, by simp [p₂]⟩
  have hs₁_walk : IsDirWalk D s₁ := by
    have h1 : p₁ = a :: (s₁ ++ [b]) := rfl
    cases s₁ with
    | nil => trivial
    | cons _ _ => exact isDirWalk_of_append_left (h1 ▸ hp₁_walk).2
  have hs₂_walk : IsDirWalk D s₂ := by
    have h2 : p₂ = b :: (s₂ ++ [a]) := rfl
    cases s₂ with
    | nil => trivial
    | cons _ _ => exact isDirWalk_of_append_left (h2 ▸ hp₂_walk).2
  have hs₁_in_AB : ∀ x ∈ s₁, x ∈ A ∨ x ∈ B := fun x hx =>
    Finset.mem_union.mp (hcut.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr
      ⟨fun h => hnd_s.2.2.1 (h ▸ hx), Finset.mem_erase.mpr
        ⟨fun h => hnd_s.1 (h ▸ hx), Finset.mem_univ x⟩⟩)
  have hs₂_in_AB : ∀ x ∈ s₂, x ∈ A ∨ x ∈ B := fun x hx =>
    Finset.mem_union.mp (hcut.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr
      ⟨fun h => hnd_s.2.2.2.1 (h ▸ hx), Finset.mem_erase.mpr
        ⟨fun h => hnd_s.2.1 (h ▸ hx), Finset.mem_univ x⟩⟩)
  have hlen_sum : cyc.length = (p₁.length - 1) + (p₂.length - 1) := by
    have h1 : (a :: (s₁ ++ b :: s₂)).length = s₁.length + s₂.length + 2 := by simp; omega
    have h2 : p₁.length = s₁.length + 2 := by simp [p₁]
    have h3 : p₂.length = s₂.length + 2 := by simp [p₂]
    omega
  obtain ⟨u, hu_cyc, huA⟩ := hA
  obtain ⟨v, hv_cyc, hvB⟩ := hB
  have hu_s : u ∈ s₁ ∨ u ∈ s₂ := by
    have hu_m := (hmem' u).mpr hu_cyc
    simp only [List.mem_cons, List.mem_append] at hu_m
    rcases hu_m with rfl | h | rfl | h
    · exact (hcut.2.1 huA).elim
    · exact Or.inl h
    · exact (hcut.2.2.1 huA).elim
    · exact Or.inr h
  have hv_s : v ∈ s₁ ∨ v ∈ s₂ := by
    have hv_m := (hmem' v).mpr hv_cyc
    simp only [List.mem_cons, List.mem_append] at hv_m
    rcases hv_m with rfl | h | rfl | h
    · exact (hcut.2.2.2.1 hvB).elim
    · exact Or.inl h
    · exact (hcut.2.2.2.2.1 hvB).elim
    · exact Or.inr h
  rcases dirWalk_in_union_side hcut hs₁_walk hs₁_in_AB with hs₁A | hs₁B <;>
    rcases dirWalk_in_union_side hcut hs₂_walk hs₂_in_AB with hs₂A | hs₂B
  · exfalso
    rcases hv_s with h | h
    · exact Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 (hs₁A v h) hvB
    · exact Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 (hs₂A v h) hvB
  · left
    have hs₁_ne : 1 ≤ s₁.length := by
      rcases hu_s with h | h
      · exact List.length_pos_iff_exists_mem.mpr ⟨u, h⟩
      · exact (Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 huA (hs₂B u h)).elim
    have hs₂_ne : 1 ≤ s₂.length := by
      rcases hv_s with h | h
      · exact (Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 (hs₁A v h) hvB).elim
      · exact List.length_pos_iff_exists_mem.mpr ⟨v, h⟩
    refine ⟨p₁, p₂, ⟨⟨hp₁_path, fun x hx hxa hxb => ?_⟩, by simp [p₁]; omega⟩,
      ⟨⟨hp₂_path, fun x hx hxb hxa => ?_⟩, by simp [p₂]; omega⟩, hlen_sum⟩
    · simp only [p₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | h) | rfl
      · exact (hxa rfl).elim
      · exact hs₁A x h
      · exact (hxb rfl).elim
    · simp only [p₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | h) | rfl
      · exact (hxb rfl).elim
      · exact hs₂B x h
      · exact (hxa rfl).elim
  · right
    have hs₁_ne : 1 ≤ s₁.length := by
      rcases hv_s with h | h
      · exact List.length_pos_iff_exists_mem.mpr ⟨v, h⟩
      · exact (Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 (hs₂A v h) hvB).elim
    have hs₂_ne : 1 ≤ s₂.length := by
      rcases hu_s with h | h
      · exact (Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 huA (hs₁B u h)).elim
      · exact List.length_pos_iff_exists_mem.mpr ⟨u, h⟩
    refine ⟨p₂, p₁, ⟨⟨hp₂_path, fun x hx hxb hxa => ?_⟩, by simp [p₂]; omega⟩,
      ⟨⟨hp₁_path, fun x hx hxa hxb => ?_⟩, by simp [p₁]; omega⟩, by omega⟩
    · simp only [p₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | h) | rfl
      · exact (hxb rfl).elim
      · exact hs₂A x h
      · exact (hxa rfl).elim
    · simp only [p₁, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | h) | rfl
      · exact (hxa rfl).elim
      · exact hs₁B x h
      · exact (hxb rfl).elim
  · exfalso
    rcases hu_s with h | h
    · exact Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 huA (hs₁B u h)
    · exact Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 huA (hs₂B u h)

/-- **Exact `2`-Cut Gluing Theorem:**
Gluing an `a → b` crossing path through `A` with a `b → a` crossing path through `B` yields a
simple directed cycle visiting both `A` and `B` of exact length `(pA.length - 1) + (pB.length - 1)`. -/
theorem twoCut_glue_paths_to_dicycle [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V}
    {A B : Finset V} (hcut : IsTwoCut D a b A B) {pA pB : List V}
    (hpA : IsCrossingPathIn D A a b pA) (hpB : IsCrossingPathIn D B b a pB) :
    let cyc := pA.dropLast ++ pB.dropLast
    IsDirCycle D cyc ∧
    (∃ u ∈ cyc, u ∈ A) ∧
    (∃ v ∈ cyc, v ∈ B) ∧
    cyc.length = (pA.length - 1) + (pB.length - 1) := by
  rcases hpA with ⟨⟨⟨hAne, hAnd, hAw, hAhead, hAlast⟩, hAint⟩, hAlen⟩
  rcases hpB with ⟨⟨⟨hBne, hBnd, hBw, hBhead, hBlast⟩, hBint⟩, hBlen⟩
  have hAdrop_ne : pA.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hBdrop_ne : pB.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  let cyc : List V := pA.dropLast ++ pB.dropLast
  have hcyc_ne : cyc ≠ [] := List.append_ne_nil_of_left_ne_nil hAdrop_ne _
  have hnd_cyc : cyc.Nodup := by
    rw [List.nodup_append]
    refine ⟨hAnd.sublist (List.dropLast_sublist pA), hBnd.sublist (List.dropLast_sublist pB), ?_⟩
    intro x hxA y hyB hxy
    subst hxy
    have hx_inA : x ∈ pA := List.dropLast_subset pA hxA
    have hx_inB : x ∈ pB := List.dropLast_subset pB hyB
    have hx_ne_b : x ≠ b := by
      intro hxb; subst hxb
      have hsp := List.dropLast_append_getLast hAne
      rw [← hsp, List.nodup_append] at hAnd
      exact hAnd.2.2 x hxA (pA.getLast hAne) (List.mem_singleton_self _) hAlast.symm
    have hx_ne_a : x ≠ a := by
      intro hxa; subst hxa
      have hsp := List.dropLast_append_getLast hBne
      rw [← hsp, List.nodup_append] at hBnd
      exact hBnd.2.2 x hyB (pB.getLast hBne) (List.mem_singleton_self _) hBlast.symm
    exact Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 (hAint x hx_inA hx_ne_a hx_ne_b)
      (hBint x hx_inB hx_ne_b hx_ne_a)
  have hwalk_cyc : IsDirWalk D cyc := by
    have h1 : IsDirWalk D (pA.dropLast ++ pB) :=
      isDirWalk_dropLast_append hAne hBne hAw hBw (hAlast.trans hBhead.symm)
    have hsp : pA.dropLast ++ pB = cyc ++ [pB.getLast hBne] := by
      dsimp only [cyc]; rw [List.append_assoc, List.dropLast_append_getLast hBne]
    exact isDirWalk_of_append_left (hsp ▸ h1)
  have hclose_cyc : D.adj (cyc.getLast hcyc_ne) (cyc.head hcyc_ne) := by
    have hlast_cyc : cyc.getLast hcyc_ne = pB.dropLast.getLast hBdrop_ne :=
      List.getLast_append_of_ne_nil hcyc_ne hBdrop_ne
    have hhead_cyc : cyc.head hcyc_ne = a := by
      rw [List.head_append_of_ne_nil hAdrop_ne]
      cases pA with
      | nil => exact (hAne rfl).elim
      | cons x r =>
        cases r with
        | nil => simp at hAlen
        | cons y rest =>
          simp only [List.head_cons] at hAhead
          simp [List.dropLast_cons_of_ne_nil, hAhead]
    rw [hlast_cyc, hhead_cyc]
    have hspB : pB = pB.dropLast.dropLast ++ pB.dropLast.getLast hBdrop_ne :: a :: [] := by
      have h1 := (List.dropLast_append_getLast hBne).symm
      have h2 := (List.dropLast_append_getLast hBdrop_ne).symm
      rw [hBlast] at h1
      conv_lhs => rw [h1, h2]
      simp
    rw [hspB] at hBw
    exact isDirWalk_adj_of_cons_append hBw
  have hexA : ∃ u ∈ cyc, u ∈ A := by
    cases pA with
    | nil => exact (hAne rfl).elim
    | cons x r =>
      cases r with
      | nil => simp at hAlen
      | cons y rest =>
        cases rest with
        | nil => simp at hAlen
        | cons z rest' =>
          have hy_drop : y ∈ (x :: y :: z :: rest').dropLast := by
            simp [List.dropLast_cons_of_ne_nil]
          have hy_mem : y ∈ x :: y :: z :: rest' := List.mem_cons_of_mem x (List.mem_cons_self ..)
          have hya : y ≠ a := by
            simp only [List.head_cons] at hAhead
            intro h; exact (List.nodup_cons.mp hAnd).1 (hAhead ▸ h ▸ List.mem_cons_self ..)
          have hyb : y ≠ b := by
            intro h
            have hlast_in : b ∈ z :: rest' := by
              rw [← hAlast]
              simp only [List.getLast_cons (List.cons_ne_nil y _),
                List.getLast_cons (List.cons_ne_nil z rest')]
              exact List.getLast_mem (List.cons_ne_nil z rest')
            exact (List.nodup_cons.mp (List.nodup_cons.mp hAnd).2).1 (h ▸ hlast_in)
          exact ⟨y, List.mem_append_left _ hy_drop, hAint y hy_mem hya hyb⟩
  have hexB : ∃ v ∈ cyc, v ∈ B := by
    cases pB with
    | nil => exact (hBne rfl).elim
    | cons x r =>
      cases r with
      | nil => simp at hBlen
      | cons y rest =>
        cases rest with
        | nil => simp at hBlen
        | cons z rest' =>
          have hy_drop : y ∈ (x :: y :: z :: rest').dropLast := by
            simp [List.dropLast_cons_of_ne_nil]
          have hy_mem : y ∈ x :: y :: z :: rest' := List.mem_cons_of_mem x (List.mem_cons_self ..)
          have hyb : y ≠ b := by
            simp only [List.head_cons] at hBhead
            intro h; exact (List.nodup_cons.mp hBnd).1 (hBhead ▸ h ▸ List.mem_cons_self ..)
          have hya : y ≠ a := by
            intro h
            have hlast_in : a ∈ z :: rest' := by
              rw [← hBlast]
              simp only [List.getLast_cons (List.cons_ne_nil y _),
                List.getLast_cons (List.cons_ne_nil z rest')]
              exact List.getLast_mem (List.cons_ne_nil z rest')
            exact (List.nodup_cons.mp (List.nodup_cons.mp hBnd).2).1 (h ▸ hlast_in)
          exact ⟨y, List.mem_append_right _ hy_drop, hBint y hy_mem hyb hya⟩
  exact ⟨⟨hcyc_ne, hnd_cyc, hwalk_cyc, hclose_cyc⟩, hexA, hexB, by simp⟩

/-- Minimum length (in `ENat = WithTop ℕ`) of a crossing `u → v` path through internal vertices `S`. -/
noncomputable def distThrough (D : Digraph V) (S : Finset V) (u v : V) : ENat :=
  sInf {d : ENat | ∃ p : List V, IsCrossingPathIn D S u v p ∧ d = ((p.length - 1 : ℕ) : ENat)}

/-- Minimum length (in `ENat`) of a directed cycle visiting both `A` and `B`. -/
noncomputable def minCrossingCycleLen (D : Digraph V) (A B : Finset V) : ENat :=
  sInf {d : ENat | ∃ c : List V, IsDirCycle D c ∧ (∃ u ∈ c, u ∈ A) ∧ (∃ v ∈ c, v ∈ B) ∧
    d = (c.length : ENat)}

/-- Directed girth (minimum directed cycle length in `ENat`; `⊤` if acyclic). -/
noncomputable def dirGirth (D : Digraph V) : ENat :=
  sInf {d : ENat | ∃ c : List V, IsDirCycle D c ∧ d = (c.length : ENat)}

/-- Elementary `ENat` infimum-addition bound: `d ≤ sInf S₁ + sInf S₂` whenever `d ≤ x + y` for all
`x ∈ S₁, y ∈ S₂`. -/
private lemma enat_le_sInf_add_sInf {S₁ S₂ : Set ENat} {d : ENat}
    (h : ∀ x ∈ S₁, ∀ y ∈ S₂, d ≤ x + y) : d ≤ sInf S₁ + sInf S₂ := by
  have hmem : ∀ (S : Set ENat), sInf S ≠ ⊤ → sInf S ∈ S := by
    intro S hnt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
    rw [← hn]
    by_contra hnot
    have hge : ((n + 1 : ℕ) : ENat) ≤ sInf S := by
      refine le_sInf fun x hx => ?_
      have hnx : (n : ENat) ≤ x := hn.symm ▸ sInf_le hx
      have hne : x ≠ (n : ENat) := fun hEq => hnot (hEq ▸ hx)
      cases x with
      | top => exact le_top
      | coe m =>
        have hnm : n < m := lt_of_le_of_ne (Nat.cast_le.mp hnx) (fun hEq => hne (by rw [hEq]))
        exact Nat.cast_le.mpr hnm
    rw [← hn] at hge
    have : n + 1 ≤ n := Nat.cast_le.mp hge
    omega
  by_cases h1 : sInf S₁ = ⊤
  · rw [h1, top_add]; exact le_top
  · by_cases h2 : sInf S₂ = ⊤
    · rw [h2, add_top]; exact le_top
    · exact h _ (hmem S₁ h1) _ (hmem S₂ h2)

/-- **Exact Minimum Crossing-Cycle Length Formula for `2`-Cuts:**
For every `2`-cut `(a, b, A, B)` of `D`,
`minCrossingCycleLen D A B = min (distThrough D A a b + distThrough D B b a) (distThrough D A b a + distThrough D B a b)`. -/
theorem twoCut_min_crossing_dicycle_length [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V}
    {A B : Finset V} (hcut : IsTwoCut D a b A B) :
    minCrossingCycleLen D A B =
      min (distThrough D A a b + distThrough D B b a)
          (distThrough D A b a + distThrough D B a b) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · refine enat_le_sInf_add_sInf ?_
      rintro _ ⟨pA, hpA, rfl⟩ _ ⟨pB, hpB, rfl⟩
      obtain ⟨hcyc, hA, hB, hlen⟩ := twoCut_glue_paths_to_dicycle hcut hpA hpB
      refine sInf_le ⟨_, hcyc, hA, hB, ?_⟩
      exact_mod_cast hlen.symm
    · refine enat_le_sInf_add_sInf ?_
      rintro _ ⟨pA, hpA, rfl⟩ _ ⟨pB, hpB, rfl⟩
      obtain ⟨hcyc, hA, hB, hlen⟩ := twoCut_glue_paths_to_dicycle (isTwoCut_swap_ab hcut) hpA hpB
      refine sInf_le ⟨_, hcyc, hA, hB, ?_⟩
      exact_mod_cast hlen.symm
  · refine le_sInf ?_
    rintro _ ⟨cyc, hcyc, hA, hB, rfl⟩
    rcases (twoCut_crossing_dicycle_decomp hcut hcyc hA hB).2 with
      ⟨pA, pB, hpA, hpB, hlen⟩ | ⟨pA, pB, hpA, hpB, hlen⟩
    · refine le_trans (min_le_left _ _) ?_
      have h1 : distThrough D A a b ≤ ((pA.length - 1 : ℕ) : ENat) := sInf_le ⟨pA, hpA, rfl⟩
      have h2 : distThrough D B b a ≤ ((pB.length - 1 : ℕ) : ENat) := sInf_le ⟨pB, hpB, rfl⟩
      calc distThrough D A a b + distThrough D B b a
          ≤ ((pA.length - 1 : ℕ) : ENat) + ((pB.length - 1 : ℕ) : ENat) := add_le_add h1 h2
        _ = (cyc.length : ENat) := by exact_mod_cast hlen.symm
    · refine le_trans (min_le_right _ _) ?_
      have h1 : distThrough D A b a ≤ ((pA.length - 1 : ℕ) : ENat) := sInf_le ⟨pA, hpA, rfl⟩
      have h2 : distThrough D B a b ≤ ((pB.length - 1 : ℕ) : ENat) := sInf_le ⟨pB, hpB, rfl⟩
      calc distThrough D A b a + distThrough D B a b
          ≤ ((pA.length - 1 : ℕ) : ENat) + ((pB.length - 1 : ℕ) : ENat) := add_le_add h1 h2
        _ = (cyc.length : ENat) := by exact_mod_cast hlen.symm

/-- **Exact Global Girth Decomposition Formula for `2`-Cuts:**
`dirGirth D = min (min (dirGirth D[A ∪ {a, b}]) (dirGirth D[B ∪ {a, b}])) (min (dist_A(a, b) + dist_B(b, a)) (dist_A(b, a) + dist_B(a, b)))`. -/
theorem twoCut_girth_formula [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V}
    {A B : Finset V} (hcut : IsTwoCut D a b A B) :
    dirGirth D =
      min (min (dirGirth (D.induce (insert a (insert b A))))
               (dirGirth (D.induce (insert a (insert b B)))))
          (min (distThrough D A a b + distThrough D B b a)
               (distThrough D A b a + distThrough D B a b)) := by
  rw [← twoCut_min_crossing_dicycle_length hcut]
  have hlift_ind : ∀ (S : Finset V) (c : List {v : V // v ∈ S}),
      IsDirCycle (D.induce S) c → IsDirCycle D (c.map Subtype.val) := by
    intro S c ⟨hne, hnd, hw, hclose⟩
    refine ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h),
      hnd.map Subtype.val_injective, ?_, ?_⟩
    · clear hclose hnd hne
      induction c with
      | nil => trivial
      | cons x r ih =>
        cases r with
        | nil => trivial
        | cons y rest => exact ⟨hw.1, ih hw.2⟩
    · rw [List.getLast_map, List.head_map]; exact hclose
  have hdrop_ind : ∀ (S : Finset V) (c : List V),
      IsDirCycle D c → (∀ x ∈ c, x ∈ S) →
      ∃ c' : List {v : V // v ∈ S}, IsDirCycle (D.induce S) c' ∧ c'.length = c.length := by
    intro S c ⟨hne, hnd, hw, hclose⟩ hsub
    let c' : List {v : V // v ∈ S} := c.attach.map fun x => ⟨x.1, hsub x.1 x.2⟩
    have hc'_map : c'.map Subtype.val = c := by
      simp [c', List.map_map, Function.comp_def]
    have hc'_ne : c' ≠ [] := by intro h; exact hne (by simpa [h] using hc'_map.symm)
    have hc'_nd : c'.Nodup := by
      have : (c'.map Subtype.val).Nodup := hc'_map ▸ hnd
      exact List.Nodup.of_map Subtype.val this
    have hc'_walk : IsDirWalk (D.induce S) c' := by
      have haux : ∀ (l : List {v : V // v ∈ S}), IsDirWalk D (l.map Subtype.val) →
          IsDirWalk (D.induce S) l := by
        intro l
        induction l with
        | nil => intro _; trivial
        | cons x r ih =>
          cases r with
          | nil => intro _; trivial
          | cons y rest => intro h; exact ⟨h.1, ih h.2⟩
      exact haux c' (hc'_map ▸ hw)
    have hc'_close : (D.induce S).adj (c'.getLast hc'_ne) (c'.head hc'_ne) := by
      change D.adj (c'.getLast hc'_ne).1 (c'.head hc'_ne).1
      have hmap_ne : c'.map Subtype.val ≠ [] := by rw [hc'_map]; exact hne
      have hgl : (c'.getLast hc'_ne).1 = (c'.map Subtype.val).getLast hmap_ne :=
        (List.getLast_map (f := Subtype.val) (l := c') hmap_ne).symm
      have hhd : (c'.head hc'_ne).1 = (c'.map Subtype.val).head hmap_ne :=
        (List.head_map (f := Subtype.val) (l := c') hmap_ne).symm
      rw [hgl, hhd]
      simpa [hc'_map] using hclose
    exact ⟨c', ⟨hc'_ne, hc'_nd, hc'_walk, hc'_close⟩, by simp [c']⟩
  apply le_antisymm
  · refine le_min (le_min ?_ ?_) ?_
    · refine le_sInf ?_
      rintro _ ⟨c, hc, rfl⟩
      exact sInf_le ⟨c.map Subtype.val, hlift_ind _ c hc, by simp⟩
    · refine le_sInf ?_
      rintro _ ⟨c, hc, rfl⟩
      exact sInf_le ⟨c.map Subtype.val, hlift_ind _ c hc, by simp⟩
    · refine le_sInf ?_
      rintro _ ⟨c, hc, _, _, rfl⟩
      exact sInf_le ⟨c, hc, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨c, hc, rfl⟩
    by_cases hA : ∃ u ∈ c, u ∈ A
    · by_cases hB : ∃ v ∈ c, v ∈ B
      · exact le_trans (min_le_right _ _) (sInf_le ⟨c, hc, hA, hB, rfl⟩)
      · push Not at hB
        have hsub : ∀ x ∈ c, x ∈ insert a (insert b A) := by
          intro x hx
          by_cases hxa : x = a
          · rw [hxa]; exact Finset.mem_insert_self a _
          · by_cases hxb : x = b
            · rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b A)
            · rcases Finset.mem_union.mp (hcut.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr
                ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩) with hxA | hxB
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxA)
              · exact (hB x hx hxB).elim
        obtain ⟨c', hc', hlen'⟩ := hdrop_ind _ c hc hsub
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
          (sInf_le ⟨c', hc', by rw [hlen']⟩)
    · push Not at hA
      have hsub : ∀ x ∈ c, x ∈ insert a (insert b B) := by
        intro x hx
        by_cases hxa : x = a
        · rw [hxa]; exact Finset.mem_insert_self a _
        · by_cases hxb : x = b
          · rw [hxb]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b B)
          · rcases Finset.mem_union.mp (hcut.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_erase.mpr
              ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩) with hxA | hxB
            · exact (hA x hx hxA).elim
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxB)
      obtain ⟨c', hc', hlen'⟩ := hdrop_ind _ c hc hsub
      exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _))
        (sInf_le ⟨c', hc', by rw [hlen']⟩)

/-- **Distance-Preserving `2`-Cut Gadget Replacement Theorem (Arbitrary Vertex Types `V₁, V₂`):**
Replacing the `B₁`-side of a `2`-cut `(a₁, b₁, A₁, B₁)` in `D₁` by ANY gadget `B₂` in `D₂` with
matching `A`-block girth and `A`-crossing distances and non-smaller `B`-crossing distances and
`B`-block girth `≥ g` preserves girth `≥ g` (and preserves exact girth when all match). -/
theorem twoCut_gadget_preserves_girth {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {D₁ : Digraph V₁} {a₁ b₁ : V₁} {A₁ B₁ : Finset V₁} (hcut₁ : IsTwoCut D₁ a₁ b₁ A₁ B₁)
    {D₂ : Digraph V₂} {a₂ b₂ : V₂} {A₂ B₂ : Finset V₂} (hcut₂ : IsTwoCut D₂ a₂ b₂ A₂ B₂)
    {g : ENat}
    (hg₁ : g ≤ dirGirth D₁)
    (hA_girth : dirGirth (D₁.induce (insert a₁ (insert b₁ A₁))) ≤
      dirGirth (D₂.induce (insert a₂ (insert b₂ A₂))))
    (hB_girth : g ≤ dirGirth (D₂.induce (insert a₂ (insert b₂ B₂))))
    (hA_ab : distThrough D₁ A₁ a₁ b₁ ≤ distThrough D₂ A₂ a₂ b₂)
    (hA_ba : distThrough D₁ A₁ b₁ a₁ ≤ distThrough D₂ A₂ b₂ a₂)
    (hB_ab : distThrough D₁ B₁ a₁ b₁ ≤ distThrough D₂ B₂ a₂ b₂)
    (hB_ba : distThrough D₁ B₁ b₁ a₁ ≤ distThrough D₂ B₂ b₂ a₂) :
    g ≤ dirGirth D₂ := by
  rw [twoCut_girth_formula hcut₁] at hg₁
  rw [twoCut_girth_formula hcut₂]
  have h1 : g ≤ dirGirth (D₁.induce (insert a₁ (insert b₁ A₁))) :=
    le_trans hg₁ (le_trans (min_le_left _ _) (min_le_left _ _))
  have h3 : g ≤ distThrough D₁ A₁ a₁ b₁ + distThrough D₁ B₁ b₁ a₁ :=
    le_trans hg₁ (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : g ≤ distThrough D₁ A₁ b₁ a₁ + distThrough D₁ B₁ a₁ b₁ :=
    le_trans hg₁ (le_trans (min_le_right _ _) (min_le_right _ _))
  exact le_min (le_min (le_trans h1 hA_girth) hB_girth)
    (le_min (le_trans h3 (add_le_add hA_ab hB_ba)) (le_trans h4 (add_le_add hA_ba hB_ab)))

end OneAndTwoCuts

/-! ### Section 4.3: Weighted `1`-Cut & `2`-Cut Matrix-Block Reductions Bridged to `DATG.Core.SignedSupport` -/

section SignedSupportBridge

open DATG.Core.SignedSupport
open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical rank-one-shifted digraph matrix `M = I + q • A_D` associated to a loopless digraph `D`. -/
noncomputable def digraphMatrix (D : Digraph V) (q : ℝ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) + q • Matrix.of (fun u v => if D.adj u v then (1 : ℝ) else 0)

/-- A square matrix `M` is `1`-cut block-decomposable along `(c, A, B)` if `A` and `B` have zero
cross-blocks in both directions. -/
def IsOneCutBlockMatrix (M : Matrix V V ℝ) (c : V) (A B : Finset V) : Prop :=
  c ∉ A ∧ c ∉ B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
  A ∪ B = Finset.univ.erase c ∧
  ∀ a ∈ A, ∀ b ∈ B, M a b = 0 ∧ M b a = 0

/-- A square matrix `M` is `2`-cut block-decomposable along `(a, b, A, B)` if `A` and `B` have
zero cross-blocks in both directions. -/
def IsTwoCutBlockMatrix (M : Matrix V V ℝ) (a b : V) (A B : Finset V) : Prop :=
  a ≠ b ∧ a ∉ A ∧ b ∉ A ∧ a ∉ B ∧ b ∉ B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
  A ∪ B = (Finset.univ.erase a).erase b ∧
  ∀ u ∈ A, ∀ v ∈ B, M u v = 0 ∧ M v u = 0

lemma isOneCut_implies_oneCutBlockMatrix {D : Digraph V} {c : V} {A B : Finset V}
    (hcut : IsOneCut D c A B) (q : ℝ) :
    IsOneCutBlockMatrix (digraphMatrix D q) c A B := by
  refine ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1, hcut.2.2.2.2.1, hcut.2.2.2.2.2.1,
    fun a ha b hb => ?_⟩
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hcut.2.2.2.2.1 ha (h ▸ hb)
  have hno := hcut.2.2.2.2.2.2 a ha b hb
  simp [digraphMatrix, hab, hab.symm, hno.1, hno.2]

lemma isTwoCut_implies_twoCutBlockMatrix {D : Digraph V} {a b : V} {A B : Finset V}
    (hcut : IsTwoCut D a b A B) (q : ℝ) :
    IsTwoCutBlockMatrix (digraphMatrix D q) a b A B := by
  refine ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1, hcut.2.2.2.2.1, hcut.2.2.2.2.2.1,
    hcut.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.2.1, fun u hu v hv => ?_⟩
  have huv : u ≠ v := fun h => Finset.disjoint_left.mp hcut.2.2.2.2.2.2.2.1 hu (h ▸ hv)
  have hno := hcut.2.2.2.2.2.2.2.2.2 u hu v hv
  simp [digraphMatrix, huv, huv.symm, hno.1, hno.2]

lemma oneCut_shore_compl {c : V} {A B : Finset V}
    (hcB : c ∉ B) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ.erase c) :
    (insert c A)ᶜ = B := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hvc, hvA⟩
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_erase.mpr ⟨hvc, Finset.mem_univ v⟩) with h | h
    · exact (hvA h).elim
    · exact h
  · intro hvB
    exact ⟨fun h => hcB (h ▸ hvB), fun hvA => Finset.disjoint_left.mp hdisj hvA hvB⟩

lemma twoCut_shore_compl {a b : V} {A B : Finset V}
    (haB : a ∉ B) (hbB : b ∉ B) (hdisj : Disjoint A B)
    (hcov : A ∪ B = (Finset.univ.erase a).erase b) :
    (insert a (insert b A))ᶜ = B := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨hva, hvb, hvA⟩
    rcases Finset.mem_union.mp (hcov ▸ Finset.mem_erase.mpr
      ⟨hvb, Finset.mem_erase.mpr ⟨hva, Finset.mem_univ v⟩⟩) with h | h
    · exact (hvA h).elim
    · exact h
  · intro hvB
    exact ⟨fun h => haB (h ▸ hvB), fun h => hbB (h ▸ hvB),
      fun hvA => Finset.disjoint_left.mp hdisj hvA hvB⟩

/-- **Exact `1`-Cut Block-Matrix Replacement-LP Formula (`DATG.Core.SignedSupport` Bridge):**
For any nonnegative `1`-cut block matrix `M` along `(c, A, B)` with strictly positive diagonal on
`K = insert c A`, the exact shore replacement LP value and dual packing value equal
`(∑ j ∈ B, M c j * w j) / max_{k ∈ K} M c k`. -/
theorem oneCut_block_minReplacementCost {M : Matrix V V ℝ} {c : V} {A B : Finset V}
    (hM : ∀ i j : V, 0 ≤ M i j) (hdiag : ∀ i ∈ insert c A, 0 < M i i)
    (hblk : IsOneCutBlockMatrix M c A B) {w : V → ℝ} (hwB : ∀ j ∈ B, 0 ≤ w j) :
    let K : Finset V := insert c A
    let mA : ℝ := K.sup' ⟨c, Finset.mem_insert_self c A⟩ (fun j => M c j)
    minReplacementCost M K w = (∑ j ∈ B, M c j * w j) / mA ∧
    maxShorePackingVal M K w = (∑ j ∈ B, M c j * w j) / mA := by
  let K : Finset V := insert c A
  have hKc : Kᶜ = B := oneCut_shore_compl hblk.2.1 hblk.2.2.2.2.1 hblk.2.2.2.2.2.1
  have hKne : K.Nonempty := ⟨c, Finset.mem_insert_self c A⟩
  obtain ⟨kStar, hkStar_mem, hkStar_max⟩ := K.exists_max_image (fun j => M c j) hKne
  let mA : ℝ := K.sup' hKne (fun j => M c j)
  have hmA_eq : mA = M c kStar := by
    apply le_antisymm
    · exact Finset.sup'_le hKne _ fun j hj => hkStar_max j hj
    · exact Finset.le_sup' (fun j => M c j) hkStar_mem
  have hmA_pos : 0 < mA := lt_of_lt_of_le (hdiag c (Finset.mem_insert_self c A))
    (Finset.le_sup' (fun j => M c j) (Finset.mem_insert_self c A))
  let D_B : ℝ := ∑ j ∈ B, M c j * w j
  have hDB_nn : 0 ≤ D_B := Finset.sum_nonneg fun j hj => mul_nonneg (hM c j) (hwB j hj)
  -- Explicit primal replacement `z` concentrated at `kStar`.
  let z : V → ℝ := fun j => if j = kStar then D_B / mA else 0
  have hz_rep : IsReplacement M K w z := by
    refine ⟨fun i _ => ?_, fun i hi => ?_⟩
    · dsimp only [z]; split_ifs
      · exact div_nonneg hDB_nn hmA_pos.le
      · exact le_rfl
    · rw [hKc]
      have hsum_z : ∑ j ∈ K, M i j * z j = M i kStar * (D_B / mA) := by
        dsimp only [z]
        rw [Finset.sum_eq_single kStar]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h; exact (h hkStar_mem).elim
      rw [hsum_z]
      rcases Finset.mem_insert.mp hi with rfl | hiA
      · rw [← hmA_eq, mul_div_cancel₀ _ (ne_of_gt hmA_pos)]
      · have hzero : ∑ j ∈ B, M i j * w j = 0 := Finset.sum_eq_zero fun j hj => by
          rw [(hblk.2.2.2.2.2.2 i hiA j hj).1, zero_mul]
        rw [hzero]
        exact mul_nonneg (hM i kStar) (div_nonneg hDB_nn hmA_pos.le)
  -- Explicit dual packing `lam` concentrated at `c`.
  let lam : V → ℝ := fun i => if i = c then 1 / mA else 0
  have hlam_pack : IsShoreDualPacking M K lam := by
    refine ⟨fun i _ => ?_, fun j hj => ?_⟩
    · dsimp only [lam]; split_ifs
      · exact div_nonneg zero_le_one hmA_pos.le
      · exact le_rfl
    · dsimp only [lam]
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte, mul_one_div]
        exact (div_le_one hmA_pos).mpr (Finset.le_sup' (fun k => M c k) hj)
      · intro i _ hic; simp [hic]
      · intro h; exact (h (Finset.mem_insert_self c A)).elim
  have hz_cost : ∑ i ∈ K, z i = D_B / mA := by
    dsimp only [z]
    rw [Finset.sum_eq_single kStar]
    · simp
    · intro i _ hik; simp [hik]
    · intro h; exact (h hkStar_mem).elim
  have hlam_val : ∑ i ∈ K, lam i * ∑ j ∈ Kᶜ, M i j * w j = D_B / mA := by
    rw [hKc]
    dsimp only [lam]
    rw [Finset.sum_eq_single c]
    · simp [D_B, div_eq_inv_mul]
    · intro i _ hic; simp [hic]
    · intro h; exact (h (Finset.mem_insert_self c A)).elim
  have hdual_eq := (shore_replacement_lp_duality hM hdiag (by rwa [hKc])).2
  have hweak_all : ∀ z' lam' : V → ℝ, IsReplacement M K w z' → IsShoreDualPacking M K lam' →
      ∑ i ∈ K, lam' i * ∑ j ∈ Kᶜ, M i j * w j ≤ ∑ i ∈ K, z' i := by
    intro z' lam' hz' hlam'
    calc ∑ i ∈ K, lam' i * ∑ j ∈ Kᶜ, M i j * w j
        ≤ ∑ i ∈ K, lam' i * ∑ j ∈ K, M i j * z' j :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hz'.2 i hi) (hlam'.1 i hi)
      _ = ∑ j ∈ K, (∑ i ∈ K, M i j * lam' i) * z' j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j ∈ K, 1 * z' j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlam'.2 j hj) (hz'.1 j hj)
      _ = ∑ j ∈ K, z' j := by simp
  have hmin_le : minReplacementCost M K w ≤ D_B / mA := by
    refine csInf_le ⟨D_B / mA, ?_⟩ ⟨z, hz_rep, hz_cost.symm⟩
    rintro _ ⟨z', hz', rfl⟩
    rw [← hlam_val]
    exact hweak_all z' lam hz' hlam_pack
  have hle_max : D_B / mA ≤ maxShorePackingVal M K w := by
    refine le_csSup ⟨D_B / mA, ?_⟩ ⟨lam, hlam_pack, hlam_val.symm⟩
    rintro _ ⟨lam', hlam', rfl⟩
    rw [← hz_cost]
    exact hweak_all z lam' hz_rep hlam'
  have heq : minReplacementCost M K w = D_B / mA := le_antisymm hmin_le (hdual_eq.symm ▸ hle_max)
  exact ⟨heq, hdual_eq.symm.trans heq⟩

/-- **Unconditional Non-Minimality of ALL Nonnegative `1`-Cut Block Matrices (`SignedSupport` Bridge):**
For EVERY finite nonnegative matrix `M ≥ 0` admitting a `1`-cut block decomposition `(c, A, B)`,
`M - allOnes` CANNOT have minimal positive support — one of the two shores `insert c A` or
`insert c B` always admits a column-dominated cut reduction! -/
theorem minimal_support_no_oneCut_block {M : Matrix V V ℝ} {c : V} {A B : Finset V}
    (hM : ∀ i j : V, 0 ≤ M i j) (hblk : IsOneCutBlockMatrix M c A B) :
    ¬ IsMinimalPosSupport (M - allOnes) := by
  intro hmin
  let KA : Finset V := insert c A
  let KB : Finset V := insert c B
  have hKA_ne : KA.Nonempty := ⟨c, Finset.mem_insert_self c A⟩
  have hKB_ne : KB.Nonempty := ⟨c, Finset.mem_insert_self c B⟩
  have hKA_c : KAᶜ = B := oneCut_shore_compl hblk.2.1 hblk.2.2.2.2.1 hblk.2.2.2.2.2.1
  have hKB_c : KBᶜ = A := oneCut_shore_compl hblk.1 hblk.2.2.2.2.1.symm
    (by rw [Finset.union_comm]; exact hblk.2.2.2.2.2.1)
  have hKA_prop : KA ≠ Finset.univ := fun h => by
    obtain ⟨b, hb⟩ := hblk.2.2.2.1
    exact (Finset.mem_compl.mp (hKA_c.symm ▸ hb)) (h ▸ Finset.mem_univ b)
  have hKB_prop : KB ≠ Finset.univ := fun h => by
    obtain ⟨a, ha⟩ := hblk.2.2.1
    exact (Finset.mem_compl.mp (hKB_c.symm ▸ ha)) (h ▸ Finset.mem_univ a)
  obtain ⟨kA, hkA_mem, hkA_max⟩ := KA.exists_max_image (fun j => M c j) hKA_ne
  obtain ⟨kB, hkB_mem, hkB_max⟩ := KB.exists_max_image (fun j => M c j) hKB_ne
  rcases le_total (M c kB) (M c kA) with hBA | hAB
  · obtain ⟨j, hjB, hj_notdom⟩ := minimal_support_no_column_dominated_cut hmin hKA_ne hKA_prop
    rw [hKA_c] at hjB
    obtain ⟨i, hiKA, hlt⟩ := hj_notdom kA hkA_mem
    rcases Finset.mem_insert.mp hiKA with hic | hiA
    · rw [hic] at hlt
      have hle : M c j ≤ M c kB := hkB_max j (Finset.mem_insert_of_mem hjB)
      linarith
    · have h0 : M i j = 0 := (hblk.2.2.2.2.2.2 i hiA j hjB).1
      linarith [hM i kA]
  · obtain ⟨j, hjA, hj_notdom⟩ := minimal_support_no_column_dominated_cut hmin hKB_ne hKB_prop
    rw [hKB_c] at hjA
    obtain ⟨i, hiKB, hlt⟩ := hj_notdom kB hkB_mem
    rcases Finset.mem_insert.mp hiKB with hic | hiB
    · rw [hic] at hlt
      have hle : M c j ≤ M c kA := hkA_max j (Finset.mem_insert_of_mem hjA)
      linarith
    · have h0 : M i j = 0 := (hblk.2.2.2.2.2.2 j hjA i hiB).2
      linarith [hM i kB]

/-- **Digraph `1`-Cut Non-Minimality Corollary:**
No digraph with a `1`-cut has minimal positive support for `I + q • A_D - J` (`q ≥ 0`). -/
theorem digraphMatrix_oneCut_not_minimal_support {D : Digraph V} {c : V} {A B : Finset V}
    (hcut : IsOneCut D c A B) {q : ℝ} (hq : 0 ≤ q) :
    ¬ IsMinimalPosSupport (digraphMatrix D q - allOnes) := by
  refine minimal_support_no_oneCut_block (fun i j => ?_) (isOneCut_implies_oneCutBlockMatrix hcut q)
  simp only [digraphMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  split_ifs <;> linarith

/-- **Exact 2-Row Replacement Characterization for `2`-Cut Block Matrices:**
On a nonnegative `2`-cut block matrix `M` along `(a, b, A, B)`, shore replacement feasibility on
`K = insert a (insert b A)` collapses to just the TWO cut-vertex rows `a` and `b`. -/
theorem twoCut_block_isReplacement_iff {M : Matrix V V ℝ} {a b : V} {A B : Finset V}
    (hM : ∀ i j : V, 0 ≤ M i j) (hblk : IsTwoCutBlockMatrix M a b A B)
    {w z : V → ℝ} :
    let K : Finset V := insert a (insert b A)
    IsReplacement M K w z ↔
      (∀ i ∈ K, 0 ≤ z i) ∧
      (∑ j ∈ B, M a j * w j ≤ ∑ j ∈ K, M a j * z j) ∧
      (∑ j ∈ B, M b j * w j ≤ ∑ j ∈ K, M b j * z j) := by
  let K : Finset V := insert a (insert b A)
  have hKc : Kᶜ = B := twoCut_shore_compl hblk.2.2.2.1 hblk.2.2.2.2.1 hblk.2.2.2.2.2.2.2.1
    hblk.2.2.2.2.2.2.2.2.1
  constructor
  · rintro ⟨hz0, hrep⟩
    refine ⟨hz0, ?_, ?_⟩
    · have h1 := hrep a (Finset.mem_insert_self a _)
      rwa [hKc] at h1
    · have h2 := hrep b (Finset.mem_insert_of_mem (Finset.mem_insert_self b A))
      rwa [hKc] at h2
  · rintro ⟨hz0, ha_rep, hb_rep⟩
    refine ⟨hz0, fun i hi => ?_⟩
    rw [hKc]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact ha_rep
    · rcases Finset.mem_insert.mp hi' with rfl | hiA
      · exact hb_rep
      · have hzero : ∑ j ∈ B, M i j * w j = 0 := Finset.sum_eq_zero fun j hj => by
          rw [(hblk.2.2.2.2.2.2.2.2.2 i hiA j hj).1, zero_mul]
        rw [hzero]
        exact Finset.sum_nonneg fun j hj => mul_nonneg (hM i j) (hz0 j hj)

/-- **Exact 2-Variable Shore Replacement-LP Collapse for `2`-Cut Block Matrices (`SignedSupport` Bridge):**
For any nonnegative `2`-cut block matrix `M` along `(a, b, A, B)` with strictly positive diagonal
on `K = insert a (insert b A)`, the full `|K|`-dimensional shore replacement LP collapses EXACTLY
to a 2-variable dual optimization over `(lamA, lamB) ≥ 0` satisfying
`∀ j ∈ K, lamA * M a j + lamB * M b j ≤ 1`. -/
theorem twoCut_block_shore_duality {M : Matrix V V ℝ} {a b : V} {A B : Finset V}
    (hM : ∀ i j : V, 0 ≤ M i j) (hdiag : ∀ i ∈ insert a (insert b A), 0 < M i i)
    (hblk : IsTwoCutBlockMatrix M a b A B) {w : V → ℝ} (hwB : ∀ j ∈ B, 0 ≤ w j) :
    let K : Finset V := insert a (insert b A)
    ∃ (zStar : V → ℝ) (lamA lamB : ℝ),
      IsReplacement M K w zStar ∧
      0 ≤ lamA ∧ 0 ≤ lamB ∧
      (∀ j ∈ K, lamA * M a j + lamB * M b j ≤ 1) ∧
      minReplacementCost M K w = ∑ i ∈ K, zStar i ∧
      ∑ i ∈ K, zStar i = lamA * (∑ j ∈ B, M a j * w j) + lamB * (∑ j ∈ B, M b j * w j) := by
  let K : Finset V := insert a (insert b A)
  have hKc : Kᶜ = B := twoCut_shore_compl hblk.2.2.2.1 hblk.2.2.2.2.1 hblk.2.2.2.2.2.2.2.1
    hblk.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨zStar, lamStar, hzStar, hlamStar, hval_eq⟩, hdual_eq⟩ :=
    shore_replacement_lp_duality hM hdiag (by rwa [hKc])
  have haK : a ∈ K := Finset.mem_insert_self a _
  have hbK : b ∈ K := Finset.mem_insert_of_mem (Finset.mem_insert_self b A)
  have hval_collapse : ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j =
      lamStar a * (∑ j ∈ B, M a j * w j) + lamStar b * (∑ j ∈ B, M b j * w j) := by
    rw [hKc]
    have hsplit1 : ∑ i ∈ K, lamStar i * ∑ j ∈ B, M i j * w j =
        lamStar a * (∑ j ∈ B, M a j * w j) +
        ∑ i ∈ insert b A, lamStar i * ∑ j ∈ B, M i j * w j := by
      have ha_not : a ∉ insert b A := by simp [hblk.1, hblk.2.1]
      exact Finset.sum_insert ha_not
    have hsplit2 : ∑ i ∈ insert b A, lamStar i * ∑ j ∈ B, M i j * w j =
        lamStar b * (∑ j ∈ B, M b j * w j) + ∑ i ∈ A, lamStar i * ∑ j ∈ B, M i j * w j :=
      Finset.sum_insert hblk.2.2.1
    have hA0 : ∑ i ∈ A, lamStar i * ∑ j ∈ B, M i j * w j = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h0 : ∑ j ∈ B, M i j * w j = 0 := Finset.sum_eq_zero fun j hj => by
          rw [(hblk.2.2.2.2.2.2.2.2.2 i hi j hj).1, zero_mul]
        rw [h0, mul_zero]
    rw [hsplit1, hsplit2, hA0, add_zero]
  have htwo_pack : ∀ j ∈ K, lamStar a * M a j + lamStar b * M b j ≤ 1 := by
    intro j hj
    have hsub : ({a, b} : Finset V) ⊆ K := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haK
      · rw [Finset.mem_singleton.mp hx']; exact hbK
    have hsum_le : ∑ i ∈ ({a, b} : Finset V), M i j * lamStar i ≤ ∑ i ∈ K, M i j * lamStar i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => mul_nonneg (hM i j) (hlamStar.1 i hi)
    rw [Finset.sum_pair hblk.1] at hsum_le
    linarith [hlamStar.2 j hj]
  have hmin_eq : minReplacementCost M K w = ∑ i ∈ K, zStar i := by
    have hweak : ∀ z' : V → ℝ, IsReplacement M K w z' →
        ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j ≤ ∑ i ∈ K, z' i := by
      intro z' hz'
      calc ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j
          ≤ ∑ i ∈ K, lamStar i * ∑ j ∈ K, M i j * z' j :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hz'.2 i hi) (hlamStar.1 i hi)
        _ = ∑ j ∈ K, (∑ i ∈ K, M i j * lamStar i) * z' j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ j ∈ K, 1 * z' j :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlamStar.2 j hj) (hz'.1 j hj)
        _ = ∑ j ∈ K, z' j := by simp
    apply le_antisymm
    · refine csInf_le ⟨∑ i ∈ K, zStar i, ?_⟩ ⟨zStar, hzStar, rfl⟩
      rintro _ ⟨z', hz', rfl⟩
      rw [hval_eq]
      exact hweak z' hz'
    · refine le_csInf ⟨∑ i ∈ K, zStar i, zStar, hzStar, rfl⟩ ?_
      rintro _ ⟨z', hz', rfl⟩
      rw [hval_eq]
      exact hweak z' hz'
  exact ⟨zStar, lamStar a, lamStar b, hzStar, hlamStar.1 a haK, hlamStar.1 b hbK,
    htwo_pack, hmin_eq, hval_eq.trans hval_collapse⟩

/-- **Minimal-Support `2`-Cut Escape Theorem (`DATG.Core.SignedSupport` Bridge):**
If `M - allOnes` has minimal positive support (with `M ≥ 0, ∀ i, 0 < M i i`) and
`IsTwoCutBlockMatrix M a b A B`, then for every strict witness `w ≥ 0`, there exist nonnegative
multipliers `lamA, lamB ≥ 0` bounding every column in `A ∪ {a, b}` by `lamA * M a k + lamB * M b k ≤ 1`
such that:
1. The weighted `B`-side demand strictly exceeds `∑ j ∈ B, w j`;
2. Some outside column `j ∈ B` strictly escapes the 2-row halfspace (`1 < lamA * M a j + lamB * M b j`). -/
theorem minimal_support_twoCut_escape {M : Matrix V V ℝ} {a b : V} {A B : Finset V}
    (hM : ∀ i j : V, 0 ≤ M i j) (hdiag : ∀ i : V, 0 < M i i)
    (hblk : IsTwoCutBlockMatrix M a b A B)
    (hmin : IsMinimalPosSupport (M - allOnes))
    {w : V → ℝ} (hw0 : ∀ i : V, 0 ≤ w i) (hwgt : ∀ i : V, ∑ j : V, w j < (M *ᵥ w) i) :
    let K : Finset V := insert a (insert b A)
    ∃ lamA lamB : ℝ,
      0 ≤ lamA ∧ 0 ≤ lamB ∧
      (∀ k ∈ K, lamA * M a k + lamB * M b k ≤ 1) ∧
      (∑ j ∈ B, w j < lamA * (∑ j ∈ B, M a j * w j) + lamB * (∑ j ∈ B, M b j * w j)) ∧
      ∃ j ∈ B, 1 < lamA * M a j + lamB * M b j := by
  let K : Finset V := insert a (insert b A)
  have hKc : Kᶜ = B := twoCut_shore_compl hblk.2.2.2.1 hblk.2.2.2.2.1 hblk.2.2.2.2.2.2.2.1
    hblk.2.2.2.2.2.2.2.2.1
  have hKne : K.Nonempty := ⟨a, Finset.mem_insert_self a _⟩
  have hKprop : K ≠ Finset.univ := fun h => by
    obtain ⟨v, hv⟩ := hblk.2.2.2.2.2.2.1
    exact (Finset.mem_compl.mp (hKc.symm ▸ hv)) (h ▸ Finset.mem_univ v)
  have hgt_cost :=
    (minimal_support_shore_packing_gt_outside_mass hM hdiag hmin hw0 hwgt hKne hKprop).1
  obtain ⟨zStar, lamA, lamB, _, hlamA, hlamB, hpack, hmin_eq, hval_eq⟩ :=
    twoCut_block_shore_duality hM (fun i _ => hdiag i) hblk (fun j _ => hw0 j)
  rw [hKc, hmin_eq, hval_eq] at hgt_cost
  refine ⟨lamA, lamB, hlamA, hlamB, hpack, hgt_cost, ?_⟩
  by_contra hall
  push Not at hall
  have hsum_le : lamA * (∑ j ∈ B, M a j * w j) + lamB * (∑ j ∈ B, M b j * w j) ≤ ∑ j ∈ B, w j := by
    calc lamA * (∑ j ∈ B, M a j * w j) + lamB * (∑ j ∈ B, M b j * w j)
        = ∑ j ∈ B, (lamA * M a j + lamB * M b j) * w j := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ B, 1 * w j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hall j hj) (hw0 j)
      _ = ∑ j ∈ B, w j := by simp
  linarith

end SignedSupportBridge

end VertexSeparations

end DATG.Core.DirectedConnectivity


