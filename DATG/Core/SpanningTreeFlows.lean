/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CutFlow
import DATG.Core.MatroidIntersection
import DATG.Core.DirectedConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DATG.Core.SpanningTreeFlows — Spanning-Tree Packing, Nowhere-Zero Circulation Perturbation, Bounded-Degree Permutation Expanders, and Rooted-Tree Closure Stratification

Pure, maximum-generality engine uniting four foundational combinatorial theorems on finite
multigraphs (supporting parallel edges and self-loops), integer flows, bounded-degree
permutation cut expanders, and rooted trees:

1. **Section 1 — Spanning-Tree Packing & 4-Edge-Connected 2-Tree Packing:**
   - Original theorems by **C. St. J. A. Nash-Williams (1961)** (*Edge-disjoint spanning trees of
     finite graphs*, J. London Math. Soc. 36, 445–450) and **W. T. Tutte (1961)** (*On the problem
     of decomposing a graph into n connected factors*, J. London Math. Soc. 36, 221–230), via
     the elementary augmenting-chain formulation distilled in **Edinah K. Gnang
     (`arXiv:2202.03178v4`, Dec 2026, §8.2)**.
   - Full equivalence `nash_williams_tutte_tree_packing_iff` for arbitrary `k : ℕ` on finite
     multigraphs with parallel edges and self-loops (bridged through
     `DATG.Core.MatroidIntersection.tutte_nash_williams_tree_packing_iff`), specialization
     `nash_williams_tutte_two_spanning_trees`, and the 4-edge-connected corollary
     `four_edge_connected_two_spanning_trees`.

2. **Section 2 — Parity Fundamental-Cycle Circulations & Bounded-Away-From-Zero Flow Perturbation:**
   - Nowhere-zero circulation method originating with **François Jaeger (1979)** (*Flows and
     generalized coloring theorems in graphs*, J. Combin. Theory Ser. B 26, 205–216), in the
     explicit `6 T* / 2 T*` bounded-away-from-zero integer flow perturbation construction of
     **Akram Younso et al. (`2612.01789v4`, Dec 2026)** and **Edinah K. Gnang
     (`arXiv:2202.03178v4`, Dec 2026, §8.2)**.
   - `exists_unit_circulation_matching_parity`: given a spanning tree `T` and any `S ⊆ E \ T`,
     there is a unit-valued integer circulation `c : E → ℤ` with `∀ e, |c e| ≤ 1`,
     `∀ e ∉ T, |c e| = 1 ↔ e ∈ S`, obtained by cut-parity correction along `T` and cycle/loop
     orientation decomposition.
   - `exists_bounded_away_from_zero_flow_of_two_spanning_trees`: applying `6 T*` and `2 T*` times
     two parity circulations along edge-disjoint spanning trees `A₁, A₂` preserves all vertex
     divergences, enforces `T* ≤ |f' e|` on every edge, and shifts each edge by at most `8 T*`.
   - `exists_capacitated_demand_flow_iff` (via `DATG.Core.DirectedConnectivity.maxFlow_minCut_integral`)
     and the combined 4-edge-connected theorem `exists_nonzero_capacitated_demand_flow`.

3. **Section 3 — Bounded-Degree 24-Port Permutation Cut-Expander & Cut Transfer:**
   - Probabilistic bounded-degree cut expanders originating with **M. S. Pinsker (1973)** and
     **Béla Bollobás (1988)**, in the 24-port random-permutation and majority-side cut-transfer
     formulation of **Younso et al. (`2612.01789v4`, Dec 2026)** and **Gnang
     (`arXiv:2202.03178v4`, Dec 2026, §8.1)**.
   - Exact finite counting proof (`exists_permutation_cut_expander_24_port`) establishing that
     for every `m' : ℕ` there exists `π : Equiv.Perm (Fin m' × Fin 24)` inducing at least `8 |U|`
     port crossings on every subset `U ⊆ Fin m'` with `1 ≤ |U| ≤ m' / 2`, using the exact union
     bound `(m'.choose u) * ((24u).choose (20u)) * (u/m')^(20u) ≤ (150000 (u/m')^19)^u ≤ 3^(-u)`.
   - `majority_side_cut_transfer` and `cut_transfer_absorption` yielding the linear volume-to-cut
     inequalities.

4. **Section 4 — Rooted-Tree Heavy-Set Closure Stratification:**
   - Recursive closure cost and dyadic level-pigeonhole stratification distilled from
     **Younso et al. (`2612.01789v4`, Dec 2026)** and **Gnang (`arXiv:2202.03178v4`, Dec 2026,
     §5.4)**.
   - Proves `sum_maxChildCost_le`, `sum_truncSurplus_le`,
     `rooted_tree_heavy_closure_stratification` (`U_Δ ⊆ M ⊆ U_d`, `a * Δ * |M| ≤ H`, and
     bounded-blowup one-child closure with `|Y'| ≤ Δ * |Y|`), and the tolerance corollary
     `rooted_tree_heavy_closure_tolerance`.
-/

namespace DATG.Core.SpanningTreeFlows

open scoped BigOperators Classical
open DATG.Core.CutFlow

/-! ## Section 1: Finite Multigraphs, Nash-Williams / Tutte Packing & 4-Edge-Connectivity -/

/-- A finite oriented multigraph supporting both parallel edges and self-loops. -/
structure FiniteMultigraph (V E : Type*) where
  /-- Source (tail) endpoint of an edge (defining the reference orientation). -/
  u : E → V
  /-- Target (head) endpoint of an edge (defining the reference orientation). -/
  v : E → V

section MultigraphDefs

variable {V E : Type*}

/-- Subtype of non-loop edges of a finite multigraph. -/
abbrev NonLoop (G : FiniteMultigraph V E) : Type _ := { e : E // G.u e ≠ G.v e }

/-- Underlying loopless `CutFlow.MultiDigraph` obtained by discarding self-loops. -/
def FiniteMultigraph.toMultiDigraph (G : FiniteMultigraph V E) : MultiDigraph V (NonLoop G) where
  src e := G.u e.1
  tgt e := G.v e.1
  loopless e := e.2

/-- Undirected adjacency in `G` using edges from `S`. -/
def mAdj (G : FiniteMultigraph V E) (S : Finset E) (x y : V) : Prop :=
  ∃ e ∈ S, (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)

/-- Undirected reachability in `G` using edges from `S`. -/
def mReach (G : FiniteMultigraph V E) (S : Finset E) : V → V → Prop :=
  Relation.ReflTransGen (mAdj G S)

lemma mAdj_symm {G : FiniteMultigraph V E} {S : Finset E} {x y : V}
    (h : mAdj G S x y) : mAdj G S y x := by
  rcases h with ⟨e, he, h1 | h2⟩
  · exact ⟨e, he, Or.inr h1⟩
  · exact ⟨e, he, Or.inl h2⟩

lemma mReach_refl (G : FiniteMultigraph V E) (S : Finset E) (x : V) :
    mReach G S x x := Relation.ReflTransGen.refl

lemma mReach_trans {G : FiniteMultigraph V E} {S : Finset E} {x y z : V}
    (h1 : mReach G S x y) (h2 : mReach G S y z) : mReach G S x z :=
  h1.trans h2

lemma mReach_symm {G : FiniteMultigraph V E} {S : Finset E} {x y : V}
    (h : mReach G S x y) : mReach G S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (mAdj_symm hstep)).trans ih

lemma mReach_mono {G : FiniteMultigraph V E} {S T : Finset E} (hST : S ⊆ T) {x y : V}
    (h : mReach G S x y) : mReach G T x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he, hdir⟩
    exact ih.tail ⟨e, hST he, hdir⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Restriction of an edge finset to non-loop edges. -/
noncomputable def toNonLoop (G : FiniteMultigraph V E) (S : Finset E) : Finset (NonLoop G) :=
  Finset.univ.filter fun e => e.1 ∈ S

/-- Embedding of a non-loop edge finset back into `E`. -/
def ofNonLoop (G : FiniteMultigraph V E) (S : Finset (NonLoop G)) : Finset E :=
  S.image Subtype.val

omit [Fintype V] in
@[simp]
lemma mem_toNonLoop {G : FiniteMultigraph V E} {S : Finset E} {e : NonLoop G} :
    e ∈ toNonLoop G S ↔ e.1 ∈ S := by
  simp [toNonLoop]

omit [Fintype V] [DecidableEq V] [Fintype E] in
@[simp]
lemma mem_ofNonLoop {G : FiniteMultigraph V E} {S : Finset (NonLoop G)} {e : E} :
    e ∈ ofNonLoop G S ↔ ∃ h : G.u e ≠ G.v e, (⟨e, h⟩ : NonLoop G) ∈ S := by
  simp only [ofNonLoop, Finset.mem_image]
  constructor
  · rintro ⟨⟨e', h'⟩, hm, rfl⟩; exact ⟨h', hm⟩
  · rintro ⟨h, hm⟩; exact ⟨⟨e, h⟩, hm, rfl⟩

omit [Fintype V] in
lemma toNonLoop_ofNonLoop (G : FiniteMultigraph V E) (S : Finset (NonLoop G)) :
    toNonLoop G (ofNonLoop G S) = S := by
  ext e
  simp only [mem_toNonLoop, mem_ofNonLoop]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨e.2, h⟩⟩

omit [Fintype V] in
lemma ofNonLoop_toNonLoop (G : FiniteMultigraph V E) {S : Finset E}
    (hnl : ∀ e ∈ S, G.u e ≠ G.v e) :
    ofNonLoop G (toNonLoop G S) = S := by
  ext e
  simp only [mem_ofNonLoop, mem_toNonLoop]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hnl e h, h⟩⟩

omit [Fintype V] in
lemma toNonLoop_erase (G : FiniteMultigraph V E) (S : Finset E) (e : NonLoop G) :
    toNonLoop G (S.erase e.1) = (toNonLoop G S).erase e := by
  ext e'
  simp only [mem_toNonLoop, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hm⟩; exact ⟨fun h => hne (congrArg Subtype.val h), hm⟩
  · rintro ⟨hne, hm⟩; exact ⟨fun h => hne (Subtype.ext h), hm⟩

omit [Fintype V] in
/-- Reachability is unchanged when discarding self-loops. -/
lemma mReach_iff_undirReach (G : FiniteMultigraph V E) (S : Finset E) (x y : V) :
    mReach G S x y ↔ UndirReach G.toMultiDigraph (toNonLoop G S) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact undirReach_refl _ _ _
    | tail _ hstep ih =>
      rcases hstep with ⟨e, he, hdir⟩
      by_cases hloop : G.u e = G.v e
      · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [hloop] using ih
      · exact ih.tail ⟨⟨e, hloop⟩, mem_toNonLoop.mpr he, hdir⟩
  · intro h
    induction h with
    | refl => exact mReach_refl _ _ _
    | tail _ hstep ih =>
      rcases hstep with ⟨e, he, hdir⟩
      exact ih.tail ⟨e.1, mem_toNonLoop.mp he, hdir⟩

/-- Connected component of vertex `x` in `(V, S)`. -/
noncomputable def mComp (G : FiniteMultigraph V E) (S : Finset E) (x : V) : Finset V :=
  Finset.univ.filter (mReach G S x)

/-- Set of connected components of `(V, S)`. -/
noncomputable def mComps (G : FiniteMultigraph V E) (S : Finset E) : Finset (Finset V) :=
  Finset.univ.image (mComp G S)

/-- Number of connected components of `(V, S)`. -/
noncomputable def mNumComps (G : FiniteMultigraph V E) (S : Finset E) : ℕ :=
  (mComps G S).card

lemma mComp_eq_undirComp (G : FiniteMultigraph V E) (S : Finset E) (x : V) :
    mComp G S x = undirComp G.toMultiDigraph (toNonLoop G S) x := by
  ext y
  simp [mComp, mem_undirComp, mReach_iff_undirReach]

lemma mNumComps_eq_numComps (G : FiniteMultigraph V E) (S : Finset E) :
    mNumComps G S =
      DATG.Core.MatroidIntersection.numComps G.toMultiDigraph (toNonLoop G S) := by
  unfold mNumComps mComps DATG.Core.MatroidIntersection.numComps undirComps
  congr 1
  ext C
  simp [mComp_eq_undirComp]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma self_mem_mComp (G : FiniteMultigraph V E) (S : Finset E) (x : V) :
    x ∈ mComp G S x := by
  simp [mComp, mReach_refl]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma mem_mComp {G : FiniteMultigraph V E} {S : Finset E} {x y : V} :
    y ∈ mComp G S x ↔ mReach G S x y := by
  simp [mComp]

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma mComp_eq_of_reach {G : FiniteMultigraph V E} {S : Finset E} {x y : V}
    (h : mReach G S x y) : mComp G S x = mComp G S y := by
  ext z
  simp only [mem_mComp]
  exact ⟨fun hx => (mReach_symm h).trans hx, fun hy => h.trans hy⟩

/-- An edge set `F` is a forest in `G` if no edge connects vertices already connected in `F \ {e}`
(in particular, forests contain no self-loops and no parallel edges). -/
def IsMForest (G : FiniteMultigraph V E) (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ mReach G (F.erase e) (G.u e) (G.v e)

/-- A spanning tree of `G`: a connected forest on all vertices of `V`. -/
def IsMSpanningTree (G : FiniteMultigraph V E) (T : Finset E) : Prop :=
  IsMForest G T ∧ mNumComps G T = 1

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma isMForest_loopless {G : FiniteMultigraph V E} {F : Finset E} (hF : IsMForest G F)
    {e : E} (he : e ∈ F) : G.u e ≠ G.v e := by
  intro hloop
  exact hF e he (hloop ▸ mReach_refl G (F.erase e) (G.u e))

omit [Fintype V] in
lemma isMForest_iff_isForest (G : FiniteMultigraph V E) (F : Finset E) :
    IsMForest G F ↔
      (∀ e ∈ F, G.u e ≠ G.v e) ∧
      DATG.Core.MatroidIntersection.IsForest G.toMultiDigraph (toNonLoop G F) := by
  classical
  constructor
  · intro hF
    refine ⟨fun _ he => isMForest_loopless hF he, fun e he hreach => ?_⟩
    have hreach' : mReach G (F.erase e.1) (G.u e.1) (G.v e.1) := by
      have hsub : UndirReach G.toMultiDigraph (toNonLoop G (F.erase e.1)) (G.u e.1) (G.v e.1) := by
        rw [toNonLoop_erase]; exact hreach
      exact (mReach_iff_undirReach G (F.erase e.1) (G.u e.1) (G.v e.1)).mpr hsub
    exact hF e.1 (mem_toNonLoop.mp he) hreach'
  · rintro ⟨hnl, hfor⟩ e he hreach
    have he' : (⟨e, hnl e he⟩ : NonLoop G) ∈ toNonLoop G F := mem_toNonLoop.mpr he
    have hreach' : UndirReach G.toMultiDigraph ((toNonLoop G F).erase ⟨e, hnl e he⟩)
        (G.u e) (G.v e) := by
      rw [← toNonLoop_erase G F ⟨e, hnl e he⟩]
      exact (mReach_iff_undirReach G (F.erase e) (G.u e) (G.v e)).mp hreach
    exact hfor ⟨e, hnl e he⟩ he' hreach'

/-- Edges crossing a vertex cut `(A, Aᶜ)` (self-loops are excluded automatically). -/
def cutEdges (G : FiniteMultigraph V E) (A : Finset V) : Finset E :=
  Finset.univ.filter fun e => (G.u e ∈ A ∧ G.v e ∉ A) ∨ (G.u e ∉ A ∧ G.v e ∈ A)

omit [Fintype V] [DecidableEq E] in
@[simp]
lemma mem_cutEdges {G : FiniteMultigraph V E} {A : Finset V} {e : E} :
    e ∈ cutEdges G A ↔ (G.u e ∈ A ∧ G.v e ∉ A) ∨ (G.u e ∉ A ∧ G.v e ∈ A) := by
  simp [cutEdges]

omit [DecidableEq E] in
lemma cutEdges_compl (G : FiniteMultigraph V E) (A : Finset V) :
    cutEdges G Aᶜ = cutEdges G A := by
  ext e
  simp only [mem_cutEdges, Finset.mem_compl]
  tauto

/-- A finite partition of `V` into nonempty pairwise disjoint blocks covering `V`. -/
def IsVertexPartition (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, C.Nonempty) ∧
  (P : Set (Finset V)).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ

/-- Edges whose endpoints lie in distinct blocks of `P`. -/
def crossingEdges (G : FiniteMultigraph V E) (P : Finset (Finset V)) : Finset E :=
  Finset.univ.filter fun e => ∃ C ∈ P, G.u e ∈ C ∧ G.v e ∉ C

omit [Fintype V] [DecidableEq E] in
@[simp]
lemma mem_crossingEdges {G : FiniteMultigraph V E} {P : Finset (Finset V)} {e : E} :
    e ∈ crossingEdges G P ↔ ∃ C ∈ P, G.u e ∈ C ∧ G.v e ∉ C := by
  simp [crossingEdges]

omit [Fintype E] [DecidableEq E] in
lemma isVertexPartition_mComps (G : FiniteMultigraph V E) (A : Finset E) :
    IsVertexPartition (mComps G A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
    exact ⟨x, self_mem_mComp G A x⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨x₂, _, rfl⟩
    change Disjoint (mComp G A x₁) (mComp G A x₂)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have h1 := mComp_eq_of_reach (mem_mComp.mp hy1)
    have h2 := mComp_eq_of_reach (mem_mComp.mp hy2)
    exact hne (h1.trans h2.symm)
  · ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨mComp G A x, Finset.mem_image_of_mem _ (Finset.mem_univ x), self_mem_mComp G A x⟩

lemma crossingEdges_mComps_subset_sdiff (G : FiniteMultigraph V E) (A : Finset E) :
    crossingEdges G (mComps G A) ⊆ Finset.univ \ A := by
  intro e he
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ e, fun heA => ?_⟩
  rcases mem_crossingEdges.mp he with ⟨C, hC, hu, hv⟩
  rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
  have hux : mReach G A x (G.u e) := mem_mComp.mp hu
  have hstep : mAdj G A (G.u e) (G.v e) := ⟨e, heA, Or.inl ⟨rfl, rfl⟩⟩
  exact hv (mem_mComp.mpr (hux.tail hstep))

/-- Every edge set `A` satisfies `mNumComps G A = 1` when `G` is connected and `A = univ`;
conversely, any connected graph admits at most `mNumComps G A` parts when collapsing `A`. -/
private lemma card_sdiff_le_of_spanning_tree (G : FiniteMultigraph V E)
    {T : Finset E} (hT : IsMSpanningTree G T)
    {P : Finset (Finset V)} (hP : IsVertexPartition P) :
    P.card - 1 ≤ (T ∩ crossingEdges G P).card := by
  -- For any edge set `S ⊆ T`, consider the relation on `P` generated by edges of `S`.
  let blockOf : V → Finset V := fun x =>
    Classical.choose ((Finset.mem_biUnion.mp (by rw [hP.2.2]; exact Finset.mem_univ x)))
  have hblock_mem : ∀ x : V, blockOf x ∈ P := fun x =>
    (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [hP.2.2]; exact Finset.mem_univ x))).1
  have hmem_block : ∀ x : V, x ∈ blockOf x := fun x =>
    (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [hP.2.2]; exact Finset.mem_univ x))).2
  have hblock_eq : ∀ {x : V} {C : Finset V}, C ∈ P → x ∈ C → blockOf x = C := by
    intro x C hC hx
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 (hblock_mem x) hC hne) (hmem_block x) hx
  let H : MultiDigraph P {e : E // e ∈ T ∩ crossingEdges G P} :=
    { src := fun e => ⟨blockOf (G.u e.1), hblock_mem _⟩
      tgt := fun e => ⟨blockOf (G.v e.1), hblock_mem _⟩
      loopless := fun e heq => by
        have hcr := mem_crossingEdges.mp (Finset.mem_inter.mp e.2).2
        rcases hcr with ⟨C, hC, hu, hv⟩
        have h1 : blockOf (G.u e.1) = C := hblock_eq hC hu
        have h2 : blockOf (G.v e.1) = C := by
          have : blockOf (G.u e.1) = blockOf (G.v e.1) := congrArg Subtype.val heq
          exact this.symm.trans h1
        exact hv (h2 ▸ hmem_block (G.v e.1)) }
  have hreach_H : ∀ x y : V, mReach G T x y →
      UndirReach H Finset.univ ⟨blockOf x, hblock_mem x⟩ ⟨blockOf y, hblock_mem y⟩ := by
    intro x y h
    induction h with
    | refl => exact undirReach_refl _ _ _
    | @tail a b _ hstep ih =>
      rcases hstep with ⟨e, heT, hdir⟩
      by_cases hsame : blockOf (G.u e) = blockOf (G.v e)
      · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : (⟨blockOf (G.u e), hblock_mem _⟩ : P) = ⟨blockOf (G.v e), hblock_mem _⟩ :=
            Subtype.ext hsame
          exact ih.trans (by rw [this])
        · have : (⟨blockOf (G.v e), hblock_mem _⟩ : P) = ⟨blockOf (G.u e), hblock_mem _⟩ :=
            Subtype.ext hsame.symm
          exact ih.trans (by rw [this])
      · have hecr : e ∈ crossingEdges G P := by
          refine mem_crossingEdges.mpr ⟨blockOf (G.u e), hblock_mem _, hmem_block _, fun hv => ?_⟩
          exact hsame (hblock_eq (hblock_mem _) hv).symm
        let e' : {e : E // e ∈ T ∩ crossingEdges G P} := ⟨e, Finset.mem_inter.mpr ⟨heT, hecr⟩⟩
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih.tail ⟨e', Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
        · exact ih.tail ⟨e', Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩
  have hnc_H : DATG.Core.MatroidIntersection.numComps H Finset.univ ≤ 1 := by
    by_cases hPne : P.Nonempty
    · rcases hPne with ⟨C₀, hC₀⟩
      rcases hP.1 C₀ hC₀ with ⟨x₀, hx₀⟩
      have hcard_all : ∀ C : P,
          undirComp H Finset.univ C = undirComp H Finset.univ ⟨C₀, hC₀⟩ := by
        intro C
        rcases hP.1 C.1 C.2 with ⟨x, hx⟩
        have hcomp_eq : mComp G T x = mComp G T x₀ := by
          have h1 : mComp G T x ∈ mComps G T := Finset.mem_image_of_mem _ (Finset.mem_univ x)
          have h2 : mComp G T x₀ ∈ mComps G T := Finset.mem_image_of_mem _ (Finset.mem_univ x₀)
          exact Finset.card_le_one.mp (le_of_eq hT.2) _ h1 _ h2
        have hreach : mReach G T x x₀ := mem_mComp.mp (hcomp_eq ▸ self_mem_mComp G T x₀)
        have hH := hreach_H x x₀ hreach
        have hbx : (⟨blockOf x, hblock_mem x⟩ : P) = C := Subtype.ext (hblock_eq C.2 hx)
        have hbx₀ : (⟨blockOf x₀, hblock_mem x₀⟩ : P) = ⟨C₀, hC₀⟩ :=
          Subtype.ext (hblock_eq hC₀ hx₀)
        rw [hbx, hbx₀] at hH
        exact undirComp_eq_of_reach hH
      unfold DATG.Core.MatroidIntersection.numComps undirComps
      have hsub : (Finset.univ.image (undirComp H Finset.univ)) ⊆
          {undirComp H Finset.univ ⟨C₀, hC₀⟩} := by
        intro D hD
        rcases Finset.mem_image.mp hD with ⟨C, _, rfl⟩
        exact Finset.mem_singleton.mpr (hcard_all C)
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hPe : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPne
      subst hPe
      unfold DATG.Core.MatroidIntersection.numComps undirComps
      simp
  have hle := DATG.Core.MatroidIntersection.card_V_le_card_add_numComps H Finset.univ
  have hcardP : Fintype.card P = P.card := Fintype.card_coe P
  have hcardE : (Finset.univ : Finset {e : E // e ∈ T ∩ crossingEdges G P}).card =
      (T ∩ crossingEdges G P).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  omega

/-- **Nash-Williams (1961) / Tutte (1961) `k`-Disjoint Spanning-Tree Packing Theorem**
for finite multigraphs supporting parallel edges and self-loops (via
`DATG.Core.MatroidIntersection.tutte_nash_williams_tree_packing_iff`). -/
theorem nash_williams_tutte_tree_packing_iff
    (G : FiniteMultigraph V E) (hV : Nonempty V) (k : ℕ) :
    (∃ T : Fin k → Finset E,
        (∀ i, IsMSpanningTree G (T i)) ∧
        Pairwise (fun i j => Disjoint (T i) (T j))) ↔
      ∀ P : Finset (Finset V), IsVertexPartition P →
        k * (P.card - 1) ≤ (crossingEdges G P).card := by
  constructor
  · rintro ⟨T, hT, hdisj⟩ P hP
    calc k * (P.card - 1)
        = ∑ _i : Fin k, (P.card - 1) := by simp
      _ ≤ ∑ i : Fin k, (T i ∩ crossingEdges G P).card :=
          Finset.sum_le_sum fun i _ => card_sdiff_le_of_spanning_tree G (hT i) hP
      _ = ((Finset.univ : Finset (Fin k)).biUnion (fun i => T i ∩ crossingEdges G P)).card := by
          symm
          exact Finset.card_biUnion fun i _ j _ hij =>
            (hdisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
      _ ≤ (crossingEdges G P).card :=
          Finset.card_le_card fun e he => by
            rcases Finset.mem_biUnion.mp he with ⟨_, _, hmem⟩
            exact (Finset.mem_inter.mp hmem).2
  · intro hpart
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · have hconn : mNumComps G Finset.univ = 1 := by
        have hpos : 1 ≤ mNumComps G Finset.univ := by
          obtain ⟨x₀⟩ := hV
          exact Finset.card_pos.mpr ⟨mComp G Finset.univ x₀,
            Finset.mem_image_of_mem _ (Finset.mem_univ x₀)⟩
        have hcond := hpart (mComps G Finset.univ) (isVertexPartition_mComps G Finset.univ)
        have hcross : (crossingEdges G (mComps G Finset.univ)).card = 0 := by
          have hsub := crossingEdges_mComps_subset_sdiff G Finset.univ
          rw [Finset.sdiff_self] at hsub
          exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
        rw [hcross] at hcond
        have hsub0 : mNumComps G Finset.univ - 1 = 0 := by
          by_contra hne
          have h1 : 1 ≤ mNumComps G Finset.univ - 1 := Nat.pos_of_ne_zero hne
          have h2 : 1 ≤ k * (mNumComps G Finset.univ - 1) := Nat.mul_pos hk h1
          exact (Nat.not_lt.mpr hcond) (Nat.lt_of_lt_of_le (by omega) h2)
        change (mComps G Finset.univ).card = 1
        have hpos' : 1 ≤ (mComps G Finset.univ).card := hpos
        have hsub0' : (mComps G Finset.univ).card - 1 = 0 := hsub0
        omega
      have hconn' :
          DATG.Core.MatroidIntersection.numComps G.toMultiDigraph Finset.univ = 1 := by
        rw [mNumComps_eq_numComps] at hconn
        have htu : toNonLoop G Finset.univ = (Finset.univ : Finset (NonLoop G)) := by
          ext e; simp
        rwa [htu] at hconn
      have hcut_nl : ∀ A : Finset (NonLoop G),
          k * (DATG.Core.MatroidIntersection.numComps G.toMultiDigraph A - 1) ≤
            (Finset.univ \ A).card := by
        intro A
        let A₀ := ofNonLoop G A
        have hA : toNonLoop G A₀ = A := toNonLoop_ofNonLoop G A
        rw [← hA, ← mNumComps_eq_numComps G A₀]
        have h1 := hpart (mComps G A₀) (isVertexPartition_mComps G A₀)
        refine le_trans h1 ?_
        have hnl_of_mem : ∀ e ∈ crossingEdges G (mComps G A₀), G.u e ≠ G.v e := by
          intro e he hloop
          rcases mem_crossingEdges.mp he with ⟨_, _, hu, hv⟩
          exact hv (hloop ▸ hu)
        have hsub_nl : (crossingEdges G (mComps G A₀)).attach.card ≤ (Finset.univ \ A).card := by
          refine Finset.card_le_card_of_injOn
            (fun e => (⟨e.1, hnl_of_mem e.1 e.2⟩ : NonLoop G))
            ?_ ?_
          · intro e _
            change (⟨e.1, hnl_of_mem e.1 e.2⟩ : NonLoop G) ∈ Finset.univ \ A
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
            have hnotA₀ : e.1 ∉ A₀ :=
              (Finset.mem_sdiff.mp (crossingEdges_mComps_subset_sdiff G A₀ e.2)).2
            exact hnotA₀ (mem_ofNonLoop.mpr ⟨hnl_of_mem e.1 e.2, hmem⟩)
          · intro e₁ _ e₂ _ heq
            exact Subtype.ext (by
              have := congrArg Subtype.val heq
              simpa using this)
        rw [hA]
        simpa [Finset.card_attach] using hsub_nl
      obtain ⟨T', hT', hdisj'⟩ :=
        (DATG.Core.MatroidIntersection.tutte_nash_williams_tree_packing_iff
          G.toMultiDigraph hconn' k).mpr hcut_nl
      refine ⟨fun i => ofNonLoop G (T' i), ?_, ?_⟩
      · intro i
        dsimp only
        have hnl : ∀ e ∈ ofNonLoop G (T' i), G.u e ≠ G.v e := fun e he => (mem_ofNonLoop.mp he).1
        refine ⟨(isMForest_iff_isForest G _).mpr ⟨hnl, ?_⟩, ?_⟩
        · rw [toNonLoop_ofNonLoop]; exact (hT' i).1
        · rw [mNumComps_eq_numComps, toNonLoop_ofNonLoop]; exact (hT' i).2
      · intro i j hij
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases mem_ofNonLoop.mp he1 with ⟨hnl, h1⟩
        rcases mem_ofNonLoop.mp he2 with ⟨_, h2⟩
        exact Finset.disjoint_left.mp (hdisj' hij) h1 h2

/-- Specialization of Nash-Williams / Tutte to `k = 2` edge-disjoint spanning trees. -/
theorem nash_williams_tutte_two_spanning_trees (G : FiniteMultigraph V E) (hV : Nonempty V)
    (hpart : ∀ P : Finset (Finset V), IsVertexPartition P → 2 ≤ P.card →
      2 * (P.card - 1) ≤ (crossingEdges G P).card) :
    ∃ T₁ T₂ : Finset E, IsMSpanningTree G T₁ ∧ IsMSpanningTree G T₂ ∧ Disjoint T₁ T₂ := by
  have hpart' : ∀ P : Finset (Finset V), IsVertexPartition P →
      2 * (P.card - 1) ≤ (crossingEdges G P).card := by
    intro P hP
    by_cases h2 : 2 ≤ P.card
    · exact hpart P hP h2
    · have : P.card - 1 = 0 := by omega
      simp [this]
  obtain ⟨T, hT, hdisj⟩ := (nash_williams_tutte_tree_packing_iff G hV 2).mpr hpart'
  exact ⟨T 0, T 1, hT 0, hT 1, hdisj (by decide)⟩

/-- **4-Edge-Connected 2-Tree Packing Corollary:**
Every finite 4-edge-connected multigraph (every nonempty proper cut has at least 4 edges)
contains two edge-disjoint spanning trees. -/
theorem four_edge_connected_two_spanning_trees (G : FiniteMultigraph V E) (hV : Nonempty V)
    (h4 : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 4 ≤ (cutEdges G A).card) :
    ∃ T₁ T₂ : Finset E, IsMSpanningTree G T₁ ∧ IsMSpanningTree G T₂ ∧ Disjoint T₁ T₂ := by
  apply nash_williams_tutte_two_spanning_trees G hV
  intro P hP hP2
  have hsum_ge : 4 * P.card ≤ ∑ C ∈ P, (cutEdges G C).card := by
    calc 4 * P.card = ∑ _C ∈ P, (4 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ P, (cutEdges G C).card := by
          refine Finset.sum_le_sum fun C hC => h4 C (hP.1 C hC) ?_
          intro hCu
          have hrest : ∃ C' ∈ P, C' ≠ C := by
            have hne : (P.erase C).Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hC]; omega)
            rcases hne with ⟨C', hC'⟩
            exact ⟨C', Finset.mem_of_mem_erase hC', Finset.ne_of_mem_erase hC'⟩
          rcases hrest with ⟨C', hC', hne⟩
          rcases hP.1 C' hC' with ⟨x, hx⟩
          exact Finset.disjoint_left.mp (hP.2.1 hC' hC hne) hx (hCu ▸ Finset.mem_univ x)
  have hdouble : ∑ C ∈ P, (cutEdges G C).card = 2 * (crossingEdges G P).card := by
    have hblock : ∀ x : V, ∃! C, C ∈ P ∧ x ∈ C := by
      intro x
      have hx : x ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
      refine ⟨C, ⟨hC, hxC⟩, fun C' ⟨hC', hxC'⟩ => ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hP.2.1 hC' hC hne) hxC' hxC
    calc ∑ C ∈ P, (cutEdges G C).card
        = ∑ C ∈ P, ∑ e : E, if e ∈ cutEdges G C then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun C _ => ?_
            rw [← Finset.card_filter]; congr 1; ext e; simp
      _ = ∑ e : E, ∑ C ∈ P, if e ∈ cutEdges G C then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ e : E, if e ∈ crossingEdges G P then (2 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            obtain ⟨Cu, ⟨hCu, huCu⟩, huniq_u⟩ := hblock (G.u e)
            obtain ⟨Cv, ⟨hCv, hvCv⟩, huniq_v⟩ := hblock (G.v e)
            by_cases hsame : Cu = Cv
            · subst hsame
              have hnot : e ∉ crossingEdges G P := by
                intro hcr
                rcases mem_crossingEdges.mp hcr with ⟨C, hC, huC, hvC⟩
                have := huniq_u C ⟨hC, huC⟩
                subst this
                exact hvC hvCv
              simp only [hnot, ↓reduceIte]
              refine Finset.sum_eq_zero fun C hC => ?_
              split_ifs with hmem
              · rcases mem_cutEdges.mp hmem with ⟨huC, hvC⟩ | ⟨huC, hvC⟩
                · have := huniq_u C ⟨hC, huC⟩; subst this; exact (hvC hvCv).elim
                · have := huniq_v C ⟨hC, hvC⟩; subst this; exact (huC huCu).elim
              · rfl
            · have hcr : e ∈ crossingEdges G P :=
                mem_crossingEdges.mpr ⟨Cu, hCu, huCu, fun hv => hsame (huniq_v Cu ⟨hCu, hv⟩)⟩
              simp only [hcr, ↓reduceIte]
              have hfilt : P.filter (fun C => e ∈ cutEdges G C) = {Cu, Cv} := by
                ext C
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hC, hmem⟩
                  rcases mem_cutEdges.mp hmem with ⟨huC, _⟩ | ⟨_, hvC⟩
                  · exact Or.inl (huniq_u C ⟨hC, huC⟩)
                  · exact Or.inr (huniq_v C ⟨hC, hvC⟩)
                · rintro (rfl | rfl)
                  · exact ⟨hCu, mem_cutEdges.mpr (Or.inl ⟨huCu,
                      fun hv => hsame (huniq_v C ⟨hCu, hv⟩)⟩)⟩
                  · exact ⟨hCv, mem_cutEdges.mpr (Or.inr ⟨fun hu =>
                      hsame (huniq_u C ⟨hCv, hu⟩).symm, hvCv⟩)⟩
              rw [← Finset.card_filter, hfilt, Finset.card_pair hsame]
      _ = 2 * (crossingEdges G P).card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 2; ext e; simp
  omega

end MultigraphDefs

/-! ## Section 2: Parity Fundamental-Cycle Circulations & Nowhere-Zero Flow Perturbation -/

section FlowsAndCirculations

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Net divergence `(∂ f)_x = ∑_{u e = x} f e - ∑_{v e = x} f e` of an integer flow
(self-loops cancel identically). -/
def mDiv (G : FiniteMultigraph V E) (f : E → ℤ) (x : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => G.u e = x), f e) -
  (∑ e ∈ Finset.univ.filter (fun e => G.v e = x), f e)

/-- An integer circulation has zero divergence at every vertex. -/
def IsMCirculation (G : FiniteMultigraph V E) (c : E → ℤ) : Prop :=
  ∀ x : V, mDiv G c x = 0

omit [Fintype V] [DecidableEq E] in
lemma mDiv_zero (G : FiniteMultigraph V E) (x : V) : mDiv G (fun _ => 0) x = 0 := by
  simp [mDiv]

omit [Fintype V] [DecidableEq E] in
lemma mDiv_add (G : FiniteMultigraph V E) (f g : E → ℤ) (x : V) :
    mDiv G (fun e => f e + g e) x = mDiv G f x + mDiv G g x := by
  simp only [mDiv, Finset.sum_add_distrib]
  abel

omit [Fintype V] [DecidableEq E] in
lemma mDiv_smul (G : FiniteMultigraph V E) (k : ℤ) (f : E → ℤ) (x : V) :
    mDiv G (fun e => k * f e) x = k * mDiv G f x := by
  simp only [mDiv, ← Finset.mul_sum, mul_sub]

omit [Fintype V] in
lemma mDiv_single (G : FiniteMultigraph V E) (e₀ : E) (val : ℤ) (x : V) :
    mDiv G (fun e => if e = e₀ then val else 0) x =
      (if G.u e₀ = x then val else 0) - (if G.v e₀ = x then val else 0) := by
  simp only [mDiv, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype V] [DecidableEq E] in
lemma mDiv_sum {ι : Type*} (G : FiniteMultigraph V E) (s : Finset ι) (f : ι → E → ℤ) (x : V) :
    mDiv G (fun e => ∑ i ∈ s, f i e) x = ∑ i ∈ s, mDiv G (f i) x := by
  simp only [mDiv, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ.filter (fun e => G.u e = x)),
      Finset.sum_comm (s := Finset.univ.filter (fun e => G.v e = x))]

/-- Multigraph incidence degree of `x` in edge set `S` (each self-loop contributes `2`). -/
def incDeg (G : FiniteMultigraph V E) (S : Finset E) (x : V) : ℕ :=
  (S.filter fun e => G.u e = x).card + (S.filter fun e => G.v e = x).card

omit [Fintype E] [DecidableEq E] in
lemma sum_incDeg (G : FiniteMultigraph V E) (S : Finset E) :
    ∑ x : V, incDeg G S x = 2 * S.card := by
  have hcard : ∀ (f : E → V), ∑ x : V, (S.filter fun e => f e = x).card = S.card := by
    intro f
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (f e))
  simp_rw [incDeg, Finset.sum_add_distrib, hcard]
  omega

omit [Fintype V] [Fintype E] in
lemma incDeg_union_of_disjoint (G : FiniteMultigraph V E) {S T : Finset E}
    (hdisj : Disjoint S T) (x : V) :
    incDeg G (S ∪ T) x = incDeg G S x + incDeg G T x := by
  unfold incDeg
  rw [Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  omega

omit [Fintype V] [Fintype E] in
lemma incDeg_sdiff_of_subset (G : FiniteMultigraph V E) {S T : Finset E}
    (hsub : T ⊆ S) (x : V) :
    incDeg G (S \ T) x + incDeg G T x = incDeg G S x := by
  have h := incDeg_union_of_disjoint G (disjoint_sdiff_self_left (x := T) (y := S)) x
  rw [Finset.sdiff_union_of_subset hsub] at h
  exact h.symm

omit [Fintype V] [Fintype E] in
lemma incDeg_erase_loop (G : FiniteMultigraph V E) {F : Finset E} {e : E}
    (he : e ∈ F) (hloop : G.u e = G.v e) (x : V) :
    incDeg G (F.erase e) x + (if G.u e = x then 2 else 0) = incDeg G F x := by
  have h := incDeg_sdiff_of_subset G (Finset.singleton_subset_iff.mpr he) x
  rw [← Finset.erase_eq] at h
  have hs : incDeg G {e} x = if G.u e = x then 2 else 0 := by
    unfold incDeg
    rw [Finset.filter_singleton, Finset.filter_singleton, ← hloop]
    by_cases hx : G.u e = x <;> simp [hx]
  omega

omit [Fintype E] [DecidableEq E] in
lemma sum_incDeg_mComp_even (G : FiniteMultigraph V E) (S : Finset E) (x₀ : V) :
    Even (∑ x ∈ mComp G S x₀, incDeg G S x) := by
  let C := mComp G S x₀
  let SC := S.filter fun e => G.u e ∈ C ∧ G.v e ∈ C
  have hsame : ∀ e ∈ S, (G.u e ∈ C ↔ G.v e ∈ C) := by
    intro e he
    simp only [C, mem_mComp]
    exact ⟨fun h => h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
      fun h => h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hcard : ∀ (f : E → V), (∀ e ∈ S, f e ∈ C ↔ e ∈ SC) →
      ∑ x ∈ C, (S.filter fun e => f e = x).card = SC.card := by
    intro f hiff
    have heq : SC = S.filter (fun e => f e ∈ C) := by
      ext e
      simp only [Finset.mem_filter]
      constructor
      · intro hSC
        have heS : e ∈ S := (Finset.mem_filter.mp hSC).1
        exact ⟨heS, (hiff e heS).mpr hSC⟩
      · intro ⟨heS, hfC⟩
        exact (hiff e heS).mp hfC
    rw [heq]
    have hfw := Finset.card_eq_sum_card_fiberwise
      (s := S.filter fun e => f e ∈ C) (f := f) (t := C)
      (fun e he => (Finset.mem_filter.mp he).2)
    rw [hfw]
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1; ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨heS, hfx⟩; exact ⟨⟨heS, hfx.symm ▸ hx⟩, hfx⟩
    · rintro ⟨⟨heS, _⟩, hfx⟩; exact ⟨heS, hfx⟩
  have h1 := hcard G.u fun e he => by
    simp only [SC, Finset.mem_filter, he, true_and]; exact ⟨fun h => ⟨h, (hsame e he).mp h⟩, fun h => h.1⟩
  have h2 := hcard G.v fun e he => by
    simp only [SC, Finset.mem_filter, he, true_and]; exact ⟨fun h => ⟨(hsame e he).mpr h, h⟩, fun h => h.2⟩
  refine ⟨SC.card, ?_⟩
  simp_rw [incDeg, Finset.sum_add_distrib]
  rw [h1, h2]

omit [Fintype E] in
/-- Removing an edge from a spanning tree splits `V` into exactly two components. -/
private lemma mReach_split_of_erase (G : FiniteMultigraph V E) {T : Finset E}
    (hT : IsMSpanningTree G T) {e : E} (he : e ∈ T) (y : V) :
    mReach G (T.erase e) (G.u e) y ∨ mReach G (T.erase e) (G.v e) y := by
  have hreach_all : mReach G T (G.u e) y := by
    have h1 : mComp G T (G.u e) ∈ mComps G T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h2 : mComp G T y ∈ mComps G T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hEq := Finset.card_le_one.mp (le_of_eq hT.2) _ h1 _ h2
    exact mem_mComp.mp (hEq ▸ self_mem_mComp G T y)
  induction hreach_all with
  | refl => exact Or.inl (mReach_refl _ _ _)
  | @tail a b _ hstep ih =>
    rcases hstep with ⟨e', he', hdir⟩
    by_cases hee : e' = e
    · subst hee
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (mReach_refl _ _ _)
      · exact Or.inl (mReach_refl _ _ _)
    · have hmem : e' ∈ T.erase e := Finset.mem_erase.mpr ⟨hee, he'⟩
      rcases ih with hu | hv
      · exact Or.inl (hu.tail ⟨e', hmem, hdir⟩)
      · exact Or.inr (hv.tail ⟨e', hmem, hdir⟩)

omit [Fintype E] in
/-- **Cut-Parity Even Extension Lemma:**
Given a spanning tree `T` of `G` and any edge set `S` disjoint from `T`, there exists `T₀ ⊆ T`
such that every vertex has even incidence degree in `S ∪ T₀`. -/
lemma exists_even_extension_of_spanning_tree (G : FiniteMultigraph V E)
    {T S : Finset E} (hT : IsMSpanningTree G T) (hdisj : Disjoint S T) :
    ∃ T₀ : Finset E, T₀ ⊆ T ∧ ∀ x : V, Even (incDeg G (S ∪ T₀) x) := by
  let T₀ : Finset E := T.filter fun e =>
    Odd (∑ y ∈ mComp G (T.erase e) (G.u e), incDeg G S y)
  have hT₀_sub : T₀ ⊆ T := Finset.filter_subset _ _
  refine ⟨T₀, hT₀_sub, fun x => ?_⟩
  let incT : Finset E := T.filter fun e => G.u e = x ∨ G.v e = x
  let otherEnd : E → V := fun e => if G.u e = x then G.v e else G.u e
  let branch : E → Finset V := fun e => mComp G (T.erase e) (otherEnd e)
  have hT_nl : ∀ e ∈ T, G.u e ≠ G.v e := fun _ he => isMForest_loopless hT.1 he
  have hbranch_not_x : ∀ e ∈ incT, x ∉ branch e := by
    intro e he hx
    rcases Finset.mem_filter.mp he with ⟨heT, hux | hvx⟩
    · have h : mReach G (T.erase e) (G.v e) (G.u e) := by
        simpa [branch, otherEnd, hux] using mem_mComp.mp hx
      exact hT.1 e heT (mReach_symm h)
    · have hne : G.u e ≠ x := fun h => hT_nl e heT (h.trans hvx.symm)
      have h : mReach G (T.erase e) (G.u e) (G.v e) := by
        simpa [branch, otherEnd, hne, hvx] using mem_mComp.mp hx
      exact hT.1 e heT h
  have hreach_avoid : ∀ {e₁ e₂ : E}, e₁ ∈ incT → e₂ ∈ incT → e₁ ≠ e₂ →
      ∀ y ∈ branch e₁, mReach G (T.erase e₂) (otherEnd e₁) y := by
    intro e₁ e₂ he₁ he₂ hne y hy
    have hnx := hbranch_not_x e₁ he₁
    have h1 : mReach G (T.erase e₁) (otherEnd e₁) y := mem_mComp.mp hy
    induction h1 with
    | refl => exact mReach_refl _ _ _
    | @tail a b hab hstep ih =>
      rcases hstep with ⟨e', he', hdir⟩
      have ha_ne : a ≠ x := fun h => hnx (mem_mComp.mpr (h ▸ hab))
      have hb_ne : b ≠ x := fun h => hnx (mem_mComp.mpr (h ▸ hab.tail ⟨e', he', hdir⟩))
      have he'_ne : e' ≠ e₂ := by
        intro heq
        subst heq
        rcases (Finset.mem_filter.mp he₂).2 with hux | hvx <;>
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ha_ne (h1.symm.trans hux)
        · exact hb_ne (h1.symm.trans hux)
        · exact hb_ne (h2.symm.trans hvx)
        · exact ha_ne (h2.symm.trans hvx)
      have ha_mem : a ∈ branch e₁ := mem_mComp.mpr hab
      exact (ih ha_mem).tail ⟨e', Finset.mem_erase.mpr ⟨he'_ne, Finset.mem_of_mem_erase he'⟩, hdir⟩
  have hbranch_disj : ∀ e₁ ∈ incT, ∀ e₂ ∈ incT, e₁ ≠ e₂ → Disjoint (branch e₁) (branch e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hr1 : mReach G (T.erase e₂) (otherEnd e₁) y := hreach_avoid he₁ he₂ hne y hy₁
    have hr2 : mReach G (T.erase e₂) y (otherEnd e₂) := mReach_symm (mem_mComp.mp hy₂)
    have hstep : mAdj G (T.erase e₂) x (otherEnd e₁) := by
      refine ⟨e₁, Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp he₁).1⟩, ?_⟩
      rcases (Finset.mem_filter.mp he₁).2 with hux | hvx
      · exact Or.inl ⟨hux, by simp [otherEnd, hux]⟩
      · have hne' : G.u e₁ ≠ x := fun h => hT_nl e₁ (Finset.mem_filter.mp he₁).1 (h.trans hvx.symm)
        exact Or.inr ⟨by simp [otherEnd, hne'], hvx⟩
    have hrx : mReach G (T.erase e₂) (otherEnd e₂) x :=
      mReach_symm (((Relation.ReflTransGen.single hstep).trans hr1).trans hr2)
    exact hbranch_not_x e₂ he₂ (mem_mComp.mpr hrx)
  have hbranch_cover : ∀ y : V, y = x ∨ ∃ e ∈ incT, y ∈ branch e := by
    intro y
    have hreach_xy : mReach G T x y := by
      have h1 : mComp G T x ∈ mComps G T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have h2 : mComp G T y ∈ mComps G T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact mem_mComp.mp ((Finset.card_le_one.mp (le_of_eq hT.2) _ h1 _ h2) ▸ self_mem_mComp G T y)
    induction hreach_xy with
    | refl => exact Or.inl rfl
    | @tail a b _ hstep ih =>
      by_cases hbx : b = x
      · exact Or.inl hbx
      · rcases hstep with ⟨e, heT, hdir⟩
        by_cases hax : a = x
        · subst hax
          right
          have heinc : e ∈ incT := Finset.mem_filter.mpr ⟨heT, by
            rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Or.inl h1
            · exact Or.inr h2⟩
          refine ⟨e, heinc, mem_mComp.mpr ?_⟩
          have hob : otherEnd e = b := by
            rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [otherEnd, h1, h2]
            · have hne' : G.u e ≠ a := fun h => hT_nl e heT (h.trans h2.symm)
              dsimp only [otherEnd]
              rw [ite_eq_right hne', h1]
          rw [hob]; exact mReach_refl _ _ _
        · rcases ih with rfl | ⟨e₀, he₀, ha₀⟩
          · exact (hax rfl).elim
          · by_cases hee : e = e₀
            · subst hee
              exfalso
              rcases (Finset.mem_filter.mp he₀).2 with hux | hvx <;>
              rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hax (h1.symm.trans hux)
              · exact hbx (h1.symm.trans hux)
              · exact hbx (h2.symm.trans hvx)
              · exact hax (h2.symm.trans hvx)
            · right
              refine ⟨e₀, he₀, mem_mComp.mpr ((mem_mComp.mp ha₀).tail
                ⟨e, Finset.mem_erase.mpr ⟨hee, heT⟩, hdir⟩)⟩
  have hpart_sum : incDeg G S x + ∑ e ∈ incT, ∑ y ∈ branch e, incDeg G S y = 2 * S.card := by
    have hdisj_all : (incT : Set E).PairwiseDisjoint branch := fun e₁ he₁ e₂ he₂ hne =>
      hbranch_disj e₁ he₁ e₂ he₂ hne
    have hdisj_x : Disjoint ({x} : Finset V) (incT.biUnion branch) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_singleton.mp hy1] at hy2
      rcases Finset.mem_biUnion.mp hy2 with ⟨e, he, hx⟩
      exact hbranch_not_x e he hx
    have hunion : ({x} : Finset V) ∪ incT.biUnion branch = Finset.univ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
        iff_true]
      exact hbranch_cover y
    calc incDeg G S x + ∑ e ∈ incT, ∑ y ∈ branch e, incDeg G S y
        = ∑ y ∈ {x}, incDeg G S y + ∑ y ∈ incT.biUnion branch, incDeg G S y := by
            rw [Finset.sum_singleton, Finset.sum_biUnion hdisj_all]
      _ = ∑ y ∈ ({x} : Finset V) ∪ incT.biUnion branch, incDeg G S y :=
            (Finset.sum_union hdisj_x).symm
      _ = ∑ y : V, incDeg G S y := by rw [hunion]
      _ = 2 * S.card := sum_incDeg G S
  have hparity_e : ∀ e ∈ incT,
      (∑ y ∈ branch e, incDeg G S y) % 2 = if e ∈ T₀ then 1 else 0 := by
    intro e he
    have heT : e ∈ T := (Finset.mem_filter.mp he).1
    have hcomp_disj : Disjoint (mComp G (T.erase e) (G.u e)) (mComp G (T.erase e) (G.v e)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact hT.1 e heT ((mem_mComp.mp hy1).trans (mReach_symm (mem_mComp.mp hy2)))
    have hcomp_union : mComp G (T.erase e) (G.u e) ∪ mComp G (T.erase e) (G.v e) = Finset.univ := by
      ext y; simp only [Finset.mem_union, mem_mComp, Finset.mem_univ, iff_true]
      exact mReach_split_of_erase G hT heT y
    have hsum_uv :
        (∑ y ∈ mComp G (T.erase e) (G.u e), incDeg G S y) +
        (∑ y ∈ mComp G (T.erase e) (G.v e), incDeg G S y) = 2 * S.card := by
      rw [← Finset.sum_union hcomp_disj, hcomp_union, sum_incDeg]
    have hmod_eq : (∑ y ∈ branch e, incDeg G S y) % 2 =
        (∑ y ∈ mComp G (T.erase e) (G.u e), incDeg G S y) % 2 := by
      dsimp only [branch, otherEnd]
      split_ifs with hux
      · omega
      · rfl
    rw [hmod_eq]
    by_cases hodd : Odd (∑ y ∈ mComp G (T.erase e) (G.u e), incDeg G S y)
    · have hm : e ∈ T₀ := Finset.mem_filter.mpr ⟨heT, hodd⟩
      simp only [hm, ↓reduceIte]
      exact Nat.odd_iff.mp hodd
    · have hm : e ∉ T₀ := fun h => hodd (Finset.mem_filter.mp h).2
      simp only [hm, ↓reduceIte]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)
  have hincT₀ : incDeg G T₀ x = (incT.filter fun e => e ∈ T₀).card := by
    unfold incDeg
    have hdisj_uv : Disjoint (T₀.filter fun e => G.u e = x) (T₀.filter fun e => G.v e = x) := by
      refine Finset.disjoint_filter.mpr fun e he hux hvx => ?_
      exact hT_nl e (hT₀_sub he) (hux.trans hvx.symm)
    rw [← Finset.card_union_of_disjoint hdisj_uv]
    congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, incT]
    exact ⟨fun h => h.elim (fun ⟨he, hu⟩ => ⟨⟨hT₀_sub he, Or.inl hu⟩, he⟩)
        (fun ⟨he, hv⟩ => ⟨⟨hT₀_sub he, Or.inr hv⟩, he⟩),
      fun ⟨⟨_, huv⟩, he⟩ => huv.elim (fun hu => Or.inl ⟨he, hu⟩) (fun hv => Or.inr ⟨he, hv⟩)⟩
  have hsum_mod : (∑ e ∈ incT, ∑ y ∈ branch e, incDeg G S y) % 2 = incDeg G T₀ x % 2 := by
    rw [hincT₀, Finset.card_filter]
    have hcongr : ∀ e ∈ incT,
        (∑ y ∈ branch e, incDeg G S y) % 2 = (if e ∈ T₀ then (1 : ℕ) else 0) := hparity_e
    have hmod_sum : ∀ (s : Finset E) (f g : E → ℕ), (∀ e ∈ s, f e % 2 = g e) →
        (∑ e ∈ s, f e) % 2 = (∑ e ∈ s, g e) % 2 := by
      intro s f g hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 := hfg a (Finset.mem_insert_self a s)
        have h2 := ih fun e he => hfg e (Finset.mem_insert_of_mem he)
        omega
    exact hmod_sum incT _ _ hcongr
  rw [incDeg_union_of_disjoint G (hdisj.mono_right hT₀_sub) x, Nat.even_iff]
  omega

private def IsOWalk (G : FiniteMultigraph V E) (F : Finset E) :
    V → V → List (E × Bool) → Prop
  | s, t, [] => s = t
  | s, t, (e, fwd) :: rest =>
      e ∈ F ∧
      (if fwd then G.u e = s ∧ IsOWalk G F (G.v e) t rest
       else G.v e = s ∧ IsOWalk G F (G.u e) t rest)

omit [Fintype V] in
/-- Extract a simple (edge-distinct) oriented trail from `a` to `b` in edge set `F`. -/
private lemma exists_simple_trail_of_mReach (G : FiniteMultigraph V E) (F : Finset E)
    {a b : V} (hr : mReach G F a b) :
    ∃ l : List (E × Bool),
      (l.map Prod.fst).Nodup ∧
      (∀ s ∈ l, s.1 ∈ F) ∧
      (∀ x : V,
        ∑ i : Fin l.length,
          mDiv G (fun e => if e = l[i].1 then (if l[i].2 then (1 : ℤ) else -1) else 0) x =
        (if a = x then (1 : ℤ) else 0) - (if b = x then (1 : ℤ) else 0)) := by
  classical
  have happ_owalk : ∀ {s t q : V} {w₁ w₂ : List (E × Bool)},
      IsOWalk G F s t w₁ → IsOWalk G F t q w₂ → IsOWalk G F s q (w₁ ++ w₂) := by
    intro s t q w₁ w₂
    induction w₁ generalizing s with
    | nil =>
      intro h1 h2
      change s = t at h1
      subst h1
      exact h2
    | cons hd tl ihw =>
      intro h1 h2
      rcases hd with ⟨e, fwd⟩
      change e ∈ F ∧ (if fwd then G.u e = s ∧ IsOWalk G F (G.v e) t tl
        else G.v e = s ∧ IsOWalk G F (G.u e) t tl) at h1
      change e ∈ F ∧ (if fwd then G.u e = s ∧ IsOWalk G F (G.v e) q (tl ++ w₂)
        else G.v e = s ∧ IsOWalk G F (G.u e) q (tl ++ w₂))
      refine ⟨h1.1, ?_⟩
      cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      · exact ⟨h1.2.1, ihw h1.2.2 h2⟩
      · exact ⟨h1.2.1, ihw h1.2.2 h2⟩
  have hex_walk : ∀ x y : V, mReach G F x y → ∃ w, IsOWalk G F x y w := by
    intro x y h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | @tail p q _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      rcases hstep with ⟨e, heF, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨w ++ [(e, true)], happ_owalk hw ⟨heF, by simp [IsOWalk, h1, h2]⟩⟩
      · exact ⟨w ++ [(e, false)], happ_owalk hw ⟨heF, by simp [IsOWalk, h2, h1]⟩⟩
  have hwalk_verts : ∀ {s t : V} {w : List (E × Bool)}, IsOWalk G F s t w →
      ∀ (e : E) (fwd : Bool) (w₁ w₂ : List (E × Bool)),
        w = w₁ ++ (e, fwd) :: w₂ →
        IsOWalk G F s (if fwd then G.u e else G.v e) w₁ ∧
        IsOWalk G F (if fwd then G.v e else G.u e) t w₂ := by
    intro s t w hw e fwd w₁ w₂ heq
    induction w₁ generalizing s w with
    | nil =>
      subst heq
      change e ∈ F ∧ (if fwd then G.u e = s ∧ IsOWalk G F (G.v e) t w₂
        else G.v e = s ∧ IsOWalk G F (G.u e) t w₂) at hw
      cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
      · exact ⟨hw.2.1.symm, hw.2.2⟩
      · exact ⟨hw.2.1.symm, hw.2.2⟩
    | cons hd tl ihw =>
      subst heq
      rcases hd with ⟨e', fwd'⟩
      change e' ∈ F ∧ (if fwd' then G.u e' = s ∧ IsOWalk G F (G.v e') t (tl ++ (e, fwd) :: w₂)
        else G.v e' = s ∧ IsOWalk G F (G.u e') t (tl ++ (e, fwd) :: w₂)) at hw
      cases fwd' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
      · obtain ⟨h1, h2⟩ := ihw hw.2.2 rfl
        exact ⟨⟨hw.1, by simp [hw.2.1, h1]⟩, h2⟩
      · obtain ⟨h1, h2⟩ := ihw hw.2.2 rfl
        exact ⟨⟨hw.1, by simp [hw.2.1, h1]⟩, h2⟩
  have hmem_of_owalk : ∀ {s t : V} {l : List (E × Bool)}, IsOWalk G F s t l →
      ∀ x ∈ l, x.1 ∈ F := by
    intro s t l hl
    induction l generalizing s with
    | nil => intro x hx; cases hx
    | cons hd tl ihl =>
      rcases hd with ⟨e', fwd'⟩
      change e' ∈ F ∧ (if fwd' then G.u e' = s ∧ IsOWalk G F (G.v e') t tl
        else G.v e' = s ∧ IsOWalk G F (G.u e') t tl) at hl
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hl.1
      · cases fwd' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl
        · exact ihl hl.2.2 x hxtl
        · exact ihl hl.2.2 x hxtl
  have hshort : ∀ (n : ℕ) (w : List (E × Bool)), w.length ≤ n → IsOWalk G F a b w →
      ∃ l : List (E × Bool), (l.map Prod.fst).Nodup ∧ IsOWalk G F a b l := by
    intro n
    induction n with
    | zero =>
      intro w hlen hw
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact ⟨[], List.nodup_nil, hw⟩
    | succ n ih =>
      intro w hlen hw
      by_cases hnd : (w.map Prod.fst).Nodup
      · exact ⟨w, hnd, hw⟩
      · have hdup : ∃ i j : ℕ, ∃ (hi : i < w.length) (hj : j < w.length),
            i < j ∧ (w[i]'hi).1 = (w[j]'hj).1 := by
          by_contra hno
          apply hnd
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          by_contra hne
          have hi : i.1 < w.length := by simpa using i.2
          have hj : j.1 < w.length := by simpa using j.2
          have heq : (w[i.1]'hi).1 = (w[j.1]'hj).1 := by simpa [List.getElem_map] using hij
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hno ⟨i.1, j.1, hi, hj, hlt, heq⟩
          · exact hno ⟨j.1, i.1, hj, hi, hgt, heq.symm⟩
        obtain ⟨i, j, hi, hj, hlt, heq⟩ := hdup
        let w₁ := w.take i
        let s₁ := w[i]'hi
        let w₂ := (w.drop (i + 1)).take (j - i - 1)
        let s₂ := w[j]'hj
        let w₃ := w.drop (j + 1)
        have hsplit1 : w = w₁ ++ s₁ :: (w.drop (i + 1)) := by
          rw [List.cons_getElem_drop_succ (h := hi)]
          exact (List.take_append_drop i w).symm
        have hsplit2 : w.drop (i + 1) = w₂ ++ s₂ :: w₃ := by
          have hj' : j - i - 1 < (w.drop (i + 1)).length := by simp; omega
          have hget : (w.drop (i + 1))[j - i - 1]'hj' = s₂ := by
            simp [s₂, List.getElem_drop]; congr 1; omega
          have hdrop : (w.drop (i + 1)).drop (j - i - 1 + 1) = w₃ := by
            simp [w₃, List.drop_drop]; congr 1; omega
          rw [← hget, ← hdrop, List.cons_getElem_drop_succ (h := hj')]
          exact (List.take_append_drop (j - i - 1) (w.drop (i + 1))).symm
        obtain ⟨hw₁, hw_rest⟩ := hwalk_verts hw s₁.1 s₁.2 w₁ (w.drop (i + 1)) hsplit1
        obtain ⟨_, hw₃⟩ := hwalk_verts hw_rest s₂.1 s₂.2 w₂ w₃ hsplit2
        have hw_shorter : ∃ w', w'.length < w.length ∧ IsOWalk G F a b w' := by
          by_cases hdir : s₁.2 = s₂.2
          · refine ⟨w₁ ++ s₂ :: w₃, ?_, happ_owalk hw₁ ?_⟩
            · simp only [w₁, w₃, List.length_append, List.length_take, List.length_cons,
                List.length_drop]; omega
            · have hs₂F : s₂.1 ∈ F := hmem_of_owalk hw s₂ (List.getElem_mem hj)
              have hsrc : (if s₂.2 then G.u s₂.1 else G.v s₂.1) =
                  (if s₁.2 then G.u s₁.1 else G.v s₁.1) := by rw [heq, hdir]
              rcases s₂ with ⟨e₂, b₂⟩
              change e₂ ∈ F ∧ (if b₂ then G.u e₂ = _ ∧ IsOWalk G F (G.v e₂) b w₃
                else G.v e₂ = _ ∧ IsOWalk G F (G.u e₂) b w₃)
              refine ⟨hs₂F, ?_⟩
              cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsrc hw₃ ⊢
              · exact ⟨hsrc, hw₃⟩
              · exact ⟨hsrc, hw₃⟩
          · have hsrc_eq : (if s₁.2 then G.u s₁.1 else G.v s₁.1) =
                (if s₂.2 then G.v s₂.1 else G.u s₂.1) := by
              rw [heq]
              cases h1 : s₁.2 <;> cases h2 : s₂.2
              · exact (hdir (h1.trans h2.symm)).elim
              · simp [s₂]
              · simp [s₂]
              · exact (hdir (h1.trans h2.symm)).elim
            refine ⟨w₁ ++ w₃, ?_, happ_owalk hw₁ (hsrc_eq ▸ hw₃)⟩
            simp only [w₁, w₃, List.length_append, List.length_take, List.length_drop]; omega
        obtain ⟨w', hlt', hw'⟩ := hw_shorter
        exact ih w' (by omega) hw'
  obtain ⟨w₀, hw₀⟩ := hex_walk a b hr
  obtain ⟨l, hnd, hlw⟩ := hshort w₀.length w₀ le_rfl hw₀
  have hmem : ∀ s ∈ l, s.1 ∈ F := hmem_of_owalk hlw
  have htele : ∀ {s t : V} {w : List (E × Bool)}, IsOWalk G F s t w → ∀ x : V,
      ∑ i : Fin w.length,
        mDiv G (fun e => if e = w[i].1 then (if w[i].2 then (1 : ℤ) else -1) else 0) x =
      (if s = x then (1 : ℤ) else 0) - (if t = x then (1 : ℤ) else 0) := by
    intro s t w hw x
    induction w generalizing s with
    | nil =>
      change s = t at hw; subst hw
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, sub_self]
    | cons hd tl ih =>
      simp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      rcases hd with ⟨e, fwd⟩
      change e ∈ F ∧ (if fwd then G.u e = s ∧ IsOWalk G F (G.v e) t tl
        else G.v e = s ∧ IsOWalk G F (G.u e) t tl) at hw
      have hhead : mDiv G (fun e' => if e' = e then (if fwd then (1 : ℤ) else -1) else 0) x =
          (if s = x then (1 : ℤ) else 0) -
          (if (if fwd then G.v e else G.u e) = x then (1 : ℤ) else 0) := by
        rw [mDiv_single]
        cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        · rw [hw.2.1]; by_cases h1 : G.u e = x <;> by_cases h2 : s = x <;> simp [h1, h2]
        · rw [hw.2.1]
      have htail : ∑ i : Fin tl.length,
          mDiv G (fun e' => if e' = tl[i].1 then (if tl[i].2 then (1 : ℤ) else -1) else 0) x =
          (if (if fwd then G.v e else G.u e) = x then (1 : ℤ) else 0) -
          (if t = x then (1 : ℤ) else 0) := by
        cases fwd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
        · exact ih hw.2.2
        · exact ih hw.2.2
      change mDiv G (fun e' => if e' = e then (if fwd then (1 : ℤ) else -1) else 0) x +
          ∑ i : Fin tl.length,
            mDiv G (fun e' => if e' = tl[i].1 then (if tl[i].2 then (1 : ℤ) else -1) else 0) x = _
      linarith
  exact ⟨l, hnd, hmem, htele hlw⟩

/-- **Unit Circulation Orientation of Even Multigraphs:**
Every finite edge set `F` in which every vertex has even incidence degree admits an integer
circulation supported on `F` with values in `{-1, 1}` on `F`. -/
theorem exists_unit_circulation_of_even (G : FiniteMultigraph V E) (F : Finset E)
    (heven : ∀ x : V, Even (incDeg G F x)) :
    ∃ c : E → ℤ, IsMCirculation G c ∧ (∀ e ∈ F, c e = 1 ∨ c e = -1) ∧ (∀ e ∉ F, c e = 0) := by
  suffices hmain : ∀ n : ℕ, ∀ F : Finset E, F.card = n → (∀ x : V, Even (incDeg G F x)) →
      ∃ c : E → ℤ, IsMCirculation G c ∧ (∀ e ∈ F, c e = 1 ∨ c e = -1) ∧ (∀ e ∉ F, c e = 0) by
    exact hmain F.card F rfl heven
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hcard hev
    by_cases hemp : F = ∅
    · subst hemp
      exact ⟨fun _ => 0, fun x => mDiv_zero G x, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ _ => rfl⟩
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      by_cases hloop : G.u e₀ = G.v e₀
      · -- Peel a self-loop with flow `+1`.
        have hev' : ∀ x : V, Even (incDeg G (F.erase e₀) x) := by
          intro x
          have h := incDeg_erase_loop G he₀ hloop x
          obtain ⟨k, hk⟩ := hev x
          by_cases hx : G.u e₀ = x
          · simp only [hx, ↓reduceIte] at h; exact ⟨k - 1, by omega⟩
          · simp only [hx, ↓reduceIte] at h; exact ⟨k, by omega⟩
        have hlt : (F.erase e₀).card < n := by rw [← hcard]; exact Finset.card_erase_lt_of_mem he₀
        obtain ⟨c, hcirc, hc_in, hc_out⟩ := ih _ hlt (F.erase e₀) rfl hev'
        refine ⟨fun e => if e = e₀ then 1 else c e, ?_, ?_, ?_⟩
        · intro x
          have hsplit : (fun e => if e = e₀ then (1 : ℤ) else c e) =
              fun e => (if e = e₀ then (1 : ℤ) else 0) + c e := by
            funext e
            by_cases he : e = e₀
            · subst he; simp [hc_out e (Finset.notMem_erase _ _)]
            · simp [he]
          rw [hsplit, mDiv_add, mDiv_single, hloop, sub_self, zero_add, hcirc x]
        · intro e he
          by_cases hee : e = e₀
          · simp [hee]
          · simp [hee, hc_in e (Finset.mem_erase.mpr ⟨hee, he⟩)]
        · intro e he
          have hee : e ≠ e₀ := fun h => he (h ▸ he₀)
          simp [hee, hc_out e (fun h => he (Finset.mem_of_mem_erase h))]
      · -- Non-loop edge `e₀`: handshaking shows `G.v e₀` reaches `G.u e₀` in `F.erase e₀`.
        let F' := F.erase e₀
        have hreach : mReach G F' (G.v e₀) (G.u e₀) := by
          by_contra hnot
          let C := mComp G F' (G.v e₀)
          have hdeg_diff : ∀ x : V,
              incDeg G F' x + (if G.u e₀ = x then 1 else 0) + (if G.v e₀ = x then 1 else 0) =
                incDeg G F x := by
            intro x
            have h := incDeg_sdiff_of_subset G (Finset.singleton_subset_iff.mpr he₀) x
            rw [← Finset.erase_eq] at h
            have hs : incDeg G {e₀} x =
                (if G.u e₀ = x then 1 else 0) + (if G.v e₀ = x then 1 else 0) := by
              unfold incDeg
              rw [Finset.filter_singleton, Finset.filter_singleton]
              by_cases hu : G.u e₀ = x <;> by_cases hv : G.v e₀ = x <;> simp [hu, hv]
            change incDeg G (F.erase e₀) x + incDeg G {e₀} x = incDeg G F x at h
            change incDeg G (F.erase e₀) x + (if G.u e₀ = x then 1 else 0) +
              (if G.v e₀ = x then 1 else 0) = incDeg G F x
            omega
          have hsum_F' : Even (∑ x ∈ C, incDeg G F' x) := sum_incDeg_mComp_even G F' (G.v e₀)
          have hsum_F : Even (∑ x ∈ C, incDeg G F x) := by
            clear hsum_F'
            induction C using Finset.induction_on with
            | empty => exact ⟨0, by simp⟩
            | @insert x s hx ihs => rw [Finset.sum_insert hx]; exact (hev x).add ihs
          have hvC : G.v e₀ ∈ C := self_mem_mComp G F' (G.v e₀)
          have huC : G.u e₀ ∉ C := fun h => hnot (mem_mComp.mp h)
          have hsum_eq : (∑ x ∈ C, incDeg G F' x) + 1 = ∑ x ∈ C, incDeg G F x := by
            have hcongr : ∑ x ∈ C, incDeg G F x =
                ∑ x ∈ C, (incDeg G F' x + (if G.u e₀ = x then 1 else 0) +
                  (if G.v e₀ = x then 1 else 0)) :=
              Finset.sum_congr rfl fun x _ => (hdeg_diff x).symm
            rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
            simp [huC, hvC]
          obtain ⟨k₁, hk₁⟩ := hsum_F'
          obtain ⟨k₂, hk₂⟩ := hsum_F
          omega
        obtain ⟨l, hnd, hlF', htele⟩ := exists_simple_trail_of_mReach G F' hreach
        let c₀ : E → ℤ := fun e =>
          (if e = e₀ then (1 : ℤ) else 0) +
          ∑ i : Fin l.length, if e = l[i].1 then (if l[i].2 then (1 : ℤ) else -1) else 0
        have hc₀_circ : IsMCirculation G c₀ := by
          intro x
          dsimp only [c₀]
          rw [mDiv_add, mDiv_single, mDiv_sum, htele x]
          ring
        let C : Finset E := insert e₀ (l.map Prod.fst).toFinset
        have hC_sub : C ⊆ F := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | hmem
          · exact he₀
          · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
            exact Finset.mem_of_mem_erase (hlF' s hs)
        have hc₀_in : ∀ e ∈ C, c₀ e = 1 ∨ c₀ e = -1 := by
          intro e he
          rcases Finset.mem_insert.mp he with heq | hmem
          · have hzero : ∑ i : Fin l.length,
                (if e = l[i].1 then (if l[i].2 then (1 : ℤ) else -1) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hne : e ≠ l[i].1 := by
                intro h
                have hmem' : l[i].1 ∈ F.erase e₀ := hlF' l[i] (List.getElem_mem i.2)
                rw [← h, heq] at hmem'
                exact Finset.notMem_erase e₀ F hmem'
              exact ite_eq_right hne
            left; dsimp only [c₀]; rw [ite_eq_left heq, hzero, add_zero]
          · obtain ⟨s, hs, hse⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
            obtain ⟨i₀, hi₀, hget⟩ := List.getElem_of_mem hs
            have hi₀_eq : l[i₀].1 = e := by rw [hget, hse]
            have hne₀ : e ≠ e₀ := by
              intro h
              have hmem' : s.1 ∈ F.erase e₀ := hlF' s hs
              rw [hse, h] at hmem'
              exact Finset.notMem_erase e₀ F hmem'
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hsum_eq : ∑ i : Fin l.length,
                (if e = l[i].1 then (if l[i].2 then (1 : ℤ) else -1) else 0) =
                if (l[i₀]'hi₀).2 then (1 : ℤ) else -1 := by
              rw [Finset.sum_eq_single ⟨i₀, hi₀⟩]
              · simp [hi₀_eq]
              · intro j _ hji
                have hne : e ≠ l[j].1 := by
                  intro h
                  have hj_eq : (l.map Prod.fst)[j.1]'(by simp) =
                      (l.map Prod.fst)[i₀]'(by simp [hi₀]) := by
                    simp [List.getElem_map, hi₀_eq]
                    exact h.symm
                  have hfeq := hinj (a₁ := ⟨j.1, by simp⟩) (a₂ := ⟨i₀, by simp [hi₀]⟩) hj_eq
                  exact hji (Fin.ext (show j.1 = i₀ from congrArg Fin.val hfeq))
                exact ite_eq_right hne
              · intro hi; exact (hi (Finset.mem_univ _)).elim
            dsimp only [c₀]
            rw [ite_eq_right hne₀, zero_add]
            have hrew : (∑ i : Fin l.length,
                if e = l[i].1 then (if l[i].2 then (1 : ℤ) else -1) else 0) =
                if (l[i₀]'hi₀).2 then (1 : ℤ) else -1 := hsum_eq
            rw [hrew]
            cases (l[i₀]'hi₀).2 <;> simp
        have hc₀_out : ∀ e ∉ C, c₀ e = 0 := by
          intro e he
          have hne₀ : e ≠ e₀ := fun h => he (h ▸ Finset.mem_insert_self e₀ _)
          have hzero : ∑ i : Fin l.length,
              (if e = l[i].1 then (if l[i].2 then (1 : ℤ) else -1) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : e ≠ l[i].1 := by
              intro h
              apply he
              exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨l[i], List.getElem_mem i.2, h.symm⟩))
            exact ite_eq_right hne
          dsimp only [c₀]
          rw [ite_eq_right hne₀, zero_add]
          exact hzero
        -- Since `c₀` is a `±1` circulation on `C`, every vertex has even incidence degree in `C`.
        have hC_even : ∀ x : V, Even (incDeg G C x) := by
          intro x
          have hmod_sum : ∀ (s : Finset E),
              (∑ e ∈ s, c₀ e) % 2 = ((s.filter (· ∈ C)).card : ℤ) % 2 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert e s he ihs =>
              rw [Finset.sum_insert he, Finset.filter_insert]
              by_cases hm : e ∈ C
              · simp only [hm, ↓reduceIte, Finset.card_insert_of_notMem
                  (fun h => he (Finset.mem_of_mem_filter e h))]
                rcases hc₀_in e hm with h1 | h1 <;> rw [h1] <;> push_cast <;> omega
              · simp only [hm, ↓reduceIte, hc₀_out e hm, zero_add]
                exact ihs
          have hu_mod := hmod_sum (Finset.univ.filter fun e => G.u e = x)
          have hv_mod := hmod_sum (Finset.univ.filter fun e => G.v e = x)
          have hdiv0 : mDiv G c₀ x = 0 := hc₀_circ x
          unfold mDiv at hdiv0
          have hf1 : (Finset.univ.filter fun e => G.u e = x).filter (· ∈ C) =
              C.filter (fun e => G.u e = x) := by ext e; simp [and_comm]
          have hf2 : (Finset.univ.filter fun e => G.v e = x).filter (· ∈ C) =
              C.filter (fun e => G.v e = x) := by ext e; simp [and_comm]
          rw [hf1] at hu_mod
          rw [hf2] at hv_mod
          rw [Nat.even_iff]
          unfold incDeg
          omega
        have hrest_even : ∀ x : V, Even (incDeg G (F \ C) x) := by
          intro x
          have h := incDeg_sdiff_of_subset G hC_sub x
          obtain ⟨k₁, hk₁⟩ := hev x
          obtain ⟨k₂, hk₂⟩ := hC_even x
          exact ⟨k₁ - k₂, by omega⟩
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr ⟨e₀, Finset.mem_insert_self _ _⟩
        have hlt : (F \ C).card < n := by
          rw [← hcard, Finset.card_sdiff_of_subset hC_sub]
          have := Finset.card_le_card hC_sub
          omega
        obtain ⟨c₁, hc₁_circ, hc₁_in, hc₁_out⟩ := ih _ hlt (F \ C) rfl hrest_even
        refine ⟨fun e => c₀ e + c₁ e, fun x => by rw [mDiv_add, hc₀_circ x, hc₁_circ x, add_zero],
          ?_, ?_⟩
        · intro e he
          dsimp only
          by_cases hm : e ∈ C
          · rw [hc₁_out e (by simp [hm]), add_zero]; exact hc₀_in e hm
          · rw [hc₀_out e hm, zero_add]; exact hc₁_in e (Finset.mem_sdiff.mpr ⟨he, hm⟩)
        · intro e he
          dsimp only
          have h1 : e ∉ C := fun h => he (hC_sub h)
          have h2 : e ∉ F \ C := fun h => he (Finset.mem_sdiff.mp h).1
          rw [hc₀_out e h1, hc₁_out e h2, add_zero]

/-- **Parity Fundamental-Cycle Circulation Theorem:**
Given a spanning tree `T` of `G` and ANY subset `S ⊆ E \ T` of non-tree edges, there exists a
unit-valued integer circulation `c : E → ℤ` with `∀ e, |c e| ≤ 1`,
`∀ e ∉ T, |c e| = 1 ↔ e ∈ S`, and `∀ e ∉ T ∪ S, c e = 0`. -/
theorem exists_unit_circulation_matching_parity (G : FiniteMultigraph V E)
    {T S : Finset E} (hT : IsMSpanningTree G T) (hdisj : Disjoint S T) :
    ∃ c : E → ℤ,
      IsMCirculation G c ∧
      (∀ e : E, |c e| ≤ 1) ∧
      (∀ e ∉ T, |c e| = 1 ↔ e ∈ S) ∧
      (∀ e ∉ T ∪ S, c e = 0) := by
  obtain ⟨T₀, hT₀_sub, heven⟩ := exists_even_extension_of_spanning_tree G hT hdisj
  obtain ⟨c, hcirc, hc_in, hc_out⟩ := exists_unit_circulation_of_even G (S ∪ T₀) heven
  refine ⟨c, hcirc, ?_, ?_, ?_⟩
  · intro e
    by_cases hm : e ∈ S ∪ T₀
    · rcases hc_in e hm with h1 | h1 <;> simp [h1]
    · simp [hc_out e hm]
  · intro e heT
    have hnotT₀ : e ∉ T₀ := fun h => heT (hT₀_sub h)
    constructor
    · intro habs
      by_contra heS
      have hnot : e ∉ S ∪ T₀ := by simp [heS, hnotT₀]
      simp [hc_out e hnot] at habs
    · intro heS
      rcases hc_in e (Finset.mem_union_left T₀ heS) with h1 | h1 <;> simp [h1]
  · intro e he
    have hnot : e ∉ S ∪ T₀ := by
      simp only [Finset.mem_union, not_or] at he ⊢
      exact ⟨he.2, fun h => he.1 (hT₀_sub h)⟩
    exact hc_out e hnot

/-- **Bounded-Away-From-Zero Flow Perturbation (`6 T* / 2 T*` Theorem, §8.2):**
Given ANY integer flow `f : E → ℤ` on a multigraph with two edge-disjoint spanning trees `A₁, A₂`,
and any threshold `Tstar ≥ 0`, there exists an integer flow `f' : E → ℤ` with identical
divergences (`mDiv G f' = mDiv G f`), strictly bounded away from zero everywhere
(`∀ e, Tstar ≤ |f' e|`), and shifted by at most `8 * Tstar` on every edge
(`∀ e, |f' e - f e| ≤ 8 * Tstar`). -/
theorem exists_bounded_away_from_zero_flow_of_two_spanning_trees
    (G : FiniteMultigraph V E) {A₁ A₂ : Finset E}
    (hA₁ : IsMSpanningTree G A₁) (hA₂ : IsMSpanningTree G A₂) (hdisj : Disjoint A₁ A₂)
    (f : E → ℤ) (Tstar : ℤ) (hTstar : 0 ≤ Tstar) :
    ∃ f' : E → ℤ,
      (∀ x : V, mDiv G f' x = mDiv G f x) ∧
      (∀ e : E, Tstar ≤ |f' e|) ∧
      (∀ e : E, |f' e - f e| ≤ 8 * Tstar) := by
  let S₁ : Finset E := (Finset.univ \ A₁).filter fun e => |f e| < 3 * Tstar
  have hS₁ : Disjoint S₁ A₁ := by
    rw [Finset.disjoint_left]
    intro e he h1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2 h1
  obtain ⟨c₁, hc₁_circ, hc₁_le, hc₁_iff, _⟩ :=
    exists_unit_circulation_matching_parity G hA₁ hS₁
  let f₁ : E → ℤ := fun e => f e + 6 * Tstar * c₁ e
  have hf₁_div : ∀ x : V, mDiv G f₁ x = mDiv G f x := fun x => by
    dsimp only [f₁]
    rw [mDiv_add, mDiv_smul, hc₁_circ x, mul_zero, add_zero]
  have hf₁_out : ∀ e ∉ A₁, 3 * Tstar ≤ |f₁ e| := by
    intro e he
    by_cases hlt : |f e| < 3 * Tstar
    · have heS₁ : e ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩, hlt⟩
      have habs : |c₁ e| = 1 := (hc₁_iff e he).mpr heS₁
      have hterm : |6 * Tstar * c₁ e| = 6 * Tstar := by
        rw [abs_mul, habs, mul_one, abs_of_nonneg (by omega)]
      have htri : |6 * Tstar * c₁ e| - |f e| ≤ |f₁ e| := by
        have := abs_add_le (f₁ e) (-f e)
        have heq : f₁ e + -f e = 6 * Tstar * c₁ e := by dsimp [f₁]; ring
        rw [heq, abs_neg] at this
        linarith
      linarith
    · have heS₁ : e ∉ S₁ := fun h => hlt (Finset.mem_filter.mp h).2
      have h0 : c₁ e = 0 := by
        have : |c₁ e| ≠ 1 := fun h => heS₁ ((hc₁_iff e he).mp h)
        have hle := hc₁_le e
        have hnn := abs_nonneg (c₁ e)
        have : |c₁ e| = 0 := by omega
        exact abs_eq_zero.mp this
      have : f₁ e = f e := by dsimp [f₁]; rw [h0]; ring
      rw [this]; omega
  let S₂ : Finset E := (Finset.univ \ A₂).filter fun e => |f₁ e| < Tstar
  have hS₂ : Disjoint S₂ A₂ := by
    rw [Finset.disjoint_left]
    intro e he h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2 h2
  obtain ⟨c₂, hc₂_circ, hc₂_le, hc₂_iff, _⟩ :=
    exists_unit_circulation_matching_parity G hA₂ hS₂
  let f₂ : E → ℤ := fun e => f₁ e + 2 * Tstar * c₂ e
  refine ⟨f₂, ?_, ?_, ?_⟩
  · intro x
    dsimp only [f₂]
    rw [mDiv_add, mDiv_smul, hc₂_circ x, mul_zero, add_zero, hf₁_div x]
  · intro e
    by_cases h2 : e ∈ A₂
    · have hnot1 : e ∉ A₁ := fun h1 => Finset.disjoint_left.mp hdisj h1 h2
      have hf1_ge : 3 * Tstar ≤ |f₁ e| := hf₁_out e hnot1
      have hterm : |2 * Tstar * c₂ e| ≤ 2 * Tstar := by
        rw [abs_mul, abs_of_nonneg (by omega)]
        exact mul_le_of_le_one_right (by omega) (hc₂_le e)
      have htri : |f₁ e| - |2 * Tstar * c₂ e| ≤ |f₂ e| := by
        have := abs_add_le (f₂ e) (-(2 * Tstar * c₂ e))
        have heq : f₂ e + -(2 * Tstar * c₂ e) = f₁ e := by dsimp [f₂]; ring
        rw [heq, abs_neg] at this
        linarith
      linarith
    · by_cases hlt : |f₁ e| < Tstar
      · have heS₂ : e ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, hlt⟩
        have habs : |c₂ e| = 1 := (hc₂_iff e h2).mpr heS₂
        have hterm : |2 * Tstar * c₂ e| = 2 * Tstar := by
          rw [abs_mul, habs, mul_one, abs_of_nonneg (by omega)]
        have htri : |2 * Tstar * c₂ e| - |f₁ e| ≤ |f₂ e| := by
          have := abs_add_le (f₂ e) (-f₁ e)
          have heq : f₂ e + -f₁ e = 2 * Tstar * c₂ e := by dsimp [f₂]; ring
          rw [heq, abs_neg] at this
          linarith
        linarith
      · have heS₂ : e ∉ S₂ := fun h => hlt (Finset.mem_filter.mp h).2
        have h0 : c₂ e = 0 := by
          have : |c₂ e| ≠ 1 := fun h => heS₂ ((hc₂_iff e h2).mp h)
          have hle := hc₂_le e
          have hnn := abs_nonneg (c₂ e)
          have : |c₂ e| = 0 := by omega
          exact abs_eq_zero.mp this
        have : f₂ e = f₁ e := by dsimp [f₂]; rw [h0]; ring
        rw [this]; omega
  · intro e
    have ht1 : |6 * Tstar * c₁ e| ≤ 6 * Tstar := by
      rw [abs_mul, abs_of_nonneg (by omega)]
      exact mul_le_of_le_one_right (by omega) (hc₁_le e)
    have ht2 : |2 * Tstar * c₂ e| ≤ 2 * Tstar := by
      rw [abs_mul, abs_of_nonneg (by omega)]
      exact mul_le_of_le_one_right (by omega) (hc₂_le e)
    have hdiff : f₂ e - f e = 6 * Tstar * c₁ e + 2 * Tstar * c₂ e := by dsimp [f₂, f₁]; ring
    rw [hdiff]
    exact (abs_add_le _ _).trans (by linarith)

omit [Fintype V] [DecidableEq E] in
/-- Divergence–cut identity on `FiniteMultigraph`. -/
lemma sum_mDiv_eq_cut_sub (G : FiniteMultigraph V E) (f : E → ℤ) (A : Finset V) :
    ∑ x ∈ A, mDiv G f x =
      (∑ e ∈ Finset.univ.filter (fun e => G.u e ∈ A ∧ G.v e ∉ A), f e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.u e ∉ A ∧ G.v e ∈ A), f e) := by
  have hsum : ∀ (p : E → V), ∑ x ∈ A, ∑ e ∈ Finset.univ.filter (fun e => p e = x), f e =
      ∑ e ∈ Finset.univ.filter (fun e => p e ∈ A), f e := by
    intro p
    calc ∑ x ∈ A, ∑ e ∈ Finset.univ.filter (fun e => p e = x), f e
        = ∑ x ∈ A, ∑ e : E, if p e = x then f e else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_filter _ _
      _ = ∑ e : E, ∑ x ∈ A, if p e = x then f e else 0 := Finset.sum_comm
      _ = ∑ e : E, if p e ∈ A then f e else 0 :=
            Finset.sum_congr rfl fun e _ => by by_cases h : p e ∈ A <;> simp [h]
      _ = ∑ e ∈ Finset.univ.filter (fun e => p e ∈ A), f e := (Finset.sum_filter _ _).symm
  let Sint := Finset.univ.filter fun e => G.u e ∈ A ∧ G.v e ∈ A
  let Sout := Finset.univ.filter fun e => G.u e ∈ A ∧ G.v e ∉ A
  let Sin := Finset.univ.filter fun e => G.u e ∉ A ∧ G.v e ∈ A
  have hu_eq : Finset.univ.filter (fun e => G.u e ∈ A) = Sint ∪ Sout := by
    ext e; simp only [Sint, Sout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hv_eq : Finset.univ.filter (fun e => G.v e ∈ A) = Sint ∪ Sin := by
    ext e; simp only [Sint, Sin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdu : Disjoint Sint Sout := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have hdv : Disjoint Sint Sin := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  calc ∑ x ∈ A, mDiv G f x
      = (∑ x ∈ A, ∑ e ∈ Finset.univ.filter (fun e => G.u e = x), f e) -
        (∑ x ∈ A, ∑ e ∈ Finset.univ.filter (fun e => G.v e = x), f e) := by
          simp [mDiv, Finset.sum_sub_distrib]
    _ = (∑ e ∈ Sint, f e + ∑ e ∈ Sout, f e) - (∑ e ∈ Sint, f e + ∑ e ∈ Sin, f e) := by
          rw [hsum G.u, hsum G.v, hu_eq, hv_eq, Finset.sum_union hdu, Finset.sum_union hdv]
    _ = ∑ e ∈ Sout, f e - ∑ e ∈ Sin, f e := by abel

/-- **Integral Capacitated Demand-Flow Theorem** (via
`DATG.Core.DirectedConnectivity.maxFlow_minCut_integral`):
A demand vector `b : V → ℤ` is realized by an integer flow `f : E → ℤ` with `|f e| ≤ P`
if and only if `∑ b = 0` and `|∑_{x ∈ A} b x| ≤ P * |cutEdges G A|` for every `A ⊆ V`. -/
theorem exists_capacitated_demand_flow_iff (G : FiniteMultigraph V E) (P : ℕ) (b : V → ℤ) :
    (∃ f : E → ℤ, (∀ x : V, mDiv G f x = b x) ∧ (∀ e : E, |f e| ≤ (P : ℤ))) ↔
      (∑ x : V, b x = 0) ∧
      (∀ A : Finset V, |∑ x ∈ A, b x| ≤ (P : ℤ) * ((cutEdges G A).card : ℤ)) := by
  constructor
  · rintro ⟨f, hdiv, hbd⟩
    refine ⟨?_, ?_⟩
    · have := sum_mDiv_eq_cut_sub G f Finset.univ
      have hcongr : ∑ x : V, b x = ∑ x ∈ Finset.univ, mDiv G f x :=
        Finset.sum_congr rfl fun x _ => (hdiv x).symm
      rw [hcongr, this]
      simp
    · intro A
      have hcongr : ∑ x ∈ A, b x = ∑ x ∈ A, mDiv G f x :=
        Finset.sum_congr rfl fun x _ => (hdiv x).symm
      rw [hcongr, sum_mDiv_eq_cut_sub]
      let Sout := Finset.univ.filter (fun e => G.u e ∈ A ∧ G.v e ∉ A)
      let Sin := Finset.univ.filter (fun e => G.u e ∉ A ∧ G.v e ∈ A)
      have hdisj : Disjoint Sout Sin := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
      have hunion : Sout ∪ Sin = cutEdges G A := by
        ext e; simp only [Sout, Sin, cutEdges, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
      calc |∑ e ∈ Sout, f e - ∑ e ∈ Sin, f e|
          ≤ |∑ e ∈ Sout, f e| + |∑ e ∈ Sin, f e| := abs_sub _ _
        _ ≤ (∑ e ∈ Sout, |f e|) + (∑ e ∈ Sin, |f e|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (∑ _e ∈ Sout, (P : ℤ)) + (∑ _e ∈ Sin, (P : ℤ)) :=
            add_le_add (Finset.sum_le_sum fun e _ => hbd e) (Finset.sum_le_sum fun e _ => hbd e)
        _ = (P : ℤ) * ((Sout.card + Sin.card : ℕ) : ℤ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]; ring
        _ = (P : ℤ) * ((cutEdges G A).card : ℤ) := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
  · rintro ⟨hsum0, hcut⟩
    -- Augmented vertex type: `none` = source, `some none` = sink, `some (some x)` = `x : V`.
    let VAug := Option (Option V)
    let srcV : VAug := none
    let snkV : VAug := some none
    let embV : V → VAug := fun x => some (some x)
    -- Augmented arc type: forward/backward edge copies + source arcs + sink arcs.
    let AAug := (NonLoop G × Bool) ⊕ V ⊕ V
    let DAug : MultiDigraph VAug AAug :=
      { src := fun a => match a with
          | Sum.inl (e, true) => embV (G.u e.1)
          | Sum.inl (e, false) => embV (G.v e.1)
          | Sum.inr (Sum.inl _) => srcV
          | Sum.inr (Sum.inr x) => embV x
        tgt := fun a => match a with
          | Sum.inl (e, true) => embV (G.v e.1)
          | Sum.inl (e, false) => embV (G.u e.1)
          | Sum.inr (Sum.inl x) => embV x
          | Sum.inr (Sum.inr _) => snkV
        loopless := fun a h => by
          rcases a with ⟨e, dir⟩ | x | x
          · cases dir
            · have heq : G.v e.1 = G.u e.1 := Option.some.inj (Option.some.inj h)
              exact e.2 heq.symm
            · have heq : G.u e.1 = G.v e.1 := Option.some.inj (Option.some.inj h)
              exact e.2 heq
          · simp [srcV, embV] at h
          · cases h }
    let capAug : AAug → ℕ := fun a => match a with
      | Sum.inl _ => P
      | Sum.inr (Sum.inl x) => (b x).toNat
      | Sum.inr (Sum.inr x) => (-b x).toNat
    have hst : srcV ≠ snkV := by simp [srcV, snkV]
    obtain ⟨g, S, hg, hsrcS, hsnkS, hmfmc⟩ :=
      DATG.Core.DirectedConnectivity.maxFlow_minCut_integral DAug capAug hst
    let Bpos : ℕ := ∑ x : V, (b x).toNat
    let Bneg : ℕ := ∑ x : V, (-b x).toNat
    have hpos_neg : ∀ z : ℤ, ((z.toNat : ℤ) - ((-z).toNat : ℤ)) = z := fun z => by omega
    have hB_eq : Bpos = Bneg := by
      have h : (Bpos : ℤ) - (Bneg : ℤ) = ∑ x : V, b x := by
        simp only [Bpos, Bneg, Nat.cast_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => hpos_neg (b x)
      rw [hsum0] at h
      omega
    have hval_le : DATG.Core.DirectedConnectivity.flowVal DAug srcV g ≤ (Bpos : ℤ) := by
      have h := DATG.Core.DirectedConnectivity.stFlow_le_cutCap hg
        (Finset.mem_singleton_self srcV) (by simp [hst.symm])
      have hcap_src : cutCap DAug capAug {srcV} = Bpos := by
        have hEq : dicut DAug {srcV} =
            Finset.univ.image (fun x : V => (Sum.inr (Sum.inl x) : AAug)) := by
          ext a
          simp only [dicut, mem_outArcs, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and]
          rcases a with ⟨e, dir⟩ | x | x
          · cases dir <;> simp [DAug, srcV, embV]
          · constructor
            · intro _; exact ⟨x, rfl⟩
            · rintro ⟨y, hy⟩; simp [DAug, srcV, embV]
          · constructor
            · intro ⟨h1, _⟩; simp [DAug, srcV, embV] at h1
            · rintro ⟨y, hy⟩; cases hy
        rw [cutCap, hEq, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))]
      rw [hcap_src] at h
      exact h
    have hcut_ge : (Bpos : ℤ) ≤ (cutCap DAug capAug S : ℤ) := by
      let A : Finset V := Finset.univ.filter fun x => embV x ∈ S
      let Asrc : Finset AAug :=
        (Finset.univ \ A).image (fun x : V => (Sum.inr (Sum.inl x) : AAug))
      let Asnk : Finset AAug :=
        A.image (fun x : V => (Sum.inr (Sum.inr x) : AAug))
      let Aedge : Finset AAug :=
        (Finset.univ.filter fun e : NonLoop G => G.u e.1 ∈ A ∧ G.v e.1 ∉ A).image
          (fun e => (Sum.inl (e, true) : AAug)) ∪
        (Finset.univ.filter fun e : NonLoop G => G.u e.1 ∉ A ∧ G.v e.1 ∈ A).image
          (fun e => (Sum.inl (e, false) : AAug))
      have hd1 : Disjoint Asrc Asnk := by
        rw [Finset.disjoint_left]; intro a h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hd2 : Disjoint (Asrc ∪ Asnk) Aedge := by
        rw [Finset.disjoint_left]; intro a h1 h2
        rcases Finset.mem_union.mp h1 with h1 | h1 <;>
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩ <;>
          rcases Finset.mem_union.mp h2 with h2 | h2 <;>
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩ <;> cases h
      have hcut_eq : dicut DAug S = (Asrc ∪ Asnk) ∪ Aedge := by
        ext a
        simp only [dicut, mem_outArcs, Finset.mem_union, Asrc, Asnk, Aedge, Finset.mem_image,
          Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, A]
        rcases a with ⟨e, dir⟩ | x | x
        · cases dir
          · constructor
            · rintro ⟨hv, hu⟩
              exact Or.inr (Or.inr ⟨e, ⟨hu, hv⟩, rfl⟩)
            · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨e', ⟨hu, hv⟩, h⟩))
              · cases h
              · cases h
              · cases h
              · cases h; exact ⟨hv, hu⟩
          · constructor
            · rintro ⟨hu, hv⟩
              exact Or.inr (Or.inl ⟨e, ⟨hu, hv⟩, rfl⟩)
            · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨e', ⟨hu, hv⟩, h⟩ | ⟨_, _, h⟩))
              · cases h
              · cases h
              · cases h; exact ⟨hu, hv⟩
              · cases h
        · constructor
          · intro ⟨_, hx⟩; exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
          · rintro ((⟨y, hy, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩))
            · cases h; exact ⟨hsrcS, hy⟩
            · cases h
            · cases h
            · cases h
        · constructor
          · intro ⟨hx, _⟩; exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
          · rintro ((⟨_, _, h⟩ | ⟨y, hy, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩))
            · cases h
            · cases h; exact ⟨hy, hsnkS⟩
            · cases h
            · cases h
      have hsum_src : ∑ a ∈ Asrc, capAug a = ∑ x ∈ Finset.univ \ A, (b x).toNat :=
        Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))
      have hsum_snk : ∑ a ∈ Asnk, capAug a = ∑ x ∈ A, (-b x).toNat :=
        Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))
      have hsum_edge : ∑ a ∈ Aedge, capAug a = P * (cutEdges G A).card := by
        have hde : Disjoint
            ((Finset.univ.filter fun e : NonLoop G => G.u e.1 ∈ A ∧ G.v e.1 ∉ A).image
              (fun e => (Sum.inl (e, true) : AAug)))
            ((Finset.univ.filter fun e : NonLoop G => G.u e.1 ∉ A ∧ G.v e.1 ∈ A).image
              (fun e => (Sum.inl (e, false) : AAug))) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
        dsimp only [Aedge]
        rw [Finset.sum_union hde,
            Finset.sum_image (fun _ _ _ _ h => by simpa using h),
            Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
        simp only [capAug, Finset.sum_const, smul_eq_mul]
        have hcard_cut :
            (Finset.univ.filter fun e : NonLoop G => G.u e.1 ∈ A ∧ G.v e.1 ∉ A).card +
            (Finset.univ.filter fun e : NonLoop G => G.u e.1 ∉ A ∧ G.v e.1 ∈ A).card =
            (cutEdges G A).card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1)]
          refine Finset.card_bij (fun e _ => e.1)
            (fun e he => by
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                mem_cutEdges] at he ⊢
              exact he)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => by
              have hnl : G.u e ≠ G.v e := by
                intro hloop
                rcases mem_cutEdges.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h2 (hloop ▸ h1)
                · exact h1 (hloop.symm ▸ h2)
              refine ⟨⟨e, hnl⟩, ?_, rfl⟩
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                mem_cutEdges] at he ⊢
              exact he)
        rw [← add_mul, hcard_cut, mul_comm]
      have hcap_eq : cutCap DAug capAug S =
          (∑ x ∈ Finset.univ \ A, (b x).toNat) + (∑ x ∈ A, (-b x).toNat) +
          P * (cutEdges G A).card := by
        rw [cutCap, hcut_eq, Finset.sum_union hd2, Finset.sum_union hd1,
            hsum_src, hsum_snk, hsum_edge]
      have hsplit_Bpos : ∑ x ∈ A, (b x).toNat + ∑ x ∈ Finset.univ \ A, (b x).toNat = Bpos := by
        rw [Finset.sum_union (disjoint_sdiff_self_right (x := A) (y := Finset.univ)) |>.symm,
            Finset.union_sdiff_of_subset (Finset.subset_univ A)]
      have hcutA : ∑ x ∈ A, b x ≤ (P : ℤ) * ((cutEdges G A).card : ℤ) :=
        (le_abs_self _).trans (hcut A)
      have hsub_A : (∑ x ∈ A, (b x).toNat : ℤ) - (∑ x ∈ A, (-b x).toNat : ℤ) = ∑ x ∈ A, b x := by
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => hpos_neg (b x)
      have hcast : (cutCap DAug capAug S : ℤ) =
          (∑ x ∈ Finset.univ \ A, (b x).toNat : ℤ) + (∑ x ∈ A, (-b x).toNat : ℤ) +
          (P : ℤ) * ((cutEdges G A).card : ℤ) := by
        rw [hcap_eq]; push_cast; rfl
      have hsplitZ : (∑ x ∈ A, (b x).toNat : ℤ) + (∑ x ∈ Finset.univ \ A, (b x).toNat : ℤ) =
          (Bpos : ℤ) := by exact_mod_cast hsplit_Bpos
      linarith
    have hval_eq : DATG.Core.DirectedConnectivity.flowVal DAug srcV g = (Bpos : ℤ) :=
      le_antisymm hval_le (hmfmc.symm ▸ hcut_ge)
    -- All source arcs and all sink arcs are saturated.
    have hsrc_sat : ∀ x : V, g (Sum.inr (Sum.inl x)) = (b x).toNat := by
      have hsum_src : ∑ x : V, (g (Sum.inr (Sum.inl x)) : ℤ) = (Bpos : ℤ) := by
        rw [← hval_eq]
        unfold DATG.Core.DirectedConnectivity.flowVal CutFlow.div
        have hout : outArcs DAug {srcV} =
            Finset.univ.image (fun x : V => (Sum.inr (Sum.inl x) : AAug)) := by
          ext a; simp only [mem_outArcs, Finset.mem_singleton, Finset.mem_image,
            Finset.mem_univ, true_and]
          rcases a with ⟨e, dir⟩ | x | x
          · cases dir <;> simp [DAug, srcV, embV]
          · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨rfl, by simp [DAug, srcV, embV]⟩⟩
          · constructor
            · intro h; simp [DAug, srcV, embV] at h
            · rintro ⟨_, h⟩; cases h
        have hin : inArcs DAug {srcV} = ∅ := by
          ext a; simp only [mem_inArcs, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rcases a with ⟨e, dir⟩ | x | x
          · cases dir <;> simp [DAug, srcV, embV]
          · simp [DAug, srcV, embV]
          · rintro ⟨_, h2⟩; dsimp [DAug, srcV, snkV] at h2; cases h2
        rw [hout, hin, Finset.sum_empty, sub_zero,
            Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))]
      have hsum_eq : ∑ x : V, (g (Sum.inr (Sum.inl x)) : ℤ) = ∑ x : V, ((b x).toNat : ℤ) := by
        simpa [Bpos] using hsum_src
      intro x
      by_contra hne
      have hlt : (g (Sum.inr (Sum.inl x)) : ℤ) < ((b x).toNat : ℤ) :=
        Int.ofNat_lt.mpr (lt_of_le_of_ne (hg.1 (Sum.inr (Sum.inl x))) hne)
      have := Finset.sum_lt_sum (fun y _ => Int.ofNat_le.mpr (hg.1 (Sum.inr (Sum.inl y))))
        ⟨x, Finset.mem_univ x, hlt⟩
      linarith
    have hsnk_sat : ∀ x : V, g (Sum.inr (Sum.inr x)) = (-b x).toNat := by
      have hsum_snk : ∑ x : V, (g (Sum.inr (Sum.inr x)) : ℤ) = (Bneg : ℤ) := by
        have hcut_snk := DATG.Core.DirectedConnectivity.stFlow_val_eq_cut_sub hg
          (S := Finset.univ.erase snkV) (by simp [hst]) (by simp)
        have hout : outArcs DAug (Finset.univ.erase snkV) =
            Finset.univ.image (fun x : V => (Sum.inr (Sum.inr x) : AAug)) := by
          ext a; simp only [mem_outArcs, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_image, true_and]
          rcases a with ⟨e, dir⟩ | x | x
          · cases dir
            · constructor
              · rintro ⟨_, h2⟩; exfalso; apply h2; dsimp [DAug, snkV, embV]; intro h; cases h
              · rintro ⟨_, h⟩; cases h
            · constructor
              · rintro ⟨_, h2⟩; exfalso; apply h2; dsimp [DAug, snkV, embV]; intro h; cases h
              · rintro ⟨_, h⟩; cases h
          · constructor
            · rintro ⟨_, h2⟩; exfalso; apply h2; dsimp [DAug, snkV, embV]; intro h; cases h
            · rintro ⟨_, h⟩; cases h
          · exact ⟨fun _ => ⟨x, rfl⟩, fun ⟨y, hy⟩ => by
              cases hy
              refine ⟨?_, not_not.mpr rfl⟩
              dsimp [DAug, snkV, embV]; intro h; cases h⟩
        have hin : inArcs DAug (Finset.univ.erase snkV) = ∅ := by
          ext a; simp only [mem_inArcs, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.notMem_empty, iff_false]
          rcases a with ⟨e, dir⟩ | x | x
          · cases dir
            · rintro ⟨h1, _⟩; apply h1; dsimp [DAug, snkV, embV]; intro h; cases h
            · rintro ⟨h1, _⟩; apply h1; dsimp [DAug, snkV, embV]; intro h; cases h
          · rintro ⟨h1, _⟩; exact h1 (by simp [DAug, srcV, snkV])
          · simp [DAug, snkV, embV]
        rw [hout, hin, Finset.sum_empty, sub_zero,
            Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))] at hcut_snk
        rw [← hcut_snk, hval_eq, hB_eq]
      have hsum_eq : ∑ x : V, (g (Sum.inr (Sum.inr x)) : ℤ) = ∑ x : V, ((-b x).toNat : ℤ) := by
        simpa [Bneg] using hsum_snk
      intro x
      by_contra hne
      have hlt : (g (Sum.inr (Sum.inr x)) : ℤ) < ((-b x).toNat : ℤ) :=
        Int.ofNat_lt.mpr (lt_of_le_of_ne (hg.1 (Sum.inr (Sum.inr x))) hne)
      have := Finset.sum_lt_sum (fun y _ => Int.ofNat_le.mpr (hg.1 (Sum.inr (Sum.inr y))))
        ⟨x, Finset.mem_univ x, hlt⟩
      linarith
    -- Extract the signed flow `f`.
    let f : E → ℤ := fun e =>
      if h : G.u e ≠ G.v e then
        (g (Sum.inl (⟨e, h⟩, true)) : ℤ) - (g (Sum.inl (⟨e, h⟩, false)) : ℤ)
      else 0
    refine ⟨f, ?_, ?_⟩
    · intro x
      have hcons : CutFlow.div DAug (fun a => (g a : ℤ)) (embV x) = 0 :=
        hg.2 (embV x) (by simp [srcV, embV]) (by dsimp [embV, snkV]; intro h; cases h)
      unfold CutFlow.div at hcons
      rw [outArcs_singleton, inArcs_singleton] at hcons
      have hout_sum :
          ∑ a ∈ Finset.univ.filter (fun a : AAug => DAug.src a = embV x), (g a : ℤ) =
          (∑ e ∈ Finset.univ.filter (fun e : NonLoop G => G.u e.1 = x),
            (g (Sum.inl (e, true)) : ℤ)) +
          (∑ e ∈ Finset.univ.filter (fun e : NonLoop G => G.v e.1 = x),
            (g (Sum.inl (e, false)) : ℤ)) +
          (g (Sum.inr (Sum.inr x)) : ℤ) := by
        let S1 := (Finset.univ.filter fun e : NonLoop G => G.u e.1 = x).image
          (fun e => (Sum.inl (e, true) : AAug))
        let S2 := (Finset.univ.filter fun e : NonLoop G => G.v e.1 = x).image
          (fun e => (Sum.inl (e, false) : AAug))
        let S3 : Finset AAug := {Sum.inr (Sum.inr x)}
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
        have hd3 : Disjoint (S1 ∪ S2) S3 := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rw [Finset.mem_singleton.mp h2] at h1
          rcases Finset.mem_union.mp h1 with h1 | h1 <;>
            rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩ <;> cases h
        have hEq : Finset.univ.filter (fun a : AAug => DAug.src a = embV x) = (S1 ∪ S2) ∪ S3 := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            S1, S2, S3, Finset.mem_image, Finset.mem_singleton]
          rcases a with ⟨e, dir⟩ | y | y
          · cases dir
            · constructor
              · intro h
                exact Or.inl (Or.inr ⟨e, Option.some.inj (Option.some.inj h), rfl⟩)
              · rintro ((⟨_, _, h⟩ | ⟨e', he', h⟩) | h)
                · cases h
                · cases h; simp [DAug, embV, he']
                · cases h
            · constructor
              · intro h
                exact Or.inl (Or.inl ⟨e, Option.some.inj (Option.some.inj h), rfl⟩)
              · rintro ((⟨e', he', h⟩ | ⟨_, _, h⟩) | h)
                · cases h; simp [DAug, embV, he']
                · cases h
                · cases h
          · constructor
            · intro h; simp [DAug, srcV, embV] at h
            · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) <;> cases h
          · constructor
            · intro h
              have hyx : y = x := Option.some.inj (Option.some.inj h)
              exact Or.inr (by rw [hyx])
            · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h)
              · cases h
              · cases h
              · cases h; simp [DAug]
        rw [hEq, Finset.sum_union hd3, Finset.sum_union hd12, Finset.sum_singleton,
            Finset.sum_image (fun _ _ _ _ h => by simpa using h),
            Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
      have hin_sum :
          ∑ a ∈ Finset.univ.filter (fun a : AAug => DAug.tgt a = embV x), (g a : ℤ) =
          (∑ e ∈ Finset.univ.filter (fun e : NonLoop G => G.v e.1 = x),
            (g (Sum.inl (e, true)) : ℤ)) +
          (∑ e ∈ Finset.univ.filter (fun e : NonLoop G => G.u e.1 = x),
            (g (Sum.inl (e, false)) : ℤ)) +
          (g (Sum.inr (Sum.inl x)) : ℤ) := by
        let S1 := (Finset.univ.filter fun e : NonLoop G => G.v e.1 = x).image
          (fun e => (Sum.inl (e, true) : AAug))
        let S2 := (Finset.univ.filter fun e : NonLoop G => G.u e.1 = x).image
          (fun e => (Sum.inl (e, false) : AAug))
        let S3 : Finset AAug := {Sum.inr (Sum.inl x)}
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
        have hd3 : Disjoint (S1 ∪ S2) S3 := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rw [Finset.mem_singleton.mp h2] at h1
          rcases Finset.mem_union.mp h1 with h1 | h1 <;>
            rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩ <;> cases h
        have hEq : Finset.univ.filter (fun a : AAug => DAug.tgt a = embV x) = (S1 ∪ S2) ∪ S3 := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            S1, S2, S3, Finset.mem_image, Finset.mem_singleton]
          rcases a with ⟨e, dir⟩ | y | y
          · cases dir
            · constructor
              · intro h
                exact Or.inl (Or.inr ⟨e, Option.some.inj (Option.some.inj h), rfl⟩)
              · rintro ((⟨_, _, h⟩ | ⟨e', he', h⟩) | h)
                · cases h
                · cases h; simp [DAug, embV, he']
                · cases h
            · constructor
              · intro h
                exact Or.inl (Or.inl ⟨e, Option.some.inj (Option.some.inj h), rfl⟩)
              · rintro ((⟨e', he', h⟩ | ⟨_, _, h⟩) | h)
                · cases h; simp [DAug, embV, he']
                · cases h
                · cases h
          · constructor
            · intro h
              have hyx : y = x := Option.some.inj (Option.some.inj h)
              exact Or.inr (by rw [hyx])
            · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h)
              · cases h
              · cases h
              · cases h; simp [DAug]
          · constructor
            · intro h; cases h
            · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) <;> cases h
        rw [hEq, Finset.sum_union hd3, Finset.sum_union hd12, Finset.sum_singleton,
            Finset.sum_image (fun _ _ _ _ h => by simpa using h),
            Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
      rw [hout_sum, hin_sum, hsrc_sat x, hsnk_sat x] at hcons
      have hmdiv_nl : mDiv G f x =
          (∑ e ∈ Finset.univ.filter (fun e : NonLoop G => G.u e.1 = x),
            ((g (Sum.inl (e, true)) : ℤ) - (g (Sum.inl (e, false)) : ℤ))) -
          (∑ e ∈ Finset.univ.filter (fun e : NonLoop G => G.v e.1 = x),
            ((g (Sum.inl (e, true)) : ℤ) - (g (Sum.inl (e, false)) : ℤ))) := by
        have hlift : ∀ (p : E → V),
            ∑ e ∈ Finset.univ.filter (fun e : E => p e = x), f e =
            ∑ e ∈ Finset.univ.filter (fun e : NonLoop G => p e.1 = x),
              ((g (Sum.inl (e, true)) : ℤ) - (g (Sum.inl (e, false)) : ℤ)) := by
          intro p
          have hf_eq : ∑ e ∈ Finset.univ.filter (fun e : E => p e = x), f e =
              ∑ e ∈ (Finset.univ.filter (fun e : E => p e = x)).filter (fun e => G.u e ≠ G.v e),
                f e := by
            symm
            exact Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => by
              have hloop : ¬ G.u e ≠ G.v e := fun hnl => hnot (Finset.mem_filter.mpr ⟨he, hnl⟩)
              simp [f, hloop]
          rw [hf_eq]
          refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩)
            (fun e he => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he.1)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, e.2⟩, rfl⟩)
            (fun e he => by simp [f, (Finset.mem_filter.mp he).2])
        unfold mDiv
        rw [hlift G.u, hlift G.v]
      rw [hmdiv_nl, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hpn := hpos_neg (b x)
      linarith
    · intro e
      dsimp only [f]
      split_ifs with h
      · have h1 := hg.1 (Sum.inl (⟨e, h⟩, true))
        have h2 := hg.1 (Sum.inl (⟨e, h⟩, false))
        dsimp only [capAug] at h1 h2
        rw [abs_le]
        omega
      · simp

/-- **4-Edge-Connected Nowhere-Zero Capacitated Demand-Flow Theorem:**
On every finite 4-edge-connected multigraph (`Nonempty V`), any zero-sum demand `b : V → ℤ`
satisfying the cut condition `|∑_{x ∈ A} b x| ≤ Pstar * |cutEdges G A|` on the smaller side
(hence on every subset `A ⊆ V`) is realized by an integer flow `f : E → ℤ` satisfying
`Tstar ≤ |f e| ≤ Pstar + 8 * Tstar` on every edge `e : E`. -/
theorem exists_nonzero_capacitated_demand_flow
    (G : FiniteMultigraph V E) (hV : Nonempty V)
    (h4 : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → 4 ≤ (cutEdges G A).card)
    (Pstar : ℕ) (Tstar : ℤ) (hTstar : 0 ≤ Tstar)
    (b : V → ℤ) (hsum0 : ∑ x : V, b x = 0)
    (hcut : ∀ A : Finset V, |∑ x ∈ A, b x| ≤ (Pstar : ℤ) * ((cutEdges G A).card : ℤ)) :
    ∃ f : E → ℤ,
      (∀ x : V, mDiv G f x = b x) ∧
      (∀ e : E, Tstar ≤ |f e| ∧ |f e| ≤ (Pstar : ℤ) + 8 * Tstar) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hdisj⟩ := four_edge_connected_two_spanning_trees G hV h4
  obtain ⟨f₀, hdiv₀, hbd₀⟩ := (exists_capacitated_demand_flow_iff G Pstar b).mpr ⟨hsum0, hcut⟩
  obtain ⟨f, hdiv_eq, hlo, hshift⟩ :=
    exists_bounded_away_from_zero_flow_of_two_spanning_trees G hA₁ hA₂ hdisj f₀ Tstar hTstar
  refine ⟨f, fun x => (hdiv_eq x).trans (hdiv₀ x), fun e => ⟨hlo e, ?_⟩⟩
  have h1 := hbd₀ e
  have h2 := hshift e
  have htri : |f e| ≤ |f₀ e| + |f e - f₀ e| := by
    have := abs_add_le (f₀ e) (f e - f₀ e)
    have heq : f₀ e + (f e - f₀ e) = f e := by ring
    rwa [heq] at this
  linarith

omit [DecidableEq E] in
/-- Half-side cut condition implies full cut condition for zero-sum demands. -/
lemma cut_demand_of_half (G : FiniteMultigraph V E) (Pstar : ℕ) (b : V → ℤ)
    (hsum0 : ∑ x : V, b x = 0)
    (hhalf : ∀ A : Finset V, 2 * A.card ≤ Fintype.card V →
      |∑ x ∈ A, b x| ≤ (Pstar : ℤ) * ((cutEdges G A).card : ℤ)) :
    ∀ A : Finset V, |∑ x ∈ A, b x| ≤ (Pstar : ℤ) * ((cutEdges G A).card : ℤ) := by
  intro A
  by_cases h : 2 * A.card ≤ Fintype.card V
  · exact hhalf A h
  · have hcompl : 2 * Aᶜ.card ≤ Fintype.card V := by
      have hc := Finset.card_compl A
      omega
    have hsum_c : ∑ x ∈ Aᶜ, b x = -(∑ x ∈ A, b x) := by
      have := Finset.sum_add_sum_compl A b
      linarith
    have h1 := hhalf Aᶜ hcompl
    rw [hsum_c, abs_neg, cutEdges_compl] at h1
    exact h1

end FlowsAndCirculations

/-! ## Section 3: Bounded-Degree 24-Port Permutation Cut-Expander & Cut Transfer -/

section PermutationExpander

/-- The 24-port multigraph induced by a permutation `π : Equiv.Perm (Fin m' × Fin 24)` on `m'`
units: each port `(x, p)` gives an edge from unit `x` to unit `(π (x, p)).1`. -/
def portMultigraph {m' : ℕ} (π : Equiv.Perm (Fin m' × Fin 24)) :
    FiniteMultigraph (Fin m') (Fin m' × Fin 24) where
  u p := p.1
  v p := (π p).1

/-- Outward crossing ports of a unit subset `U` under `π`. -/
def outPortCrossings {m' : ℕ} (π : Equiv.Perm (Fin m' × Fin 24))
    (U : Finset (Fin m')) : Finset (Fin m' × Fin 24) :=
  Finset.univ.filter fun p => p.1 ∈ U ∧ (π p).1 ∉ U

/-- Inward crossing ports of a unit subset `U` under `π`. -/
def inPortCrossings {m' : ℕ} (π : Equiv.Perm (Fin m' × Fin 24))
    (U : Finset (Fin m')) : Finset (Fin m' × Fin 24) :=
  Finset.univ.filter fun p => p.1 ∉ U ∧ (π p).1 ∈ U

/-- Total port crossings (`out + in`) of a unit subset `U` under `π`. -/
def totalPortCrossings {m' : ℕ} (π : Equiv.Perm (Fin m' × Fin 24))
    (U : Finset (Fin m')) : ℕ :=
  (outPortCrossings π U).card + (inPortCrossings π U).card

/-- `totalPortCrossings π U` equals `(cutEdges (portMultigraph π) U).card`. -/
lemma totalPortCrossings_eq_cutEdges {m' : ℕ} (π : Equiv.Perm (Fin m' × Fin 24))
    (U : Finset (Fin m')) :
    totalPortCrossings π U = (cutEdges (portMultigraph π) U).card := by
  unfold totalPortCrossings outPortCrossings inPortCrossings cutEdges portMultigraph
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1)]
  congr 1; ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Inward and outward port crossings have equal cardinality. -/
lemma card_outPortCrossings_eq_inPortCrossings {m' : ℕ} (π : Equiv.Perm (Fin m' × Fin 24))
    (U : Finset (Fin m')) :
    (outPortCrossings π U).card = (inPortCrossings π U).card := by
  let portsU : Finset (Fin m' × Fin 24) := Finset.univ.filter fun p => p.1 ∈ U
  let intOut := Finset.univ.filter fun p : Fin m' × Fin 24 => p.1 ∈ U ∧ (π p).1 ∈ U
  have h1 : intOut.card + (outPortCrossings π U).card = portsU.card := by
    have hd : Disjoint intOut (outPortCrossings π U) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext p
    simp only [intOut, outPortCrossings, portsU, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]; tauto
  have h2 : intOut.card + (inPortCrossings π U).card = portsU.card := by
    have hd : Disjoint intOut (inPortCrossings π U) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have himg : (intOut ∪ inPortCrossings π U).image π = portsU := by
      ext q
      simp only [Finset.mem_image, Finset.mem_union, intOut, inPortCrossings, portsU,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨p, ⟨_, hq⟩ | ⟨_, hq⟩, rfl⟩ <;> exact hq
      · intro hq
        refine ⟨π.symm q, ?_, π.apply_symm_apply q⟩
        by_cases hp : (π.symm q).1 ∈ U
        · exact Or.inl ⟨hp, by simpa using hq⟩
        · exact Or.inr ⟨hp, by simpa using hq⟩
    rw [← Finset.card_union_of_disjoint hd,
        ← Finset.card_image_of_injective _ π.injective, himg]
  omega

/-- Exact symmetry: `totalPortCrossings π Uᶜ = totalPortCrossings π U`. -/
lemma totalPortCrossings_compl {m' : ℕ} (π : Equiv.Perm (Fin m' × Fin 24))
    (U : Finset (Fin m')) :
    totalPortCrossings π Uᶜ = totalPortCrossings π U := by
  rw [totalPortCrossings_eq_cutEdges, totalPortCrossings_eq_cutEdges, cutEdges_compl]

/-- Elementary bound `(24 * u).choose (20 * u) ≤ 50000 ^ u` from the `k = 20u` term of `6^(24u)`. -/
lemma choose_24u_20u_le (u : ℕ) : (24 * u).choose (20 * u) ≤ 50000 ^ u := by
  have hterm : (24 * u).choose (20 * u) * 5 ^ (20 * u) ≤ 6 ^ (24 * u) := by
    have hbinom : (1 + 5) ^ (24 * u) =
        ∑ k ∈ Finset.range (24 * u + 1), 1 ^ k * 5 ^ (24 * u - k) * (24 * u).choose k :=
      add_pow 1 5 (24 * u)
    have hmem : 4 * u ∈ Finset.range (24 * u + 1) := by simp; omega
    have hle := Finset.single_le_sum (f := fun k => 1 ^ k * 5 ^ (24 * u - k) * (24 * u).choose k)
      (fun _ _ => Nat.zero_le _) hmem
    have hsub : 24 * u - 4 * u = 20 * u := by omega
    have hch : (24 * u).choose (4 * u) = (24 * u).choose (20 * u) := by
      rw [← hsub]; exact (Nat.choose_symm (by omega)).symm
    rw [hsub, hch, one_pow, one_mul, mul_comm] at hle
    norm_num at hbinom
    rw [hbinom]
    exact le_trans hle (Finset.sum_le_sum fun k _ => by simp)
  have hbase : 6 ^ 24 ≤ 50000 * 5 ^ 20 := by norm_num
  have hpow : 6 ^ (24 * u) ≤ 50000 ^ u * 5 ^ (20 * u) := by
    calc 6 ^ (24 * u) = (6 ^ 24) ^ u := by rw [pow_mul]
      _ ≤ (50000 * 5 ^ 20) ^ u := Nat.pow_le_pow_left hbase u
      _ = 50000 ^ u * (5 ^ 20) ^ u := mul_pow _ _ _
      _ = 50000 ^ u * 5 ^ (20 * u) := by rw [pow_mul]
  exact Nat.le_of_mul_le_mul_right (hterm.trans hpow) (by positivity)

/-- Pure-`ℕ` elementary factorial lower bound `u ^ u ≤ 3 ^ u * u!`. -/
lemma pow_self_le_three_pow_mul_factorial (u : ℕ) : u ^ u ≤ 3 ^ u * u.factorial := by
  have h2fact : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        have h1 := ih (by omega)
        have h2 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ']
        have h3 : (m' + 2).factorial = (m' + 2) * (m' + 1).factorial := Nat.factorial_succ _
        simp only [Nat.add_sub_cancel] at h1 ⊢
        calc 2 ^ (m' + 1) = 2 * 2 ^ m' := h2
          _ ≤ (m' + 2) * (m' + 1).factorial := Nat.mul_le_mul (by omega) h1
          _ = (m' + 2).factorial := h3.symm
  have hstep : ∀ n : ℕ, (n + 1) ^ n ≤ 3 * n ^ n := by
    intro n
    have hbinom : (n + 1) ^ n = ∑ k ∈ Finset.range (n + 1), n ^ (n - k) * n.choose k := by
      have h := add_pow 1 n n
      rw [add_comm 1 n] at h
      simpa using h
    have hmul : 2 ^ n * (n + 1) ^ n ≤ 3 * 2 ^ n * n ^ n := by
      rw [hbinom, Finset.mul_sum]
      have hsplit : Finset.range (n + 1) = insert 0 ((Finset.range n).image Nat.succ) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        cases k with
        | zero => simp
        | succ k' => simp
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : 2 ^ n * (n ^ (n - 0) * n.choose 0) = 2 ^ n * n ^ n := by simp
      rw [h0]
      have hrest : ∑ k ∈ (Finset.range n).image Nat.succ, 2 ^ n * (n ^ (n - k) * n.choose k) ≤
          2 * 2 ^ n * n ^ n := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        have hterm : ∀ k ∈ Finset.range n,
            2 ^ n * (n ^ (n - (k + 1)) * n.choose (k + 1)) ≤ 2 ^ (n - k) * n ^ n := by
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          have hf : 2 ^ k * n.choose (k + 1) ≤ n ^ (k + 1) := by
            have h1 : n.choose (k + 1) * (k + 1).factorial = n.descFactorial (k + 1) := by
              rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
            have h2 : n.descFactorial (k + 1) ≤ n ^ (k + 1) := Nat.descFactorial_le_pow n (k + 1)
            have h3 : 2 ^ k ≤ (k + 1).factorial := by simpa using h2fact (k + 1) (by omega)
            calc 2 ^ k * n.choose (k + 1)
                ≤ (k + 1).factorial * n.choose (k + 1) := Nat.mul_le_mul_right _ h3
              _ = n.choose (k + 1) * (k + 1).factorial := mul_comm _ _
              _ ≤ n ^ (k + 1) := h1 ▸ h2
          have hexp2 : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
          have hexpn : n ^ (k + 1) * n ^ (n - (k + 1)) = n ^ n := by rw [← pow_add]; congr 1; omega
          calc 2 ^ n * (n ^ (n - (k + 1)) * n.choose (k + 1))
              = 2 ^ (n - k) * (2 ^ k * n.choose (k + 1)) * n ^ (n - (k + 1)) := by rw [hexp2]; ring
            _ ≤ 2 ^ (n - k) * n ^ (k + 1) * n ^ (n - (k + 1)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)
            _ = 2 ^ (n - k) * (n ^ (k + 1) * n ^ (n - (k + 1))) := by ring
            _ = 2 ^ (n - k) * n ^ n := by rw [hexpn]
        calc ∑ k ∈ Finset.range n, 2 ^ n * (n ^ (n - (k + 1)) * n.choose (k + 1))
            ≤ ∑ k ∈ Finset.range n, 2 ^ (n - k) * n ^ n := Finset.sum_le_sum hterm
          _ = (∑ k ∈ Finset.range n, 2 ^ (n - k)) * n ^ n := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * 2 ^ n) * n ^ n := by
              refine Nat.mul_le_mul_right _ ?_
              have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ (k + 1) + 2 = 2 * 2 ^ m := by
                intro m
                induction m with
                | zero => simp
                | succ m ihm =>
                  rw [Finset.sum_range_succ, pow_succ]
                  omega
              have hrev : ∑ k ∈ Finset.range n, 2 ^ (n - k) =
                  ∑ k ∈ Finset.range n, 2 ^ (k + 1) := by
                refine Finset.sum_bij (fun k hk => n - 1 - k)
                  (fun k hk => by rw [Finset.mem_range] at hk ⊢; omega)
                  (fun k₁ hk₁ k₂ hk₂ heq => by rw [Finset.mem_range] at hk₁ hk₂; omega)
                  (fun j hj => by
                    rw [Finset.mem_range] at hj
                    exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩)
                  (fun k hk => by rw [Finset.mem_range] at hk; congr 1; omega)
              rw [hrev]
              have := hgeom n
              omega
          _ = 2 * 2 ^ n * n ^ n := by ring
      linarith
    exact Nat.le_of_mul_le_mul_left (by linarith : 2 ^ n * (n + 1) ^ n ≤ 2 ^ n * (3 * n ^ n))
      (Nat.two_pow_pos n)
  induction u with
  | zero => simp
  | succ n ih =>
    calc (n + 1) ^ (n + 1) = (n + 1) * (n + 1) ^ n := by rw [pow_succ']
      _ ≤ (n + 1) * (3 * n ^ n) := Nat.mul_le_mul_left _ (hstep n)
      _ ≤ (n + 1) * (3 * (3 ^ n * n.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (n + 1) * (n + 1).factorial := by rw [pow_succ', Nat.factorial_succ]; ring

/-- Falling-factorial ratio bound: if `a * m' = u * b` and `u ≤ m'`, then
`a.descFactorial r * m'^r ≤ u^r * b.descFactorial r`. -/
lemma descFactorial_mul_pow_le {a b u m' : ℕ} (heq : a * m' = u * b) (hle : u ≤ m') (r : ℕ) :
    a.descFactorial r * m' ^ r ≤ u ^ r * b.descFactorial r := by
  induction r with
  | zero => simp
  | succ k ih =>
    by_cases hu0 : u = 0
    · subst hu0
      simp only [zero_mul] at heq
      rcases Nat.mul_eq_zero.mp heq with rfl | rfl
      · simp [Nat.descFactorial_succ]
      · simp [pow_succ']
    · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
      have hstep : (a - k) * m' ≤ u * (b - k) := by
        have h1 : k * u ≤ k * m' := Nat.mul_le_mul_left k hle
        by_cases hka : k ≤ a
        · have hkb : k ≤ b := by
            by_contra hlt
            have hb_lt : b < k := Nat.lt_of_not_ge hlt
            have h1' : u * b < u * k := Nat.mul_lt_mul_of_pos_left hb_lt (Nat.pos_of_ne_zero hu0)
            have h2' : k * m' ≤ a * m' := Nat.mul_le_mul_right m' hka
            have h3' : k * u ≤ k * m' := Nat.mul_le_mul_left k hle
            rw [mul_comm k u] at h3'
            omega
          rw [Nat.sub_mul, Nat.mul_sub]
          rw [mul_comm k u] at h1
          omega
        · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hka)]
      calc (a - k) * a.descFactorial k * (m' * m' ^ k)
          = ((a - k) * m') * (a.descFactorial k * m' ^ k) := by ring
        _ ≤ (u * (b - k)) * (u ^ k * b.descFactorial k) := Nat.mul_le_mul hstep ih
        _ = u * u ^ k * ((b - k) * b.descFactorial k) := by ring

/-- Exact finite counting lemma: number of bijections `α ≃ β` sending every element of `S`
into `T` equals `T.card.descFactorial S.card * (Fintype.card α - S.card).factorial`. -/
private lemma card_equiv_mapsTo_aux :
    ∀ (k : ℕ) {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
      Fintype.card α = Fintype.card β → ∀ (S : Finset α) (T : Finset β), S.card = k →
      (Finset.univ.filter fun e : α ≃ β => ∀ a ∈ S, e a ∈ T).card =
        T.card.descFactorial k * (Fintype.card α - k).factorial := by
  intro k
  induction k with
  | zero =>
    intro α β _ _ _ _ hcard S T hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    subst hemp
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true_of_mem,
      Nat.descFactorial_zero, one_mul, Nat.sub_zero, Finset.card_univ]
    have heqv := Fintype.equivOfCardEq hcard
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl α) heqv.symm), Fintype.card_perm]
  | succ k ih =>
    intro α β _ _ _ _ hcard S T hS
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase a
    have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem haS, hS]; rfl
    have hpart :
        (Finset.univ.filter fun e : α ≃ β => ∀ x ∈ S, e x ∈ T).card =
        ∑ t ∈ T, (Finset.univ.filter fun e : α ≃ β =>
          e a = t ∧ ∀ x ∈ S', e x ∈ T.erase t).card := by
      have hsub : ∀ e ∈ Finset.univ.filter (fun e : α ≃ β => ∀ x ∈ S, e x ∈ T), e a ∈ T :=
        fun e he => (Finset.mem_filter.mp he).2 a haS
      rw [Finset.card_eq_sum_card_fiberwise (f := fun e : α ≃ β => e a) (t := T) hsub]
      refine Finset.sum_congr rfl fun t ht => ?_
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S', Finset.mem_erase]
      constructor
      · rintro ⟨hall, rfl⟩
        exact ⟨rfl, fun x ⟨hne, hxS⟩ => ⟨fun h => hne (e.injective h), hall x hxS⟩⟩
      · rintro ⟨heq, hrest⟩
        refine ⟨fun x hxS => ?_, heq⟩
        by_cases hxa : x = a
        · exact hxa ▸ heq ▸ ht
        · exact (hrest x ⟨hxa, hxS⟩).2
    rw [hpart]
    have hfiber : ∀ t ∈ T,
        (Finset.univ.filter fun e : α ≃ β => e a = t ∧ ∀ x ∈ S', e x ∈ T.erase t).card =
        (T.card - 1).descFactorial k * (Fintype.card α - 1 - k).factorial := by
      intro t ht
      let α' := {x : α // x ≠ a}
      let β' := {y : β // y ≠ t}
      have hcard' : Fintype.card α' = Fintype.card β' := by
        simp [α', β', Fintype.card_subtype_compl, hcard]
      let S'' : Finset α' := Finset.univ.filter fun x => x.1 ∈ S'
      let T'' : Finset β' := Finset.univ.filter fun y => y.1 ∈ T.erase t
      have hS''_card : S''.card = k := by
        rw [← hS'_card]
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      have hT''_card : T''.card = T.card - 1 := by
        rw [← Finset.card_erase_of_mem ht]
        refine Finset.card_bij (fun y _ => y.1)
          (fun y hy => (Finset.mem_filter.mp hy).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_erase.mp hy).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
      have hbij :
          (Finset.univ.filter fun e : α ≃ β => e a = t ∧ ∀ x ∈ S', e x ∈ T.erase t).card =
          (Finset.univ.filter fun e' : α' ≃ β' => ∀ x ∈ S'', e' x ∈ T'').card := by
        refine Finset.card_bij
          (fun e he =>
            { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective (h.trans (Finset.mem_filter.mp he).2.1.symm))⟩
              invFun := fun y => ⟨e.symm y.1, fun h => y.2 (by
                have := congrArg e h
                simpa [(Finset.mem_filter.mp he).2.1] using this)⟩
              left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) })
          (fun e he => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S'', T''] at he ⊢
            exact fun x hx => he.2 x.1 hx)
          (fun e₁ he₁ e₂ he₂ heq => by
            ext x
            by_cases hxa : x = a
            · subst hxa
              exact (Finset.mem_filter.mp he₁).2.1.trans (Finset.mem_filter.mp he₂).2.1.symm
            · have := congrArg (fun f : α' ≃ β' => (f ⟨x, hxa⟩).1) heq
              simpa using this)
          (fun e' he' => by
            let toF : α → β := fun x => if hx : x = a then t else (e' ⟨x, hx⟩).1
            let invF : β → α := fun y => if hy : y = t then a else (e'.symm ⟨y, hy⟩).1
            let e : α ≃ β :=
              { toFun := toF
                invFun := invF
                left_inv := fun x => by
                  by_cases hx : x = a
                  · subst hx; simp [toF, invF]
                  · have hne : (e' ⟨x, hx⟩).1 ≠ t := (e' ⟨x, hx⟩).2
                    simp [toF, invF, hx, hne]
                right_inv := fun y => by
                  by_cases hy : y = t
                  · subst hy; simp [toF, invF]
                  · have hne : (e'.symm ⟨y, hy⟩).1 ≠ a := (e'.symm ⟨y, hy⟩).2
                    simp [toF, invF, hy, hne] }
            refine ⟨e, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨by simp [e, toF], fun x hxS' => ?_⟩
              have hxa : x ≠ a := (Finset.mem_erase.mp hxS').1
              have hmem := (Finset.mem_filter.mp he').2 ⟨x, hxa⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS'⟩)
              simpa [e, toF, hxa, T''] using hmem
            · ext x; simp [e, toF, x.2])
      rw [hbij, ih hcard' S'' T'' hS''_card, hT''_card]
      have hca : Fintype.card α' = Fintype.card α - 1 := by simp [α', Fintype.card_subtype_compl]
      rw [hca]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hsub_eq : Fintype.card α - 1 - k = Fintype.card α - (k + 1) := by omega
    rw [hsub_eq, ← mul_assoc]
    cases hTc : T.card with
    | zero => simp [Nat.descFactorial_succ]
    | succ t' =>
      rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ]

/-- **24-Port Bounded-Degree Permutation Cut-Expander (Pinsker 1973 / Bollobás 1988, §8.1):**
For every `m' : ℕ`, there exists a permutation `π : Equiv.Perm (Fin m' × Fin 24)` such that
EVERY subset `U ⊆ Fin m'` with `1 ≤ |U| ≤ m' / 2` has at least `8 |U|` total port crossings
(equivalently, at least `4 |U|` outward and `4 |U|` inward port crossings). -/
theorem exists_permutation_cut_expander_24_port (m' : ℕ) :
    ∃ π : Equiv.Perm (Fin m' × Fin 24),
      ∀ U : Finset (Fin m'), 1 ≤ U.card → 2 * U.card ≤ m' →
        8 * U.card ≤ totalPortCrossings π U := by
  let α := Fin m' × Fin 24
  let badAt : ℕ → Finset (Equiv.Perm α) := fun u =>
    Finset.univ.filter fun π =>
      ∃ U : Finset (Fin m'), U.card = u ∧ totalPortCrossings π U < 8 * u
  let badAll : Finset (Equiv.Perm α) := (Finset.Icc 1 (m' / 2)).biUnion badAt
  have hbad_bound : ∀ u ∈ Finset.Icc 1 (m' / 2),
      3 ^ u * (badAt u).card ≤ (24 * m').factorial := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, hu2⟩
    have h2u : 2 * u ≤ m' := by omega
    have hm'_pos : 0 < m' := by omega
    -- Failure implies some `U` of size `u` and some `S ⊆ ports U` of size `20u` mapped into `ports U`.
    let Uset := (Finset.univ : Finset (Fin m')).powersetCard u
    let portsOf : Finset (Fin m') → Finset α := fun U =>
      U ×ˢ (Finset.univ : Finset (Fin 24))
    let badPair : Finset (Fin m') → Finset α → Finset (Equiv.Perm α) := fun U S =>
      Finset.univ.filter fun π => ∀ p ∈ S, π p ∈ portsOf U
    have hcov : badAt u ⊆ Uset.biUnion fun U =>
        ((portsOf U).powersetCard (20 * u)).biUnion (badPair U) := by
      intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨U, hUcard, hlt⟩
      have hio := card_outPortCrossings_eq_inPortCrossings π U
      have hout_lt : (outPortCrossings π U).card < 4 * u := by
        unfold totalPortCrossings at hlt; omega
      let intU := Finset.univ.filter fun p : α => p.1 ∈ U ∧ (π p).1 ∈ U
      have hpart : intU.card + (outPortCrossings π U).card = 24 * u := by
        have hd : Disjoint intU (outPortCrossings π U) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        rw [← Finset.card_union_of_disjoint hd]
        have hEq : intU ∪ outPortCrossings π U = portsOf U := by
          ext p
          simp only [intU, outPortCrossings, portsOf, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          rw [Finset.mem_product]
          simp only [Finset.mem_univ, and_true]
          exact ⟨fun h => h.elim And.left And.left, fun h => by
            by_cases h' : (π p).1 ∈ U
            · exact Or.inl ⟨h, h'⟩
            · exact Or.inr ⟨h, h'⟩⟩
        rw [hEq, Finset.card_product, hUcard, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hint_ge : 20 * u ≤ intU.card := by omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hint_ge
      refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUcard⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hScard⟩, ?_⟩
      · intro p hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (hSsub hp)).2.1, Finset.mem_univ _⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp (hSsub hp)).2.2, Finset.mem_univ _⟩
    have hcard_pair : ∀ U ∈ Uset, ∀ S ∈ (portsOf U).powersetCard (20 * u),
        (badPair U S).card =
          (24 * u).descFactorial (20 * u) * (24 * m' - 20 * u).factorial := by
      intro U hU S hS
      have hUcard : U.card = u := (Finset.mem_powersetCard.mp hU).2
      have hScard : S.card = 20 * u := (Finset.mem_powersetCard.mp hS).2
      have hPcard : (portsOf U).card = 24 * u := by
        dsimp only [portsOf]
        rw [Finset.card_product, hUcard, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hαcard : Fintype.card α = 24 * m' := by
        simp [α, Fintype.card_prod, Fintype.card_fin, mul_comm]
      have h := card_equiv_mapsTo_aux (20 * u) (α := α) (β := α) rfl S (portsOf U) hScard
      rw [hPcard, hαcard] at h
      exact h
    have hbad_le : (badAt u).card ≤
        m'.choose u * (24 * u).choose (20 * u) *
        ((24 * u).descFactorial (20 * u) * (24 * m' - 20 * u).factorial) := by
      calc (badAt u).card
          ≤ (Uset.biUnion fun U =>
              ((portsOf U).powersetCard (20 * u)).biUnion (badPair U)).card :=
              Finset.card_le_card hcov
        _ ≤ ∑ U ∈ Uset,
              (((portsOf U).powersetCard (20 * u)).biUnion (badPair U)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ U ∈ Uset, ∑ S ∈ (portsOf U).powersetCard (20 * u), (badPair U S).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ = ∑ U ∈ Uset, ∑ _S ∈ (portsOf U).powersetCard (20 * u),
              ((24 * u).descFactorial (20 * u) * (24 * m' - 20 * u).factorial) :=
              Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl (hcard_pair U hU)
        _ = ∑ U ∈ Uset, (24 * u).choose (20 * u) *
              ((24 * u).descFactorial (20 * u) * (24 * m' - 20 * u).factorial) := by
              refine Finset.sum_congr rfl fun U hU => ?_
              have hPcard : (portsOf U).card = 24 * u := by
                dsimp only [portsOf]
                rw [Finset.card_product, (Finset.mem_powersetCard.mp hU).2, Finset.card_univ,
                  Fintype.card_fin, mul_comm]
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, hPcard]
        _ = m'.choose u * (24 * u).choose (20 * u) *
              ((24 * u).descFactorial (20 * u) * (24 * m' - 20 * u).factorial) := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                  Finset.card_univ, Fintype.card_fin, mul_assoc]
    -- Apply `descFactorial_mul_pow_le`, `choose_24u_20u_le`, and `pow_self_le_three_pow_mul_factorial`.
    have hdesc : (24 * u).descFactorial (20 * u) * m' ^ (20 * u) ≤
        u ^ (20 * u) * (24 * m').descFactorial (20 * u) :=
      descFactorial_mul_pow_le (by ring) (by omega) (20 * u)
    have hfact_split : (24 * m').descFactorial (20 * u) * (24 * m' - 20 * u).factorial =
        (24 * m').factorial := by
      have haux : ∀ n r : ℕ, r ≤ n → n.descFactorial r * (n - r).factorial = n.factorial := by
        intro n r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          rw [Nat.descFactorial_succ]
          have hsub : n - r = (n - (r + 1)) + 1 := by omega
          have hstep : (n - r) * (n - (r + 1)).factorial = (n - r).factorial := by
            rw [hsub, Nat.factorial_succ]
          calc (n - r) * n.descFactorial r * (n - (r + 1)).factorial
              = n.descFactorial r * ((n - r) * (n - (r + 1)).factorial) := by ring
            _ = n.descFactorial r * (n - r).factorial := by rw [hstep]
            _ = n.factorial := ih (by omega)
      exact haux (24 * m') (20 * u) (by omega)
    have hch_m' : m'.choose u * u ^ u ≤ 3 ^ u * m' ^ u := by
      have h1 : m'.choose u * u.factorial ≤ m' ^ u := by
        have := Nat.descFactorial_eq_factorial_mul_choose m' u
        have hle := Nat.descFactorial_le_pow m' u
        rw [mul_comm] at this
        omega
      have h2 := pow_self_le_three_pow_mul_factorial u
      have h3 : m'.choose u * u ^ u ≤ m'.choose u * (3 ^ u * u.factorial) :=
        Nat.mul_le_mul_left _ h2
      have h4 : m'.choose u * (3 ^ u * u.factorial) = 3 ^ u * (m'.choose u * u.factorial) := by ring
      have h5 : 3 ^ u * (m'.choose u * u.factorial) ≤ 3 ^ u * m' ^ u := Nat.mul_le_mul_left _ h1
      linarith
    have hch_24 := choose_24u_20u_le u
    have hconst : 3 * 3 * 50000 * u ^ 19 ≤ m' ^ 19 := by
      have h1 : (2 * u) ^ 19 ≤ m' ^ 19 := Nat.pow_le_pow_left h2u 19
      rw [mul_pow] at h1
      have h2 : 3 * 3 * 50000 ≤ 2 ^ 19 := by norm_num
      exact (Nat.mul_le_mul_right (u ^ 19) h2).trans h1
    have hcoeff : 3 ^ u * (m'.choose u * (24 * u).choose (20 * u) * u ^ (20 * u)) ≤
        m' ^ (20 * u) := by
      have hu_split : u ^ (20 * u) = u ^ u * u ^ (19 * u) := by rw [← pow_add]; congr 1; ring
      have hm_split : m' ^ (20 * u) = m' ^ u * m' ^ (19 * u) := by rw [← pow_add]; congr 1; ring
      rw [hu_split, hm_split]
      calc 3 ^ u * (m'.choose u * (24 * u).choose (20 * u) * (u ^ u * u ^ (19 * u)))
          = 3 ^ u * (m'.choose u * u ^ u) * (24 * u).choose (20 * u) * u ^ (19 * u) := by ring
        _ ≤ 3 ^ u * (3 ^ u * m' ^ u) * 50000 ^ u * u ^ (19 * u) := by
            have ha := Nat.mul_le_mul_left (3 ^ u) hch_m'
            have hb := Nat.mul_le_mul ha hch_24
            exact Nat.mul_le_mul_right _ hb
        _ = m' ^ u * (3 * 3 * 50000 * u ^ 19) ^ u := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul u 19 u]; ring
        _ ≤ m' ^ u * (m' ^ 19) ^ u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hconst u)
        _ = m' ^ u * m' ^ (19 * u) := by rw [← pow_mul]
    have hmul : (3 ^ u * (badAt u).card) * m' ^ (20 * u) ≤
        (24 * m').factorial * m' ^ (20 * u) := by
      calc (3 ^ u * (badAt u).card) * m' ^ (20 * u)
          ≤ 3 ^ u * (m'.choose u * (24 * u).choose (20 * u) *
              ((24 * u).descFactorial (20 * u) * m' ^ (20 * u)) *
              (24 * m' - 20 * u).factorial) := by
            have h1 := Nat.mul_le_mul_right (m' ^ (20 * u)) (Nat.mul_le_mul_left (3 ^ u) hbad_le)
            linarith
        _ ≤ 3 ^ u * (m'.choose u * (24 * u).choose (20 * u) *
              (u ^ (20 * u) * (24 * m').descFactorial (20 * u)) *
              (24 * m' - 20 * u).factorial) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ hdesc))
        _ = (3 ^ u * (m'.choose u * (24 * u).choose (20 * u) * u ^ (20 * u))) *
              ((24 * m').descFactorial (20 * u) * (24 * m' - 20 * u).factorial) := by ring
        _ ≤ m' ^ (20 * u) * (24 * m').factorial := by
            rw [hfact_split]; exact Nat.mul_le_mul_right _ hcoeff
        _ = (24 * m').factorial * m' ^ (20 * u) := mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  -- Sum the geometric series: `∑_{u=1}^{N} 3^(-u) ≤ 1/2 < 1`.
  let N := m' / 2
  have hsum_bad : badAll.card < Fintype.card (Equiv.Perm α) := by
    have hcard_perm : Fintype.card (Equiv.Perm α) = (24 * m').factorial := by
      rw [Fintype.card_perm]
      simp [α, Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [hcard_perm]
    have hgeom : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, 3 ^ j + 1 = 3 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, pow_succ]; omega
    have hmul_lt : 3 ^ N * badAll.card < 3 ^ N * (24 * m').factorial := by
      have h1 : 3 ^ N * badAll.card ≤ ∑ u ∈ Finset.Icc 1 N, 3 ^ N * (badAt u).card := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
      have h2 : ∑ u ∈ Finset.Icc 1 N, 3 ^ N * (badAt u).card ≤
          ∑ u ∈ Finset.Icc 1 N, 3 ^ (N - u) * (24 * m').factorial := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hleN : u ≤ N := (Finset.mem_Icc.mp hu).2
        have hexp : 3 ^ N = 3 ^ (N - u) * 3 ^ u := by rw [← pow_add]; congr 1; omega
        calc 3 ^ N * (badAt u).card
            = 3 ^ (N - u) * (3 ^ u * (badAt u).card) := by rw [hexp]; ring
          _ ≤ 3 ^ (N - u) * (24 * m').factorial :=
              Nat.mul_le_mul_left _ (hbad_bound u hu)
      have h3 : ∑ u ∈ Finset.Icc 1 N, 3 ^ (N - u) = ∑ j ∈ Finset.range N, 3 ^ j := by
        refine Finset.sum_bij (fun u _ => N - u)
          (fun u hu => by rcases Finset.mem_Icc.mp hu with ⟨h1, h2⟩; rw [Finset.mem_range]; omega)
          (fun u₁ hu₁ u₂ hu₂ heq => by
            rcases Finset.mem_Icc.mp hu₁ with ⟨_, h1b⟩
            rcases Finset.mem_Icc.mp hu₂ with ⟨_, h2b⟩; omega)
          (fun j hj => by
            rw [Finset.mem_range] at hj
            exact ⟨N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ => rfl)
      have h4 : ∑ j ∈ Finset.range N, 3 ^ j < 3 ^ N := by
        have := hgeom N; omega
      have hfact_pos : 0 < (24 * m').factorial := Nat.factorial_pos _
      calc 3 ^ N * badAll.card
          ≤ ∑ u ∈ Finset.Icc 1 N, 3 ^ (N - u) * (24 * m').factorial := h1.trans h2
        _ = (∑ j ∈ Finset.range N, 3 ^ j) * (24 * m').factorial := by
            rw [← Finset.sum_mul, h3]
        _ < 3 ^ N * (24 * m').factorial := Nat.mul_lt_mul_of_pos_right h4 hfact_pos
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hcomp_ne : (Finset.univ \ badAll).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨π, hπ⟩ := hcomp_ne
  refine ⟨π, fun U hu1 hu2 => ?_⟩
  by_contra hlt
  apply (Finset.mem_sdiff.mp hπ).2
  refine Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨hu1, by omega⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, U, rfl, Nat.lt_of_not_ge hlt⟩

/-- **Majority-Side Cut-Transfer Lemma (§8.1, eq. (8.1)):**
Given `c` classes of `m'` units each equipped with a 24-port permutation cut-expander `π k`,
a unit cut assignment `unitSide : Fin c × Fin m' → Bool`, `6` terminal slots per unit with
side `termSide`, inter-class link crossing count `Llink`, and capacity `12 * m' ≤ 2200 * a * c * d'`
(`a ≥ 1`), writing `M := {k | majority of class k is true}`, the smaller terminal side satisfies
`min(n_true, n_false) ≤ 2200 * a * (Llink + Lclass + misTerm)`
(hence `min(v_true, v_false) ≤ 2252800 * a * (Llink + Lclass + misTerm)` when each terminal covers
at most `1024` names). -/
theorem majority_side_cut_transfer {c m' d' a : ℕ} (ha : 1 ≤ a)
    (hcap : 12 * m' ≤ 2200 * a * c * d')
    (π : Fin c → Equiv.Perm (Fin m' × Fin 24))
    (hexp : ∀ k : Fin c, ∀ U : Finset (Fin m'), 1 ≤ U.card → 2 * U.card ≤ m' →
      8 * U.card ≤ totalPortCrossings (π k) U)
    (unitSide : Fin c × Fin m' → Bool)
    (termSide : Fin c × Fin m' → Fin 6 → Bool)
    (Llink : ℕ)
    (hlink :
      let maj : Fin c → Bool := fun k =>
        decide (m' < 2 * (Finset.univ.filter fun i : Fin m' => unitSide (k, i) = true).card)
      let b : ℕ := (Finset.univ.filter fun k : Fin c => maj k = true).card
      let minTotal : ℕ := ∑ k : Fin c,
        (Finset.univ.filter fun i : Fin m' => unitSide (k, i) ≠ maj k).card
      b * (c - b) * d' ≤ Llink + 2 * minTotal) :
    let nTrue : ℕ :=
      (Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 = true).card
    let nFalse : ℕ :=
      (Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 = false).card
    let Lclass : ℕ := ∑ k : Fin c,
      totalPortCrossings (π k) (Finset.univ.filter fun i : Fin m' => unitSide (k, i) = true)
    let misTerm : ℕ :=
      (Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 ≠ unitSide p.1).card
    min nTrue nFalse ≤ 2200 * a * (Llink + Lclass + misTerm) := by
  dsimp only
  let maj : Fin c → Bool := fun k =>
    decide (m' < 2 * (Finset.univ.filter fun i : Fin m' => unitSide (k, i) = true).card)
  let b : ℕ := (Finset.univ.filter fun k : Fin c => maj k = true).card
  let minSet : Fin c → Finset (Fin m') := fun k =>
    Finset.univ.filter fun i : Fin m' => unitSide (k, i) ≠ maj k
  let minTotal : ℕ := ∑ k : Fin c, (minSet k).card
  let Lclass : ℕ := ∑ k : Fin c,
    totalPortCrossings (π k) (Finset.univ.filter fun i : Fin m' => unitSide (k, i) = true)
  let misTerm : ℕ :=
    (Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 ≠ unitSide p.1).card
  have hmin_le_Lclass : 8 * minTotal ≤ Lclass := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    let Uk := Finset.univ.filter fun i : Fin m' => unitSide (k, i) = true
    have hmin_eq : (minSet k = Ukᶜ ∧ maj k = true) ∨ (minSet k = Uk ∧ maj k = false) := by
      cases hm : maj k
      · right
        refine ⟨?_, rfl⟩
        ext i; simp only [minSet, Uk, Finset.mem_filter, Finset.mem_univ, true_and, hm]
        cases unitSide (k, i) <;> simp
      · left
        refine ⟨?_, rfl⟩
        ext i; simp only [minSet, Uk, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl, hm]
    have hhalf : 2 * (minSet k).card ≤ m' := by
      rcases hmin_eq with ⟨hEq, htrue⟩ | ⟨hEq, hfalse⟩
      · have hgt : m' < 2 * Uk.card := by simpa [maj] using htrue
        rw [hEq, Finset.card_compl, Fintype.card_fin]
        omega
      · have hle : 2 * Uk.card ≤ m' := by
          have : ¬ (m' < 2 * Uk.card) := by simpa [maj] using hfalse
          omega
        rw [hEq]; exact hle
    have hcross_eq : totalPortCrossings (π k) (minSet k) = totalPortCrossings (π k) Uk := by
      rcases hmin_eq with ⟨hEq, _⟩ | ⟨hEq, _⟩
      · rw [hEq, totalPortCrossings_compl]
      · rw [hEq]
    rw [← hcross_eq]
    by_cases hpos : 1 ≤ (minSet k).card
    · exact hexp k (minSet k) hpos hhalf
    · have : (minSet k).card = 0 := by omega
      simp [this]
  have hside_bound : ∀ s : Bool,
      let cls := (Finset.univ.filter fun k : Fin c => maj k = s).card
      (Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 = s).card ≤
        6 * m' * cls + 6 * minTotal + misTerm := by
    intro s
    let cls := (Finset.univ.filter fun k : Fin c => maj k = s).card
    let A := Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => maj p.1.1 = s
    let B := Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => unitSide p.1 ≠ maj p.1.1
    let C := Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 ≠ unitSide p.1
    have hsub : (Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 = s) ⊆
        (A ∪ B) ∪ C := by
      intro p hp
      have hts : termSide p.1 p.2 = s := (Finset.mem_filter.mp hp).2
      by_cases h1 : termSide p.1 p.2 = unitSide p.1
      · by_cases h2 : unitSide p.1 = maj p.1.1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h2.symm.trans h1.symm).trans hts⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hAcard : A.card = 6 * m' * cls := by
      have hEq : A = ((Finset.univ.filter fun k : Fin c => maj k = s) ×ˢ
          (Finset.univ : Finset (Fin m'))) ×ˢ (Finset.univ : Finset (Fin 6)) := by
        ext ⟨⟨k, i⟩, q⟩
        simp [A, Finset.mem_filter, Finset.mem_product]
      rw [hEq, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
      ring
    have hBcard : B.card = 6 * minTotal := by
      have hunit : (Finset.univ.filter fun u : Fin c × Fin m' => unitSide u ≠ maj u.1).card =
          minTotal := by
        unfold minTotal minSet
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.card_bij (fun u _ => u.2)
          (fun u hu => by
            rcases Finset.mem_filter.mp hu with ⟨hu1, hk⟩
            have hne := (Finset.mem_filter.mp hu1).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hu_eq : (k, u.2) = u := Prod.ext hk.symm rfl
            rw [hu_eq, ← hk]; exact hne)
          (fun u₁ hu₁ u₂ hu₂ h2 => by
            have hk₁ := (Finset.mem_filter.mp hu₁).2
            have hk₂ := (Finset.mem_filter.mp hu₂).2
            exact Prod.ext (hk₁.trans hk₂.symm) h2)
          (fun i hi => ⟨(k, i), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩, rfl⟩)
      have hEq : B = (Finset.univ.filter fun u : Fin c × Fin m' => unitSide u ≠ maj u.1) ×ˢ
          (Finset.univ : Finset (Fin 6)) := by
        ext ⟨u, q⟩; simp [B]
      rw [hEq, Finset.card_product, Finset.card_univ, Fintype.card_fin, hunit, mul_comm]
    calc (Finset.univ.filter fun p : (Fin c × Fin m') × Fin 6 => termSide p.1 p.2 = s).card
        ≤ ((A ∪ B) ∪ C).card := Finset.card_le_card hsub
      _ ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
      _ ≤ A.card + B.card + C.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 6 * m' * cls + 6 * minTotal + misTerm := by rw [hAcard, hBcard]
  have hcb : (Finset.univ.filter fun k : Fin c => maj k = false).card = c - b := by
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin c => maj k = true)
        (Finset.univ.filter fun k : Fin c => maj k = false) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hunion : (Finset.univ.filter fun k : Fin c => maj k = true) ∪
        (Finset.univ.filter fun k : Fin c => maj k = false) = Finset.univ := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases maj k <;> simp
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hmin_cls : 6 * m' * min b (c - b) ≤ 2200 * a * (b * (c - b) * d') := by
    have hbc : c ≤ 2 * max b (c - b) := by omega
    calc 6 * m' * min b (c - b)
        ≤ 1100 * a * c * d' * min b (c - b) := by
          have h1 : 6 * m' ≤ 1100 * a * c * d' := by linarith
          exact Nat.mul_le_mul_right _ h1
      _ ≤ 1100 * a * (2 * max b (c - b)) * d' * min b (c - b) := by
          have h1 : 1100 * a * c ≤ 1100 * a * (2 * max b (c - b)) := Nat.mul_le_mul_left _ hbc
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      _ = 2200 * a * ((min b (c - b) * max b (c - b)) * d') := by ring
      _ = 2200 * a * (b * (c - b) * d') := by
          congr 2; exact min_mul_max b (c - b)
  have hfinal : 6 * m' * min b (c - b) + 6 * minTotal + misTerm ≤
      2200 * a * (Llink + Lclass + misTerm) := by
    have h1 : 6 * m' * min b (c - b) ≤ 2200 * a * (Llink + 2 * minTotal) :=
      hmin_cls.trans (Nat.mul_le_mul_left _ hlink)
    have h2 : (4400 * a + 6) * minTotal ≤ 2200 * a * Lclass := by
      have hcoeff : 4400 * a + 6 ≤ 2200 * a * 8 := by omega
      calc (4400 * a + 6) * minTotal
          ≤ (2200 * a * 8) * minTotal := Nat.mul_le_mul_right _ hcoeff
        _ = 2200 * a * (8 * minTotal) := by ring
        _ ≤ 2200 * a * Lclass := Nat.mul_le_mul_left _ hmin_le_Lclass
    have h3 : misTerm ≤ 2200 * a * misTerm := by nlinarith
    linarith
  by_cases hle : b ≤ c - b
  · refine (min_le_left _ _).trans ((hside_bound true).trans ?_)
    have : min b (c - b) = b := min_eq_left hle
    rw [this] at hfinal
    exact hfinal
  · refine (min_le_right _ _).trans ((hside_bound false).trans ?_)
    rw [hcb]
    have : min b (c - b) = c - b := min_eq_right (le_of_not_ge hle)
    rw [this] at hfinal
    exact hfinal

/-- **Volume Cut-Transfer Absorption (§8.1, eq. (8.2)):**
Combines the expander cut bound `min(vA, vAc) ≤ 2252800 * a * Lσ` with the three window/mover
transfer inequalities and local charge caps to derive `vA ≤ 1250000 * a' * eA` (`a' = 12 * a`),
and hence `4 ≤ eA` whenever `5000000 * a' ≤ vA`. -/
theorem cut_transfer_absorption {a vA vAc Lσ Ly cRy cDy cSy cMy eA : ℕ}
    (ha' : 0 < 12 * a)
    (hcutσ : min vA vAc ≤ 2252800 * a * Lσ)
    (hLy : Ly ≤ 3 * (eA + cRy))
    (hLσ : Lσ ≤ Ly + 6 * (cSy + cMy))
    (hcSy : 2 * cSy ≤ eA + 2 * cDy)
    (hvac : 448 * vA ≤ 450 * vAc)
    (hR : 1000000000 * (12 * a) * cRy ≤ vA)
    (hD : 1000000000 * (12 * a) * cDy ≤ vA)
    (hM : 100000000 * (12 * a) * cMy ≤ vA) :
    vA ≤ 1250000 * (12 * a) * eA ∧
      (5000000 * (12 * a) ≤ vA → 4 ≤ eA) := by
  let a' := 12 * a
  have hLσ_le : Lσ ≤ 6 * eA + 3 * cRy + 6 * cDy + 6 * cMy := by omega
  have hmin_ge : 448 * vA ≤ 450 * min vA vAc := by
    by_cases h : vA ≤ vAc
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (le_of_not_ge h)]; exact hvac
  have hscaled : 448 * vA ≤ 450 * (2252800 * a * (6 * eA + 3 * cRy + 6 * cDy + 6 * cMy)) := by
    calc 448 * vA ≤ 450 * min vA vAc := hmin_ge
      _ ≤ 450 * (2252800 * a * Lσ) := Nat.mul_le_mul_left 450 hcutσ
      _ ≤ 450 * (2252800 * a * (6 * eA + 3 * cRy + 6 * cDy + 6 * cMy)) :=
          Nat.mul_le_mul_left 450 (Nat.mul_le_mul_left _ hLσ_le)
  -- Scale by `10^9` to absorb `cRy, cDy, cMy` in pure `ℕ`.
  have h10 : 448 * 1000000000 * vA ≤
      450 * 1126400 * 1000000000 * a' * eA + 450 * 563200 * 23 * vA := by
    have hmul := Nat.mul_le_mul_left 1000000000 hscaled
    have hsubR : 1000000000 * (a' * cRy) ≤ vA := by
      have : 1000000000 * (a' * cRy) = 1000000000 * (12 * a) * cRy := by dsimp [a']; ring
      linarith
    have hsubD : 1000000000 * (a' * cDy) ≤ vA := by
      have : 1000000000 * (a' * cDy) = 1000000000 * (12 * a) * cDy := by dsimp [a']; ring
      linarith
    have hsubM : 1000000000 * (a' * cMy) ≤ 10 * vA := by
      have : 1000000000 * (a' * cMy) = 10 * (100000000 * (12 * a) * cMy) := by dsimp [a']; ring
      linarith
    have hR' : 1000000000 * (2252800 * a * (3 * cRy)) ≤ 563200 * vA := by
      have heq : 1000000000 * (2252800 * a * (3 * cRy)) =
          563200 * (1000000000 * (a' * cRy)) := by dsimp [a']; ring
      rw [heq]; exact Nat.mul_le_mul_left 563200 hsubR
    have hD' : 1000000000 * (2252800 * a * (6 * cDy)) ≤ 563200 * 2 * vA := by
      have heq : 1000000000 * (2252800 * a * (6 * cDy)) =
          563200 * 2 * (1000000000 * (a' * cDy)) := by dsimp [a']; ring
      rw [heq]; exact Nat.mul_le_mul_left (563200 * 2) hsubD
    have hM' : 1000000000 * (2252800 * a * (6 * cMy)) ≤ 563200 * 20 * vA := by
      have heq : 1000000000 * (2252800 * a * (6 * cMy)) =
          563200 * 2 * (1000000000 * (a' * cMy)) := by dsimp [a']; ring
      rw [heq]
      have := Nat.mul_le_mul_left (563200 * 2) hsubM
      linarith
    have hE' : 1000000000 * (2252800 * a * (6 * eA)) = 1126400 * 1000000000 * a' * eA := by
      dsimp [a']; ring
    linarith
  have hmain : vA ≤ 1250000 * a' * eA := by
    have hcoeff1 : 448 * 1000000000 - 450 * 563200 * 23 = 442170880000 := by norm_num
    have hcoeff2 : 450 * 1126400 * 1000000000 ≤ 442170880000 * 1250000 := by norm_num
    have hsub : 442170880000 * vA ≤ 450 * 1126400 * 1000000000 * a' * eA := by omega
    have hmul : 442170880000 * vA ≤ 442170880000 * (1250000 * a' * eA) := by
      refine hsub.trans ?_
      have := Nat.mul_le_mul_right (a' * eA) hcoeff2
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
  refine ⟨hmain, fun hbig => ?_⟩
  by_contra hlt
  have he3 : eA ≤ 3 := by omega
  have : 1250000 * a' * eA ≤ 1250000 * a' * 3 := Nat.mul_le_mul_left _ he3
  have hlt_v : vA < 5000000 * a' := by linarith
  exact not_lt_of_ge hbig hlt_v

end PermutationExpander

/-! ## Section 4: Rooted-Tree Heavy-Set Closure Stratification (§5.4) -/

section RootedTreeStratification

/-- A finite rooted tree (or forest) encoded by parent pointers and a strictly increasing depth. -/
structure RootedTree (V : Type*) where
  /-- Parent pointer (`none` at roots). -/
  parent : V → Option V
  /-- Depth strictly increases from parent to child. -/
  depth : V → ℕ
  /-- Every child has strictly larger depth than its parent. -/
  depth_parent_lt : ∀ {v p : V}, parent v = some p → depth p < depth v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Children of vertex `u` in `T`. -/
def children (T : RootedTree V) (u : V) : Finset V :=
  Finset.univ.filter fun v => T.parent v = some u

/-- Roots of `T`. -/
def treeRoots (T : RootedTree V) : Finset V :=
  Finset.univ.filter fun r => (T.parent r).isNone

/-- Tree degree of `u`: number of children plus `1` if `u` has a parent. -/
def treeDeg (T : RootedTree V) (u : V) : ℕ :=
  (children T u).card + if (T.parent u).isSome then 1 else 0

/-- High-degree vertex set `U_d = {u | deg_T(u) > d}`. -/
def highDeg (T : RootedTree V) (d : ℕ) : Finset V :=
  Finset.univ.filter fun u => d < treeDeg T u

/-- Child set `K_u`: all children when `u ∈ U_d`, empty otherwise. -/
def keptChildren (T : RootedTree V) (d : ℕ) (u : V) : Finset V :=
  if d < treeDeg T u then children T u else ∅

/-- Descendant relation `u ⪯ w`. -/
def IsDesc (T : RootedTree V) : V → V → Prop :=
  Relation.ReflTransGen fun x y => T.parent y = some x

/-- Subtree rooted at `u`. -/
noncomputable def subtree (T : RootedTree V) (u : V) : Finset V :=
  Finset.univ.filter (IsDesc T u)

omit [Fintype V] [DecidableEq V] in
lemma depth_le_of_isDesc (T : RootedTree V) {u w : V} (h : IsDesc T u w) :
    T.depth u ≤ T.depth w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (le_of_lt (T.depth_parent_lt hstep))

omit [Fintype V] [DecidableEq V] in
lemma depth_lt_of_isDesc_ne (T : RootedTree V) {u w : V} (h : IsDesc T u w) (hne : u ≠ w) :
    T.depth u < T.depth w := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail a b hab hstep _ =>
    exact lt_of_le_of_lt (depth_le_of_isDesc T hab) (T.depth_parent_lt hstep)

/-- Decreasing well-founded height measure for bottom-up recursion on `T`. -/
def heightMeasure (T : RootedTree V) (u : V) : ℕ :=
  (Finset.univ.sup T.depth) + 1 - T.depth u

lemma heightMeasure_child_lt (T : RootedTree V) {u v : V} (hv : v ∈ children T u) :
    heightMeasure T v < heightMeasure T u := by
  have hp : T.parent v = some u := (Finset.mem_filter.mp hv).2
  have hlt : T.depth u < T.depth v := T.depth_parent_lt hp
  have hsup : T.depth v ≤ Finset.univ.sup T.depth := Finset.le_sup (f := T.depth) (Finset.mem_univ v)
  unfold heightMeasure
  omega

/-- Recursive closure cost `b_u = 1 + ∑_{v ∈ K_u} b_v - max({b_v : v ∈ K_u} ∪ {0})`. -/
noncomputable def closureCost (T : RootedTree V) (d : ℕ) (u : V) : ℕ :=
  let K := keptChildren T d u
  let sumC := K.sum fun v =>
    if _ : heightMeasure T v < heightMeasure T u then closureCost T d v else 0
  let maxC := K.sup fun v =>
    if _ : heightMeasure T v < heightMeasure T u then closureCost T d v else 0
  1 + sumC - maxC
termination_by heightMeasure T u

/-- Maximum child closure cost `m_u = max({b_v : v ∈ K_u} ∪ {0})`. -/
noncomputable def maxChildCost (T : RootedTree V) (d : ℕ) (u : V) : ℕ :=
  (keptChildren T d u).sup (closureCost T d)

/-- Exact unfolding equation for `closureCost`. -/
lemma closureCost_eq (T : RootedTree V) (d : ℕ) (u : V) :
    closureCost T d u =
      1 + (∑ v ∈ keptChildren T d u, closureCost T d v) - maxChildCost T d u := by
  rw [closureCost]
  have hlt : ∀ v ∈ keptChildren T d u, heightMeasure T v < heightMeasure T u := by
    intro v hv
    unfold keptChildren at hv
    split_ifs at hv with h
    · exact heightMeasure_child_lt T hv
    · exact (Finset.notMem_empty v hv).elim
  have hsum : (keptChildren T d u).sum (fun v =>
      if _ : heightMeasure T v < heightMeasure T u then closureCost T d v else 0) =
      ∑ v ∈ keptChildren T d u, closureCost T d v :=
    Finset.sum_congr rfl fun v hv => by simp [hlt v hv]
  have hmax : (keptChildren T d u).sup (fun v =>
      if _ : heightMeasure T v < heightMeasure T u then closureCost T d v else 0) =
      maxChildCost T d u :=
    Finset.sup_congr rfl fun v hv => by simp [hlt v hv]
  rw [hsum, hmax]

lemma maxChildCost_le_sum (T : RootedTree V) (d : ℕ) (u : V) :
    maxChildCost T d u ≤ ∑ v ∈ keptChildren T d u, closureCost T d v := by
  unfold maxChildCost
  refine Finset.sup_le fun v hv => ?_
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv

lemma closureCost_add_maxChildCost (T : RootedTree V) (d : ℕ) (u : V) :
    closureCost T d u + maxChildCost T d u =
      1 + ∑ v ∈ keptChildren T d u, closureCost T d v := by
  rw [closureCost_eq]
  have := maxChildCost_le_sum T d u
  omega

lemma one_le_closureCost (T : RootedTree V) (d : ℕ) (u : V) : 1 ≤ closureCost T d u := by
  have := closureCost_add_maxChildCost T d u
  have := maxChildCost_le_sum T d u
  omega

lemma closureCost_eq_one_of_not_highDeg (T : RootedTree V) (d : ℕ) {u : V}
    (hu : u ∉ highDeg T d) : closureCost T d u = 1 := by
  have hnot : ¬ (d < treeDeg T u) := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [closureCost_eq, maxChildCost, keptChildren, ite_eq_right hnot]
  simp

lemma card_keptChildren_le_closureCost (T : RootedTree V) (d : ℕ) (u : V) :
    (keptChildren T d u).card ≤ closureCost T d u := by
  by_cases hne : (keptChildren T d u).Nonempty
  · obtain ⟨vstar, hvstar, hmax⟩ := Finset.exists_mem_eq_sup _ hne (closureCost T d)
    have hsplit : ∑ v ∈ keptChildren T d u, closureCost T d v =
        closureCost T d vstar + ∑ v ∈ (keptChildren T d u).erase vstar, closureCost T d v :=
      (Finset.add_sum_erase _ _ hvstar).symm
    have hge : ((keptChildren T d u).erase vstar).card ≤
        ∑ v ∈ (keptChildren T d u).erase vstar, closureCost T d v := by
      calc ((keptChildren T d u).erase vstar).card
          = ∑ _v ∈ (keptChildren T d u).erase vstar, 1 := by simp
        _ ≤ ∑ v ∈ (keptChildren T d u).erase vstar, closureCost T d v :=
            Finset.sum_le_sum fun v _ => one_le_closureCost T d v
    have hce := Finset.card_erase_add_one hvstar
    have hbeq := closureCost_add_maxChildCost T d u
    have hm : maxChildCost T d u = closureCost T d vstar := hmax
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Dyadic truncated surplus `G_k(u) = 1 + ∑_{v ∈ K_u} min(b_v, 2^k) - min(b_u, 2^k)`. -/
noncomputable def truncSurplus (T : RootedTree V) (d k : ℕ) (u : V) : ℕ :=
  1 + (∑ v ∈ keptChildren T d u, min (closureCost T d v) (2 ^ k)) -
    min (closureCost T d u) (2 ^ k)

lemma min_closureCost_le_one_add_sum (T : RootedTree V) (d k : ℕ) (u : V) :
    min (closureCost T d u) (2 ^ k) ≤
      1 + ∑ v ∈ keptChildren T d u, min (closureCost T d v) (2 ^ k) := by
  by_cases hex : ∃ v ∈ keptChildren T d u, 2 ^ k ≤ closureCost T d v
  · obtain ⟨v, hv, hge⟩ := hex
    have h1 : 2 ^ k = min (closureCost T d v) (2 ^ k) := (min_eq_right hge).symm
    have h2 : min (closureCost T d v) (2 ^ k) ≤
        ∑ w ∈ keptChildren T d u, min (closureCost T d w) (2 ^ k) :=
      Finset.single_le_sum (f := fun w => min (closureCost T d w) (2 ^ k))
        (fun _ _ => Nat.zero_le _) hv
    have h3 : min (closureCost T d u) (2 ^ k) ≤ 2 ^ k := min_le_right _ _
    omega
  · push Not at hex
    have hsum_eq : ∑ v ∈ keptChildren T d u, min (closureCost T d v) (2 ^ k) =
        ∑ v ∈ keptChildren T d u, closureCost T d v :=
      Finset.sum_congr rfl fun v hv => min_eq_left (le_of_lt (hex v hv))
    rw [hsum_eq]
    have h1 := closureCost_add_maxChildCost T d u
    have h2 : min (closureCost T d u) (2 ^ k) ≤ closureCost T d u := min_le_left _ _
    omega

lemma truncSurplus_add_min (T : RootedTree V) (d k : ℕ) (u : V) :
    truncSurplus T d k u + min (closureCost T d u) (2 ^ k) =
      1 + ∑ v ∈ keptChildren T d u, min (closureCost T d v) (2 ^ k) := by
  unfold truncSurplus
  have := min_closureCost_le_one_add_sum T d k u
  omega

/-- Subtree partition into `{u}` and pairwise disjoint child subtrees. -/
private lemma subtree_eq_insert_biUnion (T : RootedTree V) (u : V) :
    subtree T u = insert u ((children T u).biUnion (subtree T)) ∧
    u ∉ (children T u).biUnion (subtree T) ∧
    ((children T u : Set V).PairwiseDisjoint (subtree T)) := by
  have hnot_u : u ∉ (children T u).biUnion (subtree T) := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨v, hv, hu⟩
    have hlt := T.depth_parent_lt (Finset.mem_filter.mp hv).2
    have hle := depth_le_of_isDesc T (Finset.mem_filter.mp hu).2
    omega
  have huniq : ∀ w : V, ∀ v₁ ∈ children T u, ∀ v₂ ∈ children T u,
      IsDesc T v₁ w → IsDesc T v₂ w → v₁ = v₂ := by
    intro w
    have haux : ∀ m : ℕ, ∀ y : V, T.depth y = m →
        ∀ v₁ ∈ children T u, ∀ v₂ ∈ children T u,
        IsDesc T v₁ y → IsDesc T v₂ y → v₁ = v₂ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro y hy v₁ hv₁ v₂ hv₂ h1 h2
        by_cases h1y : v₁ = y
        · subst h1y
          by_cases h2y : v₂ = v₁
          · exact h2y.symm
          · exfalso
            rcases Relation.ReflTransGen.cases_tail h2 with heq | ⟨p, hvp, hpv₁⟩
            · exact h2y heq.symm
            · have hp1 := (Finset.mem_filter.mp hv₁).2
              have hp2 := T.depth_parent_lt (Finset.mem_filter.mp hv₂).2
              have hpeq : p = u := Option.some.inj (hpv₁.symm.trans hp1)
              subst hpeq
              have hle := depth_le_of_isDesc T hvp
              omega
        · by_cases h2y : v₂ = y
          · subst h2y
            exfalso
            rcases Relation.ReflTransGen.cases_tail h1 with heq | ⟨p, hvp, hpv₂⟩
            · exact h1y heq.symm
            · have hp2 := (Finset.mem_filter.mp hv₂).2
              have hp1 := T.depth_parent_lt (Finset.mem_filter.mp hv₁).2
              have hpeq : p = u := Option.some.inj (hpv₂.symm.trans hp2)
              subst hpeq
              have hle := depth_le_of_isDesc T hvp
              omega
          · rcases Relation.ReflTransGen.cases_tail h1 with heq | ⟨p₁, hp₁, hpar₁⟩
            · exact (h1y heq.symm).elim
            · rcases Relation.ReflTransGen.cases_tail h2 with heq | ⟨p₂, hp₂, hpar₂⟩
              · exact (h2y heq.symm).elim
              · have hpeq : p₁ = p₂ := Option.some.inj (hpar₁.symm.trans hpar₂)
                subst hpeq
                have hplt : T.depth p₁ < m := hy ▸ T.depth_parent_lt hpar₁
                exact ih (T.depth p₁) hplt p₁ rfl v₁ hv₁ v₂ hv₂ hp₁ hp₂
    exact fun v₁ hv₁ v₂ hv₂ h1 h2 => haux (T.depth w) w rfl v₁ hv₁ v₂ hv₂ h1 h2
  refine ⟨?_, hnot_u, ?_⟩
  · ext w
    simp only [subtree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, children]
    constructor
    · intro hdesc
      by_cases hwu : w = u
      · exact Or.inl hwu
      · right
        rcases Relation.ReflTransGen.cases_head hdesc with heq | ⟨v, hpar, hvw⟩
        · exact (hwu heq.symm).elim
        · exact ⟨v, hpar, hvw⟩
    · rintro (rfl | ⟨v, hpar, hvw⟩)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single (r := fun x y => T.parent y = some x) hpar) hvw
  · intro v₁ hv₁ v₂ hv₂ hne
    change Disjoint (subtree T v₁) (subtree T v₂)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne (huniq w v₁ hv₁ v₂ hv₂ (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2)

/-- Roots' subtrees partition `V`. -/
private lemma univ_eq_biUnion_roots (T : RootedTree V) :
    (Finset.univ : Finset V) = (treeRoots T).biUnion (subtree T) ∧
    ((treeRoots T : Set V).PairwiseDisjoint (subtree T)) := by
  have hroot_of : ∀ w : V, ∃ r ∈ treeRoots T, IsDesc T r w := by
    have haux : ∀ m : ℕ, ∀ w : V, T.depth w = m → ∃ r ∈ treeRoots T, IsDesc T r w := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro w hw
        cases hp : T.parent w with
        | none =>
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp]⟩,
            Relation.ReflTransGen.refl⟩
        | some p =>
          have hlt : T.depth p < m := hw ▸ T.depth_parent_lt hp
          obtain ⟨r, hr, hdesc⟩ := ih (T.depth p) hlt p rfl
          exact ⟨r, hr, hdesc.tail hp⟩
    exact fun w => haux (T.depth w) w rfl
  have hroot_uniq : ∀ w : V, ∀ r₁ ∈ treeRoots T, ∀ r₂ ∈ treeRoots T,
      IsDesc T r₁ w → IsDesc T r₂ w → r₁ = r₂ := by
    intro w r₁ hr₁ r₂ hr₂ h1 h2
    have haux : ∀ m : ℕ, ∀ y : V, T.depth y = m →
        IsDesc T r₁ y → IsDesc T r₂ y → r₁ = r₂ := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro y hy ha hb
        cases hp : T.parent y with
        | none =>
          have h1eq : r₁ = y := by
            rcases Relation.ReflTransGen.cases_tail ha with heq | ⟨_, _, hpar⟩
            · exact heq.symm
            · rw [hp] at hpar; cases hpar
          have h2eq : r₂ = y := by
            rcases Relation.ReflTransGen.cases_tail hb with heq | ⟨_, _, hpar⟩
            · exact heq.symm
            · rw [hp] at hpar; cases hpar
          exact h1eq.trans h2eq.symm
        | some p =>
          have hr1_ne : r₁ ≠ y := by
            intro h; subst h
            have := (Finset.mem_filter.mp hr₁).2; simp [hp] at this
          have hr2_ne : r₂ ≠ y := by
            intro h; subst h
            have := (Finset.mem_filter.mp hr₂).2; simp [hp] at this
          rcases Relation.ReflTransGen.cases_tail ha with heq | ⟨p₁, hp₁, hpar₁⟩
          · exact (hr1_ne heq.symm).elim
          · rcases Relation.ReflTransGen.cases_tail hb with heq | ⟨p₂, hp₂, hpar₂⟩
            · exact (hr2_ne heq.symm).elim
            · have e1 : p₁ = p := Option.some.inj (hpar₁.symm.trans hp)
              have e2 : p₂ = p := Option.some.inj (hpar₂.symm.trans hp)
              rw [e1] at hp₁
              rw [e2] at hp₂
              exact ih (T.depth p) (hy ▸ T.depth_parent_lt hp) p rfl hp₁ hp₂
    exact haux (T.depth w) w rfl h1 h2
  refine ⟨?_, ?_⟩
  · ext w; simp only [Finset.mem_univ, Finset.mem_biUnion, subtree, Finset.mem_filter,
      true_and, true_iff]
    exact hroot_of w
  · intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (subtree T r₁) (subtree T r₂)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hne (hroot_uniq w r₁ hr₁ r₂ hr₂ (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2)

/-- Key telescoping bound: `b_u + ∑_{w ∈ subtree(u)} m_w ≤ |subtree(u)|`. -/
private lemma closureCost_add_sum_maxChildCost_le_subtree (T : RootedTree V) (d : ℕ) (u : V) :
    closureCost T d u + ∑ w ∈ subtree T u, maxChildCost T d w ≤ (subtree T u).card := by
  suffices h : ∀ n : ℕ, ∀ x : V, heightMeasure T x = n →
      closureCost T d x + ∑ w ∈ subtree T x, maxChildCost T d w ≤ (subtree T x).card by
    exact h (heightMeasure T u) u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    obtain ⟨hsub, hnot, hdisj⟩ := subtree_eq_insert_biUnion T x
    have hcard : (subtree T x).card = 1 + ∑ v ∈ children T x, (subtree T v).card := by
      rw [hsub, Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj]; omega
    have hsum : ∑ w ∈ subtree T x, maxChildCost T d w =
        maxChildCost T d x + ∑ v ∈ children T x, ∑ w ∈ subtree T v, maxChildCost T d w := by
      rw [hsub, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]
    have hih : ∀ v ∈ children T x,
        closureCost T d v + ∑ w ∈ subtree T v, maxChildCost T d w ≤ (subtree T v).card :=
      fun v hv => ih (heightMeasure T v) (hx ▸ heightMeasure_child_lt T hv) v rfl
    rw [hcard, hsum]
    by_cases hhd : d < treeDeg T x
    · have hK : keptChildren T d x = children T x := ite_eq_left hhd
      have hbeq := closureCost_add_maxChildCost T d x
      rw [hK] at hbeq
      have hsum_ih := Finset.sum_le_sum hih
      rw [Finset.sum_add_distrib] at hsum_ih
      linarith
    · have hK : keptChildren T d x = ∅ := ite_eq_right hhd
      have hbeq := closureCost_add_maxChildCost T d x
      rw [hK] at hbeq
      simp only [Finset.sum_empty, add_zero] at hbeq
      have hsum_ih : ∑ v ∈ children T x, ∑ w ∈ subtree T v, maxChildCost T d w ≤
          ∑ v ∈ children T x, (subtree T v).card :=
        Finset.sum_le_sum fun v hv => le_trans (Nat.le_add_left _ _) (hih v hv)
      linarith

/-- Global sum bound `∑_{u : V} m_u ≤ |V|`. -/
theorem sum_maxChildCost_le (T : RootedTree V) (d : ℕ) :
    ∑ u : V, maxChildCost T d u ≤ Fintype.card V := by
  obtain ⟨huniv, hdisj⟩ := univ_eq_biUnion_roots T
  calc ∑ u : V, maxChildCost T d u
      = ∑ r ∈ treeRoots T, ∑ w ∈ subtree T r, maxChildCost T d w := by
          rw [← Finset.sum_biUnion hdisj, ← huniv]
    _ ≤ ∑ r ∈ treeRoots T, (subtree T r).card :=
          Finset.sum_le_sum fun r _ =>
            le_trans (Nat.le_add_left _ _) (closureCost_add_sum_maxChildCost_le_subtree T d r)
    _ = ((treeRoots T).biUnion (subtree T)).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card V := by rw [← huniv, Finset.card_univ]

/-- Key telescoping bound: `min(b_u, 2^k) + ∑_{w ∈ subtree(u)} G_k(w) ≤ |subtree(u)|`. -/
private lemma min_add_sum_truncSurplus_le_subtree (T : RootedTree V) (d k : ℕ) (u : V) :
    min (closureCost T d u) (2 ^ k) + ∑ w ∈ subtree T u, truncSurplus T d k w ≤
      (subtree T u).card := by
  suffices h : ∀ n : ℕ, ∀ x : V, heightMeasure T x = n →
      min (closureCost T d x) (2 ^ k) + ∑ w ∈ subtree T x, truncSurplus T d k w ≤
        (subtree T x).card by
    exact h (heightMeasure T u) u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    obtain ⟨hsub, hnot, hdisj⟩ := subtree_eq_insert_biUnion T x
    have hcard : (subtree T x).card = 1 + ∑ v ∈ children T x, (subtree T v).card := by
      rw [hsub, Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj]; omega
    have hsum : ∑ w ∈ subtree T x, truncSurplus T d k w =
        truncSurplus T d k x + ∑ v ∈ children T x, ∑ w ∈ subtree T v, truncSurplus T d k w := by
      rw [hsub, Finset.sum_insert hnot, Finset.sum_biUnion hdisj]
    have hih : ∀ v ∈ children T x,
        min (closureCost T d v) (2 ^ k) + ∑ w ∈ subtree T v, truncSurplus T d k w ≤
          (subtree T v).card :=
      fun v hv => ih (heightMeasure T v) (hx ▸ heightMeasure_child_lt T hv) v rfl
    rw [hcard, hsum]
    by_cases hhd : d < treeDeg T x
    · have hK : keptChildren T d x = children T x := ite_eq_left hhd
      have hgeq := truncSurplus_add_min T d k x
      rw [hK] at hgeq
      have hsum_ih := Finset.sum_le_sum hih
      rw [Finset.sum_add_distrib] at hsum_ih
      linarith
    · have hK : keptChildren T d x = ∅ := ite_eq_right hhd
      have hgeq := truncSurplus_add_min T d k x
      rw [hK] at hgeq
      simp only [Finset.sum_empty, add_zero] at hgeq
      have hsum_ih : ∑ v ∈ children T x, ∑ w ∈ subtree T v, truncSurplus T d k w ≤
          ∑ v ∈ children T x, (subtree T v).card :=
        Finset.sum_le_sum fun v hv => le_trans (Nat.le_add_left _ _) (hih v hv)
      linarith

/-- Global sum bound `∑_{u : V} G_k(u) ≤ |V|`. -/
theorem sum_truncSurplus_le (T : RootedTree V) (d k : ℕ) :
    ∑ u : V, truncSurplus T d k u ≤ Fintype.card V := by
  obtain ⟨huniv, hdisj⟩ := univ_eq_biUnion_roots T
  calc ∑ u : V, truncSurplus T d k u
      = ∑ r ∈ treeRoots T, ∑ w ∈ subtree T r, truncSurplus T d k w := by
          rw [← Finset.sum_biUnion hdisj, ← huniv]
    _ ≤ ∑ r ∈ treeRoots T, (subtree T r).card :=
          Finset.sum_le_sum fun r _ =>
            le_trans (Nat.le_add_left _ _) (min_add_sum_truncSurplus_le_subtree T d k r)
    _ = ((treeRoots T).biUnion (subtree T)).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card V := by rw [← huniv, Finset.card_univ]

/-- Recursive one-child closure of a single vertex `u` (including all children except one
maximizer of `closureCost`). -/
noncomputable def closeVertex (T : RootedTree V) (d : ℕ) (hd : 2 ≤ d) (u : V) : Finset V :=
  if h : d < treeDeg T u then
    let C := children T u
    let hne : C.Nonempty := by
      have : 1 ≤ C.card := by
        change 1 ≤ (children T u).card
        unfold treeDeg at h
        split_ifs at h <;> omega
      exact Finset.card_pos.mp this
    let vstar := (Finset.exists_mem_eq_sup C hne (closureCost T d)).choose
    insert u ((C.erase vstar).biUnion fun v =>
      if _ : heightMeasure T v < heightMeasure T u then closeVertex T d hd v else ∅)
  else {u}
termination_by heightMeasure T u

lemma closeVertex_spec (T : RootedTree V) (d : ℕ) (hd : 2 ≤ d) (u : V) :
    u ∈ closeVertex T d hd u ∧
    (closeVertex T d hd u).card ≤ closureCost T d u ∧
    (∀ w ∈ closeVertex T d hd u, closureCost T d w ≤ closureCost T d u) ∧
    (∀ w ∈ closeVertex T d hd u ∩ highDeg T d, (children T w \ closeVertex T d hd u).card ≤ 1) := by
  suffices h : ∀ n : ℕ, ∀ x : V, heightMeasure T x = n →
      x ∈ closeVertex T d hd x ∧
      (closeVertex T d hd x).card ≤ closureCost T d x ∧
      (∀ w ∈ closeVertex T d hd x, closureCost T d w ≤ closureCost T d x) ∧
      (∀ w ∈ closeVertex T d hd x ∩ highDeg T d,
        (children T w \ closeVertex T d hd x).card ≤ 1) by
    exact h (heightMeasure T u) u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    rw [closeVertex]
    by_cases hhd : d < treeDeg T x
    · simp only [hhd, ↓reduceDIte]
      have hne : (children T x).Nonempty := by
        have : 1 ≤ (children T x).card := by unfold treeDeg at hhd; split_ifs at hhd <;> omega
        exact Finset.card_pos.mp this
      let vstar := (Finset.exists_mem_eq_sup (children T x) hne (closureCost T d)).choose
      have hvspec := (Finset.exists_mem_eq_sup (children T x) hne (closureCost T d)).choose_spec
      have hvstar_mem : vstar ∈ children T x := hvspec.1
      have hvstar_max : maxChildCost T d x = closureCost T d vstar := by
        unfold maxChildCost keptChildren; rw [ite_eq_left hhd]; exact hvspec.2
      have hsimp : ((children T x).erase vstar).biUnion (fun v =>
            if _ : heightMeasure T v < heightMeasure T x then closeVertex T d hd v else ∅) =
          ((children T x).erase vstar).biUnion (closeVertex T d hd) := by
        refine Finset.biUnion_congr rfl fun v hv => ?_
        have hlt := heightMeasure_child_lt T (Finset.mem_of_mem_erase hv)
        simp [hlt]
      rw [hsimp]
      have hih : ∀ v ∈ (children T x).erase vstar,
          v ∈ closeVertex T d hd v ∧
          (closeVertex T d hd v).card ≤ closureCost T d v ∧
          (∀ w ∈ closeVertex T d hd v, closureCost T d w ≤ closureCost T d v) ∧
          (∀ w ∈ closeVertex T d hd v ∩ highDeg T d,
            (children T w \ closeVertex T d hd v).card ≤ 1) := fun v hv =>
        ih (heightMeasure T v) (hx ▸ heightMeasure_child_lt T (Finset.mem_of_mem_erase hv)) v rfl
      have hK : keptChildren T d x = children T x := ite_eq_left hhd
      have hbeq : closureCost T d x =
          1 + ∑ v ∈ (children T x).erase vstar, closureCost T d v := by
        have h1 := closureCost_add_maxChildCost T d x
        rw [hK, hvstar_max, ← Finset.add_sum_erase _ _ hvstar_mem] at h1
        omega
      refine ⟨Finset.mem_insert_self x _, ?_, ?_, ?_⟩
      · calc (insert x (((children T x).erase vstar).biUnion (closeVertex T d hd))).card
            ≤ 1 + (((children T x).erase vstar).biUnion (closeVertex T d hd)).card :=
              (Finset.card_insert_le _ _).trans (by omega)
          _ ≤ 1 + ∑ v ∈ (children T x).erase vstar, (closeVertex T d hd v).card :=
              Nat.add_le_add_left Finset.card_biUnion_le 1
          _ ≤ 1 + ∑ v ∈ (children T x).erase vstar, closureCost T d v :=
              Nat.add_le_add_left (Finset.sum_le_sum fun v hv => (hih v hv).2.1) 1
          _ = closureCost T d x := hbeq.symm
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hmem
        · exact le_rfl
        · rcases Finset.mem_biUnion.mp hmem with ⟨v, hv, hwv⟩
          have h1 := (hih v hv).2.2.1 w hwv
          have h2 : closureCost T d v ≤ ∑ z ∈ (children T x).erase vstar, closureCost T d z :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
          omega
      · intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwc, hwhd⟩
        rcases Finset.mem_insert.mp hwc with rfl | hmem
        · have hsub : children T w \ insert w (((children T w).erase vstar).biUnion (closeVertex T d hd)) ⊆
              {vstar} := by
            intro v hv
            rcases Finset.mem_sdiff.mp hv with ⟨hvc, hvnot⟩
            rw [Finset.mem_singleton]
            by_contra hne
            apply hvnot
            refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, ?_, ?_⟩)
            · exact Finset.mem_erase.mpr ⟨hne, hvc⟩
            · exact (hih v (Finset.mem_erase.mpr ⟨hne, hvc⟩)).1
          exact (Finset.card_le_card hsub).trans (by simp)
        · rcases Finset.mem_biUnion.mp hmem with ⟨v, hv, hwv⟩
          have hsub : children T w \ insert x (((children T x).erase vstar).biUnion (closeVertex T d hd)) ⊆
              children T w \ closeVertex T d hd v := by
            refine Finset.sdiff_subset_sdiff Finset.Subset.rfl ?_
            intro z hz
            exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, hv, hz⟩)
          exact (Finset.card_le_card hsub).trans
            ((hih v hv).2.2.2 w (Finset.mem_inter.mpr ⟨hwv, hwhd⟩))
    · simp only [hhd, ↓reduceDIte]
      have hnot_hd : x ∉ highDeg T d := fun h => hhd (Finset.mem_filter.mp h).2
      refine ⟨Finset.mem_singleton_self x, ?_, ?_, ?_⟩
      · rw [closureCost_eq_one_of_not_highDeg T d hnot_hd]; simp
      · intro w hw; rw [Finset.mem_singleton.mp hw]
      · intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hwx, hwhd⟩
        exact (hnot_hd (Finset.mem_singleton.mp hwx ▸ hwhd)).elim

/-- Sum of distinct powers of two at most `B` is at most `2 * B`. -/
private lemma sum_two_pow_le_two_mul (s : Finset ℕ) (B : ℕ) (h : ∀ k ∈ s, 2 ^ k ≤ B) :
    ∑ k ∈ s, 2 ^ k ≤ 2 * B := by
  by_cases hne : s.Nonempty
  · let r := s.max' hne
    have hr : r ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.range (r + 1) := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s k hk))
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), 2 ^ k + 1 = 2 * 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, pow_succ]; omega
    calc ∑ k ∈ s, 2 ^ k
        ≤ ∑ k ∈ Finset.range (r + 1), 2 ^ k := Finset.sum_le_sum_of_subset hsub
      _ ≤ 2 * 2 ^ r := by have := hgeom r; omega
      _ ≤ 2 * B := Nat.mul_le_mul_left 2 (h r hr)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- **Rooted-Tree Heavy-Set Closure Stratification (§5.4, pp. 12–13):**
For any finite rooted tree `T` on `H = |V|` vertices, degree cutoff `d ≥ 2`, and aspect `a ≥ 1`,
setting `p = 10 * a + d + 1` and `t = p * 2^p`, there exist `j < t` and `Δ = 2^(j + p) > d`
such that `M = {u | b_u ≥ Δ}` satisfies:
1. `highDeg T Δ ⊆ M ⊆ highDeg T d`,
2. `a * Δ * |M| ≤ H`,
3. Every subset `Y ⊆ V` disjoint from `M` enlarges to `Y' ⊇ Y` disjoint from `M` with
   `|Y'| ≤ Δ * |Y|` such that every `u ∈ Y' ∩ highDeg T d` has at most one child outside `Y'`. -/
theorem rooted_tree_heavy_closure_stratification (T : RootedTree V) {d a : ℕ}
    (hd : 2 ≤ d) (ha : 1 ≤ a) :
    let p := 10 * a + d + 1
    let t := p * 2 ^ p
    ∃ (j : ℕ), j < t ∧
      let Δ := 2 ^ (j + p)
      let M := Finset.univ.filter fun u : V => Δ ≤ closureCost T d u
      d < Δ ∧
      highDeg T Δ ⊆ M ∧
      M ⊆ highDeg T d ∧
      a * Δ * M.card ≤ Fintype.card V ∧
      ∀ Y : Finset V, Disjoint Y M →
        ∃ Y' : Finset V,
          Y ⊆ Y' ∧
          Disjoint Y' M ∧
          Y'.card ≤ Δ * Y.card ∧
          ∀ u ∈ Y' ∩ highDeg T d, (children T u \ Y').card ≤ 1 := by
  let p := 10 * a + d + 1
  let t := p * 2 ^ p
  let H := Fintype.card V
  have hp_pos : 1 ≤ p := by omega
  have ht_pos : 1 ≤ t := Nat.mul_pos hp_pos (Nat.one_le_two_pow)
  have hsum_bound :
      ∑ j ∈ Finset.range t,
        p * 2 ^ (j + p) * (Finset.univ.filter fun u : V => 2 ^ (j + p) ≤ closureCost T d u).card ≤
      10 * t * H := by
    -- Key dichotomy: `b_u ≥ 2^(j+p) → m_u ≥ 2^j ∨ ∀ k ∈ [j, j+p), 2^(j+p) ≤ 2 * G_k(u)`.
    have hdich : ∀ (u : V) (j : ℕ), 2 ^ (j + p) ≤ closureCost T d u →
        2 ^ j ≤ maxChildCost T d u ∨
        ∀ k ∈ Finset.Ico j (j + p), 2 ^ (j + p) ≤ 2 * truncSurplus T d k u := by
      intro u j hbu
      by_cases hm : 2 ^ j ≤ maxChildCost T d u
      · exact Or.inl hm
      · right
        intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨hjk, hkp⟩
        have hlt_all : ∀ v ∈ keptChildren T d u, closureCost T d v ≤ 2 ^ k := by
          intro v hv
          have hv_le : closureCost T d v ≤ maxChildCost T d u :=
            Finset.le_sup (f := closureCost T d) hv
          have hpow_le : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjk
          omega
        have hsum_min : ∑ v ∈ keptChildren T d u, min (closureCost T d v) (2 ^ k) =
            ∑ v ∈ keptChildren T d u, closureCost T d v :=
          Finset.sum_congr rfl fun v hv => min_eq_left (hlt_all v hv)
        have h1 := truncSurplus_add_min T d k u
        rw [hsum_min] at h1
        have h2 := closureCost_add_maxChildCost T d u
        have hmin_le : min (closureCost T d u) (2 ^ k) ≤ 2 ^ k := min_le_right _ _
        have h2k : 2 * 2 ^ k ≤ 2 ^ (j + p) := by
          have : k + 1 ≤ j + p := by omega
          calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (j + p) := Nat.pow_le_pow_right (by norm_num) this
        omega
    -- Rewrite LHS as a sum over `u : V` and `j < t`.
    have hlhs :
        ∑ j ∈ Finset.range t,
          p * 2 ^ (j + p) *
            (Finset.univ.filter fun u : V => 2 ^ (j + p) ≤ closureCost T d u).card =
        ∑ u : V, ∑ j ∈ Finset.range t,
          if 2 ^ (j + p) ≤ closureCost T d u then p * 2 ^ (j + p) else 0 := by
      trans ∑ j ∈ Finset.range t, ∑ u : V,
          if 2 ^ (j + p) ≤ closureCost T d u then p * 2 ^ (j + p) else 0
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      · exact Finset.sum_comm
    rw [hlhs]
    have hper_u : ∀ u : V,
        ∑ j ∈ Finset.range t,
          (if 2 ^ (j + p) ≤ closureCost T d u then p * 2 ^ (j + p) else 0) ≤
        2 * t * maxChildCost T d u +
        4 * ∑ k ∈ Finset.range (t + p), truncSurplus T d k u := by
      intro u
      have hsplit_j : ∀ j ∈ Finset.range t,
          (if 2 ^ (j + p) ≤ closureCost T d u then p * 2 ^ (j + p) else 0) ≤
          (if 2 ^ j ≤ maxChildCost T d u then p * 2 ^ (j + p) else 0) +
          ∑ k ∈ Finset.Ico j (j + p),
            if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0 := by
        intro j _
        split_ifs with hbu hmu
        · exact Nat.le_add_right _ _
        · rcases hdich u j hbu with hm | hg
          · exact (hmu hm).elim
          · have hsum_eq : ∑ k ∈ Finset.Ico j (j + p),
                (if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0) =
                p * 2 ^ (j + p) := by
              calc ∑ k ∈ Finset.Ico j (j + p),
                    (if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0)
                  = ∑ _k ∈ Finset.Ico j (j + p), 2 ^ (j + p) :=
                    Finset.sum_congr rfl fun k hk => ite_eq_left (hg k hk)
                _ = p * 2 ^ (j + p) := by
                    rw [Finset.sum_const, Nat.card_Ico, show j + p - j = p by omega, smul_eq_mul]
            omega
        · exact Nat.zero_le _
        · exact Nat.zero_le _
      have hterm1 : ∑ j ∈ Finset.range t,
          (if 2 ^ j ≤ maxChildCost T d u then p * 2 ^ (j + p) else 0) ≤
          2 * t * maxChildCost T d u := by
        have hrew : ∑ j ∈ Finset.range t,
            (if 2 ^ j ≤ maxChildCost T d u then p * 2 ^ (j + p) else 0) =
            t * ∑ j ∈ (Finset.range t).filter (fun j => 2 ^ j ≤ maxChildCost T d u), 2 ^ j := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h
          · dsimp [t]; rw [pow_add]; ring
          · simp
        rw [hrew]
        have hs := sum_two_pow_le_two_mul
          ((Finset.range t).filter fun j => 2 ^ j ≤ maxChildCost T d u)
          (maxChildCost T d u)
          (fun j hj => (Finset.mem_filter.mp hj).2)
        calc t * ∑ j ∈ (Finset.range t).filter (fun j => 2 ^ j ≤ maxChildCost T d u), 2 ^ j
            ≤ t * (2 * maxChildCost T d u) := Nat.mul_le_mul_left t hs
          _ = 2 * t * maxChildCost T d u := by ring
      have hterm2 : ∑ j ∈ Finset.range t, ∑ k ∈ Finset.Ico j (j + p),
            (if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0) ≤
          4 * ∑ k ∈ Finset.range (t + p), truncSurplus T d k u := by
        have hswap : ∑ j ∈ Finset.range t, ∑ k ∈ Finset.Ico j (j + p),
              (if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0) ≤
            ∑ k ∈ Finset.range (t + p), ∑ j ∈ Finset.range t,
              (if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0) := by
          trans ∑ j ∈ Finset.range t, ∑ k ∈ Finset.range (t + p),
              (if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0)
          · refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum_of_subset fun k hk => ?_
            have hjt := Finset.mem_range.mp hj
            have hkp := (Finset.mem_Ico.mp hk).2
            exact Finset.mem_range.mpr (by omega)
          · rw [Finset.sum_comm]
        refine hswap.trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        let J := (Finset.range t).filter fun j => 2 ^ (j + p) ≤ 2 * truncSurplus T d k u
        have hrew : ∑ j ∈ Finset.range t,
            (if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0) =
            ∑ m ∈ J.image (· + p), 2 ^ m := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_filter]
        rw [hrew]
        have hs := sum_two_pow_le_two_mul (J.image (· + p)) (2 * truncSurplus T d k u)
          (fun m hm => by
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            exact (Finset.mem_filter.mp hj).2)
        linarith
      calc ∑ j ∈ Finset.range t,
            (if 2 ^ (j + p) ≤ closureCost T d u then p * 2 ^ (j + p) else 0)
          ≤ ∑ j ∈ Finset.range t,
              ((if 2 ^ j ≤ maxChildCost T d u then p * 2 ^ (j + p) else 0) +
                ∑ k ∈ Finset.Ico j (j + p),
                  if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0) :=
            Finset.sum_le_sum hsplit_j
        _ = (∑ j ∈ Finset.range t,
              if 2 ^ j ≤ maxChildCost T d u then p * 2 ^ (j + p) else 0) +
            (∑ j ∈ Finset.range t, ∑ k ∈ Finset.Ico j (j + p),
              if 2 ^ (j + p) ≤ 2 * truncSurplus T d k u then 2 ^ (j + p) else 0) :=
            Finset.sum_add_distrib
        _ ≤ 2 * t * maxChildCost T d u +
            4 * ∑ k ∈ Finset.range (t + p), truncSurplus T d k u :=
            Nat.add_le_add hterm1 hterm2
    have hsum_u := Finset.sum_le_sum (s := Finset.univ) fun u _ => hper_u u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_u
    have hm_le : ∑ u : V, maxChildCost T d u ≤ H := sum_maxChildCost_le T d
    have hg_le : ∑ u : V, ∑ k ∈ Finset.range (t + p), truncSurplus T d k u ≤ (t + p) * H := by
      rw [Finset.sum_comm]
      calc ∑ k ∈ Finset.range (t + p), ∑ u : V, truncSurplus T d k u
          ≤ ∑ _k ∈ Finset.range (t + p), H := Finset.sum_le_sum fun k _ => sum_truncSurplus_le T d k
        _ = (t + p) * H := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hp_le_t : p ≤ t := by
      dsimp [t]; exact Nat.le_mul_of_pos_right p (Nat.two_pow_pos p)
    calc ∑ u : V, ∑ j ∈ Finset.range t,
          (if 2 ^ (j + p) ≤ closureCost T d u then p * 2 ^ (j + p) else 0)
        ≤ 2 * t * H + 4 * ((t + p) * H) :=
          hsum_u.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hm_le) (Nat.mul_le_mul_left _ hg_le))
      _ ≤ 10 * t * H := by nlinarith
  -- Pigeonhole over `j < t`.
  have hex_j : ∃ j ∈ Finset.range t,
      p * 2 ^ (j + p) *
        (Finset.univ.filter fun u : V => 2 ^ (j + p) ≤ closureCost T d u).card ≤
      10 * H := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _j ∈ Finset.range t, 10 * H <
        ∑ j ∈ Finset.range t,
          p * 2 ^ (j + p) *
            (Finset.univ.filter fun u : V => 2 ^ (j + p) ≤ closureCost T d u).card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    linarith
  obtain ⟨j, hj, hjb⟩ := hex_j
  let Δ := 2 ^ (j + p)
  let M := Finset.univ.filter fun u : V => Δ ≤ closureCost T d u
  have hd_lt_Δ : d < Δ := by
    have h1 : p < 2 ^ p := Nat.lt_two_pow_self
    have h2 : 2 ^ p ≤ Δ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨j, Finset.mem_range.mp hj, hd_lt_Δ, ?_, ?_, ?_, ?_⟩
  · -- `highDeg T Δ ⊆ M`
    intro u hu
    have hdeg : Δ < treeDeg T u := (Finset.mem_filter.mp hu).2
    have hhd : d < treeDeg T u := lt_trans hd_lt_Δ hdeg
    have hch : Δ ≤ (children T u).card := by unfold treeDeg at hdeg; split_ifs at hdeg <;> omega
    have hK : keptChildren T d u = children T u := ite_eq_left hhd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact hch.trans (hK ▸ card_keptChildren_le_closureCost T d u)
  · -- `M ⊆ highDeg T d`
    intro u hu
    by_contra hnot
    have h1 := closureCost_eq_one_of_not_highDeg T d hnot
    have hge : Δ ≤ closureCost T d u := (Finset.mem_filter.mp hu).2
    omega
  · -- `a * Δ * M.card ≤ H`
    have h1 : 10 * (a * Δ * M.card) ≤ p * Δ * M.card := by
      have : 10 * a ≤ p := by omega
      have := Nat.mul_le_mul_right (Δ * M.card) this
      linarith
    have h2 : p * Δ * M.card ≤ 10 * H := hjb
    exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by norm_num)
  · -- Bounded-blowup one-child closure
    intro Y hYM
    let Y' : Finset V := Y.biUnion (closeVertex T d hd)
    refine ⟨Y', ?_, ?_, ?_, ?_⟩
    · intro u hu
      exact Finset.mem_biUnion.mpr ⟨u, hu, (closeVertex_spec T d hd u).1⟩
    · rw [Finset.disjoint_left]
      intro w hwY' hwM
      rcases Finset.mem_biUnion.mp hwY' with ⟨u, huY, hwu⟩
      have hu_lt : closureCost T d u < Δ := by
        have hnotM : u ∉ M := Finset.disjoint_left.mp hYM huY
        exact Nat.lt_of_not_ge (fun h => hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have hw_le := (closeVertex_spec T d hd u).2.2.1 w hwu
      have hw_ge : Δ ≤ closureCost T d w := (Finset.mem_filter.mp hwM).2
      omega
    · calc Y'.card
          ≤ ∑ u ∈ Y, (closeVertex T d hd u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ Y, closureCost T d u :=
            Finset.sum_le_sum fun u _ => (closeVertex_spec T d hd u).2.1
        _ ≤ ∑ _u ∈ Y, Δ := Finset.sum_le_sum fun u hu => by
            have hnotM : u ∉ M := Finset.disjoint_left.mp hYM hu
            exact le_of_lt (Nat.lt_of_not_ge
              (fun h => hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        _ = Δ * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwY', hwhd⟩
      rcases Finset.mem_biUnion.mp hwY' with ⟨u, _, hwu⟩
      have hsub : children T w \ Y' ⊆ children T w \ closeVertex T d hd u := by
        refine Finset.sdiff_subset_sdiff Finset.Subset.rfl ?_
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨u, ‹u ∈ Y›, hz⟩
      exact (Finset.card_le_card hsub).trans
        ((closeVertex_spec T d hd u).2.2.2 w (Finset.mem_inter.mpr ⟨hwu, hwhd⟩))

/-- **Release-Tolerance Corollary (§5.4, p. 13):**
For any rational tolerance `ω₁ > 0` and degree cutoff `d ≥ 2`, there exist `Δ > d`, `ω : ℚ > 0`,
and a heavy set `M` satisfying `U_Δ ⊆ M ⊆ U_d`, `1024 * Δ * ω ≤ ω₁`, `1049 * |M| ≤ ω * |V|`,
and the bounded-blowup one-child closure property. -/
theorem rooted_tree_heavy_closure_tolerance (T : RootedTree V) {d : ℕ} (hd : 2 ≤ d)
    {ω₁ : ℚ} (hω₁ : 0 < ω₁) :
    ∃ (Δ : ℕ) (ω : ℚ) (M : Finset V),
      d < Δ ∧ 0 < ω ∧
      highDeg T Δ ⊆ M ∧ M ⊆ highDeg T d ∧
      1024 * (Δ : ℚ) * ω ≤ ω₁ ∧
      1049 * (M.card : ℚ) ≤ ω * (Fintype.card V : ℚ) ∧
      ∀ Y : Finset V, Disjoint Y M →
        ∃ Y' : Finset V,
          Y ⊆ Y' ∧ Disjoint Y' M ∧ Y'.card ≤ Δ * Y.card ∧
          ∀ u ∈ Y' ∩ highDeg T d, (children T u \ Y').card ≤ 1 := by
  let v : ℚ := min 1 (ω₁ / 1024)
  have hv_pos : 0 < v := lt_min (by norm_num) (div_pos hω₁ (by norm_num))
  have hv_le : v ≤ ω₁ / 1024 := min_le_right _ _
  obtain ⟨a, ha_gt⟩ := exists_nat_gt (1049 / v)
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, Nat.cast_zero] at ha_gt
    exact not_lt_of_ge (div_nonneg (by norm_num) (le_of_lt hv_pos)) ha_gt
  obtain ⟨j, _, hd_lt, hUsub, hMsub, hscale, hclose⟩ :=
    rooted_tree_heavy_closure_stratification T hd ha_pos
  let Δ := 2 ^ (j + (10 * a + d + 1))
  let M := Finset.univ.filter fun u : V => Δ ≤ closureCost T d u
  have hΔ_pos : (0 : ℚ) < (Δ : ℚ) := by exact_mod_cast (show 0 < Δ by positivity)
  let ω : ℚ := v / (Δ : ℚ)
  refine ⟨Δ, ω, M, hd_lt, div_pos hv_pos hΔ_pos, hUsub, hMsub, ?_, ?_, hclose⟩
  · have hcancel : (Δ : ℚ) * ω = v := by dsimp [ω]; field_simp
    linarith
  · have h1 : (a : ℚ) * (Δ : ℚ) * (M.card : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hscale
    have h2 : (1049 : ℚ) ≤ v * (a : ℚ) := by
      have := (div_lt_iff₀ hv_pos).mp ha_gt
      linarith
    have h3 : 1049 * (M.card : ℚ) ≤ v * ((a : ℚ) * (M.card : ℚ)) := by
      have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg M.card)
      linarith
    have h4 : v * ((a : ℚ) * (M.card : ℚ)) ≤ v / (Δ : ℚ) * (Fintype.card V : ℚ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hΔ_pos]
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hv_pos)
      linarith
    exact h3.trans h4

end RootedTreeStratification

end DATG.Core.SpanningTreeFlows
