/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Core.StationaryQuadratic
import DATG.Core.CyclePacking
import DATG.Core.DirectedConnectivity
import Mathlib.Tactic

/-!
# DATG.Core.FeedbackArcDeficit — Feedback Arc Sets, Topological Orderings, Non-Edge Deficits, & Triangle-Free Bounds

Pure, maximum-generality engine for feedback arc sets, linear vertex orderings, non-edge deficits,
weighted triangle-free feedback-arc bounds, sharp half-bounds on bipartite and complete multipartite
digraphs, exact extremal blow-up witnesses, and bridges to `DATG.Core.StationaryQuadratic` and
`DATG.Core.CyclePacking`:

1. **Feedback Arc Set, Acyclicity, Topological Ordering, & Non-Edge Deficit API:**
   - Arc deletion `deleteArcs`, acyclicity `IsAcyclic` (bridged to both `DirectedConnectivity.IsDirCycle`,
     `CyclePacking.IsDirectedCycle`, reachability antisymmetry, and topological orderings).
   - Feedback arc sets `IsFeedbackArcSet`, backward/forward arc decompositions `backArcs` / `fwdArcs`,
     minimum cardinality `fasNum`, and minimum real-weighted feedback arc set `fasWeight` with exact
     min-back-arc equivalences (`fasNum_eq_min_backArcs`, `fasWeight_eq_min_backArcWeight`).
   - Unordered non-edge pairs `nonEdgePairs`, `nonEdgeCount`, and `nonEdgeWeight`, with exact factor-2
     bridges to ordered non-edge sums (`two_mul_nonEdgeCount`, `two_mul_nonEdgeWeight`).
   - Monotonicity, vertex-partition subadditivity (`fasWeight_partition_le`, `fasNum_partition_le`),
     source/sink peeling (`fasWeight_delete_source`, `fasWeight_delete_sink`, `fasNum_delete_source`,
     `fasNum_delete_sink`), and exact SCC additivity (`fasWeight_eq_sum_scc`, `fasNum_eq_sum_scc`).
2. **Triangle-Free Oriented Feedback-Arc Non-Edge Theorems (`QFree D 3`):**
   - **Arbitrary Vertex-Weighted Theorem (`qFree3_vertexWeighted_fas_le_nonEdgeWeight`):**
     For every finite `QFree D 3` digraph and every nonnegative vertex weight `w : V → ℝ`,
     `fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w`, with strict inequality
     (`qFree3_vertexWeighted_fas_lt_nonEdgeWeight`) whenever `w > 0` and `nonEdgeWeight D w > 0`.
   - **Classical Unweighted Theorem (`qFree3_fas_le_nonEdgeCount`, `qFree3_fas_lt_nonEdgeCount`):**
     Every finite `QFree D 3` digraph satisfies `fasNum D ≤ nonEdgeCount D`, with strict inequality
     `fasNum D < nonEdgeCount D` whenever `0 < nonEdgeCount D` (and `fasNum D = 0` on tournaments).
   - **Asymmetric Bilinear Extension (`qFree3_asymmetricWeighted_fas_le_orderedNonEdge`):**
     For any two nonnegative vertex weights `a b : V → ℝ`,
     `fasWeight D (fun u v => a u * b v) ≤ ∑ u, ∑ v, if NonEdge D u v then a u * b v else 0`.
3. **Sharp Half-Bounds (`2 * β ≤ γ`) & Exact Extremal Witnesses:**
   - **Weighted & Unweighted Bipartite Half-Bound** (`bipartite_vertexWeighted_two_mul_fas_le_nonEdgeWeight`,
     `bipartite_two_mul_fas_le_nonEdgeCount`): closed-form ordering proving `2 * β_w ≤ γ_w` for every
     oriented bipartite digraph and arbitrary nonnegative weights `w`.
   - **Complete Multipartite `QFree(3)` SCC Bipartiteness & Arbitrary-`k` Weighted Half-Bound**
     (`completeMultipartite_qFree3_scc_bipartite`,
     `completeMultipartite_qFree3_vertexWeighted_two_mul_fas_le_nonEdgeWeight`,
     `completeMultipartite_qFree3_two_mul_fas_le_nonEdgeCount`,
     `completeTripartite_qFree3_two_mul_fas_le_nonEdgeCount`).
   - **Exact Sharpness on `C_4` and Balanced Transitive Blow-Ups `C_4[T_k]`**
     (`dirCycle4_sharp_half`, `dirCycle4_vertexWeighted_exact`, `dirCycle4Blowup_fasNum`,
     `dirCycle4Blowup_nonEdgeCount`, `dirCycle4Blowup_sharp_half`).
4. **Bridges to `DATG.Core.StationaryQuadratic` & `DATG.Core.CyclePacking`:**
   - Stationary quadratic and exponent-2 non-edge SOS inequalities via feedback arc sets
     (`stationaryQuad_arc_minus_nonEdge_via_fas`, `stationaryQuad_halfBound_via_fas`,
     `exponent_two_nonedge_sos_via_fas`).
   - Arc-cycle packing duality (`tauFasStar_eq_nuArcCycStar`, `nuArcCycStar_le_fasNum`), arc-disjoint
     cycle lower bounds (`arcDisjoint_cycle_family_card_le_fasNum`), and vertex fractional cycle-packing
     bridges (`cyclePacking_tauFvsStar_le_fasNum`, `cyclePacking_nuStar_le_fasNum`,
     `qFree3_minOutDeg_le_fasNum_le_nonEdgeCount`).
-/

namespace DATG.Core.FeedbackArcDeficit

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.StationaryQuadratic
open DATG.Core.DirectedConnectivity

universe u

/-! ## Section 1: Feedback Arc Sets, Acyclicity, Topological Orderings, & Weighted Back-Arcs -/

section BasicAPI

variable {V : Type u}

/-- Delete a finite set of directed arcs `F ⊆ V × V` from `D`. -/
def deleteArcs (D : Digraph V) (F : Finset (V × V)) : Digraph V where
  adj u v := D.adj u v ∧ (u, v) ∉ F
  loopless v h := D.loopless v h.1

/-- Acyclicity of a digraph: no simple directed cycles. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ c : List V, ¬ IsDirCycle D c

/-- A finite set of arcs `F` is a feedback arc set of `D` if `D \ F` is acyclic. -/
def IsFeedbackArcSet (D : Digraph V) (F : Finset (V × V)) : Prop :=
  IsAcyclic (deleteArcs D F)

/-- Exact equivalence between `DirectedConnectivity.IsDirWalk` and `CyclePacking.IsWalk`. -/
lemma isDirWalk_iff_isWalk {D : Digraph V} :
    ∀ {p : List V}, IsDirWalk D p ↔ DATG.Core.CyclePacking.IsWalk D p
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: _ :: _ => and_congr_right fun _ => isDirWalk_iff_isWalk

/-- Exact equivalence between `DirectedConnectivity.IsDirCycle` and `CyclePacking.IsDirectedCycle`. -/
theorem isDirCycle_iff_isDirectedCycle {D : Digraph V} {c : List V} :
    IsDirCycle D c ↔ DATG.Core.CyclePacking.IsDirectedCycle D c := by
  unfold IsDirCycle DATG.Core.CyclePacking.IsDirectedCycle
  constructor
  · rintro ⟨hne, hnd, hw, hl⟩
    exact ⟨hne, hnd, isDirWalk_iff_isWalk.1 hw, hl⟩
  · rintro ⟨hne, hnd, hw, hl⟩
    exact ⟨hne, hnd, isDirWalk_iff_isWalk.2 hw, hl⟩

/-- Acyclicity expressed via `CyclePacking.IsDirectedCycle`. -/
theorem isAcyclic_iff_no_directedCycle {D : Digraph V} :
    IsAcyclic D ↔ ∀ c : List V, ¬ DATG.Core.CyclePacking.IsDirectedCycle D c := by
  simp only [IsAcyclic, isDirCycle_iff_isDirectedCycle]

/-- Acyclicity is equivalent to no arc having a return directed path (`u → v` implies `¬(v ⇝ u)`). -/
theorem isAcyclic_iff_no_return_reach {D : Digraph V} :
    IsAcyclic D ↔ ∀ u v : V, D.adj u v → ¬ D.Reaches v u := by
  constructor
  · intro hacyc u v huv hreach
    obtain ⟨c, hc, _, _⟩ := exists_dicycle_of_adj_reaches huv hreach
    exact hacyc c hc
  · intro hno c hc
    rcases hc with ⟨hne, _, hw, hlast⟩
    have hreach : D.Reaches (c.head hne) (c.getLast hne) :=
      isDirWalk_reaches_of_mem hne hw _ (List.getLast_mem hne)
    exact hno (c.getLast hne) (c.head hne) hlast hreach

/-- A directed walk of positive length `m` from `u` to `v` implies `D.Reaches u v`. -/
private lemma reaches_of_reachIn {D : Digraph V} :
    ∀ {m : ℕ} {u v : V}, ReachIn D m u v → D.Reaches u v
  | 0, _, _, h => by rw [ReachIn] at h; subst h; exact Relation.ReflTransGen.refl
  | m + 1, _, _, ⟨w, huw, hwm⟩ => Relation.ReflTransGen.head huw (reaches_of_reachIn hwm)

/-- Acyclicity is equivalent to having no closed directed walk of length `m ≥ 1`. -/
theorem isAcyclic_iff_no_hasCycleOfLen {D : Digraph V} :
    IsAcyclic D ↔ ∀ m : ℕ, 1 ≤ m → ¬ HasCycleOfLen D m := by
  rw [isAcyclic_iff_no_return_reach]
  constructor
  · intro hno m hm ⟨u, hcyc⟩
    cases m with
    | zero => omega
    | succ k =>
      rcases hcyc with ⟨v, huv, hvu⟩
      exact hno u v huv (reaches_of_reachIn hvu)
  · intro hno u v huv hreach
    have hex : ∃ k : ℕ, ReachIn D k v u := by
      clear huv hno
      induction hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, rfl⟩
      | @head a b hab _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, b, hab, hk⟩
    obtain ⟨k, hk⟩ := hex
    exact hno (k + 1) (Nat.succ_pos k) ⟨u, v, huv, hk⟩

/-- Subdigraphs of acyclic digraphs are acyclic. -/
lemma isAcyclic_mono {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂) (h₂ : IsAcyclic D₂) :
    IsAcyclic D₁ := by
  intro c ⟨hne, hnd, hw, hl⟩
  exact h₂ c ⟨hne, hnd, isDirWalk_mono hsub hw, hsub _ _ hl⟩

/-- Acyclicity is invariant under reversing all arcs (`D.op`). -/
lemma isAcyclic_op_iff {D : Digraph V} : IsAcyclic D.op ↔ IsAcyclic D := by
  have hop : ∀ (H : Digraph V), IsAcyclic H → IsAcyclic H.op := by
    intro H hH
    rw [isAcyclic_iff_no_return_reach] at hH ⊢
    intro u v huv hreach
    have hrev : ∀ a b : V, H.op.Reaches a b → H.Reaches b a := by
      intro a b hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head x y hxy _ ih => exact ih.trans (Relation.ReflTransGen.single hxy)
    exact hH v u huv (hrev v u hreach)
  exact ⟨fun h => hop D.op h, hop D⟩

/-- Acyclicity is preserved by induced subdigraphs. -/
lemma isAcyclic_induce {D : Digraph V} (h : IsAcyclic D) (W : Finset V) :
    IsAcyclic (D.induce W) := by
  rw [isAcyclic_iff_no_return_reach] at h ⊢
  intro u v huv hreach
  have hlift : ∀ a b : {x : V // x ∈ W}, (D.induce W).Reaches a b → D.Reaches a.1 b.1 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy _ ih => exact Relation.ReflTransGen.head hxy ih
  exact h u.1 v.1 huv (hlift v u hreach)

/-- Acyclicity is invariant under vertex equivalence `comap`. -/
lemma isAcyclic_comap_iff {W : Type*} {D : Digraph W} (e : V ≃ W) :
    IsAcyclic (D.comap e) ↔ IsAcyclic D := by
  rw [isAcyclic_iff_no_return_reach, isAcyclic_iff_no_return_reach]
  have hlift : ∀ a b : V, (D.comap e).Reaches a b → D.Reaches (e a) (e b) := by
    intro a b hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy _ ih => exact Relation.ReflTransGen.head hxy ih
  have hpull : ∀ a b : W, D.Reaches a b → (D.comap e).Reaches (e.symm a) (e.symm b) := by
    intro a b hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy _ ih =>
      have hxy' : (D.comap e).adj (e.symm x) (e.symm y) := by
        simpa [Digraph.comap] using hxy
      exact Relation.ReflTransGen.head hxy' ih
  constructor
  · intro h u v huv hreach
    have huv' : (D.comap e).adj (e.symm u) (e.symm v) := by simpa [Digraph.comap] using huv
    exact h (e.symm u) (e.symm v) huv' (hpull v u hreach)
  · intro h u v huv hreach
    exact h (e u) (e v) huv (hlift v u hreach)

/-- Any digraph with a strict order-increasing vertex map is acyclic. -/
lemma isAcyclic_of_strictOrder {α : Type*} [Preorder α] {D : Digraph V} (f : V → α)
    (hf : ∀ u v : V, D.adj u v → f u < f v) : IsAcyclic D := by
  rw [isAcyclic_iff_no_return_reach]
  intro u v huv hreach
  have hle : ∀ a b : V, D.Reaches a b → f a ≤ f b := by
    intro a b hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | @head x y hxy _ ih => exact (le_of_lt (hf x y hxy)).trans ih
  exact not_lt_of_ge (hle v u hreach) (hf u v huv)

/-- **Topological Ordering Characterization of Finite Acyclic Digraphs:**
A finite loopless digraph is acyclic iff there exists a linear ordering `σ : V ≃ Fin |V|` along
which every arc goes strictly forward. -/
theorem isAcyclic_iff_exists_topologicalOrder [Fintype V] (D : Digraph V) :
    IsAcyclic D ↔ ∃ σ : V ≃ Fin (Fintype.card V), ∀ u v : V, D.adj u v → (σ u).1 < (σ v).1 := by
  constructor
  · intro h
    exact exists_topological_order_of_acyclic (Fintype.card V) D rfl h
  · rintro ⟨σ, hσ⟩
    exact isAcyclic_of_strictOrder (fun v => (σ v).1) hσ

/-- `QFree` is preserved by `induce`. -/
lemma qFree_induce {D : Digraph V} {q : ℕ} (hQ : QFree D q) (W : Finset V) :
    QFree (D.induce W) q := by
  have hlift : ∀ {k : ℕ} {u v : {x : V // x ∈ W}},
      ReachIn (D.induce W) k u v → ReachIn D k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; rw [ReachIn] at h ⊢; exact congrArg Subtype.val h
    | succ k ih =>
      intro u v ⟨w, huw, hwk⟩
      exact ⟨w.1, huw, ih hwk⟩
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hQ m hm1 hmq ⟨v.1, hlift hcyc⟩

/-- `QFree` is preserved by `comap`. -/
lemma qFree_comap {W : Type*} {D : Digraph W} (e : V ≃ W) {q : ℕ} (hQ : QFree D q) :
    QFree (D.comap e) q := by
  have hlift : ∀ {k : ℕ} {u v : V}, ReachIn (D.comap e) k u v → ReachIn D k (e u) (e v) := by
    intro k
    induction k with
    | zero => intro u v h; rw [ReachIn] at h ⊢; exact congrArg e h
    | succ k ih =>
      intro u v ⟨w, huw, hwk⟩
      exact ⟨e w, huw, ih hwk⟩
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hQ m hm1 hmq ⟨e v, hlift hcyc⟩

/-- `QFree` is preserved by reversing all arcs (`D.op`). -/
lemma qFree_op {D : Digraph V} {q : ℕ} (hQ : QFree D q) : QFree D.op q := by
  have hrev : ∀ {k : ℕ} {u v : V}, ReachIn D.op k u v → ReachIn D k v u := by
    intro k
    induction k with
    | zero => intro u v h; rw [ReachIn] at h ⊢; exact h.symm
    | succ k ih =>
      intro u v ⟨w, huw, hwk⟩
      have h1 : ReachIn D k v w := ih hwk
      have h2 : ReachIn D 1 w u := ⟨u, huw, rfl⟩
      exact reachIn_trans h1 h2
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hQ m hm1 hmq ⟨v, hrev hcyc⟩

section FiniteFAS

variable [Fintype V] [DecidableEq V]

/-- Backward arcs of `D` with respect to a linear vertex ordering `σ : V ≃ Fin |V|`. -/
noncomputable def backArcs (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) : Finset (V × V) :=
  Finset.univ.filter fun e => D.adj e.1 e.2 ∧ (σ e.2).1 < (σ e.1).1

/-- Forward arcs of `D` with respect to a linear vertex ordering `σ : V ≃ Fin |V|`. -/
noncomputable def fwdArcs (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) : Finset (V × V) :=
  Finset.univ.filter fun e => D.adj e.1 e.2 ∧ (σ e.1).1 < (σ e.2).1

omit [DecidableEq V] in
@[simp]
lemma mem_backArcs {D : Digraph V} {σ : V ≃ Fin (Fintype.card V)} {e : V × V} :
    e ∈ backArcs D σ ↔ D.adj e.1 e.2 ∧ (σ e.2).1 < (σ e.1).1 := by
  simp [backArcs]

omit [DecidableEq V] in
@[simp]
lemma mem_fwdArcs {D : Digraph V} {σ : V ≃ Fin (Fintype.card V)} {e : V × V} :
    e ∈ fwdArcs D σ ↔ D.adj e.1 e.2 ∧ (σ e.1).1 < (σ e.2).1 := by
  simp [fwdArcs]

omit [DecidableEq V] in
lemma backArcs_subset_arcSet (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) :
    backArcs D σ ⊆ arcSet D := by
  intro e he
  exact mem_arcSet.2 (mem_backArcs.1 he).1

omit [DecidableEq V] in
lemma fwdArcs_subset_arcSet (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) :
    fwdArcs D σ ⊆ arcSet D := by
  intro e he
  exact mem_arcSet.2 (mem_fwdArcs.1 he).1

/-- Every linear ordering partitions `arcSet D` disjointly into `fwdArcs D σ` and `backArcs D σ`. -/
lemma arcSet_eq_fwdArcs_union_backArcs (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) :
    Disjoint (fwdArcs D σ) (backArcs D σ) ∧ fwdArcs D σ ∪ backArcs D σ = arcSet D := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e hf hb
    have h1 := (mem_fwdArcs.1 hf).2
    have h2 := (mem_backArcs.1 hb).2
    omega
  · ext ⟨u, v⟩
    simp only [Finset.mem_union, mem_fwdArcs, mem_backArcs, mem_arcSet]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro huv
      have hne : u ≠ v := fun heq => D.loopless u (heq ▸ huv)
      have hne' : (σ u).1 ≠ (σ v).1 := fun h => hne (σ.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨huv, hlt⟩
      · exact Or.inr ⟨huv, hgt⟩

omit [DecidableEq V] in
/-- Deleting `arcSet D` leaves an acyclic digraph, so `arcSet D` is always a feedback arc set. -/
lemma isFeedbackArcSet_arcSet (D : Digraph V) : IsFeedbackArcSet D (arcSet D) := by
  rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
  intro u v huv _
  exact huv.2 (mem_arcSet.2 huv.1)

omit [Fintype V] [DecidableEq V] in
/-- Monotonicity of feedback arc sets under supersets. -/
lemma isFeedbackArcSet_mono {D : Digraph V} {F₁ F₂ : Finset (V × V)}
    (hsub : F₁ ⊆ F₂) (hF₁ : IsFeedbackArcSet D F₁) : IsFeedbackArcSet D F₂ :=
  isAcyclic_mono (D₁ := deleteArcs D F₂) (D₂ := deleteArcs D F₁)
    (fun _ _ h => ⟨h.1, fun hmem => h.2 (hsub hmem)⟩) hF₁

/-- Intersecting a feedback arc set with `arcSet D` preserves the feedback-arc-set property. -/
lemma isFeedbackArcSet_inter_arcSet {D : Digraph V} {F : Finset (V × V)} :
    IsFeedbackArcSet D (F ∩ arcSet D) ↔ IsFeedbackArcSet D F := by
  have heq : deleteArcs D (F ∩ arcSet D) = deleteArcs D F := by
    ext u v
    simp only [deleteArcs, Finset.mem_inter, mem_arcSet, not_and]
    tauto
  simp [IsFeedbackArcSet, heq]

omit [Fintype V] [DecidableEq V] in
/-- Feedback arc sets are inherited by subdigraphs. -/
lemma isFeedbackArcSet_of_subdigraph {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂)
    {F : Finset (V × V)} (hF : IsFeedbackArcSet D₂ F) : IsFeedbackArcSet D₁ F :=
  isAcyclic_mono (D₁ := deleteArcs D₁ F) (D₂ := deleteArcs D₂ F)
    (fun u v h => ⟨hsub u v h.1, h.2⟩) hF

omit [DecidableEq V] in
/-- For every linear ordering `σ`, `backArcs D σ` is a feedback arc set of `D`. -/
theorem isFeedbackArcSet_backArcs (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) :
    IsFeedbackArcSet D (backArcs D σ) := by
  refine isAcyclic_of_strictOrder (fun v => (σ v).1) fun u v huv => ?_
  have hadj : D.adj u v := huv.1
  have hnot : ¬ (D.adj u v ∧ (σ v).1 < (σ u).1) := by simpa [mem_backArcs] using huv.2
  have hnot_lt : ¬ (σ v).1 < (σ u).1 := fun h => hnot ⟨hadj, h⟩
  have hne : u ≠ v := fun heq => D.loopless u (heq ▸ hadj)
  have hne' : (σ u).1 ≠ (σ v).1 := fun h => hne (σ.injective (Fin.ext h))
  omega

/-- Every feedback arc set `F` contains `backArcs D σ` for some linear vertex ordering `σ`. -/
theorem exists_ordering_backArcs_subset {D : Digraph V} {F : Finset (V × V)}
    (hF : IsFeedbackArcSet D F) :
    ∃ σ : V ≃ Fin (Fintype.card V), backArcs D σ ⊆ F := by
  obtain ⟨σ, hσ⟩ := (isAcyclic_iff_exists_topologicalOrder (deleteArcs D F)).1 hF
  refine ⟨σ, fun e he => ?_⟩
  rcases mem_backArcs.1 he with ⟨hadj, hlt⟩
  by_contra hnot
  have hfwd := hσ e.1 e.2 ⟨hadj, hnot⟩
  omega

/-- Minimum cardinality `β(D)` of a feedback arc set of `D`. -/
noncomputable def fasNum (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ F.card = k}

omit [DecidableEq V] in
/-- Attainment of `fasNum D` by a minimum-cardinality feedback arc set. -/
lemma exists_isFeedbackArcSet_card_eq_fasNum (D : Digraph V) :
    ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ F.card = fasNum D := by
  have hne : {k : ℕ | ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ F.card = k}.Nonempty :=
    ⟨(arcSet D).card, arcSet D, isFeedbackArcSet_arcSet D, rfl⟩
  exact Nat.sInf_mem hne

omit [Fintype V] [DecidableEq V] in
lemma fasNum_le_of_isFeedbackArcSet {D : Digraph V} {F : Finset (V × V)}
    (hF : IsFeedbackArcSet D F) : fasNum D ≤ F.card :=
  Nat.sInf_le ⟨F, hF, rfl⟩

omit [DecidableEq V] in
lemma fasNum_le_backArcs_card (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) :
    fasNum D ≤ (backArcs D σ).card :=
  fasNum_le_of_isFeedbackArcSet (isFeedbackArcSet_backArcs D σ)

/-- **Exact Min-Back-Arc Characterization of `fasNum`:**
The minimum feedback arc set size equals the minimum number of backward arcs over all linear
vertex orderings `σ : V ≃ Fin |V|`, and is attained by some ordering. -/
theorem fasNum_eq_min_backArcs (D : Digraph V) :
    fasNum D = sInf {k : ℕ | ∃ σ : V ≃ Fin (Fintype.card V), (backArcs D σ).card = k} ∧
    ∃ σ : V ≃ Fin (Fintype.card V), (backArcs D σ).card = fasNum D := by
  obtain ⟨F, hF, hFcard⟩ := exists_isFeedbackArcSet_card_eq_fasNum D
  obtain ⟨σ₀, hσ₀⟩ := exists_ordering_backArcs_subset hF
  have hle : (backArcs D σ₀).card ≤ fasNum D := hFcard ▸ Finset.card_le_card hσ₀
  have hge : fasNum D ≤ (backArcs D σ₀).card := fasNum_le_backArcs_card D σ₀
  have heq : (backArcs D σ₀).card = fasNum D := le_antisymm hle hge
  refine ⟨le_antisymm ?_ ?_, ⟨σ₀, heq⟩⟩
  · exact le_csInf ⟨(backArcs D σ₀).card, σ₀, rfl⟩ (by
      rintro k ⟨σ, rfl⟩
      exact fasNum_le_backArcs_card D σ)
  · exact Nat.sInf_le ⟨σ₀, heq⟩

omit [DecidableEq V] in
lemma fasNum_eq_zero_iff_isAcyclic (D : Digraph V) :
    fasNum D = 0 ↔ IsAcyclic D := by
  constructor
  · intro h0
    obtain ⟨F, hF, hFcard⟩ := exists_isFeedbackArcSet_card_eq_fasNum D
    rw [h0, Finset.card_eq_zero] at hFcard
    subst hFcard
    have heq : deleteArcs D ∅ = D := by ext u v; simp [deleteArcs]
    rwa [IsFeedbackArcSet, heq] at hF
  · intro hacyc
    have h0 : IsFeedbackArcSet D ∅ := by
      have heq : deleteArcs D ∅ = D := by ext u v; simp [deleteArcs]
      rwa [IsFeedbackArcSet, heq]
    exact Nat.eq_zero_of_le_zero (by simpa using fasNum_le_of_isFeedbackArcSet h0)

omit [DecidableEq V] in
lemma fasNum_mono_subdigraph {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂) :
    fasNum D₁ ≤ fasNum D₂ := by
  obtain ⟨F, hF, hFcard⟩ := exists_isFeedbackArcSet_card_eq_fasNum D₂
  exact hFcard ▸ fasNum_le_of_isFeedbackArcSet (isFeedbackArcSet_of_subdigraph hsub hF)

/-- Sum of arc weights `c : V → V → ℝ` over an arc finset `F`. -/
def arcWeightSum (F : Finset (V × V)) (c : V → V → ℝ) : ℝ :=
  ∑ e ∈ F, c e.1 e.2

/-- Total weight of backward arcs under a linear ordering `σ`. -/
noncomputable def backArcWeight (D : Digraph V) (σ : V ≃ Fin (Fintype.card V))
    (c : V → V → ℝ) : ℝ :=
  arcWeightSum (backArcs D σ) c

/-- Total weight of forward arcs under a linear ordering `σ`. -/
noncomputable def fwdArcWeight (D : Digraph V) (σ : V ≃ Fin (Fintype.card V))
    (c : V → V → ℝ) : ℝ :=
  arcWeightSum (fwdArcs D σ) c

/-- Minimum real-weighted feedback arc set value `β_c(D)`. -/
noncomputable def fasWeight (D : Digraph V) (c : V → V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ r = arcWeightSum F c}

omit [DecidableEq V] in
/-- Attainment of `fasWeight D c` by an optimal feedback arc set. -/
lemma exists_isFeedbackArcSet_weight_eq_fasWeight (D : Digraph V) (c : V → V → ℝ) :
    ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ arcWeightSum F c = fasWeight D c := by
  let S : Finset (Finset (V × V)) := Finset.univ.filter (IsFeedbackArcSet D)
  have hSne : S.Nonempty := ⟨arcSet D, Finset.mem_filter.2 ⟨Finset.mem_univ _, isFeedbackArcSet_arcSet D⟩⟩
  obtain ⟨F₀, hF₀_mem, hF₀_min⟩ := S.exists_min_image (fun F => arcWeightSum F c) hSne
  have hF₀ : IsFeedbackArcSet D F₀ := (Finset.mem_filter.1 hF₀_mem).2
  have hset_ne : {r : ℝ | ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ r = arcWeightSum F c}.Nonempty :=
    ⟨arcWeightSum F₀ c, F₀, hF₀, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ F : Finset (V × V), IsFeedbackArcSet D F ∧ r = arcWeightSum F c} := by
    refine ⟨arcWeightSum F₀ c, ?_⟩
    rintro r ⟨F, hF, rfl⟩
    exact hF₀_min F (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)
  have heq : fasWeight D c = arcWeightSum F₀ c := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨F₀, hF₀, rfl⟩
    · exact le_csInf hset_ne fun r ⟨F, hF, hr⟩ => hr ▸ hF₀_min F (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)
  exact ⟨F₀, hF₀, heq.symm⟩

omit [DecidableEq V] in
lemma fasWeight_le_of_isFeedbackArcSet {D : Digraph V} {c : V → V → ℝ}
    {F : Finset (V × V)} (hF : IsFeedbackArcSet D F) :
    fasWeight D c ≤ arcWeightSum F c := by
  obtain ⟨F₀, hF₀, hF₀eq⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D c
  rw [← hF₀eq]
  have hbdd : BddBelow {r : ℝ | ∃ G : Finset (V × V), IsFeedbackArcSet D G ∧ r = arcWeightSum G c} := by
    refine ⟨fasWeight D c, ?_⟩
    rintro r ⟨G, hG, rfl⟩
    have hfin : ({r : ℝ | ∃ H : Finset (V × V), IsFeedbackArcSet D H ∧ r = arcWeightSum H c}).Finite := by
      refine Set.Finite.subset ((Set.finite_univ (α := Finset (V × V))).image (fun H => arcWeightSum H c)) ?_
      rintro x ⟨H, _, rfl⟩
      exact ⟨H, Set.mem_univ H, rfl⟩
    exact csInf_le hfin.bddBelow ⟨G, hG, rfl⟩
  rw [hF₀eq]
  exact csInf_le hbdd ⟨F, hF, rfl⟩

omit [DecidableEq V] in
lemma fasWeight_le_backArcWeight (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) (c : V → V → ℝ) :
    fasWeight D c ≤ backArcWeight D σ c :=
  fasWeight_le_of_isFeedbackArcSet (isFeedbackArcSet_backArcs D σ)

omit [DecidableEq V] in
lemma fasWeight_nonneg {D : Digraph V} {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v) :
    0 ≤ fasWeight D c := by
  obtain ⟨F, _, hF⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D c
  rw [← hF]
  exact Finset.sum_nonneg fun e _ => hc e.1 e.2

/-- **Exact Min-Back-Arc Characterization of `fasWeight`:**
For every nonnegative arc weight `c ≥ 0`, `fasWeight D c` equals the minimum backward-arc weight
over all linear vertex orderings `σ : V ≃ Fin |V|`, and is attained by some ordering. -/
theorem fasWeight_eq_min_backArcWeight {D : Digraph V} {c : V → V → ℝ}
    (hc : ∀ u v : V, 0 ≤ c u v) :
    fasWeight D c = sInf {r : ℝ | ∃ σ : V ≃ Fin (Fintype.card V), r = backArcWeight D σ c} ∧
    ∃ σ : V ≃ Fin (Fintype.card V), backArcWeight D σ c = fasWeight D c := by
  obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D c
  obtain ⟨σ₀, hσ₀⟩ := exists_ordering_backArcs_subset hF
  have hle : backArcWeight D σ₀ c ≤ fasWeight D c := by
    rw [← hFw]
    exact Finset.sum_le_sum_of_subset_of_nonneg hσ₀ fun e _ _ => hc e.1 e.2
  have hge : fasWeight D c ≤ backArcWeight D σ₀ c := fasWeight_le_backArcWeight D σ₀ c
  have heq : backArcWeight D σ₀ c = fasWeight D c := le_antisymm hle hge
  have hne : {r : ℝ | ∃ σ : V ≃ Fin (Fintype.card V), r = backArcWeight D σ c}.Nonempty :=
    ⟨backArcWeight D σ₀ c, σ₀, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ σ : V ≃ Fin (Fintype.card V), r = backArcWeight D σ c} := by
    refine ⟨fasWeight D c, ?_⟩
    rintro r ⟨σ, rfl⟩
    exact fasWeight_le_backArcWeight D σ c
  refine ⟨le_antisymm ?_ ?_, ⟨σ₀, heq⟩⟩
  · exact le_csInf hne fun r ⟨σ, hr⟩ => hr ▸ fasWeight_le_backArcWeight D σ c
  · exact csInf_le hbdd ⟨σ₀, heq.symm⟩

omit [DecidableEq V] in
/-- Unit-weight specialization: `fasWeight D (fun _ _ => 1) = (fasNum D : ℝ)`. -/
theorem fasWeight_ones_eq_fasNum (D : Digraph V) :
    fasWeight D (fun _ _ => (1 : ℝ)) = (fasNum D : ℝ) := by
  apply le_antisymm
  · obtain ⟨F, hF, hFc⟩ := exists_isFeedbackArcSet_card_eq_fasNum D
    have hle := fasWeight_le_of_isFeedbackArcSet (c := fun _ _ => (1 : ℝ)) hF
    simpa [arcWeightSum, hFc] using hle
  · obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D (fun _ _ => (1 : ℝ))
    have hle : fasNum D ≤ F.card := fasNum_le_of_isFeedbackArcSet hF
    have hcard : arcWeightSum F (fun _ _ => (1 : ℝ)) = (F.card : ℝ) := by simp [arcWeightSum]
    rw [← hFw, hcard]
    exact_mod_cast hle

omit [DecidableEq V] in
lemma fasWeight_mono_subdigraph {D₁ D₂ : Digraph V} (hsub : Subdigraph D₁ D₂) (c : V → V → ℝ) :
    fasWeight D₁ c ≤ fasWeight D₂ c := by
  obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D₂ c
  rw [← hFw]
  exact fasWeight_le_of_isFeedbackArcSet (isFeedbackArcSet_of_subdigraph hsub hF)

/-- Transport of `fasWeight` along a vertex equivalence `e : V ≃ W`. -/
theorem fasWeight_comap {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W) (e : V ≃ W)
    {c : W → W → ℝ} (hc : ∀ u v : W, 0 ≤ c u v) :
    fasWeight (D.comap e) (fun u v => c (e u) (e v)) = fasWeight D c := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  let hcast : Fin (Fintype.card V) ≃ Fin (Fintype.card W) := finCongr hcard
  have hcast_val : ∀ k : Fin (Fintype.card V), (hcast k).1 = k.1 := fun k => rfl
  have hback : ∀ (σ : V ≃ Fin (Fintype.card V)),
      backArcWeight (D.comap e) σ (fun u v => c (e u) (e v)) =
        backArcWeight D (e.symm.trans (σ.trans hcast)) c := by
    intro σ
    unfold backArcWeight arcWeightSum
    refine Finset.sum_nbij (fun p => (e p.1, e p.2)) ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rcases mem_backArcs.1 hp with ⟨hadj, hlt⟩
      refine mem_backArcs.2 ⟨hadj, ?_⟩
      simpa [hcast_val] using hlt
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (e.injective heq.1) (e.injective heq.2)
    · intro ⟨x, y⟩ hxy
      rcases mem_backArcs.1 hxy with ⟨hadj, hlt⟩
      refine ⟨(e.symm x, e.symm y), ?_, by simp⟩
      refine mem_backArcs.2 ⟨by simpa [Digraph.comap] using hadj, ?_⟩
      simpa [hcast_val] using hlt
    · intro ⟨u, v⟩ _
      rfl
  apply le_antisymm
  · obtain ⟨τ, hτ⟩ := (fasWeight_eq_min_backArcWeight (D := D) hc).2
    let σ : V ≃ Fin (Fintype.card V) := e.trans (τ.trans hcast.symm)
    have hcomp : e.symm.trans (σ.trans hcast) = τ := by
      ext w; simp [σ]
    calc fasWeight (D.comap e) (fun u v => c (e u) (e v))
        ≤ backArcWeight (D.comap e) σ (fun u v => c (e u) (e v)) := fasWeight_le_backArcWeight _ _ _
      _ = backArcWeight D τ c := by rw [hback σ, hcomp]
      _ = fasWeight D c := hτ
  · obtain ⟨σ, hσ⟩ := (fasWeight_eq_min_backArcWeight (D := D.comap e)
      (fun u v => hc (e u) (e v))).2
    calc fasWeight D c
        ≤ backArcWeight D (e.symm.trans (σ.trans hcast)) c := fasWeight_le_backArcWeight _ _ _
      _ = backArcWeight (D.comap e) σ (fun u v => c (e u) (e v)) := (hback σ).symm
      _ = fasWeight (D.comap e) (fun u v => c (e u) (e v)) := hσ

/-- Transport of `fasNum` along a vertex equivalence `e : V ≃ W`. -/
theorem fasNum_comap {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W) (e : V ≃ W) :
    fasNum (D.comap e) = fasNum D := by
  have h := fasWeight_comap D e (c := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  rw [fasWeight_ones_eq_fasNum, fasWeight_ones_eq_fasNum] at h
  exact_mod_cast h

/-- Reversing all arcs preserves `fasWeight` (transposing arc weights `c`). -/
theorem fasWeight_op (D : Digraph V) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v) :
    fasWeight D.op (fun u v => c v u) = fasWeight D c := by
  have hback : ∀ (σ : V ≃ Fin (Fintype.card V)),
      backArcWeight D.op (σ.trans Fin.revPerm) (fun u v => c v u) = backArcWeight D σ c := by
    intro σ
    unfold backArcWeight arcWeightSum
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rcases mem_backArcs.1 hp with ⟨hadj, hlt⟩
      refine mem_backArcs.2 ⟨hadj, ?_⟩
      simp only [Prod.swap_prod_mk, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at hlt ⊢
      have hu := (σ u).2
      have hv := (σ v).2
      omega
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
      exact Prod.swap_injective heq
    · intro ⟨x, y⟩ hxy
      rcases mem_backArcs.1 hxy with ⟨hadj, hlt⟩
      refine ⟨(y, x), ?_, rfl⟩
      refine mem_backArcs.2 ⟨hadj, ?_⟩
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev] at hlt ⊢
      have hx := (σ x).2
      have hy := (σ y).2
      omega
    · intro ⟨u, v⟩ _
      rfl
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := (fasWeight_eq_min_backArcWeight (D := D) hc).2
    calc fasWeight D.op (fun u v => c v u)
        ≤ backArcWeight D.op (σ.trans Fin.revPerm) (fun u v => c v u) :=
          fasWeight_le_backArcWeight _ _ _
      _ = backArcWeight D σ c := hback σ
      _ = fasWeight D c := hσ
  · obtain ⟨τ, hτ⟩ := (fasWeight_eq_min_backArcWeight (D := D.op) (fun u v => hc v u)).2
    let σ := τ.trans Fin.revPerm
    have hinv : σ.trans Fin.revPerm = τ := by
      ext v
      simp [σ]
    calc fasWeight D c
        ≤ backArcWeight D σ c := fasWeight_le_backArcWeight _ _ _
      _ = backArcWeight D.op τ (fun u v => c v u) := by rw [← hback σ, hinv]
      _ = fasWeight D.op (fun u v => c v u) := hτ

/-- Reversing all arcs preserves `fasNum`. -/
theorem fasNum_op (D : Digraph V) : fasNum D.op = fasNum D := by
  have h := fasWeight_op D (c := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  rw [fasWeight_ones_eq_fasNum, fasWeight_ones_eq_fasNum] at h
  exact_mod_cast h

end FiniteFAS

end BasicAPI

/-! ## Section 2: Non-Edge Pairs, Weights, & Structural Decomposition Laws -/

section NonEdgesAndDecompositions

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Ordered non-edges `{(u, v) ∈ V × V | NonEdge D u v}`. -/
noncomputable def orderedNonEdges (D : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun e => NonEdge D e.1 e.2

/-- Unordered non-edge pairs `{{u, v} | u ≠ v ∧ ¬ D.adj u v ∧ ¬ D.adj v u}` represented via `Sym2 V`. -/
noncomputable def nonEdgePairs (D : Digraph V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e =>
    Sym2.lift ⟨fun u v => NonEdge D u v, fun _ _ => propext nonEdge_symm⟩ e

/-- Number `γ(D)` of unordered distinct non-adjacent vertex pairs. -/
noncomputable def nonEdgeCount (D : Digraph V) : ℕ :=
  (nonEdgePairs D).card

/-- Vertex-weighted non-edge sum `γ_w(D) = ∑_{{u, v} nonedge} w(u) * w(v)`. -/
noncomputable def nonEdgeWeight (D : Digraph V) (w : V → ℝ) : ℝ :=
  ∑ e ∈ nonEdgePairs D, Sym2.lift ⟨fun u v => w u * w v, fun u v => mul_comm (w u) (w v)⟩ e

omit [DecidableEq V] in
@[simp]
lemma mem_orderedNonEdges {D : Digraph V} {e : V × V} :
    e ∈ orderedNonEdges D ↔ NonEdge D e.1 e.2 := by
  simp [orderedNonEdges]

omit [DecidableEq V] in
@[simp]
lemma mem_nonEdgePairs_mk {D : Digraph V} {u v : V} :
    s(u, v) ∈ nonEdgePairs D ↔ NonEdge D u v := by
  simp [nonEdgePairs]

/-- Exact factor-2 identity relating unordered `nonEdgeWeight` to the double sum over ordered pairs. -/
theorem two_mul_nonEdgeWeight (D : Digraph V) (w : V → ℝ) :
    2 * nonEdgeWeight D w = ∑ u : V, ∑ v : V, if NonEdge D u v then w u * w v else 0 := by
  have h1 : ∑ u : V, ∑ v : V, (if NonEdge D u v then w u * w v else 0) =
      ∑ p ∈ orderedNonEdges D, w p.1 * w p.2 := by
    rw [← Finset.sum_product']
    have hfilt : orderedNonEdges D = (Finset.univ ×ˢ Finset.univ).filter fun p => NonEdge D p.1 p.2 := by
      ext ⟨u, v⟩; simp [orderedNonEdges]
    rw [hfilt, Finset.sum_filter]
  rw [h1, nonEdgeWeight, Finset.mul_sum]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))
    (t := nonEdgePairs D) (fun p hp => mem_nonEdgePairs_mk.2 (mem_orderedNonEdges.1 hp))]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have huv : NonEdge D u v := mem_nonEdgePairs_mk.1 he
    have hne : u ≠ v := huv.1
    have hfib : (orderedNonEdges D).filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_orderedNonEdges, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
      constructor
      · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨nonEdge_symm.1 huv, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; exact hne (Prod.mk.inj h).1)]
    simp only [Sym2.lift_mk]
    ring

omit [DecidableEq V] in
/-- Unit-weight specialization: `nonEdgeWeight D (fun _ => 1) = (nonEdgeCount D : ℝ)`. -/
lemma nonEdgeWeight_ones (D : Digraph V) :
    nonEdgeWeight D (fun _ => (1 : ℝ)) = (nonEdgeCount D : ℝ) := by
  unfold nonEdgeWeight nonEdgeCount
  have hterm : ∀ e ∈ nonEdgePairs D,
      Sym2.lift ⟨fun _ _ : V => (1 : ℝ) * 1, fun _ _ => mul_comm 1 1⟩ e = (1 : ℝ) := by
    intro e _
    induction e using Sym2.ind with
    | _ u v => simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact factor-2 identity `2 * nonEdgeCount D = (orderedNonEdges D).card`. -/
theorem two_mul_nonEdgeCount (D : Digraph V) :
    2 * nonEdgeCount D = (orderedNonEdges D).card := by
  have h := two_mul_nonEdgeWeight D (fun _ => (1 : ℝ))
  rw [nonEdgeWeight_ones] at h
  have h2 : ∑ u : V, ∑ v : V, (if NonEdge D u v then (1 : ℝ) * 1 else 0) =
      ((orderedNonEdges D).card : ℝ) := by
    rw [← Finset.sum_product']
    have hfilt : orderedNonEdges D = (Finset.univ ×ˢ Finset.univ).filter fun p => NonEdge D p.1 p.2 := by
      ext ⟨u, v⟩; simp [orderedNonEdges]
    rw [← Finset.sum_filter, ← hfilt]
    simp [Finset.sum_const]
  rw [h2] at h
  exact_mod_cast h

lemma nonEdgeWeight_nonneg (D : Digraph V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    0 ≤ nonEdgeWeight D w := by
  have h := two_mul_nonEdgeWeight D w
  have hnn : 0 ≤ ∑ u : V, ∑ v : V, if NonEdge D u v then w u * w v else 0 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
      split_ifs
      · exact mul_nonneg (hw u) (hw v)
      · exact le_rfl
  linarith

lemma nonEdgeCount_eq_zero_iff_no_nonEdge (D : Digraph V) :
    nonEdgeCount D = 0 ↔ ∀ u v : V, ¬ NonEdge D u v := by
  have h := two_mul_nonEdgeCount D
  constructor
  · intro h0 u v huv
    have hcard : (orderedNonEdges D).card = 0 := by omega
    have hmem : (u, v) ∈ orderedNonEdges D := mem_orderedNonEdges.2 huv
    have hpos : 0 < (orderedNonEdges D).card := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  · intro hno
    have hemp : orderedNonEdges D = ∅ := by
      ext ⟨u, v⟩
      simp [orderedNonEdges, hno u v]
    rw [hemp, Finset.card_empty] at h
    omega

lemma nonEdgeCount_eq_zero_iff_isTournament {D : Digraph V} (hOr : IsOriented D) :
    nonEdgeCount D = 0 ↔ IsTournament D := by
  rw [nonEdgeCount_eq_zero_iff_no_nonEdge]
  constructor
  · intro h
    refine ⟨hOr, fun u v hne => ?_⟩
    by_contra hnot
    push Not at hnot
    exact h u v ⟨hne, hnot.1, hnot.2⟩
  · intro hT u v ⟨hne, h1, h2⟩
    rcases hT.2 u v hne with h | h
    · exact h1 h
    · exact h2 h

/-- Transport of `nonEdgeWeight` along a vertex equivalence `e : V ≃ W`. -/
theorem nonEdgeWeight_comap {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W) (e : V ≃ W)
    (w : W → ℝ) :
    nonEdgeWeight (D.comap e) (w ∘ e) = nonEdgeWeight D w := by
  have h1 := two_mul_nonEdgeWeight (D.comap e) (w ∘ e)
  have h2 := two_mul_nonEdgeWeight D w
  have hsum : (∑ u : V, ∑ v : V, if NonEdge (D.comap e) u v then w (e u) * w (e v) else 0) =
      ∑ x : W, ∑ y : W, if NonEdge D x y then w x * w y else 0 := by
    refine Fintype.sum_equiv e _ _ fun u => ?_
    refine Fintype.sum_equiv e _ _ fun v => ?_
    have hiff : NonEdge (D.comap e) u v ↔ NonEdge D (e u) (e v) := by
      simp [NonEdge, Digraph.comap, e.injective.ne_iff]
    simp [hiff]
  dsimp only [Function.comp_apply] at h1
  linarith

/-- Transport of `nonEdgeCount` along a vertex equivalence `e : V ≃ W`. -/
theorem nonEdgeCount_comap {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W) (e : V ≃ W) :
    nonEdgeCount (D.comap e) = nonEdgeCount D := by
  have h := nonEdgeWeight_comap D e (fun _ => (1 : ℝ))
  have h1 : nonEdgeWeight (D.comap e) ((fun _ : W => (1 : ℝ)) ∘ e) =
      (nonEdgeCount (D.comap e) : ℝ) := nonEdgeWeight_ones (D.comap e)
  rw [h1, nonEdgeWeight_ones] at h
  exact_mod_cast h

omit [Fintype V] in
/-- Exact non-edge weight of an induced subdigraph `D.induce X`. -/
lemma two_mul_nonEdgeWeight_induce (D : Digraph V) (X : Finset V) (w : V → ℝ) :
    2 * nonEdgeWeight (D.induce X) (fun x => w x.1) =
      ∑ u ∈ X, ∑ v ∈ X, if NonEdge D u v then w u * w v else 0 := by
  rw [two_mul_nonEdgeWeight]
  rw [← Finset.sum_attach X, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_attach X, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hiff : NonEdge (D.induce X) u v ↔ NonEdge D u.1 v.1 := by
    unfold NonEdge Digraph.induce
    exact and_congr (Subtype.val_injective.ne_iff).symm Iff.rfl
  simp [hiff]

/-- Cut arc weight from `A` to `B`: `∑ a ∈ A, ∑ b ∈ B, [a → b] * c a b`. -/
noncomputable def cutArcWeight (D : Digraph V) (c : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, if D.adj a b then c a b else 0

/-- Cut arc count from `A` to `B`. -/
noncomputable def cutArcCount (D : Digraph V) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun e => D.adj e.1 e.2).card

/-- Cut non-edge weight between disjoint sets `A` and `B`: `∑ a ∈ A, ∑ b ∈ B, [NonEdge a b] * w a * w b`. -/
noncomputable def cutNonEdgeWeight (D : Digraph V) (w : V → ℝ) (A B : Finset V) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, if NonEdge D a b then w a * w b else 0

/-- Cut non-edge count between disjoint sets `A` and `B`. -/
noncomputable def cutNonEdgeCount (D : Digraph V) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun e => NonEdge D e.1 e.2).card

omit [Fintype V] [DecidableEq V] in
lemma cutArcWeight_ones (D : Digraph V) (A B : Finset V) :
    cutArcWeight D (fun _ _ => (1 : ℝ)) A B = (cutArcCount D A B : ℝ) := by
  unfold cutArcWeight cutArcCount
  rw [← Finset.sum_product', ← Finset.sum_filter]
  simp

omit [Fintype V] [DecidableEq V] in
lemma cutNonEdgeWeight_ones (D : Digraph V) (A B : Finset V) :
    cutNonEdgeWeight D (fun _ => (1 : ℝ)) A B = (cutNonEdgeCount D A B : ℝ) := by
  unfold cutNonEdgeWeight cutNonEdgeCount
  rw [← Finset.sum_product', ← Finset.sum_filter]
  simp

/-- Exact decomposition of `nonEdgeWeight` across any vertex bipartition `X ⊔ Y = univ`. -/
theorem nonEdgeWeight_partition (D : Digraph V) (w : V → ℝ) {X Y : Finset V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    nonEdgeWeight D w =
      nonEdgeWeight (D.induce X) (fun x => w x.1) +
      nonEdgeWeight (D.induce Y) (fun y => w y.1) +
      cutNonEdgeWeight D w X Y := by
  have hsym : cutNonEdgeWeight D w Y X = cutNonEdgeWeight D w X Y := by
    unfold cutNonEdgeWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : NonEdge D a b
    · simp only [h, nonEdge_symm.1 h, ↓reduceIte]; ring
    · simp only [h, mt nonEdge_symm.2 h, ↓reduceIte]
  have htot : 2 * nonEdgeWeight D w =
      2 * nonEdgeWeight (D.induce X) (fun x => w x.1) +
      2 * nonEdgeWeight (D.induce Y) (fun y => w y.1) +
      2 * cutNonEdgeWeight D w X Y := by
    rw [two_mul_nonEdgeWeight, two_mul_nonEdgeWeight_induce, two_mul_nonEdgeWeight_induce]
    rw [← huniv, Finset.sum_union hdisj]
    have hsplit : ∀ S : Finset V,
        ∑ u ∈ S, ∑ v ∈ X ∪ Y, (if NonEdge D u v then w u * w v else 0) =
          (∑ u ∈ S, ∑ v ∈ X, if NonEdge D u v then w u * w v else 0) +
          (∑ u ∈ S, ∑ v ∈ Y, if NonEdge D u v then w u * w v else 0) := fun S => by
      simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    rw [hsplit X, hsplit Y]
    change _ = _ + _ + 2 * cutNonEdgeWeight D w X Y
    have hXY : (∑ u ∈ X, ∑ v ∈ Y, if NonEdge D u v then w u * w v else 0) =
        cutNonEdgeWeight D w X Y := rfl
    have hYX : (∑ u ∈ Y, ∑ v ∈ X, if NonEdge D u v then w u * w v else 0) =
        cutNonEdgeWeight D w Y X := rfl
    rw [hXY, hYX, hsym]
    ring
  linarith

/-- Exact decomposition of `nonEdgeCount` across any vertex bipartition `X ⊔ Y = univ`. -/
theorem nonEdgeCount_partition (D : Digraph V) {X Y : Finset V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    nonEdgeCount D =
      nonEdgeCount (D.induce X) + nonEdgeCount (D.induce Y) + cutNonEdgeCount D X Y := by
  have h := nonEdgeWeight_partition D (fun _ => (1 : ℝ)) hdisj huniv
  have h1 : nonEdgeWeight (D.induce X) (fun _ => (1 : ℝ)) = (nonEdgeCount (D.induce X) : ℝ) :=
    nonEdgeWeight_ones (D.induce X)
  have h2 : nonEdgeWeight (D.induce Y) (fun _ => (1 : ℝ)) = (nonEdgeCount (D.induce Y) : ℝ) :=
    nonEdgeWeight_ones (D.induce Y)
  rw [nonEdgeWeight_ones, h1, h2, cutNonEdgeWeight_ones] at h
  exact_mod_cast h

/-- Monotonicity of `nonEdgeWeight` under passing to an induced subdigraph. -/
lemma nonEdgeWeight_induce_le (D : Digraph V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) (X : Finset V) :
    nonEdgeWeight (D.induce X) (fun x => w x.1) ≤ nonEdgeWeight D w := by
  have hpart := nonEdgeWeight_partition D w disjoint_sdiff_self_right
    (Finset.union_sdiff_of_subset (Finset.subset_univ X))
  have h1 : 0 ≤ nonEdgeWeight (D.induce (Finset.univ \ X)) (fun y => w y.1) :=
    nonEdgeWeight_nonneg _ fun y => hw y.1
  have h2 : 0 ≤ cutNonEdgeWeight D w X (Finset.univ \ X) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact mul_nonneg (hw a) (hw b)
      · exact le_rfl
  linarith

lemma nonEdgeCount_induce_le (D : Digraph V) (X : Finset V) :
    nonEdgeCount (D.induce X) ≤ nonEdgeCount D := by
  have h := nonEdgeWeight_induce_le D (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) X
  rw [nonEdgeWeight_ones, nonEdgeWeight_ones] at h
  exact_mod_cast h

/-- Concatenate linear orderings of disjoint subsets `X` and `Y` (`X ∪ Y = univ`), placing all of
`X` before all of `Y`. -/
noncomputable def concatOrder {X Y : Finset V} (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ)
    (σX : {x : V // x ∈ X} ≃ Fin (Fintype.card {x : V // x ∈ X}))
    (σY : {y : V // y ∈ Y} ≃ Fin (Fintype.card {y : V // y ∈ Y})) :
    V ≃ Fin (Fintype.card V) := by
  have hcard : X.card + Y.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hX : Fintype.card {x : V // x ∈ X} = X.card := Fintype.card_coe X
  have hY : Fintype.card {y : V // y ∈ Y} = Y.card := Fintype.card_coe Y
  let eSplit : V ≃ {x : V // x ∈ X} ⊕ {y : V // y ∈ Y} :=
    { toFun := fun v =>
        if hv : v ∈ X then Sum.inl ⟨v, hv⟩
        else Sum.inr ⟨v, by
          have : v ∈ X ∪ Y := huniv ▸ Finset.mem_univ v
          exact (Finset.mem_union.1 this).resolve_left hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v => by by_cases hv : v ∈ X <;> simp [hv]
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hy : y.1 ∉ X := Finset.disjoint_right.1 hdisj y.2
          simp [hy] }
  exact eSplit.trans ((Equiv.sumCongr (σX.trans (finCongr hX)) (σY.trans (finCongr hY))).trans
    (finSumFinEquiv.trans (finCongr hcard)))

/-- Exact backward-arc weight formula for `concatOrder`, placing `X` before `Y`. -/
theorem backArcWeight_concatOrder (D : Digraph V) (c : V → V → ℝ)
    {X Y : Finset V} (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ)
    (σX : {x : V // x ∈ X} ≃ Fin (Fintype.card {x : V // x ∈ X}))
    (σY : {y : V // y ∈ Y} ≃ Fin (Fintype.card {y : V // y ∈ Y})) :
    backArcWeight D (concatOrder hdisj huniv σX σY) c =
      backArcWeight (D.induce X) σX (fun u v => c u.1 v.1) +
      backArcWeight (D.induce Y) σY (fun u v => c u.1 v.1) +
      cutArcWeight D c Y X := by
  let σ := concatOrder hdisj huniv σX σY
  have hvalX : ∀ x : {v : V // v ∈ X}, (σ x.1).1 = (σX x).1 := fun x => by
    simp [σ, concatOrder, x.2]
  have hvalY : ∀ y : {v : V // v ∈ Y}, (σ y.1).1 = X.card + (σY y).1 := fun y => by
    have hy : y.1 ∉ X := Finset.disjoint_right.1 hdisj y.2
    simp [σ, concatOrder, hy]
  have hlt_XY : ∀ x : {v : V // v ∈ X}, ∀ y : {v : V // v ∈ Y}, (σ x.1).1 < (σ y.1).1 := fun x y => by
    rw [hvalX x, hvalY y]
    have hx : (σX x).1 < X.card := by simpa [Fintype.card_coe] using (σX x).2
    omega
  have hback_sum : backArcWeight D σ c =
      ∑ u : V, ∑ v : V, if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0 := by
    unfold backArcWeight arcWeightSum
    rw [← Finset.sum_product']
    have hfilt : backArcs D σ =
        (Finset.univ ×ˢ Finset.univ).filter fun p => D.adj p.1 p.2 ∧ (σ p.2).1 < (σ p.1).1 := by
      ext ⟨u, v⟩; simp [backArcs]
    rw [hfilt, Finset.sum_filter]
  have hback_X : backArcWeight (D.induce X) σX (fun u v => c u.1 v.1) =
      ∑ u ∈ X, ∑ v ∈ X, if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0 := by
    have h1 : backArcWeight (D.induce X) σX (fun u v => c u.1 v.1) =
        ∑ u : {v : V // v ∈ X}, ∑ v : {v : V // v ∈ X},
          if (D.induce X).adj u v ∧ (σX v).1 < (σX u).1 then c u.1 v.1 else 0 := by
      unfold backArcWeight arcWeightSum
      rw [← Finset.sum_product']
      have hfilt : backArcs (D.induce X) σX =
          (Finset.univ ×ˢ Finset.univ).filter fun p => (D.induce X).adj p.1 p.2 ∧ (σX p.2).1 < (σX p.1).1 := by
        ext ⟨u, v⟩; simp [backArcs]
      rw [hfilt, Finset.sum_filter]
    rw [h1, ← Finset.sum_attach X, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_attach X, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Digraph.induce, hvalX u, hvalX v]
  have hback_Y : backArcWeight (D.induce Y) σY (fun u v => c u.1 v.1) =
      ∑ u ∈ Y, ∑ v ∈ Y, if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0 := by
    have h1 : backArcWeight (D.induce Y) σY (fun u v => c u.1 v.1) =
        ∑ u : {v : V // v ∈ Y}, ∑ v : {v : V // v ∈ Y},
          if (D.induce Y).adj u v ∧ (σY v).1 < (σY u).1 then c u.1 v.1 else 0 := by
      unfold backArcWeight arcWeightSum
      rw [← Finset.sum_product']
      have hfilt : backArcs (D.induce Y) σY =
          (Finset.univ ×ˢ Finset.univ).filter fun p => (D.induce Y).adj p.1 p.2 ∧ (σY p.2).1 < (σY p.1).1 := by
        ext ⟨u, v⟩; simp [backArcs]
      rw [hfilt, Finset.sum_filter]
    rw [h1, ← Finset.sum_attach Y, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_attach Y, ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Digraph.induce, hvalY u, hvalY v]
  have hXY0 : ∑ u ∈ X, ∑ v ∈ Y, (if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    have hlt := hlt_XY ⟨u, hu⟩ ⟨v, hv⟩
    have hnot : ¬ (σ v).1 < (σ u).1 := not_lt_of_ge (le_of_lt hlt)
    simp [hnot]
  have hYX : ∑ u ∈ Y, ∑ v ∈ X, (if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0) =
      cutArcWeight D c Y X := by
    unfold cutArcWeight
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    have hlt := hlt_XY ⟨v, hv⟩ ⟨u, hu⟩
    simp [hlt]
  rw [hback_sum, hback_X, hback_Y]
  have hsplit : ∀ S : Finset V,
      ∑ u ∈ S, ∑ v ∈ X ∪ Y, (if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0) =
        (∑ u ∈ S, ∑ v ∈ X, if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0) +
        (∑ u ∈ S, ∑ v ∈ Y, if D.adj u v ∧ (σ v).1 < (σ u).1 then c u v else 0) := fun S => by
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  rw [← huniv, Finset.sum_union hdisj, hsplit X, hsplit Y, hXY0, hYX]
  ring

/-- **Vertex-Partition Subadditivity for `fasWeight`:**
For any bipartition `X ⊔ Y = univ` and nonnegative arc weights `c ≥ 0`,
`fasWeight D c ≤ fasWeight (D.induce X) c + fasWeight (D.induce Y) c + cutArcWeight D c Y X`. -/
theorem fasWeight_partition_le (D : Digraph V) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v)
    {X Y : Finset V} (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    fasWeight D c ≤
      fasWeight (D.induce X) (fun u v => c u.1 v.1) +
      fasWeight (D.induce Y) (fun u v => c u.1 v.1) +
      cutArcWeight D c Y X := by
  obtain ⟨σX, hσX⟩ := (fasWeight_eq_min_backArcWeight (D := D.induce X)
    (fun u v => hc u.1 v.1)).2
  obtain ⟨σY, hσY⟩ := (fasWeight_eq_min_backArcWeight (D := D.induce Y)
    (fun u v => hc u.1 v.1)).2
  calc fasWeight D c
      ≤ backArcWeight D (concatOrder hdisj huniv σX σY) c := fasWeight_le_backArcWeight _ _ _
    _ = backArcWeight (D.induce X) σX (fun u v => c u.1 v.1) +
        backArcWeight (D.induce Y) σY (fun u v => c u.1 v.1) +
        cutArcWeight D c Y X := backArcWeight_concatOrder D c hdisj huniv σX σY
    _ = fasWeight (D.induce X) (fun u v => c u.1 v.1) +
        fasWeight (D.induce Y) (fun u v => c u.1 v.1) +
        cutArcWeight D c Y X := by rw [hσX, hσY]

/-- **Vertex-Partition Subadditivity for `fasNum`:**
`fasNum D ≤ fasNum (D.induce X) + fasNum (D.induce Y) + cutArcCount D Y X`. -/
theorem fasNum_partition_le (D : Digraph V) {X Y : Finset V}
    (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    fasNum D ≤ fasNum (D.induce X) + fasNum (D.induce Y) + cutArcCount D Y X := by
  have h := fasWeight_partition_le D (c := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one) hdisj huniv
  have hX : fasWeight (D.induce X) (fun _ _ => (1 : ℝ)) = (fasNum (D.induce X) : ℝ) :=
    fasWeight_ones_eq_fasNum (D.induce X)
  have hY : fasWeight (D.induce Y) (fun _ _ => (1 : ℝ)) = (fasNum (D.induce Y) : ℝ) :=
    fasWeight_ones_eq_fasNum (D.induce Y)
  rw [fasWeight_ones_eq_fasNum, hX, hY, cutArcWeight_ones] at h
  exact_mod_cast h

/-- Induced subdigraph monotonicity for `fasWeight`. -/
theorem fasWeight_induce_le (D : Digraph V) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v)
    (X : Finset V) :
    fasWeight (D.induce X) (fun u v => c u.1 v.1) ≤ fasWeight D c := by
  obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D c
  let FX : Finset ({v : V // v ∈ X} × {v : V // v ∈ X}) :=
    Finset.univ.filter fun e => (e.1.1, e.2.1) ∈ F
  have hFX : IsFeedbackArcSet (D.induce X) FX := by
    have hsub : Subdigraph (deleteArcs (D.induce X) FX) ((deleteArcs D F).induce X) := by
      intro u v huv
      refine ⟨huv.1, fun hmem => huv.2 ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩
    exact isAcyclic_mono hsub (isAcyclic_induce hF X)
  have hle : arcWeightSum FX (fun u v => c u.1 v.1) ≤ arcWeightSum F c := by
    unfold arcWeightSum
    have hinj : Function.Injective (fun e : {v : V // v ∈ X} × {v : V // v ∈ X} => (e.1.1, e.2.1)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
    have himg : FX.image (fun e => (e.1.1, e.2.1)) ⊆ F := by
      intro p hp
      rcases Finset.mem_image.1 hp with ⟨e, he, rfl⟩
      exact (Finset.mem_filter.1 he).2
    calc ∑ e ∈ FX, c e.1.1 e.2.1
        = ∑ p ∈ FX.image (fun e => (e.1.1, e.2.1)), c p.1 p.2 :=
          (Finset.sum_image (f := fun p : V × V => c p.1 p.2) fun a _ b _ h => hinj h).symm
      _ ≤ ∑ p ∈ F, c p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun p _ _ => hc p.1 p.2
  calc fasWeight (D.induce X) (fun u v => c u.1 v.1)
      ≤ arcWeightSum FX (fun u v => c u.1 v.1) := fasWeight_le_of_isFeedbackArcSet hFX
    _ ≤ arcWeightSum F c := hle
    _ = fasWeight D c := hFw

/-- Induced subdigraph monotonicity for `fasNum`. -/
theorem fasNum_induce_le (D : Digraph V) (X : Finset V) :
    fasNum (D.induce X) ≤ fasNum D := by
  have h := fasWeight_induce_le D (c := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one) X
  rw [fasWeight_ones_eq_fasNum, fasWeight_ones_eq_fasNum] at h
  exact_mod_cast h

omit [Fintype V] [DecidableEq V] in
/-- Single-vertex induced subdigraphs have zero `fasWeight` for nonnegative weights. -/
lemma fasWeight_singleton_eq_zero (D : Digraph V) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v)
    (v : V) :
    fasWeight (D.induce {v}) (fun x y => c x.1 y.1) = 0 := by
  have h0 : IsFeedbackArcSet (D.induce {v}) ∅ := by
    rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
    intro x y hxy _
    have hx : x.1 = v := Finset.mem_singleton.1 x.2
    have hy : y.1 = v := Finset.mem_singleton.1 y.2
    have hadj : D.adj x.1 y.1 := hxy.1
    rw [hx, hy] at hadj
    exact D.loopless v hadj
  apply le_antisymm
  · simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := fun x y => c x.1 y.1) h0
  · exact fasWeight_nonneg fun x y => hc x.1 y.1

/-- **Source Peeling for `fasWeight`:**
Deleting a source vertex `s` (no incoming arcs) leaves `fasWeight` unchanged. -/
theorem fasWeight_delete_source (D : Digraph V) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v)
    {s : V} (hs : ∀ u : V, ¬ D.adj u s) :
    fasWeight D c = fasWeight (D.induce (Finset.univ.erase s)) (fun u v => c u.1 v.1) := by
  apply le_antisymm
  · have hdisj : Disjoint ({s} : Finset V) (Finset.univ.erase s) := Finset.disjoint_singleton_left.2
      (Finset.notMem_erase s Finset.univ)
    have huniv : ({s} : Finset V) ∪ Finset.univ.erase s = Finset.univ := by
      ext v; by_cases hv : v = s <;> simp [hv]
    have hcut0 : cutArcWeight D c (Finset.univ.erase s) {s} = 0 := by
      unfold cutArcWeight
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hs u]
    have hpart := fasWeight_partition_le D hc hdisj huniv
    rw [fasWeight_singleton_eq_zero D hc s, hcut0, zero_add, add_zero] at hpart
    exact hpart
  · exact fasWeight_induce_le D hc (Finset.univ.erase s)

/-- **Sink Peeling for `fasWeight`:**
Deleting a sink vertex `s` (no outgoing arcs) leaves `fasWeight` unchanged. -/
theorem fasWeight_delete_sink (D : Digraph V) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v)
    {s : V} (hs : ∀ u : V, ¬ D.adj s u) :
    fasWeight D c = fasWeight (D.induce (Finset.univ.erase s)) (fun u v => c u.1 v.1) := by
  apply le_antisymm
  · have hdisj : Disjoint (Finset.univ.erase s) ({s} : Finset V) := Finset.disjoint_singleton_right.2
      (Finset.notMem_erase s Finset.univ)
    have huniv : Finset.univ.erase s ∪ ({s} : Finset V) = Finset.univ := by
      ext v; by_cases hv : v = s <;> simp [hv]
    have hcut0 : cutArcWeight D c {s} (Finset.univ.erase s) = 0 := by
      unfold cutArcWeight
      simp only [Finset.sum_singleton]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [hs u]
    have hpart := fasWeight_partition_le D hc hdisj huniv
    rw [fasWeight_singleton_eq_zero D hc s, hcut0, add_zero, add_zero] at hpart
    exact hpart
  · exact fasWeight_induce_le D hc (Finset.univ.erase s)

/-- **Source Peeling for `fasNum`:** deleting a source leaves `fasNum` unchanged. -/
theorem fasNum_delete_source (D : Digraph V) {s : V} (hs : ∀ u : V, ¬ D.adj u s) :
    fasNum D = fasNum (D.induce (Finset.univ.erase s)) := by
  have h := fasWeight_delete_source D (c := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one) hs
  rw [fasWeight_ones_eq_fasNum, fasWeight_ones_eq_fasNum] at h
  exact_mod_cast h

/-- **Sink Peeling for `fasNum`:** deleting a sink leaves `fasNum` unchanged. -/
theorem fasNum_delete_sink (D : Digraph V) {s : V} (hs : ∀ u : V, ¬ D.adj s u) :
    fasNum D = fasNum (D.induce (Finset.univ.erase s)) := by
  have h := fasWeight_delete_sink D (c := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one) hs
  rw [fasWeight_ones_eq_fasNum, fasWeight_ones_eq_fasNum] at h
  exact_mod_cast h

/-- The finite family of distinct strongly connected components of `D`. -/
noncomputable def sccClasses (D : Digraph V) : Finset (Finset V) :=
  Finset.univ.image (scc D)

lemma sccClasses_pairwiseDisjoint (D : Digraph V) :
    (sccClasses D : Set (Finset V)).PairwiseDisjoint id := by
  intro S₁ hS₁ S₂ hS₂ hne
  rcases Finset.mem_image.1 hS₁ with ⟨u, _, rfl⟩
  rcases Finset.mem_image.1 hS₂ with ⟨v, _, rfl⟩
  exact (scc_disjoint_or_eq D u v).resolve_right hne

lemma sccClasses_biUnion_eq_univ (D : Digraph V) :
    (sccClasses D).biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, sccClasses, Finset.mem_image]
  exact ⟨scc D v, ⟨v, trivial, rfl⟩, mem_scc_self D v⟩

/-- **Exact SCC Additivity for `fasWeight`:**
For every finite digraph `D` and nonnegative arc weight `c ≥ 0`, `fasWeight D c` equals the sum of
`fasWeight` over the strongly connected components of `D`. -/
theorem fasWeight_eq_sum_scc (D : Digraph V) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v) :
    fasWeight D c = ∑ S ∈ sccClasses D, fasWeight (D.induce S) (fun u v => c u.1 v.1) := by
  apply le_antisymm
  · -- Upper bound by induction on the number of SCCs using a sink SCC (no outgoing cross-SCC arcs).
    suffices h : ∀ (m : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : Digraph W)
        (cH : W → W → ℝ), (∀ u v, 0 ≤ cH u v) → (sccClasses H).card = m →
        fasWeight H cH ≤ ∑ S ∈ sccClasses H, fasWeight (H.induce S) (fun u v => cH u.1 v.1) from
      h (sccClasses D).card D c hc rfl
    intro m
    induction m with
    | zero =>
      intro W _ _ H cH _ hm
      have hemp : sccClasses H = ∅ := Finset.card_eq_zero.1 hm
      have hW : IsEmpty W := by
        refine ⟨fun w => ?_⟩
        have hmem : scc H w ∈ sccClasses H := Finset.mem_image.2 ⟨w, Finset.mem_univ w, rfl⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty _ hmem
      have h0 : IsFeedbackArcSet H ∅ := by
        rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
        intro u; exact (IsEmpty.false u).elim
      rw [hemp, Finset.sum_empty]
      simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := cH) h0
    | succ k ih =>
      intro W _ _ H cH hcH hm
      have hne_scc : (sccClasses H).Nonempty := Finset.card_pos.1 (by omega)
      rcases hne_scc with ⟨S₀, hS₀⟩
      rcases Finset.mem_image.1 hS₀ with ⟨w₀, _, _⟩
      have : Nonempty W := ⟨w₀⟩
      obtain ⟨u, hu_out⟩ := exists_sink_scc H
      let S : Finset W := scc H u
      let R : Finset W := Finset.univ \ S
      have hdisj : Disjoint R S := disjoint_sdiff_self_left
      have huniv : R ∪ S = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ S)
      have hcut0 : cutArcWeight H cH S R = 0 := by
        unfold cutArcWeight
        refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
        have hnot : ¬ H.adj x y := fun hxy => (Finset.mem_sdiff.1 hy).2 (hu_out x hx y hxy)
        simp [hnot]
      have hpart := fasWeight_partition_le H hcH hdisj huniv
      rw [hcut0, add_zero] at hpart
      -- Every SCC of `H.induce R` corresponds bijectively to an SCC of `H` in `(sccClasses H).erase S`.
      let emb : {x : W // x ∈ R} → W := Subtype.val
      have hreach_ind : ∀ a b : {x : W // x ∈ R},
          (H.induce R).Reaches a b ↔ H.Reaches a.1 b.1 := by
        intro a b
        constructor
        · intro hr
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head p q hpq _ ih' => exact Relation.ReflTransGen.head hpq ih'
        · intro hr
          have hlift : ∀ x y : W, H.Reaches x y → ∀ (hx : x ∈ R) (hy : y ∈ R),
              (H.induce R).Reaches ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y hxy
            induction hxy using Relation.ReflTransGen.head_induction_on with
            | refl => intro _ _; exact Relation.ReflTransGen.refl
            | @head p q hpq hqy ih' =>
              intro hp hy
              have hq : q ∈ R := by
                refine Finset.mem_sdiff.2 ⟨Finset.mem_univ q, fun hqS => ?_⟩
                have hyS : y ∈ S := by
                  have hreach_out : ∀ z₁ z₂ : W, H.Reaches z₁ z₂ → z₁ ∈ S → z₂ ∈ S := by
                    intro z₁ z₂ hrz
                    induction hrz using Relation.ReflTransGen.head_induction_on with
                    | refl => exact id
                    | @head α β hαβ _ ihz => intro hα; exact ihz (hu_out α hα β hαβ)
                  exact hreach_out q y hqy hqS
                exact (Finset.mem_sdiff.1 hy).2 hyS
              exact Relation.ReflTransGen.head (show (H.induce R).adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq)
                (ih' hq hy)
          exact hlift a.1 b.1 hr a.2 b.2
      have hscc_sub : ∀ a : {x : W // x ∈ R},
          (scc (H.induce R) a).map ⟨Subtype.val, Subtype.val_injective⟩ = scc H a.1 := by
        intro a
        ext w
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_scc_iff, StronglyReachable]
        constructor
        · rintro ⟨b, ⟨h1, h2⟩, rfl⟩
          exact ⟨(hreach_ind a b).1 h1, (hreach_ind b a).1 h2⟩
        · rintro ⟨h1, h2⟩
          have hwR : w ∈ R := by
            refine Finset.mem_sdiff.2 ⟨Finset.mem_univ w, fun hwS => ?_⟩
            have haS : a.1 ∈ S := by
              have : scc H w = S := scc_eq_iff.2 (stronglyReachable_symm (mem_scc_iff.1 hwS))
              rw [← this, mem_scc_iff]
              exact ⟨h2, h1⟩
            exact (Finset.mem_sdiff.1 a.2).2 haS
          exact ⟨⟨w, hwR⟩, ⟨(hreach_ind a ⟨w, hwR⟩).2 h1, (hreach_ind ⟨w, hwR⟩ a).2 h2⟩, rfl⟩
      let mapSCC : Finset {x : W // x ∈ R} → Finset W :=
        fun T => T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hmap_img : (sccClasses (H.induce R)).image mapSCC = (sccClasses H).erase S := by
        ext T
        simp only [Finset.mem_image, sccClasses, Finset.mem_erase]
        constructor
        · rintro ⟨A, ⟨a, _, rfl⟩, rfl⟩
          rw [show mapSCC (scc (H.induce R) a) = scc H a.1 from hscc_sub a]
          refine ⟨?_, ⟨a.1, Finset.mem_univ _, rfl⟩⟩
          intro heq
          have haS : a.1 ∈ S := heq ▸ mem_scc_self H a.1
          exact (Finset.mem_sdiff.1 a.2).2 haS
        · rintro ⟨hTne, w, _, rfl⟩
          have hwR : w ∈ R := by
            refine Finset.mem_sdiff.2 ⟨Finset.mem_univ w, fun hwS => hTne ?_⟩
            exact scc_eq_iff.2 (stronglyReachable_symm (mem_scc_iff.1 hwS))
          exact ⟨scc (H.induce R) ⟨w, hwR⟩, ⟨⟨w, hwR⟩, Finset.mem_univ _, rfl⟩, hscc_sub ⟨w, hwR⟩⟩
      have hmap_inj : Set.InjOn mapSCC (sccClasses (H.induce R)) := by
        intro A _ B _ hAB
        ext x
        have hx : x.1 ∈ mapSCC A ↔ x.1 ∈ mapSCC B := by rw [hAB]
        simpa [mapSCC] using hx
      have hS_mem : S ∈ sccClasses H := Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩
      have hcard_R : (sccClasses (H.induce R)).card = k := by
        have h1 : (sccClasses (H.induce R)).card = ((sccClasses H).erase S).card := by
          rw [← hmap_img, Finset.card_image_of_injOn hmap_inj]
        rw [h1, Finset.card_erase_of_mem hS_mem, hm]
        omega
      have hih := ih (H.induce R) (fun a b => cH a.1 b.1) (fun a b => hcH a.1 b.1) hcard_R
      have hsum_R : ∑ T ∈ sccClasses (H.induce R),
          fasWeight ((H.induce R).induce T) (fun x y => cH x.1.1 y.1.1) =
          ∑ C ∈ (sccClasses H).erase S, fasWeight (H.induce C) (fun x y => cH x.1 y.1) := by
        rw [← hmap_img, Finset.sum_image (fun A hA B hB h => hmap_inj hA hB h)]
        refine Finset.sum_congr rfl fun T _ => ?_
        let eT : {x : {v : W // v ∈ R} // x ∈ T} ≃ {v : W // v ∈ mapSCC T} :=
          { toFun := fun x => ⟨x.1.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y =>
              let hyR : y.1 ∈ R := by
                rcases Finset.mem_map.1 y.2 with ⟨a, _, ha⟩
                exact ha ▸ a.2
              let hyT : (⟨y.1, hyR⟩ : {v : W // v ∈ R}) ∈ T := by
                rcases Finset.mem_map.1 y.2 with ⟨a, haT, ha⟩
                have heq : (⟨y.1, hyR⟩ : {v : W // v ∈ R}) = a := Subtype.ext ha.symm
                exact heq ▸ haT
              ⟨⟨y.1, hyR⟩, hyT⟩
            left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
            right_inv := fun y => by apply Subtype.ext; rfl }
        have hcomap : (H.induce R).induce T = (H.induce (mapSCC T)).comap eT := by
          ext x y; rfl
        rw [hcomap]
        exact fasWeight_comap (H.induce (mapSCC T)) eT (c := fun x y => cH x.1 y.1)
          (fun x y => hcH x.1 y.1)
      have hsum_tot : ∑ C ∈ sccClasses H, fasWeight (H.induce C) (fun x y => cH x.1 y.1) =
          fasWeight (H.induce S) (fun x y => cH x.1 y.1) +
          ∑ C ∈ (sccClasses H).erase S, fasWeight (H.induce C) (fun x y => cH x.1 y.1) :=
        (Finset.add_sum_erase _ _ hS_mem).symm
      linarith
  · -- Lower bound: restricting an optimal FAS of `D` to each SCC gives disjoint FASs on the SCCs.
    obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D c
    let F_in : Finset V → Finset (V × V) := fun S => F.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
    have hle_S : ∀ S ∈ sccClasses D,
        fasWeight (D.induce S) (fun u v => c u.1 v.1) ≤ arcWeightSum (F_in S) c := by
      intro S _
      let FS : Finset ({v : V // v ∈ S} × {v : V // v ∈ S}) :=
        Finset.univ.filter fun e => (e.1.1, e.2.1) ∈ F
      have hFS : IsFeedbackArcSet (D.induce S) FS := by
        have hsub : Subdigraph (deleteArcs (D.induce S) FS) ((deleteArcs D F).induce S) := by
          intro u v huv
          refine ⟨huv.1, fun hmem => huv.2 ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩
        exact isAcyclic_mono hsub (isAcyclic_induce hF S)
      have heq_sum : arcWeightSum FS (fun u v => c u.1 v.1) = arcWeightSum (F_in S) c := by
        unfold arcWeightSum
        refine Finset.sum_nbij (fun e => (e.1.1, e.2.1)) ?_ ?_ ?_ ?_
        · intro e he
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).2, e.1.2, e.2.2⟩
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
        · intro ⟨u, v⟩ hp
          rcases Finset.mem_filter.1 hp with ⟨hmem, hu, hv⟩
          exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩, rfl⟩
        · intro _ _; rfl
      rw [← heq_sum]
      exact fasWeight_le_of_isFeedbackArcSet hFS
    have hdisj_F : (sccClasses D : Set (Finset V)).PairwiseDisjoint F_in := by
      intro S₁ hS₁ S₂ hS₂ hne
      have hd : Disjoint S₁ S₂ := sccClasses_pairwiseDisjoint D hS₁ hS₂ hne
      change Disjoint (F_in S₁) (F_in S₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      exact Finset.disjoint_left.1 hd (Finset.mem_filter.1 he₁).2.1 (Finset.mem_filter.1 he₂).2.1
    have hsub_F : (sccClasses D).biUnion F_in ⊆ F := by
      intro e he
      rcases Finset.mem_biUnion.1 he with ⟨S, _, heS⟩
      exact (Finset.mem_filter.1 heS).1
    calc ∑ S ∈ sccClasses D, fasWeight (D.induce S) (fun u v => c u.1 v.1)
        ≤ ∑ S ∈ sccClasses D, arcWeightSum (F_in S) c := Finset.sum_le_sum hle_S
      _ = ∑ e ∈ (sccClasses D).biUnion F_in, c e.1 e.2 := (Finset.sum_biUnion hdisj_F).symm
      _ ≤ ∑ e ∈ F, c e.1 e.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub_F fun e _ _ => hc e.1 e.2
      _ = fasWeight D c := hFw

/-- **Exact SCC Additivity for `fasNum`:**
`fasNum D = ∑ S ∈ sccClasses D, fasNum (D.induce S)`. -/
theorem fasNum_eq_sum_scc (D : Digraph V) :
    fasNum D = ∑ S ∈ sccClasses D, fasNum (D.induce S) := by
  have h := fasWeight_eq_sum_scc D (c := fun _ _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  rw [fasWeight_ones_eq_fasNum] at h
  have hterm : ∀ S ∈ sccClasses D,
      fasWeight (D.induce S) (fun _ _ => (1 : ℝ)) = (fasNum (D.induce S) : ℝ) := fun S _ =>
    fasWeight_ones_eq_fasNum (D.induce S)
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum] at h
  exact_mod_cast h

/-- Superadditivity of `nonEdgeWeight` across strongly connected components. -/
theorem sum_scc_nonEdgeWeight_le (D : Digraph V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∑ S ∈ sccClasses D, nonEdgeWeight (D.induce S) (fun u => w u.1) ≤ nonEdgeWeight D w := by
  have h2 : 2 * ∑ S ∈ sccClasses D, nonEdgeWeight (D.induce S) (fun u => w u.1) ≤
      2 * nonEdgeWeight D w := by
    rw [Finset.mul_sum, two_mul_nonEdgeWeight]
    have hterm : ∀ S ∈ sccClasses D,
        2 * nonEdgeWeight (D.induce S) (fun u => w u.1) =
          ∑ p ∈ S ×ˢ S, if NonEdge D p.1 p.2 then w p.1 * w p.2 else 0 := fun S _ => by
      rw [two_mul_nonEdgeWeight_induce]
      exact (Finset.sum_product' (s := S) (t := S)
        (f := fun u v => if NonEdge D u v then w u * w v else 0)).symm
    rw [Finset.sum_congr rfl hterm]
    have hdisj : (sccClasses D : Set (Finset V)).PairwiseDisjoint (fun S => S ×ˢ S) := by
      intro S₁ hS₁ S₂ hS₂ hne
      have hd : Disjoint S₁ S₂ := sccClasses_pairwiseDisjoint D hS₁ hS₂ hne
      change Disjoint (S₁ ×ˢ S₁) (S₂ ×ˢ S₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact Finset.disjoint_left.1 hd (Finset.mem_product.1 hp₁).1 (Finset.mem_product.1 hp₂).1
    rw [← Finset.sum_biUnion hdisj]
    have htot : (∑ u : V, ∑ v : V, if NonEdge D u v then w u * w v else 0) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (V × V)),
          if NonEdge D p.1 p.2 then w p.1 * w p.2 else 0 :=
      (Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
        (f := fun u v => if NonEdge D u v then w u * w v else 0)).symm
    rw [htot]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
    split_ifs
    · exact mul_nonneg (hw p.1) (hw p.2)
    · exact le_rfl
  linarith

/-- Superadditivity of `nonEdgeCount` across strongly connected components. -/
theorem sum_scc_nonEdgeCount_le (D : Digraph V) :
    ∑ S ∈ sccClasses D, nonEdgeCount (D.induce S) ≤ nonEdgeCount D := by
  have h := sum_scc_nonEdgeWeight_le D (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hterm : ∀ S ∈ sccClasses D,
      nonEdgeWeight (D.induce S) (fun _ => (1 : ℝ)) = (nonEdgeCount (D.induce S) : ℝ) := fun S _ =>
    nonEdgeWeight_ones (D.induce S)
  rw [Finset.sum_congr rfl hterm, nonEdgeWeight_ones, ← Nat.cast_sum] at h
  exact_mod_cast h

end NonEdgesAndDecompositions

/-! ## Section 3: Triangle-Free Oriented Feedback-Arc Non-Edge Theorems (`QFree D 3`) -/

section TriangleFreeBounds

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Core Double-Counting Cut Inequality for `QFree(3)` Digraphs:**
For every finite `QFree D 3` digraph and nonnegative vertex weights `w : V → ℝ`, setting
`X(v) = {v} ∪ I(v)` and `Y(v) = V \ X(v)`, the `w(v)`-weighted sum of backward cut arcs
`e_w(Y(v), X(v))` is bounded above by the `w(v)`-weighted sum of cross-cut non-edges
`γ_w(X(v), Y(v))`, with explicit nonnegative slack `∑ v, w(v)^2 * w(R(v))`. -/
lemma qFree3_cut_doubleCount_ineq {D : Digraph V} (hQ : QFree D 3) {w : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) :
    let X : V → Finset V := fun v => insert v (D.inN {v})
    let Y : V → Finset V := fun v => Finset.univ \ X v
    (∑ v : V, w v * cutArcWeight D (fun a b => w a * w b) (Y v) (X v)) +
      (∑ v : V, (w v) ^ 2 * ∑ r ∈ nonNbhd D v, w r) ≤
      ∑ v : V, w v * cutNonEdgeWeight D w (X v) (Y v) := by
  dsimp only
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  let X : V → Finset V := fun v => insert v (D.inN {v})
  let Y : V → Finset V := fun v => Finset.univ \ X v
  -- Step 1: Identify backward arcs `Y v → X v` precisely with induced 2-paths `y → x → v`, `NonEdge y v`.
  have hback_eq : ∀ v : V, cutArcWeight D (fun a b => w a * w b) (Y v) (X v) =
      ∑ y : V, ∑ x : V, if D.adj y x ∧ D.adj x v ∧ NonEdge D y v then w y * w x else 0 := by
    intro v
    unfold cutArcWeight
    have h1 : ∀ y : V, (if y ∈ Y v then
        ∑ x ∈ X v, (if D.adj y x then w y * w x else 0) else 0) =
        ∑ x : V, if y ∈ Y v ∧ x ∈ X v ∧ D.adj y x then w y * w x else 0 := fun y => by
      by_cases hy : y ∈ Y v
      · simp only [hy, true_and, ↓reduceIte]
        have hfilt : (X v).filter (fun x => D.adj y x) =
            Finset.univ.filter (fun x => x ∈ X v ∧ D.adj y x) := by
          ext x; simp
        rw [← Finset.sum_filter, hfilt, Finset.sum_filter]
      · simp [hy]
    have hrew : ∑ y ∈ Y v, ∑ x ∈ X v, (if D.adj y x then w y * w x else 0) =
        ∑ y : V, if y ∈ Y v then ∑ x ∈ X v, (if D.adj y x then w y * w x else 0) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext y; simp
    rw [hrew]
    simp_rw [h1]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hiff : (y ∈ Y v ∧ x ∈ X v ∧ D.adj y x) ↔ (D.adj y x ∧ D.adj x v ∧ NonEdge D y v) := by
      simp only [Y, X, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Digraph.mem_inN, Finset.mem_singleton, exists_eq_left, not_or, NonEdge]
      constructor
      · rintro ⟨⟨hyne, hynv⟩, hxv, hyx⟩
        have hxv' : D.adj x v := by
          rcases hxv with rfl | hxv
          · exact (hynv hyx).elim
          · exact hxv
        have hnvy : ¬ D.adj v y := fun hvy =>
          hQ 3 (by omega) (le_refl 3) ⟨v, ⟨y, hvy, ⟨x, hyx, ⟨v, hxv', rfl⟩⟩⟩⟩
        exact ⟨hyx, hxv', hyne, hynv, hnvy⟩
      · rintro ⟨hyx, hxv, hyne, hynv, _⟩
        exact ⟨⟨hyne, hynv⟩, Or.inr hxv, hyx⟩
    simp [hiff]
  -- Step 2: Lower bound `cutNonEdgeWeight D w (X v) (Y v)` by `γ_w(I(v), O(v)) + w(v) * w(R(v))`.
  have hnon_ge : ∀ v : V,
      (∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
        w v * ∑ r ∈ nonNbhd D v, w r ≤
      cutNonEdgeWeight D w (X v) (Y v) := by
    intro v
    unfold cutNonEdgeWeight
    have hv_not_in : v ∉ D.inN {v} := by
      simp [Digraph.mem_inN, D.loopless v]
    have hsplitX : ∑ x ∈ X v, ∑ y ∈ Y v, (if NonEdge D x y then w x * w y else 0) =
        (∑ y ∈ Y v, if NonEdge D v y then w v * w y else 0) +
        ∑ x ∈ D.inN {v}, ∑ y ∈ Y v, if NonEdge D x y then w x * w y else 0 := by
      exact Finset.sum_insert hv_not_in
    rw [hsplitX]
    -- First part: non-edges incident to `v` equal `w v * ∑ r ∈ nonNbhd D v, w r`.
    have hv_term : ∑ y ∈ Y v, (if NonEdge D v y then w v * w y else 0) =
        w v * ∑ r ∈ nonNbhd D v, w r := by
      have hset : (Y v).filter (fun y => NonEdge D v y) = nonNbhd D v := by
        rw [Finset.ext_iff]
        intro y
        rw [Finset.mem_filter, mem_nonNbhd]
        constructor
        · exact fun h => h.2
        · intro hne
          refine ⟨?_, hne⟩
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ y, ?_⟩
          simp only [X, Finset.mem_insert, Digraph.mem_inN, Finset.mem_singleton, exists_eq_left,
            not_or]
          exact ⟨hne.1.symm, hne.2.2⟩
      rw [← Finset.sum_filter, hset, Finset.mul_sum]
    -- Second part: `O(v) ⊆ Y(v)` so `γ_w(I(v), O(v)) ≤ γ_w(I(v), Y(v))`.
    have hout_sub : D.outN {v} ⊆ Y v := by
      intro o ho
      have hvo : D.adj v o := by simpa [Digraph.mem_outN] using ho
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ o, ?_⟩
      simp only [X, Finset.mem_insert, Digraph.mem_inN, Finset.mem_singleton, exists_eq_left,
        not_or]
      exact ⟨fun heq => D.loopless v (heq ▸ hvo), hOr v o hvo⟩
    have hIO_le : (∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) ≤
        ∑ x ∈ D.inN {v}, ∑ y ∈ Y v, if NonEdge D x y then w x * w y else 0 := by
      have hIO_eq : (∑ i : V, ∑ o : V, if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) =
          ∑ x ∈ D.inN {v}, ∑ y ∈ D.outN {v}, if NonEdge D x y then w x * w y else 0 := by
        have hI : D.inN {v} = Finset.univ.filter (fun i => D.adj i v) := by
          ext i; simp [Digraph.mem_inN]
        have hO : D.outN {v} = Finset.univ.filter (fun o => D.adj v o) := by
          ext o; simp [Digraph.mem_outN]
        rw [hI, hO, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hiv : D.adj i v
        · simp only [hiv, true_and, ↓reduceIte]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun o _ => by by_cases hvo : D.adj v o <;> simp [hvo]
        · simp [hiv]
      rw [hIO_eq]
      refine Finset.sum_le_sum fun x _ => ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg hout_sub fun y _ _ => ?_
      split_ifs
      · exact mul_nonneg (hw x) (hw y)
      · exact le_rfl
    linarith [hv_term, hIO_le]
  -- Step 3: Exact triple-sum reindexing: `∑ v, w v * e_w(Y v, X v) = ∑ x, w x * γ_w(I x, O x)`.
  have htriple : (∑ v : V, w v * cutArcWeight D (fun a b => w a * w b) (Y v) (X v)) =
      ∑ x : V, w x * ∑ i : V, ∑ o : V,
        if D.adj i x ∧ D.adj x o ∧ NonEdge D i o then w i * w o else 0 := by
    simp_rw [hback_eq, Finset.mul_sum]
    have hmul : ∀ v y x : V,
        w v * (if D.adj y x ∧ D.adj x v ∧ NonEdge D y v then w y * w x else 0) =
          if D.adj y x ∧ D.adj x v ∧ NonEdge D y v then w x * (w y * w v) else 0 := fun v y x => by
      split_ifs <;> ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    have hswap : (∑ y : V, ∑ v : V, ∑ x : V,
          if D.adj y x ∧ D.adj x v ∧ NonEdge D y v then w x * (w y * w v) else 0) =
        ∑ y : V, ∑ x : V, ∑ v : V,
          if D.adj y x ∧ D.adj x v ∧ NonEdge D y v then w x * (w y * w v) else 0 :=
      Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  -- Step 4: Multiply `hnon_ge` by `w v ≥ 0` and sum over `v`.
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hnon_ge v) (hw v)
  have hlhs : (∑ v : V, w v * ((∑ i : V, ∑ o : V,
        if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
        w v * ∑ r ∈ nonNbhd D v, w r)) =
      (∑ v : V, w v * ∑ i : V, ∑ o : V,
        if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
      ∑ v : V, (w v) ^ 2 * ∑ r ∈ nonNbhd D v, w r := by
    have hrew : ∀ v : V, w v * ((∑ i : V, ∑ o : V,
          if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
          w v * ∑ r ∈ nonNbhd D v, w r) =
        w v * (∑ i : V, ∑ o : V,
          if D.adj i v ∧ D.adj v o ∧ NonEdge D i o then w i * w o else 0) +
        (w v) ^ 2 * ∑ r ∈ nonNbhd D v, w r := fun v => by ring
    simp_rw [hrew, Finset.sum_add_distrib]
  linarith [htriple, hlhs, hsum]

/-- **Arbitrary Vertex-Weighted Triangle-Free Feedback-Arc Non-Edge Theorem:**
For EVERY finite `QFree D 3` digraph `D` and EVERY nonnegative vertex weight `w : V → ℝ`,
`fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w`. -/
theorem qFree3_vertexWeighted_fas_le_nonEdgeWeight {D : Digraph V} (hQ : QFree D 3)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : Digraph W)
      (wH : W → ℝ), Fintype.card W = n → QFree H 3 → (∀ v, 0 ≤ wH v) →
      fasWeight H (fun u v => wH u * wH v) ≤ nonEdgeWeight H wH from
    h (Fintype.card V) D w rfl hQ hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ H wH hcard hQH hwH
    by_cases hsmall : n ≤ 1
    · have h0 : IsFeedbackArcSet H ∅ := by
        rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
        intro u v huv _
        have heq : u = v := Fintype.card_le_one_iff.1 (by omega) u v
        exact H.loopless u (heq ▸ huv.1)
      have hfas0 : fasWeight H (fun u v => wH u * wH v) ≤ 0 := by
        simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := fun u v => wH u * wH v) h0
      exact hfas0.trans (nonEdgeWeight_nonneg H hwH)
    · by_cases hsum0 : ∑ v : W, wH v = 0
      · have hw0 : ∀ v : W, wH v = 0 := fun v =>
          (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hwH u).1 hsum0 v (Finset.mem_univ v)
        have hfas0 : fasWeight H (fun u v => wH u * wH v) ≤ 0 := by
          have hle := fasWeight_le_of_isFeedbackArcSet (c := fun u v => wH u * wH v)
            (isFeedbackArcSet_arcSet H)
          have hzero : arcWeightSum (arcSet H) (fun u v => wH u * wH v) = 0 := by
            unfold arcWeightSum
            exact Finset.sum_eq_zero fun e _ => by simp [hw0 e.1]
          linarith
        exact hfas0.trans (nonEdgeWeight_nonneg H hwH)
      · have hsum_pos : 0 < ∑ v : W, wH v :=
          lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hwH v) (Ne.symm hsum0)
        by_cases hsink : ∃ s : W, ∀ u : W, ¬ H.adj s u
        · rcases hsink with ⟨s, hs⟩
          let U : Finset W := Finset.univ.erase s
          have hcardU : Fintype.card {x : W // x ∈ U} < n := by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ s),
              Finset.card_univ, hcard]
            omega
          have hih := ih (Fintype.card {x : W // x ∈ U}) hcardU (H.induce U) (fun x => wH x.1)
            rfl (qFree_induce hQH U) (fun x => hwH x.1)
          rw [fasWeight_delete_sink H (fun u v => mul_nonneg (hwH u) (hwH v)) hs]
          exact hih.trans (nonEdgeWeight_induce_le H hwH U)
        · push Not at hsink
          have hOr : IsOriented H := isOriented_of_qFree (by omega) hQH
          let X : W → Finset W := fun v => insert v (H.inN {v})
          let Y : W → Finset W := fun v => Finset.univ \ X v
          have hdc := qFree3_cut_doubleCount_ineq hQH hwH
          have hslack : 0 ≤ ∑ v : W, (wH v) ^ 2 * ∑ r ∈ nonNbhd H v, wH r :=
            Finset.sum_nonneg fun v _ =>
              mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ => hwH r)
          have hsum_le : (∑ v : W, wH v * cutArcWeight H (fun a b => wH a * wH b) (Y v) (X v)) ≤
              ∑ v : W, wH v * cutNonEdgeWeight H wH (X v) (Y v) := by
            linarith
          have hex : ∃ v₀ : W, cutArcWeight H (fun a b => wH a * wH b) (Y v₀) (X v₀) ≤
              cutNonEdgeWeight H wH (X v₀) (Y v₀) := by
            by_contra hno
            push Not at hno
            have hpos_v : ∃ v : W, 0 < wH v := by
              by_contra hzero
              push Not at hzero
              have : ∑ v : W, wH v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hzero v) (hwH v)
              linarith
            obtain ⟨v₁, hv₁⟩ := hpos_v
            have hstrict : ∑ v : W, wH v * cutNonEdgeWeight H wH (X v) (Y v) <
                ∑ v : W, wH v * cutArcWeight H (fun a b => wH a * wH b) (Y v) (X v) := by
              refine Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (le_of_lt (hno v)) (hwH v)) ?_
              exact ⟨v₁, Finset.mem_univ v₁, mul_lt_mul_of_pos_left (hno v₁) hv₁⟩
            linarith
          obtain ⟨v₀, hv₀⟩ := hex
          have hX_ne : (X v₀).Nonempty := ⟨v₀, Finset.mem_insert_self v₀ _⟩
          have hY_ne : (Y v₀).Nonempty := by
            obtain ⟨u, hu⟩ := hsink v₀
            refine ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, ?_⟩⟩
            simp only [X, Finset.mem_insert, Digraph.mem_inN, Finset.mem_singleton, exists_eq_left,
              not_or]
            exact ⟨fun heq => H.loopless v₀ (heq ▸ hu), hOr v₀ u hu⟩
          have hdisj : Disjoint (X v₀) (Y v₀) := disjoint_sdiff_self_right
          have huniv : X v₀ ∪ Y v₀ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
          have hcard_sum : (X v₀).card + (Y v₀).card = n := by
            rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, hcard]
          have hcardX : Fintype.card {x : W // x ∈ X v₀} < n := by
            rw [Fintype.card_coe]
            have hYpos := Finset.card_pos.2 hY_ne
            omega
          have hcardY : Fintype.card {y : W // y ∈ Y v₀} < n := by
            rw [Fintype.card_coe]
            have hXpos := Finset.card_pos.2 hX_ne
            omega
          have hihX := ih (Fintype.card {x : W // x ∈ X v₀}) hcardX (H.induce (X v₀))
            (fun x => wH x.1) rfl (qFree_induce hQH (X v₀)) (fun x => hwH x.1)
          have hihY := ih (Fintype.card {y : W // y ∈ Y v₀}) hcardY (H.induce (Y v₀))
            (fun y => wH y.1) rfl (qFree_induce hQH (Y v₀)) (fun y => hwH y.1)
          have hpart := fasWeight_partition_le H (fun a b => mul_nonneg (hwH a) (hwH b)) hdisj huniv
          have hne_part := nonEdgeWeight_partition H wH hdisj huniv
          linarith

/-- Ordering-witness form of `qFree3_vertexWeighted_fas_le_nonEdgeWeight`. -/
theorem qFree3_vertexWeighted_exists_ordering_le_nonEdgeWeight {D : Digraph V} (hQ : QFree D 3)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      backArcWeight D σ (fun u v => w u * w v) ≤ nonEdgeWeight D w := by
  obtain ⟨σ, hσ⟩ := (fasWeight_eq_min_backArcWeight (D := D)
    (fun u v => mul_nonneg (hw u) (hw v))).2
  exact ⟨σ, hσ.le.trans (qFree3_vertexWeighted_fas_le_nonEdgeWeight hQ hw)⟩

/-- **Strict Vertex-Weighted Triangle-Free Bound:**
Whenever every vertex weight is strictly positive (`0 < w v`) and `D` has at least one non-edge
(`0 < nonEdgeWeight D w`), the inequality is STRICT:
`fasWeight D (fun u v => w u * w v) < nonEdgeWeight D w`. -/
theorem qFree3_vertexWeighted_fas_lt_nonEdgeWeight {D : Digraph V} (hQ : QFree D 3)
    {w : V → ℝ} (hw : ∀ v : V, 0 < w v) (hne : 0 < nonEdgeWeight D w) :
    fasWeight D (fun u v => w u * w v) < nonEdgeWeight D w := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : Digraph W)
      (wH : W → ℝ), Fintype.card W = n → QFree H 3 → (∀ v, 0 < wH v) →
      0 < nonEdgeWeight H wH →
      fasWeight H (fun u v => wH u * wH v) < nonEdgeWeight H wH from
    h (Fintype.card V) D w rfl hQ hw hne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ H wH hcard hQH hwH hneH
    have hw_nn : ∀ v : W, 0 ≤ wH v := fun v => le_of_lt (hwH v)
    by_cases hsink : ∃ s : W, ∀ u : W, ¬ H.adj s u
    · rcases hsink with ⟨s, hs⟩
      let U : Finset W := Finset.univ.erase s
      have hcardU : Fintype.card {x : W // x ∈ U} < n := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ s),
          Finset.card_univ, hcard]
        have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨s⟩
        omega
      rw [fasWeight_delete_sink H (fun u v => mul_nonneg (hw_nn u) (hw_nn v)) hs]
      by_cases hneU : 0 < nonEdgeWeight (H.induce U) (fun x => wH x.1)
      · exact (ih (Fintype.card {x : W // x ∈ U}) hcardU (H.induce U) (fun x => wH x.1)
          rfl (qFree_induce hQH U) (fun x => hwH x.1) hneU).trans_le
          (nonEdgeWeight_induce_le H hw_nn U)
      · have hleU : nonEdgeWeight (H.induce U) (fun x => wH x.1) ≤ 0 := le_of_not_gt hneU
        exact (qFree3_vertexWeighted_fas_le_nonEdgeWeight (qFree_induce hQH U)
          (fun x => hw_nn x.1)).trans_lt (hleU.trans_lt hneH)
    · push Not at hsink
      have hOr : IsOriented H := isOriented_of_qFree (by omega) hQH
      let X : W → Finset W := fun v => insert v (H.inN {v})
      let Y : W → Finset W := fun v => Finset.univ \ X v
      have hdc := qFree3_cut_doubleCount_ineq hQH hw_nn
      -- Since `0 < nonEdgeWeight H wH`, there exists a non-edge `(u₁, u₂)`, making the slack strictly positive!
      have hslack_pos : 0 < ∑ v : W, (wH v) ^ 2 * ∑ r ∈ nonNbhd H v, wH r := by
        have h2 := two_mul_nonEdgeWeight H wH
        have hex_ne : ∃ u₁ u₂ : W, NonEdge H u₁ u₂ := by
          by_contra hno
          push Not at hno
          have h0 : ∑ u : W, ∑ v : W, (if NonEdge H u v then wH u * wH v else 0) = 0 :=
            Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by simp [hno u v]
          linarith
        obtain ⟨u₁, u₂, hu₁₂⟩ := hex_ne
        have hterm_pos : 0 < (wH u₁) ^ 2 * ∑ r ∈ nonNbhd H u₁, wH r := by
          refine mul_pos (sq_pos_of_pos (hwH u₁)) ?_
          exact Finset.sum_pos (fun r _ => hwH r) ⟨u₂, mem_nonNbhd.2 hu₁₂⟩
        refine Finset.sum_pos' (fun v _ => mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun r _ => hw_nn r)) ⟨u₁, Finset.mem_univ u₁, hterm_pos⟩
      have hsum_lt : (∑ v : W, wH v * cutArcWeight H (fun a b => wH a * wH b) (Y v) (X v)) <
          ∑ v : W, wH v * cutNonEdgeWeight H wH (X v) (Y v) := by
        linarith
      have hex : ∃ v₀ : W, cutArcWeight H (fun a b => wH a * wH b) (Y v₀) (X v₀) <
          cutNonEdgeWeight H wH (X v₀) (Y v₀) := by
        by_contra hno
        push Not at hno
        have hge : ∑ v : W, wH v * cutNonEdgeWeight H wH (X v) (Y v) ≤
            ∑ v : W, wH v * cutArcWeight H (fun a b => wH a * wH b) (Y v) (X v) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hno v) (hw_nn v)
        linarith
      obtain ⟨v₀, hv₀⟩ := hex
      have hdisj : Disjoint (X v₀) (Y v₀) := disjoint_sdiff_self_right
      have huniv : X v₀ ∪ Y v₀ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hleX := qFree3_vertexWeighted_fas_le_nonEdgeWeight (qFree_induce hQH (X v₀))
        (fun x => hw_nn x.1)
      have hleY := qFree3_vertexWeighted_fas_le_nonEdgeWeight (qFree_induce hQH (Y v₀))
        (fun y => hw_nn y.1)
      have hpart := fasWeight_partition_le H (fun a b => mul_nonneg (hw_nn a) (hw_nn b)) hdisj huniv
      have hne_part := nonEdgeWeight_partition H wH hdisj huniv
      linarith

/-- **Triangle-Free Feedback-Arc Non-Edge Theorem:**
Every finite `QFree D 3` digraph `D` satisfies `fasNum D ≤ nonEdgeCount D`. -/
theorem qFree3_fas_le_nonEdgeCount {D : Digraph V} (hQ : QFree D 3) :
    fasNum D ≤ nonEdgeCount D := by
  have h := qFree3_vertexWeighted_fas_le_nonEdgeWeight hQ (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have h1 : fasWeight D (fun _ _ => (1 : ℝ) * 1) = (fasNum D : ℝ) := by
    simpa only [mul_one] using fasWeight_ones_eq_fasNum D
  rw [h1, nonEdgeWeight_ones] at h
  exact_mod_cast h

/-- **Strict Triangle-Free Feedback-Arc Non-Edge Theorem:**
Every finite `QFree D 3` digraph with at least one non-edge satisfies `fasNum D < nonEdgeCount D`. -/
theorem qFree3_fas_lt_nonEdgeCount {D : Digraph V} (hQ : QFree D 3) (hne : 0 < nonEdgeCount D) :
    fasNum D < nonEdgeCount D := by
  have hneR : (0 : ℝ) < nonEdgeWeight D (fun _ => (1 : ℝ)) := by
    rw [nonEdgeWeight_ones]; exact_mod_cast hne
  have h := qFree3_vertexWeighted_fas_lt_nonEdgeWeight hQ (w := fun _ => (1 : ℝ))
    (fun _ => zero_lt_one) hneR
  have h1 : fasWeight D (fun _ _ => (1 : ℝ) * 1) = (fasNum D : ℝ) := by
    simpa only [mul_one] using fasWeight_ones_eq_fasNum D
  rw [h1, nonEdgeWeight_ones] at h
  exact_mod_cast h

/-- Every finite `QFree D 3` tournament is acyclic (`fasNum D = 0`). -/
theorem qFree3_tournament_isAcyclic {D : Digraph V} (hQ : QFree D 3) (hT : IsTournament D) :
    IsAcyclic D := by
  rw [← fasNum_eq_zero_iff_isAcyclic]
  have h0 : nonEdgeCount D = 0 := (nonEdgeCount_eq_zero_iff_isTournament hT.1).2 hT
  have hle := qFree3_fas_le_nonEdgeCount hQ
  omega

/-- **Asymmetric Bilinear Weighted Triangle-Free Bound (via Second-Neighborhood Peeling):**
For every finite `QFree D 3` digraph and ANY two nonnegative vertex weights `a b : V → ℝ`,
`fasWeight D (fun u v => a u * b v) ≤ ∑ u, ∑ v, if NonEdge D u v then a u * b v else 0`. -/
theorem qFree3_asymmetricWeighted_fas_le_orderedNonEdge {D : Digraph V} (hQ : QFree D 3)
    {a b : V → ℝ} (ha : ∀ v : V, 0 ≤ a v) (hb : ∀ v : V, 0 ≤ b v) :
    fasWeight D (fun u v => a u * b v) ≤
      ∑ u : V, ∑ v : V, if NonEdge D u v then a u * b v else 0 := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Fintype W] [DecidableEq W] (H : Digraph W)
      (aH bH : W → ℝ), Fintype.card W = n → QFree H 3 →
      (∀ v, 0 ≤ aH v) → (∀ v, 0 ≤ bH v) →
      fasWeight H (fun u v => aH u * bH v) ≤
        ∑ u : W, ∑ v : W, if NonEdge H u v then aH u * bH v else 0 from
    h (Fintype.card V) D a b rfl hQ ha hb
  intro n
  induction n with
  | zero =>
    intro W _ _ H aH bH hcard _ _ _
    have : IsEmpty W := Fintype.card_eq_zero_iff.1 hcard
    have h0 : IsFeedbackArcSet H ∅ := by
      rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
      intro u; exact (IsEmpty.false u).elim
    have hle : fasWeight H (fun u v => aH u * bH v) ≤ 0 := by
      simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := fun u v => aH u * bH v) h0
    simpa using hle
  | succ m ih =>
    intro W _ _ H aH bH hcard hQH haH hbH
    have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    have hOr : IsOriented H := isOriented_of_qFree (by omega) hQH
    obtain ⟨v₀, hv₀⟩ := exists_real_weighted_secondOutN_ge_outN hOr hbH
    have hsub_ne : secondOutN H v₀ ⊆ nonNbhd H v₀ := secondOutN_subset_nonNbhd hQH v₀
    have hout_le_non : ∑ y ∈ H.outN {v₀}, bH y ≤ ∑ y ∈ nonNbhd H v₀, bH y :=
      hv₀.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_ne fun u _ _ => hbH u)
    let U : Finset W := Finset.univ.erase v₀
    have hdisj : Disjoint U {v₀} := Finset.disjoint_singleton_right.2 (Finset.notMem_erase v₀ _)
    have huniv : U ∪ {v₀} = Finset.univ := by
      ext u; by_cases hu : u = v₀ <;> simp [U, hu]
    have hcardU : Fintype.card {x : W // x ∈ U} = m := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard]
      omega
    have hih := ih (H.induce U) (fun x => aH x.1) (fun x => bH x.1) hcardU
      (qFree_induce hQH U) (fun x => haH x.1) (fun x => hbH x.1)
    have hpart := fasWeight_partition_le H (fun u v => mul_nonneg (haH u) (hbH v)) hdisj huniv
    rw [fasWeight_singleton_eq_zero H (fun u v => mul_nonneg (haH u) (hbH v)) v₀, add_zero] at hpart
    -- Cut arc weight from `{v₀}` to `U` is `aH v₀ * ∑ y ∈ H.outN {v₀}, bH y`.
    have hcut_eq : cutArcWeight H (fun u v => aH u * bH v) {v₀} U =
        aH v₀ * ∑ y ∈ H.outN {v₀}, bH y := by
      unfold cutArcWeight
      rw [Finset.sum_singleton, Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext y
      simp only [Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true,
        Digraph.mem_outN, Finset.mem_singleton, exists_eq_left]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => H.loopless v₀ (heq ▸ h), h⟩⟩
    -- Non-edges from `v₀` into `U` equal `aH v₀ * ∑ y ∈ nonNbhd H v₀, bH y`.
    have hne_v₀ : ∑ y ∈ U, (if NonEdge H v₀ y then aH v₀ * bH y else 0) =
        aH v₀ * ∑ y ∈ nonNbhd H v₀, bH y := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext y
      simp only [Finset.mem_filter, U, Finset.mem_erase, Finset.mem_univ, and_true, mem_nonNbhd]
      exact ⟨fun h => h.2, fun h => ⟨h.1.symm, h⟩⟩
    -- Induced non-edge sum on `U` plus row `v₀` is `≤` total ordered non-edge sum.
    have hind_sum : (∑ x : {z : W // z ∈ U}, ∑ y : {z : W // z ∈ U},
          if NonEdge (H.induce U) x y then aH x.1 * bH y.1 else 0) =
        ∑ u ∈ U, ∑ v ∈ U, if NonEdge H u v then aH u * bH v else 0 := by
      rw [← Finset.sum_attach U, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_attach U, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hiff : NonEdge (H.induce U) u v ↔ NonEdge H u.1 v.1 := by
        unfold NonEdge Digraph.induce
        exact and_congr (Subtype.val_injective.ne_iff).symm Iff.rfl
      simp [hiff]
    have htot_ge : (∑ u ∈ U, ∑ v ∈ U, if NonEdge H u v then aH u * bH v else 0) +
        (∑ y ∈ U, if NonEdge H v₀ y then aH v₀ * bH y else 0) ≤
        ∑ u : W, ∑ v : W, if NonEdge H u v then aH u * bH v else 0 := by
      rw [← huniv, Finset.sum_union hdisj, Finset.sum_singleton]
      have hrow_U : ∀ u ∈ U, (∑ v ∈ U, if NonEdge H u v then aH u * bH v else 0) ≤
          ∑ v ∈ U ∪ {v₀}, if NonEdge H u v then aH u * bH v else 0 := fun u _ =>
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun v _ _ => by
          split_ifs
          · exact mul_nonneg (haH u) (hbH v)
          · exact le_rfl
      have hrow_v₀ : (∑ y ∈ U, if NonEdge H v₀ y then aH v₀ * bH y else 0) ≤
          ∑ y ∈ U ∪ {v₀}, if NonEdge H v₀ y then aH v₀ * bH y else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun y _ _ => by
          split_ifs
          · exact mul_nonneg (haH v₀) (hbH y)
          · exact le_rfl
      linarith [Finset.sum_le_sum hrow_U, hrow_v₀]
    have hmul : aH v₀ * ∑ y ∈ H.outN {v₀}, bH y ≤ aH v₀ * ∑ y ∈ nonNbhd H v₀, bH y :=
      mul_le_mul_of_nonneg_left hout_le_non (haH v₀)
    linarith [hpart, hcut_eq, hih, hind_sum, hne_v₀, htot_ge, hmul]

end TriangleFreeBounds

/-! ## Section 4: Sharp Half-Bounds (`2 * β ≤ γ`) & Exact Extremal Sharpness Witnesses -/

section SharpHalfBounds

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A finite digraph `D` is bipartite on `(A, B)` if `A` and `B` form a disjoint partition of `V`
into two independent sets. -/
def IsBipartite (D : Digraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.univ ∧ D.IsIndep A ∧ D.IsIndep B

omit [Fintype V] [DecidableEq V] in
/-- An independent subset induces an acyclic subdigraph with zero `fasWeight` (for `c ≥ 0`). -/
private lemma fasWeight_induce_eq_zero_of_isIndep {D : Digraph V} {S : Finset V}
    (hS : D.IsIndep S) {c : V → V → ℝ} (hc : ∀ u v : V, 0 ≤ c u v) :
    fasWeight (D.induce S) (fun u v => c u.1 v.1) = 0 := by
  have h0 : IsFeedbackArcSet (D.induce S) ∅ := by
    rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
    intro x y hxy _
    exact hS x.1 x.2 y.1 y.2 hxy.1
  apply le_antisymm
  · simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := fun u v => c u.1 v.1) h0
  · exact fasWeight_nonneg fun x y => hc x.1 y.1

/-- One-sided greedy peeling bound on a bipartite oriented digraph: keeping a single anchor `a₀ ∈ A`
with `B` (which induces an acyclic star) and placing every other `a ∈ A \ {a₀}` before or after
`{a₀} ∪ B` yields `2 * fasWeight D (w ⊗ w) ≤ w(A \ {a₀}) * w(B)`. -/
private lemma bipartite_peel_side_le {D : Digraph V} (hOr : IsOriented D)
    {A B : Finset V} (hBip : IsBipartite D A B) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    {a₀ : V} (ha₀ : a₀ ∈ A) :
    2 * fasWeight D (fun u v => w u * w v) ≤ (∑ a ∈ A.erase a₀, w a) * ∑ b ∈ B, w b := by
  rcases hBip with ⟨hAB_disj, hAB_univ, hA_ind, hB_ind⟩
  have hwc : ∀ u v : V, 0 ≤ w u * w v := fun u v => mul_nonneg (hw u) (hw v)
  let A' : Finset V := A.erase a₀
  let A₁ : Finset V := A'.filter fun a => (∑ b ∈ D.inN {a}, w b) ≤ ∑ b ∈ D.outN {a}, w b
  let A₂ : Finset V := A' \ A₁
  let M : Finset V := insert a₀ B
  have ha₀_notB : a₀ ∉ B := Finset.disjoint_left.1 hAB_disj ha₀
  have hA₁_sub : A₁ ⊆ A := (Finset.filter_subset _ _).trans (Finset.erase_subset a₀ A)
  have hA₂_sub : A₂ ⊆ A := Finset.sdiff_subset.trans (Finset.erase_subset a₀ A)
  have hA₁₂_disj : Disjoint A₁ A₂ := disjoint_sdiff_self_right
  have hA₁₂_union : A₁ ∪ A₂ = A' := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hA'_disj_M : Disjoint A' M := by
    rw [Finset.disjoint_left]
    intro a ha haM
    rcases Finset.mem_insert.1 haM with rfl | haB
    · exact (Finset.mem_erase.1 ha).1 rfl
    · exact Finset.disjoint_left.1 hAB_disj (Finset.mem_erase.1 ha).2 haB
  have hA₁_disj_M : Disjoint A₁ M := Disjoint.mono_left (Finset.filter_subset _ _) hA'_disj_M
  have hA₂_disj_M : Disjoint A₂ M := Disjoint.mono_left Finset.sdiff_subset hA'_disj_M
  have hA₁M_disj_A₂ : Disjoint (A₁ ∪ M) A₂ :=
    Finset.disjoint_union_left.2 ⟨hA₁₂_disj, hA₂_disj_M.symm⟩
  have hA₁MA₂_univ : (A₁ ∪ M) ∪ A₂ = Finset.univ := by
    ext v
    have hv : v ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases Finset.mem_union.1 hv with hvA | hvB
    · by_cases hveq : v = a₀
      · exact Or.inl (Or.inr (hveq ▸ Finset.mem_insert_self a₀ B))
      · have hvA' : v ∈ A' := Finset.mem_erase.2 ⟨hveq, hvA⟩
        have hv12 : v ∈ A₁ ∪ A₂ := hA₁₂_union ▸ hvA'
        rcases Finset.mem_union.1 hv12 with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
    · exact Or.inl (Or.inr (Finset.mem_insert_of_mem hvB))
  -- Step 1: `D.induce M` (star `{a₀} ∪ B`) is acyclic, hence has `fasWeight = 0`.
  have hM_acyc : IsAcyclic (D.induce M) := by
    let rk : {x : V // x ∈ M} → ℕ := fun x =>
      if x.1 = a₀ then 1 else if D.adj x.1 a₀ then 0 else 2
    refine isAcyclic_of_strictOrder rk fun x y hxy => ?_
    have hxyD : D.adj x.1 y.1 := hxy
    rcases Finset.mem_insert.1 x.2 with hx0 | hxB
    · rcases Finset.mem_insert.1 y.2 with hy0 | hyB
      · rw [hx0, hy0] at hxyD; exact (D.loopless a₀ hxyD).elim
      · have hyne : y.1 ≠ a₀ := fun h => ha₀_notB (h ▸ hyB)
        have hnotback : ¬ D.adj y.1 a₀ := hOr a₀ y.1 (hx0 ▸ hxyD)
        simp [rk, hx0, hyne, hnotback]
    · rcases Finset.mem_insert.1 y.2 with hy0 | hyB
      · have hxne : x.1 ≠ a₀ := fun h => ha₀_notB (h ▸ hxB)
        have hxa : D.adj x.1 a₀ := hy0 ▸ hxyD
        simp [rk, hxne, hxa, hy0]
      · exact (hB_ind x.1 hxB y.1 hyB hxyD).elim
  have hM_fas : fasWeight (D.induce M) (fun u v => w u.1 * w v.1) = 0 := by
    have h0 : IsFeedbackArcSet (D.induce M) ∅ := by
      have heq : deleteArcs (D.induce M) ∅ = D.induce M := by ext x y; simp [deleteArcs]
      rwa [IsFeedbackArcSet, heq]
    apply le_antisymm
    · simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := fun u v => w u.1 * w v.1) h0
    · exact fasWeight_nonneg fun u v => hwc u.1 v.1
  -- Step 2: Apply `fasWeight_partition_le` to `(A₁ ∪ M, A₂)` and then `(A₁, M)` inside `A₁ ∪ M`.
  have hpart1 := fasWeight_partition_le D hwc hA₁M_disj_A₂ hA₁MA₂_univ
  have hA₂_fas : fasWeight (D.induce A₂) (fun u v => w u.1 * w v.1) = 0 :=
    fasWeight_induce_eq_zero_of_isIndep (D.isIndep_subset hA_ind hA₂_sub) hwc
  -- Inside `D.induce (A₁ ∪ M)`, partition into `A₁` and `M`.
  let U := A₁ ∪ M
  let X₁ : Finset {v : V // v ∈ U} := Finset.univ.filter fun x => x.1 ∈ A₁
  let X₂ : Finset {v : V // v ∈ U} := Finset.univ.filter fun x => x.1 ∈ M
  have hX_disj : Disjoint X₁ X₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.1 hA₁_disj_M (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hx2).2
  have hX_univ : X₁ ∪ X₂ = Finset.univ := by
    ext x
    simp only [Finset.mem_union, X₁, X₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.1 x.2
  have hpart2 := fasWeight_partition_le (D.induce U) (fun u v => hwc u.1 v.1) hX_disj hX_univ
  have hX₁_fas : fasWeight ((D.induce U).induce X₁) (fun u v => w u.1.1 * w v.1.1) = 0 := by
    refine fasWeight_induce_eq_zero_of_isIndep (D := D.induce U) (S := X₁)
      (c := fun u v => w u.1 * w v.1) ?_ (fun u v => hwc u.1 v.1)
    intro x hx y hy hxy
    exact hA_ind x.1 (hA₁_sub (Finset.mem_filter.1 hx).2) y.1 (hA₁_sub (Finset.mem_filter.1 hy).2) hxy
  have hX₂_fas : fasWeight ((D.induce U).induce X₂) (fun u v => w u.1.1 * w v.1.1) = 0 := by
    let eM : {x : {v : V // v ∈ U} // x ∈ X₂} ≃ {v : V // v ∈ M} :=
      { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
        invFun := fun y => ⟨⟨y.1, Finset.mem_union_right A₁ y.2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩⟩
        left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := fun y => by apply Subtype.ext; rfl }
    have hcomap : (D.induce U).induce X₂ = (D.induce M).comap eM := by ext x y; rfl
    rw [hcomap]
    exact (fasWeight_comap (D.induce M) eM (c := fun u v => w u.1 * w v.1)
      (fun u v => hwc u.1 v.1)).trans hM_fas
  have hcut2_eq : cutArcWeight (D.induce U) (fun u v => w u.1 * w v.1) X₂ X₁ =
      cutArcWeight D (fun u v => w u * w v) M A₁ := by
    unfold cutArcWeight
    refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.1 hx).2
    · intro x _ y _ h; exact Subtype.ext h
    · intro v hv
      exact ⟨⟨v, Finset.mem_union_right A₁ hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
    · intro x _
      refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
      · intro y hy; exact (Finset.mem_filter.1 hy).2
      · intro y _ z _ h; exact Subtype.ext h
      · intro u hu
        exact ⟨⟨u, Finset.mem_union_left M hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, rfl⟩
      · intro y _; rfl
  -- Step 3: Simplify `cutArcWeight M A₁` and `cutArcWeight A₂ (A₁ ∪ M)` using independence of `A`.
  have hcut_MA₁ : cutArcWeight D (fun u v => w u * w v) M A₁ =
      ∑ a ∈ A₁, w a * ∑ b ∈ D.inN {a}, w b := by
    unfold cutArcWeight
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hfilt : M.filter (fun b => D.adj b a) = D.inN {a} := by
      refine Finset.ext fun b => ?_
      simp only [Finset.mem_filter, Digraph.mem_inN, Finset.mem_singleton, exists_eq_left]
      constructor
      · exact fun h => h.2
      · intro hba
        refine ⟨?_, hba⟩
        have hbU : b ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ b
        rcases Finset.mem_union.1 hbU with hbA | hbB
        · exact (hA_ind b hbA a (hA₁_sub ha) hba).elim
        · exact Finset.mem_insert_of_mem hbB
    rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => mul_comm (w b) (w a)
  have hcut_A₂U : cutArcWeight D (fun u v => w u * w v) A₂ U =
      ∑ a ∈ A₂, w a * ∑ b ∈ D.outN {a}, w b := by
    unfold cutArcWeight
    refine Finset.sum_congr rfl fun a ha => ?_
    have hfilt : U.filter (fun b => D.adj a b) = D.outN {a} := by
      refine Finset.ext fun b => ?_
      simp only [Finset.mem_filter, Digraph.mem_outN, Finset.mem_singleton, exists_eq_left]
      constructor
      · exact fun h => h.2
      · intro hab
        refine ⟨?_, hab⟩
        have hbU : b ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ b
        rcases Finset.mem_union.1 hbU with hbA | hbB
        · exact (hA_ind a (hA₂_sub ha) b hbA hab).elim
        · exact Finset.mem_union_right A₁ (Finset.mem_insert_of_mem hbB)
    rw [← Finset.sum_filter, hfilt, Finset.mul_sum]
  -- Step 4: For every `a ∈ A`, `inN {a}` and `outN {a}` are disjoint subsets of `B`.
  have hdeg_le : ∀ a ∈ A, (∑ b ∈ D.inN {a}, w b) + (∑ b ∈ D.outN {a}, w b) ≤ ∑ b ∈ B, w b := by
    intro a ha
    have hdisj_io : Disjoint (D.inN {a}) (D.outN {a}) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      have hba : D.adj b a := by simpa [Digraph.mem_inN] using hb1
      have hab : D.adj a b := by simpa [Digraph.mem_outN] using hb2
      exact hOr a b hab hba
    have hsub_B : D.inN {a} ∪ D.outN {a} ⊆ B := by
      intro b hb
      have hbU : b ∈ A ∪ B := hAB_univ ▸ Finset.mem_univ b
      rcases Finset.mem_union.1 hbU with hbA | hbB
      · rcases Finset.mem_union.1 hb with h1 | h2
        · exact (hA_ind b hbA a ha (by simpa [Digraph.mem_inN] using h1)).elim
        · exact (hA_ind a ha b hbA (by simpa [Digraph.mem_outN] using h2)).elim
      · exact hbB
    rw [← Finset.sum_union hdisj_io]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun b _ _ => hw b
  have hA₁_bound : 2 * ∑ a ∈ A₁, w a * ∑ b ∈ D.inN {a}, w b ≤
      ∑ a ∈ A₁, w a * ∑ b ∈ B, w b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have hcond : (∑ b ∈ D.inN {a}, w b) ≤ ∑ b ∈ D.outN {a}, w b := (Finset.mem_filter.1 ha).2
    have hsum := hdeg_le a (hA₁_sub ha)
    nlinarith [hw a]
  have hA₂_bound : 2 * ∑ a ∈ A₂, w a * ∑ b ∈ D.outN {a}, w b ≤
      ∑ a ∈ A₂, w a * ∑ b ∈ B, w b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have hnot : ¬ (∑ b ∈ D.inN {a}, w b) ≤ ∑ b ∈ D.outN {a}, w b := by
      intro hle
      exact (Finset.mem_sdiff.1 ha).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 ha).1, hle⟩)
    have hsum := hdeg_le a (hA₂_sub ha)
    nlinarith [hw a]
  have hsum_A' : (∑ a ∈ A₁, w a * ∑ b ∈ B, w b) + (∑ a ∈ A₂, w a * ∑ b ∈ B, w b) =
      (∑ a ∈ A', w a) * ∑ b ∈ B, w b := by
    rw [← Finset.sum_union hA₁₂_disj, hA₁₂_union, ← Finset.sum_mul]
  linarith [hpart1, hA₂_fas, hpart2, hX₁_fas, hX₂_fas, hcut2_eq, hcut_MA₁, hcut_A₂U,
    hA₁_bound, hA₂_bound, hsum_A']

omit [Fintype V] in
/-- Lower bound on `2 * nonEdgeWeight (D.induce S)` for an independent set `S` with maximum-weight
vertex `s₀ ∈ S`: `w(S) * w(S \ {s₀}) ≤ 2 * nonEdgeWeight (D.induce S)`. -/
private lemma indep_two_mul_nonEdgeWeight_ge {D : Digraph V} {S : Finset V}
    (hS : D.IsIndep S) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    {s₀ : V} (hs₀ : s₀ ∈ S) (hmax : ∀ s ∈ S, w s ≤ w s₀) :
    (∑ s ∈ S.erase s₀, w s) * (∑ s ∈ S, w s) ≤
      2 * nonEdgeWeight (D.induce S) (fun x => w x.1) := by
  rw [two_mul_nonEdgeWeight_induce]
  have hpair : ∀ u ∈ S, ∑ v ∈ S, (if NonEdge D u v then w u * w v else 0) =
      w u * (∑ v ∈ S, w v) - (w u) ^ 2 := by
    intro u hu
    have hrew : ∀ v ∈ S, (if NonEdge D u v then w u * w v else 0) =
        w u * w v - (if u = v then (w u) ^ 2 else 0) := fun v hv => by
      by_cases huv : u = v
      · subst huv; simp [NonEdge, sq]
      · have hne : NonEdge D u v := ⟨huv, hS u hu v hv, hS v hv u hu⟩
        simp [huv, hne]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq S u]
    simp [hu]
  rw [Finset.sum_congr rfl hpair, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsq_le : ∑ u ∈ S, (w u) ^ 2 ≤ w s₀ * ∑ u ∈ S, w u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have h1 := hmax u hu
    have h2 := hw u
    nlinarith
  have herase : (∑ s ∈ S.erase s₀, w s) + w s₀ = ∑ s ∈ S, w s :=
    Finset.sum_erase_add S w hs₀
  have hS_nn : 0 ≤ ∑ s ∈ S, w s := Finset.sum_nonneg fun s _ => hw s
  nlinarith

/-- **Arbitrary Vertex-Weighted Bipartite Half-Deficit Theorem:**
For EVERY finite oriented bipartite digraph `D` and EVERY nonnegative vertex weight `w : V → ℝ`,
`2 * fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w`. -/
theorem bipartite_vertexWeighted_two_mul_fas_le_nonEdgeWeight {D : Digraph V} (hOr : IsOriented D)
    {A B : Finset V} (hBip : IsBipartite D A B) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    2 * fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨a₀, ha₀, hmaxA⟩ := A.exists_max_image w hA
      obtain ⟨b₀, hb₀, hmaxB⟩ := B.exists_max_image w hB
      have hBip_sym : IsBipartite D B A :=
        ⟨hBip.1.symm, by rw [Finset.union_comm]; exact hBip.2.1, hBip.2.2.2, hBip.2.2.1⟩
      have h1 := bipartite_peel_side_le hOr hBip hw ha₀
      have h2 := bipartite_peel_side_le hOr hBip_sym hw hb₀
      have hneA := indep_two_mul_nonEdgeWeight_ge hBip.2.2.1 hw ha₀ hmaxA
      have hneB := indep_two_mul_nonEdgeWeight_ge hBip.2.2.2 hw hb₀ hmaxB
      have hpart := nonEdgeWeight_partition D w hBip.1 hBip.2.1
      have hcut_nn : 0 ≤ cutNonEdgeWeight D w A B :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact mul_nonneg (hw a) (hw b)
          · exact le_rfl
      set m : ℝ := 2 * fasWeight D (fun u v => w u * w v)
      set WA : ℝ := ∑ a ∈ A, w a
      set WB : ℝ := ∑ b ∈ B, w b
      set X : ℝ := ∑ a ∈ A.erase a₀, w a
      set Y : ℝ := ∑ b ∈ B.erase b₀, w b
      have hm_nn : 0 ≤ m := mul_nonneg (by norm_num) (fasWeight_nonneg fun u v => mul_nonneg (hw u) (hw v))
      have hX_nn : 0 ≤ X := Finset.sum_nonneg fun a _ => hw a
      have hY_nn : 0 ≤ Y := Finset.sum_nonneg fun b _ => hw b
      have hWA_nn : 0 ≤ WA := Finset.sum_nonneg fun a _ => hw a
      have hWB_nn : 0 ≤ WB := Finset.sum_nonneg fun b _ => hw b
      have hgamma_ge : (X * WA + Y * WB) / 2 ≤ nonEdgeWeight D w := by linarith
      have hm_sq : m ^ 2 ≤ ((X * WA + Y * WB) / 2) ^ 2 := by
        have hmul : m * m ≤ (X * WB) * (Y * WA) :=
          mul_le_mul h1 h2 hm_nn (mul_nonneg hX_nn hWB_nn)
        have hamgm : (X * WA) * (Y * WB) ≤ ((X * WA + Y * WB) / 2) ^ 2 := by
          nlinarith [sq_nonneg (X * WA - Y * WB)]
        nlinarith
      have havg_nn : 0 ≤ (X * WA + Y * WB) / 2 := by
        nlinarith [mul_nonneg hX_nn hWA_nn, mul_nonneg hY_nn hWB_nn]
      have hm_le : m ≤ (X * WA + Y * WB) / 2 := by nlinarith
      exact hm_le.trans hgamma_ge
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      have hAuniv : A = Finset.univ := by simpa using hBip.2.1
      have h0 : IsFeedbackArcSet D ∅ := by
        rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
        intro u v huv _
        exact hBip.2.2.1 u (hAuniv ▸ Finset.mem_univ u) v (hAuniv ▸ Finset.mem_univ v) huv.1
      have hfas0 : fasWeight D (fun u v => w u * w v) ≤ 0 := by
        simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := fun u v => w u * w v) h0
      linarith [nonEdgeWeight_nonneg D hw]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have hBuniv : B = Finset.univ := by simpa using hBip.2.1
    have h0 : IsFeedbackArcSet D ∅ := by
      rw [IsFeedbackArcSet, isAcyclic_iff_no_return_reach]
      intro u v huv _
      exact hBip.2.2.2 u (hBuniv ▸ Finset.mem_univ u) v (hBuniv ▸ Finset.mem_univ v) huv.1
    have hfas0 : fasWeight D (fun u v => w u * w v) ≤ 0 := by
      simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet (c := fun u v => w u * w v) h0
    linarith [nonEdgeWeight_nonneg D hw]

/-- **Unweighted Bipartite Half-Deficit Theorem:**
Every finite oriented bipartite digraph satisfies `2 * fasNum D ≤ nonEdgeCount D`. -/
theorem bipartite_two_mul_fas_le_nonEdgeCount {D : Digraph V} (hOr : IsOriented D)
    {A B : Finset V} (hBip : IsBipartite D A B) :
    2 * fasNum D ≤ nonEdgeCount D := by
  have h := bipartite_vertexWeighted_two_mul_fas_le_nonEdgeWeight hOr hBip
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have h1 : fasWeight D (fun _ _ => (1 : ℝ) * 1) = (fasNum D : ℝ) := by
    simpa only [mul_one] using fasWeight_ones_eq_fasNum D
  rw [h1, nonEdgeWeight_ones] at h
  exact_mod_cast h

/-- A digraph is complete multipartite with part assignment `col : V → ι` if vertices in the same
part are non-adjacent and vertices in distinct parts are adjacent in one direction. -/
def IsCompleteMultipartite {ι : Type*} (D : Digraph V) (col : V → ι) : Prop :=
  (∀ u v : V, col u = col v → ¬ D.adj u v) ∧
  (∀ u v : V, col u ≠ col v → D.adj u v ∨ D.adj v u)

omit [Fintype V] [DecidableEq V] in
/-- Helper: extract a periodic sequence `f : ℕ → V` of period `k ≥ 1` from `ReachIn D k v₀ v₀`. -/
private lemma reachIn_to_periodic {D : Digraph V} {k : ℕ} (hk : 1 ≤ k) {v₀ : V}
    (hcyc : ReachIn D k v₀ v₀) :
    ∃ f : ℕ → V, (∀ i : ℕ, f (i + k) = f i) ∧ ∀ i : ℕ, D.adj (f i) (f (i + 1)) := by
  have hpath : ∀ (m : ℕ) (a b : V), ReachIn D m a b →
      ∃ g : ℕ → V, g 0 = a ∧ g m = b ∧ ∀ i < m, D.adj (g i) (g (i + 1)) := by
    intro m
    induction m with
    | zero =>
      intro a b h
      rw [ReachIn] at h
      exact ⟨fun _ => a, rfl, h, fun i hi => by omega⟩
    | succ m ih =>
      intro a b ⟨w, haw, hwb⟩
      obtain ⟨g, hg0, hgm, hgstep⟩ := ih w b hwb
      refine ⟨fun i => if i = 0 then a else g (i - 1), rfl, by simp [hgm], fun i hi => ?_⟩
      cases i with
      | zero => simpa [hg0] using haw
      | succ j =>
        have hj : j < m := by omega
        simpa using hgstep j hj
  obtain ⟨g, hg0, hgk, hgstep⟩ := hpath k v₀ v₀ hcyc
  let f : ℕ → V := fun i => g (i % k)
  refine ⟨f, fun i => by simp [f, Nat.add_mod_right], fun i => ?_⟩
  have hlt : i % k < k := Nat.mod_lt i (by omega)
  have hstep_mod : (i + 1) % k = (i % k + 1) % k := by
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  by_cases hlast : i % k + 1 = k
  · have hmod : (i + 1) % k = 0 := by
      rw [hstep_mod, hlast, Nat.mod_self]
    have hstep := hgstep (i % k) hlt
    rw [hlast, hgk, ← hg0] at hstep
    simpa [f, hmod] using hstep
  · have hlt' : i % k + 1 < k := by omega
    have hmod : (i + 1) % k = i % k + 1 := by
      rw [hstep_mod, Nat.mod_eq_of_lt hlt']
    simpa [f, hmod] using hgstep (i % k) hlt

omit [Fintype V] [DecidableEq V] in
/-- Helper: compose steps along a walk function `f` into `ReachIn`. -/
private lemma reachIn_of_walkFun {D : Digraph V} (f : ℕ → V) (hstep : ∀ i, D.adj (f i) (f (i + 1))) :
    ∀ (d i : ℕ), ReachIn D d (f i) (f (i + d))
  | 0, i => rfl
  | d + 1, i => ⟨f (i + 1), hstep i, by
      have := reachIn_of_walkFun f hstep d (i + 1)
      rwa [show i + 1 + d = i + (d + 1) by omega] at this⟩

/-- Core exclusion lemma for `completeMultipartite_qFree3_scc_bipartite`:
if `C` is a 2-colored set containing both colors `α, β` and every vertex outside `{α, β}` is
uniformly oriented relative to `C`, then in a strongly connected complete multipartite `QFree(3)`
digraph no vertex of color outside `{α, β}` can receive arcs from all of `C`. -/
private lemma completeMultipartite_no_sinkSide {ι : Type*} {D : Digraph V} {col : V → ι}
    (hQ : QFree D 3) (hCM : IsCompleteMultipartite D col) (hSC : D.IsStronglyConnected)
    {α β : ι} (hαβ : α ≠ β) {C : Finset V} (hC_cols : ∀ x ∈ C, col x = α ∨ col x = β)
    {xα xβ : V} (hxα : xα ∈ C) (hxα_c : col xα = α) (hxβ : xβ ∈ C) (hxβ_c : col xβ = β)
    (hZ_unif : ∀ z : V, col z ≠ α → col z ≠ β → (∀ x ∈ C, D.adj z x) ∨ (∀ x ∈ C, D.adj x z)) :
    ∀ b : V, col b ≠ α → col b ≠ β → ¬ (∀ x ∈ C, D.adj x b) := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  intro b₀ hb₀α hb₀β hb₀_in
  let A : Finset V := Finset.univ.filter fun z => col z ≠ α ∧ col z ≠ β ∧ ∀ x ∈ C, D.adj z x
  let B : Finset V := Finset.univ.filter fun z => col z ≠ α ∧ col z ≠ β ∧ ∀ x ∈ C, D.adj x z
  have hb₀B : b₀ ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb₀α, hb₀β, hb₀_in⟩
  have hreach_ex : ∃ r : ℕ, ∃ b ∈ B, ∃ x ∈ C, ReachIn D r b x := by
    have hre : D.Reaches b₀ xα := hSC b₀ xα
    have hex : ∃ r : ℕ, ReachIn D r b₀ xα := by
      clear hb₀B hb₀α hb₀β hb₀_in
      induction hre using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, rfl⟩
      | @head p q hpq _ ih =>
        obtain ⟨r, hr⟩ := ih
        exact ⟨r + 1, q, hpq, hr⟩
    obtain ⟨r, hr⟩ := hex
    exact ⟨r, b₀, hb₀B, xα, hxα, hr⟩
  let r := Nat.find hreach_ex
  have hr_spec : ∃ b ∈ B, ∃ x ∈ C, ReachIn D r b x := Nat.find_spec hreach_ex
  have hr_min : ∀ r' < r, ∀ b ∈ B, ∀ x ∈ C, ¬ ReachIn D r' b x := by
    intro r' hr' b hb x hx hre
    exact Nat.find_min hreach_ex hr' ⟨b, hb, x, hx, hre⟩
  obtain ⟨y₀, hy₀B, xEnd, hxEndC, hpath⟩ := hr_spec
  have hy₀_spec := (Finset.mem_filter.1 hy₀B).2
  have hBC_disj : ∀ b ∈ B, b ∉ C := by
    intro b hb hbC
    have hb_cols := (Finset.mem_filter.1 hb).2
    rcases hC_cols b hbC with h | h
    · exact hb_cols.1 h
    · exact hb_cols.2.1 h
  cases hr0 : r with
  | zero =>
    rw [hr0, ReachIn] at hpath
    exact hBC_disj y₀ hy₀B (hpath ▸ hxEndC)
  | succ r₁ =>
    rw [hr0] at hpath
    rcases hpath with ⟨y₁, hy01, hpath1⟩
    cases hr1 : r₁ with
    | zero =>
      rw [hr1, ReachIn] at hpath1
      subst hpath1
      exact hOr y₀ y₁ hy01 (hy₀_spec.2.2 y₁ hxEndC)
    | succ r₂ =>
      rw [hr1] at hpath1
      rcases hpath1 with ⟨y₂, hy12, hpath2⟩
      have hy₁_notB : y₁ ∉ B := fun hy₁B =>
        hr_min (r₂ + 1) (by omega) y₁ hy₁B xEnd hxEndC ⟨y₂, hy12, hpath2⟩
      have hy₁_notA : y₁ ∉ A := fun hy₁A => by
        have hy₁_out := (Finset.mem_filter.1 hy₁A).2.2.2 xα hxα
        have hxα_y0 := hy₀_spec.2.2 xα hxα
        exact hQ 3 (by omega) (le_refl 3) ⟨xα, ⟨y₀, hxα_y0, ⟨y₁, hy01, ⟨xα, hy₁_out, rfl⟩⟩⟩⟩
      have hy₁_col : col y₁ = α ∨ col y₁ = β := by
        by_contra hnot
        push Not at hnot
        rcases hZ_unif y₁ hnot.1 hnot.2 with hA | hB
        · exact hy₁_notA (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot.1, hnot.2, hA⟩)
        · exact hy₁_notB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot.1, hnot.2, hB⟩)
      -- Symmetric contradiction step for `col y₁ = γ₁` with partner color `γ₂ ≠ γ₁`.
      have hstep_contra : ∀ (γ₁ γ₂ : ι) (xγ₂ : V), γ₁ ≠ γ₂ →
          (∀ z : V, col z ≠ γ₁ → col z ≠ γ₂ → (∀ x ∈ C, D.adj z x) ∨ (∀ x ∈ C, D.adj x z)) →
          (∀ z : V, col z ≠ γ₁ → col z ≠ γ₂ → (∀ x ∈ C, D.adj z x) → z ∈ A) →
          (∀ z : V, col z ≠ γ₁ → col z ≠ γ₂ → (∀ x ∈ C, D.adj x z) → z ∈ B) →
          col y₀ ≠ γ₂ → xγ₂ ∈ C → col xγ₂ = γ₂ → col y₁ = γ₁ → False := by
        intro γ₁ γ₂ xγ₂ hγne hZ' hmemA hmemB hy0γ2 hxγ2 hxγ2_c hy1_c
        -- Every `x ∈ C` of color `γ₂` has an arc `x → y₁`.
        have hC_to_y1 : ∀ x ∈ C, col x = γ₂ → D.adj x y₁ := by
          intro x hxC hxc
          have hne_col : col x ≠ col y₁ := by rw [hxc, hy1_c]; exact hγne.symm
          rcases hCM.2 x y₁ hne_col with hfwd | hback
          · exact hfwd
          · have hxy0 : D.adj x y₀ := hy₀_spec.2.2 x hxC
            exact (hQ 3 (by omega) (le_refl 3)
              ⟨x, ⟨y₀, hxy0, ⟨y₁, hy01, ⟨x, hback, rfl⟩⟩⟩⟩).elim
        have hy2_notA : y₂ ∉ A := fun hy2A => by
          have hy2_x : D.adj y₂ xγ₂ := (Finset.mem_filter.1 hy2A).2.2.2 xγ₂ hxγ2
          have hx_y1 : D.adj xγ₂ y₁ := hC_to_y1 xγ₂ hxγ2 hxγ2_c
          exact hQ 3 (by omega) (le_refl 3) ⟨xγ₂, ⟨y₁, hx_y1, ⟨y₂, hy12, ⟨xγ₂, hy2_x, rfl⟩⟩⟩⟩
        have hy2_notB : y₂ ∉ B := fun hy2B =>
          hr_min r₂ (by omega) y₂ hy2B xEnd hxEndC hpath2
        have hy2_col12 : col y₂ = γ₁ ∨ col y₂ = γ₂ := by
          by_contra hnot
          push Not at hnot
          rcases hZ' y₂ hnot.1 hnot.2 with hA | hB
          · exact hy2_notA (hmemA y₂ hnot.1 hnot.2 hA)
          · exact hy2_notB (hmemB y₂ hnot.1 hnot.2 hB)
        have hy2_col : col y₂ = γ₂ := by
          rcases hy2_col12 with h1 | h2
          · exact (hCM.1 y₁ y₂ (hy1_c.trans h1.symm) hy12).elim
          · exact h2
        -- Now `{y₀, y₂}` have distinct colors, so `y₀ → y₂` is forced (giving a shorter walk!).
        have hy0_ne_y2 : col y₀ ≠ col y₂ := by rw [hy2_col]; exact hy0γ2
        rcases hCM.2 y₀ y₂ hy0_ne_y2 with hy02 | hy20
        · exact hr_min (r₂ + 1) (by omega) y₀ hy₀B xEnd hxEndC ⟨y₂, hy02, hpath2⟩
        · exact hQ 3 (by omega) (le_refl 3) ⟨y₀, ⟨y₁, hy01, ⟨y₂, hy12, ⟨y₀, hy20, rfl⟩⟩⟩⟩
      rcases hy₁_col with hy1α | hy1β
      · exact hstep_contra α β xβ hαβ hZ_unif
          (fun z h1 h2 hA => Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, hA⟩)
          (fun z h1 h2 hB => Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, hB⟩)
          hy₀_spec.2.1 hxβ hxβ_c hy1α
      · exact hstep_contra β α xα hαβ.symm
          (fun z h1 h2 => hZ_unif z h2 h1)
          (fun z h1 h2 hA => Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h1, hA⟩)
          (fun z h1 h2 hB => Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h1, hB⟩)
          hy₀_spec.1 hxα hxα_c hy1β

/-- **Complete Multipartite `QFree(3)` SCC Bipartiteness Theorem:**
In every nonempty finite complete multipartite `QFree(3)` digraph, every strongly connected
component uses at most two part classes. -/
theorem completeMultipartite_qFree3_scc_bipartite [Nonempty V] {ι : Type*} {D : Digraph V}
    {col : V → ι} (hQ : QFree D 3) (hCM : IsCompleteMultipartite D col)
    (hSC : D.IsStronglyConnected) :
    ∃ α β : ι, ∀ v : V, col v = α ∨ col v = β := by
  by_cases hcard : Fintype.card V ≤ 1
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨col v₀, col v₀, fun v => Or.inl (congrArg col (Fintype.card_le_one_iff.1 hcard v v₀))⟩
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    -- Strong connectivity with `|V| ≥ 2` guarantees a directed cycle.
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨w₀, hw₀_mem⟩ := (strong_card_ge_two_nbhd_nonempty hcard2 hSC).1 v₀
    have hw₀ : D.adj v₀ w₀ := DATG.Core.MeasuredStability.mem_outNbhd.1 hw₀_mem
    have hcyc_ex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen D m := by
      have hre : D.Reaches w₀ v₀ := hSC w₀ v₀
      have hex : ∃ k : ℕ, ReachIn D k w₀ v₀ := by
        clear hw₀ hw₀_mem
        induction hre using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨0, rfl⟩
        | @head p q hpq _ ih =>
          obtain ⟨k, hk⟩ := ih
          exact ⟨k + 1, q, hpq, hk⟩
      obtain ⟨k, hk⟩ := hex
      exact ⟨k + 1, Nat.succ_pos k, v₀, w₀, hw₀, hk⟩
    let k := Nat.find hcyc_ex
    have hk_spec : 1 ≤ k ∧ HasCycleOfLen D k := Nat.find_spec hcyc_ex
    have hk_min : ∀ m < k, 1 ≤ m → ¬ HasCycleOfLen D m := fun m hmk hm1 hcyc =>
      Nat.find_min hcyc_ex hmk ⟨hm1, hcyc⟩
    have hk4 : 4 ≤ k := by
      by_contra hlt
      exact hQ k hk_spec.1 (by omega) hk_spec.2
    obtain ⟨u₀, hu₀⟩ := hk_spec.2
    obtain ⟨f, hper, hstep⟩ := reachIn_to_periodic hk_spec.1 hu₀
    -- Every pair `(f i, f (i + 2))` must share the same color (otherwise a 3-cycle or shorter cycle).
    have hcol2 : ∀ i : ℕ, col (f i) = col (f (i + 2)) := by
      intro i
      by_contra hne
      rcases hCM.2 (f i) (f (i + 2)) hne with hfwd | hback
      · have hwalk := reachIn_of_walkFun f hstep (k - 2) (i + 2)
        have hclose : f (i + 2 + (k - 2)) = f i := by
          rw [show i + 2 + (k - 2) = i + k by omega]; exact hper i
        rw [hclose] at hwalk
        have hshorter : HasCycleOfLen D (k - 1) := by
          refine ⟨f i, ?_⟩
          have h1 : ReachIn D 1 (f i) (f (i + 2)) := ⟨f (i + 2), hfwd, rfl⟩
          have hcomp := reachIn_trans h1 hwalk
          rwa [show 1 + (k - 2) = k - 1 by omega] at hcomp
        exact hk_min (k - 1) (by omega) (by omega) hshorter
      · exact hQ 3 (by omega) (le_refl 3)
          ⟨f i, ⟨f (i + 1), hstep i, ⟨f (i + 2), hstep (i + 1), ⟨f i, hback, rfl⟩⟩⟩⟩
    let α : ι := col (f 0)
    let β : ι := col (f 1)
    have hαβ : α ≠ β := fun heq => hCM.1 (f 0) (f 1) heq (hstep 0)
    have hf_col : ∀ i : ℕ, col (f i) = α ∨ col (f i) = β := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        match i with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr rfl
        | j + 2 =>
          rw [← hcol2 j]
          exact ih j (by omega)
    let C : Finset V := Finset.univ.image fun i : Fin k => f i.1
    have hC_cols : ∀ x ∈ C, col x = α ∨ col x = β := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
      exact hf_col i.1
    have hf0C : f 0 ∈ C := Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hf1C : f 1 ∈ C := Finset.mem_image.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
    -- Every vertex outside `{α, β}` is uniformly oriented relative to all of `C`.
    have hZ_unif : ∀ z : V, col z ≠ α → col z ≠ β →
        (∀ x ∈ C, D.adj z x) ∨ (∀ x ∈ C, D.adj x z) := by
      intro z hzα hzβ
      have hadj_all : ∀ i : ℕ, D.adj z (f i) ∨ D.adj (f i) z := fun i => by
        have hne : col z ≠ col (f i) := by
          rcases hf_col i with h | h <;> simp [h, hzα, hzβ]
        exact hCM.2 z (f i) hne
      have hprop_fwd : ∀ i : ℕ, D.adj z (f i) → D.adj z (f (i + 1)) := fun i hzi => by
        rcases hadj_all (i + 1) with h | h
        · exact h
        · exact (hQ 3 (by omega) (le_refl 3)
            ⟨z, ⟨f i, hzi, ⟨f (i + 1), hstep i, ⟨z, h, rfl⟩⟩⟩⟩).elim
      have hprop_back : ∀ i : ℕ, D.adj (f (i + 1)) z → D.adj (f i) z := fun i hiz => by
        rcases hadj_all i with h | h
        · exact (hQ 3 (by omega) (le_refl 3)
            ⟨z, ⟨f i, h, ⟨f (i + 1), hstep i, ⟨z, hiz, rfl⟩⟩⟩⟩).elim
        · exact h
      rcases hadj_all 0 with h0 | h0
      · left
        have hall : ∀ i : ℕ, D.adj z (f i) := fun i => by
          induction i with
          | zero => exact h0
          | succ j ih => exact hprop_fwd j ih
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
        exact hall i.1
      · right
        have hk0 : f k = f 0 := by simpa using hper 0
        have hall : ∀ d : ℕ, D.adj (f (k - d)) z := fun d => by
          induction d with
          | zero => simpa [hk0] using h0
          | succ m ih =>
            by_cases hm : m < k
            · have h1 : k - (m + 1) + 1 = k - m := by omega
              exact hprop_back (k - (m + 1)) (h1 ▸ ih)
            · have h1 : k - (m + 1) = 0 := by omega
              simpa [h1] using h0
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
        have heq : k - (k - i.1) = i.1 := by omega
        simpa [heq] using hall (k - i.1)
    refine ⟨α, β, fun z => ?_⟩
    by_contra hnot
    push Not at hnot
    rcases hZ_unif z hnot.1 hnot.2 with hz_out | hz_in
    · -- Apply `completeMultipartite_no_sinkSide` to `D.op`!
      have hSC_op : D.op.IsStronglyConnected := by
        intro a b
        have hba : D.Reaches b a := hSC b a
        induction hba using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head p q hpq _ ih => exact ih.trans (Relation.ReflTransGen.single hpq)
      have hCM_op : IsCompleteMultipartite D.op col :=
        ⟨fun u v h => hCM.1 v u h.symm, fun u v h => (hCM.2 u v h).symm⟩
      have hZ_op : ∀ w : V, col w ≠ α → col w ≠ β →
          (∀ x ∈ C, D.op.adj w x) ∨ (∀ x ∈ C, D.op.adj x w) := fun w h1 h2 =>
        (hZ_unif w h1 h2).symm
      exact completeMultipartite_no_sinkSide (qFree_op hQ) hCM_op hSC_op hαβ hC_cols
        hf0C rfl hf1C rfl hZ_op z hnot.1 hnot.2 hz_out
    · exact completeMultipartite_no_sinkSide hQ hCM hSC hαβ hC_cols
        hf0C rfl hf1C rfl hZ_unif z hnot.1 hnot.2 hz_in

/-- **Complete Multipartite `QFree(3)` Arbitrary-Vertex-Weighted Half-Deficit Theorem:**
For EVERY finite complete `k`-partite `QFree(3)` digraph `D` (arbitrary number of parts!) and EVERY
nonnegative vertex weight `w : V → ℝ`,
`2 * fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w`. -/
theorem completeMultipartite_qFree3_vertexWeighted_two_mul_fas_le_nonEdgeWeight
    {ι : Type*} {D : Digraph V} {col : V → ι}
    (hQ : QFree D 3) (hCM : IsCompleteMultipartite D col)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    2 * fasWeight D (fun u v => w u * w v) ≤ nonEdgeWeight D w := by
  rw [fasWeight_eq_sum_scc D (fun u v => mul_nonneg (hw u) (hw v)), Finset.mul_sum]
  have hterm : ∀ S ∈ sccClasses D,
      2 * fasWeight (D.induce S) (fun u v => w u.1 * w v.1) ≤
        nonEdgeWeight (D.induce S) (fun u => w u.1) := by
    intro S hS
    rcases Finset.mem_image.1 hS with ⟨u₀, _, rfl⟩
    have : Nonempty {x : V // x ∈ scc D u₀} := ⟨⟨u₀, mem_scc_self D u₀⟩⟩
    have hSC : (D.induce (scc D u₀)).IsStronglyConnected := scc_induce_isStronglyConnected D u₀
    have hQS : QFree (D.induce (scc D u₀)) 3 := qFree_induce hQ (scc D u₀)
    have hOrS : IsOriented (D.induce (scc D u₀)) := isOriented_of_qFree (by omega) hQS
    have hCMS : IsCompleteMultipartite (D.induce (scc D u₀)) (fun x => col x.1) :=
      ⟨fun a b h => hCM.1 a.1 b.1 h, fun a b h => hCM.2 a.1 b.1 h⟩
    obtain ⟨α, β, hαβ⟩ := completeMultipartite_qFree3_scc_bipartite hQS hCMS hSC
    let A : Finset {x : V // x ∈ scc D u₀} := Finset.univ.filter fun x => col x.1 = α
    let B : Finset {x : V // x ∈ scc D u₀} := Finset.univ \ A
    have hBip : IsBipartite (D.induce (scc D u₀)) A B := by
      refine ⟨disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _), ?_, ?_⟩
      · intro a ha b hb
        exact hCM.1 a.1 b.1 ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
      · intro a ha b hb
        have haα : col a.1 ≠ α := fun h => (Finset.mem_sdiff.1 ha).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have hbα : col b.1 ≠ α := fun h => (Finset.mem_sdiff.1 hb).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have haβ : col a.1 = β := (hαβ a).resolve_left haα
        have hbβ : col b.1 = β := (hαβ b).resolve_left hbα
        exact hCM.1 a.1 b.1 (haβ.trans hbβ.symm)
    exact bipartite_vertexWeighted_two_mul_fas_le_nonEdgeWeight hOrS hBip fun x => hw x.1
  exact (Finset.sum_le_sum hterm).trans (sum_scc_nonEdgeWeight_le D hw)

/-- **Complete Multipartite `QFree(3)` Unweighted Half-Deficit Theorem:**
Every finite complete multipartite `QFree(3)` digraph satisfies `2 * fasNum D ≤ nonEdgeCount D`. -/
theorem completeMultipartite_qFree3_two_mul_fas_le_nonEdgeCount
    {ι : Type*} {D : Digraph V} {col : V → ι}
    (hQ : QFree D 3) (hCM : IsCompleteMultipartite D col) :
    2 * fasNum D ≤ nonEdgeCount D := by
  have h := completeMultipartite_qFree3_vertexWeighted_two_mul_fas_le_nonEdgeWeight hQ hCM
    (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have h1 : fasWeight D (fun _ _ => (1 : ℝ) * 1) = (fasNum D : ℝ) := by
    simpa only [mul_one] using fasWeight_ones_eq_fasNum D
  rw [h1, nonEdgeWeight_ones] at h
  exact_mod_cast h

/-- **Complete 3-Partite `QFree(3)` Half-Deficit Theorem (Explicit 3-Class Form):** -/
theorem completeTripartite_qFree3_two_mul_fas_le_nonEdgeCount {D : Digraph V} (hQ : QFree D 3)
    {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (huniv : A ∪ B ∪ C = Finset.univ)
    (hA : D.IsIndep A) (hB : D.IsIndep B) (hC : D.IsIndep C)
    (hcomp : ∀ u v : V,
      ((u ∈ A ∧ v ∉ A) ∨ (u ∈ B ∧ v ∉ B) ∨ (u ∈ C ∧ v ∉ C)) → D.adj u v ∨ D.adj v u) :
    2 * fasNum D ≤ nonEdgeCount D := by
  let col : V → Fin 3 := fun v => if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hCM : IsCompleteMultipartite D col := by
    constructor
    · intro u v heq
      by_cases huA : u ∈ A
      · have hvA : v ∈ A := by
          by_contra hvA
          by_cases hvB : v ∈ B <;> simp [col, huA, hvA, hvB] at heq
        exact hA u huA v hvA
      · by_cases huB : u ∈ B
        · have hvA : v ∉ A := by intro hvA; simp [col, huA, huB, hvA] at heq
          have hvB : v ∈ B := by by_contra hvB; simp [col, huA, huB, hvA, hvB] at heq
          exact hB u huB v hvB
        · have huC : u ∈ C := by
            have : u ∈ A ∪ B ∪ C := huniv ▸ Finset.mem_univ u
            simp only [Finset.mem_union] at this
            tauto
          have hvA : v ∉ A := by intro hvA; simp [col, huA, huB, hvA] at heq
          have hvB : v ∉ B := by intro hvB; simp [col, huA, huB, hvA, hvB] at heq
          have hvC : v ∈ C := by
            have : v ∈ A ∪ B ∪ C := huniv ▸ Finset.mem_univ v
            simp only [Finset.mem_union] at this
            tauto
          exact hC u huC v hvC
    · intro u v hne
      by_cases huA : u ∈ A
      · have hvA : v ∉ A := fun hvA => hne (by simp [col, huA, hvA])
        exact hcomp u v (Or.inl ⟨huA, hvA⟩)
      · by_cases huB : u ∈ B
        · have hvB : v ∉ B := fun hvB => by
            have hvA : v ∉ A := Finset.disjoint_right.1 hAB hvB
            exact hne (by simp [col, huA, huB, hvA, hvB])
          exact hcomp u v (Or.inr (Or.inl ⟨huB, hvB⟩))
        · have huC : u ∈ C := by
            have : u ∈ A ∪ B ∪ C := huniv ▸ Finset.mem_univ u
            simp only [Finset.mem_union] at this
            tauto
          have hvC : v ∉ C := fun hvC => by
            have hvA : v ∉ A := Finset.disjoint_right.1 hAC hvC
            have hvB : v ∉ B := Finset.disjoint_right.1 hBC hvC
            exact hne (by simp [col, huA, huB, hvA, hvB])
          exact hcomp u v (Or.inr (Or.inr ⟨huC, hvC⟩))
  exact completeMultipartite_qFree3_two_mul_fas_le_nonEdgeCount hQ hCM

end SharpHalfBounds

/-! ## Section 5: Arc-Disjoint Cycle Packing Lower Bounds, Extremal Sharpness (`C_4` & `C_4[T_k]`), & Bridges -/

section CycleArcsAndExtremals

variable {V : Type u}

/-- List of directed arcs `(v₀, v₁), …, (v_{k-1}, v₀)` of a nonempty vertex list treated cyclically. -/
def cycleArcList : List V → List (V × V)
  | [] => []
  | [v] => [(v, v)]
  | v :: u :: t =>
    let rec go (first : V) : List V → List (V × V)
      | [] => []
      | [last] => [(last, first)]
      | a :: b :: rest => (a, b) :: go first (b :: rest)
    go v (v :: u :: t)

private lemma cycleArcList_go_mem_iff {D : Digraph V} (first : V) :
    ∀ (l : List V) (hne : l ≠ []),
      (∀ e ∈ cycleArcList.go first l, D.adj e.1 e.2) ↔
        IsDirWalk D l ∧ D.adj (l.getLast hne) first
  | [], hne => (hne rfl).elim
  | [a], _ => by simp [cycleArcList.go, IsDirWalk]
  | a :: b :: rest, _ => by
    have ih := cycleArcList_go_mem_iff (D := D) first (b :: rest) (List.cons_ne_nil _ _)
    simp only [cycleArcList.go, List.mem_cons, forall_eq_or_imp, IsDirWalk,
      List.getLast_cons (List.cons_ne_nil b rest)]
    rw [ih, and_assoc]

/-- Every simple directed cycle has all its cyclic arcs in `D`, and conversely. -/
lemma cycleArcList_mem_iff_isDirCycle {D : Digraph V} {c : List V} (hne : c ≠ []) (hnd : c.Nodup) :
    (∀ e ∈ cycleArcList c, D.adj e.1 e.2) ↔ IsDirCycle D c := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons v t =>
    cases t with
    | nil =>
      simp only [cycleArcList, List.mem_singleton, forall_eq, IsDirCycle, IsDirWalk,
        List.getLast_singleton, List.head_cons, hnd, true_and, exists_prop]
      exact ⟨fun h => (D.loopless v h).elim, fun ⟨_, h⟩ => (D.loopless v h).elim⟩
    | cons u rest =>
      change (∀ e ∈ cycleArcList.go v (v :: u :: rest), D.adj e.1 e.2) ↔ _
      rw [cycleArcList_go_mem_iff v (v :: u :: rest) (List.cons_ne_nil _ _)]
      constructor
      · rintro ⟨hw, hl⟩; exact ⟨List.cons_ne_nil _ _, hnd, hw, hl⟩
      · rintro ⟨_, _, hw, hl⟩; exact ⟨hw, hl⟩

private lemma cycleArcList_go_fst_mem (first : V) :
    ∀ (l : List V), ∀ e ∈ cycleArcList.go first l, e.1 ∈ l
  | [], _, h => by simp [cycleArcList.go] at h
  | [a], e, h => by
    simp only [cycleArcList.go, List.mem_singleton] at h
    subst h; exact List.mem_singleton_self a
  | a :: b :: rest, e, h => by
    simp only [cycleArcList.go, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (cycleArcList_go_fst_mem first (b :: rest) e h')

lemma cycleArcList_fst_mem {c : List V} {e : V × V} (he : e ∈ cycleArcList c) : e.1 ∈ c := by
  cases c with
  | nil => simp [cycleArcList] at he
  | cons v t =>
    cases t with
    | nil =>
      simp only [cycleArcList, List.mem_singleton] at he
      subst he; exact List.mem_singleton_self v
    | cons u rest =>
      exact cycleArcList_go_fst_mem v (v :: u :: rest) e he

lemma cycleArcList_nonempty {c : List V} (hne : c ≠ []) : cycleArcList c ≠ [] := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons v t =>
    cases t with
    | nil => simp [cycleArcList]
    | cons u rest => simp [cycleArcList, cycleArcList.go]

/-- Finite set of arcs of a directed cycle `c`. -/
def cycleArcFinset [DecidableEq V] (c : List V) : Finset (V × V) :=
  (cycleArcList c).toFinset

/-- Every feedback arc set `F` intersects the arc set of every directed cycle `c`. -/
theorem isFeedbackArcSet_hits_cycle [DecidableEq V] {D : Digraph V} {F : Finset (V × V)}
    (hF : IsFeedbackArcSet D F) {c : List V} (hc : IsDirCycle D c) :
    ∃ e ∈ cycleArcFinset c, e ∈ F := by
  by_contra hno
  push Not at hno
  rcases hc with ⟨hne, hnd, hw, hl⟩
  have hc' : IsDirCycle (deleteArcs D F) c := by
    rw [← cycleArcList_mem_iff_isDirCycle hne hnd]
    intro e he
    have hadj : D.adj e.1 e.2 :=
      (cycleArcList_mem_iff_isDirCycle hne hnd).2 ⟨hne, hnd, hw, hl⟩ e he
    exact ⟨hadj, hno e (List.mem_toFinset.2 he)⟩
  exact hF c hc'

/-- **Arc-Disjoint Directed Cycle Packing Lower Bound:**
For any finite family of pairwise arc-disjoint directed cycles in `D`, its cardinality is at most
`fasNum D`. -/
theorem arcDisjoint_cycle_family_card_le_fasNum [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] {D : Digraph V} (cyc : ι → List V)
    (hcyc : ∀ i : ι, IsDirCycle D (cyc i))
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (cycleArcFinset (cyc i)) (cycleArcFinset (cyc j))) :
    Fintype.card ι ≤ fasNum D := by
  obtain ⟨F, hF, hFcard⟩ := exists_isFeedbackArcSet_card_eq_fasNum D
  have hhit : ∀ i : ι, ∃ e : V × V, e ∈ cycleArcFinset (cyc i) ∧ e ∈ F :=
    fun i => isFeedbackArcSet_hits_cycle hF (hcyc i)
  choose hit hhit_cyc hhit_F using hhit
  have hinj : Function.Injective hit := by
    intro i j heq
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj i j hne) (hhit_cyc i) (heq ▸ hhit_cyc j)
  have hsub : Finset.univ.image hit ⊆ F := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨i, _, rfl⟩
    exact hhit_F i
  calc Fintype.card ι
      = (Finset.univ : Finset ι).card := (Finset.card_univ).symm
    _ = (Finset.univ.image hit).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ F.card := Finset.card_le_card hsub
    _ = fasNum D := hFcard

/-! ### Exact Sharpness Witnesses: `C_4` and Balanced Transitive Blow-Ups `C_4[T_k]` -/

/-- The directed 4-cycle `C_4` on `Fin 4`: `0 → 1 → 2 → 3 → 0`. -/
def dirCycle4 : Digraph (Fin 4) where
  adj i j := (i.1 + 1) % 4 = j.1
  loopless i h := by omega

theorem dirCycle4_qFree3 : QFree dirCycle4 3 := by
  intro m hm1 hm3 ⟨v, hcyc⟩
  interval_cases m
  · rcases hcyc with ⟨w, hvw, hwv⟩
    rw [ReachIn] at hwv
    rw [hwv] at hvw
    exact dirCycle4.loopless v hvw
  · rcases hcyc with ⟨w, h1, u, h2, h3⟩
    rw [ReachIn] at h3
    rw [h3] at h2
    change (v.1 + 1) % 4 = w.1 at h1
    change (w.1 + 1) % 4 = v.1 at h2
    omega
  · rcases hcyc with ⟨w, h1, u, h2, z, h3, h4⟩
    rw [ReachIn] at h4
    rw [h4] at h3
    change (v.1 + 1) % 4 = w.1 at h1
    change (w.1 + 1) % 4 = u.1 at h2
    change (u.1 + 1) % 4 = v.1 at h3
    omega

theorem dirCycle4_nonEdgeCount : nonEdgeCount dirCycle4 = 2 := by
  have h2 := two_mul_nonEdgeCount dirCycle4
  have hord : orderedNonEdges dirCycle4 = {(0, 2), (2, 0), (1, 3), (3, 1)} := by
    refine Finset.ext fun p => ?_
    rcases p with ⟨a, b⟩
    simp only [mem_orderedNonEdges, NonEdge, dirCycle4, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    fin_cases a <;> fin_cases b <;> decide
  rw [hord] at h2
  have hcard : ({((0 : Fin 4), (2 : Fin 4)), (2, 0), (1, 3), (3, 1)} : Finset (Fin 4 × Fin 4)).card = 4 := by
    decide
  omega

theorem dirCycle4_fasNum : fasNum dirCycle4 = 1 := by
  apply le_antisymm
  · have hF : IsFeedbackArcSet dirCycle4 {((3 : Fin 4), (0 : Fin 4))} := by
      refine isAcyclic_of_strictOrder (fun i : Fin 4 => i.1) fun u v huv => ?_
      have h1 : (u.1 + 1) % 4 = v.1 := huv.1
      have h2 : (u, v) ≠ ((3 : Fin 4), (0 : Fin 4)) := by simpa using huv.2
      fin_cases u <;> fin_cases v <;> simp_all
    exact (fasNum_le_of_isFeedbackArcSet hF).trans (by simp)
  · have hcyc : IsDirCycle dirCycle4 [(0 : Fin 4), 1, 2, 3] := by
      refine ⟨List.cons_ne_nil _ _, by decide, ?_, show ((3 : Fin 4).1 + 1) % 4 = (0 : Fin 4).1 by decide⟩
      exact ⟨show ((0 : Fin 4).1 + 1) % 4 = (1 : Fin 4).1 by decide,
        show ((1 : Fin 4).1 + 1) % 4 = (2 : Fin 4).1 by decide,
        show ((2 : Fin 4).1 + 1) % 4 = (3 : Fin 4).1 by decide, trivial⟩
    have hge := arcDisjoint_cycle_family_card_le_fasNum (ι := Unit) (D := dirCycle4)
      (fun _ => [(0 : Fin 4), 1, 2, 3]) (fun _ => hcyc) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    simpa using hge

/-- Exact sharpness of `2 * β = γ` on `C_4`. -/
theorem dirCycle4_sharp_half : 2 * fasNum dirCycle4 = nonEdgeCount dirCycle4 := by
  rw [dirCycle4_fasNum, dirCycle4_nonEdgeCount]

/-- Exact vertex-weighted formulas for `C_4`: `nonEdgeWeight = w 0 * w 2 + w 1 * w 3` and
`fasWeight = min(w 0 * w 1, w 1 * w 2, w 2 * w 3, w 3 * w 0)`, attaining `2 * β_w = γ_w` when
all four vertex weights are equal. -/
theorem dirCycle4_vertexWeighted_exact {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    nonEdgeWeight dirCycle4 w = w 0 * w 2 + w 1 * w 3 ∧
    fasWeight dirCycle4 (fun u v => w u * w v) =
      min (min (w 0 * w 1) (w 1 * w 2)) (min (w 2 * w 3) (w 3 * w 0)) ∧
    (w 0 = w 1 → w 1 = w 2 → w 2 = w 3 →
      2 * fasWeight dirCycle4 (fun u v => w u * w v) = nonEdgeWeight dirCycle4 w) := by
  have hne : nonEdgeWeight dirCycle4 w = w 0 * w 2 + w 1 * w 3 := by
    have h2 := two_mul_nonEdgeWeight dirCycle4 w
    have hsum : (∑ i : Fin 4, ∑ j : Fin 4, if NonEdge dirCycle4 i j then w i * w j else 0) =
        2 * (w 0 * w 2 + w 1 * w 3) := by
      simp only [Fin.sum_univ_four, NonEdge, dirCycle4]
      norm_num
      ring
    linarith
  have hfas : fasWeight dirCycle4 (fun u v => w u * w v) =
      min (min (w 0 * w 1) (w 1 * w 2)) (min (w 2 * w 3) (w 3 * w 0)) := by
    have hcyc : IsDirCycle dirCycle4 [(0 : Fin 4), 1, 2, 3] :=
      ⟨List.cons_ne_nil _ _, by decide,
        ⟨show ((0 : Fin 4).1 + 1) % 4 = (1 : Fin 4).1 by decide,
         show ((1 : Fin 4).1 + 1) % 4 = (2 : Fin 4).1 by decide,
         show ((2 : Fin 4).1 + 1) % 4 = (3 : Fin 4).1 by decide, trivial⟩,
        show ((3 : Fin 4).1 + 1) % 4 = (0 : Fin 4).1 by decide⟩
    have harcs : cycleArcFinset [(0 : Fin 4), 1, 2, 3] =
        {(0, 1), (1, 2), (2, 3), (3, 0)} := by
      decide
    apply le_antisymm
    · -- Each single arc of `C_4` is a feedback arc set.
      have hsingle : ∀ a : Fin 4, IsFeedbackArcSet dirCycle4 {(a, a + 1)} := by
        intro a
        let rk : Fin 4 → ℕ := fun i => (i.1 + 4 - (a.1 + 1)) % 4
        refine isAcyclic_of_strictOrder rk fun u v huv => ?_
        have h1 : (u.1 + 1) % 4 = v.1 := huv.1
        have h2 : (u, v) ≠ (a, a + 1) := by simpa using huv.2
        fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all [rk]
      have h01 : fasWeight dirCycle4 (fun u v => w u * w v) ≤ w 0 * w 1 := by
        simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet
          (c := fun u v => w u * w v) (hsingle 0)
      have h12 : fasWeight dirCycle4 (fun u v => w u * w v) ≤ w 1 * w 2 := by
        simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet
          (c := fun u v => w u * w v) (hsingle 1)
      have h23 : fasWeight dirCycle4 (fun u v => w u * w v) ≤ w 2 * w 3 := by
        simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet
          (c := fun u v => w u * w v) (hsingle 2)
      have h30 : fasWeight dirCycle4 (fun u v => w u * w v) ≤ w 3 * w 0 := by
        simpa [arcWeightSum] using fasWeight_le_of_isFeedbackArcSet
          (c := fun u v => w u * w v) (hsingle 3)
      exact le_min (le_min h01 h12) (le_min h23 h30)
    · obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight dirCycle4 (fun u v => w u * w v)
      obtain ⟨e, he_cyc, he_F⟩ := isFeedbackArcSet_hits_cycle hF hcyc
      have hle_F : w e.1 * w e.2 ≤ arcWeightSum F (fun u v => w u * w v) :=
        Finset.single_le_sum (fun p _ => mul_nonneg (hw p.1) (hw p.2)) he_F
      rw [harcs] at he_cyc
      simp only [Finset.mem_insert, Finset.mem_singleton] at he_cyc
      rw [← hFw]
      rcases he_cyc with rfl | rfl | rfl | rfl
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans hle_F)
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans hle_F)
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans hle_F)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans hle_F)
  refine ⟨hne, hfas, fun h01 h12 h23 => ?_⟩
  rw [hne, hfas, ← h23, ← h12, ← h01, min_self, min_self]
  ring

/-- Balanced transitive-clique blow-up `C_4[T_k]` on `Fin 4 × Fin k`: block arcs `a → a + 1 (mod 4)`
and transitive tournament arcs `(a, i) → (a, j)` for `i < j`. -/
def dirCycle4Blowup (k : ℕ) : Digraph (Fin 4 × Fin k) where
  adj a b := (a.1.1 + 1) % 4 = b.1.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1)
  loopless a h := by
    rcases h with h1 | ⟨_, h2⟩ <;> omega

theorem dirCycle4Blowup_qFree3 (k : ℕ) : QFree (dirCycle4Blowup k) 3 := by
  intro m hm1 hm3 ⟨v, hcyc⟩
  interval_cases m
  · rcases hcyc with ⟨w, hvw, hwv⟩
    rw [ReachIn] at hwv
    rw [hwv] at hvw
    exact (dirCycle4Blowup k).loopless v hvw
  · rcases hcyc with ⟨w, h1, u, h2, h3⟩
    rw [ReachIn] at h3
    rw [h3] at h2
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · omega
    · have := congrArg Fin.val h2a; omega
    · have := congrArg Fin.val h1a; omega
    · omega
  · rcases hcyc with ⟨w, h1, u, h2, z, h3, h4⟩
    rw [ReachIn] at h4
    rw [h4] at h3
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
      rcases h3 with h3 | ⟨h3a, h3b⟩
    · omega
    · have := congrArg Fin.val h3a; omega
    · have := congrArg Fin.val h2a; omega
    · have := congrArg Fin.val h2a; have := congrArg Fin.val h3a; omega
    · have := congrArg Fin.val h1a; omega
    · have := congrArg Fin.val h1a; have := congrArg Fin.val h3a; omega
    · have := congrArg Fin.val h1a; have := congrArg Fin.val h2a; omega
    · omega

theorem dirCycle4Blowup_nonEdgeCount (k : ℕ) : nonEdgeCount (dirCycle4Blowup k) = 2 * k ^ 2 := by
  have h2 := two_mul_nonEdgeCount (dirCycle4Blowup k)
  have hne_iff : ∀ a b : Fin 4 × Fin k,
      NonEdge (dirCycle4Blowup k) a b ↔
        (a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0) ∨ (a.1 = 1 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 1) := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [NonEdge, dirCycle4Blowup, ne_eq, Prod.mk.injEq, not_and, not_or]
    constructor
    · rintro ⟨hne, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
      fin_cases a1 <;> fin_cases b1
      · exfalso
        have hne2 : a2.1 ≠ b2.1 := fun h => hne rfl (Fin.ext h)
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · exact h2 rfl hlt
        · exact h4 rfl hgt
      · exfalso; exact h1 (by decide)
      · exact Or.inl ⟨rfl, rfl⟩
      · exfalso; exact h3 (by decide)
      · exfalso; exact h3 (by decide)
      · exfalso
        have hne2 : a2.1 ≠ b2.1 := fun h => hne rfl (Fin.ext h)
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · exact h2 rfl hlt
        · exact h4 rfl hgt
      · exfalso; exact h1 (by decide)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exfalso; exact h3 (by decide)
      · exfalso
        have hne2 : a2.1 ≠ b2.1 := fun h => hne rfl (Fin.ext h)
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · exact h2 rfl hlt
        · exact h4 rfl hgt
      · exfalso; exact h1 (by decide)
      · exfalso; exact h1 (by decide)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exfalso; exact h3 (by decide)
      · exfalso
        have hne2 : a2.1 ≠ b2.1 := fun h => hne rfl (Fin.ext h)
        rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · exact h2 rfl hlt
        · exact h4 rfl hgt
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      refine ⟨fun h _ => absurd h (by decide), ⟨by decide, fun h _ => absurd h (by decide)⟩,
        ⟨by decide, fun h _ => absurd h (by decide)⟩⟩
  have hord : (orderedNonEdges (dirCycle4Blowup k)).card = 4 * k ^ 2 := by
    let e : (Fin 4 × Fin k) × (Fin 4 × Fin k) ≃ (Fin 4 × Fin 4) × (Fin k × Fin k) :=
      { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
        invFun := fun y => ((y.1.1, y.2.1), (y.1.2, y.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    let P4 : Finset (Fin 4 × Fin 4) := {((0 : Fin 4), 2), (2, 0), (1, 3), (3, 1)}
    have hbij : (orderedNonEdges (dirCycle4Blowup k)).card =
        (P4 ×ˢ (Finset.univ : Finset (Fin k × Fin k))).card := by
      refine Finset.card_nbij e ?_ ?_ ?_
      · intro x hx
        have h := (hne_iff x.1 x.2).1 (mem_orderedNonEdges.1 (Finset.mem_coe.1 hx))
        refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩)
        change (x.1.1, x.2.1) ∈ P4
        simp only [P4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact h
      · intro x _ y _ h; exact e.injective h
      · intro ⟨⟨y1, y2⟩, ⟨k1, k2⟩⟩ hy
        rcases Finset.mem_product.1 (Finset.mem_coe.1 hy) with ⟨hy4, _⟩
        refine ⟨((y1, k1), (y2, k2)), Finset.mem_coe.2 ?_, rfl⟩
        rw [mem_orderedNonEdges, hne_iff]
        simpa [P4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using hy4
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hP4 : P4.card = 4 := by decide
    rw [hP4]
    ring
  omega

theorem dirCycle4Blowup_fasNum (k : ℕ) : fasNum (dirCycle4Blowup k) = k ^ 2 := by
  apply le_antisymm
  · -- Deleting the `k^2` arcs from block 3 to block 0 leaves a lexicographically acyclic digraph.
    let F : Finset ((Fin 4 × Fin k) × (Fin 4 × Fin k)) :=
      Finset.univ.filter fun e => e.1.1 = 3 ∧ e.2.1 = 0
    have hF : IsFeedbackArcSet (dirCycle4Blowup k) F := by
      refine isAcyclic_of_strictOrder (fun x : Fin 4 × Fin k => x.1.1 * k + x.2.1) fun u v huv => ?_
      have hnotF : ¬ (u.1 = 3 ∧ v.1 = 0) := by simpa [F] using huv.2
      rcases huv.1 with hblk | ⟨heq, hlt⟩
      · have hu3 : u.1.1 ≠ 3 := by
          intro h3
          have hv0 : v.1.1 = 0 := by omega
          exact hnotF ⟨Fin.ext h3, Fin.ext hv0⟩
        have hv_eq : v.1.1 = u.1.1 + 1 := by omega
        have hu2 : u.2.1 < k := u.2.2
        have hv2 : v.2.1 < k := v.2.2
        rw [hv_eq]
        nlinarith
      · rw [heq]
        omega
    have hFcard : F.card = k ^ 2 := by
      let f : Fin k × Fin k → (Fin 4 × Fin k) × (Fin 4 × Fin k) := fun ij => ((3, ij.1), (0, ij.2))
      have hbij : F.card = (Finset.univ : Finset (Fin k × Fin k)).card := by
        symm
        refine Finset.card_nbij f ?_ ?_ ?_
        · intro ij _; simp [F, f]
        · intro a _ b _ h
          simp only [f, Prod.mk.injEq] at h
          exact Prod.ext h.1.2 h.2.2
        · intro e he
          rcases (Finset.mem_filter.1 he).2 with ⟨h1, h2⟩
          refine ⟨(e.1.2, e.2.2), Finset.mem_univ _, ?_⟩
          exact Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm rfl)
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    exact hFcard ▸ fasNum_le_of_isFeedbackArcSet hF
  · -- Lower bound: `k^2` pairwise arc-disjoint directed 4-cycles `(0,i) → (1,j) → (2,i) → (3,j) → (0,i)`.
    let cyc : Fin k × Fin k → List (Fin 4 × Fin k) := fun ij =>
      [(0, ij.1), (1, ij.2), (2, ij.1), (3, ij.2)]
    have hcyc : ∀ ij : Fin k × Fin k, IsDirCycle (dirCycle4Blowup k) (cyc ij) := by
      intro ⟨i, j⟩
      refine ⟨List.cons_ne_nil _ _, ?_, ?_,
        Or.inl (show ((3 : Fin 4).1 + 1) % 4 = (0 : Fin 4).1 by decide)⟩
      · simp only [cyc, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq, not_or, List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨fun h => absurd h.1 (by decide), fun h => absurd h (by decide),
            fun h => absurd h.1 (by decide)⟩,
          ⟨fun h => absurd h.1 (by decide), fun h => absurd h (by decide)⟩,
          fun h => absurd h.1 (by decide)⟩
      · exact ⟨Or.inl (show ((0 : Fin 4).1 + 1) % 4 = (1 : Fin 4).1 by decide),
          Or.inl (show ((1 : Fin 4).1 + 1) % 4 = (2 : Fin 4).1 by decide),
          Or.inl (show ((2 : Fin 4).1 + 1) % 4 = (3 : Fin 4).1 by decide), trivial⟩
    have hdisj : ∀ a b : Fin k × Fin k, a ≠ b →
        Disjoint (cycleArcFinset (cyc a)) (cycleArcFinset (cyc b)) := by
      intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [cycleArcFinset, cyc, cycleArcList, cycleArcList.go, List.mem_toFinset,
        List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rcases he1 with rfl | rfl | rfl | rfl <;>
        rcases he2 with h | h | h | h <;>
        simp only [Prod.mk.injEq] at h
      all_goals
        first
        | exact hne (Prod.ext h.1.2 h.2.2)
        | exact hne (Prod.ext h.2.2 h.1.2)
        | exact absurd h.1.1 (by decide)
    have hge := arcDisjoint_cycle_family_card_le_fasNum cyc hcyc hdisj
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using hge

/-- Exact sharpness of `2 * β = γ` on the infinite balanced blow-up family `C_4[T_k]`. -/
theorem dirCycle4Blowup_sharp_half (k : ℕ) :
    2 * fasNum (dirCycle4Blowup k) = nonEdgeCount (dirCycle4Blowup k) := by
  rw [dirCycle4Blowup_fasNum, dirCycle4Blowup_nonEdgeCount]

end CycleArcsAndExtremals

/-! ## Section 6: Direct Bridges to `DATG.Core.StationaryQuadratic` & `DATG.Core.CyclePacking` -/

section StationaryQuadraticBridges

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Total directed-arc quadratic mass `∑_{i → j} m i * m j`. -/
noncomputable def arcMass (D : Digraph V) (m : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, if D.adj i j then m i * m j else 0

/-- Exact split of `arcMass` into forward and backward arc masses under any linear ordering `σ`. -/
theorem arcMass_eq_fwd_add_back (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) (m : V → ℝ) :
    arcMass D m =
      fwdArcWeight D σ (fun u v => m u * m v) + backArcWeight D σ (fun u v => m u * m v) := by
  rcases arcSet_eq_fwdArcs_union_backArcs D σ with ⟨hdisj, hunion⟩
  have h1 : arcMass D m = arcWeightSum (arcSet D) (fun u v => m u * m v) := by
    unfold arcMass arcWeightSum
    rw [← Finset.sum_product']
    have hfilt : arcSet D = (Finset.univ ×ˢ Finset.univ).filter fun p => D.adj p.1 p.2 := by
      ext ⟨u, v⟩; simp [mem_arcSet]
    rw [hfilt, Finset.sum_filter]
  rw [h1, ← hunion]
  exact Finset.sum_union hdisj

/-- Exact decomposition of `C - 1` into forward/backward stationary arc masses and `2 * nonEdgeWeight`. -/
theorem stationaryQuad_sub_one_eq_fwd_add_back_sub_two_nonEdge {D : Digraph V}
    (hOr : IsOriented D) (σ : V ≃ Fin (Fintype.card V))
    {m : V → ℝ} (hm_sum : ∑ i : V, m i = 1) :
    stationaryQuad D 3 m - 1 =
      fwdArcWeight D σ (fun u v => m u * m v) +
      backArcWeight D σ (fun u v => m u * m v) -
      2 * nonEdgeWeight D m := by
  have hq := stationaryQuad_sub_one_eq_arc_sub_nonEdge hOr hm_sum
  have hne := two_mul_nonEdgeWeight D m
  have harc := arcMass_eq_fwd_add_back D σ m
  unfold arcMass at harc
  linarith

/-- **Bridge 1 (`StationaryQuadratic` Feedback-Arc Bound for `QFree(3)`):**
For EVERY finite `QFree D 3` digraph and probability vector `m ≥ 0, ∑ m = 1`, there exists a
linear vertex ordering `σ : V ≃ Fin |V|` satisfying simultaneously:
1. `backArcWeight D σ (m ⊗ m) ≤ nonEdgeWeight D m`,
2. `C - 1 ≤ fwdArcWeight D σ (m ⊗ m) - nonEdgeWeight D m`,
3. `C - 1 ≤ fwdArcWeight D σ (m ⊗ m) - backArcWeight D σ (m ⊗ m)`,
4. `C - 1 ≤ fwdArcWeight D σ (m ⊗ m)`, and
5. `C - 1 ≤ arcMass D m - 2 * fasWeight D (m ⊗ m)`. -/
theorem stationaryQuad_arc_minus_nonEdge_via_fas {D : Digraph V} (hQ : QFree D 3)
    {m : V → ℝ} (hm_nn : ∀ i : V, 0 ≤ m i) (hm_sum : ∑ i : V, m i = 1) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      backArcWeight D σ (fun u v => m u * m v) ≤ nonEdgeWeight D m ∧
      stationaryQuad D 3 m - 1 ≤
        fwdArcWeight D σ (fun u v => m u * m v) - nonEdgeWeight D m ∧
      stationaryQuad D 3 m - 1 ≤
        fwdArcWeight D σ (fun u v => m u * m v) - backArcWeight D σ (fun u v => m u * m v) ∧
      stationaryQuad D 3 m - 1 ≤ fwdArcWeight D σ (fun u v => m u * m v) ∧
      stationaryQuad D 3 m - 1 ≤ arcMass D m - 2 * fasWeight D (fun u v => m u * m v) := by
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  obtain ⟨σ, hσ⟩ := qFree3_vertexWeighted_exists_ordering_le_nonEdgeWeight hQ hm_nn
  have hdecomp := stationaryQuad_sub_one_eq_fwd_add_back_sub_two_nonEdge hOr σ hm_sum
  have harc := arcMass_eq_fwd_add_back D σ m
  have hfas_le : fasWeight D (fun u v => m u * m v) ≤ nonEdgeWeight D m :=
    qFree3_vertexWeighted_fas_le_nonEdgeWeight hQ hm_nn
  have hne_nn : 0 ≤ nonEdgeWeight D m := nonEdgeWeight_nonneg D hm_nn
  refine ⟨σ, hσ, by linarith, by linarith, by linarith, by linarith⟩

/-- **Conditional Half-Bound `StationaryQuadratic` Bridge:**
Whenever a finite oriented digraph satisfies the weighted half-deficit bound
`2 * fasWeight D (m ⊗ m) ≤ nonEdgeWeight D m` (such as bipartite and complete multipartite
`QFree(3)` digraphs), there exists a linear ordering `σ` with
`C - 1 ≤ fwdArcWeight D σ (m ⊗ m) - (3 / 2) * nonEdgeWeight D m`. -/
theorem stationaryQuad_halfBound_via_fas {D : Digraph V} (hOr : IsOriented D)
    {m : V → ℝ} (hm_nn : ∀ i : V, 0 ≤ m i) (hm_sum : ∑ i : V, m i = 1)
    (hhalf : 2 * fasWeight D (fun u v => m u * m v) ≤ nonEdgeWeight D m) :
    ∃ σ : V ≃ Fin (Fintype.card V),
      2 * backArcWeight D σ (fun u v => m u * m v) ≤ nonEdgeWeight D m ∧
      stationaryQuad D 3 m - 1 ≤
        fwdArcWeight D σ (fun u v => m u * m v) - (3 / 2 : ℝ) * nonEdgeWeight D m := by
  obtain ⟨σ, hσ⟩ := (fasWeight_eq_min_backArcWeight (D := D)
    (fun u v => mul_nonneg (hm_nn u) (hm_nn v))).2
  have hdecomp := stationaryQuad_sub_one_eq_fwd_add_back_sub_two_nonEdge hOr σ hm_sum
  refine ⟨σ, by linarith, by linarith⟩

/-- **Exponent-2 Non-Edge SOS Feedback-Arc Bridge:**
On any nonempty finite `QFree D 3` digraph with positive weights `x > 0`, nonempty out-neighborhoods,
and stationary probability `π` of `weightBiasedMarkov D x`, setting `m = dualProb π s` and
`h = normPotential π x s`, there exists a linear ordering `σ` such that
`nonEdgeWeight D m - fwdArcWeight D σ (m ⊗ m) + (1 / 2) * ∑_{nonedge} x_i x_j (h_i - h_j)^2 ≤ U_2`. -/
theorem exponent_two_nonedge_sos_via_fas [Nonempty V] {D : Digraph V} (hQ : QFree D 3)
    {x π : V → ℝ} (hx : ∀ i, 0 < x i) (hO : ∀ i, (DATG.Core.MeasuredStability.outNbhd D i).Nonempty)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let h := normPotential π x s
    ∃ σ : V ≃ Fin (Fintype.card V),
      backArcWeight D σ (fun u v => m u * m v) ≤ nonEdgeWeight D m ∧
      nonEdgeWeight D m - fwdArcWeight D σ (fun u v => m u * m v) +
        (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, if NonEdge D i j then x i * x j * (h i - h j) ^ 2 else 0) ≤
        powerScore D x h 2 := by
  dsimp only
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  let s := outMass D x
  let m := dualProb π s
  let h := normPotential π x s
  have hs_pos : ∀ i : V, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hm_nn : ∀ i : V, 0 ≤ m i := fun i => le_of_lt (dualProb_pos hπ_pos hs_pos i)
  have hm_sum : ∑ i : V, m i = 1 := dualProb_sum_eq_one hπ_pos hs_pos
  have hsos := exponent_two_nonedge_sos hOr hx hO hπ_pos hPπ
  obtain ⟨σ, hback, hC, _, _, _⟩ := stationaryQuad_arc_minus_nonEdge_via_fas hQ hm_nn hm_sum
  exact ⟨σ, hback, by linarith⟩

end StationaryQuadraticBridges

section CyclePackingBridges

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Arc sets supporting a simple directed cycle in `D`. -/
def CycleArcSet (D : Digraph V) : Type u :=
  {E : Finset (V × V) // ∃ c : List V, IsDirCycle D c ∧ cycleArcFinset c = E}

noncomputable instance instFintypeCycleArcSet (D : Digraph V) : Fintype (CycleArcSet D) :=
  Subtype.fintype _

/-- Arc type of `D`: `{e : V × V // e ∈ arcSet D}`. -/
abbrev Arc (D : Digraph V) : Type u := {e : V × V // e ∈ arcSet D}

/-- Cycle–arc incidence matrix for fractional feedback arc set / arc-cycle packing duality. -/
noncomputable def arcCycleIncidence (D : Digraph V) (C : CycleArcSet D) (e : Arc D) : ℝ :=
  if e.1 ∈ C.1 then 1 else 0

/-- Fractional feedback arc set number `τ_fas*(D)` via `DATG.Core.DPCG.tauStar`. -/
noncomputable def tauFasStar (D : Digraph V) : ℝ :=
  DATG.Core.DPCG.tauStar (arcCycleIncidence D)

/-- Fractional arc-disjoint directed-cycle packing number `ν_arc*(D)` via `DATG.Core.DPCG.nuStar`. -/
noncomputable def nuArcCycStar (D : Digraph V) : ℝ :=
  DATG.Core.DPCG.nuStar (arcCycleIncidence D)

/-- Capacitated fractional arc-cycle packing respecting nonnegative arc capacities `c : V → V → ℝ`. -/
def IsFracArcCyclePacking (D : Digraph V) (c : V → V → ℝ) (y : CycleArcSet D → ℝ) : Prop :=
  (∀ C : CycleArcSet D, 0 ≤ y C) ∧
  ∀ e : V × V, (∑ C : CycleArcSet D, if e ∈ C.1 then y C else 0) ≤ c e.1 e.2

/-- **Weighted Weak Duality Between Fractional Arc-Cycle Packings and `fasWeight`:**
For any nonnegative arc weight `c ≥ 0` and any `c`-capacitated fractional arc-cycle packing `y`,
`∑ C, y C ≤ fasWeight D c`. -/
theorem fracArcCyclePacking_le_fasWeight (D : Digraph V) {c : V → V → ℝ}
    {y : CycleArcSet D → ℝ} (hy : IsFracArcCyclePacking D c y) :
    ∑ C : CycleArcSet D, y C ≤ fasWeight D c := by
  obtain ⟨F, hF, hFw⟩ := exists_isFeedbackArcSet_weight_eq_fasWeight D c
  rw [← hFw]
  have hhit : ∀ C : CycleArcSet D,
      y C ≤ ∑ e ∈ F, if e ∈ C.1 then y C else 0 := by
    intro C
    rcases C.2 with ⟨cList, hcList, hE⟩
    obtain ⟨e₀, he₀_cyc, he₀_F⟩ := isFeedbackArcSet_hits_cycle hF hcList
    have he₀_C : e₀ ∈ C.1 := hE ▸ he₀_cyc
    have hle := Finset.single_le_sum
      (f := fun e => if e ∈ C.1 then y C else 0)
      (fun e _ => by split_ifs; exact hy.1 C; exact le_rfl) he₀_F
    simpa [he₀_C] using hle
  calc ∑ C : CycleArcSet D, y C
      ≤ ∑ C : CycleArcSet D, ∑ e ∈ F, if e ∈ C.1 then y C else 0 := Finset.sum_le_sum fun C _ => hhit C
    _ = ∑ e ∈ F, ∑ C : CycleArcSet D, if e ∈ C.1 then y C else 0 := Finset.sum_comm
    _ ≤ ∑ e ∈ F, c e.1 e.2 := Finset.sum_le_sum fun e _ => hy.2 e

/-- **Exact Fractional Feedback-Arc / Arc-Cycle Packing Minimax Duality (Unconditional):**
For EVERY finite digraph `D` (cyclic or acyclic), `tauFasStar D = nuArcCycStar D`. -/
theorem tauFasStar_eq_nuArcCycStar (D : Digraph V) :
    tauFasStar D = nuArcCycStar D := by
  by_cases hCne : Nonempty (CycleArcSet D)
  · have hAne : Nonempty (Arc D) := by
      obtain ⟨⟨E, cList, hcList, hE⟩⟩ := hCne
      rcases hcList with ⟨hne, hnd, hw, hl⟩
      have hlist_ne : cycleArcList cList ≠ [] := cycleArcList_nonempty hne
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hlist_ne
      have hadj : D.adj e₀.1 e₀.2 :=
        (cycleArcList_mem_iff_isDirCycle hne hnd).2 ⟨hne, hnd, hw, hl⟩ e₀ he₀
      exact ⟨⟨e₀, mem_arcSet.2 hadj⟩⟩
    have hrow_pos : ∀ C : CycleArcSet D, 0 < ∑ e : Arc D, arcCycleIncidence D C e := by
      intro ⟨E, cList, hcList, hE⟩
      rcases hcList with ⟨hne, hnd, hw, hl⟩
      have hlist_ne : cycleArcList cList ≠ [] := cycleArcList_nonempty hne
      obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hlist_ne
      have hadj : D.adj e₀.1 e₀.2 :=
        (cycleArcList_mem_iff_isDirCycle hne hnd).2 ⟨hne, hnd, hw, hl⟩ e₀ he₀
      have he₀_E : e₀ ∈ E := hE ▸ List.mem_toFinset.2 he₀
      refine Finset.sum_pos' (fun e _ => by unfold arcCycleIncidence; split_ifs <;> norm_num)
        ⟨⟨e₀, mem_arcSet.2 hadj⟩, Finset.mem_univ _, by simp [arcCycleIncidence, he₀_E]⟩
    exact DATG.Core.DPCG.tauStar_eq_nuStar hrow_pos
  · have hCemp : IsEmpty (CycleArcSet D) := not_nonempty_iff.1 hCne
    have htau0 : tauFasStar D = 0 := by
      unfold tauFasStar DATG.Core.DPCG.tauStar
      have hcov0 : DATG.Core.DPCG.IsCover (arcCycleIncidence D) (fun _ => (0 : ℝ)) :=
        ⟨fun _ => le_rfl, fun C => (hCemp.false C).elim⟩
      apply le_antisymm
      · refine csInf_le ⟨0, ?_⟩ ⟨fun _ => 0, hcov0, by simp⟩
        rintro s ⟨x, hx, rfl⟩
        exact Finset.sum_nonneg fun e _ => hx.1 e
      · refine le_csInf ⟨0, fun _ => 0, hcov0, by simp⟩ ?_
        rintro s ⟨x, hx, rfl⟩
        exact Finset.sum_nonneg fun e _ => hx.1 e
    have hnu0 : nuArcCycStar D = 0 := by
      unfold nuArcCycStar DATG.Core.DPCG.nuStar
      have hpack0 : DATG.Core.DPCG.IsPack (arcCycleIncidence D) (fun _ => (0 : ℝ)) :=
        ⟨fun C => (hCemp.false C).elim, fun e => by
          have : DATG.Core.DPCG.matTVec (arcCycleIncidence D) (fun _ => (0 : ℝ)) e = 0 := by
            simp [DATG.Core.DPCG.matTVec]
          linarith⟩
      apply le_antisymm
      · refine csSup_le ⟨0, fun _ => 0, hpack0, by simp⟩ ?_
        rintro s ⟨y, _, rfl⟩
        simp
      · refine le_csSup ⟨0, ?_⟩ ⟨fun _ => 0, hpack0, by simp⟩
        rintro s ⟨y, _, rfl⟩
        simp
    rw [htau0, hnu0]

/-- Fractional feedback arc set number is bounded above by the integral `fasNum D`. -/
theorem tauFasStar_le_fasNum (D : Digraph V) :
    tauFasStar D ≤ (fasNum D : ℝ) := by
  obtain ⟨F, hF, hFcard⟩ := exists_isFeedbackArcSet_card_eq_fasNum D
  let x : Arc D → ℝ := fun e => if e.1 ∈ F then 1 else 0
  have hx_cov : DATG.Core.DPCG.IsCover (arcCycleIncidence D) x := by
    refine ⟨fun e => by dsimp only [x]; split_ifs <;> norm_num, fun C => ?_⟩
    rcases C.2 with ⟨cList, hcList, hE⟩
    obtain ⟨e₀, he₀_cyc, he₀_F⟩ := isFeedbackArcSet_hits_cycle hF hcList
    have he₀_adj : D.adj e₀.1 e₀.2 := by
      rcases hcList with ⟨hne, hnd, hw, hl⟩
      exact (cycleArcList_mem_iff_isDirCycle hne hnd).2 ⟨hne, hnd, hw, hl⟩ e₀ (List.mem_toFinset.1 he₀_cyc)
    let eA : Arc D := ⟨e₀, mem_arcSet.2 he₀_adj⟩
    have hle := Finset.single_le_sum
      (f := fun e : Arc D => arcCycleIncidence D C e * x e)
      (fun e _ => mul_nonneg (by unfold arcCycleIncidence; split_ifs <;> norm_num)
        (by dsimp only [x]; split_ifs <;> norm_num)) (Finset.mem_univ eA)
    have hval : arcCycleIncidence D C eA * x eA = 1 := by
      simp [arcCycleIncidence, x, eA, hE ▸ he₀_cyc, he₀_F]
    change 1 ≤ ∑ e : Arc D, arcCycleIncidence D C e * x e
    linarith
  have hsum_le : ∑ e : Arc D, x e ≤ (F.card : ℝ) := by
    have h1 : ∑ e : Arc D, x e = ((Finset.univ.filter fun e : Arc D => e.1 ∈ F).card : ℝ) := by
      simp [x]
    rw [h1]
    have hcard_le : (Finset.univ.filter fun e : Arc D => e.1 ∈ F).card ≤ F.card := by
      have himg : (Finset.univ.filter fun e : Arc D => e.1 ∈ F).image Subtype.val ⊆ F := by
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨e, he, rfl⟩
        exact (Finset.mem_filter.1 he).2
      calc (Finset.univ.filter fun e : Arc D => e.1 ∈ F).card
          = ((Finset.univ.filter fun e : Arc D => e.1 ∈ F).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ F.card := Finset.card_le_card himg
    exact_mod_cast hcard_le
  have hbdd : BddBelow {s : ℝ | ∃ y : Arc D → ℝ, DATG.Core.DPCG.IsCover (arcCycleIncidence D) y ∧
      s = ∑ e : Arc D, y e} := by
    refine ⟨0, ?_⟩
    rintro s ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun e _ => hy.1 e
  calc tauFasStar D
      ≤ ∑ e : Arc D, x e := csInf_le hbdd ⟨x, hx_cov, rfl⟩
    _ ≤ (F.card : ℝ) := hsum_le
    _ = (fasNum D : ℝ) := by rw [hFcard]

/-- Fractional arc-cycle packing number is bounded above by `fasNum D`. -/
theorem nuArcCycStar_le_fasNum (D : Digraph V) :
    nuArcCycStar D ≤ (fasNum D : ℝ) := by
  rw [← tauFasStar_eq_nuArcCycStar]
  exact tauFasStar_le_fasNum D

/-- Every feedback arc set `F` induces an integral `CyclePacking.IsFracFVS` (supported on the
tail vertices `F.image Prod.fst`) of total weight at most `F.card`. -/
theorem cyclePacking_fracFVS_of_fas {D : Digraph V} {F : Finset (V × V)}
    (hF : IsFeedbackArcSet D F) :
    let S : Finset V := F.image Prod.fst
    let x : V → ℝ := fun v => if v ∈ S then 1 else 0
    DATG.Core.CyclePacking.IsFracFVS D x ∧ ∑ v : V, x v ≤ (F.card : ℝ) := by
  dsimp only
  let S : Finset V := F.image Prod.fst
  let x : V → ℝ := fun v => if v ∈ S then 1 else 0
  refine ⟨⟨fun v => by dsimp only [x]; split_ifs <;> norm_num, fun c hc => ?_⟩, ?_⟩
  · have hc' : IsDirCycle D c := isDirCycle_iff_isDirectedCycle.2 hc
    obtain ⟨e, he_cyc, he_F⟩ := isFeedbackArcSet_hits_cycle hF hc'
    have he1_c : e.1 ∈ c.toFinset :=
      List.mem_toFinset.2 (cycleArcList_fst_mem (List.mem_toFinset.1 he_cyc))
    have he1_S : e.1 ∈ S := Finset.mem_image.2 ⟨e, he_F, rfl⟩
    have hle := Finset.single_le_sum (f := x)
      (fun v _ => by dsimp only [x]; split_ifs <;> norm_num) he1_c
    have hval : x e.1 = 1 := by simp [x, he1_S]
    linarith
  · have hsum : ∑ v : V, x v = (S.card : ℝ) := by simp [x]
    rw [hsum]
    exact_mod_cast (Finset.card_image_le (s := F) (f := Prod.fst))

/-- **Bridge 2a (`CyclePacking.tauFvsStar` ≤ `fasNum`):**
For EVERY finite digraph `D`, `CyclePacking.tauFvsStar D ≤ (fasNum D : ℝ)`. -/
theorem cyclePacking_tauFvsStar_le_fasNum (D : Digraph V) :
    DATG.Core.CyclePacking.tauFvsStar D ≤ (fasNum D : ℝ) := by
  obtain ⟨F, hF, hFcard⟩ := exists_isFeedbackArcSet_card_eq_fasNum D
  obtain ⟨hx_fvs, hx_sum⟩ := cyclePacking_fracFVS_of_fas hF
  let S : Finset V := F.image Prod.fst
  let x : V → ℝ := fun v => if v ∈ S then 1 else 0
  have hx_cov : DATG.Core.DPCG.IsCover (DATG.Core.CyclePacking.cycleIncidence D) x := by
    refine ⟨hx_fvs.1, fun C => ?_⟩
    rcases C.2 with ⟨c, hc, hCS⟩
    have h1 := hx_fvs.2 c hc
    have hmat : DATG.Core.DPCG.matVec (DATG.Core.CyclePacking.cycleIncidence D) x C =
        ∑ v ∈ c.toFinset, x v := by
      simp only [DATG.Core.DPCG.matVec, DATG.Core.CyclePacking.cycleIncidence, ite_mul,
        one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hCS]
    linarith
  have hbdd : BddBelow {s : ℝ | ∃ y : V → ℝ,
      DATG.Core.DPCG.IsCover (DATG.Core.CyclePacking.cycleIncidence D) y ∧ s = ∑ v : V, y v} := by
    refine ⟨0, ?_⟩
    rintro s ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun v _ => hy.1 v
  calc DATG.Core.CyclePacking.tauFvsStar D
      ≤ ∑ v : V, x v := csInf_le hbdd ⟨x, hx_cov, rfl⟩
    _ ≤ (F.card : ℝ) := hx_sum
    _ = (fasNum D : ℝ) := by rw [hFcard]

/-- Every fractional vertex-disjoint cycle packing of `D` has total mass at most `fasNum D`. -/
theorem cyclePacking_fracCyclePacking_le_fasNum (D : Digraph V)
    {y : DATG.Core.CyclePacking.CycleSet D → ℝ}
    (hy : DATG.Core.CyclePacking.IsFracCyclePacking D y) :
    ∑ C : DATG.Core.CyclePacking.CycleSet D, y C ≤ (fasNum D : ℝ) := by
  obtain ⟨F, hF, hFcard⟩ := exists_isFeedbackArcSet_card_eq_fasNum D
  obtain ⟨hx_fvs, hx_sum⟩ := cyclePacking_fracFVS_of_fas hF
  let S : Finset V := F.image Prod.fst
  let x : V → ℝ := fun v => if v ∈ S then 1 else 0
  have hhit : ∀ C : DATG.Core.CyclePacking.CycleSet D,
      y C ≤ ∑ v : V, if v ∈ C.1 then x v * y C else 0 := by
    intro C
    rcases C.2 with ⟨c, hc, hCS⟩
    have h1 := hx_fvs.2 c hc
    have hrew : (∑ v : V, if v ∈ C.1 then x v * y C else 0) = (∑ v ∈ c.toFinset, x v) * y C := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hCS, Finset.sum_mul]
    rw [hrew]
    nlinarith [hy.1 C]
  calc ∑ C : DATG.Core.CyclePacking.CycleSet D, y C
      ≤ ∑ C : DATG.Core.CyclePacking.CycleSet D, ∑ v : V, if v ∈ C.1 then x v * y C else 0 :=
        Finset.sum_le_sum fun C _ => hhit C
    _ = ∑ v : V, ∑ C : DATG.Core.CyclePacking.CycleSet D, if v ∈ C.1 then x v * y C else 0 :=
        Finset.sum_comm
    _ ≤ ∑ v : V, x v := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hrew : (∑ C : DATG.Core.CyclePacking.CycleSet D, if v ∈ C.1 then x v * y C else 0) =
            x v * ∑ C : DATG.Core.CyclePacking.CycleSet D, if v ∈ C.1 then y C else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
        rw [hrew]
        have h1 := hy.2 v
        nlinarith [hx_fvs.1 v]
    _ ≤ (F.card : ℝ) := hx_sum
    _ = (fasNum D : ℝ) := by rw [hFcard]

/-- **Bridge 2b (`CyclePacking.nuCycStar` ≤ `fasNum`):**
For EVERY finite digraph `D`, `CyclePacking.nuCycStar D ≤ (fasNum D : ℝ)`. -/
theorem cyclePacking_nuStar_le_fasNum (D : Digraph V) :
    DATG.Core.CyclePacking.nuCycStar D ≤ (fasNum D : ℝ) := by
  unfold DATG.Core.CyclePacking.nuCycStar DATG.Core.DPCG.nuStar
  by_cases hne : {s : ℝ | ∃ y : DATG.Core.CyclePacking.CycleSet D → ℝ,
      DATG.Core.DPCG.IsPack (DATG.Core.CyclePacking.cycleIncidence D) y ∧
        s = ∑ C : DATG.Core.CyclePacking.CycleSet D, y C}.Nonempty
  · refine csSup_le hne ?_
    rintro s ⟨y, hyPack, rfl⟩
    have hy : DATG.Core.CyclePacking.IsFracCyclePacking D y := by
      refine ⟨hyPack.1, fun v => ?_⟩
      have h := hyPack.2 v
      have hrew : DATG.Core.DPCG.matTVec (DATG.Core.CyclePacking.cycleIncidence D) y v =
          ∑ C : DATG.Core.CyclePacking.CycleSet D, if v ∈ C.1 then y C else 0 := by
        simp only [DATG.Core.DPCG.matTVec, DATG.Core.CyclePacking.cycleIncidence]
        refine Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
      linarith
    exact cyclePacking_fracCyclePacking_le_fasNum D hy
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact Nat.cast_nonneg (fasNum D)

/-- **Combined Minimum-Out-Degree / Fractional Cycle-Packing / Feedback-Arc / Non-Edge Chain:**
Every nonempty finite `QFree D 3` digraph with minimum out-degree `δ^+(D) ≥ r ≥ 1` satisfies
`(r + 1) / 2 ≤ nuCycStar D = tauFvsStar D ≤ fasNum D < nonEdgeCount D`. -/
theorem qFree3_minOutDeg_le_fasNum_le_nonEdgeCount [Nonempty V] {D : Digraph V} (hQ : QFree D 3)
    (r : ℕ) (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v) :
    ((r + 1 : ℝ) / 2) ≤ DATG.Core.CyclePacking.nuCycStar D ∧
    DATG.Core.CyclePacking.nuCycStar D = DATG.Core.CyclePacking.tauFvsStar D ∧
    DATG.Core.CyclePacking.nuCycStar D ≤ (fasNum D : ℝ) ∧
    (fasNum D : ℝ) < (nonEdgeCount D : ℝ) := by
  obtain ⟨hdual, hnu_ge, _⟩ := DATG.Core.CyclePacking.ai_yi_fractional_cycle_packing_ge D r hr hdeg
  have hle_fas := cyclePacking_nuStar_le_fasNum D
  have hfas_pos : 0 < fasNum D := by
    have h0 : (0 : ℝ) < (fasNum D : ℝ) := by
      have hr0 : (0 : ℝ) < ((r + 1 : ℝ) / 2) := by positivity
      linarith
    exact_mod_cast h0
  have hne_pos : 0 < nonEdgeCount D := lt_of_lt_of_le hfas_pos (qFree3_fas_le_nonEdgeCount hQ)
  have hlt : fasNum D < nonEdgeCount D := qFree3_fas_lt_nonEdgeCount hQ hne_pos
  exact ⟨hnu_ge, hdual, hle_fas, by exact_mod_cast hlt⟩

end CyclePackingBridges

end DATG.Core.FeedbackArcDeficit


