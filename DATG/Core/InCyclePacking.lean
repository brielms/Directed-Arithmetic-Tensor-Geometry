/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DirectedConnectivity
import DATG.Core.SPaths
import Mathlib.Tactic

/-!
# DATG.Core.InCyclePacking — In-Neighborhood Cycle Packing, Arc-Dominated Orientations, & Menger Biclique Exclusion

Pure directed-graph theory engine for vertex-disjoint directed cycle packing under in-neighborhood
cyclicity and arc-domination hypotheses on finite loopless digraphs:

1. **Section 1 — Predicates & Foundational Lemmas for In-Cycle & Arc-Dominated Orientations:**
   - `AcyclicOn`, `HasInCycle`, `InCycleAtDeg`, `IsDirTriangle`, `IsTriangleFree`,
     `HitsAllTriangles`, `IsKStrong`, `HasDirBiclique`, `univPreds`, `IsFeedbackVertexSet`,
     `IsDoubleHittingSet`.
   - External predecessor cycle lemma (`external_predecessor_cycle_of_induced`), mutual-arc lemma
     (`mutual_arcs_of_disjoint_induced_of_nu_le_two`), source-omission lemma
     (`exists_outNbr_not_in_cycle_of_acyclic`), and triangle-free orientation-preserving arc
     contraction (`isOriented_contractArcOutPruned_of_triangleFree`).
2. **Section 2 — Minimum-Out-Degree Two-Cycle Packing & In-Cycle Obstruction Hierarchy:**
   - Self-contained two-cycle packing theorem (`hasDisjointDirCycles_two_of_minOutDeg_ge_three`).
   - Feedback-set lower bound `τ ≥ 5` (`no_fvs_card_le_four_of_inCycle_degFour`), double-hitting
     `5`-set exclusion (`no_doubleHitting_five_of_inCycle_degFour`), sink-SCC strong reduction
     (`sink_scc_inCycle_reduction`), and exact protected-arc out-degree pruning
     (`low_pruning_preserves_inCycle`, `two_low_pruning_preserves_inCycle`,
     `five_low_pruning_preserves_inCycle_le_ten`).
3. **Section 3 — Triangle-Free Arc-Dominated Three-Cycle Packing:**
   - `three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card`: every finite nonempty
     triangle-free arc-dominated orientation with `δ⁺ ≥ 1` and `∑ v, outDeg D v < 5 * |V|` has
     `3` pairwise vertex-disjoint directed cycles, with corollaries for `4`-out-regular and mixed
     `(4, 5)` orientations.
4. **Section 4 — `k`-Strong-Connectivity, Menger Biclique Exclusion, & `3`-Strong Arc-Dominated
   Orientations:**
   - Cut characterization `isKStrong_iff_no_small_cut` and all-`k` unit-vertex Menger biclique
     packing theorem `hasDisjointDirCycles_of_isKStrong_of_hasDirBiclique`.
   - Strong connectivity (`arcDominated_stronglyConnected_of_nu_le_two`), `3`-strong-connectivity
     (`arcDominated_degFour_nu_le_two_three_strong`), forbidden `K_{3,3}`
     (`arcDominated_degFour_nu_le_two_no_K33`), and universal-predecessor cap
     (`univPreds_triangle_card_le_two`).
5. **Section 5 — Pure-Analytic Common-Center Elimination for `4`-Out-Regular Arc-Dominated
   Orientations:**
   - `no_triangle_hitting_vertex_of_four_outRegular_arcDominated` and
     `exists_triangle_avoiding_of_four_outRegular_arcDominated`: every finite nonempty
     `4`-out-regular arc-dominated orientation with `ν ≤ 2` has triangle transversal number
     `τ_Δ ≥ 2`.
-/

namespace DATG.Core.InCyclePacking

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths

/-! ## Section 1: Predicates & Foundational Lemmas -/

section Foundations

variable {V : Type*}

/-- The induced subdigraph `D.induce S` is acyclic (contains no simple directed cycle). -/
def AcyclicOn (D : Digraph V) (S : Finset V) : Prop :=
  ∀ c : List {v : V // v ∈ S}, ¬ IsDirCycle (D.induce S) c

/-- Vertex `w` has a directed cycle inside its open in-neighborhood `inNeighbors D w`. -/
def HasInCycle [Fintype V] (D : Digraph V) (w : V) : Prop :=
  ∃ c : List {v : V // v ∈ inNeighbors D w}, IsDirCycle (D.induce (inNeighbors D w)) c

/-- Every vertex of out-degree `d` admits a directed cycle in its open in-neighborhood. -/
def InCycleAtDeg [Fintype V] (D : Digraph V) (d : ℕ) : Prop :=
  ∀ w : V, outDeg D w = d → HasInCycle D w

/-- A directed triangle `a → b → c → a` on three pairwise distinct vertices. -/
def IsDirTriangle (D : Digraph V) (a b c : V) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.adj a b ∧ D.adj b c ∧ D.adj c a

/-- `D` contains no directed triangle. -/
def IsTriangleFree (D : Digraph V) : Prop :=
  ∀ a b c : V, ¬ (D.adj a b ∧ D.adj b c ∧ D.adj c a)

/-- Vertex `x` meets every directed triangle of `D`. -/
def HitsAllTriangles (D : Digraph V) (x : V) : Prop :=
  ∀ a b c : V, D.adj a b → D.adj b c → D.adj c a → x = a ∨ x = b ∨ x = c

/-- Global `k`-strong-connectivity (vertex connectivity `≥ k`). -/
abbrev IsKStrong [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  IsKVertexConnected D k

/-- `D` contains a complete directed bipartite subdigraph `K_{a, b}` (`U → W` for disjoint `U, W`
of sizes `a, b`). -/
def HasDirBiclique (D : Digraph V) (a b : ℕ) : Prop :=
  ∃ U W : Finset V, Disjoint U W ∧ U.card = a ∧ W.card = b ∧ ∀ u ∈ U, ∀ w ∈ W, D.adj u w

/-- Universal predecessors `U(S) = {z | ∀ s ∈ S, z → s}` of a vertex set `S`. -/
noncomputable def univPreds [Fintype V] (D : Digraph V) (S : Finset V) : Finset V :=
  Finset.univ.filter fun z => ∀ s ∈ S, D.adj z s

/-- `F` is a feedback vertex set of `D`: every simple directed cycle meets `F`. -/
def IsFeedbackVertexSet (D : Digraph V) (F : Finset V) : Prop :=
  ∀ c : List V, IsDirCycle D c → ∃ v ∈ c, v ∈ F

/-- `P` is a double-hitting set of `D`: every simple directed cycle meets `P` in at least `2`
distinct vertices. -/
def IsDoubleHittingSet [DecidableEq V] (D : Digraph V) (P : Finset V) : Prop :=
  ∀ c : List V, IsDirCycle D c → 2 ≤ (c.toFinset ∩ P).card

lemma isDirTriangle_of_adj {D : Digraph V} {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) : IsDirTriangle D a b c :=
  ⟨fun h => D.loopless a (h ▸ hab),
   fun h => D.loopless b (h ▸ hbc),
   fun h => D.loopless c (h ▸ hca),
   hab, hbc, hca⟩

lemma IsDirTriangle.isDirCycle {D : Digraph V} {a b c : V} (h : IsDirTriangle D a b c) :
    IsDirCycle D [a, b, c] := by
  refine ⟨List.cons_ne_nil _ _, ?_, ⟨h.2.2.2.1, h.2.2.2.2.1, trivial⟩, h.2.2.2.2.2⟩
  simp [h.1, h.2.1, h.2.2.1.symm]

lemma isTriangleFree_iff_no_isDirTriangle {D : Digraph V} :
    IsTriangleFree D ↔ ∀ a b c : V, ¬ IsDirTriangle D a b c := by
  constructor
  · intro htf a b c ht
    exact htf a b c ⟨ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩
  · intro h a b c ⟨hab, hbc, hca⟩
    exact h a b c (isDirTriangle_of_adj hab hbc hca)

lemma hitsAllTriangles_of_isTriangleFree {D : Digraph V} (htf : IsTriangleFree D) (x : V) :
    HitsAllTriangles D x :=
  fun a b c hab hbc hca => False.elim (htf a b c ⟨hab, hbc, hca⟩)

lemma mem_outNeighbors_iff [Fintype V] {D : Digraph V} {v u : V} :
    u ∈ outNeighbors D v ↔ D.adj v u := by
  simp [outNeighbors]

lemma mem_inNeighbors_iff [Fintype V] {D : Digraph V} {v u : V} :
    u ∈ inNeighbors D v ↔ D.adj u v := by
  simp [inNeighbors]

lemma card_outNeighbors [Fintype V] (D : Digraph V) (v : V) :
    (outNeighbors D v).card = outDeg D v := rfl

lemma card_inNeighbors [Fintype V] (D : Digraph V) (v : V) :
    (inNeighbors D v).card = inDeg D v := rfl

lemma mem_univPreds_iff [Fintype V] {D : Digraph V} {S : Finset V} {z : V} :
    z ∈ univPreds D S ↔ ∀ s ∈ S, D.adj z s := by
  simp [univPreds]

lemma disjoint_univPreds_self [Fintype V] (D : Digraph V) (S : Finset V) :
    Disjoint (univPreds D S) S := by
  rw [Finset.disjoint_left]
  intro z hzU hzS
  exact D.loopless z ((mem_univPreds_iff.mp hzU) z hzS)

lemma lift_dirWalk_from_induce {D : Digraph V} {S : Finset V} :
    ∀ {l : List {v : V // v ∈ S}}, IsDirWalk (D.induce S) l → IsDirWalk D (l.map Subtype.val)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => ⟨hw.1, lift_dirWalk_from_induce hw.2⟩

lemma lift_dirCycle_from_induce {D : Digraph V} {S : Finset V}
    {c : List {v : V // v ∈ S}} (hc : IsDirCycle (D.induce S) c) :
    IsDirCycle D (c.map Subtype.val) ∧ ∀ v ∈ c.map Subtype.val, v ∈ S := by
  rcases hc with ⟨hne, hnd, hw, hcl⟩
  refine ⟨⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map Subtype.val_injective,
    lift_dirWalk_from_induce hw, by rw [List.getLast_map, List.head_map]; exact hcl⟩, ?_⟩
  intro v hv
  rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
  exact w.2

lemma restrict_dirCycle_to_induce {D : Digraph V} {S : Finset V}
    {c : List V} (hc : IsDirCycle D c) (hcS : ∀ v ∈ c, v ∈ S) :
    ∃ c' : List {v : V // v ∈ S}, IsDirCycle (D.induce S) c' ∧ c'.map Subtype.val = c := by
  let liftL : ∀ (l : List V), (∀ v ∈ l, v ∈ S) → List {v : V // v ∈ S} := fun l hl => l.pmap Subtype.mk hl
  have hmap : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ S), (liftL l hl).map Subtype.val = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a t ih => intro hl; exact congrArg (a :: ·) (ih fun v hv => hl v (List.mem_cons_of_mem a hv))
  have hwalk : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ S),
      IsDirWalk D l → IsDirWalk (D.induce S) (liftL l hl) := by
    intro l; induction l with
    | nil => intro _ _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _ _; trivial
      | cons b rest =>
        intro hl hw
        exact ⟨hw.1, ih (fun v hv => hl v (List.mem_cons_of_mem a hv)) hw.2⟩
  rcases hc with ⟨hne, hnd, hw, hcl⟩
  let cl := liftL c hcS
  have hcl_map : cl.map Subtype.val = c := hmap c hcS
  have hcl_ne : cl ≠ [] := by
    intro h; rw [h, List.map_nil] at hcl_map; exact hne hcl_map.symm
  have hcl_nd : cl.Nodup := List.Nodup.of_map Subtype.val (hcl_map.symm ▸ hnd)
  have hlast : (cl.getLast hcl_ne).1 = c.getLast hne := by
    have h1 := List.getLast_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hne)
    have h2 : (cl.map Subtype.val).getLast (by rw [hcl_map]; exact hne) = c.getLast hne := by
      congr 1
    exact h1.symm.trans h2
  have hhead : (cl.head hcl_ne).1 = c.head hne := by
    have h1 := List.head_map (f := Subtype.val) (l := cl) (by rw [hcl_map]; exact hne)
    have h2 : (cl.map Subtype.val).head (by rw [hcl_map]; exact hne) = c.head hne := by
      congr 1
    exact h1.symm.trans h2
  refine ⟨cl, ⟨hcl_ne, hcl_nd, hwalk c hcS hw, ?_⟩, hcl_map⟩
  change D.adj _ _
  rw [hlast, hhead]; exact hcl

lemma acyclicOn_iff_no_dirCycle_in {D : Digraph V} {S : Finset V} :
    AcyclicOn D S ↔ ∀ c : List V, IsDirCycle D c → ¬ ∀ v ∈ c, v ∈ S := by
  constructor
  · intro hacyc c hc hcS
    obtain ⟨c', hc', _⟩ := restrict_dirCycle_to_induce hc hcS
    exact hacyc c' hc'
  · intro h c hc
    obtain ⟨hcD, hcS⟩ := lift_dirCycle_from_induce hc
    exact h (c.map Subtype.val) hcD hcS

lemma acyclicOn_subset {D : Digraph V} {S T : Finset V}
    (hST : S ⊆ T) (hT : AcyclicOn D T) : AcyclicOn D S := by
  rw [acyclicOn_iff_no_dirCycle_in] at hT ⊢
  intro c hc hcS
  exact hT c hc fun v hv => hST (hcS v hv)

lemma hasInCycle_iff_exists_dirCycle_in [Fintype V] {D : Digraph V} {w : V} :
    HasInCycle D w ↔ ∃ c : List V, IsDirCycle D c ∧ ∀ v ∈ c, D.adj v w := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨hcD, hcS⟩ := lift_dirCycle_from_induce hc
    exact ⟨c.map Subtype.val, hcD, fun v hv => mem_inNeighbors_iff.mp (hcS v hv)⟩
  · rintro ⟨c, hc, hcin⟩
    obtain ⟨c', hc', _⟩ := restrict_dirCycle_to_induce (S := inNeighbors D w) hc
      fun v hv => mem_inNeighbors_iff.mpr (hcin v hv)
    exact ⟨c', hc'⟩

lemma lift_hasDisjointDirCycles_from_induce {D : Digraph V} {S : Finset V} {k : ℕ}
    (h : HasDisjointDirCycles (D.induce S) k) :
    ∃ C : Fin k → List V,
      (∀ i : Fin k, IsDirCycle D (C i)) ∧
      (∀ i : Fin k, ∀ v ∈ C i, v ∈ S) ∧
      ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j := by
  obtain ⟨C, hC, hdisj⟩ := h
  refine ⟨fun i => (C i).map Subtype.val, fun i => (lift_dirCycle_from_induce (hC i)).1,
    fun i => (lift_dirCycle_from_induce (hC i)).2, fun i j hij v hvi hvj => ?_⟩
  rcases List.mem_map.mp hvi with ⟨a, ha, rfl⟩
  rcases List.mem_map.mp hvj with ⟨b, hb, heq⟩
  exact hdisj i j hij a ha (Subtype.ext heq ▸ hb)

lemma exists_source_on [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hS : AcyclicOn D S) (hne : S.Nonempty) :
    ∃ s ∈ S, ∀ u ∈ S, ¬ D.adj u s := by
  have : Nonempty {v : V // v ∈ S} := by obtain ⟨x, hx⟩ := hne; exact ⟨⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := exists_source_of_acyclic (D.induce S) hS
  exact ⟨s.1, s.2, fun u hu => hs ⟨u, hu⟩⟩

lemma exists_sink_on [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hS : AcyclicOn D S) (hne : S.Nonempty) :
    ∃ t ∈ S, ∀ u ∈ S, ¬ D.adj t u := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic S.card (D.induce S)
    (Fintype.card_coe S) hS
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  let last : Fin S.card := ⟨S.card - 1, by omega⟩
  refine ⟨(ord.symm last).1, (ord.symm last).2, fun u hu htu => ?_⟩
  have hlt := hord (ord.symm last) ⟨u, hu⟩ htu
  rw [Equiv.apply_symm_apply] at hlt
  have hbound := (ord ⟨u, hu⟩).2
  change S.card - 1 < (ord ⟨u, hu⟩).val at hlt
  omega

lemma exists_dirCycle_of_minOutDeg_pos [Fintype V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 1 ≤ outDeg D v) :
    ∃ c : List V, IsDirCycle D c := by
  have hin : ∀ v : V, ∃ u : V, (reverseDigraph D).adj u v := fun v => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hdeg v)
    exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨c, hc⟩ := exists_dirCycle_of_minInDeg_pos (reverseDigraph D) hin
  exact ⟨c.reverse, isDirCycle_reverseDigraph hc⟩

lemma oriented_dicycle_length_ge_three {D : Digraph V} (hori : IsOriented D)
    {c : List V} (hc : IsDirCycle D c) : 3 ≤ c.length := by
  have h2 := dicycle_length_ge_two hc
  by_contra hlt
  have hlen2 : c.length = 2 := by omega
  rcases hc with ⟨_, _, hw, hcl⟩
  match c, hlen2 with
  | [a, b], _ =>
    simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
      List.getLast_singleton, List.head_cons] at hw hcl
    exact hori a b hw.1 hcl

lemma triangleFree_oriented_dicycle_length_ge_four {D : Digraph V}
    (hori : IsOriented D) (htf : IsTriangleFree D) {c : List V} (hc : IsDirCycle D c) :
    4 ≤ c.length := by
  have h3 := oriented_dicycle_length_ge_three hori hc
  by_contra hlt
  have hlen3 : c.length = 3 := by omega
  rcases hc with ⟨_, _, hw, hcl⟩
  match c, hlen3 with
  | [a, b, d], _ =>
    simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
      List.getLast_singleton, List.head_cons] at hw hcl
    exact htf a b d ⟨hw.1, hw.2.1, hcl⟩

lemma isDirWalk_adj_getElem {D : Digraph V} :
    ∀ {l : List V}, IsDirWalk D l → ∀ (i : ℕ) (hi : i + 1 < l.length),
      D.adj (l[i]'(by omega)) (l[i + 1]'hi)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: r, hw, 0, _ => hw.1
  | _ :: b :: r, hw, i + 1, hi =>
    isDirWalk_adj_getElem (l := b :: r) hw.2 i (by simpa using hi)

lemma dicycle_adj_succ {D : Digraph V} {c : List V} (hc : IsDirCycle D c)
    (i : ℕ) (hi : i < c.length) :
    D.adj (c[i]'hi) (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
  rcases hc with ⟨hne, _, hw, hcl⟩
  by_cases hlt : i + 1 < c.length
  · have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hlt
    have hge : c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[i + 1]'hlt := by congr 1
    rw [hge]
    exact isDirWalk_adj_getElem hw i hlt
  · have hilast : i = c.length - 1 := by omega
    have hmod0 : (i + 1) % c.length = 0 := by
      rw [show i + 1 = c.length by omega, Nat.mod_self]
    have hlast : c[i]'hi = c.getLast hne := by
      rw [List.getLast_eq_getElem hne]; congr 1
    have hhead : c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c.head hne := by
      rw [List.head_eq_getElem_zero hne]; congr 1
    rw [hlast, hhead]; exact hcl

lemma dicycle_exists_succ {D : Digraph V} {c : List V} (hc : IsDirCycle D c)
    {v : V} (hv : v ∈ c) : ∃ w ∈ c, D.adj v w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)),
    List.getElem_mem _, dicycle_adj_succ hc i hi⟩

lemma hasDisjointDirCycles_two_of_pair {D : Digraph V} {c₁ c₂ : List V}
    (hc₁ : IsDirCycle D c₁) (hc₂ : IsDirCycle D c₂)
    (hdisj : ∀ v, v ∈ c₁ → v ∉ c₂) :
    HasDisjointDirCycles D 2 := by
  refine ⟨![c₁, c₂], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hc₁
    · exact hc₂
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij hvi hvj
    · exact hdisj v hvi hvj
    · exact hdisj v hvj hvi

lemma hasDisjointDirCycles_three_of_triple {D : Digraph V} {c₁ c₂ c₃ : List V}
    (hc₁ : IsDirCycle D c₁) (hc₂ : IsDirCycle D c₂) (hc₃ : IsDirCycle D c₃)
    (h12 : ∀ v, v ∈ c₁ → v ∉ c₂) (h13 : ∀ v, v ∈ c₁ → v ∉ c₃) (h23 : ∀ v, v ∈ c₂ → v ∉ c₃) :
    HasDisjointDirCycles D 3 := by
  refine ⟨![c₁, c₂, c₃], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hc₁
    · exact hc₂
    · exact hc₃
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij hvi hvj
    · exact h12 v hvi hvj
    · exact h13 v hvi hvj
    · exact h12 v hvj hvi
    · exact h23 v hvi hvj
    · exact h13 v hvj hvi
    · exact h23 v hvj hvi

lemma hasDisjointDirCycles_four_of_quad {D : Digraph V} {c₁ c₂ c₃ c₄ : List V}
    (hc₁ : IsDirCycle D c₁) (hc₂ : IsDirCycle D c₂)
    (hc₃ : IsDirCycle D c₃) (hc₄ : IsDirCycle D c₄)
    (h12 : ∀ v, v ∈ c₁ → v ∉ c₂) (h13 : ∀ v, v ∈ c₁ → v ∉ c₃) (h14 : ∀ v, v ∈ c₁ → v ∉ c₄)
    (h23 : ∀ v, v ∈ c₂ → v ∉ c₃) (h24 : ∀ v, v ∈ c₂ → v ∉ c₄) (h34 : ∀ v, v ∈ c₃ → v ∉ c₄) :
    HasDisjointDirCycles D 4 := by
  refine ⟨![c₁, c₂, c₃, c₄], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hc₁
    · exact hc₂
    · exact hc₃
    · exact hc₄
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij hvi hvj
    · exact h12 v hvi hvj
    · exact h13 v hvi hvj
    · exact h14 v hvi hvj
    · exact h12 v hvj hvi
    · exact h23 v hvi hvj
    · exact h24 v hvi hvj
    · exact h13 v hvj hvi
    · exact h23 v hvj hvi
    · exact h34 v hvi hvj
    · exact h14 v hvj hvi
    · exact h24 v hvj hvi
    · exact h34 v hvj hvi

lemma hasDisjointDirCycles_of_subdigraph {D₁ D₂ : Digraph V}
    (hsub : ∀ u v : V, D₁.adj u v → D₂.adj u v) {k : ℕ}
    (h : HasDisjointDirCycles D₁ k) : HasDisjointDirCycles D₂ k := by
  obtain ⟨C, hC, hdisj⟩ := h
  refine ⟨C, fun i => ?_, hdisj⟩
  rcases hC i with ⟨hne, hnd, hw, hcl⟩
  exact ⟨hne, hnd, isDirWalk_mono hsub hw, hsub _ _ hcl⟩

lemma sum_outDeg_eq_arcFinset_card [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∑ v : V, outDeg D v = (arcFinset D).card := by
  have h1 : ∀ v : V, outDeg D v = ((arcFinset D).filter fun e => e.1 = v).card := fun v => by
    refine Finset.card_bij (fun w _ => (v, w)) ?_ (fun _ _ _ _ h => congrArg Prod.snd h) ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hw).2⟩, rfl⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨harc, rfl⟩
      exact ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp harc).2⟩, rfl⟩
  simp_rw [h1]
  rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]

lemma sum_inDeg_eq_arcFinset_card [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∑ v : V, inDeg D v = (arcFinset D).card := by
  have h1 : ∀ v : V, inDeg D v = ((arcFinset D).filter fun e => e.2 = v).card := fun v => by
    refine Finset.card_bij (fun u _ => (u, v)) ?_ (fun _ _ _ _ h => congrArg Prod.fst h) ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hu).2⟩, rfl⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨harc, rfl⟩
      exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp harc).2⟩, rfl⟩
  simp_rw [h1]
  rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]

lemma outDeg_induce_eq_filter_card [Fintype V] (D : Digraph V) (S : Finset V)
    (u : {v : V // v ∈ S}) :
    outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
  refine Finset.card_bij (fun w _ => w.1)
    (fun w hw => Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ heq => Subtype.ext heq) fun w hw => ?_
  rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
  exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩

/-- Every finite nonempty orientation with minimum out-degree `≥ d` has at least `2 * d + 1`
vertices. -/
lemma oriented_card_ge_of_minOutDeg [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) {d : ℕ} (hdeg : ∀ v : V, d ≤ outDeg D v) :
    2 * d + 1 ≤ Fintype.card V := by
  have hsum : d * Fintype.card V ≤ (arcFinset D).card := by
    rw [← sum_outDeg_eq_arcFinset_card]
    calc d * Fintype.card V = ∑ _v : V, d := by simp [mul_comm]
      _ ≤ ∑ v : V, outDeg D v := Finset.sum_le_sum fun v _ => hdeg v
  have h2arc : 2 * (arcFinset D).card ≤ Fintype.card V * (Fintype.card V - 1) := by
    let rev : V × V → V × V := fun e => (e.2, e.1)
    let A := arcFinset D
    let Arev := A.image rev
    have hdisj : Disjoint A Arev := by
      rw [Finset.disjoint_left]
      intro e he hrev
      rcases Finset.mem_image.mp hrev with ⟨e', he', heq⟩
      have h1 : D.adj e.1 e.2 := (Finset.mem_filter.mp he).2
      have h2 : D.adj e'.1 e'.2 := (Finset.mem_filter.mp he').2
      have h12 : e'.2 = e.1 ∧ e'.1 = e.2 := Prod.mk.inj heq
      exact hori e.1 e.2 h1 (h12.1 ▸ h12.2 ▸ h2)
    have hcard_rev : Arev.card = A.card :=
      Finset.card_image_of_injective A (fun _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    have hsub : A ∪ Arev ⊆ (Finset.univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2) := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      rcases Finset.mem_union.mp he with hA | hR
      · exact fun heq => D.loopless e.1 (heq ▸ (Finset.mem_filter.mp hA).2)
      · rcases Finset.mem_image.mp hR with ⟨⟨u', v'⟩, he', rfl⟩
        exact fun heq : v' = u' => D.loopless u' (heq ▸ (Finset.mem_filter.mp he').2)
    have hcard_off : ((Finset.univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2)).card =
        Fintype.card V * (Fintype.card V - 1) := by
      have hdiag : ((Finset.univ : Finset (V × V)).filter (fun e => e.1 = e.2)).card =
          Fintype.card V := by
        refine Finset.card_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans
            (h.trans (Finset.mem_filter.mp hb).2)))
          (fun v _ => ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V × V)))
        (p := fun e : V × V => e.1 = e.2)
      rw [hdiag, Finset.card_univ, Fintype.card_prod] at hpart
      have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
      have hmul : Fintype.card V * (Fintype.card V - 1) + Fintype.card V =
          Fintype.card V * Fintype.card V := by
        have := Nat.mul_sub_one (Fintype.card V) (Fintype.card V)
        have hle : Fintype.card V ≤ Fintype.card V * Fintype.card V :=
          Nat.le_mul_of_pos_right _ hn1
        omega
      change ((Finset.univ : Finset (V × V)).filter (fun e => ¬ e.1 = e.2)).card = _
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_rev, hcard_off] at hle
    change 2 * A.card ≤ Fintype.card V * (Fintype.card V - 1)
    omega
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have h1 : 2 * d * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [mul_assoc]; omega
  have h2 : 2 * d ≤ Fintype.card V - 1 :=
    Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using h1) hn_pos
  omega

/-- Every vertex of an arc-dominated digraph with `δ⁺ ≥ 1` has at least one in-neighbor. -/
lemma exists_inNbr_of_arcDominated [Fintype V] {D : Digraph V}
    (hdom : IsArcDominated D) (hdeg : ∀ v : V, 1 ≤ outDeg D v) (v : V) :
    ∃ u : V, D.adj u v := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg v)
  obtain ⟨p, hpv, _⟩ := hdom v w (Finset.mem_filter.mp hw).2
  exact ⟨p, hpv⟩

/-- **External Predecessor Cycle Lemma:**
In any finite oriented arc-dominated digraph `D`, for any induced directed cycle `K`, the
external predecessor set `E(K) = {v ∉ K | ∃ x ∈ K, v → x}` contains a directed cycle. -/
theorem external_predecessor_cycle_of_induced [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    {K : List V} (hK : IsInducedDirCycle D K) :
    ∃ c : List V, IsDirCycle D c ∧ ∀ v ∈ c, v ∉ K ∧ ∃ x ∈ K, D.adj v x := by
  let X := K.toFinset
  have hlen2 : 2 ≤ K.length := dicycle_length_ge_two hK.1
  have hSne : (Finset.univ.filter fun v : V => v ∉ X ∧ ∃ x ∈ X, D.adj v x).Nonempty := by
    have h01 : D.adj (K[0]'(by omega)) (K[1]'(by omega)) :=
      isDirWalk_adj_getElem hK.1.choose_spec.2.1 0 (by omega)
    obtain ⟨w, hw0, hw1⟩ := hdom _ _ h01
    have hw_notX : w ∉ X := by
      intro hwX
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hwX)
      have h0 := hK.2 k 0 hk (by omega) hw0
      have h1 := hK.2 k 1 hk (by omega) hw1
      omega
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notX, K[0]'(by omega),
      List.mem_toFinset.mpr (List.getElem_mem (by omega)), hw0⟩⟩
  obtain ⟨c, hc, hc_prop⟩ := arcDominated_disjoint_cycle_of_acyclic_or_induced
    hori hdom X (Or.inr ⟨K, hK, rfl⟩) hSne
  refine ⟨c, hc, fun v hv => ?_⟩
  obtain ⟨hnotX, x, hxX, hvx⟩ := hc_prop v hv
  exact ⟨fun h => hnotX (List.mem_toFinset.mpr h), x, List.mem_toFinset.mp hxX, hvx⟩

/-- **Mutual Arc Lemma:**
In any finite oriented arc-dominated digraph with `¬ HasDisjointDirCycles D 3`, any two
vertex-disjoint induced directed cycles send arcs in both directions. -/
theorem mutual_arcs_of_disjoint_induced_of_nu_le_two [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hnu : ¬ HasDisjointDirCycles D 3)
    {K₁ K₂ : List V} (hK₁ : IsInducedDirCycle D K₁) (hK₂ : IsInducedDirCycle D K₂)
    (hdisj : ∀ v, v ∈ K₁ → v ∉ K₂) :
    (∃ u ∈ K₁, ∃ v ∈ K₂, D.adj u v) ∧ (∃ u ∈ K₂, ∃ v ∈ K₁, D.adj u v) := by
  constructor
  · by_contra hno
    push Not at hno
    exact hnu (arcDominated_three_disjoint_of_no_arc_to_induced hori hdom hK₁.1 hK₂ hdisj hno)
  · by_contra hno
    push Not at hno
    exact hnu (arcDominated_three_disjoint_of_no_arc_to_induced hori hdom hK₂.1 hK₁
      (fun v h2 h1 => hdisj v h1 h2) hno)

/-- **Source-Omission Lemma:**
If `outNeighbors D z` is nonempty and acyclic, its source `y* ∈ outNeighbors D z` cannot satisfy
`z ∈ c` for any directed cycle `c` contained inside `inNeighbors D y*`. -/
theorem exists_outNbr_not_in_cycle_of_acyclic [Fintype V] [DecidableEq V]
    {D : Digraph V} {z : V} (hne : (outNeighbors D z).Nonempty)
    (hacyc : AcyclicOn D (outNeighbors D z)) :
    ∃ y ∈ outNeighbors D z, ∀ c : List V, IsDirCycle D c → (∀ x ∈ c, D.adj x y) → z ∉ c := by
  obtain ⟨y, hy, hsrc⟩ := exists_source_on hacyc hne
  refine ⟨y, hy, fun c hc hcin hz => ?_⟩
  obtain ⟨w, hwc, hzw⟩ := dicycle_exists_succ hc hz
  exact hsrc w (mem_outNeighbors_iff.mpr hzw) (hcin w hwc)

/-- **Triangle-Free Orientation-Preserving Contraction:**
In any triangle-free orientation `D`, out-pruned contraction `contractArcOutPruned D u v` along
any arc `u → v` produces an orientation (creates no digons). -/
theorem isOriented_contractArcOutPruned_of_triangleFree
    {D : Digraph V} (hori : IsOriented D) (htf : IsTriangleFree D)
    {u v : V} (huv : D.adj u v) :
    IsOriented (contractArcOutPruned D u v) := by
  intro a b hab hba
  have hne : a ≠ b := hab.1
  have hab' := hab.2
  have hba' := hba.2
  by_cases hav : a.1 = v
  · have hbv : b.1 ≠ v := fun h => hne (Subtype.ext (hav.trans h.symm))
    simp only [hav, hbv, ↓reduceIte] at hab' hba'
    rcases hba' with hbv_adj | hbu_adj
    · exact hori v b.1 hab' hbv_adj
    · exact htf u v b.1 ⟨huv, hab', hbu_adj⟩
  · by_cases hbv : b.1 = v
    · simp only [hav, hbv, ↓reduceIte] at hab' hba'
      rcases hab' with hav_adj | hau_adj
      · exact hori v a.1 hba' hav_adj
      · exact htf u v a.1 ⟨huv, hba', hau_adj⟩
    · simp only [hav, hbv, ↓reduceIte] at hab' hba'
      exact hori a.1 b.1 hab' hba'

end Foundations

/-! ## Section 2: General Two-Cycle Packing & In-Cycle Obstruction Hierarchy -/

section ObstructionHierarchy

variable {V : Type*}

private lemma hasDisjointDirCycles_two_of_minOutDeg_ge_three_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m → (∀ v : Fin n, 3 ≤ outDeg D v) →
      HasDisjointDirCycles D 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hdeg3
      by_contra hno2
      -- Step 1a: Every vertex has out-degree exactly `3`, and `4 ≤ n`.
      have hout3 : ∀ v : Fin n, outDeg D v = 3 := by
        intro v
        have h3 := hdeg3 v
        by_contra hne3
        have hge4 : 4 ≤ outDeg D v := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v)
        have hvw : D.adj v w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ (v, w), hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, w), hmem⟩
          omega
        have hdeg3' : ∀ u : Fin n, 3 ≤ outDeg D' u := by
          intro u
          by_cases huv : u = v
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj u x) =
                (Finset.univ.filter fun x => D.adj u x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            unfold outDeg
            rw [heq, Finset.card_erase_of_mem hw]
            change 3 ≤ outDeg D u - 1; omega
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            unfold outDeg; rw [heq]; exact hdeg3 u
        exact hno2 (hasDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg3'))
      have hn4 : 4 ≤ n := by
        let v₀ : Fin n := ⟨0, hn⟩
        have hsub : Finset.univ.filter (fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2),
            Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hc
        change outDeg D v₀ ≤ n - 1 at hc
        have := hout3 v₀; omega
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 3 ≤ outDeg D' u) → HasDisjointDirCycles D' 2 := by
        intro x D' hdeg'
        have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
          have hn1 : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
          have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
            simpa [Fintype.card_subtype_compl] using (Nat.sub_add_cancel hn1)
          rw [Fintype.card_fin] at h1; omega
        let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} :=
          (Fintype.equivFinOfCardEq hcard').symm
        let D'' := D'.comap e
        have hdeg'' : ∀ i : Fin (n - 1), 3 ≤ outDeg D'' i := by
          intro i
          have heq : outDeg D'' i = outDeg D' (e i) := by
            refine Finset.card_bij (fun j _ => e j)
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h => e.injective h) fun w hw => ?_
            refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
            simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
          rw [heq]; exact hdeg' (e i)
        have h2'' := ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg''
        exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h2''
      -- Step 1b: Every vertex has `1 ≤ inDeg D v`.
      have hin1 : ∀ v : Fin n, 1 ≤ inDeg D v := by
        intro z
        by_contra h0
        have hno_in : ∀ u : Fin n, ¬ D.adj u z := fun u huz => by
          have hpos : 0 < inDeg D z := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩⟩
          omega
        let D' : Digraph {v : Fin n // v ≠ z} :=
          { adj := fun a b => D.adj a.1 b.1, loopless := fun a => D.loopless a.1 }
        have hdeg' : ∀ u : {v : Fin n // v ≠ z}, 3 ≤ outDeg D' u := by
          intro u
          have heq : outDeg D' u = outDeg D u.1 := by
            refine Finset.card_bij (fun b _ => b.1)
              (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
              (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
            have huw : D.adj u.1 w := (Finset.mem_filter.mp hw).2
            have hwz : w ≠ z := fun h => hno_in u.1 (h ▸ huw)
            exact ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
          rw [heq]; exact hdeg3 u.1
        exact hno2 (hasDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective
          (fun _ _ h => h) (hrec_sub z D' hdeg'))
      -- Step 1c: `D` is oriented (no digons).
      have hori : IsOriented D := by
        intro x y hxy hyx
        have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
        let S : Finset (Fin n) := Finset.univ \ ({x, y} : Finset (Fin n))
        have hScard : S.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hxy_ne]
        have : Nonempty {v : Fin n // v ∈ S} := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          exact ⟨⟨w, hw⟩⟩
        have hdegS : ∀ u : {v : Fin n // v ∈ S}, 1 ≤ outDeg (D.induce S) u := by
          intro u
          have hsub : (Finset.univ.filter fun w => D.adj u.1 w) ⊆
              (Finset.univ.filter fun w => w ∈ S ∧ D.adj u.1 w) ∪ {x, y} := by
            intro w hw
            by_cases hxyw : w ∈ ({x, y} : Finset (Fin n))
            · exact Finset.mem_union_right _ hxyw
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_univ w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hxyw⟩,
                  (Finset.mem_filter.mp hw).2⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_pair hxy_ne] at hc
          have h3 := hdeg3 u.1
          have hpos : 0 < (Finset.univ.filter fun w => w ∈ S ∧ D.adj u.1 w).card := by
            change 3 ≤ (Finset.univ.filter fun w => D.adj u.1 w).card at h3; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          rcases (Finset.mem_filter.mp hw).2 with ⟨hwS, huw⟩
          exact Finset.card_pos.mpr ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
        obtain ⟨c₂', hc₂'⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce S) hdegS
        obtain ⟨hc₂_cyc, hc₂_in_S⟩ := lift_dirCycle_from_induce hc₂'
        have hdig : IsDirCycle D [x, y] :=
          ⟨List.cons_ne_nil _ _, by simp [hxy_ne], ⟨hxy, trivial⟩, hyx⟩
        refine hno2 (hasDisjointDirCycles_two_of_pair hdig hc₂_cyc fun w hw1 hw2 => ?_)
        exact (Finset.mem_sdiff.mp (hc₂_in_S w hw2)).2 (by simp at hw1; simp [hw1])
      -- Step 2: `D` is arc-dominated via `contractArcOutPruned`.
      have hdom : IsArcDominated D := by
        intro x y hxy
        by_contra hno_u
        push Not at hno_u
        have hdeg_c : ∀ a : {v : Fin n // v ≠ x}, 3 ≤ outDeg (contractArcOutPruned D x y) a := by
          intro a
          by_cases hay : a.1 = y
          · have hle : outDeg D y ≤ outDeg (contractArcOutPruned D x y) a := by
              refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have hyw : D.adj y w := (Finset.mem_filter.mp hw).2
                have hwx : w ≠ x := fun h => hori x y hxy (h ▸ hyw)
                have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
                simp only [hwx, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
                simp only [hay, ↓reduceIte]; exact hyw
              · intro w₁ hw₁ w₂ hw₂ heq
                have hw₁x : w₁ ≠ x := fun h => hori x y hxy (h ▸ (Finset.mem_filter.mp hw₁).2)
                have hw₂x : w₂ ≠ x := fun h => hori x y hxy (h ▸ (Finset.mem_filter.mp hw₂).2)
                simp only [hw₁x, hw₂x, ↓reduceDIte] at heq
                exact congrArg Subtype.val heq
            have := hdeg3 y; omega
          · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
            let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
            have hle : outDeg D a.1 ≤ outDeg (contractArcOutPruned D x y) a := by
              refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have haw : D.adj a.1 w := (Finset.mem_filter.mp hw).2
                by_cases hwx : w = x
                · subst hwx; simp only [↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => hay (congrArg Subtype.val h), ?_⟩
                  simp only [hay, y', ↓reduceIte]; exact Or.inr haw
                · simp only [hwx, ↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => D.loopless a.1 (congrArg Subtype.val h ▸ haw), ?_⟩
                  by_cases hwy : w = y
                  · simp only [hay, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ haw)
                  · simp only [hay, hwy, ↓reduceIte]; exact haw
              · intro w₁ hw₁ w₂ hw₂ heq
                have ha1 : D.adj a.1 w₁ := (Finset.mem_filter.mp hw₁).2
                have ha2 : D.adj a.1 w₂ := (Finset.mem_filter.mp hw₂).2
                by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
                · exact h1.trans h2.symm
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw2y : w₂ = y := (congrArg Subtype.val heq).symm
                  exact False.elim (hno_u a.1 (h1 ▸ ha1) (hw2y ▸ ha2))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw1y : w₁ = y := congrArg Subtype.val heq
                  exact False.elim (hno_u a.1 (h2 ▸ ha2) (hw1y ▸ ha1))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Subtype.val heq
            have := hdeg3 a.1; omega
        exact hno2 (hasDisjointDirCycles_of_contractArcOutPruned hxy
          (hrec_sub x (contractArcOutPruned D x y) hdeg_c))
      -- Step 3: Every `inNeighbors D y` contains an induced cycle, forcing `inDeg D y = 3` and
      -- making `inNeighbors D y` a directed triangle everywhere.
      have hin_ge3_cyc : ∀ y : Fin n, 3 ≤ inDeg D y ∧
          ∃ c : List (Fin n), IsDirCycle D c ∧ 3 ≤ c.length ∧ ∀ x ∈ c, D.adj x y := by
        intro y
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 y)
        obtain ⟨c, hc_ind, hc_in⟩ :=
          arcDominated_inNeighbors_has_induced_dirCycle hdom ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
        have hlen3 := oriented_dicycle_length_ge_three hori hc_ind.1
        have hsub : c.toFinset ⊆ inNeighbors D y := fun x hx =>
          mem_inNeighbors_iff.mpr (hc_in x (List.mem_toFinset.mp hx))
        have hc_le := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hc_ind.1.choose_spec.1, card_inNeighbors] at hc_le
        exact ⟨by omega, c, hc_ind.1, hlen3, hc_in⟩
      have hin_eq3 : ∀ y : Fin n, inDeg D y = 3 := by
        have hsum : ∑ y : Fin n, inDeg D y = ∑ _y : Fin n, 3 := by
          rw [sum_inDeg_eq_arcFinset_card, ← sum_outDeg_eq_arcFinset_card]
          exact Finset.sum_congr rfl fun v _ => hout3 v
        intro y
        exact ((Finset.sum_eq_sum_iff_of_le (fun v _ => (hin_ge3_cyc v).1)).mp hsum.symm
          y (Finset.mem_univ y)).symm
      have hin_tri : ∀ y : Fin n,
          ∃ x₁ x₂ x₃ : Fin n,
            x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
            inNeighbors D y = {x₁, x₂, x₃} ∧
            D.adj x₁ x₂ ∧ D.adj x₂ x₃ ∧ D.adj x₃ x₁ := by
        intro y
        obtain ⟨_, c, hc, hlen3, hcin⟩ := hin_ge3_cyc y
        have hsub : c.toFinset ⊆ inNeighbors D y := fun x hx =>
          mem_inNeighbors_iff.mpr (hcin x (List.mem_toFinset.mp hx))
        have hc_le := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hc.choose_spec.1, card_inNeighbors, hin_eq3 y] at hc_le
        have hc3 : c.length = 3 := by omega
        rcases hc with ⟨_, hnd, hw, hcl⟩
        match c, hc3 with
        | [a, b, d], _ =>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
            List.nodup_nil, and_true] at hnd
          obtain ⟨⟨hab, had⟩, hbd⟩ := hnd
          simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
            List.getLast_singleton, List.head_cons] at hw hcl
          have hset : inNeighbors D y = {a, b, d} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;>
                exact mem_inNeighbors_iff.mpr (hcin _ (by simp))
            · rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd,
                card_inNeighbors]
              exact (hin_eq3 y).le
          exact ⟨a, b, d, hab, had, hbd, hset, hw.1, hw.2.1, hcl⟩
      -- Step 4: Topological ordering on `W = V \ {x₁, x₂, x₃, y₀}` forces `inDeg D w₂ ≤ 2`.
      let y₀ : Fin n := ⟨0, hn⟩
      obtain ⟨x₁, x₂, x₃, h12, h13, h23, hNy₀, ha12, ha23, ha31⟩ := hin_tri y₀
      have hx₁y₀ : D.adj x₁ y₀ := mem_inNeighbors_iff.mp (by rw [hNy₀]; simp)
      have hx₂y₀ : D.adj x₂ y₀ := mem_inNeighbors_iff.mp (by rw [hNy₀]; simp)
      have hx₃y₀ : D.adj x₃ y₀ := mem_inNeighbors_iff.mp (by rw [hNy₀]; simp)
      have hC₁ : IsDirCycle D [x₁, x₂, x₃] :=
        ⟨List.cons_ne_nil _ _, by simp [h12, h13, h23], ⟨ha12, ha23, trivial⟩, ha31⟩
      let fourSet : Finset (Fin n) := {x₁, x₂, x₃, y₀}
      let W : Finset (Fin n) := Finset.univ \ fourSet
      have hNy₀_out_W : outNeighbors D y₀ ⊆ W := by
        intro w hw
        have hy₀w : D.adj y₀ w := mem_outNeighbors_iff.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwf => ?_⟩
        simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with h | h | h | h
        · exact hori x₁ y₀ hx₁y₀ (h ▸ hy₀w)
        · exact hori x₂ y₀ hx₂y₀ (h ▸ hy₀w)
        · exact hori x₃ y₀ hx₃y₀ (h ▸ hy₀w)
        · exact D.loopless y₀ (h ▸ hy₀w)
      have hW3 : 3 ≤ W.card := by
        have h1 := Finset.card_le_card hNy₀_out_W
        rw [card_outNeighbors, hout3 y₀] at h1; exact h1
      have hW_acyc : AcyclicOn D W := by
        intro c hc
        obtain ⟨hcD, hcW⟩ := lift_dirCycle_from_induce hc
        refine hno2 (hasDisjointDirCycles_two_of_pair hC₁ hcD fun w hw1 hw2 => ?_)
        exact (Finset.mem_sdiff.mp (hcW w hw2)).2 (by
          simp only [fourSet, Finset.mem_insert, Finset.mem_singleton]
          simp at hw1; tauto)
      obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic W.card (D.induce W)
        (Fintype.card_coe W) hW_acyc
      let w₁_sub : {v : Fin n // v ∈ W} := ord.symm ⟨0, by omega⟩
      let w₂_sub : {v : Fin n // v ∈ W} := ord.symm ⟨1, by omega⟩
      let w₁ : Fin n := w₁_sub.1
      let w₂ : Fin n := w₂_sub.1
      have hw₁W : w₁ ∈ W := w₁_sub.2
      have hw₂W : w₂ ∈ W := w₂_sub.2
      have hw₁_ne_w₂ : w₁ ≠ w₂ := fun h => by
        have : w₁_sub = w₂_sub := Subtype.ext h
        have := congrArg (fun z => (ord z).val) this
        simp [w₁_sub, w₂_sub] at this
      have hNw₁_sub : inNeighbors D w₁ ⊆ fourSet := by
        intro u hu
        have huw₁ : D.adj u w₁ := mem_inNeighbors_iff.mp hu
        by_contra hu_not
        have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩
        have hlt := hord ⟨u, huW⟩ w₁_sub huw₁
        simp [w₁_sub] at hlt
      obtain ⟨a₁, a₂, a₃, _, _, _, hNw₁_eq, haa12, haa23, haa31⟩ := hin_tri w₁
      have hy₀_not_Nw₁ : y₀ ∉ inNeighbors D w₁ := by
        intro hy₀_in
        rw [hNw₁_eq] at hy₀_in
        have hsub_a : ({a₁, a₂, a₃} : Finset (Fin n)) ⊆ fourSet := hNw₁_eq ▸ hNw₁_sub
        have hex_out : ∃ v ∈ fourSet, D.adj y₀ v := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy₀_in
          rcases hy₀_in with rfl | rfl | rfl
          · exact ⟨a₂, hsub_a (by simp), haa12⟩
          · exact ⟨a₃, hsub_a (by simp), haa23⟩
          · exact ⟨a₁, hsub_a (by simp), haa31⟩
        obtain ⟨v, hv_four, hy₀v⟩ := hex_out
        exact (Finset.mem_sdiff.mp (hNy₀_out_W (mem_outNeighbors_iff.mpr hy₀v))).2 hv_four
      have hNw₁_eq_x : inNeighbors D w₁ = {x₁, x₂, x₃} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro u hu
          have huf := hNw₁_sub hu
          simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at huf ⊢
          rcases huf with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (hy₀_not_Nw₁ (h ▸ hu))
        · rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23,
            card_inNeighbors]
          exact (hin_eq3 w₁).ge
      have hx₁w₁ : D.adj x₁ w₁ := mem_inNeighbors_iff.mp (by rw [hNw₁_eq_x]; simp)
      have hx₂w₁ : D.adj x₂ w₁ := mem_inNeighbors_iff.mp (by rw [hNw₁_eq_x]; simp)
      have hx₃w₁ : D.adj x₃ w₁ := mem_inNeighbors_iff.mp (by rw [hNw₁_eq_x]; simp)
      have hno_x_w₂ : ∀ x x_next : Fin n,
          x ∈ ({x₁, x₂, x₃} : Finset (Fin n)) → x_next ∈ ({x₁, x₂, x₃} : Finset (Fin n)) →
          D.adj x x_next → D.adj x y₀ → D.adj x w₁ → ¬ D.adj x w₂ := by
        intro x x_next _ hxn_mem hxxn hxy₀ hxw₁ hxw₂
        have hxn_ne_y₀ : x_next ≠ y₀ := fun h => by
          subst h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxn_mem
          rcases hxn_mem with h1 | h1 | h1
          · exact D.loopless y₀ (h1 ▸ hx₁y₀)
          · exact D.loopless y₀ (h1 ▸ hx₂y₀)
          · exact D.loopless y₀ (h1 ▸ hx₃y₀)
        have hxn_ne_w₁ : x_next ≠ w₁ := fun h =>
          (Finset.mem_sdiff.mp hw₁W).2 (by
            rw [← h]; simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hxn_mem ⊢
            tauto)
        have hy₀_ne_w₁ : y₀ ≠ w₁ := fun h =>
          (Finset.mem_sdiff.mp hw₁W).2 (by rw [← h]; simp [fourSet])
        have hw₂_not_3 : w₂ ∉ ({x_next, y₀, w₁} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => (Finset.mem_sdiff.mp hw₂W).2 (by
            rw [h]; simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hxn_mem ⊢
            tauto),
            fun h => (Finset.mem_sdiff.mp hw₂W).2 (by rw [h]; simp [fourSet]),
            hw₁_ne_w₂.symm⟩
        have hsub : ({w₂, x_next, y₀, w₁} : Finset (Fin n)) ⊆ outNeighbors D x := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          refine mem_outNeighbors_iff.mpr ?_
          rcases ht with rfl | rfl | rfl | rfl; exact hxw₂; exact hxxn; exact hxy₀; exact hxw₁
        have hc4 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hw₂_not_3,
          Finset.card_insert_of_notMem (by simp [hxn_ne_y₀, hxn_ne_w₁]),
          Finset.card_pair hy₀_ne_w₁, card_outNeighbors, hout3 x] at hc4
        omega
      have hnx₁w₂ : ¬ D.adj x₁ w₂ := hno_x_w₂ x₁ x₂ (by simp) (by simp) ha12 hx₁y₀ hx₁w₁
      have hnx₂w₂ : ¬ D.adj x₂ w₂ := hno_x_w₂ x₂ x₃ (by simp) (by simp) ha23 hx₂y₀ hx₂w₁
      have hnx₃w₂ : ¬ D.adj x₃ w₂ := hno_x_w₂ x₃ x₁ (by simp) (by simp) ha31 hx₃y₀ hx₃w₁
      have hNw₂_sub : inNeighbors D w₂ ⊆ {y₀, w₁} := by
        intro u hu
        have huw₂ : D.adj u w₂ := mem_inNeighbors_iff.mp hu
        by_cases huf : u ∈ fourSet
        · simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at huf
          rcases huf with rfl | rfl | rfl | rfl
          · exact False.elim (hnx₁w₂ huw₂)
          · exact False.elim (hnx₂w₂ huw₂)
          · exact False.elim (hnx₃w₂ huw₂)
          · exact Finset.mem_insert_self y₀ {w₁}
        · have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huf⟩
          have hlt := hord ⟨u, huW⟩ w₂_sub huw₂
          have h0 : (ord ⟨u, huW⟩).val = 0 := by simp [w₂_sub] at hlt; omega
          have heq_sub : (⟨u, huW⟩ : {v : Fin n // v ∈ W}) = w₁_sub :=
            ord.injective (Fin.ext (by simp [w₁_sub, h0]))
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg Subtype.val heq_sub))
      have hle2 : inDeg D w₂ ≤ 2 := by
        rw [← card_inNeighbors]
        exact (Finset.card_le_card hNw₂_sub).trans Finset.card_le_two
      have h3 := hin_eq3 w₂
      omega

/-- **Two-Cycle Packing Theorem (`δ⁺ ≥ 3 ⇒ ν ≥ 2`):**
Every finite nonempty loopless digraph (digons allowed) with minimum out-degree at least `3`
contains two pairwise vertex-disjoint directed cycles. -/
theorem hasDisjointDirCycles_two_of_minOutDeg_ge_three [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 3 ≤ outDeg D v) :
    HasDisjointDirCycles D 2 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hdeg' : ∀ i : Fin (Fintype.card V), 3 ≤ outDeg D' i := fun i => by
    have heq : outDeg D' i = outDeg D (e i) := by
      refine Finset.card_bij (fun j _ => e j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => e.injective h) fun w hw => ?_
      exact ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2⟩, e.apply_symm_apply w⟩
    rw [heq]; exact hdeg (e i)
  exact hasDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
    (hasDisjointDirCycles_two_of_minOutDeg_ge_three_fin (Fintype.card V) Fintype.card_pos
      (arcFinset D').card D' rfl hdeg')

/-- **Feedback-Set Lower Bound (`τ ≥ 5`) for In-Cycle `δ⁺ ≥ 4` Orientations:**
Every finite nonempty orientation with `δ⁺ ≥ 4` and `InCycleAtDeg D 4` has no feedback vertex set
of cardinality `≤ 4`. -/
theorem no_fvs_card_le_four_of_inCycle_degFour [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 4) {F : Finset V} (hF : F.card ≤ 4) :
    ¬ IsFeedbackVertexSet D F := by
  intro hfvs
  have hcardV : 9 ≤ Fintype.card V := oriented_card_ge_of_minOutDeg hori hdeg
  let W : Finset V := Finset.univ \ F
  have hWcard : W.card = Fintype.card V - F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hWacyc : AcyclicOn D W := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcW
    obtain ⟨v, hvc, hvF⟩ := hfvs c hc
    exact (Finset.mem_sdiff.mp (hcW v hvc)).2 hvF
  obtain ⟨s, hsW, hssink⟩ := exists_sink_on hWacyc hWne
  have hout_sub : outNeighbors D s ⊆ F := by
    intro w hw
    by_contra hwF
    exact hssink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwF⟩) (mem_outNeighbors_iff.mp hw)
  have hs_le4 : outDeg D s ≤ 4 := by
    rw [← card_outNeighbors]
    exact (Finset.card_le_card hout_sub).trans hF
  have hs_eq4 : outDeg D s = 4 := by have := hdeg s; omega
  have hout_eq_F : outNeighbors D s = F :=
    Finset.eq_of_subset_of_card_le hout_sub (by rw [card_outNeighbors, hs_eq4]; exact hF)
  obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hinc s hs_eq4)
  obtain ⟨v, hvc, hvF⟩ := hfvs c hc
  have hsv : D.adj s v := mem_outNeighbors_iff.mp (hout_eq_F.symm ▸ hvF)
  exact hori s v hsv (hcin v hvc)

/-- **Double-Hitting `5`-Set Exclusion for In-Cycle `δ⁺ ≥ 4` Orientations:**
Every finite nonempty orientation with `δ⁺ ≥ 4` and `InCycleAtDeg D 4` has no vertex set of size
`≤ 5` meeting every directed cycle in at least `2` vertices. -/
theorem no_doubleHitting_five_of_inCycle_degFour [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 4) {P : Finset V} (hP : P.card ≤ 5) :
    ¬ IsDoubleHittingSet D P := by
  intro hdh
  by_cases hP4 : P.card ≤ 4
  · refine no_fvs_card_le_four_of_inCycle_degFour hori hdeg hinc hP4 fun c hc => ?_
    have hpos : 0 < (c.toFinset ∩ P).card := by have := hdh c hc; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, List.mem_toFinset.mp (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
  · have hP5 : P.card = 5 := by omega
    obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    let F := P.erase p
    have hFcard : F.card ≤ 4 := by rw [Finset.card_erase_of_mem hpP]; omega
    refine no_fvs_card_le_four_of_inCycle_degFour hori hdeg hinc hFcard fun c hc => ?_
    have h2 := hdh c hc
    have hnot_sub : ¬ (c.toFinset ∩ P) ⊆ {p} := by
      intro hsub
      have hle := Finset.card_le_card hsub
      simp at hle; omega
    obtain ⟨v, hv_int, hv_nep⟩ := Finset.not_subset.mp hnot_sub
    exact ⟨v, List.mem_toFinset.mp (Finset.mem_inter.mp hv_int).1,
      Finset.mem_erase.mpr ⟨by simpa using hv_nep, (Finset.mem_inter.mp hv_int).2⟩⟩

lemma reaches_mem_of_isOutClosed {D : Digraph V} {S : Finset V}
    (hclosed : D.IsOutClosed S) {u v : V} (hreach : D.Reaches u v) (hu : u ∈ S) : v ∈ S := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hu
  | @head a b hab _ ih => exact ih (hclosed a hu b hab)

/-- **Sink-SCC Strong Reduction for In-Cycle `δ⁺ ≥ 4`, `ν ≤ 2` Orientations:**
For any sink strong component `S = scc D u₀` (`D.IsOutClosed S`), `D.induce S` inherits strong
connectivity, orientation, `δ⁺ ≥ 4`, `InCycleAtDeg 4`, and `ν ≤ 2`, while `D - S` is acyclic. -/
theorem sink_scc_inCycle_reduction [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 4) (hnu : ¬ HasDisjointDirCycles D 3)
    {u₀ : V} (hclosed : D.IsOutClosed (scc D u₀)) :
    let S := scc D u₀
    (D.induce S).IsStronglyConnected ∧
    IsOriented (D.induce S) ∧
    (∀ v : {x : V // x ∈ S}, 4 ≤ outDeg (D.induce S) v) ∧
    InCycleAtDeg (D.induce S) 4 ∧
    ¬ HasDisjointDirCycles (D.induce S) 3 ∧
    AcyclicOn D (Finset.univ \ S) := by
  intro S
  have hsc : (D.induce S).IsStronglyConnected := scc_induce_isStronglyConnected D u₀
  have horiS : IsOriented (D.induce S) := fun u v huv hvu => hori u.1 v.1 huv hvu
  have houtS_eq : ∀ v : {x : V // x ∈ S}, outDeg (D.induce S) v = outDeg D v.1 := fun v => by
    rw [outDeg_induce_eq_filter_card]
    unfold outDeg
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hvw => hclosed v.1 v.2 w hvw
  have hdegS : ∀ v : {x : V // x ∈ S}, 4 ≤ outDeg (D.induce S) v := fun v => by
    rw [houtS_eq v]; exact hdeg v.1
  have hnuS : ¬ HasDisjointDirCycles (D.induce S) 3 := fun h =>
    hnu (hasDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective (fun _ _ h => h) h)
  have : Nonempty {x : V // x ∈ S} := ⟨⟨u₀, mem_scc_self D u₀⟩⟩
  have hS2 : HasDisjointDirCycles (D.induce S) 2 :=
    hasDisjointDirCycles_two_of_minOutDeg_ge_three (D.induce S) fun v => by
      have := hdegS v; omega
  obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
  have hRestAcyc : AcyclicOn D (Finset.univ \ S) := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcR
    refine hnu (hasDisjointDirCycles_three_of_triple (hC₂_cyc 0) (hC₂_cyc 1) hc
      (hC₂_disj 0 1 (by decide))
      (fun v hv0 hvc => (Finset.mem_sdiff.mp (hcR v hvc)).2 (hC₂_inS 0 v hv0))
      (fun v hv1 hvc => (Finset.mem_sdiff.mp (hcR v hvc)).2 (hC₂_inS 1 v hv1)))
  have hincS : InCycleAtDeg (D.induce S) 4 := by
    intro v hv4
    rw [houtS_eq v] at hv4
    obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hinc v.1 hv4)
    have hexS : ∃ x ∈ c, x ∈ S := by
      by_contra hnone
      push Not at hnone
      exact acyclicOn_iff_no_dirCycle_in.mp hRestAcyc c hc fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnone x hx⟩
    obtain ⟨x₀, hx₀c, hx₀S⟩ := hexS
    have hallS : ∀ y ∈ c, y ∈ S := fun y hy =>
      reaches_mem_of_isOutClosed hclosed (dicycle_reaches_all hc hx₀c hy) hx₀S
    obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hc hallS
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun y hy => ?_⟩
    exact hcin y.1 (hmap ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)
  exact ⟨hsc, horiS, hdegS, hincS, hnuS, hRestAcyc⟩

/-- Existence version of `sink_scc_inCycle_reduction` via `exists_sink_scc`. -/
theorem exists_sink_scc_inCycle_reduction [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 4) (hnu : ¬ HasDisjointDirCycles D 3) :
    ∃ u₀ : V,
      D.IsOutClosed (scc D u₀) ∧
      (D.induce (scc D u₀)).IsStronglyConnected ∧
      IsOriented (D.induce (scc D u₀)) ∧
      (∀ v : {x : V // x ∈ scc D u₀}, 4 ≤ outDeg (D.induce (scc D u₀)) v) ∧
      InCycleAtDeg (D.induce (scc D u₀)) 4 ∧
      ¬ HasDisjointDirCycles (D.induce (scc D u₀)) 3 ∧
      AcyclicOn D (Finset.univ \ scc D u₀) := by
  obtain ⟨u₀, hclosed⟩ := exists_sink_scc D
  exact ⟨u₀, hclosed, sink_scc_inCycle_reduction hori hdeg hinc hnu hclosed⟩

/-- **Protected-Arc Out-Degree Pruning Lemma:**
Let `D` be a finite orientation with `δ⁺ ≥ 4`, `InCycleAtDeg D 4`, and low set
`L = {w | outDeg D w = 4}`. Each low vertex `w ∈ L` protects at most `2` out-arcs of any high
vertex `v ∉ L` (`v → w` and `v`'s unique successor on a chosen in-cycle of `w`). Consequently,
deleting unprotected out-arcs produces a subdigraph `D'` with the exact same low set `L`,
`∀ v, 4 ≤ outDeg D' v ∧ outDeg D' v ≤ max 5 (2 * L.card)`, preserving orientation,
`InCycleAtDeg D' 4`, and `¬ HasDisjointDirCycles D' k` for every `k`. -/
theorem low_pruning_preserves_inCycle [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (D : Digraph V), (arcFinset D).card = m →
      IsOriented D → (∀ v : V, 4 ≤ outDeg D v) → InCycleAtDeg D 4 →
      ∃ D' : Digraph V,
        (∀ u v : V, D'.adj u v → D.adj u v) ∧
        IsOriented D' ∧
        (∀ v : V, 4 ≤ outDeg D' v ∧
          outDeg D' v ≤ max 5 (2 * (Finset.univ.filter fun w : V => outDeg D w = 4).card)) ∧
        InCycleAtDeg D' 4 ∧
        (Finset.univ.filter fun w : V => outDeg D' w = 4) =
          (Finset.univ.filter fun w : V => outDeg D w = 4) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D hm hori hdeg hinc
    let L : Finset V := Finset.univ.filter fun w : V => outDeg D w = 4
    let B : ℕ := max 5 (2 * L.card)
    by_cases hbound : ∀ v : V, outDeg D v ≤ B
    · exact ⟨D, fun _ _ h => h, hori, fun v => ⟨hdeg v, hbound v⟩, hinc, rfl⟩
    · push Not at hbound
      obtain ⟨v, hvgt⟩ := hbound
      -- For each `w ∈ L`, choose one directed cycle `C w ⊆ inNeighbors D w`.
      have hexC : ∀ w : V, w ∈ L → ∃ c : List V, IsDirCycle D c ∧ ∀ x ∈ c, D.adj x w :=
        fun w hw => hasInCycle_iff_exists_dirCycle_in.mp (hinc w (Finset.mem_filter.mp hw).2)
      let cyc : ∀ w : V, w ∈ L → List V := fun w hw => (hexC w hw).choose
      have hcyc_spec : ∀ w (hw : w ∈ L), IsDirCycle D (cyc w hw) ∧ ∀ x ∈ cyc w hw, D.adj x w :=
        fun w hw => (hexC w hw).choose_spec
      -- For each `w ∈ L`, protect `{w}` and (if `v ∈ cyc w`) the successor of `v` on `cyc w`.
      let succOf : ∀ w : V, w ∈ L → Finset V := fun w hw =>
        if hv : v ∈ cyc w hw then
          let idx := (List.mem_iff_getElem.mp hv).choose
          let hidx := (List.mem_iff_getElem.mp hv).choose_spec.1
          {w, (cyc w hw)[(idx + 1) % (cyc w hw).length]'(Nat.mod_lt _ (by omega))}
        else ∅
      have hsucc_card : ∀ w (hw : w ∈ L), (succOf w hw).card ≤ 2 := fun w hw => by
        dsimp only [succOf]
        split_ifs
        · exact Finset.card_le_two
        · simp
      let prot : Finset V := L.attach.biUnion fun w => succOf w.1 w.2
      have hprot_card : prot.card ≤ 2 * L.card := by
        calc prot.card ≤ ∑ w ∈ L.attach, (succOf w.1 w.2).card := Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ L.attach, 2 := Finset.sum_le_sum fun w _ => hsucc_card w.1 w.2
          _ = 2 * L.card := by simp [mul_comm]
      have hnot_sub : ¬ outNeighbors D v ⊆ prot := by
        intro hsub
        have hle := Finset.card_le_card hsub
        rw [card_outNeighbors] at hle
        have : 2 * L.card ≤ B := le_max_right _ _
        omega
      obtain ⟨y, hyO, hy_not_prot⟩ := Finset.not_subset.mp hnot_sub
      have hvy : D.adj v y := mem_outNeighbors_iff.mp hyO
      let D₁ := deleteArc D v y
      have hD₁_sub : ∀ a b, D₁.adj a b → D.adj a b := fun _ _ h => h.1
      have hori₁ : IsOriented D₁ := fun a b h1 h2 => hori a b h1.1 h2.1
      have harc₁ : arcFinset D₁ = (arcFinset D).erase (v, y) := by
        ext ⟨a, b⟩; simp [arcFinset, D₁, deleteArc, and_comm]
      have hm₁ : (arcFinset D₁).card < m := by
        have hmem : (v, y) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy⟩
        rw [harc₁, Finset.card_erase_of_mem hmem, hm]
        have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, y), hmem⟩
        omega
      have hout₁ : ∀ u : V, outDeg D₁ u = if u = v then outDeg D v - 1 else outDeg D u := fun u => by
        by_cases huv : u = v
        · subst huv
          have heq : (Finset.univ.filter fun x => D₁.adj u x) =
              (Finset.univ.filter fun x => D.adj u x).erase y := by
            ext x; simp [D₁, deleteArc, and_comm]
          simp only [↓reduceIte]
          change (Finset.univ.filter fun x => D₁.adj u x).card = (outNeighbors D u).card - 1
          rw [heq]
          exact Finset.card_erase_of_mem hyO
        · have heq : (Finset.univ.filter fun x => D₁.adj u x) =
              Finset.univ.filter fun x => D.adj u x := by
            ext x; simp [D₁, deleteArc, huv]
          simp only [huv, ↓reduceIte]
          unfold outDeg; rw [heq]
      have hv_ge6 : 6 ≤ outDeg D v := by have : 5 ≤ B := le_max_left _ _; omega
      have hdeg₁ : ∀ u : V, 4 ≤ outDeg D₁ u := fun u => by
        rw [hout₁ u]; split_ifs with huv
        · omega
        · exact hdeg u
      have hL₁_eq : (Finset.univ.filter fun w : V => outDeg D₁ w = 4) = L := by
        ext w
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, hout₁ w]
        split_ifs with hwv
        · subst hwv; omega
        · rfl
      have hinc₁ : InCycleAtDeg D₁ 4 := by
        intro w hw4
        have hwL : w ∈ L := by
          rw [← hL₁_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw4⟩
        obtain ⟨hc, hcin⟩ := hcyc_spec w hwL
        refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨cyc w hwL, ?_, ?_⟩
        · -- Every cycle arc of `cyc w hwL` is distinct from `(v, y)`.
          have hno_vy : ∀ (i : ℕ) (hi : i < (cyc w hwL).length),
              ¬ ((cyc w hwL)[i]'hi = v ∧
                 (cyc w hwL)[(i + 1) % (cyc w hwL).length]'(Nat.mod_lt _ (by omega)) = y) := by
            intro i hi ⟨hiv, hsucc_y⟩
            have hv_mem : v ∈ cyc w hwL := hiv ▸ List.getElem_mem hi
            have hidx_eq : (List.mem_iff_getElem.mp hv_mem).choose = i := by
              have hget1 := (List.mem_iff_getElem.mp hv_mem).choose_spec.2
              have hlt1 := (List.mem_iff_getElem.mp hv_mem).choose_spec.1
              have hinj := List.nodup_iff_injective_getElem.mp hc.choose_spec.1
              have hfin := hinj (a₁ := ⟨_, hlt1⟩) (a₂ := ⟨i, hi⟩) (hget1.trans hiv.symm)
              exact congrArg Fin.val hfin
            have hy_prot : y ∈ prot := by
              refine Finset.mem_biUnion.mpr ⟨⟨w, hwL⟩, Finset.mem_attach _ _, ?_⟩
              dsimp only [succOf]
              simp only [hv_mem, ↓reduceDIte]
              refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
              rw [← hsucc_y]
              congr 1; exact hidx_eq.symm ▸ rfl
            exact hy_not_prot hy_prot
          rcases hc with ⟨hne, hnd, hw, hcl⟩
          have hwalk₁ : IsDirWalk D₁ (cyc w hwL) := by
            have hstep : ∀ (l : List V),
                (∀ (k : ℕ) (hk : k + 1 < l.length), D₁.adj (l[k]'(by omega)) (l[k + 1]'hk)) →
                IsDirWalk D₁ l := by
              intro l; induction l with
              | nil => intro _; trivial
              | cons a t iht =>
                cases t with
                | nil => intro _; trivial
                | cons b r =>
                  intro hs
                  exact ⟨hs 0 (by simp), iht fun k hk => hs (k + 1) (by simpa using hk)⟩
            refine hstep (cyc w hwL) fun k hk => ⟨isDirWalk_adj_getElem hw k hk, fun ⟨h1, h2⟩ => ?_⟩
            have hmod : (k + 1) % (cyc w hwL).length = k + 1 := Nat.mod_eq_of_lt hk
            have hge : (cyc w hwL)[(k + 1) % (cyc w hwL).length]'(Nat.mod_lt _ (by omega)) =
                (cyc w hwL)[k + 1]'hk := by congr 1
            exact hno_vy k (by omega) ⟨h1, hge.trans h2⟩
          refine ⟨hne, hnd, hwalk₁, hcl, fun ⟨hlast, hhead⟩ => ?_⟩
          have hlen_pos : 0 < (cyc w hwL).length := List.length_pos_of_ne_nil hne
          have hlast' : (cyc w hwL)[(cyc w hwL).length - 1]'(by omega) = v := by
            rwa [← List.getLast_eq_getElem hne]
          have hhead' : (cyc w hwL)[((cyc w hwL).length - 1 + 1) % (cyc w hwL).length]'(Nat.mod_lt _ hlen_pos) = y := by
            have hmod : ((cyc w hwL).length - 1 + 1) % (cyc w hwL).length = 0 := by
              rw [Nat.sub_add_cancel hlen_pos, Nat.mod_self]
            have hge : (cyc w hwL)[((cyc w hwL).length - 1 + 1) % (cyc w hwL).length]'(Nat.mod_lt _ hlen_pos) =
                (cyc w hwL)[0]'hlen_pos := by congr 1
            rw [hge, ← List.head_eq_getElem_zero hne]; exact hhead
          exact hno_vy ((cyc w hwL).length - 1) (by omega) ⟨hlast', hhead'⟩
        · -- Every incoming arc `x → w` for `x ∈ cyc w hwL` is distinct from `(v, y)`.
          intro x hx
          refine ⟨hcin x hx, fun ⟨hxv, hwy⟩ => ?_⟩
          subst hxv; subst hwy
          have hy_prot : w ∈ prot := by
            refine Finset.mem_biUnion.mpr ⟨⟨w, hwL⟩, Finset.mem_attach _ _, ?_⟩
            dsimp only [succOf]
            simp only [hx, ↓reduceDIte]
            exact Finset.mem_insert_self _ _
          exact hy_not_prot hy_prot
      obtain ⟨D', hsub', hori', hdeg', hinc', hL'⟩ := ih (arcFinset D₁).card hm₁ D₁ rfl hori₁ hdeg₁ hinc₁
      refine ⟨D', fun a b h => hD₁_sub a b (hsub' a b h), hori', ?_, hinc', hL'.trans hL₁_eq⟩
      intro u
      have hu := hdeg' u
      rw [hL₁_eq] at hu
      exact hu

/-- **Two-Low Pruning Corollary (`|L| ≤ 2 → outDeg ∈ {4, 5}`):**
Any finite orientation with `δ⁺ ≥ 4`, `InCycleAtDeg D 4`, `¬ HasDisjointDirCycles D 3`, and at
most `2` vertices of out-degree `4` prunes to a `(4, 5)` orientation with the same invariants. -/
theorem two_low_pruning_preserves_inCycle [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 4) (hnu : ¬ HasDisjointDirCycles D 3)
    (hL : (Finset.univ.filter fun w : V => outDeg D w = 4).card ≤ 2) :
    ∃ D' : Digraph V,
      (∀ u v : V, D'.adj u v → D.adj u v) ∧
      IsOriented D' ∧
      (∀ v : V, 4 ≤ outDeg D' v ∧ outDeg D' v ≤ 5) ∧
      InCycleAtDeg D' 4 ∧
      ¬ HasDisjointDirCycles D' 3 ∧
      (Finset.univ.filter fun w : V => outDeg D' w = 4) =
        (Finset.univ.filter fun w : V => outDeg D w = 4) := by
  obtain ⟨D', hsub, hori', hdeg', hinc', hLeq⟩ :=
    low_pruning_preserves_inCycle (arcFinset D).card D rfl hori hdeg hinc
  refine ⟨D', hsub, hori', fun v => ⟨(hdeg' v).1, ?_⟩, hinc',
    fun h => hnu (hasDisjointDirCycles_of_subdigraph hsub h), hLeq⟩
  have := (hdeg' v).2
  have hmax : max 5 (2 * (Finset.univ.filter fun w : V => outDeg D w = 4).card) = 5 :=
    max_eq_left (by omega)
  omega

/-- **Five-Low Protected-Arc Pruning Corollary (`|L| ≤ 5 → outDeg ∈ [4, 10]`):**
Any finite orientation with `δ⁺ ≥ 4`, `InCycleAtDeg D 4`, `¬ HasDisjointDirCycles D 3`, and at
most `5` vertices of out-degree `4` prunes to out-degrees in `[4, 10]` preserving all invariants. -/
theorem five_low_pruning_preserves_inCycle_le_ten [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hinc : InCycleAtDeg D 4) (hnu : ¬ HasDisjointDirCycles D 3)
    (hL : (Finset.univ.filter fun w : V => outDeg D w = 4).card ≤ 5) :
    ∃ D' : Digraph V,
      (∀ u v : V, D'.adj u v → D.adj u v) ∧
      IsOriented D' ∧
      (∀ v : V, 4 ≤ outDeg D' v ∧ outDeg D' v ≤ 10) ∧
      InCycleAtDeg D' 4 ∧
      ¬ HasDisjointDirCycles D' 3 ∧
      (Finset.univ.filter fun w : V => outDeg D' w = 4) =
        (Finset.univ.filter fun w : V => outDeg D w = 4) := by
  obtain ⟨D', hsub, hori', hdeg', hinc', hLeq⟩ :=
    low_pruning_preserves_inCycle (arcFinset D).card D rfl hori hdeg hinc
  refine ⟨D', hsub, hori', fun v => ⟨(hdeg' v).1, ?_⟩, hinc',
    fun h => hnu (hasDisjointDirCycles_of_subdigraph hsub h), hLeq⟩
  have := (hdeg' v).2
  have hmax : max 5 (2 * (Finset.univ.filter fun w : V => outDeg D w = 4).card) ≤ 10 :=
    max_le (by omega) (by omega)
  omega

/-- Decidable adjacency matrix for the `19`-vertex sharpness witness showing that pruning high
out-degrees down to `≤ 5` while preserving `InCycleAtDeg 4` fails already at `|L| = 3`. -/
private def threeLowObsAdj (u v : Fin 19) : Bool :=
  if u.val == 0 then 1 ≤ v.val && v.val ≤ 6
  else if 1 ≤ u.val && u.val ≤ 3 then 8 ≤ v.val && v.val ≤ 11
  else if u.val == 4 then v.val == 1 || v.val == 7 || (8 ≤ v.val && v.val ≤ 11)
  else if u.val == 5 then v.val == 2 || v.val == 7 || (8 ≤ v.val && v.val ≤ 11)
  else if u.val == 6 then v.val == 3 || v.val == 7 || (8 ≤ v.val && v.val ≤ 11)
  else if u.val == 7 then v.val ≤ 3 || v.val == 8 || v.val == 9
  else if 8 ≤ u.val && 8 ≤ v.val then
    let d := (v.val + 11 - u.val) % 11
    1 ≤ d && d ≤ 5
  else false

private def threeLowObsDigraph : Digraph (Fin 19) where
  adj u v := threeLowObsAdj u v = true
  loopless := by decide

private lemma threeLowObsDigraph_adj_iff (u v : Fin 19) :
    threeLowObsDigraph.adj u v ↔ threeLowObsAdj u v = true := Iff.rfl

/-- **Exact Sharpness of Two-Low Pruning (`|L| = 3` Obstruction):**
There exists a `19`-vertex orientation `D₀` with `δ⁺ ≥ 4`, `InCycleAtDeg D₀ 4`, exact low set
`L = {1, 2, 3}` (`|L| = 3`), and a high vertex `0` of out-degree `6` such that **every**
subdigraph `D' ⊆ D₀` preserving `δ⁺ ≥ 4` and `InCycleAtDeg D' 4` retains `outDeg D' 0 = 6`.
(Deleting any of `0`'s `6` out-arcs breaks either an incoming arc to a low vertex or an internal
cycle arc inside its unique in-triangle.) -/
theorem three_low_pruning_obstruction :
    ∃ D₀ : Digraph (Fin 19),
      IsOriented D₀ ∧
      (∀ u : Fin 19, 4 ≤ outDeg D₀ u) ∧
      (Finset.univ.filter fun w : Fin 19 => outDeg D₀ w = 4).card = 3 ∧
      InCycleAtDeg D₀ 4 ∧
      outDeg D₀ 0 = 6 ∧
      ∀ D' : Digraph (Fin 19),
        (∀ u v : Fin 19, D'.adj u v → D₀.adj u v) →
        (∀ u : Fin 19, 4 ≤ outDeg D' u) →
        InCycleAtDeg D' 4 →
        outDeg D' 0 = 6 := by
  let D₀ := threeLowObsDigraph
  have hori : IsOriented D₀ := by
    intro u v huv hvu
    have h : ∀ a b : Fin 19, threeLowObsAdj a b = true → threeLowObsAdj b a = true → False := by
      decide
    exact h u v huv hvu
  have hout_eq : ∀ u : Fin 19,
      outDeg D₀ u = (Finset.univ.filter fun v : Fin 19 => threeLowObsAdj u v = true).card := fun u => by
    unfold outDeg
    congr 1; ext v; simp [D₀, threeLowObsDigraph]
  have hdeg4 : ∀ u : Fin 19, 4 ≤ outDeg D₀ u := fun u => by
    rw [hout_eq u]
    have h : ∀ x : Fin 19, 4 ≤ (Finset.univ.filter fun v : Fin 19 => threeLowObsAdj x v = true).card := by
      decide
    exact h u
  have hlow_eq : (Finset.univ.filter fun w : Fin 19 => outDeg D₀ w = 4) = {1, 2, 3} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hout_eq w, Finset.mem_insert,
      Finset.mem_singleton]
    have h : ∀ x : Fin 19,
        ((Finset.univ.filter fun v : Fin 19 => threeLowObsAdj x v = true).card = 4) ↔
        (x = 1 ∨ x = 2 ∨ x = 3) := by decide
    exact h w
  have hlow_card : (Finset.univ.filter fun w : Fin 19 => outDeg D₀ w = 4).card = 3 := by
    rw [hlow_eq]; decide
  have hout0 : outDeg D₀ 0 = 6 := by rw [hout_eq 0]; decide
  have hinc : InCycleAtDeg D₀ 4 := by
    intro w hw4
    have hwL : w ∈ ({1, 2, 3} : Finset (Fin 19)) := by
      rw [← hlow_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw4⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwL
    rcases hwL with rfl | rfl | rfl
    · refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨[0, 4, 7],
        (isDirTriangle_of_adj (D := D₀) (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)
          (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)
          (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)).isDirCycle, fun v hv => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> (simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
    · refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨[0, 5, 7],
        (isDirTriangle_of_adj (D := D₀) (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)
          (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)
          (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)).isDirCycle, fun v hv => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> (simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
    · refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨[0, 6, 7],
        (isDirTriangle_of_adj (D := D₀) (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)
          (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)
          (by simp [D₀, threeLowObsDigraph_adj_iff]; decide)).isDirCycle, fun v hv => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> (simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
  refine ⟨D₀, hori, hdeg4, hlow_card, hinc, hout0, fun D' hsub hdeg' hinc' => ?_⟩
  have hori' : IsOriented D' := fun u v h1 h2 => hori u v (hsub u v h1) (hsub v u h2)
  have hle_out : ∀ u : Fin 19, outDeg D' u ≤ outDeg D₀ u := fun u =>
    Finset.card_le_card fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hsub u v (Finset.mem_filter.mp hv).2⟩
  -- For each low vertex `w ∈ {1, 2, 3}` with unique in-triangle `(0, a, 7)`, `D'` must keep `0 → w` and `0 → a`.
  have hkeep : ∀ w a : Fin 19,
      outDeg D₀ w = 4 →
      (∀ x : Fin 19, D₀.adj x w → x = 0 ∨ x = a ∨ x = 7) →
      (∀ x : Fin 19, x = 0 ∨ x = a ∨ x = 7 → D₀.adj 0 x → x = a) →
      D'.adj 0 w ∧ D'.adj 0 a := by
    intro w a hw4 hNw h0next
    have hw4' : outDeg D' w = 4 := by have := hdeg' w; have := hle_out w; omega
    obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hinc' w hw4')
    have hc_sub : c.toFinset ⊆ {0, a, 7} := fun x hx => by
      have hxw : D₀.adj x w := hsub x w (hcin x (List.mem_toFinset.mp hx))
      simpa using hNw x hxw
    have hlen3 := oriented_dicycle_length_ge_three hori' hc
    have hcard_le : ({0, a, 7} : Finset (Fin 19)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := a) (b := (7 : Fin 19)); omega)
    have hset_eq : c.toFinset = {0, a, 7} := Finset.eq_of_subset_of_card_le hc_sub
      (by rw [List.toFinset_card_of_nodup hc.choose_spec.1]; omega)
    have h0c : (0 : Fin 19) ∈ c := List.mem_toFinset.mp (by rw [hset_eq]; simp)
    obtain ⟨s, hsc, h0s⟩ := dicycle_exists_succ hc h0c
    have hs_mem : s = 0 ∨ s = a ∨ s = 7 := hNw s (hsub s w (hcin s hsc))
    have hsa : s = a := h0next s hs_mem (hsub 0 s h0s)
    exact ⟨hcin 0 h0c, hsa ▸ h0s⟩
  have h1 := hkeep 1 4 (by rw [hout_eq 1]; decide)
    (by simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
    (by simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
  have h2 := hkeep 2 5 (by rw [hout_eq 2]; decide)
    (by simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
    (by simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
  have h3 := hkeep 3 6 (by rw [hout_eq 3]; decide)
    (by simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
    (by simp only [D₀, threeLowObsDigraph_adj_iff]; decide)
  have hsub0 : ({1, 2, 3, 4, 5, 6} : Finset (Fin 19)) ⊆ outNeighbors D' 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine mem_outNeighbors_iff.mpr ?_
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h1.2
    · exact h2.2
    · exact h3.2
  have hge6 : 6 ≤ outDeg D' 0 := by
    rw [← card_outNeighbors]
    exact (by decide : 6 ≤ ({1, 2, 3, 4, 5, 6} : Finset (Fin 19)).card).trans (Finset.card_le_card hsub0)
  have hle6 : outDeg D' 0 ≤ 6 := (hle_out 0).trans hout0.le
  omega

end ObstructionHierarchy

/-! ## Section 3: Triangle-Free Arc-Dominated Three-Cycle Packing -/

section TriangleFreeResolution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Triangle-Free Arc-Dominated Three-Cycle Theorem:**
Every finite nonempty triangle-free arc-dominated orientation `D` with `δ⁺(D) ≥ 1` and
`∑ v, outDeg D v < 5 * |V|` contains `3` pairwise vertex-disjoint directed cycles. -/
theorem three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (htf : IsTriangleFree D) (hdeg : ∀ v : V, 1 ≤ outDeg D v)
    (hsum : ∑ v : V, outDeg D v < 5 * Fintype.card V) :
    HasDisjointDirCycles D 3 := by
  by_contra hnu
  -- Choose an induced in-cycle `C v ⊆ inNeighbors D v` for every vertex `v`.
  choose C hC_ind hC_in using fun v : V =>
    arcDominated_inNeighbors_has_induced_dirCycle hdom (exists_inNbr_of_arcDominated hdom hdeg v)
  have hC_len4 : ∀ v : V, 4 ≤ (C v).length := fun v =>
    triangleFree_oriented_dicycle_length_ge_four hori htf (hC_ind v).1
  -- Every open out-neighborhood `outNeighbors D z` is acyclic.
  have hout_acyc : ∀ z : V, AcyclicOn D (outNeighbors D z) := by
    intro z
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c₀ hc₀ hc₀_out
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₀
    have hK_out : ∀ u ∈ K, D.adj z u := fun u hu => mem_outNeighbors_iff.mp (hc₀_out u (hK_sub u hu))
    have hdisj : ∀ v, v ∈ K → v ∉ C z := fun v hvK hvC =>
      hori z v (hK_out v hvK) (hC_in z v hvC)
    obtain ⟨⟨u, huK, p, hpC, hup⟩, _⟩ :=
      mutual_arcs_of_disjoint_induced_of_nu_le_two hori hdom hnu hK_ind (hC_ind z) hdisj
    exact htf z u p ⟨hK_out u huK, hup, hC_in z p hpC⟩
  -- By source-omission, each `z` belongs to at most `outDeg D z - 1` chosen cycles `C y`.
  have hhit_le : ∀ z : V, (Finset.univ.filter fun y : V => z ∈ C y).card ≤ outDeg D z - 1 := by
    intro z
    have hne : (outNeighbors D z).Nonempty := Finset.card_pos.mp (hdeg z)
    obtain ⟨yStar, hyStar_mem, hyStar_miss⟩ :=
      exists_outNbr_not_in_cycle_of_acyclic hne (hout_acyc z)
    have hsub : (Finset.univ.filter fun y : V => z ∈ C y) ⊆ (outNeighbors D z).erase yStar := by
      intro y hy
      have hzy : z ∈ C y := (Finset.mem_filter.mp hy).2
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, mem_outNeighbors_iff.mpr (hC_in y z hzy)⟩
      exact hyStar_miss (C y) (hC_ind y).1 (hEq ▸ hC_in y) hzy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyStar_mem, card_outNeighbors] at hle
    exact hle
  -- Double count pairs `(z, y)` with `z ∈ C y`.
  have hdouble : ∑ y : V, (C y).length =
      ∑ z : V, (Finset.univ.filter fun y : V => z ∈ C y).card := by
    calc ∑ y : V, (C y).length
        = ∑ y : V, (C y).toFinset.card :=
            Finset.sum_congr rfl fun y _ => (List.toFinset_card_of_nodup (hC_ind y).1.choose_spec.1).symm
      _ = ∑ y : V, ∑ z : V, if z ∈ C y then 1 else 0 :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext z; simp
      _ = ∑ z : V, ∑ y : V, if z ∈ C y then 1 else 0 := Finset.sum_comm
      _ = ∑ z : V, (Finset.univ.filter fun y : V => z ∈ C y).card :=
            Finset.sum_congr rfl fun z _ => by rw [Finset.sum_boole, Nat.cast_id]
  have hlb : 4 * Fintype.card V ≤ ∑ y : V, (C y).length := by
    calc 4 * Fintype.card V = ∑ _y : V, 4 := by simp [mul_comm]
      _ ≤ ∑ y : V, (C y).length := Finset.sum_le_sum fun y _ => hC_len4 y
  have hub : (∑ z : V, (Finset.univ.filter fun y : V => z ∈ C y).card) + Fintype.card V ≤
      ∑ z : V, outDeg D z := by
    calc (∑ z : V, (Finset.univ.filter fun y : V => z ∈ C y).card) + Fintype.card V
        ≤ (∑ z : V, (outDeg D z - 1)) + ∑ _z : V, 1 := by
            have h1 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hhit_le z
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
            omega
      _ = ∑ z : V, (outDeg D z - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ z : V, outDeg D z := Finset.sum_congr rfl fun z _ => Nat.sub_add_cancel (hdeg z)
  omega

/-- Corollary: every finite nonempty `4`-out-regular triangle-free arc-dominated orientation has
`3` pairwise vertex-disjoint directed cycles. -/
theorem three_disjoint_cycles_of_triangleFree_arcDominated_four_regular [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (htf : IsTriangleFree D) (hreg : ∀ v : V, outDeg D v = 4) :
    HasDisjointDirCycles D 3 := by
  refine three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card hori hdom htf
    (fun v => by rw [hreg v]; omega) ?_
  have hsum : ∑ v : V, outDeg D v = 4 * Fintype.card V := by
    calc ∑ v : V, outDeg D v = ∑ _v : V, 4 := Finset.sum_congr rfl fun v _ => hreg v
      _ = 4 * Fintype.card V := by simp [mul_comm]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- Corollary: every finite nonempty mixed `(4, 5)` triangle-free arc-dominated orientation with
at least one vertex of out-degree `≤ 4` has `3` pairwise vertex-disjoint directed cycles. -/
theorem three_disjoint_cycles_of_triangleFree_arcDominated_four_five [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (htf : IsTriangleFree D) (hdeg : ∀ v : V, 1 ≤ outDeg D v ∧ outDeg D v ≤ 5)
    (hlow : ∃ v₀ : V, outDeg D v₀ ≤ 4) :
    HasDisjointDirCycles D 3 := by
  obtain ⟨v₀, hv₀⟩ := hlow
  refine three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card hori hdom htf
    (fun v => (hdeg v).1) ?_
  have hlt : ∑ v : V, outDeg D v < ∑ _v : V, 5 :=
    Finset.sum_lt_sum (fun v _ => (hdeg v).2) ⟨v₀, Finset.mem_univ v₀, by omega⟩
  simpa [mul_comm] using hlt

end TriangleFreeResolution

/-! ## Section 4: `k`-Strong-Connectivity, Menger Biclique Exclusion, & `3`-Strong Arc-Dominated Orientations -/

section ConnectivityAndBicliques

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut characterization of `IsKStrong D k`: `k < |V|` and no partition `V = S ⊔ A ⊔ B` with
`|S| < k` and `A, B` nonempty has zero arcs from `B` to `A`. -/
theorem isKStrong_iff_no_small_cut (D : Digraph V) (k : ℕ) :
    IsKStrong D k ↔
      k < Fintype.card V ∧
      ∀ S A B : Finset V, S.card < k → A.Nonempty → B.Nonempty →
        Disjoint A B → Disjoint S A → Disjoint S B → S ∪ A ∪ B = Finset.univ →
        ∃ b ∈ B, ∃ a ∈ A, D.adj b a := by
  constructor
  · rintro ⟨hcard, hconn⟩
    refine ⟨hcard, fun S A B hSk hAne hBne hAB hSA hSB huniv => ?_⟩
    have hconn' : (D.induce Sᶜ).IsStronglyConnected := by
      have hsc0 := hconn S hSk
      convert hsc0
    have hsc := (isStronglyConnected_iff_cut (D.induce Sᶜ)).mp hconn'
    let U : Finset {v : V // v ∈ Sᶜ} := Finset.univ.filter fun x => x.1 ∈ B
    have hUne : U.Nonempty := by
      obtain ⟨b, hbB⟩ := hBne
      have hbSc : b ∈ Sᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hSB hbB)
      exact ⟨⟨b, hbSc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbB⟩⟩
    have hUprop : U ≠ Finset.univ := by
      intro hEq
      obtain ⟨a, haA⟩ := hAne
      have haSc : a ∈ Sᶜ := Finset.mem_compl.mpr (Finset.disjoint_right.mp hSA haA)
      have haU : (⟨a, haSc⟩ : {v : V // v ∈ Sᶜ}) ∈ U := hEq ▸ Finset.mem_univ _
      exact Finset.disjoint_left.mp hAB haA (Finset.mem_filter.mp haU).2
    obtain ⟨b, hbU, a, haNotU, hba⟩ := hsc U hUne hUprop
    have hbB : b.1 ∈ B := (Finset.mem_filter.mp hbU).2
    have haNotB : a.1 ∉ B := fun h => haNotU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have haNotS : a.1 ∉ S := Finset.mem_compl.mp a.2
    have haU_all : a.1 ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ a.1
    have haA : a.1 ∈ A := by
      simp only [Finset.mem_union] at haU_all
      tauto
    exact ⟨b.1, hbB, a.1, haA, hba⟩
  · rintro ⟨hcard, hnocut⟩
    refine ⟨hcard, fun S hSk => ?_⟩
    suffices hsc : (D.induce Sᶜ).IsStronglyConnected by convert hsc
    refine (isStronglyConnected_iff_cut (D.induce Sᶜ)).mpr fun U hUne hUprop => ?_
    let B : Finset V := U.image Subtype.val
    let A : Finset V := Sᶜ \ B
    have hBne : B.Nonempty := hUne.image _
    have hAne : A.Nonempty := by
      have hex : ∃ x : {v : V // v ∈ Sᶜ}, x ∉ U := by
        by_contra h; push Not at h
        exact hUprop (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨x, hx⟩ := hex
      refine ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, fun hxB => ?_⟩⟩
      rcases Finset.mem_image.mp hxB with ⟨y, hyU, hyx⟩
      exact hx (Subtype.ext hyx ▸ hyU)
    have hAB : Disjoint A B := Finset.sdiff_disjoint
    have hSA : Disjoint S A := by
      rw [Finset.disjoint_left]
      intro x hxS hxA
      exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hxA).1) hxS
    have hSB : Disjoint S B := by
      rw [Finset.disjoint_left]
      intro x hxS hxB
      rcases Finset.mem_image.mp hxB with ⟨y, _, rfl⟩
      exact (Finset.mem_compl.mp y.2) hxS
    have huniv : S ∪ A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, Finset.mem_sdiff, Finset.mem_compl]
      tauto
    obtain ⟨b, hbB, a, haA, hba⟩ := hnocut S A B hSk hAne hBne hAB hSA hSB huniv
    rcases Finset.mem_image.mp hbB with ⟨b', hb'U, rfl⟩
    have haSc : a ∈ Sᶜ := (Finset.mem_sdiff.mp haA).1
    have haNotU : (⟨a, haSc⟩ : {v : V // v ∈ Sᶜ}) ∉ U := fun h =>
      (Finset.mem_sdiff.mp haA).2 (Finset.mem_image.mpr ⟨⟨a, haSc⟩, h, rfl⟩)
    exact ⟨b', hb'U, ⟨a, haSc⟩, haNotU, hba⟩

/-- **All-`k` Unit-Vertex Menger Biclique Packing Theorem:**
Every `k`-strongly-connected finite digraph (`k ≥ 1`) containing a complete directed biclique
`K_{k, k}` (`U → W`) contains `k` pairwise vertex-disjoint directed cycles. -/
theorem hasDisjointDirCycles_of_isKStrong_of_hasDirBiclique
    {D : Digraph V} {k : ℕ}
    (hstrong : IsKStrong D k) (hbic : HasDirBiclique D k k) :
    HasDisjointDirCycles D k := by
  obtain ⟨U, W, _, hUcard, hWcard, hadjUW⟩ := hbic
  -- Auxiliary digraph on `V ⊕ Bool` with super-source `s = inr false → W` and `U → inr true = t`.
  let s : V ⊕ Bool := Sum.inr false
  let t : V ⊕ Bool := Sum.inr true
  let D' : Digraph (V ⊕ Bool) :=
    { adj := fun x y =>
        match x, y with
        | Sum.inl a, Sum.inl b => D.adj a b
        | Sum.inr false, Sum.inl w => w ∈ W
        | Sum.inl u, Sum.inr true => u ∈ U
        | _, _ => False
      loopless := fun x => by
        cases x with
        | inl a => exact D.loopless a
        | inr b => cases b <;> exact id }
  have hst : s ≠ t := fun h => by dsimp only [s, t] at h; cases h
  have hnadj : ¬ D'.adj s t := id
  -- Every `s–t` vertex separator `X` in `D'` has size `≥ k` by `IsKStrong D k`.
  have hsep : ∀ X : Finset (V ⊕ Bool), IsSTVertexSep D' s t X → k ≤ X.card := by
    intro X ⟨hsX, htX, hXsep⟩
    by_contra hlt
    let XV : Finset V := Finset.univ.filter fun v : V => Sum.inl v ∈ X
    have hXV_le : XV.card ≤ X.card := by
      have hsub : XV.image Sum.inl ⊆ X := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.mp hv).2
      rw [← Finset.card_image_of_injective XV (Sum.inl_injective (β := Bool))]
      exact Finset.card_le_card hsub
    have hXV_lt : XV.card < k := by omega
    have hexW : ∃ w ∈ W, w ∉ XV := by
      by_contra h; push Not at h
      have := Finset.card_le_card (show W ⊆ XV from h)
      omega
    have hexU : ∃ u ∈ U, u ∉ XV := by
      by_contra h; push Not at h
      have := Finset.card_le_card (show U ⊆ XV from h)
      omega
    obtain ⟨w, hwW, hwXV⟩ := hexW
    obtain ⟨u, huU, huXV⟩ := hexU
    have hwC : w ∈ XVᶜ := Finset.mem_compl.mpr hwXV
    have huC : u ∈ XVᶜ := Finset.mem_compl.mpr huXV
    have hscXV : (D.induce XVᶜ).IsStronglyConnected := by
      have h0 := hstrong.2 XV hXV_lt
      convert h0
    have hreach : (D.induce XVᶜ).Reaches ⟨w, hwC⟩ ⟨u, huC⟩ := hscXV ⟨w, hwC⟩ ⟨u, huC⟩
    obtain ⟨q, hqne, hqnd, hqwalk, hqhead, hqlast⟩ := reaches_iff_exists_dirPath.mp hreach
    let m : List (V ⊕ Bool) := q.map fun x => Sum.inl x.1
    have hm_ne : m ≠ [] := by intro h; exact hqne (List.map_eq_nil_iff.mp h)
    have hm_nd : m.Nodup :=
      hqnd.map (fun a b h => Subtype.ext (Sum.inl.inj h))
    have hm_walk : IsDirWalk D' m := by
      have hlift : ∀ l : List {v : V // v ∈ XVᶜ},
          IsDirWalk (D.induce XVᶜ) l → IsDirWalk D' (l.map fun x => Sum.inl x.1) := by
        intro l; induction l with
        | nil => intro _; trivial
        | cons a r ih =>
          cases r with
          | nil => intro _; trivial
          | cons b r' => intro hw; exact ⟨hw.1, ih hw.2⟩
      exact hlift q hqwalk
    have hm_head : m.head hm_ne = Sum.inl w := by
      rw [List.head_map, hqhead]
    have hm_last : m.getLast hm_ne = Sum.inl u := by
      rw [List.getLast_map, hqlast]
    let p : List (V ⊕ Bool) := s :: (m ++ [t])
    have hp_ne : p ≠ [] := List.cons_ne_nil _ _
    have hs_not_m : s ∉ m := fun h => by
      rcases List.mem_map.mp h with ⟨_, _, heq⟩; dsimp only [s] at heq; cases heq
    have ht_not_m : t ∉ m := fun h => by
      rcases List.mem_map.mp h with ⟨_, _, heq⟩; dsimp only [t] at heq; cases heq
    have hp_nd : p.Nodup := by
      rw [List.nodup_cons]
      refine ⟨by simp [hs_not_m, hst], ?_⟩
      rw [List.nodup_append]
      exact ⟨hm_nd, List.nodup_singleton t, fun x hxm y hyt heq =>
        ht_not_m ((List.mem_singleton.mp hyt) ▸ heq ▸ hxm)⟩
    have hp_walk : IsDirWalk D' p := by
      have hmt : IsDirWalk D' (m ++ [t]) :=
        isDirWalk_append_arc hm_ne (List.cons_ne_nil t []) hm_walk trivial (by
          rw [hm_last, List.head_cons]; exact huU)
      cases hm_eq : m with
      | nil => exact (hm_ne hm_eq).elim
      | cons m0 mt =>
        have hm0 : m0 = Sum.inl w := by simpa [hm_eq] using hm_head
        dsimp only [p]
        rw [hm_eq, List.cons_append]
        exact ⟨hm0 ▸ hwW, by rwa [hm_eq, List.cons_append] at hmt⟩
    have hp_path : IsDirPath D' s t p :=
      ⟨hp_ne, hp_nd, hp_walk, rfl, by simp [p]⟩
    obtain ⟨z, hzp, hzX⟩ := hXsep p hp_path
    simp only [p, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzp
    rcases hzp with rfl | hzm | rfl
    · exact hsX hzX
    · rcases List.mem_map.mp hzm with ⟨x, _, rfl⟩
      exact (Finset.mem_compl.mp x.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzX⟩)
    · exact htX hzX
  obtain ⟨P, hP_paths, hP_disj⟩ := (directed_menger_vertex D' hst hnadj k).mpr hsep
  -- Strip `s` and `t` from each `P i` to obtain `k` pairwise vertex-disjoint directed cycles in `D`.
  have hex_cyc : ∀ i : Fin k, ∃ c : List V, IsDirCycle D c ∧ ∀ v ∈ c, Sum.inl v ∈ P i := by
    intro i
    obtain ⟨hne, hnd, hwalk, hhead, hlast⟩ := hP_paths i
    have hlen3 : 3 ≤ (P i).length := by
      cases hp : P i with
      | nil => exact (hne hp).elim
      | cons a r =>
        have ha : a = s := by simpa [hp] using hhead
        cases r with
        | nil =>
          have : a = t := by simpa [hp] using hlast
          exact (hst (ha.symm.trans this)).elim
        | cons b r' =>
          cases r' with
          | nil =>
            have hb : b = t := by simpa [hp] using hlast
            rw [hp] at hwalk
            exact (hnadj (ha ▸ hb ▸ hwalk.1)).elim
          | cons c' r'' => simp
    let m : List (V ⊕ Bool) := (P i).tail.dropLast
    have hm_len : m.length = (P i).length - 2 := by
      simp only [m, List.length_dropLast, List.length_tail]; omega
    have hm_ne : m ≠ [] := by intro h; rw [h] at hm_len; simp at hm_len; omega
    have hm_sub : ∀ z ∈ m, z ∈ P i ∧ z ≠ s ∧ z ≠ t := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
      have hj' : j + 1 < (P i).length - 1 := by omega
      have hget : m[j]'hj = (P i)[j + 1]'(by omega) := by
        simp only [m, List.getElem_dropLast, List.getElem_tail]
      rw [hget]
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      refine ⟨List.getElem_mem _, fun heq => ?_, fun heq => ?_⟩
      · rw [← hhead, List.head_eq_getElem_zero hne] at heq
        have hfin := hinj (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
        simp at hfin
      · rw [← hlast, List.getLast_eq_getElem hne] at heq
        have hfin := hinj (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨(P i).length - 1, by omega⟩) heq
        simp only [Fin.mk.injEq] at hfin; omega
    let unwrap : ∀ z : V ⊕ Bool, (z ∈ P i ∧ z ≠ s ∧ z ≠ t) → V := fun z hz =>
      match z, hz with
      | Sum.inl v, _ => v
      | Sum.inr false, h => (h.2.1 rfl).elim
      | Sum.inr true, h => (h.2.2 rfl).elim
    let q : List V := m.pmap unwrap hm_sub
    have hq_map : q.map Sum.inl = m := by
      have haux : ∀ (l : List (V ⊕ Bool)) (hl : ∀ z ∈ l, z ∈ P i ∧ z ≠ s ∧ z ≠ t),
          (l.pmap unwrap hl).map Sum.inl = l := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons z zs ih =>
          intro hl
          cases z with
          | inl v => exact congrArg (Sum.inl v :: ·) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
          | inr b =>
            cases b
            · exact ((hl (Sum.inr false) List.mem_cons_self).2.1 rfl).elim
            · exact ((hl (Sum.inr true) List.mem_cons_self).2.2 rfl).elim
      exact haux m hm_sub
    have hq_ne : q ≠ [] := by intro h; rw [h, List.map_nil] at hq_map; exact hm_ne hq_map.symm
    have hq_len : q.length = m.length := by rw [← List.length_map (f := Sum.inl), hq_map]
    have hm_nd : m.Nodup := (hnd.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
    have hq_nd : q.Nodup := List.Nodup.of_map Sum.inl (hq_map.symm ▸ hm_nd)
    have hq_get : ∀ (j : ℕ) (hj : j < q.length),
        (Sum.inl (q[j]'hj) : V ⊕ Bool) = (P i)[j + 1]'(by omega) := fun j hj => by
      have h1 : (Sum.inl (q[j]'hj) : V ⊕ Bool) =
          (q.map (Sum.inl : V → V ⊕ Bool))[j]'(by rw [List.length_map]; exact hj) := by
        rw [List.getElem_map]
      have h2_aux : ∀ (l : List (V ⊕ Bool)) (heq : l = m) (hl : j < l.length),
          l[j]'hl = m[j]'(heq ▸ hl) := by
        rintro _ rfl _; rfl
      have h2 : (q.map (Sum.inl : V → V ⊕ Bool))[j]'(by rw [List.length_map]; exact hj) =
          m[j]'(by omega) := h2_aux _ hq_map (by rw [List.length_map]; exact hj)
      have h3 : m[j]'(by omega) = (P i)[j + 1]'(by omega) := by
        simp only [m, List.getElem_dropLast, List.getElem_tail]
      exact h1.trans (h2.trans h3)
    have hq_walk : IsDirWalk D q := by
      have hstep : ∀ (l : List V),
          (∀ (j : ℕ) (hj : j + 1 < l.length), D.adj (l[j]'(by omega)) (l[j + 1]'hj)) →
          IsDirWalk D l := by
        intro l; induction l with
        | nil => intro _; trivial
        | cons a r ih =>
          cases r with
          | nil => intro _; trivial
          | cons b r' => intro hs; exact ⟨hs 0 (by simp), ih fun j hj => hs (j + 1) (by simpa using hj)⟩
      refine hstep q fun j hj => ?_
      have hstep' := isDirWalk_adj_getElem hwalk (j + 1) (by omega)
      rw [← hq_get j (by omega), ← hq_get (j + 1) hj] at hstep'
      exact hstep'
    have hq_head_W : q.head hq_ne ∈ W := by
      have h01 := isDirWalk_adj_getElem hwalk 0 (by omega)
      have h0 : (P i)[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero hne, hhead]
      have h1 : (P i)[1]'(by omega) = Sum.inl (q.head hq_ne) := by
        rw [List.head_eq_getElem_zero hq_ne]; exact (hq_get 0 (by omega)).symm
      rw [h0, h1] at h01
      exact h01
    have hq_last_U : q.getLast hq_ne ∈ U := by
      have hlast_step := isDirWalk_adj_getElem hwalk ((P i).length - 2) (by omega)
      have hl1 : (P i)[(P i).length - 2]'(by omega) = Sum.inl (q.getLast hq_ne) := by
        rw [List.getLast_eq_getElem hq_ne]
        have hidx : q.length - 1 + 1 = (P i).length - 2 := by omega
        have := hq_get (q.length - 1) (by omega)
        simpa [hidx] using this.symm
      have hl2 : (P i)[(P i).length - 2 + 1]'(by omega) = t := by
        rw [← hlast, List.getLast_eq_getElem hne]; congr 1; omega
      rw [hl1, hl2] at hlast_step
      exact hlast_step
    refine ⟨q, ⟨hq_ne, hq_nd, hq_walk, hadjUW _ hq_last_U _ hq_head_W⟩, fun v hv => ?_⟩
    have hv_m : Sum.inl v ∈ m := hq_map ▸ List.mem_map.mpr ⟨v, hv, rfl⟩
    exact (hm_sub (Sum.inl v) hv_m).1
  choose C hC_cyc hC_in using hex_cyc
  refine ⟨C, hC_cyc, fun i j hij v hvi hvj => ?_⟩
  rcases hP_disj i j hij (Sum.inl v) (hC_in i v hvi) (hC_in j v hvj) with h | h
  · dsimp only [s] at h; cases h
  · dsimp only [t] at h; cases h

/-- **Strong Connectivity of Arc-Dominated Orientations (`δ⁺ ≥ 1`, `ν ≤ 2`):**
Every finite nonempty arc-dominated orientation with `δ⁺ ≥ 1` and `¬ HasDisjointDirCycles D 3`
is strongly connected. -/
theorem arcDominated_stronglyConnected_of_nu_le_two [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 1 ≤ outDeg D v) (hnu : ¬ HasDisjointDirCycles D 3) :
    D.IsStronglyConnected := by
  obtain ⟨u₀, hclosed⟩ := exists_sink_scc D
  let S := scc D u₀
  have hSuniv : S = Finset.univ := by
    by_contra hprop
    let W : Finset V := Finset.univ \ S
    have hWne : W.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hprop (Finset.eq_univ_iff_forall.mpr fun x => hemp (Finset.mem_univ x))
    have : Nonempty {x : V // x ∈ W} := by obtain ⟨x, hx⟩ := hWne; exact ⟨⟨x, hx⟩⟩
    have hWminIn : ∀ x : {v : V // v ∈ W}, ∃ y : {v : V // v ∈ W}, (D.induce W).adj y x := by
      intro x
      obtain ⟨y, hyx⟩ := exists_inNbr_of_arcDominated hdom hdeg x.1
      have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyS =>
        (Finset.mem_sdiff.mp x.2).2 (hclosed y hyS x.1 hyx)⟩
      exact ⟨⟨y, hyW⟩, hyx⟩
    obtain ⟨cW', hcW'⟩ := exists_dirCycle_of_minInDeg_pos (D.induce W) hWminIn
    obtain ⟨hcW, hcW_in⟩ := lift_dirCycle_from_induce hcW'
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hcW
    have hK_inW : ∀ v ∈ K, v ∈ W := fun v hv => hcW_in v (hK_sub v hv)
    obtain ⟨C', hC'_cyc, hC'_prop⟩ := external_predecessor_cycle_of_induced hori hdom hK_ind
    have : Nonempty {x : V // x ∈ S} := ⟨⟨u₀, mem_scc_self D u₀⟩⟩
    have hSminOut : ∀ x : {v : V // v ∈ S}, 1 ≤ outDeg (D.induce S) x := fun x => by
      rw [outDeg_induce_eq_filter_card]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg x.1)
      have hxw : D.adj x.1 w := (Finset.mem_filter.mp hw).2
      exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hclosed x.1 x.2 w hxw, hxw⟩⟩
    obtain ⟨cS', hcS'⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce S) hSminOut
    obtain ⟨hcS, hcS_inS⟩ := lift_dirCycle_from_induce hcS'
    refine hnu (hasDisjointDirCycles_three_of_triple hK_ind.1 hC'_cyc hcS
      (fun v hvK hvC' => (hC'_prop v hvC').1 hvK)
      (fun v hvK hvS => (Finset.mem_sdiff.mp (hK_inW v hvK)).2 (hcS_inS v hvS))
      (fun v hvC' hvS => ?_))
    obtain ⟨_, x, hxK, hvx⟩ := hC'_prop v hvC'
    exact (Finset.mem_sdiff.mp (hK_inW x hxK)).2 (hclosed v (hcS_inS v hvS) x hvx)
  intro x y
  have hx : x ∈ S := hSuniv ▸ Finset.mem_univ x
  have hy : y ∈ S := hSuniv ▸ Finset.mem_univ y
  exact (mem_scc_iff.mp hx).2.trans (mem_scc_iff.mp hy).1

/-- **`3`-Strong-Connectivity of Arc-Dominated Orientations (`δ⁺ ≥ 4`, `ν ≤ 2`):**
Every finite nonempty arc-dominated orientation with `δ⁺ ≥ 4` and `¬ HasDisjointDirCycles D 3`
is `3`-strongly-connected. -/
theorem arcDominated_degFour_nu_le_two_three_strong [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v) (hnu : ¬ HasDisjointDirCycles D 3) :
    IsKStrong D 3 := by
  rw [isKStrong_iff_no_small_cut]
  refine ⟨by have := oriented_card_ge_of_minOutDeg hori hdeg; omega, ?_⟩
  intro S A B hSlt hAne hBne hAB hSA hSB huniv
  by_contra hnoBA
  push Not at hnoBA
  have hS2 : S.card ≤ 2 := by omega
  have : Nonempty {v : V // v ∈ B} := by obtain ⟨b, hb⟩ := hBne; exact ⟨⟨b, hb⟩⟩
  have hBminOut : ∀ b : {v : V // v ∈ B}, 1 ≤ outDeg (D.induce B) b := fun b => by
    rw [outDeg_induce_eq_filter_card]
    have hsub : outNeighbors D b.1 ⊆ (B.filter fun w => D.adj b.1 w) ∪ S := by
      intro w hw
      have hbw : D.adj b.1 w := mem_outNeighbors_iff.mp hw
      have hwall : w ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ w
      simp only [Finset.mem_union] at hwall
      rcases hwall with (hwS | hwA) | hwB
      · exact Finset.mem_union_right _ hwS
      · exact False.elim (hnoBA b.1 b.2 w hwA hbw)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwB, hbw⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_outNeighbors] at hle
    have h4 := hdeg b.1
    omega
  obtain ⟨cB', hcB'⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce B) hBminOut
  obtain ⟨hcB, hcB_inB⟩ := lift_dirCycle_from_induce hcB'
  -- `A` must be acyclic, else an induced cycle `K ⊆ A`, its external predecessor cycle `C'`, and
  -- `cB` form `3` disjoint cycles.
  have hAacyc : AcyclicOn D A := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c₀ hc₀ hc₀A
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₀
    have hK_A : ∀ v ∈ K, v ∈ A := fun v hv => hc₀A v (hK_sub v hv)
    obtain ⟨C', hC'_cyc, hC'_prop⟩ := external_predecessor_cycle_of_induced hori hdom hK_ind
    refine hnu (hasDisjointDirCycles_three_of_triple hK_ind.1 hC'_cyc hcB
      (fun v hvK hvC' => (hC'_prop v hvC').1 hvK)
      (fun v hvK hvB => Finset.disjoint_left.mp hAB (hK_A v hvK) (hcB_inB v hvB))
      (fun v hvC' hvB => ?_))
    obtain ⟨_, x, hxK, hvx⟩ := hC'_prop v hvC'
    exact hnoBA v (hcB_inB v hvB) x (hK_A x hxK) hvx
  -- A source `a ∈ A` has `inNeighbors D a ⊆ S`, forcing `3 ≤ S.card`, contradiction.
  obtain ⟨a, haA, hasrc⟩ := exists_source_on hAacyc hAne
  obtain ⟨ca, hca_ind, hca_in⟩ :=
    arcDominated_inNeighbors_has_induced_dirCycle hdom
      (exists_inNbr_of_arcDominated hdom (fun v => by have := hdeg v; omega) a)
  have hca_subS : ca.toFinset ⊆ S := by
    intro u hu
    have hua : D.adj u a := hca_in u (List.mem_toFinset.mp hu)
    have huall : u ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ u
    simp only [Finset.mem_union] at huall
    rcases huall with (huS | huA) | huB
    · exact huS
    · exact False.elim (hasrc u huA hua)
    · exact False.elim (hnoBA u huB a haA hua)
  have hlen3 := oriented_dicycle_length_ge_three hori hca_ind.1
  have hleS := Finset.card_le_card hca_subS
  rw [List.toFinset_card_of_nodup hca_ind.1.choose_spec.1] at hleS
  omega

/-- **Forbidden `K_{3,3}` for Arc-Dominated Orientations (`δ⁺ ≥ 4`, `ν ≤ 2`):**
No finite nonempty arc-dominated orientation with `δ⁺ ≥ 4` and `¬ HasDisjointDirCycles D 3`
contains a complete directed biclique `K_{3,3}`. -/
theorem arcDominated_degFour_nu_le_two_no_K33 [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v) (hnu : ¬ HasDisjointDirCycles D 3) :
    ¬ HasDirBiclique D 3 3 := fun hbic =>
  hnu (hasDisjointDirCycles_of_isKStrong_of_hasDirBiclique
    (arcDominated_degFour_nu_le_two_three_strong hori hdom hdeg hnu) hbic)

/-- **Universal-Predecessor Cap (`|U(T)| ≤ 2`) for Every Triangle `T`:**
In any finite nonempty arc-dominated orientation with `δ⁺ ≥ 4` and `¬ HasDisjointDirCycles D 3`,
every directed triangle `T = {a, b, c}` has at most `2` universal predecessors. -/
theorem univPreds_triangle_card_le_two [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v) (hnu : ¬ HasDisjointDirCycles D 3)
    {a b c : V} (htri : IsDirTriangle D a b c) :
    (univPreds D {a, b, c}).card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (univPreds D {a, b, c}).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hge3
  have hTcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]),
      Finset.card_pair htri.2.1]
  have hdisj : Disjoint U {a, b, c} :=
    Finset.disjoint_of_subset_left hUsub (disjoint_univPreds_self D {a, b, c})
  exact arcDominated_degFour_nu_le_two_no_K33 hori hdom hdeg hnu
    ⟨U, {a, b, c}, hdisj, hUcard, hTcard, fun u hu w hw =>
      (mem_univPreds_iff.mp (hUsub hu)) w hw⟩

end ConnectivityAndBicliques

/-! ## Section 5: Pure-Analytic Common-Center Elimination for `4`-Out-Regular Arc-Dominated Orientations -/

section CommonCenterElimination

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Common-Center Elimination Theorem for `4`-Out-Regular Arc-Dominated Orientations:**
In every finite nonempty `4`-out-regular arc-dominated orientation `D` with
`¬ HasDisjointDirCycles D 3`, no single vertex `x` hits every directed triangle (`τ_Δ(D) ≥ 2`). -/
theorem no_triangle_hitting_vertex_of_four_outRegular_arcDominated [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hreg : ∀ v : V, outDeg D v = 4) (hnu : ¬ HasDisjointDirCycles D 3) (x : V) :
    ¬ HitsAllTriangles D x := by
  intro hhit
  -- Choose a shortest (induced) directed cycle `C v ⊆ inNeighbors D v` for every vertex `v`.
  have hin : ∀ v : V, ∃ u : V, D.adj u v :=
    exists_inNbr_of_arcDominated hdom fun v => by rw [hreg v]; omega
  choose C hC_ind hC_in using fun v : V =>
    arcDominated_inNeighbors_has_induced_dirCycle hdom (hin v)
  -- Partition `V = {x} ⊔ A ⊔ I ⊔ M`, and set `Fset = V \ {x}`.
  let A : Finset V := outNeighbors D x
  let I : Finset V := inNeighbors D x
  let M : Finset V := Finset.univ.filter fun v : V => v ≠ x ∧ ¬ D.adj x v ∧ ¬ D.adj v x
  let Fset : Finset V := Finset.univ.erase x
  set k : ℕ := I.card
  set m : ℕ := M.card
  set N : ℕ := Fset.card
  have hA_card : A.card = 4 := by rw [card_outNeighbors, hreg x]
  have hx_not_A : x ∉ A := fun h => D.loopless x (mem_outNeighbors_iff.mp h)
  have hx_not_I : x ∉ I := fun h => D.loopless x (mem_inNeighbors_iff.mp h)
  have hx_not_M : x ∉ M := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hdisj_AI : Disjoint A I := by
    rw [Finset.disjoint_left]; intro v hvA hvI
    exact hori x v (mem_outNeighbors_iff.mp hvA) (mem_inNeighbors_iff.mp hvI)
  have hdisj_AM : Disjoint A M := by
    rw [Finset.disjoint_left]; intro v hvA hvM
    exact (Finset.mem_filter.mp hvM).2.2.1 (mem_outNeighbors_iff.mp hvA)
  have hdisj_IM : Disjoint I M := by
    rw [Finset.disjoint_left]; intro v hvI hvM
    exact (Finset.mem_filter.mp hvM).2.2.2 (mem_inNeighbors_iff.mp hvI)
  have hF_eq : Fset = A ∪ I ∪ M := by
    ext v
    simp only [Fset, A, I, M, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      mem_outNeighbors_iff, mem_inNeighbors_iff, Finset.mem_filter, true_and]
    constructor
    · intro hvx
      by_cases h1 : D.adj x v
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : D.adj v x
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hvx, h1, h2⟩
    · rintro ((h1 | h2) | ⟨hvx, _, _⟩)
      · exact fun h => D.loopless x (h ▸ h1)
      · exact fun h => D.loopless x (h ▸ h2)
      · exact hvx
  have hN_eq : N = 4 + k + m := by
    have h1 : N = (A ∪ I ∪ M).card := congrArg Finset.card hF_eq
    have h2 : Disjoint (A ∪ I) M := Finset.disjoint_union_left.mpr ⟨hdisj_AM, hdisj_IM⟩
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint hdisj_AI, hA_card] at h1
    exact h1
  -- `F`-neighborhoods inside `Fset = V \ {x}`.
  let O_F : V → Finset V := fun v => (outNeighbors D v).erase x
  let I_F : V → Finset V := fun v => (inNeighbors D v).erase x
  let M_F : V → Finset V := fun v => Fset.filter fun w => w ≠ v ∧ ¬ D.adj v w ∧ ¬ D.adj w v
  have hF_tf : ∀ a ∈ Fset, ∀ b ∈ Fset, ∀ c ∈ Fset, ¬ (D.adj a b ∧ D.adj b c ∧ D.adj c a) := by
    intro a ha b hb c hc ⟨hab, hbc, hca⟩
    have hxa : x ≠ a := (Finset.mem_erase.mp ha).1.symm
    have hxb : x ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hxc : x ≠ c := (Finset.mem_erase.mp hc).1.symm
    rcases hhit a b c hab hbc hca with h | h | h
    · exact hxa h
    · exact hxb h
    · exact hxc h
  have hOF_sub_F : ∀ v : V, O_F v ⊆ Fset := fun v w hw =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩
  have hIF_sub_F : ∀ v : V, I_F v ⊆ Fset := fun v w hw =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩
  have hOF_card_I : ∀ z ∈ I, (O_F z).card = 3 := fun z hz => by
    have hzx : x ∈ outNeighbors D z := mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp hz)
    rw [Finset.card_erase_of_mem hzx, card_outNeighbors, hreg z]
  have hOF_card_AM : ∀ v : V, v ∈ A ∨ v ∈ M → (O_F v).card = 4 := fun v hv => by
    have hx_not : x ∉ outNeighbors D v := by
      intro hx
      have hvx : D.adj v x := mem_outNeighbors_iff.mp hx
      rcases hv with hvA | hvM
      · exact hori x v (mem_outNeighbors_iff.mp hvA) hvx
      · exact (Finset.mem_filter.mp hvM).2.2.2 hvx
    dsimp only [O_F]
    rw [Finset.erase_eq_of_notMem hx_not, card_outNeighbors, hreg v]
  have hOF_card_ge3 : ∀ v ∈ Fset, 3 ≤ (O_F v).card := fun v hv => by
    rw [hF_eq] at hv
    simp only [Finset.mem_union] at hv
    rcases hv with (hvA | hvI) | hvM
    · rw [hOF_card_AM v (Or.inl hvA)]; omega
    · rw [hOF_card_I v hvI]
    · rw [hOF_card_AM v (Or.inr hvM)]; omega
  -- Step 1: Cycle lengths and `δ⁻(F) ≥ 2` everywhere.
  have hC_ge3 : ∀ v : V, 3 ≤ (C v).length := fun v =>
    oriented_dicycle_length_ge_three hori (hC_ind v).1
  have hC_ge4_of_not_x : ∀ v : V, x ∉ C v → 4 ≤ (C v).length := fun v hnx => by
    have h3 := hC_ge3 v
    by_contra hlt
    have hlen3 : (C v).length = 3 := by omega
    have hcv := (hC_ind v).1
    generalize hCeq : C v = c at hlen3 hnx hcv
    rcases hcv with ⟨_, _, hw, hcl⟩
    match c, hlen3 with
    | [a, b, d], _ =>
      simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.head_cons] at hw hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnx
      rcases hhit a b d hw.1 hw.2.1 hcl with rfl | rfl | rfl
      · exact hnx.1 rfl
      · exact hnx.2.1 rfl
      · exact hnx.2.2 rfl
  have hx_not_Cx : x ∉ C x := fun hx => D.loopless x (hC_in x x hx)
  have hx_not_CI : ∀ z ∈ I, x ∉ C z := fun z hz hx =>
    hori z x (mem_inNeighbors_iff.mp hz) (hC_in z x hx)
  have hx_not_CM : ∀ v ∈ M, x ∉ C v := fun v hv hx =>
    (Finset.mem_filter.mp hv).2.2.1 (hC_in v x hx)
  have hCx_ge4 : 4 ≤ (C x).length := hC_ge4_of_not_x x hx_not_Cx
  have hCI_ge4 : ∀ z ∈ I, 4 ≤ (C z).length := fun z hz => hC_ge4_of_not_x z (hx_not_CI z hz)
  have hCM_ge4 : ∀ v ∈ M, 4 ≤ (C v).length := fun v hv => hC_ge4_of_not_x v (hx_not_CM v hv)
  have hCx_sub_I : (C x).toFinset ⊆ I := fun z hz =>
    mem_inNeighbors_iff.mpr (hC_in x z (List.mem_toFinset.mp hz))
  have hk_ge4 : 4 ≤ k := by
    have hle := Finset.card_le_card hCx_sub_I
    rw [List.toFinset_card_of_nodup (hC_ind x).1.choose_spec.1] at hle
    omega
  have hIF_ge4_IM : ∀ v : V, v ∈ I ∨ v ∈ M → 4 ≤ (I_F v).card := fun v hv => by
    have hnx : x ∉ C v := hv.elim (hx_not_CI v) (hx_not_CM v)
    have hsub : (C v).toFinset ⊆ I_F v := fun u hu => by
      have huc : u ∈ C v := List.mem_toFinset.mp hu
      exact Finset.mem_erase.mpr ⟨fun h => hnx (h ▸ huc), mem_inNeighbors_iff.mpr (hC_in v u huc)⟩
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hC_ind v).1.choose_spec.1] at hle
    have h4 := hC_ge4_of_not_x v hnx
    omega
  have hIF_ge2 : ∀ v ∈ Fset, 2 ≤ (I_F v).card := fun v hv => by
    rw [hF_eq] at hv
    simp only [Finset.mem_union] at hv
    rcases hv with (hvA | hvI) | hvM
    · have hsub : (C v).toFinset ⊆ inNeighbors D v := fun u hu =>
        mem_inNeighbors_iff.mpr (hC_in v u (List.mem_toFinset.mp hu))
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hC_ind v).1.choose_spec.1] at hle
      have hx_in : x ∈ inNeighbors D v := mem_inNeighbors_iff.mpr (mem_outNeighbors_iff.mp hvA)
      have hcard_er : (I_F v).card = (inNeighbors D v).card - 1 := Finset.card_erase_of_mem hx_in
      have h3 := hC_ge3 v
      omega
    · have := hIF_ge4_IM v (Or.inl hvI); omega
    · have := hIF_ge4_IM v (Or.inr hvM); omega
  -- Parameter subsets inside `A`.
  let Sx : Finset V := A.filter fun a => x ∈ C a
  let T_A : Finset V := A.filter fun a => (C a).length = 3
  let CA : Finset V := A.filter fun a => ¬ AcyclicOn D (outNeighbors D a)
  set s_x : ℕ := Sx.card
  set t : ℕ := T_A.card
  set c_A : ℕ := CA.card
  have hsx_le4 : s_x ≤ 4 :=
    (Finset.card_le_card (Finset.filter_subset _ A)).trans hA_card.le
  have hTA_sub_Sx : T_A ⊆ Sx := by
    intro a ha
    obtain ⟨haA, hlen3⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haA, ?_⟩
    by_contra hnx
    have := hC_ge4_of_not_x a hnx
    omega
  have ht_le_sx : t ≤ s_x := Finset.card_le_card hTA_sub_Sx
  -- Step 2: Source-omission in each part `{x}, A, I, M`.
  let hitCount : V → ℕ := fun z => (Finset.univ.filter fun y : V => z ∈ C y).card
  -- Step 2a: On `M`, `outNeighbors D v` is acyclic, so `hitCount v ≤ 3`.
  have hM_acyc : ∀ v ∈ M, AcyclicOn D (outNeighbors D v) := by
    intro v hvM
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c₀ hc₀ hc₀_out
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₀
    have hK_out : ∀ u ∈ K, D.adj v u := fun u hu => mem_outNeighbors_iff.mp (hc₀_out u (hK_sub u hu))
    have hdisj : ∀ w, w ∈ K → w ∉ C v := fun w hwK hwC =>
      hori v w (hK_out w hwK) (hC_in v w hwC)
    obtain ⟨⟨u, huK, p, hpC, hup⟩, _⟩ :=
      mutual_arcs_of_disjoint_induced_of_nu_le_two hori hdom hnu hK_ind (hC_ind v) hdisj
    have hv_props := (Finset.mem_filter.mp hvM).2
    rcases hhit v u p (hK_out u huK) hup (hC_in v p hpC) with rfl | rfl | rfl
    · exact hv_props.1 rfl
    · exact hv_props.2.2 (hK_out x huK)
    · exact hv_props.2.1 (hC_in v x hpC)
  have hhit_M : ∀ v ∈ M, hitCount v ≤ 3 := fun v hvM => by
    have hne : (outNeighbors D v).Nonempty := by
      rw [← Finset.card_pos, card_outNeighbors, hreg v]; omega
    obtain ⟨yStar, hyStar_mem, hyStar_miss⟩ :=
      exists_outNbr_not_in_cycle_of_acyclic hne (hM_acyc v hvM)
    have hsub : (Finset.univ.filter fun y : V => v ∈ C y) ⊆ (outNeighbors D v).erase yStar := by
      intro y hy
      have hvy : v ∈ C y := (Finset.mem_filter.mp hy).2
      refine Finset.mem_erase.mpr ⟨fun hEq => ?_, mem_outNeighbors_iff.mpr (hC_in y v hvy)⟩
      exact hyStar_miss (C y) (hC_ind y).1 (hEq ▸ hC_in y) hvy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyStar_mem, card_outNeighbors, hreg v] at hle
    exact hle
  -- Step 2b: On `A`, `CA ⊆ Sx` (`c_A ≤ s_x`) and `∑ a ∈ A, hitCount a ≤ 12 + c_A`.
  have hCA_sub_Sx : CA ⊆ Sx := by
    intro a ha
    obtain ⟨haA, hcyc⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haA, ?_⟩
    rw [acyclicOn_iff_no_dirCycle_in] at hcyc
    push Not at hcyc
    obtain ⟨c₀, hc₀, hc₀_out⟩ := hcyc
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₀
    have hK_out : ∀ u ∈ K, D.adj a u := fun u hu => mem_outNeighbors_iff.mp (hc₀_out u (hK_sub u hu))
    have hdisj : ∀ w, w ∈ K → w ∉ C a := fun w hwK hwC =>
      hori a w (hK_out w hwK) (hC_in a w hwC)
    obtain ⟨⟨u, huK, p, hpC, hup⟩, _⟩ :=
      mutual_arcs_of_disjoint_induced_of_nu_le_two hori hdom hnu hK_ind (hC_ind a) hdisj
    have hxa : D.adj x a := mem_outNeighbors_iff.mp haA
    rcases hhit a u p (hK_out u huK) hup (hC_in a p hpC) with rfl | rfl | rfl
    · exact (D.loopless x hxa).elim
    · exact (hori x a hxa (hK_out x huK)).elim
    · exact hpC
  have hcA_le_sx : c_A ≤ s_x := Finset.card_le_card hCA_sub_Sx
  have hhit_A_sum : ∑ a ∈ A, hitCount a ≤ 12 + c_A := by
    have hpt : ∀ a ∈ A, hitCount a ≤ 3 + if a ∈ CA then 1 else 0 := fun a haA => by
      by_cases haCA : a ∈ CA
      · simp only [haCA, ↓reduceIte]
        have hsub : (Finset.univ.filter fun y : V => a ∈ C y) ⊆ outNeighbors D a := fun y hy =>
          mem_outNeighbors_iff.mpr (hC_in y a (Finset.mem_filter.mp hy).2)
        have hle := Finset.card_le_card hsub
        rw [card_outNeighbors, hreg a] at hle
        exact hle
      · simp only [haCA, ↓reduceIte, add_zero]
        have hacyc : AcyclicOn D (outNeighbors D a) := by
          by_contra hnot
          exact haCA (Finset.mem_filter.mpr ⟨haA, hnot⟩)
        have hne : (outNeighbors D a).Nonempty := by
          rw [← Finset.card_pos, card_outNeighbors, hreg a]; omega
        obtain ⟨yStar, hyStar_mem, hyStar_miss⟩ :=
          exists_outNbr_not_in_cycle_of_acyclic hne hacyc
        have hsub : (Finset.univ.filter fun y : V => a ∈ C y) ⊆ (outNeighbors D a).erase yStar := by
          intro y hy
          have hay : a ∈ C y := (Finset.mem_filter.mp hy).2
          refine Finset.mem_erase.mpr ⟨fun hEq => ?_, mem_outNeighbors_iff.mpr (hC_in y a hay)⟩
          exact hyStar_miss (C y) (hC_ind y).1 (hEq ▸ hC_in y) hay
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hyStar_mem, card_outNeighbors, hreg a] at hle
        exact hle
    calc ∑ a ∈ A, hitCount a
        ≤ ∑ a ∈ A, (3 + if a ∈ CA then 1 else 0) := Finset.sum_le_sum hpt
      _ = (∑ _a ∈ A, 3) + ∑ a ∈ A, (if a ∈ CA then 1 else 0) := Finset.sum_add_distrib
      _ = 12 + c_A := by
          rw [Finset.sum_const, smul_eq_mul, hA_card, Finset.sum_boole, Nat.cast_id]
          have hfilt : (A.filter fun a => a ∈ CA) = CA := by
            ext a; simp [CA]
          rw [hfilt]
  -- Step 2c: On `I`, `O_F z` is a `3`-vertex DAG; its source `y*(z)` injects into `Sx`.
  have hOF_acyc_I : ∀ z ∈ I, AcyclicOn D (O_F z) := fun z hz => by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcOF
    have h3 := oriented_dicycle_length_ge_three hori hc
    have hle := Finset.card_le_card (show c.toFinset ⊆ O_F z from fun u hu => hcOF u (List.mem_toFinset.mp hu))
    rw [List.toFinset_card_of_nodup hc.choose_spec.1, hOF_card_I z hz] at hle
    have hc3 : c.length = 3 := by omega
    rcases hc with ⟨_, _, hw, hcl⟩
    match c, hc3 with
    | [a, b, d], _ =>
      simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.head_cons] at hw hcl
      exact hF_tf a (hOF_sub_F z (hcOF a (by simp))) b (hOF_sub_F z (hcOF b (by simp)))
        d (hOF_sub_F z (hcOF d (by simp))) ⟨hw.1, hw.2.1, hcl⟩
  have hex_yStar : ∀ z : V, ∃ y : V, z ∈ I → y ∈ O_F z ∧ ∀ w ∈ O_F z, ¬ D.adj w y := fun z => by
    by_cases hz : z ∈ I
    · obtain ⟨y, hy, hsrc⟩ := exists_source_on (hOF_acyc_I z hz)
        (Finset.card_pos.mp (by rw [hOF_card_I z hz]; omega))
      exact ⟨y, fun _ => ⟨hy, hsrc⟩⟩
    · exact ⟨x, fun h => (hz h).elim⟩
  choose yStar hyStar using hex_yStar
  let I_hit : Finset V := I.filter fun z => z ∈ C (yStar z)
  -- For any `z ∈ I_hit`, `z` is the immediate cyclic predecessor of `x` on `C (yStar z)`.
  have hI_hit_pred : ∀ z ∈ I_hit,
      yStar z ∈ Sx ∧
      ∃ (i : ℕ) (hi : i < (C (yStar z)).length),
        (C (yStar z))[i]'hi = z ∧
        (C (yStar z))[(i + 1) % (C (yStar z)).length]'(Nat.mod_lt _ (by omega)) = x := by
    intro z hz
    obtain ⟨hzI, hzCy⟩ := Finset.mem_filter.mp hz
    obtain ⟨hyOF, hysrc⟩ := hyStar z hzI
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hzCy
    let w := (C (yStar z))[(i + 1) % (C (yStar z)).length]'(Nat.mod_lt _ (by omega))
    have hzw : D.adj z w := hget ▸ dicycle_adj_succ (hC_ind (yStar z)).1 i hi
    have hwy : D.adj w (yStar z) := hC_in (yStar z) w (List.getElem_mem _)
    have hwx : w = x := by
      by_contra hne
      exact hysrc w (Finset.mem_erase.mpr ⟨hne, mem_outNeighbors_iff.mpr hzw⟩) hwy
    have hxCy : x ∈ C (yStar z) := hwx ▸ List.getElem_mem _
    have hyA : yStar z ∈ A := mem_outNeighbors_iff.mpr (hC_in (yStar z) x hxCy)
    exact ⟨Finset.mem_filter.mpr ⟨hyA, hxCy⟩, i, hi, hget, hwx⟩
  have hI_hit_le_sx : I_hit.card ≤ s_x := by
    refine Finset.card_le_card_of_injOn yStar (fun z hz => (hI_hit_pred z hz).1) ?_
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨_, i₁, hi₁, hget₁, hsucc₁⟩ := hI_hit_pred z₁ hz₁
    obtain ⟨_, i₂, hi₂, hget₂, hsucc₂⟩ := hI_hit_pred z₂ hz₂
    set y := yStar z₁
    have hi₂' : i₂ < (C y).length := heq ▸ hi₂
    have hget₂' : (C y)[i₂]'hi₂' = z₂ := by
      have : C (yStar z₂) = C y := congrArg C heq.symm
      simpa [this] using hget₂
    have hsucc₂' : (C y)[(i₂ + 1) % (C y).length]'(Nat.mod_lt _ (by omega)) = x := by
      have : C (yStar z₂) = C y := congrArg C heq.symm
      simpa [this] using hsucc₂
    have hinj := List.nodup_iff_injective_getElem.mp (hC_ind y).1.choose_spec.1
    have hfin := hinj (a₁ := ⟨(i₁ + 1) % (C y).length, Nat.mod_lt _ (by omega)⟩)
      (a₂ := ⟨(i₂ + 1) % (C y).length, Nat.mod_lt _ (by omega)⟩) (hsucc₁.trans hsucc₂'.symm)
    have hmod_eq : (i₁ + 1) % (C y).length = (i₂ + 1) % (C y).length := congrArg Fin.val hfin
    have hi_eq : i₁ = i₂ := by
      by_cases h1 : i₁ + 1 < (C y).length <;> by_cases h2 : i₂ + 1 < (C y).length
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
      · rw [Nat.mod_eq_of_lt h1, show i₂ + 1 = (C y).length by omega, Nat.mod_self] at hmod_eq
        omega
      · rw [show i₁ + 1 = (C y).length by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod_eq
        omega
      · omega
    rw [← hget₁, ← hget₂']
    congr 1
  have hhit_I_sum : ∑ z ∈ I, hitCount z ≤ (C x).length + s_x + 2 * k := by
    have hpt : ∀ z ∈ I, hitCount z ≤
        (if z ∈ C x then 1 else 0) + (if z ∈ C (yStar z) then 1 else 0) + 2 := by
      intro z hzI
      obtain ⟨hyOF, _⟩ := hyStar z hzI
      let rest : Finset V := (O_F z).erase (yStar z)
      have hrest_card : rest.card = 2 := by
        rw [Finset.card_erase_of_mem hyOF, hOF_card_I z hzI]
      have hsub : (Finset.univ.filter fun y : V => z ∈ C y) ⊆
          ((if z ∈ C x then ({x} : Finset V) else ∅) ∪
           (if z ∈ C (yStar z) then {yStar z} else ∅)) ∪ rest := by
        intro y hy
        have hzy : z ∈ C y := (Finset.mem_filter.mp hy).2
        have hzy_adj : D.adj z y := hC_in y z hzy
        by_cases hyx : y = x
        · subst hyx
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [hzy]))
        · by_cases hyy : y = yStar z
          · subst hyy
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hzy]))
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hyy,
              Finset.mem_erase.mpr ⟨hyx, mem_outNeighbors_iff.mpr hzy_adj⟩⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hle2 := (Finset.card_union_le (if z ∈ C x then ({x} : Finset V) else ∅)
        (if z ∈ C (yStar z) then {yStar z} else ∅))
      have hc1 : (if z ∈ C x then ({x} : Finset V) else ∅).card = if z ∈ C x then 1 else 0 := by
        split_ifs <;> simp
      have hc2 : (if z ∈ C (yStar z) then ({yStar z} : Finset V) else ∅).card =
          if z ∈ C (yStar z) then 1 else 0 := by split_ifs <;> simp
      change hitCount z ≤ _ at hle
      omega
    have hsum1 : ∑ z ∈ I, (if z ∈ C x then 1 else 0) = (C x).length := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (I.filter fun z => z ∈ C x) = (C x).toFinset := by
        ext z
        simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
        exact fun hz => hCx_sub_I (List.mem_toFinset.mpr hz)
      rw [hfilt, List.toFinset_card_of_nodup (hC_ind x).1.choose_spec.1]
    have hsum2 : ∑ z ∈ I, (if z ∈ C (yStar z) then 1 else 0) = I_hit.card := by
      rw [Finset.sum_boole, Nat.cast_id]
    calc ∑ z ∈ I, hitCount z
        ≤ ∑ z ∈ I, ((if z ∈ C x then 1 else 0) + (if z ∈ C (yStar z) then 1 else 0) + 2) :=
            Finset.sum_le_sum hpt
      _ = (∑ z ∈ I, (if z ∈ C x then 1 else 0)) +
          (∑ z ∈ I, (if z ∈ C (yStar z) then 1 else 0)) + ∑ _z ∈ I, 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (C x).length + I_hit.card + 2 * k := by
            rw [hsum1, hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ (C x).length + s_x + 2 * k := by omega
  -- Step 2d: On `{x}`, `hitCount x = s_x`.
  have hhit_x : hitCount x = s_x := by
    dsimp only [hitCount, s_x, Sx]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, mem_outNeighbors_iff]
    exact ⟨fun h => ⟨hC_in y x h, h⟩, fun h => h.2⟩
  -- Step 3: Double count and cancel `(C x).length` to obtain `2 * k + m ≤ 12`.
  have hdouble : ∑ y : V, (C y).length = ∑ z : V, hitCount z := by
    calc ∑ y : V, (C y).length
        = ∑ y : V, (C y).toFinset.card :=
            Finset.sum_congr rfl fun y _ => (List.toFinset_card_of_nodup (hC_ind y).1.choose_spec.1).symm
      _ = ∑ y : V, ∑ z : V, if z ∈ C y then 1 else 0 :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext z; simp
      _ = ∑ z : V, ∑ y : V, if z ∈ C y then 1 else 0 := Finset.sum_comm
      _ = ∑ z : V, hitCount z :=
            Finset.sum_congr rfl fun z _ => by rw [Finset.sum_boole, Nat.cast_id]
  have hsplit_sum : ∀ f : V → ℕ,
      ∑ v : V, f v = f x + (∑ a ∈ A, f a) + (∑ z ∈ I, f z) + ∑ v ∈ M, f v := fun f => by
    have hx_add : ∑ v : V, f v = f x + ∑ v ∈ Fset, f v :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)).symm
    have hdisj_AI_M : Disjoint (A ∪ I) M := Finset.disjoint_union_left.mpr ⟨hdisj_AM, hdisj_IM⟩
    rw [hx_add, hF_eq, Finset.sum_union hdisj_AI_M, Finset.sum_union hdisj_AI]
    omega
  have hA_len_lb : 16 ≤ (∑ a ∈ A, (C a).length) + t := by
    have hpt : ∀ a ∈ A, 4 ≤ (C a).length + if a ∈ T_A then 1 else 0 := fun a haA => by
      by_cases haT : a ∈ T_A
      · have h3 := (Finset.mem_filter.mp haT).2
        simp only [haT, ↓reduceIte]; omega
      · simp only [haT, ↓reduceIte, add_zero]
        have h3 := hC_ge3 a
        have hne3 : (C a).length ≠ 3 := fun h => haT (Finset.mem_filter.mpr ⟨haA, h⟩)
        omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hA_card,
      Finset.sum_boole, Nat.cast_id] at hsum
    have hfilt : (A.filter fun a => a ∈ T_A) = T_A := by ext a; simp [T_A]
    rw [hfilt] at hsum
    exact hsum
  have hI_len_lb : 4 * k ≤ ∑ z ∈ I, (C z).length := by
    calc 4 * k = ∑ _z ∈ I, 4 := by simp [k, mul_comm]
      _ ≤ ∑ z ∈ I, (C z).length := Finset.sum_le_sum fun z hz => hCI_ge4 z hz
  have hM_len_lb : 4 * m ≤ ∑ v ∈ M, (C v).length := by
    calc 4 * m = ∑ _v ∈ M, 4 := by simp [m, mul_comm]
      _ ≤ ∑ v ∈ M, (C v).length := Finset.sum_le_sum fun v hv => hCM_ge4 v hv
  have hM_hit_ub : ∑ v ∈ M, hitCount v ≤ 3 * m := by
    calc ∑ v ∈ M, hitCount v ≤ ∑ _v ∈ M, 3 := Finset.sum_le_sum fun v hv => hhit_M v hv
      _ = 3 * m := by simp [m, mul_comm]
  have h2k_m_le : 2 * k + m ≤ 12 := by
    have hL := hsplit_sum (fun y => (C y).length)
    have hR := hsplit_sum hitCount
    omega
  -- Step 4: Triangle-free non-neighbor lower bounds in `Fset`.
  have hF_part : ∀ v ∈ Fset, N = 1 + (O_F v).card + (I_F v).card + (M_F v).card := by
    intro v hvF
    have hpart_eq : Fset = insert v (O_F v ∪ I_F v ∪ M_F v) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_union, O_F, I_F, M_F, Finset.mem_erase,
        mem_outNeighbors_iff, mem_inNeighbors_iff, Finset.mem_filter]
      constructor
      · intro hwF
        have hwx : w ≠ x := (Finset.mem_erase.mp hwF).1
        by_cases hwv : w = v
        · exact Or.inl hwv
        · by_cases h1 : D.adj v w
          · exact Or.inr (Or.inl (Or.inl ⟨hwx, h1⟩))
          · by_cases h2 : D.adj w v
            · exact Or.inr (Or.inl (Or.inr ⟨hwx, h2⟩))
            · exact Or.inr (Or.inr ⟨hwF, hwv, h1, h2⟩)
      · rintro (rfl | ((⟨hwx, _⟩ | ⟨hwx, _⟩) | ⟨hwF, _, _, _⟩))
        · exact hvF
        · exact Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩
        · exact Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩
        · exact hwF
    have hv_not_rest : v ∉ O_F v ∪ I_F v ∪ M_F v := by
      simp only [Finset.mem_union, O_F, I_F, M_F, Finset.mem_erase, mem_outNeighbors_iff,
        mem_inNeighbors_iff, Finset.mem_filter, not_or]
      exact ⟨⟨fun h => D.loopless v h.2, fun h => D.loopless v h.2⟩, fun h => h.2.1 rfl⟩
    have hd_OI : Disjoint (O_F v) (I_F v) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact hori v w (mem_outNeighbors_iff.mp (Finset.mem_erase.mp h1).2)
        (mem_inNeighbors_iff.mp (Finset.mem_erase.mp h2).2)
    have hd_OIM : Disjoint (O_F v ∪ I_F v) (M_F v) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have hM := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hO | hI
      · exact hM.2.1 (mem_outNeighbors_iff.mp (Finset.mem_erase.mp hO).2)
      · exact hM.2.2 (mem_inNeighbors_iff.mp (Finset.mem_erase.mp hI).2)
    have hcard := congrArg Finset.card hpart_eq
    rw [Finset.card_insert_of_notMem hv_not_rest, Finset.card_union_of_disjoint hd_OIM,
      Finset.card_union_of_disjoint hd_OI] at hcard
    change N = _ at hcard
    omega
  have hsink_OF_sub_MF : ∀ v ∈ Fset, ∀ u ∈ O_F v, (∀ w ∈ O_F v, ¬ D.adj u w) →
      O_F u ⊆ M_F v := by
    intro v hvF u huOF husink w hwOu
    have hwF : w ∈ Fset := hOF_sub_F u hwOu
    have huF : u ∈ Fset := hOF_sub_F v huOF
    have hvu : D.adj v u := mem_outNeighbors_iff.mp (Finset.mem_erase.mp huOF).2
    have huw : D.adj u w := mem_outNeighbors_iff.mp (Finset.mem_erase.mp hwOu).2
    refine Finset.mem_filter.mpr ⟨hwF, fun hwv => hori v u hvu (hwv ▸ huw),
      fun hvw => husink w (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwF).1,
        mem_outNeighbors_iff.mpr hvw⟩) huw,
      fun hwv => hF_tf v hvF u huF w hwF ⟨hvu, huw, hwv⟩⟩
  have hkm_ge7 : 7 ≤ k + m := by
    obtain ⟨z, hzI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hzF : z ∈ Fset := Finset.mem_erase.mpr ⟨fun h => hx_not_I (h ▸ hzI), Finset.mem_univ z⟩
    obtain ⟨u, huOF, husink⟩ := exists_sink_on (hOF_acyc_I z hzI)
      (Finset.card_pos.mp (by rw [hOF_card_I z hzI]; omega))
    have hMF3 : 3 ≤ (M_F z).card :=
      (hOF_card_ge3 u (hOF_sub_F z huOF)).trans (Finset.card_le_card (hsink_OF_sub_MF z hzF u huOF husink))
    have hpart := hF_part z hzF
    have hOFz := hOF_card_I z hzI
    have hIFz := hIF_ge4_IM z (Or.inl hzI)
    omega
  have hkm_ge8_of_m : 1 ≤ m → 8 ≤ k + m := by
    intro hm1
    obtain ⟨v, hvM⟩ := Finset.card_pos.mp hm1
    have hvF : v ∈ Fset := Finset.mem_erase.mpr ⟨fun h => hx_not_M (h ▸ hvM), Finset.mem_univ v⟩
    have hOFv_eq : O_F v = outNeighbors D v :=
      Finset.erase_eq_of_notMem fun h => (Finset.mem_filter.mp hvM).2.2.2 (mem_outNeighbors_iff.mp h)
    have hOFv_acyc : AcyclicOn D (O_F v) := hOFv_eq ▸ hM_acyc v hvM
    obtain ⟨u, huOF, husink⟩ := exists_sink_on hOFv_acyc
      (Finset.card_pos.mp (by rw [hOF_card_AM v (Or.inr hvM)]; omega))
    have hMF3 : 3 ≤ (M_F v).card :=
      (hOF_card_ge3 u (hOF_sub_F v huOF)).trans (Finset.card_le_card (hsink_OF_sub_MF v hvF u huOF husink))
    have hpart := hF_part v hvF
    have hOFv := hOF_card_AM v (Or.inr hvM)
    have hIFv := hIF_ge4_IM v (Or.inr hvM)
    omega
  -- Step 5: Exact parameter collapse `(k, m, N) = (4, 4, 12)`.
  have hk_eq4 : k = 4 := by
    by_cases hm0 : m = 0
    · omega
    · have := hkm_ge8_of_m (by omega); omega
  have hm_eq4 : m = 4 := by
    by_cases hm0 : m = 0
    · omega
    · have := hkm_ge8_of_m (by omega); omega
  have hN_eq12 : N = 12 := by omega
  -- Step 6: Elimination of `(k, m, N) = (4, 4, 12)` via chordless `4`-cycle `I_F v` and arc domination.
  obtain ⟨v, hvM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hvF : v ∈ Fset := Finset.mem_erase.mpr ⟨fun h => hx_not_M (h ▸ hvM), Finset.mem_univ v⟩
  have hOFv_eq : O_F v = outNeighbors D v :=
    Finset.erase_eq_of_notMem fun h => (Finset.mem_filter.mp hvM).2.2.2 (mem_outNeighbors_iff.mp h)
  have hOFv_acyc : AcyclicOn D (O_F v) := hOFv_eq ▸ hM_acyc v hvM
  obtain ⟨u, huOF, husink⟩ := exists_sink_on hOFv_acyc
    (Finset.card_pos.mp (by rw [hOF_card_AM v (Or.inr hvM)]; omega))
  have hOu_sub_MF : O_F u ⊆ M_F v := hsink_OF_sub_MF v hvF u huOF husink
  have hOu_ge3 : 3 ≤ (O_F u).card := hOF_card_ge3 u (hOF_sub_F v huOF)
  have hMF_ge3 : 3 ≤ (M_F v).card := hOu_ge3.trans (Finset.card_le_card hOu_sub_MF)
  have hIFv_ge4 : 4 ≤ (I_F v).card := hIF_ge4_IM v (Or.inr hvM)
  have hpart_v := hF_part v hvF
  have hOFv4 := hOF_card_AM v (Or.inr hvM)
  have hIFv_eq4 : (I_F v).card = 4 := by omega
  have hMFv_eq3 : (M_F v).card = 3 := by omega
  have hOu_eq_MF : O_F u = M_F v := Finset.eq_of_subset_of_card_le hOu_sub_MF (by omega)
  -- `(C v).toFinset = I_F v` and `(C v).length = 4`.
  have hCv_sub_IF : (C v).toFinset ⊆ I_F v := fun w hw => by
    have hwc : w ∈ C v := List.mem_toFinset.mp hw
    exact Finset.mem_erase.mpr ⟨fun h => hx_not_CM v hvM (h ▸ hwc),
      mem_inNeighbors_iff.mpr (hC_in v w hwc)⟩
  have hCv_card : (C v).toFinset.card = (C v).length :=
    List.toFinset_card_of_nodup (hC_ind v).1.choose_spec.1
  have hCv_len4 : (C v).length = 4 := by
    have hge4 := hCM_ge4 v hvM
    have hle4 := Finset.card_le_card hCv_sub_IF
    omega
  have hCv_eq_IF : (C v).toFinset = I_F v :=
    Finset.eq_of_subset_of_card_le hCv_sub_IF (by omega)
  -- Arc domination of `v → u` produces `p ∈ I_F v ∩ I_F u`.
  have hvu : D.adj v u := mem_outNeighbors_iff.mp (Finset.mem_erase.mp huOF).2
  obtain ⟨p, hpv, hpu⟩ := hdom v u hvu
  have hpx : p ≠ x := fun h => (Finset.mem_filter.mp hvM).2.2.1 (h ▸ hpv)
  have hp_IFv : p ∈ I_F v := Finset.mem_erase.mpr ⟨hpx, mem_inNeighbors_iff.mpr hpv⟩
  have hpF : p ∈ Fset := hIF_sub_F v hp_IFv
  have huF : u ∈ Fset := hOF_sub_F v huOF
  -- Every `w ∈ I_F p` must lie inside `I_F v`.
  have hIFp_sub_IFv : I_F p ⊆ I_F v := by
    intro w hw
    have hwF : w ∈ Fset := hIF_sub_F p hw
    have hwp : D.adj w p := mem_inNeighbors_iff.mp (Finset.mem_erase.mp hw).2
    have hw_ne_v : w ≠ v := fun h => hori p v hpv (h ▸ hwp)
    have hw_not_OFv : w ∉ O_F v := fun hwO =>
      hF_tf v hvF w hwF p hpF ⟨mem_outNeighbors_iff.mp (Finset.mem_erase.mp hwO).2, hwp, hpv⟩
    have hw_not_MFv : w ∉ M_F v := fun hwM => by
      have hwOu : w ∈ O_F u := hOu_eq_MF.symm ▸ hwM
      exact hF_tf p hpF u huF w hwF ⟨hpu, mem_outNeighbors_iff.mp (Finset.mem_erase.mp hwOu).2, hwp⟩
    by_contra hw_not_IFv
    have hwx : w ≠ x := (Finset.mem_erase.mp hwF).1
    have hnot_vw : ¬ D.adj v w := fun h =>
      hw_not_OFv (Finset.mem_erase.mpr ⟨hwx, mem_outNeighbors_iff.mpr h⟩)
    have hnot_wv : ¬ D.adj w v := fun h =>
      hw_not_IFv (Finset.mem_erase.mpr ⟨hwx, mem_inNeighbors_iff.mpr h⟩)
    exact hw_not_MFv (Finset.mem_filter.mpr ⟨hwF, hw_ne_v, hnot_vw, hnot_wv⟩)
  -- Since `C v` is an induced `4`-cycle with vertex set `I_F v`, `p` has at most `1` predecessor in `I_F v`.
  have hp_mem_Cv : p ∈ C v := List.mem_toFinset.mp (hCv_eq_IF.symm ▸ hp_IFv)
  obtain ⟨j, hj, hget_p⟩ := List.mem_iff_getElem.mp hp_mem_Cv
  let predVert : V := (C v)[(j + 3) % (C v).length]'(Nat.mod_lt _ (by omega))
  have hIFp_sub_sing : I_F p ⊆ {predVert} := by
    intro w hw
    have hw_Cv : w ∈ C v := List.mem_toFinset.mp (hCv_eq_IF.symm ▸ hIFp_sub_IFv hw)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw_Cv
    have hwp : D.adj ((C v)[i]'hi) ((C v)[j]'hj) :=
      hget_p.symm ▸ mem_inNeighbors_iff.mp (Finset.mem_erase.mp hw).2
    have hsucc := (hC_ind v).2 i j hi hj hwp
    have hi_eq : i = (j + 3) % (C v).length := by
      rw [hCv_len4] at hsucc hi hj ⊢
      omega
    refine Finset.mem_singleton.mpr ?_
    dsimp only [predVert]
    congr 1
  have hIFp_le1 : (I_F p).card ≤ 1 := (Finset.card_le_card hIFp_sub_sing).trans (by simp)
  have hIFp_ge2 : 2 ≤ (I_F p).card := hIF_ge2 p hpF
  omega

/-- Equivalent existential form of `no_triangle_hitting_vertex_of_four_outRegular_arcDominated`:
for every vertex `x`, there exists a directed triangle avoiding `x`. -/
theorem exists_triangle_avoiding_of_four_outRegular_arcDominated [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hreg : ∀ v : V, outDeg D v = 4) (hnu : ¬ HasDisjointDirCycles D 3) (x : V) :
    ∃ a b c : V, IsDirTriangle D a b c ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  have hnot := no_triangle_hitting_vertex_of_four_outRegular_arcDominated hori hdom hreg hnu x
  unfold HitsAllTriangles at hnot
  push Not at hnot
  obtain ⟨a, b, c, hab, hbc, hca, hxa, hxb, hxc⟩ := hnot
  exact ⟨a, b, c, isDirTriangle_of_adj hab hbc hca, hxa, hxb, hxc⟩

end CommonCenterElimination

end DATG.Core.InCyclePacking
