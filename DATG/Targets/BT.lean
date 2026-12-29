/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.CyclePacking
import DATG.Core.PlanarDuality
import DATG.Core.BlossomMatching
import DATG.Core.DirectedTreewidth
import DATG.Core.DirectedConnectivity
import Mathlib.Tactic

/-!
# DATG.Targets.BT — The Bermond–Thomassen Conjecture (1981): General `k = 2` Book Proof, Sharp Planar `δ⁺ ≥ 5` Six-Digon Theorem, & Unconditional All-`k` Sparse / Planar / Toroidal Closures

Seventh Target Pillar of Directed Arithmetic Tensor Geometry (`DATG`), formalizing integral
vertex-disjoint directed cycle packing (`ν_cyc(D)`) and unconditional Bermond–Thomassen theorems
on finite loopless digraphs (digons = directed 2-cycles allowed throughout):

1. **Section 1 — Vertex-Disjoint Directed Cycle Packing API (`IsDirCycle`, `HasKDisjointDirCycles`,
   `vcycNum`):**
   - Clean vertex-disjoint directed cycle packing predicates and `vcycNum D = ν_cyc(D)` with
     cardinality upper bound `2 * k ≤ |V|`, monotonicity, `HasKDisjointDirCycles D k ↔ k ≤ vcycNum D`,
     digon-matching lift, and equivalence bridge to `DATG.Core.CyclePacking.IsDirectedCycle`.
2. **Section 2 — Theorem 1.1 (`bermond_thomassen_k2`, General `k = 2` Book Proof):**
   - Out-pruned arc contraction `contractArc` and general `k`-cycle lifting
     `hasKDisjointDirCycles_of_contractArc`.
   - Self-contained Book Proof of Thomassen's (1983) theorem: every finite nonempty loopless digraph
     with `∀ v, 3 ≤ outDeg D v` (digons allowed!) satisfies `HasKDisjointDirCycles D 2`.
3. **Section 3 — Planar, Triangle-Free Planar, Toroidal (`genus ≤ 1`), Partial-`k`-Tree, &
   `$K_5$-Minor-Free` (Mader 1968) Edge Bounds:**
   - Exact arc–edge–digon identity `|A(D)| = |E(U(D))| + |E(G₂(D))|`.
   - Disconnected-safe simple planar (`E ≤ 3V - 6`), triangle-free simple planar (`E ≤ 2V - 4`),
     and simple toroidal (`genus ≤ 1`, `E ≤ 3V`) bounds via `DATG.Core.PlanarDuality`, plus
     arbitrary subgraph projection bounds via `CombMap.deleteEdgeSet_planar_submap`.
   - Self-contained Mader's Theorem (`K5MinorFree G → |E(G)| ≤ 3|V| - 6`) and partial-`k`-tree
     degeneracy edge bounds via `DATG.Core.DirectedTreewidth`.
4. **Section 4 — Theorem 1.3 (`planar_deltaOut_ge_five_six_digons` & Sharpness on the Bidirected
   Icosahedron):**
   - Combines `PlanarDuality` with `BlossomMatching.tutte_berge_formula` to prove every finite
     nonempty simple planar digraph with `δ⁺(D) ≥ 5` contains at least `6` pairwise vertex-disjoint
     directed 2-cycles (`HasKDisjointDirCycles D 6`), doubling Bermond–Thomassen's `k = 3` guarantee.
   - `icosahedron_bidir_deltaOut_five_vcyc_six`: explicit planar 12-vertex bidirected icosahedron
     (with explicit 60-dart planar triangulation `CombMap`) certifying `δ⁺ = 5` and `vcycNum = 6`.
5. **Section 5 — Theorem 1.2 (Unconditional All-`k` Bermond–Thomassen Closures & Eulerian
   Octahedron Sharpness Gap):**
   - `bermond_thomassen_allK_planar`, `bermond_thomassen_allK_toroidal`,
     `bermond_thomassen_allK_k5MinorFree`, `bermond_thomassen_allK_partialThreeTree` (all `k ≥ 1`,
     arbitrary digons!), plus `bermond_thomassen_allK_partialFiveTree_oriented`.
   - `octahedron_eulerian_sharp_gap`: explicit Eulerian planar octahedron `K_{2,2,2}` (`n = 6`,
     `δ⁺ = δ⁻ = 2`, explicit 24-dart planar `CombMap`) certifying `vcycNum = 1` and
     `CyclePacking.nuCycStar = 2` (exact sharpness of `δ⁺ = 3` and exact 2× integrality gap).
-/

namespace DATG.Targets.BT

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.PlanarDuality
open DATG.Core.BlossomMatching
open DATG.Core.DirectedTreewidth
open DATG.Core.DirectedConnectivity

/-! ## Section 1: Vertex-Disjoint Directed Cycle Packing API -/

section CyclePackingAPI

/-- Simple directed cycle in a loopless digraph `D` (allowing digons = directed 2-cycles). -/
abbrev IsDirCycle {V : Type*} (D : Digraph V) (c : List V) : Prop :=
  DATG.Core.DirectedConnectivity.IsDirCycle D c

/-- `D` contains `k` pairwise vertex-disjoint simple directed cycles. -/
def HasKDisjointDirCycles {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ C : Fin k → List V,
    (∀ i : Fin k, IsDirCycle D (C i)) ∧
    ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j

/-- Maximum number `ν_cyc(D)` of pairwise vertex-disjoint directed cycles in a finite digraph `D`. -/
noncomputable def vcycNum {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  sSup {k : ℕ | HasKDisjointDirCycles D k}

/-- Equivalence between `IsDirWalk` and `CyclePacking.IsWalk`. -/
lemma isDirWalk_iff_cyclePacking_isWalk {V : Type*} (D : Digraph V) :
    ∀ l : List V, IsDirWalk D l ↔ DATG.Core.CyclePacking.IsWalk D l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | u :: v :: t => by
    simp only [IsDirWalk, DATG.Core.CyclePacking.IsWalk, isDirWalk_iff_cyclePacking_isWalk D (v :: t)]

/-- Exact equivalence between `IsDirCycle` and `CyclePacking.IsDirectedCycle`. -/
lemma isDirCycle_iff_cyclePacking {V : Type*} (D : Digraph V) (c : List V) :
    IsDirCycle D c ↔ DATG.Core.CyclePacking.IsDirectedCycle D c := by
  unfold IsDirCycle DATG.Core.DirectedConnectivity.IsDirCycle DATG.Core.CyclePacking.IsDirectedCycle
  simp only [isDirWalk_iff_cyclePacking_isWalk]

/-- Every finite nonempty loopless digraph with minimum out-degree `≥ 1` contains a simple directed
cycle. -/
theorem exists_dirCycle_of_minOutDeg_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 1 ≤ outDeg D v) :
    ∃ c : List V, IsDirCycle D c := by
  obtain ⟨c, hc⟩ := DATG.Core.CyclePacking.exists_directedCycle_of_minOutDeg_pos D hdeg
  exact ⟨c, (isDirCycle_iff_cyclePacking D c).mpr hc⟩

/-- Every pair of opposite arcs `u → v → u` forms a simple directed 2-cycle (digon). -/
lemma isDirCycle_digon {V : Type*} {D : Digraph V} {u v : V}
    (huv : D.adj u v) (hvu : D.adj v u) : IsDirCycle D [u, v] := by
  have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
  refine ⟨List.cons_ne_nil _ _, ?_, ⟨huv, trivial⟩, hvu⟩
  simp [hne]

/-- `HasKDisjointDirCycles D 0` holds trivially. -/
lemma hasKDisjointDirCycles_zero {V : Type*} (D : Digraph V) : HasKDisjointDirCycles D 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Monotonicity of `HasKDisjointDirCycles` in `k`. -/
lemma hasKDisjointDirCycles_mono_k {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasKDisjointDirCycles D k₂) : HasKDisjointDirCycles D k₁ := by
  obtain ⟨C, hC, hdisj⟩ := h
  refine ⟨fun i => C (Fin.castLE hle i), fun i => hC _, fun i j hij v hv => ?_⟩
  exact hdisj (Fin.castLE hle i) (Fin.castLE hle j)
    (fun heq => hij (Fin.castLE_injective hle heq)) v hv

/-- Monotonicity of `HasKDisjointDirCycles` under adding arcs. -/
lemma hasKDisjointDirCycles_of_subdigraph {V : Type*} {D₁ D₂ : Digraph V}
    (hsub : ∀ u v : V, D₁.adj u v → D₂.adj u v) {k : ℕ}
    (h : HasKDisjointDirCycles D₁ k) : HasKDisjointDirCycles D₂ k := by
  obtain ⟨C, hC, hdisj⟩ := h
  refine ⟨C, fun i => ?_, hdisj⟩
  rcases hC i with ⟨hne, hnd, hw, hl⟩
  exact ⟨hne, hnd, isDirWalk_mono hsub hw, hsub _ _ hl⟩

/-- Lifting `k` disjoint directed cycles along any injective digraph homomorphism. -/
lemma hasKDisjointDirCycles_of_inj_hom {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (f : V → W) (hinj : Function.Injective f) (hhom : ∀ u v : V, D₁.adj u v → D₂.adj (f u) (f v))
    {k : ℕ} (h : HasKDisjointDirCycles D₁ k) : HasKDisjointDirCycles D₂ k := by
  obtain ⟨C, hC, hdisj⟩ := h
  have hwalk_map : ∀ l : List V, IsDirWalk D₁ l → IsDirWalk D₂ (l.map f) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b rest => intro hw; exact ⟨hhom a b hw.1, ih hw.2⟩
  refine ⟨fun i => (C i).map f, fun i => ?_, ?_⟩
  · rcases hC i with ⟨hne, hnd, hw, hl⟩
    refine ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map hinj,
      hwalk_map (C i) hw, ?_⟩
    rw [List.getLast_map, List.head_map]
    exact hhom _ _ hl
  · intro i j hij w hwi hwj
    rcases List.mem_map.mp hwi with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hwj with ⟨v, hv, heq⟩
    have huv : v = u := hinj heq
    exact hdisj i j hij u hu (huv ▸ hv)

/-- Every `k` pairwise vertex-disjoint directed cycles use at least `2 * k` vertices. -/
theorem hasKDisjointDirCycles_two_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (h : HasKDisjointDirCycles D k) :
    2 * k ≤ Fintype.card V := by
  obtain ⟨C, hC, hdisj⟩ := h
  let S : Fin k → Finset V := fun i => (C i).toFinset
  have hpw : Pairwise (fun i j : Fin k => Disjoint (S i) (S j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hdisj i j hij v (List.mem_toFinset.mp hvi) (List.mem_toFinset.mp hvj)
  have hcard_each : ∀ i : Fin k, 2 ≤ (S i).card := fun i => by
    rcases hC i with ⟨hne, hnd, hw, hl⟩
    rw [List.toFinset_card_of_nodup hnd]
    exact dicycle_length_ge_two ⟨hne, hnd, hw, hl⟩
  calc 2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin k, (S i).card := Finset.sum_le_sum fun i _ => hcard_each i
    _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion (fun i _ j _ hij => hpw hij)).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

lemma bddAbove_hasKDisjointDirCycles {V : Type*} [Fintype V] (D : Digraph V) :
    BddAbove {k : ℕ | HasKDisjointDirCycles D k} := by
  classical
  exact ⟨Fintype.card V, fun k hk => by have := hasKDisjointDirCycles_two_mul_le hk; omega⟩

/-- Attainment: `D` always achieves `vcycNum D` pairwise vertex-disjoint directed cycles. -/
theorem hasKDisjointDirCycles_vcycNum {V : Type*} [Fintype V] (D : Digraph V) :
    HasKDisjointDirCycles D (vcycNum D) :=
  Nat.sSup_mem ⟨0, hasKDisjointDirCycles_zero D⟩ (bddAbove_hasKDisjointDirCycles D)

/-- Exact characterization `HasKDisjointDirCycles D k ↔ k ≤ vcycNum D`. -/
theorem hasKDisjointDirCycles_iff_le_vcycNum {V : Type*} [Fintype V] (D : Digraph V) (k : ℕ) :
    HasKDisjointDirCycles D k ↔ k ≤ vcycNum D :=
  ⟨fun hk => le_csSup (bddAbove_hasKDisjointDirCycles D) hk,
   fun hle => hasKDisjointDirCycles_mono_k hle (hasKDisjointDirCycles_vcycNum D)⟩

/-- Exact computation of `vcycNum D` from lower and upper witnesses. -/
lemma vcycNum_eq_of_le_of_not_succ {V : Type*} [Fintype V] {D : Digraph V} {k : ℕ}
    (hle : HasKDisjointDirCycles D k) (hnot : ¬ HasKDisjointDirCycles D (k + 1)) :
    vcycNum D = k := by
  have h1 : k ≤ vcycNum D := (hasKDisjointDirCycles_iff_le_vcycNum D k).mp hle
  have h2 : ¬ k + 1 ≤ vcycNum D := fun h => hnot ((hasKDisjointDirCycles_iff_le_vcycNum D (k + 1)).mpr h)
  omega

/-- Underlying simple undirected graph of `D` (`u ~ v ↔ u → v ∨ v → u`). -/
def underlyingGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- Digon simple graph of `D` (`u ~ v ↔ u → v ∧ v → u`). -/
def digonGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∧ D.adj v u
  symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  loopless := ⟨fun v h => D.loopless v h.1⟩

lemma digonGraph_le_underlyingGraph {V : Type*} (D : Digraph V) :
    digonGraph D ≤ underlyingGraph D :=
  fun _ _ h => Or.inl h.1

lemma sum_outDeg_eq_arcFinset_card {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∑ v : V, outDeg D v = (arcFinset D).card := by
  have h1 : ∀ v : V, outDeg D v = ((arcFinset D).filter fun e => e.1 = v).card := by
    intro v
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

lemma sum_inDeg_eq_arcFinset_card {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∑ v : V, inDeg D v = (arcFinset D).card := by
  have h1 : ∀ v : V, inDeg D v = ((arcFinset D).filter fun e => e.2 = v).card := by
    intro v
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

/-- **Exact Arc–Edge–Digon Identity:** `|A(D)| = |E(U(D))| + |E(G₂(D))|`. -/
theorem arcFinset_card_eq_underlying_add_digon {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) :
    (arcFinset D).card = (underlyingGraph D).edgeFinset.card + (digonGraph D).edgeFinset.card := by
  -- Partition `arcFinset D` by fiber over `s(e.1, e.2) ∈ (underlyingGraph D).edgeFinset`.
  have hfib : (arcFinset D).card =
      ∑ e ∈ (underlyingGraph D).edgeFinset,
        ((arcFinset D).filter fun a => s(a.1, a.2) = e).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun a : V × V => s(a.1, a.2))
      (s := arcFinset D) (t := (underlyingGraph D).edgeFinset)]
    intro a ha
    exact SimpleGraph.mem_edgeFinset.mpr (Or.inl (Finset.mem_filter.mp ha).2)
  have hval : ∀ e ∈ (underlyingGraph D).edgeFinset,
      ((arcFinset D).filter fun a => s(a.1, a.2) = e).card =
        1 + if e ∈ (digonGraph D).edgeFinset then 1 else 0 := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have huv_u : D.adj u v ∨ D.adj v u := SimpleGraph.mem_edgeFinset.mp he
      have hne : u ≠ v := (underlyingGraph D).ne_of_adj huv_u
      have hset : ((arcFinset D).filter fun a => s(a.1, a.2) = s(u, v)) =
          (if D.adj u v then {(u, v)} else ∅) ∪ (if D.adj v u then {(v, u)} else ∅) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, arcFinset, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_union]
        constructor
        · rintro ⟨hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl (by simp [hab])
          · exact Or.inr (by simp [hab])
        · rintro (h1 | h2)
          · split_ifs at h1 with huv
            · rcases Finset.mem_singleton.mp h1 with ⟨rfl, rfl⟩
              exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
            · simp at h1
          · split_ifs at h2 with hvu
            · rcases Finset.mem_singleton.mp h2 with ⟨rfl, rfl⟩
              exact ⟨hvu, Or.inr ⟨rfl, rfl⟩⟩
            · simp at h2
      have hdisj : Disjoint (if D.adj u v then ({(u, v)} : Finset (V × V)) else ∅)
          (if D.adj v u then {(v, u)} else ∅) := by
        split_ifs <;> simp [hne]
      rw [hset, Finset.card_union_of_disjoint hdisj]
      by_cases h1 : D.adj u v <;> by_cases h2 : D.adj v u
      · have hdig : s(u, v) ∈ (digonGraph D).edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr ⟨h1, h2⟩
        simp [h1, h2, hdig]
      · have hndig : s(u, v) ∉ (digonGraph D).edgeFinset := fun h =>
          h2 (SimpleGraph.mem_edgeFinset.mp h).2
        simp [h1, h2, hndig]
      · have hndig : s(u, v) ∉ (digonGraph D).edgeFinset := fun h =>
          h1 (SimpleGraph.mem_edgeFinset.mp h).1
        simp [h1, h2, hndig]
      · exact False.elim (huv_u.elim h1 h2)
  rw [hfib, Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.sum_boole, Nat.cast_id]
  congr 1
  have hsub : (digonGraph D).edgeFinset ⊆ (underlyingGraph D).edgeFinset :=
    SimpleGraph.edgeFinset_mono (digonGraph_le_underlyingGraph D)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

/-- Any matching of size `k` in `digonGraph D` yields `k` pairwise vertex-disjoint directed
2-cycles in `D`. -/
theorem hasKDisjointDirCycles_of_digon_matching {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (hk : k ≤ matchingNumber (digonGraph D)) :
    HasKDisjointDirCycles D k := by
  obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching (digonGraph D)
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hMcard.symm ▸ hk)
  have hM' : IsMatching (digonGraph D) M' := hM.subset hM'sub
  let e : Fin k ≃ {ed : Sym2 V // ed ∈ M'} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM'card])).symm
  have hex_pair : ∀ i : Fin k, ∃ u v : V, (e i).1 = s(u, v) ∧ D.adj u v ∧ D.adj v u := by
    intro i
    have hed : (e i).1 ∈ (digonGraph D).edgeFinset := hM'.1 (e i).2
    induction h : (e i).1 using Sym2.ind with
    | h u v =>
      rw [h] at hed
      have hadj : D.adj u v ∧ D.adj v u := SimpleGraph.mem_edgeFinset.mp hed
      exact ⟨u, v, rfl, hadj.1, hadj.2⟩
  choose u v huv_eq huv_adj hvu_adj using hex_pair
  refine ⟨fun i => [u i, v i], fun i => isDirCycle_digon (huv_adj i) (hvu_adj i), ?_⟩
  intro i j hij x hxi hxj
  have hx_ei : x ∈ (e i).1 := by
    rw [huv_eq i, Sym2.mem_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi
    exact hxi
  have hx_ej : x ∈ (e j).1 := by
    rw [huv_eq j, Sym2.mem_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
    exact hxj
  have heq_edge : (e i).1 = (e j).1 := hM'.edge_unique (e i).2 (e j).2 hx_ei hx_ej
  exact hij (e.injective (Subtype.ext heq_edge))

end CyclePackingAPI

/-! ## Section 2: Theorem 1.1 — Self-Contained Book Proof of General `k = 2` Bermond–Thomassen -/

section BermondThomassenK2

/-- Out-pruned arc contraction `D / (x → y)` onto `{v : V // v ≠ x}`, deleting `x`'s other outgoing
arcs and redirecting incoming arcs of `x` into `y`. -/
def contractArc {V : Type*} (D : Digraph V) (x y : V) : Digraph {v : V // v ≠ x} where
  adj a b := a ≠ b ∧
    if a.1 = y then D.adj y b.1
    else if b.1 = y then D.adj a.1 y ∨ D.adj a.1 x
    else D.adj a.1 b.1
  loopless _ h := h.1 rfl

/-- **Cycle-Lifting Lemma for `contractArc` (All `k`):**
Whenever `D.adj x y`, any `k` pairwise vertex-disjoint directed cycles in `contractArc D x y` lift
to `k` pairwise vertex-disjoint directed cycles in `D`. -/
theorem hasKDisjointDirCycles_of_contractArc {V : Type*} {D : Digraph V} {x y : V}
    (hxy : D.adj x y) {k : ℕ}
    (h : HasKDisjointDirCycles (contractArc D x y) k) :
    HasKDisjointDirCycles D k := by
  have hne_yx : y ≠ x := fun heq => D.loopless x (heq ▸ hxy)
  let y' : {v : V // v ≠ x} := ⟨y, hne_yx⟩
  have hwalk_avoid : ∀ l : List {v : V // v ≠ x},
      IsDirWalk (contractArc D x y) l → (∀ z ∈ l, z ≠ y') →
      IsDirWalk D (l.map Subtype.val) := by
    intro l
    induction l with
    | nil => intro _ _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _ _; trivial
      | cons b rest =>
        intro hw hav
        have ha : a.1 ≠ y := fun h => hav a List.mem_cons_self (Subtype.ext h)
        have hb : b.1 ≠ y := fun h => hav b (List.mem_cons_of_mem _ List.mem_cons_self) (Subtype.ext h)
        have hab : D.adj a.1 b.1 := by
          have h1 := hw.1.2
          simp only [ha, hb, ↓reduceIte] at h1
          exact h1
        exact ⟨hab, ih hw.2 fun z hz => hav z (List.mem_cons_of_mem a hz)⟩
  have hlift_one : ∀ c : List {v : V // v ≠ x}, IsDirCycle (contractArc D x y) c →
      ∃ c' : List V, IsDirCycle D c' ∧
        (∀ w ∈ c', w = x ∨ ∃ z ∈ c, z.1 = w) ∧
        (y' ∉ c → ∀ w ∈ c', ∃ z ∈ c, z.1 = w) := by
    intro c hc
    by_cases hyc : y' ∈ c
    · obtain ⟨r, hrot, _, hmem_iff⟩ := dicycle_rotate hc hyc
      rcases hrot with ⟨hne, hnd, hwalk, hclose⟩
      have hlen2 : 2 ≤ (y' :: r).length := dicycle_length_ge_two ⟨hne, hnd, hwalk, hclose⟩
      cases r with
      | nil => simp at hlen2
      | cons v₁ rest =>
        have hy'_not_r : ∀ z ∈ v₁ :: rest, z ≠ y' := fun z hz heq =>
          (List.nodup_cons.mp hnd).1 (heq ▸ hz)
        have hwalk_r : IsDirWalk D ((v₁ :: rest).map Subtype.val) :=
          hwalk_avoid (v₁ :: rest) hwalk.2 hy'_not_r
        have hy_v₁ : D.adj y v₁.1 := by
          have h1 := hwalk.1.2
          simp only [y', ↓reduceIte] at h1
          exact h1
        have hne_r : v₁ :: rest ≠ [] := List.cons_ne_nil _ _
        let last := (v₁ :: rest).getLast hne_r
        have hlast_eq : (y' :: v₁ :: rest).getLast hne = last := by
          simp [last, List.getLast_cons hne_r]
        have hlast_ne_y' : last ≠ y' := hy'_not_r last (List.getLast_mem hne_r)
        have hlast_ne_y : last.1 ≠ y := fun h => hlast_ne_y' (Subtype.ext h)
        have hlast_adj : D.adj last.1 y ∨ D.adj last.1 x := by
          rw [hlast_eq, List.head_cons] at hclose
          have h1 := hclose.2
          simp only [hlast_ne_y, y', ↓reduceIte] at h1
          exact h1
        have hnd_map : ((y' :: v₁ :: rest).map Subtype.val).Nodup := hnd.map Subtype.val_injective
        have hmem_base : ∀ w ∈ (y' :: v₁ :: rest).map Subtype.val, ∃ z ∈ c, z.1 = w := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
          exact ⟨z, (hmem_iff z).mp hz, rfl⟩
        rcases hlast_adj with hly | hlx
        · refine ⟨(y' :: v₁ :: rest).map Subtype.val,
            ⟨List.cons_ne_nil _ _, hnd_map, ⟨hy_v₁, hwalk_r⟩, ?_⟩,
            fun w hw => Or.inr (hmem_base w hw), fun hny => False.elim (hny hyc)⟩
          have hlm : ((y' :: v₁ :: rest).map Subtype.val).getLast (List.cons_ne_nil _ _) = last.1 := by
            rw [List.getLast_map, hlast_eq]
          rw [hlm]
          exact hly
        · have hx_not : x ∉ (y' :: v₁ :: rest).map Subtype.val := by
            intro hx
            rcases List.mem_map.mp hx with ⟨z, _, hz⟩
            exact z.2 hz
          refine ⟨x :: (y' :: v₁ :: rest).map Subtype.val,
            ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hx_not, hnd_map⟩,
              ⟨hxy, hy_v₁, hwalk_r⟩, ?_⟩,
            fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact Or.inl rfl
              · exact Or.inr (hmem_base w hw'),
            fun hny => False.elim (hny hyc)⟩
          have hne_m : (y' :: v₁ :: rest).map Subtype.val ≠ [] := List.cons_ne_nil _ _
          have hlm : (x :: (y' :: v₁ :: rest).map Subtype.val).getLast (List.cons_ne_nil _ _) = last.1 := by
            rw [List.getLast_cons hne_m, List.getLast_map, hlast_eq]
          rw [hlm, List.head_cons]
          exact hlx
    · rcases hc with ⟨hne, hnd, hwalk, hclose⟩
      have hav : ∀ z ∈ c, z ≠ y' := fun z hz heq => hyc (heq ▸ hz)
      have hlast_ne : (c.getLast hne).1 ≠ y := fun h => hav _ (List.getLast_mem hne) (Subtype.ext h)
      have hhead_ne : (c.head hne).1 ≠ y := fun h => hav _ (List.head_mem hne) (Subtype.ext h)
      have hcl : D.adj (c.getLast hne).1 (c.head hne).1 := by
        have h1 := hclose.2
        simp only [hlast_ne, hhead_ne, ↓reduceIte] at h1
        exact h1
      refine ⟨c.map Subtype.val,
        ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map Subtype.val_injective,
          hwalk_avoid c hwalk hav, ?_⟩,
        fun w hw => by rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩; exact Or.inr ⟨z, hz, rfl⟩,
        fun _ w hw => by rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩⟩
      rw [List.getLast_map, List.head_map]
      exact hcl
  obtain ⟨C, hC, hdisj⟩ := h
  choose C' hC'_cyc hC'_sub hC'_noY using fun i => hlift_one (C i) (hC i)
  refine ⟨C', hC'_cyc, fun i j hij w hwi hwj => ?_⟩
  rcases hC'_sub i w hwi with hwx | ⟨zi, hzi, rfl⟩
  · have hyi : y' ∈ C i := by
      by_contra hnyi
      obtain ⟨z, _, hz⟩ := hC'_noY i hnyi w hwi
      exact z.2 (hz.trans hwx)
    have hnyj : y' ∉ C j := hdisj i j hij y' hyi
    obtain ⟨z, _, hz⟩ := hC'_noY j hnyj w hwj
    exact z.2 (hz.trans hwx)
  · rcases hC'_sub j zi.1 hwj with hzx | ⟨zj, hzj, hzeq⟩
    · exact zi.2 hzx
    · exact hdisj i j hij zi hzi (Subtype.ext hzeq ▸ hzj)

private lemma bermond_thomassen_k2_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m → (∀ v : Fin n, 3 ≤ outDeg D v) →
      HasKDisjointDirCycles D 2 := by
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
          have hmem_vw : (v, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ (v, w), hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem_vw, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, w), hmem_vw⟩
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
        exact hno2 (hasKDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg3'))
      have hn4 : 4 ≤ n := by
        let v₀ : Fin n := ⟨0, hn⟩
        have hsub : Finset.univ.filter (fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hc
        change outDeg D v₀ ≤ n - 1 at hc
        have := hout3 v₀; omega
      -- Helper: apply `ih_n` to any digraph on `{v : Fin n // v ≠ x}` with `δ⁺ ≥ 3`.
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 3 ≤ outDeg D' u) → HasKDisjointDirCycles D' 2 := by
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
            refine Finset.card_bij (fun j _ => e j) ?_ (fun _ _ _ _ h => e.injective h) ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
            · intro w hw
              refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
              simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
          rw [heq]; exact hdeg' (e i)
        have h2'' := ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg''
        exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h2''
      -- Step 1b: Every vertex has `inDeg D v ≥ 1`.
      have hin1 : ∀ v : Fin n, 1 ≤ inDeg D v := by
        intro z
        by_contra h0
        have hno_in : ∀ u : Fin n, ¬ D.adj u z := fun u huz => by
          have hpos : 0 < inDeg D z := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩⟩
          omega
        let D' : Digraph {v : Fin n // v ≠ z} :=
          { adj := fun a b => D.adj a.1 b.1
            loopless := fun a => D.loopless a.1 }
        have hdeg' : ∀ u : {v : Fin n // v ≠ z}, 3 ≤ outDeg D' u := by
          intro u
          have heq : outDeg D' u = outDeg D u.1 := by
            refine Finset.card_bij (fun b _ => b.1)
              (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
              (fun _ _ _ _ h => Subtype.ext h) ?_
            intro w hw
            have huw : D.adj u.1 w := (Finset.mem_filter.mp hw).2
            have hwz : w ≠ z := fun h => hno_in u.1 (h ▸ huw)
            exact ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
          rw [heq]; exact hdeg3 u.1
        exact hno2 (hasKDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective
          (fun _ _ h => h) (hrec_sub z D' hdeg'))
      -- Step 1c: No digons (`D` is oriented).
      have hOr : ∀ u v : Fin n, D.adj u v → ¬ D.adj v u := by
        intro x y hxy hyx
        have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
        let S := Finset.univ \ ({x, y} : Finset (Fin n))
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
        have hc₂_in_S : ∀ w ∈ c₂'.map Subtype.val, w ∈ S := fun w hw => by
          rcases List.mem_map.mp hw with ⟨z, _, rfl⟩; exact z.2
        have hc₂_cyc : IsDirCycle D (c₂'.map Subtype.val) := by
          have hwalk_m : ∀ l : List {v : Fin n // v ∈ S},
              IsDirWalk (D.induce S) l → IsDirWalk D (l.map Subtype.val) := by
            intro l; induction l with
            | nil => intro _; trivial
            | cons a t ih => cases t with
              | nil => intro _; trivial
              | cons b r => intro hw; exact ⟨hw.1, ih hw.2⟩
          rcases hc₂' with ⟨hne, hnd, hw, hl⟩
          refine ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map Subtype.val_injective,
            hwalk_m c₂' hw, ?_⟩
          rw [List.getLast_map, List.head_map]; exact hl
        refine hno2 ⟨fun i => if i.val = 0 then [x, y] else c₂'.map Subtype.val, ?_, ?_⟩
        · intro i; fin_cases i
          · exact isDirCycle_digon hxy hyx
          · exact hc₂_cyc
        · intro i j hij w hwi hwj
          fin_cases i <;> fin_cases j <;> simp at hij hwi hwj
          · rcases hwj with ⟨hmem, _⟩
            exact (Finset.mem_sdiff.mp hmem).2 (by simp [hwi])
          · rcases hwi with ⟨hmem, _⟩
            exact (Finset.mem_sdiff.mp hmem).2 (by simp [hwj])
      -- Step 2: Every arc `x → y` has a common in-neighbor `u` (`u → x` and `u → y`) via `contractArc`!
      have hcomm_in : ∀ x y : Fin n, D.adj x y → ∃ u : Fin n, D.adj u x ∧ D.adj u y := by
        intro x y hxy
        by_contra hno_u
        push Not at hno_u
        have hdeg_c : ∀ a : {v : Fin n // v ≠ x}, 3 ≤ outDeg (contractArc D x y) a := by
          intro a
          by_cases hay : a.1 = y
          · have hle : outDeg D y ≤ outDeg (contractArc D x y) a := by
              refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have hyw : D.adj y w := (Finset.mem_filter.mp hw).2
                have hwx : w ≠ x := fun h => hOr x y hxy (h ▸ hyw)
                have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
                simp only [hwx, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                refine ⟨fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
                simp only [hay, ↓reduceIte]; exact hyw
              · intro w₁ hw₁ w₂ hw₂ heq
                have hw₁x : w₁ ≠ x := fun h => hOr x y hxy (h ▸ (Finset.mem_filter.mp hw₁).2)
                have hw₂x : w₂ ≠ x := fun h => hOr x y hxy (h ▸ (Finset.mem_filter.mp hw₂).2)
                simp only [hw₁x, hw₂x, ↓reduceDIte] at heq
                exact congrArg Subtype.val heq
            have := hdeg3 y; omega
          · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
            let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
            have hle : outDeg D a.1 ≤ outDeg (contractArc D x y) a := by
              refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have haw : D.adj a.1 w := (Finset.mem_filter.mp hw).2
                by_cases hwx : w = x
                · subst hwx
                  simp only [↓reduceDIte]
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
        exact hno2 (hasKDisjointDirCycles_of_contractArc hxy (hrec_sub x (contractArc D x y) hdeg_c))
      -- Step 3a: Every in-neighborhood has a directed cycle in `D.op`, forcing `inDeg D y ≥ 3`.
      have hin_ge3_and_cyc : ∀ y : Fin n, 3 ≤ inDeg D y ∧
          ∃ c : List {v : Fin n // v ∈ Finset.univ.filter fun x => D.adj x y},
            IsDirCycle (D.op.induce (Finset.univ.filter fun x => D.adj x y)) c ∧ 3 ≤ c.length := by
        intro y
        let S : Finset (Fin n) := Finset.univ.filter fun x => D.adj x y
        have hSne : S.Nonempty := Finset.card_pos.mp (hin1 y)
        obtain ⟨x₀, hx₀⟩ := hSne
        have : Nonempty {v : Fin n // v ∈ S} := ⟨⟨x₀, hx₀⟩⟩
        let DopS : Digraph {v : Fin n // v ∈ S} := D.op.induce S
        have hdeg_op : ∀ a : {v : Fin n // v ∈ S}, 1 ≤ outDeg DopS a := by
          intro a
          have hay : D.adj a.1 y := (Finset.mem_filter.mp a.2).2
          obtain ⟨u, hua, huy⟩ := hcomm_in a.1 y hay
          have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huy⟩
          exact Finset.card_pos.mpr ⟨⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩⟩
        obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos DopS hdeg_op
        rcases hc with ⟨hne, hnd, hwalk, hclose⟩
        have hlen_ge3 : 3 ≤ c.length := by
          have h2 := dicycle_length_ge_two ⟨hne, hnd, hwalk, hclose⟩
          by_contra hlt3
          have hlen2 : c.length = 2 := by omega
          match c, hlen2 with
          | [a, b], _ =>
            simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
              List.getLast_singleton, List.head_cons] at hwalk hclose
            exact hOr b.1 a.1 hwalk.1 hclose
        have hS_ge3 : 3 ≤ inDeg D y := by
          have hle : c.toFinset.card ≤ Fintype.card {v : Fin n // v ∈ S} := Finset.card_le_univ _
          rw [List.toFinset_card_of_nodup hnd, Fintype.card_coe] at hle
          change 3 ≤ S.card; omega
        exact ⟨hS_ge3, c, ⟨hne, hnd, hwalk, hclose⟩, hlen_ge3⟩
      -- Step 3b: Handshaking forces `inDeg D y = 3` everywhere, so `D[N⁻(y)]` is a directed 3-cycle!
      have hin_eq3 : ∀ y : Fin n, inDeg D y = 3 := by
        have hsum : ∑ y : Fin n, inDeg D y = ∑ _y : Fin n, 3 := by
          rw [sum_inDeg_eq_arcFinset_card, ← sum_outDeg_eq_arcFinset_card]
          exact Finset.sum_congr rfl fun v _ => hout3 v
        intro y
        exact ((Finset.sum_eq_sum_iff_of_le (fun v _ => (hin_ge3_and_cyc v).1)).mp hsum.symm
          y (Finset.mem_univ y)).symm
      have hin_tri : ∀ y : Fin n,
          ∃ x₁ x₂ x₃ : Fin n,
            x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
            (Finset.univ.filter fun x => D.adj x y) = {x₁, x₂, x₃} ∧
            D.adj x₁ x₂ ∧ D.adj x₂ x₃ ∧ D.adj x₃ x₁ := by
        intro y
        obtain ⟨_, c, ⟨hne, hnd, hwalk, hclose⟩, hlen3⟩ := hin_ge3_and_cyc y
        have hle3 : c.length ≤ 3 := by
          have hle := Finset.card_le_univ c.toFinset
          rw [List.toFinset_card_of_nodup hnd, Fintype.card_coe] at hle
          have h3 := hin_eq3 y; change (Finset.univ.filter fun x => D.adj x y).card = 3 at h3; omega
        have hc3 : c.length = 3 := by omega
        match c, hc3 with
        | [a, b, d], _ =>
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
            List.nodup_nil, and_true] at hnd
          obtain ⟨⟨hab, had⟩, hbd⟩ := hnd
          simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
            List.getLast_singleton, List.head_cons] at hwalk hclose
          -- In `D.op`, `a → b → d → a` means in `D`, `d → b → a → d`!
          have hba : D.adj b.1 a.1 := hwalk.1
          have hdb : D.adj d.1 b.1 := hwalk.2.1
          have had_adj : D.adj a.1 d.1 := hclose
          have hne_db : d.1 ≠ b.1 := fun h => hbd (Subtype.ext h.symm)
          have hne_da : d.1 ≠ a.1 := fun h => had (Subtype.ext h.symm)
          have hne_ba : b.1 ≠ a.1 := fun h => hab (Subtype.ext h.symm)
          have hset : (Finset.univ.filter fun x => D.adj x y) = {d.1, b.1, a.1} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl; exact d.2; exact b.2; exact a.2
            · rw [Finset.card_insert_of_notMem (by simp [hne_db, hne_da]), Finset.card_pair hne_ba]
              exact (hin_eq3 y).le
          exact ⟨d.1, b.1, a.1, hne_db, hne_da, hne_ba, hset, hdb, hba, had_adj⟩
      -- Step 4: Topological DAG contradiction on `W = V \ {x₁, x₂, x₃, y₀}`!
      let y₀ : Fin n := ⟨0, hn⟩
      obtain ⟨x₁, x₂, x₃, h12, h13, h23, hNy₀, ha12, ha23, ha31⟩ := hin_tri y₀
      have hx₁y₀ : D.adj x₁ y₀ :=
        (Finset.mem_filter.mp (show x₁ ∈ Finset.univ.filter fun x => D.adj x y₀ by rw [hNy₀]; simp)).2
      have hx₂y₀ : D.adj x₂ y₀ :=
        (Finset.mem_filter.mp (show x₂ ∈ Finset.univ.filter fun x => D.adj x y₀ by rw [hNy₀]; simp)).2
      have hx₃y₀ : D.adj x₃ y₀ :=
        (Finset.mem_filter.mp (show x₃ ∈ Finset.univ.filter fun x => D.adj x y₀ by rw [hNy₀]; simp)).2
      have hC₁ : IsDirCycle D [x₁, x₂, x₃] :=
        ⟨List.cons_ne_nil _ _, by simp [h12, h13, h23], ⟨ha12, ha23, trivial⟩, ha31⟩
      let fourSet : Finset (Fin n) := {x₁, x₂, x₃, y₀}
      let W : Finset (Fin n) := Finset.univ \ fourSet
      -- `N⁺(y₀) ⊆ W`, so `|W| ≥ 3`.
      have hNy₀_out_W : (Finset.univ.filter fun w => D.adj y₀ w) ⊆ W := by
        intro w hw
        have hy₀w : D.adj y₀ w := (Finset.mem_filter.mp hw).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwf => ?_⟩
        simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with h | h | h | h
        · exact hOr x₁ y₀ hx₁y₀ (h ▸ hy₀w)
        · exact hOr x₂ y₀ hx₂y₀ (h ▸ hy₀w)
        · exact hOr x₃ y₀ hx₃y₀ (h ▸ hy₀w)
        · exact D.loopless y₀ (h ▸ hy₀w)
      have hW3 : 3 ≤ W.card := by
        have h1 := Finset.card_le_card hNy₀_out_W
        have h3 := hout3 y₀; change (Finset.univ.filter fun w => D.adj y₀ w).card = 3 at h3; omega
      -- `D.induce W` is acyclic (any cycle in `W` is disjoint from `[x₁, x₂, x₃]`, contradicting `hno2`!).
      have hW_acyc : ∀ c : List {v : Fin n // v ∈ W}, ¬ IsDirCycle (D.induce W) c := by
        intro c hc
        have hc_cyc : IsDirCycle D (c.map Subtype.val) := by
          have hwm : ∀ l : List {v : Fin n // v ∈ W},
              IsDirWalk (D.induce W) l → IsDirWalk D (l.map Subtype.val) := by
            intro l; induction l with
            | nil => intro _; trivial
            | cons a t ih => cases t with
              | nil => intro _; trivial
              | cons b r => intro hw; exact ⟨hw.1, ih hw.2⟩
          rcases hc with ⟨hne, hnd, hw, hl⟩
          refine ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map Subtype.val_injective,
            hwm c hw, ?_⟩
          rw [List.getLast_map, List.head_map]; exact hl
        refine hno2 ⟨fun i => if i.val = 0 then [x₁, x₂, x₃] else c.map Subtype.val, ?_, ?_⟩
        · intro i; fin_cases i; exact hC₁; exact hc_cyc
        · intro i j hij w hwi hwj
          fin_cases i <;> fin_cases j <;> simp at hij hwi hwj
          · rcases hwj with ⟨hwW, _⟩
            exact (Finset.mem_sdiff.mp hwW).2 (by simp only [fourSet, Finset.mem_insert, Finset.mem_singleton]; tauto)
          · rcases hwi with ⟨hwW, _⟩
            exact (Finset.mem_sdiff.mp hwW).2 (by simp only [fourSet, Finset.mem_insert, Finset.mem_singleton]; tauto)
      -- Topological ordering of `D.induce W`!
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
      -- `w₁` has NO in-neighbor in `W`, so `N⁻(w₁) ⊆ fourSet`.
      have hNw₁_sub : (Finset.univ.filter fun u => D.adj u w₁) ⊆ fourSet := by
        intro u hu
        have huw₁ : D.adj u w₁ := (Finset.mem_filter.mp hu).2
        by_contra hu_not
        have huW : u ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not⟩
        have hlt := hord ⟨u, huW⟩ w₁_sub huw₁
        simp [w₁_sub] at hlt
      -- Furthermore `y₀ ∉ N⁻(w₁)` because `N⁻(w₁)` is a directed 3-cycle inside `fourSet`, whereas `y₀` has no out-neighbors in `fourSet`!
      obtain ⟨a₁, a₂, a₃, _, _, _, hNw₁_eq, haa12, haa23, haa31⟩ := hin_tri w₁
      have hy₀_not_Nw₁ : y₀ ∉ (Finset.univ.filter fun u => D.adj u w₁) := by
        intro hy₀_in
        rw [hNw₁_eq] at hy₀_in
        have hout_in_four : ∀ u ∈ ({a₁, a₂, a₃} : Finset (Fin n)),
            ∃ v ∈ fourSet, D.adj u v := by
          intro u hu
          have hsub_a : ({a₁, a₂, a₃} : Finset (Fin n)) ⊆ fourSet := hNw₁_eq ▸ hNw₁_sub
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨a₂, hsub_a (by simp), haa12⟩
          · exact ⟨a₃, hsub_a (by simp), haa23⟩
          · exact ⟨a₁, hsub_a (by simp), haa31⟩
        obtain ⟨v, hv_four, hy₀v⟩ := hout_in_four y₀ hy₀_in
        exact (Finset.mem_sdiff.mp (hNy₀_out_W (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hy₀v⟩))).2 hv_four
      have hNw₁_eq_x : (Finset.univ.filter fun u => D.adj u w₁) = {x₁, x₂, x₃} := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro u hu
          have huf := hNw₁_sub hu
          simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at huf ⊢
          rcases huf with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (hy₀_not_Nw₁ (h ▸ hu))
        · rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
          exact (hin_eq3 w₁).ge
      have hx₁w₁ : D.adj x₁ w₁ :=
        (Finset.mem_filter.mp (show x₁ ∈ Finset.univ.filter fun u => D.adj u w₁ by rw [hNw₁_eq_x]; simp)).2
      have hx₂w₁ : D.adj x₂ w₁ :=
        (Finset.mem_filter.mp (show x₂ ∈ Finset.univ.filter fun u => D.adj u w₁ by rw [hNw₁_eq_x]; simp)).2
      have hx₃w₁ : D.adj x₃ w₁ :=
        (Finset.mem_filter.mp (show x₃ ∈ Finset.univ.filter fun u => D.adj u w₁ by rw [hNw₁_eq_x]; simp)).2
      -- All 3 out-neighbors of each `x_i` are now accounted for (`{x_{i+1}, y₀, w₁}`), so none point to `w₂`!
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
            rw [← h]; simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hxn_mem ⊢; tauto)
        have hy₀_ne_w₁ : y₀ ≠ w₁ := fun h =>
          (Finset.mem_sdiff.mp hw₁W).2 (by rw [← h]; simp [fourSet])
        have hw₂_not_3 : w₂ ∉ ({x_next, y₀, w₁} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => (Finset.mem_sdiff.mp hw₂W).2 (by
            rw [h]; simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hxn_mem ⊢; tauto),
            fun h => (Finset.mem_sdiff.mp hw₂W).2 (by rw [h]; simp [fourSet]),
            hw₁_ne_w₂.symm⟩
        have hsub : ({w₂, x_next, y₀, w₁} : Finset (Fin n)) ⊆ Finset.univ.filter fun t => D.adj x t := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
          rcases ht with rfl | rfl | rfl | rfl; exact hxw₂; exact hxxn; exact hxy₀; exact hxw₁
        have hc4 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hw₂_not_3,
          Finset.card_insert_of_notMem (by simp [hxn_ne_y₀, hxn_ne_w₁]),
          Finset.card_pair hy₀_ne_w₁] at hc4
        have h3 := hout3 x; change (Finset.univ.filter fun t => D.adj x t).card = 3 at h3; omega
      have hnx₁w₂ : ¬ D.adj x₁ w₂ := hno_x_w₂ x₁ x₂ (by simp) (by simp) ha12 hx₁y₀ hx₁w₁
      have hnx₂w₂ : ¬ D.adj x₂ w₂ := hno_x_w₂ x₂ x₃ (by simp) (by simp) ha23 hx₂y₀ hx₂w₁
      have hnx₃w₂ : ¬ D.adj x₃ w₂ := hno_x_w₂ x₃ x₁ (by simp) (by simp) ha31 hx₃y₀ hx₃w₁
      -- Finally `N⁻(w₂) ⊆ {y₀, w₁}`, contradicting `inDeg D w₂ = 3`!
      have hNw₂_sub : (Finset.univ.filter fun u => D.adj u w₂) ⊆ {y₀, w₁} := by
        intro u hu
        have huw₂ : D.adj u w₂ := (Finset.mem_filter.mp hu).2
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
        have hc := Finset.card_le_card hNw₂_sub
        have h2 : ({y₀, w₁} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        exact hc.trans h2
      have h3 := hin_eq3 w₂
      omega

/-- **Theorem 1.1 (Bermond–Thomassen Conjecture for `k = 2`, Self-Contained Book Proof):**
Every finite nonempty loopless digraph `D` (digons allowed!) with minimum out-degree `≥ 3` contains
at least `2` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_k2 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 3 ≤ outDeg D v) :
    HasKDisjointDirCycles D 2 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hdeg' : ∀ i : Fin (Fintype.card V), 3 ≤ outDeg D' i := by
    intro i
    have heq : outDeg D' i = outDeg D (e i) := by
      refine Finset.card_bij (fun j _ => e j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => e.injective h) ?_
      intro w hw
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2
    rw [heq]; exact hdeg (e i)
  exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
    (bermond_thomassen_k2_fin (Fintype.card V) hpos (arcFinset D').card D' rfl hdeg')

/-- `vcycNum` form of Theorem 1.1 (`δ⁺(D) ≥ 3 → 2 ≤ vcycNum D`). -/
theorem bermond_thomassen_k2_vcycNum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 3 ≤ outDeg D v) :
    2 ≤ vcycNum D :=
  (hasKDisjointDirCycles_iff_le_vcycNum D 2).mp (bermond_thomassen_k2 D hdeg)

end BermondThomassenK2

/-! ## Section 3: Planar, Triangle-Free Planar, Toroidal (`genus ≤ 1`), Partial-`k`-Tree, & `$K_5$-Minor-Free` Edge Bounds -/

section HostEdgeBounds

/-- `G` contains a `K_5` graph minor (`HasMinor G (⊤ : SimpleGraph (Fin 5))`). -/
def HasK5Minor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  HasMinor G (⊤ : SimpleGraph (Fin 5))

/-- `G` is `$K_5$-minor-free`. -/
def K5MinorFree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ¬ HasK5Minor G

private lemma simpleMap_numEdges_eq_toSimpleGraph_card {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) :
    M.numEdges = M.toSimpleGraph.edgeFinset.card := by
  unfold CombMap.numEdges numOrbits
  rw [← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun e : M.Edge =>
    (⟨Quotient.lift (fun d : D => s(M.vertOf d, M.vertOf (M.α d))) (fun x y h => by
      obtain ⟨k, hk⟩ := h
      have hpow : ∀ m : ℤ, (M.α ^ m) x = x ∨ (M.α ^ m) x = M.α x := by
        intro m
        induction m using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h1 | h1
          · exact Or.inr (by rw [h1])
          · exact Or.inl (by rw [h1, M.α_invol])
        | pred n ih =>
          rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, M.α_inv]
          rcases ih with h1 | h1
          · exact Or.inr (by rw [h1])
          · exact Or.inl (by rw [h1, M.α_invol])
      rcases hpow k with h1 | h1
      · have : y = x := hk.symm.trans h1; subst this; rfl
      · have : y = M.α x := hk.symm.trans h1; subst this
        rw [M.α_invol, Sym2.eq_swap]) e, by
      obtain ⟨d, rfl⟩ := orbitOf_surjective M.α e
      exact SimpleGraph.mem_edgeFinset.mpr ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, rfl, rfl⟩)⟩ :
      {e : Sym2 M.Vertex // e ∈ M.toSimpleGraph.edgeFinset})) ⟨?_, ?_⟩
  · intro e₁ e₂ h
    obtain ⟨d₁, rfl⟩ := orbitOf_surjective M.α e₁
    obtain ⟨d₂, rfl⟩ := orbitOf_surjective M.α e₂
    have hval := congrArg Subtype.val h
    change s(M.vertOf d₁, M.vertOf (M.α d₁)) = s(M.vertOf d₂, M.vertOf (M.α d₂)) at hval
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : d₁ = d₂ := hS.2 d₁ d₂ h1 h2; rw [hd]
    · have hd : d₁ = M.α d₂ := hS.2 d₁ (M.α d₂) h1 (by rwa [M.α_invol])
      rw [hd]; exact orbitOf_eq_iff.mpr (sameCycle_apply M.α d₂).symm
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨d, hu, hv⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (SimpleGraph.mem_edgeFinset.mp he)
      refine ⟨M.edgeOf d, Subtype.ext ?_⟩
      change s(M.vertOf d, M.vertOf (M.α d)) = s(u, v)
      rw [hu, hv]

private lemma simpleMap_two_mul_numEdges_le_choose {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) :
    2 * M.numEdges ≤ M.numVertices * (M.numVertices - 1) := by
  rw [simpleMap_numEdges_eq_toSimpleGraph_card M hS]
  have hdeg : ∀ v : M.Vertex, M.toSimpleGraph.degree v ≤ M.numVertices - 1 := fun v => by
    have hsub : M.toSimpleGraph.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨(M.toSimpleGraph.ne_of_adj
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm, Finset.mem_univ w⟩
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hcard
    exact hcard
  have hhs := M.toSimpleGraph.sum_degrees_eq_twice_card_edges
  calc 2 * M.toSimpleGraph.edgeFinset.card
      = ∑ v : M.Vertex, M.toSimpleGraph.degree v := hhs.symm
    _ ≤ ∑ _v : M.Vertex, (M.numVertices - 1) := Finset.sum_le_sum fun v _ => hdeg v
    _ = M.numVertices * (M.numVertices - 1) := by simp [CombMap.numVertices, numOrbits]

private lemma σ_fix_of_deg_le_one {D : Type*} [Fintype D] [DecidableEq D]
    {M : CombMap D} {v : M.Vertex} (hv : M.vertexDeg v ≤ 1) {d : D} (hd : M.vertOf d = v) :
    M.σ d = d := by
  have h1 : d ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
  have h2 : M.σ d ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orbitOf_apply M.σ d).trans hd⟩
  exact Finset.card_le_one.mp hv _ h2 _ h1

private lemma deleteEdge_vdrop_of_deg_le_one {D : Type*} [Fintype D] [DecidableEq D]
    {M : CombMap D} {d₀ : D} (hσ0 : M.σ d₀ = d₀) :
    (M.deleteEdge d₀).numVertices + 1 ≤ M.numVertices ∧
    M.numVertices ≤ (M.deleteEdge d₀).numVertices + 2 := by
  have hdrop := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
  have hdrop' : (M.numVertices : ℤ) - ((M.deleteEdge d₀).numVertices : ℤ) =
      if M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ then 2
      else if (M.σ d₀ = d₀ ∧ M.σ (M.α d₀) ≠ M.α d₀) ∨
              (M.σ d₀ ≠ d₀ ∧ M.σ (M.α d₀) = M.α d₀) ∨
              (M.σ d₀ = M.α d₀ ∧ M.σ (M.α d₀) = d₀) then 1
      else 0 := hdrop
  by_cases hfix1 : M.σ (M.α d₀) = M.α d₀
  · rw [ite_eq_left ⟨hσ0, hfix1⟩] at hdrop'; omega
  · rw [ite_eq_right (fun h => hfix1 h.2), ite_eq_left (Or.inl ⟨hσ0, hfix1⟩)] at hdrop'; omega

/-- **Disconnected-Safe Simple Planar Edge Bound (`E ≤ 3V - 6` for `V ≥ 3`):** -/
theorem simple_planar_numEdges_le_three_sub_six.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → 3 ≤ M.numVertices →
      M.numEdges ≤ 3 * M.numVertices - 6 := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap → 3 ≤ M.numVertices →
      M.numEdges ≤ 3 * M.numVertices - 6 from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS hV3
    by_cases hV4 : M.numVertices ≤ 4
    · have hc := simpleMap_two_mul_numEdges_le_choose M hS
      have hcases : M.numVertices = 3 ∨ M.numVertices = 4 := by omega
      rcases hcases with hVeq | hVeq <;> rw [hVeq] at hc ⊢ <;> omega
    · have hne : Nonempty D := by
        by_contra hempty; rw [not_nonempty_iff] at hempty
        have hV0 : M.numVertices = 0 := by
          unfold CombMap.numVertices numOrbits
          exact Fintype.card_eq_zero_iff.mpr ⟨fun q => by
            obtain ⟨d, _⟩ := orbitOf_surjective M.σ q; exact hempty.elim d⟩
        omega
      by_cases hconn : M.numComps = 1
      · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
        · have hb := M.simple_planar_edge_bound hconn hP (M.simple_faceDeg_ge_three hS hmin)
          omega
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := σ_fix_of_deg_le_one (by omega) hd₀
          have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            have := M.deleteEdge_card d₀; omega
          have hE' : (M.deleteEdge d₀).numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
          have hVdrop := deleteEdge_vdrop_of_deg_le_one hσ0
          have hih := ih _ hcard_lt (M.deleteEdge d₀) rfl (M.isPlanarMap_deleteEdge hP d₀)
            (M.isSimpleMap_deleteEdge hS d₀) (by omega)
          omega
      · have hpos_c : 1 ≤ M.numComps := by
          obtain ⟨d₀⟩ := hne; exact Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
        have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        have hcomp_bound : ∀ c : M.Comp,
            (M.compSub c).numEdges + 5 ≤ 3 * (M.compSub c).numVertices := by
          intro c
          obtain ⟨dc, hdc⟩ := M.compOf_surjective c
          have hSc := M.isSimpleMap_compSub hS c
          have hPc := M.isPlanarMap_compSub hP c
          have hVc2 : 2 ≤ (M.compSub c).numVertices := by
            let x : {d : D // M.compOf d = c} := ⟨dc, hdc⟩
            have hsub : ({(M.compSub c).vertOf x, (M.compSub c).vertOf ((M.compSub c).α x)} :
                Finset (M.compSub c).Vertex).card ≤ Fintype.card (M.compSub c).Vertex :=
              Finset.card_le_univ _
            rw [Finset.card_pair (hSc.1 x)] at hsub; exact hsub
          by_cases hVc3 : 3 ≤ (M.compSub c).numVertices
          · have hother : ∃ c' : M.Comp, c' ≠ c := by
              by_contra hall; push Not at hall
              have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
                ⟨fun a b => (hall a).trans (hall b).symm⟩
              omega
            obtain ⟨c', hc'ne⟩ := hother
            obtain ⟨d', hd'⟩ := M.compOf_surjective c'
            have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
              rw [← hn]
              exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
                (b := d') fun ⟨x, hx⟩ =>
                  hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
            have hih := ih _ hlt (M.compSub c) rfl hPc hSc hVc3
            omega
          · have hVc_eq : (M.compSub c).numVertices = 2 := by omega
            have hc := simpleMap_two_mul_numEdges_le_choose (M.compSub c) hSc
            rw [hVc_eq] at hc; omega
        have hsum_le := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcomp_bound c
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.mul_sum, hEsum, hVsum] at hsum_le
        change M.numEdges + M.numComps * 5 ≤ 3 * M.numVertices at hsum_le
        omega

/-- **Disconnected-Safe Triangle-Free Simple Planar Edge Bound (`E ≤ 2V - 4` for `V ≥ 3`):** -/
theorem simple_triangleFree_planar_numEdges_le_two_sub_four.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      (∀ d₁ d₂ d₃ : D,
        M.vertOf (M.α d₁) = M.vertOf d₂ →
        M.vertOf (M.α d₂) = M.vertOf d₃ →
        M.vertOf (M.α d₃) ≠ M.vertOf d₁) →
      3 ≤ M.numVertices → M.numEdges ≤ 2 * M.numVertices - 4 := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap →
      (∀ d₁ d₂ d₃ : D,
        M.vertOf (M.α d₁) = M.vertOf d₂ →
        M.vertOf (M.α d₂) = M.vertOf d₃ →
        M.vertOf (M.α d₃) ≠ M.vertOf d₁) →
      3 ≤ M.numVertices → M.numEdges ≤ 2 * M.numVertices - 4 from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS htf hV3
    by_cases hVeq3 : M.numVertices = 3
    · -- A triangle-free simple graph on 3 vertices has at most 2 edges (`3` edges would form a triangle!).
      by_contra hgt
      have hE3 : M.numEdges = 3 := by
        have hc := simpleMap_two_mul_numEdges_le_choose M hS
        rw [hVeq3] at hc; omega
      rw [simpleMap_numEdges_eq_toSimpleGraph_card M hS] at hE3
      obtain ⟨u, v, w, huv, huw, hvw, huniv⟩ := Finset.card_eq_three.mp
        (show (Finset.univ : Finset M.Vertex).card = 3 from hVeq3)
      have hsub : M.toSimpleGraph.edgeFinset ⊆ {s(u, v), s(u, w), s(v, w)} := by
        intro e he
        induction e using Sym2.ind with
        | h a b =>
          have hab := M.toSimpleGraph.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
          have ha : a ∈ ({u, v, w} : Finset M.Vertex) := huniv ▸ Finset.mem_univ a
          have hb : b ∈ ({u, v, w} : Finset M.Vertex) := huniv ▸ Finset.mem_univ b
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact False.elim (hab rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl Sym2.eq_swap
          · exact False.elim (hab rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact False.elim (hab rfl)
      have h3card : ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 M.Vertex)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huw, hvw]),
          Finset.card_pair (by simp [huv, huw])]
      have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hadj1 : M.toSimpleGraph.Adj u v :=
        SimpleGraph.mem_edgeFinset.mp (show s(u, v) ∈ M.toSimpleGraph.edgeFinset by rw [hEq]; simp)
      have hadj2 : M.toSimpleGraph.Adj v w :=
        SimpleGraph.mem_edgeFinset.mp (show s(v, w) ∈ M.toSimpleGraph.edgeFinset by rw [hEq]; simp)
      have hadj3 : M.toSimpleGraph.Adj w u :=
        (SimpleGraph.mem_edgeFinset.mp (show s(u, w) ∈ M.toSimpleGraph.edgeFinset by rw [hEq]; simp)).symm
      obtain ⟨d₁, h1a, h1b⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj1
      obtain ⟨d₂, h2a, h2b⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj2
      obtain ⟨d₃, h3a, h3b⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj3
      exact htf d₁ d₂ d₃ (h1b.trans h2a.symm) (h2b.trans h3a.symm) (h3b.trans h1a.symm)
    · have hV4 : 4 ≤ M.numVertices := by omega
      have hne : Nonempty D := by
        by_contra hempty; rw [not_nonempty_iff] at hempty
        have hV0 : M.numVertices = 0 := by
          unfold CombMap.numVertices numOrbits
          exact Fintype.card_eq_zero_iff.mpr ⟨fun q => by
            obtain ⟨d, _⟩ := orbitOf_surjective M.σ q; exact hempty.elim d⟩
        omega
      by_cases hconn : M.numComps = 1
      · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
        · have hb := M.triangleFree_planar_edge_bound hconn hP
            (CombMap.triangleFree_faceDeg_ge_four M hS htf hmin)
          omega
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := σ_fix_of_deg_le_one (by omega) hd₀
          have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            have := M.deleteEdge_card d₀; omega
          have hE' : (M.deleteEdge d₀).numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
          have hVdrop := deleteEdge_vdrop_of_deg_le_one hσ0
          have htf' : ∀ x₁ x₂ x₃ : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀},
              (M.deleteEdge d₀).vertOf ((M.deleteEdge d₀).α x₁) = (M.deleteEdge d₀).vertOf x₂ →
              (M.deleteEdge d₀).vertOf ((M.deleteEdge d₀).α x₂) = (M.deleteEdge d₀).vertOf x₃ →
              (M.deleteEdge d₀).vertOf ((M.deleteEdge d₀).α x₃) ≠ (M.deleteEdge d₀).vertOf x₁ := by
            intro x₁ x₂ x₃ h12 h23 h31
            exact htf x₁.1 x₂.1 x₃.1
              ((M.deleteEdge_vertOf_eq_iff d₀ _ _).mp h12)
              ((M.deleteEdge_vertOf_eq_iff d₀ _ _).mp h23)
              ((M.deleteEdge_vertOf_eq_iff d₀ _ _).mp h31)
          by_cases hV'3 : 3 ≤ (M.deleteEdge d₀).numVertices
          · have hih := ih _ hcard_lt (M.deleteEdge d₀) rfl (M.isPlanarMap_deleteEdge hP d₀)
              (M.isSimpleMap_deleteEdge hS d₀) htf' hV'3
            omega
          · -- Only possible if `M.numVertices = 4` and `(M.deleteEdge d₀).numVertices = 2` (so `E' ≤ 1`, `E ≤ 2 ≤ 4`).
            have hV'le2 : (M.deleteEdge d₀).numVertices ≤ 2 := by omega
            have hc := simpleMap_two_mul_numEdges_le_choose (M.deleteEdge d₀) (M.isSimpleMap_deleteEdge hS d₀)
            have hE'le1 : (M.deleteEdge d₀).numEdges ≤ 1 := by
              have hcases : (M.deleteEdge d₀).numVertices = 0 ∨ (M.deleteEdge d₀).numVertices = 1 ∨
                  (M.deleteEdge d₀).numVertices = 2 := by omega
              rcases hcases with heq | heq | heq <;> rw [heq] at hc <;> omega
            omega
      · have hpos_c : 1 ≤ M.numComps := by
          obtain ⟨d₀⟩ := hne; exact Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
        have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        have hcomp_bound : ∀ c : M.Comp,
            (M.compSub c).numEdges + 3 ≤ 2 * (M.compSub c).numVertices := by
          intro c
          obtain ⟨dc, hdc⟩ := M.compOf_surjective c
          have hSc := M.isSimpleMap_compSub hS c
          have hPc := M.isPlanarMap_compSub hP c
          have hVc2 : 2 ≤ (M.compSub c).numVertices := by
            let x : {d : D // M.compOf d = c} := ⟨dc, hdc⟩
            have hsub : ({(M.compSub c).vertOf x, (M.compSub c).vertOf ((M.compSub c).α x)} :
                Finset (M.compSub c).Vertex).card ≤ Fintype.card (M.compSub c).Vertex :=
              Finset.card_le_univ _
            rw [Finset.card_pair (hSc.1 x)] at hsub; exact hsub
          by_cases hVc3 : 3 ≤ (M.compSub c).numVertices
          · have hother : ∃ c' : M.Comp, c' ≠ c := by
              by_contra hall; push Not at hall
              have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
                ⟨fun a b => (hall a).trans (hall b).symm⟩
              omega
            obtain ⟨c', hc'ne⟩ := hother
            obtain ⟨d', hd'⟩ := M.compOf_surjective c'
            have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
              rw [← hn]
              exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
                (b := d') fun ⟨x, hx⟩ =>
                  hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
            have htfc : ∀ x₁ x₂ x₃ : {d : D // M.compOf d = c},
                (M.compSub c).vertOf ((M.compSub c).α x₁) = (M.compSub c).vertOf x₂ →
                (M.compSub c).vertOf ((M.compSub c).α x₂) = (M.compSub c).vertOf x₃ →
                (M.compSub c).vertOf ((M.compSub c).α x₃) ≠ (M.compSub c).vertOf x₁ := by
              intro x₁ x₂ x₃ h12 h23 h31
              exact htf x₁.1 x₂.1 x₃.1
                ((M.compSub_vertOf_eq_iff c _ _).mp h12)
                ((M.compSub_vertOf_eq_iff c _ _).mp h23)
                ((M.compSub_vertOf_eq_iff c _ _).mp h31)
            have hih := ih _ hlt (M.compSub c) rfl hPc hSc htfc hVc3
            omega
          · have hVc_eq : (M.compSub c).numVertices = 2 := by omega
            have hc := simpleMap_two_mul_numEdges_le_choose (M.compSub c) hSc
            rw [hVc_eq] at hc; omega
        have hsum_le := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcomp_bound c
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.mul_sum, hEsum, hVsum] at hsum_le
        change M.numEdges + M.numComps * 3 ≤ 2 * M.numVertices at hsum_le
        omega

/-- **Planar Subgraph Extraction on Any Vertex Subset `W` (`3 ≤ |W|`):**
Every subgraph `H ≤ M.toSimpleGraph` of a simple planar map `M` whose edges lie inside `W` obeys
`|E(H)| ≤ 3|W| - 6`, and if `H` is triangle-free, `|E(H)| ≤ 2|W| - 4`. -/
theorem planar_subgraph_edgeFinset_bounds_on {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {H : SimpleGraph M.Vertex} (hle : H ≤ M.toSimpleGraph)
    {W : Finset M.Vertex} (hW : ∀ u v : M.Vertex, H.Adj u v → u ∈ W ∧ v ∈ W)
    (hW3 : 3 ≤ W.card) :
    H.edgeFinset.card ≤ 3 * W.card - 6 ∧
    ((∀ a b c : M.Vertex, H.Adj a b → H.Adj b c → ¬ H.Adj a c) →
      H.edgeFinset.card ≤ 2 * W.card - 4) := by
  let S_del : Finset D := Finset.univ.filter fun d => ¬ H.Adj (M.vertOf d) (M.vertOf (M.α d))
  have hSα : ∀ d ∈ S_del, M.α d ∈ S_del := by
    intro d hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hadj => ?_⟩
    rw [M.α_invol] at hadj
    exact (Finset.mem_filter.mp hd).2 hadj.symm
  obtain ⟨M', hP', hVeq, hα'⟩ := CombMap.deleteEdgeSet_planar_submap S_del.card M S_del rfl hSα hP
  have hS' : M'.IsSimpleMap := by
    refine ⟨fun x h => hS.1 x.1 (by rw [← hα' x]; exact (hVeq x (M'.α x)).mp h),
      fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1 ((hVeq x y).mp h1) (by
        rw [← hα' x, ← hα' y]; exact (hVeq (M'.α x) (M'.α y)).mp h2))⟩
  have hactive : ∀ x : {d : D // d ∉ S_del}, H.Adj (M.vertOf x.1) (M.vertOf (M.α x.1)) := by
    intro x
    by_contra hnot
    exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hnot⟩)
  -- `M'.numVertices ≤ W.card` via the injective map `q ↦ M.vertOf rep.1 ∈ W`.
  have hV_le : M'.numVertices ≤ W.card := by
    let f : M'.Vertex → M.Vertex :=
      Quotient.lift (fun x : {d : D // d ∉ S_del} => M.vertOf x.1)
        (fun x y h => (hVeq x y).mp (orbitOf_eq_iff.mpr h))
    have hf_mem : ∀ q : M'.Vertex, f q ∈ W := fun q => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ q
      exact (hW _ _ (hactive x)).1
    have hf_inj : Function.Injective f := fun q₁ q₂ h => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ q₁
      obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ q₂
      exact (hVeq x y).mpr h
    calc M'.numVertices = (Finset.univ : Finset M'.Vertex).card := rfl
      _ ≤ W.card := Finset.card_le_card_of_injOn f (fun q _ => hf_mem q)
          (fun _ _ _ _ h => hf_inj h)
  -- `M'.numEdges = H.edgeFinset.card` via exact bijection between `M'.Edge` and `H.edgeFinset`.
  have hE_eq : M'.numEdges = H.edgeFinset.card := by
    unfold CombMap.numEdges numOrbits
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun e : M'.Edge =>
      (⟨Quotient.lift (fun x : {d : D // d ∉ S_del} => s(M.vertOf x.1, M.vertOf (M.α x.1)))
        (fun x y h => by
          obtain ⟨k, hk⟩ := h
          have hpow : ∀ m : ℤ, (M'.α ^ m) x = x ∨ (M'.α ^ m) x = M'.α x := by
            intro m
            induction m using Int.induction_on with
            | zero => exact Or.inl rfl
            | succ n ih =>
              rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
              rcases ih with h1 | h1
              · exact Or.inr (by rw [h1])
              · exact Or.inl (by rw [h1, M'.α_invol])
            | pred n ih =>
              rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
                Equiv.Perm.mul_apply, M'.α_inv]
              rcases ih with h1 | h1
              · exact Or.inr (by rw [h1])
              · exact Or.inl (by rw [h1, M'.α_invol])
          rcases hpow k with h1 | h1
          · have : y = x := hk.symm.trans h1; subst this; rfl
          · have : y = M'.α x := hk.symm.trans h1; subst this
            rw [hα' x, M.α_invol, Sym2.eq_swap]) e, by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M'.α e
        exact SimpleGraph.mem_edgeFinset.mpr (hactive x)⟩ :
        {e : Sym2 M.Vertex // e ∈ H.edgeFinset})) ⟨?_, ?_⟩
    · intro e₁ e₂ h
      obtain ⟨x₁, rfl⟩ := orbitOf_surjective M'.α e₁
      obtain ⟨x₂, rfl⟩ := orbitOf_surjective M'.α e₂
      have hval := congrArg Subtype.val h
      change s(M.vertOf x₁.1, M.vertOf (M.α x₁.1)) = s(M.vertOf x₂.1, M.vertOf (M.α x₂.1)) at hval
      rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hx : x₁ = x₂ := Subtype.ext (hS.2 x₁.1 x₂.1 h1 h2); rw [hx]
      · have hx : x₁ = M'.α x₂ := Subtype.ext (by
          rw [hα' x₂]; exact hS.2 x₁.1 (M.α x₂.1) h1 (by rwa [M.α_invol]))
        rw [hx]; exact orbitOf_eq_iff.mpr (sameCycle_apply M'.α x₂).symm
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v =>
        have huvH : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        obtain ⟨d, hu, hv⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (hle huvH)
        have hd_not : d ∉ S_del := fun h => (Finset.mem_filter.mp h).2 (by rw [hu, hv]; exact huvH)
        refine ⟨M'.edgeOf ⟨d, hd_not⟩, Subtype.ext ?_⟩
        change s(M.vertOf d, M.vertOf (M.α d)) = s(u, v)
        rw [hu, hv]
  have hsmall : M'.numVertices ≤ 2 → M'.numEdges ≤ 1 := fun hle2 => by
    have hc := simpleMap_two_mul_numEdges_le_choose M' hS'
    have hcases : M'.numVertices = 0 ∨ M'.numVertices = 1 ∨ M'.numVertices = 2 := by omega
    rcases hcases with heq | heq | heq <;> rw [heq] at hc <;> omega
  constructor
  · rw [← hE_eq]
    by_cases hV3' : 3 ≤ M'.numVertices
    · have hb := simple_planar_numEdges_le_three_sub_six M' hP' hS' hV3'; omega
    · have := hsmall (by omega); omega
  · intro htfH
    rw [← hE_eq]
    by_cases hV3' : 3 ≤ M'.numVertices
    · have htf' : ∀ x₁ x₂ x₃ : {d : D // d ∉ S_del},
          M'.vertOf (M'.α x₁) = M'.vertOf x₂ →
          M'.vertOf (M'.α x₂) = M'.vertOf x₃ →
          M'.vertOf (M'.α x₃) ≠ M'.vertOf x₁ := by
        intro x₁ x₂ x₃ h12 h23 h31
        have he12 : M.vertOf (M.α x₁.1) = M.vertOf x₂.1 := by
          rw [← hα' x₁]; exact (hVeq (M'.α x₁) x₂).mp h12
        have he23 : M.vertOf (M.α x₂.1) = M.vertOf x₃.1 := by
          rw [← hα' x₂]; exact (hVeq (M'.α x₂) x₃).mp h23
        have he31 : M.vertOf (M.α x₃.1) = M.vertOf x₁.1 := by
          rw [← hα' x₃]; exact (hVeq (M'.α x₃) x₁).mp h31
        have ha1 := hactive x₁; rw [he12] at ha1
        have ha2 := hactive x₂; rw [he23] at ha2
        have ha3 := hactive x₃; rw [he31] at ha3
        exact htfH _ _ _ ha1 ha2 ha3.symm
      have hb := simple_triangleFree_planar_numEdges_le_two_sub_four M' hP' hS' htf' hV3'
      omega
    · have := hsmall (by omega); omega

/-! ### Simple Toroidal (`genus ≤ 1`) Edge Bound (`E ≤ 3 * V`) -/

private lemma genus_deleteEdge_le {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) : (M.deleteEdge d₀).genus ≤ M.genus := by
  have h1 := M.euler_poincare_formula
  have h2 := (M.deleteEdge d₀).euler_poincare_formula
  rcases M.deleteEdge_genus_step d₀ with h | h <;> omega

private lemma genus_compSub_le {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (c : M.Comp) : (M.compSub c).genus ≤ M.genus := by
  have hsum := M.eulerChar_eq_sum_compSub
  have heul := M.euler_poincare_formula
  have hcomp_eul : ∀ c' : M.Comp, (M.compSub c').eulerChar = 2 - 2 * ((M.compSub c').genus : ℤ) := by
    intro c'
    have := (M.compSub c').euler_poincare_formula
    rw [M.compSub_numComps c'] at this
    simpa using this
  have hsum_g : ∑ c' : M.Comp, ((M.compSub c').genus : ℤ) = (M.genus : ℤ) := by
    have h1 : ∑ c' : M.Comp, (M.compSub c').eulerChar =
        ∑ c' : M.Comp, (2 - 2 * ((M.compSub c').genus : ℤ)) :=
      Finset.sum_congr rfl fun c' _ => hcomp_eul c'
    rw [← hsum, heul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at h1
    change 2 * (M.numComps : ℤ) - 2 * (M.genus : ℤ) =
      (M.numComps : ℤ) * 2 - 2 * ∑ c' : M.Comp, ((M.compSub c').genus : ℤ) at h1
    linarith
  have hle : ((M.compSub c).genus : ℤ) ≤ ∑ c' : M.Comp, ((M.compSub c').genus : ℤ) :=
    Finset.single_le_sum (fun c' _ => Int.natCast_nonneg _) (Finset.mem_univ c)
  omega

/-- **Universal Simple Toroidal (`genus ≤ 1`) Edge Bound (`E ≤ 3V`):**
Every finite simple combinatorial map of orientable genus `≤ 1` (connected or disconnected) obeys
`M.numEdges ≤ 3 * M.numVertices`. -/
theorem simple_toroidal_numEdges_le_three_mul.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.genus ≤ 1 → M.IsSimpleMap → M.numEdges ≤ 3 * M.numVertices := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.genus ≤ 1 → M.IsSimpleMap → M.numEdges ≤ 3 * M.numVertices from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hg hS
    by_cases hE : IsEmpty D
    · have h0 : M.numEdges = 0 := by
        have := M.two_mul_numEdges_eq_card
        have hc : Fintype.card D = 0 := Fintype.card_eq_zero; omega
      omega
    · rw [not_isEmpty_iff] at hE
      by_cases hconn : M.numComps = 1
      · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
        · have hb := M.edge_bound_of_face_deg_ge (g := 3) (M.simple_faceDeg_ge_three hS hmin)
          rw [hconn] at hb
          omega
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := σ_fix_of_deg_le_one (by omega) hd₀
          have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            have := M.deleteEdge_card d₀; omega
          have hih := ih _ hcard_lt (M.deleteEdge d₀) rfl
            ((genus_deleteEdge_le M d₀).trans hg) (M.isSimpleMap_deleteEdge hS d₀)
          have hE' : (M.deleteEdge d₀).numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
          have hVdrop := deleteEdge_vdrop_of_deg_le_one hσ0
          omega
      · have hpos_c : 1 ≤ M.numComps := by
          obtain ⟨d₀⟩ := hE; exact Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
        have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        rw [← hEsum, ← hVsum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        have hother : ∃ c' : M.Comp, c' ≠ c := by
          by_contra hall; push Not at hall
          have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
            ⟨fun a b => (hall a).trans (hall b).symm⟩
          omega
        obtain ⟨c', hc'ne⟩ := hother
        obtain ⟨d', hd'⟩ := M.compOf_surjective c'
        have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
            (b := d') fun ⟨x, hx⟩ =>
              hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
        exact ih _ hlt (M.compSub c) rfl ((genus_compSub_le M c).trans hg) (M.isSimpleMap_compSub hS c)

/-! ### Self-Contained Mader's Theorem (1968): `K5MinorFree G → |E(G)| ≤ 3|V| - 6` -/

private lemma connected_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce (({x} : Finset V) : Set V)).Connected := by
  have : Nonempty {z : V // z ∈ (({x} : Finset V) : Set V)} := ⟨⟨x, by simp⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hu' : u = x := by simpa using hu
  have hv' : v = x := by simpa using hv
  have heq : (⟨u, hu⟩ : {z : V // z ∈ (({x} : Finset V) : Set V)}) = ⟨v, hv⟩ :=
    Subtype.ext (hu'.trans hv'.symm)
  rw [heq]

private lemma hasK5Minor_of_clique5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} (hQ5 : Q.card = 5)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) :
    HasK5Minor G := by
  let e : Fin 5 ≃ {v : V // v ∈ Q} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ5])).symm
  refine ⟨fun i => {(e i).1}, fun _ => Finset.singleton_nonempty _, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_singleton]
    exact fun heq => hij (e.injective (Subtype.ext heq))
  · intro i
    exact connected_singleton G (e i).1
  · intro i j hij
    refine ⟨(e i).1, Finset.mem_singleton_self _, (e j).1, Finset.mem_singleton_self _,
      hclique (e i).1 (e i).2 (e j).1 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))⟩

private lemma exists_subgraph_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (hm : m ≤ G.edgeFinset.card) :
    ∃ G₀ : SimpleGraph V, G₀ ≤ G ∧ G₀.edgeFinset.card = m := by
  induction hd : G.edgeFinset.card - m generalizing G with
  | zero => exact ⟨G, le_rfl, by omega⟩
  | succ d ih =>
    have hpos : 0 < G.edgeFinset.card := by omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
    let G' : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ s(u, v) ≠ e₀
        symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun v ⟨h1, _⟩ => G.loopless.irrefl v h1⟩ }
    have hG'le : G' ≤ G := fun _ _ h => h.1
    have hG'edges : G'.edgeFinset = G.edgeFinset.erase e₀ := by
      ext e; induction e using Sym2.ind with | h u v => simp [G', SimpleGraph.mem_edgeFinset, and_comm]
    have hG'card : G'.edgeFinset.card = G.edgeFinset.card - 1 := by
      rw [hG'edges, Finset.card_erase_of_mem he₀]
    obtain ⟨G₀, h0le, h0c⟩ := ih G'
      (by convert (show m ≤ G'.edgeFinset.card by rw [hG'card]; omega))
      (by convert (show G'.edgeFinset.card - m = d by rw [hG'card]; omega))
    exact ⟨G₀, h0le.trans hG'le, h0c⟩

private lemma sym2_map_val_pmap_mk {V : Type*} {p : V → Prop} {e : Sym2 V} (he : ∀ v ∈ e, p v) :
    Sym2.map Subtype.val (e.pmap Subtype.mk he) = e := by
  induction e using Sym2.ind with | h a b => rfl

private lemma innerEdges_card_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
      (G.induce (S : Set V)).edgeFinset.card := by
  refine Finset.card_bij
    (fun e he => e.pmap Subtype.mk (fun v hv => (Finset.mem_filter.mp he).2 v hv)) ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, _⟩
    induction e using Sym2.ind with
    | h u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      exact SimpleGraph.mem_edgeFinset.mpr huv
  · intro e₁ he₁ e₂ he₂ heq
    have hmap := congrArg (Sym2.map Subtype.val) heq
    rwa [sym2_map_val_pmap_mk, sym2_map_val_pmap_mk] at hmap
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      have hadj : G.Adj u.1 v.1 := SimpleGraph.mem_edgeFinset.mp he
      refine ⟨s(u.1, v.1), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun x hx => by
        rcases Sym2.mem_iff.mp hx with rfl | rfl; exact u.2; exact v.2⟩, rfl⟩

private lemma connected_insert_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Finset V} {s : V}
    (hK : (G.induce (K : Set V)).Connected)
    (hadj : ∃ w ∈ K, G.Adj s w) :
    (G.induce ((insert s K : Finset V) : Set V)).Connected := by
  have : Nonempty {x : V // x ∈ (insert s K : Finset V)} := ⟨⟨s, Finset.mem_insert_self s K⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  obtain ⟨w₀, hw₀K, hsw₀⟩ := hadj
  let inc : G.induce (K : Set V) →g G.induce ((insert s K : Finset V) : Set V) :=
    ⟨fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩, fun h => h⟩
  have hto_w0 : ∀ x : V, ∀ hx : x ∈ (insert s K : Finset V),
      (G.induce ((insert s K : Finset V) : Set V)).Reachable ⟨x, hx⟩
        ⟨w₀, Finset.mem_insert_of_mem hw₀K⟩ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxK
    · exact SimpleGraph.Adj.reachable hsw₀
    · exact (hK.preconnected ⟨x, hxK⟩ ⟨w₀, hw₀K⟩).map inc
  exact (hto_w0 u hu).trans (hto_w0 v hv).symm

private lemma induce_component_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) {o : V} (ho : o ∈ W) :
    let K : Finset V := W.filter fun w =>
      ∃ hw : w ∈ W, (G.induce (W : Set V)).Reachable ⟨o, ho⟩ ⟨w, hw⟩
    (G.induce (K : Set V)).Connected := by
  intro K
  have hoK : o ∈ K := Finset.mem_filter.mpr ⟨ho, ho, SimpleGraph.Reachable.refl _⟩
  have : Nonempty {x : V // x ∈ K} := ⟨⟨o, hoK⟩⟩
  have hwalk_in : ∀ (x y : {z : V // z ∈ W}),
      (G.induce (W : Set V)).Walk x y →
      y = ⟨o, ho⟩ →
      ∀ hxK : x.1 ∈ K, (G.induce (K : Set V)).Reachable ⟨x.1, hxK⟩ ⟨o, hoK⟩ := by
    intro x y p
    induction p with
    | @nil a =>
      intro hy haK
      have ha_eq : (⟨a.1, haK⟩ : {z : V // z ∈ K}) = ⟨o, hoK⟩ :=
        Subtype.ext (congrArg (fun z : {z : V // z ∈ W} => z.1) hy)
      rw [ha_eq]
    | @cons a b c hab q ih =>
      intro hc haK
      subst hc
      have hbK : b.1 ∈ K := Finset.mem_filter.mpr ⟨b.2, b.2, ⟨q.reverse⟩⟩
      have habK : (G.induce (K : Set V)).Adj ⟨a.1, haK⟩ ⟨b.1, hbK⟩ := hab
      exact (SimpleGraph.Adj.reachable habK).trans (ih rfl hbK)
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have huW : u ∈ W := (Finset.mem_filter.mp hu).1
  have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
  obtain ⟨pu⟩ := (Finset.mem_filter.mp hu).2.2.symm
  obtain ⟨pv⟩ := (Finset.mem_filter.mp hv).2.2.symm
  exact (hwalk_in ⟨u, huW⟩ ⟨o, ho⟩ pu rfl hu).trans (hwalk_in ⟨v, hvW⟩ ⟨o, ho⟩ pv rfl hv).symm

private lemma k5_minor_of_five_branches {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B₀ B₁ B₂ B₃ B₄ : Finset V)
    (hne0 : B₀.Nonempty) (hne1 : B₁.Nonempty) (hne2 : B₂.Nonempty) (hne3 : B₃.Nonempty) (hne4 : B₄.Nonempty)
    (hd01 : Disjoint B₀ B₁) (hd02 : Disjoint B₀ B₂) (hd03 : Disjoint B₀ B₃) (hd04 : Disjoint B₀ B₄)
    (hd12 : Disjoint B₁ B₂) (hd13 : Disjoint B₁ B₃) (hd14 : Disjoint B₁ B₄)
    (hd23 : Disjoint B₂ B₃) (hd24 : Disjoint B₂ B₄) (hd34 : Disjoint B₃ B₄)
    (hc0 : (G.induce (B₀ : Set V)).Connected) (hc1 : (G.induce (B₁ : Set V)).Connected)
    (hc2 : (G.induce (B₂ : Set V)).Connected) (hc3 : (G.induce (B₃ : Set V)).Connected)
    (hc4 : (G.induce (B₄ : Set V)).Connected)
    (ha01 : ∃ x ∈ B₀, ∃ y ∈ B₁, G.Adj x y) (ha02 : ∃ x ∈ B₀, ∃ y ∈ B₂, G.Adj x y)
    (ha03 : ∃ x ∈ B₀, ∃ y ∈ B₃, G.Adj x y) (ha04 : ∃ x ∈ B₀, ∃ y ∈ B₄, G.Adj x y)
    (ha12 : ∃ x ∈ B₁, ∃ y ∈ B₂, G.Adj x y) (ha13 : ∃ x ∈ B₁, ∃ y ∈ B₃, G.Adj x y)
    (ha14 : ∃ x ∈ B₁, ∃ y ∈ B₄, G.Adj x y) (ha23 : ∃ x ∈ B₂, ∃ y ∈ B₃, G.Adj x y)
    (ha24 : ∃ x ∈ B₂, ∃ y ∈ B₄, G.Adj x y) (ha34 : ∃ x ∈ B₃, ∃ y ∈ B₄, G.Adj x y) :
    HasK5Minor G := by
  let br : Fin 5 → Finset V := ![B₀, B₁, B₂, B₃, B₄]
  have hsym : ∀ {A B : Finset V}, (∃ x ∈ A, ∃ y ∈ B, G.Adj x y) → (∃ x ∈ B, ∃ y ∈ A, G.Adj x y) :=
    fun ⟨x, hx, y, hy, hxy⟩ => ⟨y, hy, x, hx, hxy.symm⟩
  refine ⟨br, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hd01
    · exact hd02
    · exact hd03
    · exact hd04
    · exact hd01.symm
    · exact False.elim (hij rfl)
    · exact hd12
    · exact hd13
    · exact hd14
    · exact hd02.symm
    · exact hd12.symm
    · exact False.elim (hij rfl)
    · exact hd23
    · exact hd24
    · exact hd03.symm
    · exact hd13.symm
    · exact hd23.symm
    · exact False.elim (hij rfl)
    · exact hd34
    · exact hd04.symm
    · exact hd14.symm
    · exact hd24.symm
    · exact hd34.symm
    · exact False.elim (hij rfl)
  · intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact ha01
    · exact ha02
    · exact ha03
    · exact ha04
    · exact hsym ha01
    · exact False.elim (hij rfl)
    · exact ha12
    · exact ha13
    · exact ha14
    · exact hsym ha02
    · exact hsym ha12
    · exact False.elim (hij rfl)
    · exact ha23
    · exact ha24
    · exact hsym ha03
    · exact hsym ha13
    · exact hsym ha23
    · exact False.elim (hij rfl)
    · exact ha34
    · exact hsym ha04
    · exact hsym ha14
    · exact hsym ha24
    · exact hsym ha34
    · exact False.elim (hij rfl)

private lemma k5_mader_deg5_contradiction {n : ℕ} (G₀ : SimpleGraph (Fin n))
    (hfree₀ : K5MinorFree G₀)
    (hcomm3 : ∀ u v : Fin n, G₀.Adj u v → 3 ≤ (G₀.neighborFinset u ∩ G₀.neighborFinset v).card)
    (hno_cut3 : ∀ S A B : Finset (Fin n),
      S.card = 3 → A.Nonempty → B.Nonempty →
      Disjoint S A → Disjoint S B → Disjoint A B →
      S ∪ A ∪ B = Finset.univ → ∃ a ∈ A, ∃ b ∈ B, G₀.Adj a b)
    {v : Fin n} (hv5 : G₀.degree v = 5) : False := by
  let N := G₀.neighborFinset v
  have hN5 : N.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv5
  have hv_notN : v ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  have hnon_le1 : ∀ u ∈ N, ((N.erase u).filter fun w => ¬ G₀.Adj u w).card ≤ 1 := by
    intro u hu
    have hc3 := hcomm3 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
    have hsub : N ∩ G₀.neighborFinset u ⊆ (N.erase u).filter (G₀.Adj u) := fun w hw => by
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwu⟩
      have huw : G₀.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwu
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(G₀.ne_of_adj huw).symm, hwN⟩, huw⟩
    have hpos3 := hc3.trans (Finset.card_le_card hsub)
    have hsum : ((N.erase u).filter (G₀.Adj u)).card +
        ((N.erase u).filter fun w => ¬ G₀.Adj u w).card = (N.erase u).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [Finset.card_erase_of_mem hu, hN5] at hsum; omega
  have hno_clique4 : ∀ Q : Finset (Fin n), Q ⊆ N → Q.card = 4 →
      ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬ G₀.Adj x y := by
    intro Q hQN hQ4; by_contra hall; push Not at hall
    have hv_notQ : v ∉ Q := fun h => hv_notN (hQN h)
    refine hfree₀ (hasK5Minor_of_clique5 (Q := insert v Q)
      (by rw [Finset.card_insert_of_notMem hv_notQ, hQ4]) fun x hx y hy hxy => ?_)
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · rcases Finset.mem_insert.mp hy with rfl | hyQ
      · exact False.elim (hxy rfl)
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (hQN hyQ)
    · rcases Finset.mem_insert.mp hy with rfl | hyQ
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (hQN hxQ)).symm
      · exact hall x hxQ y hyQ hxy
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  obtain ⟨a, haQ, b, hbQ, hab_ne, hnab⟩ :=
    hno_clique4 (N.erase w₀) (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hw₀, hN5])
  have haN : a ∈ N := (Finset.mem_erase.mp haQ).2
  have hbN : b ∈ N := (Finset.mem_erase.mp hbQ).2
  have ha_adj : ∀ w ∈ N, w ≠ a → w ≠ b → G₀.Adj a w := by
    intro w hw hwa hwb; by_contra hnaw
    have hsub : ({b, w} : Finset (Fin n)) ⊆ (N.erase a).filter fun t => ¬ G₀.Adj a t := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab_ne.symm, hbN⟩, hnab⟩
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwa, hw⟩, hnaw⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hwb.symm] at h2
    have := hnon_le1 a haN; omega
  have hb_adj : ∀ w ∈ N, w ≠ a → w ≠ b → G₀.Adj b w := by
    intro w hw hwa hwb; by_contra hnbw
    have hsub : ({a, w} : Finset (Fin n)) ⊆ (N.erase b).filter fun t => ¬ G₀.Adj b t := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab_ne, haN⟩, fun h => hnab h.symm⟩
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwb, hw⟩, hnbw⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hwa.symm] at h2
    have := hnon_le1 b hbN; omega
  obtain ⟨c, hcEa, d, hdEa, hcd_ne, hncd⟩ :=
    hno_clique4 (N.erase a) (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem haN, hN5])
  have hcN : c ∈ N := (Finset.mem_erase.mp hcEa).2
  have hca : c ≠ a := (Finset.mem_erase.mp hcEa).1
  have hdN : d ∈ N := (Finset.mem_erase.mp hdEa).2
  have hda : d ≠ a := (Finset.mem_erase.mp hdEa).1
  have hcb : c ≠ b := fun h => hncd (h ▸ hb_adj d hdN hda (h ▸ hcd_ne.symm))
  have hrem_pos : 0 < (N \ {a, b, c, d}).card := by
    have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact haN; exact hbN; exact hcN; exact hdN
    rw [Finset.card_sdiff_of_subset hsub, hN5]
    have h4 : ({a, b, c, d} : Finset (Fin n)).card ≤ 4 := by
      calc ({a, b, c, d} : Finset (Fin n)).card
          ≤ ({b, c, d} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, d} : Finset (Fin n)).card + 1 + 1 := by linarith [Finset.card_insert_le b {c, d}]
        _ ≤ ({d} : Finset (Fin n)).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le c {d}]
        _ = 4 := by simp
    omega
  obtain ⟨e₀, he₀_mem⟩ := Finset.card_pos.mp hrem_pos
  rcases Finset.mem_sdiff.mp he₀_mem with ⟨he₀N, he₀_not⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he₀_not
  obtain ⟨he₀a, he₀b, he₀c, he₀d⟩ := he₀_not
  have hve₀ : G₀.Adj v e₀ := (SimpleGraph.mem_neighborFinset _ _ _).mp he₀N
  have hvc : G₀.Adj v c := (SimpleGraph.mem_neighborFinset _ _ _).mp hcN
  have hvb : G₀.Adj v b := (SimpleGraph.mem_neighborFinset _ _ _).mp hbN
  have hva : G₀.Adj v a := (SimpleGraph.mem_neighborFinset _ _ _).mp haN
  have hae₀ : G₀.Adj a e₀ := ha_adj e₀ he₀N he₀a he₀b
  have hac : G₀.Adj a c := ha_adj c hcN hca hcb
  have hbe₀ : G₀.Adj b e₀ := hb_adj e₀ he₀N he₀a he₀b
  have hbc : G₀.Adj b c := hb_adj c hcN hca hcb
  have hce₀ : G₀.Adj c e₀ := by
    by_contra hnce₀
    have hsub : ({d, e₀} : Finset (Fin n)) ⊆ (N.erase c).filter fun t => ¬ G₀.Adj c t := by
      intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hcd_ne.symm, hdN⟩, hncd⟩
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he₀c, he₀N⟩, hnce₀⟩
    have h2 := Finset.card_le_card hsub; rw [Finset.card_pair (Ne.symm he₀d)] at h2
    have := hnon_le1 c hcN; omega
  let forb : Finset (Fin n) := {v, e₀, c, b}
  let W := Finset.univ \ forb
  have hva_ne : v ≠ a := G₀.ne_of_adj hva
  have hve₀_ne : v ≠ e₀ := G₀.ne_of_adj hve₀
  have hvc_ne : v ≠ c := G₀.ne_of_adj hvc
  have hvb_ne : v ≠ b := G₀.ne_of_adj hvb
  have haW : a ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by
    simp [forb, hva_ne.symm, Ne.symm he₀a, hca.symm, hab_ne]⟩
  let A₀ : Finset (Fin n) := W.filter fun w =>
    ∃ hw : w ∈ W, (G₀.induce (W : Set (Fin n))).Reachable ⟨a, haW⟩ ⟨w, hw⟩
  have haA₀ : a ∈ A₀ := Finset.mem_filter.mpr ⟨haW, haW, SimpleGraph.Reachable.refl _⟩
  have hA₀_sub : A₀ ⊆ W := Finset.filter_subset _ _
  have hA₀_conn : (G₀.induce (A₀ : Set (Fin n))).Connected := induce_component_connected G₀ W haW
  have hex_b : ∃ x ∈ A₀, G₀.Adj x b := by
    by_contra hnob; push Not at hnob
    let S₃ : Finset (Fin n) := {v, e₀, c}
    have hS₃_card : S₃.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hve₀_ne, hvc_ne]), Finset.card_pair he₀c]
    let B₃ := Finset.univ \ (S₃ ∪ A₀)
    have hb_notS₃ : b ∉ S₃ := by simp [S₃, hvb_ne.symm, Ne.symm he₀b, hcb.symm]
    have hb_notA₀ : b ∉ A₀ := fun h => (Finset.mem_sdiff.mp (hA₀_sub h)).2 (by simp [forb])
    have hB₃_ne : B₃.Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hb_notS₃, hb_notA₀]⟩⟩
    have hdisj_SA : Disjoint S₃ A₀ := Finset.disjoint_left.mpr fun x hxS hxA => by
      have hxF : x ∈ forb := by
        simp only [S₃, forb, Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
        rcases hxS with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      exact (Finset.mem_sdiff.mp (hA₀_sub hxA)).2 hxF
    have hdisj_SB : Disjoint S₃ B₃ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hx1)
    have hdisj_AB : Disjoint A₀ B₃ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ hx1)
    have hpart3 : S₃ ∪ A₀ ∪ B₃ = Finset.univ := by
      ext x
      simp only [B₃, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hx : x ∈ S₃ ∪ A₀
      · exact Or.inl (Finset.mem_union.mp hx)
      · exact Or.inr (fun h => hx (Finset.mem_union.mpr h))
    obtain ⟨x, hxA₀, y, hyB₃, hxy⟩ :=
      hno_cut3 S₃ A₀ B₃ hS₃_card ⟨a, haA₀⟩ hB₃_ne hdisj_SA hdisj_SB hdisj_AB hpart3
    have hy_not : y ∉ S₃ ∪ A₀ := (Finset.mem_sdiff.mp hyB₃).2
    by_cases hyb : y = b
    · subst hyb; exact hnob x hxA₀ hxy
    · have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyf => by
        simp only [forb, Finset.mem_insert, Finset.mem_singleton] at hyf
        rcases hyf with rfl | rfl | rfl | rfl
        · exact hy_not (Finset.mem_union_left _ (by simp [S₃]))
        · exact hy_not (Finset.mem_union_left _ (by simp [S₃]))
        · exact hy_not (Finset.mem_union_left _ (by simp [S₃]))
        · exact hyb rfl⟩
      apply hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyW, hyW, ?_⟩))
      exact (Finset.mem_filter.mp hxA₀).2.2.trans (SimpleGraph.Adj.reachable hxy)
  obtain ⟨xb, hxbA₀, hxb_adj⟩ := hex_b
  have hnot_A₀ : ∀ z ∈ forb, z ∉ A₀ := fun z hz hzA => (Finset.mem_sdiff.mp (hA₀_sub hzA)).2 hz
  have hv_nA : v ∉ A₀ := hnot_A₀ v (by simp [forb])
  have he₀_nA : e₀ ∉ A₀ := hnot_A₀ e₀ (by simp [forb])
  have hc_nA : c ∉ A₀ := hnot_A₀ c (by simp [forb])
  have hb_nA : b ∉ A₀ := hnot_A₀ b (by simp [forb])
  exact hfree₀ (k5_minor_of_five_branches G₀ {v} {e₀} {c} {b} A₀
    (Finset.singleton_nonempty v) (Finset.singleton_nonempty e₀)
    (Finset.singleton_nonempty c) (Finset.singleton_nonempty b) ⟨a, haA₀⟩
    (Finset.disjoint_singleton.mpr hve₀_ne) (Finset.disjoint_singleton.mpr hvc_ne)
    (Finset.disjoint_singleton.mpr hvb_ne) (Finset.disjoint_singleton_left.mpr hv_nA)
    (Finset.disjoint_singleton.mpr he₀c) (Finset.disjoint_singleton.mpr he₀b)
    (Finset.disjoint_singleton_left.mpr he₀_nA) (Finset.disjoint_singleton.mpr hcb)
    (Finset.disjoint_singleton_left.mpr hc_nA) (Finset.disjoint_singleton_left.mpr hb_nA)
    (connected_singleton G₀ v) (connected_singleton G₀ e₀)
    (connected_singleton G₀ c) (connected_singleton G₀ b) hA₀_conn
    ⟨v, Finset.mem_singleton_self _, e₀, Finset.mem_singleton_self _, hve₀⟩
    ⟨v, Finset.mem_singleton_self _, c, Finset.mem_singleton_self _, hvc⟩
    ⟨v, Finset.mem_singleton_self _, b, Finset.mem_singleton_self _, hvb⟩
    ⟨v, Finset.mem_singleton_self _, a, haA₀, hva⟩
    ⟨e₀, Finset.mem_singleton_self _, c, Finset.mem_singleton_self _, hce₀.symm⟩
    ⟨e₀, Finset.mem_singleton_self _, b, Finset.mem_singleton_self _, hbe₀.symm⟩
    ⟨e₀, Finset.mem_singleton_self _, a, haA₀, hae₀.symm⟩
    ⟨c, Finset.mem_singleton_self _, b, Finset.mem_singleton_self _, hbc.symm⟩
    ⟨c, Finset.mem_singleton_self _, a, haA₀, hac.symm⟩
    ⟨b, Finset.mem_singleton_self _, xb, hxbA₀, hxb_adj.symm⟩)

private lemma k5MinorFree_edgeFinset_card_le_fin :
    ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      K5MinorFree G → G.edgeFinset.card ≤ 3 * n - 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn3 G hfree
    by_contra hgt
    push Not at hgt
    obtain ⟨G₀, hG₀le, hG₀card⟩ := exists_subgraph_card_eq G (by omega : 3 * n - 5 ≤ G.edgeFinset.card)
    have hfree₀ : K5MinorFree G₀ := fun hm => hfree (hasMinor_of_le hG₀le hm)
    clear G hfree hgt hG₀le
    have hn6 : 6 ≤ n := by
      have hmax : 2 * G₀.edgeFinset.card ≤ n * (n - 1) := by
        have hhs := G₀.sum_degrees_eq_twice_card_edges
        have hd : ∀ v : Fin n, G₀.degree v ≤ n - 1 := fun v => by
          have hsub : G₀.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
            Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm,
              Finset.mem_univ w⟩
          have hc := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, Fintype.card_fin] at hc; exact hc
        calc 2 * G₀.edgeFinset.card = ∑ v : Fin n, G₀.degree v := hhs.symm
          _ ≤ ∑ _v : Fin n, (n - 1) := Finset.sum_le_sum fun v _ => hd v
          _ = n * (n - 1) := by simp
      by_contra hlt6
      have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hcases with rfl | rfl | rfl
      · omega
      · omega
      · have hall_deg : ∀ v : Fin 5, G₀.degree v = 4 := by
          have hsum : ∑ v : Fin 5, G₀.degree v = 20 := by
            rw [G₀.sum_degrees_eq_twice_card_edges, hG₀card]
          have hle4 : ∀ v : Fin 5, G₀.degree v ≤ 4 := fun v => by
            have hsub : G₀.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
              Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm,
                Finset.mem_univ w⟩
            have hc := Finset.card_le_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, Fintype.card_fin] at hc; exact hc
          by_contra hnot; push Not at hnot; obtain ⟨v₀, hv₀⟩ := hnot
          have hstrict : ∑ v : Fin 5, G₀.degree v < ∑ _v : Fin 5, 4 :=
            Finset.sum_lt_sum (fun v _ => hle4 v) ⟨v₀, Finset.mem_univ v₀, lt_of_le_of_ne (hle4 v₀) hv₀⟩
          simp at hstrict; omega
        have hclique : ∀ u ∈ (Finset.univ : Finset (Fin 5)),
            ∀ v ∈ (Finset.univ : Finset (Fin 5)), u ≠ v → G₀.Adj u v := by
          intro u _ v _ huv
          have hsub : G₀.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
            Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm,
              Finset.mem_univ w⟩
          have hEq := Finset.eq_of_subset_of_card_le hsub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hall_deg u,
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin])
          have hv_mem : v ∈ G₀.neighborFinset u := by
            rw [hEq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp hv_mem
        exact hfree₀ (hasK5Minor_of_clique5 (by simp) hclique)
    have hIH_any : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
        3 ≤ Fintype.card W → Fintype.card W < n → K5MinorFree H →
        H.edgeFinset.card ≤ 3 * Fintype.card W - 6 := by
      intro W _ _ H hW3 hWn hHfree
      let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
      let H' : SimpleGraph (Fin (Fintype.card W)) :=
        { Adj := fun i j => H.Adj (e i) (e j)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun i h => H.loopless.irrefl (e i) h⟩ }
      let iso : H' ≃g H := ⟨e, fun {_ _} => Iff.rfl⟩
      have hH'free : K5MinorFree H' := fun hm => hHfree (hasMinor_of_iso iso hm)
      have hbound := ih (Fintype.card W) hWn hW3 H' hH'free
      have heq_card : H.edgeFinset.card = H'.edgeFinset.card := by
        refine Finset.card_bij (fun ed _ => ed.map e.symm) ?_
          (fun _ _ _ _ h => Sym2.map.injective e.symm.injective h) ?_
        · intro ed hed
          induction ed using Sym2.ind with
          | h a b => exact SimpleGraph.mem_edgeFinset.mpr (by simpa [H'] using SimpleGraph.mem_edgeFinset.mp hed)
        · intro ed hed
          induction ed using Sym2.ind with
          | h i j =>
            have hij : H.Adj (e i) (e j) := SimpleGraph.mem_edgeFinset.mp hed
            exact ⟨s(e i, e j), SimpleGraph.mem_edgeFinset.mpr hij, by simp⟩
      omega
    have hind_bound : ∀ S : Finset (Fin n), 3 ≤ S.card → S.card < n →
        (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card ≤ 3 * S.card - 6 := by
      intro S hS3 hSn
      have heqS : (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
          (G₀.induce (S : Set (Fin n))).edgeFinset.card := by
        convert innerEdges_card_eq_induce G₀ S
      rw [heqS]
      have hfreeS : K5MinorFree (G₀.induce (S : Set (Fin n))) :=
        fun hm => hfree₀ (hasMinor_trans (hasMinor_induce G₀ S) hm)
      have hc : Fintype.card ↥(S : Set (Fin n)) = S.card := by simp
      have hb := hIH_any (G₀.induce (S : Set (Fin n))) (by omega) (by omega) hfreeS
      rw [hc] at hb
      convert hb
    have hdeg4 : ∀ v : Fin n, 4 ≤ G₀.degree v := by
      intro v; by_contra hlt
      let S : Finset (Fin n) := Finset.univ.erase v
      have hSc : S.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hpart : G₀.edgeFinset ⊆ (G₀.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S) ∪
          (G₀.neighborFinset v).image (fun w => s(v, w)) := by
        intro e he
        by_cases hve : v ∈ e
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
          induction e using Sym2.ind with
          | h a b =>
            have hab : G₀.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab, rfl⟩
            · exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm, Sym2.eq_swap⟩
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun x hx =>
            Finset.mem_erase.mpr ⟨fun hxv => hve (hxv ▸ hx), Finset.mem_univ x⟩⟩)
      have hcard := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
      have himg : ((G₀.neighborFinset v).image (fun w => s(v, w))).card ≤ G₀.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_image_le
      have hb := hind_bound S (by omega) (by omega)
      omega
    have hcomm3 : ∀ u v : Fin n, G₀.Adj u v →
        3 ≤ (G₀.neighborFinset u ∩ G₀.neighborFinset v).card := by
      intro u v huv; by_contra hlt
      have huv_ne : u ≠ v := G₀.ne_of_adj huv
      let V' := {w : Fin n // w ≠ v}
      let u' : V' := ⟨u, huv_ne⟩
      let G' : SimpleGraph V' :=
        { Adj := fun a b => a ≠ b ∧
            (G₀.Adj a.1 b.1 ∨ (a = u' ∧ G₀.Adj v b.1) ∨ (b = u' ∧ G₀.Adj v a.1))
          symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
            rcases h with h1 | h1 | h1; exact Or.inl h1.symm; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h1)⟩⟩
          loopless := ⟨fun _ h => h.1 rfl⟩ }
      have hminor : HasMinor G₀ G' := by
        let br : V' → Finset (Fin n) := fun w => if w = u' then {u, v} else {w.1}
        refine ⟨br, ?_, ?_, ?_, ?_⟩
        · intro w; dsimp only [br]; split_ifs <;> simp
        · intro a b hab; dsimp only [br]
          by_cases ha : a = u'
          · have hb : b ≠ u' := fun h => hab (ha.trans h.symm)
            simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_right, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨fun h => hb (Subtype.ext h), b.2⟩
          · by_cases hb : b = u'
            · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_insert,
                Finset.mem_singleton, not_or]
              exact ⟨fun h => ha (Subtype.ext h), a.2⟩
            · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton]
              exact fun h => hab (Subtype.ext h)
        · intro w
          by_cases hw : w = u'
          · have hbr : br w = {u, v} := by simp [br, hw]
            rw [hbr]
            exact connected_insert_of_adj (connected_singleton G₀ v) ⟨v, Finset.mem_singleton_self v, huv⟩
          · have hbr : br w = {w.1} := by simp [br, hw]
            rw [hbr]
            exact connected_singleton G₀ w.1
        · intro a b ⟨_, hadj⟩
          rcases hadj with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
          · exact ⟨a.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'],
              b.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'], h1⟩
          · exact ⟨v, by simp [br], b.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'], h1⟩
          · exact ⟨a.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'], v, by simp [br], h1.symm⟩
      have hfree' : K5MinorFree G' := fun hm => hfree₀ (hasMinor_trans hminor hm)
      have hV'card : Fintype.card V' = n - 1 := by
        have hn1 : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
        have h1 : Fintype.card V' + 1 = Fintype.card (Fin n) := by
          simpa [V', Fintype.card_subtype_compl] using (Nat.sub_add_cancel hn1)
        rw [Fintype.card_fin] at h1; omega
      have hb' := hIH_any G' (by omega) (by omega) hfree'
      rw [hV'card] at hb'
      let E₁ : Finset (Sym2 V') :=
        (G₀.edgeFinset.filter fun e => v ∉ e).attach.image fun ⟨e, he⟩ =>
          e.pmap Subtype.mk (fun x hx hxv => (Finset.mem_filter.mp he).2 (hxv ▸ hx))
      let newN : Finset (Fin n) := ((G₀.neighborFinset v).erase u) \ (G₀.neighborFinset u)
      let E₂ : Finset (Sym2 V') :=
        newN.attach.image fun ⟨w, hw⟩ =>
          s(u', ⟨w, (G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2)).symm⟩)
      have hE₁_sub : E₁ ⊆ G'.edgeFinset := by
        intro e' he'; rcases Finset.mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heG, _⟩
        induction e using Sym2.ind with
        | h a b =>
          have hab : G₀.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
          exact SimpleGraph.mem_edgeFinset.mpr ⟨fun h => G₀.ne_of_adj hab (congrArg Subtype.val h), Or.inl hab⟩
      have hE₂_sub : E₂ ⊆ G'.edgeFinset := by
        intro e' he'; rcases Finset.mem_image.mp he' with ⟨⟨w, hw⟩, _, rfl⟩
        have hw2 := Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1
        have hvw : G₀.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2.2
        exact SimpleGraph.mem_edgeFinset.mpr ⟨fun h => hw2.1 (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hvw⟩)⟩
      have hdisj : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]; intro e' he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨⟨e, he⟩, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨⟨w, hw⟩, _, heq⟩
        have hnuw : ¬ G₀.Adj u w := by simpa [SimpleGraph.mem_neighborFinset] using (Finset.mem_sdiff.mp hw).2
        have hmap := congrArg (Sym2.map Subtype.val) heq
        rw [sym2_map_val_pmap_mk] at hmap
        have hr : Sym2.map Subtype.val
            (s(u', ⟨w, (G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
              (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2)).symm⟩) : Sym2 V') = s(u, w) := rfl
        rw [hr] at hmap
        have heG : e ∈ G₀.edgeFinset := (Finset.mem_filter.mp he).1
        rw [← hmap] at heG; exact hnuw (SimpleGraph.mem_edgeFinset.mp heG)
      have hE₁_card : E₁.card = (G₀.edgeFinset.filter fun e => v ∉ e).card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq; apply Subtype.ext
        have hmap := congrArg (Sym2.map Subtype.val) heq
        rwa [sym2_map_val_pmap_mk, sym2_map_val_pmap_mk] at hmap
      have hE₂_card : E₂.card = newN.card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ heq; apply Subtype.ext
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact congrArg (fun z : V' => z.1) h
        · exact False.elim ((Finset.mem_erase.mp (Finset.mem_sdiff.mp h₂).1).1 (congrArg (fun z : V' => z.1) h).symm)
      have hnotv_card : G₀.edgeFinset.card ≤ (G₀.edgeFinset.filter fun e => v ∉ e).card + G₀.degree v := by
        have hpart : G₀.edgeFinset ⊆ (G₀.edgeFinset.filter fun e => v ∉ e) ∪
            (G₀.neighborFinset v).image (fun w => s(v, w)) := by
          intro e he
          by_cases hve : v ∈ e
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
            induction e using Sym2.ind with
            | h a b =>
              have hab : G₀.Adj a b := SimpleGraph.mem_edgeFinset.mp he
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab, rfl⟩
              · exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm, Sym2.eq_swap⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hve⟩)
        have h1 := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
        have h2 : ((G₀.neighborFinset v).image (fun w => s(v, w))).card ≤ G₀.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_image_le
        omega
      have hnewN_card : G₀.degree v ≤ newN.card + 1 + (G₀.neighborFinset u ∩ G₀.neighborFinset v).card := by
        have hsub : (G₀.neighborFinset v).erase u ⊆ newN ∪ (G₀.neighborFinset u ∩ G₀.neighborFinset v) := by
          intro w hw
          by_cases hwu : w ∈ G₀.neighborFinset u
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwu, (Finset.mem_erase.mp hw).2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwu⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hu_mem : u ∈ G₀.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm
        rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
      have hG'_ge : E₁.card + E₂.card ≤ G'.edgeFinset.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hE₁_sub hE₂_sub)
      rw [hE₁_card, hE₂_card] at hG'_ge
      have hb'' : G'.edgeFinset.card ≤ 3 * (n - 1) - 6 := by convert hb'
      omega
    have hdeg5 : ∀ v : Fin n, 5 ≤ G₀.degree v := by
      intro v; have h4 := hdeg4 v; by_contra hlt5
      have hv4 : (G₀.neighborFinset v).card = 4 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      let Q : Finset (Fin n) := insert v (G₀.neighborFinset v)
      have hv_not : v ∉ G₀.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
      have hQ5 : Q.card = 5 := by rw [Finset.card_insert_of_notMem hv_not, hv4]
      refine hfree₀ (hasK5Minor_of_clique5 hQ5 fun a ha b hb hab => ?_)
      rcases Finset.mem_insert.mp ha with rfl | haN
      · rcases Finset.mem_insert.mp hb with rfl | hbN
        · exact False.elim (hab rfl)
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mp hbN
      · rcases Finset.mem_insert.mp hb with rfl | hbN
        · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp haN).symm
        · have hc3 := hcomm3 v a ((SimpleGraph.mem_neighborFinset _ _ _).mp haN)
          have hsub : G₀.neighborFinset v ∩ G₀.neighborFinset a ⊆ (G₀.neighborFinset v).erase a := by
            intro w hw; rcases Finset.mem_inter.mp hw with ⟨hwv, hwa⟩
            exact Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hwa)).symm, hwv⟩
          have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem haN, hv4]; omega)
          have hb_mem : b ∈ G₀.neighborFinset v ∩ G₀.neighborFinset a := by
            rw [hEq]; exact Finset.mem_erase.mpr ⟨hab.symm, hbN⟩
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hb_mem).2
    have hno_cut2 : ∀ S A B : Finset (Fin n),
        S.card ≤ 2 → A.Nonempty → B.Nonempty →
        Disjoint S A → Disjoint S B → Disjoint A B →
        S ∪ A ∪ B = Finset.univ → ∃ a ∈ A, ∃ b ∈ B, G₀.Adj a b := by
      intro S A B hS2 hA hB hSA hSB hAB hpart; by_contra hno; push Not at hno
      have hSA_ge3 : 3 ≤ (S ∪ A).card := by
        obtain ⟨a, ha⟩ := hA
        have hsub : G₀.neighborFinset a ⊆ S ∪ A := fun w hw => by
          have haw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ w) with h1 | h2
          · exact h1
          · exact False.elim (hno a ha w h2 haw)
        have hc := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 a; omega
      have hSB_ge3 : 3 ≤ (S ∪ B).card := by
        obtain ⟨b, hb⟩ := hB
        have hsub : G₀.neighborFinset b ⊆ S ∪ B := fun w hw => by
          have hbw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ w) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hS | hA'
            · exact Finset.mem_union_left _ hS
            · exact False.elim (hno w hA' b hb hbw.symm)
          · exact Finset.mem_union_right _ h2
        have hc := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 b; omega
      have htot : S.card + A.card + B.card = n := by
        have h1 : (S ∪ A ∪ B).card = n := by rw [hpart, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩),
          Finset.card_union_of_disjoint hSA] at h1; exact h1
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
      have hSA_card : (S ∪ A).card = S.card + A.card := Finset.card_union_of_disjoint hSA
      have hSB_card : (S ∪ B).card = S.card + B.card := Finset.card_union_of_disjoint hSB
      have hcov : G₀.edgeFinset ⊆ (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ A) ∪
          (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ B) := by
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          have hxy : G₀.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          have hx : x ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ x
          have hy : y ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ y
          by_cases hxA : x ∈ A
          · have hySA : y ∈ S ∪ A := by
              rcases Finset.mem_union.mp hy with h1 | h2; exact h1; exact False.elim (hno x hxA y h2 hxy)
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
              rcases Sym2.mem_iff.mp hv with rfl | rfl; exact Finset.mem_union_right _ hxA; exact hySA⟩)
          · by_cases hyA : y ∈ A
            · have hxSA : x ∈ S ∪ A := by
                rcases Finset.mem_union.mp hx with h1 | h2; exact h1; exact False.elim (hno y hyA x h2 hxy.symm)
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hxSA; exact Finset.mem_union_right _ hyA⟩)
            · have hxSB : x ∈ S ∪ B := by
                rcases Finset.mem_union.mp hx with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'; exact Finset.mem_union_left _ hS; exact False.elim (hxA hA')
                · exact Finset.mem_union_right _ h2
              have hySB : y ∈ S ∪ B := by
                rcases Finset.mem_union.mp hy with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'; exact Finset.mem_union_left _ hS; exact False.elim (hyA hA')
                · exact Finset.mem_union_right _ h2
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hxSB; exact hySB⟩)
      have hbA := hind_bound (S ∪ A) hSA_ge3 (by omega)
      have hbB := hind_bound (S ∪ B) hSB_ge3 (by omega)
      have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      omega
    have hno_cut3 : ∀ S A B : Finset (Fin n),
        S.card = 3 → A.Nonempty → B.Nonempty →
        Disjoint S A → Disjoint S B → Disjoint A B →
        S ∪ A ∪ B = Finset.univ → ∃ a ∈ A, ∃ b ∈ B, G₀.Adj a b := by
      intro S A B hS3 hA hB hSA hSB hAB hpart; by_contra hno; push Not at hno
      have hSA_ge3 : 3 ≤ (S ∪ A).card := by
        obtain ⟨a, ha⟩ := hA
        have hsub : G₀.neighborFinset a ⊆ S ∪ A := fun w hw => by
          have haw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ w) with h1 | h2
          · exact h1
          · exact False.elim (hno a ha w h2 haw)
        have hc := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 a; omega
      have hSB_ge3 : 3 ≤ (S ∪ B).card := by
        obtain ⟨b, hb⟩ := hB
        have hsub : G₀.neighborFinset b ⊆ S ∪ B := fun w hw => by
          have hbw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ w) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hS | hA'
            · exact Finset.mem_union_left _ hS
            · exact False.elim (hno w hA' b hb hbw.symm)
          · exact Finset.mem_union_right _ h2
        have hc := Finset.card_le_card hsub; rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 b; omega
      have htot : S.card + A.card + B.card = n := by
        have h1 : (S ∪ A ∪ B).card = n := by rw [hpart, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩),
          Finset.card_union_of_disjoint hSA] at h1; exact h1
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
      have hSA_card : (S ∪ A).card = S.card + A.card := Finset.card_union_of_disjoint hSA
      have hSB_card : (S ∪ B).card = S.card + B.card := Finset.card_union_of_disjoint hSB
      let E_A := G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ A
      let E_B := G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ B
      let E_S := G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S
      have hcov : G₀.edgeFinset ⊆ E_A ∪ E_B := by
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          have hxy : G₀.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          have hx : x ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ x
          have hy : y ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ y
          by_cases hxA : x ∈ A
          · have hySA : y ∈ S ∪ A := by
              rcases Finset.mem_union.mp hy with h1 | h2; exact h1; exact False.elim (hno x hxA y h2 hxy)
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
              rcases Sym2.mem_iff.mp hv with rfl | rfl; exact Finset.mem_union_right _ hxA; exact hySA⟩)
          · by_cases hyA : y ∈ A
            · have hxSA : x ∈ S ∪ A := by
                rcases Finset.mem_union.mp hx with h1 | h2; exact h1; exact False.elim (hno y hyA x h2 hxy.symm)
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hxSA; exact Finset.mem_union_right _ hyA⟩)
            · have hxSB : x ∈ S ∪ B := by
                rcases Finset.mem_union.mp hx with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'; exact Finset.mem_union_left _ hS; exact False.elim (hxA hA')
                · exact Finset.mem_union_right _ h2
              have hySB : y ∈ S ∪ B := by
                rcases Finset.mem_union.mp hy with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'; exact Finset.mem_union_left _ hS; exact False.elim (hyA hA')
                · exact Finset.mem_union_right _ h2
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hxSB; exact hySB⟩)
      have hinter : E_A ∩ E_B = E_S := by
        ext e; simp only [E_A, E_B, E_S, Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, h1⟩, ⟨_, h2⟩⟩; refine ⟨he, fun v hv => ?_⟩
          rcases Finset.mem_union.mp (h1 v hv) with hS | hAv
          · exact hS
          · rcases Finset.mem_union.mp (h2 v hv) with hS | hBv
            · exact hS
            · exact False.elim ((Finset.disjoint_left.mp hAB hAv) hBv)
        · rintro ⟨he, hS⟩
          exact ⟨⟨he, fun v hv => Finset.mem_union_left _ (hS v hv)⟩,
            ⟨he, fun v hv => Finset.mem_union_left _ (hS v hv)⟩⟩
      have hEdge_eq : G₀.edgeFinset.card + E_S.card ≤ E_A.card + E_B.card := by
        have h1 := Finset.card_le_card hcov
        have h2 := Finset.card_union_add_card_inter E_A E_B
        rw [hinter] at h2; omega
      by_cases hES3 : 3 ≤ E_S.card
      · have hbA : E_A.card ≤ 3 * (S ∪ A).card - 6 := hind_bound (S ∪ A) hSA_ge3 (by omega)
        have hbB : E_B.card ≤ 3 * (S ∪ B).card - 6 := hind_bound (S ∪ B) hSB_ge3 (by omega)
        omega
      · obtain ⟨s₁, s₂, s₃, hs12, hs13, hs23, hS_eq⟩ := Finset.card_eq_three.mp hS3
        have hex_s1 : ∃ s₀ ∈ S, 4 ≤ E_S.card + 2 * ((S.erase s₀).filter fun t => ¬ G₀.Adj s₀ t).card := by
          have hES_count : E_S.card =
              (if G₀.Adj s₁ s₂ then 1 else 0) + (if G₀.Adj s₁ s₃ then 1 else 0) +
              (if G₀.Adj s₂ s₃ then 1 else 0) := by
            have hE_eq : E_S =
                (if G₀.Adj s₁ s₂ then {s(s₁, s₂)} else ∅) ∪
                (if G₀.Adj s₁ s₃ then {s(s₁, s₃)} else ∅) ∪
                (if G₀.Adj s₂ s₃ then {s(s₂, s₃)} else ∅) := by
              ext e; induction e using Sym2.ind with
              | h x y =>
                simp only [E_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset, hS_eq,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
                constructor
                · rintro ⟨hxy, hxyS⟩
                  have hx := hxyS x (Sym2.mem_mk_left _ _)
                  have hy := hxyS y (Sym2.mem_mk_right _ _)
                  have hne := G₀.ne_of_adj hxy
                  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                  · exact False.elim (hne rfl)
                  · left; left; split_ifs with h
                    · exact Finset.mem_singleton_self _
                    · exact absurd hxy h
                  · left; right; split_ifs with h
                    · exact Finset.mem_singleton_self _
                    · exact absurd hxy h
                  · left; left; split_ifs with h
                    · exact Finset.mem_singleton.mpr Sym2.eq_swap
                    · exact absurd hxy.symm h
                  · exact False.elim (hne rfl)
                  · right; split_ifs with h
                    · exact Finset.mem_singleton_self _
                    · exact absurd hxy h
                  · left; right; split_ifs with h
                    · exact Finset.mem_singleton.mpr Sym2.eq_swap
                    · exact absurd hxy.symm h
                  · right; split_ifs with h
                    · exact Finset.mem_singleton.mpr Sym2.eq_swap
                    · exact absurd hxy.symm h
                  · exact False.elim (hne rfl)
                · rintro ((h1 | h2) | h3)
                  · split_ifs at h1 with hadj
                    · simp only [Finset.mem_singleton] at h1
                      exact ⟨by rw [h1]; exact hadj, fun v hv => by rw [h1, Sym2.mem_iff] at hv; tauto⟩
                    · simp at h1
                  · split_ifs at h2 with hadj
                    · simp only [Finset.mem_singleton] at h2
                      exact ⟨by rw [h2]; exact hadj, fun v hv => by rw [h2, Sym2.mem_iff] at hv; tauto⟩
                    · simp at h2
                  · split_ifs at h3 with hadj
                    · simp only [Finset.mem_singleton] at h3
                      exact ⟨by rw [h3]; exact hadj, fun v hv => by rw [h3, Sym2.mem_iff] at hv; tauto⟩
                    · simp at h3
            have hd12 : Disjoint (if G₀.Adj s₁ s₂ then ({s(s₁, s₂)} : Finset (Sym2 (Fin n))) else ∅)
                (if G₀.Adj s₁ s₃ then {s(s₁, s₃)} else ∅) := by
              split_ifs <;> simp [hs23, hs13]
            have hd13 : Disjoint
                ((if G₀.Adj s₁ s₂ then ({s(s₁, s₂)} : Finset (Sym2 (Fin n))) else ∅) ∪
                 (if G₀.Adj s₁ s₃ then {s(s₁, s₃)} else ∅))
                (if G₀.Adj s₂ s₃ then {s(s₂, s₃)} else ∅) := by
              rw [Finset.disjoint_union_left]
              constructor <;> split_ifs <;> simp [hs12, hs13, hs23, hs23.symm]
            rw [hE_eq, Finset.card_union_of_disjoint hd13, Finset.card_union_of_disjoint hd12]
            split_ifs <;> simp
          have hmiss1 : ((S.erase s₁).filter fun t => ¬ G₀.Adj s₁ t).card =
              (if G₀.Adj s₁ s₂ then 0 else 1) + (if G₀.Adj s₁ s₃ then 0 else 1) := by
            have hEq : S.erase s₁ = {s₂, s₃} := by
              ext t; simp only [hS_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨ht1, rfl | rfl | rfl⟩; exact False.elim (ht1 rfl); exact Or.inl rfl; exact Or.inr rfl
              · rintro (rfl | rfl); exact ⟨hs12.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hs13.symm, Or.inr (Or.inr rfl)⟩
            rw [hEq, Finset.filter_insert, Finset.filter_singleton]
            by_cases h12 : G₀.Adj s₁ s₂ <;> by_cases h13 : G₀.Adj s₁ s₃ <;> simp [h12, h13, hs23]
          have hmiss2 : ((S.erase s₂).filter fun t => ¬ G₀.Adj s₂ t).card =
              (if G₀.Adj s₁ s₂ then 0 else 1) + (if G₀.Adj s₂ s₃ then 0 else 1) := by
            have hEq : S.erase s₂ = {s₁, s₃} := by
              ext t; simp only [hS_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨ht2, rfl | rfl | rfl⟩; exact Or.inl rfl; exact False.elim (ht2 rfl); exact Or.inr rfl
              · rintro (rfl | rfl); exact ⟨hs12, Or.inl rfl⟩; exact ⟨hs23.symm, Or.inr (Or.inr rfl)⟩
            rw [hEq, Finset.filter_insert, Finset.filter_singleton]
            have hsym : G₀.Adj s₂ s₁ ↔ G₀.Adj s₁ s₂ := G₀.adj_comm s₂ s₁
            by_cases h12 : G₀.Adj s₁ s₂ <;> by_cases h23 : G₀.Adj s₂ s₃ <;> simp [hsym, h12, h23, hs13]
          have hmiss3 : ((S.erase s₃).filter fun t => ¬ G₀.Adj s₃ t).card =
              (if G₀.Adj s₁ s₃ then 0 else 1) + (if G₀.Adj s₂ s₃ then 0 else 1) := by
            have hEq : S.erase s₃ = {s₁, s₂} := by
              ext t; simp only [hS_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨ht3, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact False.elim (ht3 rfl)
              · rintro (rfl | rfl); exact ⟨hs13, Or.inl rfl⟩; exact ⟨hs23, Or.inr (Or.inl rfl)⟩
            rw [hEq, Finset.filter_insert, Finset.filter_singleton]
            have hsym1 : G₀.Adj s₃ s₁ ↔ G₀.Adj s₁ s₃ := G₀.adj_comm s₃ s₁
            have hsym2 : G₀.Adj s₃ s₂ ↔ G₀.Adj s₂ s₃ := G₀.adj_comm s₃ s₂
            by_cases h13 : G₀.Adj s₁ s₃ <;> by_cases h23 : G₀.Adj s₂ s₃ <;> simp [hsym1, hsym2, h13, h23, hs12]
          by_cases h12 : G₀.Adj s₁ s₂ <;> by_cases h13 : G₀.Adj s₁ s₃ <;> by_cases h23 : G₀.Adj s₂ s₃
          · simp only [h12, h13, h23, ↓reduceIte] at hES_count; omega
          · exact ⟨s₂, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss2; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
          · exact ⟨s₃, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss3; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
          · exact ⟨s₂, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss2; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
        obtain ⟨s₀, hs₀S, hs₀_ineq⟩ := hex_s1
        let dMiss := ((S.erase s₀).filter fun t => ¬ G₀.Adj s₀ t).card
        have hboost : ∀ (Side Other : Finset (Fin n)),
            Side.Nonempty → Other.Nonempty →
            Disjoint S Side → Disjoint S Other → Disjoint Side Other →
            S ∪ Side ∪ Other = Finset.univ →
            (∀ x ∈ Side, ∀ y ∈ Other, ¬ G₀.Adj x y) →
            3 ≤ (S ∪ Side).card → (S ∪ Side).card < n →
            (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ Side).card + dMiss ≤
              3 * (S ∪ Side).card - 6 := by
          intro Side Other hSide hOther hSSide hSOther hSO_disj hpart' hno' hge3 hlt_n
          obtain ⟨o₀, ho₀⟩ := hOther
          let K : Finset (Fin n) := Other.filter fun w =>
            ∃ hw : w ∈ Other, (G₀.induce (Other : Set (Fin n))).Reachable ⟨o₀, ho₀⟩ ⟨w, hw⟩
          have hK_ne : K.Nonempty := ⟨o₀, Finset.mem_filter.mpr ⟨ho₀, ho₀, SimpleGraph.Reachable.refl _⟩⟩
          have hK_sub : K ⊆ Other := Finset.filter_subset _ _
          have hK_conn : (G₀.induce (K : Set (Fin n))).Connected :=
            induce_component_connected G₀ Other ho₀
          have hS_adj_K : ∀ s ∈ S, ∃ w ∈ K, G₀.Adj s w := by
            intro s hs; by_contra hno_s; push Not at hno_s
            let S' := S.erase s
            let B' := Finset.univ \ (S' ∪ K)
            have hS'2 : S'.card ≤ 2 := by rw [Finset.card_erase_of_mem hs, hS3]
            have hdisj_S'K : Disjoint S' K := Disjoint.mono (Finset.erase_subset _ _) hK_sub hSOther
            have hdisj_S'B' : Disjoint S' B' := Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hx1)
            have hdisj_KB' : Disjoint K B' := Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ hx1)
            have hpart_B' : S' ∪ K ∪ B' = Finset.univ := by
              ext x; simp only [B', Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
            have hB'_ne : B'.Nonempty := by
              obtain ⟨a, ha⟩ := hSide
              refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun ha' => ?_⟩⟩
              rcases Finset.mem_union.mp ha' with h1 | h2
              · exact (Finset.disjoint_left.mp hSSide (Finset.mem_erase.mp h1).2) ha
              · exact (Finset.disjoint_left.mp hSO_disj ha) (hK_sub h2)
            obtain ⟨x, hxK, y, hyB', hxy⟩ :=
              hno_cut2 S' K B' hS'2 hK_ne hB'_ne hdisj_S'K hdisj_S'B' hdisj_KB' hpart_B'
            have hy_not : y ∉ S' ∪ K := (Finset.mem_sdiff.mp hyB').2
            rcases Finset.mem_union.mp (hpart' ▸ Finset.mem_univ y) with hySS | hyO
            · rcases Finset.mem_union.mp hySS with hyS | hySide
              · by_cases hys : y = s
                · subst hys; exact hno_s x hxK hxy.symm
                · exact hy_not (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hys, hyS⟩))
              · exact hno' y hySide x (hK_sub hxK) hxy.symm
            · apply hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyO, hyO, ?_⟩))
              exact (Finset.mem_filter.mp hxK).2.2.trans (SimpleGraph.Adj.reachable hxy)
          let U := S ∪ Side
          let Hplus : SimpleGraph {v : Fin n // v ∈ U} :=
            { Adj := fun a b => a ≠ b ∧
                (G₀.Adj a.1 b.1 ∨ (a.1 = s₀ ∧ b.1 ∈ S) ∨ (b.1 = s₀ ∧ a.1 ∈ S))
              symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
                rcases h with h1 | h1 | h1; exact Or.inl h1.symm; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h1)⟩⟩
              loopless := ⟨fun _ h => h.1 rfl⟩ }
          have hminor_plus : HasMinor G₀ Hplus := by
            let br : {v : Fin n // v ∈ U} → Finset (Fin n) := fun w =>
              if w.1 = s₀ then insert s₀ K else {w.1}
            refine ⟨br, ?_, ?_, ?_, ?_⟩
            · intro w; dsimp only [br]; split_ifs <;> simp
            · intro a b hab; dsimp only [br]
              have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
              by_cases ha : a.1 = s₀
              · have hb : b.1 ≠ s₀ := fun h => hne (ha.trans h.symm)
                simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_right]
                intro hb_in; rcases Finset.mem_insert.mp hb_in with hb_eq | hbK
                · exact hb hb_eq
                · rcases Finset.mem_union.mp b.2 with hbS | hbSide
                  · exact (Finset.disjoint_left.mp hSOther hbS) (hK_sub hbK)
                  · exact (Finset.disjoint_left.mp hSO_disj hbSide) (hK_sub hbK)
              · by_cases hb : b.1 = s₀
                · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_left]
                  intro ha_in; rcases Finset.mem_insert.mp ha_in with ha_eq | haK
                  · exact ha ha_eq
                  · rcases Finset.mem_union.mp a.2 with haS | haSide
                    · exact (Finset.disjoint_left.mp hSOther haS) (hK_sub haK)
                    · exact (Finset.disjoint_left.mp hSO_disj haSide) (hK_sub haK)
                · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton]; exact hne
            · intro w
              by_cases hw : w.1 = s₀
              · have hbr : br w = insert s₀ K := by simp [br, hw]
                rw [hbr]
                exact connected_insert_of_adj hK_conn (hS_adj_K s₀ hs₀S)
              · have hbr : br w = {w.1} := by simp [br, hw]
                rw [hbr]
                exact connected_singleton G₀ w.1
            · intro a b ⟨hne, hadj⟩
              rcases hadj with h1 | ⟨ha, hbS⟩ | ⟨hb, haS⟩
              · exact ⟨a.1, by dsimp only [br]; split_ifs with h <;> simp [h],
                  b.1, by dsimp only [br]; split_ifs with h <;> simp [h], h1⟩
              · obtain ⟨w, hwK, hbw⟩ := hS_adj_K b.1 hbS
                have hne_b : b.1 ≠ s₀ := fun h => hne (Subtype.ext (ha.trans h.symm))
                exact ⟨w, by simp [br, ha, hwK], b.1, by simp [br, hne_b], hbw.symm⟩
              · obtain ⟨w, hwK, haw⟩ := hS_adj_K a.1 haS
                have hne_a : a.1 ≠ s₀ := fun h => hne (Subtype.ext (h.trans hb.symm))
                exact ⟨a.1, by simp [br, hne_a], w, by simp [br, hb, hwK], haw⟩
          have hfree_plus : K5MinorFree Hplus := fun hm => hfree₀ (hasMinor_trans hminor_plus hm)
          have hcardU : Fintype.card {v : Fin n // v ∈ U} = (S ∪ Side).card := Fintype.card_coe U
          have hb_plus := hIH_any Hplus (by omega) (by omega) hfree_plus
          rw [hcardU] at hb_plus
          let E_old := (G₀.induce (U : Set (Fin n))).edgeFinset
          let missSet := (S.erase s₀).filter fun t => ¬ G₀.Adj s₀ t
          let E_new : Finset (Sym2 {v : Fin n // v ∈ U}) :=
            missSet.attach.image fun ⟨t, ht⟩ =>
              s(⟨s₀, Finset.mem_union_left _ hs₀S⟩,
                ⟨t, Finset.mem_union_left _ (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2⟩)
          have hOld_sub : E_old ⊆ Hplus.edgeFinset := by
            intro e he; induction e using Sym2.ind with
            | h a b =>
              have hab : G₀.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp he
              exact SimpleGraph.mem_edgeFinset.mpr ⟨fun h => G₀.ne_of_adj hab (congrArg Subtype.val h), Or.inl hab⟩
          have hNew_sub : E_new ⊆ Hplus.edgeFinset := by
            intro e he; rcases Finset.mem_image.mp he with ⟨⟨t, ht⟩, _, rfl⟩
            have ht1 := Finset.mem_erase.mp (Finset.mem_filter.mp ht).1
            exact SimpleGraph.mem_edgeFinset.mpr ⟨fun h => ht1.1 (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, ht1.2⟩)⟩
          have hdisj_on : Disjoint E_old E_new := by
            rw [Finset.disjoint_left]; intro e he1 he2
            rcases Finset.mem_image.mp he2 with ⟨⟨t, ht⟩, _, rfl⟩
            exact (Finset.mem_filter.mp ht).2 (SimpleGraph.mem_edgeFinset.mp he1)
          have hNew_card : E_new.card = dMiss := by
            rw [Finset.card_image_of_injective, Finset.card_attach]
            intro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq; apply Subtype.ext
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact congrArg (fun z : {v : Fin n // v ∈ U} => z.1) h
            · exact False.elim ((Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).1
                (congrArg (fun z : {v : Fin n // v ∈ U} => z.1) h).symm)
          have hge : E_old.card + E_new.card ≤ Hplus.edgeFinset.card := by
            rw [← Finset.card_union_of_disjoint hdisj_on]
            exact Finset.card_le_card (Finset.union_subset hOld_sub hNew_sub)
          have hOld_eq : (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ Side).card = E_old.card := by
            convert innerEdges_card_eq_induce G₀ U
          have hb_plus' : Hplus.edgeFinset.card ≤ 3 * (S ∪ Side).card - 6 := by convert hb_plus
          rw [hOld_eq]; omega
        have hboostA := hboost A B hA hB hSA hSB hAB hpart hno hSA_ge3 (by omega)
        have hpart_sw : S ∪ B ∪ A = Finset.univ := by rw [← hpart]; ext x; simp only [Finset.mem_union]; tauto
        have hboostB := hboost B A hB hA hSB hSA hAB.symm hpart_sw
          (fun x hx y hy hxy => hno y hy x hx hxy.symm) hSB_ge3 (by omega)
        change E_A.card + dMiss ≤ 3 * (S ∪ A).card - 6 at hboostA
        change E_B.card + dMiss ≤ 3 * (S ∪ B).card - 6 at hboostB
        omega
    have hex_deg5 : ∃ v : Fin n, G₀.degree v = 5 := by
      have hsum : ∑ v : Fin n, G₀.degree v = 6 * n - 10 := by
        rw [G₀.sum_degrees_eq_twice_card_edges, hG₀card]; omega
      by_contra hno5; push Not at hno5
      have hge6 : ∀ v : Fin n, 6 ≤ G₀.degree v := fun v => by have := hdeg5 v; have := hno5 v; omega
      have hsum6 : 6 * n ≤ ∑ v : Fin n, G₀.degree v := by
        calc 6 * n = ∑ _v : Fin n, 6 := by simp [mul_comm]
          _ ≤ ∑ v : Fin n, G₀.degree v := Finset.sum_le_sum fun v _ => hge6 v
      omega
    obtain ⟨v, hv5⟩ := hex_deg5
    exact k5_mader_deg5_contradiction G₀ hfree₀ hcomm3 hno_cut3 hv5

/-- **Mader's Theorem (1968):** every finite simple `$K_5$-minor-free` graph on `|V| ≥ 3` vertices
has at most `3 * |V| - 6` edges. -/
theorem k5MinorFree_edgeFinset_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : K5MinorFree G) (hV3 : 3 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j => G.Adj (e i) (e j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (e i) h⟩ }
  let iso : G' ≃g G := ⟨e, fun {_ _} => Iff.rfl⟩
  have hfree' : K5MinorFree G' := fun hm => hfree (hasMinor_of_iso iso hm)
  have hbound := k5MinorFree_edgeFinset_card_le_fin (Fintype.card V) hV3 G' hfree'
  have heq : G.edgeFinset.card = G'.edgeFinset.card := by
    refine Finset.card_bij (fun ed _ => ed.map e.symm) ?_
      (fun _ _ _ _ h => Sym2.map.injective e.symm.injective h) ?_
    · intro ed hed; induction ed using Sym2.ind with
      | h a b => exact SimpleGraph.mem_edgeFinset.mpr (by simpa [G'] using SimpleGraph.mem_edgeFinset.mp hed)
    · intro ed hed; induction ed using Sym2.ind with
      | h i j =>
        have hij : G.Adj (e i) (e j) := SimpleGraph.mem_edgeFinset.mp hed
        exact ⟨s(e i, e j), SimpleGraph.mem_edgeFinset.mpr hij, by simp⟩
  rw [heq]; exact hbound

/-- Every partial `k`-tree satisfies `|E(G)| < k * |V|` whenever `|V| ≥ 1` and `k ≥ 1`. -/
theorem isPartialKTree_edgeFinset_card_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hG : IsPartialKTree G k) :
    G.edgeFinset.card < k * Fintype.card V := by
  have hpeel : ∀ (m : ℕ) (S : Finset V), S.card = m → 1 ≤ m →
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card + k ≤ k * m := by
    intro m; induction m with
    | zero => intro _ _ h1; omega
    | succ m ih =>
      intro S hSc _
      by_cases hm0 : m = 0
      · subst hm0
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSc
        have hemp : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ ({x} : Finset V)) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨heG, heS⟩
          induction e using Sym2.ind with
          | h a b =>
            have hab := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
            have ha := Finset.mem_singleton.mp (heS a (Sym2.mem_mk_left _ _))
            have hb := Finset.mem_singleton.mp (heS b (Sym2.mem_mk_right _ _))
            exact hab (ha.trans hb.symm)
        rw [hemp]; simp
      · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨z, hzS, hzdeg⟩ := isPartialKTree_degenerate hG S hSne
        let S' := S.erase z
        have hS'c : S'.card = m := by rw [Finset.card_erase_of_mem hzS, hSc]; simp
        have hih := ih S' hS'c (by omega)
        have hpart : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) ⊆
            (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S') ∪
              (S.filter (G.Adj z)).image (fun w => s(z, w)) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
          by_cases hze : z ∈ e
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
            induction e using Sym2.ind with
            | h a b =>
              have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
              rcases Sym2.mem_iff.mp hze with rfl | rfl
              · exact ⟨b, Finset.mem_filter.mpr ⟨heS b (Sym2.mem_mk_right _ _), hab⟩, rfl⟩
              · exact ⟨a, Finset.mem_filter.mpr ⟨heS a (Sym2.mem_mk_left _ _), hab.symm⟩, Sym2.eq_swap⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, fun v hv =>
              Finset.mem_erase.mpr ⟨fun hvz => hze (hvz ▸ hv), heS v hv⟩⟩)
        have hcard := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
        have himg : ((S.filter (G.Adj z)).image (fun w => s(z, w))).card ≤ (S.filter (G.Adj z)).card :=
          Finset.card_image_le
        have hmul : k * (m + 1) = k * m + k := by ring
        omega
  have hall := hpeel (Fintype.card V) Finset.univ Finset.card_univ Fintype.card_pos
  have hfilt : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) = G.edgeFinset := by
    ext e; simp
  rw [hfilt] at hall; omega

end HostEdgeBounds

/-! ## Section 4: Theorem 1.3 — Sharp Planar `δ⁺ ≥ 5` Six-Digon Theorem & Bidirected Icosahedron -/

section PlanarSixDigons

/-- Helper: simple graph on a vertex subset `W` of size `≤ 2` has at most `1` edge (and `0` if `|W| ≤ 1`). -/
private lemma edgeFinset_card_le_of_subset_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {W : Finset V}
    (hW : ∀ u v : V, H.Adj u v → u ∈ W ∧ v ∈ W) :
    (W.card ≤ 1 → H.edgeFinset.card = 0) ∧ (W.card ≤ 2 → H.edgeFinset.card ≤ 1) := by
  constructor
  · intro h1
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have huv := SimpleGraph.mem_edgeFinset.mp he
      have ⟨hu, hv⟩ := hW u v huv
      exact H.ne_of_adj huv (Finset.card_le_one.mp h1 u hu v hv)
  · intro h2
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
    induction e₁ using Sym2.ind with
    | h a b =>
      induction e₂ using Sym2.ind with
      | h c d =>
        have hab := SimpleGraph.mem_edgeFinset.mp he₁
        have hcd := SimpleGraph.mem_edgeFinset.mp he₂
        have ⟨ha, hb⟩ := hW a b hab
        have ⟨hc, hd⟩ := hW c d hcd
        have hab_ne := H.ne_of_adj hab
        have hcd_ne := H.ne_of_adj hcd
        have hEq : W = {a, b} := (Finset.eq_of_subset_of_card_le
          (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'; exact ha; rw [Finset.mem_singleton.mp hx']; exact hb)
          (by rw [Finset.card_pair hab_ne]; exact h2)).symm
        rw [hEq] at hc hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact False.elim (hcd_ne rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hcd_ne rfl)

/-- **Theorem 1.3 (Digon-Matching Core — Sharp Planar `δ⁺ ≥ 5` Six-Digon Matching):**
In every finite nonempty simple planar digraph `D` (embedded in a simple planar `CombMap M`) with
`∀ v, 5 ≤ outDeg D v`, the digon subgraph `digonGraph D` has matching number at least `6`. -/
theorem planar_deltaOut_ge_five_digon_matching {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ outDeg D v) :
    6 ≤ matchingNumber (digonGraph D) := by
  let V := M.Vertex
  let n : ℕ := Fintype.card V
  let G : SimpleGraph V := underlyingGraph D
  let G₂ : SimpleGraph V := digonGraph D
  have hG₂le : G₂ ≤ M.toSimpleGraph := (digonGraph_le_underlyingGraph D).trans hemb
  -- `n ≥ 6` from `δ⁺ ≥ 5` + looplessness, hence `|E(G)| ≤ 3n - 6`, forcing `n ≥ 12` and `|E(G₂)| ≥ 2n + 6`!
  have hn6 : 6 ≤ n := by
    obtain ⟨v₀⟩ := ‹Nonempty M.Vertex›
    have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
    have h5 := hdeg5 v₀; change 5 ≤ (Finset.univ.filter fun u => D.adj v₀ u).card at h5
    change 6 ≤ Fintype.card M.Vertex; omega
  have hG_bound : G.edgeFinset.card ≤ 3 * n - 6 :=
    (planar_subgraph_edgeFinset_bounds_on M hP hS hemb (W := Finset.univ)
      (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (by simpa [n] using (by omega : 3 ≤ n))).1
  have hG₂_le_G : G₂.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono (digonGraph_le_underlyingGraph D))
  have harc_lb : 5 * n ≤ (arcFinset D).card := by
    rw [← sum_outDeg_eq_arcFinset_card D]
    calc 5 * n = ∑ _v : V, 5 := by simp [n, mul_comm]
      _ ≤ ∑ v : V, outDeg D v := Finset.sum_le_sum fun v _ => hdeg5 v
  have hid := arcFinset_card_eq_underlying_add_digon D
  change (arcFinset D).card = G.edgeFinset.card + G₂.edgeFinset.card at hid
  change 6 ≤ matchingNumber G₂
  have hn12 : 12 ≤ n := by omega
  have hE₂_lb : 2 * n + 6 ≤ G₂.edgeFinset.card := by omega
  -- Apply Tutte–Berge Formula (`BlossomMatching.tutte_berge_formula`) to `G₂`!
  obtain ⟨U, hTB⟩ := tutte_berge_formula G₂
  let H := deleteVerts G₂ U
  let u : ℕ := U.card
  let oddC : ℕ := oddComponents H
  change 2 * matchingNumber G₂ + oddC = n + u at hTB
  -- Split odd components of `H = G₂ - U` into singletons (`C₁`, card `c₁`) and odd comps of order `≥ 3` (`C₃`, card `c₃`).
  let C₁ : Finset H.ConnectedComponent := Finset.univ.filter fun C => (compVerts H C).card = 1
  let C₃ : Finset H.ConnectedComponent := Finset.univ.filter fun C => Odd (compVerts H C).card ∧ 3 ≤ (compVerts H C).card
  let c₁ : ℕ := C₁.card
  let c₃ : ℕ := C₃.card
  have hdisj_C : Disjoint C₁ C₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega
  have hodd_part : Finset.univ.filter (fun C : H.ConnectedComponent => Odd (compVerts H C).card) = C₁ ∪ C₃ := by
    ext C; simp only [C₁, C₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hodd
      have hpos : 1 ≤ (compVerts H C).card := Finset.card_pos.mpr (compVerts_nonempty H C)
      rcases hodd with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · left; omega
      · right; exact ⟨⟨k, hk⟩, by omega⟩
    · rintro (h1 | ⟨hodd, _⟩)
      · exact ⟨0, by omega⟩
      · exact hodd
  have hodd_eq : oddC = c₁ + c₃ := by
    change (Finset.univ.filter fun C : H.ConnectedComponent => Odd (compVerts H C).card).card = c₁ + c₃
    rw [hodd_part, Finset.card_union_of_disjoint hdisj_C]
  have hsum_H : ∑ C : H.ConnectedComponent, (compVerts H C).card = n - u := by
    rw [sum_compVerts_card H, card_vertDel]
  have hu_le_n : u ≤ n := Finset.card_le_univ U
  have hc1_3c3_le : c₁ + 3 * c₃ ≤ n - u := by
    have hsub : C₁ ∪ C₃ ⊆ Finset.univ := Finset.subset_univ _
    have h1 : c₁ + 3 * c₃ ≤ ∑ C ∈ C₁ ∪ C₃, (compVerts H C).card := by
      rw [Finset.sum_union hdisj_C]
      have ha : c₁ ≤ ∑ C ∈ C₁, (compVerts H C).card := by
        calc c₁ = ∑ _C ∈ C₁, 1 := by simp [c₁]
          _ ≤ ∑ C ∈ C₁, (compVerts H C).card := Finset.sum_le_sum fun C hC => by
              have := (Finset.mem_filter.mp hC).2; omega
      have hb : 3 * c₃ ≤ ∑ C ∈ C₃, (compVerts H C).card := by
        calc 3 * c₃ = ∑ _C ∈ C₃, 3 := by simp [c₃, mul_comm]
          _ ≤ ∑ C ∈ C₃, (compVerts H C).card := Finset.sum_le_sum fun C hC => (Finset.mem_filter.mp hC).2.2
      omega
    have h2 : ∑ C ∈ C₁ ∪ C₃, (compVerts H C).card ≤ ∑ C : H.ConnectedComponent, (compVerts H C).card :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  -- Singleton isolated vertex set `I₁ ⊆ V \ U` (`|I₁| = c₁`, `Disjoint U I₁`, no edges from `I₁` to `V \ U`).
  let I₁ : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ∉ U, (compVerts H (H.connectedComponentMk ⟨v, hv⟩)).card = 1
  have hI₁_disj : Disjoint U I₁ := Finset.disjoint_left.mpr fun v hvU hvI =>
    (Finset.mem_filter.mp hvI).2.1 hvU
  have hI₁_card : I₁.card = c₁ := by
    refine Finset.card_bij
      (fun v hv => H.connectedComponentMk ⟨v, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hc1 := (Finset.mem_filter.mp hv₁).2.2
      have h1 : (⟨v₁, (Finset.mem_filter.mp hv₁).2.1⟩ : {x : V // x ∉ U}) ∈
          compVerts H (H.connectedComponentMk ⟨v₁, (Finset.mem_filter.mp hv₁).2.1⟩) :=
        mem_compVerts.mpr rfl
      have h2 : (⟨v₂, (Finset.mem_filter.mp hv₂).2.1⟩ : {x : V // x ∉ U}) ∈
          compVerts H (H.connectedComponentMk ⟨v₁, (Finset.mem_filter.mp hv₁).2.1⟩) :=
        mem_compVerts.mpr heq.symm
      exact congrArg Subtype.val (Finset.card_le_one.mp (by omega) _ h1 _ h2)
    · intro C hC
      have hC1 : (compVerts H C).card = 1 := (Finset.mem_filter.mp hC).2
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC1
      have hxC : H.connectedComponentMk x = C := mem_compVerts.mp (hx ▸ Finset.mem_singleton_self x)
      refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, by rwa [hxC]⟩, hxC⟩
  have hI₁_to_U : ∀ x ∈ I₁, ∀ y : V, G₂.Adj x y → y ∈ U := by
    intro x hx y hxy
    obtain ⟨hxU, hx1⟩ := (Finset.mem_filter.mp hx).2
    by_contra hyU
    have hadjH : H.Adj ⟨x, hxU⟩ ⟨y, hyU⟩ := hxy
    have hsame : H.connectedComponentMk ⟨y, hyU⟩ = H.connectedComponentMk ⟨x, hxU⟩ :=
      (adj_same_comp hadjH).symm
    have h1 : (⟨x, hxU⟩ : {z : V // z ∉ U}) ∈ compVerts H (H.connectedComponentMk ⟨x, hxU⟩) :=
      mem_compVerts.mpr rfl
    have h2 : (⟨y, hyU⟩ : {z : V // z ∉ U}) ∈ compVerts H (H.connectedComponentMk ⟨x, hxU⟩) :=
      mem_compVerts.mpr hsame
    exact G₂.ne_of_adj hxy (congrArg Subtype.val (Finset.card_le_one.mp (by omega) _ h1 _ h2))
  -- Define bipartite subgraph `G_bip` between `U` and `I₁`, and remainder subgraph `G_rem` on `V \ I₁`.
  let G_bip : SimpleGraph V :=
    { Adj := fun a b => G₂.Adj a b ∧ ((a ∈ U ∧ b ∈ I₁) ∨ (a ∈ I₁ ∧ b ∈ U))
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)⟩⟩
      loopless := ⟨fun v h => G₂.loopless.irrefl v h.1⟩ }
  let G_rem : SimpleGraph V :=
    { Adj := fun a b => G₂.Adj a b ∧ a ∉ I₁ ∧ b ∉ I₁
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
      loopless := ⟨fun v h => G₂.loopless.irrefl v h.1⟩ }
  have hG₂_cov : G₂.edgeFinset ⊆ G_bip.edgeFinset ∪ G_rem.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : G₂.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      by_cases haI : a ∈ I₁
      · exact Finset.mem_union_left _ (SimpleGraph.mem_edgeFinset.mpr ⟨hab, Or.inr ⟨haI, hI₁_to_U a haI b hab⟩⟩)
      · by_cases hbI : b ∈ I₁
        · exact Finset.mem_union_left _ (SimpleGraph.mem_edgeFinset.mpr ⟨hab, Or.inl ⟨hI₁_to_U b hbI a hab.symm, hbI⟩⟩)
        · exact Finset.mem_union_right _ (SimpleGraph.mem_edgeFinset.mpr ⟨hab, haI, hbI⟩)
  have hE₂_split : G₂.edgeFinset.card ≤ G_bip.edgeFinset.card + G_rem.edgeFinset.card :=
    (Finset.card_le_card hG₂_cov).trans (Finset.card_union_le _ _)
  have hGbip_tf : ∀ a b c : V, G_bip.Adj a b → G_bip.Adj b c → ¬ G_bip.Adj a c := by
    intro a b c hab hbc hac
    rcases hab.2 with ⟨haU, hbI⟩ | ⟨haI, hbU⟩
    · rcases hbc.2 with ⟨hbU, _⟩ | ⟨_, hcU⟩
      · exact (Finset.disjoint_left.mp hI₁_disj hbU) hbI
      · rcases hac.2 with ⟨_, hcI⟩ | ⟨haI, _⟩
        · exact (Finset.disjoint_left.mp hI₁_disj hcU) hcI
        · exact (Finset.disjoint_left.mp hI₁_disj haU) haI
    · rcases hbc.2 with ⟨_, hcI⟩ | ⟨hbI, _⟩
      · rcases hac.2 with ⟨haU, _⟩ | ⟨_, hcU⟩
        · exact (Finset.disjoint_left.mp hI₁_disj haU) haI
        · exact (Finset.disjoint_left.mp hI₁_disj hcU) hcI
      · exact (Finset.disjoint_left.mp hI₁_disj hbU) hbI
  have hUI_card : (U ∪ I₁).card = u + c₁ := by rw [Finset.card_union_of_disjoint hI₁_disj, hI₁_card]
  have hrem_card : (Finset.univ \ I₁).card = n - c₁ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hI₁_card]
  -- Now split into the 3 exhaustive regimes on `(u, c₁)`:
  by_cases hReg1 : 3 ≤ u + c₁ ∧ 3 ≤ n - c₁
  · -- **Regime 1 (`u + c₁ ≥ 3` and `n - c₁ ≥ 3`):**
    have hb_bip : G_bip.edgeFinset.card ≤ 2 * (u + c₁) - 4 := by
      have h := (planar_subgraph_edgeFinset_bounds_on M hP hS (H := G_bip)
        (fun _ _ h => hG₂le h.1) (W := U ∪ I₁) (fun a b hab => by
          rcases hab.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb⟩
          · exact ⟨Finset.mem_union_right _ ha, Finset.mem_union_left _ hb⟩)
        (by omega)).2 hGbip_tf
      rw [hUI_card] at h; convert h
    have hb_rem : G_rem.edgeFinset.card ≤ 3 * (n - c₁) - 6 := by
      have h := (planar_subgraph_edgeFinset_bounds_on M hP hS (H := G_rem)
        (fun _ _ h => hG₂le h.1) (W := Finset.univ \ I₁) (fun a b hab =>
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hab.2.1⟩,
           Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hab.2.2⟩⟩)
        (by omega)).1
      rw [hrem_card] at h; convert h
    omega
  · by_cases hReg2 : n - c₁ ≤ 2
    · -- **Regime 2 (`n - c₁ ≤ 2`, hence `u ≤ 2`):**
      have hu_le2 : u ≤ 2 := by omega
      have hb_rem : G_rem.edgeFinset.card ≤ 1 := by
        convert (edgeFinset_card_le_of_subset_card_le_two (H := G_rem) (W := Finset.univ \ I₁)
          (fun a b hab => ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hab.2.1⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hab.2.2⟩⟩)).2 (by omega)
      have hb_bip : G_bip.edgeFinset.card ≤ u * c₁ := by
        have hsub : G_bip.edgeFinset ⊆ (U ×ˢ I₁).image (fun p => s(p.1, p.2)) := by
          intro e he
          induction e using Sym2.ind with
          | h a b =>
            rcases (SimpleGraph.mem_edgeFinset.mp he).2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
            · exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩, Sym2.eq_swap⟩
        calc G_bip.edgeFinset.card
            ≤ ((U ×ˢ I₁).image (fun p => s(p.1, p.2))).card := Finset.card_le_card hsub
          _ ≤ (U ×ˢ I₁).card := Finset.card_image_le
          _ = u * c₁ := by rw [Finset.card_product, hI₁_card]
      have huc : u * c₁ ≤ 2 * (n - 2) := by
        rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2) with h | h | h
        · rw [h]; omega
        · rw [h]; omega
        · rw [h] at hc1_3c3_le ⊢; omega
      omega
    · -- **Regime 3 (`u + c₁ ≤ 2`):**
      have huc2 : u + c₁ ≤ 2 := by omega
      by_cases hu2 : u = 2
      · -- Subcase 3a (`u = 2, c₁ = 0`): `3 * oddC ≤ n - 2 ⇒ 6 * ν ≥ 2n + 8 ≥ 32 ⇒ ν ≥ 6`!
        omega
      · -- Subcases 3b (`u = 1`) and 3c (`u = 0`): decompose `G₂.edgeFinset` across components of `H = G₂ - U`!
        have hu_le1 : u ≤ 1 := by omega
        let V_C : H.ConnectedComponent → Finset V := fun C => (compVerts H C).image Subtype.val
        let E_C : H.ConnectedComponent → Finset (Sym2 V) := fun C =>
          G₂.edgeFinset.filter fun e => ∃ v ∈ e, v ∈ V_C C
        have hVC_card : ∀ C : H.ConnectedComponent, (V_C C).card = (compVerts H C).card := fun C =>
          Finset.card_image_of_injective _ Subtype.val_injective
        have hVC_disjU : ∀ C : H.ConnectedComponent, Disjoint U (V_C C) := fun C =>
          Finset.disjoint_left.mpr fun v hvU hvC => by
            rcases Finset.mem_image.mp hvC with ⟨x, _, rfl⟩; exact x.2 hvU
        have hG₂_biUnion : G₂.edgeFinset ⊆ Finset.univ.biUnion E_C := by
          intro e he
          induction e using Sym2.ind with
          | h a b =>
            have hab : G₂.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            have hne := G₂.ne_of_adj hab
            have hex_notU : a ∉ U ∨ b ∉ U := by
              by_contra hboth; push Not at hboth
              exact hne (Finset.card_le_one.mp hu_le1 a hboth.1 b hboth.2)
            rcases hex_notU with haU | hbU
            · let C := H.connectedComponentMk ⟨a, haU⟩
              refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_filter.mpr
                ⟨he, a, Sym2.mem_mk_left _ _, Finset.mem_image.mpr ⟨⟨a, haU⟩, mem_compVerts.mpr rfl, rfl⟩⟩⟩
            · let C := H.connectedComponentMk ⟨b, hbU⟩
              refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_filter.mpr
                ⟨he, b, Sym2.mem_mk_right _ _, Finset.mem_image.mpr ⟨⟨b, hbU⟩, mem_compVerts.mpr rfl, rfl⟩⟩⟩
        have hE₂_sum : G₂.edgeFinset.card ≤ ∑ C : H.ConnectedComponent, (E_C C).card :=
          (Finset.card_le_card hG₂_biUnion).trans Finset.card_biUnion_le
        -- Every edge in `E_C C` has both endpoints in `U ∪ V_C C`!
        have hEC_sub : ∀ C : H.ConnectedComponent,
            let HC : SimpleGraph V :=
              { Adj := fun a b => s(a, b) ∈ E_C C
                symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
                loopless := ⟨fun v h => G₂.loopless.irrefl v (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp h).1)⟩ }
            HC ≤ M.toSimpleGraph ∧ HC.edgeFinset = E_C C ∧
            ∀ a b : V, HC.Adj a b → a ∈ U ∪ V_C C ∧ b ∈ U ∪ V_C C := by
          intro C HC
          refine ⟨fun a b hab => hG₂le (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp hab).1),
            by ext e; induction e using Sym2.ind with | h a b => simp [HC, SimpleGraph.mem_edgeFinset],
            fun a b hab => ?_⟩
          rcases Finset.mem_filter.mp hab with ⟨heG₂, w, hw, hwC⟩
          have habG₂ : G₂.Adj a b := SimpleGraph.mem_edgeFinset.mp heG₂
          have hmem : ∀ x y : V, G₂.Adj x y → x ∈ V_C C → y ∈ U ∪ V_C C := fun x y hxy hxC => by
            by_cases hyU : y ∈ U
            · exact Finset.mem_union_left _ hyU
            · rcases Finset.mem_image.mp hxC with ⟨⟨x', hx'U⟩, hx'comp, rfl⟩
              have hadjH : H.Adj ⟨x', hx'U⟩ ⟨y, hyU⟩ := hxy
              have hsame : H.connectedComponentMk ⟨y, hyU⟩ = C :=
                (adj_same_comp hadjH).symm.trans (mem_compVerts.mp hx'comp)
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨y, hyU⟩, mem_compVerts.mpr hsame, rfl⟩)
          rcases Sym2.mem_iff.mp hw with hwa | hwb
          · exact ⟨Finset.mem_union_right _ (hwa ▸ hwC), hmem a b habG₂ (hwa ▸ hwC)⟩
          · exact ⟨hmem b a habG₂.symm (hwb ▸ hwC), Finset.mem_union_right _ (hwb ▸ hwC)⟩
        by_cases hu1 : u = 1
        · -- **Subcase 3b (`u = 1, c₁ ≤ 1`):**
          have hEC_bound : ∀ C : H.ConnectedComponent,
              (E_C C).card + (if (compVerts H C).card = 1 then 2 else 3) ≤ 3 * (compVerts H C).card := by
            intro C
            obtain ⟨hHC_le, hHC_eq, hHC_W⟩ := hEC_sub C
            have hWcard : (U ∪ V_C C).card = 1 + (compVerts H C).card := by
              rw [Finset.card_union_of_disjoint (hVC_disjU C), hVC_card C]; exact congrArg (· + _) hu1
            split_ifs with h1
            · have hle1 := (edgeFinset_card_le_of_subset_card_le_two hHC_W).2 (by omega)
              have hle1' : (E_C C).card ≤ 1 := by rw [← hHC_eq]; convert hle1
              omega
            · have hge2 : 2 ≤ (compVerts H C).card := by
                have := Finset.card_pos.mpr (compVerts_nonempty H C); omega
              have hle := (planar_subgraph_edgeFinset_bounds_on M hP hS hHC_le hHC_W (by omega)).1
              have hle' : (E_C C).card ≤ 3 * (U ∪ V_C C).card - 6 := by rw [← hHC_eq]; convert hle
              omega
          have hsum_le := Finset.sum_le_sum fun C (_ : C ∈ Finset.univ) => hEC_bound C
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_H] at hsum_le
          have hpen : 2 * c₁ + 3 * c₃ ≤ ∑ C : H.ConnectedComponent, if (compVerts H C).card = 1 then 2 else 3 := by
            have h1 : 2 * c₁ + 3 * c₃ = ∑ C ∈ C₁ ∪ C₃, if (compVerts H C).card = 1 then 2 else 3 := by
              rw [Finset.sum_union hdisj_C]
              have ha : ∑ C ∈ C₁, (if (compVerts H C).card = 1 then 2 else 3) = 2 * c₁ := by
                calc ∑ C ∈ C₁, (if (compVerts H C).card = 1 then 2 else 3)
                    = ∑ _C ∈ C₁, 2 := Finset.sum_congr rfl fun C hC => by
                        have h := (Finset.mem_filter.mp hC).2; simp only [h, ↓reduceIte]
                  _ = 2 * c₁ := by simp [c₁, mul_comm]
              have hb : ∑ C ∈ C₃, (if (compVerts H C).card = 1 then 2 else 3) = 3 * c₃ := by
                calc ∑ C ∈ C₃, (if (compVerts H C).card = 1 then 2 else 3)
                    = ∑ _C ∈ C₃, 3 := Finset.sum_congr rfl fun C hC => by
                        have h := (Finset.mem_filter.mp hC).2.2
                        have hne1 : (compVerts H C).card ≠ 1 := by omega
                        simp only [hne1, ↓reduceIte]
                  _ = 3 * c₃ := by simp [c₃, mul_comm]
              omega
            rw [h1]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          omega
        · -- **Subcase 3c (`u = 0, c₁ ≤ 2`):**
          have hu0 : u = 0 := by omega
          let pen : H.ConnectedComponent → ℕ := fun C =>
            if (compVerts H C).card = 1 then 3
            else if (compVerts H C).card = 2 then 5
            else 6
          have hEC_bound : ∀ C : H.ConnectedComponent,
              (E_C C).card + pen C ≤ 3 * (compVerts H C).card := by
            intro C
            obtain ⟨hHC_le, hHC_eq, hHC_W⟩ := hEC_sub C
            have hWcard : (U ∪ V_C C).card = (compVerts H C).card := by
              rw [Finset.card_union_of_disjoint (hVC_disjU C), hVC_card C]; change u + _ = _; omega
            dsimp only [pen]
            split_ifs with h1 h2
            · have h0 := (edgeFinset_card_le_of_subset_card_le_two hHC_W).1 (by omega)
              have h0' : (E_C C).card = 0 := by rw [← hHC_eq]; convert h0
              omega
            · have hle1 := (edgeFinset_card_le_of_subset_card_le_two hHC_W).2 (by omega)
              have hle1' : (E_C C).card ≤ 1 := by rw [← hHC_eq]; convert hle1
              omega
            · have hge3 : 3 ≤ (compVerts H C).card := by
                have := Finset.card_pos.mpr (compVerts_nonempty H C); omega
              have hle := (planar_subgraph_edgeFinset_bounds_on M hP hS hHC_le hHC_W (by omega)).1
              have hle' : (E_C C).card ≤ 3 * (U ∪ V_C C).card - 6 := by rw [← hHC_eq]; convert hle
              omega
          have hsum_le := Finset.sum_le_sum fun C (_ : C ∈ Finset.univ) => hEC_bound C
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_H] at hsum_le
          have hpen_odd : 3 * c₁ + 6 * c₃ ≤ ∑ C : H.ConnectedComponent, pen C := by
            have h1 : 3 * c₁ + 6 * c₃ = ∑ C ∈ C₁ ∪ C₃, pen C := by
              rw [Finset.sum_union hdisj_C]
              have ha : ∑ C ∈ C₁, pen C = 3 * c₁ := by
                calc ∑ C ∈ C₁, pen C = ∑ _C ∈ C₁, 3 :=
                      Finset.sum_congr rfl fun C hC => by simp [pen, (Finset.mem_filter.mp hC).2]
                  _ = 3 * c₁ := by simp [c₁, mul_comm]
              have hb : ∑ C ∈ C₃, pen C = 6 * c₃ := by
                calc ∑ C ∈ C₃, pen C = ∑ _C ∈ C₃, 6 := Finset.sum_congr rfl fun C hC => by
                      have h := (Finset.mem_filter.mp hC).2.2
                      have hne1 : (compVerts H C).card ≠ 1 := by omega
                      have hne2 : (compVerts H C).card ≠ 2 := by omega
                      simp only [pen, hne1, hne2, ↓reduceIte]
                  _ = 6 * c₃ := by simp [c₃, mul_comm]
              omega
            rw [h1]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          by_cases hn13 : 13 ≤ n
          · omega
          · have hn12_eq : n = 12 := by omega
            -- At `n = 12, u = 0`: `6 * c₃ + 3 * c₁ ≤ 6`, and parity of `12` eliminates `c₁ = 1` & `c₃ = 1` (`c₁ = 0`);
            -- at `c₁ = 2`, the remaining `10` vertices live in a component `C* ∉ C₁`, adding `pen C* ≥ 5`!
            by_cases hc1_eq2 : c₁ = 2
            · have hex_big : ∃ Cstar : H.ConnectedComponent, Cstar ∉ C₁ := by
                by_contra hall; push Not at hall
                have hall_sub : Finset.univ = C₁ := by
                  ext C; simp [hall C]
                have hsum1 : ∑ C : H.ConnectedComponent, (compVerts H C).card = c₁ := by
                  rw [hall_sub]
                  calc ∑ C ∈ C₁, (compVerts H C).card = ∑ _C ∈ C₁, 1 :=
                        Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2
                    _ = c₁ := by simp [c₁]
                omega
              obtain ⟨Cstar, hCstar_not⟩ := hex_big
              have hCstar_pen : 5 ≤ pen Cstar := by
                have hne1 : (compVerts H Cstar).card ≠ 1 := fun h =>
                  hCstar_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                dsimp only [pen]; split_ifs <;> omega
              have hpen_extra : 3 * c₁ + 5 ≤ ∑ C : H.ConnectedComponent, pen C := by
                have h1 : 3 * c₁ + 5 ≤ ∑ C ∈ insert Cstar C₁, pen C := by
                  rw [Finset.sum_insert hCstar_not]
                  have ha : ∑ C ∈ C₁, pen C = 3 * c₁ := by
                    calc ∑ C ∈ C₁, pen C = ∑ _C ∈ C₁, 3 :=
                          Finset.sum_congr rfl fun C hC => by simp [pen, (Finset.mem_filter.mp hC).2]
                      _ = 3 * c₁ := by simp [c₁, mul_comm]
                  omega
                exact h1.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
              omega
            · omega

/-- **Theorem 1.3 (Sharp Planar `δ⁺ ≥ 5` Six-Digon Theorem):**
Every finite nonempty simple planar digraph `D` (embedded in a simple planar `CombMap M`) with
`∀ v, 5 ≤ outDeg D v` contains at least **`6`** pairwise vertex-disjoint directed 2-cycles
(`HasKDisjointDirCycles D 6`), doubling Bermond–Thomassen's `k = 3` guarantee. -/
theorem planar_deltaOut_ge_five_six_digons {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ outDeg D v) :
    HasKDisjointDirCycles D 6 :=
  hasKDisjointDirCycles_of_digon_matching
    (planar_deltaOut_ge_five_digon_matching M hP hS hemb hdeg5)

/-! ### Explicit Planar Bidirected Icosahedron Sharpness Witness (`n = 12, δ⁺ = 5, ν_cyc = 6`) -/

/-- Neighbor rotation table for the 12-vertex planar icosahedron (`Fin 12 × Fin 5`, 60 darts). -/
def icoNeighbor (v : Fin 12) (i : Fin 5) : Fin 12 :=
  if h0 : v.val = 0 then
    ⟨1 + i.val, by omega⟩
  else if h11 : v.val = 11 then
    ⟨10 - i.val, by omega⟩
  else if h5 : v.val ≤ 5 then
    let r := v.val - 1
    match i.val with
    | 0 => 0
    | 1 => ⟨1 + (r + 4) % 5, by omega⟩
    | 2 => ⟨6 + (r + 4) % 5, by omega⟩
    | 3 => ⟨6 + r, by omega⟩
    | _ => ⟨1 + (r + 1) % 5, by omega⟩
  else
    let r := v.val - 6
    match i.val with
    | 0 => ⟨1 + r, by omega⟩
    | 1 => ⟨6 + (r + 4) % 5, by omega⟩
    | 2 => 11
    | 3 => ⟨6 + (r + 1) % 5, by omega⟩
    | _ => ⟨1 + (r + 1) % 5, by omega⟩

/-- Opposite-dart port index `j` at `u = icoNeighbor v i` pointing back to `v`. -/
def icoPortOf (u v : Fin 12) : Fin 5 :=
  if icoNeighbor u 0 == v then 0
  else if icoNeighbor u 1 == v then 1
  else if icoNeighbor u 2 == v then 2
  else if icoNeighbor u 3 == v then 3
  else 4

/-- Fixed-point-free edge involution `α` on the 60 darts `Fin 12 × Fin 5` of the icosahedron. -/
def icoAlphaFn (d : Fin 12 × Fin 5) : Fin 12 × Fin 5 :=
  (icoNeighbor d.1 d.2, icoPortOf (icoNeighbor d.1 d.2) d.1)

/-- Cyclic vertex rotation `σ (v, i) = (v, i + 1)` on the 60 darts of the icosahedron. -/
def icoSigmaFn (d : Fin 12 × Fin 5) : Fin 12 × Fin 5 :=
  (d.1, ⟨(d.2.val + 1) % 5, Nat.mod_lt _ (by omega)⟩)

private lemma icoAlpha_invol : ∀ d : Fin 12 × Fin 5, icoAlphaFn (icoAlphaFn d) = d := by decide
private lemma icoAlpha_ne : ∀ d : Fin 12 × Fin 5, icoAlphaFn d ≠ d := by decide
private lemma icoSigma_inv : ∀ d : Fin 12 × Fin 5,
    icoSigmaFn (d.1, ⟨(d.2.val + 4) % 5, Nat.mod_lt _ (by omega)⟩) = d := by decide
private lemma icoSigma_inv' : ∀ d : Fin 12 × Fin 5,
    ((icoSigmaFn d).1, ⟨((icoSigmaFn d).2.val + 4) % 5, Nat.mod_lt _ (by omega)⟩) = d := by decide

/-- Explicit 60-dart planar combinatorial map `CombMap (Fin 12 × Fin 5)` of the regular icosahedron
(`V = 12, E = 30, F = 20, χ = 2, C = 1`). -/
def icosahedronMap : CombMap (Fin 12 × Fin 5) where
  α := ⟨icoAlphaFn, icoAlphaFn, icoAlpha_invol, icoAlpha_invol⟩
  σ := ⟨icoSigmaFn, fun d => (d.1, ⟨(d.2.val + 4) % 5, Nat.mod_lt _ (by omega)⟩),
        icoSigma_inv', icoSigma_inv⟩
  α_invol := icoAlpha_invol
  α_ne := icoAlpha_ne

/-- Boolean adjacency predicate of the 12-vertex bidirected icosahedron. -/
def icosahedronAdjB (u v : Fin 12) : Bool :=
  (List.finRange 5).any fun i => icoNeighbor u i == v

/-- Explicit 12-vertex bidirected icosahedron digraph (`δ⁺ = δ⁻ = 5`, every edge is a digon). -/
def icosahedronBidir : Digraph (Fin 12) where
  adj u v := icosahedronAdjB u v = true
  loopless v := by fin_cases v <;> decide

private lemma ico_face_order3 :
    ∀ d : Fin 12 × Fin 5, (icosahedronMap.φ ^ 3) d = d ∧ icosahedronMap.φ d ≠ d := by decide

private lemma ico_sigma_pow (v : Fin 12) (i : Fin 5) :
    (icosahedronMap.σ ^ i.val) (v, 0) = (v, i) := by
  fin_cases v <;> fin_cases i <;> decide

private lemma ico_simple_b :
    (∀ d : Fin 12 × Fin 5, d.1 ≠ (icoAlphaFn d).1) ∧
    (∀ d₁ d₂ : Fin 12 × Fin 5, d₁.1 = d₂.1 → (icoAlphaFn d₁).1 = (icoAlphaFn d₂).1 → d₁ = d₂) := by
  decide

private lemma ico_reach0_b :
    ∀ v : Fin 12,
      v = 0 ∨
      (∃ i : Fin 5, (icoAlphaFn (v, i)).1 = 0) ∨
      (∃ i j : Fin 5, (icoAlphaFn ((icoAlphaFn (v, i)).1, j)).1 = 0) ∨
      (∃ i j k : Fin 5, (icoAlphaFn ((icoAlphaFn ((icoAlphaFn (v, i)).1, j)).1, k)).1 = 0) := by
  decide

private lemma icosahedronMap_isPlanar_and_simple :
    icosahedronMap.IsPlanarMap ∧ icosahedronMap.IsSimpleMap ∧
    icosahedronMap.numVertices = 12 ∧ icosahedronMap.numEdges = 30 ∧
    icosahedronMap.numFaces = 20 ∧ icosahedronMap.numComps = 1 := by
  -- 1. `vertOf d₁ = vertOf d₂ ↔ d₁.1 = d₂.1` (since `σ` preserves `.1` and cycles `.2` transitively).
  have hσ_fst : ∀ (k : ℕ) (d : Fin 12 × Fin 5), ((icosahedronMap.σ ^ k) d).1 = d.1 := by
    intro k d; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih
  have hvert_iff : ∀ d₁ d₂ : Fin 12 × Fin 5, icosahedronMap.vertOf d₁ = icosahedronMap.vertOf d₂ ↔ d₁.1 = d₂.1 := by
    intro d₁ d₂
    rw [CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨k, hk⟩; rw [← hk, hσ_fst]
    · intro hfst
      have h1 : icosahedronMap.σ.SameCycle (d₁.1, 0) d₁ := ⟨d₁.2.val, by simpa using ico_sigma_pow d₁.1 d₁.2⟩
      have h2 : icosahedronMap.σ.SameCycle (d₂.1, 0) d₂ := ⟨d₂.2.val, by simpa using ico_sigma_pow d₂.1 d₂.2⟩
      rw [← hfst] at h2
      exact (sameCycle_iff_exists_nat_pow _ _ _).mp (h1.symm.trans h2)
  have hS : icosahedronMap.IsSimpleMap := by
    refine ⟨fun d h => ico_simple_b.1 d ((hvert_iff d (icosahedronMap.α d)).mp h),
      fun d₁ d₂ h1 h2 => ico_simple_b.2 d₁ d₂ ((hvert_iff d₁ d₂).mp h1)
        ((hvert_iff (icosahedronMap.α d₁) (icosahedronMap.α d₂)).mp h2)⟩
  -- 2. `numVertices = 12` via bijection `Fin 12 ≃ icosahedronMap.Vertex`.
  have hV12 : icosahedronMap.numVertices = 12 := by
    unfold CombMap.numVertices numOrbits
    have hbij : Function.Bijective (fun v : Fin 12 => icosahedronMap.vertOf (v, 0)) := by
      constructor
      · intro v₁ v₂ h; exact (hvert_iff (v₁, 0) (v₂, 0)).mp h
      · intro q; obtain ⟨d, rfl⟩ := orbitOf_surjective icosahedronMap.σ q
        exact ⟨d.1, (hvert_iff (d.1, 0) d).mpr rfl⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  -- 3. `numEdges = 30` from `2 * E = |D| = 60`.
  have hE30 : icosahedronMap.numEdges = 30 := by
    have h := icosahedronMap.two_mul_numEdges_eq_card
    have h60 : Fintype.card (Fin 12 × Fin 5) = 60 := by decide
    omega
  -- 4. Every face orbit has size `3`, so `3 * F = 60 ⇒ F = 20`.
  have hF20 : icosahedronMap.numFaces = 20 := by
    have hfd3 : ∀ f : icosahedronMap.Face, icosahedronMap.faceDeg f = 3 := by
      intro f; obtain ⟨d, rfl⟩ := orbitOf_surjective icosahedronMap.φ f
      let φ := icosahedronMap.φ
      have hne01 : d ≠ φ d := (ico_face_order3 d).2.symm
      have hne12 : φ d ≠ φ (φ d) := fun h => hne01 (φ.injective h)
      have hne02 : d ≠ φ (φ d) := fun h => by
        have h3 := (ico_face_order3 d).1
        have h3' : φ (φ (φ d)) = d := by
          simpa only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h3
        rw [← h] at h3'; exact hne01 h3'.symm
      have hset : (Finset.univ.filter fun x => orbitOf φ x = orbitOf φ d) = {d, φ d, φ (φ d)} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbitOf_eq_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hsc
          obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow φ d x).mp hsc.symm
          have hmod : (φ ^ m) d = (φ ^ (m % 3)) d := by
            have hdiv : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
            have h3k : ∀ q : ℕ, (φ ^ (3 * q)) d = d := fun q => by
              induction q with
              | zero => rfl
              | succ q ihq =>
                rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, (ico_face_order3 d).1, ihq]
            calc (φ ^ m) d = (φ ^ (m % 3 + 3 * (m / 3))) d := by rw [add_comm, hdiv]
              _ = (φ ^ (m % 3)) ((φ ^ (3 * (m / 3))) d) := by rw [pow_add, Equiv.Perm.mul_apply]
              _ = (φ ^ (m % 3)) d := by rw [h3k]
          rw [← hm, hmod]
          have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hm3 with h0 | h1 | h2
          · left; rw [h0]; rfl
          · right; left; rw [h1]; simp
          · right; right; rw [h2]; simp [pow_two, Equiv.Perm.mul_apply]
        · rintro (rfl | rfl | rfl)
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact (sameCycle_apply φ d).symm
          · exact ((sameCycle_apply φ d).trans (sameCycle_apply φ (φ d))).symm
      unfold CombMap.faceDeg orbitSize
      rw [hset, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
    have hsum := icosahedronMap.sum_face_deg_eq_two_edges
    have h3F : 3 * icosahedronMap.numFaces = 2 * icosahedronMap.numEdges := by
      calc 3 * icosahedronMap.numFaces = ∑ _f : icosahedronMap.Face, 3 := by
            simp [CombMap.numFaces, numOrbits, mul_comm]
        _ = ∑ f : icosahedronMap.Face, icosahedronMap.faceDeg f := Finset.sum_congr rfl fun f _ => (hfd3 f).symm
        _ = 2 * icosahedronMap.numEdges := hsum
    omega
  -- 5. Connected (`numComps = 1`): every dart reaches `(0, 0)`.
  have hC1 : icosahedronMap.numComps = 1 := by
    have hrel_sameV : ∀ v : Fin 12, ∀ i j : Fin 5, icosahedronMap.compRel (v, i) (v, j) := by
      intro v i j
      exact icosahedronMap.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp ((hvert_iff (v, i) (v, j)).mpr rfl))
    have hrel_0 : ∀ d : Fin 12 × Fin 5, icosahedronMap.compRel d (0, 0) := by
      intro ⟨v, idx⟩
      have hstep : ∀ u : Fin 12, ∀ i : Fin 5,
          icosahedronMap.compRel (u, 0) ((icoAlphaFn (u, i)).1, 0) := fun u i =>
        Relation.EqvGen.trans _ (u, i) _ (hrel_sameV u 0 i)
          (Relation.EqvGen.trans _ (icoAlphaFn (u, i)) _ (icosahedronMap.compRel_α (u, i))
            (hrel_sameV _ _ 0))
      refine Relation.EqvGen.trans _ (v, 0) _ (hrel_sameV v idx 0) ?_
      rcases ico_reach0_b v with rfl | ⟨i, hi⟩ | ⟨i, j, hij⟩ | ⟨i, j, k, hijk⟩
      · exact Relation.EqvGen.refl _
      · exact hi ▸ hstep v i
      · exact Relation.EqvGen.trans _ _ _ (hstep v i) (hij ▸ hstep _ j)
      · exact Relation.EqvGen.trans _ _ _ (hstep v i)
          (Relation.EqvGen.trans _ _ _ (hstep _ j) (hijk ▸ hstep _ k))
    have hsub : Subsingleton icosahedronMap.Comp := ⟨fun c₁ c₂ => by
      obtain ⟨d₁, rfl⟩ := icosahedronMap.compOf_surjective c₁
      obtain ⟨d₂, rfl⟩ := icosahedronMap.compOf_surjective c₂
      exact icosahedronMap.compOf_eq_iff.mpr
        (Relation.EqvGen.trans _ (0, 0) _ (hrel_0 d₁) (Relation.EqvGen.symm _ _ (hrel_0 d₂)))⟩
    have hpos : 1 ≤ icosahedronMap.numComps := Fintype.card_pos_iff.mpr ⟨icosahedronMap.compOf (0, 0)⟩
    have hle1 : icosahedronMap.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  refine ⟨?_, hS, hV12, hE30, hF20, hC1⟩
  rw [CombMap.IsPlanarMap, CombMap.eulerChar, hV12, hE30, hF20, hC1]; norm_num

private lemma ico_outDeg_b :
    (List.finRange 12).all (fun v =>
      ((List.finRange 12).filter fun u => icosahedronAdjB v u).length == 5) = true := by decide

private lemma ico_six_digons_b :
    (icosahedronAdjB 0 1 && icosahedronAdjB 1 0 &&
     icosahedronAdjB 2 3 && icosahedronAdjB 3 2 &&
     icosahedronAdjB 4 5 && icosahedronAdjB 5 4 &&
     icosahedronAdjB 6 7 && icosahedronAdjB 7 6 &&
     icosahedronAdjB 8 9 && icosahedronAdjB 9 8 &&
     icosahedronAdjB 10 11 && icosahedronAdjB 11 10) = true := by decide

/-- **Theorem 1.3 Sharpness (12-Vertex Planar Bidirected Icosahedron):**
The explicit 12-vertex planar triangulation `icosahedronMap` (`V = 12, E = 30, F = 20`) supports
`icosahedronBidir` with `outDeg = 5` at every vertex and exact cycle-packing number `vcycNum = 6`
(`HasKDisjointDirCycles icosahedronBidir 6` and `¬ HasKDisjointDirCycles icosahedronBidir 7`). -/
theorem icosahedron_bidir_deltaOut_five_vcyc_six :
    icosahedronMap.IsPlanarMap ∧
    icosahedronMap.IsSimpleMap ∧
    (∀ v : Fin 12, outDeg icosahedronBidir v = 5) ∧
    HasKDisjointDirCycles icosahedronBidir 6 ∧
    ¬ HasKDisjointDirCycles icosahedronBidir 7 ∧
    vcycNum icosahedronBidir = 6 := by
  obtain ⟨hP, hS, _, _, _, _⟩ := icosahedronMap_isPlanar_and_simple
  have hdeg5 : ∀ v : Fin 12, outDeg icosahedronBidir v = 5 := by
    intro v
    have hlen : outDeg icosahedronBidir v =
        ((List.finRange 12).filter fun u => icosahedronAdjB v u).length := by
      unfold outDeg
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter _)]
      apply congrArg Finset.card
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_finRange]
      rfl
    rw [hlen]
    have h := List.all_eq_true.mp ico_outDeg_b v (List.mem_finRange v)
    simpa using h
  have h6 : HasKDisjointDirCycles icosahedronBidir 6 := by
    have hd := ico_six_digons_b
    simp only [Bool.and_eq_true] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h10⟩, h23⟩, h32⟩, h45⟩, h54⟩, h67⟩, h76⟩, h89⟩, h98⟩, h1011⟩, h1110⟩ := hd
    let C : Fin 6 → List (Fin 12) := ![[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11]]
    refine ⟨C, ?_, ?_⟩
    · intro i; fin_cases i
      · exact isDirCycle_digon h01 h10
      · exact isDirCycle_digon h23 h32
      · exact isDirCycle_digon h45 h54
      · exact isDirCycle_digon h67 h76
      · exact isDirCycle_digon h89 h98
      · exact isDirCycle_digon h1011 h1110
    · intro i j hij v hvi hvj
      fin_cases i <;> fin_cases j <;> simp [C] at hij hvi hvj <;> rcases hvi with rfl | rfl <;> simp at hvj
  have hnot7 : ¬ HasKDisjointDirCycles icosahedronBidir 7 := by
    intro h7
    have hle := hasKDisjointDirCycles_two_mul_le h7
    rw [Fintype.card_fin] at hle; omega
  exact ⟨hP, hS, hdeg5, h6, hnot7, vcycNum_eq_of_le_of_not_succ h6 hnot7⟩

end PlanarSixDigons

/-! ## Section 5: Theorem 1.2 — Unconditional All-`k` Bermond–Thomassen Closures & Octahedron Sharpness -/

section AllKBermondThomassen

/-- **Master All-`k` Bermond–Thomassen Theorem (`|E(U(D))| ≤ 3|V|`, Digons Allowed!):**
For every finite nonempty loopless digraph `D` whose underlying simple graph has at most `3 * |V|`
edges, and EVERY `k ≥ 1`, `δ⁺(D) ≥ 2 * k - 1` implies `HasKDisjointDirCycles D k`. -/
theorem bermond_thomassen_allK_of_edge_le_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (hedge : (underlyingGraph D).edgeFinset.card ≤ 3 * Fintype.card V)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  let n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have harc_lb : (2 * k - 1) * n ≤ (arcFinset D).card := by
    rw [← sum_outDeg_eq_arcFinset_card D]
    calc (2 * k - 1) * n = ∑ _v : V, (2 * k - 1) := by simp [n, mul_comm]
      _ ≤ ∑ v : V, outDeg D v := Finset.sum_le_sum fun v _ => hdeg v
  have hid := arcFinset_card_eq_underlying_add_digon D
  have hdig_le : (digonGraph D).edgeFinset.card ≤ (underlyingGraph D).edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono (digonGraph_le_underlyingGraph D))
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos D hdeg
    exact ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  · by_cases hk2 : k = 2
    · subst hk2
      exact bermond_thomassen_k2 D (fun v => by have := hdeg v; omega)
    · by_cases hk3 : k = 3
      · subst hk3
        -- At `k = 3`, `δ⁺ ≥ 5`, so `n ≥ 6` and `|E(G₂)| ≥ 5n - 3n = 2n > 2n - 3`: pick 2 disjoint digons + 1 cycle in remaining `n - 4` vertices!
        have hn6 : 6 ≤ n := by
          obtain ⟨v₀⟩ := ‹Nonempty V›
          have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
          have h5 := hdeg v₀; change 5 ≤ (Finset.univ.filter fun u => D.adj v₀ u).card at h5
          omega
        have hdig_lb : 2 * n ≤ (digonGraph D).edgeFinset.card := by omega
        obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < (digonGraph D).edgeFinset.card)
        induction he₁_eq : e₁ using Sym2.ind with
        | h x₁ y₁ =>
          rw [he₁_eq] at he₁
          have hxy₁ : D.adj x₁ y₁ ∧ D.adj y₁ x₁ := SimpleGraph.mem_edgeFinset.mp he₁
          have hne₁ : x₁ ≠ y₁ := fun h => D.loopless x₁ (h ▸ hxy₁.1)
          -- At most `1 + (n - 2) + (n - 2) = 2n - 3` digon edges touch `{x₁, y₁}`!
          let touch : Finset (Sym2 V) := (digonGraph D).edgeFinset.filter fun e => x₁ ∈ e ∨ y₁ ∈ e
          have htouch_sub : touch ⊆ insert s(x₁, y₁)
              (((Finset.univ.erase x₁).erase y₁).image (fun w => s(x₁, w)) ∪
               ((Finset.univ.erase x₁).erase y₁).image (fun w => s(y₁, w))) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heG, hxy⟩
            induction e using Sym2.ind with
            | h a b =>
              have hab : a ≠ b := (digonGraph D).ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
              rcases hxy with hx | hy
              · rcases Sym2.mem_iff.mp hx with rfl | rfl
                · by_cases hby : b = y₁
                  · subst hby; exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                      (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hby,
                        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩⟩, rfl⟩))
                · by_cases hay : a = y₁
                  · subst hay; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
                      (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hay,
                        Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩, Sym2.eq_swap⟩))
              · rcases Sym2.mem_iff.mp hy with rfl | rfl
                · by_cases hbx : b = x₁
                  · subst hbx; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm,
                        Finset.mem_erase.mpr ⟨hbx, Finset.mem_univ b⟩⟩, rfl⟩))
                · by_cases hax : a = x₁
                  · subst hax; exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab,
                        Finset.mem_erase.mpr ⟨hax, Finset.mem_univ a⟩⟩, Sym2.eq_swap⟩))
          have hrem_card : ((Finset.univ.erase x₁).erase y₁).card = n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne₁.symm, Finset.mem_univ y₁⟩),
              Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ]; omega
          have htouch_le : touch.card ≤ 2 * n - 3 := by
            have h1 := Finset.card_le_card htouch_sub
            have h2 := Finset.card_insert_le s(x₁, y₁)
              (((Finset.univ.erase x₁).erase y₁).image (fun w => s(x₁, w)) ∪
               ((Finset.univ.erase x₁).erase y₁).image (fun w => s(y₁, w)))
            have h3 := Finset.card_union_le
              (((Finset.univ.erase x₁).erase y₁).image (fun w => s(x₁, w)))
              (((Finset.univ.erase x₁).erase y₁).image (fun w => s(y₁, w)))
            have h4 : (((Finset.univ.erase x₁).erase y₁).image (fun w => s(x₁, w))).card ≤ n - 2 :=
              Finset.card_image_le.trans hrem_card.le
            have h5 : (((Finset.univ.erase x₁).erase y₁).image (fun w => s(y₁, w))).card ≤ n - 2 :=
              Finset.card_image_le.trans hrem_card.le
            omega
          have hex_disj : ∃ e₂ ∈ (digonGraph D).edgeFinset, e₂ ∉ touch := by
            by_contra hall; push Not at hall
            have := Finset.card_le_card (show (digonGraph D).edgeFinset ⊆ touch from hall)
            omega
          obtain ⟨e₂, he₂, he₂_not⟩ := hex_disj
          induction he₂_eq : e₂ using Sym2.ind with
          | h x₂ y₂ =>
            rw [he₂_eq] at he₂ he₂_not
            have hxy₂ : D.adj x₂ y₂ ∧ D.adj y₂ x₂ := SimpleGraph.mem_edgeFinset.mp he₂
            have hdisj12 : ∀ a ∈ ([x₁, y₁] : List V), ∀ b ∈ ([x₂, y₂] : List V), a ≠ b := by
              intro a ha b hb hab; subst hab; apply he₂_not
              refine Finset.mem_filter.mpr ⟨he₂, ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
              rcases ha with rfl | rfl
              · left; rcases hb with rfl | rfl; exact Sym2.mem_mk_left _ _; exact Sym2.mem_mk_right _ _
              · right; rcases hb with rfl | rfl; exact Sym2.mem_mk_left _ _; exact Sym2.mem_mk_right _ _
            -- Delete `S₄ = {x₁, y₁, x₂, y₂}` (`|S₄| ≤ 4`): remaining `W` has `≥ n - 4 ≥ 2` vertices and `δ⁺ ≥ 5 - 4 = 1`!
            let S₄ : Finset V := {x₁, y₁, x₂, y₂}
            have hS₄_le : S₄.card ≤ 4 := by
              calc S₄.card ≤ ({y₁, x₂, y₂} : Finset V).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({x₂, y₂} : Finset V).card + 1 + 1 := by linarith [Finset.card_insert_le y₁ {x₂, y₂}]
                _ ≤ ({y₂} : Finset V).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le x₂ {y₂}]
                _ = 4 := by simp
            let W : Finset V := Finset.univ \ S₄
            have hW_pos : 0 < W.card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
            obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hW_pos
            have : Nonempty {v : V // v ∈ W} := ⟨⟨w₀, hw₀⟩⟩
            have hdegW : ∀ u : {v : V // v ∈ W}, 1 ≤ outDeg (D.induce W) u := by
              intro u
              have hsub : (Finset.univ.filter fun w => D.adj u.1 w) ⊆
                  (Finset.univ.filter fun w => w ∈ W ∧ D.adj u.1 w) ∪ S₄ := by
                intro w hw
                by_cases hwS : w ∈ S₄
                · exact Finset.mem_union_right _ hwS
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩,
                      (Finset.mem_filter.mp hw).2⟩)
              have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              have h5 := hdeg u.1; change 5 ≤ (Finset.univ.filter fun w => D.adj u.1 w).card at h5
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun w => w ∈ W ∧ D.adj u.1 w).card)
              rcases (Finset.mem_filter.mp hw).2 with ⟨hwW, huw⟩
              exact Finset.card_pos.mpr ⟨⟨w, hwW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩
            obtain ⟨c₃', hc₃'⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce W) hdegW
            have hc₃_cyc : IsDirCycle D (c₃'.map Subtype.val) := by
              have hwm : ∀ l : List {v : V // v ∈ W},
                  IsDirWalk (D.induce W) l → IsDirWalk D (l.map Subtype.val) := by
                intro l; induction l with
                | nil => intro _; trivial
                | cons a t ih => cases t with | nil => intro _; trivial | cons b r => intro hw; exact ⟨hw.1, ih hw.2⟩
              rcases hc₃' with ⟨hne, hnd, hw, hl⟩
              refine ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map Subtype.val_injective,
                hwm c₃' hw, ?_⟩
              rw [List.getLast_map, List.head_map]; exact hl
            let C : Fin 3 → List V := ![[x₁, y₁], [x₂, y₂], c₃'.map Subtype.val]
            refine ⟨C, ?_, ?_⟩
            · intro i; fin_cases i
              · exact isDirCycle_digon hxy₁.1 hxy₁.2
              · exact isDirCycle_digon hxy₂.1 hxy₂.2
              · exact hc₃_cyc
            · intro i j hij v hvi hvj
              fin_cases i <;> fin_cases j <;> simp [C] at hij hvi hvj
              · exact hdisj12 v (by simp [hvi]) v (by simp [hvj]) rfl
              · rcases hvj with ⟨hvW, _⟩
                exact (Finset.mem_sdiff.mp hvW).2 (by simp only [S₄, Finset.mem_insert, Finset.mem_singleton]; tauto)
              · exact hdisj12 v (by simp [hvj]) v (by simp [hvi]) rfl
              · rcases hvj with ⟨hvW, _⟩
                exact (Finset.mem_sdiff.mp hvW).2 (by simp only [S₄, Finset.mem_insert, Finset.mem_singleton]; tauto)
              · rcases hvi with ⟨hvW, _⟩
                exact (Finset.mem_sdiff.mp hvW).2 (by simp only [S₄, Finset.mem_insert, Finset.mem_singleton]; tauto)
              · rcases hvi with ⟨hvW, _⟩
                exact (Finset.mem_sdiff.mp hvW).2 (by simp only [S₄, Finset.mem_insert, Finset.mem_singleton]; tauto)
      · -- `k ≥ 4`: `7n ≤ (2k - 1)n ≤ |A| ≤ 2|E| ≤ 6n`, vacuous!
        have hk4 : 4 ≤ k := by omega
        have h7n : 7 * n ≤ (2 * k - 1) * n := Nat.mul_le_mul_right n (by omega)
        omega

/-- **Theorem 1.2(1a) (All-`k` Planar Bermond–Thomassen, Arbitrary Digons!):**
For EVERY `k ≥ 1`, every finite nonempty simple planar digraph `D` (digons allowed) with
`δ⁺(D) ≥ 2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_allK_planar {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : M.Vertex, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  have hedge : (underlyingGraph D).edgeFinset.card ≤ 3 * Fintype.card M.Vertex := by
    calc (underlyingGraph D).edgeFinset.card
        ≤ M.toSimpleGraph.edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono hemb)
      _ = M.numEdges := (simpleMap_numEdges_eq_toSimpleGraph_card M hS).symm
      _ ≤ 3 * M.numVertices := CombMap.simple_planar_numEdges_le_three_mul M hP hS
  exact bermond_thomassen_allK_of_edge_le_three_mul D hedge hk hdeg

/-- **Theorem 1.2(1b) (All-`k` Toroidal Bermond–Thomassen, `genus ≤ 1`, Arbitrary Digons!):**
For EVERY `k ≥ 1`, every finite nonempty simple toroidal (`M.genus ≤ 1`) digraph `D` (digons
allowed) with `δ⁺(D) ≥ 2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_allK_toroidal {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hG : M.genus ≤ 1) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : M.Vertex, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  have hedge : (underlyingGraph D).edgeFinset.card ≤ 3 * Fintype.card M.Vertex := by
    calc (underlyingGraph D).edgeFinset.card
        ≤ M.toSimpleGraph.edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono hemb)
      _ = M.numEdges := (simpleMap_numEdges_eq_toSimpleGraph_card M hS).symm
      _ ≤ 3 * M.numVertices := simple_toroidal_numEdges_le_three_mul M hG hS
  exact bermond_thomassen_allK_of_edge_le_three_mul D hedge hk hdeg

/-- **Theorem 1.2(1c) (All-`k` `$K_5$-Minor-Free` Bermond–Thomassen, Arbitrary Digons!):**
For EVERY `k ≥ 1`, every finite nonempty `$K_5$-minor-free` digraph `D` (digons allowed) with
`δ⁺(D) ≥ 2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_allK_k5MinorFree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hfree : K5MinorFree (underlyingGraph D))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  have hedge : (underlyingGraph D).edgeFinset.card ≤ 3 * Fintype.card V := by
    by_cases hV3 : 3 ≤ Fintype.card V
    · exact (k5MinorFree_edgeFinset_card_le hfree hV3).trans (Nat.sub_le _ _)
    · have hle2 : Fintype.card V ≤ 2 := by omega
      have h1 := (edgeFinset_card_le_of_subset_card_le_two (H := underlyingGraph D) (W := Finset.univ)
        (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).2 (by simpa using hle2)
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
  exact bermond_thomassen_allK_of_edge_le_three_mul D hedge hk hdeg

/-- **Theorem 1.2(1d) (All-`k` Partial-`3`-Tree Bermond–Thomassen, Arbitrary Digons!):**
For EVERY `k ≥ 1`, every finite nonempty digraph `D` of underlying treewidth `≤ 3` (partial 3-tree,
digons allowed) with `δ⁺(D) ≥ 2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_allK_partialThreeTree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (h3 : IsPartialKTree (underlyingGraph D) 3)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k :=
  bermond_thomassen_allK_k5MinorFree D (isPartialKTree_no_completeMinor h3) hk hdeg

/-- **Theorem 1.2(2) (All-`k` Oriented Partial-`5`-Tree Bermond–Thomassen):**
For EVERY `k ≥ 1`, every finite nonempty oriented partial `5`-tree (`tw ≤ 5`) with
`δ⁺(D) ≥ 2 * k - 1` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_allK_partialFiveTree_oriented {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (hOr : ∀ u v : V, D.adj u v → ¬ D.adj v u)
    (h5 : IsPartialKTree (underlyingGraph D) 5)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos D hdeg
    exact ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  · by_cases hk2 : k = 2
    · subst hk2
      exact bermond_thomassen_k2 D (fun v => by have := hdeg v; omega)
    · -- `k ≥ 3`: `5n ≤ (2k - 1)n ≤ |A| = |E(U(D))| < 5n`, vacuous!
      have hlt := isPartialKTree_edgeFinset_card_lt (by omega : 1 ≤ 5) h5
      have hdig0 : (digonGraph D).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he; induction e using Sym2.ind with
        | h u v =>
          have h := SimpleGraph.mem_edgeFinset.mp he
          exact hOr u v h.1 h.2
      have hid := arcFinset_card_eq_underlying_add_digon D
      have harc_lb : 5 * Fintype.card V ≤ (arcFinset D).card := by
        rw [← sum_outDeg_eq_arcFinset_card D]
        calc 5 * Fintype.card V = ∑ _v : V, 5 := by simp [mul_comm]
          _ ≤ ∑ v : V, outDeg D v := Finset.sum_le_sum fun v _ => (by have := hdeg v; omega)
      omega

/-! ### Theorem 1.2(3): Explicit Eulerian Planar Octahedron Sharpness & Exact `2×` Integrality Gap -/

/-- Neighbor rotation table for the 6-vertex planar octahedron `K_{2,2,2}` (`Fin 6 × Fin 4`, 24 darts). -/
def octNeighbor (v : Fin 6) (i : Fin 4) : Fin 6 :=
  match v.val, i.val with
  | 0, 0 => 4 | 0, 1 => 2 | 0, 2 => 5 | 0, _ => 3
  | 1, 0 => 4 | 1, 1 => 3 | 1, 2 => 5 | 1, _ => 2
  | 2, 0 => 4 | 2, 1 => 1 | 2, 2 => 5 | 2, _ => 0
  | 3, 0 => 4 | 3, 1 => 0 | 3, 2 => 5 | 3, _ => 1
  | 4, 0 => 0 | 4, 1 => 3 | 4, 2 => 1 | 4, _ => 2
  | _, 0 => 0 | _, 1 => 2 | _, 2 => 1 | _, _ => 3

def octPortOf (u v : Fin 6) : Fin 4 :=
  if octNeighbor u 0 == v then 0
  else if octNeighbor u 1 == v then 1
  else if octNeighbor u 2 == v then 2
  else 3

def octAlphaFn (d : Fin 6 × Fin 4) : Fin 6 × Fin 4 :=
  (octNeighbor d.1 d.2, octPortOf (octNeighbor d.1 d.2) d.1)

def octSigmaFn (d : Fin 6 × Fin 4) : Fin 6 × Fin 4 :=
  (d.1, ⟨(d.2.val + 1) % 4, Nat.mod_lt _ (by omega)⟩)

private lemma octAlpha_invol : ∀ d : Fin 6 × Fin 4, octAlphaFn (octAlphaFn d) = d := by decide
private lemma octAlpha_ne : ∀ d : Fin 6 × Fin 4, octAlphaFn d ≠ d := by decide
private lemma octSigma_inv : ∀ d : Fin 6 × Fin 4,
    octSigmaFn (d.1, ⟨(d.2.val + 3) % 4, Nat.mod_lt _ (by omega)⟩) = d := by decide
private lemma octSigma_inv' : ∀ d : Fin 6 × Fin 4,
    ((octSigmaFn d).1, ⟨((octSigmaFn d).2.val + 3) % 4, Nat.mod_lt _ (by omega)⟩) = d := by decide

/-- Explicit 24-dart planar combinatorial map `CombMap (Fin 6 × Fin 4)` of the octahedron `K_{2,2,2}`
(`V = 6, E = 12, F = 8, χ = 2, C = 1`). -/
def octahedronMap : CombMap (Fin 6 × Fin 4) where
  α := ⟨octAlphaFn, octAlphaFn, octAlpha_invol, octAlpha_invol⟩
  σ := ⟨octSigmaFn, fun d => (d.1, ⟨(d.2.val + 3) % 4, Nat.mod_lt _ (by omega)⟩),
        octSigma_inv', octSigma_inv⟩
  α_invol := octAlpha_invol
  α_ne := octAlpha_ne

/-- Boolean adjacency matrix of the Eulerian planar octahedron orientation `D_oct`:
equatorial 4-cycle `0 → 2 → 1 → 3 → 0`, north pole `4 → {0, 1}, {2, 3} → 4`,
south pole `5 → {2, 3}, {0, 1} → 5`. -/
def octEulerAdjB (u v : Fin 6) : Bool :=
  match u.val with
  | 0 => v.val == 2 || v.val == 5
  | 1 => v.val == 3 || v.val == 5
  | 2 => v.val == 1 || v.val == 4
  | 3 => v.val == 0 || v.val == 4
  | 4 => v.val == 0 || v.val == 1
  | _ => v.val == 2 || v.val == 3

/-- The 6-vertex Eulerian planar octahedron orientation `D_oct` (`δ⁺ = δ⁻ = 2`, `ν_cyc = 1`,
`ν_cyc* = 2`). -/
def octahedronEulerian : Digraph (Fin 6) where
  adj u v := octEulerAdjB u v = true
  loopless v := by fin_cases v <;> decide

private lemma oct_face_order3 :
    ∀ d : Fin 6 × Fin 4, (octahedronMap.φ ^ 3) d = d ∧ octahedronMap.φ d ≠ d := by decide

private lemma oct_sigma_pow (v : Fin 6) (i : Fin 4) :
    (octahedronMap.σ ^ i.val) (v, 0) = (v, i) := by
  fin_cases v <;> fin_cases i <;> decide

private lemma oct_simple_b :
    (∀ d : Fin 6 × Fin 4, d.1 ≠ (octAlphaFn d).1) ∧
    (∀ d₁ d₂ : Fin 6 × Fin 4, d₁.1 = d₂.1 → (octAlphaFn d₁).1 = (octAlphaFn d₂).1 → d₁ = d₂) := by
  decide

private lemma oct_reach0_b :
    ∀ v : Fin 6,
      v = 0 ∨
      (∃ i : Fin 4, (octAlphaFn (v, i)).1 = 0) ∨
      (∃ i j : Fin 4, (octAlphaFn ((octAlphaFn (v, i)).1, j)).1 = 0) := by
  decide

private lemma octahedronMap_isPlanar_and_simple :
    octahedronMap.IsPlanarMap ∧ octahedronMap.IsSimpleMap := by
  have hσ_fst : ∀ (k : ℕ) (d : Fin 6 × Fin 4), ((octahedronMap.σ ^ k) d).1 = d.1 := by
    intro k d; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih
  have hvert_iff : ∀ d₁ d₂ : Fin 6 × Fin 4, octahedronMap.vertOf d₁ = octahedronMap.vertOf d₂ ↔ d₁.1 = d₂.1 := by
    intro d₁ d₂
    rw [CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨k, hk⟩; rw [← hk, hσ_fst]
    · intro hfst
      have h1 : octahedronMap.σ.SameCycle (d₁.1, 0) d₁ := ⟨d₁.2.val, by simpa using oct_sigma_pow d₁.1 d₁.2⟩
      have h2 : octahedronMap.σ.SameCycle (d₂.1, 0) d₂ := ⟨d₂.2.val, by simpa using oct_sigma_pow d₂.1 d₂.2⟩
      rw [← hfst] at h2
      exact (sameCycle_iff_exists_nat_pow _ _ _).mp (h1.symm.trans h2)
  have hS : octahedronMap.IsSimpleMap :=
    ⟨fun d h => oct_simple_b.1 d ((hvert_iff d (octahedronMap.α d)).mp h),
     fun d₁ d₂ h1 h2 => oct_simple_b.2 d₁ d₂ ((hvert_iff d₁ d₂).mp h1)
       ((hvert_iff (octahedronMap.α d₁) (octahedronMap.α d₂)).mp h2)⟩
  have hV6 : octahedronMap.numVertices = 6 := by
    unfold CombMap.numVertices numOrbits
    have hbij : Function.Bijective (fun v : Fin 6 => octahedronMap.vertOf (v, 0)) :=
      ⟨fun v₁ v₂ h => (hvert_iff (v₁, 0) (v₂, 0)).mp h,
       fun q => by obtain ⟨d, rfl⟩ := orbitOf_surjective octahedronMap.σ q; exact ⟨d.1, (hvert_iff (d.1, 0) d).mpr rfl⟩⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hE12 : octahedronMap.numEdges = 12 := by
    have h := octahedronMap.two_mul_numEdges_eq_card
    have h24 : Fintype.card (Fin 6 × Fin 4) = 24 := by decide
    omega
  have hF8 : octahedronMap.numFaces = 8 := by
    have hfd3 : ∀ f : octahedronMap.Face, octahedronMap.faceDeg f = 3 := by
      intro f; obtain ⟨d, rfl⟩ := orbitOf_surjective octahedronMap.φ f
      let φ := octahedronMap.φ
      have hne01 : d ≠ φ d := (oct_face_order3 d).2.symm
      have hne12 : φ d ≠ φ (φ d) := fun h => hne01 (φ.injective h)
      have hne02 : d ≠ φ (φ d) := fun h => by
        have h3 := (oct_face_order3 d).1
        have h3' : φ (φ (φ d)) = d := by
          simpa only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h3
        rw [← h] at h3'; exact hne01 h3'.symm
      have hset : (Finset.univ.filter fun x => orbitOf φ x = orbitOf φ d) = {d, φ d, φ (φ d)} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbitOf_eq_iff,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hsc
          obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow φ d x).mp hsc.symm
          have hmod : (φ ^ m) d = (φ ^ (m % 3)) d := by
            have hdiv : 3 * (m / 3) + m % 3 = m := Nat.div_add_mod m 3
            have h3k : ∀ q : ℕ, (φ ^ (3 * q)) d = d := fun q => by
              induction q with
              | zero => rfl
              | succ q ihq => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, (oct_face_order3 d).1, ihq]
            calc (φ ^ m) d = (φ ^ (m % 3 + 3 * (m / 3))) d := by rw [add_comm, hdiv]
              _ = (φ ^ (m % 3)) ((φ ^ (3 * (m / 3))) d) := by rw [pow_add, Equiv.Perm.mul_apply]
              _ = (φ ^ (m % 3)) d := by rw [h3k]
          rw [← hm, hmod]
          have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hm3 with h0 | h1 | h2
          · left; rw [h0]; rfl
          · right; left; rw [h1]; simp
          · right; right; rw [h2]; simp [pow_two, Equiv.Perm.mul_apply]
        · rintro (rfl | rfl | rfl)
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact (sameCycle_apply φ d).symm
          · exact ((sameCycle_apply φ d).trans (sameCycle_apply φ (φ d))).symm
      unfold CombMap.faceDeg orbitSize
      rw [hset, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
    have hsum := octahedronMap.sum_face_deg_eq_two_edges
    have h3F : 3 * octahedronMap.numFaces = 2 * octahedronMap.numEdges := by
      calc 3 * octahedronMap.numFaces = ∑ _f : octahedronMap.Face, 3 := by
            simp [CombMap.numFaces, numOrbits, mul_comm]
        _ = ∑ f : octahedronMap.Face, octahedronMap.faceDeg f := Finset.sum_congr rfl fun f _ => (hfd3 f).symm
        _ = 2 * octahedronMap.numEdges := hsum
    omega
  have hC1 : octahedronMap.numComps = 1 := by
    have hrel_sameV : ∀ v : Fin 6, ∀ i j : Fin 4, octahedronMap.compRel (v, i) (v, j) := fun v i j =>
      octahedronMap.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp ((hvert_iff (v, i) (v, j)).mpr rfl))
    have hrel_0 : ∀ d : Fin 6 × Fin 4, octahedronMap.compRel d (0, 0) := by
      intro ⟨v, idx⟩
      have hstep : ∀ u : Fin 6, ∀ i : Fin 4,
          octahedronMap.compRel (u, 0) ((octAlphaFn (u, i)).1, 0) := fun u i =>
        Relation.EqvGen.trans _ (u, i) _ (hrel_sameV u 0 i)
          (Relation.EqvGen.trans _ (octAlphaFn (u, i)) _ (octahedronMap.compRel_α (u, i))
            (hrel_sameV _ _ 0))
      refine Relation.EqvGen.trans _ (v, 0) _ (hrel_sameV v idx 0) ?_
      rcases oct_reach0_b v with rfl | ⟨i, hi⟩ | ⟨i, j, hij⟩
      · exact Relation.EqvGen.refl _
      · exact hi ▸ hstep v i
      · exact Relation.EqvGen.trans _ _ _ (hstep v i) (hij ▸ hstep _ j)
    have hsub : Subsingleton octahedronMap.Comp := ⟨fun c₁ c₂ => by
      obtain ⟨d₁, rfl⟩ := octahedronMap.compOf_surjective c₁
      obtain ⟨d₂, rfl⟩ := octahedronMap.compOf_surjective c₂
      exact octahedronMap.compOf_eq_iff.mpr
        (Relation.EqvGen.trans _ (0, 0) _ (hrel_0 d₁) (Relation.EqvGen.symm _ _ (hrel_0 d₂)))⟩
    have hpos : 1 ≤ octahedronMap.numComps := Fintype.card_pos_iff.mpr ⟨octahedronMap.compOf (0, 0)⟩
    have hle1 : octahedronMap.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  refine ⟨?_, hS⟩
  rw [CombMap.IsPlanarMap, CombMap.eulerChar, hV6, hE12, hF8, hC1]; norm_num

private lemma oct_oriented_b :
    ∀ u v : Fin 6, !(octEulerAdjB u v && octEulerAdjB v u) = true := by decide

private lemma oct_eulerian_b :
    (∀ v : Fin 6, ((List.finRange 6).filter fun u => octEulerAdjB v u).length = 2) ∧
    (∀ v : Fin 6, ((List.finRange 6).filter fun u => octEulerAdjB u v).length = 2) := by decide

private lemma oct_tri_list_b :
    ∀ a b c : Fin 6,
      octEulerAdjB a b = true → octEulerAdjB b c = true → octEulerAdjB c a = true →
      ({a, b, c} : Finset (Fin 6)) = {4, 0, 2} ∨
      ({a, b, c} : Finset (Fin 6)) = {4, 1, 3} ∨
      ({a, b, c} : Finset (Fin 6)) = {5, 2, 1} ∨
      ({a, b, c} : Finset (Fin 6)) = {5, 3, 0} := by decide

private lemma oct_four_tris_disj_fail_b :
    ∀ T₁ ∈ ([({4, 0, 2} : Finset (Fin 6)), {4, 1, 3}, {5, 2, 1}, {5, 3, 0}]),
    ∀ T₂ ∈ ([({4, 0, 2} : Finset (Fin 6)), {4, 1, 3}, {5, 2, 1}, {5, 3, 0}]),
      ¬ Disjoint T₁ T₂ := by decide

/-- **Theorem 1.2(3) (Eulerian Planar Octahedron Sharpness & Exact `2×` Integrality Gap):**
The explicit 6-vertex Eulerian planar octahedron `octahedronEulerian` (`δ⁺ = δ⁻ = 2`, embedded in
the planar triangulation `octahedronMap`) satisfies:
- `IsOriented` (`∀ u v, adj u v → ¬ adj v u`),
- `∀ v, outDeg = 2 ∧ inDeg = 2`,
- `HasKDisjointDirCycles octahedronEulerian 1` and `¬ HasKDisjointDirCycles octahedronEulerian 2`
  (`vcycNum octahedronEulerian = 1`),
- AND `CyclePacking.nuCycStar octahedronEulerian = 2` (exact `2×` integrality gap against Ai–Yi's
  fractional cycle packing!). -/
theorem octahedron_eulerian_sharp_gap :
    octahedronMap.IsPlanarMap ∧
    octahedronMap.IsSimpleMap ∧
    (∀ u v : Fin 6, octahedronEulerian.adj u v → ¬ octahedronEulerian.adj v u) ∧
    (∀ v : Fin 6, outDeg octahedronEulerian v = 2 ∧ inDeg octahedronEulerian v = 2) ∧
    HasKDisjointDirCycles octahedronEulerian 1 ∧
    ¬ HasKDisjointDirCycles octahedronEulerian 2 ∧
    vcycNum octahedronEulerian = 1 ∧
    DATG.Core.CyclePacking.nuCycStar octahedronEulerian = 2 := by
  obtain ⟨hP, hS⟩ := octahedronMap_isPlanar_and_simple
  have hOr : ∀ u v : Fin 6, octahedronEulerian.adj u v → ¬ octahedronEulerian.adj v u := by
    intro u v huv hvu
    have h := oct_oriented_b u v
    simp [octahedronEulerian] at huv hvu
    simp [huv, hvu] at h
  have hdeg : ∀ v : Fin 6, outDeg octahedronEulerian v = 2 ∧ inDeg octahedronEulerian v = 2 := by
    intro v
    have ho : outDeg octahedronEulerian v = ((List.finRange 6).filter fun u => octEulerAdjB v u).length := by
      unfold outDeg
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_finRange]
      rfl
    have hi : inDeg octahedronEulerian v = ((List.finRange 6).filter fun u => octEulerAdjB u v).length := by
      unfold inDeg
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 6).filter _)]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_finRange]
      rfl
    rw [ho, hi]
    exact ⟨oct_eulerian_b.1 v, oct_eulerian_b.2 v⟩
  -- Every directed cycle in `octahedronEulerian` has length `≥ 3` (since oriented).
  have hcyc_len3 : ∀ c : List (Fin 6), IsDirCycle octahedronEulerian c → 3 ≤ c.length := by
    intro c ⟨hne, hnd, hw, hcl⟩
    have h2 := dicycle_length_ge_two ⟨hne, hnd, hw, hcl⟩
    by_contra hlt
    have heq2 : c.length = 2 := by omega
    match c, heq2 with
    | [a, b], _ =>
      simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.head_cons] at hw hcl
      exact hOr a b hw.1 hcl
  have hC1_402 : IsDirCycle octahedronEulerian [4, 0, 2] :=
    ⟨List.cons_ne_nil _ _, by decide,
      ⟨by change octEulerAdjB 4 0 = true; decide, by change octEulerAdjB 0 2 = true; decide, trivial⟩,
      by change octEulerAdjB 2 4 = true; decide⟩
  have hC1_413 : IsDirCycle octahedronEulerian [4, 1, 3] :=
    ⟨List.cons_ne_nil _ _, by decide,
      ⟨by change octEulerAdjB 4 1 = true; decide, by change octEulerAdjB 1 3 = true; decide, trivial⟩,
      by change octEulerAdjB 3 4 = true; decide⟩
  have hC1_521 : IsDirCycle octahedronEulerian [5, 2, 1] :=
    ⟨List.cons_ne_nil _ _, by decide,
      ⟨by change octEulerAdjB 5 2 = true; decide, by change octEulerAdjB 2 1 = true; decide, trivial⟩,
      by change octEulerAdjB 1 5 = true; decide⟩
  have hC1_530 : IsDirCycle octahedronEulerian [5, 3, 0] :=
    ⟨List.cons_ne_nil _ _, by decide,
      ⟨by change octEulerAdjB 5 3 = true; decide, by change octEulerAdjB 3 0 = true; decide, trivial⟩,
      by change octEulerAdjB 0 5 = true; decide⟩
  have hhas1 : HasKDisjointDirCycles octahedronEulerian 1 :=
    ⟨fun _ => [4, 0, 2], fun _ => hC1_402, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  have hnot2 : ¬ HasKDisjointDirCycles octahedronEulerian 2 := by
    rintro ⟨C, hC, hdisj⟩
    have hlen0 := hcyc_len3 (C 0) (hC 0)
    have hlen1 := hcyc_len3 (C 1) (hC 1)
    have hdisjS : Disjoint (C 0).toFinset (C 1).toFinset := Finset.disjoint_left.mpr fun v h0 h1 =>
      hdisj 0 1 (by decide) v (List.mem_toFinset.mp h0) (List.mem_toFinset.mp h1)
    have hsum_le : (C 0).toFinset.card + (C 1).toFinset.card ≤ 6 := by
      rw [← Finset.card_union_of_disjoint hdisjS]
      exact (Finset.card_le_univ _).trans (by decide)
    rcases hC 0 with ⟨hne0, hnd0, hw0, hcl0⟩
    rcases hC 1 with ⟨hne1, hnd1, hw1, hcl1⟩
    rw [List.toFinset_card_of_nodup hnd0, List.toFinset_card_of_nodup hnd1] at hsum_le
    have h3_0 : (C 0).length = 3 := by omega
    have h3_1 : (C 1).length = 3 := by omega
    have hmem_tris : ∀ c : List (Fin 6), IsDirCycle octahedronEulerian c → c.length = 3 →
        c.toFinset ∈ ([({4, 0, 2} : Finset (Fin 6)), {4, 1, 3}, {5, 2, 1}, {5, 3, 0}]) := by
      intro c ⟨_, _, hw, hcl⟩ hl3
      match c, hl3 with
      | [a, b, d], _ =>
        simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
          List.getLast_singleton, List.head_cons] at hw hcl
        have hset : ([a, b, d] : List (Fin 6)).toFinset = {a, b, d} := by simp
        rw [hset]
        have hor := oct_tri_list_b a b d hw.1 hw.2.1 hcl
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact hor
    have hm0 := hmem_tris (C 0) ⟨hne0, hnd0, hw0, hcl0⟩ h3_0
    have hm1 := hmem_tris (C 1) ⟨hne1, hnd1, hw1, hcl1⟩ h3_1
    exact oct_four_tris_disj_fail_b (C 0).toFinset hm0 (C 1).toFinset hm1 hdisjS
  have hvcyc1 : vcycNum octahedronEulerian = 1 := vcycNum_eq_of_le_of_not_succ hhas1 hnot2
  -- Exact fractional cycle packing value `CyclePacking.nuCycStar octahedronEulerian = 2`!
  have hnuStar : DATG.Core.CyclePacking.nuCycStar octahedronEulerian = 2 := by
    have hduality := (DATG.Core.CyclePacking.ai_yi_fractional_cycle_packing_ge
      octahedronEulerian 2 (by omega) (fun v => (hdeg v).1.ge)).1
    -- Upper bound `nuCycStar = tauFvsStar ≤ 2` via uniform `x ≡ 1 / 3` fractional FVS (every cycle has `≥ 3` vertices).
    have hle2 : DATG.Core.CyclePacking.tauFvsStar octahedronEulerian ≤ 2 := by
      unfold DATG.Core.CyclePacking.tauFvsStar DATG.Core.DPCG.tauStar
      refine csInf_le ⟨0, by
        rintro s ⟨x, hx, rfl⟩; exact Finset.sum_nonneg fun v _ => hx.1 v⟩ ?_
      refine ⟨fun _ => (1 / 3 : ℝ), ⟨fun _ => by norm_num, fun C => ?_⟩, by norm_num⟩
      rcases C.2 with ⟨c, hc, hS⟩
      have hlen := hcyc_len3 c ((isDirCycle_iff_cyclePacking octahedronEulerian c).mpr hc)
      rcases hc with ⟨_, hnd, _, _⟩
      have hcard3 : 3 ≤ C.1.card := by rw [← hS, List.toFinset_card_of_nodup hnd]; exact hlen
      change (1 : ℝ) ≤ ∑ v : Fin 6, DATG.Core.CyclePacking.cycleIncidence octahedronEulerian C v * (1 / 3 : ℝ)
      simp only [DATG.Core.CyclePacking.cycleIncidence, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hcardR : (3 : ℝ) ≤ (C.1.card : ℝ) := by exact_mod_cast hcard3
      linarith
    -- Lower bound `2 ≤ nuCycStar` via weight `1 / 2` on the 4 directed 3-cycles `{4,0,2}, {4,1,3}, {5,2,1}, {5,3,0}`!
    have hge2 : (2 : ℝ) ≤ DATG.Core.CyclePacking.tauFvsStar octahedronEulerian := by
      let S₁ : Finset (Fin 6) := {4, 0, 2}
      let S₂ : Finset (Fin 6) := {4, 1, 3}
      let S₃ : Finset (Fin 6) := {5, 2, 1}
      let S₄ : Finset (Fin 6) := {5, 3, 0}
      let C₁ : DATG.Core.CyclePacking.CycleSet octahedronEulerian :=
        ⟨S₁, [4, 0, 2], (isDirCycle_iff_cyclePacking _ _).mp hC1_402, by decide⟩
      let C₂ : DATG.Core.CyclePacking.CycleSet octahedronEulerian :=
        ⟨S₂, [4, 1, 3], (isDirCycle_iff_cyclePacking _ _).mp hC1_413, by decide⟩
      let C₃ : DATG.Core.CyclePacking.CycleSet octahedronEulerian :=
        ⟨S₃, [5, 2, 1], (isDirCycle_iff_cyclePacking _ _).mp hC1_521, by decide⟩
      let C₄ : DATG.Core.CyclePacking.CycleSet octahedronEulerian :=
        ⟨S₄, [5, 3, 0], (isDirCycle_iff_cyclePacking _ _).mp hC1_530, by decide⟩
      unfold DATG.Core.CyclePacking.tauFvsStar DATG.Core.DPCG.tauStar
      have hne_cov : {s : ℝ | ∃ x : Fin 6 → ℝ,
          DATG.Core.DPCG.IsCover (DATG.Core.CyclePacking.cycleIncidence octahedronEulerian) x ∧
          s = ∑ v : Fin 6, x v}.Nonempty := by
        refine ⟨6, fun _ => 1, ⟨fun _ => zero_le_one, fun C => ?_⟩, by norm_num⟩
        rcases C.2 with ⟨c, ⟨hne, _, _, _⟩, hS⟩
        change (1 : ℝ) ≤ ∑ v : Fin 6, DATG.Core.CyclePacking.cycleIncidence octahedronEulerian C v * 1
        simp only [mul_one, DATG.Core.CyclePacking.cycleIncidence, Finset.sum_boole,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hpos : 1 ≤ C.1.card := Finset.card_pos.mpr ⟨c.head hne, hS ▸ List.mem_toFinset.mpr (List.head_mem hne)⟩
        exact_mod_cast hpos
      refine le_csInf hne_cov ?_
      rintro s ⟨x, hx, rfl⟩
      have hsum_C : ∀ C : DATG.Core.CyclePacking.CycleSet octahedronEulerian,
          (1 : ℝ) ≤ ∑ v ∈ C.1, x v := fun C => by
        have h1 := hx.2 C
        have hm : DATG.Core.DPCG.matVec (DATG.Core.CyclePacking.cycleIncidence octahedronEulerian) x C =
            ∑ v ∈ C.1, x v := by
          simp only [DATG.Core.DPCG.matVec, DATG.Core.CyclePacking.cycleIncidence, ite_mul, one_mul, zero_mul]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        linarith
      have h1 := hsum_C C₁; have h2 := hsum_C C₂; have h3 := hsum_C C₃; have h4 := hsum_C C₄
      have hs1 : ∑ v ∈ C₁.1, x v = x 4 + x 0 + x 2 := by
        change ∑ v ∈ ({4, 0, 2} : Finset (Fin 6)), x v = _; simp [add_assoc]
      have hs2 : ∑ v ∈ C₂.1, x v = x 4 + x 1 + x 3 := by
        change ∑ v ∈ ({4, 1, 3} : Finset (Fin 6)), x v = _; simp [add_assoc]
      have hs3 : ∑ v ∈ C₃.1, x v = x 5 + x 2 + x 1 := by
        change ∑ v ∈ ({5, 2, 1} : Finset (Fin 6)), x v = _; simp [add_assoc]
      have hs4 : ∑ v ∈ C₄.1, x v = x 5 + x 3 + x 0 := by
        change ∑ v ∈ ({5, 3, 0} : Finset (Fin 6)), x v = _; simp [add_assoc]
      have htot : ∑ v : Fin 6, x v = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
        simp [Fin.sum_univ_succ]; ring
      linarith
    linarith
  exact ⟨hP, hS, hOr, hdeg, hhas1, hnot2, hvcyc1, hnuStar⟩

end AllKBermondThomassen

end DATG.Targets.BT
