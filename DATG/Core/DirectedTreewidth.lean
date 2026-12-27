/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.DPCG
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# DATG.Core.DirectedTreewidth — Inductive `k`-Trees, Markov-Tree Gluing, Clique-Extension Automata & Block Coupling

Pure, maximum-generality treewidth, chordal-orientation, Markov-tree random forest gluing,
finite clique-extension `(p, b)`-dicoloring automaton, and cut-vertex random-DAG coupling engine
for Directed Arithmetic Tensor Geometry (DATG) — zero conjecture-specific specializations:

1. **Inductive `k`-Trees, Partial `k`-Trees, Tree Decompositions & Chordality**:
   - `IsKTree`, `IsPartialKTree`, `HasTreeDecomp`.
   - `kTree_clique_extends_to_kClique`, `isPartialKTree_induce`, `isPartialKTree_hasTreeDecomp`.
   - `isPartialKTree_degenerate`, `isPartialKTree_colorable`.
   - `kTree_chordal_directedCycle_has_triangle`, `kTree_isAcyclic_iff_no_dirTriangle`,
     and `partialKTree_embed_oriented_kTree`.
2. **Consistent Clique-Tree / Markov-Tree Random Forest Gluing Engine (`2`-Trees)**:
   - `HasRandomDAGOn`, `HasRandomDAG`, and exact bridges with `HoleRotation.Digraph.HasFracAcyclicCover`
     and weighted stability via `DPCG.vonNeumann_minimax`.
   - `isAcyclic_of_rank_monotone`.
   - `twoTree_consistent_forest_distribution`: exact vertex marginals & edge joint probabilities
     supported strictly on triangle-free induced subgraphs (acyclic in every orientation).
   - `partialTwoTree_multilabel_forest_law` & `partialTwoTree_randomDAG_two_thirds`.
3. **Finite Clique-Extension Automaton for `(p, b)`-Dicolorings on `k`-Trees**:
   - `HasPBDicoloring`, `hasRandomDAG_of_hasPBDicoloring`, `hasFracAcyclicCover_of_hasPBDicoloring`.
   - `kTree_cliqueExtension_dicoloring`: general invariant-closure theorem lifting any inhabited,
     valid, extension-closed `k`-clique state invariant to `(p, b)`-dicolorings of EVERY
     orientation of EVERY finite partial `k`-tree.
4. **Cut-Vertex / Block-Tree Random-DAG Coupling Lemma**:
   - `cutVertex_randomDAG_gluing`: marginal thinning at a cut vertex + conditional bit coupling
     preserving arbitrary random-DAG marginal floor `p ∈ (0, 1]`.
-/

namespace DATG.Core.DirectedTreewidth

open DATG.Core.HoleRotation
open scoped BigOperators Classical

/-! ## Section 1: Inductive `k`-Trees, Partial `k`-Trees, Tree Decompositions & Chordality -/

section KTrees

variable {V : Type*}

/-- Underlying simple graph of a loopless digraph (`u ~ v` iff `u → v` or `v → u`). -/
def digraphUnderlying (D : Digraph V) : SimpleGraph V where
  Adj u v := D.undirAdj u v
  symm := ⟨fun _ _ h => D.undirAdj_symm h⟩
  loopless := ⟨fun v h => D.undirAdj_irrefl v h⟩

/-- A finite simple graph `G` is a `k`-tree if it admits a simplicial elimination ordering
`ord : Fin (Fintype.card V) ≃ V` such that for every `i`, the earlier neighbors of `ord i`
form a clique of size `min i.val k`. -/
def IsKTree [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ ord : Fin (Fintype.card V) ≃ V,
    ∀ i : Fin (Fintype.card V),
      (∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
        G.Adj (ord j₁) (ord i) → G.Adj (ord j₂) (ord i) → G.Adj (ord j₁) (ord j₂)) ∧
      (Finset.univ.filter (fun j : Fin (Fintype.card V) =>
        j < i ∧ G.Adj (ord j) (ord i))).card = min i.val k

/-- A finite simple graph `G` is a partial `k`-tree if it is a spanning subgraph of a `k`-tree. -/
def IsPartialKTree [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, IsKTree H k ∧ G ≤ H

/-- A finite tree decomposition of width `≤ k`: a finite tree `tr` with vertex bags of size
`≤ k + 1` covering all vertices and edges and satisfying the running-intersection property. -/
def HasTreeDecomp [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (tr : SimpleGraph T) (bag : T → Finset V),
    tr.IsTree ∧
    (∀ t : T, (bag t).card ≤ k + 1) ∧
    (∀ v : V, ∃ t : T, v ∈ bag t) ∧
    (∀ u v : V, G.Adj u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v : V, (tr.induce {t : T | v ∈ bag t}).Connected)

/-- Every `k`-tree is a partial `k`-tree. -/
lemma isPartialKTree_of_isKTree [Fintype V] {G : SimpleGraph V} {k : ℕ} (h : IsKTree G k) :
    IsPartialKTree G k :=
  ⟨G, h, le_rfl⟩

/-- Spanning subgraphs of partial `k`-trees are partial `k`-trees. -/
lemma isPartialKTree_mono [Fintype V] {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (hle : G₁ ≤ G₂) (h : IsPartialKTree G₂ k) : IsPartialKTree G₁ k := by
  rcases h with ⟨H, hH, h2H⟩
  exact ⟨H, hH, hle.trans h2H⟩

/-- Every nonempty induced subgraph of a partial `k`-tree has a vertex of degree `≤ k`. -/
theorem isPartialKTree_degenerate [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsPartialKTree G k) (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ k := by
  rcases hG with ⟨H, ⟨ord, hord⟩, hGH⟩
  have hImg : (S.image ord.symm).Nonempty := hS.image ord.symm
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S ord.symm hS
  refine ⟨i, hi_mem, ?_⟩
  let idx := ord.symm i
  have hord_idx : ord idx = i := ord.apply_symm_apply i
  have hsub : (S.filter (G.Adj i)).image ord.symm ⊆
      Finset.univ.filter (fun j : Fin (Fintype.card V) => j < idx ∧ H.Adj (ord j) (ord idx)) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨huS, hiu⟩
    have hne : u ≠ i := (G.ne_of_adj hiu).symm
    have hle : ord.symm u ≤ idx := hi_max u huS
    have hlt : ord.symm u < idx := lt_of_le_of_ne hle (fun h => hne (ord.symm.injective h))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
    rw [ord.apply_symm_apply, hord_idx]
    exact hGH hiu.symm
  have hcard_eq : ((S.filter (G.Adj i)).image ord.symm).card = (S.filter (G.Adj i)).card :=
    Finset.card_image_of_injective _ ord.symm.injective
  calc (S.filter (G.Adj i)).card
      = ((S.filter (G.Adj i)).image ord.symm).card := hcard_eq.symm
    _ ≤ (Finset.univ.filter (fun j : Fin (Fintype.card V) =>
          j < idx ∧ H.Adj (ord j) (ord idx))).card := Finset.card_le_card hsub
    _ = min idx.val k := (hord idx).2
    _ ≤ k := min_le_right _ _

/-- Every partial `k`-tree is properly `(k + 1)`-colorable. -/
theorem isPartialKTree_colorable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsPartialKTree G k) :
    ∃ c : V → Fin (k + 1), ∀ u v : V, G.Adj u v → c u ≠ c v := by
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : V → Fin (k + 1), ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v by
    obtain ⟨c, hc⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨c, fun u v huv => hc u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    refine ⟨fun _ => 0, fun u hu => ?_⟩
    rw [Finset.card_eq_zero.mp hS] at hu
    exact absurd hu (Finset.notMem_empty u)
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvdeg⟩ := isPartialKTree_degenerate hG S hne
    have hcard' : (S.erase v).card = m := by
      rw [Finset.card_erase_of_mem hvS, hS]; rfl
    obtain ⟨c, hc⟩ := ih (S.erase v) hcard'
    let used : Finset (Fin (k + 1)) := (S.filter (G.Adj v)).image c
    have hlt : used.card < (Finset.univ : Finset (Fin (k + 1))).card := by
      calc used.card ≤ (S.filter (G.Adj v)).card := Finset.card_image_le
        _ ≤ k := hvdeg
        _ < k + 1 := Nat.lt_succ_self k
        _ = (Finset.univ : Finset (Fin (k + 1))).card := by simp
    have hne_avail : (Finset.univ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp h0
      exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
    obtain ⟨col, hcol⟩ := hne_avail
    have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
    refine ⟨Function.update c v col, fun x hx y hy hxy => ?_⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hxy).symm
      rw [Function.update_self, Function.update_of_ne hyv]
      intro heq
      exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, heq.symm⟩)
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        intro heq
        exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy.symm⟩, heq⟩)
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy

/-! ### Prefix Cliques & Induced-Subgraph Closure of Partial `k`-Trees -/

/-- In a `k`-tree ordered by `ord`, every clique `C` inside the prefix `{ord j | j < m}` of size
`≤ min m k` extends to a clique `K ⊆ {ord j | j < m}` of size `min m k`. -/
lemma kTree_prefix_clique_extends {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hord : ∀ i : Fin n,
      (∀ j₁ j₂ : Fin n, j₁ < i → j₂ < i → j₁ ≠ j₂ →
        G.Adj j₁ i → G.Adj j₂ i → G.Adj j₁ j₂) ∧
      (Finset.univ.filter (fun j : Fin n => j < i ∧ G.Adj j i)).card = min i.val k) :
    ∀ (m : ℕ), m ≤ n →
      ∀ (C : Finset (Fin n)),
        (∀ x ∈ C, x.val < m) →
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y) →
        C.card ≤ min m k →
        ∃ K : Finset (Fin n), C ⊆ K ∧ (∀ x ∈ K, x.val < m) ∧
          (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) ∧ K.card = min m k := by
  intro m
  induction m with
  | zero =>
    intro _ C hCm _ _
    have hC0 : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := hCm x hx; omega
    exact ⟨∅, by simp [hC0], fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  | succ m ih =>
    intro hmn C hCm hCclq hCcard
    let last : Fin n := ⟨m, by omega⟩
    let P : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j < last ∧ G.Adj j last)
    have hPcard : P.card = min m k := (hord last).2
    have hPlt : ∀ x ∈ P, x.val < m := fun x hx => (Finset.mem_filter.mp hx).2.1
    have hPadj : ∀ x ∈ P, G.Adj x last := fun x hx => (Finset.mem_filter.mp hx).2.2
    have hPclq : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → G.Adj x y := fun x hx y hy hne =>
      (hord last).1 x y (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 hne
        (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2
    have hlast_notP : last ∉ P := fun h => lt_irrefl last (Finset.mem_filter.mp h).2.1
    by_cases hmk : m < k
    · -- `m + 1 ≤ k`: `P` must equal all of `{j | j < m}`, so `insert last P` is the full prefix!
      let pref : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < m + 1)
      have hPsub : P ⊆ Finset.univ.filter (fun j : Fin n => j.val < m) := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPlt x hx⟩
      have hprefm_card : (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
        have hbij : (Finset.univ.filter (fun j : Fin n => j.val < m)) =
            (Finset.univ : Finset (Fin m)).map ⟨fun j => ⟨j.val, by omega⟩,
              fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hPeq : P = Finset.univ.filter (fun j : Fin n => j.val < m) :=
        Finset.eq_of_subset_of_card_le hPsub (by rw [hprefm_card, hPcard, min_eq_left (le_of_lt hmk)])
      refine ⟨insert last P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hxl := hCm x hx
        by_cases hxm : x.val = m
        · exact Finset.mem_insert_self _ _ |> fun h => by
            have : x = last := Fin.ext hxm
            rwa [this]
        · exact Finset.mem_insert_of_mem (hPeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxP
        · exact Nat.lt_succ_self m
        · exact Nat.lt_succ_of_lt (hPlt x hxP)
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxP <;>
        rcases Finset.mem_insert.mp hy with rfl | hyP
        · exact absurd rfl hxy
        · exact (hPadj y hyP).symm
        · exact hPadj x hxP
        · exact hPclq x hxP y hyP hxy
      · rw [Finset.card_insert_of_notMem hlast_notP, hPcard, min_eq_left (le_of_lt hmk),
          min_eq_left (by omega)]
    · -- `k ≤ m`: `min (m + 1) k = k = min m k = P.card`.
      have hkm : k ≤ m := not_lt.mp hmk
      have hmin1 : min (m + 1) k = k := min_eq_right (by omega)
      have hmin0 : min m k = k := min_eq_right hkm
      by_cases hlastC : last ∈ C
      · -- `C ⊆ insert last P`, a `(k+1)`-clique, and `|C| ≤ k`, so drop one element of `P \ C`!
        have hCsub : C ⊆ insert last P := by
          intro x hx
          by_cases hxeq : x = last
          · exact hxeq ▸ Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hCclq x hx last hlastC hxeq⟩)
            have hxl := hCm x hx
            have hne : x.val ≠ m := fun h => hxeq (Fin.ext h)
            change x.val < m
            omega
        have hdiff_card : k - C.card ≤ ((insert last P) \ C).card := by
          rw [Finset.card_sdiff_of_subset hCsub, Finset.card_insert_of_notMem hlast_notP, hPcard, hmin0]
          omega
        obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff_card
        have hdisj : Disjoint C E :=
          Finset.disjoint_left.mpr fun x hxC hxE => (Finset.mem_sdiff.mp (hEsub hxE)).2 hxC
        have hUsub : C ∪ E ⊆ insert last P :=
          Finset.union_subset hCsub (hEsub.trans Finset.sdiff_subset)
        refine ⟨C ∪ E, Finset.subset_union_left, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp (hUsub hx) with rfl | hxP
          · exact Nat.lt_succ_self m
          · exact Nat.lt_succ_of_lt (hPlt x hxP)
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp (hUsub hx) with rfl | hxP <;>
          rcases Finset.mem_insert.mp (hUsub hy) with rfl | hyP
          · exact absurd rfl hxy
          · exact (hPadj y hyP).symm
          · exact hPadj x hxP
          · exact hPclq x hxP y hyP hxy
        · rw [Finset.card_union_of_disjoint hdisj, hEcard, hmin1]
          rw [hmin1] at hCcard
          omega
      · -- `last ∉ C`: all elements of `C` have `x.val < m`, apply IH!
        have hCm' : ∀ x ∈ C, x.val < m := fun x hx => by
          have hxl := hCm x hx
          have hne : x.val ≠ m := fun h => hlastC (by convert hx; exact Fin.ext h.symm)
          omega
        obtain ⟨K, hCK, hKm, hKclq, hKcard⟩ :=
          ih (by omega) C hCm' hCclq (by rw [hmin0]; rw [hmin1] at hCcard; exact hCcard)
        exact ⟨K, hCK, fun x hx => Nat.lt_succ_of_lt (hKm x hx), hKclq, by rw [hKcard, hmin0, hmin1]⟩

/-- Any graph on `Fin n` with a simplicial elimination ordering of back-degree `≤ k` is a partial
`k`-tree. -/
theorem isPartialKTree_of_simplicial_le {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hord : ∀ i : Fin n,
      (∀ j₁ j₂ : Fin n, j₁ < i → j₂ < i → j₁ ≠ j₂ →
        G.Adj j₁ i → G.Adj j₂ i → G.Adj j₁ j₂) ∧
      (Finset.univ.filter (fun j : Fin n => j < i ∧ G.Adj j i)).card ≤ k) :
    IsPartialKTree G k := by
  -- Build a `k`-tree `H` on `Fin n` containing `G` by induction on `n`.
  suffices hbuild : ∀ (m : ℕ) (G₀ : SimpleGraph (Fin m)),
      (∀ i : Fin m,
        (∀ j₁ j₂ : Fin m, j₁ < i → j₂ < i → j₁ ≠ j₂ →
          G₀.Adj j₁ i → G₀.Adj j₂ i → G₀.Adj j₁ j₂) ∧
        (Finset.univ.filter (fun j : Fin m => j < i ∧ G₀.Adj j i)).card ≤ k) →
      ∃ H : SimpleGraph (Fin m), G₀ ≤ H ∧
        ∀ i : Fin m,
          (∀ j₁ j₂ : Fin m, j₁ < i → j₂ < i → j₁ ≠ j₂ →
            H.Adj j₁ i → H.Adj j₂ i → H.Adj j₁ j₂) ∧
          (Finset.univ.filter (fun j : Fin m => j < i ∧ H.Adj j i)).card = min i.val k by
    obtain ⟨H, hGH, hHord⟩ := hbuild n G hord
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
    refine ⟨H, ⟨e, ?_⟩, hGH⟩
    intro i
    refine ⟨fun j₁ j₂ h1 h2 hne ha1 ha2 =>
      (hHord (e i)).1 (e j₁) (e j₂) h1 h2 (fun h => hne (e.injective h)) ha1 ha2, ?_⟩
    have hcard_eq :
        (Finset.univ.filter (fun j : Fin (Fintype.card (Fin n)) =>
          j < i ∧ H.Adj (e j) (e i))).card =
        (Finset.univ.filter (fun j : Fin n => j < e i ∧ H.Adj j (e i))).card := by
      refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩
      · intro a _ b _ hab; exact e.injective hab
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
        refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply j⟩
        · change (e.symm j).val < i.val
          have hlt' : j.val < (e i).val := hlt
          simpa [e] using hlt'
        · simpa [e] using hadj
    rw [hcard_eq, (hHord (e i)).2]
    rfl
  intro m
  induction m with
  | zero =>
    intro G₀ _
    exact ⟨⊥, fun a => Fin.elim0 a, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro G₀ hG₀
    let Gprev : SimpleGraph (Fin m) :=
      { Adj := fun a b => G₀.Adj a.castSucc b.castSucc
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun a h => G₀.loopless.irrefl a.castSucc h⟩ }
    have hGprev : ∀ i : Fin m,
        (∀ j₁ j₂ : Fin m, j₁ < i → j₂ < i → j₁ ≠ j₂ →
          Gprev.Adj j₁ i → Gprev.Adj j₂ i → Gprev.Adj j₁ j₂) ∧
        (Finset.univ.filter (fun j : Fin m => j < i ∧ Gprev.Adj j i)).card ≤ k := by
      intro i
      refine ⟨fun j₁ j₂ h1 h2 hne ha1 ha2 =>
        (hG₀ i.castSucc).1 j₁.castSucc j₂.castSucc h1 h2 (fun h => hne (Fin.castSucc_injective m h)) ha1 ha2, ?_⟩
      have hle : (Finset.univ.filter (fun j : Fin m => j < i ∧ Gprev.Adj j i)).card ≤
          (Finset.univ.filter (fun j : Fin (m + 1) => j < i.castSucc ∧ G₀.Adj j i.castSucc)).card := by
        refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩
        · intro a _ b _ h; exact Fin.castSucc_injective m h
      exact hle.trans (hG₀ i.castSucc).2
    obtain ⟨Hprev, hGprevH, hHprev⟩ := ih Gprev hGprev
    -- Earlier `G₀`-neighbors of `Fin.last m` form a clique `C` in `Hprev` of size `≤ min m k`.
    let C : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => G₀.Adj j.castSucc (Fin.last m))
    have hCclq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Hprev.Adj x y := by
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact hGprevH ((hG₀ (Fin.last m)).1 x.castSucc y.castSucc x.castSucc_lt_last y.castSucc_lt_last
        (fun h => hxy (Fin.castSucc_injective m h)) hx' hy')
    have hCcard_k : C.card ≤ k := by
      have hle : C.card ≤
          (Finset.univ.filter (fun j : Fin (m + 1) => j < Fin.last m ∧ G₀.Adj j (Fin.last m))).card := by
        refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.castSucc_lt_last, (Finset.mem_filter.mp hj).2⟩
        · intro a _ b _ h; exact Fin.castSucc_injective m h
      exact hle.trans (hG₀ (Fin.last m)).2
    have hCcard_m : C.card ≤ m := by
      calc C.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ C
        _ = m := Fintype.card_fin m
    obtain ⟨K, hCK, _, hKclq, hKcard⟩ :=
      kTree_prefix_clique_extends hHprev m le_rfl C (fun x _ => x.isLt) hCclq (le_min hCcard_m hCcard_k)
    -- Define `H` on `Fin (m + 1)` by keeping `Hprev` on `castSucc` and attaching `last m` to `K`.
    let H : SimpleGraph (Fin (m + 1)) :=
      { Adj := fun a b =>
          if ha : a.val < m then
            if hb : b.val < m then Hprev.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
            else ⟨a.val, ha⟩ ∈ K
          else
            if hb : b.val < m then ⟨b.val, hb⟩ ∈ K
            else False
        symm := ⟨fun a b hab => by
          split_ifs at hab ⊢ <;> first | exact hab.symm | exact hab⟩
        loopless := ⟨fun a ha => by
          split_ifs at ha with h
          · exact Hprev.loopless.irrefl ⟨a.val, h⟩ ha⟩ }
    refine ⟨H, ?_, ?_⟩
    · intro a b hab
      dsimp only [H]
      split_ifs with ha hb hb
      · exact hGprevH (by simpa [Gprev] using hab)
      · have hbm : b = Fin.last m := Fin.ext (by dsimp only [Fin.last]; omega)
        subst hbm
        exact hCK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hab⟩)
      · have ham : a = Fin.last m := Fin.ext (by dsimp only [Fin.last]; omega)
        subst ham
        exact hCK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hab.symm⟩)
      · have heq : a = b := Fin.ext (by omega)
        subst heq
        exact G₀.loopless.irrefl a hab
    · intro i
      by_cases him : i.val < m
      · refine ⟨fun j₁ j₂ h1 h2 hne ha1 ha2 => ?_, ?_⟩
        · have hj1 : j₁.val < m := lt_trans h1 him
          have hj2 : j₂.val < m := lt_trans h2 him
          have ha1' : Hprev.Adj ⟨j₁.val, hj1⟩ ⟨i.val, him⟩ := by simpa [H, hj1, him] using ha1
          have ha2' : Hprev.Adj ⟨j₂.val, hj2⟩ ⟨i.val, him⟩ := by simpa [H, hj2, him] using ha2
          have hne' : (⟨j₁.val, hj1⟩ : Fin m) ≠ ⟨j₂.val, hj2⟩ := fun h => hne (Fin.ext (Fin.mk.inj h))
          have h12 := (hHprev ⟨i.val, him⟩).1 ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩ h1 h2 hne' ha1' ha2'
          simpa [H, hj1, hj2] using h12
        · have hbij : (Finset.univ.filter (fun j : Fin (m + 1) => j < i ∧ H.Adj j i)).card =
              (Finset.univ.filter (fun j : Fin m => j < ⟨i.val, him⟩ ∧ Hprev.Adj j ⟨i.val, him⟩)).card := by
            refine Finset.card_bij (fun j hj => ⟨j.val, lt_trans (Finset.mem_filter.mp hj).2.1 him⟩) ?_ ?_ ?_
            · intro j hj
              rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
              have hjm : j.val < m := lt_trans hlt him
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa [H, hjm, him] using hadj⟩
            · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j hj
              rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
              refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩, Fin.ext rfl⟩
              simpa [H, j.isLt, him] using hadj
          have hcard : (Finset.univ.filter (fun j : Fin m => j < ⟨i.val, him⟩ ∧ Hprev.Adj j ⟨i.val, him⟩)).card =
              min i.val k := by
            convert (hHprev ⟨i.val, him⟩).2
          convert hbij.trans hcard
      · have him_eq : i.val = m := by omega
        refine ⟨fun j₁ j₂ h1 h2 hne ha1 ha2 => ?_, ?_⟩
        · have hj1 : j₁.val < m := by change j₁.val < i.val at h1; omega
          have hj2 : j₂.val < m := by change j₂.val < i.val at h2; omega
          have hk1 : (⟨j₁.val, hj1⟩ : Fin m) ∈ K := by simpa [H, hj1, him] using ha1
          have hk2 : (⟨j₂.val, hj2⟩ : Fin m) ∈ K := by simpa [H, hj2, him] using ha2
          have hne' : (⟨j₁.val, hj1⟩ : Fin m) ≠ ⟨j₂.val, hj2⟩ := fun h => hne (Fin.ext (Fin.mk.inj h))
          simpa [H, hj1, hj2] using hKclq _ hk1 _ hk2 hne'
        · have hbij : (Finset.univ.filter (fun j : Fin (m + 1) => j < i ∧ H.Adj j i)).card = K.card := by
            refine Finset.card_bij (fun j hj => ⟨j.val, by
              have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2.1; omega⟩) ?_ ?_ ?_
            · intro j hj
              rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
              have hjm : j.val < m := by change j.val < i.val at hlt; omega
              simpa [H, hjm, him] using hadj
            · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j hj
              refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Fin.ext rfl⟩
              · change j.val < i.val; omega
              · simpa [H, j.isLt, him] using hj
          rw [him_eq]
          convert hbij.trans hKcard

/-- Every induced subgraph of a partial `k`-tree is a partial `k`-tree. -/
theorem isPartialKTree_induce [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsPartialKTree G k) (P : V → Prop) [DecidablePred P] :
    IsPartialKTree (G.induce {v : V | P v}) k := by
  rcases hG with ⟨H, ⟨ord, hord⟩, hGH⟩
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter (fun i => P (ord i))
  let m := S.card
  let emb : Fin m ↪o Fin (Fintype.card V) := S.orderEmbOfFin rfl
  let eSub : Fin m ≃ {v : V // P v} :=
    { toFun := fun i => ⟨ord (emb i), (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2⟩
      invFun := fun v =>
        let hvS : ord.symm v.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using v.2⟩
        let idx := (Finset.orderIsoOfFin S rfl).symm ⟨ord.symm v.1, hvS⟩
        idx
      left_inv := fun i => by
        dsimp only
        have h1 : ord.symm (ord (emb i)) = emb i := ord.symm_apply_apply _
        have hmem : ord.symm (ord (emb i)) ∈ S := by
          rw [h1]; exact S.orderEmbOfFin_mem rfl i
        have h2 : (⟨ord.symm (ord (emb i)), hmem⟩ : {x // x ∈ S}) = (Finset.orderIsoOfFin S rfl) i :=
          Subtype.ext h1
        exact (congrArg (Finset.orderIsoOfFin S rfl).symm h2).trans
          ((Finset.orderIsoOfFin S rfl).symm_apply_apply i)
      right_inv := fun v => by
        apply Subtype.ext
        dsimp only
        have hvS : ord.symm v.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using v.2⟩
        change ord ((Finset.orderIsoOfFin S rfl ((Finset.orderIsoOfFin S rfl).symm ⟨ord.symm v.1, hvS⟩)).1) = v.1
        rw [(Finset.orderIsoOfFin S rfl).apply_symm_apply]
        exact ord.apply_symm_apply v.1 }
  let Hfin : SimpleGraph (Fin m) :=
    { Adj := fun a b => H.Adj (eSub a).1 (eSub b).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => H.loopless.irrefl _ h⟩ }
  have hHfin_simp : ∀ i : Fin m,
      (∀ j₁ j₂ : Fin m, j₁ < i → j₂ < i → j₁ ≠ j₂ →
        Hfin.Adj j₁ i → Hfin.Adj j₂ i → Hfin.Adj j₁ j₂) ∧
      (Finset.univ.filter (fun j : Fin m => j < i ∧ Hfin.Adj j i)).card ≤ k := by
    intro i
    refine ⟨fun j₁ j₂ h1 h2 hne ha1 ha2 => ?_, ?_⟩
    · exact (hord (emb i)).1 (emb j₁) (emb j₂) (emb.strictMono h1) (emb.strictMono h2)
        (fun h => hne (emb.injective h)) ha1 ha2
    · have hle : (Finset.univ.filter (fun j : Fin m => j < i ∧ Hfin.Adj j i)).card ≤
          (Finset.univ.filter (fun j : Fin (Fintype.card V) => j < emb i ∧ H.Adj (ord j) (ord (emb i)))).card := by
        refine Finset.card_le_card_of_injOn (fun j => emb j) ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.strictMono hlt, hadj⟩
        · intro a _ b _ h; exact emb.injective h
      exact hle.trans ((hord (emb i)).2 ▸ min_le_right _ _)
  obtain ⟨H2, hH2k, hHfin_le⟩ := isPartialKTree_of_simplicial_le hHfin_simp
  -- Transport `H2` back along `eSub : Fin m ≃ {v // P v}`.
  let Hsub : SimpleGraph {v : V // P v} :=
    { Adj := fun u v => H2.Adj (eSub.symm u) (eSub.symm v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => H2.loopless.irrefl _ h⟩ }
  refine ⟨Hsub, ?_, fun u v huv => ?_⟩
  · rcases hH2k with ⟨ord2, hord2⟩
    let eqCard : Fin (Fintype.card {v : V // P v}) ≃ Fin (Fintype.card (Fin m)) :=
      Fin.castOrderIso (by rw [Fintype.card_congr eSub.symm, Fintype.card_fin]) |>.toEquiv
    refine ⟨eqCard.trans (ord2.trans eSub), fun i => ?_⟩
    have hsim : ∀ x, eSub.symm ((eqCard.trans (ord2.trans eSub)) x) = ord2 (eqCard x) := by
      intro x; simp
    refine ⟨fun j₁ j₂ h1 h2 hne ha1 ha2 => ?_, ?_⟩
    · simp only [Hsub, hsim] at ha1 ha2 ⊢
      exact (hord2 (eqCard i)).1 (eqCard j₁) (eqCard j₂) h1 h2
        (fun h => hne (eqCard.injective h)) ha1 ha2
    · have hcard_eq :
          (Finset.univ.filter (fun j : Fin (Fintype.card {v : V // P v}) =>
            j < i ∧ Hsub.Adj ((eqCard.trans (ord2.trans eSub)) j)
              ((eqCard.trans (ord2.trans eSub)) i))).card =
          (Finset.univ.filter (fun j : Fin (Fintype.card (Fin m)) =>
            j < eqCard i ∧ H2.Adj (ord2 j) (ord2 (eqCard i)))).card := by
        refine Finset.card_bij (fun j _ => eqCard j) ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
          simp only [Hsub, hsim] at hadj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩
        · intro a _ b _ h; exact eqCard.injective h
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
          refine ⟨eqCard.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, eqCard.apply_symm_apply j⟩
          · change (eqCard.symm j).val < i.val
            have hlt' : j.val < (eqCard i).val := hlt
            simpa [eqCard] using hlt'
          · simp only [Hsub, hsim, Equiv.apply_symm_apply]; exact hadj
      exact hcard_eq.trans (hord2 (eqCard i)).2
  · have hHadj : H.Adj u.1 v.1 := hGH huv
    have hHfin_adj : Hfin.Adj (eSub.symm u) (eSub.symm v) := by
      simpa [Hfin] using hHadj
    exact hHfin_le hHfin_adj

/-! ### Tree Decompositions of Partial `k`-Trees -/

/-- Attaching a single leaf `none` to vertex `t₀` of a simple graph `tr`. -/
private def addLeafGraph {T : Type*} (tr : SimpleGraph T) (t₀ : T) : SimpleGraph (Option T) where
  Adj
    | some x, some y => tr.Adj x y
    | none, some x => x = t₀
    | some x, none => x = t₀
    | none, none => False
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact h
    · exact tr.loopless.irrefl x h⟩

private lemma addLeafGraph_connected {T : Type*} {tr : SimpleGraph T} (hc : tr.Connected) (t₀ : T) :
    (addLeafGraph tr t₀).Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach_t0 : ∀ w : Option T, (addLeafGraph tr t₀).Reachable w (some t₀) := by
    rintro (_ | x)
    · exact SimpleGraph.Adj.reachable (show (addLeafGraph tr t₀).Adj none (some t₀) from rfl)
    · rcases hc x t₀ with ⟨p⟩
      exact ⟨p.map (⟨some, fun {a b} h => h⟩ : tr →g addLeafGraph tr t₀)⟩
  exact (hreach_t0 u).trans (hreach_t0 v).symm

private lemma addLeafGraph_isAcyclic {T : Type*} {tr : SimpleGraph T} (ha : tr.IsAcyclic) (t₀ : T) :
    (addLeafGraph tr t₀).IsAcyclic := by
  intro v c hc
  -- First show `none` cannot appear in `c.support`.
  have hno_none : none ∉ c.support := by
    intro hmem
    have hc' : (c.rotate none hmem).IsCycle := hc.rotate hmem
    cases hceq : c.rotate none hmem with
    | nil => exact hc'.ne_nil hceq
    | @cons _ b _ hnb p =>
      cases b with
      | none => exact hnb
      | some x =>
        have hnodup := hc'.edges_nodup
        rw [hceq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
        have hx : x = t₀ := hnb
        have hlast_edge : s(none, some x) ∈ p.edges := by
          have hp_rev : p.reverse.edges = p.edges.reverse := SimpleGraph.Walk.edges_reverse p
          cases hpr : p.reverse with
          | @cons _ y _ hny q =>
            cases y with
            | none => exact False.elim hny
            | some z =>
              have hz : z = x := (hny : z = t₀).trans hx.symm
              have hmem_rev : s(none, some z) ∈ p.reverse.edges := by
                rw [hpr]; exact List.mem_cons_self ..
              rw [hz, hp_rev, List.mem_reverse] at hmem_rev
              exact hmem_rev
        exact hnodup.1 hlast_edge
  -- Since `none ∉ c.support`, pull `c` back to a cycle in `tr`.
  let emb : tr →g addLeafGraph tr t₀ := ⟨some, fun h => h⟩
  have pullWalk : ∀ {a b : Option T} (p : (addLeafGraph tr t₀).Walk a b),
      none ∉ p.support → ∀ u w : T, (ha' : a = some u) → (hb' : b = some w) →
        ∃ q : tr.Walk u w, q.map emb = p.copy ha' hb' := by
    intro a b p
    induction p with
    | nil =>
      intro _ u w hu hw
      have huw : u = w := Option.some.inj (hu.symm.trans hw)
      subst huw; subst hu
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a b c hab rest ih =>
      intro hno u w hu hw
      subst hu
      cases b with
      | none =>
        exact False.elim (hno (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest)))
      | some b' =>
        have hno' : none ∉ rest.support := fun h => hno (List.mem_cons_of_mem _ h)
        obtain ⟨q, hq⟩ := ih hno' b' w rfl hw
        subst hw
        have hab' : tr.Adj u b' := hab
        refine ⟨SimpleGraph.Walk.cons hab' q, ?_⟩
        change SimpleGraph.Walk.cons (emb.map_rel hab') (q.map emb) = SimpleGraph.Walk.cons hab rest
        change q.map emb = rest at hq
        rw [hq]
  cases v with
  | none => exact hno_none (SimpleGraph.Walk.start_mem_support c)
  | some v' =>
    obtain ⟨q, hq⟩ := pullWalk c hno_none v' v' rfl rfl
    have hqc : q.IsCycle := by
      have hmap : (q.map emb).IsCycle := by simpa [hq] using hc
      exact SimpleGraph.Walk.IsCycle.of_map hmap
    exact ha q hqc

private lemma addLeafGraph_isTree {T : Type*} {tr : SimpleGraph T} (ht : tr.IsTree) (t₀ : T) :
    (addLeafGraph tr t₀).IsTree :=
  ⟨addLeafGraph_connected ht.connected t₀, addLeafGraph_isAcyclic ht.isAcyclic t₀⟩

/-- Every partial `k`-tree admits a tree decomposition of width `≤ k`. -/
theorem isPartialKTree_hasTreeDecomp [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hG : IsPartialKTree G k) : HasTreeDecomp G k := by
  rcases hG with ⟨H, ⟨ord, hord⟩, hGH⟩
  -- It suffices to build a tree decomposition for `H` (edge cover transfers to `G ≤ H`).
  suffices hH : HasTreeDecomp H k by
    rcases hH with ⟨T, hFT, tr, bag, htree, hcard, hvcov, hecov, hrun⟩
    exact ⟨T, hFT, tr, bag, htree, hcard, hvcov, fun u v huv => hecov u v (hGH huv), hrun⟩
  let n := Fintype.card V
  by_cases hn0 : n = 0
  · refine ⟨Unit, inferInstance, ⊥, fun _ => ∅, ⟨⟨fun a b => by cases a; cases b; rfl⟩, SimpleGraph.isAcyclic_bot⟩,
      fun _ => by simp,
      fun v => False.elim (by have := (ord.symm v).isLt; omega),
      fun u _ _ => False.elim (by have := (ord.symm u).isLt; omega),
      fun v => False.elim (by have := (ord.symm v).isLt; omega)⟩
  · -- Induct on `m` (`1 ≤ m ≤ n`), maintaining a clique-tree covering all `≤ k`-cliques in `V_m`.
    let Vm (m : ℕ) : Finset V := (Finset.univ.filter (fun j : Fin n => j.val < m)).image ord
    suffices hind : ∀ m : ℕ, 1 ≤ m → m ≤ n →
        ∃ (T : Type) (_ : Fintype T) (tr : SimpleGraph T) (bag : T → Finset V),
          tr.IsTree ∧
          (∀ t : T, (bag t).card ≤ k + 1) ∧
          (∀ t : T, bag t ⊆ Vm m) ∧
          (∀ C : Finset V, C ⊆ Vm m → C.card ≤ k →
            (∀ x ∈ C, ∀ y ∈ C, x ≠ y → H.Adj x y) → ∃ t : T, C ⊆ bag t) ∧
          (∀ v ∈ Vm m, ∃ t : T, v ∈ bag t) ∧
          (∀ u ∈ Vm m, ∀ v ∈ Vm m, H.Adj u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t) ∧
          (∀ v ∈ Vm m, (tr.induce {t : T | v ∈ bag t}).Connected) by
      obtain ⟨T, hFT, tr, bag, htree, hcard, _, _, hvcov, hecov, hrun⟩ := hind n (by omega) le_rfl
      have hVn : Vm n = Finset.univ := by
        ext v
        simp only [Vm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨ord.symm v, (ord.symm v).isLt, ord.apply_symm_apply v⟩
      rw [hVn] at hvcov hecov hrun
      exact ⟨T, hFT, tr, bag, htree, hcard, fun v => hvcov v (Finset.mem_univ v),
        fun u v huv => hecov u (Finset.mem_univ u) v (Finset.mem_univ v) huv,
        fun v => hrun v (Finset.mem_univ v)⟩
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        let v0 := ord ⟨0, by omega⟩
        have hV1 : Vm 1 = {v0} := by
          ext v
          simp only [Vm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨j, hj, rfl⟩; congr 1; exact Fin.ext (by change j.val = 0; omega)
          · rintro rfl; exact ⟨⟨0, by omega⟩, Nat.zero_lt_one, rfl⟩
        refine ⟨Unit, inferInstance, ⊥, fun _ => {v0},
          ⟨⟨fun a b => by cases a; cases b; rfl⟩, SimpleGraph.isAcyclic_bot⟩,
          fun _ => by simp, fun _ => by rw [hV1], ?_, ?_, ?_, ?_⟩
        · intro C hC _ _
          exact ⟨(), by rwa [hV1] at hC⟩
        · intro v hv
          rw [hV1, Finset.mem_singleton] at hv
          exact ⟨(), by simp [hv]⟩
        · intro u hu v hv huv
          rw [hV1, Finset.mem_singleton] at hu hv
          subst hu; subst hv; exact False.elim (H.loopless.irrefl _ huv)
        · intro v hv
          rw [hV1, Finset.mem_singleton] at hv
          subst hv
          refine @SimpleGraph.Connected.mk _ _ (fun ⟨a, _⟩ ⟨b, _⟩ => by cases a; cases b; rfl)
            ⟨⟨(), Finset.mem_singleton_self v0⟩⟩
      · obtain ⟨T, hFT, tr, bag, htree, hcard, hsubVm, hclq, hvcov, hecov, hrun⟩ :=
          ih (by omega) (by omega)
        let idx : Fin n := ⟨m, by omega⟩
        let v : V := ord idx
        let K : Finset V := (Finset.univ.filter (fun j : Fin n => j < idx ∧ H.Adj (ord j) v)).image ord
        have hKsub : K ⊆ Vm m := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩, rfl⟩
        have hKcard_le : K.card ≤ k := by
          rw [Finset.card_image_of_injective _ ord.injective]
          exact ((hord idx).2).le.trans (min_le_right _ _)
        have hKclq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → H.Adj x y := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨j1, hj1, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j2, hj2, rfl⟩
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          exact (hord idx).1 j1 j2 h1.1 h2.1 (fun h => hxy (congrArg ord h)) h1.2 h2.2
        have hv_not_Vm : v ∉ Vm m := by
          intro hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, hjeq⟩
          have h1 := ord.injective hjeq
          have h2 : j.val < m := (Finset.mem_filter.mp hj).2
          have h3 : j.val = m := congrArg Fin.val h1
          omega
        have hVm_succ : Vm (m + 1) = insert v (Vm m) := by
          ext x
          simp only [Vm, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩
            by_cases hjm : j.val = m
            · left; congr 1; exact Fin.ext hjm
            · right; exact ⟨j, by omega, rfl⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨idx, Nat.lt_succ_self m, rfl⟩
            · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        obtain ⟨t₀, ht₀⟩ := hclq K hKsub hKcard_le hKclq
        let tr' : SimpleGraph (Option T) := addLeafGraph tr t₀
        let bag' : Option T → Finset V
          | some t => bag t
          | none => insert v K
        refine ⟨Option T, inferInstance, tr', bag', addLeafGraph_isTree htree t₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro (_ | t)
          · calc (insert v K).card ≤ K.card + 1 := Finset.card_insert_le _ _
              _ ≤ k + 1 := Nat.add_le_add_right hKcard_le 1
          · exact hcard t
        · rintro (_ | t)
          · rw [hVm_succ]
            exact Finset.insert_subset_insert v hKsub
          · rw [hVm_succ]
            exact (hsubVm t).trans (Finset.subset_insert v _)
        · intro C hCVm hCcard hCclq
          by_cases hvC : v ∈ C
          · refine ⟨none, fun x hx => ?_⟩
            by_cases hxv : x = v
            · exact hxv ▸ Finset.mem_insert_self _ _
            · have hxVm : x ∈ Vm m := by
                rw [hVm_succ] at hCVm
                exact (Finset.mem_insert.mp (hCVm hx)).resolve_left hxv
              rcases Finset.mem_image.mp hxVm with ⟨j, hj, rfl⟩
              have hjlt : j < idx := (Finset.mem_filter.mp hj).2
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hCclq _ hx v hvC hxv⟩, rfl⟩)
          · have hCVm' : C ⊆ Vm m := fun x hx => by
              rw [hVm_succ] at hCVm
              exact (Finset.mem_insert.mp (hCVm hx)).resolve_left (fun h => hvC (h ▸ hx))
            obtain ⟨t, ht⟩ := hclq C hCVm' hCcard hCclq
            exact ⟨some t, ht⟩
        · intro u hu
          rw [hVm_succ] at hu
          rcases Finset.mem_insert.mp hu with rfl | huVm
          · exact ⟨none, Finset.mem_insert_self _ _⟩
          · obtain ⟨t, ht⟩ := hvcov u huVm
            exact ⟨some t, ht⟩
        · intro x hx y hy hxy
          rw [hVm_succ] at hx hy
          rcases Finset.mem_insert.mp hx with rfl | hxVm <;>
          rcases Finset.mem_insert.mp hy with rfl | hyVm
          · exact False.elim (H.loopless.irrefl _ hxy)
          · rcases Finset.mem_image.mp hyVm with ⟨j, hj, rfl⟩
            refine ⟨none, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ?_⟩
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, hxy.symm⟩, rfl⟩
          · rcases Finset.mem_image.mp hxVm with ⟨j, hj, rfl⟩
            refine ⟨none, Finset.mem_insert_of_mem ?_, Finset.mem_insert_self _ _⟩
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, hxy⟩, rfl⟩
          · obtain ⟨t, ht⟩ := hecov x hxVm y hyVm hxy
            exact ⟨some t, ht⟩
        · intro u hu
          rw [hVm_succ] at hu
          rcases Finset.mem_insert.mp hu with rfl | huVm
          · -- Only `none` contains `v`, since `bag t ⊆ Vm m` and `v ∉ Vm m`.
            have hne_v : Nonempty {t : Option T // v ∈ bag' t} :=
              ⟨⟨none, by change v ∈ insert v K; exact Finset.mem_insert_self v K⟩⟩
            refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hne_v
            have ha : a.1 = none := by
              cases h : a.1 with
              | none => rfl
              | some t =>
                have ha2 : v ∈ bag' (some t) := by rw [← h]; exact a.2
                exact False.elim (hv_not_Vm (hsubVm t ha2))
            have hb : b.1 = none := by
              cases h : b.1 with
              | none => rfl
              | some t =>
                have hb2 : v ∈ bag' (some t) := by rw [← h]; exact b.2
                exact False.elim (hv_not_Vm (hsubVm t hb2))
            have hab : a = b := Subtype.ext (ha.trans hb.symm)
            rw [hab]
          · have hconn_u := hrun u huVm
            obtain ⟨tu, htu⟩ := hvcov u huVm
            refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨some tu, htu⟩⟩
            let liftHom : (tr.induce {t : T | u ∈ bag t}) →g (tr'.induce {t : Option T | u ∈ bag' t}) :=
              ⟨fun z => ⟨some z.1, z.2⟩, fun h => h⟩
            have hlift : ∀ x y : {t : T // u ∈ bag t},
                (tr'.induce {t : Option T | u ∈ bag' t}).Reachable ⟨some x.1, x.2⟩ ⟨some y.1, y.2⟩ := by
              intro x y
              rcases hconn_u x y with ⟨p⟩
              exact ⟨p.map liftHom⟩
            have hto_some : ∀ w : {t : Option T // u ∈ bag' t},
                ∃ z : {t : T // u ∈ bag t},
                  (tr'.induce {t : Option T | u ∈ bag' t}).Reachable w ⟨some z.1, z.2⟩ := by
              rintro ⟨_ | t, hw⟩
              · have huK : u ∈ K :=
                  (Finset.mem_insert.mp hw).resolve_left (fun h => hv_not_Vm (h ▸ huVm))
                refine ⟨⟨t₀, ht₀ huK⟩, SimpleGraph.Adj.reachable ?_⟩
                change tr'.Adj none (some t₀)
                rfl
              · exact ⟨⟨t, hw⟩, SimpleGraph.Reachable.refl _⟩
            obtain ⟨za, hza⟩ := hto_some a
            obtain ⟨zb, hzb⟩ := hto_some b
            exact hza.trans ((hlift za zb).trans hzb.symm)

/-! ### Chordality of Oriented `k`-Trees & Orientation Embedding -/

/-- **Chordality of Oriented `k`-Trees**: in ANY orientation `D` of a `k`-tree `H`, every
directed closed walk inside a vertex subset `S` yields a directed `3`-cycle on a subset of `S`. -/
theorem kTree_chordal_directedCycle_has_triangle [Fintype V] {H : SimpleGraph V} {k : ℕ}
    (hH : IsKTree H k) {D : Digraph V} (hOr : D.IsOriented)
    (hOrient : ∀ u v : V, D.undirAdj u v ↔ H.Adj u v)
    {S : Finset V} (hnot : ¬ D.IsAcyclic S) :
    ∃ a b c : V, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ D.adj a b ∧ D.adj b c ∧ D.adj c a := by
  rcases hH with ⟨ord, hord⟩
  unfold Digraph.IsAcyclic at hnot
  push Not at hnot
  have hex : ∃ m > 0, ∃ f : ℕ → V, f m = f 0 ∧ ∀ i < m, D.stepIn S (f i) (f (i + 1)) := by
    rcases hnot with ⟨v, hv⟩
    rcases Digraph.transGen_iff_exists_walk.mp hv with ⟨m, f, hm, hf0, hfm, hstep⟩
    exact ⟨m, hm, f, hfm.trans hf0.symm, hstep⟩
  let m := Nat.find hex
  rcases Nat.find_spec hex with ⟨hm_pos, f, hfm, hstep⟩
  have hm_min : ∀ r < m, 0 < r →
      ¬ ∃ g : ℕ → V, g r = g 0 ∧ ∀ i < r, D.stepIn S (g i) (g (i + 1)) :=
    fun r hrm hr0 hg => Nat.find_min hex hrm ⟨hr0, hg⟩
  have hm_ne1 : m ≠ 1 := by
    intro h1
    have hs := hstep 0 (by omega)
    rw [show (0 : ℕ) + 1 = m by omega, hfm] at hs
    exact D.loopless (f 0) hs.2.2
  have hm_ne2 : m ≠ 2 := by
    intro h2
    have hs0 := hstep 0 (by omega)
    have hs1 := hstep 1 (by omega)
    rw [show (1 : ℕ) + 1 = m by omega, hfm] at hs1
    exact hOr (f 0) (f 1) hs0.2.2 hs1.2.2
  have hm_ge3 : 3 ≤ m := by omega
  by_cases hm3 : m = 3
  · have hs0 := hstep 0 (by omega)
    have hs1 := hstep 1 (by omega)
    have hs2 := hstep 2 (by omega)
    rw [show (2 : ℕ) + 1 = m by omega, hfm] at hs2
    exact ⟨f 0, f 1, f 2, hs0.1, hs1.1, hs2.1, hs0.2.2, hs1.2.2, hs2.2.2⟩
  · -- Contradict minimality when `m ≥ 4`: the vertex with largest `ord.symm` has a chord!
    exfalso
    have hm_ge4 : 4 ≤ m := by omega
    -- First: `f` is injective on `Fin m` (any repeated vertex gives a strictly shorter closed walk).
    have hfinj : ∀ i j : Fin m, f i.val = f j.val → i = j := by
      intro i j hij
      by_contra hne
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm (Ne.symm hne) (by omega)
      refine hm_min (j.val - i.val) (by omega) (by omega)
        ⟨fun t => f (i.val + t), ?_, fun t ht => ?_⟩
      · dsimp only
        rw [show i.val + (j.val - i.val) = j.val by omega, Nat.add_zero]
        exact hij.symm
      · simpa [Nat.add_assoc] using hstep (i.val + t) (by omega)
    -- Choose `imax : Fin m` maximizing `ord.symm (f imax)`.
    obtain ⟨imax, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
      (fun i => ord.symm (f i.val)) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    let prev : Fin m := ⟨(imax.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
    let next : Fin m := ⟨(imax.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    have hstep_mod : ∀ i : Fin m, D.stepIn S (f i.val) (f ((i.val + 1) % m)) := by
      intro i
      by_cases hlt : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt]; exact hstep i.val i.isLt
      · have heq : i.val + 1 = m := by omega
        rw [heq, Nat.mod_self, ← hfm]
        have hs := hstep i.val i.isLt
        rwa [heq] at hs
    have hprev_next : (prev.val + 1) % m = imax.val := by
      dsimp only [prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : imax.val + m - 1 + 1 = imax.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt imax.isLt]
    have hprev_step : D.stepIn S (f prev.val) (f imax.val) := by
      have := hstep_mod prev; rwa [hprev_next] at this
    have hnext_step : D.stepIn S (f imax.val) (f next.val) := hstep_mod imax
    have hprev_ne_max : prev ≠ imax := by
      intro h; exact D.loopless _ (h ▸ hprev_step.2.2)
    have hnext_ne_max : next ≠ imax := by
      intro h; exact D.loopless _ (h ▸ hnext_step.2.2)
    have hprev_ne_next : prev ≠ next := by
      intro h
      exact hOr _ _ hprev_step.2.2 (h ▸ hnext_step.2.2)
    have hprev_lt : ord.symm (f prev.val) < ord.symm (f imax.val) :=
      lt_of_le_of_ne (himax prev (Finset.mem_univ _))
        (fun h => hprev_ne_max (hfinj prev imax (ord.symm.injective h)))
    have hnext_lt : ord.symm (f next.val) < ord.symm (f imax.val) :=
      lt_of_le_of_ne (himax next (Finset.mem_univ _))
        (fun h => hnext_ne_max (hfinj next imax (ord.symm.injective h)))
    have hprev_ne_ord : ord.symm (f prev.val) ≠ ord.symm (f next.val) :=
      fun h => hprev_ne_next (hfinj prev next (ord.symm.injective h))
    have hH_prev : H.Adj (ord (ord.symm (f prev.val))) (ord (ord.symm (f imax.val))) := by
      rw [ord.apply_symm_apply, ord.apply_symm_apply]
      exact (hOrient _ _).mp (Or.inl hprev_step.2.2)
    have hH_next : H.Adj (ord (ord.symm (f next.val))) (ord (ord.symm (f imax.val))) := by
      rw [ord.apply_symm_apply, ord.apply_symm_apply]
      exact (hOrient _ _).mp (Or.inr hnext_step.2.2)
    have hchord_H : H.Adj (f prev.val) (f next.val) := by
      have h := (hord (ord.symm (f imax.val))).1 _ _ hprev_lt hnext_lt hprev_ne_ord hH_prev hH_next
      simpa using h
    rcases (hOrient _ _).mpr hchord_H with hfwd | hbwd
    · -- `f prev → f next`: bypass `f imax` to get a directed closed walk of length `m - 1 < m`!
      let g : ℕ → V := fun t => f ((next.val + t) % m)
      refine hm_min (m - 1) (by omega) (by omega) ⟨g, ?_, fun t ht => ?_⟩
      · dsimp only [g]
        congr 1
        have h1 : (next.val + (m - 1)) % m = imax.val := by
          dsimp only [next]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : imax.val + 1 + (m - 1) = imax.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt imax.isLt]
        -- Wait: we want `g (m - 1) = g 0` using the chord `f prev → f next` on the LAST step `m - 2 → m - 1`!
        -- So define `g' t := f ((next.val + t) % m)` for `t < m - 1`, and `g' (m - 1) = f next.val`!
        exfalso
        let g' : ℕ → V := fun t => if t < m - 1 then f ((next.val + t) % m) else f next.val
        refine hm_min (m - 1) (by omega) (by omega) ⟨g', ?_, fun s hs => ?_⟩
        · simp [g', Nat.mod_eq_of_lt next.isLt, show 0 < m - 1 by omega]
        · by_cases hs1 : s + 1 < m - 1
          · have hs0 : s < m - 1 := by omega
            simp only [g', hs0, hs1, ↓reduceIte]
            have hstep' := hstep_mod ⟨(next.val + s) % m, Nat.mod_lt _ hm_pos⟩
            have hmod : ((next.val + s) % m + 1) % m = (next.val + (s + 1)) % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            rwa [hmod] at hstep'
          · have hseq : s = m - 2 := by omega
            have hs0 : s < m - 1 := by omega
            simp only [g', hs0, hs1, ↓reduceIte]
            have hmod : (next.val + s) % m = prev.val := by
              dsimp only [next, prev]
              rw [hseq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : imax.val + 1 + (m - 2) = imax.val + m - 1 := by omega
              rw [this]
            rw [hmod]
            exact ⟨hprev_step.1, hnext_step.2.1, hfwd⟩
      · exfalso
        let g' : ℕ → V := fun t => if t < m - 1 then f ((next.val + t) % m) else f next.val
        refine hm_min (m - 1) (by omega) (by omega) ⟨g', ?_, fun s hs => ?_⟩
        · simp [g', Nat.mod_eq_of_lt next.isLt, show 0 < m - 1 by omega]
        · by_cases hs1 : s + 1 < m - 1
          · have hs0 : s < m - 1 := by omega
            simp only [g', hs0, hs1, ↓reduceIte]
            have hstep' := hstep_mod ⟨(next.val + s) % m, Nat.mod_lt _ hm_pos⟩
            have hmod : ((next.val + s) % m + 1) % m = (next.val + (s + 1)) % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            rwa [hmod] at hstep'
          · have hseq : s = m - 2 := by omega
            have hs0 : s < m - 1 := by omega
            simp only [g', hs0, hs1, ↓reduceIte]
            have hmod : (next.val + s) % m = prev.val := by
              dsimp only [next, prev]
              rw [hseq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : imax.val + 1 + (m - 2) = imax.val + m - 1 := by omega
              rw [this]
            rw [hmod]
            exact ⟨hprev_step.1, hnext_step.2.1, hfwd⟩
    · -- `f next → f prev`: directed 3-cycle `f prev → f imax → f next → f prev` of length `3 < m`!
      let g3 : ℕ → V := fun t =>
        match t % 3 with
        | 0 => f prev.val
        | 1 => f imax.val
        | _ => f next.val
      refine hm_min 3 (by omega) (by omega) ⟨g3, rfl, fun s hs => ?_⟩
      interval_cases s
      · exact hprev_step
      · exact hnext_step
      · exact ⟨hnext_step.2.1, hprev_step.1, hbwd⟩

/-- In any orientation of a `k`-tree, a vertex subset is acyclic iff it contains no directed triangle. -/
theorem kTree_isAcyclic_iff_no_dirTriangle [Fintype V] {H : SimpleGraph V} {k : ℕ}
    (hH : IsKTree H k) {D : Digraph V} (hOr : D.IsOriented)
    (hOrient : ∀ u v : V, D.undirAdj u v ↔ H.Adj u v) (S : Finset V) :
    D.IsAcyclic S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (D.adj a b ∧ D.adj b c ∧ D.adj c a) := by
  constructor
  · intro hA a ha b hb c hc ⟨hab, hbc, hca⟩
    exact hA a ((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, hc, hbc⟩ |>.tail ⟨hc, ha, hca⟩)
  · intro hno
    by_contra hnot
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩ :=
      kTree_chordal_directedCycle_has_triangle hH hOr hOrient hnot
    exact hno a ha b hb c hc ⟨hab, hbc, hca⟩

/-- A triangle-free vertex subset of a `k`-tree `H` is acyclic in EVERY orientation of `H`
(and hence in every spanning subdigraph of `H`). -/
theorem isAcyclic_of_triangleFree_in_kTree [Fintype V] {H : SimpleGraph V} {k : ℕ}
    (hH : IsKTree H k) {D : Digraph V} (hOr : D.IsOriented)
    (hsub : digraphUnderlying D ≤ H) {S : Finset V}
    (htf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) :
    D.IsAcyclic S := by
  -- Extend `D` arbitrarily to an orientation `D'` of `H`.
  let e := Fintype.equivFin V
  let D' : Digraph V :=
    { adj := fun u v => D.adj u v ∨ (H.Adj u v ∧ ¬ D.undirAdj u v ∧ e u < e v)
      loopless := fun v h => by
        rcases h with h | ⟨h, _, _⟩
        · exact D.loopless v h
        · exact H.loopless.irrefl v h }
  have hOr' : D'.IsOriented := by
    rintro u v (h1 | ⟨_, hnu1, hlt1⟩) (h2 | ⟨_, hnu2, hlt2⟩)
    · exact hOr u v h1 h2
    · exact hnu2 (Or.inr h1)
    · exact hnu1 (Or.inr h2)
    · exact lt_asymm hlt1 hlt2
  have hOrient' : ∀ u v : V, D'.undirAdj u v ↔ H.Adj u v := by
    intro u v
    constructor
    · rintro ((h | ⟨h, _, _⟩) | (h | ⟨h, _, _⟩))
      · exact hsub (Or.inl h)
      · exact h
      · exact hsub (Or.inr h)
      · exact h.symm
    · intro hHuv
      by_cases hdu : D.undirAdj u v
      · rcases hdu with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · have hne : e u ≠ e v := fun h => H.ne_of_adj hHuv (e.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Or.inr ⟨hHuv, hdu, hlt⟩)
        · exact Or.inr (Or.inr ⟨hHuv.symm, fun h => hdu h.symm, hgt⟩)
  have hA' : D'.IsAcyclic S := by
    rw [kTree_isAcyclic_iff_no_dirTriangle hH hOr' hOrient']
    intro a ha b hb c hc ⟨hab, hbc, hca⟩
    exact htf a ha b hb c hc
      ⟨(hOrient' a b).mp (Or.inl hab), (hOrient' b c).mp (Or.inl hbc), (hOrient' c a).mp (Or.inl hca)⟩
  exact Digraph.isAcyclic_of_sub (fun _ _ h => Or.inl h) hA'

/-- Every oriented partial `k`-tree embeds as a spanning subdigraph of an oriented `k`-tree. -/
theorem partialKTree_embed_oriented_kTree [Fintype V] {D : Digraph V} {k : ℕ}
    (hOr : D.IsOriented) (hpk : IsPartialKTree (digraphUnderlying D) k) :
    ∃ (H : SimpleGraph V) (D' : Digraph V),
      IsKTree H k ∧ D'.IsOriented ∧
      (∀ u v : V, D'.undirAdj u v ↔ H.Adj u v) ∧
      (∀ u v : V, D.adj u v → D'.adj u v) := by
  rcases hpk with ⟨H, hH, hsub⟩
  let e := Fintype.equivFin V
  let D' : Digraph V :=
    { adj := fun u v => D.adj u v ∨ (H.Adj u v ∧ ¬ D.undirAdj u v ∧ e u < e v)
      loopless := fun v h => by
        rcases h with h | ⟨h, _, _⟩
        · exact D.loopless v h
        · exact H.loopless.irrefl v h }
  refine ⟨H, D', hH, ?_, ?_, fun _ _ h => Or.inl h⟩
  · rintro u v (h1 | ⟨_, hnu1, hlt1⟩) (h2 | ⟨_, hnu2, hlt2⟩)
    · exact hOr u v h1 h2
    · exact hnu2 (Or.inr h1)
    · exact hnu1 (Or.inr h2)
    · exact lt_asymm hlt1 hlt2
  · intro u v
    constructor
    · rintro ((h | ⟨h, _, _⟩) | (h | ⟨h, _, _⟩))
      · exact hsub (Or.inl h)
      · exact h
      · exact hsub (Or.inr h)
      · exact h.symm
    · intro hHuv
      by_cases hdu : D.undirAdj u v
      · rcases hdu with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · have hne : e u ≠ e v := fun h => H.ne_of_adj hHuv (e.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Or.inr ⟨hHuv, hdu, hlt⟩)
        · exact Or.inr (Or.inr ⟨hHuv.symm, fun h => hdu h.symm, hgt⟩)

end KTrees

/-! ## Section 2: Random Induced DAGs, Rank Acyclicity & Markov-Tree Forest Gluing (`2`-Trees) -/

section RandomDAGAndTwoTrees

variable {V : Type*}

/-- A random induced DAG on a vertex subset `U ⊆ V` guaranteeing marginal inclusion probability
`≥ p` at every vertex of `U`. -/
def HasRandomDAGOn [Fintype V] (D : Digraph V) (U : Finset V) (p : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ,
    (∀ S : Finset V, 0 ≤ μ S) ∧
    (∀ S : Finset V, 0 < μ S → S ⊆ U ∧ D.IsAcyclic S) ∧
    (∑ S : Finset V, μ S = 1) ∧
    (∀ v ∈ U, p ≤ ∑ S : Finset V, if v ∈ S then μ S else 0)

/-- A global random induced DAG on `V` guaranteeing marginal inclusion probability `≥ p`. -/
def HasRandomDAG [Fintype V] (D : Digraph V) (p : ℝ) : Prop :=
  HasRandomDAGOn D Finset.univ p

/-- Every random induced DAG with marginal `p > 0` yields a fractional acyclic cover of weight `1 / p`. -/
theorem hasFracAcyclicCover_of_hasRandomDAG [Fintype V] {D : Digraph V} {p : ℝ}
    (hp : 0 < p) (h : HasRandomDAG D p) : D.HasFracAcyclicCover (1 / p) := by
  rcases h with ⟨μ, hnn, hsupp, hsum, hmarg⟩
  refine ⟨one_div_pos.mpr hp, fun S => μ S / p, fun S => div_nonneg (hnn S) (le_of_lt hp), ?_, ?_, ?_⟩
  · intro S hpos
    have hμpos : 0 < μ S := (div_pos_iff_of_pos_right hp).mp hpos
    exact (hsupp S hμpos).2
  · rw [← Finset.sum_div, hsum]
  · intro v
    have hv := hmarg v (Finset.mem_univ v)
    have hfilt : ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), μ S / p =
        (∑ S : Finset V, if v ∈ S then μ S else 0) / p := by
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hfilt, one_le_div hp]
    exact hv

/-- Monotonicity of `HasFracAcyclicCover` in the weight bound `θ`. -/
lemma hasFracAcyclicCover_mono_weight [Fintype V] {D : Digraph V} {θ₁ θ₂ : ℝ}
    (h1 : D.HasFracAcyclicCover θ₁) (hle : θ₁ ≤ θ₂) : D.HasFracAcyclicCover θ₂ := by
  rcases h1 with ⟨hθ1, x, hnn, hacyc, hsum, hcov⟩
  exact ⟨lt_of_lt_of_le hθ1 hle, x, hnn, hacyc, hsum.trans hle, hcov⟩

/-- Every fractional acyclic cover of weight `θ` yields a random induced DAG with marginal `1 / θ`. -/
theorem hasRandomDAG_of_hasFracAcyclicCover [Fintype V] {D : Digraph V} {θ : ℝ}
    (h : D.HasFracAcyclicCover θ) : HasRandomDAG D (1 / θ) := by
  rcases h with ⟨hθ, x, hnn, hacyc, hsum, hcov⟩
  let rem : ℝ := θ - ∑ S : Finset V, x S
  have hrem : 0 ≤ rem := sub_nonneg.mpr hsum
  let μ : Finset V → ℝ := fun S => (x S + if S = ∅ then rem else 0) / θ
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · intro S
    dsimp only [μ]
    refine div_nonneg ?_ (le_of_lt hθ)
    split_ifs
    · linarith [hnn S]
    · linarith [hnn S]
  · intro S hpos
    refine ⟨Finset.subset_univ S, ?_⟩
    by_cases hS0 : S = ∅
    · subst hS0; exact D.isAcyclic_empty
    · have hnum : 0 < x S + if S = ∅ then rem else 0 := (div_pos_iff_of_pos_right hθ).mp hpos
      simp only [hS0, ↓reduceIte, add_zero] at hnum
      exact hacyc S hnum
  · dsimp only [μ]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ∅ (fun _ => rem)]
    simp only [Finset.mem_univ, ↓reduceIte, rem]
    have : (∑ S : Finset V, x S) + (θ - ∑ S : Finset V, x S) = θ := by ring
    rw [this, div_self (ne_of_gt hθ)]
  · intro v _
    have hv := hcov v
    have hrew : ∑ S : Finset V, (if v ∈ S then μ S else 0) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), x S) / θ := by
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hvS : v ∈ S
      · have hne : S ≠ ∅ := fun h => by subst h; exact Finset.notMem_empty v hvS
        simp [μ, hvS, hne]
      · simp [hvS]
    rw [hrew]
    exact div_le_div_of_nonneg_right hv (le_of_lt hθ)

/-- Subdigraph monotonicity for `HasRandomDAGOn` and `HasFracAcyclicCover`. -/
lemma hasRandomDAGOn_of_sub [Fintype V] {D₁ D₂ : Digraph V}
    (hle : ∀ u v, D₁.adj u v → D₂.adj u v) {U : Finset V} {p : ℝ}
    (h : HasRandomDAGOn D₂ U p) : HasRandomDAGOn D₁ U p := by
  rcases h with ⟨μ, hnn, hsupp, hsum, hmarg⟩
  exact ⟨μ, hnn, fun S hpos => ⟨(hsupp S hpos).1, Digraph.isAcyclic_of_sub hle (hsupp S hpos).2⟩,
    hsum, hmarg⟩

lemma hasFracAcyclicCover_of_sub [Fintype V] {D₁ D₂ : Digraph V}
    (hle : ∀ u v, D₁.adj u v → D₂.adj u v) {θ : ℝ}
    (h : D₂.HasFracAcyclicCover θ) : D₁.HasFracAcyclicCover θ := by
  rcases h with ⟨hθ, x, hnn, hacyc, hsum, hcov⟩
  exact ⟨hθ, x, hnn, fun S hpos => Digraph.isAcyclic_of_sub hle (hacyc S hpos), hsum, hcov⟩

/-- **Weighted-Stability Minimax Equivalence (via `DPCG.vonNeumann_minimax`):**
On any nonempty finite digraph `D` and `p > 0`, `D` admits a random induced DAG with marginal `≥ p`
(hence `HasFracAcyclicCover D (1 / p)`) if and only if for every probability weight `w : V → ℝ`
(`w ≥ 0`, `∑ w = 1`), there exists an acyclic subset `A` of weight `∑ v ∈ A, w v ≥ p`. -/
theorem hasRandomDAG_iff_weighted_stability [Fintype V] [Nonempty V]
    (D : Digraph V) {p : ℝ} (_hp : 0 < p) :
    HasRandomDAG D p ↔
      ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → (∑ v : V, w v = 1) →
        ∃ A : Finset V, D.IsAcyclic A ∧ p ≤ ∑ v ∈ A, w v := by
  let Acyc := {A : Finset V // D.IsAcyclic A}
  have _ : Nonempty Acyc := ⟨⟨∅, D.isAcyclic_empty⟩⟩
  let M : V → Acyc → ℝ := fun v A => if v ∈ A.1 then 1 else 0
  constructor
  · rintro ⟨μ, hnn, hsupp, hsum, hmarg⟩ w hw hws
    by_contra hno
    push Not at hno
    have hlt : ∑ A : Finset V, μ A * (∑ v ∈ A, w v) < ∑ A : Finset V, μ A * p := by
      have hle : ∀ A : Finset V, μ A * (∑ v ∈ A, w v) ≤ μ A * p := fun A => by
        by_cases hpos : 0 < μ A
        · exact mul_le_mul_of_nonneg_left (le_of_lt (hno A (hsupp A hpos).2)) (le_of_lt hpos)
        · have h0 : μ A = 0 := le_antisymm (not_lt.mp hpos) (hnn A)
          simp [h0]
      have hex_pos : ∃ A₀ : Finset V, 0 < μ A₀ := by
        by_contra hall
        push Not at hall
        have h0 : ∑ A : Finset V, μ A = 0 :=
          Finset.sum_eq_zero fun A _ => le_antisymm (hall A) (hnn A)
        linarith
      obtain ⟨A₀, hA₀⟩ := hex_pos
      exact Finset.sum_lt_sum (fun A _ => hle A)
        ⟨A₀, Finset.mem_univ A₀, mul_lt_mul_of_pos_left (hno A₀ (hsupp A₀ hA₀).2) hA₀⟩
    have hlhs : ∑ A : Finset V, μ A * (∑ v ∈ A, w v) =
        ∑ v : V, w v * (∑ A : Finset V, if v ∈ A then μ A else 0) := by
      have h1 : ∀ A : Finset V, μ A * (∑ v ∈ A, w v) =
          ∑ v : V, if v ∈ A then w v * μ A else 0 := by
        intro A
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun v : V => v ∈ A) = A := by ext v; simp
        rw [hf]
        refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    have hge : p ≤ ∑ v : V, w v * (∑ A : Finset V, if v ∈ A then μ A else 0) := by
      calc p = ∑ v : V, w v * p := by rw [← Finset.sum_mul, hws, one_mul]
        _ ≤ ∑ v : V, w v * (∑ A : Finset V, if v ∈ A then μ A else 0) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmarg v (Finset.mem_univ v)) (hw v)
    have hrhs : ∑ A : Finset V, μ A * p = p := by rw [← Finset.sum_mul, hsum, one_mul]
    linarith
  · intro hstab
    have hdual : p ≤ DPCG.vDual M := by
      obtain ⟨y, hy⟩ := DPCG.exists_colMax_eq_vDual M
      rw [← hy]
      obtain ⟨A, hA, hAw⟩ := hstab y y.nonneg y.sum_eq_one
      have hcol : DPCG.matTVec M y ⟨A, hA⟩ = ∑ v ∈ A, y v := by
        simp [DPCG.matTVec, M, Finset.sum_ite_mem, Finset.univ_inter]
      exact hAw.trans (hcol ▸ DPCG.le_colMax M y ⟨A, hA⟩)
    rw [← DPCG.vonNeumann_minimax M] at hdual
    obtain ⟨x, hx⟩ := DPCG.exists_rowMin_eq_vPrimal M
    let μ : Finset V → ℝ := fun S => if h : D.IsAcyclic S then x ⟨S, h⟩ else 0
    have hsum_eq' : ∑ S : Finset V, μ S = 1 := by
      have h1 : ∑ S : Finset V, μ S = ∑ A : Acyc, x A := by
        have himg : ∑ A : Acyc, x A =
            ∑ S ∈ (Finset.univ : Finset Acyc).image Subtype.val, μ S := by
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun A _ => by simp [μ, A.2]
        rw [himg]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        dsimp only [μ]
        split_ifs with h
        · exact False.elim (hnot (Finset.mem_image.mpr ⟨⟨S, h⟩, Finset.mem_univ _, rfl⟩))
        · rfl
      rw [h1, x.sum_eq_one]
    refine ⟨μ, fun S => by dsimp only [μ]; split_ifs; exact x.nonneg _; exact le_rfl, ?_, hsum_eq', ?_⟩
    · intro S hpos
      refine ⟨Finset.subset_univ S, ?_⟩
      dsimp only [μ] at hpos
      split_ifs at hpos with h
      · exact h
      · linarith
    · intro v _
      have hv_ge : p ≤ DPCG.matVec M x v := hdual.trans (hx ▸ DPCG.rowMin_le M x v)
      have hmv : DPCG.matVec M x v = ∑ S : Finset V, if v ∈ S then μ S else 0 := by
        have himg : DPCG.matVec M x v =
            ∑ S ∈ (Finset.univ : Finset Acyc).image Subtype.val, if v ∈ S then μ S else 0 := by
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          unfold DPCG.matVec M
          refine Finset.sum_congr rfl fun A _ => by
            dsimp only [μ]
            by_cases hvA : v ∈ A.1 <;> simp [hvA, A.2]
        rw [himg]
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        dsimp only [μ]
        split_ifs with hvS hA
        · exact False.elim (hnot (Finset.mem_image.mpr ⟨⟨S, hA⟩, Finset.mem_univ _, rfl⟩))
        · rfl
        · rfl
      linarith

/-- Convenient corollary: weighted stability `a_w ≥ p > 0` implies `HasFracAcyclicCover D (1 / p)`. -/
theorem hasFracAcyclicCover_of_weighted_stability [Fintype V] [Nonempty V]
    (D : Digraph V) {p : ℝ} (hp : 0 < p)
    (hstab : ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → (∑ v : V, w v = 1) →
      ∃ A : Finset V, D.IsAcyclic A ∧ p ≤ ∑ v ∈ A, w v) :
    D.HasFracAcyclicCover (1 / p) :=
  hasFracAcyclicCover_of_hasRandomDAG hp ((hasRandomDAG_iff_weighted_stability D hp).mpr hstab)

/-- **Rank-Monotone Acyclicity Lemma**: if `rk : V → ℕ` is weakly monotone along every arc of `D[W]`
and every rank fiber `{v ∈ W | rk v = r}` is acyclic in `D`, then `W` is acyclic in `D`. -/
theorem isAcyclic_of_rank_monotone {D : Digraph V} {W : Finset V} (rk : V → ℕ)
    (hmono : ∀ u ∈ W, ∀ v ∈ W, D.adj u v → rk u ≤ rk v)
    (hfiber : ∀ r : ℕ, D.IsAcyclic (W.filter (fun v => rk v = r))) :
    D.IsAcyclic W := by
  intro v hv
  have hreach_le : ∀ {a b : V}, Relation.TransGen (D.stepIn W) a b → rk a ≤ rk b := by
    intro a b h
    induction h with
    | single hab => exact hmono _ hab.1 _ hab.2.1 hab.2.2
    | tail _ hbc ih => exact ih.trans (hmono _ hbc.1 _ hbc.2.1 hbc.2.2)
  have hlift : ∀ {a b : V}, Relation.TransGen (D.stepIn W) a b →
      rk a = rk v → rk b = rk v →
      Relation.TransGen (D.stepIn (W.filter (fun z => rk z = rk v))) a b := by
    intro a b h
    induction h with
    | single hab =>
      intro ha hb
      exact Relation.TransGen.single
        ⟨Finset.mem_filter.mpr ⟨hab.1, ha⟩, Finset.mem_filter.mpr ⟨hab.2.1, hb⟩, hab.2.2⟩
    | @tail y z hay hyz ih =>
      intro ha hz
      have h1 : rk a ≤ rk y := hreach_le hay
      have h2 : rk y ≤ rk z := hmono _ hyz.1 _ hyz.2.1 hyz.2.2
      have hy : rk y = rk v := by omega
      exact Relation.TransGen.tail (ih ha hy)
        ⟨Finset.mem_filter.mpr ⟨hyz.1, hy⟩, Finset.mem_filter.mpr ⟨hyz.2.1, hz⟩, hyz.2.2⟩
  exact hfiber (rk v) v (hlift hv rfl rfl)

/-! ### Consistent Clique-Tree / Markov-Tree Random Forest Gluing Engine (`2`-Trees) -/

/-- Helper: conditioning ratio `(if d = 0 then 0 else num / d)` satisfies `0 ≤ r ≤ 1` and `r * d = num`
whenever `0 ≤ num ≤ d`. -/
private lemma condRatio_props {num d : ℝ} (h0 : 0 ≤ num) (hle : num ≤ d) :
    0 ≤ (if d = 0 then 0 else num / d) ∧
    (if d = 0 then 0 else num / d) ≤ 1 ∧
    (if d = 0 then 0 else num / d) * d = num := by
  by_cases hd : d = 0
  · subst hd
    have hnum0 : num = 0 := le_antisymm hle h0
    simp [hnum0]
  · have hdpos : 0 < d := lt_of_le_of_ne (h0.trans hle) (Ne.symm hd)
    simp only [hd, ↓reduceIte]
    exact ⟨div_nonneg h0 (le_of_lt hdpos), (div_le_one hdpos).mpr hle, div_mul_cancel₀ num hd⟩

/-- **Consistent Clique-Tree / Markov-Tree Random Forest Gluing Engine (`2`-Trees):**
On ANY finite `2`-tree `H` (`IsKTree H 2`), given vertex marginals `x : V → ℝ` (`0 ≤ x v ≤ 1`)
and symmetric edge joint probabilities `q : V → V → ℝ` (`0 ≤ q u v`) satisfying on every `H`-edge
`q u v ≤ x u`, `q u v ≤ x v`, `x u + x v - q u v ≤ 1`, and on every `H`-triangle `{u, v, w}`
`0 ≤ x u - q u v - q u w` and `0 ≤ 1 - (x u + x v + x w) + (q u v + q u w + q v w)`,
there exists a probability distribution `μ` on `Finset V` supported strictly on **triangle-free**
vertex subsets of `H` (hence induced forests, hence **acyclic in EVERY orientation of `H`**!)
with exact vertex marginals `x v` and exact edge joint probabilities `q u v`. -/
theorem twoTree_consistent_forest_distribution [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : IsKTree H 2)
    (x : V → ℝ) (q : V → V → ℝ)
    (hx_01 : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1)
    (hq_symm : ∀ u v : V, q u v = q v u)
    (hq_nn : ∀ u v : V, 0 ≤ q u v)
    (hedge : ∀ u v : V, H.Adj u v →
      q u v ≤ x u ∧ q u v ≤ x v ∧ x u + x v - q u v ≤ 1)
    (htri : ∀ u v w : V, H.Adj u v → H.Adj v w → H.Adj u w →
      0 ≤ x u - q u v - q u w ∧
      0 ≤ 1 - (x u + x v + x w) + (q u v + q u w + q v w)) :
    ∃ μ : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ μ S) ∧
      (∀ S : Finset V, 0 < μ S →
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) ∧
      (∑ S : Finset V, μ S = 1) ∧
      (∀ v : V, ∑ S : Finset V, (if v ∈ S then μ S else 0) = x v) ∧
      (∀ u v : V, H.Adj u v →
        ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then μ S else 0) = q u v) := by
  rcases hH with ⟨ord, hord⟩
  let n := Fintype.card V
  let Vm (m : ℕ) : Finset V := (Finset.univ.filter (fun j : Fin n => j.val < m)).image ord
  -- Induct on prefix length `m ≤ n`.
  suffices hind : ∀ m : ℕ, m ≤ n →
      ∃ μ : Finset V → ℝ,
        (∀ S : Finset V, 0 ≤ μ S) ∧
        (∀ S : Finset V, 0 < μ S → S ⊆ Vm m ∧
          ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) ∧
        (∑ S : Finset V, μ S = 1) ∧
        (∀ v ∈ Vm m, ∑ S : Finset V, (if v ∈ S then μ S else 0) = x v) ∧
        (∀ u ∈ Vm m, ∀ v ∈ Vm m, H.Adj u v →
          ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then μ S else 0) = q u v) by
    obtain ⟨μ, hnn, hsupp, hsum, hmarg, hjoint⟩ := hind n le_rfl
    have hVn : Vm n = Finset.univ := by
      ext v
      simp only [Vm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨ord.symm v, (ord.symm v).isLt, ord.apply_symm_apply v⟩
    rw [hVn] at hmarg hjoint
    exact ⟨μ, hnn, fun S hpos => (hsupp S hpos).2, hsum,
      fun v => hmarg v (Finset.mem_univ v),
      fun u v huv => hjoint u (Finset.mem_univ u) v (Finset.mem_univ v) huv⟩
  intro m
  induction m with
  | zero =>
    intro _
    have hV0 : Vm 0 = ∅ := by ext v; simp [Vm]
    refine ⟨fun S => if S = ∅ then 1 else 0,
      fun S => by dsimp only; split_ifs <;> norm_num, ?_, by simp, ?_, ?_⟩
    · intro S hpos
      have hS0 : S = ∅ := by by_contra hne; simp [hne] at hpos
      subst hS0
      exact ⟨Finset.empty_subset _, fun a ha => absurd ha (Finset.notMem_empty a)⟩
    · intro v hv; rw [hV0] at hv; exact absurd hv (Finset.notMem_empty v)
    · intro u hu; rw [hV0] at hu; exact absurd hu (Finset.notMem_empty u)
  | succ m ih =>
    intro hmn
    obtain ⟨μ, hnn, hsupp, hsum, hmarg, hjoint⟩ := ih (by omega)
    let idx : Fin n := ⟨m, by omega⟩
    let w : V := ord idx
    have hidx_val : idx.val = m := rfl
    have hw_not_Vm : w ∉ Vm m := by
      intro hw
      rcases Finset.mem_image.mp hw with ⟨j, hj, hjeq⟩
      have h1 : j.val = m := (congrArg Fin.val (ord.injective hjeq)).trans hidx_val
      have h2 : j.val < m := (Finset.mem_filter.mp hj).2
      omega
    have hVm_succ : Vm (m + 1) = insert w (Vm m) := by
      ext z
      simp only [Vm, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hjm : j.val = m
        · left; congr 1; exact Fin.ext hjm
        · right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨idx, Nat.lt_succ_self m, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    have hμ_zero_w : ∀ S : Finset V, w ∈ S → μ S = 0 := by
      intro S hwS
      by_contra hne
      have hpos : 0 < μ S := lt_of_le_of_ne (hnn S) (Ne.symm hne)
      exact hw_not_Vm ((hsupp S hpos).1 hwS)
    -- Helper: split any sum over `Finset V` into `S` avoiding `w` paired with `insert w S`.
    have hsum_pair : ∀ f : Finset V → ℝ,
        ∑ T : Finset V, f T =
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S), (f S + f (insert w S)) := by
      intro f
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset V => w ∉ T)]
      rw [Finset.sum_add_distrib]
      congr 1
      symm
      refine Finset.sum_bij (fun S _ => insert w S) ?_ ?_ ?_ ?_
      · intro S _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro S1 hS1 S2 hS2 heq
        have h1 : w ∉ S1 := (Finset.mem_filter.mp hS1).2
        have h2 : w ∉ S2 := (Finset.mem_filter.mp hS2).2
        have := congrArg (fun X => X.erase w) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · intro T hT
        have hwT : w ∈ T := by simpa using (Finset.mem_filter.mp hT).2
        exact ⟨T.erase w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase w T⟩,
          Finset.insert_erase hwT⟩
      · intro _ _; rfl
    have hsum_notw : ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S), μ S = 1 := by
      have h1 := hsum_pair μ
      have h2 : ∀ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
          μ S + μ (insert w S) = μ S := fun S _ => by
        rw [hμ_zero_w (insert w S) (Finset.mem_insert_self w S), add_zero]
      rw [Finset.sum_congr rfl h2] at h1
      linarith
    have hsum_notw_mem : ∀ z : V, z ≠ w →
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S), (if z ∈ S then μ S else 0) =
          ∑ S : Finset V, (if z ∈ S then μ S else 0) := by
      intro z hzw
      rw [hsum_pair]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hμ_zero_w (insert w S) (Finset.mem_insert_self w S)]
      split_ifs <;> simp
    have hsum_notw_pair : ∀ z1 z2 : V, z1 ≠ w → z2 ≠ w →
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S), (if z1 ∈ S ∧ z2 ∈ S then μ S else 0) =
          ∑ S : Finset V, (if z1 ∈ S ∧ z2 ∈ S then μ S else 0) := by
      intro z1 z2 _ _
      rw [hsum_pair]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hμ_zero_w (insert w S) (Finset.mem_insert_self w S)]
      split_ifs <;> simp
    -- Split into `m = 0`, `m = 1`, and `m ≥ 2` according to `min m 2`.
    match m with
    | 0 =>
      -- `V_1 = {w}`, independent singleton inclusion with probability `x w`.
      let μ' : Finset V → ℝ := fun T =>
        if w ∈ T then μ (T.erase w) * x w else μ T * (1 - x w)
      have hx0 : 0 ≤ x w := (hx_01 w).1
      have hx1 : x w ≤ 1 := (hx_01 w).2
      refine ⟨μ', ?_, ?_, ?_, ?_, ?_⟩
      · intro T; dsimp only [μ']; split_ifs
        · exact mul_nonneg (hnn _) hx0
        · exact mul_nonneg (hnn _) (sub_nonneg.mpr hx1)
      · intro T hpos
        by_cases hwT : w ∈ T
        · simp only [μ', hwT, ↓reduceIte] at hpos
          have hμpos : 0 < μ (T.erase w) := by
            by_contra hle; have h0 : μ (T.erase w) = 0 := le_antisymm (not_lt.mp hle) (hnn _)
            rw [h0, zero_mul] at hpos; linarith
          have hsub0 := (hsupp (T.erase w) hμpos).1
          have hTeq : T = {w} := by
            have h0 : T.erase w = ∅ := Finset.subset_empty.mp (by simpa [Vm] using hsub0)
            rw [← Finset.insert_erase hwT, h0]; rfl
          subst hTeq
          refine ⟨by rw [hVm_succ]; exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self w _),
            fun a ha b hb _ _ ⟨hab, _, _⟩ => ?_⟩
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact H.loopless.irrefl w hab
        · simp only [μ', hwT, ↓reduceIte] at hpos
          have hμpos : 0 < μ T := by
            by_contra hle; have h0 : μ T = 0 := le_antisymm (not_lt.mp hle) (hnn _)
            rw [h0, zero_mul] at hpos; linarith
          exact ⟨(hsupp T hμpos).1.trans (by rw [hVm_succ]; exact Finset.subset_insert _ _),
            (hsupp T hμpos).2⟩
      · rw [hsum_pair]
        have hstep : ∀ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
            μ' S + μ' (insert w S) = μ S := fun S hS => by
          have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
          simp only [μ', hwS, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hwS]
          ring
        rw [Finset.sum_congr rfl hstep, hsum_notw]
      · intro v hv
        rw [hVm_succ] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv0
        · rw [hsum_pair]
          have hstep : ∀ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
              (if w ∈ S then μ' S else 0) + (if w ∈ insert w S then μ' (insert w S) else 0) =
                μ S * x w := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            simp [μ', hwS, Finset.erase_insert hwS]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hsum_notw, one_mul]
        · simp [Vm] at hv0
      · intro u hu v hv huv
        have hV1 : Vm 1 = {w} := by rw [hVm_succ]; ext z; simp [Vm]
        rw [hV1, Finset.mem_singleton] at hu hv
        subst hu; subst hv; exact False.elim (H.loopless.irrefl _ huv)
    | 1 =>
      -- `V_2 = {u, w}` with `H.Adj u w`.
      let P := Finset.univ.filter (fun j : Fin n => j < idx ∧ H.Adj (ord j) w)
      have hP1 : P.card = 1 := by
        have h := (hord idx).2
        rw [hidx_val] at h
        simpa [P, w] using h
      obtain ⟨ju, hPeq⟩ := Finset.card_eq_one.mp hP1
      have hju_mem : ju ∈ P := by rw [hPeq]; exact Finset.mem_singleton_self ju
      have hju_lt : ju < idx := (Finset.mem_filter.mp hju_mem).2.1
      have hju_lt1 : ju.val < 1 := by change ju.val < idx.val at hju_lt; rw [hidx_val] at hju_lt; exact hju_lt
      have huw : H.Adj (ord ju) w := (Finset.mem_filter.mp hju_mem).2.2
      let u := ord ju
      have huVm : u ∈ Vm 1 := Finset.mem_image.mpr ⟨ju, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hju_lt1⟩, rfl⟩
      have huw_ne : u ≠ w := H.ne_of_adj huw
      have hV1_eq : Vm 1 = {u} := by
        ext z
        simp only [Vm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, rfl⟩; congr 1; exact Fin.ext (by omega)
        · rintro rfl; exact ⟨ju, hju_lt1, rfl⟩
      have hEdge := hedge u w huw
      -- Conditional probability of `w` given `u ∈ S` vs `u ∉ S`.
      let c1 : ℝ := if x u = 0 then 0 else q u w / x u
      let c0 : ℝ := if 1 - x u = 0 then 0 else (x w - q u w) / (1 - x u)
      have hc1 := condRatio_props (hq_nn u w) hEdge.1
      have hc0 := condRatio_props (d := 1 - x u) (sub_nonneg.mpr hEdge.2.1) (by linarith [hEdge.2.2])
      let cond (S : Finset V) : ℝ := if u ∈ S then c1 else c0
      have hcond_01 : ∀ S : Finset V, 0 ≤ cond S ∧ cond S ≤ 1 := fun S => by
        dsimp only [cond]; split_ifs
        · exact ⟨hc1.1, hc1.2.1⟩
        · exact ⟨hc0.1, hc0.2.1⟩
      let μ' : Finset V → ℝ := fun T =>
        if w ∈ T then μ (T.erase w) * cond (T.erase w) else μ T * (1 - cond T)
      have hmu_u : ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
          (if u ∈ S then μ S else 0) = x u := by
        rw [hsum_notw_mem u huw_ne, hmarg u huVm]
      have hmu_notu : ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
          (if u ∉ S then μ S else 0) = 1 - x u := by
        have hadd : (∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S), (if u ∈ S then μ S else 0)) +
            (∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S), (if u ∉ S then μ S else 0)) =
            ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S), μ S := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by by_cases h : u ∈ S <;> simp [h]
        linarith
      refine ⟨μ', ?_, ?_, ?_, ?_, ?_⟩
      · intro T; dsimp only [μ']; split_ifs
        · exact mul_nonneg (hnn _) (hcond_01 _).1
        · exact mul_nonneg (hnn _) (sub_nonneg.mpr (hcond_01 _).2)
      · intro T hpos
        have hTsub : T ⊆ Vm 2 := by
          by_cases hwT : w ∈ T
          · simp only [μ', hwT, ↓reduceIte] at hpos
            have hμpos : 0 < μ (T.erase w) := by
              by_contra hle; have h0 : μ (T.erase w) = 0 := le_antisymm (not_lt.mp hle) (hnn _)
              rw [h0, zero_mul] at hpos; linarith
            rw [← Finset.insert_erase hwT, hVm_succ]
            exact Finset.insert_subset_insert w (hsupp _ hμpos).1
          · simp only [μ', hwT, ↓reduceIte] at hpos
            have hμpos : 0 < μ T := by
              by_contra hle; have h0 : μ T = 0 := le_antisymm (not_lt.mp hle) (hnn _)
              rw [h0, zero_mul] at hpos; linarith
            rw [hVm_succ]
            exact (hsupp _ hμpos).1.trans (Finset.subset_insert w _)
        refine ⟨hTsub, fun a ha b hb c hc ⟨hab, hbc, hca⟩ => ?_⟩
        -- `Vm 2 = {w, u}` has size `≤ 2`, so no 3 pairwise-adjacent vertices exist!
        have hV2 : Vm 2 = {w, u} := by rw [hVm_succ, hV1_eq]
        have ha' := hV2 ▸ hTsub ha
        have hb' := hV2 ▸ hTsub hb
        have hc' := hV2 ▸ hTsub hc
        rcases Finset.mem_insert.mp ha' with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb' with rfl | hb' <;>
        rcases Finset.mem_insert.mp hc' with rfl | hc'
        all_goals try rw [Finset.mem_singleton] at ha'
        all_goals try rw [Finset.mem_singleton] at hb'
        all_goals try rw [Finset.mem_singleton] at hc'
        all_goals subst_vars
        all_goals first | exact H.loopless.irrefl _ hab | exact H.loopless.irrefl _ hbc | exact H.loopless.irrefl _ hca
      · rw [hsum_pair]
        have hstep : ∀ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
            μ' S + μ' (insert w S) = μ S := fun S hS => by
          have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
          simp only [μ', hwS, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hwS]
          ring
        rw [Finset.sum_congr rfl hstep, hsum_notw]
      · intro z hz
        rw [hVm_succ] at hz
        rcases Finset.mem_insert.mp hz with rfl | hzVm
        · rw [hsum_pair]
          have hstep : ∀ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
              (if w ∈ S then μ' S else 0) + (if w ∈ insert w S then μ' (insert w S) else 0) =
                (if u ∈ S then μ S else 0) * c1 + (if u ∉ S then μ S else 0) * c0 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            simp only [hwS, Finset.mem_insert_self, ↓reduceIte, zero_add, μ',
              Finset.erase_insert hwS, cond]
            by_cases huS : u ∈ S <;> simp [huS]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, hmu_u, hmu_notu]
          have h1 : x u * c1 = q u w := by rw [mul_comm]; exact hc1.2.2
          have h2 : (1 - x u) * c0 = x w - q u w := by rw [mul_comm]; exact hc0.2.2
          linarith
        · have hzw : z ≠ w := fun h => hw_not_Vm (h ▸ hzVm)
          rw [hsum_pair]
          have hstep : ∀ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
              (if z ∈ S then μ' S else 0) + (if z ∈ insert w S then μ' (insert w S) else 0) =
                if z ∈ S then μ S else 0 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            have hmem : z ∈ insert w S ↔ z ∈ S := by simp [hzw]
            simp only [hmem, μ', hwS, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hwS]
            by_cases hzS : z ∈ S
            · simp [hzS]; ring
            · simp [hzS]
          rw [Finset.sum_congr rfl hstep, hsum_notw_mem z hzw, hmarg z hzVm]
      · intro a ha b hb hab
        have hV2 : Vm 2 = {w, u} := by rw [hVm_succ, hV1_eq]
        rw [hV2] at ha hb
        have hpair_uw : ∑ T : Finset V, (if u ∈ T ∧ w ∈ T then μ' T else 0) = q u w := by
          rw [hsum_pair]
          have hstep : ∀ S ∈ Finset.univ.filter (fun S : Finset V => w ∉ S),
              (if u ∈ S ∧ w ∈ S then μ' S else 0) +
              (if u ∈ insert w S ∧ w ∈ insert w S then μ' (insert w S) else 0) =
                (if u ∈ S then μ S else 0) * c1 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            have hmem : u ∈ insert w S ↔ u ∈ S := by simp [huw_ne]
            simp only [hwS, and_false, ↓reduceIte, zero_add, hmem, Finset.mem_insert_self,
              and_true, μ', Finset.erase_insert hwS, cond]
            by_cases huS : u ∈ S <;> simp [huS]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hmu_u, mul_comm]
          exact hc1.2.2
        rcases Finset.mem_insert.mp ha with rfl | ha <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact False.elim (H.loopless.irrefl _ hab)
        · rw [Finset.mem_singleton.mp hb, hq_symm w u]
          rw [← hpair_uw]
          exact Finset.sum_congr rfl fun T _ => by simp [and_comm]
        · rw [Finset.mem_singleton.mp ha]; exact hpair_uw
        · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
          exact False.elim (H.loopless.irrefl _ hab)
    | m' + 2 =>
      -- `m = m' + 2 ≥ 2`: `w` attaches to a unique parent edge `{u, v}` in `Vm (m' + 2)`!
      let mcur := m' + 2
      let P := Finset.univ.filter (fun j : Fin n => j < idx ∧ H.Adj (ord j) w)
      have hP2 : P.card = 2 := by
        have h := (hord idx).2
        have hm2 : min idx.val 2 = 2 := by rw [hidx_val]; omega
        simpa [P, w, hm2] using h
      obtain ⟨ju, jv, hjne, hPeq⟩ := Finset.card_eq_two.mp hP2
      have hju_mem : ju ∈ P := by rw [hPeq]; simp
      have hjv_mem : jv ∈ P := by rw [hPeq]; simp
      have hju_lt : ju < idx := (Finset.mem_filter.mp hju_mem).2.1
      have hjv_lt : jv < idx := (Finset.mem_filter.mp hjv_mem).2.1
      have hju_ltm : ju.val < mcur := by change ju.val < idx.val at hju_lt; rw [hidx_val] at hju_lt; exact hju_lt
      have hjv_ltm : jv.val < mcur := by change jv.val < idx.val at hjv_lt; rw [hidx_val] at hjv_lt; exact hjv_lt
      have huw : H.Adj (ord ju) w := (Finset.mem_filter.mp hju_mem).2.2
      have hvw : H.Adj (ord jv) w := (Finset.mem_filter.mp hjv_mem).2.2
      let u := ord ju
      let v := ord jv
      have huv : H.Adj u v := (hord idx).1 ju jv hju_lt hjv_lt hjne huw hvw
      have huv_ne : u ≠ v := H.ne_of_adj huv
      have huw_ne : u ≠ w := H.ne_of_adj huw
      have hvw_ne : v ≠ w := H.ne_of_adj hvw
      have huVm : u ∈ Vm mcur :=
        Finset.mem_image.mpr ⟨ju, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hju_ltm⟩, rfl⟩
      have hvVm : v ∈ Vm mcur :=
        Finset.mem_image.mpr ⟨jv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv_ltm⟩, rfl⟩
      -- Every `H`-neighbor of `w` in `Vm mcur` is `u` or `v`.
      have hw_nbrs : ∀ z ∈ Vm mcur, H.Adj z w → z = u ∨ z = v := by
        intro z hz hzw
        rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
        have hjlt : j < idx := by
          change j.val < idx.val; rw [hidx_val]; exact (Finset.mem_filter.mp hj).2
        have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt, hzw⟩
        rw [hPeq] at hjP
        rcases Finset.mem_insert.mp hjP with rfl | hjP
        · exact Or.inl rfl
        · exact Or.inr (congrArg ord (Finset.mem_singleton.mp hjP))
      -- Four state probabilities of `(u ∈ S, v ∈ S)` under `μ`.
      let Snotw := Finset.univ.filter (fun S : Finset V => w ∉ S)
      let p11 : ℝ := q u v
      let p10 : ℝ := x u - q u v
      let p01 : ℝ := x v - q u v
      let p00 : ℝ := 1 - x u - x v + q u v
      have hp11_eq : ∑ S ∈ Snotw, (if u ∈ S ∧ v ∈ S then μ S else 0) = p11 := by
        rw [hsum_notw_pair u v huw_ne hvw_ne, hjoint u huVm v hvVm huv]
      have hp10_eq : ∑ S ∈ Snotw, (if u ∈ S ∧ v ∉ S then μ S else 0) = p10 := by
        have hadd : (∑ S ∈ Snotw, (if u ∈ S ∧ v ∈ S then μ S else 0)) +
            (∑ S ∈ Snotw, (if u ∈ S ∧ v ∉ S then μ S else 0)) =
            ∑ S ∈ Snotw, (if u ∈ S then μ S else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
        have hu_eq : ∑ S ∈ Snotw, (if u ∈ S then μ S else 0) = x u := by
          rw [hsum_notw_mem u huw_ne, hmarg u huVm]
        linarith
      have hp01_eq : ∑ S ∈ Snotw, (if u ∉ S ∧ v ∈ S then μ S else 0) = p01 := by
        have hadd : (∑ S ∈ Snotw, (if u ∈ S ∧ v ∈ S then μ S else 0)) +
            (∑ S ∈ Snotw, (if u ∉ S ∧ v ∈ S then μ S else 0)) =
            ∑ S ∈ Snotw, (if v ∈ S then μ S else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
        have hv_eq : ∑ S ∈ Snotw, (if v ∈ S then μ S else 0) = x v := by
          rw [hsum_notw_mem v hvw_ne, hmarg v hvVm]
        linarith
      have hp00_eq : ∑ S ∈ Snotw, (if u ∉ S ∧ v ∉ S then μ S else 0) = p00 := by
        have hadd : (∑ S ∈ Snotw, (if u ∈ S ∧ v ∈ S then μ S else 0)) +
            (∑ S ∈ Snotw, (if u ∈ S ∧ v ∉ S then μ S else 0)) +
            (∑ S ∈ Snotw, (if u ∉ S ∧ v ∈ S then μ S else 0)) +
            (∑ S ∈ Snotw, (if u ∉ S ∧ v ∉ S then μ S else 0)) =
            ∑ S ∈ Snotw, μ S := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
        linarith
      -- Triangle inequalities on `{u, v, w}` (in all 3 permutations).
      have htri_u := htri u v w huv hvw huw
      have htri_v := htri v u w huv.symm huw hvw
      have htri_w := htri w u v huw.symm huv hvw.symm
      rw [hq_symm v u] at htri_v
      rw [hq_symm w u, hq_symm w v] at htri_w
      -- Conditional probabilities of including `w` given `(u ∈ S, v ∈ S)`.
      let c10 : ℝ := if p10 = 0 then 0 else q u w / p10
      let c01 : ℝ := if p01 = 0 then 0 else q v w / p01
      let c00 : ℝ := if p00 = 0 then 0 else (x w - q u w - q v w) / p00
      have hc10 := condRatio_props (num := q u w) (d := p10) (hq_nn u w) (by dsimp only [p10]; linarith [htri_u.1])
      have hc01 := condRatio_props (num := q v w) (d := p01) (hq_nn v w) (by dsimp only [p01]; linarith [htri_v.1])
      have hc00 := condRatio_props (num := x w - q u w - q v w) (d := p00) (by linarith [htri_w.1]) (by dsimp only [p00]; linarith [htri_u.2])
      let cond (S : Finset V) : ℝ :=
        if u ∈ S then (if v ∈ S then 0 else c10) else (if v ∈ S then c01 else c00)
      have hcond_01 : ∀ S : Finset V, 0 ≤ cond S ∧ cond S ≤ 1 := fun S => by
        dsimp only [cond]
        split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨hc10.1, hc10.2.1⟩
        · exact ⟨hc01.1, hc01.2.1⟩
        · exact ⟨hc00.1, hc00.2.1⟩
      let μ' : Finset V → ℝ := fun T =>
        if w ∈ T then μ (T.erase w) * cond (T.erase w) else μ T * (1 - cond T)
      refine ⟨μ', ?_, ?_, ?_, ?_, ?_⟩
      · intro T; dsimp only [μ']; split_ifs
        · exact mul_nonneg (hnn _) (hcond_01 _).1
        · exact mul_nonneg (hnn _) (sub_nonneg.mpr (hcond_01 _).2)
      · intro T hpos
        by_cases hwT : w ∈ T
        · simp only [μ', hwT, ↓reduceIte] at hpos
          have hμpos : 0 < μ (T.erase w) := by
            by_contra hle; have h0 : μ (T.erase w) = 0 := le_antisymm (not_lt.mp hle) (hnn _)
            rw [h0, zero_mul] at hpos; linarith
          have hcpos : 0 < cond (T.erase w) := by
            by_contra hle; have h0 : cond (T.erase w) = 0 := le_antisymm (not_lt.mp hle) (hcond_01 _).1
            rw [h0, mul_zero] at hpos; linarith
          have hnot_both : ¬ (u ∈ T.erase w ∧ v ∈ T.erase w) := by
            rintro ⟨hu', hv'⟩
            simp [cond, hu', hv'] at hcpos
          have hsub_er := (hsupp (T.erase w) hμpos).1
          have htf_er := (hsupp (T.erase w) hμpos).2
          refine ⟨by rw [← Finset.insert_erase hwT, hVm_succ]; exact Finset.insert_subset_insert w hsub_er, ?_⟩
          intro a ha b hb c hc ⟨hab, hbc, hca⟩
          -- If none of `a, b, c` is `w`, all lie in `T.erase w`, contradicting `htf_er`.
          -- If one is `w`, the other two are distinct `H`-neighbors of `w` in `T.erase w ⊆ Vm mcur`,
          -- hence must be `{u, v}`, contradicting `hnot_both`!
          have htri_w_contra : ∀ x ∈ T, ∀ y ∈ T, H.Adj x w → H.Adj y w → H.Adj x y → False := by
            intro x hx y hy hxw hyw hxy
            have hxne : x ≠ w := H.ne_of_adj hxw
            have hyne : y ≠ w := H.ne_of_adj hyw
            have hx_er : x ∈ T.erase w := Finset.mem_erase.mpr ⟨hxne, hx⟩
            have hy_er : y ∈ T.erase w := Finset.mem_erase.mpr ⟨hyne, hy⟩
            rcases hw_nbrs x (hsub_er hx_er) hxw with rfl | rfl <;>
            rcases hw_nbrs y (hsub_er hy_er) hyw with rfl | rfl
            · exact H.loopless.irrefl _ hxy
            · exact hnot_both ⟨hx_er, hy_er⟩
            · exact hnot_both ⟨hy_er, hx_er⟩
            · exact H.loopless.irrefl _ hxy
          by_cases haw : a = w
          · subst haw; exact htri_w_contra b hb c hc hab.symm hca hbc
          · by_cases hbw : b = w
            · subst hbw; exact htri_w_contra a ha c hc hab hbc.symm hca.symm
            · by_cases hcw : c = w
              · subst hcw; exact htri_w_contra a ha b hb hca.symm hbc hab
              · exact htf_er a (Finset.mem_erase.mpr ⟨haw, ha⟩)
                  b (Finset.mem_erase.mpr ⟨hbw, hb⟩) c (Finset.mem_erase.mpr ⟨hcw, hc⟩) ⟨hab, hbc, hca⟩
        · simp only [μ', hwT, ↓reduceIte] at hpos
          have hμpos : 0 < μ T := by
            by_contra hle; have h0 : μ T = 0 := le_antisymm (not_lt.mp hle) (hnn _)
            rw [h0, zero_mul] at hpos; linarith
          exact ⟨(hsupp T hμpos).1.trans (by rw [hVm_succ]; exact Finset.subset_insert w _),
            (hsupp T hμpos).2⟩
      · rw [hsum_pair]
        have hstep : ∀ S ∈ Snotw, μ' S + μ' (insert w S) = μ S := fun S hS => by
          have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
          simp only [μ', hwS, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hwS]
          ring
        rw [Finset.sum_congr rfl hstep, hsum_notw]
      · intro z hz
        rw [hVm_succ] at hz
        rcases Finset.mem_insert.mp hz with rfl | hzVm
        · rw [hsum_pair]
          have hstep : ∀ S ∈ Snotw,
              (if w ∈ S then μ' S else 0) + (if w ∈ insert w S then μ' (insert w S) else 0) =
                (if u ∈ S ∧ v ∉ S then μ S else 0) * c10 +
                (if u ∉ S ∧ v ∈ S then μ S else 0) * c01 +
                (if u ∉ S ∧ v ∉ S then μ S else 0) * c00 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            simp only [hwS, Finset.mem_insert_self, ↓reduceIte, zero_add, μ',
              Finset.erase_insert hwS, cond]
            by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hp10_eq, hp01_eq, hp00_eq]
          have h1 : p10 * c10 = q u w := by rw [mul_comm]; exact hc10.2.2
          have h2 : p01 * c01 = q v w := by rw [mul_comm]; exact hc01.2.2
          have h3 : p00 * c00 = x w - q u w - q v w := by rw [mul_comm]; exact hc00.2.2
          linarith
        · have hzw : z ≠ w := fun h => hw_not_Vm (h ▸ hzVm)
          rw [hsum_pair]
          have hstep : ∀ S ∈ Snotw,
              (if z ∈ S then μ' S else 0) + (if z ∈ insert w S then μ' (insert w S) else 0) =
                if z ∈ S then μ S else 0 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            have hmem : z ∈ insert w S ↔ z ∈ S := by simp [hzw]
            simp only [hmem, μ', hwS, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hwS]
            by_cases hzS : z ∈ S
            · simp [hzS]; ring
            · simp [hzS]
          rw [Finset.sum_congr rfl hstep, hsum_notw_mem z hzw, hmarg z hzVm]
      · intro a ha b hb hab
        rw [hVm_succ] at ha hb
        have hpair_uw : ∑ T : Finset V, (if u ∈ T ∧ w ∈ T then μ' T else 0) = q u w := by
          rw [hsum_pair]
          have hstep : ∀ S ∈ Snotw,
              (if u ∈ S ∧ w ∈ S then μ' S else 0) +
              (if u ∈ insert w S ∧ w ∈ insert w S then μ' (insert w S) else 0) =
                (if u ∈ S ∧ v ∉ S then μ S else 0) * c10 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            have hmem : u ∈ insert w S ↔ u ∈ S := by simp [huw_ne]
            simp only [hwS, and_false, ↓reduceIte, zero_add, hmem, Finset.mem_insert_self,
              and_true, μ', Finset.erase_insert hwS, cond]
            by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hp10_eq, mul_comm]
          exact hc10.2.2
        have hpair_vw : ∑ T : Finset V, (if v ∈ T ∧ w ∈ T then μ' T else 0) = q v w := by
          rw [hsum_pair]
          have hstep : ∀ S ∈ Snotw,
              (if v ∈ S ∧ w ∈ S then μ' S else 0) +
              (if v ∈ insert w S ∧ w ∈ insert w S then μ' (insert w S) else 0) =
                (if u ∉ S ∧ v ∈ S then μ S else 0) * c01 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            have hmem : v ∈ insert w S ↔ v ∈ S := by simp [hvw_ne]
            simp only [hwS, and_false, ↓reduceIte, zero_add, hmem, Finset.mem_insert_self,
              and_true, μ', Finset.erase_insert hwS, cond]
            by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S <;> simp [huS, hvS]
          rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hp01_eq, mul_comm]
          exact hc01.2.2
        rcases Finset.mem_insert.mp ha with rfl | haVm <;>
        rcases Finset.mem_insert.mp hb with rfl | hbVm
        · exact False.elim (H.loopless.irrefl _ hab)
        · rcases hw_nbrs b hbVm hab.symm with rfl | rfl
          · rw [hq_symm w u, ← hpair_uw]; exact Finset.sum_congr rfl fun T _ => by simp [and_comm]
          · rw [hq_symm w v, ← hpair_vw]; exact Finset.sum_congr rfl fun T _ => by simp [and_comm]
        · rcases hw_nbrs a haVm hab with rfl | rfl
          · exact hpair_uw
          · exact hpair_vw
        · have haw : a ≠ w := fun h => hw_not_Vm (h ▸ haVm)
          have hbw : b ≠ w := fun h => hw_not_Vm (h ▸ hbVm)
          rw [hsum_pair]
          have hstep : ∀ S ∈ Snotw,
              (if a ∈ S ∧ b ∈ S then μ' S else 0) +
              (if a ∈ insert w S ∧ b ∈ insert w S then μ' (insert w S) else 0) =
                if a ∈ S ∧ b ∈ S then μ S else 0 := fun S hS => by
            have hwS : w ∉ S := (Finset.mem_filter.mp hS).2
            have ha' : a ∈ insert w S ↔ a ∈ S := by simp [haw]
            have hb' : b ∈ insert w S ↔ b ∈ S := by simp [hbw]
            simp only [ha', hb', μ', hwS, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hwS]
            by_cases h : a ∈ S ∧ b ∈ S
            · simp [h]; ring
            · simp [h]
          rw [Finset.sum_congr rfl hstep, hsum_notw_pair a b haw hbw, hjoint a haVm b hbVm hab]

/-- **Multi-Label Partial `2`-Tree Random Forest Law:**
For any partial `2`-tree `G` with vertex labels `lab : V → ι` and probabilities `p : ι → ℝ`
(`0 ≤ p i`) satisfying `p i + p j + p k ≤ 1` (3 distinct), `3 * p i / 2 + p j ≤ 1` (2 equal),
and `3 * p i / 2 ≤ 1` (3 equal), there exists a probability distribution `μ` on `Finset V`
supported strictly on induced forests (acyclic in EVERY orientation of `G`), with exact vertex
marginals `p (lab v)` and ZERO edges between distinct labels in its support! -/
theorem partialTwoTree_multilabel_forest_law [Fintype V] [DecidableEq V] {ι : Type*}
    {G : SimpleGraph V} (hG : IsPartialKTree G 2)
    (lab : V → ι) (p : ι → ℝ)
    (hp_nn : ∀ i : ι, 0 ≤ p i)
    (h3 : ∀ i j k : ι, i ≠ j → j ≠ k → i ≠ k → p i + p j + p k ≤ 1)
    (h2 : ∀ i j : ι, i ≠ j → 3 * p i / 2 + p j ≤ 1)
    (h1 : ∀ i : ι, 3 * p i / 2 ≤ 1) :
    ∃ μ : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ μ S) ∧
      (∀ S : Finset V, 0 < μ S →
        (∀ D : Digraph V, D.IsOriented → digraphUnderlying D ≤ G → D.IsAcyclic S) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → lab u = lab v) ∧
        (∀ v ∈ S, 0 < p (lab v))) ∧
      (∑ S : Finset V, μ S = 1) ∧
      (∀ v : V, ∑ S : Finset V, (if v ∈ S then μ S else 0) = p (lab v)) := by
  rcases hG with ⟨H, hH, hGH⟩
  let x : V → ℝ := fun v => p (lab v)
  let q : V → V → ℝ := fun u v => if lab u = lab v then p (lab u) / 2 else 0
  have hp_le1 : ∀ i : ι, p i ≤ 1 := fun i => by linarith [hp_nn i, h1 i]
  have hx_01 : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := fun v => ⟨hp_nn (lab v), hp_le1 (lab v)⟩
  have hq_symm : ∀ u v : V, q u v = q v u := fun u v => by
    dsimp only [q]; by_cases h : lab u = lab v
    · simp [h]
    · simp [h, Ne.symm h]
  have hq_nn : ∀ u v : V, 0 ≤ q u v := fun u v => by
    dsimp only [q]; split_ifs
    · linarith [hp_nn (lab u)]
    · exact le_rfl
  have hedge : ∀ u v : V, H.Adj u v → q u v ≤ x u ∧ q u v ≤ x v ∧ x u + x v - q u v ≤ 1 := by
    intro u v _
    dsimp only [x, q]
    by_cases h : lab u = lab v
    · simp only [h, ↓reduceIte]
      refine ⟨by linarith [hp_nn (lab v)], by linarith [hp_nn (lab v)], by linarith [h1 (lab v)]⟩
    · simp only [h, ↓reduceIte, sub_zero]
      refine ⟨hp_nn _, hp_nn _, by linarith [hp_nn (lab u), h2 (lab u) (lab v) h]⟩
  have htri : ∀ u v w : V, H.Adj u v → H.Adj v w → H.Adj u w →
      0 ≤ x u - q u v - q u w ∧
      0 ≤ 1 - (x u + x v + x w) + (q u v + q u w + q v w) := by
    intro u v w _ _ _
    dsimp only [x, q]
    by_cases huv : lab u = lab v <;> by_cases huw : lab u = lab w <;> by_cases hvw : lab v = lab w
    · simp only [huv, hvw, ↓reduceIte]
      exact ⟨by linarith, by linarith [h1 (lab w)]⟩
    · exfalso; exact hvw (huv.symm.trans huw)
    · exfalso; exact huw (huv.trans hvw)
    · simp only [huv, hvw, ↓reduceIte]
      exact ⟨by linarith [hp_nn (lab v)], by linarith [h2 (lab v) (lab w) hvw]⟩
    · exfalso; exact huv (huw.trans hvw.symm)
    · have hne_wv : lab w ≠ lab v := Ne.symm hvw
      simp only [huw, hne_wv, hvw, ↓reduceIte]
      exact ⟨by linarith [hp_nn (lab w)], by linarith [h2 (lab w) (lab v) hne_wv]⟩
    · simp only [huw, hvw, ↓reduceIte]
      exact ⟨by linarith [hp_nn (lab u)], by linarith [h2 (lab w) (lab u) (Ne.symm huw)]⟩
    · simp only [huv, huw, hvw, ↓reduceIte]
      exact ⟨by linarith [hp_nn (lab u)], by linarith [h3 (lab u) (lab v) (lab w) huv hvw huw]⟩
  obtain ⟨μ, hnn, htf, hsum, hmarg, hjoint⟩ :=
    twoTree_consistent_forest_distribution hH x q hx_01 hq_symm hq_nn hedge htri
  refine ⟨μ, hnn, ?_, hsum, hmarg⟩
  intro S hpos
  refine ⟨fun D hOr hDG => isAcyclic_of_triangleFree_in_kTree hH hOr (hDG.trans hGH) (htf S hpos), ?_, ?_⟩
  · intro u hu v hv huvG
    by_contra hne
    have hq0 : q u v = 0 := by simp [q, hne]
    have h0 := hjoint u v (hGH huvG)
    rw [hq0] at h0
    have hle : μ S ≤ ∑ T : Finset V, if u ∈ T ∧ v ∈ T then μ T else 0 := by
      have hterm : μ S = if u ∈ S ∧ v ∈ S then μ S else 0 := by simp [hu, hv]
      rw [hterm]
      exact Finset.single_le_sum (f := fun T : Finset V => if u ∈ T ∧ v ∈ T then μ T else 0)
        (fun T _ => by split_ifs; exact hnn T; exact le_rfl) (Finset.mem_univ S)
    linarith
  · intro v hv
    by_contra hle
    have hp0 : p (lab v) = 0 := le_antisymm (not_lt.mp hle) (hp_nn (lab v))
    have hm0 := hmarg v
    dsimp only [x] at hm0
    rw [hp0] at hm0
    have hge : μ S ≤ ∑ T : Finset V, if v ∈ T then μ T else 0 := by
      have hterm : μ S = if v ∈ S then μ S else 0 := by simp [hv]
      rw [hterm]
      exact Finset.single_le_sum (f := fun T : Finset V => if v ∈ T then μ T else 0)
        (fun T _ => by split_ifs; exact hnn T; exact le_rfl) (Finset.mem_univ S)
    linarith

/-- Every oriented partial `2`-tree admits a random induced DAG with marginal `2 / 3` at every vertex
(and hence `HasFracAcyclicCover D (3 / 2)`). -/
theorem partialTwoTree_randomDAG_two_thirds [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (hpk : IsPartialKTree (digraphUnderlying D) 2) :
    HasRandomDAG D (2 / 3 : ℝ) ∧ D.HasFracAcyclicCover (3 / 2 : ℝ) := by
  obtain ⟨μ, hnn, hsupp, hsum, hmarg⟩ :=
    partialTwoTree_multilabel_forest_law hpk (fun _ : V => ()) (fun _ : Unit => (2 / 3 : ℝ))
      (fun _ => by norm_num)
      (fun i j _ hij => False.elim (hij (Subsingleton.elim i j)))
      (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
      (fun _ => by norm_num)
  have hrand : HasRandomDAG D (2 / 3 : ℝ) :=
    ⟨μ, hnn, fun S hpos => ⟨Finset.subset_univ S, (hsupp S hpos).1 D hOr le_rfl⟩,
      hsum, fun v _ => by
        have hv := hmarg v
        convert le_of_eq hv.symm using 2
        split_ifs <;> rfl⟩
  have hcov : D.HasFracAcyclicCover (3 / 2 : ℝ) := by
    have h := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 2 / 3) hrand
    simpa [show (1 : ℝ) / (2 / 3 : ℝ) = 3 / 2 by norm_num] using h
  exact ⟨hrand, hcov⟩

end RandomDAGAndTwoTrees

/-! ## Section 3: Finite Clique-Extension Automaton for `(p, b)`-Dicolorings on `k`-Trees -/

section CliqueExtensionAutomaton

variable {V : Type*}

/-- A `(p, b)`-dicoloring of a finite digraph `D`: each vertex receives a `b`-element subset of
`Fin p`, and every color class `{v | c ∈ C v}` is acyclic in `D`. -/
def HasPBDicoloring [Fintype V] (D : Digraph V) (p b : ℕ) : Prop :=
  ∃ C : V → Finset (Fin p),
    (∀ v : V, (C v).card = b) ∧
    (∀ c : Fin p, D.IsAcyclic (Finset.univ.filter (fun v : V => c ∈ C v)))

/-- Every `(p, b)`-dicoloring (`1 ≤ b`, `1 ≤ p`) induces a random induced DAG with marginal `b / p`. -/
theorem hasRandomDAG_of_hasPBDicoloring [Fintype V] {D : Digraph V} {p b : ℕ}
    (hp : 1 ≤ p) (h : HasPBDicoloring D p b) :
    HasRandomDAG D ((b : ℝ) / (p : ℝ)) := by
  rcases h with ⟨C, hcard, hacyc⟩
  let cls (c : Fin p) : Finset V := Finset.univ.filter (fun v => c ∈ C v)
  let μ : Finset V → ℝ := fun S =>
    ((Finset.univ.filter (fun c : Fin p => cls c = S)).card : ℝ) / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨μ, fun S => div_nonneg (Nat.cast_nonneg _) (le_of_lt hp_pos), ?_, ?_, ?_⟩
  · intro S hpos
    refine ⟨Finset.subset_univ S, ?_⟩
    have hcard_pos : 0 < (Finset.univ.filter (fun c : Fin p => cls c = S)).card := by
      have : (0 : ℝ) < ((Finset.univ.filter (fun c : Fin p => cls c = S)).card : ℝ) :=
        (div_pos_iff_of_pos_right hp_pos).mp hpos
      exact_mod_cast this
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_pos
    rw [← (Finset.mem_filter.mp hc).2]
    exact hacyc c
  · dsimp only [μ]
    rw [← Finset.sum_div]
    have hsum_nat : ∑ S : Finset V, (Finset.univ.filter (fun c : Fin p => cls c = S)).card = p := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset V)))
          (fun S => Finset.univ.filter (fun c : Fin p => cls c = S)) := by
        intro S1 _ S2 _ hne
        exact Finset.disjoint_left.mpr fun c h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbi : (Finset.univ : Finset (Finset V)).biUnion
          (fun S => Finset.univ.filter (fun c : Fin p => cls c = S)) = Finset.univ := by
        ext c; simp
      rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_fin]
    have hcast : ∑ S : Finset V, ((Finset.univ.filter (fun c : Fin p => cls c = S)).card : ℝ) = (p : ℝ) := by
      rw [← Nat.cast_sum, hsum_nat]
    rw [hcast, div_self (ne_of_gt hp_pos)]
  · intro v _
    have hsum_v : ∑ S : Finset V, (if v ∈ S then μ S else 0) = (b : ℝ) / (p : ℝ) := by
      have h1 : ∑ S : Finset V, (if v ∈ S then μ S else 0) =
          (∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S),
            ((Finset.univ.filter (fun c : Fin p => cls c = S)).card : ℝ)) / (p : ℝ) := by
        rw [Finset.sum_filter, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => by dsimp only [μ]; split_ifs <;> simp
      rw [h1, ← Nat.cast_sum]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (fun S : Finset V => v ∈ S)))
          (fun S => Finset.univ.filter (fun c : Fin p => cls c = S)) := by
        intro S1 _ S2 _ hne
        exact Finset.disjoint_left.mpr fun c h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbi : (Finset.univ.filter (fun S : Finset V => v ∈ S)).biUnion
          (fun S => Finset.univ.filter (fun c : Fin p => cls c = S)) = C v := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨S, hvS, rfl⟩; exact (Finset.mem_filter.mp hvS).2
        · intro hc; exact ⟨cls c, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc⟩, rfl⟩
      rw [← Finset.card_biUnion hdisj, hbi, hcard v]
    exact le_of_eq hsum_v.symm

/-- Every `(p, b)`-dicoloring (`1 ≤ b ≤ p`) yields a fractional acyclic cover of weight `p / b`
(equivalently random induced DAG of marginal `b / p`). -/
theorem hasFracAcyclicCover_of_hasPBDicoloring [Fintype V] {D : Digraph V} {p b : ℕ}
    (hb : 1 ≤ b) (hbp : b ≤ p) (h : HasPBDicoloring D p b) :
    D.HasFracAcyclicCover ((p : ℝ) / (b : ℝ)) := by
  have hbp_pos : (0 : ℝ) < (b : ℝ) / (p : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hcov := hasFracAcyclicCover_of_hasRandomDAG hbp_pos
    (hasRandomDAG_of_hasPBDicoloring (by omega) h)
  simpa [one_div_div] using hcov

/-- Tournament relation on `Fin k`: irreflexive, asymmetric, and total on distinct vertices. -/
def IsTournamentOn {k : ℕ} (T : Fin k → Fin k → Prop) : Prop :=
  (∀ i : Fin k, ¬ T i i) ∧ (∀ i j : Fin k, i ≠ j → (T i j ↔ ¬ T j i))

/-- Extending a `k`-tournament `T` by a new vertex `Fin.last k` with incoming/outgoing directions
`dir : Fin k → Bool` (`dir i = true` iff `i → last k`). -/
def extTour {k : ℕ} (T : Fin k → Fin k → Prop) (dir : Fin k → Bool) :
    Fin (k + 1) → Fin (k + 1) → Prop :=
  fun a b =>
    if ha : a.val < k then
      if hb : b.val < k then T ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else dir ⟨a.val, ha⟩ = true
    else
      if hb : b.val < k then dir ⟨b.val, hb⟩ = false
      else False

/-- Canonical `j`-th `k`-facet map `Fin k → Fin (k + 1)` replacing slot `j` by `Fin.last k`. -/
def facetMap {k : ℕ} (j : Fin k) (i : Fin k) : Fin (k + 1) :=
  if i = j then Fin.last k else i.castSucc

lemma extTour_facet_isTournamentOn {k : ℕ} {T : Fin k → Fin k → Prop} (hT : IsTournamentOn T)
    (dir : Fin k → Bool) (j : Fin k) :
    IsTournamentOn (fun x y => extTour T dir (facetMap j x) (facetMap j y)) := by
  constructor
  · intro x
    dsimp only [facetMap, extTour]
    by_cases hxj : x = j
    · simp [hxj]
    · simp [hxj, x.isLt, hT.1 x]
  · intro x y hxy
    dsimp only [facetMap, extTour]
    by_cases hxj : x = j <;> by_cases hyj : y = j
    · exact False.elim (hxy (hxj.trans hyj.symm))
    · simp [hxj, hyj, y.isLt]
    · simp [hxj, hyj, x.isLt]
    · simp only [hxj, hyj, ↓reduceIte, Fin.val_castSucc, x.isLt, y.isLt, ↓reduceDIte, Fin.eta]
      exact hT.2 x y hxy

/-- **General Finite Clique-Extension Automaton Theorem for `(p, b)`-Dicolorings on `k`-Trees:**
If a state invariant `Inv` on `(k-tournament, k-tuple of b-subsets of Fin p)` is:
- (a) inhabited on every `k`-tournament,
- (b) valid (every vertex gets a `b`-subset and no monochromatic directed triangle occurs), and
- (c) extension-closed (for every state satisfying `Inv` and every orientation `dir : Fin k → Bool`
  of a new vertex `w`, there is a `b`-subset `cw` creating no monochromatic directed triangle with
  `w` and keeping all `k` new `k`-facets inside `Inv`),
then **EVERY orientation of EVERY finite partial `k`-tree has a `(p, b)`-dicoloring**! -/
theorem kTree_cliqueExtension_dicoloring [Fintype V] [DecidableEq V]
    {k p b : ℕ} (hk : 1 ≤ k)
    (Inv : (Fin k → Fin k → Prop) → (Fin k → Finset (Fin p)) → Prop)
    (h_init : ∀ T : Fin k → Fin k → Prop, IsTournamentOn T →
      ∃ col : Fin k → Finset (Fin p), Inv T col)
    (h_valid : ∀ T col, IsTournamentOn T → Inv T col →
      (∀ i : Fin k, (col i).card = b) ∧
      (∀ x y z : Fin k, T x y → T y z → T z x →
        ∀ c : Fin p, ¬ (c ∈ col x ∧ c ∈ col y ∧ c ∈ col z)))
    (h_ext : ∀ T col, IsTournamentOn T → Inv T col → ∀ dir : Fin k → Bool,
      ∃ cw : Finset (Fin p),
        cw.card = b ∧
        (∀ x y : Fin k, T x y → dir y = true → dir x = false →
          ∀ c : Fin p, ¬ (c ∈ col x ∧ c ∈ col y ∧ c ∈ cw)) ∧
        (∀ j : Fin k,
          Inv (fun x y => extTour T dir (facetMap j x) (facetMap j y))
              (fun x => if x = j then cw else col x)))
    {D : Digraph V} (hOr : D.IsOriented) (hpk : IsPartialKTree (digraphUnderlying D) k) :
    HasPBDicoloring D p b := by
  -- Step 1: Embed `D` as a spanning subdigraph of an oriented `k`-tree `D'` on `H`.
  obtain ⟨H, D', hH, hOr', hOrient', hDsub⟩ := partialKTree_embed_oriented_kTree hOr hpk
  suffices hcol' : HasPBDicoloring D' p b by
    rcases hcol' with ⟨C, hcard, hacyc⟩
    exact ⟨C, hcard, fun c => Digraph.isAcyclic_of_sub hDsub (hacyc c)⟩
  -- Step 2: By chordality of `H`, it suffices to avoid monochromatic directed triangles in `D'`.
  suffices hnotri : ∃ C : V → Finset (Fin p),
      (∀ v : V, (C v).card = b) ∧
      (∀ x y z : V, D'.adj x y → D'.adj y z → D'.adj z x →
        ∀ c : Fin p, ¬ (c ∈ C x ∧ c ∈ C y ∧ c ∈ C z)) by
    rcases hnotri with ⟨C, hcard, hnt⟩
    refine ⟨C, hcard, fun c => ?_⟩
    rw [kTree_isAcyclic_iff_no_dirTriangle hH hOr' hOrient']
    intro x hx y hy z hz ⟨hxy, hyz, hzx⟩
    exact hnt x y z hxy hyz hzx c ⟨(Finset.mem_filter.mp hx).2,
      (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2⟩
  rcases hH with ⟨ord, hord⟩
  let n := Fintype.card V
  -- Case 1: `n ≤ k` — `H` is a complete graph of order `≤ k`, pad to a `k`-tournament and call `h_init`!
  by_cases hnk : n ≤ k
  · let T : Fin k → Fin k → Prop := fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then D'.adj (ord ⟨i.val, hi⟩) (ord ⟨j.val, hj⟩)
        else True
      else
        if hj : j.val < n then False
        else i < j
    have hH_all : ∀ i j : Fin n, i ≠ j → H.Adj (ord i) (ord j) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))).symm
      -- In a `k`-tree, for `j.val < n ≤ k`, the earlier neighbors of `j` have card `min j.val k = j.val`,
      -- so EVERY `i < j` is adjacent to `j`!
      let P := Finset.univ.filter (fun x : Fin n => x < j ∧ H.Adj (ord x) (ord j))
      let Q := Finset.univ.filter (fun x : Fin n => x < j)
      have hPQ : P ⊆ Q := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      have hQcard : Q.card = j.val := by
        have hbij : Q = (Finset.univ : Finset (Fin j.val)).map
            ⟨fun x => ⟨x.val, lt_trans x.isLt j.isLt⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
          ext x
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
          · rintro ⟨y, rfl⟩; exact y.isLt
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hPcard : P.card = j.val := by
        rw [(hord j).2, min_eq_left (by omega)]
      have hPeq : P = Q := Finset.eq_of_subset_of_card_le hPQ (by rw [hQcard, hPcard])
      have hiP : i ∈ P := hPeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      exact (Finset.mem_filter.mp hiP).2.2
    have hT : IsTournamentOn T := by
      constructor
      · intro i; dsimp only [T]; split_ifs
        · exact D'.loopless _
        · exact lt_irrefl i
      · intro i j hij
        dsimp only [T]
        split_ifs with hi hj hj
        · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (Fin.mk.inj h))
          have hadj := (hOrient' _ _).mpr (hH_all _ _ hne)
          constructor
          · exact hOr' _ _
          · intro hnot; exact hadj.resolve_right hnot
        · simp
        · simp
        · exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (not_lt.mp h) hij⟩
    obtain ⟨col, hcol⟩ := h_init T hT
    obtain ⟨hcard, hnt⟩ := h_valid T col hT hcol
    let C : V → Finset (Fin p) := fun v => col ⟨(ord.symm v).val, lt_of_lt_of_le (ord.symm v).isLt hnk⟩
    refine ⟨C, fun v => hcard _, fun x y z hxy hyz hzx c ⟨hx, hy, hz⟩ => ?_⟩
    have hx' : (ord.symm x).val < n := (ord.symm x).isLt
    have hy' : (ord.symm y).val < n := (ord.symm y).isLt
    have hz' : (ord.symm z).val < n := (ord.symm z).isLt
    refine hnt ⟨(ord.symm x).val, lt_of_lt_of_le hx' hnk⟩
      ⟨(ord.symm y).val, lt_of_lt_of_le hy' hnk⟩
      ⟨(ord.symm z).val, lt_of_lt_of_le hz' hnk⟩ ?_ ?_ ?_ c ⟨hx, hy, hz⟩
    · simpa [T, hx', hy'] using hxy
    · simpa [T, hy', hz'] using hyz
    · simpa [T, hz', hx'] using hzx
  · -- Case 2: `k < n`: induct on `m` (`k ≤ m ≤ n`) maintaining `Inv` on every `k`-clique in `V_m`!
    have hkn : k ≤ n := le_of_not_ge hnk
    let Vm (m : ℕ) : Finset V := (Finset.univ.filter (fun j : Fin n => j.val < m)).image ord
    suffices hind : ∀ m : ℕ, k ≤ m → m ≤ n →
        ∃ C : V → Finset (Fin p),
          (∀ v ∈ Vm m, (C v).card = b) ∧
          (∀ x ∈ Vm m, ∀ y ∈ Vm m, ∀ z ∈ Vm m,
            D'.adj x y → D'.adj y z → D'.adj z x →
            ∀ c : Fin p, ¬ (c ∈ C x ∧ c ∈ C y ∧ c ∈ C z)) ∧
          (∀ K : Finset V, K ⊆ Vm m → K.card = k →
            (∀ x ∈ K, ∀ y ∈ K, x ≠ y → H.Adj x y) →
            ∃ f : Fin k → V, Function.Injective f ∧ (∀ i, f i ∈ K) ∧
              Inv (fun i j => D'.adj (f i) (f j)) (fun i => C (f i))) by
      obtain ⟨C, hcard, hnt, _⟩ := hind n hkn le_rfl
      have hVn : Vm n = Finset.univ := by
        ext v
        simp only [Vm, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨ord.symm v, (ord.symm v).isLt, ord.apply_symm_apply v⟩
      rw [hVn] at hcard hnt
      exact ⟨C, fun v => hcard v (Finset.mem_univ v),
        fun x y z hxy hyz hzx => hnt x (Finset.mem_univ x) y (Finset.mem_univ y) z (Finset.mem_univ z) hxy hyz hzx⟩
    intro m hkm hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hbase : m + 1 = k
      · -- Base `m + 1 = k`: `Vm k` is a single `k`-clique!
        let f0 : Fin k → V := fun i => ord ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
        have hf0_inj : Function.Injective f0 := fun i j h =>
          Fin.ext (Fin.mk.inj (ord.injective h))
        have hH_base : ∀ i j : Fin k, i ≠ j → H.Adj (f0 i) (f0 j) := by
          intro i j hij
          wlog hlt : i < j generalizing i j
          · exact (this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))).symm
          let jn : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
          let P := Finset.univ.filter (fun x : Fin n => x < jn ∧ H.Adj (ord x) (ord jn))
          let Q := Finset.univ.filter (fun x : Fin n => x < jn)
          have hPQ : P ⊆ Q := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
          have hQcard : Q.card = j.val := by
            have hbij : Q = (Finset.univ : Finset (Fin j.val)).map
                ⟨fun x => ⟨x.val, lt_trans x.isLt jn.isLt⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
              ext x
              simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
              constructor
              · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
              · rintro ⟨y, rfl⟩; exact y.isLt
            rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
          have hPcard : P.card = j.val := by
            rw [(hord jn).2, min_eq_left (le_of_lt j.isLt)]
          have hPeq : P = Q := Finset.eq_of_subset_of_card_le hPQ (by rw [hQcard, hPcard])
          have hiP : (⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ : Fin n) ∈ P :=
            hPeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          exact (Finset.mem_filter.mp hiP).2.2
        let T0 : Fin k → Fin k → Prop := fun i j => D'.adj (f0 i) (f0 j)
        have hT0 : IsTournamentOn T0 := by
          refine ⟨fun i => D'.loopless _, fun i j hij => ?_⟩
          have hadj := (hOrient' (f0 i) (f0 j)).mpr (hH_base i j hij)
          exact ⟨hOr' _ _, fun hnot => hadj.resolve_right hnot⟩
        obtain ⟨col0, hcol0⟩ := h_init T0 hT0
        obtain ⟨hcard0, hnt0⟩ := h_valid T0 col0 hT0 hcol0
        let C : V → Finset (Fin p) := fun v =>
          if h : (ord.symm v).val < k then col0 ⟨(ord.symm v).val, h⟩ else ∅
        have hCf0 : ∀ i : Fin k, C (f0 i) = col0 i := fun i => by
          simp [C, f0, i.isLt]
        have hVm_eq : Vm (m + 1) = Finset.univ.image f0 := by
          rw [hbase]
          ext v
          simp only [Vm, f0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, i.isLt, rfl⟩
        refine ⟨C, ?_, ?_, ?_⟩
        · intro v hv
          rw [hVm_eq] at hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          rw [hCf0]; exact hcard0 i
        · intro x hx y hy z hz hxy hyz hzx c ⟨hxc, hyc, hzc⟩
          rw [hVm_eq] at hx hy hz
          rcases Finset.mem_image.mp hx with ⟨ix, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨iy, _, rfl⟩
          rcases Finset.mem_image.mp hz with ⟨iz, _, rfl⟩
          rw [hCf0] at hxc hyc hzc
          exact hnt0 ix iy iz hxy hyz hzx c ⟨hxc, hyc, hzc⟩
        · intro K hKVm hKcard _
          have hKeq : K = Finset.univ.image f0 := by
            rw [hVm_eq] at hKVm
            refine Finset.eq_of_subset_of_card_le hKVm ?_
            rw [Finset.card_image_of_injective _ hf0_inj, Finset.card_univ, Fintype.card_fin, hKcard]
          refine ⟨f0, hf0_inj, fun i => hKeq ▸ Finset.mem_image_of_mem f0 (Finset.mem_univ i), ?_⟩
          simpa only [hCf0] using hcol0
      · -- Inductive step `k ≤ m < n`: attach `w = ord ⟨m, _⟩` to its `k`-clique neighborhood `P`!
        obtain ⟨C, hcard, hnt, hclq⟩ := ih (by omega) (by omega)
        let idx : Fin n := ⟨m, by omega⟩
        let w : V := ord idx
        have hidx_val : idx.val = m := rfl
        have hw_not_Vm : w ∉ Vm m := by
          intro hw
          rcases Finset.mem_image.mp hw with ⟨j, hj, hjeq⟩
          have h1 : j.val = m := (congrArg Fin.val (ord.injective hjeq)).trans hidx_val
          have h2 : j.val < m := (Finset.mem_filter.mp hj).2
          omega
        have hVm_succ : Vm (m + 1) = insert w (Vm m) := by
          ext z
          simp only [Vm, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, rfl⟩
            by_cases hjm : j.val = m
            · left; congr 1; exact Fin.ext hjm
            · right; exact ⟨j, by omega, rfl⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨idx, Nat.lt_succ_self m, rfl⟩
            · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        let K : Finset V := (Finset.univ.filter (fun j : Fin n => j < idx ∧ H.Adj (ord j) w)).image ord
        have hKsub : K ⊆ Vm m := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩, rfl⟩
        have hKcard : K.card = k := by
          rw [Finset.card_image_of_injective _ ord.injective, (hord idx).2, hidx_val, min_eq_right (by omega)]
        have hKclq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → H.Adj x y := fun x hx y hy hxy => by
          rcases Finset.mem_image.mp hx with ⟨j1, hj1, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j2, hj2, rfl⟩
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          exact (hord idx).1 j1 j2 h1.1 h2.1 (fun h => hxy (congrArg ord h)) h1.2 h2.2
        have hw_nbr_mem : ∀ z ∈ Vm m, H.Adj z w → z ∈ K := fun z hz hzw => by
          rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, hzw⟩, rfl⟩
        obtain ⟨f, hfinj, hfK, hfInv⟩ := hclq K hKsub hKcard hKclq
        have hf_img : Finset.univ.image f = K :=
          Finset.eq_of_subset_of_card_le
            (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfK i)
            (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin, hKcard])
        have hf_adj_w : ∀ i : Fin k, H.Adj (f i) w := fun i => by
          rcases Finset.mem_image.mp (hfK i) with ⟨j, hj, hjeq⟩
          rw [← hjeq]; exact (Finset.mem_filter.mp hj).2.2
        let T : Fin k → Fin k → Prop := fun i j => D'.adj (f i) (f j)
        have hT : IsTournamentOn T := by
          refine ⟨fun i => D'.loopless _, fun i j hij => ?_⟩
          have hadj := (hOrient' (f i) (f j)).mpr (hKclq _ (hfK i) _ (hfK j) (fun h => hij (hfinj h)))
          exact ⟨hOr' _ _, fun hnot => hadj.resolve_right hnot⟩
        let dir : Fin k → Bool := fun i => decide (D'.adj (f i) w)
        have hdir_true : ∀ i : Fin k, dir i = true ↔ D'.adj (f i) w := fun i => by
          simp [dir]
        have hdir_false : ∀ i : Fin k, dir i = false ↔ D'.adj w (f i) := fun i => by
          have hadj := (hOrient' (f i) w).mpr (hf_adj_w i)
          simp only [dir, decide_eq_false_iff_not]
          exact ⟨fun hnot => hadj.resolve_left hnot, fun hwf hfw => hOr' _ _ hfw hwf⟩
        obtain ⟨cw, hcw_card, hcw_tri, hcw_facets⟩ := h_ext T (fun i => C (f i)) hT hfInv dir
        let C' : V → Finset (Fin p) := Function.update C w cw
        refine ⟨C', ?_, ?_, ?_⟩
        · intro v hv
          rw [hVm_succ] at hv
          rcases Finset.mem_insert.mp hv with rfl | hvVm
          · simpa [C'] using hcw_card
          · have hvw : v ≠ w := fun h => hw_not_Vm (h ▸ hvVm)
            simpa [C', hvw] using hcard v hvVm
        · intro x hx y hy z hz hxy hyz hzx c ⟨hxc, hyc, hzc⟩
          rw [hVm_succ] at hx hy hz
          -- Helper when `w` is the 3rd vertex of the directed triangle `a → b → w → a`.
          have htri_w : ∀ a ∈ Vm m, ∀ b ∈ Vm m, D'.adj a b → D'.adj b w → D'.adj w a →
              c ∈ C' a → c ∈ C' b → c ∈ C' w → False := by
            intro a ha b hb hab hbw hwa hac hbc hwc
            have haK : a ∈ K := hw_nbr_mem a ha ((hOrient' a w).mp (Or.inr hwa))
            have hbK : b ∈ K := hw_nbr_mem b hb ((hOrient' b w).mp (Or.inl hbw))
            rw [← hf_img] at haK hbK
            rcases Finset.mem_image.mp haK with ⟨ia, _, rfl⟩
            rcases Finset.mem_image.mp hbK with ⟨ib, _, rfl⟩
            have hia_ne : f ia ≠ w := fun h => hw_not_Vm (h ▸ ha)
            have hib_ne : f ib ≠ w := fun h => hw_not_Vm (h ▸ hb)
            simp only [C', Function.update_self, Function.update_of_ne hia_ne,
              Function.update_of_ne hib_ne] at hac hbc hwc
            exact hcw_tri ia ib hab ((hdir_true ib).mpr hbw) ((hdir_false ia).mpr hwa) c ⟨hac, hbc, hwc⟩
          rcases Finset.mem_insert.mp hx with rfl | hxVm <;>
          rcases Finset.mem_insert.mp hy with rfl | hyVm <;>
          rcases Finset.mem_insert.mp hz with rfl | hzVm
          · exact D'.loopless _ hxy
          · exact D'.loopless _ hxy
          · exact D'.loopless _ hzx
          · exact htri_w y hyVm z hzVm hyz hzx hxy hyc hzc hxc
          · exact D'.loopless _ hyz
          · exact htri_w z hzVm x hxVm hzx hxy hyz hzc hxc hyc
          · exact htri_w x hxVm y hyVm hxy hyz hzx hxc hyc hzc
          · have hxw : x ≠ w := fun h => hw_not_Vm (h ▸ hxVm)
            have hyw : y ≠ w := fun h => hw_not_Vm (h ▸ hyVm)
            have hzw : z ≠ w := fun h => hw_not_Vm (h ▸ hzVm)
            simp only [C', Function.update_of_ne hxw, Function.update_of_ne hyw,
              Function.update_of_ne hzw] at hxc hyc hzc
            exact hnt x hxVm y hyVm z hzVm hxy hyz hzx c ⟨hxc, hyc, hzc⟩
        · intro K' hK'Vm hK'card hK'clq
          by_cases hwK' : w ∈ K'
          · -- `K' \ {w}` is a `(k - 1)`-subset of `K`, so `K \ K'` has size `1`, say `{f j}`!
            have hK'er_sub : K'.erase w ⊆ K := by
              intro u hu
              rcases Finset.mem_erase.mp hu with ⟨huw, huK'⟩
              have huVm : u ∈ Vm m := by
                rw [hVm_succ] at hK'Vm
                exact (Finset.mem_insert.mp (hK'Vm huK')).resolve_left huw
              exact hw_nbr_mem u huVm (hK'clq u huK' w hwK' huw)
            have hdiff_card : (K \ K'.erase w).card = 1 := by
              rw [Finset.card_sdiff_of_subset hK'er_sub, hKcard, Finset.card_erase_of_mem hwK', hK'card]
              omega
            obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
            have hu₀K : u₀ ∈ K := (Finset.mem_sdiff.mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)).1
            rw [← hf_img] at hu₀K
            rcases Finset.mem_image.mp hu₀K with ⟨j, _, rfl⟩
            let f' : Fin k → V := fun i => if i = j then w else f i
            have hf'_inj : Function.Injective f' := by
              intro a b hab
              dsimp only [f'] at hab
              split_ifs at hab with ha hb hb
              · exact ha.trans hb.symm
              · exact False.elim (hw_not_Vm (hab ▸ hKsub (hfK b)))
              · exact False.elim (hw_not_Vm (hab.symm ▸ hKsub (hfK a)))
              · exact hfinj hab
            have hf'_mem : ∀ i : Fin k, f' i ∈ K' := by
              intro i
              dsimp only [f']
              by_cases hij : i = j
              · simp [hij, hwK']
              · simp only [hij, ↓reduceIte]
                by_contra hnot
                have hnot_er : f i ∉ K'.erase w := fun h => hnot (Finset.mem_of_mem_erase h)
                have hmem_diff : f i ∈ K \ K'.erase w := Finset.mem_sdiff.mpr ⟨hfK i, hnot_er⟩
                rw [hu₀_eq, Finset.mem_singleton] at hmem_diff
                exact hij (hfinj hmem_diff)
            have hTour_eq : (fun x y => D'.adj (f' x) (f' y)) =
                (fun x y => extTour T dir (facetMap j x) (facetMap j y)) := by
              funext x y
              dsimp only [f', facetMap, extTour, T]
              by_cases hxj : x = j <;> by_cases hyj : y = j
              · simp [hxj, hyj, D'.loopless]
              · simp only [hxj, hyj, ↓reduceIte, Fin.val_last, lt_irrefl, ↓reduceDIte,
                  Fin.val_castSucc, y.isLt, Fin.eta]
                exact propext (hdir_false y).symm
              · simp only [hxj, hyj, ↓reduceIte, Fin.val_castSucc, x.isLt, ↓reduceDIte,
                  Fin.val_last, lt_irrefl, Fin.eta]
                exact propext (hdir_true x).symm
              · simp [hxj, hyj, x.isLt, y.isLt]
            have hCol_eq : (fun x => C' (f' x)) = (fun x => if x = j then cw else C (f x)) := by
              funext x
              dsimp only [f', C']
              by_cases hxj : x = j
              · simp [hxj]
              · have hne : f x ≠ w := fun h => hw_not_Vm (h ▸ hKsub (hfK x))
                simp [hxj, Function.update_of_ne hne]
            refine ⟨f', hf'_inj, hf'_mem, ?_⟩
            rw [hTour_eq, hCol_eq]
            exact hcw_facets j
          · -- `w ∉ K'`: `K' ⊆ Vm m`, directly from IH!
            have hK'sub : K' ⊆ Vm m := fun u hu => by
              rw [hVm_succ] at hK'Vm
              exact (Finset.mem_insert.mp (hK'Vm hu)).resolve_left (fun h => hwK' (h ▸ hu))
            obtain ⟨f', hf'inj, hf'mem, hf'inv⟩ := hclq K' hK'sub hK'card hK'clq
            refine ⟨f', hf'inj, hf'mem, ?_⟩
            have hEq : (fun i => C' (f' i)) = (fun i => C (f' i)) := by
              funext i
              have hne : f' i ≠ w := fun h => hwK' (h ▸ hf'mem i)
              simp [C', Function.update_of_ne hne]
            rwa [hEq]

end CliqueExtensionAutomaton

/-! ## Section 4: Cut-Vertex / Block-Tree Random-DAG Coupling Lemma -/

section CutVertexGluing

variable {V : Type*}

/-- Thinning a single vertex `z` in a random induced DAG on `U` so that `z`'s marginal becomes
EXACTLY `p` (`0 < p`), while preserving the marginals of all other vertices in `U` unchanged! -/
private lemma thin_cutVertex_marginal [Fintype V] [DecidableEq V]
    {D : Digraph V} {U : Finset V} {z : V} (hz : z ∈ U) {p : ℝ} (hp : 0 < p)
    (h : HasRandomDAGOn D U p) :
    ∃ ν : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ ν S) ∧
      (∀ S : Finset V, 0 < ν S → S ⊆ U ∧ D.IsAcyclic S) ∧
      (∑ S : Finset V, ν S = 1) ∧
      (∑ S : Finset V, (if z ∈ S then ν S else 0) = p) ∧
      (∀ v ∈ U, p ≤ ∑ S : Finset V, if v ∈ S then ν S else 0) := by
  rcases h with ⟨μ, hnn, hsupp, hsum, hmarg⟩
  let q : ℝ := ∑ S : Finset V, if z ∈ S then μ S else 0
  have hqp : p ≤ q := by convert hmarg z hz using 2; split_ifs <;> rfl
  have hqpos : 0 < q := lt_of_lt_of_le hp hqp
  let α : ℝ := p / q
  have hα0 : 0 ≤ α := div_nonneg (le_of_lt hp) (le_of_lt hqpos)
  have hα1 : α ≤ 1 := (div_le_one hqpos).mpr hqp
  let ν : Finset V → ℝ := fun T =>
    if z ∈ T then α * μ T else μ T + (1 - α) * μ (insert z T)
  have hpair : ∀ f : Finset V → ℝ,
      ∑ T : Finset V, f T =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => z ∉ S), (f S + f (insert z S)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset V => z ∉ T)]
    rw [Finset.sum_add_distrib]
    congr 1
    symm
    refine Finset.sum_bij (fun S _ => insert z S) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro S1 hS1 S2 hS2 heq
      have h1 : z ∉ S1 := (Finset.mem_filter.mp hS1).2
      have h2 : z ∉ S2 := (Finset.mem_filter.mp hS2).2
      have := congrArg (fun X => X.erase z) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro T hT
      have hzT : z ∈ T := by simpa using (Finset.mem_filter.mp hT).2
      exact ⟨T.erase z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase z T⟩,
        Finset.insert_erase hzT⟩
    · intro _ _; rfl
  have hmarg_z : ∑ T : Finset V, (if z ∈ T then ν T else 0) = p := by
    have h1 : ∑ T : Finset V, (if z ∈ T then ν T else 0) = α * q := by
      dsimp only [q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hzT : z ∈ T <;> simp [ν, hzT]
    rw [h1, show α * q = p from div_mul_cancel₀ p (ne_of_gt hqpos)]
  refine ⟨ν, ?_, ?_, ?_, hmarg_z, ?_⟩
  · intro T; dsimp only [ν]; split_ifs
    · exact mul_nonneg hα0 (hnn T)
    · linarith [hnn T, mul_nonneg (sub_nonneg.mpr hα1) (hnn (insert z T))]
  · intro T hpos
    by_cases hzT : z ∈ T
    · simp only [ν, hzT, ↓reduceIte] at hpos
      have hμpos : 0 < μ T := by
        by_contra hle; have h0 : μ T = 0 := le_antisymm (not_lt.mp hle) (hnn T)
        rw [h0, mul_zero] at hpos; linarith
      exact hsupp T hμpos
    · simp only [ν, hzT, ↓reduceIte] at hpos
      by_cases h1 : 0 < μ T
      · exact hsupp T h1
      · have h0 : μ T = 0 := le_antisymm (not_lt.mp h1) (hnn T)
        rw [h0, zero_add] at hpos
        have h2 : 0 < μ (insert z T) := by
          by_contra hle; have h0' : μ (insert z T) = 0 := le_antisymm (not_lt.mp hle) (hnn _)
          rw [h0', mul_zero] at hpos; linarith
        exact ⟨(Finset.subset_insert z T).trans (hsupp _ h2).1,
          (hsupp _ h2).2.mono (Finset.subset_insert z T)⟩
  · rw [hpair ν]
    have hrew : ∑ S ∈ Finset.univ.filter (fun S : Finset V => z ∉ S), (ν S + ν (insert z S)) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => z ∉ S), (μ S + μ (insert z S)) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hzS : z ∉ S := (Finset.mem_filter.mp hS).2
      simp only [ν, hzS, Finset.mem_insert_self, ↓reduceIte]
      ring
    rw [hrew, ← hpair μ, hsum]
  · intro v hv
    by_cases hvz : v = z
    · subst hvz; exact le_of_eq hmarg_z.symm
    · have heq : ∑ T : Finset V, (if v ∈ T then ν T else 0) =
          ∑ T : Finset V, (if v ∈ T then μ T else 0) := by
        rw [hpair, hpair]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hzS : z ∉ S := (Finset.mem_filter.mp hS).2
        have hmem : v ∈ insert z S ↔ v ∈ S := by simp [hvz]
        simp only [hmem, ν, hzS, Finset.mem_insert_self, ↓reduceIte]
        by_cases hvS : v ∈ S
        · simp [hvS]; ring
        · simp [hvS]
      rw [heq]
      convert hmarg v hv using 2; split_ifs <;> rfl

/-- **Cut-Vertex / Block-Tree Random-DAG Coupling Lemma:**
If `V₁ ∩ V₂ = {z}`, no arcs run between `V₁ \ {z}` and `V₂ \ {z}`, and `D` admits random induced
DAGs on `V₁` and `V₂` with marginal `≥ p` (`0 < p ≤ 1`), then `D` admits a random induced DAG
on `V₁ ∪ V₂` with marginal `≥ p` (coupling conditionally on `z`'s inclusion bit after thinning
`z`'s marginal to `p`). -/
theorem cutVertex_randomDAG_gluing [Fintype V] [DecidableEq V]
    (D : Digraph V) (V₁ V₂ : Finset V) (z : V)
    (hz1 : z ∈ V₁) (hz2 : z ∈ V₂)
    (hinter : ∀ v : V, v ∈ V₁ → v ∈ V₂ → v = z)
    (hcross : ∀ a ∈ V₁, a ≠ z → ∀ b ∈ V₂, b ≠ z → ¬ D.undirAdj a b)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (h1 : HasRandomDAGOn D V₁ p) (h2 : HasRandomDAGOn D V₂ p) :
    HasRandomDAGOn D (V₁ ∪ V₂) p := by
  obtain ⟨ν₁, h1nn, h1supp, h1sum, h1z, h1marg⟩ := thin_cutVertex_marginal hz1 hp h1
  obtain ⟨ν₂, h2nn, h2supp, h2sum, h2z, h2marg⟩ := thin_cutVertex_marginal hz2 hp h2
  have h1_notz : ∑ S : Finset V, (if z ∉ S then ν₁ S else 0) = 1 - p := by
    have hadd : (∑ S : Finset V, if z ∈ S then ν₁ S else 0) +
        (∑ S : Finset V, if z ∉ S then ν₁ S else 0) = ∑ S : Finset V, ν₁ S := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by by_cases h : z ∈ S <;> simp [h]
    linarith
  have h2_notz : ∑ S : Finset V, (if z ∉ S then ν₂ S else 0) = 1 - p := by
    have hadd : (∑ S : Finset V, if z ∈ S then ν₂ S else 0) +
        (∑ S : Finset V, if z ∉ S then ν₂ S else 0) = ∑ S : Finset V, ν₂ S := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by by_cases h : z ∈ S <;> simp [h]
    linarith
  have h1_zero_out : ∀ S : Finset V, ¬ S ⊆ V₁ → ν₁ S = 0 := fun S hnot => by
    by_contra hne; exact hnot (h1supp S (lt_of_le_of_ne (h1nn S) (Ne.symm hne))).1
  have h2_zero_out : ∀ S : Finset V, ¬ S ⊆ V₂ → ν₂ S = 0 := fun S hnot => by
    by_contra hne; exact hnot (h2supp S (lt_of_le_of_ne (h2nn S) (Ne.symm hne))).1
  -- Bijection between `{T ⊆ V₁ ∪ V₂ | z ∈ T}` and `{S₁ ⊆ V₁ | z ∈ S₁} × {S₂ ⊆ V₂ | z ∈ S₂}`
  -- (and identically for `z ∉ T`), via `T ↦ (T ∩ V₁, T ∩ V₂)` and `(S₁, S₂) ↦ S₁ ∪ S₂`.
  have hdecomp : ∀ {S₁ S₂ : Finset V}, S₁ ⊆ V₁ → S₂ ⊆ V₂ → (z ∈ S₁ ↔ z ∈ S₂) →
      (S₁ ∪ S₂) ∩ V₁ = S₁ ∧ (S₁ ∪ S₂) ∩ V₂ = S₂ := by
    intro S₁ S₂ hS1 hS2 hziff
    constructor
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxV1⟩
        · exact hx1
        · have hxz : x = z := hinter x hxV1 (hS2 hx2)
          subst hxz; exact hziff.mpr hx2
      · intro hx1; exact ⟨Or.inl hx1, hS1 hx1⟩
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hxV2⟩
        · have hxz : x = z := hinter x (hS1 hx1) hxV2
          subst hxz; exact hziff.mp hx1
        · exact hx2
      · intro hx2; exact ⟨Or.inr hx2, hS2 hx2⟩
  have hrecomp : ∀ {T : Finset V}, T ⊆ V₁ ∪ V₂ → (T ∩ V₁) ∪ (T ∩ V₂) = T := by
    intro T hT
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases Finset.mem_union.mp (hT hx) with h1' | h2'
      · exact Or.inl ⟨hx, h1'⟩
      · exact Or.inr ⟨hx, h2'⟩
  -- Define the coupled distribution `μ`.
  let μ : Finset V → ℝ := fun T =>
    if T ⊆ V₁ ∪ V₂ then
      if z ∈ T then ν₁ (T ∩ V₁) * ν₂ (T ∩ V₂) / p
      else if p = 1 then 0
      else ν₁ (T ∩ V₁) * ν₂ (T ∩ V₂) / (1 - p)
    else 0
  -- Sum factorization for `z ∈ T` (for any predicate `P` depending on `T ∩ V₁` and `T ∩ V₂`).
  have hsum_in : ∀ (f₁ f₂ : Finset V → ℝ),
      (∀ S, ¬ S ⊆ V₁ → f₁ S = 0) → (∀ S, ¬ S ⊆ V₂ → f₂ S = 0) →
      ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
          f₁ (T ∩ V₁) * f₂ (T ∩ V₂) =
        (∑ S₁ : Finset V, if z ∈ S₁ then f₁ S₁ else 0) *
        (∑ S₂ : Finset V, if z ∈ S₂ then f₂ S₂ else 0) := by
    intro f₁ f₂ hf1 hf2
    let A := Finset.univ.filter (fun S₁ : Finset V => S₁ ⊆ V₁ ∧ z ∈ S₁)
    let B := Finset.univ.filter (fun S₂ : Finset V => S₂ ⊆ V₂ ∧ z ∈ S₂)
    have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
          f₁ (T ∩ V₁) * f₂ (T ∩ V₂) =
        ∑ pS ∈ A ×ˢ B, f₁ pS.1 * f₂ pS.2 := by
      refine Finset.sum_bij (fun T _ => (T ∩ V₁, T ∩ V₂)) ?_ ?_ ?_ ?_
      · intro T hT
        rcases (Finset.mem_filter.mp hT).2 with ⟨_, hzT⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, Finset.mem_inter.mpr ⟨hzT, hz1⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, Finset.mem_inter.mpr ⟨hzT, hz2⟩⟩⟩
      · intro T1 hT1 T2 hT2 heq
        have h1' : T1 ∩ V₁ = T2 ∩ V₁ := congrArg Prod.fst heq
        have h2' : T1 ∩ V₂ = T2 ∩ V₂ := congrArg Prod.snd heq
        rw [← hrecomp (Finset.mem_filter.mp hT1).2.1, ← hrecomp (Finset.mem_filter.mp hT2).2.1, h1', h2']
      · rintro ⟨S₁, S₂⟩ hpS
        rcases Finset.mem_product.mp hpS with ⟨hS1, hS2⟩
        rcases (Finset.mem_filter.mp hS1).2 with ⟨hS1sub, hzS1⟩
        rcases (Finset.mem_filter.mp hS2).2 with ⟨hS2sub, hzS2⟩
        refine ⟨S₁ ∪ S₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.union_subset_union hS1sub hS2sub, Finset.mem_union_left S₂ hzS1⟩, ?_⟩
        have hd := hdecomp hS1sub hS2sub (iff_of_true hzS1 hzS2)
        exact Prod.ext hd.1 hd.2
      · intro _ _; rfl
    rw [hbij, Finset.sum_product, ← Finset.sum_mul_sum]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hsub : S ⊆ V₁ <;> by_cases hzS : z ∈ S <;> simp [hsub, hzS, hf1]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hsub : S ⊆ V₂ <;> by_cases hzS : z ∈ S <;> simp [hsub, hzS, hf2]
  have hsum_out : ∀ (f₁ f₂ : Finset V → ℝ),
      (∀ S, ¬ S ⊆ V₁ → f₁ S = 0) → (∀ S, ¬ S ⊆ V₂ → f₂ S = 0) →
      ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
          f₁ (T ∩ V₁) * f₂ (T ∩ V₂) =
        (∑ S₁ : Finset V, if z ∉ S₁ then f₁ S₁ else 0) *
        (∑ S₂ : Finset V, if z ∉ S₂ then f₂ S₂ else 0) := by
    intro f₁ f₂ hf1 hf2
    let A := Finset.univ.filter (fun S₁ : Finset V => S₁ ⊆ V₁ ∧ z ∉ S₁)
    let B := Finset.univ.filter (fun S₂ : Finset V => S₂ ⊆ V₂ ∧ z ∉ S₂)
    have hbij : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
          f₁ (T ∩ V₁) * f₂ (T ∩ V₂) =
        ∑ pS ∈ A ×ˢ B, f₁ pS.1 * f₂ pS.2 := by
      refine Finset.sum_bij (fun T _ => (T ∩ V₁, T ∩ V₂)) ?_ ?_ ?_ ?_
      · intro T hT
        rcases (Finset.mem_filter.mp hT).2 with ⟨_, hzT⟩
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, fun h => hzT (Finset.mem_inter.mp h).1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.inter_subset_right, fun h => hzT (Finset.mem_inter.mp h).1⟩⟩
      · intro T1 hT1 T2 hT2 heq
        have h1' : T1 ∩ V₁ = T2 ∩ V₁ := congrArg Prod.fst heq
        have h2' : T1 ∩ V₂ = T2 ∩ V₂ := congrArg Prod.snd heq
        rw [← hrecomp (Finset.mem_filter.mp hT1).2.1, ← hrecomp (Finset.mem_filter.mp hT2).2.1, h1', h2']
      · rintro ⟨S₁, S₂⟩ hpS
        rcases Finset.mem_product.mp hpS with ⟨hS1, hS2⟩
        rcases (Finset.mem_filter.mp hS1).2 with ⟨hS1sub, hzS1⟩
        rcases (Finset.mem_filter.mp hS2).2 with ⟨hS2sub, hzS2⟩
        refine ⟨S₁ ∪ S₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.union_subset_union hS1sub hS2sub, fun h => (Finset.mem_union.mp h).elim hzS1 hzS2⟩, ?_⟩
        have hd := hdecomp hS1sub hS2sub (iff_of_false hzS1 hzS2)
        exact Prod.ext hd.1 hd.2
      · intro _ _; rfl
    rw [hbij, Finset.sum_product, ← Finset.sum_mul_sum]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hsub : S ⊆ V₁ <;> by_cases hzS : z ∈ S <;> simp [hsub, hzS, hf1]
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hsub : S ⊆ V₂ <;> by_cases hzS : z ∈ S <;> simp [hsub, hzS, hf2]
  -- Split any sum `∑ T, g T * μ T` into `T ⊆ V₁ ∪ V₂ ∧ z ∈ T` and `T ⊆ V₁ ∪ V₂ ∧ z ∉ T`.
  have hsplit_all : ∀ f : Finset V → ℝ,
      (∀ T, ¬ T ⊆ V₁ ∪ V₂ → f T = 0) →
      ∑ T : Finset V, f T =
        (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T), f T) +
        (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T), f T) := by
    intro f hf0
    have h1 : ∑ T : Finset V, f T = ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂), f T := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by by_cases h : T ⊆ V₁ ∪ V₂ <;> simp [h, hf0]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun T : Finset V => z ∈ T)]
    congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ => rfl) <;> ext T <;> simp
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · intro T
    dsimp only [μ]
    split_ifs with hsub hzT hp1_eq
    · exact div_nonneg (mul_nonneg (h1nn _) (h2nn _)) (le_of_lt hp)
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (h1nn _) (h2nn _)) (sub_nonneg.mpr hp1)
    · exact le_rfl
  · intro T hpos
    have hTsub : T ⊆ V₁ ∪ V₂ := by
      by_contra hnot; simp [μ, hnot] at hpos
    have hprod_pos : 0 < ν₁ (T ∩ V₁) * ν₂ (T ∩ V₂) := by
      dsimp only [μ] at hpos
      simp only [hTsub, ↓reduceIte] at hpos
      split_ifs at hpos with hzT hp1_eq
      · exact (div_pos_iff_of_pos_right hp).mp hpos
      · linarith
      · have h1p : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp1_eq)
        exact (div_pos_iff_of_pos_right h1p).mp hpos
    have h1pos : 0 < ν₁ (T ∩ V₁) := by
      by_contra hle; have h0 : ν₁ (T ∩ V₁) = 0 := le_antisymm (not_lt.mp hle) (h1nn _)
      rw [h0, zero_mul] at hprod_pos; linarith
    have h2pos : 0 < ν₂ (T ∩ V₂) := by
      by_contra hle; have h0 : ν₂ (T ∩ V₂) = 0 := le_antisymm (not_lt.mp hle) (h2nn _)
      rw [h0, mul_zero] at hprod_pos; linarith
    refine ⟨hTsub, ?_⟩
    rw [← hrecomp hTsub]
    have hAcyc_u := Digraph.isAcyclic_union_of_cut (D := D) (A := T ∩ V₁) (B := T ∩ V₂) (x := z)
      (fun y hy1 hy2 => hinter y (Finset.mem_inter.mp hy1).2 (Finset.mem_inter.mp hy2).2)
      (fun a ha1 haNot2 b hb2 hbNot1 => by
        have haV1 := (Finset.mem_inter.mp ha1).2
        have hbV2 := (Finset.mem_inter.mp hb2).2
        have haz : a ≠ z := fun h => by
          subst h; exact haNot2 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha1).1, hz2⟩)
        have hbz : b ≠ z := fun h => by
          subst h; exact hbNot1 (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb2).1, hz1⟩)
        exact hcross a haV1 haz b hbV2 hbz)
      (h1supp _ h1pos).2 (h2supp _ h2pos).2
    convert hAcyc_u
  · rw [hsplit_all μ (fun T h => by simp [μ, h])]
    have hpart1 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T), μ T = p := by
      have hrew : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T), μ T =
          (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
            ν₁ (T ∩ V₁) * ν₂ (T ∩ V₂)) / p := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun T hT => by
          rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
          simp [μ, hsub, hzT]
      rw [hrew, hsum_in ν₁ ν₂ h1_zero_out h2_zero_out, h1z, h2z, mul_div_cancel_right₀ p (ne_of_gt hp)]
    have hpart2 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T), μ T = 1 - p := by
      by_cases hp1_eq : p = 1
      · subst hp1_eq
        rw [sub_self]
        exact Finset.sum_eq_zero fun T hT => by
          rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
          simp [μ, hsub, hzT]
      · have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1_eq)
        have hrew : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T), μ T =
            (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
              ν₁ (T ∩ V₁) * ν₂ (T ∩ V₂)) / (1 - p) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun T hT => by
            rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
            simp [μ, hsub, hzT, hp1_eq]
        rw [hrew, hsum_out ν₁ ν₂ h1_zero_out h2_zero_out, h1_notz, h2_notz,
          mul_div_cancel_right₀ (1 - p) h1p_ne]
    linarith
  · intro v hv
    have hgoal : p ≤ ∑ T : Finset V, (if v ∈ T then μ T else 0) := by
      rw [hsplit_all (fun T => if v ∈ T then μ T else 0) (fun T h => by simp [μ, h])]
      by_cases hvz : v = z
      · subst hvz
        have hpart1 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ v ∈ T),
            (if v ∈ T then μ T else 0) = p := by
          have hrew : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ v ∈ T),
              (if v ∈ T then μ T else 0) =
              (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ v ∈ T),
                ν₁ (T ∩ V₁) * ν₂ (T ∩ V₂)) / p := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun T hT => by
              rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hvT⟩
              simp [μ, hsub, hvT]
          rw [hrew, hsum_in ν₁ ν₂ h1_zero_out h2_zero_out, h1z, h2z, mul_div_cancel_right₀ p (ne_of_gt hp)]
        have hpart2 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ v ∉ T),
            (if v ∈ T then μ T else 0) = 0 :=
          Finset.sum_eq_zero fun T hT => by simp [(Finset.mem_filter.mp hT).2.2]
        linarith
      · rcases Finset.mem_union.mp hv with hv1 | hv2
        · -- `v ∈ V₁ \ {z}`: `v ∈ T ↔ v ∈ T ∩ V₁`!
          let f₁ : Finset V → ℝ := fun S => if v ∈ S then ν₁ S else 0
          have hf1_0 : ∀ S, ¬ S ⊆ V₁ → f₁ S = 0 := fun S h => by dsimp only [f₁]; simp [h1_zero_out S h]
          have hpart1 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
              (if v ∈ T then μ T else 0) = ∑ S : Finset V, if z ∈ S then f₁ S else 0 := by
            have hrew : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
                (if v ∈ T then μ T else 0) =
                (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
                  f₁ (T ∩ V₁) * ν₂ (T ∩ V₂)) / p := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun T hT => by
                rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
                by_cases hvT : v ∈ T <;> simp [μ, f₁, hsub, hzT, hvT, hv1]
            rw [hrew, hsum_in f₁ ν₂ hf1_0 h2_zero_out, h2z, mul_div_cancel_right₀ _ (ne_of_gt hp)]
          have hpart2 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
              (if v ∈ T then μ T else 0) = ∑ S : Finset V, if z ∉ S then f₁ S else 0 := by
            by_cases hp1_eq : p = 1
            · subst hp1_eq
              have h0_rhs : ∑ S : Finset V, (if z ∉ S then f₁ S else 0) = 0 := by
                refine Finset.sum_eq_zero fun S _ => ?_
                by_cases hzS : z ∉ S
                · have hν0 : ν₁ S = 0 := by
                    have hnn' : ∀ T ∈ (Finset.univ : Finset (Finset V)), 0 ≤ if z ∉ T then ν₁ T else 0 :=
                      fun T _ => by by_cases h : z ∈ T <;> simp [h, h1nn T]
                    have h0' : ∑ T : Finset V, (if z ∉ T then ν₁ T else 0) = 0 := by linarith
                    have := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp h0' S (Finset.mem_univ S)
                    simpa [hzS] using this
                  simp [f₁, hzS, hν0]
                · simp [hzS]
              rw [h0_rhs]
              exact Finset.sum_eq_zero fun T hT => by
                rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
                simp [μ, hsub, hzT]
            · have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1_eq)
              have hrew : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
                  (if v ∈ T then μ T else 0) =
                  (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
                    f₁ (T ∩ V₁) * ν₂ (T ∩ V₂)) / (1 - p) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun T hT => by
                  rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
                  by_cases hvT : v ∈ T <;> simp [μ, f₁, hsub, hzT, hvT, hv1, hp1_eq]
              rw [hrew, hsum_out f₁ ν₂ hf1_0 h2_zero_out, h2_notz, mul_div_cancel_right₀ _ h1p_ne]
          have hcomb : (∑ S : Finset V, if z ∈ S then f₁ S else 0) +
              (∑ S : Finset V, if z ∉ S then f₁ S else 0) = ∑ S : Finset V, f₁ S := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ => by by_cases h : z ∈ S <;> simp [h]
          have hm := h1marg v hv1
          dsimp only [f₁] at hcomb
          linarith
        · -- `v ∈ V₂ \ {z}`: symmetric!
          let f₂ : Finset V → ℝ := fun S => if v ∈ S then ν₂ S else 0
          have hf2_0 : ∀ S, ¬ S ⊆ V₂ → f₂ S = 0 := fun S h => by dsimp only [f₂]; simp [h2_zero_out S h]
          have hpart1 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
              (if v ∈ T then μ T else 0) = ∑ S : Finset V, if z ∈ S then f₂ S else 0 := by
            have hrew : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
                (if v ∈ T then μ T else 0) =
                (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∈ T),
                  ν₁ (T ∩ V₁) * f₂ (T ∩ V₂)) / p := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun T hT => by
                rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
                by_cases hvT : v ∈ T <;> simp [μ, f₂, hsub, hzT, hvT, hv2]
            rw [hrew, hsum_in ν₁ f₂ h1_zero_out hf2_0, h1z, mul_comm p, mul_div_cancel_right₀ _ (ne_of_gt hp)]
          have hpart2 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
              (if v ∈ T then μ T else 0) = ∑ S : Finset V, if z ∉ S then f₂ S else 0 := by
            by_cases hp1_eq : p = 1
            · subst hp1_eq
              have h0_rhs : ∑ S : Finset V, (if z ∉ S then f₂ S else 0) = 0 := by
                refine Finset.sum_eq_zero fun S _ => ?_
                by_cases hzS : z ∉ S
                · have hν0 : ν₂ S = 0 := by
                    have hnn' : ∀ T ∈ (Finset.univ : Finset (Finset V)), 0 ≤ if z ∉ T then ν₂ T else 0 :=
                      fun T _ => by by_cases h : z ∈ T <;> simp [h, h2nn T]
                    have h0' : ∑ T : Finset V, (if z ∉ T then ν₂ T else 0) = 0 := by linarith
                    have := (Finset.sum_eq_zero_iff_of_nonneg hnn').mp h0' S (Finset.mem_univ S)
                    simpa [hzS] using this
                  simp [f₂, hzS, hν0]
                · simp [hzS]
              rw [h0_rhs]
              exact Finset.sum_eq_zero fun T hT => by
                rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
                simp [μ, hsub, hzT]
            · have h1p_ne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1_eq)
              have hrew : ∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
                  (if v ∈ T then μ T else 0) =
                  (∑ T ∈ Finset.univ.filter (fun T : Finset V => T ⊆ V₁ ∪ V₂ ∧ z ∉ T),
                    ν₁ (T ∩ V₁) * f₂ (T ∩ V₂)) / (1 - p) := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun T hT => by
                  rcases (Finset.mem_filter.mp hT).2 with ⟨hsub, hzT⟩
                  by_cases hvT : v ∈ T <;> simp [μ, f₂, hsub, hzT, hvT, hv2, hp1_eq]
              rw [hrew, hsum_out ν₁ f₂ h1_zero_out hf2_0, h1_notz, mul_comm (1 - p),
                mul_div_cancel_right₀ _ h1p_ne]
          have hcomb : (∑ S : Finset V, if z ∈ S then f₂ S else 0) +
              (∑ S : Finset V, if z ∉ S then f₂ S else 0) = ∑ S : Finset V, f₂ S := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ => by by_cases h : z ∈ S <;> simp [h]
          have hm := h2marg v hv2
          dsimp only [f₂] at hcomb
          linarith
    convert hgoal using 2
    split_ifs <;> rfl

end CutVertexGluing

end DATG.Core.DirectedTreewidth
