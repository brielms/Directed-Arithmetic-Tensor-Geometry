/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BlossomMatching
import Mathlib.Tactic

/-!
# DATG.Core.IndependentSets — Independent Set Theory & Staton's 5 / 14 Theorem

Maximum-generality sovereign independent set engine for Directed Arithmetic Tensor Geometry (DATG)
— zero conjecture-specific specializations:

1. **Independence Number Primitives (Section 1):**
   - indepNum, card_le_indepNum, exists_maxIndep.
2. **Staton's 5 / 14 Theorem (1979) & Deficit-Sensitive Refinement via Heckman–Thomas (2001) (Section 2):**
   - Complete self-contained formalization of the Heckman–Thomas linear-deficit induction on finite
     triangle-free subcubic simple graphs (`triangleFree_subcubic_indep_deficit`:
     `13 * |V(G)| ≤ 28 * α(G) + 2 * |E(G)|`; `staton_subcubic_triangleFree_indep`:
     `5 * |V(G)| ≤ 14 * α(G)`).
3. **Matching-vs-Independence Duality & Deficit-3 / `C₅` Refinement (Section 3):**
   - General Tutte–Berge odd-component independence decomposition (`tutte_berge_component_indep_decomp`).
   - General triangle-free subcubic matching-vs-independence bound
     `2 * (|V(G)| - ν(G)) ≤ 3 * α(G)` (`triangleFree_subcubic_two_card_sub_matching_le_three_indep`)
     and perfect-matching specialization `5 * (|V(G)| - ν(G)) ≤ 7 * α(G)`.
   - Exact `C₅` characterization of 5-vertex triangle-free graphs with `α ≤ 2` and the
     deficit-`≥ 3` pentagon-counting refinement `7 * (|V(G)| - ν(G)) ≤ 10 * α(G) + t`.
-/

namespace DATG.Core.IndependentSets

open DATG.Core.BlossomMatching
open scoped BigOperators Classical

/-! ## Section 1: Independence Number Primitives -/

section IndepPrimitives

/-- Maximum size of an independent set of a finite simple graph `G`. -/
noncomputable def indepNum {W : Type*} [Fintype W] (G : SimpleGraph W) : ℕ :=
  (Finset.univ.powerset.filter (fun I : Finset W => ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)).sup Finset.card

lemma card_le_indepNum {W : Type*} [Fintype W] {G : SimpleGraph W} {I : Finset W}
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) : I.card ≤ indepNum G :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hI⟩)

lemma exists_maxIndep {W : Type*} [Fintype W] (G : SimpleGraph W) :
    ∃ I : Finset W, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ I.card = indepNum G := by
  have hne : (Finset.univ.powerset.filter (fun I : Finset W =>
      ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)).Nonempty := ⟨∅, by simp⟩
  obtain ⟨I, hI, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨I, (Finset.mem_filter.mp hI).2, hsup.symm⟩


end IndepPrimitives

/-! ## Section 2: Staton's `5 / 14` Theorem (Heckman–Thomas 2001) -/

section StatonFiveFourteenths

/-- Predicate that a finset `I` is an independent set of `G`. -/
private def IsIndep {W : Type*} (G : SimpleGraph W) (I : Finset W) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- Transfer `indepNum` across a graph isomorphism. -/
private lemma indepNum_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    indepNum G₁ = indepNum G₂ := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep G₁
    rw [← hcard]
    have hcard' : (I.image e).card = I.card := Finset.card_image_of_injective I e.injective
    rw [← hcard']
    refine card_le_indepNum fun u hu v hv hadj => ?_
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hI u' hu' v' hv' (e.map_adj_iff.mp hadj)
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep G₂
    rw [← hcard]
    have hcard' : (I.image e.symm).card = I.card := Finset.card_image_of_injective I e.symm.injective
    rw [← hcard']
    refine card_le_indepNum fun u hu v hv hadj => ?_
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hI u' hu' v' hv' (e.symm.map_adj_iff.mp hadj)

/-- Transfer `edgeFinset.card` across a graph isomorphism. -/
private lemma edgeFinset_card_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  refine Finset.card_bij (fun f _ => f.map e)
    (fun f hf => by
      induction f using Sym2.ind with | h u v =>
      exact mem_edgeFinset_adj.mpr (e.map_adj_iff.mpr (mem_edgeFinset_adj.mp hf)))
    (fun f₁ _ f₂ _ heq => Sym2.map.injective e.injective heq)
    (fun g hg => by
      induction g using Sym2.ind with | h u v =>
      refine ⟨s(e.symm u, e.symm v),
        mem_edgeFinset_adj.mpr (e.symm.map_adj_iff.mpr (mem_edgeFinset_adj.mp hg)), ?_⟩
      simp)

/-- Transfer `degree` across a graph isomorphism. -/
private lemma degree_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₁] [DecidableEq W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂) (v : W₁) :
    G₂.degree (e v) = G₁.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e.symm w)
    (fun w hw => by
      simp only [SimpleGraph.mem_neighborFinset] at hw ⊢
      have h : G₁.Adj (e.symm (e v)) (e.symm w) := e.symm.map_adj_iff.mpr hw
      simpa using h)
    (fun _ _ _ _ h => e.symm.injective h)
    (fun u hu => ⟨e u, by
      simp only [SimpleGraph.mem_neighborFinset] at hu ⊢
      exact e.map_adj_iff.mpr hu, e.symm_apply_apply u⟩)

/-- Transfer `CliqueFree 3` across a graph isomorphism. -/
private lemma cliqueFree_three_congr {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (e : G₁ ≃g G₂)
    (h : G₁.CliqueFree 3) : G₂.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact h {e.symm a, e.symm b, e.symm c} (SimpleGraph.is3Clique_iff.mpr
    ⟨e.symm a, e.symm b, e.symm c,
     e.symm.map_adj_iff.mpr hab, e.symm.map_adj_iff.mpr hac, e.symm.map_adj_iff.mpr hbc, rfl⟩)

/-- Degree equals cardinality of `incidentEdges`. -/
private lemma degree_eq_card_incidentEdges {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (v : W) :
    G.degree v = (incidentEdges G v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => s(v, w))
    (fun w hw => mem_incidentEdges.mpr
      ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hw), Sym2.mem_mk_left v w⟩)
    (fun w₁ _ w₂ _ heq => by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1)
    (fun e he => by
      obtain ⟨heG, hv⟩ := mem_incidentEdges.mp he
      induction e using Sym2.ind with | h x y =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨y, (SimpleGraph.mem_neighborFinset G _ y).mpr (mem_edgeFinset_adj.mp heG), rfl⟩
      · exact ⟨x, (SimpleGraph.mem_neighborFinset G _ x).mpr (mem_edgeFinset_adj.mp heG).symm, Sym2.eq_swap⟩)

/-- Exact handshaking identity on any vertex subset `U`:
`∑ v ∈ U, G.degree v = 2 * (innerEdges G U).card + (cutEdges G U).card`. -/
private lemma sum_degree_eq_two_inner_add_cut {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) :
    ∑ v ∈ U, G.degree v = 2 * (innerEdges G U).card + (cutEdges G U).card := by
  have h := sum_incident_eq_two_inner_add_cut G U (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  calc ∑ v ∈ U, G.degree v = ∑ v ∈ U, (incidentEdges G v).card :=
        Finset.sum_congr rfl fun v _ => degree_eq_card_incidentEdges G v
    _ = 2 * (innerEdges G U).card + (cutEdges G U).card := h

/-- Total degree sum of a finite simple graph: `∑ v, G.degree v = 2 * G.edgeFinset.card`. -/
private lemma sum_degree_eq_two_edges {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) :
    ∑ v : W, G.degree v = 2 * G.edgeFinset.card := by
  have h := sum_degree_eq_two_inner_add_cut G Finset.univ
  rw [innerEdges_univ, cutEdges_univ, Finset.card_empty, add_zero] at h
  exact h

/-- Deficit identity on any subset `U` of a subcubic graph `G`:
`3 * U.card = 2 * (innerEdges G U).card + (cutEdges G U).card + ∑ v ∈ U, (3 - G.degree v)`. -/
private lemma subset_deficit_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (hdeg : ∀ v : W, G.degree v ≤ 3) (U : Finset W) :
    3 * U.card = 2 * (innerEdges G U).card + (cutEdges G U).card + ∑ v ∈ U, (3 - G.degree v) := by
  have h1 : ∑ v ∈ U, G.degree v + ∑ v ∈ U, (3 - G.degree v) = 3 * U.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v ∈ U, (G.degree v + (3 - G.degree v)) = ∑ _v ∈ U, 3 :=
          Finset.sum_congr rfl fun v _ => by have := hdeg v; omega
      _ = 3 * U.card := by simp [mul_comm]
  have h2 := sum_degree_eq_two_inner_add_cut G U
  omega

/-- Partition of `G.edgeFinset` across `S` and `Sᶜ`. -/
private lemma edgeFinset_card_split {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (S : Finset W) :
    G.edgeFinset.card =
      (innerEdges G S).card + (cutEdges G S).card + (innerEdges G Sᶜ).card := by
  have hpart : G.edgeFinset = innerEdges G S ∪ cutEdges G S ∪ innerEdges G Sᶜ := by
    ext e; simp only [Finset.mem_union, mem_innerEdges, mem_cutEdges, Finset.mem_compl]
    constructor
    · intro he
      induction e using Sym2.ind with | h u v =>
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · left; left; exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      · left; right; exact ⟨he, u, hu, v, hv, rfl⟩
      · left; right; exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
      · right; exact ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
  have hd1 : Disjoint (innerEdges G S) (cutEdges G S) := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨_, hall⟩ := mem_innerEdges.mp h1
    obtain ⟨_, _, _, v, hvN, rfl⟩ := mem_cutEdges.mp h2
    exact hvN (hall v (Sym2.mem_mk_right _ _))
  have hd2 : Disjoint (innerEdges G S ∪ cutEdges G S) (innerEdges G Sᶜ) :=
    Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, hall⟩ := mem_innerEdges.mp h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · obtain ⟨_, hall1⟩ := mem_innerEdges.mp h1
        induction e using Sym2.ind with | h u _ =>
        exact (Finset.mem_compl.mp (hall u (Sym2.mem_mk_left _ _))) (hall1 u (Sym2.mem_mk_left _ _))
      · obtain ⟨_, u, hu, _, _, rfl⟩ := mem_cutEdges.mp h1
        exact (Finset.mem_compl.mp (hall u (Sym2.mem_mk_left _ _))) hu
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- Induced subgraph of `G : SimpleGraph (Fin n)` on a subset `S : Finset (Fin n)`,
transported to `Fin S.card`. -/
private noncomputable def induceFin {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin S.card) where
  Adj i j := G.Adj (S.equivFin.symm i).1 (S.equivFin.symm j).1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private lemma induceFin_edge_card {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (induceFin G S).edgeFinset.card = (innerEdges G S).card := by
  refine Finset.card_bij
    (fun e _ => e.map fun i => (S.equivFin.symm i).1)
    (fun e he => by
      induction e using Sym2.ind with | h i j =>
      have hadj : (induceFin G S).Adj i j := mem_edgeFinset_adj.mp he
      exact mem_innerEdges.mpr
        ⟨mem_edgeFinset_adj.mpr hadj,
         fun w hw => by
           rcases Sym2.mem_iff.mp hw with rfl | rfl
           · exact (S.equivFin.symm i).2
           · exact (S.equivFin.symm j).2⟩)
    (fun e₁ _ e₂ _ heq => Sym2.map.injective
      (fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)) heq)
    (fun f hf => by
      obtain ⟨hfG, hsub⟩ := mem_innerEdges.mp hf
      induction f using Sym2.ind with | h u v =>
      let i := S.equivFin ⟨u, hsub u (Sym2.mem_mk_left u v)⟩
      let j := S.equivFin ⟨v, hsub v (Sym2.mem_mk_right u v)⟩
      refine ⟨s(i, j), mem_edgeFinset_adj.mpr ?_, ?_⟩
      · show G.Adj (S.equivFin.symm i).1 (S.equivFin.symm j).1
        simpa [i, j] using mem_edgeFinset_adj.mp hfG
      · simp [i, j])

private lemma induceFin_cliqueFree {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n))
    (h : G.CliqueFree 3) : (induceFin G S).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact h {(S.equivFin.symm a).1, (S.equivFin.symm b).1, (S.equivFin.symm c).1}
    (SimpleGraph.is3Clique_iff.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩)

private lemma induceFin_degree_le {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n))
    (i : Fin S.card) : (induceFin G S).degree i ≤ G.degree (S.equivFin.symm i).1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn (fun j => (S.equivFin.symm j).1)
    (fun j hj => (SimpleGraph.mem_neighborFinset G _ _).mpr ((SimpleGraph.mem_neighborFinset (induceFin G S) i j).mp hj))
    (fun _ _ _ _ h => S.equivFin.symm.injective (Subtype.ext h))

private lemma indep_of_induceFin {n : ℕ} {G : SimpleGraph (Fin n)} (S : Finset (Fin n)) :
    ∃ I ⊆ S, IsIndep G I ∧ I.card = indepNum (induceFin G S) := by
  obtain ⟨J, hJ, hcard⟩ := exists_maxIndep (induceFin G S)
  refine ⟨J.image fun i => (S.equivFin.symm i).1,
    fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (S.equivFin.symm i).2,
    fun u hu v hv hadj => ?_,
    (Finset.card_image_of_injective J fun _ _ h => S.equivFin.symm.injective (Subtype.ext h)).trans hcard⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
  exact hJ i hi j hj hadj

/-- The 5-cycle `C₅` on `Fin 5`. -/
private def graphC5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

private lemma graphC5_adj_iff (i j : Fin 5) :
    graphC5.Adj i j ↔ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := Iff.rfl

private lemma graphC5_connected : graphC5.Connected := by
  refine ⟨fun i j => ?_⟩
  have h0 : ∀ k : Fin 5, graphC5.Reachable 0 k := by
    intro k; fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff])
    · exact (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 1 2))
    · exact (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 4 3))
    · exact SimpleGraph.Adj.reachable (by simp [graphC5_adj_iff] : graphC5.Adj 0 4)
  exact (h0 i).symm.trans (h0 j)

private lemma graphC5_cliqueFree : graphC5.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  simp only [graphC5_adj_iff] at hab hac hbc
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma graphC5_degree (v : Fin 5) : graphC5.degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : graphC5.neighborFinset v = {⟨(v.val + 1) % 5, by omega⟩, ⟨(v.val + 4) % 5, by omega⟩} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, graphC5_adj_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases v <;> fin_cases w <;> decide
  rw [hset, Finset.card_pair (by fin_cases v <;> decide)]

private lemma graphC5_edge_card : graphC5.edgeFinset.card = 5 := by
  have h := sum_degree_eq_two_edges graphC5
  have hs : ∑ v : Fin 5, graphC5.degree v = 10 := by
    simp [graphC5_degree]
  omega

private lemma graphC5_indepNum : indepNum graphC5 = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep graphC5
    rw [← hcard]
    by_contra hgt; push Not at hgt
    have hcover : I.card ≤ 2 := by
      have hsub : I ⊆ Finset.univ := Finset.subset_univ _
      have h0 : ¬ (0 ∈ I ∧ 1 ∈ I) := fun ⟨h1, h2⟩ => hI 0 h1 1 h2 (by simp [graphC5_adj_iff])
      have h1 : ¬ (1 ∈ I ∧ 2 ∈ I) := fun ⟨h1, h2⟩ => hI 1 h1 2 h2 (by simp [graphC5_adj_iff])
      have h2 : ¬ (2 ∈ I ∧ 3 ∈ I) := fun ⟨h1, h2⟩ => hI 2 h1 3 h2 (by simp [graphC5_adj_iff])
      have h3 : ¬ (3 ∈ I ∧ 4 ∈ I) := fun ⟨h1, h2⟩ => hI 3 h1 4 h2 (by simp [graphC5_adj_iff])
      have h4 : ¬ (4 ∈ I ∧ 0 ∈ I) := fun ⟨h1, h2⟩ => hI 4 h1 0 h2 (by simp [graphC5_adj_iff])
      have heq : I.card = (if (0 : Fin 5) ∈ I then 1 else 0) + (if (1 : Fin 5) ∈ I then 1 else 0) +
          (if (2 : Fin 5) ∈ I then 1 else 0) + (if (3 : Fin 5) ∈ I then 1 else 0) +
          (if (4 : Fin 5) ∈ I then 1 else 0) := by
        calc I.card = (Finset.univ.filter fun v : Fin 5 => v ∈ I).card := by congr 1; ext v; simp
          _ = ∑ v : Fin 5, if v ∈ I then 1 else 0 := Finset.card_filter _ _
          _ = _ := by rw [Fin.sum_univ_five]
      have hpair_le : ∀ a b : Fin 5, ¬ (a ∈ I ∧ b ∈ I) →
          (if a ∈ I then 1 else 0) + (if b ∈ I then 1 else 0) ≤ 1 := fun a b h => by
        by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] at h ⊢
      by_cases h0m : (0 : Fin 5) ∈ I
      · have h1n : (1 : Fin 5) ∉ I := fun h => h0 ⟨h0m, h⟩
        have h4n : (4 : Fin 5) ∉ I := fun h => h4 ⟨h, h0m⟩
        have h23 := hpair_le 2 3 h2
        simp only [h0m, h1n, h4n, ite_true, ite_false] at heq; omega
      · have h12 := hpair_le 1 2 h1
        have h34 := hpair_le 3 4 h3
        simp only [h0m, ite_false] at heq; omega
    omega
  · have h : IsIndep graphC5 {0, 2} := fun u hu v hv => by
      simp only [graphC5_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    calc 2 = ({0, 2} : Finset (Fin 5)).card := by decide
      _ ≤ indepNum graphC5 := card_le_indepNum h

private lemma graphC5_delete_two (S : Finset (Fin 5)) (hS : S.card ≤ 2) :
    ∃ I : Finset (Fin 5), Disjoint I S ∧ IsIndep graphC5 I ∧ I.card = 2 := by
  let shift2 : Fin 5 → Fin 5 := fun x => ⟨(x.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
  have hpair : ∀ x : Fin 5, IsIndep graphC5 {x, shift2 x} := by
    intro x; fin_cases x <;> intro u hu v hv <;>
      simp only [shift2, graphC5_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢ <;>
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
  have hne : ∀ x : Fin 5, x ≠ shift2 x := by
    intro x; fin_cases x <;> simp [shift2]
  by_contra hnone; push Not at hnone
  have hhit : ∀ x : Fin 5, x ∈ S ∨ shift2 x ∈ S := by
    intro x; by_contra hno; push Not at hno
    exact hnone {x, shift2 x}
      (Finset.disjoint_left.mpr fun w hw hS' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> [exact hno.1 hS'; exact hno.2 hS'])
      (hpair x) (Finset.card_pair (hne x))
  have h0 := hhit 0; have h1 := hhit 1; have h2 := hhit 2; have h3 := hhit 3; have h4 := hhit 4
  have hcard : S.card = (if (0 : Fin 5) ∈ S then 1 else 0) + (if (1 : Fin 5) ∈ S then 1 else 0) +
      (if (2 : Fin 5) ∈ S then 1 else 0) + (if (3 : Fin 5) ∈ S then 1 else 0) +
      (if (4 : Fin 5) ∈ S then 1 else 0) := by
    calc S.card = (Finset.univ.filter fun v : Fin 5 => v ∈ S).card := by congr 1; ext v; simp
      _ = ∑ v : Fin 5, if v ∈ S then 1 else 0 := Finset.card_filter _ _
      _ = _ := by rw [Fin.sum_univ_five]
  change (0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S at h0
  change (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S at h1
  change (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S at h2
  change (3 : Fin 5) ∈ S ∨ (0 : Fin 5) ∈ S at h3
  change (4 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S at h4
  have hsum_ge : ∀ a b : Fin 5, a ∈ S ∨ b ∈ S →
      1 ≤ (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := fun a b h => by
    rcases h with h | h <;> simp [h]
  by_cases h0m : (0 : Fin 5) ∈ S
  · have h24 : (2 : Fin 5) ∈ S ∨ (4 : Fin 5) ∈ S := h2
    have h13 : (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S := h1
    have g1 := hsum_ge 2 4 h24
    have g2 := hsum_ge 1 3 h13
    simp only [h0m, ite_true] at hcard; omega
  · have h2m : (2 : Fin 5) ∈ S := h0.resolve_left h0m
    have h3m : (3 : Fin 5) ∈ S := h3.resolve_right h0m
    have h41 : (4 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S := h4
    have g1 := hsum_ge 4 1 h41
    simp only [h0m, h2m, h3m, ite_true, ite_false] at hcard; omega

/-- The 8-vertex Heckman–Thomas graph `L`: `K_{2,2}` on `{0,1} × {2,3}` plus `0-4-5-1` and `2-6-7-3`. -/
private def graphL : SimpleGraph (Fin 8) where
  Adj i j :=
    (i.val, j.val) ∈ ([(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,3),(3,1),
      (0,4),(4,0),(4,5),(5,4),(5,1),(1,5),(2,6),(6,2),(6,7),(7,6),(7,3),(3,7)] : List (ℕ × ℕ))
  symm := ⟨fun i j => by revert i j; decide⟩
  loopless := ⟨fun i => by fin_cases i <;> decide⟩

private lemma graphL_adj_iff (i j : Fin 8) :
    graphL.Adj i j ↔
      (i.val, j.val) ∈ ([(0,2),(2,0),(0,3),(3,0),(1,2),(2,1),(1,3),(3,1),
        (0,4),(4,0),(4,5),(5,4),(5,1),(1,5),(2,6),(6,2),(6,7),(7,6),(7,3),(3,7)] : List (ℕ × ℕ)) :=
  Iff.rfl

private lemma graphL_connected : graphL.Connected := by
  refine ⟨fun i j => ?_⟩
  have h0 : ∀ k : Fin 8, graphL.Reachable 0 k := by
    intro k; fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 2 1))
    · exact SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 3)
    · exact SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 4)
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 4 5))
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 2 6))
    · exact (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by simp [graphL_adj_iff] : graphL.Adj 3 7))
  exact (h0 i).symm.trans (h0 j)

private lemma graphL_cliqueFree : graphL.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  simp only [graphL_adj_iff] at hab hac hbc
  revert hab hac hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma graphL_degree_two_iff (v : Fin 8) :
    (graphL.degree v = 2 ↔ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) ∧
    (graphL.degree v = 3 ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) := by
  have hd : ∀ w : Fin 8, graphL.degree w = if w.val < 4 then 3 else 2 := by
    intro w; rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases w
    · change (graphL.neighborFinset 0).card = 3
      have : graphL.neighborFinset 0 = {2, 3, 4} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 1).card = 3
      have : graphL.neighborFinset 1 = {2, 3, 5} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 2).card = 3
      have : graphL.neighborFinset 2 = {0, 1, 6} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 3).card = 3
      have : graphL.neighborFinset 3 = {0, 1, 7} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 4).card = 2
      have : graphL.neighborFinset 4 = {0, 5} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 5).card = 2
      have : graphL.neighborFinset 5 = {4, 1} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 6).card = 2
      have : graphL.neighborFinset 6 = {2, 7} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
    · change (graphL.neighborFinset 7).card = 2
      have : graphL.neighborFinset 7 = {6, 3} := by ext u; simp only [SimpleGraph.mem_neighborFinset, graphL_adj_iff]; fin_cases u <;> decide
      rw [this]; decide
  rw [hd v]; fin_cases v <;> decide

private lemma graphL_edge_card : graphL.edgeFinset.card = 10 := by
  have h := sum_degree_eq_two_edges graphL
  have hdeg : ∀ v : Fin 8, graphL.degree v = if v.val < 4 then 3 else 2 := by
    intro v; have ⟨h2, h3⟩ := graphL_degree_two_iff v
    fin_cases v <;> simp_all
  have hs : ∑ v : Fin 8, graphL.degree v = 20 := by
    calc ∑ v : Fin 8, graphL.degree v = ∑ v : Fin 8, (if v.val < 4 then 3 else 2) :=
          Finset.sum_congr rfl fun v _ => hdeg v
      _ = 20 := by decide
  omega

private lemma graphL_indepNum : indepNum graphL = 3 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := exists_maxIndep graphL
    rw [← hcard]
    have hno : ∀ u v : Fin 8, graphL.Adj u v → ¬ (u ∈ I ∧ v ∈ I) := fun u v hadj ⟨hu, hv⟩ => hI u hu v hv hadj
    have h02 := hno 0 2 (by simp [graphL_adj_iff]); have h03 := hno 0 3 (by simp [graphL_adj_iff])
    have h12 := hno 1 2 (by simp [graphL_adj_iff]); have h13 := hno 1 3 (by simp [graphL_adj_iff])
    have h04 := hno 0 4 (by simp [graphL_adj_iff]); have h45 := hno 4 5 (by simp [graphL_adj_iff]); have h51 := hno 5 1 (by simp [graphL_adj_iff])
    have h26 := hno 2 6 (by simp [graphL_adj_iff]); have h67 := hno 6 7 (by simp [graphL_adj_iff]); have h73 := hno 7 3 (by simp [graphL_adj_iff])
    have hsum : I.card = (if (0 : Fin 8) ∈ I then 1 else 0) + (if (1 : Fin 8) ∈ I then 1 else 0) +
        (if (2 : Fin 8) ∈ I then 1 else 0) + (if (3 : Fin 8) ∈ I then 1 else 0) +
        (if (4 : Fin 8) ∈ I then 1 else 0) + (if (5 : Fin 8) ∈ I then 1 else 0) +
        (if (6 : Fin 8) ∈ I then 1 else 0) + (if (7 : Fin 8) ∈ I then 1 else 0) := by
      calc I.card = (Finset.univ.filter fun v : Fin 8 => v ∈ I).card := by congr 1; ext v; simp
        _ = ∑ v : Fin 8, if v ∈ I then 1 else 0 := Finset.card_filter _ _
        _ = _ := by rw [Fin.sum_univ_eight]
    have hpair_le : ∀ a b : Fin 8, ¬ (a ∈ I ∧ b ∈ I) →
        (if a ∈ I then 1 else 0) + (if b ∈ I then 1 else 0) ≤ 1 := fun a b h => by
      by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] at h ⊢
    have hp45 := hpair_le 4 5 h45
    have hp67 := hpair_le 6 7 h67
    by_cases h0m : (0 : Fin 8) ∈ I
    · have h2n : (2 : Fin 8) ∉ I := fun h => h02 ⟨h0m, h⟩
      have h3n : (3 : Fin 8) ∉ I := fun h => h03 ⟨h0m, h⟩
      have h4n : (4 : Fin 8) ∉ I := fun h => h04 ⟨h0m, h⟩
      have hp15 := hpair_le 1 5 (fun ⟨h1, h5⟩ => h51 ⟨h5, h1⟩)
      simp only [h0m, h2n, h3n, h4n, ite_true, ite_false] at hsum; omega
    · by_cases h1m : (1 : Fin 8) ∈ I
      · have h2n : (2 : Fin 8) ∉ I := fun h => h12 ⟨h1m, h⟩
        have h3n : (3 : Fin 8) ∉ I := fun h => h13 ⟨h1m, h⟩
        have h5n : (5 : Fin 8) ∉ I := fun h => h51 ⟨h, h1m⟩
        simp only [h0m, h1m, h2n, h3n, h5n, ite_true, ite_false] at hsum; omega
      · by_cases h2m : (2 : Fin 8) ∈ I
        · have h6n : (6 : Fin 8) ∉ I := fun h => h26 ⟨h2m, h⟩
          have hp37 := hpair_le 3 7 (fun ⟨h3, h7⟩ => h73 ⟨h7, h3⟩)
          simp only [h0m, h1m, h2m, h6n, ite_true, ite_false] at hsum; omega
        · by_cases h3m : (3 : Fin 8) ∈ I
          · have h7n : (7 : Fin 8) ∉ I := fun h => h73 ⟨h, h3m⟩
            simp only [h0m, h1m, h2m, h3m, h7n, ite_true, ite_false] at hsum; omega
          · simp only [h0m, h1m, h2m, h3m, ite_false] at hsum; omega
  · have h : IsIndep graphL {0, 1, 6} := fun u hu v hv => by
      simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide
    calc 3 = ({0, 1, 6} : Finset (Fin 8)).card := by decide
      _ ≤ indepNum graphL := card_le_indepNum h

private lemma graphL_delete_three_deg2 (S : Finset (Fin 8)) (hS : S.card ≤ 3)
    (hdeg2 : ∀ v ∈ S, graphL.degree v = 2) :
    ∃ I : Finset (Fin 8), Disjoint I S ∧ IsIndep graphL I ∧ I.card = 3 := by
  have hsub : S ⊆ {4, 5, 6, 7} := fun v hv => by
    have := (graphL_degree_two_iff v).1.mp (hdeg2 v hv)
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
  have hex : ∃ w : Fin 8, w ∈ ({4, 5, 6, 7} : Finset (Fin 8)) ∧ w ∉ S := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (show ({4, 5, 6, 7} : Finset (Fin 8)) ⊆ S from hall)
    have h4 : ({4, 5, 6, 7} : Finset (Fin 8)).card = 4 := by decide
    omega
  obtain ⟨w, hw, hwN⟩ := hex
  have hno01 : (0 : Fin 8) ∉ S ∧ (1 : Fin 8) ∉ S := ⟨fun h => by have := hsub h; simp at this,
    fun h => by have := hsub h; simp at this⟩
  have hno23 : (2 : Fin 8) ∉ S ∧ (3 : Fin 8) ∉ S := ⟨fun h => by have := hsub h; simp at this,
    fun h => by have := hsub h; simp at this⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · refine ⟨{2, 3, 4}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno23.1 hS'; exact hno23.2 hS'; exact hwN hS']
  · refine ⟨{2, 3, 5}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno23.1 hS'; exact hno23.2 hS'; exact hwN hS']
  · refine ⟨{0, 1, 6}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno01.1 hS'; exact hno01.2 hS'; exact hwN hS']
  · refine ⟨{0, 1, 7}, Finset.disjoint_left.mpr fun x hx hS' => ?_,
      fun u hu v hv => by simp only [graphL_adj_iff, Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide, by decide⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact hno01.1 hS'; exact hno01.2 hS'; exact hwN hS']

/-- Bridge-join of `G₁ : SimpleGraph (Fin n₁)` and `G₂ : SimpleGraph (Fin n₂)` along edge `u-v`. -/
private def bridgeFin {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) : SimpleGraph (Fin (n₁ + n₂)) where
  Adj i j :=
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl x, Sum.inl y => G₁.Adj x y
    | Sum.inr x, Sum.inr y => G₂.Adj x y
    | Sum.inl x, Sum.inr y => x = u ∧ y = v
    | Sum.inr x, Sum.inl y => x = v ∧ y = u
  symm := ⟨fun i j => by
    cases h1 : finSumFinEquiv.symm i <;> cases h2 : finSumFinEquiv.symm j
    · exact fun h => h.symm
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · exact fun h => h.symm⟩
  loopless := ⟨fun i => by
    cases h : finSumFinEquiv.symm i
    · exact G₁.loopless.irrefl _
    · exact G₂.loopless.irrefl _⟩

/-- Gadget-attachment graph `G + {v, u₁, u₂}` with edges `v-u₁, v-u₂, u₁-a, u₂-b, u₂-c`
(where `0 = v, 1 = u₁, 2 = u₂` in `Fin 3`). -/
private def attachVFin {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    SimpleGraph (Fin (n + 3)) where
  Adj i j :=
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr p, Sum.inr q => (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (q = 0 ∧ (p = 1 ∨ p = 2))
    | Sum.inl x, Sum.inr p => (p = 1 ∧ x = a) ∨ (p = 2 ∧ (x = b ∨ x = c))
    | Sum.inr p, Sum.inl x => (p = 1 ∧ x = a) ∨ (p = 2 ∧ (x = b ∨ x = c))
  symm := ⟨fun i j => by
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
    · exact fun h => h.symm
    · exact id
    · exact id
    · simp [Or.comm]⟩
  loopless := ⟨fun i => by
    cases finSumFinEquiv.symm i with
    | inl x => exact G.loopless.irrefl x
    | inr p => fin_cases p <;> simp⟩

/-- Heckman–Thomas (2001) difficult graphs on `Fin n`: `C₅`, `L`, and bridge-joins of difficult
graphs at degree-2 vertices. -/
private inductive IsDiffFin : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop
  | c5 : IsDiffFin graphC5
  | L  : IsDiffFin graphL
  | bridge {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
      (u : Fin n₁) (v : Fin n₂) (hu : G₁.degree u = 2) (hv : G₂.degree v = 2)
      (h1 : IsDiffFin G₁) (h2 : IsDiffFin G₂) : IsDiffFin (bridgeFin G₁ G₂ u v)

/-- Isomorphism-closed difficult predicate on `SimpleGraph (Fin n)`. -/
private def IsDifficult {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)), IsDiffFin H ∧ Nonempty (G ≃g H)

private lemma bridgeFin_degree_inl {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) (x : Fin n₁) :
    (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inl x)) =
      G₁.degree x + if x = u then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let inlE : Fin n₁ → Fin (n₁ + n₂) := fun y => finSumFinEquiv (Sum.inl y)
  let A : Finset (Fin (n₁ + n₂)) := (G₁.neighborFinset x).image inlE
  have hAcard : A.card = (G₁.neighborFinset x).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl_injective (finSumFinEquiv.injective h))
  by_cases hxu : x = u
  · subst hxu; rw [ite_eq_left rfl]
    let w : Fin (n₁ + n₂) := finSumFinEquiv (Sum.inr v)
    have hset : (bridgeFin G₁ G₂ x v).neighborFinset (finSumFinEquiv (Sum.inl x)) = insert w A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, A, Finset.mem_image, inlE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl y => rw [h] at hz; right; exact ⟨y, hz, by rw [← h, Equiv.apply_symm_apply]⟩
        | inr y => rw [h] at hz; left; apply finSumFinEquiv.symm.injective; rw [h, hz.2]; exact (Equiv.symm_apply_apply _ _).symm
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · show (bridgeFin G₁ G₂ x v).Adj _ _; simp [bridgeFin, w]
        · show (bridgeFin G₁ G₂ x v).Adj _ _; simpa [bridgeFin] using hy
    have hwN : w ∉ A := fun hm => by
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hm
      have := finSumFinEquiv.injective hy; cases this
    rw [hset, Finset.card_insert_of_notMem hwN, hAcard]
  · rw [ite_eq_right hxu, add_zero]
    have hset : (bridgeFin G₁ G₂ u v).neighborFinset (finSumFinEquiv (Sum.inl x)) = A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, A, Finset.mem_image, inlE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl y => rw [h] at hz; exact ⟨y, hz, by rw [← h, Equiv.apply_symm_apply]⟩
        | inr y => rw [h] at hz; exact absurd hz.1 hxu
      · rintro ⟨y, hy, rfl⟩; simpa [bridgeFin] using hy
    rw [hset, hAcard]

private lemma bridgeFin_degree_inr {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) (y : Fin n₂) :
    (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inr y)) =
      G₂.degree y + if y = v then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let inrE : Fin n₂ → Fin (n₁ + n₂) := fun z => finSumFinEquiv (Sum.inr z)
  let A : Finset (Fin (n₁ + n₂)) := (G₂.neighborFinset y).image inrE
  have hAcard : A.card = (G₂.neighborFinset y).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inr_injective (finSumFinEquiv.injective h))
  by_cases hyv : y = v
  · subst hyv; rw [ite_eq_left rfl]
    let w : Fin (n₁ + n₂) := finSumFinEquiv (Sum.inl u)
    have hset : (bridgeFin G₁ G₂ u y).neighborFinset (finSumFinEquiv (Sum.inr y)) = insert w A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, A, Finset.mem_image, inrE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl x => rw [h] at hz; left; apply finSumFinEquiv.symm.injective; rw [h, hz.2]; exact (Equiv.symm_apply_apply _ _).symm
        | inr x => rw [h] at hz; right; exact ⟨x, hz, by rw [← h, Equiv.apply_symm_apply]⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · show (bridgeFin G₁ G₂ u y).Adj _ _; simp [bridgeFin, w]
        · show (bridgeFin G₁ G₂ u y).Adj _ _; simpa [bridgeFin] using hx
    have hwN : w ∉ A := fun hm => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
      have := finSumFinEquiv.injective hx; cases this
    rw [hset, Finset.card_insert_of_notMem hwN, hAcard]
  · rw [ite_eq_right hyv, add_zero]
    have hset : (bridgeFin G₁ G₂ u v).neighborFinset (finSumFinEquiv (Sum.inr y)) = A := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, A, Finset.mem_image, inrE]
      constructor
      · intro hz; dsimp only [bridgeFin] at hz; simp only [Equiv.symm_apply_apply] at hz
        cases h : finSumFinEquiv.symm z with
        | inl x => rw [h] at hz; exact absurd hz.1 hyv
        | inr x => rw [h] at hz; exact ⟨x, hz, by rw [← h, Equiv.apply_symm_apply]⟩
      · rintro ⟨x, hx, rfl⟩; simpa [bridgeFin] using hx
    rw [hset, hAcard]

private lemma bridgeFin_edge_card {n₁ n₂ : ℕ} (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂))
    (u : Fin n₁) (v : Fin n₂) :
    (bridgeFin G₁ G₂ u v).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card + 1 := by
  have h1 := sum_degree_eq_two_edges (bridgeFin G₁ G₂ u v)
  have hsum : ∑ i : Fin (n₁ + n₂), (bridgeFin G₁ G₂ u v).degree i =
      ∑ x : Fin n₁, (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inl x)) +
      ∑ y : Fin n₂, (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv (Sum.inr y)) := by
    calc ∑ i : Fin (n₁ + n₂), (bridgeFin G₁ G₂ u v).degree i
        = ∑ s : Fin n₁ ⊕ Fin n₂, (bridgeFin G₁ G₂ u v).degree (finSumFinEquiv s) :=
          (Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl)).symm
      _ = _ := Fintype.sum_sum_type _
  rw [hsum] at h1
  simp_rw [bridgeFin_degree_inl, bridgeFin_degree_inr, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h1
  have h2 := sum_degree_eq_two_edges G₁
  have h3 := sum_degree_eq_two_edges G₂
  omega

private lemma IsDiffFin.basic_props {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    0 < n ∧ G.Connected ∧ G.CliqueFree 3 ∧ (∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3) ∧
    4 + 2 * G.edgeFinset.card ≤ 3 * n := by
  induction h with
  | c5 =>
    refine ⟨by decide, graphC5_connected, graphC5_cliqueFree,
      fun v => by rw [graphC5_degree]; omega, by rw [graphC5_edge_card]; omega⟩
  | L =>
    refine ⟨by decide, graphL_connected, graphL_cliqueFree,
      fun v => by
        have ⟨h2, h3⟩ := graphL_degree_two_iff v
        fin_cases v
        · have := h3.mpr (by simp); omega
        · have := h3.mpr (by simp); omega
        · have := h3.mpr (by simp); omega
        · have := h3.mpr (by simp); omega
        · have := h2.mpr (by simp); omega
        · have := h2.mpr (by simp); omega
        · have := h2.mpr (by simp); omega
        · have := h2.mpr (by simp); omega,
      by rw [graphL_edge_card]⟩
  | @bridge n₁ n₂ G₁ G₂ u v hu hv _ _ ih1 ih2 =>
    obtain ⟨hp1, hc1, htf1, hd1, hf1⟩ := ih1
    obtain ⟨hp2, hc2, htf2, hd2, hf2⟩ := ih2
    have : Nonempty (Fin (n₁ + n₂)) := ⟨⟨0, by omega⟩⟩
    have hconn : (bridgeFin G₁ G₂ u v).Connected := by
      refine ⟨fun i j => ?_⟩
      have hreach_inl : ∀ x y : Fin n₁,
          (bridgeFin G₁ G₂ u v).Reachable (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl y)) := by
        intro x y; obtain ⟨w⟩ := hc1.preconnected x y
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a m c ham _ ihw =>
          exact (SimpleGraph.Adj.reachable (show (bridgeFin G₁ G₂ u v).Adj _ _ by simpa [bridgeFin] using ham)).trans ihw
      have hreach_inr : ∀ x y : Fin n₂,
          (bridgeFin G₁ G₂ u v).Reachable (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr y)) := by
        intro x y; obtain ⟨w⟩ := hc2.preconnected x y
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a m c ham _ ihw =>
          exact (SimpleGraph.Adj.reachable (show (bridgeFin G₁ G₂ u v).Adj _ _ by simpa [bridgeFin] using ham)).trans ihw
      have hbr : (bridgeFin G₁ G₂ u v).Reachable (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inr v)) :=
        SimpleGraph.Adj.reachable (by simp [bridgeFin])
      have hi := finSumFinEquiv.apply_symm_apply i
      have hj := finSumFinEquiv.apply_symm_apply j
      rw [← hi, ← hj]
      cases finSumFinEquiv.symm i with
      | inl x => cases finSumFinEquiv.symm j with
        | inl y => exact hreach_inl x y
        | inr y => exact ((hreach_inl x u).trans hbr).trans (hreach_inr v y)
      | inr x => cases finSumFinEquiv.symm j with
        | inl y => exact ((hreach_inr x v).trans hbr.symm).trans (hreach_inl u y)
        | inr y => exact hreach_inr x y
    have htf : (bridgeFin G₁ G₂ u v).CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      dsimp only [bridgeFin] at hab hac hbc
      cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
        cases hc : finSumFinEquiv.symm c <;> simp only [ha, hb, hc] at hab hac hbc
      · exact htf1 {_, _, _} (SimpleGraph.is3Clique_iff.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩)
      · exact False.elim (G₁.loopless.irrefl _ (by rcases hac with ⟨rfl, _⟩; rcases hbc with ⟨rfl, _⟩; exact hab))
      · exact False.elim (G₁.loopless.irrefl _ (by rcases hab with ⟨rfl, _⟩; rcases hbc with ⟨_, rfl⟩; exact hac))
      · exact False.elim (G₂.loopless.irrefl _ (by rcases hab with ⟨_, rfl⟩; rcases hac with ⟨_, rfl⟩; exact hbc))
      · exact False.elim (G₁.loopless.irrefl _ (by rcases hab with ⟨_, rfl⟩; rcases hac with ⟨_, rfl⟩; exact hbc))
      · exact False.elim (G₂.loopless.irrefl _ (by rcases hab with ⟨rfl, _⟩; rcases hbc with ⟨_, rfl⟩; exact hac))
      · exact False.elim (G₂.loopless.irrefl _ (by rcases hac with ⟨rfl, _⟩; rcases hbc with ⟨rfl, _⟩; exact hab))
      · exact htf2 {_, _, _} (SimpleGraph.is3Clique_iff.mpr ⟨_, _, _, hab, hac, hbc, rfl⟩)
    have hdeg : ∀ i : Fin (n₁ + n₂), 2 ≤ (bridgeFin G₁ G₂ u v).degree i ∧ (bridgeFin G₁ G₂ u v).degree i ≤ 3 := by
      intro i; rw [← finSumFinEquiv.apply_symm_apply i]
      cases finSumFinEquiv.symm i with
      | inl x =>
        rw [bridgeFin_degree_inl]; have := hd1 x
        by_cases hxu : x = u
        · rw [ite_eq_left hxu, hxu, hu]; omega
        · rw [ite_eq_right hxu]; omega
      | inr y =>
        rw [bridgeFin_degree_inr]; have := hd2 y
        by_cases hyv : y = v
        · rw [ite_eq_left hyv, hyv, hv]; omega
        · rw [ite_eq_right hyv]; omega
    exact ⟨by omega, hconn, htf, hdeg, by rw [bridgeFin_edge_card]; omega⟩

private lemma IsDiffFin.delete_two_and_alpha {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    4 * n = 7 * indepNum G + G.edgeFinset.card + 1 ∧
    ∀ S : Finset (Fin n), S.card ≤ 2 → (∀ v ∈ S, G.degree v = 2) →
      ∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G := by
  induction h with
  | c5 =>
    exact ⟨by rw [graphC5_indepNum, graphC5_edge_card],
      fun S hS _ => by rw [graphC5_indepNum]; exact graphC5_delete_two S hS⟩
  | L =>
    exact ⟨by rw [graphL_indepNum, graphL_edge_card],
      fun S hS hd => by rw [graphL_indepNum]; exact graphL_delete_three_deg2 S (by omega) hd⟩
  | @bridge n₁ n₂ G₁ G₂ u v hu hv _ _ ih1 ih2 =>
    obtain ⟨heq1, hd1⟩ := ih1
    obtain ⟨heq2, hd2⟩ := ih2
    let inlE : Fin n₁ → Fin (n₁ + n₂) := fun x => finSumFinEquiv (Sum.inl x)
    let inrE : Fin n₂ → Fin (n₁ + n₂) := fun y => finSumFinEquiv (Sum.inr y)
    have hinl_inj : Function.Injective inlE := fun _ _ h => Sum.inl_injective (finSumFinEquiv.injective h)
    have hinr_inj : Function.Injective inrE := fun _ _ h => Sum.inr_injective (finSumFinEquiv.injective h)
    have halpha : indepNum (bridgeFin G₁ G₂ u v) = indepNum G₁ + indepNum G₂ := by
      apply le_antisymm
      · obtain ⟨I, hI, hcard⟩ := exists_maxIndep (bridgeFin G₁ G₂ u v)
        rw [← hcard]
        let I₁ : Finset (Fin n₁) := Finset.univ.filter fun x => inlE x ∈ I
        let I₂ : Finset (Fin n₂) := Finset.univ.filter fun y => inrE y ∈ I
        have hI1 : IsIndep G₁ I₁ := fun x hx y hy hadj =>
          hI _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 (by simpa [bridgeFin, inlE] using hadj)
        have hI2 : IsIndep G₂ I₂ := fun x hx y hy hadj =>
          hI _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2 (by simpa [bridgeFin, inrE] using hadj)
        have hsplit : I.card = I₁.card + I₂.card := by
          have h1 : (I₁.image inlE).card = I₁.card := Finset.card_image_of_injective _ hinl_inj
          have h2 : (I₂.image inrE).card = I₂.card := Finset.card_image_of_injective _ hinr_inj
          rw [← h1, ← h2, ← Finset.card_union_of_disjoint]
          · congr 1; ext i; rw [← finSumFinEquiv.apply_symm_apply i]
            cases finSumFinEquiv.symm i with
            | inl x =>
              change inlE x ∈ I ↔ inlE x ∈ I₁.image inlE ∪ I₂.image inrE
              simp only [Finset.mem_union, Finset.mem_image, I₁, I₂, Finset.mem_filter,
                Finset.mem_univ, true_and, hinl_inj.eq_iff, exists_eq_right]
              constructor
              · intro h; exact Or.inl h
              · rintro (h | ⟨y, _, hy⟩)
                · exact h
                · cases finSumFinEquiv.injective hy
            | inr y =>
              change inrE y ∈ I ↔ inrE y ∈ I₁.image inlE ∪ I₂.image inrE
              simp only [Finset.mem_union, Finset.mem_image, I₁, I₂, Finset.mem_filter,
                Finset.mem_univ, true_and, hinr_inj.eq_iff, exists_eq_right]
              constructor
              · intro h; exact Or.inr h
              · rintro (⟨x, _, hx⟩ | h)
                · cases finSumFinEquiv.injective hx
                · exact h
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
            obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
            cases finSumFinEquiv.injective hy
        rw [hsplit]
        exact Nat.add_le_add (card_le_indepNum hI1) (card_le_indepNum hI2)
      · obtain ⟨I₁, hdisj1, hI1, hc1⟩ := hd1 {u} (by simp) (by simpa using hu)
        obtain ⟨I₂, hI2, hc2⟩ := exists_maxIndep G₂
        let J : Finset (Fin (n₁ + n₂)) := (I₁.image inlE) ∪ (I₂.image inrE)
        have hdisj : Disjoint (I₁.image inlE) (I₂.image inrE) := Finset.disjoint_left.mpr fun z h1 h2 => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
          cases finSumFinEquiv.injective hy
        have hJind : IsIndep (bridgeFin G₁ G₂ u v) J := by
          intro a ha b hb hadj
          rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            exact hI1 x hx y hy (by simpa [bridgeFin, inlE] using hadj)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
            have hxu : x = u := (by simpa [bridgeFin, inlE, inrE] using hadj : x = u ∧ y = v).1
            exact Finset.disjoint_left.mp hdisj1 (hxu ▸ hx) (Finset.mem_singleton_self u)
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            have hyu : y = u := (by simpa [bridgeFin, inlE, inrE] using hadj : x = v ∧ y = u).2
            exact Finset.disjoint_left.mp hdisj1 (hyu ▸ hy) (Finset.mem_singleton_self u)
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
            exact hI2 x hx y hy (by simpa [bridgeFin, inrE] using hadj)
        have hJcard : J.card = indepNum G₁ + indepNum G₂ := by
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ hinl_inj,
            Finset.card_image_of_injective _ hinr_inj, hc1, hc2]
        rw [← hJcard]; exact card_le_indepNum hJind
    refine ⟨by rw [halpha, bridgeFin_edge_card]; omega, fun S hS hdeg2 => ?_⟩
    let S₁ : Finset (Fin n₁) := Finset.univ.filter fun x => inlE x ∈ S
    let S₂ : Finset (Fin n₂) := Finset.univ.filter fun y => inrE y ∈ S
    have huN : u ∉ S₁ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inl, ite_eq_left rfl, hu] at this; omega
    have hvN : v ∉ S₂ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inr, ite_eq_left rfl, hv] at this; omega
    have hS1d : ∀ x ∈ S₁, G₁.degree x = 2 := fun x hx => by
      have := hdeg2 _ (Finset.mem_filter.mp hx).2
      have hne : x ≠ u := fun h => huN (h ▸ hx)
      rw [bridgeFin_degree_inl, ite_eq_right hne, add_zero] at this; exact this
    have hS2d : ∀ y ∈ S₂, G₂.degree y = 2 := fun y hy => by
      have := hdeg2 _ (Finset.mem_filter.mp hy).2
      have hne : y ≠ v := fun h => hvN (h ▸ hy)
      rw [bridgeFin_degree_inr, ite_eq_right hne, add_zero] at this; exact this
    have hScard : S₁.card + S₂.card = S.card := by
      have h1 : (S₁.image inlE).card = S₁.card := Finset.card_image_of_injective _ hinl_inj
      have h2 : (S₂.image inrE).card = S₂.card := Finset.card_image_of_injective _ hinr_inj
      rw [← h1, ← h2, ← Finset.card_union_of_disjoint]
      · congr 1; ext i; rw [← finSumFinEquiv.apply_symm_apply i]
        cases finSumFinEquiv.symm i with
        | inl x =>
          change inlE x ∈ S₁.image inlE ∪ S₂.image inrE ↔ inlE x ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinl_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (h | ⟨y, _, hy⟩)
            · exact h
            · cases finSumFinEquiv.injective hy
          · intro h; exact Or.inl h
        | inr y =>
          change inrE y ∈ S₁.image inlE ∪ S₂.image inrE ↔ inrE y ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinr_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (⟨x, _, hx⟩ | h)
            · cases finSumFinEquiv.injective hx
            · exact h
          · intro h; exact Or.inr h
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
        cases finSumFinEquiv.injective hy
    have hmk : ∀ (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)),
        Disjoint I₁ S₁ → Disjoint I₂ S₂ → IsIndep G₁ I₁ → IsIndep G₂ I₂ →
        (u ∉ I₁ ∨ v ∉ I₂) → I₁.card = indepNum G₁ → I₂.card = indepNum G₂ →
        ∃ I : Finset (Fin (n₁ + n₂)), Disjoint I S ∧ IsIndep (bridgeFin G₁ G₂ u v) I ∧
          I.card = indepNum (bridgeFin G₁ G₂ u v) := by
      intro I₁ I₂ hdi1 hdi2 hi1 hi2 huv hc1 hc2
      let J : Finset (Fin (n₁ + n₂)) := (I₁.image inlE) ∪ (I₂.image inrE)
      have hd : Disjoint (I₁.image inlE) (I₂.image inrE) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
        cases finSumFinEquiv.injective hy
      refine ⟨J, Finset.disjoint_left.mpr fun z hz hS' => ?_, ?_, ?_⟩
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi1 hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi2 hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
      · intro a ha b hb hadj
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi1 x hx y hy (by simpa [bridgeFin, inlE] using hadj)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = u ∧ y = v := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hx; exact h hy]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = v ∧ y = u := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hy; exact h hx]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi2 x hx y hy (by simpa [bridgeFin, inrE] using hadj)
      · rw [Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ hinl_inj,
          Finset.card_image_of_injective _ hinr_inj,
          hc1, hc2, halpha]
    by_cases h1le : S₁.card ≤ 1
    · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hd1 (insert u S₁) ((Finset.card_insert_le _ _).trans (by omega))
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx <;> [exact hu; exact hS1d x hx])
      obtain ⟨I₂, hdI2, hi2, hc2⟩ := hd2 S₂ (by omega) hS2d
      exact hmk I₁ I₂ (hdI1.mono_right (Finset.subset_insert _ _)) hdI2 hi1 hi2
        (Or.inl (fun h => Finset.disjoint_left.mp hdI1 h (Finset.mem_insert_self u S₁))) hc1 hc2
    · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hd1 S₁ (by omega) hS1d
      obtain ⟨I₂, hdI2, hi2, hc2⟩ := hd2 (insert v S₂) ((Finset.card_insert_le _ _).trans (by omega))
        (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hy <;> [exact hv; exact hS2d y hy])
      exact hmk I₁ I₂ hdI1 (hdI2.mono_right (Finset.subset_insert _ _)) hi1 hi2
        (Or.inr (fun h => Finset.disjoint_left.mp hdI2 h (Finset.mem_insert_self v S₂))) hc1 hc2

/-- Exact deficit characterization of `IsDiffFin`:
- `3n - 2m = 4` implies `G ≃g graphL`;
- `3n - 2m = 5` implies `G ≃g graphC5`;
- `3n - 2m = 6` implies `G ≃g bridgeFin graphL graphL u v` with `deg u = deg v = 2`. -/
private lemma IsDiffFin.deficit_classify {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    (3 * n = 2 * G.edgeFinset.card + 4 → Nonempty (G ≃g graphL)) ∧
    (3 * n = 2 * G.edgeFinset.card + 5 → Nonempty (G ≃g graphC5)) ∧
    (3 * n = 2 * G.edgeFinset.card + 6 →
      ∃ (u v : Fin 8), graphL.degree u = 2 ∧ graphL.degree v = 2 ∧
        Nonempty (G ≃g bridgeFin graphL graphL u v)) := by
  induction h with
  | c5 =>
    refine ⟨fun h => by rw [graphC5_edge_card] at h; omega,
      fun _ => ⟨SimpleGraph.Iso.refl⟩,
      fun h => by rw [graphC5_edge_card] at h; omega⟩
  | L =>
    refine ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
      fun h => by rw [graphL_edge_card] at h; omega,
      fun h => by rw [graphL_edge_card] at h; omega⟩
  | @bridge n₁ n₂ G₁ G₂ u v hu hv h1 h2 ih1 ih2 =>
    have hf1 := h1.basic_props.2.2.2.2
    have hf2 := h2.basic_props.2.2.2.2
    have he := bridgeFin_edge_card G₁ G₂ u v
    refine ⟨fun h => by omega, fun h => by omega, fun h => ?_⟩
    have hd1 : 3 * n₁ = 2 * G₁.edgeFinset.card + 4 := by omega
    have hd2 : 3 * n₂ = 2 * G₂.edgeFinset.card + 4 := by omega
    obtain ⟨e₁⟩ := ih1.1 hd1
    obtain ⟨e₂⟩ := ih2.1 hd2
    refine ⟨e₁ u, e₂ v, (degree_congr e₁ u).trans hu, (degree_congr e₂ v).trans hv, ⟨?_⟩⟩
    exact {
      toFun := fun i => finSumFinEquiv (Sum.map e₁ e₂ (finSumFinEquiv.symm i))
      invFun := fun i => finSumFinEquiv (Sum.map e₁.symm e₂.symm (finSumFinEquiv.symm i))
      left_inv := fun i => by cases finSumFinEquiv.symm i <;> simp
      right_inv := fun i => by cases finSumFinEquiv.symm i <;> simp
      map_rel_iff' := by
        intro i j
        simp only [bridgeFin, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        cases finSumFinEquiv.symm i with
        | inl x => cases finSumFinEquiv.symm j with
          | inl y => exact e₁.map_adj_iff
          | inr y => simp [e₁.injective.eq_iff, e₂.injective.eq_iff]
        | inr x => cases finSumFinEquiv.symm j with
          | inl y => simp [e₁.injective.eq_iff, e₂.injective.eq_iff]
          | inr y => exact e₂.map_adj_iff
    }

/-- Transport an isomorphism `e : G ≃g H` to `attachVFin G a b c ≃g attachVFin H (e a) (e b) (e c)`. -/
private def attachVFin_iso_congr {n₁ n₂ : ℕ} {G : SimpleGraph (Fin n₁)} {H : SimpleGraph (Fin n₂)}
    (e : G ≃g H) (a b c : Fin n₁) :
    attachVFin G a b c ≃g attachVFin H (e a) (e b) (e c) where
  toFun i := finSumFinEquiv (Sum.map e id (finSumFinEquiv.symm i))
  invFun i := finSumFinEquiv (Sum.map e.symm id (finSumFinEquiv.symm i))
  left_inv i := by cases finSumFinEquiv.symm i <;> simp
  right_inv i := by cases finSumFinEquiv.symm i <;> simp
  map_rel_iff' := by
    intro i j
    simp only [attachVFin, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    cases finSumFinEquiv.symm i with
    | inl x => cases finSumFinEquiv.symm j with
      | inl y => exact e.map_adj_iff
      | inr p => simp [e.injective.eq_iff]
    | inr p => cases finSumFinEquiv.symm j with
      | inl x => simp [e.injective.eq_iff]
      | inr q => rfl

private def f0C5L : Fin 5 ⊕ Fin 3 → Fin 8
  | Sum.inl 0 => 7
  | Sum.inl 1 => 6
  | Sum.inl 2 => 2
  | Sum.inl 3 => 0
  | Sum.inl 4 => 3
  | Sum.inr 0 => 5
  | Sum.inr 1 => 4
  | Sum.inr 2 => 1

private def g0C5L : Fin 8 → Fin 5 ⊕ Fin 3
  | 0 => Sum.inl 3
  | 1 => Sum.inr 2
  | 2 => Sum.inl 2
  | 3 => Sum.inl 4
  | 4 => Sum.inr 1
  | 5 => Sum.inr 0
  | 6 => Sum.inl 1
  | 7 => Sum.inl 0

private lemma f0C5L_adj_ll (u v : Fin 5) :
    graphL.Adj (f0C5L (Sum.inl u)) (f0C5L (Sum.inl v)) ↔ graphC5.Adj u v := by
  fin_cases u <;> fin_cases v <;> simp [f0C5L, graphL_adj_iff, graphC5_adj_iff]

private lemma f0C5L_adj_lr (u : Fin 5) (p : Fin 3) :
    graphL.Adj (f0C5L (Sum.inl u)) (f0C5L (Sum.inr p)) ↔
      (p = 1 ∧ u = 3) ∨ (p = 2 ∧ (u = 2 ∨ u = 4)) := by
  fin_cases u <;> fin_cases p <;> simp [f0C5L, graphL_adj_iff]

private lemma f0C5L_adj_rr (p q : Fin 3) :
    graphL.Adj (f0C5L (Sum.inr p)) (f0C5L (Sum.inr q)) ↔
      (p = 0 ∧ (q = 1 ∨ q = 2)) ∨ (q = 0 ∧ (p = 1 ∨ p = 2)) := by
  fin_cases p <;> fin_cases q <;> simp [f0C5L, graphL_adj_iff]

private def isoC5Attach0L : attachVFin graphC5 3 2 4 ≃g graphL where
  toFun i := f0C5L (finSumFinEquiv.symm i)
  invFun j := finSumFinEquiv (g0C5L j)
  left_inv i := by
    rw [← finSumFinEquiv.apply_symm_apply i]
    cases finSumFinEquiv.symm i with
    | inl w => fin_cases w <;> rfl
    | inr p => fin_cases p <;> rfl
  right_inv j := by
    simp only [Equiv.symm_apply_apply]; fin_cases j <;> rfl
  map_rel_iff' := fun {i j} => by
    conv_rhs => unfold attachVFin; dsimp only
    simp only [Equiv.coe_fn_mk]
    cases hi : finSumFinEquiv.symm i with
    | inl u => cases hj : finSumFinEquiv.symm j with
      | inl v => exact f0C5L_adj_ll u v
      | inr p => exact f0C5L_adj_lr u p
    | inr p => cases hj : finSumFinEquiv.symm j with
      | inl u =>
        have h := f0C5L_adj_lr u p
        constructor
        · intro hadj; exact h.mp hadj.symm
        · intro hr; exact (h.mpr hr).symm
      | inr q => exact f0C5L_adj_rr p q

private def rotC5 (x : Fin 5) : graphC5 ≃g graphC5 where
  toFun w := ⟨(w.val + 5 - x.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun w := ⟨(w.val + x.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv w := by apply Fin.ext; dsimp only; omega
  right_inv w := by apply Fin.ext; dsimp only; omega
  map_rel_iff' := by intro u v; simp only [graphC5_adj_iff, Equiv.coe_fn_mk]; omega

private def flipAttachVFin {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    attachVFin G a b c ≃g attachVFin G a c b where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {i j} => by
    simp only [attachVFin, Equiv.coe_fn_mk, id_eq]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> dsimp only <;> tauto

private def castAttachVFin {n : ℕ} {G : SimpleGraph (Fin n)} {a b c a' b' c' : Fin n}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    attachVFin G a b c ≃g attachVFin G a' b' c' where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {_ _} => by subst ha hb hc; rfl

private lemma c5_consec_step :
    ∀ x a b c : Fin 5,
      (a.val = (x.val + 2) % 5 ∨ a.val = (x.val + 3) % 5 ∨ a.val = (x.val + 4) % 5) →
      (b.val = (x.val + 2) % 5 ∨ b.val = (x.val + 3) % 5 ∨ b.val = (x.val + 4) % 5) →
      (c.val = (x.val + 2) % 5 ∨ c.val = (x.val + 3) % 5 ∨ c.val = (x.val + 4) % 5) →
      a ≠ b → a ≠ c → b ≠ c →
      ¬ ((b.val + 1) % 5 = c.val ∨ (c.val + 1) % 5 = b.val) →
      a.val = (x.val + 3) % 5 ∧
        ((b.val = (x.val + 2) % 5 ∧ c.val = (x.val + 4) % 5) ∨
         (b.val = (x.val + 4) % 5 ∧ c.val = (x.val + 2) % 5)) := by
  decide

private lemma c5_compl_step :
    ∀ x w : Fin 5,
      w.val ≠ (x.val + 2) % 5 → w.val ≠ (x.val + 3) % 5 → w.val ≠ (x.val + 4) % 5 →
      w.val = x.val ∨ w.val = (x.val + 1) % 5 := by
  decide

private lemma c5_rot_val (x : Fin 5) :
    rotC5 x ⟨(x.val + 3) % 5, by omega⟩ = 3 ∧
    rotC5 x ⟨(x.val + 2) % 5, by omega⟩ = 2 ∧
    rotC5 x ⟨(x.val + 4) % 5, by omega⟩ = 4 ∧
    rotC5 x x = 0 ∧
    rotC5 x ⟨(x.val + 1) % 5, by omega⟩ = 1 := by
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
    (simp only [rotC5, RelIso.coe_fn_mk, Equiv.coe_fn_mk]; omega)

private def attachVFin_eq_congr {n : ℕ} (G : SimpleGraph (Fin n))
    {a a' b b' c c' : Fin n} (ha : a = a') (hb : b = b') (hc : c = c') :
    attachVFin G a b c ≃g attachVFin G a' b' c' := by
  subst ha; subst hb; subst hc; exact RelIso.refl _

private lemma attachVFin_eq_congr_apply {n : ℕ} (G : SimpleGraph (Fin n))
    {a a' b b' c c' : Fin n} (ha : a = a') (hb : b = b') (hc : c = c') (z : Fin (n + 3)) :
    attachVFin_eq_congr G ha hb hc z = z := by
  subst ha; subst hb; subst hc; rfl

private def attachVFin_swap_bc {n : ℕ} (G : SimpleGraph (Fin n)) (a b c : Fin n) :
    attachVFin G a b c ≃g attachVFin G a c b where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {i j} => by
    simp only [attachVFin, Equiv.coe_fn_mk, id_eq]
    cases finSumFinEquiv.symm i with
    | inl x =>
      cases finSumFinEquiv.symm j with
      | inl y => rfl
      | inr p => fin_cases p <;> simp [or_comm]
    | inr p =>
      cases finSumFinEquiv.symm j with
      | inl y => fin_cases p <;> simp [or_comm]
      | inr q => rfl

private lemma graphC5_attach_consecutive_iso_L (x : Fin 5) (a b c : Fin 5)
    (hS : ({a, b, c} : Finset (Fin 5)) =
      {⟨(x.val + 2) % 5, by omega⟩, ⟨(x.val + 3) % 5, by omega⟩, ⟨(x.val + 4) % 5, by omega⟩})
    (hnbc : ¬ graphC5.Adj b c) :
    ∃ e : attachVFin graphC5 a b c ≃g graphL,
      ∀ w : Fin 5, w ∉ ({a, b, c} : Finset (Fin 5)) →
        graphL.degree (e (finSumFinEquiv (Sum.inl w))) = 2 := by
  have hmem : ∀ z : Fin 5, z ∈ ({a, b, c} : Finset (Fin 5)) ↔
      z = ⟨(x.val + 2) % 5, by omega⟩ ∨ z = ⟨(x.val + 3) % 5, by omega⟩ ∨ z = ⟨(x.val + 4) % 5, by omega⟩ :=
    fun z => by rw [hS]; simp
  have ha_m := (hmem a).mp (by simp)
  have hb_m := (hmem b).mp (by simp)
  have hc_m := (hmem c).mp (by simp)
  have hcard : ({a, b, c} : Finset (Fin 5)).card = 3 := by
    rw [hS]
    have h12 : (⟨(x.val + 2) % 5, by omega⟩ : Fin 5) ≠ ⟨(x.val + 3) % 5, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    have h13 : (⟨(x.val + 2) % 5, by omega⟩ : Fin 5) ≠ ⟨(x.val + 4) % 5, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    have h23 : (⟨(x.val + 3) % 5, by omega⟩ : Fin 5) ≠ ⟨(x.val + 4) % 5, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hne_ab : a ≠ b := fun h => by
    subst h; have : ({a, c} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.insert_idem] at hcard; omega
  have hne_ac : a ≠ c := fun h => by
    subst h
    have : ({a, b, a} : Finset (Fin 5)) = {a, b} := by ext z; simp [or_comm]
    rw [this] at hcard; have := Finset.card_le_two (a := a) (b := b); omega
  have hne_bc : b ≠ c := fun h => by
    subst h; have : ({a, b} : Finset (Fin 5)).card ≤ 2 := Finset.card_le_two
    have he : ({a, b, b} : Finset (Fin 5)) = {a, b} := by ext z; simp
    rw [he] at hcard; omega
  have habc : a = ⟨(x.val + 3) % 5, by omega⟩ ∧
      ((b = ⟨(x.val + 2) % 5, by omega⟩ ∧ c = ⟨(x.val + 4) % 5, by omega⟩) ∨
       (b = ⟨(x.val + 4) % 5, by omega⟩ ∧ c = ⟨(x.val + 2) % 5, by omega⟩)) := by
    have hres := c5_consec_step x a b c
      (by simpa only [Fin.ext_iff] using ha_m)
      (by simpa only [Fin.ext_iff] using hb_m)
      (by simpa only [Fin.ext_iff] using hc_m)
      hne_ab hne_ac hne_bc hnbc
    refine ⟨Fin.ext hres.1, ?_⟩
    rcases hres.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
  obtain ⟨hrot3, hrot2, hrot4, hrot0, hrot1⟩ := c5_rot_val x
  have hrot_a : rotC5 x a = 3 := by rw [habc.1, hrot3]
  have hdeg_f0 : ∀ w : Fin 5, w ∉ ({a, b, c} : Finset (Fin 5)) →
      graphL.degree (f0C5L (Sum.inl (rotC5 x w))) = 2 := fun w hw => by
    rw [hmem] at hw; push Not at hw
    have hw_v := c5_compl_step x w
      (fun h => hw.1 (Fin.ext h)) (fun h => hw.2.1 (Fin.ext h)) (fun h => hw.2.2 (Fin.ext h))
    rcases hw_v with hw' | hw'
    · rw [Fin.ext hw', hrot0]; exact (graphL_degree_two_iff 7).1.mpr (by simp)
    · have hwe : w = ⟨(x.val + 1) % 5, by omega⟩ := Fin.ext hw'
      rw [hwe, hrot1]; exact (graphL_degree_two_iff 6).1.mpr (by simp)
  rcases habc.2 with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · have hrot_b : rotC5 x b = 2 := by rw [hb, hrot2]
    have hrot_c : rotC5 x c = 4 := by rw [hc, hrot4]
    let eMid := attachVFin_eq_congr graphC5 hrot_a hrot_b hrot_c
    refine ⟨(attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L), fun w hw => ?_⟩
    have hval : ((attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L))
        (finSumFinEquiv (Sum.inl w)) = f0C5L (Sum.inl (rotC5 x w)) := by
      have he1 : ∀ z, eMid z = z := attachVFin_eq_congr_apply graphC5 hrot_a hrot_b hrot_c
      simp only [RelIso.trans_apply, he1, attachVFin_iso_congr, isoC5Attach0L,
        RelIso.coe_fn_mk, Equiv.coe_fn_mk, Sum.map_inl, Equiv.symm_apply_apply]
    rw [hval]; exact hdeg_f0 w hw
  · have hrot_b : rotC5 x b = 4 := by rw [hb, hrot4]
    have hrot_c : rotC5 x c = 2 := by rw [hc, hrot2]
    let eMid := (attachVFin_eq_congr graphC5 hrot_a hrot_b hrot_c).trans (attachVFin_swap_bc graphC5 3 4 2)
    refine ⟨(attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L), fun w hw => ?_⟩
    have hval : ((attachVFin_iso_congr (rotC5 x) a b c).trans (eMid.trans isoC5Attach0L))
        (finSumFinEquiv (Sum.inl w)) = f0C5L (Sum.inl (rotC5 x w)) := by
      have he1 : ∀ z, eMid z = z := fun z => by
        dsimp only [eMid, attachVFin_swap_bc, RelIso.trans_apply, RelIso.coe_fn_mk, Equiv.coe_fn_mk, id_eq]
        exact attachVFin_eq_congr_apply graphC5 hrot_a hrot_b hrot_c z
      simp only [RelIso.trans_apply, he1, attachVFin_iso_congr, isoC5Attach0L,
        RelIso.coe_fn_mk, Equiv.coe_fn_mk, Sum.map_inl, Equiv.symm_apply_apply]
    rw [hval]; exact hdeg_f0 w hw

/-- Deleting 3 degree-2 vertices from a difficult graph either preserves `α`, or attaching
`(v, u₁, u₂)` to them produces a difficult graph preserving degree 2 on all other degree-2 vertices. -/
private lemma IsDiffFin.delete_three_deg2_or_attach {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDiffFin G) :
    ∀ (S : Finset (Fin n)), S.card = 3 → (∀ v ∈ S, G.degree v = 2) →
      (∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G) ∨
      ∀ (a b c : Fin n), ({a, b, c} : Finset (Fin n)) = S → ¬ G.Adj b c →
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (e : attachVFin G a b c ≃g H),
          IsDiffFin H ∧ ∀ w : Fin n, w ∉ S → G.degree w = 2 →
            H.degree (e (finSumFinEquiv (Sum.inl w))) = 2 := by
  induction h with
  | c5 =>
    intro S hS _
    have hcomp : (Sᶜ : Finset (Fin 5)).card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
    obtain ⟨p, q, hpq, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp
    by_cases hadj : graphC5.Adj p q
    · right
      intro a b c habc hnbc
      have hconsec : ∃ x : Fin 5, S =
          {⟨(x.val + 2) % 5, by omega⟩, ⟨(x.val + 3) % 5, by omega⟩, ⟨(x.val + 4) % 5, by omega⟩} := by
        have hmem_S : ∀ z : Fin 5, z ∈ S ↔ z ≠ p ∧ z ≠ q := fun z => by
          have : z ∈ Sᶜ ↔ z = p ∨ z = q := by rw [hcomp_eq]; simp
          rw [Finset.mem_compl] at this; tauto
        have hpair_x : ∃ x : Fin 5, ∀ z : Fin 5, (z ≠ p ∧ z ≠ q) ↔
            z = ⟨(x.val + 2) % 5, by omega⟩ ∨ z = ⟨(x.val + 3) % 5, by omega⟩ ∨
            z = ⟨(x.val + 4) % 5, by omega⟩ := by
          by_cases h1 : (p.val + 1) % 5 = q.val
          · refine ⟨p, fun z => ?_⟩
            simp only [Fin.ext_iff]; omega
          · have h2 : (q.val + 1) % 5 = p.val := ((graphC5_adj_iff p q).mp hadj).resolve_left h1
            refine ⟨q, fun z => ?_⟩
            simp only [Fin.ext_iff]; omega
        obtain ⟨x, hx⟩ := hpair_x
        exact ⟨x, by ext z; rw [hmem_S, hx]; simp⟩
      obtain ⟨x, hx⟩ := hconsec
      obtain ⟨e, he⟩ := graphC5_attach_consecutive_iso_L x a b c (habc.trans hx) hnbc
      exact ⟨8, graphL, e, IsDiffFin.L, fun w hw _ => he w (by rwa [habc])⟩
    · left
      refine ⟨{p, q}, Finset.disjoint_left.mpr fun w hw hS' => ?_,
        fun u hu v hv => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact graphC5.loopless.irrefl _
          · exact hadj
          · exact fun h => hadj h.symm
          · exact graphC5.loopless.irrefl _,
        by rw [Finset.card_pair hpq, graphC5_indepNum]⟩
      have : w ∈ Sᶜ := hcomp_eq ▸ (by simpa using hw)
      exact (Finset.mem_compl.mp this) hS'
  | L =>
    intro S hS hd; left
    rw [graphL_indepNum]; exact graphL_delete_three_deg2 S (by omega) hd
  | @bridge n₁ n₂ G₁ G₂ u v hu hv h1 h2 ih1 ih2 =>
    intro S hS hdeg2
    have hprops1 := h1.delete_two_and_alpha
    have hprops2 := h2.delete_two_and_alpha
    have halpha : indepNum (bridgeFin G₁ G₂ u v) = indepNum G₁ + indepNum G₂ := by
      have heq := (IsDiffFin.bridge u v hu hv h1 h2).delete_two_and_alpha.1
      have h1e := hprops1.1; have h2e := hprops2.1; have hbe := bridgeFin_edge_card G₁ G₂ u v
      omega
    let inlE : Fin n₁ → Fin (n₁ + n₂) := fun x => finSumFinEquiv (Sum.inl x)
    let inrE : Fin n₂ → Fin (n₁ + n₂) := fun y => finSumFinEquiv (Sum.inr y)
    have hinl_inj : Function.Injective inlE := fun _ _ h => Sum.inl_injective (finSumFinEquiv.injective h)
    have hinr_inj : Function.Injective inrE := fun _ _ h => Sum.inr_injective (finSumFinEquiv.injective h)
    let S₁ : Finset (Fin n₁) := Finset.univ.filter fun x => inlE x ∈ S
    let S₂ : Finset (Fin n₂) := Finset.univ.filter fun y => inrE y ∈ S
    have huN : u ∉ S₁ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inl, ite_eq_left rfl, hu] at this; omega
    have hvN : v ∉ S₂ := fun hm => by
      have := hdeg2 _ (Finset.mem_filter.mp hm).2; rw [bridgeFin_degree_inr, ite_eq_left rfl, hv] at this; omega
    have hS1d : ∀ x ∈ S₁, G₁.degree x = 2 := fun x hx => by
      have := hdeg2 _ (Finset.mem_filter.mp hx).2
      have hne : x ≠ u := fun h => huN (h ▸ hx)
      rw [bridgeFin_degree_inl, ite_eq_right hne, add_zero] at this; exact this
    have hS2d : ∀ y ∈ S₂, G₂.degree y = 2 := fun y hy => by
      have := hdeg2 _ (Finset.mem_filter.mp hy).2
      have hne : y ≠ v := fun h => hvN (h ▸ hy)
      rw [bridgeFin_degree_inr, ite_eq_right hne, add_zero] at this; exact this
    have hScard : S₁.card + S₂.card = 3 := by
      have h1c : (S₁.image inlE).card = S₁.card := Finset.card_image_of_injective _ hinl_inj
      have h2c : (S₂.image inrE).card = S₂.card := Finset.card_image_of_injective _ hinr_inj
      rw [← hS, ← h1c, ← h2c, ← Finset.card_union_of_disjoint]
      · congr 1; ext i; rw [← finSumFinEquiv.apply_symm_apply i]
        cases finSumFinEquiv.symm i with
        | inl x =>
          change inlE x ∈ S₁.image inlE ∪ S₂.image inrE ↔ inlE x ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinl_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (h | ⟨y, _, hy⟩)
            · exact h
            · cases finSumFinEquiv.injective hy
          · intro h; exact Or.inl h
        | inr y =>
          change inrE y ∈ S₁.image inlE ∪ S₂.image inrE ↔ inrE y ∈ S
          simp only [Finset.mem_union, Finset.mem_image, S₁, S₂, Finset.mem_filter,
            Finset.mem_univ, true_and, hinr_inj.eq_iff, exists_eq_right]
          constructor
          · rintro (⟨x, _, hx⟩ | h)
            · cases finSumFinEquiv.injective hx
            · exact h
          · intro h; exact Or.inr h
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hz2
        cases finSumFinEquiv.injective hy
    have hmk : ∀ (I₁ : Finset (Fin n₁)) (I₂ : Finset (Fin n₂)),
        Disjoint I₁ S₁ → Disjoint I₂ S₂ → IsIndep G₁ I₁ → IsIndep G₂ I₂ →
        (u ∉ I₁ ∨ v ∉ I₂) → I₁.card = indepNum G₁ → I₂.card = indepNum G₂ →
        ∃ I : Finset (Fin (n₁ + n₂)), Disjoint I S ∧ IsIndep (bridgeFin G₁ G₂ u v) I ∧
          I.card = indepNum (bridgeFin G₁ G₂ u v) := by
      intro I₁ I₂ hdi1 hdi2 hi1 hi2 huv hc1 hc2
      let J : Finset (Fin (n₁ + n₂)) := (I₁.image inlE) ∪ (I₂.image inrE)
      have hd : Disjoint (I₁.image inlE) (I₂.image inrE) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
        cases finSumFinEquiv.injective hy
      refine ⟨J, Finset.disjoint_left.mpr fun z hz hS' => ?_, ?_, ?_⟩
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi1 hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.disjoint_left.mp hdi2 hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)
      · intro a ha b hb hadj
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi1 x hx y hy (by simpa [bridgeFin, inlE] using hadj)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = u ∧ y = v := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hx; exact h hy]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          obtain ⟨rfl, rfl⟩ : x = v ∧ y = u := by simpa [bridgeFin, inlE, inrE] using hadj
          rcases huv with h | h <;> [exact h hy; exact h hx]
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact hi2 x hx y hy (by simpa [bridgeFin, inrE] using hadj)
      · rw [Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ hinl_inj,
          Finset.card_image_of_injective _ hinr_inj,
          hc1, hc2, halpha]
    by_cases hc1_3 : S₁.card = 3
    · have hS2e : S₂ = ∅ := Finset.card_eq_zero.mp (by omega)
      rcases ih1 S₁ hc1_3 hS1d with ⟨I₁, hdi1, hi1, hc1⟩ | hrep1
      · left
        obtain ⟨I₂, hdi2, hi2, hc2⟩ := hprops2.2 {v} (by simp) (by simpa using hv)
        exact hmk I₁ I₂ hdi1 (by simp [hS2e]) hi1 hi2
          (Or.inr (fun h => Finset.disjoint_left.mp hdi2 h (Finset.mem_singleton_self v))) hc1 hc2
      · right
        intro a b c habc hnbc
        have haS : a ∈ S := habc ▸ by simp
        have hbS : b ∈ S := habc ▸ by simp
        have hcS : c ∈ S := habc ▸ by simp
        have hget1 : ∀ z ∈ S, ∃ x ∈ S₁, z = finSumFinEquiv (Sum.inl x) := fun z hz => by
          have hz' : finSumFinEquiv (finSumFinEquiv.symm z) ∈ S := by rwa [Equiv.apply_symm_apply]
          cases hs : finSumFinEquiv.symm z with
          | inl x =>
            rw [hs] at hz'
            exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩, by rw [← hs, Equiv.apply_symm_apply]⟩
          | inr y =>
            rw [hs] at hz'
            have : y ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩
            simp [hS2e] at this
        obtain ⟨a1, ha1, rfl⟩ := hget1 a haS
        obtain ⟨b1, hb1, rfl⟩ := hget1 b hbS
        obtain ⟨c1, hc1, rfl⟩ := hget1 c hcS
        have hS1eq : ({a1, b1, c1} : Finset (Fin n₁)) = S₁ := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← habc]; simp only [Finset.mem_insert, Finset.mem_singleton, inlE, finSumFinEquiv.injective.eq_iff, Sum.inl.injEq]
        have hnbc1 : ¬ G₁.Adj b1 c1 := fun h => hnbc (by simpa [bridgeFin] using h)
        obtain ⟨m₁, H₁, e₁, hH₁, he₁_deg⟩ := hrep1 a1 b1 c1 hS1eq hnbc1
        have hu_deg : H₁.degree (e₁ (finSumFinEquiv (Sum.inl u))) = 2 := he₁_deg u huN hu
        let u' : Fin m₁ := e₁ (finSumFinEquiv (Sum.inl u))
        let eTot : attachVFin (bridgeFin G₁ G₂ u v) (finSumFinEquiv (Sum.inl a1))
            (finSumFinEquiv (Sum.inl b1)) (finSumFinEquiv (Sum.inl c1)) ≃g
            bridgeFin H₁ G₂ u' v :=
          { toFun := fun i => finSumFinEquiv (match finSumFinEquiv.symm i with
              | Sum.inl w => match finSumFinEquiv.symm w with
                | Sum.inl x => Sum.inl (e₁ (finSumFinEquiv (Sum.inl x)))
                | Sum.inr y => Sum.inr y
              | Sum.inr p => Sum.inl (e₁ (finSumFinEquiv (Sum.inr p))))
            invFun := fun j => finSumFinEquiv (match finSumFinEquiv.symm j with
              | Sum.inl k => match finSumFinEquiv.symm (e₁.symm k) with
                | Sum.inl x => Sum.inl (finSumFinEquiv (Sum.inl x))
                | Sum.inr p => Sum.inr p
              | Sum.inr y => Sum.inl (finSumFinEquiv (Sum.inr y)))
            left_inv := fun i => by
              rw [← finSumFinEquiv.apply_symm_apply i]
              cases finSumFinEquiv.symm i with
              | inl w =>
                rw [← finSumFinEquiv.apply_symm_apply w]
                cases finSumFinEquiv.symm w <;> simp
              | inr p => simp
            right_inv := fun j => by
              rw [← finSumFinEquiv.apply_symm_apply j]
              cases finSumFinEquiv.symm j with
              | inl k =>
                simp only [Equiv.symm_apply_apply]
                cases h : finSumFinEquiv.symm (e₁.symm k) <;> simp [← h]
              | inr y => simp
            map_rel_iff' := fun {i j} => by
              have h_ll : ∀ x₁ x₂ : Fin n₁,
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inl x₁))) (e₁ (finSumFinEquiv (Sum.inl x₂))) ↔ G₁.Adj x₁ x₂ :=
                fun x₁ x₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inl x₁)) (w := finSumFinEquiv (Sum.inl x₂)))
              have h_lr : ∀ (x₁ : Fin n₁) (p₂ : Fin 3),
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inl x₁))) (e₁ (finSumFinEquiv (Sum.inr p₂))) ↔
                    (p₂ = 1 ∧ x₁ = a1) ∨ (p₂ = 2 ∧ (x₁ = b1 ∨ x₁ = c1)) :=
                fun x₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inl x₁)) (w := finSumFinEquiv (Sum.inr p₂)))
              have h_rl : ∀ (p₁ : Fin 3) (x₂ : Fin n₁),
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inr p₁))) (e₁ (finSumFinEquiv (Sum.inl x₂))) ↔
                    (p₁ = 1 ∧ x₂ = a1) ∨ (p₁ = 2 ∧ (x₂ = b1 ∨ x₂ = c1)) :=
                fun p₁ x₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inl x₂)))
              have h_rr : ∀ (p₁ p₂ : Fin 3),
                  H₁.Adj (e₁ (finSumFinEquiv (Sum.inr p₁))) (e₁ (finSumFinEquiv (Sum.inr p₂))) ↔
                    (p₁ = 0 ∧ (p₂ = 1 ∨ p₂ = 2)) ∨ (p₂ = 0 ∧ (p₁ = 1 ∨ p₁ = 2)) :=
                fun p₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                  (e₁.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inr p₂)))
              have h_ne_u : ∀ p : Fin 3, e₁ (finSumFinEquiv (Sum.inr p)) ≠ u' :=
                fun p h => by cases finSumFinEquiv.injective (e₁.injective h)
              conv_lhs => unfold bridgeFin; dsimp only
              conv_rhs => unfold attachVFin; dsimp only
              simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
              cases hi : finSumFinEquiv.symm i with
              | inl w1 => cases hj : finSumFinEquiv.symm j with
                | inl w2 =>
                  conv_rhs => unfold bridgeFin; dsimp only
                  dsimp only
                  cases hw1 : finSumFinEquiv.symm w1 with
                  | inl x1 => cases hw2 : finSumFinEquiv.symm w2 with
                    | inl x2 =>
                      dsimp only; exact h_ll x1 x2
                    | inr y2 =>
                      dsimp only
                      exact ⟨fun ⟨hx, hy⟩ => ⟨Sum.inl_injective (finSumFinEquiv.injective (e₁.injective hx)), hy⟩,
                        fun ⟨hx, hy⟩ => ⟨congrArg (fun z => e₁ (finSumFinEquiv (Sum.inl z))) hx, hy⟩⟩
                  | inr y1 => cases hw2 : finSumFinEquiv.symm w2 with
                    | inl x2 =>
                      dsimp only
                      exact ⟨fun ⟨hy, hx⟩ => ⟨hy, Sum.inl_injective (finSumFinEquiv.injective (e₁.injective hx))⟩,
                        fun ⟨hy, hx⟩ => ⟨hy, congrArg (fun z => e₁ (finSumFinEquiv (Sum.inl z))) hx⟩⟩
                    | inr y2 => exact Iff.rfl
                | inr p2 =>
                  dsimp only
                  cases hw1 : finSumFinEquiv.symm w1 with
                  | inl x1 =>
                    dsimp only
                    have hw1' : w1 = finSumFinEquiv (Sum.inl x1) := by rw [← hw1, Equiv.apply_symm_apply]
                    rw [hw1']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inl.injEq] using h_lr x1 p2
                  | inr y1 =>
                    dsimp only
                    have hw1' : w1 = finSumFinEquiv (Sum.inr y1) := by rw [← hw1, Equiv.apply_symm_apply]
                    rw [hw1']
                    exact ⟨fun h => absurd h.2 (h_ne_u p2), fun h => by
                      rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
              | inr p1 => cases hj : finSumFinEquiv.symm j with
                | inl w2 =>
                  dsimp only
                  cases hw2 : finSumFinEquiv.symm w2 with
                  | inl x2 =>
                    dsimp only
                    have hw2' : w2 = finSumFinEquiv (Sum.inl x2) := by rw [← hw2, Equiv.apply_symm_apply]
                    rw [hw2']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inl.injEq] using h_rl p1 x2
                  | inr y2 =>
                    dsimp only
                    have hw2' : w2 = finSumFinEquiv (Sum.inr y2) := by rw [← hw2, Equiv.apply_symm_apply]
                    rw [hw2']
                    exact ⟨fun h => absurd h.1 (h_ne_u p1), fun h => by
                      rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
                | inr p2 => dsimp only; exact h_rr p1 p2 }
        refine ⟨m₁ + n₂, bridgeFin H₁ G₂ u' v, eTot,
          IsDiffFin.bridge _ _ hu_deg hv hH₁ h2, fun w hwN hwdeg => ?_⟩
        cases hw : finSumFinEquiv.symm w with
        | inl x =>
          have hw_eq : w = finSumFinEquiv (Sum.inl x) := by rw [← hw, Equiv.apply_symm_apply]
          have hxN : x ∉ S₁ := fun hm => hwN (by rw [hw_eq]; exact (Finset.mem_filter.mp hm).2)
          have hxu : x ≠ u := fun h => by
            rw [hw_eq, h, bridgeFin_degree_inl, ite_eq_left rfl, hu] at hwdeg; omega
          have hxd : G₁.degree x = 2 := by
            rw [hw_eq, bridgeFin_degree_inl, ite_eq_right hxu, add_zero] at hwdeg; exact hwdeg
          have hne_eu : e₁ (finSumFinEquiv (Sum.inl x)) ≠ u' :=
            fun h => hxu (Sum.inl_injective (finSumFinEquiv.injective (e₁.injective h)))
          have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inl (e₁ (finSumFinEquiv (Sum.inl x)))) := by
            simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
          rw [he_w, bridgeFin_degree_inl, ite_eq_right hne_eu, add_zero]
          exact he₁_deg x hxN hxd
        | inr y =>
          have hw_eq : w = finSumFinEquiv (Sum.inr y) := by rw [← hw, Equiv.apply_symm_apply]
          have hyv : y ≠ v := fun h => by
            rw [hw_eq, h, bridgeFin_degree_inr, ite_eq_left rfl, hv] at hwdeg; omega
          have hyd : G₂.degree y = 2 := by
            rw [hw_eq, bridgeFin_degree_inr, ite_eq_right hyv, add_zero] at hwdeg; exact hwdeg
          have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inr y) := by
            simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
          rw [he_w, bridgeFin_degree_inr, ite_eq_right hyv, add_zero]; exact hyd
    · by_cases hc2_3 : S₂.card = 3
      · have hS1e : S₁ = ∅ := Finset.card_eq_zero.mp (by omega)
        rcases ih2 S₂ hc2_3 hS2d with ⟨I₂, hdi2, hi2, hc2⟩ | hrep2
        · left
          obtain ⟨I₁, hdi1, hi1, hc1⟩ := hprops1.2 {u} (by simp) (by simpa using hu)
          exact hmk I₁ I₂ (by simp [hS1e]) hdi2 hi1 hi2
            (Or.inl (fun h => Finset.disjoint_left.mp hdi1 h (Finset.mem_singleton_self u))) hc1 hc2
        · right
          intro a b c habc hnbc
          have haS : a ∈ S := habc ▸ by simp
          have hbS : b ∈ S := habc ▸ by simp
          have hcS : c ∈ S := habc ▸ by simp
          have hget2 : ∀ z ∈ S, ∃ y ∈ S₂, z = finSumFinEquiv (Sum.inr y) := fun z hz => by
            have hz' : finSumFinEquiv (finSumFinEquiv.symm z) ∈ S := by rwa [Equiv.apply_symm_apply]
            cases hs : finSumFinEquiv.symm z with
            | inl x =>
              rw [hs] at hz'
              have : x ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩
              simp [hS1e] at this
            | inr y =>
              rw [hs] at hz'
              exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'⟩, by rw [← hs, Equiv.apply_symm_apply]⟩
          obtain ⟨a2, ha2, rfl⟩ := hget2 a haS
          obtain ⟨b2, hb2, rfl⟩ := hget2 b hbS
          obtain ⟨c2, hc2, rfl⟩ := hget2 c hcS
          have hS2eq : ({a2, b2, c2} : Finset (Fin n₂)) = S₂ := by
            ext y; simp only [Finset.mem_insert, Finset.mem_singleton, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← habc]; simp only [Finset.mem_insert, Finset.mem_singleton, inrE, finSumFinEquiv.injective.eq_iff, Sum.inr.injEq]
          have hnbc2 : ¬ G₂.Adj b2 c2 := fun h => hnbc (by simpa [bridgeFin] using h)
          obtain ⟨m₂, H₂, e₂, hH₂, he₂_deg⟩ := hrep2 a2 b2 c2 hS2eq hnbc2
          have hv_deg : H₂.degree (e₂ (finSumFinEquiv (Sum.inl v))) = 2 := he₂_deg v hvN hv
          let v' : Fin m₂ := e₂ (finSumFinEquiv (Sum.inl v))
          let eTot : attachVFin (bridgeFin G₁ G₂ u v) (finSumFinEquiv (Sum.inr a2))
              (finSumFinEquiv (Sum.inr b2)) (finSumFinEquiv (Sum.inr c2)) ≃g
              bridgeFin G₁ H₂ u v' :=
            { toFun := fun i => finSumFinEquiv (match finSumFinEquiv.symm i with
                | Sum.inl w => match finSumFinEquiv.symm w with
                  | Sum.inl x => Sum.inl x
                  | Sum.inr y => Sum.inr (e₂ (finSumFinEquiv (Sum.inl y)))
                | Sum.inr p => Sum.inr (e₂ (finSumFinEquiv (Sum.inr p))))
              invFun := fun j => finSumFinEquiv (match finSumFinEquiv.symm j with
                | Sum.inl x => Sum.inl (finSumFinEquiv (Sum.inl x))
                | Sum.inr k => match finSumFinEquiv.symm (e₂.symm k) with
                  | Sum.inl y => Sum.inl (finSumFinEquiv (Sum.inr y))
                  | Sum.inr p => Sum.inr p)
              left_inv := fun i => by
                rw [← finSumFinEquiv.apply_symm_apply i]
                cases finSumFinEquiv.symm i with
                | inl w =>
                  rw [← finSumFinEquiv.apply_symm_apply w]
                  cases finSumFinEquiv.symm w <;> simp
                | inr p => simp
              right_inv := fun j => by
                rw [← finSumFinEquiv.apply_symm_apply j]
                cases finSumFinEquiv.symm j with
                | inl x => simp
                | inr k =>
                  simp only [Equiv.symm_apply_apply]
                  cases h : finSumFinEquiv.symm (e₂.symm k) <;> simp [← h]
              map_rel_iff' := fun {i j} => by
                have h_ll : ∀ y₁ y₂ : Fin n₂,
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inl y₁))) (e₂ (finSumFinEquiv (Sum.inl y₂))) ↔ G₂.Adj y₁ y₂ :=
                  fun y₁ y₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inl y₁)) (w := finSumFinEquiv (Sum.inl y₂)))
                have h_lr : ∀ (y₁ : Fin n₂) (p₂ : Fin 3),
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inl y₁))) (e₂ (finSumFinEquiv (Sum.inr p₂))) ↔
                      (p₂ = 1 ∧ y₁ = a2) ∨ (p₂ = 2 ∧ (y₁ = b2 ∨ y₁ = c2)) :=
                  fun y₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inl y₁)) (w := finSumFinEquiv (Sum.inr p₂)))
                have h_rl : ∀ (p₁ : Fin 3) (y₂ : Fin n₂),
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inr p₁))) (e₂ (finSumFinEquiv (Sum.inl y₂))) ↔
                      (p₁ = 1 ∧ y₂ = a2) ∨ (p₁ = 2 ∧ (y₂ = b2 ∨ y₂ = c2)) :=
                  fun p₁ y₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inl y₂)))
                have h_rr : ∀ (p₁ p₂ : Fin 3),
                    H₂.Adj (e₂ (finSumFinEquiv (Sum.inr p₁))) (e₂ (finSumFinEquiv (Sum.inr p₂))) ↔
                      (p₁ = 0 ∧ (p₂ = 1 ∨ p₂ = 2)) ∨ (p₂ = 0 ∧ (p₁ = 1 ∨ p₁ = 2)) :=
                  fun p₁ p₂ => by simpa only [attachVFin, Equiv.symm_apply_apply] using
                    (e₂.map_adj_iff (v := finSumFinEquiv (Sum.inr p₁)) (w := finSumFinEquiv (Sum.inr p₂)))
                have h_ne_v : ∀ p : Fin 3, e₂ (finSumFinEquiv (Sum.inr p)) ≠ v' :=
                  fun p h => by cases finSumFinEquiv.injective (e₂.injective h)
                conv_lhs => unfold bridgeFin; dsimp only
                conv_rhs => unfold attachVFin; dsimp only
                simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
                cases hi : finSumFinEquiv.symm i with
                | inl w1 => cases hj : finSumFinEquiv.symm j with
                  | inl w2 =>
                    conv_rhs => unfold bridgeFin; dsimp only
                    dsimp only
                    cases hw1 : finSumFinEquiv.symm w1 with
                    | inl x1 => cases hw2 : finSumFinEquiv.symm w2 with
                      | inl x2 => exact Iff.rfl
                      | inr y2 =>
                        dsimp only
                        exact ⟨fun ⟨hx, hy⟩ => ⟨hx, Sum.inl_injective (finSumFinEquiv.injective (e₂.injective hy))⟩,
                          fun ⟨hx, hy⟩ => ⟨hx, congrArg (fun z => e₂ (finSumFinEquiv (Sum.inl z))) hy⟩⟩
                    | inr y1 => cases hw2 : finSumFinEquiv.symm w2 with
                      | inl x2 =>
                        dsimp only
                        exact ⟨fun ⟨hy, hx⟩ => ⟨Sum.inl_injective (finSumFinEquiv.injective (e₂.injective hy)), hx⟩,
                          fun ⟨hy, hx⟩ => ⟨congrArg (fun z => e₂ (finSumFinEquiv (Sum.inl z))) hy, hx⟩⟩
                      | inr y2 => dsimp only; exact h_ll y1 y2
                  | inr p2 =>
                    dsimp only
                    cases hw1 : finSumFinEquiv.symm w1 with
                    | inl x1 =>
                      dsimp only
                      have hw1' : w1 = finSumFinEquiv (Sum.inl x1) := by rw [← hw1, Equiv.apply_symm_apply]
                      rw [hw1']
                      exact ⟨fun h => absurd h.2 (h_ne_v p2), fun h => by
                        rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
                    | inr y1 =>
                      dsimp only
                      have hw1' : w1 = finSumFinEquiv (Sum.inr y1) := by rw [← hw1, Equiv.apply_symm_apply]
                      rw [hw1']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inr.injEq] using h_lr y1 p2
                | inr p1 => cases hj : finSumFinEquiv.symm j with
                  | inl w2 =>
                    dsimp only
                    cases hw2 : finSumFinEquiv.symm w2 with
                    | inl x2 =>
                      dsimp only
                      have hw2' : w2 = finSumFinEquiv (Sum.inl x2) := by rw [← hw2, Equiv.apply_symm_apply]
                      rw [hw2']
                      exact ⟨fun h => absurd h.1 (h_ne_v p1), fun h => by
                        rcases h with ⟨_, he⟩ | ⟨_, he | he⟩ <;> cases finSumFinEquiv.injective he⟩
                    | inr y2 =>
                      dsimp only
                      have hw2' : w2 = finSumFinEquiv (Sum.inr y2) := by rw [← hw2, Equiv.apply_symm_apply]
                      rw [hw2']; simpa only [finSumFinEquiv.injective.eq_iff, Sum.inr.injEq] using h_rl p1 y2
                  | inr p2 => dsimp only; exact h_rr p1 p2 }
          refine ⟨n₁ + m₂, bridgeFin G₁ H₂ u v', eTot,
            IsDiffFin.bridge _ _ hu hv_deg h1 hH₂, fun w hwN hwdeg => ?_⟩
          cases hw : finSumFinEquiv.symm w with
          | inl x =>
            have hw_eq : w = finSumFinEquiv (Sum.inl x) := by rw [← hw, Equiv.apply_symm_apply]
            have hxu : x ≠ u := fun h => by
              rw [hw_eq, h, bridgeFin_degree_inl, ite_eq_left rfl, hu] at hwdeg; omega
            have hxd : G₁.degree x = 2 := by
              rw [hw_eq, bridgeFin_degree_inl, ite_eq_right hxu, add_zero] at hwdeg; exact hwdeg
            have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inl x) := by
              simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
            rw [he_w, bridgeFin_degree_inl, ite_eq_right hxu, add_zero]; exact hxd
          | inr y =>
            have hw_eq : w = finSumFinEquiv (Sum.inr y) := by rw [← hw, Equiv.apply_symm_apply]
            have hyN : y ∉ S₂ := fun hm => hwN (by rw [hw_eq]; exact (Finset.mem_filter.mp hm).2)
            have hyv : y ≠ v := fun h => by
              rw [hw_eq, h, bridgeFin_degree_inr, ite_eq_left rfl, hv] at hwdeg; omega
            have hyd : G₂.degree y = 2 := by
              rw [hw_eq, bridgeFin_degree_inr, ite_eq_right hyv, add_zero] at hwdeg; exact hwdeg
            have hne_ev : e₂ (finSumFinEquiv (Sum.inl y)) ≠ v' :=
              fun h => hyv (Sum.inl_injective (finSumFinEquiv.injective (e₂.injective h)))
            have he_w : eTot (finSumFinEquiv (Sum.inl w)) = finSumFinEquiv (Sum.inr (e₂ (finSumFinEquiv (Sum.inl y)))) := by
              simp only [eTot, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hw]
            rw [he_w, bridgeFin_degree_inr, ite_eq_right hne_ev, add_zero]
            exact he₂_deg y hyN hyd
      · left
        -- `S₁.card + S₂.card = 3` with both `≤ 2`, so one side has size `1` and the other `≤ 2`.
        by_cases h1_1 : S₁.card ≤ 1
        · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hprops1.2 (insert u S₁) ((Finset.card_insert_le _ _).trans (by omega))
            (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx <;> [exact hu; exact hS1d x hx])
          obtain ⟨I₂, hdI2, hi2, hc2⟩ := hprops2.2 S₂ (by omega) hS2d
          exact hmk I₁ I₂ (hdI1.mono_right (Finset.subset_insert _ _)) hdI2 hi1 hi2
            (Or.inl (fun h => Finset.disjoint_left.mp hdI1 h (Finset.mem_insert_self u S₁))) hc1 hc2
        · obtain ⟨I₁, hdI1, hi1, hc1⟩ := hprops1.2 S₁ (by omega) hS1d
          obtain ⟨I₂, hdI2, hi2, hc2⟩ := hprops2.2 (insert v S₂) ((Finset.card_insert_le _ _).trans (by omega))
            (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hy <;> [exact hv; exact hS2d y hy])
          exact hmk I₁ I₂ hdI1 (hdI2.mono_right (Finset.subset_insert _ _)) hi1 hi2
            (Or.inr (fun h => Finset.disjoint_left.mp hdI2 h (Finset.mem_insert_self v S₂))) hc1 hc2

/-- Number of difficult connected components of `G : SimpleGraph (Fin n)`. -/
private noncomputable def numDiffComps {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun K : G.ConnectedComponent => IsDifficult (induceFin G (compVerts G K))).card

private lemma IsDifficult.basic_props {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G) :
    0 < n ∧ G.Connected ∧ G.CliqueFree 3 ∧ (∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3) ∧
    4 * n = 7 * indepNum G + G.edgeFinset.card + 1 ∧ 4 + 2 * G.edgeFinset.card ≤ 3 * n := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  obtain ⟨hpos, hconn, htf, hdeg, hdef⟩ := hH.basic_props
  have halpha := hH.delete_two_and_alpha.1
  have hmn : n = m := by simpa using Fintype.card_congr e.toEquiv
  have : Nonempty (Fin n) := ⟨⟨0, hmn ▸ hpos⟩⟩
  refine ⟨hmn ▸ hpos, ?_, cliqueFree_three_congr e.symm htf,
    fun v => by have := hdeg (e v); rwa [degree_congr e v] at this,
    by rw [indepNum_congr e, edgeFinset_card_congr e, hmn]; exact halpha,
    by rw [edgeFinset_card_congr e, hmn]; exact hdef⟩
  refine ⟨fun i j => ?_⟩
  obtain ⟨w⟩ := hconn.preconnected (e i) (e j)
  exact ⟨w.map e.symm.toHom |>.copy (e.symm_apply_apply i) (e.symm_apply_apply j)⟩

private lemma IsDifficult.delete_two_deg2 {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G)
    (S : Finset (Fin n)) (hS : S.card ≤ 2) (hdeg2 : ∀ v ∈ S, G.degree v = 2) :
    ∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  have hS' : (S.image e).card ≤ 2 := (Finset.card_image_le).trans hS
  have hd' : ∀ w ∈ S.image e, H.degree w = 2 := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [degree_congr e v]; exact hdeg2 v hv
  obtain ⟨I, hdisj, hind, hcard⟩ := hH.delete_two_and_alpha.2 (S.image e) hS' hd'
  refine ⟨I.image e.symm, Finset.disjoint_left.mpr fun v hv hSv => ?_,
    fun u hu v hv hadj => ?_,
    (Finset.card_image_of_injective _ e.symm.injective).trans (hcard.trans (indepNum_congr e).symm)⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp hdisj hw (Finset.mem_image.mpr ⟨e.symm w, hSv, e.apply_symm_apply w⟩)
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hind u' hu' v' hv' (e.symm.map_adj_iff.mp hadj)

private lemma IsDifficult.delete_three_deg2_or_attach {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G)
    (S : Finset (Fin n)) (hS : S.card = 3) (hdeg2 : ∀ v ∈ S, G.degree v = 2) :
    (∃ I : Finset (Fin n), Disjoint I S ∧ IsIndep G I ∧ I.card = indepNum G) ∨
    ∀ (a b c : Fin n), ({a, b, c} : Finset (Fin n)) = S → ¬ G.Adj b c →
      IsDifficult (attachVFin G a b c) := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  have hS' : (S.image e).card = 3 := (Finset.card_image_of_injective S e.injective).trans hS
  have hd' : ∀ w ∈ S.image e, H.degree w = 2 := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    rw [degree_congr e v]; exact hdeg2 v hv
  rcases hH.delete_three_deg2_or_attach (S.image e) hS' hd' with ⟨I, hdisj, hind, hcard⟩ | hrep
  · left
    refine ⟨I.image e.symm, Finset.disjoint_left.mpr fun v hv hSv => ?_,
      fun u hu v hv hadj => ?_,
      (Finset.card_image_of_injective _ e.symm.injective).trans (hcard.trans (indepNum_congr e).symm)⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.disjoint_left.mp hdisj hw (Finset.mem_image.mpr ⟨e.symm w, hSv, e.apply_symm_apply w⟩)
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      exact hind u' hu' v' hv' (e.symm.map_adj_iff.mp hadj)
  · right
    intro a b c habc hnbc
    have hSeq : ({e a, e b, e c} : Finset (Fin m)) = S.image e := by
      rw [← habc]; simp [Finset.image_insert]
    have hnbc' : ¬ H.Adj (e b) (e c) := fun h => hnbc (e.map_adj_iff.mp h)
    obtain ⟨m', H', e', hH', _⟩ := hrep (e a) (e b) (e c) hSeq hnbc'
    exact ⟨m', H', hH', ⟨(attachVFin_iso_congr e a b c).trans e'⟩⟩

private lemma IsDifficult.connected_numDiffComps {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G) :
    numDiffComps G = 1 := by
  have hconn := h.basic_props.2.1
  have hcard1 : Fintype.card G.ConnectedComponent = 1 := by
    refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk ⟨0, h.basic_props.1⟩, fun K => ?_⟩
    obtain ⟨v, rfl⟩ := K.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected v _)
  have huniv : ∀ K : G.ConnectedComponent, compVerts G K = Finset.univ := fun K => by
    ext v; simp only [mem_compVerts, Finset.mem_univ, iff_true]
    exact Fintype.card_le_one_iff.mp hcard1.le _ _
  have hdiff : ∀ K : G.ConnectedComponent, IsDifficult (induceFin G (compVerts G K)) := fun K => by
    obtain ⟨m, H, hH, ⟨e⟩⟩ := h
    have hcv : compVerts G K = Finset.univ := huniv K
    let e' : induceFin G (compVerts G K) ≃g G := {
      toFun := fun i => ((compVerts G K).equivFin.symm i).1
      invFun := fun v => (compVerts G K).equivFin ⟨v, by rw [hcv]; exact Finset.mem_univ v⟩
      left_inv := fun i => by simp
      right_inv := fun v => by simp
      map_rel_iff' := fun {_ _} => Iff.rfl
    }
    exact ⟨m, H, hH, ⟨e'.trans e⟩⟩
  simp only [numDiffComps]
  rw [Finset.filter_true_of_mem (fun K _ => hdiff K), Finset.card_univ, hcard1]

/-- Global deficit bound on any subcubic graph: `4 * numDiffComps G + 2 * |E(G)| ≤ 3 * n`. -/
private lemma subcubic_deficit_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hdeg : ∀ v : Fin n, G.degree v ≤ 3) :
    4 * numDiffComps G + 2 * G.edgeFinset.card ≤ 3 * n := by
  have hsum_v : ∑ K : G.ConnectedComponent, (compVerts G K).card = n := by
    simpa using sum_compVerts_card G
  have hsum_e : ∑ K : G.ConnectedComponent, (innerEdges G (compVerts G K)).card = G.edgeFinset.card := by
    have hpart : (Finset.univ : Finset G.ConnectedComponent).biUnion (fun K => innerEdges G (compVerts G K)) =
        G.edgeFinset := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_innerEdges]
      constructor
      · rintro ⟨_, he, _⟩; exact he
      · intro he; induction e using Sym2.ind with | h u v =>
        refine ⟨G.connectedComponentMk u, he, fun w hw => ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact mem_compVerts.mpr rfl
        · exact mem_compVerts.mpr (adj_same_comp (mem_edgeFinset_adj.mp he)).symm
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
        (fun K => innerEdges G (compVerts G K)) := fun K₁ _ K₂ _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | h u _ =>
      exact Finset.disjoint_left.mp (compVerts_disjoint hne)
        ((mem_innerEdges.mp h1).2 u (Sym2.mem_mk_left _ _))
        ((mem_innerEdges.mp h2).2 u (Sym2.mem_mk_left _ _))
    rw [← hpart, Finset.card_biUnion hdisj]
  have hper : ∀ K : G.ConnectedComponent,
      (if IsDifficult (induceFin G (compVerts G K)) then 4 else 0) +
        2 * (innerEdges G (compVerts G K)).card ≤ 3 * (compVerts G K).card := fun K => by
    by_cases hD : IsDifficult (induceFin G (compVerts G K))
    · rw [ite_eq_left hD]
      have hd := hD.basic_props.2.2.2.2.2
      rwa [induceFin_edge_card] at hd
    · rw [ite_eq_right hD, zero_add]
      have hd := subset_deficit_eq G hdeg (compVerts G K)
      omega
  have htot := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hper K
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_v, hsum_e] at htot
  have hcard : ∑ K : G.ConnectedComponent, (if IsDifficult (induceFin G (compVerts G K)) then 4 else 0) =
      4 * numDiffComps G := by
    simp only [numDiffComps, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => by split_ifs <;> omega
  omega

/-- Helper: if `S` is a union of connected components of `G` (no edges leave `S`), then `G` decomposes
additively across `S` and `Sᶜ` for `card`, `edgeFinset.card`, `indepNum`, and `numDiffComps`. -/
private lemma union_comps_add {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hcut : cutEdges G S = ∅) :
    indepNum (induceFin G S) + indepNum (induceFin G Sᶜ) ≤ indepNum G ∧
    G.edgeFinset.card = (innerEdges G S).card + (innerEdges G Sᶜ).card ∧
    numDiffComps G = numDiffComps (induceFin G S) + numDiffComps (induceFin G Sᶜ) := by
  have hno_adj : ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v := fun u hu v hv hadj => by
    have : s(u, v) ∈ cutEdges G S := mem_cutEdges.mpr
      ⟨mem_edgeFinset_adj.mpr hadj, u, hu, v, Finset.mem_compl.mp hv, rfl⟩
    rw [hcut] at this; simp at this
  have halpha : indepNum (induceFin G S) + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
    obtain ⟨I₁, hI1S, hI1i, hI1c⟩ := indep_of_induceFin (G := G) S
    obtain ⟨I₂, hI2S, hI2i, hI2c⟩ := indep_of_induceFin (G := G) Sᶜ
    have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_compl.mp (hI2S h2)) (hI1S h1)
    have hind : IsIndep G (I₁ ∪ I₂) := fun u hu v hv hadj => by
      rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
      · exact hI1i u hu v hv hadj
      · exact hno_adj u (hI1S hu) v (hI2S hv) hadj
      · exact hno_adj v (hI1S hv) u (hI2S hu) hadj.symm
      · exact hI2i u hu v hv hadj
    rw [← hI1c, ← hI2c, ← Finset.card_union_of_disjoint hdisj]
    exact card_le_indepNum hind
  have hedges : G.edgeFinset.card = (innerEdges G S).card + (innerEdges G Sᶜ).card := by
    have h := edgeFinset_card_split G S; rw [hcut, Finset.card_empty, add_zero] at h; exact h
  have hcomp_lift : ∀ (A : Finset (Fin n)), (∀ u ∈ A, ∀ v ∈ Aᶜ, ¬ G.Adj u v) →
      ∀ (C : (induceFin G A).ConnectedComponent),
      ∃ K : G.ConnectedComponent,
        (compVerts G K = (compVerts (induceFin G A) C).image fun i => (A.equivFin.symm i).1) ∧
        (IsDifficult (induceFin G (compVerts G K)) ↔
         IsDifficult (induceFin (induceFin G A) (compVerts (induceFin G A) C))) := by
    intro A hno C
    obtain ⟨i₀, hi₀⟩ := C.exists_rep
    let v₀ : Fin n := (A.equivFin.symm i₀).1
    let K := G.connectedComponentMk v₀
    have hclosed : ∀ {a b : Fin n}, G.Walk a b → a ∈ A → b ∈ A := fun w ha => by
      induction w with
      | nil => exact ha
      | @cons a m _ ham _ ih =>
        exact ih (by by_contra hm; exact hno a ha m (Finset.mem_compl.mpr hm) ham)
    have hlift_walk : ∀ {a b : Fin n} (w : G.Walk a b) (ha : a ∈ A) (hb : b ∈ A),
        (induceFin G A).Reachable (A.equivFin ⟨a, ha⟩) (A.equivFin ⟨b, hb⟩) := fun w => by
      induction w with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons a m b ham p ih =>
        intro ha hb
        have hm : m ∈ A := by by_contra hm; exact hno a ha m (Finset.mem_compl.mpr hm) ham
        have hstep : (induceFin G A).Adj (A.equivFin ⟨a, ha⟩) (A.equivFin ⟨m, hm⟩) := by
          show G.Adj _ _; simpa using ham
        exact (SimpleGraph.Adj.reachable hstep).trans (ih hm hb)
    have hset : compVerts G K = (compVerts (induceFin G A) C).image fun i => (A.equivFin.symm i).1 := by
      ext v; simp only [mem_compVerts, Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hv.symm
        have hvA : v ∈ A := hclosed w (A.equivFin.symm i₀).2
        refine ⟨A.equivFin ⟨v, hvA⟩, ?_, by simp⟩
        have hr := hlift_walk w (A.equivFin.symm i₀).2 hvA
        have hr' : (induceFin G A).Reachable i₀ (A.equivFin ⟨v, hvA⟩) := by
          have : A.equivFin ⟨(A.equivFin.symm i₀).1, (A.equivFin.symm i₀).2⟩ = i₀ := by simp
          exact this ▸ hr
        exact (SimpleGraph.ConnectedComponent.sound hr').symm.trans hi₀
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hi.trans hi₀.symm)
        have hwalk : ∀ {a b : Fin A.card}, (induceFin G A).Walk a b →
            G.Reachable (A.equivFin.symm a).1 (A.equivFin.symm b).1 := fun wp => by
          induction wp with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a m _ ham _ ih => exact (SimpleGraph.Adj.reachable (show G.Adj _ _ from ham)).trans ih
        exact SimpleGraph.ConnectedComponent.sound (hwalk w)
    refine ⟨K, hset, ?_⟩
    have hkA : ∀ k : Fin (compVerts G K).card, ((compVerts G K).equivFin.symm k).1 ∈ A := fun k => by
      let y : Fin n := ((compVerts G K).equivFin.symm k).1
      have hy : y ∈ compVerts G K := ((compVerts G K).equivFin.symm k).2
      rw [hset] at hy; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      change y ∈ A; rw [← hi]; exact (A.equivFin.symm i).2
    have hkC : ∀ k : Fin (compVerts G K).card,
        A.equivFin ⟨((compVerts G K).equivFin.symm k).1, hkA k⟩ ∈ compVerts (induceFin G A) C := fun k => by
      let y : Fin n := ((compVerts G K).equivFin.symm k).1
      have hy : y ∈ compVerts G K := ((compVerts G K).equivFin.symm k).2
      rw [hset] at hy; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hy
      have : A.equivFin ⟨y, hkA k⟩ = i := by
        apply A.equivFin.symm.injective; exact Subtype.ext (by simpa using heq.symm)
      rw [this]; exact hi
    have hsub_iso : induceFin (induceFin G A) (compVerts (induceFin G A) C) ≃g
        induceFin G (compVerts G K) :=
      { toFun := fun j => (compVerts G K).equivFin
          ⟨(A.equivFin.symm ((compVerts (induceFin G A) C).equivFin.symm j).1).1,
           by rw [hset]; exact Finset.mem_image.mpr ⟨_, ((compVerts (induceFin G A) C).equivFin.symm j).2, rfl⟩⟩
        invFun := fun k => (compVerts (induceFin G A) C).equivFin
          ⟨A.equivFin ⟨((compVerts G K).equivFin.symm k).1, hkA k⟩, hkC k⟩
        left_inv := fun j => by
          apply (compVerts (induceFin G A) C).equivFin.symm.injective; apply Subtype.ext; simp
        right_inv := fun k => by
          apply (compVerts G K).equivFin.symm.injective; apply Subtype.ext; simp
        map_rel_iff' := by
          intro j1 j2; show G.Adj _ _ ↔ G.Adj _ _; simp }
    constructor
    · rintro ⟨m, H, hH, ⟨e⟩⟩; exact ⟨m, H, hH, ⟨hsub_iso.trans e⟩⟩
    · rintro ⟨m, H, hH, ⟨e⟩⟩; exact ⟨m, H, hH, ⟨hsub_iso.symm.trans e⟩⟩
  have hno' : ∀ u ∈ Sᶜ, ∀ v ∈ (Sᶜ)ᶜ, ¬ G.Adj u v := fun u hu v hv hadj =>
    hno_adj v (by simpa using hv) u hu hadj.symm
  have hnd : numDiffComps G = numDiffComps (induceFin G S) + numDiffComps (induceFin G Sᶜ) := by
    let D_tot := Finset.univ.filter fun K : G.ConnectedComponent => IsDifficult (induceFin G (compVerts G K))
    let D_S := D_tot.filter fun K => ∃ v ∈ compVerts G K, v ∈ S
    let D_C := D_tot.filter fun K => ∃ v ∈ compVerts G K, v ∈ Sᶜ
    have hdisj : Disjoint D_S D_C := Finset.disjoint_left.mpr fun K h1 h2 => by
      obtain ⟨_, v1, hv1, h1S⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, v2, hv2, h2C⟩ := Finset.mem_filter.mp h2
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact ((mem_compVerts.mp hv1).trans (mem_compVerts.mp hv2).symm)
      have hclosedS : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∈ S := fun wp ha => by
        induction wp with
        | nil => exact ha
        | @cons a m _ ham _ ih =>
          exact ih (by by_contra hm; exact hno_adj a ha m (Finset.mem_compl.mpr hm) ham)
      exact (Finset.mem_compl.mp h2C) (hclosedS w h1S)
    have hu : D_S ∪ D_C = D_tot := by
      ext K; simp only [Finset.mem_union, D_S, D_C, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; obtain ⟨v, hv⟩ := compVerts_nonempty G K
        by_cases hS : v ∈ S
        · exact Or.inl ⟨h, v, hv, hS⟩
        · exact Or.inr ⟨h, v, hv, Finset.mem_compl.mpr hS⟩
    have hDS : D_S.card = numDiffComps (induceFin G S) := by
      symm
      refine Finset.card_bij
        (fun C _ => (hcomp_lift S hno_adj C).choose)
        (fun C hC => by
          obtain ⟨hset, hiff⟩ := (hcomp_lift S hno_adj C).choose_spec
          have hD := hiff.mpr (Finset.mem_filter.mp hC).2
          obtain ⟨i, hi⟩ := compVerts_nonempty (induceFin G S) C
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩,
            (S.equivFin.symm i).1, by rw [hset]; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩, (S.equivFin.symm i).2⟩)
        (fun C₁ _ C₂ _ heq => by
          obtain ⟨hset1, _⟩ := (hcomp_lift S hno_adj C₁).choose_spec
          obtain ⟨hset2, _⟩ := (hcomp_lift S hno_adj C₂).choose_spec
          obtain ⟨i₁, hi₁⟩ := compVerts_nonempty (induceFin G S) C₁
          have hm : (S.equivFin.symm i₁).1 ∈ compVerts G (hcomp_lift S hno_adj C₂).choose := by
            rw [← heq, hset1]; exact Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩
          rw [hset2] at hm; obtain ⟨i₂, hi₂, hv⟩ := Finset.mem_image.mp hm
          have : i₁ = i₂ := S.equivFin.symm.injective (Subtype.ext hv.symm)
          subst this; exact (mem_compVerts.mp hi₁).symm.trans (mem_compVerts.mp hi₂))
        (fun K hK => by
          obtain ⟨hKD, v, hvK, hvS⟩ := Finset.mem_filter.mp hK
          let C := (induceFin G S).connectedComponentMk (S.equivFin ⟨v, hvS⟩)
          obtain ⟨hset, hiff⟩ := (hcomp_lift S hno_adj C).choose_spec
          have hv_in : v ∈ compVerts G (hcomp_lift S hno_adj C).choose := by
            rw [hset]; exact Finset.mem_image.mpr ⟨S.equivFin ⟨v, hvS⟩, mem_compVerts.mpr rfl, by simp⟩
          have heqK : (hcomp_lift S hno_adj C).choose = K :=
            (mem_compVerts.mp hv_in).symm.trans (mem_compVerts.mp hvK)
          exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mp (heqK ▸ (Finset.mem_filter.mp hKD).2)⟩, heqK⟩)
    have hDC : D_C.card = numDiffComps (induceFin G Sᶜ) := by
      symm
      refine Finset.card_bij
        (fun C _ => (hcomp_lift Sᶜ hno' C).choose)
        (fun C hC => by
          obtain ⟨hset, hiff⟩ := (hcomp_lift Sᶜ hno' C).choose_spec
          have hD := hiff.mpr (Finset.mem_filter.mp hC).2
          obtain ⟨i, hi⟩ := compVerts_nonempty (induceFin G Sᶜ) C
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩,
            (Sᶜ.equivFin.symm i).1, by rw [hset]; exact Finset.mem_image.mpr ⟨i, hi, rfl⟩, (Sᶜ.equivFin.symm i).2⟩)
        (fun C₁ _ C₂ _ heq => by
          obtain ⟨hset1, _⟩ := (hcomp_lift Sᶜ hno' C₁).choose_spec
          obtain ⟨hset2, _⟩ := (hcomp_lift Sᶜ hno' C₂).choose_spec
          obtain ⟨i₁, hi₁⟩ := compVerts_nonempty (induceFin G Sᶜ) C₁
          have hm : (Sᶜ.equivFin.symm i₁).1 ∈ compVerts G (hcomp_lift Sᶜ hno' C₂).choose := by
            rw [← heq, hset1]; exact Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩
          rw [hset2] at hm; obtain ⟨i₂, hi₂, hv⟩ := Finset.mem_image.mp hm
          have : i₁ = i₂ := Sᶜ.equivFin.symm.injective (Subtype.ext hv.symm)
          subst this; exact (mem_compVerts.mp hi₁).symm.trans (mem_compVerts.mp hi₂))
        (fun K hK => by
          obtain ⟨hKD, v, hvK, hvC⟩ := Finset.mem_filter.mp hK
          let C := (induceFin G Sᶜ).connectedComponentMk (Sᶜ.equivFin ⟨v, hvC⟩)
          obtain ⟨hset, hiff⟩ := (hcomp_lift Sᶜ hno' C).choose_spec
          have hv_in : v ∈ compVerts G (hcomp_lift Sᶜ hno' C).choose := by
            rw [hset]; exact Finset.mem_image.mpr ⟨Sᶜ.equivFin ⟨v, hvC⟩, mem_compVerts.mpr rfl, by simp⟩
          have heqK : (hcomp_lift Sᶜ hno' C).choose = K :=
            (mem_compVerts.mp hv_in).symm.trans (mem_compVerts.mp hvK)
          exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mp (heqK ▸ (Finset.mem_filter.mp hKD).2)⟩, heqK⟩)
    change D_tot.card = _
    rw [← hu, Finset.card_union_of_disjoint hdisj, hDS, hDC]
  exact ⟨halpha, hedges, hnd⟩

/-! ### Section 3b: Heckman–Thomas (2001) Induction & Staton's `5 / 14` Theorem -/

private lemma induceFin_degree_eq_sub_cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) (hv : v ∈ S) :
    (induceFin G S).degree (S.equivFin ⟨v, hv⟩) + (G.neighborFinset v ∩ Sᶜ).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hin : ((induceFin G S).neighborFinset (S.equivFin ⟨v, hv⟩)).card =
      (G.neighborFinset v ∩ S).card :=
    Finset.card_bij (fun j _ => (S.equivFin.symm j).1)
      (fun j hj => Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G v _).mpr (by
          have h := (SimpleGraph.mem_neighborFinset (induceFin G S) _ j).mp hj
          simpa [induceFin] using h),
         (S.equivFin.symm j).2⟩)
      (fun _ _ _ _ h => S.equivFin.symm.injective (Subtype.ext h))
      (fun w hw => ⟨S.equivFin ⟨w, (Finset.mem_inter.mp hw).2⟩,
        (SimpleGraph.mem_neighborFinset (induceFin G S) _ _).mpr (by
          show G.Adj _ _; simpa using (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp hw).1),
        by simp⟩)
  rw [hin]
  have hunion : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ Sᶜ) = G.neighborFinset v := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Sᶜ) :=
    Finset.disjoint_left.mpr fun w h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma induceFin_degree_eq_of_no_cut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (v : Fin n) (hv : v ∈ S) (hno : ∀ w, G.Adj v w → w ∈ S) :
    (induceFin G S).degree (S.equivFin ⟨v, hv⟩) = G.degree v := by
  have h0 : G.neighborFinset v ∩ Sᶜ = ∅ := by
    ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl,
      Finset.notMem_empty, iff_false]
    rintro ⟨hadj, hn⟩; exact hn (hno w hadj)
  have h := induceFin_degree_eq_sub_cut G S v hv
  rw [h0, Finset.card_empty, add_zero] at h; exact h

private lemma numDiffComps_eq_zero_of_deficit_lt_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v : Fin n, G.degree v ≤ 3) (hlt : 3 * n < 2 * G.edgeFinset.card + 4) :
    numDiffComps G = 0 := by
  have h := subcubic_deficit_bound G hdeg; omega

private noncomputable def compSet {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) : Finset (Fin n) :=
  (compVerts (induceFin G A) K).image fun i => (A.equivFin.symm i).1

private lemma compSet_subset {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) : compSet G A K ⊆ A := fun v hv => by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (A.equivFin.symm i).2

private lemma compSet_card {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) :
    (compSet G A K).card = (compVerts (induceFin G A) K).card :=
  Finset.card_image_of_injective _ fun _ _ h => A.equivFin.symm.injective (Subtype.ext h)

private lemma compSet_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) : (compSet G A K).Nonempty := by
  obtain ⟨i, hi⟩ := compVerts_nonempty (induceFin G A) K
  exact ⟨(A.equivFin.symm i).1, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

private lemma compSet_disjoint {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    {K₁ K₂ : (induceFin G A).ConnectedComponent} (hne : K₁ ≠ K₂) :
    Disjoint (compSet G A K₁) (compSet G A K₂) :=
  Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp h2
    have hi : i₁ = i₂ := A.equivFin.symm.injective (Subtype.ext heq.symm)
    exact Finset.disjoint_left.mp (compVerts_disjoint hne) hi₁ (hi ▸ hi₂)

private lemma compSet_no_adj_other {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) {u v : Fin n}
    (hu : u ∈ compSet G A K) (hvA : v ∈ A) (hvN : v ∉ compSet G A K) : ¬ G.Adj u v := fun hadj => by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
  let j : Fin A.card := A.equivFin ⟨v, hvA⟩
  have hstep : (induceFin G A).Adj i j := by show G.Adj _ _; simpa [j] using hadj
  have hj : j ∈ compVerts (induceFin G A) K :=
    mem_compVerts.mpr ((adj_same_comp hstep).symm.trans (mem_compVerts.mp hi))
  exact hvN (Finset.mem_image.mpr ⟨j, hj, by simp [j]⟩)

private lemma induceFin_compSet_iso {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent) :
    Nonempty (induceFin (induceFin G A) (compVerts (induceFin G A) K) ≃g
      induceFin G (compSet G A K)) := by
  let KV := compSet G A K
  let C := compVerts (induceFin G A) K
  have hKVmem : ∀ j : Fin C.card, (A.equivFin.symm (C.equivFin.symm j).1).1 ∈ KV :=
    fun j => Finset.mem_image.mpr ⟨_, (C.equivFin.symm j).2, rfl⟩
  have hkA : ∀ k : Fin KV.card, (KV.equivFin.symm k).1 ∈ A :=
    fun k => compSet_subset G A K (KV.equivFin.symm k).2
  have hkC : ∀ k : Fin KV.card, A.equivFin ⟨(KV.equivFin.symm k).1, hkA k⟩ ∈ C := fun k => by
    let y : Fin n := (KV.equivFin.symm k).1
    have hy : y ∈ KV := (KV.equivFin.symm k).2
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hy
    have hEq : A.equivFin ⟨y, hkA k⟩ = i :=
      A.equivFin.symm.injective (Subtype.ext (by simpa using heq.symm))
    rw [hEq]; exact hi
  exact ⟨{
    toFun := fun j => KV.equivFin ⟨(A.equivFin.symm (C.equivFin.symm j).1).1, hKVmem j⟩
    invFun := fun k => C.equivFin ⟨A.equivFin ⟨(KV.equivFin.symm k).1, hkA k⟩, hkC k⟩
    left_inv := fun j => by
      apply C.equivFin.symm.injective; apply Subtype.ext; simp
    right_inv := fun k => by
      apply KV.equivFin.symm.injective; apply Subtype.ext; simp
    map_rel_iff' := fun {j₁ j₂} => by
      change G.Adj (KV.equivFin.symm (KV.equivFin ⟨_, hKVmem j₁⟩)).1
          (KV.equivFin.symm (KV.equivFin ⟨_, hKVmem j₂⟩)).1 ↔
        G.Adj (A.equivFin.symm (C.equivFin.symm j₁).1).1 (A.equivFin.symm (C.equivFin.symm j₂).1).1
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  }⟩

private lemma isDifficult_compSet {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (K : (induceFin G A).ConnectedComponent)
    (hD : IsDifficult (induceFin (induceFin G A) (compVerts (induceFin G A) K))) :
    IsDifficult (induceFin G (compSet G A K)) := by
  obtain ⟨e⟩ := induceFin_compSet_iso G A K
  obtain ⟨m, H, hH, ⟨eH⟩⟩ := hD
  exact ⟨m, H, hH, ⟨e.symm.trans eH⟩⟩

private lemma diff_comp_cut_props {n : ℕ} (G : SimpleGraph (Fin n)) (hdeg : ∀ v, G.degree v ≤ 3)
    (S : Finset (Fin n)) (K : (induceFin G Sᶜ).ConnectedComponent)
    (hD : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))) :
    let KV := compSet G Sᶜ K
    IsDifficult (induceFin G KV) ∧
    (∀ u (hu : u ∈ KV), ∀ s ∈ S, G.Adj u s → (induceFin G KV).degree (KV.equivFin ⟨u, hu⟩) = 2) ∧
    (∀ u ∈ KV, (G.neighborFinset u ∩ KVᶜ).card ≤ 1 ∧ (G.neighborFinset u ∩ KVᶜ) ⊆ S) := by
  intro KV
  have hDKV : IsDifficult (induceFin G KV) := isDifficult_compSet G Sᶜ K hD
  have hdegKV := hDKV.basic_props.2.2.2.1
  have hsub : ∀ u ∈ KV, (G.neighborFinset u ∩ KVᶜ) ⊆ S := fun u hu w hw => by
    obtain ⟨hadj, hwN⟩ := Finset.mem_inter.mp hw
    by_contra hwS
    exact compSet_no_adj_other G Sᶜ K hu (Finset.mem_compl.mpr hwS) (Finset.mem_compl.mp hwN)
      ((SimpleGraph.mem_neighborFinset G u w).mp hadj)
  have hle1 : ∀ u ∈ KV, (G.neighborFinset u ∩ KVᶜ).card ≤ 1 := fun u hu => by
    have h1 := induceFin_degree_eq_sub_cut G KV u hu
    have h2 := (hdegKV (KV.equivFin ⟨u, hu⟩)).1
    have h3 := hdeg u
    omega
  refine ⟨hDKV, fun u hu s hs hadj => ?_, fun u hu => ⟨hle1 u hu, hsub u hu⟩⟩
  have hs_in : s ∈ G.neighborFinset u ∩ KVᶜ :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u s).mpr hadj,
      Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) hs⟩
  have hcard_ge : 1 ≤ (G.neighborFinset u ∩ KVᶜ).card := Finset.card_pos.mpr ⟨s, hs_in⟩
  have h1 := induceFin_degree_eq_sub_cut G KV u hu
  have h2 := (hdegKV (KV.equivFin ⟨u, hu⟩)).1
  have h3 := hdeg u
  omega

private lemma cutEdges_compSet_subset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (K : (induceFin G Sᶜ).ConnectedComponent) :
    cutEdges G (compSet G Sᶜ K) ⊆ cutEdges G S := fun e he => by
  obtain ⟨heG, u, hu, w, hwN, rfl⟩ := mem_cutEdges.mp he
  have hwS : w ∈ S := by
    by_contra h
    exact compSet_no_adj_other G Sᶜ K hu (Finset.mem_compl.mpr h) hwN (mem_edgeFinset_adj.mp heG)
  exact mem_cutEdges.mpr ⟨heG, w, hwS, u, Finset.mem_compl.mp (compSet_subset G Sᶜ K hu), Sym2.eq_swap⟩

private lemma sum_diff_comp_cuts_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card ≤ (cutEdges G S).card := by
  intro D
  have hdisj : Set.PairwiseDisjoint (D : Set _) (fun K => cutEdges G (compSet G Sᶜ K)) :=
    fun K₁ _ K₂ _ hne => by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨_, u₁, hu₁, w₁, hw₁, rfl⟩ := mem_cutEdges.mp h1
      obtain ⟨_, u₂, hu₂, w₂, hw₂, heq⟩ := mem_cutEdges.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hne) hu₁ hu₂
      · exact hw₁ (by
          by_contra h; have hu₂C := compSet_subset G Sᶜ K₂ hu₂
          exact compSet_no_adj_other G Sᶜ K₁ hu₁ hu₂C hw₁ (mem_edgeFinset_adj.mp (mem_cutEdges.mp h1).1))
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun K _ => cutEdges_compSet_subset G S K)

private lemma diff_comp_cut_ge_one_of_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (S : Finset (Fin n)) (hSne : S.Nonempty)
    (K : (induceFin G Sᶜ).ConnectedComponent) :
    1 ≤ (cutEdges G (compSet G Sᶜ K)).card := by
  obtain ⟨u, hu⟩ := compSet_nonempty G Sᶜ K
  obtain ⟨s, hs⟩ := hSne
  have hwalk : ∀ {a b : Fin n}, G.Walk a b → a ∈ compSet G Sᶜ K → b ∉ compSet G Sᶜ K →
      (cutEdges G (compSet G Sᶜ K)).Nonempty := fun wp => by
    induction wp with
    | nil => intro ha hb; exact absurd ha hb
    | @cons a m _ ham _ ih =>
      intro ha hb
      by_cases hm : m ∈ compSet G Sᶜ K
      · exact ih hm hb
      · exact ⟨s(a, m), mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ham, a, ha, m, hm, rfl⟩⟩
  obtain ⟨w⟩ := hconn.preconnected u s
  exact Finset.card_pos.mpr (hwalk w hu (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) hs))

private lemma indep_add_subset_disj {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    indepNum (induceFin G A) + indepNum (induceFin G B) ≤ indepNum G := by
  obtain ⟨I₁, hI1A, hI1i, hI1c⟩ := indep_of_induceFin (G := G) A
  obtain ⟨I₂, hI2B, hI2i, hI2c⟩ := indep_of_induceFin (G := G) B
  have hd : Disjoint I₁ I₂ := hdisj.mono hI1A hI2B
  rw [← hI1c, ← hI2c, ← Finset.card_union_of_disjoint hd]
  refine card_le_indepNum fun u hu v hv hadj => ?_
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hI1i u hu v hv hadj
  · exact hno u (hI1A hu) v (hI2B hv) hadj
  · exact hno v (hI1A hv) u (hI2B hu) hadj.symm
  · exact hI2i u hu v hv hadj

private lemma indep_add_finset_disj {n : ℕ} (G : SimpleGraph (Fin n))
    (I₀ B : Finset (Fin n)) (hdisj : Disjoint I₀ B) (hI₀ : IsIndep G I₀)
    (hno : ∀ a ∈ I₀, ∀ b ∈ B, ¬ G.Adj a b) :
    I₀.card + indepNum (induceFin G B) ≤ indepNum G := by
  obtain ⟨I₂, hI2B, hI2i, hI2c⟩ := indep_of_induceFin (G := G) B
  have hd : Disjoint I₀ I₂ := hdisj.mono_right hI2B
  rw [← hI2c, ← Finset.card_union_of_disjoint hd]
  refine card_le_indepNum fun u hu v hv hadj => ?_
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hI₀ u hu v hv hadj
  · exact hno u hu v (hI2B hv) hadj
  · exact hno v hv u (hI2B hu) hadj.symm
  · exact hI2i u hu v hv hadj

private lemma diff_set_delete_two_deg2 {n : ℕ} (G : SimpleGraph (Fin n))
    (KV T : Finset (Fin n)) (hD : IsDifficult (induceFin G KV))
    (hTKV : T ⊆ KV) (hTle : T.card ≤ 2)
    (hdeg2 : ∀ v (hv : v ∈ T), (induceFin G KV).degree (KV.equivFin ⟨v, hTKV hv⟩) = 2) :
    ∃ I ⊆ KV, Disjoint I T ∧ IsIndep G I ∧ I.card = indepNum (induceFin G KV) := by
  let T' : Finset (Fin KV.card) := T.attach.image fun x => KV.equivFin ⟨x.1, hTKV x.2⟩
  have hT'card : T'.card ≤ 2 := Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hTle)
  have hT'deg : ∀ i ∈ T', (induceFin G KV).degree i = 2 := fun i hi => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi; exact hdeg2 x.1 x.2
  obtain ⟨J, hdisj, hind, hcard⟩ := hD.delete_two_deg2 T' hT'card hT'deg
  refine ⟨J.image fun i => (KV.equivFin.symm i).1,
    fun v hv => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; exact (KV.equivFin.symm i).2,
    Finset.disjoint_left.mpr fun v hv hT => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.disjoint_left.mp hdisj hi (Finset.mem_image.mpr
        ⟨⟨(KV.equivFin.symm i).1, hT⟩, Finset.mem_attach _ _, by simp⟩),
    fun u hu v hv hadj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact hind i hi j hj hadj,
    (Finset.card_image_of_injective _ fun _ _ h => KV.equivFin.symm.injective (Subtype.ext h)).trans hcard⟩

/-- `indepNum` of `induceFin G KV` when `KV` is difficult and `G` is glued to `G₂` along one bridge. -/
private lemma ht_step_bridge {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hnotD : ¬ IsDifficult G)
    (KV : Finset (Fin n)) (hDKV : IsDifficult (induceFin G KV))
    (hcut1 : (cutEdges G KV).card = 1)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hcut1
  have he0_mem : e0 ∈ cutEdges G KV := he0_eq ▸ Finset.mem_singleton_self e0
  obtain ⟨he0G, u, huKV, w, hwN, rfl⟩ := mem_cutEdges.mp he0_mem
  have hadj_uw : G.Adj u w := mem_edgeFinset_adj.mp he0G
  have hcut_eq : ∀ a ∈ KV, ∀ b ∈ KVᶜ, G.Adj a b → a = u ∧ b = w := fun a ha b hb hadj => by
    have hm : s(a, b) ∈ cutEdges G KV := mem_cutEdges.mpr
      ⟨mem_edgeFinset_adj.mpr hadj, a, ha, b, Finset.mem_compl.mp hb, rfl⟩
    rw [he0_eq, Finset.mem_singleton] at hm
    rcases Sym2.eq_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd (h1 ▸ ha) hwN
  have hu_deg2 : (induceFin G KV).degree (KV.equivFin ⟨u, huKV⟩) = 2 := by
    have h1 := induceFin_degree_eq_sub_cut G KV u huKV
    have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨u, huKV⟩)).1
    have h3 := (hdeg u).2
    have hge : 1 ≤ (G.neighborFinset u ∩ KVᶜ).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G u w).mpr hadj_uw, Finset.mem_compl.mpr hwN⟩⟩
    omega
  have hKV_pos : 0 < KV.card := hDKV.basic_props.1
  have hcompl_lt : KVᶜ.card < n := by
    have hle : KV.card ≤ n := by simpa using Finset.card_le_univ KV
    have := Finset.card_compl KV; simp only [Fintype.card_fin] at this; omega
  have hIH := ih KVᶜ.card hcompl_lt (induceFin G KVᶜ)
    (induceFin_cliqueFree KVᶜ htf) (fun i => (induceFin_degree_le KVᶜ i).trans (hdeg _).2)
  have hlam0 : numDiffComps (induceFin G KVᶜ) = 0 := by
    by_contra hne0
    have hpos : 0 < numDiffComps (induceFin G KVᶜ) := Nat.pos_of_ne_zero hne0
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
    have hDC : IsDifficult (induceFin (induceFin G KVᶜ) (compVerts (induceFin G KVᶜ) C)) :=
      (Finset.mem_filter.mp hC).2
    have hCV_sub := compSet_subset G KVᶜ C
    have hw_in : w ∈ compSet G KVᶜ C := by
      by_contra hwNC
      obtain ⟨z, hz⟩ := compSet_nonempty G KVᶜ C
      obtain ⟨wp⟩ := hconn.preconnected z w
      have hcut_z : ∀ {a b : Fin n}, G.Walk a b → a ∈ compSet G KVᶜ C → b ∉ compSet G KVᶜ C →
          ∃ x ∈ compSet G KVᶜ C, ∃ y ∉ compSet G KVᶜ C, G.Adj x y := fun wp' => by
        induction wp' with
        | nil => intro ha hb; exact absurd ha hb
        | @cons a m _ ham _ ihw =>
          intro ha hb; by_cases hm : m ∈ compSet G KVᶜ C
          · exact ihw hm hb
          · exact ⟨a, ha, m, hm, ham⟩
      obtain ⟨x, hxC, y, hyNC, hxy⟩ := hcut_z wp hz hwNC
      by_cases hyK : y ∈ KV
      · have := hcut_eq y hyK x (hCV_sub hxC) hxy.symm; exact hwNC (this.2 ▸ hxC)
      · exact compSet_no_adj_other G KVᶜ C hxC (Finset.mem_compl.mpr hyK) hyNC hxy
    have hall : compSet G KVᶜ C = KVᶜ := by
      apply Finset.Subset.antisymm hCV_sub
      intro z hz; by_contra hzNC
      obtain ⟨wp⟩ := hconn.preconnected z w
      have hcut_z : ∀ {a b : Fin n}, G.Walk a b → a ∉ compSet G KVᶜ C → b ∈ compSet G KVᶜ C →
          ∃ x ∉ compSet G KVᶜ C, ∃ y ∈ compSet G KVᶜ C, G.Adj x y := fun wp' => by
        induction wp' with
        | nil => intro ha hb; exact absurd hb ha
        | @cons a m _ ham _ ihw =>
          intro ha hb; by_cases hm : m ∈ compSet G KVᶜ C
          · exact ⟨a, ha, m, hm, ham⟩
          · exact ihw hm hb
      obtain ⟨x, hxNC, y, hyC, hxy⟩ := hcut_z wp hzNC hw_in
      by_cases hxK : x ∈ KV
      · -- Wait: `x = u, y = w`, continue from `z` avoiding `KV`!
        clear x hxNC y hyC hxy hxK
        -- Better: walk from `z` to `u`? No, walk inside `KVᶜ` via `u` can't happen if `z` is in another component!
        have hcomp_eq : (induceFin G KVᶜ).connectedComponentMk (KVᶜ.equivFin ⟨z, hz⟩) ≠ C :=
          fun heq => hzNC (Finset.mem_image.mpr ⟨KVᶜ.equivFin ⟨z, hz⟩, mem_compVerts.mpr heq, by simp⟩)
        let Cz := (induceFin G KVᶜ).connectedComponentMk (KVᶜ.equivFin ⟨z, hz⟩)
        have hcut_cz := diff_comp_cut_ge_one_of_connected G hconn KV (Finset.nonempty_of_ne_empty
          (fun h => by simp [h] at huKV)) Cz
        obtain ⟨ec, hec⟩ := Finset.card_pos.mp hcut_cz
        obtain ⟨hecG, x', hx', y', hy'N, rfl⟩ := mem_cutEdges.mp hec
        have hx'C : x' ∈ KVᶜ := compSet_subset G KVᶜ Cz hx'
        have hy'K : y' ∈ KV := by
          by_contra h
          exact compSet_no_adj_other G KVᶜ Cz hx' (Finset.mem_compl.mpr h) hy'N (mem_edgeFinset_adj.mp hecG)
        have heqw := (hcut_eq y' hy'K x' hx'C (mem_edgeFinset_adj.mp hecG).symm).2
        have : w ∈ compSet G KVᶜ Cz := heqw ▸ hx'
        exact Finset.disjoint_left.mp (compSet_disjoint G KVᶜ hcomp_eq) this hw_in
      · exact compSet_no_adj_other G KVᶜ C hyC (Finset.mem_compl.mpr hxK) hxNC hxy.symm
    have hD2 : IsDifficult (induceFin G KVᶜ) := by
      have h1 := isDifficult_compSet G KVᶜ C hDC
      obtain ⟨m, H, hH, ⟨e⟩⟩ := h1
      let CS : Finset (Fin n) := compSet G KVᶜ C
      have hhall : CS = KVᶜ := hall
      let eCast : induceFin G KVᶜ ≃g induceFin G CS := {
        toFun := fun i => CS.equivFin ⟨(KVᶜ.equivFin.symm i).1, hhall.symm ▸ (KVᶜ.equivFin.symm i).2⟩
        invFun := fun j => KVᶜ.equivFin ⟨(CS.equivFin.symm j).1, hhall ▸ (CS.equivFin.symm j).2⟩
        left_inv := fun i => by apply KVᶜ.equivFin.symm.injective; apply Subtype.ext; simp
        right_inv := fun j => by apply CS.equivFin.symm.injective; apply Subtype.ext; simp
        map_rel_iff' := fun {_ _} => by show G.Adj _ _ ↔ G.Adj _ _; simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      }
      exact ⟨m, H, hH, ⟨eCast.trans e⟩⟩
    have hw_deg2 : (induceFin G KVᶜ).degree (KVᶜ.equivFin ⟨w, Finset.mem_compl.mpr hwN⟩) = 2 := by
      have h1 := induceFin_degree_eq_sub_cut G KVᶜ w (Finset.mem_compl.mpr hwN)
      have h2 := (hD2.basic_props.2.2.2.1 (KVᶜ.equivFin ⟨w, Finset.mem_compl.mpr hwN⟩)).1
      have h3 := (hdeg w).2
      have hge : 1 ≤ (G.neighborFinset w ∩ (KVᶜ)ᶜ).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G w u).mpr hadj_uw.symm, by simpa using huKV⟩⟩
      omega
    -- Glue `induceFin G KV` and `induceFin G KVᶜ` along `u-w` to show `IsDifficult G`!
    obtain ⟨m₁, H₁, hH₁, ⟨e₁⟩⟩ := hDKV
    obtain ⟨m₂, H₂, hH₂, ⟨e₂⟩⟩ := hD2
    let u₁ : Fin m₁ := e₁ (KV.equivFin ⟨u, huKV⟩)
    let w₂ : Fin m₂ := e₂ (KVᶜ.equivFin ⟨w, Finset.mem_compl.mpr hwN⟩)
    have hu₁d : H₁.degree u₁ = 2 := (degree_congr e₁ _).trans hu_deg2
    have hw₂d : H₂.degree w₂ = 2 := (degree_congr e₂ _).trans hw_deg2
    let eG : G ≃g bridgeFin H₁ H₂ u₁ w₂ := {
      toFun := fun x =>
        if hx : x ∈ KV then finSumFinEquiv (Sum.inl (e₁ (KV.equivFin ⟨x, hx⟩)))
        else finSumFinEquiv (Sum.inr (e₂ (KVᶜ.equivFin ⟨x, Finset.mem_compl.mpr hx⟩)))
      invFun := fun k =>
        match finSumFinEquiv.symm k with
        | Sum.inl i => (KV.equivFin.symm (e₁.symm i)).1
        | Sum.inr j => (KVᶜ.equivFin.symm (e₂.symm j)).1
      left_inv := fun x => by
        by_cases hx : x ∈ KV <;> simp [hx]
      right_inv := fun k => by
        rw [← finSumFinEquiv.apply_symm_apply k]
        cases h : finSumFinEquiv.symm k with
        | inl i =>
          have hmem : (KV.equivFin.symm (e₁.symm i)).1 ∈ KV := (KV.equivFin.symm _).2
          simp [hmem]
        | inr j =>
          have hnmem : (KVᶜ.equivFin.symm (e₂.symm j)).1 ∉ KV :=
            Finset.mem_compl.mp (KVᶜ.equivFin.symm _).2
          simp [hnmem]
      map_rel_iff' := fun {a b} => by
        conv_lhs => unfold bridgeFin; dsimp only
        by_cases ha : a ∈ KV <;> by_cases hb : b ∈ KV
        · simp only [ha, hb, dite_true, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          exact (e₁.map_adj_iff (v := KV.equivFin ⟨a, ha⟩) (w := KV.equivFin ⟨b, hb⟩)).trans (by simp [induceFin])
        · simp only [ha, hb, dite_true, dite_false, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          dsimp only [u₁, w₂]
          constructor
          · rintro ⟨h1, h2⟩
            have ha' : a = u := by
              have h := congrArg (fun k => (KV.equivFin.symm k).1) (e₁.injective h1)
              simpa using h
            have hb' : b = w := by
              have h := congrArg (fun k => (KVᶜ.equivFin.symm k).1) (e₂.injective h2)
              simpa using h
            rw [ha', hb']; exact hadj_uw
          · intro hab
            obtain ⟨rfl, rfl⟩ := hcut_eq a ha b (Finset.mem_compl.mpr hb) hab
            exact ⟨rfl, rfl⟩
        · simp only [ha, hb, dite_true, dite_false, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          dsimp only [u₁, w₂]
          constructor
          · rintro ⟨h1, h2⟩
            have ha' : a = w := by
              have h := congrArg (fun k => (KVᶜ.equivFin.symm k).1) (e₂.injective h1)
              simpa using h
            have hb' : b = u := by
              have h := congrArg (fun k => (KV.equivFin.symm k).1) (e₁.injective h2)
              simpa using h
            rw [ha', hb']; exact hadj_uw.symm
          · intro hab
            obtain ⟨rfl, rfl⟩ := hcut_eq b hb a (Finset.mem_compl.mpr ha) hab.symm
            exact ⟨rfl, rfl⟩
        · simp only [ha, hb, dite_false, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          exact (e₂.map_adj_iff (v := KVᶜ.equivFin ⟨a, Finset.mem_compl.mpr ha⟩)
            (w := KVᶜ.equivFin ⟨b, Finset.mem_compl.mpr hb⟩)).trans (by simp [induceFin])
    }
    exact hnotD ⟨m₁ + m₂, bridgeFin H₁ H₂ u₁ w₂, IsDiffFin.bridge u₁ w₂ hu₁d hw₂d hH₁ hH₂, ⟨eG⟩⟩
  obtain ⟨IK, hIKsub, hIKdisj, hIKind, hIKcard⟩ := diff_set_delete_two_deg2 G KV {u} hDKV
    (Finset.singleton_subset_iff.mpr huKV) (by simp) (fun v hv => by
      rcases Finset.mem_singleton.mp hv with rfl; exact hu_deg2)
  have halpha : indepNum (induceFin G KV) + indepNum (induceFin G KVᶜ) ≤ indepNum G := by
    rw [← hIKcard]
    exact indep_add_finset_disj G IK KVᶜ
      (Finset.disjoint_left.mpr fun v hv hC => (Finset.mem_compl.mp hC) (hIKsub hv))
      hIKind (fun a ha b hb hadj =>
        Finset.disjoint_left.mp hIKdisj ha
          (Finset.mem_singleton.mpr (hcut_eq a (hIKsub ha) b hb hadj).1))
  have hsplit := edgeFinset_card_split G KV
  rw [hcut1] at hsplit
  have hKeq := hDKV.basic_props.2.2.2.2.1
  have hKe := induceFin_edge_card G KV
  have hCe := induceFin_edge_card G KVᶜ
  have hcard_sum : KV.card + KVᶜ.card = n := by
    have hle : KV.card ≤ n := by simpa using Finset.card_le_univ KV
    have := Finset.card_compl KV; simp only [Fintype.card_fin] at this; omega
  rw [hlam0, hCe] at hIH; rw [hKe] at hKeq; omega

/-- Helper for Step 6a (`d(v)=d(u₁)=d(u₂)=2`): either `C₄`-type, `C₅`-type, or path contraction. -/
private lemma numDiffComps_le_one_of_connected {m : ℕ} {H : SimpleGraph (Fin m)}
    (hconn : H.Connected) (x : Fin m) : numDiffComps H ≤ 1 := by
  dsimp only [numDiffComps]
  have hsub : (Finset.univ.filter fun K : H.ConnectedComponent =>
      IsDifficult (induceFin H (compVerts H K))) ⊆ {H.connectedComponentMk x} :=
    fun K _ => Finset.mem_singleton.mpr (by
      obtain ⟨z, rfl⟩ := K.exists_rep
      exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected z x))
  exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))

private lemma ht_step_deg2_22 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hnotD : ¬ IsDifficult G)
    (hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card)
    (v u₁ u₂ x y : Fin n)
    (hnu1 : u₁ ≠ u₂) (hvx : v ≠ x) (hvy : v ≠ y) (hu1y : u₁ ≠ y) (hu2x : u₂ ≠ x)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hNu1 : G.neighborFinset u₁ = {v, x})
    (hNu2 : G.neighborFinset u₂ = {v, y})
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hv_u1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv_u2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  have hu1_x : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1 ▸ by simp)
  have hu2_y : G.Adj u₂ y := (SimpleGraph.mem_neighborFinset G u₂ y).mp (hNu2 ▸ by simp)
  have hv_ne_u1 : v ≠ u₁ := G.ne_of_adj hv_u1
  have hv_ne_u2 : v ≠ u₂ := G.ne_of_adj hv_u2
  have hu1_ne_x : u₁ ≠ x := G.ne_of_adj hu1_x
  have hu2_ne_y : u₂ ≠ y := G.ne_of_adj hu2_y
  have hno_u12 : ¬ G.Adj u₁ u₂ := fun h => htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv_u1, hv_u2, h, rfl⟩)
  by_cases hxy : x = y
  · subst hxy
    let S : Finset (Fin n) := {v, u₁, u₂, x}
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2, hvx]),
        Finset.card_insert_of_notMem (by simp [hnu1, hu1_ne_x]), Finset.card_pair hu2_ne_y]
    have hcut_eq : cutEdges G S = (G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z) := by
      ext e; simp only [mem_cutEdges, Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl]
      constructor
      · rintro ⟨heG, a, ha, b, hbN, rfl⟩
        have hadj := mem_edgeFinset_adj.mp heG
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha | ha
        · rw [ha] at hadj
          have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, x} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj; exact ⟨b, ⟨hadj, hbN⟩, by rw [ha]⟩
      · rintro ⟨z, ⟨hadj, hzN⟩, rfl⟩
        exact ⟨mem_edgeFinset_adj.mpr hadj, x, by simp [S], z, hzN, rfl⟩
    have hcut_card : (cutEdges G S).card = G.degree x - 2 := by
      rw [hcut_eq, Finset.card_image_of_injective _ fun a b h => by
        rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1]
      have hxS : (G.neighborFinset x ∩ S) = {u₁, u₂} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hz | hz | hz | hz⟩
          · rw [hz] at hadj
            have hx' : x ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h <;> [exact absurd h.symm hu1_ne_x; exact absurd h.symm hu2_ne_y]
          · left; exact hz
          · right; exact hz
          · rw [hz] at hadj; exact absurd hadj (G.loopless.irrefl _)
        · rintro (rfl | rfl)
          · exact ⟨hu1_x.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hu2_y.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      have hunion : (G.neighborFinset x ∩ S) ∪ (G.neighborFinset x ∩ Sᶜ) = G.neighborFinset x := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have hdisj : Disjoint (G.neighborFinset x ∩ S) (G.neighborFinset x ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, hxS, Finset.card_pair hnu1, SimpleGraph.card_neighborFinset_eq_degree] at htot; omega
    have hinner : (innerEdges G S).card = 4 := by
      have hsum := sum_degree_eq_two_inner_add_cut G S
      have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
      have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
      have hdu2 : G.degree u₂ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2, Finset.card_pair hvx]
      have hs : ∑ z ∈ S, G.degree z = 2 + 2 + 2 + G.degree x := by
        simp only [S]
        rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2, hvx]),
          Finset.sum_insert (by simp [hnu1, hu1_ne_x]),
          Finset.sum_insert (by simp [hu2_ne_y]), Finset.sum_singleton, hdv, hdu1, hdu2]; ring
      have := hdeg x; omega
    have hcompl_card : Sᶜ.card = n - 4 := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    have hsplit := edgeFinset_card_split G S
    have hlam_le : numDiffComps (induceFin G Sᶜ) ≤ (cutEdges G S).card := by
      have hsum := sum_diff_comp_cuts_le G S
      let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
        IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
      have h1 : D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
        calc D.card = ∑ _K ∈ D, 1 := by simp
          _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K _ =>
              diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ K
      exact h1.trans hsum
    have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
      (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
    have halpha : 2 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
      have h2 := indep_add_finset_disj G {u₁, u₂} Sᶜ
        (Finset.disjoint_left.mpr fun z hz hC => by
          have : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [S]
          exact (Finset.mem_compl.mp hC) this)
        (fun a ha b hb => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact G.loopless.irrefl _
          · exact hno_u12
          · exact fun h => hno_u12 h.symm
          · exact G.loopless.irrefl _)
        (fun a ha b hb hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ha | ha
          · rw [ha] at hadj
            have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hb' | hb' <;> (rw [hb'] at hb; exact (Finset.mem_compl.mp hb) (by simp [S]))
          · rw [ha] at hadj
            have hb' : b ∈ ({v, x} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hb' | hb' <;> (rw [hb'] at hb; exact (Finset.mem_compl.mp hb) (by simp [S])))
      rwa [Finset.card_pair hnu1] at h2
    rw [induceFin_edge_card] at hIH
    have hdx := hdeg x; omega
  · by_cases hadj_xy : G.Adj x y
    · -- `C₅` induced on `{v, u₁, u₂, x, y}`.
      let S : Finset (Fin n) := {v, u₁, u₂, x, y}
      have hScard : S.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2, hvx, hvy]),
          Finset.card_insert_of_notMem (by simp [hnu1, hu1_ne_x, hu1y]),
          Finset.card_insert_of_notMem (by simp [hu2x, hu2_ne_y]), Finset.card_pair hxy]
      have hx_in : (G.neighborFinset x ∩ S) = {u₁, y} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hz | hz | hz | hz | hz⟩
          · rw [hz] at hadj
            have hx' : x ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v x).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h <;> [exact absurd h.symm hu1_ne_x; exact absurd h.symm hu2x]
          · left; exact hz
          · rw [hz] at hadj
            have hx' : x ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ x).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h <;> [exact absurd h.symm hvx; exact absurd h hxy]
          · rw [hz] at hadj; exact absurd hadj (G.loopless.irrefl _)
          · right; exact hz
        · rintro (rfl | rfl)
          · exact ⟨hu1_x.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hadj_xy, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
      have hy_in : (G.neighborFinset y ∩ S) = {u₂, x} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, hz | hz | hz | hz | hz⟩
          · rw [hz] at hadj
            have hy' : y ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v y).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
            rcases hy' with h | h <;> [exact absurd h.symm hu1y; exact absurd h.symm hu2_ne_y]
          · rw [hz] at hadj
            have hy' : y ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ y).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
            rcases hy' with h | h <;> [exact absurd h.symm hvy; exact absurd h.symm hxy]
          · left; exact hz
          · right; exact hz
          · rw [hz] at hadj; exact absurd hadj (G.loopless.irrefl _)
        · rintro (rfl | rfl)
          · exact ⟨hu2_y.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hadj_xy.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      have hdeg_split : ∀ z : Fin n,
          (G.neighborFinset z ∩ S).card + (G.neighborFinset z ∩ Sᶜ).card = G.degree z := fun z => by
        have hun : (G.neighborFinset z ∩ S) ∪ (G.neighborFinset z ∩ Sᶜ) = G.neighborFinset z := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hw : w ∈ S <;> [exact Or.inl ⟨h, hw⟩; exact Or.inr ⟨h, hw⟩]
        have hd : Disjoint (G.neighborFinset z ∩ S) (G.neighborFinset z ∩ Sᶜ) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
        rw [← Finset.card_union_of_disjoint hd, hun, SimpleGraph.card_neighborFinset_eq_degree]
      have hdx : G.degree x = 2 + (G.neighborFinset x ∩ Sᶜ).card := by
        have h := hdeg_split x; rw [hx_in, Finset.card_pair hu1y] at h; omega
      have hdy : G.degree y = 2 + (G.neighborFinset y ∩ Sᶜ).card := by
        have h := hdeg_split y; rw [hy_in, Finset.card_pair hu2x] at h; omega
      have hx_out : (G.neighborFinset x ∩ Sᶜ).card ≤ 1 := by have := (hdeg x).2; omega
      have hy_out : (G.neighborFinset y ∩ Sᶜ).card ≤ 1 := by have := (hdeg y).2; omega
      have hsub_cut : cutEdges G S ⊆
          ((G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z)) ∪
          ((G.neighborFinset y ∩ Sᶜ).image fun z => s(y, z)) := fun e he => by
        obtain ⟨heG, a, ha, b, hbN, rfl⟩ := mem_cutEdges.mp he
        have hadj := mem_edgeFinset_adj.mp heG
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with ha | ha | ha | ha | ha
        · rw [ha] at hadj
          have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          have hb' : b ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
        · rw [ha] at hadj
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x b).mpr hadj, Finset.mem_compl.mpr hbN⟩, by rw [ha]⟩)
        · rw [ha] at hadj
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y b).mpr hadj, Finset.mem_compl.mpr hbN⟩, by rw [ha]⟩)
      have hcut_eq_sum : (cutEdges G S).card =
          (G.neighborFinset x ∩ Sᶜ).card + (G.neighborFinset y ∩ Sᶜ).card := by
        have hsub_eq : cutEdges G S =
            ((G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z)) ∪
            ((G.neighborFinset y ∩ Sᶜ).image fun z => s(y, z)) := by
          refine Finset.Subset.antisymm hsub_cut fun e he => ?_
          rcases Finset.mem_union.mp he with h | h <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h <;>
            obtain ⟨hadj, hzN⟩ := Finset.mem_inter.mp hz
          · exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G x z).mp hadj),
              x, by simp [S], z, Finset.mem_compl.mp hzN, rfl⟩
          · exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ((SimpleGraph.mem_neighborFinset G y z).mp hadj),
              y, by simp [S], z, Finset.mem_compl.mp hzN, rfl⟩
        have hd_img : Disjoint ((G.neighborFinset x ∩ Sᶜ).image fun z => s(x, z))
            ((G.neighborFinset y ∩ Sᶜ).image fun z => s(y, z)) :=
          Finset.disjoint_left.mpr fun e h1 h2 => by
            obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨z2, hz2, heq⟩ := Finset.mem_image.mp h2
            rcases Sym2.eq_iff.mp heq with ⟨hx1, _⟩ | ⟨hx2, _⟩
            · exact hxy hx1.symm
            · exact (Finset.mem_compl.mp (Finset.mem_inter.mp hz1).2) (hx2 ▸ by simp [S])
        rw [hsub_eq, Finset.card_union_of_disjoint hd_img,
          Finset.card_image_of_injective _ fun _ _ h => by rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact h; exact h2.trans h1],
          Finset.card_image_of_injective _ fun _ _ h => by rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact h; exact h2.trans h1]]
      have hcut_le : (cutEdges G S).card ≤ 2 := by omega
      have hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1 := by
        have hsum := sum_diff_comp_cuts_le G S
        let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
          IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
        have h2 : 2 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
          calc 2 * D.card = ∑ _K ∈ D, 2 := by simp [mul_comm]
            _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK =>
                hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
        have hle := h2.trans (hsum.trans hcut_le); dsimp only [numDiffComps, D] at *; omega
      have hinner : (innerEdges G S).card = 5 := by
        have hsum := sum_degree_eq_two_inner_add_cut G S
        have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
        have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
        have hdu2 : G.degree u₂ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2, Finset.card_pair hvy]
        have hs : ∑ z ∈ S, G.degree z = 2 + 2 + 2 + G.degree x + G.degree y := by
          simp only [S]
          rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2, hvx, hvy]),
            Finset.sum_insert (by simp [hnu1, hu1_ne_x, hu1y]),
            Finset.sum_insert (by simp [hu2x, hu2_ne_y]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton, hdv, hdu1, hdu2]; ring
        omega
      by_cases hc0 : (cutEdges G S).card = 0
      · -- `G` is `C₅` (hence difficult), contradicting `hnotD`!
        have hSu : S = Finset.univ := by
          ext z; simp only [Finset.mem_univ, iff_true]
          by_contra hzN
          obtain ⟨wp⟩ := hconn.preconnected v z
          have hstep : ∀ {a b : Fin n}, G.Walk a b → a ∈ S → b ∉ S → (cutEdges G S).Nonempty := fun wp' => by
            induction wp' with
            | nil => intro ha hb; exact absurd ha hb
            | @cons a m _ ham _ ihw =>
              intro ha hb; by_cases hm : m ∈ S
              · exact ihw hm hb
              · exact ⟨s(a, m), mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ham, a, ha, m, hm, rfl⟩⟩
          have hne := hstep wp (by simp [S]) hzN
          rw [Finset.card_eq_zero.mp hc0] at hne; exact Finset.not_nonempty_empty hne
        have hn5 : n = 5 := by rw [← Fintype.card_fin n, ← Finset.card_univ, ← hSu, hScard]
        let f : Fin 5 → Fin n := fun | 0 => v | 1 => u₁ | 2 => x | 3 => y | 4 => u₂
        have hf_mem : ∀ z : Fin n, ∃ i : Fin 5, f i = z := fun z => by
          have : z ∈ S := hSu ▸ Finset.mem_univ z
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        have hf_inj : Function.Injective f := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp only [f] at hij
          all_goals
            first
              | rfl | exact absurd hij hv_ne_u1 | exact absurd hij hvx | exact absurd hij hvy | exact absurd hij hv_ne_u2
              | exact absurd hij.symm hv_ne_u1 | exact absurd hij.symm hvx | exact absurd hij.symm hvy | exact absurd hij.symm hv_ne_u2
              | exact absurd hij hu1_ne_x | exact absurd hij hu1y | exact absurd hij hnu1
              | exact absurd hij.symm hu1_ne_x | exact absurd hij.symm hu1y | exact absurd hij.symm hnu1
              | exact absurd hij hxy | exact absurd hij hu2x | exact absurd hij.symm hxy | exact absurd hij.symm hu2x
              | exact absurd hij hu2_ne_y | exact absurd hij.symm hu2_ne_y
        let hfe : Fin 5 ≃ Fin n := Equiv.ofBijective f ⟨hf_inj, hf_mem⟩
        have hx_nb : ∀ z, G.Adj x z ↔ z = u₁ ∨ z = y := fun z => by
          have hz : z ∈ S := hSu ▸ Finset.mem_univ z
          constructor
          · intro h; have : z ∈ G.neighborFinset x ∩ S := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x z).mpr h, hz⟩
            rw [hx_in] at this; simpa using this
          · rintro (rfl | rfl)
            · exact hu1_x.symm
            · exact hadj_xy
        have hy_nb : ∀ z, G.Adj y z ↔ z = u₂ ∨ z = x := fun z => by
          have hz : z ∈ S := hSu ▸ Finset.mem_univ z
          constructor
          · intro h; have : z ∈ G.neighborFinset y ∩ S := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr h, hz⟩
            rw [hy_in] at this; simpa using this
          · rintro (rfl | rfl)
            · exact hu2_y.symm
            · exact hadj_xy.symm
        have hv_nb : ∀ z, G.Adj v z ↔ z = u₁ ∨ z = u₂ := fun z => by
          rw [← SimpleGraph.mem_neighborFinset G v z, hNv]; simp
        have hu1_nb : ∀ z, G.Adj u₁ z ↔ z = v ∨ z = x := fun z => by
          rw [← SimpleGraph.mem_neighborFinset G u₁ z, hNu1]; simp
        have hu2_nb : ∀ z, G.Adj u₂ z ↔ z = v ∨ z = y := fun z => by
          rw [← SimpleGraph.mem_neighborFinset G u₂ z, hNu2]; simp
        have hC5_nb : ∀ i j : Fin 5, graphC5.Adj i j ↔
            (i = 0 ∧ (j = 1 ∨ j = 4)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
            (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 4)) ∨
            (i = 4 ∧ (j = 3 ∨ j = 0)) := fun i j => by
          rw [graphC5_adj_iff]; fin_cases i <;> fin_cases j <;> decide
        have hno_vx : ¬ G.Adj v x := by rw [hv_nb]; rintro (h | h); exact hu1_ne_x h.symm; exact hu2x h.symm
        have hno_xv : ¬ G.Adj x v := fun h => hno_vx h.symm
        have hno_vy : ¬ G.Adj v y := by rw [hv_nb]; rintro (h | h); exact hu1y h.symm; exact hu2_ne_y h.symm
        have hno_yv : ¬ G.Adj y v := fun h => hno_vy h.symm
        have hno_u1y : ¬ G.Adj u₁ y := by rw [hu1_nb]; rintro (h | h); exact hvy h.symm; exact hxy h.symm
        have hno_yu1 : ¬ G.Adj y u₁ := fun h => hno_u1y h.symm
        have hno_u21 : ¬ G.Adj u₂ u₁ := fun h => hno_u12 h.symm
        have hno_xu2 : ¬ G.Adj x u₂ := by rw [hx_nb]; rintro (h | h); exact hnu1 h.symm; exact hu2_ne_y h
        have hno_u2x : ¬ G.Adj u₂ x := fun h => hno_xu2 h.symm
        let eC5 : graphC5 ≃g G := {
          toEquiv := hfe
          map_rel_iff' := fun {i j} => by
            have hstep : ∀ x y : Fin 5, G.Adj (f x) (f y) ↔ graphC5.Adj x y := fun x y => by
              rw [hC5_nb]
              match x, y with
              | 0, 0 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 0, 1 => exact (iff_of_true (by decide) hv_u1).symm
              | 0, 2 => exact (iff_of_false (by decide) hno_vx).symm
              | 0, 3 => exact (iff_of_false (by decide) hno_vy).symm
              | 0, 4 => exact (iff_of_true (by decide) hv_u2).symm
              | 1, 0 => exact (iff_of_true (by decide) hv_u1.symm).symm
              | 1, 1 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 1, 2 => exact (iff_of_true (by decide) hu1_x).symm
              | 1, 3 => exact (iff_of_false (by decide) hno_u1y).symm
              | 1, 4 => exact (iff_of_false (by decide) hno_u12).symm
              | 2, 0 => exact (iff_of_false (by decide) hno_xv).symm
              | 2, 1 => exact (iff_of_true (by decide) hu1_x.symm).symm
              | 2, 2 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 2, 3 => exact (iff_of_true (by decide) hadj_xy).symm
              | 2, 4 => exact (iff_of_false (by decide) hno_xu2).symm
              | 3, 0 => exact (iff_of_false (by decide) hno_yv).symm
              | 3, 1 => exact (iff_of_false (by decide) hno_yu1).symm
              | 3, 2 => exact (iff_of_true (by decide) hadj_xy.symm).symm
              | 3, 3 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
              | 3, 4 => exact (iff_of_true (by decide) hu2_y.symm).symm
              | 4, 0 => exact (iff_of_true (by decide) hv_u2.symm).symm
              | 4, 1 => exact (iff_of_false (by decide) hno_u21).symm
              | 4, 2 => exact (iff_of_false (by decide) hno_u2x).symm
              | 4, 3 => exact (iff_of_true (by decide) hu2_y).symm
              | 4, 4 => exact (iff_of_false (by decide) (G.loopless.irrefl _)).symm
            exact hstep i j
        }
        exact False.elim (hnotD ⟨5, graphC5, IsDiffFin.c5, ⟨eC5.symm⟩⟩)
      · have hcut_ge1 : 1 ≤ (cutEdges G S).card := Nat.pos_of_ne_zero hc0
        have hcompl_card : Sᶜ.card = n - 5 := by
          have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
        have hsplit := edgeFinset_card_split G S
        have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
          (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
        rw [induceFin_edge_card] at hIH
        have halpha : 2 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
          have h2 := indep_add_finset_disj G {u₁, u₂} Sᶜ
            (Finset.disjoint_left.mpr fun z hz hC => by
              have : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [S]
              exact (Finset.mem_compl.mp hC) this)
            (fun a ha b hb => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact G.loopless.irrefl _
              · exact hno_u12
              · exact fun h => hno_u12 h.symm
              · exact G.loopless.irrefl _)
            (fun a ha b hb hadj => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with haE | haE
              · rw [haE] at hadj
                have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE <;> exact (Finset.mem_compl.mp hb) (hbE ▸ by simp [S])
              · rw [haE] at hadj
                have hb' : b ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE <;> exact (Finset.mem_compl.mp hb) (hbE ▸ by simp [S]))
          rwa [Finset.card_pair hnu1] at h2
        by_cases hc1 : (cutEdges G S).card = 1
        · have hlam0 : numDiffComps (induceFin G Sᶜ) = 0 := by
            by_contra hne0
            obtain ⟨K, hK⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
            have hge := hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
            have hle := (Finset.card_le_card (cutEdges_compSet_subset G S K)).trans (le_of_eq hc1)
            omega
          omega
        · omega
    · -- Path contraction: delete `{v, u₁}` and add edge `x - u₂`!
      let S : Finset (Fin n) := {v, u₁}
      have hScard : S.card = 2 := Finset.card_pair hv_ne_u1
      have hSC : Sᶜ.card = n - 2 := by
        have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
      have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvx.symm, hu1_ne_x.symm])
      have hu2C : u₂ ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hv_ne_u2.symm, hnu1.symm])
      have hyC : y ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvy.symm, hu1y.symm])
      let x' : Fin Sᶜ.card := Sᶜ.equivFin ⟨x, hxC⟩
      let u2' : Fin Sᶜ.card := Sᶜ.equivFin ⟨u₂, hu2C⟩
      have hne_xu2 : x' ≠ u2' := fun h => hu2x (Eq.symm (by
        have := congrArg (fun i => (Sᶜ.equivFin.symm i).1) h; simpa [x', u2'] using this))
      have hno_xu2 : ¬ G.Adj x u₂ := fun h => by
        have : x ∈ ({v, y} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ x).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hvx h.symm
        · exact hxy h
      let G' : SimpleGraph (Fin Sᶜ.card) := {
        Adj := fun a b => (induceFin G Sᶜ).Adj a b ∨ (a = x' ∧ b = u2') ∨ (a = u2' ∧ b = x')
        symm := ⟨fun _ _ h => by
          rcases h with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr h.symm)
          · exact Or.inr (Or.inl h.symm)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (induceFin G Sᶜ).loopless.irrefl a h
          · exact hne_xu2 (h1.symm.trans h2)
          · exact hne_xu2 (h2.symm.trans h1)⟩
      }
      have hu2'_nb : ∀ z : Fin Sᶜ.card, (induceFin G Sᶜ).Adj u2' z → (Sᶜ.equivFin.symm z).1 = y := fun z hz => by
        have : (Sᶜ.equivFin.symm z).1 ∈ ({v, y} : Finset _) :=
          hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ _).mpr (by simpa [u2', induceFin] using hz)
        simp at this; rcases this with hv_eq | hy_eq
        · exact absurd (hv_eq ▸ (Sᶜ.equivFin.symm z).2) (by simp [S])
        · exact hy_eq
      have htf' : G'.CliqueFree 3 := by
        intro t ht
        obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp ht
        have htri_new : ∀ p q r : Fin Sᶜ.card,
            ((p = x' ∧ q = u2') ∨ (p = u2' ∧ q = x')) →
            G'.Adj p r → G'.Adj q r → False := fun p q r hpq hpr hqr => by
          have hpqr : (p = x' ∧ q = u2') ∨ (p = u2' ∧ q = x') := hpq
          rcases hpqr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hxr : (induceFin G Sᶜ).Adj x' r := by
              rcases hpr with h | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h
              · have := hqr; subst h2; exact absurd this (G'.loopless.irrefl _)
              · exact absurd h1 hne_xu2
            have hu2r : (induceFin G Sᶜ).Adj u2' r := by
              rcases hqr with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd h1 hne_xu2.symm
              · have := hpr; subst h2; exact absurd this (G'.loopless.irrefl _)
            have hry := hu2'_nb r hu2r
            exact hadj_xy (by simpa [x', induceFin, hry] using hxr)
          · have hxr : (induceFin G Sᶜ).Adj x' r := by
              rcases hqr with h | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h
              · subst h2; exact absurd hpr (G'.loopless.irrefl _)
              · exact absurd h1 hne_xu2
            have hu2r : (induceFin G Sᶜ).Adj u2' r := by
              rcases hpr with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd h1 hne_xu2.symm
              · subst h2; exact absurd hqr (G'.loopless.irrefl _)
            have hry := hu2'_nb r hu2r
            exact hadj_xy (by simpa [x', induceFin, hry] using hxr)
        rcases hab with hab | hnew | hnew
        · rcases hac with hac | hnew | hnew
          · rcases hbc with hbc | hnew | hnew
            · exact induceFin_cliqueFree Sᶜ htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
            · exact htri_new b c a (Or.inl hnew) (Or.inl hab.symm) (Or.inl hac.symm)
            · exact htri_new b c a (Or.inr hnew) (Or.inl hab.symm) (Or.inl hac.symm)
          · exact htri_new a c b (Or.inl hnew) (Or.inl hab) hbc.symm
          · exact htri_new a c b (Or.inr hnew) (Or.inl hab) hbc.symm
        · exact htri_new a b c (Or.inl hnew) hac hbc
        · exact htri_new a b c (Or.inr hnew) hac hbc
      have hdeg' : ∀ a : Fin Sᶜ.card, G'.degree a ≤ 3 := fun a => by
        by_cases hax : a = x'
        · subst hax
          have hsub : G'.neighborFinset x' ⊆ insert u2' ((induceFin G Sᶜ).neighborFinset x') := fun z hz => by
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert] at hz ⊢
            rcases hz with h | ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inr h
            · exact Or.inl rfl
            · exact absurd h1 hne_xu2
          have hdx_sub := induceFin_degree_eq_sub_cut G Sᶜ x hxC
          have hge1 : 1 ≤ (G.neighborFinset x ∩ (Sᶜ)ᶜ).card :=
            Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm, by simp [S]⟩⟩
          calc G'.degree x' = (G'.neighborFinset x').card := by rw [SimpleGraph.card_neighborFinset_eq_degree]
            _ ≤ (insert u2' ((induceFin G Sᶜ).neighborFinset x')).card := Finset.card_le_card hsub
            _ ≤ ((induceFin G Sᶜ).neighborFinset x').card + 1 := Finset.card_insert_le _ _
            _ = (induceFin G Sᶜ).degree x' + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
            _ ≤ G.degree x := by dsimp only [x']; omega
            _ ≤ 3 := (hdeg x).2
        · by_cases hau : a = u2'
          · subst hau
            have hsub : G'.neighborFinset u2' ⊆ insert x' ((induceFin G Sᶜ).neighborFinset u2') := fun z hz => by
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert] at hz ⊢
              rcases hz with h | ⟨h1, _⟩ | ⟨_, rfl⟩
              · exact Or.inr h
              · exact absurd h1 hne_xu2.symm
              · exact Or.inl rfl
            have hdu2_sub := induceFin_degree_eq_sub_cut G Sᶜ u₂ hu2C
            have hge1 : 1 ≤ (G.neighborFinset u₂ ∩ (Sᶜ)ᶜ).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G u₂ v).mpr hv_u2.symm, by simp [S]⟩⟩
            calc G'.degree u2' = (G'.neighborFinset u2').card := by rw [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ (insert x' ((induceFin G Sᶜ).neighborFinset u2')).card := Finset.card_le_card hsub
              _ ≤ ((induceFin G Sᶜ).neighborFinset u2').card + 1 := Finset.card_insert_le _ _
              _ = (induceFin G Sᶜ).degree u2' + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ G.degree u₂ := by dsimp only [u2']; omega
              _ ≤ 3 := (hdeg u₂).2
          · have heq : G'.neighborFinset a = (induceFin G Sᶜ).neighborFinset a := by
              ext z; simp only [SimpleGraph.mem_neighborFinset, G', hax, hau, false_and, or_false]
            rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, SimpleGraph.card_neighborFinset_eq_degree]
            exact (induceFin_degree_le Sᶜ a).trans (hdeg _).2
      have hconn' : G'.Connected := by
        have : Nonempty (Fin Sᶜ.card) := ⟨x'⟩
        refine ⟨fun a b => ?_⟩
        have hnb_S : ∀ s ∈ S, ∀ z ∈ Sᶜ, G.Adj s z → z = x ∨ z = u₂ := fun s hs z hz hsz => by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with hs | hs
          · rw [hs] at hsz
            have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hsz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hz1 | hz2
            · exact absurd (by rw [hz1]; simp [S]) (Finset.mem_compl.mp hz)
            · exact Or.inr hz2
          · rw [hs] at hsz
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hsz
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with hz1 | hz2
            · exact absurd (by rw [hz1]; simp [S]) (Finset.mem_compl.mp hz)
            · exact Or.inl hz2
        have hfirst_exit : ∀ {s q : Fin n} (w : G.Walk s q), s ∈ S → q ∈ Sᶜ →
            ∃ (r : Fin n) (hr : r ∈ Sᶜ) (w' : G.Walk r q), (r = x ∨ r = u₂) ∧ w'.length ≤ w.length :=
          fun w => by
            induction w with
            | nil => intro hs hq; exact absurd hs (Finset.mem_compl.mp hq)
            | @cons s t q hst rest ihf =>
              intro hs hq
              by_cases ht : t ∈ Sᶜ
              · exact ⟨t, ht, rest, hnb_S s hs t ht hst, Nat.le_succ _⟩
              · have htS : t ∈ S := by simpa using ht
                obtain ⟨r, hr, w', hreq, hle⟩ := ihf htS hq
                exact ⟨r, hr, w', hreq, hle.trans (Nat.le_succ _)⟩
        have hbr : G'.Adj x' u2' := Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hstep_walk : ∀ (l : ℕ) {p q : Fin n} (wp : G.Walk p q), wp.length ≤ l →
            (hp : p ∈ Sᶜ) → (hq : q ∈ Sᶜ) →
            G'.Reachable (Sᶜ.equivFin ⟨p, hp⟩) (Sᶜ.equivFin ⟨q, hq⟩) := by
          intro l
          induction l with
          | zero =>
            intro p q wp hlen hp hq
            cases wp with
            | nil => exact SimpleGraph.Reachable.refl _
            | cons _ _ => simp at hlen
          | succ l ihl =>
            intro p q wp hlen hp hq
            cases wp with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons p m q hpm rest =>
              have hrest_le : rest.length ≤ l := Nat.le_of_succ_le_succ hlen
              by_cases hm : m ∈ Sᶜ
              · exact (SimpleGraph.Adj.reachable (Or.inl (show G.Adj _ _ by simpa [induceFin] using hpm))).trans
                  (ihl rest hrest_le hm hq)
              · have hmS : m ∈ S := by simpa using hm
                have hp_xu := hnb_S m hmS p hp hpm.symm
                obtain ⟨r, hr, w', hr_xu, hw'_le⟩ := hfirst_exit rest hmS hq
                have hreach_pr : G'.Reachable (Sᶜ.equivFin ⟨p, hp⟩) (Sᶜ.equivFin ⟨r, hr⟩) := by
                  rcases hp_xu with hpE | hpE <;> rcases hr_xu with hrE | hrE
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = x' := by simp [x', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = x' := by simp [x', hrE]
                    rw [h1, h2]
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = x' := by simp [x', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = u2' := by simp [u2', hrE]
                    rw [h1, h2]; exact SimpleGraph.Adj.reachable hbr
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = u2' := by simp [u2', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = x' := by simp [x', hrE]
                    rw [h1, h2]; exact SimpleGraph.Adj.reachable hbr.symm
                  · have h1 : Sᶜ.equivFin ⟨p, hp⟩ = u2' := by simp [u2', hpE]
                    have h2 : Sᶜ.equivFin ⟨r, hr⟩ = u2' := by simp [u2', hrE]
                    rw [h1, h2]
                exact hreach_pr.trans (ihl w' (hw'_le.trans hrest_le) hr hq)
        obtain ⟨wp⟩ := hconn.preconnected (Sᶜ.equivFin.symm a).1 (Sᶜ.equivFin.symm b).1
        have hr := hstep_walk wp.length wp le_rfl (Sᶜ.equivFin.symm a).2 (Sᶜ.equivFin.symm b).2
        simpa using hr
      have hlam_le1 : numDiffComps G' ≤ 1 := numDiffComps_le_one_of_connected hconn' x'
      have hedges_G' : G'.edgeFinset.card = (innerEdges G Sᶜ).card + 1 := by
        have hnot_in : s(x', u2') ∉ (induceFin G Sᶜ).edgeFinset := fun hm =>
          hno_xu2 (by simpa [x', u2', induceFin] using mem_edgeFinset_adj.mp hm)
        have hset : G'.edgeFinset = insert s(x', u2') (induceFin G Sᶜ).edgeFinset := by
          ext e; simp only [Finset.mem_insert]
          induction e using Sym2.ind with | h a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, Sym2.eq_iff]
          show (induceFin G Sᶜ).Adj a b ∨ (a = x' ∧ b = u2') ∨ (a = u2' ∧ b = x') ↔
            ((a = x' ∧ b = u2') ∨ (a = u2' ∧ b = x')) ∨ (induceFin G Sᶜ).Adj a b
          exact ⟨fun h => by rcases h with h | h | h; exact Or.inr h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h),
                 fun h => by rcases h with (h | h) | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
        rw [hset, Finset.card_insert_of_notMem hnot_in, induceFin_edge_card]
      have hS_edges : (innerEdges G S).card + (cutEdges G S).card = 3 := by
        have h1 := sum_degree_eq_two_inner_add_cut G S
        have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
        have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
        have hs : ∑ z ∈ S, G.degree z = 4 := by simp [S, hv_ne_u1, hdv, hdu1]
        have hcut_in : (cutEdges G S).card = 2 := by
          have heq : cutEdges G S = {s(v, u₂), s(u₁, x)} := by
            ext e; simp only [mem_cutEdges, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨heG, a, ha, b, hbN, rfl⟩
              have hadj := mem_edgeFinset_adj.mp heG
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with haE | haE
              · rw [haE] at hadj
                have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE
                · exact absurd (by rw [hbE]; simp [S]) hbN
                · left; rw [haE, hbE]
              · rw [haE] at hadj
                have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
                rcases hb' with hbE | hbE
                · exact absurd (by rw [hbE]; simp [S]) hbN
                · right; rw [haE, hbE]
            · rintro (rfl | rfl)
              · exact ⟨mem_edgeFinset_adj.mpr hv_u2, v, by simp [S], u₂, Finset.mem_compl.mp hu2C, rfl⟩
              · exact ⟨mem_edgeFinset_adj.mpr hu1_x, u₁, by simp [S], x, Finset.mem_compl.mp hxC, rfl⟩
          rw [heq, Finset.card_pair (fun h => by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hv_ne_u1 h1
            · exact hnu1 h2.symm)]
        omega
      have hsplit := edgeFinset_card_split G S
      have halpha : indepNum G' + 1 ≤ indepNum G := by
        obtain ⟨J, hJ, hJc⟩ := exists_maxIndep G'
        let I' : Finset (Fin n) := J.image fun i => (Sᶜ.equivFin.symm i).1
        have hI'sub : I' ⊆ Sᶜ := fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (Sᶜ.equivFin.symm i).2
        have hI'ind : IsIndep G I' := fun a ha b hb hadj => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          exact hJ i hi j hj (Or.inl hadj)
        have hI'c : I'.card = indepNum G' :=
          (Finset.card_image_of_injective _ fun _ _ h => Sᶜ.equivFin.symm.injective (Subtype.ext h)).trans hJc
        by_cases hxI : x ∈ I'
        · have hu2N : u₂ ∉ I' := fun hu2I => by
            obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxI
            obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hu2I
            have hi' : i = x' := Sᶜ.equivFin.symm.injective (Subtype.ext (by simpa [x'] using hix))
            have hj' : j = u2' := Sᶜ.equivFin.symm.injective (Subtype.ext (by simpa [u2'] using hju))
            exact hJ i hi j hj (by rw [hi', hj']; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hvN : v ∉ I' := fun hm => (Finset.mem_compl.mp (hI'sub hm)) (by simp [S])
          have hcard_ins : (insert v I').card = indepNum G' + 1 := by rw [Finset.card_insert_of_notMem hvN, hI'c]
          rw [← hcard_ins]
          refine card_le_indepNum fun a ha b hb hadj => ?_
          simp only [Finset.mem_insert] at ha hb
          rcases ha with haE | ha <;> rcases hb with hbE | hb
          · rw [haE, hbE] at hadj; exact G.loopless.irrefl _ hadj
          · rw [haE] at hadj
            have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hbE | hbE
            · exact (Finset.mem_compl.mp (hI'sub hb)) (by rw [hbE]; simp [S])
            · exact hu2N (hbE ▸ hb)
          · rw [hbE] at hadj
            have ha' : a ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
            rcases ha' with haE | haE
            · exact (Finset.mem_compl.mp (hI'sub ha)) (by rw [haE]; simp [S])
            · exact hu2N (haE ▸ ha)
          · exact hI'ind a ha b hb hadj
        · have hu1N : u₁ ∉ I' := fun hm => (Finset.mem_compl.mp (hI'sub hm)) (by simp [S])
          have hcard_ins : (insert u₁ I').card = indepNum G' + 1 := by rw [Finset.card_insert_of_notMem hu1N, hI'c]
          rw [← hcard_ins]
          refine card_le_indepNum fun a ha b hb hadj => ?_
          simp only [Finset.mem_insert] at ha hb
          rcases ha with haE | ha <;> rcases hb with hbE | hb
          · rw [haE, hbE] at hadj; exact G.loopless.irrefl _ hadj
          · rw [haE] at hadj
            have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hbE | hbE
            · exact (Finset.mem_compl.mp (hI'sub hb)) (by rw [hbE]; simp [S])
            · exact hxI (hbE ▸ hb)
          · rw [hbE] at hadj
            have ha' : a ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ a).mpr hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha'
            rcases ha' with haE | haE
            · exact (Finset.mem_compl.mp (hI'sub ha)) (by rw [haE]; simp [S])
            · exact hxI (haE ▸ ha)
          · exact hI'ind a ha b hb hadj
      have hIH := ih Sᶜ.card (by omega) G' htf' (fun a => by convert hdeg' a)
      have hIH' : 4 * Sᶜ.card ≤ 7 * indepNum G' + G'.edgeFinset.card + numDiffComps G' := by
        convert hIH
      omega

/-- Helper for Step 6b (`d(v)=2, d(u₁)=2, d(u₂)=3`). -/
private noncomputable def attachVFin_iso_of_three_cut {n : ℕ} (G : SimpleGraph (Fin n))
    (KV : Finset (Fin n)) (v u₁ u₂ x y₁ y₂ : Fin n)
    (hxK : x ∈ KV) (hy1K : y₁ ∈ KV) (hy2K : y₂ ∈ KV)
    (hvN : v ∉ KV) (hu1N : u₁ ∉ KV) (hu2N : u₂ ∉ KV)
    (hcover : ∀ z : Fin n, z ∈ KV ∨ z = v ∨ z = u₁ ∨ z = u₂)
    (hv_ne_u1 : v ≠ u₁) (hv_ne_u2 : v ≠ u₂) (hnu1 : u₁ ≠ u₂)
    (hv_u1 : G.Adj v u₁) (hv_u2 : G.Adj v u₂) (hno_u12 : ¬ G.Adj u₁ u₂)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hNu1 : G.neighborFinset u₁ = {v, x})
    (hNu2 : G.neighborFinset u₂ = {v, y₁, y₂}) :
    G ≃g attachVFin (induceFin G KV)
      (KV.equivFin ⟨x, hxK⟩) (KV.equivFin ⟨y₁, hy1K⟩) (KV.equivFin ⟨y₂, hy2K⟩) where
  toFun z :=
    if hz : z ∈ KV then finSumFinEquiv (Sum.inl (KV.equivFin ⟨z, hz⟩))
    else if z = v then finSumFinEquiv (Sum.inr 0)
    else if z = u₁ then finSumFinEquiv (Sum.inr 1)
    else finSumFinEquiv (Sum.inr 2)
  invFun k :=
    match finSumFinEquiv.symm k with
    | Sum.inl i => (KV.equivFin.symm i).1
    | Sum.inr 0 => v
    | Sum.inr 1 => u₁
    | Sum.inr 2 => u₂
  left_inv z := by
    rcases hcover z with hz | rfl | rfl | rfl
    · simp [hz]
    · simp [hvN]
    · simp [hu1N, hv_ne_u1.symm]
    · simp [hu2N, hv_ne_u2.symm, hnu1.symm]
  right_inv k := by
    rw [← finSumFinEquiv.apply_symm_apply k]
    cases finSumFinEquiv.symm k with
    | inl i => simp [(KV.equivFin.symm i).2]
    | inr p => fin_cases p <;> simp [hvN, hu1N, hu2N, hv_ne_u1.symm, hv_ne_u2.symm, hnu1.symm]
  map_rel_iff' := fun {a b} => by
    have hu1_x : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1 ▸ by simp)
    have hu2_y1 : G.Adj u₂ y₁ := (SimpleGraph.mem_neighborFinset G u₂ y₁).mp (hNu2 ▸ by simp)
    have hu2_y2 : G.Adj u₂ y₂ := (SimpleGraph.mem_neighborFinset G u₂ y₂).mp (hNu2 ▸ by simp)
    have hnb_v : ∀ z ∈ KV, ¬ G.Adj z v := fun z hz h => by
      have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with hzE | hzE <;> [exact hu1N (hzE ▸ hz); exact hu2N (hzE ▸ hz)]
    have hnb_u1 : ∀ z ∈ KV, G.Adj z u₁ ↔ z = x := fun z hz =>
      ⟨fun h => by
        have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hzE | hzE <;> [exact absurd (hzE ▸ hz) hvN; exact hzE],
       fun h => h ▸ hu1_x.symm⟩
    have hnb_u2 : ∀ z ∈ KV, G.Adj z u₂ ↔ z = y₁ ∨ z = y₂ := fun z hz =>
      ⟨fun h => by
        have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr h.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with hzE | hzE | hzE <;>
          [exact absurd (hzE ▸ hz) hvN; exact Or.inl hzE; exact Or.inr hzE],
       fun h => by rcases h with h | h <;> [exact h ▸ hu2_y1.symm; exact h ▸ hu2_y2.symm]⟩
    show (attachVFin (induceFin G KV) _ _ _).Adj
        (if ha : a ∈ KV then finSumFinEquiv (Sum.inl (KV.equivFin ⟨a, ha⟩))
         else if a = v then finSumFinEquiv (Sum.inr 0)
         else if a = u₁ then finSumFinEquiv (Sum.inr 1)
         else finSumFinEquiv (Sum.inr 2))
        (if hb : b ∈ KV then finSumFinEquiv (Sum.inl (KV.equivFin ⟨b, hb⟩))
         else if b = v then finSumFinEquiv (Sum.inr 0)
         else if b = u₁ then finSumFinEquiv (Sum.inr 1)
         else finSumFinEquiv (Sum.inr 2)) ↔ G.Adj a b
    dsimp only [attachVFin]
    rcases hcover a with ha | haE | haE | haE <;> rcases hcover b with hb | hbE | hbE | hbE
    · rw [dite_eq_left ha, dite_eq_left hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      show G.Adj (KV.equivFin.symm (KV.equivFin ⟨a, ha⟩)).1
          (KV.equivFin.symm (KV.equivFin ⟨b, hb⟩)).1 ↔ G.Adj a b
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rw [hbE, dite_eq_left ha, dite_eq_right hvN, ite_eq_left rfl,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, or_self]
      exact ⟨False.elim, hnb_v a ha⟩
    · rw [hbE, dite_eq_left ha, dite_eq_right hu1N, ite_eq_right hv_ne_u1.symm, ite_eq_left rfl,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, or_false,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact (hnb_u1 a ha).symm
    · rw [hbE, dite_eq_left ha, dite_eq_right hu2N, ite_eq_right hv_ne_u2.symm, ite_eq_right hnu1.symm,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, false_or,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact (hnb_u2 a ha).symm
    · rw [haE, dite_eq_right hvN, ite_eq_left rfl, dite_eq_left hb,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, or_self]
      exact ⟨False.elim, fun h => hnb_v b hb h.symm⟩
    · rw [haE, hbE]; simp [hvN]
    · rw [haE, hbE]; simp [hvN, hu1N, hv_ne_u1.symm, hv_u1]
    · rw [haE, hbE]; simp [hvN, hu2N, hv_ne_u2.symm, hnu1.symm, hv_u2]
    · rw [haE, dite_eq_right hu1N, ite_eq_right hv_ne_u1.symm, ite_eq_left rfl, dite_eq_left hb,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, or_false,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact ⟨fun h => ((hnb_u1 b hb).mpr h).symm, fun h => (hnb_u1 b hb).mp h.symm⟩
    · rw [haE, hbE]; simp [hvN, hu1N, hv_ne_u1.symm, hv_u1.symm]
    · rw [haE, hbE]; simp [hu1N, hv_ne_u1.symm]
    · rw [haE, hbE]; simp [hu1N, hu2N, hv_ne_u1.symm, hv_ne_u2.symm, hnu1.symm, hno_u12]
    · rw [haE, dite_eq_right hu2N, ite_eq_right hv_ne_u2.symm, ite_eq_right hnu1.symm, dite_eq_left hb,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Fin.isValue, Fin.reduceEq, false_and, true_and, false_or,
        KV.equivFin.injective.eq_iff, Subtype.ext_iff]
      exact ⟨fun h => ((hnb_u2 b hb).mpr h).symm, fun h => (hnb_u2 b hb).mp h.symm⟩
    · rw [haE, hbE]; simp [hvN, hu2N, hv_ne_u2.symm, hnu1.symm, hv_u2.symm]
    · rw [haE, hbE]; simp [hu1N, hu2N, hv_ne_u1.symm, hv_ne_u2.symm, hnu1.symm, show ¬ G.Adj u₂ u₁ from fun h => hno_u12 h.symm]
    · rw [haE, hbE]; simp [hu2N, hv_ne_u2.symm, hnu1.symm]

private lemma ht_deg2_23_g2_case {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (v u₁ u₂ x y₁ y₂ : Fin n) (S : Finset (Fin n)) (hS : S = {v, u₁, u₂}) (hScard : S.card = 3)
    (_hv_ne_u1 : v ≠ u₁) (hv_ne_u2 : v ≠ u₂) (hnu1 : u₁ ≠ u₂)
    (hv_u1 : G.Adj v u₁) (hv_u2 : G.Adj v u₂) (hno_u12 : ¬ G.Adj u₁ u₂)
    (K : (induceFin G Sᶜ).ConnectedComponent)
    (hDKV : IsDifficult (induceFin G (compSet G Sᶜ K)))
    (hcut2 : (cutEdges G (compSet G Sᶜ K)).card = 2)
    (hK_deg2 : ∀ w (hw : w ∈ compSet G Sᶜ K), w = x ∨ w = y₁ ∨ w = y₂ →
      (induceFin G (compSet G Sᶜ K)).degree ((compSet G Sᶜ K).equivFin ⟨w, hw⟩) = 2)
    (hlam_R_zero : ∀ (u_keep u_del w_out : Fin n) (R : Finset (Fin n)),
      R = (Sᶜ \ compSet G Sᶜ K) ∪ {u_keep} → u_keep ∈ S → u_del ∈ S → u_keep ≠ u_del →
      (∀ z ∈ R, z ≠ u_keep → G.Adj u_keep z → z = w_out) →
      w_out ∈ Sᶜ \ compSet G Sᶜ K →
      (∀ z ∈ Sᶜ \ compSet G Sᶜ K, ∀ s ∈ S, G.Adj z s → s = u_keep ∧ z = w_out) →
      numDiffComps (induceFin G R) = 0)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H)
    (u_ind u_keep w_out : Fin n) (T_K : Finset (Fin n))
    (huI : u_ind ∈ S) (huK : u_keep ∈ S) (hne_IK : u_ind ≠ u_keep)
    (huIv : u_ind ≠ v) (huKv : u_keep ≠ v)
    (hTKsub : T_K ⊆ compSet G Sᶜ K) (hTKcard : T_K.card ≤ 2)
    (hTKm : ∀ t ∈ T_K, t = x ∨ t = y₁ ∨ t = y₂)
    (hN_IK : ∀ z ∈ compSet G Sᶜ K, G.Adj u_ind z → z ∈ T_K)
    (hno_I : ∀ z ∈ Sᶜ \ compSet G Sᶜ K, ¬ G.Adj u_ind z)
    (hno_K : ∀ z ∈ Sᶜ \ compSet G Sᶜ K, z ≠ w_out → ¬ G.Adj u_keep z)
    (hw_in : w_out ∈ Sᶜ \ compSet G Sᶜ K)
    (hcutR : ∀ z ∈ Sᶜ \ compSet G Sᶜ K, ∀ s ∈ S, G.Adj z s → s = u_keep ∧ z = w_out)
    (hN_keep : ∀ z ∈ compSet G Sᶜ K, G.Adj u_keep z → z ∈ T_K) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  let KV := compSet G Sᶜ K
  let R : Finset (Fin n) := (Sᶜ \ KV) ∪ {u_keep}
  have hlamR := hlam_R_zero u_keep u_ind w_out R rfl huK huI hne_IK.symm
    (fun z hz hne hadj => by
      have hz' : z ∈ Sᶜ \ KV := by
        rcases Finset.mem_union.mp hz with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.mp h) hne
      by_contra hne_w; exact hno_K z hz' hne_w hadj)
    hw_in hcutR
  have hRcard_lt : R.card < n := by
    have : v ∉ R := fun hm => by
      rcases Finset.mem_union.mp hm with h | h
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (hS ▸ by simp)
      · exact huKv (Finset.mem_singleton.mp h).symm
    have hsub_e : R ⊆ Finset.univ.erase v := fun z hz => Finset.mem_erase.mpr ⟨fun h => this (h ▸ hz), Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub_e).trans_lt (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; have := (hdeg v).1; omega)
  have hIH_R := ih R.card hRcard_lt (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (hdeg _).2)
  rw [hlamR, induceFin_edge_card] at hIH_R
  obtain ⟨IK, hIKsub, hIKdisj, hIKind, hIKcard⟩ := diff_set_delete_two_deg2 G KV T_K hDKV hTKsub hTKcard
    (fun t ht => hK_deg2 t (hTKsub ht) (hTKm t ht))
  obtain ⟨IR, hIRsub, hIRind, hIRcard⟩ := indep_of_induceFin (G := G) R
  have hdisj_KR : Disjoint IK IR := Finset.disjoint_left.mpr fun z h1 h2 => by
    have hzK := hIKsub h1; have hzR := hIRsub h2
    rcases Finset.mem_union.mp hzR with h | h
    · exact (Finset.mem_sdiff.mp h).2 hzK
    · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K hzK)) ((Finset.mem_singleton.mp h) ▸ huK)
  have huI_not : u_ind ∉ IK ∪ IR := fun hm => by
    rcases Finset.mem_union.mp hm with h | h
    · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (hIKsub h))) huI
    · rcases Finset.mem_union.mp (hIRsub h) with h' | h'
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) huI
      · exact hne_IK (Finset.mem_singleton.mp h')
  have hI_ind : IsIndep G (insert u_ind (IK ∪ IR)) := fun a ha b hb hadj => by
    have hno_edge_IK : ∀ z ∈ IK, ¬ G.Adj u_ind z := fun z hz h =>
      Finset.disjoint_left.mp hIKdisj hz (hN_IK z (hIKsub hz) h)
    have hno_edge_IR : ∀ z ∈ IR, ¬ G.Adj u_ind z := fun z hz h => by
      have hzR := hIRsub hz
      rcases Finset.mem_union.mp hzR with h' | h'
      · exact hno_I z h' h
      · rw [Finset.mem_singleton.mp h'] at h
        have : (u_ind = u₁ ∧ u_keep = u₂) ∨ (u_ind = u₂ ∧ u_keep = u₁) := by
          have h1 : u_ind ∈ S := huI; have h2 : u_keep ∈ S := huK
          rw [hS] at h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 | h1
          · exact absurd h1 huIv
          · rcases h2 with h2 | h2 | h2
            · exact absurd h2 huKv
            · exact absurd (h1.trans h2.symm) hne_IK
            · exact Or.inl ⟨h1, h2⟩
          · rcases h2 with h2 | h2 | h2
            · exact absurd h2 huKv
            · exact Or.inr ⟨h1, h2⟩
            · exact absurd (h1.trans h2.symm) hne_IK
        rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at h; exact hno_u12 h
        · rw [h1, h2] at h; exact hno_u12 h.symm
    have hno_KR : ∀ x1 ∈ IK, ∀ x2 ∈ IR, ¬ G.Adj x1 x2 := fun x1 hx1 x2 hx2 h => by
      have hx2R := hIRsub hx2
      rcases Finset.mem_union.mp hx2R with h' | h'
      · exact compSet_no_adj_other G Sᶜ K (hIKsub hx1) (Finset.mem_sdiff.mp h').1 (Finset.mem_sdiff.mp h').2 h
      · rw [Finset.mem_singleton.mp h'] at h
        exact Finset.disjoint_left.mp hIKdisj hx1 (hN_keep x1 (hIKsub hx1) h.symm)
    simp only [Finset.mem_insert] at ha hb
    rcases ha with haE | ha <;> rcases hb with hbE | hb
    · rw [haE, hbE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [haE] at hadj
      rcases Finset.mem_union.mp hb with hb | hb
      · exact hno_edge_IK b hb hadj
      · exact hno_edge_IR b hb hadj
    · rw [hbE] at hadj
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hno_edge_IK a ha hadj.symm
      · exact hno_edge_IR a ha hadj.symm
    · rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · exact hIKind a ha b hb hadj
      · exact hno_KR a ha b hb hadj
      · exact hno_KR b hb a ha hadj.symm
      · exact hIRind a ha b hb hadj
  have halpha : 1 + indepNum (induceFin G KV) + indepNum (induceFin G R) ≤ indepNum G := by
    have hc : (insert u_ind (IK ∪ IR)).card = 1 + indepNum (induceFin G KV) + indepNum (induceFin G R) := by
      rw [Finset.card_insert_of_notMem huI_not, Finset.card_union_of_disjoint hdisj_KR, hIKcard, hIRcard]; omega
    rw [← hc]; exact card_le_indepNum hI_ind
  have hn_eq : KV.card + R.card + 2 = n := by
    have hdisj_RS : Disjoint (Sᶜ \ KV) {u_keep} := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_sdiff.mp h1).1) ((Finset.mem_singleton.mp h2) ▸ huK)
    have hRc : R.card = (Sᶜ \ KV).card + 1 := by
      show ((Sᶜ \ KV) ∪ {u_keep}).card = _; rw [Finset.card_union_of_disjoint hdisj_RS, Finset.card_singleton]
    have hsplit_c : KV.card + (Sᶜ \ KV).card = Sᶜ.card := by
      have h := Finset.card_sdiff_add_card_eq_card (compSet_subset G Sᶜ K)
      change (Sᶜ \ KV).card + KV.card = Sᶜ.card at h; omega
    have hSC : Sᶜ.card + 3 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 4 ≤ G.edgeFinset.card := by
    have hd_KR : Disjoint (innerEdges G KV) (innerEdges G R) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      have haK := (mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)
      have haR := (mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _)
      rcases Finset.mem_union.mp haR with h | h
      · exact (Finset.mem_sdiff.mp h).2 haK
      · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) ((Finset.mem_singleton.mp h) ▸ huK)
    have hd_KC : Disjoint (innerEdges G KV ∪ innerEdges G R) (cutEdges G KV) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
        rcases Finset.mem_union.mp h1 with h | h
        · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
        · have haR := (mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _)
          rcases Finset.mem_union.mp haR with hr | hr
          · exact (Finset.mem_sdiff.mp hr).2 haK
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) ((Finset.mem_singleton.mp hr) ▸ huK)
    have hVsub : ({s(v, u₁), s(v, u₂)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> [exact mem_edgeFinset_adj.mpr hv_u1; exact mem_edgeFinset_adj.mpr hv_u2]
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV) {s(v, u₁), s(v, u₂)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h | h
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
          · have hvR := (mem_innerEdges.mp h).2 v hv_in
            rcases Finset.mem_union.mp hvR with hr | hr
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hr).1) (hS ▸ by simp)
            · exact huKv (Finset.mem_singleton.mp hr).symm
        · obtain ⟨_, a, haK, b, _, heq⟩ := mem_cutEdges.mp h1
          have : v = a ∨ v = b := Sym2.mem_iff.mp (heq ▸ hv_in)
          rcases this with hvE | hvE
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (hvE ▸ haK))) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K haK)) (ha1 ▸ hS ▸ by simp)
    have hsub_all : innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV ∪ {s(v, u₁), s(v, u₂)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) hVsub
    have hne_vu : s(v, u₁) ≠ s(v, u₂) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hnu1 h2
      · exact hv_ne_u2 h1
    have hcard := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_KC,
      Finset.card_union_of_disjoint hd_KR, hcut2, Finset.card_pair hne_vu] at hcard
    omega
  have hKeq := hDKV.basic_props.2.2.2.2.1; rw [induceFin_edge_card] at hKeq
  change 4 * KV.card = 7 * indepNum (induceFin G KV) + (innerEdges G KV).card + 1 at hKeq
  have : 4 * n = 4 * KV.card + 4 * R.card + 8 := by omega
  omega

private lemma ht_step_deg2_23 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hnotD : ¬ IsDifficult G)
    (hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card)
    (v u₁ u₂ x y₁ y₂ : Fin n)
    (hnu1 : u₁ ≠ u₂) (hy12 : y₁ ≠ y₂) (hdu2 : G.degree u₂ = 3)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hNu1 : G.neighborFinset u₁ = {v, x})
    (hNu2 : G.neighborFinset u₂ = {v, y₁, y₂})
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hv_u1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv_u2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  have hu1_x : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1 ▸ by simp)
  have hu2_y1 : G.Adj u₂ y₁ := (SimpleGraph.mem_neighborFinset G u₂ y₁).mp (hNu2 ▸ by simp)
  have hu2_y2 : G.Adj u₂ y₂ := (SimpleGraph.mem_neighborFinset G u₂ y₂).mp (hNu2 ▸ by simp)
  have hv_ne_u1 := G.ne_of_adj hv_u1
  have hv_ne_u2 := G.ne_of_adj hv_u2
  have hu1_ne_x := G.ne_of_adj hu1_x
  have hu2_ne_y1 := G.ne_of_adj hu2_y1
  have hu2_ne_y2 := G.ne_of_adj hu2_y2
  have hno_u12 : ¬ G.Adj u₁ u₂ := fun h => htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv_u1, hv_u2, h, rfl⟩)
  have hno_y12 : ¬ G.Adj y₁ y₂ := fun h => htf {u₂, y₁, y₂} (SimpleGraph.is3Clique_iff.mpr ⟨u₂, y₁, y₂, hu2_y1, hu2_y2, h, rfl⟩)
  have hvx : v ≠ x := by
    intro h; subst h; have h2 : G.degree u₁ = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1]; simp
    have := (hdeg u₁).1; omega
  have hvy1 : v ≠ y₁ := by
    intro h; subst h; have h2 : G.degree u₂ ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2]
      have : ({v, v, y₂} : Finset _) = {v, y₂} := by ext z; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hvy2 : v ≠ y₂ := by
    intro h; subst h; have h2 : G.degree u₂ ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu2]
      have : ({v, y₁, v} : Finset _) = {v, y₁} := by ext z; simp; tauto
      rw [this]; exact Finset.card_le_two
    omega
  let S : Finset (Fin n) := {v, u₁, u₂}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2]), Finset.card_pair hnu1]
  have hSC : Sᶜ.card = n - 3 := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hu2_ne_x : u₂ ≠ x := fun h => hno_u12 (h ▸ hu1_x)
  have hu1_ne_y1 : u₁ ≠ y₁ := fun h => hno_u12 (h ▸ hu2_y1.symm)
  have hu1_ne_y2 : u₁ ≠ y₂ := fun h => hno_u12 (h ▸ hu2_y2.symm)
  have hSC_x : x ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvx.symm, hu1_ne_x.symm, hu2_ne_x.symm])
  have hSC_y1 : y₁ ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvy1.symm, hu1_ne_y1.symm, hu2_ne_y1.symm])
  have hSC_y2 : y₂ ∈ Sᶜ := Finset.mem_compl.mpr (by simp [S, hvy2.symm, hu1_ne_y2.symm, hu2_ne_y2.symm])
  have hcut_eq : cutEdges G S = {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} := by
    ext e; simp only [mem_cutEdges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨heG, a, ha, b, hbN, rfl⟩
      have hadj := mem_edgeFinset_adj.mp heG
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha | ha
      · rw [ha] at hadj
        have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with hb' | hb' <;> (rw [hb'] at hbN; exact absurd (by simp [S]) hbN)
      · rw [ha] at hadj
        have hb' : b ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ b).mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with hb' | hb'
        · rw [hb'] at hbN; exact absurd (by simp [S]) hbN
        · left; rw [ha, hb']
      · rw [ha] at hadj
        have hb' : b ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ b).mpr hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with hb' | hb' | hb'
        · rw [hb'] at hbN; exact absurd (by simp [S]) hbN
        · right; left; rw [ha, hb']
        · right; right; rw [ha, hb']
    · rintro (rfl | rfl | rfl)
      · exact ⟨mem_edgeFinset_adj.mpr hu1_x, u₁, by simp [S], x, Finset.mem_compl.mp hSC_x, rfl⟩
      · exact ⟨mem_edgeFinset_adj.mpr hu2_y1, u₂, by simp [S], y₁, Finset.mem_compl.mp hSC_y1, rfl⟩
      · exact ⟨mem_edgeFinset_adj.mpr hu2_y2, u₂, by simp [S], y₂, Finset.mem_compl.mp hSC_y2, rfl⟩
  have hcut_card : (cutEdges G S).card = 3 := by
    rw [hcut_eq]
    have h12 : s(u₁, x) ≠ s(u₂, y₁) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hnu1 h1; exact hu1_ne_y1 h1]
    have h13 : s(u₁, x) ≠ s(u₂, y₂) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hnu1 h1; exact hu1_ne_y2 h1]
    have h23 : s(u₂, y₁) ≠ s(u₂, y₂) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hy12 h2; exact hu2_ne_y2 h1]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hinner : (innerEdges G S).card = 2 := by
    have hsum := sum_degree_eq_two_inner_add_cut G S
    have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
    have hdu1 : G.degree u₁ = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNu1, Finset.card_pair hvx]
    have hs : ∑ z ∈ S, G.degree z = 7 := by
      change ∑ z ∈ ({v, u₁, u₂} : Finset _), G.degree z = 7
      rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2]),
        Finset.sum_insert (by simp [hnu1]), Finset.sum_singleton, hdv, hdu1, hdu2]
      norm_num
    omega
  have hsplit := edgeFinset_card_split G S
  have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
    have := indep_add_finset_disj G {v} Sᶜ
      (Finset.disjoint_left.mpr fun z hz hC => by
        rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
      (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
      (fun a ha b hb hadj => by
        rw [Finset.mem_singleton.mp ha] at hadj
        have : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
        exact (Finset.mem_compl.mp hb) (by simp [S]; simp at this; tauto))
    simpa using this
  have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
    (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
  rw [induceFin_edge_card] at hIH
  by_cases hlam0 : numDiffComps (induceFin G Sᶜ) = 0
  · rw [hlam0] at hIH; omega
  · have hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1 := by
      have hsum := sum_diff_comp_cuts_le G S
      let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
        IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
      have h2 : 2 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
        calc 2 * D.card = ∑ _K ∈ D, 2 := by simp [mul_comm]
          _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK =>
              hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
      have := h2.trans (hsum.trans (le_of_eq hcut_card))
      dsimp only [numDiffComps, D] at *; omega
    have hlam1 : numDiffComps (induceFin G Sᶜ) = 1 := by omega
    obtain ⟨K, hK⟩ := Finset.card_pos.mp (show 0 < numDiffComps (induceFin G Sᶜ) by omega)
    have hDK : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K)) :=
      (Finset.mem_filter.mp hK).2
    let KV := compSet G Sᶜ K
    have hDKV : IsDifficult (induceFin G KV) := isDifficult_compSet G Sᶜ K hDK
    have hK_cut_ge2 := hno_bridge KV hDKV
    have hK_cut_le3 : (cutEdges G KV).card ≤ 3 :=
      (Finset.card_le_card (cutEdges_compSet_subset G S K)).trans (le_of_eq hcut_card)
    -- Neither `x = y₁` nor `x = y₂` is possible when `hlam1` holds (since `deg_{G'}(x) ≤ 1`)!
    have hnot_xy1 : x ≠ y₁ := fun heq => by
      subst heq
      have hx_not_KV : x ∉ KV := fun hxK => by
        have h1 := induceFin_degree_eq_sub_cut G KV x hxK
        have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨x, hxK⟩)).1
        have h3 := (hdeg x).2
        have hge2 : 2 ≤ (G.neighborFinset x ∩ KVᶜ).card := by
          have : ({u₁, u₂} : Finset _) ⊆ G.neighborFinset x ∩ KVᶜ := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₂).mpr hu2_y1.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
          exact (Finset.card_pair hnu1).symm.le.trans (Finset.card_le_card this)
        omega
      have hsub1 : cutEdges G KV ⊆ {s(u₂, y₂)} := fun e he => by
        have hm := cutEdges_compSet_subset G S K he
        rw [hcut_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        obtain ⟨_, a, ha, b, _, rfl⟩ := mem_cutEdges.mp he
        rcases hm with heq | heq | heq
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
        · exact heq
      have := (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton]); omega
    have hnot_xy2 : x ≠ y₂ := fun heq => by
      subst heq
      have hx_not_KV : x ∉ KV := fun hxK => by
        have h1 := induceFin_degree_eq_sub_cut G KV x hxK
        have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨x, hxK⟩)).1
        have h3 := (hdeg x).2
        have hge2 : 2 ≤ (G.neighborFinset x ∩ KVᶜ).card := by
          have : ({u₁, u₂} : Finset _) ⊆ G.neighborFinset x ∩ KVᶜ := fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
            · rw [hz]
              exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₂).mpr hu2_y2.symm,
                Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩
          exact (Finset.card_pair hnu1).symm.le.trans (Finset.card_le_card this)
        omega
      have hsub1 : cutEdges G KV ⊆ {s(u₂, y₁)} := fun e he => by
        have hm := cutEdges_compSet_subset G S K he
        rw [hcut_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        obtain ⟨_, a, ha, b, _, rfl⟩ := mem_cutEdges.mp he
        rcases hm with heq | heq | heq
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
        · exact heq
        · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (h1 ▸ ha) (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          · exact absurd (h1 ▸ ha) hx_not_KV
      have := (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton]); omega
    -- Now `x, y₁, y₂` are pairwise distinct and `cutEdges G KV ⊆ {s(u₁, x), s(u₂, y₁), s(u₂, y₂)}` has size `2` or `3`.
    have hK_deg2 : ∀ w (hw : w ∈ KV), w = x ∨ w = y₁ ∨ w = y₂ →
        (induceFin G KV).degree (KV.equivFin ⟨w, hw⟩) = 2 := fun w hw hwm => by
      have h1 := induceFin_degree_eq_sub_cut G KV w hw
      have h2 := (hDKV.basic_props.2.2.2.1 (KV.equivFin ⟨w, hw⟩)).1
      have h3 := (hdeg w).2
      have hge1 : 1 ≤ (G.neighborFinset w ∩ KVᶜ).card := by
        rcases hwm with hw_e | hw_e | hw_e
        · rw [hw_e]; exact Finset.card_pos.mpr ⟨u₁, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x u₁).mpr hu1_x.symm,
            Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩⟩
        · rw [hw_e]; exact Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y₁ u₂).mpr hu2_y1.symm,
            Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩⟩
        · rw [hw_e]; exact Finset.card_pos.mpr ⟨u₂, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y₂ u₂).mpr hu2_y2.symm,
            Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])⟩⟩
      omega
    have hmem_KV_of_edge : ∀ (a : Fin n) (ha : a ∈ S) (b : Fin n) (hb : b ∈ Sᶜ),
        s(a, b) ∈ cutEdges G KV → b ∈ KV := fun a ha b _ hm => by
      obtain ⟨_, p, hp, q, _, heq⟩ := mem_cutEdges.mp hm
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · exact absurd (compSet_subset G Sᶜ K hp) (by simp [ha])
      · exact hp
    by_cases hcut3 : (cutEdges G KV).card = 3
    · -- All 3 cut edges enter `KV`, so `KV = Sᶜ` and `G ≃g attachVFin (induceFin G KV) x y₁ y₂`!
      have hcut_all : cutEdges G KV = {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} :=
        Finset.eq_of_subset_of_card_le (by rw [← hcut_eq]; exact cutEdges_compSet_subset G S K)
          (by rw [← hcut_eq, hcut_card, hcut3])
      have hxK : x ∈ KV := hmem_KV_of_edge u₁ (by simp [S]) x hSC_x (hcut_all ▸ by simp)
      have hy1K : y₁ ∈ KV := hmem_KV_of_edge u₂ (by simp [S]) y₁ hSC_y1 (hcut_all ▸ by simp)
      have hy2K : y₂ ∈ KV := hmem_KV_of_edge u₂ (by simp [S]) y₂ hSC_y2 (hcut_all ▸ by simp)
      have hKV_eq_SC : KV = Sᶜ := by
        apply Finset.Subset.antisymm (compSet_subset G Sᶜ K)
        intro z hz; by_contra hzNK
        obtain ⟨wp⟩ := hconn.preconnected z v
        have hstep : ∀ {a b : Fin n}, G.Walk a b → a ∈ Sᶜ → a ∉ KV → b ∈ S → False := fun wp' => by
          induction wp' with
          | nil => intro ha _ hb; exact (Finset.mem_compl.mp ha) hb
          | @cons a m _ ham _ ihw =>
            intro ha haNK hb
            by_cases hmS : m ∈ S
            · have hm : s(m, a) ∈ cutEdges G S := mem_cutEdges.mpr
                ⟨mem_edgeFinset_adj.mpr ham.symm, m, hmS, a, Finset.mem_compl.mp ha, rfl⟩
              rw [hcut_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with heq | heq | heq <;> rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact haNK (h2 ▸ hxK)
              · exact (Finset.mem_compl.mp ha) (by rw [h2]; simp [S])
              · exact haNK (h2 ▸ hy1K)
              · exact (Finset.mem_compl.mp ha) (by rw [h2]; simp [S])
              · exact haNK (h2 ▸ hy2K)
              · exact (Finset.mem_compl.mp ha) (by rw [h2]; simp [S])
            · exact ihw (Finset.mem_compl.mpr hmS)
                (fun hmK => compSet_no_adj_other G Sᶜ K hmK ha haNK ham.symm) hb
        exact hstep wp hz hzNK (by simp [S])
      let T : Finset (Fin KV.card) := {KV.equivFin ⟨x, hxK⟩, KV.equivFin ⟨y₁, hy1K⟩, KV.equivFin ⟨y₂, hy2K⟩}
      have hne_1 : KV.equivFin ⟨x, hxK⟩ ≠ KV.equivFin ⟨y₁, hy1K⟩ := fun h => hnot_xy1 (congrArg Subtype.val (KV.equivFin.injective h))
      have hne_2 : KV.equivFin ⟨x, hxK⟩ ≠ KV.equivFin ⟨y₂, hy2K⟩ := fun h => hnot_xy2 (congrArg Subtype.val (KV.equivFin.injective h))
      have hne_3 : KV.equivFin ⟨y₁, hy1K⟩ ≠ KV.equivFin ⟨y₂, hy2K⟩ := fun h => hy12 (congrArg Subtype.val (KV.equivFin.injective h))
      have hTcard : T.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_1, hne_2]), Finset.card_pair hne_3]
      have hTdeg : ∀ i ∈ T, (induceFin G KV).degree i = 2 := fun i hi => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact hK_deg2 x hxK (Or.inl rfl)
        · exact hK_deg2 y₁ hy1K (Or.inr (Or.inl rfl))
        · exact hK_deg2 y₂ hy2K (Or.inr (Or.inr rfl))
      rcases hDKV.delete_three_deg2_or_attach T hTcard hTdeg with ⟨J, hdisj, hind, hJc⟩ | hrep
      · let IK : Finset (Fin n) := J.image fun i => (KV.equivFin.symm i).1
        have hIKsub : IK ⊆ KV := fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (KV.equivFin.symm i).2
        have hIKind : IsIndep G IK := fun a ha b hb hadj => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          exact hind i hi j hj hadj
        have hno_u : ∀ a ∈ ({u₁, u₂} : Finset (Fin n)), ∀ b ∈ IK, ¬ G.Adj a b := fun a ha b hb hadj => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          rcases ha with haE | haE
          · rw [haE] at hadj
            have : (KV.equivFin.symm i).1 ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ _).mpr hadj
            simp at this; rcases this with hv_e | hx_e
            · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (KV.equivFin.symm i).2)) (hv_e ▸ by simp [S])
            · have hi_eq : i = KV.equivFin ⟨x, hxK⟩ := KV.equivFin.symm.injective (Subtype.ext (by simpa using hx_e))
              exact Finset.disjoint_left.mp hdisj hi (hi_eq ▸ by simp [T])
          · rw [haE] at hadj
            have : (KV.equivFin.symm i).1 ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ _).mpr hadj
            simp at this; rcases this with hv_e | h1_e | h2_e
            · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K (KV.equivFin.symm i).2)) (hv_e ▸ by simp [S])
            · have hi_eq : i = KV.equivFin ⟨y₁, hy1K⟩ := KV.equivFin.symm.injective (Subtype.ext (by simpa using h1_e))
              exact Finset.disjoint_left.mp hdisj hi (hi_eq ▸ by simp [T])
            · have hi_eq : i = KV.equivFin ⟨y₂, hy2K⟩ := KV.equivFin.symm.injective (Subtype.ext (by simpa using h2_e))
              exact Finset.disjoint_left.mp hdisj hi (hi_eq ▸ by simp [T])
        have halpha : 2 + indepNum (induceFin G KV) ≤ indepNum G := by
          have hd : Disjoint ({u₁, u₂} : Finset _) IK := Finset.disjoint_left.mpr fun z hz hIK => by
            have := compSet_subset G Sᶜ K (hIKsub hIK)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact (Finset.mem_compl.mp this) (by simp [S])
          have hindU : IsIndep G ({u₁, u₂} ∪ IK) := fun a ha b hb hadj => by
            rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
            · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact G.loopless.irrefl _ hadj
              · exact hno_u12 hadj
              · exact hno_u12 hadj.symm
              · exact G.loopless.irrefl _ hadj
            · exact hno_u a ha b hb hadj
            · exact hno_u b hb a ha hadj.symm
            · exact hIKind a ha b hb hadj
          have hcardU : ({u₁, u₂} ∪ IK).card = 2 + indepNum (induceFin G KV) := by
            rw [Finset.card_union_of_disjoint hd, Finset.card_pair hnu1,
              Finset.card_image_of_injective _ fun _ _ h => KV.equivFin.symm.injective (Subtype.ext h), hJc]
          rw [← hcardU]; exact card_le_indepNum hindU
        have hKeq := hDKV.basic_props.2.2.2.2.1
        rw [induceFin_edge_card] at hKeq
        have hinner_eq : (innerEdges G KV).card = (innerEdges G Sᶜ).card := by rw [hKV_eq_SC]
        have hcard_eq : KV.card = Sᶜ.card := by rw [hKV_eq_SC]
        omega
      · have hDA := hrep (KV.equivFin ⟨x, hxK⟩) (KV.equivFin ⟨y₁, hy1K⟩) (KV.equivFin ⟨y₂, hy2K⟩) rfl
          (by simpa [induceFin] using hno_y12)
        obtain ⟨m, H, hH, ⟨eH⟩⟩ := hDA
        let eG := attachVFin_iso_of_three_cut G KV v u₁ u₂ x y₁ y₂ hxK hy1K hy2K
          (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          (fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]))
          (fun z => by
            by_cases hz : z ∈ KV
            · exact Or.inl hz
            · have : z ∈ S := by by_contra h; exact hz (hKV_eq_SC.symm ▸ Finset.mem_compl.mpr h)
              exact Or.inr (by simpa [S] using this))
          hv_ne_u1 hv_ne_u2 hnu1 hv_u1 hv_u2 hno_u12 hNv hNu1 hNu2
        exact False.elim (hnotD ⟨m, H, hH, ⟨eG.trans eH⟩⟩)
    · -- `(cutEdges G KV).card = 2`: keep the `u_a` that sends 1 edge to `KV` and 1 to `G₂` on `G₂`'s side!
      have hcut2 : (cutEdges G KV).card = 2 := by omega
      have hsub_cut : cutEdges G KV ⊆ {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} := by
        rw [← hcut_eq]; exact cutEdges_compSet_subset G S K
      have hcases : (x ∉ KV ∧ y₁ ∈ KV ∧ y₂ ∈ KV) ∨ (x ∈ KV ∧ y₁ ∉ KV ∧ y₂ ∈ KV) ∨
          (x ∈ KV ∧ y₁ ∈ KV ∧ y₂ ∉ KV) := by
        by_contra hnone; push Not at hnone
        have h1 : x ∈ KV → (s(u₁, x) : Sym2 (Fin n)) ∈ cutEdges G KV := fun hxK =>
          mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hu1_x, x, hxK, u₁,
            fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]), Sym2.eq_swap⟩
        have h2 : y₁ ∈ KV → (s(u₂, y₁) : Sym2 (Fin n)) ∈ cutEdges G KV := fun hK' =>
          mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hu2_y1, y₁, hK', u₂,
            fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]), Sym2.eq_swap⟩
        have h3 : y₂ ∈ KV → (s(u₂, y₂) : Sym2 (Fin n)) ∈ cutEdges G KV := fun hK' =>
          mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hu2_y2, y₂, hK', u₂,
            fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S]), Sym2.eq_swap⟩
        have hm1 : s(u₁, x) ∈ cutEdges G KV → x ∈ KV := fun hm => hmem_KV_of_edge u₁ (by simp [S]) x hSC_x hm
        have hm2 : s(u₂, y₁) ∈ cutEdges G KV → y₁ ∈ KV := fun hm => hmem_KV_of_edge u₂ (by simp [S]) y₁ hSC_y1 hm
        have hm3 : s(u₂, y₂) ∈ cutEdges G KV → y₂ ∈ KV := fun hm => hmem_KV_of_edge u₂ (by simp [S]) y₂ hSC_y2 hm
        by_cases hxK : x ∈ KV <;> by_cases h1K : y₁ ∈ KV <;> by_cases h2K : y₂ ∈ KV
        · have : cutEdges G KV = {s(u₁, x), s(u₂, y₁), s(u₂, y₂)} :=
            Finset.Subset.antisymm hsub_cut (fun e he => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl <;> [exact h1 hxK; exact h2 h1K; exact h3 h2K])
          rw [this, ← hcut_eq, hcut_card] at hcut2; omega
        · exact h2K (hnone.2.2 hxK h1K)
        · exact (hnone.2.1 hxK h1K) h2K
        · have hs1 : cutEdges G KV ⊆ {s(u₁, x)} := fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · rfl
            · exact absurd (hm2 he) h1K
            · exact absurd (hm3 he) h2K
          have := (Finset.card_le_card hs1).trans (by rw [Finset.card_singleton]); omega
        · exact absurd h1K (fun h => hnone.1 hxK h h2K)
        · have hs1 : cutEdges G KV ⊆ {s(u₂, y₁)} := fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact absurd (hm1 he) hxK
            · rfl
            · exact absurd (hm3 he) h2K
          have := (Finset.card_le_card hs1).trans (by rw [Finset.card_singleton]); omega
        · have hs1 : cutEdges G KV ⊆ {s(u₂, y₂)} := fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact absurd (hm1 he) hxK
            · exact absurd (hm2 he) h1K
            · rfl
          have := (Finset.card_le_card hs1).trans (by rw [Finset.card_singleton]); omega
        · have hs1 : cutEdges G KV = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
            have := hsub_cut he; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact hxK (hm1 he)
            · exact h1K (hm2 he)
            · exact h2K (hm3 he)
          rw [hs1, Finset.card_empty] at hcut2; omega
      have hlam_R_zero : ∀ (u_keep u_del w_out : Fin n) (R : Finset (Fin n)),
          R = (Sᶜ \ KV) ∪ {u_keep} → u_keep ∈ S → u_del ∈ S → u_keep ≠ u_del →
          (∀ z ∈ R, z ≠ u_keep → G.Adj u_keep z → z = w_out) →
          w_out ∈ Sᶜ \ KV →
          (∀ z ∈ Sᶜ \ KV, ∀ s ∈ S, G.Adj z s → s = u_keep ∧ z = w_out) →
          numDiffComps (induceFin G R) = 0 := by
        intro u_keep u_del w_out R hReq huK huD hne_ud hnb_uK hw_in hcutR
        by_contra hne0
        obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        have hDC : IsDifficult (induceFin (induceFin G R) (compVerts (induceFin G R) C)) :=
          (Finset.mem_filter.mp hC).2
        have hDCV := isDifficult_compSet G R C hDC
        have hCV_sub := compSet_subset G R C
        have huK_not : u_keep ∉ compSet G R C := fun hm => by
          have hdeg_le : (induceFin G R).degree (R.equivFin ⟨u_keep, hReq ▸ by simp⟩) ≤ 1 := by
            have hsub : (induceFin G R).neighborFinset (R.equivFin ⟨u_keep, hReq ▸ by simp⟩) ⊆
                {R.equivFin ⟨w_out, hReq ▸ Finset.mem_union_left _ hw_in⟩} := fun z hz => by
              have hadj : G.Adj u_keep (R.equivFin.symm z).1 := by
                have := (SimpleGraph.mem_neighborFinset (induceFin G R) _ z).mp hz
                show G.Adj _ _; simpa [induceFin] using this
              have hne : (R.equivFin.symm z).1 ≠ u_keep := (G.ne_of_adj hadj).symm
              have hz_eq := hnb_uK (R.equivFin.symm z).1 (R.equivFin.symm z).2 hne hadj
              simp only [Finset.mem_singleton]
              exact R.equivFin.symm.injective (Subtype.ext (by simpa using hz_eq))
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_card hsub).trans (by simp)
          have h2 := (hDCV.basic_props.2.2.2.1 ((compSet G R C).equivFin ⟨u_keep, hm⟩)).1
          have hle : (induceFin G (compSet G R C)).degree ((compSet G R C).equivFin ⟨u_keep, hm⟩) ≤
              (induceFin G R).degree (R.equivFin ⟨u_keep, hReq ▸ by simp⟩) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn (fun j => R.equivFin ⟨((compSet G R C).equivFin.symm j).1,
              hCV_sub ((compSet G R C).equivFin.symm j).2⟩) (fun j hj => ?_) (fun j₁ _ j₂ _ heq => ?_)
            · exact (SimpleGraph.mem_neighborFinset (induceFin G R) _ _).mpr (by
                have := (SimpleGraph.mem_neighborFinset (induceFin G (compSet G R C)) _ j).mp hj
                show G.Adj _ _; simpa [induceFin] using this)
            · apply (compSet G R C).equivFin.symm.injective; apply Subtype.ext
              have := congrArg (fun k => (R.equivFin.symm k).1) heq; simpa using this
          omega
        have hcut_le1 : (cutEdges G (compSet G R C)).card ≤ 1 := by
          have hsub1 : cutEdges G (compSet G R C) ⊆ {s(w_out, u_keep)} := fun e he => by
            obtain ⟨heG, a, ha, b, hbN, rfl⟩ := mem_cutEdges.mp he
            have hadj := mem_edgeFinset_adj.mp heG
            have haR : a ∈ R := hCV_sub ha
            have ha_in : a ∈ Sᶜ \ KV := by
              rw [hReq] at haR; rcases Finset.mem_union.mp haR with h | h
              · exact h
              · exact absurd (Finset.mem_singleton.mp h ▸ ha) huK_not
            have hbR : b ∉ R := fun hbR => compSet_no_adj_other G R C ha hbR hbN hadj
            have hbS : b ∈ S := by
              by_contra hbNS
              have hbSC : b ∈ Sᶜ := Finset.mem_compl.mpr hbNS
              by_cases hbK : b ∈ KV
              · exact compSet_no_adj_other G Sᶜ K hbK (Finset.mem_sdiff.mp ha_in).1 (Finset.mem_sdiff.mp ha_in).2 hadj.symm
              · exact hbR (hReq ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbSC, hbK⟩))
            obtain ⟨rfl, rfl⟩ := hcutR a ha_in b hbS hadj
            simp
          exact (Finset.card_le_card hsub1).trans (by simp)
        have := hno_bridge (compSet G R C) hDCV; omega
      let hG2_helper := ht_deg2_23_g2_case htf hdeg v u₁ u₂ x y₁ y₂ S rfl hScard
        hv_ne_u1 hv_ne_u2 hnu1 hv_u1 hv_u2 hno_u12 K hDKV hcut2 hK_deg2 hlam_R_zero ih
      rcases hcases with ⟨hxN, hy1K, hy2K⟩ | ⟨hxK, hy1N, hy2K⟩ | ⟨hxK, hy1K, hy2N⟩
      · exact hG2_helper u₂ u₁ x {y₁, y₂} (by simp [S]) (by simp [S]) hnu1.symm hv_ne_u2.symm hv_ne_u1.symm
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Finset.card_le_two
          (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp
            · simp)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hy1K
            · exact (Finset.mem_sdiff.mp hz).2 hy2K)
          (fun z hz hne hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact hne rfl)
          (Finset.mem_sdiff.mpr ⟨hSC_x, hxN⟩)
          (fun z hz s hs hadj => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with hsE | hsE | hsE
            · rw [hsE] at hadj
              have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz2]; simp [S])
            · rw [hsE] at hadj
              have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact ⟨hsE, hz2⟩
            · rw [hsE] at hadj
              have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2 | hz3
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hy1K) (Finset.mem_sdiff.mp hz).2
              · exact absurd (hz3 ▸ hy2K) (Finset.mem_sdiff.mp hz).2)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · exact absurd hz hxN)
      · exact hG2_helper u₁ u₂ y₁ {x, y₂} (by simp [S]) (by simp [S]) hnu1 hv_ne_u1.symm hv_ne_u2.symm
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Finset.card_le_two
          (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hxK)
          (fun z hz hne hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact hne rfl
            · exact (Finset.mem_sdiff.mp hz).2 hy2K)
          (Finset.mem_sdiff.mpr ⟨hSC_y1, hy1N⟩)
          (fun z hz s hs hadj => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with hsE | hsE | hsE
            · rw [hsE] at hadj
              have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz2]; simp [S])
            · rw [hsE] at hadj
              have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hxK) (Finset.mem_sdiff.mp hz).2
            · rw [hsE] at hadj
              have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2 | hz3
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact ⟨hsE, hz2⟩
              · exact absurd (hz3 ▸ hy2K) (Finset.mem_sdiff.mp hz).2)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · exact absurd hz hy1N
            · simp)
      · exact hG2_helper u₁ u₂ y₂ {x, y₁} (by simp [S]) (by simp [S]) hnu1 hv_ne_u1.symm hv_ne_u2.symm
          (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Finset.card_le_two
          (fun t ht => by simp at ht; rcases ht with rfl | rfl <;> simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp)
          (fun z hz hadj => by
            have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj
            simp at this; rcases this with rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hxK)
          (fun z hz hne hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by simp [S])
            · exact (Finset.mem_sdiff.mp hz).2 hy1K
            · exact hne rfl)
          (Finset.mem_sdiff.mpr ⟨hSC_y2, hy2N⟩)
          (fun z hz s hs hadj => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with hsE | hsE | hsE
            · rw [hsE] at hadj
              have : z ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz2]; simp [S])
            · rw [hsE] at hadj
              have : z ∈ ({v, x} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hxK) (Finset.mem_sdiff.mp hz).2
            · rw [hsE] at hadj
              have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj.symm
              simp at this; rcases this with hz1 | hz2 | hz3
              · exact absurd (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1) (by rw [hz1]; simp [S])
              · exact absurd (hz2 ▸ hy1K) (Finset.mem_sdiff.mp hz).2
              · exact ⟨hsE, hz3⟩)
          (fun z hz hadj => by
            have : z ∈ ({v, y₁, y₂} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ z).mpr hadj
            simp at this; rcases this with rfl | rfl | rfl
            · exact absurd (compSet_subset G Sᶜ K hz) (by simp [S])
            · simp
            · exact absurd hz hy2N)

/-- Helper for Step 6c (`d(v)=2, d(u₁)=3, d(u₂)=3`). -/
private lemma ht_step_deg2_33 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3)
    (hdeg : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3)
    (hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card)
    (v u₁ u₂ : Fin n) (hnu1 : u₁ ≠ u₂)
    (hNv : G.neighborFinset v = {u₁, u₂})
    (hdu1 : G.degree u₁ = 3) (hdu2 : G.degree u₂ = 3)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ v, H.degree v ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hv_u1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv_u2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  have hv_ne_u1 := G.ne_of_adj hv_u1
  have hv_ne_u2 := G.ne_of_adj hv_u2
  have hno_u12 : ¬ G.Adj u₁ u₂ := fun h => htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv_u1, hv_u2, h, rfl⟩)
  let S : Finset (Fin n) := {v, u₁, u₂}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hv_ne_u1, hv_ne_u2]), Finset.card_pair hnu1]
  have hSC : Sᶜ.card = n - 3 := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hinner : (innerEdges G S).card = 2 := by
    have hset : innerEdges G S = {s(v, u₁), s(v, u₂)} := by
      ext e; simp only [mem_innerEdges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨heG, hall⟩
        induction e using Sym2.ind with | h a b =>
        have ha : a ∈ S := hall a (Sym2.mem_mk_left _ _)
        have hb : b ∈ S := hall b (Sym2.mem_mk_right _ _)
        have hadj := mem_edgeFinset_adj.mp heG
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd hadj (G.loopless.irrefl _)
        · left; rfl
        · right; rfl
        · left; exact Sym2.eq_swap
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd hadj hno_u12
        · right; exact Sym2.eq_swap
        · exact absurd hadj.symm hno_u12
        · exact absurd hadj (G.loopless.irrefl _)
      · rintro (rfl | rfl)
        · exact ⟨mem_edgeFinset_adj.mpr hv_u1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
        · exact ⟨mem_edgeFinset_adj.mpr hv_u2, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
    rw [hset, Finset.card_pair fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hnu1 h2; exact hv_ne_u2 h1]]
  have hcut_card : (cutEdges G S).card = 4 := by
    have hsum := sum_degree_eq_two_inner_add_cut G S
    have hdv : G.degree v = 2 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hNv, Finset.card_pair hnu1]
    have hs : ∑ z ∈ S, G.degree z = 8 := by
      simp only [S]
      rw [Finset.sum_insert (by simp [hv_ne_u1, hv_ne_u2]),
        Finset.sum_insert (by simp [hnu1]), Finset.sum_singleton, hdv, hdu1, hdu2]
      norm_num
    omega
  have hsplit := edgeFinset_card_split G S
  have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
    (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _).2)
  rw [induceFin_edge_card] at hIH
  have hlam_le2 : numDiffComps (induceFin G Sᶜ) ≤ 2 := by
    have hsum := sum_diff_comp_cuts_le G S
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    have h2 : 2 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
      calc 2 * D.card = ∑ _K ∈ D, 2 := by simp [mul_comm]
        _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK =>
            hno_bridge (compSet G Sᶜ K) (isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2)
    have := h2.trans (hsum.trans (le_of_eq hcut_card))
    dsimp only [numDiffComps, D] at *; omega
  by_cases hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1
  · have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
      have h := indep_add_finset_disj G {v} Sᶜ
        (Finset.disjoint_left.mpr fun z hz hC => by
          rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
        (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
        (fun a ha b hb hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          have hb' : b ∈ ({u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with hb' | hb' <;> (rw [hb'] at hb; exact (Finset.mem_compl.mp hb) (by simp [S])))
      rw [Finset.card_singleton] at h; exact h
    omega
  · -- `λ' = 2`: `Sᶜ = K₁ ∪ K₂`, each difficult with `|cut| = 2`; take `{u₁, u₂} ∪ I₁ ∪ I₂` (gain `+6`)!
    have hlam2 : numDiffComps (induceFin G Sᶜ) = 2 := by omega
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    obtain ⟨K₁, K₂, hK12, hDeq⟩ := Finset.card_eq_two.mp hlam2
    have hD1 : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K₁)) :=
      (Finset.mem_filter.mp (show K₁ ∈ D by dsimp only [D]; rw [hDeq]; simp)).2
    have hD2 : IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K₂)) :=
      (Finset.mem_filter.mp (show K₂ ∈ D by dsimp only [D]; rw [hDeq]; simp)).2
    let KV₁ := compSet G Sᶜ K₁
    let KV₂ := compSet G Sᶜ K₂
    obtain ⟨hDK1, hd1_2, _⟩ := diff_comp_cut_props G (fun z => (hdeg z).2) S K₁ hD1
    obtain ⟨hDK2, hd2_2, _⟩ := diff_comp_cut_props G (fun z => (hdeg z).2) S K₂ hD2
    have hsum := sum_diff_comp_cuts_le G S
    have hsum2 : (cutEdges G KV₁).card + (cutEdges G KV₂).card ≤ 4 := by
      change ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card ≤ (cutEdges G S).card at hsum
      have hsp : ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card =
          (cutEdges G KV₁).card + (cutEdges G KV₂).card := by
        rw [show D = {K₁, K₂} from hDeq, Finset.sum_pair hK12]
      rw [hsp, hcut_card] at hsum; exact hsum
    have hc1_ge := hno_bridge KV₁ hDK1
    have hc2_ge := hno_bridge KV₂ hDK2
    have hc1_eq : (cutEdges G KV₁).card = 2 := by omega
    have hc2_eq : (cutEdges G KV₂).card = 2 := by omega
    have hdisj_cuts : ∀ (C₁ C₂ : (induceFin G Sᶜ).ConnectedComponent), C₁ ≠ C₂ →
        Disjoint (cutEdges G (compSet G Sᶜ C₁)) (cutEdges G (compSet G Sᶜ C₂)) :=
      fun C₁ C₂ hne => Finset.disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨_, a₁, ha₁, w₁, _, rfl⟩ := mem_cutEdges.mp h1
        obtain ⟨_, a₂, ha₂, _, _, heq⟩ := mem_cutEdges.mp h2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
        · exact Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hne) ha₁ ha₂
        · have heS := cutEdges_compSet_subset G S C₁ h1
          obtain ⟨_, p, hpS, q, _, heq'⟩ := mem_cutEdges.mp heS
          rcases Sym2.eq_iff.mp heq' with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ C₁ ha₁)) hpS
          · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ C₂ ha₂)) hpS
    have hno_other : ∀ z ∈ Sᶜ, z ∈ KV₁ ∨ z ∈ KV₂ := fun z hz => by
      by_contra hnone; push Not at hnone
      let Cz := (induceFin G Sᶜ).connectedComponentMk (Sᶜ.equivFin ⟨z, hz⟩)
      have hne1 : Cz ≠ K₁ := fun h => hnone.1 (Finset.mem_image.mpr ⟨Sᶜ.equivFin ⟨z, hz⟩, mem_compVerts.mpr h, by simp⟩)
      have hne2 : Cz ≠ K₂ := fun h => hnone.2 (Finset.mem_image.mpr ⟨Sᶜ.equivFin ⟨z, hz⟩, mem_compVerts.mpr h, by simp⟩)
      have hcut_cz := diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ Cz
      have htot := Finset.card_le_card (Finset.union_subset (cutEdges_compSet_subset G S Cz)
        (Finset.union_subset (cutEdges_compSet_subset G S K₁) (cutEdges_compSet_subset G S K₂)))
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj_cuts Cz K₁ hne1, hdisj_cuts Cz K₂ hne2⟩),
        Finset.card_union_of_disjoint (hdisj_cuts K₁ K₂ hK12)] at htot
      dsimp only [KV₁, KV₂] at hc1_eq hc2_eq; omega
    let T₁ : Finset (Fin n) := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ KV₁
    let T₂ : Finset (Fin n) := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ KV₂
    have hT_card : ∀ (K : (induceFin G Sᶜ).ConnectedComponent), (cutEdges G (compSet G Sᶜ K)).card = 2 →
        ((G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ compSet G Sᶜ K).card ≤ 2 := fun K hKc => by
      let TK := (G.neighborFinset u₁ ∪ G.neighborFinset u₂) ∩ compSet G Sᶜ K
      have hu1N : u₁ ∉ compSet G Sᶜ K := fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])
      have hu2N : u₂ ∉ compSet G Sᶜ K := fun hm => (Finset.mem_compl.mp (compSet_subset G Sᶜ K hm)) (by simp [S])
      have hsub : TK.image (fun z => if G.Adj u₁ z then s(u₁, z) else s(u₂, z)) ⊆ cutEdges G (compSet G Sᶜ K) := fun e he => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp hz
        by_cases h1 : G.Adj u₁ z
        · rw [ite_eq_left h1]
          exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr h1, z, hzK, u₁, hu1N, Sym2.eq_swap⟩
        · rw [ite_eq_right h1]
          have h2 : G.Adj u₂ z := by
            rcases Finset.mem_union.mp hnb with h | h
            · exact absurd ((SimpleGraph.mem_neighborFinset G u₁ z).mp h) h1
            · exact (SimpleGraph.mem_neighborFinset G u₂ z).mp h
          exact mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr h2, z, hzK, u₂, hu2N, Sym2.eq_swap⟩
      have hinj : Set.InjOn (fun z => if G.Adj u₁ z then s(u₁, z) else s(u₂, z)) (TK : Set (Fin n)) :=
        fun z₁ hz₁ z₂ hz₂ heq => by
          have hz2K := (Finset.mem_inter.mp (Finset.mem_coe.mp hz₂)).2
          by_cases h1 : G.Adj u₁ z₁ <;> by_cases h2 : G.Adj u₁ z₂ <;> simp only [h1, h2, ite_true, ite_false] at heq
          · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; exact absurd (h ▸ hz2K) hu1N]
          · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h hnu1; exact absurd (h ▸ hz2K) hu1N]
          · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact absurd h.symm hnu1; exact absurd (h ▸ hz2K) hu2N]
          · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact h; exact absurd (h ▸ hz2K) hu2N]
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (le_of_eq hKc)
    have hT1_card : T₁.card ≤ 2 := hT_card K₁ hc1_eq
    have hT2_card : T₂.card ≤ 2 := hT_card K₂ hc2_eq
    obtain ⟨I₁, hI1sub, hI1d, hI1ind, hI1c⟩ := diff_set_delete_two_deg2 G KV₁ T₁ hDK1 Finset.inter_subset_right hT1_card
      (fun z hz => by
        obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp hnb with h | h
        · exact hd1_2 z hzK u₁ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₁ z).mp h).symm
        · exact hd1_2 z hzK u₂ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₂ z).mp h).symm)
    obtain ⟨I₂, hI2sub, hI2d, hI2ind, hI2c⟩ := diff_set_delete_two_deg2 G KV₂ T₂ hDK2 Finset.inter_subset_right hT2_card
      (fun z hz => by
        obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp hnb with h | h
        · exact hd2_2 z hzK u₁ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₁ z).mp h).symm
        · exact hd2_2 z hzK u₂ (by simp [S]) ((SimpleGraph.mem_neighborFinset G u₂ z).mp h).symm)
    have hdisj12 : Disjoint I₁ I₂ := (compSet_disjoint G Sᶜ hK12).mono hI1sub hI2sub
    have hdisjU : Disjoint ({u₁, u₂} : Finset _) (I₁ ∪ I₂) := Finset.disjoint_left.mpr fun z hz hI => by
      have hzS : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> simp [S]
      rcases Finset.mem_union.mp hI with h | h
      · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K₁ (hI1sub h))) hzS
      · exact (Finset.mem_compl.mp (compSet_subset G Sᶜ K₂ (hI2sub h))) hzS
    have halpha : 2 + indepNum (induceFin G KV₁) + indepNum (induceFin G KV₂) ≤ indepNum G := by
      have hc : ({u₁, u₂} ∪ (I₁ ∪ I₂)).card = 2 + indepNum (induceFin G KV₁) + indepNum (induceFin G KV₂) := by
        rw [Finset.card_union_of_disjoint hdisjU, Finset.card_pair hnu1,
          Finset.card_union_of_disjoint hdisj12, hI1c, hI2c]; omega
      rw [← hc]
      refine card_le_indepNum fun a ha b hb hadj => ?_
      have hnoU1 : ∀ z ∈ I₁ ∪ I₂, ¬ G.Adj u₁ z := fun z hz h => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.disjoint_left.mp hI1d h1 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u₁ z).mpr h), hI1sub h1⟩)
        · exact Finset.disjoint_left.mp hI2d h2 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u₁ z).mpr h), hI2sub h2⟩)
      have hnoU2 : ∀ z ∈ I₁ ∪ I₂, ¬ G.Adj u₂ z := fun z hz h => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact Finset.disjoint_left.mp hI1d h1 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u₂ z).mpr h), hI1sub h1⟩)
        · exact Finset.disjoint_left.mp hI2d h2 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u₂ z).mpr h), hI2sub h2⟩)
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact hno_u12 hadj
        · exact hno_u12 hadj.symm
        · exact G.loopless.irrefl _ hadj
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with haE | haE <;> (rw [haE] at hadj; first | exact hnoU1 b hb hadj | exact hnoU2 b hb hadj)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with hbE | hbE <;> (rw [hbE] at hadj; first | exact hnoU1 a ha hadj.symm | exact hnoU2 a ha hadj.symm)
      · rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · exact hI1ind a ha b hb hadj
        · exact compSet_no_adj_other G Sᶜ K₁ (hI1sub ha) (compSet_subset G Sᶜ K₂ (hI2sub hb))
            (Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hK12.symm) (hI2sub hb)) hadj
        · exact compSet_no_adj_other G Sᶜ K₁ (hI1sub hb) (compSet_subset G Sᶜ K₂ (hI2sub ha))
            (Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hK12.symm) (hI2sub ha)) hadj.symm
        · exact hI2ind a ha b hb hadj
    have hK1eq := hDK1.basic_props.2.2.2.2.1; rw [induceFin_edge_card] at hK1eq
    have hK2eq := hDK2.basic_props.2.2.2.2.1; rw [induceFin_edge_card] at hK2eq
    have hSC_eq : KV₁ ∪ KV₂ = Sᶜ := Finset.Subset.antisymm
      (Finset.union_subset (compSet_subset G Sᶜ K₁) (compSet_subset G Sᶜ K₂))
      (fun z hz => by rcases hno_other z hz with h | h <;> [exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ h])
    have hn_sum : KV₁.card + KV₂.card = Sᶜ.card := by
      rw [← Finset.card_union_of_disjoint (compSet_disjoint G Sᶜ hK12), hSC_eq]
    have hm_sum : (innerEdges G KV₁).card + (innerEdges G KV₂).card ≤ (innerEdges G Sᶜ).card := by
      have hd : Disjoint (innerEdges G KV₁) (innerEdges G KV₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
        induction e using Sym2.ind with | h a _ =>
        exact Finset.disjoint_left.mp (compSet_disjoint G Sᶜ hK12)
          ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _))
          ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset
        (fun e he => mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => compSet_subset G Sᶜ K₁ ((mem_innerEdges.mp he).2 z hz)⟩)
        (fun e he => mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => compSet_subset G Sᶜ K₂ ((mem_innerEdges.mp he).2 z hz)⟩))
    dsimp only [KV₁, KV₂] at halpha hK1eq hK2eq hn_sum hm_sum; omega

private lemma IsDifficult.deficit_classify {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsDifficult G) :
    (3 * n = 2 * G.edgeFinset.card + 4 → Nonempty (G ≃g graphL)) ∧
    (3 * n = 2 * G.edgeFinset.card + 5 → Nonempty (G ≃g graphC5)) ∧
    (3 * n = 2 * G.edgeFinset.card + 6 →
      ∃ (u v : Fin 8), graphL.degree u = 2 ∧ graphL.degree v = 2 ∧
        Nonempty (G ≃g bridgeFin graphL graphL u v)) := by
  obtain ⟨m, H, hH, ⟨e⟩⟩ := h
  have hmn : n = m := by simpa using Fintype.card_congr e.toEquiv
  have he : G.edgeFinset.card = H.edgeFinset.card := edgeFinset_card_congr e
  have hc := hH.deficit_classify
  refine ⟨fun h4 => ?_, fun h5 => ?_, fun h6 => ?_⟩
  · obtain ⟨f⟩ := hc.1 (by omega); exact ⟨e.trans f⟩
  · obtain ⟨f⟩ := hc.2.1 (by omega); exact ⟨e.trans f⟩
  · obtain ⟨u, v, hu, hv, ⟨f⟩⟩ := hc.2.2 (by omega); exact ⟨u, v, hu, hv, ⟨e.trans f⟩⟩

private lemma cut_card_eq_deficit_of_3reg {n : ℕ} (G : SimpleGraph (Fin n))
    (h3 : ∀ v : Fin n, G.degree v = 3) (U : Finset (Fin n)) :
    3 * U.card = 2 * (innerEdges G U).card + (cutEdges G U).card := by
  have h := subset_deficit_eq G (fun v => (h3 v).le) U
  have h0 : ∑ v ∈ U, (3 - G.degree v) = 0 := Finset.sum_eq_zero fun v _ => by rw [h3 v]; rfl
  omega

private lemma cut_card_eq_sum_nb {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hdisj : Disjoint A B)
    (hcut_sub : ∀ a ∈ A, ∀ b, G.Adj a b → b ∉ A → b ∈ B) :
    (cutEdges G A).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hpart : cutEdges G A = B.biUnion (fun b => (G.neighborFinset b ∩ A).image fun a => s(a, b)) := by
    ext e; simp only [mem_cutEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨heG, a, ha, b, hbN, rfl⟩
      have hadj := mem_edgeFinset_adj.mp heG
      exact ⟨b, hcut_sub a ha b hadj hbN, a, ⟨hadj.symm, ha⟩, rfl⟩
    · rintro ⟨b, hbB, a, ⟨hadj, haA⟩, rfl⟩
      exact ⟨mem_edgeFinset_adj.mpr hadj.symm, a, haA, b, Finset.disjoint_left.mp hdisj.symm hbB, rfl⟩
  have hdisj_bi : Set.PairwiseDisjoint (B : Set _) (fun b => (G.neighborFinset b ∩ A).image fun a => s(a, b)) :=
    fun b₁ hb1 b₂ hb2 hne => Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨a₁, ha1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨a₂, ha2, heq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne h.symm
      · exact Finset.disjoint_left.mp hdisj (h ▸ (Finset.mem_inter.mp ha2).2) hb1
  rw [hpart, Finset.card_biUnion hdisj_bi]
  refine Finset.sum_congr rfl fun b hb => ?_
  refine Finset.card_image_of_injOn fun a₁ ha1 a₂ ha2 heq => ?_
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, _⟩
  · exact h
  · exact False.elim (Finset.disjoint_left.mp hdisj (h1 ▸ (Finset.mem_inter.mp ha1).2) hb)

private lemma nb_inter_card_split {n : ℕ} (G : SimpleGraph (Fin n)) (z : Fin n)
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hsub : G.neighborFinset z ⊆ A ∪ B) :
    (G.neighborFinset z ∩ A).card + (G.neighborFinset z ∩ B).card = G.degree z := by
  have hun : (G.neighborFinset z ∩ A) ∪ (G.neighborFinset z ∩ B) = G.neighborFinset z := by
    ext w; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases Finset.mem_union.mp (hsub h) with ha | hb
      · exact Or.inl ⟨h, ha⟩
      · exact Or.inr ⟨h, hb⟩
  have hdi : Disjoint (G.neighborFinset z ∩ A) (G.neighborFinset z ∩ B) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hdi, hun, SimpleGraph.card_neighborFinset_eq_degree]

private lemma edges_disj_union_ge {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (hd : Disjoint A B) :
    (innerEdges G A).card + (innerEdges G B).card + (cutEdges G A).card ≤ G.edgeFinset.card := by
  have h1 := edgeFinset_card_split G A
  have hsub : innerEdges G B ⊆ innerEdges G Aᶜ := fun e he =>
    mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1,
      fun z hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd.symm ((mem_innerEdges.mp he).2 z hz))⟩
  have hle := Finset.card_le_card hsub
  omega

private lemma ht_step_3reg_cut4_220 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u_a u_b u_c : Fin n) (S : Finset (Fin n)) (hS : S = {v, u_a, u_b, u_c})
    (hnab : u_a ≠ u_b) (hnac : u_a ≠ u_c) (hnbc : u_b ≠ u_c)
    (hv_ua : G.Adj v u_a) (hv_ub : G.Adj v u_b) (hv_uc : G.Adj v u_c)
    (hNv : G.neighborFinset v = {u_a, u_b, u_c})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hDKV : IsDifficult (induceFin G KV)) (hcut4 : (cutEdges G KV).card = 4)
    (hca : (G.neighborFinset u_a ∩ KV).card = 2)
    (hcb : (G.neighborFinset u_b ∩ KV).card = 2)
    (hcc : (G.neighborFinset u_c ∩ KV).card = 0)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hne_v_ua := G.ne_of_adj hv_ua
  have hne_v_ub := G.ne_of_adj hv_ub
  have hne_v_uc := G.ne_of_adj hv_uc
  have hno_ab : ¬ G.Adj u_a u_b := fun h => htf {v, u_a, u_b} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_b, hv_ua, hv_ub, h, rfl⟩)
  have hno_ac : ¬ G.Adj u_a u_c := fun h => htf {v, u_a, u_c} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_c, hv_ua, hv_uc, h, rfl⟩)
  have hno_bc : ¬ G.Adj u_b u_c := fun h => htf {v, u_b, u_c} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_b, u_c, hv_ub, hv_uc, h, rfl⟩)
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  have hK_eq_L : Nonempty (induceFin G KV ≃g graphL) :=
    hDKV.deficit_classify.1 (by rw [induceFin_edge_card]; omega)
  obtain ⟨eL⟩ := hK_eq_L
  have hKV_card : KV.card = 8 := by simpa using Fintype.card_congr eL.toEquiv
  have hmK : (innerEdges G KV).card = 10 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eL, graphL_edge_card]
  have hno_G2 : ∀ u ∈ ({u_a, u_b} : Finset (Fin n)), ∀ w ∈ Sᶜ \ KV, ¬ G.Adj u w := by
    intro u hu w hw hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with huE | huE
    · rw [huE] at hadj
      have hsub : insert v (insert w (G.neighborFinset u_a ∩ KV)) ⊆ G.neighborFinset u_a := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
        rcases hz with rfl | rfl | ⟨h, _⟩; exact hv_ua.symm; exact hadj; exact h
      have hvN : v ∉ insert w (G.neighborFinset u_a ∩ KV) := fun hm => by
        rcases Finset.mem_insert.mp hm with heq | hm'
        · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hw).1) (heq ▸ hS ▸ by simp)
        · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm').2)) (hS ▸ by simp)
      have hwN : w ∉ G.neighborFinset u_a ∩ KV := fun hm => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hm).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem hwN, hca,
        SimpleGraph.card_neighborFinset_eq_degree, h3 u_a] at hcard; omega
    · rw [huE] at hadj
      have hsub : insert v (insert w (G.neighborFinset u_b ∩ KV)) ⊆ G.neighborFinset u_b := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
        rcases hz with rfl | rfl | ⟨h, _⟩; exact hv_ub.symm; exact hadj; exact h
      have hvN : v ∉ insert w (G.neighborFinset u_b ∩ KV) := fun hm => by
        rcases Finset.mem_insert.mp hm with heq | hm'
        · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hw).1) (heq ▸ hS ▸ by simp)
        · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm').2)) (hS ▸ by simp)
      have hwN : w ∉ G.neighborFinset u_b ∩ KV := fun hm => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hm).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem hwN, hcb,
        SimpleGraph.card_neighborFinset_eq_degree, h3 u_b] at hcard; omega
  have hno_uc_K : ∀ z ∈ KV, ¬ G.Adj u_c z := fun z hz hadj => by
    have : z ∈ G.neighborFinset u_c ∩ KV := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_c z).mpr hadj, hz⟩
    rw [Finset.card_eq_zero.mp hcc] at this; exact Finset.notMem_empty _ this
  let R : Finset (Fin n) := (Sᶜ \ KV) ∪ {u_c}
  have hdisj_KR : Disjoint KV R := Finset.disjoint_left.mpr fun z hz hR => by
    rcases Finset.mem_union.mp hR with h | h
    · exact (Finset.mem_sdiff.mp h).2 hz
    · exact (Finset.mem_compl.mp (hKV_sub hz)) (Finset.mem_singleton.mp h ▸ hS ▸ by simp)
  have hR_cut_le1 : (cutEdges G R).card ≤ 1 := by
    have hsub : cutEdges G R ⊆ {s(u_c, v)} := fun e he => by
      obtain ⟨heG, a, haR, b, hbN, rfl⟩ := mem_cutEdges.mp he
      have hadj := mem_edgeFinset_adj.mp heG
      rcases Finset.mem_union.mp haR with haG2 | haC
      · by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have ha' : a ∈ ({u_a, u_b, u_c} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            rw [hS] at haG2; exact absurd (by simp only [Finset.mem_insert, Finset.mem_singleton] at ha' ⊢; rcases ha' with h | h | h <;> simp [h]) (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1)
          · exact absurd hadj.symm (hno_G2 b (hbE ▸ by simp) a haG2)
          · exact absurd hadj.symm (hno_G2 b (hbE ▸ by simp) a haG2)
          · exact absurd (hbE ▸ Finset.mem_union_right _ (Finset.mem_singleton_self u_c)) hbN
        · by_cases hbK : b ∈ KV
          · exact absurd hadj.symm (hno_KG2 b hbK a haG2)
          · exact absurd (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩)) hbN
      · have haE : a = u_c := Finset.mem_singleton.mp haC
        rw [haE] at hadj
        by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · simp [haE, hbE]
          · exact absurd (hbE ▸ hadj.symm) hno_ac
          · exact absurd (hbE ▸ hadj.symm) hno_bc
          · exact absurd (hbE ▸ hadj) (G.loopless.irrefl _)
        · by_cases hbK : b ∈ KV
          · exact absurd hadj (hno_uc_K b hbK)
          · exact absurd (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩)) hbN
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
  have hlamR : numDiffComps (induceFin G R) = 0 :=
    numDiffComps_eq_zero_of_deficit_lt_four (induceFin G R) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
      (by have h := cut_card_eq_deficit_of_3reg G h3 R; rw [induceFin_edge_card]; omega)
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hne_v_ua, hne_v_ub, hne_v_uc]),
      Finset.card_insert_of_notMem (by simp [hnab, hnac]), Finset.card_pair hnbc]
  have hn_eq : R.card + 11 = n := by
    have hd_uc : Disjoint (Sᶜ \ KV) {u_c} := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_compl.mp (Finset.mem_sdiff.mp h1).1) (Finset.mem_singleton.mp h2 ▸ hS ▸ by simp)
    have hRc : R.card = (Sᶜ \ KV).card + 1 := by
      show ((Sᶜ \ KV) ∪ {u_c}).card = _; rw [Finset.card_union_of_disjoint hd_uc, Finset.card_singleton]
    have hsp := Finset.card_sdiff_add_card_eq_card hKV_sub
    have hSC : Sᶜ.card + 4 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    omega
  have hIH_R := ih R.card (by omega) (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
  rw [hlamR, induceFin_edge_card] at hIH_R
  let p0 : Fin n := (KV.equivFin.symm (eL.symm 0)).1
  let p1 : Fin n := (KV.equivFin.symm (eL.symm 1)).1
  have hp0K : p0 ∈ KV := (KV.equivFin.symm (eL.symm 0)).2
  have hp1K : p1 ∈ KV := (KV.equivFin.symm (eL.symm 1)).2
  have hp01_ne : p0 ≠ p1 := fun h => by
    have := eL.symm.injective (KV.equivFin.symm.injective (Subtype.ext h)); exact absurd this (by decide)
  have hno_p01 : ¬ G.Adj p0 p1 := fun h => by
    have h' : graphL.Adj 0 1 := by
      have h1 : (induceFin G KV).Adj (eL.symm 0) (eL.symm 1) := h
      simpa using eL.map_adj_iff.mpr h1
    simp [graphL_adj_iff] at h'
  have hp_deg3 : ∀ (i : Fin 8), i = 0 ∨ i = 1 →
      ∀ s ∈ S, ¬ G.Adj (KV.equivFin.symm (eL.symm i)).1 s := fun i hi s hs hadj => by
    let p := (KV.equivFin.symm (eL.symm i)).1
    have hpK : p ∈ KV := (KV.equivFin.symm (eL.symm i)).2
    have hsub := induceFin_degree_eq_sub_cut G KV p hpK
    have hd_eq : (induceFin G KV).degree (KV.equivFin ⟨p, hpK⟩) = 3 := by
      have heq : KV.equivFin ⟨p, hpK⟩ = eL.symm i := by simp [p]
      rw [heq, ← degree_congr eL (eL.symm i), eL.apply_symm_apply]
      exact (graphL_degree_two_iff i).2.mpr (by rcases hi with rfl | rfl <;> simp)
    have hge1 : 1 ≤ (G.neighborFinset p ∩ KVᶜ).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G p s).mpr hadj, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) hs⟩⟩
    have := h3 p; omega
  obtain ⟨IR, hIRsub, hIRind, hIRcard⟩ := indep_of_induceFin (G := G) R
  let I₀ : Finset (Fin n) := {u_a, u_b, p0, p1}
  have hI₀_card : I₀.card = 4 := by
    have h1 : u_a ≠ p0 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp0K))) (hS ▸ by simp)
    have h2 : u_a ≠ p1 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp1K))) (hS ▸ by simp)
    have h3' : u_b ≠ p0 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp0K))) (hS ▸ by simp)
    have h4 : u_b ≠ p1 := fun h => (Finset.mem_compl.mp (hKV_sub (h ▸ hp1K))) (hS ▸ by simp)
    rw [Finset.card_insert_of_notMem (by simp [hnab, h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3', h4]), Finset.card_pair hp01_ne]
  have hI₀_ind : IsIndep G I₀ := fun x hx y hy hadj => by
    simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxE | hxE | hxE | hxE <;> rcases hy with hyE | hyE | hyE | hyE
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [hxE, hyE] at hadj; exact hno_ab hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_a (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_a (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hno_ab hadj.symm
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_b (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_b (hS ▸ by simp) hadj.symm
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_a (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 0 (Or.inl rfl) u_b (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
    · rw [hxE, hyE] at hadj; exact hno_p01 hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_a (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact hp_deg3 1 (Or.inr rfl) u_b (hS ▸ by simp) hadj
    · rw [hxE, hyE] at hadj; exact hno_p01 hadj.symm
    · rw [hxE, hyE] at hadj; exact G.loopless.irrefl _ hadj
  have hdisj_I0R : Disjoint I₀ R := Finset.disjoint_left.mpr fun z hz hR => by
    simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rcases Finset.mem_union.mp hR with h | h
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (hS ▸ by simp)
      · exact hnac (Finset.mem_singleton.mp h)
    · rcases Finset.mem_union.mp hR with h | h
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (hS ▸ by simp)
      · exact hnbc (Finset.mem_singleton.mp h)
    · exact Finset.disjoint_left.mp hdisj_KR hp0K hR
    · exact Finset.disjoint_left.mp hdisj_KR hp1K hR
  have halpha : 4 + indepNum (induceFin G R) ≤ indepNum G := by
    have h := indep_add_finset_disj G I₀ R hdisj_I0R hI₀_ind fun x hx y hy hadj => by
      simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxE | hxE | hxE | hxE
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_G2 u_a (by simp) y h hadj
        · exact hno_ac (Finset.mem_singleton.mp h ▸ hadj)
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_G2 u_b (by simp) y h hadj
        · exact hno_bc (Finset.mem_singleton.mp h ▸ hadj)
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_KG2 p0 hp0K y h hadj
        · exact hno_uc_K p0 hp0K (Finset.mem_singleton.mp h ▸ hadj.symm)
      · rw [hxE] at hadj; rcases Finset.mem_union.mp hy with h | h
        · exact hno_KG2 p1 hp1K y h hadj
        · exact hno_uc_K p1 hp1K (Finset.mem_singleton.mp h ▸ hadj.symm)
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 7 ≤ G.edgeFinset.card := by
    have hVedges : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_edgeFinset_adj.mpr (by assumption)
    have hVcard : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))).card = 3 := by
      have h1 : s(v, u_a) ≠ s(v, u_b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnab h2; exact hne_v_ub h1
      have h2 : s(v, u_a) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnac h2; exact hne_v_uc h1
      have h3' : s(v, u_b) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnbc h2; exact hne_v_uc h1
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
    have hsub : innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV ∪ {s(v, u_a), s(v, u_b), s(v, u_c)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) hVedges
    have hd_KR : Disjoint (innerEdges G KV) (innerEdges G R) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      exact Finset.disjoint_left.mp hdisj_KR ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)) ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
    have hd_KC : Disjoint (innerEdges G KV ∪ innerEdges G R) (cutEdges G KV) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · exact Finset.disjoint_left.mp hdisj_KR haK ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _))
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G R ∪ cutEdges G KV) {s(v, u_a), s(v, u_b), s(v, u_c)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h | h
          · exact (Finset.mem_compl.mp (hKV_sub ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
          · rcases Finset.mem_union.mp ((mem_innerEdges.mp h).2 v hv_in) with hr | hr
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hr).1) (hS ▸ by simp)
            · exact hne_v_uc (Finset.mem_singleton.mp hr)
        · obtain ⟨_, a, haK, b, _, heq⟩ := mem_cutEdges.mp h1
          rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
          · exact (Finset.mem_compl.mp (hKV_sub (hvE ▸ haK))) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2 | h2
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
            · rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_KC,
      Finset.card_union_of_disjoint hd_KR, hcut4, hVcard] at hcard
    omega
  omega

private lemma ht_step_3reg_cut4_211 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u_a u_b u_c : Fin n) (S : Finset (Fin n)) (hS : S = {v, u_a, u_b, u_c})
    (hnab : u_a ≠ u_b) (hnac : u_a ≠ u_c) (hnbc : u_b ≠ u_c)
    (hv_ua : G.Adj v u_a) (hv_ub : G.Adj v u_b) (hv_uc : G.Adj v u_c)
    (hNv : G.neighborFinset v = {u_a, u_b, u_c})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hDKV : IsDifficult (induceFin G KV)) (hcut4 : (cutEdges G KV).card = 4)
    (hd2_K : ∀ z (hz : z ∈ KV), ∀ s ∈ S, G.Adj z s → (induceFin G KV).degree (KV.equivFin ⟨z, hz⟩) = 2)
    (hca : (G.neighborFinset u_a ∩ KV).card = 2)
    (hcb : (G.neighborFinset u_b ∩ KV).card = 1)
    (hcc : (G.neighborFinset u_c ∩ KV).card = 1)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hne_v_ua := G.ne_of_adj hv_ua
  have hne_v_ub := G.ne_of_adj hv_ub
  have hne_v_uc := G.ne_of_adj hv_uc
  have hno_ab : ¬ G.Adj u_a u_b := fun h => htf {v, u_a, u_b} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_b, hv_ua, hv_ub, h, rfl⟩)
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  obtain ⟨eL⟩ := hDKV.deficit_classify.1 (by rw [induceFin_edge_card]; omega)
  have hKV_card : KV.card = 8 := by simpa using Fintype.card_congr eL.toEquiv
  have hmK : (innerEdges G KV).card = 10 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eL, graphL_edge_card]
  let G₂ : Finset (Fin n) := Sᶜ \ KV
  have hG2_cut_eq : (cutEdges G G₂).card = 2 := by
    have hnb_S_split : ∀ u ∈ ({u_a, u_b, u_c} : Finset (Fin n)),
        (G.neighborFinset u ∩ KV).card + (G.neighborFinset u ∩ G₂).card = 2 := fun u hu => by
      have hno_u : ∀ s ∈ ({u_a, u_b, u_c} : Finset _), ¬ G.Adj u s := fun s hs hadj => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hs
        have huv : G.Adj v u := by rcases hu with rfl | rfl | rfl <;> assumption
        have hsv : G.Adj v s := by rcases hs with rfl | rfl | rfl <;> assumption
        exact htf {v, u, s} (SimpleGraph.is3Clique_iff.mpr ⟨v, u, s, huv, hsv, hadj, rfl⟩)
      have hsub : G.neighborFinset u ⊆ {v} ∪ (KV ∪ G₂) := fun w hw => by
        by_cases hwS : w ∈ S
        · rw [hS] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
          rcases hwS with rfl | rfl | rfl | rfl
          · simp
          · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
          · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
          · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
        · by_cases hwK : w ∈ KV
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hwK)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hwS, hwK⟩))
      have hd1 : Disjoint ({v} : Finset _) (KV ∪ G₂) := Finset.disjoint_left.mpr fun z hz h => by
        have hzE := Finset.mem_singleton.mp hz; rw [hzE] at h
        rcases Finset.mem_union.mp h with h' | h'
        · exact (Finset.mem_compl.mp (hKV_sub h')) (hS ▸ by simp)
        · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) (hS ▸ by simp)
      have hsp := nb_inter_card_split G u {v} (KV ∪ G₂) hd1 hsub
      have hv_in : G.neighborFinset u ∩ {v} = {v} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> exact (by assumption : G.Adj v _).symm
      have hd_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
      have hun_KG2 : G.neighborFinset u ∩ (KV ∪ G₂) = (G.neighborFinset u ∩ KV) ∪ (G.neighborFinset u ∩ G₂) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
      rw [hv_in, Finset.card_singleton, hun_KG2,
        Finset.card_union_of_disjoint (hd_KG2.mono Finset.inter_subset_right Finset.inter_subset_right), h3 u] at hsp
      omega
    have hG2_sum := cut_card_eq_sum_nb G G₂ {u_a, u_b, u_c}
      (Finset.disjoint_left.mpr fun z hz h => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1)
        (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; exact Or.inr h))
      (fun a ha b hadj hbN => by
        by_contra hbU
        by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have ha' : a ∈ ({u_a, u_b, u_c} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1)
              (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha' ⊢; exact Or.inr ha')
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
        · by_cases hbK : b ∈ KV
          · exact hno_KG2 b hbK a ha hadj.symm
          · exact hbN (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩))
    rw [hG2_sum, Finset.sum_insert (by simp [hnab, hnac]), Finset.sum_insert (by simp [hnbc]), Finset.sum_singleton]
    have ha2 := hnb_S_split u_a (by simp)
    have hb2 := hnb_S_split u_b (by simp)
    have hc2 := hnb_S_split u_c (by simp)
    omega
  have hub_G2_card : (G.neighborFinset u_b ∩ G₂).card = 1 := by
    have hno_u : ∀ s ∈ ({u_a, u_b, u_c} : Finset _), ¬ G.Adj u_b s := fun s hs hadj => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have hsv : G.Adj v s := by rcases hs with rfl | rfl | rfl <;> assumption
      exact htf {v, u_b, s} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_b, s, hv_ub, hsv, hadj, rfl⟩)
    have hsub : G.neighborFinset u_b ⊆ {v} ∪ (KV ∪ G₂) := fun w hw => by
      by_cases hwS : w ∈ S
      · rw [hS] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with hwE | hwE | hwE | hwE
        · simp [hwE]
        · exact absurd (hwE ▸ (SimpleGraph.mem_neighborFinset G u_b w).mp hw) (hno_u _ (by simp))
        · exact absurd (hwE ▸ (SimpleGraph.mem_neighborFinset G u_b w).mp hw) (hno_u _ (by simp))
        · exact absurd (hwE ▸ (SimpleGraph.mem_neighborFinset G u_b w).mp hw) (hno_u _ (by simp))
      · by_cases hwK : w ∈ KV
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hwK)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hwS, hwK⟩))
    have hd1 : Disjoint ({v} : Finset _) (KV ∪ G₂) := Finset.disjoint_left.mpr fun z hz h => by
      rw [Finset.mem_singleton.mp hz] at h
      rcases Finset.mem_union.mp h with h' | h'
      · exact (Finset.mem_compl.mp (hKV_sub h')) (hS ▸ by simp)
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) (hS ▸ by simp)
    have hsp := nb_inter_card_split G u_b {v} (KV ∪ G₂) hd1 hsub
    have hv_in : G.neighborFinset u_b ∩ {v} = {v} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hv_ub.symm, h⟩⟩
    have hd_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hun_KG2 : G.neighborFinset u_b ∩ (KV ∪ G₂) = (G.neighborFinset u_b ∩ KV) ∪ (G.neighborFinset u_b ∩ G₂) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [hv_in, Finset.card_singleton, hun_KG2,
      Finset.card_union_of_disjoint (hd_KG2.mono Finset.inter_subset_right Finset.inter_subset_right), h3 u_b] at hsp
    omega
  obtain ⟨w₁, hw1_eq⟩ := Finset.card_eq_one.mp hub_G2_card
  have hw1_mem : w₁ ∈ G.neighborFinset u_b ∩ G₂ := hw1_eq ▸ Finset.mem_singleton_self w₁
  have hw1_G2 : w₁ ∈ G₂ := (Finset.mem_inter.mp hw1_mem).2
  have hw1_adj : G.Adj u_b w₁ := (SimpleGraph.mem_neighborFinset G u_b w₁).mp (Finset.mem_inter.mp hw1_mem).1
  let R : Finset (Fin n) := G₂.erase w₁
  have hR_cut_le3 : (cutEdges G R).card ≤ 3 := by
    have hsub : cutEdges G R ⊆ (cutEdges G G₂).erase s(w₁, u_b) ∪ (G.neighborFinset w₁ ∩ R).image (fun z => s(w₁, z)) := fun e he => by
      obtain ⟨heG, a, haR, b, hbN, rfl⟩ := mem_cutEdges.mp he
      have hadj := mem_edgeFinset_adj.mp heG
      have haG2 : a ∈ G₂ := Finset.mem_of_mem_erase haR
      by_cases hb_w : b = w₁
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w₁ a).mpr (hb_w ▸ hadj.symm), haR⟩, by rw [hb_w, Sym2.eq_swap]⟩)
      · have hbG2 : b ∉ G₂ := fun h => hbN (Finset.mem_erase.mpr ⟨hb_w, h⟩)
        refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun heq => ?_, mem_cutEdges.mpr ⟨heG, a, haG2, b, hbG2, rfl⟩⟩)
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (Finset.mem_erase.mp haR).1 h1
        · exact hb_w h2
    have hcut_in : s(w₁, u_b) ∈ cutEdges G G₂ :=
      mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hw1_adj.symm, w₁, hw1_G2, u_b,
        fun hm => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hm).1) (hS ▸ by simp), rfl⟩
    have hw1_R_le2 : (G.neighborFinset w₁ ∩ R).card ≤ 2 := by
      have hins : insert u_b (G.neighborFinset w₁ ∩ R) ⊆ G.neighborFinset w₁ := fun z hz => by
        rcases Finset.mem_insert.mp hz with hzE | h
        · rw [hzE]; exact (SimpleGraph.mem_neighborFinset G w₁ u_b).mpr hw1_adj.symm
        · exact (Finset.mem_inter.mp h).1
      have hubN : u_b ∉ G.neighborFinset w₁ ∩ R := fun hm =>
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hm).2)).1) (hS ▸ by simp)
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hubN, SimpleGraph.card_neighborFinset_eq_degree, h3 w₁] at hc; omega
    calc (cutEdges G R).card
        ≤ ((cutEdges G G₂).erase s(w₁, u_b)).card + ((G.neighborFinset w₁ ∩ R).image (fun z => s(w₁, z))).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ 1 + 2 := Nat.add_le_add (by rw [Finset.card_erase_of_mem hcut_in, hG2_cut_eq]) (Finset.card_image_le.trans hw1_R_le2)
      _ = 3 := rfl
  have hlamR : numDiffComps (induceFin G R) = 0 :=
    numDiffComps_eq_zero_of_deficit_lt_four (induceFin G R) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
      (by have h := cut_card_eq_deficit_of_3reg G h3 R; rw [induceFin_edge_card]; omega)
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hne_v_ua, hne_v_ub, hne_v_uc]),
      Finset.card_insert_of_notMem (by simp [hnab, hnac]), Finset.card_pair hnbc]
  have hn_eq : R.card + 13 = n := by
    have hRc : R.card + 1 = G₂.card := Finset.card_erase_add_one hw1_G2
    have hsp := Finset.card_sdiff_add_card_eq_card hKV_sub
    have hSC : Sᶜ.card + 4 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    change G₂.card + KV.card = Sᶜ.card at hsp; omega
  have hIH_R := ih R.card (by omega) (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
  rw [hlamR, induceFin_edge_card] at hIH_R
  let T : Finset (Fin n) := (G.neighborFinset u_a ∪ G.neighborFinset u_b) ∩ KV
  have hT_le3 : T.card ≤ 3 := by
    have hsub : T ⊆ (G.neighborFinset u_a ∩ KV) ∪ (G.neighborFinset u_b ∩ KV) := fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_union.mp h1 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, h2⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  let T' : Finset (Fin 8) := T.attach.image fun z => eL (KV.equivFin ⟨z.1, (Finset.mem_inter.mp z.2).2⟩)
  have hT'_le3 : T'.card ≤ 3 := Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hT_le3)
  have hT'_deg2 : ∀ i ∈ T', graphL.degree i = 2 := fun i hi => by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
    rw [degree_congr eL]
    obtain ⟨hnb, hzK⟩ := Finset.mem_inter.mp z.2
    rcases Finset.mem_union.mp hnb with h | h
    · exact hd2_K z.1 hzK u_a (hS ▸ by simp) ((SimpleGraph.mem_neighborFinset G u_a z.1).mp h).symm
    · exact hd2_K z.1 hzK u_b (hS ▸ by simp) ((SimpleGraph.mem_neighborFinset G u_b z.1).mp h).symm
  obtain ⟨JL, hJLdisj, hJLind, hJLcard⟩ := graphL_delete_three_deg2 T' hT'_le3 hT'_deg2
  let IK : Finset (Fin n) := JL.image fun i => (KV.equivFin.symm (eL.symm i)).1
  have hIK_sub : IK ⊆ KV := fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (KV.equivFin.symm (eL.symm i)).2
  have hIK_disj_T : Disjoint IK T := Finset.disjoint_left.mpr fun z hz hT => by
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hz
    have heq' : eL (KV.equivFin ⟨z, (Finset.mem_inter.mp hT).2⟩) = i := by
      have : KV.equivFin ⟨z, (Finset.mem_inter.mp hT).2⟩ = eL.symm i :=
        KV.equivFin.symm.injective (Subtype.ext (by simpa using heq.symm))
      rw [this, eL.apply_symm_apply]
    exact Finset.disjoint_left.mp hJLdisj hi (heq' ▸ Finset.mem_image.mpr ⟨⟨z, hT⟩, Finset.mem_attach _ _, rfl⟩)
  have hIK_ind : IsIndep G IK := fun x hx y hy hadj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hJLind i hi j hj (eL.symm.map_adj_iff.mp hadj)
  have hIK_card : IK.card = 3 :=
    (Finset.card_image_of_injective _ fun _ _ h => eL.symm.injective (KV.equivFin.symm.injective (Subtype.ext h))).trans hJLcard
  have hno_ua_R : ∀ w ∈ R, ¬ G.Adj u_a w := fun w hw hadj => by
    have hwG2 : w ∈ G₂ := Finset.mem_of_mem_erase hw
    have hsub : insert v (insert w (G.neighborFinset u_a ∩ KV)) ⊆ G.neighborFinset u_a := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
      rcases hz with rfl | rfl | ⟨h, _⟩; exact hv_ua.symm; exact hadj; exact h
    have hvN : v ∉ insert w (G.neighborFinset u_a ∩ KV) := fun hm => by
      rcases Finset.mem_insert.mp hm with heq | hm'
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hwG2).1) (heq ▸ hS ▸ by simp)
      · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm').2)) (hS ▸ by simp)
    have hwN : w ∉ G.neighborFinset u_a ∩ KV := fun hm => (Finset.mem_sdiff.mp hwG2).2 (Finset.mem_inter.mp hm).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem hwN, hca,
      SimpleGraph.card_neighborFinset_eq_degree, h3 u_a] at hcard; omega
  have hno_ub_R : ∀ w ∈ R, ¬ G.Adj u_b w := fun w hw hadj => by
    have hw' : w ∈ G.neighborFinset u_b ∩ G₂ := Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G u_b w).mpr hadj, Finset.mem_of_mem_erase hw⟩
    rw [hw1_eq, Finset.mem_singleton] at hw'
    exact (Finset.mem_erase.mp hw).1 hw'
  let I₀ : Finset (Fin n) := {u_a, u_b} ∪ IK
  have hdisj_uIK : Disjoint ({u_a, u_b} : Finset _) IK := Finset.disjoint_left.mpr fun z hz hIK => by
    have := hKV_sub (hIK_sub hIK)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (Finset.mem_compl.mp this) (hS ▸ by simp)
  have hI₀_card : I₀.card = 5 := by
    rw [Finset.card_union_of_disjoint hdisj_uIK, Finset.card_pair hnab, hIK_card]
  have hI₀_ind : IsIndep G I₀ := fun x hx y hy hadj => by
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hno_ab hadj
      · exact hno_ab hadj.symm
      · exact G.loopless.irrefl _ hadj
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxE | hxE
      · exact Finset.disjoint_left.mp hIK_disj_T hy (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u_a y).mpr (hxE ▸ hadj)), hIK_sub hy⟩)
      · exact Finset.disjoint_left.mp hIK_disj_T hy (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u_b y).mpr (hxE ▸ hadj)), hIK_sub hy⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with hyE | hyE
      · exact Finset.disjoint_left.mp hIK_disj_T hx (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u_a x).mpr (hyE ▸ hadj.symm)), hIK_sub hx⟩)
      · exact Finset.disjoint_left.mp hIK_disj_T hx (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G u_b x).mpr (hyE ▸ hadj.symm)), hIK_sub hx⟩)
    · exact hIK_ind x hx y hy hadj
  have hdisj_I0R : Disjoint I₀ R := Finset.disjoint_left.mpr fun z hz hR => by
    have hzG2 : z ∈ G₂ := Finset.mem_of_mem_erase hR
    rcases Finset.mem_union.mp hz with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hzG2).1) (hS ▸ by simp)
    · exact (Finset.mem_sdiff.mp hzG2).2 (hIK_sub h)
  have halpha : 5 + indepNum (induceFin G R) ≤ indepNum G := by
    have h := indep_add_finset_disj G I₀ R hdisj_I0R hI₀_ind fun x hx y hy hadj => by
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxE | hxE
        · exact hno_ua_R y hy (hxE ▸ hadj)
        · exact hno_ub_R y hy (hxE ▸ hadj)
      · exact hno_KG2 x (hIK_sub hx) y (Finset.mem_of_mem_erase hy) hadj
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 9 ≤ G.edgeFinset.card := by
    have hdisj_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hsub_RK : innerEdges G R ⊆ innerEdges G G₂ := fun e he =>
      mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => Finset.mem_of_mem_erase ((mem_innerEdges.mp he).2 z hz)⟩
    have hm_G2_ge := Finset.card_le_card hsub_RK
    have hVedges : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_edgeFinset_adj.mpr (by assumption)
    have hVcard : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))).card = 3 := by
      have h1 : s(v, u_a) ≠ s(v, u_b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnab h2; exact hne_v_ub h1
      have h2 : s(v, u_a) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnac h2; exact hne_v_uc h1
      have h3' : s(v, u_b) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnbc h2; exact hne_v_uc h1
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
    have hd_KG2 : Disjoint (innerEdges G KV) (innerEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)) ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
    have hd_C1 : Disjoint (innerEdges G KV ∪ innerEdges G G₂) (cutEdges G KV) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · exact Finset.disjoint_left.mp hdisj_KG2 haK ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _))
    have hd_C2 : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV) (cutEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haG2, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _)) haG2
        · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · obtain ⟨he_pq, p, hpK, q, _, heq⟩ := mem_cutEdges.mp h1
        rcases Sym2.eq_iff.mp heq with ⟨hpE, _⟩ | ⟨hpE, _⟩
        · exact Finset.disjoint_left.mp hdisj_KG2 (hpE ▸ hpK) haG2
        · have hadj_pq : G.Adj p q := mem_edgeFinset_adj.mp (heq ▸ he_pq)
          have hqE : a = q ∧ b = p := (Sym2.eq_iff.mp heq).resolve_left (fun h => Finset.disjoint_left.mp hdisj_KG2 (h.1 ▸ hpK) haG2)
          exact hno_KG2 p hpK a haG2 (hqE.1 ▸ hadj_pq)
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂) {s(v, u_a), s(v, u_b), s(v, u_c)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1
          · rcases Finset.mem_union.mp h1 with h | h
            · exact (Finset.mem_compl.mp (hKV_sub ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ((mem_innerEdges.mp h).2 v hv_in)).1) (hS ▸ by simp)
          · obtain ⟨_, a, haK, _, _, heq⟩ := mem_cutEdges.mp h1
            rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
            · exact (Finset.mem_compl.mp (hKV_sub (hvE ▸ haK))) (hS ▸ by simp)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
        · obtain ⟨_, a, haG2, _, _, heq⟩ := mem_cutEdges.mp h1
          rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
          · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp (hvE ▸ haG2)).1) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
    have hsub : innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂ ∪ {s(v, u_a), s(v, u_b), s(v, u_c)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) (fun _ h => (mem_cutEdges.mp h).1)) hVedges
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_C2,
      Finset.card_union_of_disjoint hd_C1, Finset.card_union_of_disjoint hd_KG2,
      hcut4, hG2_cut_eq, hVcard] at hcard
    omega
  omega

private lemma ht_step_3reg_cut5_221 {n : ℕ} {G : SimpleGraph (Fin n)}
    (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u_a u_b u_c : Fin n) (S : Finset (Fin n)) (hS : S = {v, u_a, u_b, u_c})
    (hnab : u_a ≠ u_b) (hnac : u_a ≠ u_c) (hnbc : u_b ≠ u_c)
    (hv_ua : G.Adj v u_a) (hv_ub : G.Adj v u_b) (hv_uc : G.Adj v u_c)
    (hNv : G.neighborFinset v = {u_a, u_b, u_c})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hK_nb_le1 : ∀ z ∈ KV, (G.neighborFinset z ∩ KVᶜ).card ≤ 1)
    (hDKV : IsDifficult (induceFin G KV)) (hcut5 : (cutEdges G KV).card = 5)
    (hca : (G.neighborFinset u_a ∩ KV).card = 2)
    (hcb : (G.neighborFinset u_b ∩ KV).card = 2)
    (hcc : (G.neighborFinset u_c ∩ KV).card = 1)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hne_v_ua := G.ne_of_adj hv_ua
  have hne_v_ub := G.ne_of_adj hv_ub
  have hne_v_uc := G.ne_of_adj hv_uc
  have hno_ac : ¬ G.Adj u_a u_c := fun h => htf {v, u_a, u_c} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_a, u_c, hv_ua, hv_uc, h, rfl⟩)
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  obtain ⟨eC⟩ := hDKV.deficit_classify.2.1 (by rw [induceFin_edge_card]; omega)
  have hKV_card : KV.card = 5 := by simpa using Fintype.card_congr eC.toEquiv
  have hmK : (innerEdges G KV).card = 5 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eC, graphC5_edge_card]
  let G₂ : Finset (Fin n) := Sᶜ \ KV
  have hdisj_KG2 : Disjoint KV G₂ := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
  have hnb_S_split : ∀ u ∈ ({u_a, u_b, u_c} : Finset (Fin n)),
      (G.neighborFinset u ∩ KV).card + (G.neighborFinset u ∩ G₂).card = 2 := fun u hu => by
    have hno_u : ∀ s ∈ ({u_a, u_b, u_c} : Finset _), ¬ G.Adj u s := fun s hs hadj => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hs
      have huv : G.Adj v u := by rcases hu with rfl | rfl | rfl <;> assumption
      have hsv : G.Adj v s := by rcases hs with rfl | rfl | rfl <;> assumption
      exact htf {v, u, s} (SimpleGraph.is3Clique_iff.mpr ⟨v, u, s, huv, hsv, hadj, rfl⟩)
    have hsub : G.neighborFinset u ⊆ {v} ∪ (KV ∪ G₂) := fun w hw => by
      by_cases hwS : w ∈ S
      · rw [hS] at hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
        rcases hwS with rfl | rfl | rfl | rfl
        · simp
        · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
        · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
        · exact absurd ((SimpleGraph.mem_neighborFinset G u _).mp hw) (hno_u _ (by simp))
      · by_cases hwK : w ∈ KV
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hwK)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hwS, hwK⟩))
    have hd1 : Disjoint ({v} : Finset _) (KV ∪ G₂) := Finset.disjoint_left.mpr fun z hz h => by
      rw [Finset.mem_singleton.mp hz] at h
      rcases Finset.mem_union.mp h with h' | h'
      · exact (Finset.mem_compl.mp (hKV_sub h')) (hS ▸ by simp)
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h').1) (hS ▸ by simp)
    have hsp := nb_inter_card_split G u {v} (KV ∪ G₂) hd1 hsub
    have hv_in : G.neighborFinset u ∩ {v} = {v} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [h]; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> exact (by assumption : G.Adj v _).symm
    have hun_KG2 : G.neighborFinset u ∩ (KV ∪ G₂) = (G.neighborFinset u ∩ KV) ∪ (G.neighborFinset u ∩ G₂) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [hv_in, Finset.card_singleton, hun_KG2,
      Finset.card_union_of_disjoint (hdisj_KG2.mono Finset.inter_subset_right Finset.inter_subset_right), h3 u] at hsp
    omega
  have hG2_cut_eq : (cutEdges G G₂).card = 1 := by
    have hG2_sum := cut_card_eq_sum_nb G G₂ {u_a, u_b, u_c}
      (Finset.disjoint_left.mpr fun z hz h => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hz).1)
        (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; exact Or.inr h))
      (fun a ha b hadj hbN => by
        by_contra hbU
        by_cases hbS : b ∈ S
        · rw [hS] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have ha' : a ∈ ({u_a, u_b, u_c} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1)
              (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha' ⊢; exact Or.inr ha')
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
          · exact hbU (by simp [hbE])
        · by_cases hbK : b ∈ KV
          · exact hno_KG2 b hbK a ha hadj.symm
          · exact hbN (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbS, hbK⟩))
    rw [hG2_sum, Finset.sum_insert (by simp [hnab, hnac]), Finset.sum_insert (by simp [hnbc]), Finset.sum_singleton]
    have ha2 := hnb_S_split u_a (by simp)
    have hb2 := hnb_S_split u_b (by simp)
    have hc2 := hnb_S_split u_c (by simp)
    omega
  have huc_G2_card : (G.neighborFinset u_c ∩ G₂).card = 1 := by have := hnb_S_split u_c (by simp); omega
  have hua_G2_0 : (G.neighborFinset u_a ∩ G₂).card = 0 := by have := hnb_S_split u_a (by simp); omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp huc_G2_card
  have hw_mem : w ∈ G.neighborFinset u_c ∩ G₂ := hw_eq ▸ Finset.mem_singleton_self w
  have hw_G2 : w ∈ G₂ := (Finset.mem_inter.mp hw_mem).2
  have hw_adj : G.Adj u_c w := (SimpleGraph.mem_neighborFinset G u_c w).mp (Finset.mem_inter.mp hw_mem).1
  let R : Finset (Fin n) := G₂.erase w
  have hR_cut_le2 : (cutEdges G R).card ≤ 2 := by
    have hsub : cutEdges G R ⊆ (G.neighborFinset w ∩ R).image (fun z => s(w, z)) := fun e he => by
      obtain ⟨heG, a, haR, b, hbN, rfl⟩ := mem_cutEdges.mp he
      have hadj := mem_edgeFinset_adj.mp heG
      have haG2 : a ∈ G₂ := Finset.mem_of_mem_erase haR
      by_cases hb_w : b = w
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G w a).mpr (hb_w ▸ hadj.symm), haR⟩, by rw [hb_w, Sym2.eq_swap]⟩
      · have hbG2 : b ∉ G₂ := fun h => hbN (Finset.mem_erase.mpr ⟨hb_w, h⟩)
        have hcut_in : s(a, b) ∈ cutEdges G G₂ := mem_cutEdges.mpr ⟨heG, a, haG2, b, hbG2, rfl⟩
        have hwu : s(w, u_c) ∈ cutEdges G G₂ := mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr hw_adj.symm, w, hw_G2, u_c,
          fun hm => (Finset.mem_compl.mp (Finset.mem_sdiff.mp hm).1) (hS ▸ by simp), rfl⟩
        obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hG2_cut_eq
        have heq : s(a, b) = s(w, u_c) := by rw [he0, Finset.mem_singleton] at hcut_in hwu; exact hcut_in.trans hwu.symm
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 (Finset.mem_erase.mp haR).1
        · exact absurd (h2 ▸ hw_G2) hbG2
    have hw_R_le2 : (G.neighborFinset w ∩ R).card ≤ 2 := by
      have hins : insert u_c (G.neighborFinset w ∩ R) ⊆ G.neighborFinset w := fun z hz => by
        rcases Finset.mem_insert.mp hz with hzE | h
        · rw [hzE]; exact (SimpleGraph.mem_neighborFinset G w u_c).mpr hw_adj.symm
        · exact (Finset.mem_inter.mp h).1
      have hucN : u_c ∉ G.neighborFinset w ∩ R := fun hm =>
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (Finset.mem_inter.mp hm).2)).1) (hS ▸ by simp)
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hucN, SimpleGraph.card_neighborFinset_eq_degree, h3 w] at hc; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hw_R_le2)
  have hlamR : numDiffComps (induceFin G R) = 0 :=
    numDiffComps_eq_zero_of_deficit_lt_four (induceFin G R) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
      (by have h := cut_card_eq_deficit_of_3reg G h3 R; rw [induceFin_edge_card]; omega)
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [hne_v_ua, hne_v_ub, hne_v_uc]),
      Finset.card_insert_of_notMem (by simp [hnab, hnac]), Finset.card_pair hnbc]
  have hn_eq : R.card + 10 = n := by
    have hRc : R.card + 1 = G₂.card := Finset.card_erase_add_one hw_G2
    have hsp := Finset.card_sdiff_add_card_eq_card hKV_sub
    have hSC : Sᶜ.card + 4 = n := by
      have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
    change G₂.card + KV.card = Sᶜ.card at hsp; omega
  have hIH_R := ih R.card (by omega) (induceFin G R)
    (induceFin_cliqueFree R htf) (fun i => (induceFin_degree_le R i).trans (h3 _).le)
  rw [hlamR, induceFin_edge_card] at hIH_R
  let IK : Finset (Fin n) := G.neighborFinset u_b ∩ KV
  have hIK_ind : IsIndep G IK := fun x hx y hy hadj => by
    have hbx := (SimpleGraph.mem_neighborFinset G u_b x).mp (Finset.mem_inter.mp hx).1
    have hby := (SimpleGraph.mem_neighborFinset G u_b y).mp (Finset.mem_inter.mp hy).1
    exact htf {u_b, x, y} (SimpleGraph.is3Clique_iff.mpr ⟨u_b, x, y, hbx, hby, hadj, rfl⟩)
  have hno_s_IK : ∀ s ∈ ({u_a, u_c} : Finset (Fin n)), ∀ z ∈ IK, ¬ G.Adj s z := fun s hs z hz hadj => by
    have hzK : z ∈ KV := (Finset.mem_inter.mp hz).2
    have hbz := (SimpleGraph.mem_neighborFinset G u_b z).mp (Finset.mem_inter.mp hz).1
    have hne_sb : s ≠ u_b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl; exact hnab; exact hnbc.symm
    have hsub : ({s, u_b} : Finset _) ⊆ G.neighborFinset z ∩ KVᶜ := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with htE | htE
      · rw [htE]; refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z s).mpr hadj.symm, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with hsE | hsE <;> (rw [hS, hsE]; simp)
      · rw [htE]; exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z u_b).mpr hbz.symm, Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (hS ▸ by simp)⟩
    have hc := (Finset.card_pair hne_sb).symm.le.trans ((Finset.card_le_card hsub).trans (hK_nb_le1 z hzK))
    omega
  let I₀ : Finset (Fin n) := {u_a, u_c} ∪ IK
  have hd_uIK : Disjoint ({u_a, u_c} : Finset _) IK := Finset.disjoint_left.mpr fun z hz hIK => by
    have := hKV_sub (Finset.mem_inter.mp hIK).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (Finset.mem_compl.mp this) (hS ▸ by simp)
  have hI₀_card : I₀.card = 4 := by
    rw [Finset.card_union_of_disjoint hd_uIK, Finset.card_pair hnac, hcb]
  have hI₀_ind : IsIndep G I₀ := fun x hx y hy hadj => by
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hno_ac hadj
      · exact hno_ac hadj.symm
      · exact G.loopless.irrefl _ hadj
    · exact hno_s_IK x hx y hy hadj
    · exact hno_s_IK y hy x hx hadj.symm
    · exact hIK_ind x hx y hy hadj
  have hdisj_I0R : Disjoint I₀ R := Finset.disjoint_left.mpr fun z hz hR => by
    have hzG2 : z ∈ G₂ := Finset.mem_of_mem_erase hR
    rcases Finset.mem_union.mp hz with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hzG2).1) (hS ▸ by simp)
    · exact (Finset.mem_sdiff.mp hzG2).2 (Finset.mem_inter.mp h).2
  have halpha : 4 + indepNum (induceFin G R) ≤ indepNum G := by
    have h := indep_add_finset_disj G I₀ R hdisj_I0R hI₀_ind fun x hx y hy hadj => by
      have hyG2 : y ∈ G₂ := Finset.mem_of_mem_erase hy
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxE | hxE
        · have : y ∈ G.neighborFinset u_a ∩ G₂ := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_a y).mpr (hxE ▸ hadj), hyG2⟩
          rw [Finset.card_eq_zero.mp hua_G2_0] at this; exact Finset.notMem_empty _ this
        · have : y ∈ G.neighborFinset u_c ∩ G₂ := Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_c y).mpr (hxE ▸ hadj), hyG2⟩
          rw [hw_eq, Finset.mem_singleton] at this; exact (Finset.mem_erase.mp hy).1 this
      · exact hno_KG2 x (Finset.mem_inter.mp hx).2 y hyG2 hadj
    omega
  have hm_ge : (innerEdges G KV).card + (innerEdges G R).card + 9 ≤ G.edgeFinset.card := by
    have hsub_RK : innerEdges G R ⊆ innerEdges G G₂ := fun e he =>
      mem_innerEdges.mpr ⟨(mem_innerEdges.mp he).1, fun z hz => Finset.mem_of_mem_erase ((mem_innerEdges.mp he).2 z hz)⟩
    have hm_G2_ge := Finset.card_le_card hsub_RK
    have hVedges : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))) ⊆ G.edgeFinset := fun e he => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact mem_edgeFinset_adj.mpr (by assumption)
    have hVcard : ({s(v, u_a), s(v, u_b), s(v, u_c)} : Finset (Sym2 (Fin n))).card = 3 := by
      have h1 : s(v, u_a) ≠ s(v, u_b) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnab h2; exact hne_v_ub h1
      have h2 : s(v, u_a) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnac h2; exact hne_v_uc h1
      have h3' : s(v, u_b) ≠ s(v, u_c) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact hnbc h2; exact hne_v_uc h1
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
    have hd_KG2 : Disjoint (innerEdges G KV) (innerEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      induction e using Sym2.ind with | h a _ =>
      exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h1).2 a (Sym2.mem_mk_left _ _)) ((mem_innerEdges.mp h2).2 a (Sym2.mem_mk_left _ _))
    have hd_C1 : Disjoint (innerEdges G KV ∪ innerEdges G G₂) (cutEdges G KV) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haK, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · exact Finset.disjoint_left.mp hdisj_KG2 haK ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _))
    have hd_C2 : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV) (cutEdges G G₂) := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨_, a, haG2, b, hbN, rfl⟩ := mem_cutEdges.mp h2
      rcases Finset.mem_union.mp h1 with h1 | h1
      · rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.disjoint_left.mp hdisj_KG2 ((mem_innerEdges.mp h).2 a (Sym2.mem_mk_left _ _)) haG2
        · exact hbN ((mem_innerEdges.mp h).2 b (Sym2.mem_mk_right _ _))
      · obtain ⟨he_pq, p, hpK, q, _, heq⟩ := mem_cutEdges.mp h1
        rcases Sym2.eq_iff.mp heq with ⟨hpE, _⟩ | ⟨hpE, _⟩
        · exact Finset.disjoint_left.mp hdisj_KG2 (hpE ▸ hpK) haG2
        · have hadj_pq : G.Adj p q := mem_edgeFinset_adj.mp (heq ▸ he_pq)
          have hqE : a = q ∧ b = p := (Sym2.eq_iff.mp heq).resolve_left (fun h => Finset.disjoint_left.mp hdisj_KG2 (h.1 ▸ hpK) haG2)
          exact hno_KG2 p hpK a haG2 (hqE.1 ▸ hadj_pq)
    have hd_V : Disjoint (innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂) {s(v, u_a), s(v, u_b), s(v, u_c)} :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        have hv_in : v ∈ e := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> exact Sym2.mem_mk_left _ _
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_union.mp h1 with h1 | h1
          · rcases Finset.mem_union.mp h1 with h | h
            · exact (Finset.mem_compl.mp (hKV_sub ((mem_innerEdges.mp h).2 v hv_in))) (hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ((mem_innerEdges.mp h).2 v hv_in)).1) (hS ▸ by simp)
          · obtain ⟨_, a, haK, _, _, heq⟩ := mem_cutEdges.mp h1
            rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
            · exact (Finset.mem_compl.mp (hKV_sub (hvE ▸ haK))) (hS ▸ by simp)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
              · exact (Finset.mem_compl.mp (hKV_sub haK)) (ha1 ▸ hS ▸ by simp)
        · obtain ⟨_, a, haG2, _, _, heq⟩ := mem_cutEdges.mp h1
          rcases Sym2.mem_iff.mp (heq ▸ hv_in) with hvE | hvE
          · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp (hvE ▸ haG2)).1) (hS ▸ by simp)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2 | h2 <;> rcases Sym2.eq_iff.mp (heq.symm.trans h2) with ⟨ha1, _⟩ | ⟨ha1, _⟩
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
            · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp haG2).1) (ha1 ▸ hS ▸ by simp)
    have hsub : innerEdges G KV ∪ innerEdges G G₂ ∪ cutEdges G KV ∪ cutEdges G G₂ ∪ {s(v, u_a), s(v, u_b), s(v, u_c)} ⊆ G.edgeFinset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
        (fun _ h => (mem_innerEdges.mp h).1) (fun _ h => (mem_innerEdges.mp h).1))
        (fun _ h => (mem_cutEdges.mp h).1)) (fun _ h => (mem_cutEdges.mp h).1)) hVedges
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd_V, Finset.card_union_of_disjoint hd_C2,
      Finset.card_union_of_disjoint hd_C1, Finset.card_union_of_disjoint hd_KG2,
      hcut5, hG2_cut_eq, hVcard] at hcard
    omega
  omega

private lemma ht_3reg_cut6_eq_compl {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u₀ u₁ u₂ : Fin n) (S : Finset (Fin n)) (hS : S = {v, u₀, u₁, u₂})
    (hv0 : G.Adj v u₀) (hv1 : G.Adj v u₁) (hv2 : G.Adj v u₂)
    (hNv : G.neighborFinset v = {u₀, u₁, u₂})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hc_eq2 : ∀ u ∈ ({u₀, u₁, u₂} : Finset (Fin n)), (G.neighborFinset u ∩ KV).card = 2) :
    KV = Sᶜ := by
  apply Finset.Subset.antisymm hKV_sub
  intro z hz; by_contra hzNK
  have hno_u : ∀ (u : Fin n), u ∈ ({u₀, u₁, u₂} : Finset (Fin n)) → G.Adj v u →
      ∀ a ∈ Sᶜ \ KV, G.Adj a u → False := fun u hu hvu a ha ham => by
    have hsub : insert v (insert a (G.neighborFinset u ∩ KV)) ⊆ G.neighborFinset u := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ht ⊢
      rcases ht with htE | htE | ⟨h, _⟩
      · rw [htE]; exact hvu.symm
      · rw [htE]; exact ham.symm
      · exact h
    have hvN : v ∉ insert a (G.neighborFinset u ∩ KV) := fun hm => by
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1) (h1 ▸ hS ▸ by simp)
      · exact (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp h2).2)) (hS ▸ by simp)
    have haN : a ∉ G.neighborFinset u ∩ KV := fun hm => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hm).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvN, Finset.card_insert_of_notMem haN, hc_eq2 u hu,
      SimpleGraph.card_neighborFinset_eq_degree, h3 u] at hcard; omega
  have hstep : ∀ {a b : Fin n}, G.Walk a b → a ∈ Sᶜ \ KV → b ∈ S → False := fun wp => by
    induction wp with
    | nil => intro ha hb; exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1) hb
    | @cons a m _ ham _ ihw =>
      intro ha hb
      by_cases hmS : m ∈ S
      · rw [hS] at hmS; simp only [Finset.mem_insert, Finset.mem_singleton] at hmS
        rcases hmS with hmE | hmE | hmE | hmE
        · rw [hmE] at ham
          have : a ∈ ({u₀, u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr ham.symm
          exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha).1) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; exact Or.inr this)
        · rw [hmE] at ham; exact hno_u u₀ (by simp) hv0 a ha ham
        · rw [hmE] at ham; exact hno_u u₁ (by simp) hv1 a ha ham
        · rw [hmE] at ham; exact hno_u u₂ (by simp) hv2 a ha ham
      · by_cases hmK : m ∈ KV
        · exact hno_KG2 m hmK a ha ham.symm
        · exact ihw (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hmS, hmK⟩) hb
  obtain ⟨wp⟩ := hconn.preconnected z v
  exact hstep wp (Finset.mem_sdiff.mpr ⟨hz, hzNK⟩) (hS ▸ by simp)

private lemma ht_step_3reg_cut6 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (v u₀ u₁ u₂ : Fin n) (S : Finset (Fin n)) (hS : S = {v, u₀, u₁, u₂})
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂)
    (hv0 : G.Adj v u₀) (hv1 : G.Adj v u₁) (hv2 : G.Adj v u₂)
    (hNv : G.neighborFinset v = {u₀, u₁, u₂})
    (KV : Finset (Fin n)) (hKV_sub : KV ⊆ Sᶜ)
    (hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w)
    (hDKV : IsDifficult (induceFin G KV)) (hcut6 : (cutEdges G KV).card = 6)
    (hd2_K : ∀ z (hz : z ∈ KV), ∀ s ∈ S, G.Adj z s → (induceFin G KV).degree (KV.equivFin ⟨z, hz⟩) = 2)
    (hK_nb_le1 : ∀ z ∈ KV, (G.neighborFinset z ∩ KVᶜ).card ≤ 1)
    (hc_eq2 : ∀ u ∈ ({u₀, u₁, u₂} : Finset (Fin n)), (G.neighborFinset u ∩ KV).card = 2) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have hKdef := cut_card_eq_deficit_of_3reg G h3 KV
  obtain ⟨p, q, hp, hq, ⟨eB⟩⟩ := hDKV.deficit_classify.2.2 (by rw [induceFin_edge_card]; omega)
  have hKV_card : KV.card = 16 := by simpa using Fintype.card_congr eB.toEquiv
  have hmK : (innerEdges G KV).card = 21 := by
    rw [← induceFin_edge_card, edgeFinset_card_congr eB, bridgeFin_edge_card, graphL_edge_card]
  have hKV_eq : KV = Sᶜ := ht_3reg_cut6_eq_compl hconn h3 v u₀ u₁ u₂ S hS hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hc_eq2
  have hScard : S.card = 4 := by
    rw [hS, Finset.card_insert_of_notMem (by simp [G.ne_of_adj hv0, G.ne_of_adj hv1, G.ne_of_adj hv2]),
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hn20 : n = 20 := by
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this
    rw [← hKV_eq, hKV_card] at this; omega
  have hm30 : G.edgeFinset.card = 30 := by
    have h := sum_degree_eq_two_edges G
    have hs : ∑ z : Fin n, G.degree z = 60 := by simp [h3, hn20]
    omega
  let toL1 : Fin 8 → Fin n := fun i => (KV.equivFin.symm (eB.symm (finSumFinEquiv (Sum.inl i)))).1
  let toL2 : Fin 8 → Fin n := fun j => (KV.equivFin.symm (eB.symm (finSumFinEquiv (Sum.inr j)))).1
  let L₁ : Finset (Fin n) := Finset.univ.image toL1
  let L₂ : Finset (Fin n) := Finset.univ.image toL2
  have htoL1_inj : Function.Injective toL1 := fun _ _ h =>
    Sum.inl_injective (finSumFinEquiv.injective (eB.symm.injective (KV.equivFin.symm.injective (Subtype.ext h))))
  have htoL2_inj : Function.Injective toL2 := fun _ _ h =>
    Sum.inr_injective (finSumFinEquiv.injective (eB.symm.injective (KV.equivFin.symm.injective (Subtype.ext h))))
  have hL12_disj : Disjoint L₁ L₂ := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
    have := finSumFinEquiv.injective (eB.symm.injective (KV.equivFin.symm.injective (Subtype.ext heq)))
    cases this
  have hL12_union : L₁ ∪ L₂ = KV := by
    have hback : ∀ z (hz : z ∈ KV), ∃ i : Fin 8, toL1 i = z ∨ toL2 i = z := fun z hz => by
      let y := eB (KV.equivFin ⟨z, hz⟩)
      have hy : finSumFinEquiv (finSumFinEquiv.symm y) = y := finSumFinEquiv.apply_symm_apply y
      have heq_y : (KV.equivFin.symm (eB.symm (finSumFinEquiv (finSumFinEquiv.symm y)))).1 = z := by
        rw [hy, eB.symm_apply_apply, Equiv.symm_apply_apply]
      cases hs : finSumFinEquiv.symm y with
      | inl i => exact ⟨i, Or.inl (by dsimp only [toL1]; rw [← hs]; exact heq_y)⟩
      | inr j => exact ⟨j, Or.inr (by dsimp only [toL2]; rw [← hs]; exact heq_y)⟩
    ext z; constructor
    · intro hz; rcases Finset.mem_union.mp hz with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h <;> exact (KV.equivFin.symm _).2
    · intro hz; obtain ⟨i, hi | hi⟩ := hback z hz
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hL1_deg2_le3 : ∀ (u : Fin n), u ∈ ({u₀, u₁, u₂} : Finset _) →
      (G.neighborFinset u ∩ L₁).card + (G.neighborFinset u ∩ L₂).card = 2 := fun u hu => by
    have hKV_u := hc_eq2 u hu
    rw [← hL12_union, Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (hL12_disj.mono Finset.inter_subset_right Finset.inter_subset_right)] at hKV_u
    exact hKV_u
  have hdeg2_L1 : ∀ i : Fin 8, (∃ s ∈ S, G.Adj (toL1 i) s) → i ≠ p ∧ graphL.degree i = 2 := fun i ⟨s, hs, hadj⟩ => by
    have hmemK : toL1 i ∈ KV := (KV.equivFin.symm _).2
    have h2 := hd2_K (toL1 i) hmemK s hs hadj
    have hbr : (bridgeFin graphL graphL p q).degree (finSumFinEquiv (Sum.inl i)) = 2 := by
      have heq_idx : eB (KV.equivFin ⟨toL1 i, hmemK⟩) = finSumFinEquiv (Sum.inl i) := by
        dsimp only [toL1]
        rw [Equiv.apply_symm_apply, eB.apply_symm_apply]
      rw [← h2, ← degree_congr eB, heq_idx]
    rw [bridgeFin_degree_inl] at hbr
    by_cases hip : i = p
    · rw [hip, ite_eq_left rfl, hp] at hbr; omega
    · rw [ite_eq_right hip, add_zero] at hbr; exact ⟨hip, hbr⟩
  have hdeg2_L2 : ∀ j : Fin 8, (∃ s ∈ S, G.Adj (toL2 j) s) → j ≠ q ∧ graphL.degree j = 2 := fun j ⟨s, hs, hadj⟩ => by
    have hmemK : toL2 j ∈ KV := (KV.equivFin.symm _).2
    have h2 := hd2_K (toL2 j) hmemK s hs hadj
    have hbr : (bridgeFin graphL graphL p q).degree (finSumFinEquiv (Sum.inr j)) = 2 := by
      have heq_idx : eB (KV.equivFin ⟨toL2 j, hmemK⟩) = finSumFinEquiv (Sum.inr j) := by
        dsimp only [toL2]
        rw [Equiv.apply_symm_apply, eB.apply_symm_apply]
      rw [← h2, ← degree_congr eB, heq_idx]
    rw [bridgeFin_degree_inr] at hbr
    by_cases hjq : j = q
    · rw [hjq, ite_eq_left rfl, hq] at hbr; omega
    · rw [ite_eq_right hjq, add_zero] at hbr; exact ⟨hjq, hbr⟩
  have hsum_L1_le3 : (G.neighborFinset u₀ ∩ L₁).card + (G.neighborFinset u₁ ∩ L₁).card + (G.neighborFinset u₂ ∩ L₁).card ≤ 3 := by
    have hdisj_u : ∀ a b : Fin n, a ≠ b → a ∈ ({u₀, u₁, u₂} : Finset _) → b ∈ ({u₀, u₁, u₂} : Finset _) →
        Disjoint (G.neighborFinset a ∩ L₁) (G.neighborFinset b ∩ L₁) := fun a b hne ha hb =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzK : z ∈ KV := hL12_union ▸ Finset.mem_union_left _ (Finset.mem_inter.mp h1).2
        have hsub : ({a, b} : Finset _) ⊆ G.neighborFinset z ∩ KVᶜ := fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with htE | htE
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z a).mpr ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp h1).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; exact Or.inr ha)⟩
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z b).mpr ((SimpleGraph.mem_neighborFinset G b z).mp (Finset.mem_inter.mp h2).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; exact Or.inr hb)⟩
        have := (Finset.card_pair hne).symm.le.trans ((Finset.card_le_card hsub).trans (hK_nb_le1 z hzK)); omega
    let U₁ := (G.neighborFinset u₀ ∩ L₁) ∪ (G.neighborFinset u₁ ∩ L₁) ∪ (G.neighborFinset u₂ ∩ L₁)
    have hU₁_sub : U₁ ⊆ (({4, 5, 6, 7} : Finset (Fin 8)).erase p).image toL1 := fun z hz => by
      have hzL : z ∈ L₁ := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h' <;> exact (Finset.mem_inter.mp h').2
        · exact (Finset.mem_inter.mp h).2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzL
      have hex : ∃ s ∈ S, G.Adj (toL1 i) s := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h'
          · exact ⟨u₀, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₀ _).mp (Finset.mem_inter.mp h').1).symm⟩
          · exact ⟨u₁, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₁ _).mp (Finset.mem_inter.mp h').1).symm⟩
        · exact ⟨u₂, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₂ _).mp (Finset.mem_inter.mp h).1).symm⟩
      obtain ⟨hne_p, hd2⟩ := hdeg2_L1 i hex
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hne_p, by
        have := (graphL_degree_two_iff i).1.mp hd2
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact this⟩, rfl⟩
    have hp4 : p ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by
      have := (graphL_degree_two_iff p).1.mp hp
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
    have hcard_le : U₁.card ≤ 3 :=
      (Finset.card_le_card hU₁_sub).trans (Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem hp4]; decide))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj_u u₀ u₂ h02 (by simp) (by simp), hdisj_u u₁ u₂ h12 (by simp) (by simp)⟩),
      Finset.card_union_of_disjoint (hdisj_u u₀ u₁ h01 (by simp) (by simp))] at hcard_le
    exact hcard_le
  have hsum_L2_le3 : (G.neighborFinset u₀ ∩ L₂).card + (G.neighborFinset u₁ ∩ L₂).card + (G.neighborFinset u₂ ∩ L₂).card ≤ 3 := by
    have hdisj_u : ∀ a b : Fin n, a ≠ b → a ∈ ({u₀, u₁, u₂} : Finset _) → b ∈ ({u₀, u₁, u₂} : Finset _) →
        Disjoint (G.neighborFinset a ∩ L₂) (G.neighborFinset b ∩ L₂) := fun a b hne ha hb =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        have hzK : z ∈ KV := hL12_union ▸ Finset.mem_union_right _ (Finset.mem_inter.mp h1).2
        have hsub : ({a, b} : Finset _) ⊆ G.neighborFinset z ∩ KVᶜ := fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with htE | htE
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z a).mpr ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp h1).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; exact Or.inr ha)⟩
          · rw [htE]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G z b).mpr ((SimpleGraph.mem_neighborFinset G b z).mp (Finset.mem_inter.mp h2).1).symm,
              Finset.mem_compl.mpr fun hm => (Finset.mem_compl.mp (hKV_sub hm)) (by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hb ⊢; exact Or.inr hb)⟩
        have := (Finset.card_pair hne).symm.le.trans ((Finset.card_le_card hsub).trans (hK_nb_le1 z hzK)); omega
    let U₂ := (G.neighborFinset u₀ ∩ L₂) ∪ (G.neighborFinset u₁ ∩ L₂) ∪ (G.neighborFinset u₂ ∩ L₂)
    have hU₂_sub : U₂ ⊆ (({4, 5, 6, 7} : Finset (Fin 8)).erase q).image toL2 := fun z hz => by
      have hzL : z ∈ L₂ := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h' <;> exact (Finset.mem_inter.mp h').2
        · exact (Finset.mem_inter.mp h).2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzL
      have hex : ∃ s ∈ S, G.Adj (toL2 j) s := by
        rcases Finset.mem_union.mp hz with h | h
        · rcases Finset.mem_union.mp h with h' | h'
          · exact ⟨u₀, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₀ _).mp (Finset.mem_inter.mp h').1).symm⟩
          · exact ⟨u₁, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₁ _).mp (Finset.mem_inter.mp h').1).symm⟩
        · exact ⟨u₂, hS ▸ by simp, ((SimpleGraph.mem_neighborFinset G u₂ _).mp (Finset.mem_inter.mp h).1).symm⟩
      obtain ⟨hne_q, hd2⟩ := hdeg2_L2 j hex
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne_q, by
        have := (graphL_degree_two_iff j).1.mp hd2
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact this⟩, rfl⟩
    have hq4 : q ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by
      have := (graphL_degree_two_iff q).1.mp hq
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact this
    have hcard_le : U₂.card ≤ 3 :=
      (Finset.card_le_card hU₂_sub).trans (Finset.card_image_le.trans (by
        rw [Finset.card_erase_of_mem hq4]; decide))
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj_u u₀ u₂ h02 (by simp) (by simp), hdisj_u u₁ u₂ h12 (by simp) (by simp)⟩),
      Finset.card_union_of_disjoint (hdisj_u u₀ u₁ h01 (by simp) (by simp))] at hcard_le
    exact hcard_le
  have hpick_pair : ∃ (a b : Fin n), a ≠ b ∧ a ∈ ({u₀, u₁, u₂} : Finset _) ∧ b ∈ ({u₀, u₁, u₂} : Finset _) ∧
      (G.neighborFinset a ∩ L₁).card + (G.neighborFinset b ∩ L₁).card ≤ 2 ∧
      (G.neighborFinset a ∩ L₂).card + (G.neighborFinset b ∩ L₂).card ≤ 2 := by
    have s0 := hL1_deg2_le3 u₀ (by simp)
    have s1 := hL1_deg2_le3 u₁ (by simp)
    have s2 := hL1_deg2_le3 u₂ (by simp)
    by_cases h : (G.neighborFinset u₀ ∩ L₁).card + (G.neighborFinset u₁ ∩ L₁).card ≤ 2 ∧
        (G.neighborFinset u₀ ∩ L₂).card + (G.neighborFinset u₁ ∩ L₂).card ≤ 2
    · exact ⟨u₀, u₁, h01, by simp, by simp, h.1, h.2⟩
    · by_cases h' : (G.neighborFinset u₀ ∩ L₁).card + (G.neighborFinset u₂ ∩ L₁).card ≤ 2 ∧
          (G.neighborFinset u₀ ∩ L₂).card + (G.neighborFinset u₂ ∩ L₂).card ≤ 2
      · exact ⟨u₀, u₂, h02, by simp, by simp, h'.1, h'.2⟩
      · exact ⟨u₁, u₂, h12, by simp, by simp, by omega, by omega⟩
  obtain ⟨u_x, u_y, hxy_ne, hxS, hyS, hsum1, hsum2⟩ := hpick_pair
  have hxS' : u_x ∈ S := by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS ⊢; exact Or.inr hxS
  have hyS' : u_y ∈ S := by rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS ⊢; exact Or.inr hyS
  have hno_xy : ¬ G.Adj u_x u_y := fun h => by
    have hvx : G.Adj v u_x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hxS; rcases hxS with rfl | rfl | rfl <;> assumption
    have hvy : G.Adj v u_y := by simp only [Finset.mem_insert, Finset.mem_singleton] at hyS; rcases hyS with rfl | rfl | rfl <;> assumption
    exact htf {v, u_x, u_y} (SimpleGraph.is3Clique_iff.mpr ⟨v, u_x, u_y, hvx, hvy, h, rfl⟩)
  let T₁ : Finset (Fin 8) := insert p (Finset.univ.filter fun i : Fin 8 => G.Adj u_x (toL1 i) ∨ G.Adj u_y (toL1 i))
  let T₂ : Finset (Fin 8) := Finset.univ.filter fun j : Fin 8 => G.Adj u_x (toL2 j) ∨ G.Adj u_y (toL2 j)
  have hT1_le3 : T₁.card ≤ 3 := by
    let F₁ := Finset.univ.filter fun i : Fin 8 => G.Adj u_x (toL1 i) ∨ G.Adj u_y (toL1 i)
    have hsub : F₁.image toL1 ⊆ (G.neighborFinset u_x ∩ L₁) ∪ (G.neighborFinset u_y ∩ L₁) := fun z hz => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      rcases (Finset.mem_filter.mp hi).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_x _).mpr h, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_y _).mpr h, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    have hF1 : F₁.card ≤ 2 := by
      rw [← Finset.card_image_of_injective F₁ htoL1_inj]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hsum1)
    exact (Finset.card_insert_le p F₁).trans (by omega)
  have hT2_le3 : T₂.card ≤ 3 := by
    have hsub : T₂.image toL2 ⊆ (G.neighborFinset u_x ∩ L₂) ∪ (G.neighborFinset u_y ∩ L₂) := fun z hz => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      rcases (Finset.mem_filter.mp hj).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_x _).mpr h, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u_y _).mpr h, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    have hT2 : T₂.card ≤ 2 := by
      rw [← Finset.card_image_of_injective T₂ htoL2_inj]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hsum2)
    omega
  have hT1_deg : ∀ i ∈ T₁, graphL.degree i = 2 := fun i hi => by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hp
    · rcases (Finset.mem_filter.mp hi').2 with h | h
      · exact (hdeg2_L1 i ⟨u_x, hxS', h.symm⟩).2
      · exact (hdeg2_L1 i ⟨u_y, hyS', h.symm⟩).2
  have hT2_deg : ∀ j ∈ T₂, graphL.degree j = 2 := fun j hj => by
    rcases (Finset.mem_filter.mp hj).2 with h | h
    · exact (hdeg2_L2 j ⟨u_x, hxS', h.symm⟩).2
    · exact (hdeg2_L2 j ⟨u_y, hyS', h.symm⟩).2
  obtain ⟨J₁, hJ1d, hJ1i, hJ1c⟩ := graphL_delete_three_deg2 T₁ hT1_le3 hT1_deg
  obtain ⟨J₂, hJ2d, hJ2i, hJ2c⟩ := graphL_delete_three_deg2 T₂ hT2_le3 hT2_deg
  let I₁ := J₁.image toL1
  let I₂ := J₂.image toL2
  let I : Finset (Fin n) := {u_x, u_y} ∪ (I₁ ∪ I₂)
  have hd12 : Disjoint I₁ I₂ := hL12_disj.mono (Finset.image_subset_image (Finset.subset_univ _)) (Finset.image_subset_image (Finset.subset_univ _))
  have hdUI : Disjoint ({u_x, u_y} : Finset _) (I₁ ∪ I₂) := Finset.disjoint_left.mpr fun z hz hI => by
    have hzS : z ∈ S := by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hzK : z ∈ KV := by
      rw [← hL12_union]
      rcases Finset.mem_union.mp hI with h | h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    exact (Finset.mem_compl.mp (hKV_sub hzK)) hzS
  have hI_card : I.card = 8 := by
    rw [Finset.card_union_of_disjoint hdUI, Finset.card_pair hxy_ne,
      Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective _ htoL1_inj, Finset.card_image_of_injective _ htoL2_inj, hJ1c, hJ2c]
  have hI_ind : IsIndep G I := fun a ha b hb hadj => by
    have hno_u : ∀ u, (u = u_x ∨ u = u_y) → ∀ z ∈ I₁ ∪ I₂, ¬ G.Adj u z := fun u hu z hz h => by
      rcases Finset.mem_union.mp hz with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.disjoint_left.mp hJ1d hi (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hu with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]⟩))
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.disjoint_left.mp hJ2d hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hu with rfl | rfl <;> [exact Or.inl h; exact Or.inr h]⟩)
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact hno_xy hadj
      · exact hno_xy hadj.symm
      · exact G.loopless.irrefl _ hadj
    · exact hno_u a (by simpa using ha) b hb hadj
    · exact hno_u b (by simpa using hb) a ha hadj.symm
    · rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL1 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL1 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL1] using eB.map_adj_iff.mpr this
        exact hJ1i i hi j hj (by simpa [bridgeFin] using hbr)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL1 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL2 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL1, toL2] using eB.map_adj_iff.mpr this
        have hip : i = p := (by simpa [bridgeFin] using hbr : i = p ∧ j = q).1
        exact Finset.disjoint_left.mp hJ1d hi (hip ▸ Finset.mem_insert_self p _)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL2 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL1 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL1, toL2] using eB.map_adj_iff.mpr this
        have hjp : j = p := (by simpa [bridgeFin] using hbr : i = q ∧ j = p).2
        exact Finset.disjoint_left.mp hJ1d hj (hjp ▸ Finset.mem_insert_self p _)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hbr : (bridgeFin graphL graphL p q).Adj (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) := by
          have : (induceFin G KV).Adj (KV.equivFin ⟨toL2 i, (KV.equivFin.symm _).2⟩) (KV.equivFin ⟨toL2 j, (KV.equivFin.symm _).2⟩) := by
            change G.Adj (KV.equivFin.symm (KV.equivFin _)).1 (KV.equivFin.symm (KV.equivFin _)).1
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hadj
          simpa [toL2] using eB.map_adj_iff.mpr this
        exact hJ2i i hi j hj (by simpa [bridgeFin] using hbr)
  have halpha : 8 ≤ indepNum G := hI_card ▸ card_le_indepNum hI_ind
  omega

private lemma ht_step_3reg {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (htf : G.CliqueFree 3) (h3 : ∀ z : Fin n, G.degree z = 3)
    (ih : ∀ m < n, ∀ (H : SimpleGraph (Fin m)), H.CliqueFree 3 → (∀ z, H.degree z ≤ 3) →
      4 * m ≤ 7 * indepNum H + H.edgeFinset.card + numDiffComps H) :
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  have : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨v⟩ := this
  have hNv_card : (G.neighborFinset v).card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), h3 v]
  obtain ⟨u₀, u₁, u₂, h01, h02, h12, hNv⟩ := Finset.card_eq_three.mp hNv_card
  have hv0 : G.Adj v u₀ := (SimpleGraph.mem_neighborFinset G v u₀).mp (hNv ▸ by simp)
  have hv1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
  have hv2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
  let S : Finset (Fin n) := {v, u₀, u₁, u₂}
  have hScard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hv0, G.ne_of_adj hv1, G.ne_of_adj hv2]),
      Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hSC_card : Sᶜ.card + 4 = n := by
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
  have hinner : (innerEdges G S).card = 3 := by
    have hset : innerEdges G S = {s(v, u₀), s(v, u₁), s(v, u₂)} := by
      ext e; simp only [mem_innerEdges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨heG, hall⟩
        induction e using Sym2.ind with | h a b =>
        have hadj := mem_edgeFinset_adj.mp heG
        have ha : a ∈ S := hall a (Sym2.mem_mk_left _ _)
        have hb : b ∈ S := hall b (Sym2.mem_mk_right _ _)
        have hno_u : ∀ x y, G.Adj v x → G.Adj v y → ¬ G.Adj x y := fun x y hx hy h =>
          htf {v, x, y} (SimpleGraph.is3Clique_iff.mpr ⟨v, x, y, hx, hy, h, rfl⟩)
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact absurd hadj (G.loopless.irrefl _)
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · left; exact Sym2.eq_swap
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd hadj (hno_u _ _ hv0 hv1)
        · exact absurd hadj (hno_u _ _ hv0 hv2)
        · right; left; exact Sym2.eq_swap
        · exact absurd hadj (hno_u _ _ hv1 hv0)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact absurd hadj (hno_u _ _ hv1 hv2)
        · right; right; exact Sym2.eq_swap
        · exact absurd hadj (hno_u _ _ hv2 hv0)
        · exact absurd hadj (hno_u _ _ hv2 hv1)
        · exact absurd hadj (G.loopless.irrefl _)
      · rintro (rfl | rfl | rfl)
        · exact ⟨mem_edgeFinset_adj.mpr hv0, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
        · exact ⟨mem_edgeFinset_adj.mpr hv1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
        · exact ⟨mem_edgeFinset_adj.mpr hv2, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩
    have h1 : s(v, u₀) ≠ s(v, u₁) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h01 h2; exact G.ne_of_adj hv1 h1
    have h2 : s(v, u₀) ≠ s(v, u₂) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h02 h2; exact G.ne_of_adj hv2 h1
    have h3' : s(v, u₁) ≠ s(v, u₂) := fun h => by rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h12 h2; exact G.ne_of_adj hv2 h1
    rw [hset, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3']
  have hcut_card : (cutEdges G S).card = 6 := by
    have := cut_card_eq_deficit_of_3reg G h3 S; omega
  have hsplit := edgeFinset_card_split G S
  have hlam_le1 : numDiffComps (induceFin G Sᶜ) ≤ 1 := by
    have hsum := sum_diff_comp_cuts_le G S
    let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
      IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
    have h4 : 4 * D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
      calc 4 * D.card = ∑ _K ∈ D, 4 := by simp [mul_comm]
        _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K hK => by
            have hDK := isDifficult_compSet G Sᶜ K (Finset.mem_filter.mp hK).2
            have hdef := hDK.basic_props.2.2.2.2.2; rw [induceFin_edge_card] at hdef
            have hc := cut_card_eq_deficit_of_3reg G h3 (compSet G Sᶜ K); omega
    have hle := h4.trans (hsum.trans (le_of_eq hcut_card))
    dsimp only [numDiffComps, D] at *; omega
  by_cases hlam0 : numDiffComps (induceFin G Sᶜ) = 0
  · have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
      (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (h3 _).le)
    rw [hlam0, induceFin_edge_card] at hIH
    have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
      have h := indep_add_finset_disj G {v} Sᶜ
        (Finset.disjoint_left.mpr fun z hz hC => by rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
        (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
        (fun a ha b hb hadj => by
          rw [Finset.mem_singleton.mp ha] at hadj
          have hb' : b ∈ ({u₀, u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj
          exact (Finset.mem_compl.mp hb) (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb' ⊢; exact Or.inr hb'))
      simpa using h
    omega
  · obtain ⟨K, hK⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hlam0)
    have hDK := (Finset.mem_filter.mp hK).2
    let KV := compSet G Sᶜ K
    obtain ⟨hDKV, hd2_K, hnb_K⟩ := diff_comp_cut_props G (fun z => (h3 z).le) S K hDK
    have hKV_sub : KV ⊆ Sᶜ := compSet_subset G Sᶜ K
    have hno_KG2 : ∀ z ∈ KV, ∀ w ∈ Sᶜ \ KV, ¬ G.Adj z w := fun z hz w hw hadj =>
      compSet_no_adj_other G Sᶜ K hz (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2 hadj
    have hcut_ge4 : 4 ≤ (cutEdges G KV).card := by
      have hdef := hDKV.basic_props.2.2.2.2.2; rw [induceFin_edge_card] at hdef
      change 4 + 2 * (innerEdges G KV).card ≤ 3 * KV.card at hdef
      have hc := cut_card_eq_deficit_of_3reg G h3 KV; omega
    have hcut_le6 : (cutEdges G KV).card ≤ 6 :=
      (Finset.card_le_card (cutEdges_compSet_subset G S K)).trans (le_of_eq hcut_card)
    have hci_le2 : ∀ u ∈ ({u₀, u₁, u₂} : Finset (Fin n)), (G.neighborFinset u ∩ KV).card ≤ 2 := fun u hu => by
      have huv : G.Adj v u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with huE | huE | huE
        · rw [huE]; exact hv0
        · rw [huE]; exact hv1
        · rw [huE]; exact hv2
      have hins : insert v (G.neighborFinset u ∩ KV) ⊆ G.neighborFinset u := fun z hz => by
        rcases Finset.mem_insert.mp hz with hzE | h
        · rw [hzE]; exact (SimpleGraph.mem_neighborFinset G u v).mpr huv.symm
        · exact (Finset.mem_inter.mp h).1
      have hvN : v ∉ G.neighborFinset u ∩ KV := fun hm => (Finset.mem_compl.mp (hKV_sub (Finset.mem_inter.mp hm).2)) (by simp [S])
      have hc := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree, h3 u] at hc; omega
    have hcut_sum : (cutEdges G KV).card =
        (G.neighborFinset u₀ ∩ KV).card + (G.neighborFinset u₁ ∩ KV).card + (G.neighborFinset u₂ ∩ KV).card := by
      have h := cut_card_eq_sum_nb G KV {u₀, u₁, u₂}
        (Finset.disjoint_left.mpr fun z hz hU => (Finset.mem_compl.mp (hKV_sub hz))
          (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at hU ⊢; exact Or.inr hU))
        (fun a ha b hadj hbN => by
          have hbS : b ∈ S := (hnb_K a ha).2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a b).mpr hadj, Finset.mem_compl.mpr hbN⟩)
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hbS ⊢
          rcases hbS with hbE | hbE | hbE | hbE
          · rw [hbE] at hadj
            have : a ∈ ({u₀, u₁, u₂} : Finset _) := hNv ▸ (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm
            exact absurd (by simp only [S, Finset.mem_insert, Finset.mem_singleton] at this ⊢; exact Or.inr this) (Finset.mem_compl.mp (hKV_sub ha))
          · exact Or.inl hbE
          · exact Or.inr (Or.inl hbE)
          · exact Or.inr (Or.inr hbE))
      rw [h, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton]; omega
    have hc0 := hci_le2 u₀ (by simp)
    have hc1 := hci_le2 u₁ (by simp)
    have hc2 := hci_le2 u₂ (by simp)
    have hS012 : S = {v, u₀, u₁, u₂} := rfl
    have hS021 : S = {v, u₀, u₂, u₁} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm]
    have hS102 : S = {v, u₁, u₀, u₂} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_left_comm]
    have hS120 : S = {v, u₁, u₂, u₀} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hS201 : S = {v, u₂, u₀, u₁} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hS210 : S = {v, u₂, u₁, u₀} := Finset.ext fun _ => by simp only [S, Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hNv021 : G.neighborFinset v = {u₀, u₂, u₁} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
    have hNv102 : G.neighborFinset v = {u₁, u₀, u₂} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm]
    have hNv120 : G.neighborFinset v = {u₁, u₂, u₀} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hNv201 : G.neighborFinset v = {u₂, u₀, u₁} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    have hNv210 : G.neighborFinset v = {u₂, u₁, u₀} := by rw [hNv]; exact Finset.ext fun _ => by simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm]
    by_cases h4 : (cutEdges G KV).card = 4
    · by_cases h220 : (G.neighborFinset u₀ ∩ KV).card = 2 ∧ (G.neighborFinset u₁ ∩ KV).card = 2
      · exact ht_step_3reg_cut4_220 htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hDKV h4 h220.1 h220.2 (by omega) ih
      · by_cases h202 : (G.neighborFinset u₀ ∩ KV).card = 2 ∧ (G.neighborFinset u₂ ∩ KV).card = 2
        · exact ht_step_3reg_cut4_220 htf h3 v u₀ u₂ u₁ S hS021 h02 h01 h12.symm hv0 hv2 hv1 hNv021 KV hKV_sub hno_KG2 hDKV h4 h202.1 h202.2 (by omega) ih
        · by_cases h022 : (G.neighborFinset u₁ ∩ KV).card = 2 ∧ (G.neighborFinset u₂ ∩ KV).card = 2
          · exact ht_step_3reg_cut4_220 htf h3 v u₁ u₂ u₀ S hS120 h12 h01.symm h02.symm hv1 hv2 hv0 hNv120 KV hKV_sub hno_KG2 hDKV h4 h022.1 h022.2 (by omega) ih
          · by_cases h0_2 : (G.neighborFinset u₀ ∩ KV).card = 2
            · exact ht_step_3reg_cut4_211 htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hDKV h4 hd2_K h0_2 (by omega) (by omega) ih
            · by_cases h1_2 : (G.neighborFinset u₁ ∩ KV).card = 2
              · exact ht_step_3reg_cut4_211 htf h3 v u₁ u₀ u₂ S hS102 h01.symm h12 h02 hv1 hv0 hv2 hNv102 KV hKV_sub hno_KG2 hDKV h4 hd2_K h1_2 (by omega) (by omega) ih
              · exact ht_step_3reg_cut4_211 htf h3 v u₂ u₀ u₁ S hS201 h02.symm h12.symm h01 hv2 hv0 hv1 hNv201 KV hKV_sub hno_KG2 hDKV h4 hd2_K (by omega) (by omega) (by omega) ih
    · by_cases h5 : (cutEdges G KV).card = 5
      · by_cases h0_1 : (G.neighborFinset u₀ ∩ KV).card = 1
        · exact ht_step_3reg_cut5_221 htf h3 v u₁ u₂ u₀ S hS120 h12 h01.symm h02.symm hv1 hv2 hv0 hNv120 KV hKV_sub hno_KG2 (fun z hz => (hnb_K z hz).1) hDKV h5 (by omega) (by omega) h0_1 ih
        · by_cases h1_1 : (G.neighborFinset u₁ ∩ KV).card = 1
          · exact ht_step_3reg_cut5_221 htf h3 v u₀ u₂ u₁ S hS021 h02 h01 h12.symm hv0 hv2 hv1 hNv021 KV hKV_sub hno_KG2 (fun z hz => (hnb_K z hz).1) hDKV h5 (by omega) (by omega) h1_1 ih
          · exact ht_step_3reg_cut5_221 htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 (fun z hz => (hnb_K z hz).1) hDKV h5 (by omega) (by omega) (by omega) ih
      · have h6 : (cutEdges G KV).card = 6 := by omega
        exact ht_step_3reg_cut6 hconn htf h3 v u₀ u₁ u₂ S hS012 h01 h02 h12 hv0 hv1 hv2 hNv KV hKV_sub hno_KG2 hDKV h6 hd2_K (fun z hz => (hnb_K z hz).1)
          (fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> omega)

/-- **Heckman–Thomas (2001) Main Theorem on `Fin n`:**
Every triangle-free subcubic graph `G : SimpleGraph (Fin n)` satisfies
`4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G`. -/
private lemma heckman_thomas_bound_fin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 3 → (∀ v : Fin n, G.degree v ≤ 3) →
    4 * n ≤ 7 * indepNum G + G.edgeFinset.card + numDiffComps G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G htf hdeg
    by_cases h0 : n = 0
    · subst h0; omega
    have hpos : 0 < n := Nat.pos_of_ne_zero h0
    have hne_fin : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    by_cases hconn : G.Connected
    · by_cases hD : IsDifficult G
      · have hlam1 : numDiffComps G = 1 := hD.connected_numDiffComps
        have heq := hD.basic_props.2.2.2.2.1; omega
      · by_cases hdeg0 : ∃ v : Fin n, G.degree v = 0
        · obtain ⟨v, hv⟩ := hdeg0
          have hn1 : n = 1 := by
            by_contra hne
            have : ∃ w : Fin n, w ≠ v := ⟨if v = ⟨0, hpos⟩ then ⟨1, by omega⟩ else ⟨0, hpos⟩,
              by split_ifs with h
                 · intro he; have := congrArg Fin.val he; simp [h] at this
                 · exact fun he => h he.symm⟩
            obtain ⟨w, hw⟩ := this
            obtain ⟨wp⟩ := hconn.preconnected v w
            cases wp with
            | nil => exact hw rfl
            | @cons _ m _ hvm _ =>
              have hmem : m ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v m).mpr hvm
              have hempty : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hv])
              rw [hempty] at hmem
              exact Finset.notMem_empty _ hmem
          have h1 : 1 ≤ indepNum G := by
            have := card_le_indepNum (G := G) (I := {v}) (fun a ha b hb h => by
              rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at h; exact G.loopless.irrefl _ h)
            simpa using this
          omega
        · push Not at hdeg0
          by_cases hdeg1 : ∃ v : Fin n, G.degree v = 1
          · obtain ⟨v, hv⟩ := hdeg1
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hv])
            have hvu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp (hu_eq ▸ Finset.mem_singleton_self u)
            let S : Finset (Fin n) := {v, u}
            have hScard : S.card = 2 := Finset.card_pair (G.ne_of_adj hvu)
            have hSC : Sᶜ.card + 2 = n := by
              have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
              have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
            have hIH := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
              (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _))
            rw [induceFin_edge_card] at hIH
            have hadd_v : 1 + indepNum (induceFin G Sᶜ) ≤ indepNum G := by
              have h := indep_add_finset_disj G {v} Sᶜ
                (Finset.disjoint_left.mpr fun z hz hC => by rw [Finset.mem_singleton.mp hz] at hC; exact (Finset.mem_compl.mp hC) (by simp [S]))
                (fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact G.loopless.irrefl _)
                (fun a ha b hb hadj => by
                  rw [Finset.mem_singleton.mp ha] at hadj
                  have : b = u := Finset.mem_singleton.mp (hu_eq ▸ (SimpleGraph.mem_neighborFinset G v b).mpr hadj)
                  exact (Finset.mem_compl.mp hb) (this ▸ by simp [S]))
              simpa using h
            have hsplit := edgeFinset_card_split G S
            have hinner_ge1 : 1 ≤ (innerEdges G S).card :=
              Finset.card_pos.mpr ⟨s(v, u), mem_innerEdges.mpr ⟨mem_edgeFinset_adj.mpr hvu, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [S]⟩⟩
            have hcut_sub : ∀ K : (induceFin G Sᶜ).ConnectedComponent,
                IsDifficult (induceFin G (compSet G Sᶜ K)) → (cutEdges G S).card ≥ 1 := fun K _ =>
              diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ K |>.trans (Finset.card_le_card (cutEdges_compSet_subset G S K))
            have hcut_le2 : (cutEdges G S).card ≤ 2 := by
              have hsum := sum_degree_eq_two_inner_add_cut G S
              have hs : ∑ z ∈ S, G.degree z = G.degree v + G.degree u := by
                rw [Finset.sum_pair (G.ne_of_adj hvu)]
              have := hdeg u; omega
            have hlam_le_cut : numDiffComps (induceFin G Sᶜ) ≤ (cutEdges G S).card := by
              have hsum := sum_diff_comp_cuts_le G S
              let D := Finset.univ.filter fun K : (induceFin G Sᶜ).ConnectedComponent =>
                IsDifficult (induceFin (induceFin G Sᶜ) (compVerts (induceFin G Sᶜ) K))
              have h1 : D.card ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := by
                calc D.card = ∑ _K ∈ D, 1 := by simp
                  _ ≤ ∑ K ∈ D, (cutEdges G (compSet G Sᶜ K)).card := Finset.sum_le_sum fun K _ =>
                      diff_comp_cut_ge_one_of_connected G hconn S ⟨v, by simp [S]⟩ K
              have hle := h1.trans hsum
              dsimp only [numDiffComps, D] at *; omega
            omega
          · have hdeg23 : ∀ v : Fin n, 2 ≤ G.degree v ∧ G.degree v ≤ 3 := fun v => by
              have h0' := hdeg0 v
              have h1' : G.degree v ≠ 1 := fun h => hdeg1 ⟨v, h⟩
              have := hdeg v; omega
            by_cases hbr : ∃ KV : Finset (Fin n), IsDifficult (induceFin G KV) ∧ (cutEdges G KV).card = 1
            · obtain ⟨KV, hDKV, hcut1⟩ := hbr
              exact ht_step_bridge hconn htf hdeg23 hD KV hDKV hcut1 ih
            · have hno_bridge : ∀ KV : Finset (Fin n), IsDifficult (induceFin G KV) → 2 ≤ (cutEdges G KV).card := fun KV hDKV => by
                have hne1 : (cutEdges G KV).card ≠ 1 := fun h1 => hbr ⟨KV, hDKV, h1⟩
                have hne0 : (cutEdges G KV).card ≠ 0 := fun h0' => by
                  have hKV_ne : KV.Nonempty := by
                    have hp := hDKV.basic_props.1
                    exact Finset.card_pos.mp hp
                  have hKV_univ : KV = Finset.univ := by
                    ext z; simp only [Finset.mem_univ, iff_true]; by_contra hzN
                    obtain ⟨x, hx⟩ := hKV_ne
                    obtain ⟨wp⟩ := hconn.preconnected x z
                    have hs : ∀ {a b : Fin n}, G.Walk a b → a ∈ KV → b ∉ KV → (cutEdges G KV).Nonempty := fun w => by
                      induction w with
                      | nil => intro ha hb; exact absurd ha hb
                      | @cons a m _ ham _ ihw =>
                        intro ha hb; by_cases hm : m ∈ KV
                        · exact ihw hm hb
                        · exact ⟨s(a, m), mem_cutEdges.mpr ⟨mem_edgeFinset_adj.mpr ham, a, ha, m, hm, rfl⟩⟩
                    have hne := hs wp hx hzN
                    rw [Finset.card_eq_zero.mp h0'] at hne; exact Finset.not_nonempty_empty hne
                  have heqG : G ≃g induceFin G KV := {
                    toFun := fun x => KV.equivFin ⟨x, hKV_univ ▸ Finset.mem_univ x⟩
                    invFun := fun i => (KV.equivFin.symm i).1
                    left_inv := fun _ => by simp
                    right_inv := fun _ => by simp
                    map_rel_iff' := fun {_ _} => by show G.Adj _ _ ↔ _; simp
                  }
                  obtain ⟨m, H, hH, ⟨eH⟩⟩ := hDKV
                  exact hD ⟨m, H, hH, ⟨heqG.trans eH⟩⟩
                omega
              by_cases hex2 : ∃ v : Fin n, G.degree v = 2
              · obtain ⟨v, hv⟩ := hex2
                obtain ⟨u₁, u₂, hnu1, hNv⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hv])
                have hv1 : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp (hNv ▸ by simp)
                have hv2 : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp (hNv ▸ by simp)
                rcases (show G.degree u₁ = 2 ∨ G.degree u₁ = 3 by have := hdeg23 u₁; omega) with hd1 | hd1 <;>
                  rcases (show G.degree u₂ = 2 ∨ G.degree u₂ = 3 by have := hdeg23 u₂; omega) with hd2 | hd2
                · obtain ⟨a, b, hab, hNu1⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd1])
                  have hv_in1 : v ∈ ({a, b} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm
                  have hex_x : ∃ x, v ≠ x ∧ G.neighborFinset u₁ = {v, x} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in1
                    rcases hv_in1 with rfl | rfl
                    · exact ⟨b, hab, hNu1⟩
                    · exact ⟨a, hab.symm, by rw [hNu1, Finset.pair_comm]⟩
                  obtain ⟨x, hvx, hNu1'⟩ := hex_x
                  obtain ⟨c, d, hcd, hNu2⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd2])
                  have hv_in2 : v ∈ ({c, d} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm
                  have hex_y : ∃ y, v ≠ y ∧ G.neighborFinset u₂ = {v, y} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in2
                    rcases hv_in2 with rfl | rfl
                    · exact ⟨d, hcd, hNu2⟩
                    · exact ⟨c, hcd.symm, by rw [hNu2, Finset.pair_comm]⟩
                  obtain ⟨y, hvy, hNu2'⟩ := hex_y
                  have hu1y : u₁ ≠ y := fun h => by
                    have hy : G.Adj u₂ y := (SimpleGraph.mem_neighborFinset G u₂ y).mp (hNu2' ▸ by simp)
                    exact htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv1, hv2, h ▸ hy.symm, rfl⟩)
                  have hu2x : u₂ ≠ x := fun h => by
                    have hx : G.Adj u₁ x := (SimpleGraph.mem_neighborFinset G u₁ x).mp (hNu1' ▸ by simp)
                    exact htf {v, u₁, u₂} (SimpleGraph.is3Clique_iff.mpr ⟨v, u₁, u₂, hv1, hv2, h ▸ hx, rfl⟩)
                  exact ht_step_deg2_22 hconn htf hdeg23 hD hno_bridge v u₁ u₂ x y hnu1 hvx hvy hu1y hu2x hNv hNu1' hNu2' ih
                · obtain ⟨a, b, hab, hNu1⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd1])
                  have hv_in1 : v ∈ ({a, b} : Finset _) := hNu1 ▸ (SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm
                  have hex_x : ∃ x, G.neighborFinset u₁ = {v, x} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in1
                    rcases hv_in1 with rfl | rfl
                    · exact ⟨b, hNu1⟩
                    · exact ⟨a, by rw [hNu1, Finset.pair_comm]⟩
                  obtain ⟨x, hNu1'⟩ := hex_x
                  have hcard_er : ((G.neighborFinset u₂).erase v).card = 2 := by
                    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm),
                      SimpleGraph.card_neighborFinset_eq_degree, hd2]
                  obtain ⟨y₁, y₂, hy12, hNu2e⟩ := Finset.card_eq_two.mp hcard_er
                  have hNu2' : G.neighborFinset u₂ = {v, y₁, y₂} := by
                    rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm), hNu2e]
                  exact ht_step_deg2_23 hconn htf hdeg23 hD hno_bridge v u₁ u₂ x y₁ y₂ hnu1 hy12 hd2 hNv hNu1' hNu2' ih
                · obtain ⟨a, b, hab, hNu2⟩ := Finset.card_eq_two.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G), hd2])
                  have hv_in2 : v ∈ ({a, b} : Finset _) := hNu2 ▸ (SimpleGraph.mem_neighborFinset G u₂ v).mpr hv2.symm
                  have hex_x : ∃ x, G.neighborFinset u₂ = {v, x} := by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in2
                    rcases hv_in2 with rfl | rfl
                    · exact ⟨b, hNu2⟩
                    · exact ⟨a, by rw [hNu2, Finset.pair_comm]⟩
                  obtain ⟨x, hNu2'⟩ := hex_x
                  have hcard_er : ((G.neighborFinset u₁).erase v).card = 2 := by
                    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm),
                      SimpleGraph.card_neighborFinset_eq_degree, hd1]
                  obtain ⟨y₁, y₂, hy12, hNu1e⟩ := Finset.card_eq_two.mp hcard_er
                  have hNu1' : G.neighborFinset u₁ = {v, y₁, y₂} := by
                    rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G u₁ v).mpr hv1.symm), hNu1e]
                  have hNv' : G.neighborFinset v = {u₂, u₁} := by rw [hNv, Finset.pair_comm]
                  exact ht_step_deg2_23 hconn htf hdeg23 hD hno_bridge v u₂ u₁ x y₁ y₂ hnu1.symm hy12 hd1 hNv' hNu2' hNu1' ih
                · exact ht_step_deg2_33 hconn htf hdeg23 hno_bridge v u₁ u₂ hnu1 hNv hd1 hd2 ih
              · push Not at hex2
                have h3 : ∀ v : Fin n, G.degree v = 3 := fun v => by have := hdeg23 v; have := hex2 v; omega
                exact ht_step_3reg hconn htf h3 ih
    · -- Disconnected: split into one component `K` and its complement!
      have hne_fin' : Nonempty (Fin n) := hne_fin
      obtain ⟨v₀⟩ := hne_fin'
      let S : Finset (Fin n) := compVerts G (G.connectedComponentMk v₀)
      have hSne : S.Nonempty := ⟨v₀, mem_compVerts.mpr rfl⟩
      have hScne : Sᶜ.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall : ∀ z : Fin n, z ∈ S := fun z => by
          by_contra hz; exact Finset.notMem_empty z (hempty ▸ Finset.mem_compl.mpr hz)
        exact hconn ⟨fun a b => SimpleGraph.ConnectedComponent.exact ((mem_compVerts.mp (hall a)).trans (mem_compVerts.mp (hall b)).symm)⟩
      have hcut0 : cutEdges G S = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
        obtain ⟨heG, a, ha, b, hbN, rfl⟩ := mem_cutEdges.mp he
        exact hbN (mem_compVerts.mpr ((adj_same_comp (mem_edgeFinset_adj.mp heG)).symm.trans (mem_compVerts.mp ha)))
      have hSc_pos := hScne.card_pos
      have hS_pos := hSne.card_pos
      have hsum_c : S.card + Sᶜ.card = n := by have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
      have hIH1 := ih S.card (by omega) (induceFin G S)
        (induceFin_cliqueFree S htf) (fun i => (induceFin_degree_le S i).trans (hdeg _))
      have hIH2 := ih Sᶜ.card (by omega) (induceFin G Sᶜ)
        (induceFin_cliqueFree Sᶜ htf) (fun i => (induceFin_degree_le Sᶜ i).trans (hdeg _))
      rw [induceFin_edge_card] at hIH1 hIH2
      obtain ⟨ha, he, hnd⟩ := union_comps_add G S hcut0
      omega

/-- **Heckman–Thomas Linear-Deficit Independent-Set Bound (2001):**
Every finite triangle-free simple graph `G` with maximum degree `≤ 3` satisfies
`13 * |V(G)| ≤ 28 * α(G) + 2 * |E(G)|` (equivalently `28 * α(G) ≥ 10 * |V(G)| + (3 * |V(G)| - 2 * |E(G)|)`),
retaining the full degree-deficit slack discarded by Staton's `5 / 14` bound. -/
theorem triangleFree_subcubic_indep_deficit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : G.CliqueFree 3) (hd : ∀ v : V, G.degree v ≤ 3) :
    13 * Fintype.card V ≤ 28 * indepNum G + 2 * G.edgeFinset.card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := {
    Adj := fun i j => G.Adj (e.symm i) (e.symm j)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun i h => G.loopless.irrefl _ h⟩
  }
  let eIso : G ≃g G' := {
    toEquiv := e
    map_rel_iff' := fun {_ _} => by change G.Adj (e.symm (e _)) (e.symm (e _)) ↔ _; simp
  }
  have htf' : G'.CliqueFree 3 := cliqueFree_three_congr eIso ht
  have hdeg' : ∀ i : Fin (Fintype.card V), G'.degree i ≤ 3 := fun i => by
    have := hd (e.symm i)
    rwa [← degree_congr eIso (e.symm i), show eIso (e.symm i) = i from e.apply_symm_apply i] at this
  have hHT := heckman_thomas_bound_fin (Fintype.card V) G' htf' hdeg'
  have hdef := subcubic_deficit_bound G' hdeg'
  rw [← indepNum_congr eIso, ← edgeFinset_card_congr eIso] at hHT
  rw [← edgeFinset_card_congr eIso] at hdef
  omega

/-- **Staton's `5 / 14` Theorem (via Heckman–Thomas 2001):**
Every finite triangle-free graph `G` with maximum degree `≤ 3` satisfies
`5 * |V(G)| ≤ 14 * α(G)`. -/
theorem staton_subcubic_triangleFree_indep {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (htf : G.CliqueFree 3) (hdeg : ∀ v : W, G.degree v ≤ 3) :
    5 * Fintype.card W ≤ 14 * indepNum G := by
  have hdef := triangleFree_subcubic_indep_deficit G htf hdeg
  have hhand : 2 * G.edgeFinset.card ≤ 3 * Fintype.card W := by
    have hsum := sum_degree_eq_two_edges G
    have hle : ∑ v : W, G.degree v ≤ ∑ _v : W, 3 := Finset.sum_le_sum fun v _ => hdeg v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    omega
  omega

end StatonFiveFourteenths

/-! ## Section 3: Matching-vs-Independence Duality & Deficit-`≥ 3` / `C₅` Refinement -/

section MatchingVsIndependence

/-- Canonical undirected 5-cycle `C₅` on `Fin 5`. -/
def cycleGraph5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

/-- **General Tutte–Berge Odd-Component Independence Decomposition:**
for EVERY finite simple graph `G`, there exists a barrier `U ⊆ V` such that
`2 * (|V| - ν(G)) = ∑_{C ∈ comps(G - U)} (|C| + [|C| odd])` and
`∑_{C ∈ comps(G - U)} α(G[C]) ≤ α(G)`. -/
theorem tutte_berge_component_indep_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) :
    ∃ U : Finset W,
      2 * (Fintype.card W - matchingNumber G) =
        ∑ C : (deleteVerts G U).ConnectedComponent,
          (if Odd (compVerts (deleteVerts G U) C).card
           then (compVerts (deleteVerts G U) C).card + 1
           else (compVerts (deleteVerts G U) C).card) ∧
      ∑ C : (deleteVerts G U).ConnectedComponent,
          indepNum (G.induce (((compVerts (deleteVerts G U) C).image Subtype.val : Finset W) : Set W)) ≤
        indepNum G := by
  obtain ⟨U, hTB⟩ := tutte_berge_formula G
  let HU := deleteVerts G U
  refine ⟨U, ?_, ?_⟩
  · have hcard_U : Fintype.card {v : W // v ∉ U} + U.card = Fintype.card W := by
      have hle : U.card ≤ Fintype.card W := Finset.card_le_univ U
      have h := Finset.card_compl U
      simp only [Fintype.card_subtype_compl]
      rw [Fintype.card_coe]; omega
    have hsum_v : ∑ C : HU.ConnectedComponent, (compVerts HU C).card = Fintype.card {v : W // v ∉ U} :=
      sum_compVerts_card HU
    have hsum_odd : oddComponents HU =
        ∑ C : HU.ConnectedComponent, (if Odd (compVerts HU C).card then 1 else 0) := by
      dsimp only [oddComponents]; rw [Finset.card_filter]
    have hsplit : ∑ C : HU.ConnectedComponent,
        (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) =
        (∑ C : HU.ConnectedComponent, (compVerts HU C).card) +
        (∑ C : HU.ConnectedComponent, (if Odd (compVerts HU C).card then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C _ => by split_ifs <;> omega
    rw [hsplit, hsum_v, ← hsum_odd]
    have h2m : 2 * matchingNumber G + oddComponents HU = Fintype.card W + U.card := hTB
    omega
  · have hpick : ∀ C : HU.ConnectedComponent,
        ∃ I : Finset W,
          (∀ v ∈ I, ∃ hn : v ∉ U, HU.connectedComponentMk ⟨v, hn⟩ = C) ∧
          (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
          I.card = indepNum (G.induce (((compVerts HU C).image Subtype.val : Finset W) : Set W)) := by
      intro C
      let S : Finset W := (compVerts HU C).image Subtype.val
      obtain ⟨J, hJind, hJcard⟩ := exists_maxIndep (G.induce (S : Set W))
      refine ⟨J.image Subtype.val, fun v hv => ?_, fun u hu v hv hadj => ?_, ?_⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp a.2
        exact ⟨hxe ▸ x.2, by
          have : (⟨a.1, hxe ▸ x.2⟩ : {w : W // w ∉ U}) = x := Subtype.ext hxe.symm
          rw [this]; exact mem_compVerts.mp hx⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        exact hJind a ha b hb hadj
      · exact (Finset.card_image_of_injective J Subtype.val_injective).trans hJcard
    let IC (C : HU.ConnectedComponent) := (hpick C).choose
    have hIC_disj : Set.PairwiseDisjoint (Finset.univ : Finset HU.ConnectedComponent) IC :=
      fun C₁ _ C₂ _ hne => Finset.disjoint_left.mpr fun v h1 h2 => by
        obtain ⟨_, hc1⟩ := (hpick C₁).choose_spec.1 v h1
        obtain ⟨_, hc2⟩ := (hpick C₂).choose_spec.1 v h2
        exact hne (hc1.symm.trans hc2)
    let Iall : Finset W := Finset.univ.biUnion IC
    have hIall_ind : ∀ u ∈ Iall, ∀ v ∈ Iall, ¬ G.Adj u v := fun u h1 v h2 hadj => by
      obtain ⟨C₁, _, hu1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨C₂, _, hv2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨hn1, hc1⟩ := (hpick C₁).choose_spec.1 u hu1
      obtain ⟨hn2, hc2⟩ := (hpick C₂).choose_spec.1 v hv2
      by_cases hC : C₁ = C₂
      · subst hC; exact (hpick C₁).choose_spec.2.1 u hu1 v hv2 hadj
      · have hsame : HU.connectedComponentMk ⟨u, hn1⟩ = HU.connectedComponentMk ⟨v, hn2⟩ :=
          adj_same_comp (show HU.Adj ⟨u, hn1⟩ ⟨v, hn2⟩ from hadj)
        exact hC (hc1.symm.trans (hsame.trans hc2))
    calc ∑ C : HU.ConnectedComponent,
            indepNum (G.induce (((compVerts HU C).image Subtype.val : Finset W) : Set W))
        = ∑ C : HU.ConnectedComponent, (IC C).card :=
            Finset.sum_congr rfl fun C _ => (hpick C).choose_spec.2.2.symm
      _ = Iall.card := (Finset.card_biUnion hIC_disj).symm
      _ ≤ indepNum G := card_le_indepNum hIall_ind

/-- **General Triangle-Free Subcubic Matching-vs-Independence Bound:**
for every finite triangle-free subcubic simple graph `G`,
`2 * (|V(G)| - ν(G)) ≤ 3 * α(G)`. -/
theorem triangleFree_subcubic_two_card_sub_matching_le_three_indep
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (htf : G.CliqueFree 3) (hdeg : ∀ v : W, G.degree v ≤ 3) :
    2 * (Fintype.card W - matchingNumber G) ≤ 3 * indepNum G := by
  obtain ⟨U, h2tau, hsum_ind⟩ := tutte_berge_component_indep_decomp G
  let HU := deleteVerts G U
  have harith : ∀ m a : ℕ, 5 * m ≤ 14 * a → (if Odd m then m + 1 else m) ≤ 3 * a := fun m a h => by
    by_cases ho : Odd m
    · rw [ite_eq_left ho]
      by_cases hlt : m < 14
      · interval_cases m
        all_goals
          first
          | omega
          | (obtain ⟨k, hk⟩ := ho; omega)
      · omega
    · rw [ite_eq_right ho]; omega
  have hcomp : ∀ C : HU.ConnectedComponent,
      (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) ≤
        3 * indepNum (G.induce (((compVerts HU C).image Subtype.val : Finset W) : Set W)) := by
    intro C
    let S : Finset W := (compVerts HU C).image Subtype.val
    let HS : SimpleGraph {v : W // v ∈ S} := G.induce (S : Set W)
    have hScard : Fintype.card {v : W // v ∈ S} = (compVerts HU C).card := by
      rw [Fintype.card_coe, Finset.card_image_of_injective _ Subtype.val_injective]
    have htfS : HS.CliqueFree 3 := fun s hs => by
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
    have hdegS : ∀ a : {v : W // v ∈ S}, HS.degree a ≤ 3 := fun a => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree (G := HS)]
      calc (HS.neighborFinset a).card
          ≤ (G.neighborFinset a.1).card := Finset.card_le_card_of_injOn Subtype.val
              (fun b hb => (SimpleGraph.mem_neighborFinset G _ _).mpr
                ((SimpleGraph.mem_neighborFinset HS _ _).mp hb))
              (fun _ _ _ _ h => Subtype.ext h)
        _ = G.degree a.1 := by convert SimpleGraph.card_neighborFinset_eq_degree (G := G) a.1
        _ ≤ 3 := hdeg a.1
    have hstat := staton_subcubic_triangleFree_indep HS htfS hdegS
    rw [hScard] at hstat
    exact harith _ _ hstat
  calc 2 * (Fintype.card W - matchingNumber G)
      = ∑ C : HU.ConnectedComponent,
          (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) := h2tau
    _ ≤ ∑ C : HU.ConnectedComponent,
          3 * indepNum (G.induce (((compVerts HU C).image Subtype.val : Finset W) : Set W)) :=
        Finset.sum_le_sum fun C _ => hcomp C
    _ = 3 * ∑ C : HU.ConnectedComponent,
          indepNum (G.induce (((compVerts HU C).image Subtype.val : Finset W) : Set W)) := by
        rw [← Finset.mul_sum]
    _ ≤ 3 * indepNum G := Nat.mul_le_mul_left 3 hsum_ind

/-- **Perfect-Matching `7 / 5` Specialization:**
if a finite triangle-free subcubic graph `G` has a perfect matching, then
`5 * (|V(G)| - ν(G)) ≤ 7 * α(G)`. -/
theorem triangleFree_subcubic_perfectMatching_five_sub_le_seven_indep
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (htf : G.CliqueFree 3) (hdeg : ∀ v : W, G.degree v ≤ 3)
    (hpm : HasPerfectMatching G) :
    5 * (Fintype.card W - matchingNumber G) ≤ 7 * indepNum G := by
  have h2m : 2 * matchingNumber G = Fintype.card W :=
    (hasPerfectMatching_iff_two_mul_matchingNumber_eq G).mp hpm
  have hstat := staton_subcubic_triangleFree_indep G htf hdeg
  omega

/-- **Bridgeless Cubic `7 / 5` Specialization (Petersen + Staton):**
every finite triangle-free bridgeless 3-regular graph satisfies `5 * (|V(G)| - ν(G)) ≤ 7 * α(G)`. -/
theorem triangleFree_bridgeless_cubic_five_sub_le_seven_indep
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (htf : G.CliqueFree 3) (hreg : ∀ v : W, G.degree v = 3)
    (hnob : ∀ e ∈ G.edgeSet, ¬G.IsBridge e) :
    5 * (Fintype.card W - matchingNumber G) ≤ 7 * indepNum G :=
  triangleFree_subcubic_perfectMatching_five_sub_le_seven_indep G htf
    (fun v => le_of_eq (hreg v)) (bridgeless_cubic_hasPerfectMatching G hreg hnob)

/-- Every 5-vertex triangle-free simple graph with independence number `≤ 2` is isomorphic to `C₅`. -/
theorem triangleFree_card_five_indepNum_le_two_iso_cycle5
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (hcard : Fintype.card W = 5) (htf : G.CliqueFree 3) (hind : indepNum G ≤ 2) :
    Nonempty (G ≃g cycleGraph5) := by
  have hdeg_le : ∀ v : W, G.degree v ≤ 2 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb_ind : ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, ¬ G.Adj a b := fun a ha b hb hab =>
      htf {v, a, b} (SimpleGraph.is3Clique_iff.mpr ⟨v, a, b,
        (SimpleGraph.mem_neighborFinset G v a).mp ha,
        (SimpleGraph.mem_neighborFinset G v b).mp hb, hab, rfl⟩)
    exact (card_le_indepNum hnb_ind).trans hind
  have hdeg_ge : ∀ v : W, 2 ≤ G.degree v := by
    intro v
    by_contra hlt
    let NonNb : Finset W := (Finset.univ.erase v) \ G.neighborFinset v
    have hNN_card : 3 ≤ NonNb.card := by
      have h1 : (Finset.univ.erase v).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w).mp hw)).symm,
          Finset.mem_univ w⟩
      rw [Finset.card_sdiff_of_subset hsub, h1, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    by_cases hpair : ∃ a ∈ NonNb, ∃ b ∈ NonNb, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnadj⟩ := hpair
      have hav : a ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).1
      have hbv : b ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
      have hna : ¬ G.Adj v a := fun h => (Finset.mem_sdiff.mp ha).2 ((SimpleGraph.mem_neighborFinset G v a).mpr h)
      have hnb : ¬ G.Adj v b := fun h => (Finset.mem_sdiff.mp hb).2 ((SimpleGraph.mem_neighborFinset G v b).mpr h)
      have h3 : ({v, a, b} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
      have hi3 : ∀ x ∈ ({v, a, b} : Finset W), ∀ y ∈ ({v, a, b} : Finset W), ¬ G.Adj x y := by
        intro x hx y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _
        · exact hna
        · exact hnb
        · exact fun h => hna h.symm
        · exact G.loopless.irrefl _
        · exact hnadj
        · exact fun h => hnb h.symm
        · exact fun h => hnadj h.symm
        · exact G.loopless.irrefl _
      have := card_le_indepNum hi3
      omega
    · push Not at hpair
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hNN_card
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
      exact htf {a, b, c} (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c,
        hpair a (hTsub (by simp)) b (hTsub (by simp)) hab,
        hpair a (hTsub (by simp)) c (hTsub (by simp)) hac,
        hpair b (hTsub (by simp)) c (hTsub (by simp)) hbc, rfl⟩)
  have hdeg2 : ∀ v : W, G.degree v = 2 := fun v => le_antisymm (hdeg_le v) (hdeg_ge v)
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hne
  obtain ⟨v1, v4, h14, hN0⟩ := Finset.card_eq_two.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G) v0, hdeg2 v0])
  have h01 : G.Adj v0 v1 := (SimpleGraph.mem_neighborFinset G v0 v1).mp (hN0 ▸ by simp)
  have h04 : G.Adj v0 v4 := (SimpleGraph.mem_neighborFinset G v0 v4).mp (hN0 ▸ by simp)
  have h01_ne : v0 ≠ v1 := G.ne_of_adj h01
  have h04_ne : v0 ≠ v4 := G.ne_of_adj h04
  have hn14 : ¬ G.Adj v1 v4 := fun h =>
    htf {v0, v1, v4} (SimpleGraph.is3Clique_iff.mpr ⟨v0, v1, v4, h01, h04, h, rfl⟩)
  have hN1_er : ((G.neighborFinset v1).erase v0).card = 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v1 v0).mpr h01.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v1]
  obtain ⟨v2, hN1_eq⟩ := Finset.card_eq_one.mp hN1_er
  have h12 : G.Adj v1 v2 := by
    have hm : v2 ∈ (G.neighborFinset v1).erase v0 := hN1_eq ▸ Finset.mem_singleton_self v2
    exact (SimpleGraph.mem_neighborFinset G v1 v2).mp (Finset.mem_of_mem_erase hm)
  have h20_ne : v2 ≠ v0 := by
    have hm : v2 ∈ (G.neighborFinset v1).erase v0 := hN1_eq ▸ Finset.mem_singleton_self v2
    exact (Finset.mem_erase.mp hm).1
  have h21_ne : v2 ≠ v1 := (G.ne_of_adj h12).symm
  have h24_ne : v2 ≠ v4 := fun h => hn14 (h ▸ h12)
  have hN2_er : ((G.neighborFinset v2).erase v1).card = 1 := by
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v2 v1).mpr h12.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v2]
  obtain ⟨v3, hN2_eq⟩ := Finset.card_eq_one.mp hN2_er
  have h23 : G.Adj v2 v3 := by
    have hm : v3 ∈ (G.neighborFinset v2).erase v1 := hN2_eq ▸ Finset.mem_singleton_self v3
    exact (SimpleGraph.mem_neighborFinset G v2 v3).mp (Finset.mem_of_mem_erase hm)
  have h31_ne : v3 ≠ v1 := by
    have hm : v3 ∈ (G.neighborFinset v2).erase v1 := hN2_eq ▸ Finset.mem_singleton_self v3
    exact (Finset.mem_erase.mp hm).1
  have h32_ne : v3 ≠ v2 := (G.ne_of_adj h23).symm
  have h30_ne : v3 ≠ v0 := fun h => by
    have h20 : G.Adj v0 v2 := (h ▸ h23).symm
    have hm : v2 ∈ ({v1, v4} : Finset W) := hN0 ▸ (SimpleGraph.mem_neighborFinset G v0 v2).mpr h20
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm.elim h21_ne h24_ne
  have h34_ne : v3 ≠ v4 := by
    intro h34
    subst h34
    -- Then `{v0, v1, v2, v3}` is a 4-cycle; the 5th vertex `w` has no available neighbor!
    have h4card : ({v0, v1, v2, v3} : Finset W).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20_ne.symm, h30_ne.symm]),
        Finset.card_insert_of_notMem (by simp [h21_ne.symm, h31_ne.symm]), Finset.card_pair h32_ne.symm]
    obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({v0, v1, v2, v3} : Finset W).card < (Finset.univ : Finset W).card by
        rw [Finset.card_univ, hcard, h4card]; omega)
    have hNw_pos : 0 < (G.neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 w]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hNw_pos
    have hwu : G.Adj w u := (SimpleGraph.mem_neighborFinset G w u).mp hu
    have hu_in : u ∈ ({v0, v1, v2, v3} : Finset W) := by
      by_contra hun
      have hsub : ({w, u, v0, v1, v2, v3} : Finset W).card ≤ 5 :=
        (Finset.card_le_univ _).trans (by rw [hcard])
      have hwu_ne : w ≠ u := G.ne_of_adj hwu
      have h6 : ({w, u, v0, v1, v2, v3} : Finset W).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_insert, hwu_ne] using hw_not),
          Finset.card_insert_of_notMem hun, h4card]
      omega
    have hN1_full : G.neighborFinset v1 = {v0, v2} := by
      rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G v1 v0).mpr h01.symm), hN1_eq]
    have hN2_full : G.neighborFinset v2 = {v1, v3} := by
      rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G v2 v1).mpr h12.symm), hN2_eq]
    have hN3_full : G.neighborFinset v3 = {v0, v2} := by
      have hsub : ({v0, v2} : Finset W) ⊆ G.neighborFinset v3 := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact (SimpleGraph.mem_neighborFinset G v3 v0).mpr h04.symm
        · rw [hz]; exact (SimpleGraph.mem_neighborFinset G v3 v2).mpr h23.symm
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v3, Finset.card_pair h20_ne.symm])).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with hu | hu | hu | hu
    · rw [hu] at hwu
      have : w ∈ ({v1, v3} : Finset W) := hN0 ▸ (SimpleGraph.mem_neighborFinset G v0 w).mpr hwu.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw_not (by rcases this with hw' | hw' <;> simp [hw'])
    · rw [hu] at hwu
      have : w ∈ ({v0, v2} : Finset W) := hN1_full ▸ (SimpleGraph.mem_neighborFinset G v1 w).mpr hwu.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw_not (by rcases this with hw' | hw' <;> simp [hw'])
    · rw [hu] at hwu
      have : w ∈ ({v1, v3} : Finset W) := hN2_full ▸ (SimpleGraph.mem_neighborFinset G v2 w).mpr hwu.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw_not (by rcases this with hw' | hw' <;> simp [hw'])
    · rw [hu] at hwu
      have : w ∈ ({v0, v2} : Finset W) := hN3_full ▸ (SimpleGraph.mem_neighborFinset G v3 w).mpr hwu.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact hw_not (by rcases this with hw' | hw' <;> simp [hw'])
  -- Now `{v0, v1, v2, v3, v4}` are all 5 distinct vertices! Show `G.Adj v3 v4`.
  have h5card : ({v0, v1, v2, v3, v4} : Finset W).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20_ne.symm, h30_ne.symm, h04_ne]),
      Finset.card_insert_of_notMem (by simp [h21_ne.symm, h31_ne.symm, h14]),
      Finset.card_insert_of_notMem (by simp [h32_ne.symm, h24_ne]),
      Finset.card_pair h34_ne]
  have huniv : ({v0, v1, v2, v3, v4} : Finset W) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [h5card, hcard])
  have hN1_full : G.neighborFinset v1 = {v0, v2} := by
    rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G v1 v0).mpr h01.symm), hN1_eq]
  have hN2_full : G.neighborFinset v2 = {v1, v3} := by
    rw [← Finset.insert_erase ((SimpleGraph.mem_neighborFinset G v2 v1).mpr h12.symm), hN2_eq]
  have h34 : G.Adj v3 v4 := by
    have hN3_er : ((G.neighborFinset v3).erase v2).card = 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v3 v2).mpr h23.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v3]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hN3_er
    have h3u : G.Adj v3 u :=
      (SimpleGraph.mem_neighborFinset G v3 u).mp
        (Finset.mem_of_mem_erase (hu_eq ▸ Finset.mem_singleton_self u))
    have hu2 : u ≠ v2 := (Finset.mem_erase.mp (hu_eq ▸ Finset.mem_singleton_self u)).1
    have hu3 : u ≠ v3 := (G.ne_of_adj h3u).symm
    have hu_mem : u ∈ ({v0, v1, v2, v3, v4} : Finset W) := huniv ▸ Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with hu | hu | hu | hu | hu
    · rw [hu] at h3u
      have : v3 ∈ ({v1, v4} : Finset W) := hN0 ▸ (SimpleGraph.mem_neighborFinset G v0 v3).mpr h3u.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact (this.elim h31_ne h34_ne).elim
    · rw [hu] at h3u
      have : v3 ∈ ({v0, v2} : Finset W) := hN1_full ▸ (SimpleGraph.mem_neighborFinset G v1 v3).mpr h3u.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact (this.elim h30_ne h32_ne).elim
    · exact (hu2 hu).elim
    · exact (hu3 hu).elim
    · rw [hu] at h3u; exact h3u
  have hN3_full : G.neighborFinset v3 = {v2, v4} := by
    have hsub : ({v2, v4} : Finset W) ⊆ G.neighborFinset v3 := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact (SimpleGraph.mem_neighborFinset G v3 v2).mpr h23.symm
      · rw [hz]; exact (SimpleGraph.mem_neighborFinset G v3 v4).mpr h34
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v3, Finset.card_pair h24_ne])).symm
  have hN4_full : G.neighborFinset v4 = {v0, v3} := by
    have hsub : ({v0, v3} : Finset W) ⊆ G.neighborFinset v4 := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact (SimpleGraph.mem_neighborFinset G v4 v0).mpr h04.symm
      · rw [hz]; exact (SimpleGraph.mem_neighborFinset G v4 v3).mpr h34.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 v4, Finset.card_pair h30_ne.symm])).symm
  let f : Fin 5 → W
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => v3
    | 4 => v4
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals
      first
      | exact absurd hij h01_ne
      | exact absurd hij h20_ne.symm
      | exact absurd hij h30_ne.symm
      | exact absurd hij h04_ne
      | exact absurd hij h01_ne.symm
      | exact absurd hij h21_ne.symm
      | exact absurd hij h31_ne.symm
      | exact absurd hij h14
      | exact absurd hij h20_ne
      | exact absurd hij h21_ne
      | exact absurd hij h32_ne.symm
      | exact absurd hij h24_ne
      | exact absurd hij h30_ne
      | exact absurd hij h31_ne
      | exact absurd hij h32_ne
      | exact absurd hij h34_ne
      | exact absurd hij h04_ne.symm
      | exact absurd hij h14.symm
      | exact absurd hij h24_ne.symm
      | exact absurd hij h34_ne.symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩
  let e : Fin 5 ≃ W := Equiv.ofBijective f hf_bij
  have hrel : ∀ i j : Fin 5, G.Adj (e i) (e j) ↔ cycleGraph5.Adj i j := by
    intro i j
    have hadj_iff : ∀ u v : W, G.Adj u v ↔ v ∈ G.neighborFinset u := fun u v =>
      (SimpleGraph.mem_neighborFinset G u v).symm
    change G.Adj (f i) (f j) ↔ cycleGraph5.Adj i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, cycleGraph5, hadj_iff, hN0, hN1_full, hN2_full, hN3_full, hN4_full,
        Finset.mem_insert, Finset.mem_singleton]
    all_goals
      simp [h01_ne, h01_ne.symm, h04_ne, h04_ne.symm, h14, h14.symm,
        h20_ne, h20_ne.symm, h21_ne, h21_ne.symm, h24_ne, h24_ne.symm,
        h30_ne, h30_ne.symm, h31_ne, h31_ne.symm, h32_ne, h32_ne.symm, h34_ne, h34_ne.symm]
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := ?_ }⟩
  intro a b
  simpa [e.apply_symm_apply] using (hrel (e.symm a) (e.symm b)).symm

/-- **Deficit-`≥ 3` Pentagon-Counting Matching-vs-Independence Refinement:**
if `G` is finite, triangle-free, subcubic, and every odd-order connected induced subgraph `S` has
degree deficit at least `3` (`3 + 2 * |E(G[S])| ≤ 3 * |S|`), then there exists a family `Cs` of
pairwise disjoint, pairwise nonadjacent induced `C₅`-subgraphs of `G` such that
`7 * (|V(G)| - ν(G)) ≤ 10 * α(G) + |Cs|`. -/
theorem triangleFree_subcubic_noDeficitOne_seven_sub_le_ten_indep_add_c5
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (htf : G.CliqueFree 3) (hdeg : ∀ v : W, G.degree v ≤ 3)
    (hdef3 : ∀ S : Finset W, Odd S.card → (G.induce (S : Set W)).Connected →
      3 + 2 * (innerEdges G S).card ≤ 3 * S.card) :
    ∃ Cs : Finset (Finset W),
      (∀ S ∈ Cs, Nonempty (G.induce (S : Set W) ≃g cycleGraph5)) ∧
      (∀ S₁ ∈ Cs, ∀ S₂ ∈ Cs, S₁ ≠ S₂ → Disjoint S₁ S₂ ∧ ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) ∧
      7 * (Fintype.card W - matchingNumber G) ≤ 10 * indepNum G + Cs.card := by
  obtain ⟨U, h2tau, hsum_ind⟩ := tutte_berge_component_indep_decomp G
  let HU := deleteVerts G U
  let liftC : HU.ConnectedComponent → Finset W := fun C => (compVerts HU C).image Subtype.val
  have hlift_inj : Function.Injective liftC := by
    intro C₁ C₂ heq
    obtain ⟨x, hx⟩ := C₁.exists_rep
    have hmem : x.1 ∈ liftC C₂ := heq ▸ Finset.mem_image.mpr ⟨x, mem_compVerts.mpr hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    have hxy : y = x := Subtype.ext hyx
    subst hxy
    exact hx.symm.trans (mem_compVerts.mp hy)
  have hlift_conn : ∀ C : HU.ConnectedComponent, (G.induce (liftC C : Set W)).Connected := by
    intro C
    obtain ⟨x₀, hx₀⟩ := C.exists_rep
    refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_)
      ⟨⟨x₀.1, Finset.mem_image.mpr ⟨x₀, mem_compVerts.mpr hx₀, rfl⟩⟩⟩
    obtain ⟨xa, hxa, hae⟩ := Finset.mem_image.mp a.2
    obtain ⟨xb, hxb, hbe⟩ := Finset.mem_image.mp b.2
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact
      ((mem_compVerts.mp hxa).trans (mem_compVerts.mp hxb).symm)
    have hlift_w : ∀ {p q : {v : W // v ∉ U}} (wl : HU.Walk p q)
        (hp : p ∈ compVerts HU C) (hq : q ∈ compVerts HU C),
        (G.induce (liftC C : Set W)).Reachable
          ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
          ⟨q.1, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩ := by
      intro p q wl
      induction wl with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons p r q hadj rest ih =>
        intro hp hq
        have hr : r ∈ compVerts HU C :=
          mem_compVerts.mpr ((adj_same_comp hadj).symm.trans (mem_compVerts.mp hp))
        have hstep : (G.induce (liftC C : Set W)).Adj
            ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
            ⟨r.1, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩ := hadj
        exact (SimpleGraph.Adj.reachable hstep).trans (ih hr hq)
    have hr := hlift_w w hxa hxb
    have ha_eq : (⟨xa.1, Finset.mem_image.mpr ⟨xa, hxa, rfl⟩⟩ : (liftC C : Set W)) = a :=
      Subtype.ext hae
    have hb_eq : (⟨xb.1, Finset.mem_image.mpr ⟨xb, hxb, rfl⟩⟩ : (liftC C : Set W)) = b :=
      Subtype.ext hbe
    rwa [ha_eq, hb_eq] at hr
  have harith_odd : ∀ m a : ℕ, Odd m → 10 * m + 3 ≤ 28 * a →
      7 * (m + 1) ≤ 20 * a ∨ (m = 5 ∧ a = 2) := by
    intro m a ho h
    by_cases hle : 7 * (m + 1) ≤ 20 * a
    · exact Or.inl hle
    · right
      obtain ⟨k, rfl⟩ := ho
      have hk_le : k ≤ 9 := by omega
      interval_cases k <;> omega
  let BadC : Finset HU.ConnectedComponent :=
    Finset.univ.filter fun C =>
      (liftC C).card = 5 ∧ indepNum (G.induce (liftC C : Set W)) = 2
  let Cs : Finset (Finset W) := BadC.image liftC
  have hCs_card : Cs.card = BadC.card := Finset.card_image_of_injective BadC hlift_inj
  have hcomp_bound : ∀ C : HU.ConnectedComponent,
      7 * (if Odd (compVerts HU C).card then (compVerts HU C).card + 1 else (compVerts HU C).card) ≤
        20 * indepNum (G.induce (liftC C : Set W)) + (if C ∈ BadC then 2 else 0) := by
    intro C
    let S := liftC C
    let HS := G.induce (S : Set W)
    have hScard : S.card = (compVerts HU C).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hFcard : Fintype.card (S : Set W) = S.card := Fintype.card_coe S
    have htfS : HS.CliqueFree 3 := fun s hs => by
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
    have hdegS : ∀ a : (S : Set W), HS.degree a ≤ 3 := fun a => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree (G := HS)]
      calc (HS.neighborFinset a).card
          ≤ (G.neighborFinset a.1).card := Finset.card_le_card_of_injOn Subtype.val
              (fun b hb => (SimpleGraph.mem_neighborFinset G _ _).mpr
                ((SimpleGraph.mem_neighborFinset HS _ _).mp hb))
              (fun _ _ _ _ h => Subtype.ext h)
        _ = G.degree a.1 := by convert SimpleGraph.card_neighborFinset_eq_degree (G := G) a.1
        _ ≤ 3 := hdeg a.1
    by_cases ho : Odd (compVerts HU C).card
    · rw [ite_eq_left ho]
      have hoS : Odd S.card := hScard.symm ▸ ho
      have hdef := triangleFree_subcubic_indep_deficit HS htfS hdegS
      have hEdgeEq : ∀ {inst : Fintype HS.edgeSet},
          (@SimpleGraph.edgeFinset _ HS inst).card = (innerEdges G S).card := by
        intro inst
        refine Finset.card_bij (fun e _ => e.map Subtype.val)
          (fun e he => by
            induction e using Sym2.ind with | h u v =>
            have huv : G.Adj u.1 v.1 := SimpleGraph.mem_edgeFinset.mp he
            exact mem_innerEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr huv,
              fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact Subtype.prop _⟩)
          (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
          (fun f hf => by
            obtain ⟨hfG, hsub⟩ := mem_innerEdges.mp hf
            induction f using Sym2.ind with | h u v =>
            have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hfG
            refine ⟨s(⟨u, hsub u (Sym2.mem_mk_left _ _)⟩, ⟨v, hsub v (Sym2.mem_mk_right _ _)⟩),
              SimpleGraph.mem_edgeFinset.mpr huv, rfl⟩)
      rw [hFcard, hEdgeEq] at hdef
      have hd3 := hdef3 S hoS (hlift_conn C)
      have h10 : 10 * S.card + 3 ≤ 28 * indepNum HS := by omega
      have hHS_eq : indepNum HS = indepNum (G.induce (liftC C : Set W)) := rfl
      rcases harith_odd S.card (indepNum HS) hoS h10 with hok | ⟨h5, h2⟩
      · rw [← hScard]; omega
      · have hCbad : C ∈ BadC := Finset.mem_filter.mpr ⟨Finset.mem_univ C, h5, h2⟩
        rw [ite_eq_left hCbad, ← hScard, h5, ← hHS_eq, h2]
    · rw [ite_eq_right ho]
      have hstat := staton_subcubic_triangleFree_indep HS htfS hdegS
      have hHS_eq : indepNum HS = indepNum (G.induce (liftC C : Set W)) := rfl
      rw [hFcard, hScard, hHS_eq] at hstat
      omega
  refine ⟨Cs, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨C, hCbad, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨_, h5, h2⟩ := Finset.mem_filter.mp hCbad
    have htfS : (G.induce (liftC C : Set W)).CliqueFree 3 := fun s hs => by
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact htf {a.1, b.1, c.1} (SimpleGraph.is3Clique_iff.mpr ⟨a.1, b.1, c.1, hab, hac, hbc, rfl⟩)
    exact triangleFree_card_five_indepNum_le_two_iso_cycle5 (G.induce (liftC C : Set W))
      ((Fintype.card_coe (liftC C)).trans h5) htfS (le_of_eq h2)
  · intro S₁ h1 S₂ h2 hne
    obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp h2
    have hCne : C₁ ≠ C₂ := fun h => hne (h ▸ rfl)
    refine ⟨Finset.disjoint_left.mpr fun v hv1 hv2 => ?_, fun u hu v hv hadj => ?_⟩
    · obtain ⟨x₁, hx1, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨x₂, hx2, hxEq⟩ := Finset.mem_image.mp hv2
      have : x₁ = x₂ := Subtype.ext hxEq.symm
      subst this
      exact hCne ((mem_compVerts.mp hx1).symm.trans (mem_compVerts.mp hx2))
    · obtain ⟨x₁, hx1, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨x₂, hx2, rfl⟩ := Finset.mem_image.mp hv
      have hsame : HU.connectedComponentMk x₁ = HU.connectedComponentMk x₂ :=
        adj_same_comp (show HU.Adj x₁ x₂ from hadj)
      exact hCne ((mem_compVerts.mp hx1).symm.trans (hsame.trans (mem_compVerts.mp hx2)))
  · have hdouble : 14 * (Fintype.card W - matchingNumber G) ≤ 20 * indepNum G + 2 * Cs.card := by
      calc 14 * (Fintype.card W - matchingNumber G)
          = 7 * (2 * (Fintype.card W - matchingNumber G)) := by omega
        _ = ∑ C : HU.ConnectedComponent,
              7 * (if Odd (compVerts HU C).card
                   then (compVerts HU C).card + 1 else (compVerts HU C).card) := by
              rw [h2tau, Finset.mul_sum]
        _ ≤ ∑ C : HU.ConnectedComponent,
              (20 * indepNum (G.induce (liftC C : Set W)) + (if C ∈ BadC then 2 else 0)) :=
              Finset.sum_le_sum fun C _ => hcomp_bound C
        _ = 20 * (∑ C : HU.ConnectedComponent, indepNum (G.induce (liftC C : Set W))) +
              2 * BadC.card := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              have hflt : Finset.univ.filter (fun C : HU.ConnectedComponent => C ∈ BadC) = BadC := by
                ext C; simp
              rw [← Finset.sum_filter, hflt, Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 20 * indepNum G + 2 * Cs.card := by
              have hsum_ind' : ∑ C : HU.ConnectedComponent,
                  indepNum (G.induce (liftC C : Set W)) ≤ indepNum G := hsum_ind
              rw [hCs_card]; omega
    omega

/-- **No-Induced-`C₅` `7 / 10` Specialization:**
if a finite triangle-free subcubic graph `G` has no odd connected induced subgraph of deficit `1`
and no induced 5-cycle, then `7 * (|V(G)| - ν(G)) ≤ 10 * α(G)`. -/
theorem triangleFree_subcubic_noDeficitOne_noC5_seven_sub_le_ten_indep
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (htf : G.CliqueFree 3) (hdeg : ∀ v : W, G.degree v ≤ 3)
    (hdef3 : ∀ S : Finset W, Odd S.card → (G.induce (S : Set W)).Connected →
      3 + 2 * (innerEdges G S).card ≤ 3 * S.card)
    (hnoC5 : ∀ S : Finset W, IsEmpty (G.induce (S : Set W) ≃g cycleGraph5)) :
    7 * (Fintype.card W - matchingNumber G) ≤ 10 * indepNum G := by
  obtain ⟨Cs, hC5, _, hle⟩ :=
    triangleFree_subcubic_noDeficitOne_seven_sub_le_ten_indep_add_c5 G htf hdeg hdef3
  have hCs0 : Cs = ∅ := Finset.eq_empty_of_forall_notMem fun S hS =>
    (hnoC5 S).elim (hC5 S hS).some
  rw [hCs0, Finset.card_empty, add_zero] at hle
  exact hle

end MatchingVsIndependence

end DATG.Core.IndependentSets
