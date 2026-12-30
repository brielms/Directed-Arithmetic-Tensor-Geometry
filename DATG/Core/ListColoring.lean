/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.PlanarDuality
import DATG.Core.MapContraction
import DATG.Core.Discharging
import DATG.Core.CombinatorialNullstellensatz
import DATG.Core.DirectedTreewidth
import DATG.Core.OrientationBalance
import DATG.Core.Bridges
import Mathlib.Tactic

/-!
# DATG.Core.ListColoring — List Coloring, Kernel-Perfect Choosability, Stable Matching, Galvin's Theorem, Dinitz's Conjecture & Planar 5-Choosability

Pure, maximum-generality list-coloring and choosability engine for `DATG.Core`, uniting:

1. **General List Coloring, Choosability, Degeneracy & Directed Acyclic List Coloring (`Section 1`):**
   - `IsListColoring`, `HasListColoring`, `IsKChoosable`, `IsDegenerate`, `IsAcyclicListColoring`,
     `HasAcyclicListColoring`, `IsKDichoosable`.
   - Subgraph/list monotonicity, injective-homomorphism and isomorphism invariance, universe-lifting
     for finite graphs (`IsKChoosable.hasListColoring_anyType`), ordinary colorability corollaries,
     and `k`-degeneracy $\implies (k + 1)$-choosability (`isKChoosable_of_isDegenerate`), yielding
     `planar_six_choosable`, `triangleFree_planar_four_choosable`, `partialKTree_choosable`, and
     `k4MinorFree_three_choosable`.
   - Unconditional directed acyclic list coloring (`directed_acyclicListColoring_of_degenerate`,
     `directed_acyclicListColoring_of_outDeg_lt`, `directed_acyclicListColoring_of_inDeg_lt`).

2. **Galvin's Kernel-Perfect List-Coloring Theorem (1995), Gale–Shapley Stable Matching, König
   Bipartite Edge-Coloring, Galvin's Theorem & Dinitz's Conjecture (`Section 2`):**
   - `hasListColoring_of_kernelPerfect_outDeg_lt`: for EVERY finite loopless digraph `D` that is
     kernel-perfect (`D.IsKernelPerfect Finset.univ`) and EVERY list assignment `L` with
     `∀ v, D.outDeg v < (L v).card`, the underlying simple graph is properly `L`-list-colorable.
   - `bipartite_listColoring_of_outDeg_lt` and `alon_tarsi_and_kernelPerfect_bridge` linking
     kernel-perfect orientations with the algebraic Alon–Tarsi engine in
     `DATG.Core.CombinatorialNullstellensatz` and `DATG.Core.Bridges`.
   - `exists_stable_matching`: Gale–Shapley deferred-acceptance theorem for arbitrary finite
     bipartite edge sets with strict linear preferences, yielding `bipartiteLineDigraph_isKernelPerfect`.
   - `konig_bipartite_edge_coloring`: König's edge-coloring theorem (`χ'(G) ≤ Δ`) for arbitrary
     finite bipartite simple graphs, deduced from `OrientationBalance.regular_bipartite_edge_coloring`.
   - `bipartite_lineGraph_choosable`: Galvin's Theorem (`χ_ℓ'(G) = Δ`) for every finite bipartite
     simple graph `G`, and `dinitz_grid_list_coloring` / `dinitz_latin_square_list_coloring`
     (Dinitz's Conjecture for arbitrary `n × n` grids).

3. **Barycentric Ring-Hub Triangulation & Algebraic Cycle-Cut Submap Surgery (`Section 3`):**
   - `triangulateCombMap`: non-inductive genus-preserving triangulation of any connected simple
     combinatorial map with `≥ 3` vertices into a simple connected triangulation on `D × Fin 9`.
   - `cutSubmap`: unified algebraic submap surgery along any simple cycle separating an interior
     face shore `F_in`, preserving vertex orbits, simplicity, connectedness, and interior face degrees.

4. **Planar Near-Triangulation List Coloring & Planar 5-Choosability (`Section 4`):**
   - `IsNearTriangulation`, `nearTriangulation_listColorable` (the classic inductive proof with two
     precolored adjacent outer vertices, outer lists of size `≥ 3`, and interior lists of size `≥ 5`),
     `planar_combMap_five_choosable` (for EVERY finite planar `CombMap M`), and
     `planar_combMap_five_colorable`.
-/

namespace DATG.Core.ListColoring

open scoped BigOperators Classical

/-! ## Section 1: General List Coloring, Choosability, Degeneracy & Acyclic List Coloring -/

section BasicAPI

/-- A coloring `c : V → C` is a proper `L`-list-coloring of `G` if `c v ∈ L v` for all `v` and
adjacent vertices receive distinct colors. -/
def IsListColoring {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) (c : V → C) : Prop :=
  (∀ v : V, c v ∈ L v) ∧ (∀ u v : V, G.Adj u v → c u ≠ c v)

/-- `G` admits a proper `L`-list-coloring. -/
def HasListColoring {V C : Type*} (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ c : V → C, IsListColoring G L c

/-- `G` is `k`-choosable (`k`-list-colorable) if every list assignment with `|L v| ≥ k` admits a
proper `L`-list-coloring. -/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) [DecidableEq C] (L : V → Finset C), (∀ v : V, k ≤ (L v).card) → HasListColoring G L

/-- A simple graph `G` is `k`-degenerate if every nonempty finite vertex subset contains a vertex
with at most `k` neighbors inside the subset. -/
def IsDegenerate {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ k

theorem IsListColoring.mono {V C : Type*} {G₁ G₂ : SimpleGraph V} {L₁ L₂ : V → Finset C}
    {c : V → C} (hG : G₁ ≤ G₂) (hL : ∀ v, L₁ v ⊆ L₂ v) (hc : IsListColoring G₂ L₁ c) :
    IsListColoring G₁ L₂ c :=
  ⟨fun v => hL v (hc.1 v), fun u v huv => hc.2 u v (hG huv)⟩

theorem HasListColoring.mono {V C : Type*} {G₁ G₂ : SimpleGraph V} {L₁ L₂ : V → Finset C}
    (hG : G₁ ≤ G₂) (hL : ∀ v, L₁ v ⊆ L₂ v) (h : HasListColoring G₂ L₁) :
    HasListColoring G₁ L₂ := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, hc.mono hG hL⟩

theorem HasListColoring.of_hom {V₁ V₂ C : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {L : V₂ → Finset C} (f : G₁ →g G₂) (h : HasListColoring G₂ L) :
    HasListColoring G₁ (fun v => L (f v)) := by
  rcases h with ⟨c, hcL, hcAdj⟩
  exact ⟨fun v => c (f v), fun v => hcL (f v), fun u v huv => hcAdj (f u) (f v) (f.map_rel huv)⟩

theorem HasListColoring.of_graphIso {V₁ V₂ C : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {L : V₂ → Finset C} (e : G₁ ≃g G₂) (h : HasListColoring G₂ L) :
    HasListColoring G₁ (fun v => L (e v)) :=
  h.of_hom e.toHom

theorem IsKChoosable.mono_graph {V : Type*} {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (hG : G₁ ≤ G₂) (h : IsKChoosable G₂ k) : IsKChoosable G₁ k :=
  fun C _ L hL => (h C L hL).mono hG (fun _ => Finset.Subset.rfl)

theorem IsKChoosable.mono_k {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsKChoosable G k₁) : IsKChoosable G k₂ :=
  fun C _ L hL => h C L (fun v => hk.trans (hL v))

/-- For finite graphs, `IsKChoosable G k` yields proper `L`-list-colorings over ANY color type
`C : Type*` in any universe. -/
theorem IsKChoosable.hasListColoring_anyType {V C : Type*} [Fintype V] [DecidableEq C]
    {G : SimpleGraph V} {k : ℕ} (h : IsKChoosable G k)
    (L : V → Finset C) (hL : ∀ v : V, k ≤ (L v).card) :
    HasListColoring G L := by
  let U : Finset C := Finset.univ.biUnion L
  let e : {a : C // a ∈ U} ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let L' : V → Finset (Fin U.card) := fun v =>
    (L v).attach.image fun a => e ⟨a.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, a.2⟩⟩
  have hL'_card : ∀ v : V, k ≤ (L' v).card := fun v => by
    have hinj : Function.Injective (fun a : {x // x ∈ L v} =>
        e ⟨a.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, a.2⟩⟩) := by
      intro a₁ a₂ heq
      have hsub := congrArg Subtype.val (e.injective heq)
      exact Subtype.ext hsub
    have hcard : (L' v).card = (L v).card := by
      dsimp only [L']
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rw [hcard]
    exact hL v
  obtain ⟨c', hc'L, hc'Adj⟩ := h (Fin U.card) L' hL'_card
  refine ⟨fun v => (e.symm (c' v)).1, fun v => ?_, fun u v huv hEq => ?_⟩
  · rcases Finset.mem_image.mp (hc'L v) with ⟨a, _, ha⟩
    have hsymm : e.symm (c' v) = ⟨a.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, a.2⟩⟩ := by
      rw [← ha, Equiv.symm_apply_apply]
    dsimp only
    rw [hsymm]
    exact a.2
  · apply hc'Adj u v huv
    apply e.symm.injective
    exact Subtype.ext hEq

/-- Injective edge-preserving maps pull back `k`-choosability (for arbitrary finite or infinite
graphs, by padding off-range vertices with dummy `k`-element lists over `C ⊕ Fin k`). -/
theorem IsKChoosable.of_inj_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k : ℕ} (f : V₁ → V₂) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v : V₁, G₁.Adj u v → G₂.Adj (f u) (f v))
    (h : IsKChoosable G₂ k) : IsKChoosable G₁ k := by
  intro C _ L hL
  let L₂ : V₂ → Finset (C ⊕ Fin k) := fun w =>
    if hw : ∃ v : V₁, f v = w then (L hw.choose).image Sum.inl
    else Finset.univ.image Sum.inr
  have hL₂_card : ∀ w : V₂, k ≤ (L₂ w).card := fun w => by
    dsimp only [L₂]
    split_ifs with hw
    · rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact hL hw.choose
    · rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨c₂, hc₂L, hc₂Adj⟩ := h (C ⊕ Fin k) L₂ hL₂_card
  have hc₂_inl : ∀ v : V₁, ∃ a ∈ L v, c₂ (f v) = Sum.inl a := fun v => by
    have hmem := hc₂L (f v)
    have hex : ∃ u : V₁, f u = f v := ⟨v, rfl⟩
    dsimp only [L₂] at hmem
    rw [dite_eq_left hex] at hmem
    have hch : hex.choose = v := hf_inj hex.choose_spec
    rw [hch] at hmem
    rcases Finset.mem_image.mp hmem with ⟨a, ha, hEq⟩
    exact ⟨a, ha, hEq.symm⟩
  refine ⟨fun v => (hc₂_inl v).choose, fun v => (hc₂_inl v).choose_spec.1, fun u v huv hEq => ?_⟩
  dsimp only at hEq
  apply hc₂Adj (f u) (f v) (hf_adj u v huv)
  rw [(hc₂_inl u).choose_spec.2, (hc₂_inl v).choose_spec.2, hEq]

theorem IsKChoosable.of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ}
    (e : G₁ ≃g G₂) (h : IsKChoosable G₂ k) : IsKChoosable G₁ k :=
  h.of_inj_hom e e.injective (fun _ _ huv => e.map_rel_iff.mpr huv)

/-- Every `k`-choosable graph admits a proper `k`-coloring. -/
theorem IsKChoosable.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsKChoosable G k) :
    ∃ c : V → Fin k, ∀ u v : V, G.Adj u v → c u ≠ c v := by
  obtain ⟨c, _, hcAdj⟩ :=
    h (Fin k) (fun _ => Finset.univ) (fun _ => by simp)
  exact ⟨c, hcAdj⟩

/-- Every `k`-choosable graph has a Mathlib `SimpleGraph.Coloring (Fin k)`. -/
theorem IsKChoosable.nonempty_coloring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : IsKChoosable G k) :
    Nonempty (G.Coloring (Fin k)) := by
  obtain ⟨c, hc⟩ := h.colorable
  exact ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hc u v huv)⟩

/-- Any graph on at most `k` vertices is `k`-choosable. -/
theorem isKChoosable_of_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hcard : Fintype.card V ≤ k) : IsKChoosable G k := by
  intro C _ L hL
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : {v : V // v ∈ S} → C,
        (∀ v : {v : V // v ∈ S}, c v ∈ L v.1) ∧
        (∀ u v : {v : V // v ∈ S}, G.Adj u.1 v.1 → c u ≠ c v) by
    obtain ⟨c, hcL, hcAdj⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨fun v => c ⟨v, Finset.mem_univ v⟩,
      fun v => hcL ⟨v, Finset.mem_univ v⟩,
      fun u v huv => hcAdj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    refine ⟨fun v => (Finset.notMem_empty v.1 (hemp ▸ v.2)).elim,
      fun v => (Finset.notMem_empty v.1 (hemp ▸ v.2)).elim,
      fun u _ _ => (Finset.notMem_empty u.1 (hemp ▸ u.2)).elim⟩
  | succ m ih =>
    intro S hS
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let S' := S.erase v₀
    have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hv₀, hS]; rfl
    obtain ⟨c', hc'L, hc'Adj⟩ := ih S' hS'_card
    let used : Finset C := S'.attach.image fun u => c' u
    have hused_lt : used.card < (L v₀).card := by
      have hle1 : used.card ≤ S'.card := by
        calc used.card ≤ S'.attach.card := Finset.card_image_le
          _ = S'.card := Finset.card_attach
      have hle2 : S.card ≤ Fintype.card V := Finset.card_le_univ S
      have hL0 := hL v₀
      omega
    obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let c : {v : V // v ∈ S} → C := fun u =>
      if h : u.1 = v₀ then a else c' ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
    refine ⟨c, fun u => ?_, fun u v huv => ?_⟩
    · dsimp only [c]
      split_ifs with hu
      · rwa [hu]
      · exact hc'L ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
    · dsimp only [c]
      by_cases hu : u.1 = v₀ <;> by_cases hv : v.1 = v₀
      · rw [hu, hv] at huv
        exact (G.loopless.irrefl v₀ huv).elim
      · rw [dite_eq_left hu, dite_eq_right hv]
        intro hEq
        apply haNot
        exact Finset.mem_image.mpr
          ⟨⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩, Finset.mem_attach _ _, hEq.symm⟩
      · rw [dite_eq_right hu, dite_eq_left hv]
        intro hEq
        apply haNot
        exact Finset.mem_image.mpr
          ⟨⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, Finset.mem_attach _ _, hEq⟩
      · rw [dite_eq_right hu, dite_eq_right hv]
        exact hc'Adj ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
          ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ huv

/-- **`k`-Degeneracy List-Coloring Theorem:**
Every finite `k`-degenerate simple graph admits a proper `L`-list-coloring whenever
`∀ v, k + 1 ≤ (L v).card`. -/
theorem hasListColoring_of_isDegenerate {V C : Type*} [Fintype V] [DecidableEq C]
    {G : SimpleGraph V} {k : ℕ} (hdeg : IsDegenerate G k)
    (L : V → Finset C) (hL : ∀ v : V, k + 1 ≤ (L v).card) :
    HasListColoring G L := by
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : {v : V // v ∈ S} → C,
        (∀ v : {v : V // v ∈ S}, c v ∈ L v.1) ∧
        (∀ u v : {v : V // v ∈ S}, G.Adj u.1 v.1 → c u ≠ c v) by
    obtain ⟨c, hcL, hcAdj⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨fun v => c ⟨v, Finset.mem_univ v⟩,
      fun v => hcL ⟨v, Finset.mem_univ v⟩,
      fun u v huv => hcAdj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    refine ⟨fun v => (Finset.notMem_empty v.1 (hemp ▸ v.2)).elim,
      fun v => (Finset.notMem_empty v.1 (hemp ▸ v.2)).elim,
      fun u _ _ => (Finset.notMem_empty u.1 (hemp ▸ u.2)).elim⟩
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀, hv₀_deg⟩ := hdeg S hne
    let S' := S.erase v₀
    have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hv₀, hS]; rfl
    obtain ⟨c', hc'L, hc'Adj⟩ := ih S' hS'_card
    let nbrs : Finset {v : V // v ∈ S'} := S'.attach.filter fun u => G.Adj v₀ u.1
    let used : Finset C := nbrs.image c'
    have hnbrs_le : nbrs.card ≤ (S.filter (G.Adj v₀)).card := by
      refine Finset.card_le_card_of_injOn (fun u : {v : V // v ∈ S'} => u.1)
        (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h)
      rcases Finset.mem_filter.mp hu with ⟨_, hadj⟩
      exact Finset.mem_filter.mpr ⟨Finset.erase_subset v₀ S u.2, hadj⟩
    have hused_lt : used.card < (L v₀).card := by
      have h1 : used.card ≤ nbrs.card := Finset.card_image_le
      have hL0 := hL v₀
      omega
    obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let c : {v : V // v ∈ S} → C := fun u =>
      if h : u.1 = v₀ then a else c' ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
    refine ⟨c, fun u => ?_, fun u v huv => ?_⟩
    · dsimp only [c]
      split_ifs with hu
      · rwa [hu]
      · exact hc'L ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
    · dsimp only [c]
      by_cases hu : u.1 = v₀ <;> by_cases hv : v.1 = v₀
      · rw [hu, hv] at huv
        exact (G.loopless.irrefl v₀ huv).elim
      · rw [dite_eq_left hu, dite_eq_right hv]
        intro hEq
        apply haNot
        refine Finset.mem_image.mpr ⟨⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩, ?_, hEq.symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu ▸ huv⟩
      · rw [dite_eq_right hu, dite_eq_left hv]
        intro hEq
        apply haNot
        refine Finset.mem_image.mpr ⟨⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩, ?_, hEq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv ▸ huv.symm⟩
      · rw [dite_eq_right hu, dite_eq_right hv]
        exact hc'Adj ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
          ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩ huv

/-- Every finite `k`-degenerate simple graph is `(k + 1)`-choosable. -/
theorem isKChoosable_of_isDegenerate {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hdeg : IsDegenerate G k) : IsKChoosable G (k + 1) :=
  fun _ _ L hL => hasListColoring_of_isDegenerate hdeg L hL

/-- **Planar Hereditary 5-Degeneracy (All Planar Maps, Loops & Parallel Edges Allowed):**
For every finite planar combinatorial map `M`, `M.toSimpleGraph` is `5`-degenerate. -/
theorem planar_combMap_five_degenerate {D : Type*} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D) (hP : M.IsPlanarMap) :
    IsDegenerate M.toSimpleGraph 5 := by
  intro S hS
  let G := M.toSimpleGraph
  by_cases hno_edge : ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w
  · obtain ⟨v, hv⟩ := hS
    refine ⟨v, hv, ?_⟩
    have hemp : S.filter (G.Adj v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
        hno_edge v hv w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
    rw [hemp]; simp
  · push Not at hno_edge
    let edgeKey : D → Sym2 M.Vertex := fun d => s(M.vertOf d, M.vertOf (M.α d))
    let inS : D → Prop := fun d =>
      M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S ∧ M.vertOf d ≠ M.vertOf (M.α d)
    let repOf : Sym2 M.Vertex → Option D := fun e =>
      if h : ∃ d : D, inS d ∧ edgeKey d = e then some h.choose else none
    have hrep_some : ∀ {e : Sym2 M.Vertex} {d₀ : D}, repOf e = some d₀ →
        inS d₀ ∧ edgeKey d₀ = e := fun {e d₀} hr => by
      dsimp only [repOf] at hr
      split_ifs at hr with h
      · exact (Option.some.inj hr) ▸ h.choose_spec
    have hrep_exists : ∀ {e : Sym2 M.Vertex}, (∃ d : D, inS d ∧ edgeKey d = e) →
        ∃ d₀ : D, repOf e = some d₀ ∧ inS d₀ ∧ edgeKey d₀ = e := fun h => by
      refine ⟨h.choose, ?_, h.choose_spec⟩
      dsimp only [repOf]; rw [dite_eq_left h]
    let keep : D → Prop := fun d =>
      ∃ d₀ : D, repOf (edgeKey d) = some d₀ ∧ (d = d₀ ∨ d = M.α d₀)
    have hkeep_inS : ∀ {d : D}, keep d → inS d := fun {d} ⟨d₀, hr, hor⟩ => by
      have hspec := (hrep_some hr).1
      rcases hor with rfl | rfl
      · exact hspec
      · exact ⟨hspec.2.1, by rw [M.α_invol]; exact hspec.1,
          by rw [M.α_invol]; exact hspec.2.2.symm⟩
    have hkeep_α : ∀ d : D, keep d → keep (M.α d) := fun d ⟨d₀, hr, hor⟩ => by
      have hkey : edgeKey (M.α d) = edgeKey d := by simp [edgeKey, M.α_invol, Sym2.eq_swap]
      refine ⟨d₀, hkey ▸ hr, ?_⟩
      rcases hor with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (M.α_invol d₀)
    let delSet : Finset D := Finset.univ.filter fun d => ¬ keep d
    have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
      simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      intro hk; exact hd (by simpa [M.α_invol] using hkeep_α (M.α d) hk)
    obtain ⟨M', hP', hV', hα'⟩ :=
      PlanarDuality.CombMap.deleteEdgeSet_planar_submap delSet.card M delSet rfl hdel_α hP
    have hkeep_iff : ∀ d : D, d ∉ delSet ↔ keep d := fun d => by simp [delSet]
    have hM'_loop : ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ M.vertOf (M.α x.1) :=
      fun x => (hkeep_inS ((hkeep_iff x.1).mp x.2)).2.2
    have hM'_simple : M'.IsSimpleMap := by
      refine ⟨fun x h => hM'_loop x (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
        fun x y h1 h2 => ?_⟩
      have hv1 : M.vertOf x.1 = M.vertOf y.1 := (hV' x y).mp h1
      have hv2 : M.vertOf (M.α x.1) = M.vertOf (M.α y.1) := by
        have := (hV' (M'.α x) (M'.α y)).mp h2; rwa [hα' x, hα' y] at this
      have hkey : edgeKey x.1 = edgeKey y.1 := by simp [edgeKey, hv1, hv2]
      obtain ⟨d₁, hr₁, hxor⟩ := (hkeep_iff x.1).mp x.2
      obtain ⟨d₂, hr₂, hyor⟩ := (hkeep_iff y.1).mp y.2
      have hd_eq : d₁ = d₂ := Option.some.inj (hr₁.symm.trans (hkey ▸ hr₂))
      subst hd_eq
      rcases hxor with hx0 | hx0 <;> rcases hyor with hy0 | hy0
      · exact Subtype.ext (hx0.trans hy0.symm)
      · exfalso
        have hbad : M.vertOf (M.α y.1) = M.vertOf y.1 := by
          have : M.α y.1 = x.1 := by rw [hy0, M.α_invol, hx0]
          rw [this, hv1]
        exact hM'_loop y hbad.symm
      · exfalso
        have hbad : M.vertOf (M.α x.1) = M.vertOf x.1 := by
          have : M.α x.1 = y.1 := by rw [hx0, M.α_invol, hy0]
          rw [this, hv1.symm]
        exact hM'_loop x hbad.symm
      · exact Subtype.ext (hx0.trans hy0.symm)
    have hex_kept_edge : ∀ {u w : M.Vertex}, u ∈ S → w ∈ S → G.Adj u w →
        ∃ d₀ : D, keep d₀ ∧ edgeKey d₀ = s(u, w) := by
      rintro u w hu hw ⟨hne, d, h1, h2⟩
      obtain ⟨d₀, hr, _, hk0⟩ := hrep_exists (e := s(u, w))
        ⟨d, ⟨h1.symm ▸ hu, h2.symm ▸ hw, h1.symm ▸ h2.symm ▸ hne⟩, by simp [edgeKey, h1, h2]⟩
      exact ⟨d₀, ⟨d₀, hk0.symm ▸ hr, Or.inl rfl⟩, hk0⟩
    by_cases hiso : ∃ v ∈ S, ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ v
    · obtain ⟨v, hvS, hvno⟩ := hiso
      refine ⟨v, hvS, ?_⟩
      have hemp : S.filter (G.Adj v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
        have hv_mem : v ∈ s(M.vertOf d₀, M.vertOf (M.α d₀)) := by
          change v ∈ edgeKey d₀; rw [hd0_key]; exact Sym2.mem_mk_left v w
        rcases Sym2.mem_iff.mp hv_mem with hv1 | hv2
        · exact hvno ⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩ hv1.symm
        · exact hvno ⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩ hv2.symm
      rw [hemp]; simp
    · push Not at hiso
      obtain ⟨v₀, hv₀S, _, _, _⟩ := hno_edge
      obtain ⟨x₀, _⟩ := hiso v₀ hv₀S
      have hne' : Nonempty {d : D // d ∉ delSet} := ⟨x₀⟩
      obtain ⟨v', hv'_deg⟩ := M'.simple_planar_exists_vertex_deg_le_five hne' hP' hM'_simple
      obtain ⟨xv, hxv⟩ := PlanarDuality.orbitOf_surjective M'.σ v'
      have hvS : M.vertOf xv.1 ∈ S := (hkeep_inS ((hkeep_iff xv.1).mp xv.2)).1
      refine ⟨M.vertOf xv.1, hvS, ?_⟩
      have hle : (S.filter (G.Adj (M.vertOf xv.1))).card ≤ M'.vertexDeg v' := by
        have hinj : ∀ w ∈ S.filter (G.Adj (M.vertOf xv.1)),
            ∃ y : {d : D // d ∉ delSet}, M'.vertOf y = v' ∧ M.vertOf (M.α y.1) = w := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
          obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
          have heq_sym : s(M.vertOf d₀, M.vertOf (M.α d₀)) = s(M.vertOf xv.1, w) := hd0_key
          rcases Sym2.eq_iff.mp heq_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩, ((hV' _ xv).mpr h1).trans hxv, h2⟩
          · exact ⟨⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩,
              ((hV' _ xv).mpr h2).trans hxv, by rwa [M.α_invol]⟩
        let f : M.Vertex → {d : D // d ∉ delSet} := fun w =>
          if h : w ∈ S.filter (G.Adj (M.vertOf xv.1)) then (hinj w h).choose else xv
        calc (S.filter (G.Adj (M.vertOf xv.1))).card
            ≤ (Finset.univ.filter fun y : {d : D // d ∉ delSet} => M'.vertOf y = v').card := by
              refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hfeq => ?_)
              · have hw' : w ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [f]; rw [dite_eq_left hw']
                exact (hinj w hw').choose_spec.1
              · have hw₁' : w₁ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₁
                have hw₂' : w₂ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₂
                dsimp only [f] at hfeq; rw [dite_eq_left hw₁', dite_eq_left hw₂'] at hfeq
                have h1 := (hinj w₁ hw₁').choose_spec.2
                have h2 := (hinj w₂ hw₂').choose_spec.2
                rw [hfeq] at h1; exact h1.symm.trans h2
          _ = M'.vertexDeg v' := rfl
      exact hle.trans hv'_deg

/-- Every finite planar combinatorial map is `6`-choosable. -/
theorem planar_six_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D) (hP : M.IsPlanarMap) :
    IsKChoosable M.toSimpleGraph 6 :=
  isKChoosable_of_isDegenerate (planar_combMap_five_degenerate M hP)

/-- Every finite triangle-free planar combinatorial map is `4`-choosable. -/
theorem triangleFree_planar_four_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D) (hP : M.IsPlanarMap)
    (htf : ∀ u v w : M.Vertex,
      M.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj v w → ¬ M.toSimpleGraph.Adj u w) :
    IsKChoosable M.toSimpleGraph 4 :=
  isKChoosable_of_isDegenerate (M.triangleFree_planar_three_degenerate hP htf)

/-- Every finite `IsPartialKTree G k` graph (treewidth `≤ k`) is `(k + 1)`-choosable. -/
theorem partialKTree_choosable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hG : DirectedTreewidth.IsPartialKTree G k) :
    IsKChoosable G (k + 1) :=
  isKChoosable_of_isDegenerate (DirectedTreewidth.isPartialKTree_degenerate hG)

/-- Every finite `K₄`-minor-free simple graph (series–parallel / treewidth `≤ 2`) is
`3`-choosable. -/
theorem k4MinorFree_three_choosable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : DirectedTreewidth.K4MinorFree G) :
    IsKChoosable G 3 :=
  partialKTree_choosable ((DirectedTreewidth.k4MinorFree_iff_isPartialTwoTree G).mp hG)

/-! ### Directed Acyclic List Coloring (`IsAcyclicListColoring`) -/

/-- An acyclic `L`-list-coloring of a finite loopless digraph `D`: every vertex receives a color
from its list `L v`, and every color class induces an acyclic subdigraph of `D`. -/
def IsAcyclicListColoring {V C : Type*} [Fintype V] (D : HoleRotation.Digraph V)
    (L : V → Finset C) (c : V → C) : Prop :=
  (∀ v : V, c v ∈ L v) ∧ ∀ a : C, D.IsAcyclic (Finset.univ.filter fun v => c v = a)

/-- `D` admits an acyclic `L`-list-coloring. -/
def HasAcyclicListColoring {V C : Type*} [Fintype V] (D : HoleRotation.Digraph V)
    (L : V → Finset C) : Prop :=
  ∃ c : V → C, IsAcyclicListColoring D L c

/-- `D` is `k`-dichoosable (acyclic `k`-list-colorable) if every list assignment with `|L v| ≥ k`
admits an acyclic `L`-list-coloring. -/
def IsKDichoosable {V : Type*} [Fintype V] (D : HoleRotation.Digraph V) (k : ℕ) : Prop :=
  ∀ (C : Type) [DecidableEq C] (L : V → Finset C),
    (∀ v : V, k ≤ (L v).card) → HasAcyclicListColoring D L

/-- Every proper list coloring of the underlying undirected graph `digraphUnderlying D` is an
acyclic list coloring of `D`. -/
theorem isAcyclicListColoring_of_isListColoring {V C : Type*} [Fintype V]
    (D : HoleRotation.Digraph V) (L : V → Finset C) (c : V → C)
    (hc : IsListColoring (DirectedTreewidth.digraphUnderlying D) L c) :
    IsAcyclicListColoring D L c := by
  refine ⟨hc.1, fun a => D.isAcyclic_of_isIndep fun u hu v hv hadj => ?_⟩
  have hu' : c u = a := (Finset.mem_filter.mp hu).2
  have hv' : c v = a := (Finset.mem_filter.mp hv).2
  exact hc.2 u v (Or.inl hadj) (hu'.trans hv'.symm)

/-- **Directed Degenerate Acyclic List-Coloring Theorem (Digons Allowed):**
If every nonempty vertex subset `S` contains a vertex `v ∈ S` with either `outDegOn S v < |L v|`
or `inDegOn S v < |L v|`, then `D` admits an acyclic `L`-list-coloring. -/
theorem directed_acyclicListColoring_of_degenerate {V C : Type*} [Fintype V] [DecidableEq C]
    (D : HoleRotation.Digraph V) (L : V → Finset C)
    (hdeg : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, D.outDegOn S v < (L v).card ∨ D.inDegOn S v < (L v).card) :
    HasAcyclicListColoring D L := by
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : {v : V // v ∈ S} → C,
        (∀ v : {v : V // v ∈ S}, c v ∈ L v.1) ∧
        (∀ a : C, D.IsAcyclic (S.filter fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ = a)) by
    obtain ⟨c, hcL, hcA⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    refine ⟨fun v => c ⟨v, Finset.mem_univ v⟩, fun v => hcL ⟨v, Finset.mem_univ v⟩, fun a => ?_⟩
    convert hcA a using 1
    ext v; simp
  intro n
  induction n with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    subst hemp
    refine ⟨fun v => (Finset.notMem_empty v.1 v.2).elim,
      fun v => (Finset.notMem_empty v.1 v.2).elim,
      fun _ => by rw [Finset.filter_empty]; exact D.isAcyclic_empty⟩
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀, hv₀_deg⟩ := hdeg S hne
    let S' := S.erase v₀
    have hS'_card : S'.card = m := by rw [Finset.card_erase_of_mem hv₀, hS]; rfl
    obtain ⟨c', hc'L, hc'A⟩ := ih S' hS'_card
    have hpick : ∃ a ∈ L v₀,
        (∀ u : {v : V // v ∈ S'}, D.adj v₀ u.1 → c' u ≠ a) ∨
        (∀ u : {v : V // v ∈ S'}, D.adj u.1 v₀ → c' u ≠ a) := by
      rcases hv₀_deg with hout | hin
      · let outS' : Finset {v : V // v ∈ S'} := S'.attach.filter fun u => D.adj v₀ u.1
        let used : Finset C := outS'.image c'
        have hcard_le : outS'.card ≤ D.outDegOn S v₀ := by
          refine Finset.card_le_card_of_injOn (fun u : {v : V // v ∈ S'} => u.1)
            (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h)
          exact D.mem_outNbrsOn.mpr
            ⟨Finset.erase_subset v₀ S u.2, (Finset.mem_filter.mp hu).2⟩
        have hlt : used.card < (L v₀).card := lt_of_le_of_lt (Finset.card_image_le.trans hcard_le) hout
        obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨a, haL, Or.inl fun u hadj hEq => haNot
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hadj⟩, hEq⟩)⟩
      · let inS' : Finset {v : V // v ∈ S'} := S'.attach.filter fun u => D.adj u.1 v₀
        let used : Finset C := inS'.image c'
        have hcard_le : inS'.card ≤ D.inDegOn S v₀ := by
          refine Finset.card_le_card_of_injOn (fun u : {v : V // v ∈ S'} => u.1)
            (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h)
          exact D.mem_inNbrsOn.mpr
            ⟨Finset.erase_subset v₀ S u.2, (Finset.mem_filter.mp hu).2⟩
        have hlt : used.card < (L v₀).card := lt_of_le_of_lt (Finset.card_image_le.trans hcard_le) hin
        obtain ⟨a, haL, haNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨a, haL, Or.inr fun u hadj hEq => haNot
          (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hadj⟩, hEq⟩)⟩
    obtain ⟨a₀, ha₀L, ha₀_ok⟩ := hpick
    let c : {v : V // v ∈ S} → C := fun u =>
      if h : u.1 = v₀ then a₀ else c' ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩
    refine ⟨c, fun u => ?_, fun a => ?_⟩
    · dsimp only [c]
      split_ifs with hu
      · rwa [hu]
      · exact hc'L ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩
    · let A' : Finset V := S'.filter fun v => ∃ hv : v ∈ S', c' ⟨v, hv⟩ = a
      by_cases ha : a = a₀
      · subst ha
        have hAeq : (S.filter fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ = a) = insert v₀ A' := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, A', S', c]
          constructor
          · rintro ⟨hvS, _, hcv⟩
            by_cases hvv : v = v₀
            · exact Or.inl hvv
            · rw [dite_eq_right hvv] at hcv
              exact Or.inr ⟨Finset.mem_erase.mpr ⟨hvv, hvS⟩, Finset.mem_erase.mpr ⟨hvv, hvS⟩, hcv⟩
          · rintro (rfl | ⟨hvS', hv', hcv'⟩)
            · exact ⟨hv₀, hv₀, by simp⟩
            · have hne' : v ≠ v₀ := (Finset.mem_erase.mp hvS').1
              exact ⟨Finset.erase_subset v₀ S hvS', Finset.erase_subset v₀ S hvS',
                by rw [dite_eq_right hne']; exact hcv'⟩
        rw [hAeq]
        rcases ha₀_ok with hno_out | hno_in
        · exact D.isAcyclic_insert_of_no_out (hc'A a) fun u hu hadj => by
            rcases Finset.mem_filter.mp hu with ⟨huS', _, hcu⟩
            exact hno_out ⟨u, huS'⟩ hadj hcu
        · exact D.isAcyclic_insert_of_no_in (hc'A a) fun u hu hadj => by
            rcases Finset.mem_filter.mp hu with ⟨huS', _, hcu⟩
            exact hno_in ⟨u, huS'⟩ hadj hcu
      · have hAeq : (S.filter fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ = a) = A' := by
          ext v
          simp only [Finset.mem_filter, A', S', c]
          constructor
          · rintro ⟨hvS, _, hcv⟩
            by_cases hvv : v = v₀
            · rw [dite_eq_left hvv] at hcv; exact (ha hcv.symm).elim
            · rw [dite_eq_right hvv] at hcv
              exact ⟨Finset.mem_erase.mpr ⟨hvv, hvS⟩, Finset.mem_erase.mpr ⟨hvv, hvS⟩, hcv⟩
          · rintro ⟨hvS', _, hcv'⟩
            have hne' : v ≠ v₀ := (Finset.mem_erase.mp hvS').1
            exact ⟨Finset.erase_subset v₀ S hvS', Finset.erase_subset v₀ S hvS',
              by rw [dite_eq_right hne']; exact hcv'⟩
        rw [hAeq]
        exact hc'A a

/-- **Out-Degree Acyclic List-Coloring Theorem (All Finite Digraphs, Digons Allowed):**
If `∀ v, D.outDeg v < (L v).card`, then `D` admits an acyclic `L`-list-coloring. -/
theorem directed_acyclicListColoring_of_outDeg_lt {V C : Type*} [Fintype V] [DecidableEq C]
    (D : HoleRotation.Digraph V) (L : V → Finset C)
    (hL : ∀ v : V, D.outDeg v < (L v).card) :
    HasAcyclicListColoring D L :=
  directed_acyclicListColoring_of_degenerate D L fun S hS => by
    obtain ⟨v, hv⟩ := hS
    exact ⟨v, hv, Or.inl (lt_of_le_of_lt (D.outDegOn_mono (Finset.subset_univ S) v) (hL v))⟩

/-- **In-Degree Acyclic List-Coloring Theorem (All Finite Digraphs, Digons Allowed):**
If `∀ v, D.inDeg v < (L v).card`, then `D` admits an acyclic `L`-list-coloring. -/
theorem directed_acyclicListColoring_of_inDeg_lt {V C : Type*} [Fintype V] [DecidableEq C]
    (D : HoleRotation.Digraph V) (L : V → Finset C)
    (hL : ∀ v : V, D.inDeg v < (L v).card) :
    HasAcyclicListColoring D L :=
  directed_acyclicListColoring_of_degenerate D L fun S hS => by
    obtain ⟨v, hv⟩ := hS
    exact ⟨v, hv, Or.inr (lt_of_le_of_lt (D.inDegOn_mono (Finset.subset_univ S) v) (hL v))⟩

theorem isKDichoosable_of_outDeg_lt {V : Type*} [Fintype V] (D : HoleRotation.Digraph V) {k : ℕ}
    (hdeg : ∀ v : V, D.outDeg v < k) : IsKDichoosable D k :=
  fun _ _ L hL => directed_acyclicListColoring_of_outDeg_lt D L fun v => lt_of_lt_of_le (hdeg v) (hL v)

theorem isKDichoosable_of_inDeg_lt {V : Type*} [Fintype V] (D : HoleRotation.Digraph V) {k : ℕ}
    (hdeg : ∀ v : V, D.inDeg v < k) : IsKDichoosable D k :=
  fun _ _ L hL => directed_acyclicListColoring_of_inDeg_lt D L fun v => lt_of_lt_of_le (hdeg v) (hL v)

end BasicAPI

/-! ## Section 2: Galvin's Kernel-Perfect List-Coloring Theorem, Gale–Shapley, König & Dinitz -/

section GalvinAndDinitz

/-- **Galvin's Kernel-Perfect List-Coloring Lemma on Subsets (1995):**
If `S : Finset V` is kernel-perfect in `D : HoleRotation.Digraph V` and every `v ∈ S` satisfies
`D.outDegOn S v < (L v).card`, then `D[S]` admits a proper `L`-list-coloring (forbidding arcs in
both directions between same-colored vertices). -/
theorem hasListColoringOn_of_kernelPerfect_outDegOn_lt {V C : Type*} [DecidableEq V] [DecidableEq C]
    (D : HoleRotation.Digraph V) (S : Finset V) (hKP : D.IsKernelPerfect S)
    (L : V → Finset C) (hL : ∀ v ∈ S, D.outDegOn S v < (L v).card) :
    ∃ c : {v : V // v ∈ S} → C,
      (∀ v : {v : V // v ∈ S}, c v ∈ L v.1) ∧
      (∀ u v : {v : V // v ∈ S}, D.undirAdj u.1 v.1 → c u ≠ c v) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S L with
  | h n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨v₀, hv₀S⟩ := hne
      have hLv₀_pos : 0 < (L v₀).card := lt_of_le_of_lt (Nat.zero_le _) (hL v₀ hv₀S)
      obtain ⟨a, haLv₀⟩ := Finset.card_pos.mp hLv₀_pos
      let U : Finset V := S.filter fun v => a ∈ L v
      have hU_sub : U ⊆ S := Finset.filter_subset _ S
      have hv₀U : v₀ ∈ U := Finset.mem_filter.mpr ⟨hv₀S, haLv₀⟩
      obtain ⟨K, hK_U, hK_ind, hK_abs⟩ := hKP U hU_sub
      have hK_ne : K.Nonempty := by
        have hmem := D.mem_closedInOn.mp (hK_abs hv₀U)
        rcases hmem.2 with h1 | ⟨w, hwK, _⟩
        · exact ⟨v₀, h1⟩
        · exact ⟨w, hwK⟩
      have hK_sub : K ⊆ S := hK_U.trans hU_sub
      let S' : Finset V := S \ K
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hS'_lt : S'.card < n := by
        rw [← hn]
        obtain ⟨w₀, hw₀K⟩ := hK_ne
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun hEq =>
            (Finset.mem_sdiff.mp (hEq ▸ hK_sub hw₀K)).2 hw₀K⟩)
      let L' : V → Finset C := fun v => (L v).erase a
      have hKP' : D.IsKernelPerfect S' := fun W hW => hKP W (hW.trans hS'_sub)
      have hL' : ∀ v ∈ S', D.outDegOn S' v < (L' v).card := by
        intro v hvS'
        rcases Finset.mem_sdiff.mp hvS' with ⟨hvS, hvNotK⟩
        by_cases haLv : a ∈ L v
        · have hvU : v ∈ U := Finset.mem_filter.mpr ⟨hvS, haLv⟩
          have habs := (D.mem_closedInOn.mp (hK_abs hvU)).2
          have hexK : ∃ w ∈ K, D.adj v w := habs.resolve_left hvNotK
          obtain ⟨w, hwK, hvw⟩ := hexK
          have hw_outS : w ∈ D.outNbrsOn S v := D.mem_outNbrsOn.mpr ⟨hK_sub hwK, hvw⟩
          have hsub_erase : D.outNbrsOn S' v ⊆ (D.outNbrsOn S v).erase w := by
            intro z hz
            rcases D.mem_outNbrsOn.mp hz with ⟨hzS', hvz⟩
            have hzw : z ≠ w := fun hEq => (Finset.mem_sdiff.mp hzS').2 (hEq ▸ hwK)
            exact Finset.mem_erase.mpr ⟨hzw, D.mem_outNbrsOn.mpr ⟨hS'_sub hzS', hvz⟩⟩
          have hout_drop : D.outDegOn S' v + 1 ≤ D.outDegOn S v := by
            have h1 : D.outDegOn S' v ≤ ((D.outNbrsOn S v).erase w).card :=
              Finset.card_le_card hsub_erase
            have h2 : ((D.outNbrsOn S v).erase w).card + 1 = D.outDegOn S v :=
              Finset.card_erase_add_one hw_outS
            omega
          have hL_drop : (L' v).card + 1 = (L v).card := Finset.card_erase_add_one haLv
          have hLv := hL v hvS
          omega
        · have hLeq : L' v = L v := Finset.erase_eq_of_notMem haLv
          rw [hLeq]
          exact lt_of_le_of_lt (D.outDegOn_mono hS'_sub v) (hL v hvS)
      obtain ⟨c', hc'L, hc'Adj⟩ := ih S'.card hS'_lt S' hKP' L' hL' rfl
      let c : {v : V // v ∈ S} → C := fun v =>
        if h : v.1 ∈ K then a else c' ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, h⟩⟩
      refine ⟨c, fun v => ?_, fun u v huv => ?_⟩
      · dsimp only [c]
        split_ifs with hvK
        · exact (Finset.mem_filter.mp (hK_U hvK)).2
        · exact Finset.erase_subset a (L v.1) (hc'L ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvK⟩⟩)
      · dsimp only [c]
        by_cases huK : u.1 ∈ K <;> by_cases hvK : v.1 ∈ K
        · rcases huv with h1 | h2
          · exact (hK_ind u.1 huK v.1 hvK h1).elim
          · exact (hK_ind v.1 hvK u.1 huK h2).elim
        · rw [dite_eq_left huK, dite_eq_right hvK]
          intro hEq
          have hmem := hc'L ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvK⟩⟩
          exact (Finset.mem_erase.mp hmem).1 hEq.symm
        · rw [dite_eq_right huK, dite_eq_left hvK]
          intro hEq
          have hmem := hc'L ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huK⟩⟩
          exact (Finset.mem_erase.mp hmem).1 hEq
        · rw [dite_eq_right huK, dite_eq_right hvK]
          exact hc'Adj ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, huK⟩⟩
            ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvK⟩⟩ huv
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨fun v => (Finset.notMem_empty v.1 v.2).elim,
        fun v => (Finset.notMem_empty v.1 v.2).elim,
        fun u _ _ => (Finset.notMem_empty u.1 u.2).elim⟩

/-- **Galvin's Kernel-Perfect List-Coloring Theorem (1995):**
For EVERY finite loopless digraph `D : HoleRotation.Digraph V` with `D.IsKernelPerfect Finset.univ`
and EVERY list assignment `L : V → Finset C` satisfying `∀ v, D.outDeg v < (L v).card`, the
underlying simple graph `DirectedTreewidth.digraphUnderlying D` admits a proper `L`-list-coloring. -/
theorem hasListColoring_of_kernelPerfect_outDeg_lt {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] (D : HoleRotation.Digraph V) (hKP : D.IsKernelPerfect Finset.univ)
    (L : V → Finset C) (hL : ∀ v : V, D.outDeg v < (L v).card) :
    HasListColoring (DirectedTreewidth.digraphUnderlying D) L := by
  obtain ⟨c, hcL, hcAdj⟩ :=
    hasListColoringOn_of_kernelPerfect_outDegOn_lt D Finset.univ hKP L (fun v _ => hL v)
  exact ⟨fun v => c ⟨v, Finset.mem_univ v⟩,
    fun v => hcL ⟨v, Finset.mem_univ v⟩,
    fun u v huv => hcAdj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv⟩

/-- Simple-graph orientation wrapper for Galvin's Kernel-Perfect List-Coloring Theorem. -/
theorem hasListColoring_simpleGraph_of_kernelPerfect_orientation {V C : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq C] (G : SimpleGraph V)
    (D : HoleRotation.Digraph V)
    (hadj : ∀ u v : V, G.Adj u v → D.undirAdj u v)
    (hKP : D.IsKernelPerfect Finset.univ)
    (L : V → Finset C) (hL : ∀ v : V, D.outDeg v < (L v).card) :
    HasListColoring G L :=
  (hasListColoring_of_kernelPerfect_outDeg_lt D hKP L hL).mono
    (fun {_ _} huv => hadj _ _ huv) (fun _ => Finset.Subset.rfl)

/-- **Bipartite Kernel-Perfect Orientation List-Coloring Corollary:**
Every orientation of a finite bipartite graph is kernel-perfect (via Richardson's theorem
`HoleRotation.Digraph.isKernelPerfect_of_bipartite`), hence `(d^+ + 1)`-list-colorable without
polynomial algebra. -/
theorem bipartite_listColoring_of_outDeg_lt {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] (D : HoleRotation.Digraph V)
    (hBip : ∃ φ : V → Bool, ∀ u v : V, D.adj u v → φ u ≠ φ v)
    (L : V → Finset C) (hL : ∀ v : V, D.outDeg v < (L v).card) :
    HasListColoring (DirectedTreewidth.digraphUnderlying D) L := by
  rcases hBip with ⟨φ, hφ⟩
  let A : Finset V := Finset.univ.filter fun v => φ v = false
  let B : Finset V := Finset.univ.filter fun v => φ v = true
  have hA : D.IsIndep A := fun u hu v hv hadj => by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact hφ u v hadj (h1.trans h2.symm)
  have hB : D.IsIndep B := fun u hu v hv hadj => by
    have h1 := (Finset.mem_filter.mp hu).2
    have h2 := (Finset.mem_filter.mp hv).2
    exact hφ u v hadj (h1.trans h2.symm)
  have huniv : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases φ v <;> simp
  have hKP : D.IsKernelPerfect Finset.univ := by
    rw [← huniv]
    exact D.isKernelPerfect_of_bipartite hA hB
  exact hasListColoring_of_kernelPerfect_outDeg_lt D hKP L hL

/-- **Unified Alon–Tarsi / Kernel-Perfect List-Coloring Bridge:**
For ANY finite digraph `D : HoleRotation.Digraph V` and ANY list assignment `L` with
`∀ v, D.outDeg v < (L v).card`, EITHER kernel-perfection (`D.IsKernelPerfect Finset.univ`) OR
Eulerian-subgraph parity (`|EE(D)| ≠ |EO(D)|` via `CombinatorialNullstellensatz.alon_tarsi_list_coloring`)
implies `HasListColoring (DirectedTreewidth.digraphUnderlying D) L`. -/
theorem hasListColoring_of_kernelPerfect_or_alonTarsi {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] (D : HoleRotation.Digraph V)
    (hcert : D.IsKernelPerfect Finset.univ ∨
      (CombinatorialNullstellensatz.evenEulerian (Bridges.hrToCov D)).card ≠
        (CombinatorialNullstellensatz.oddEulerian (Bridges.hrToCov D)).card)
    (L : V → Finset C) (hL : ∀ v : V, D.outDeg v < (L v).card) :
    HasListColoring (DirectedTreewidth.digraphUnderlying D) L := by
  rcases hcert with hKP | heul
  · exact hasListColoring_of_kernelPerfect_outDeg_lt D hKP L hL
  · have hL' : ∀ v : V, CombinatorialNullstellensatz.outDeg (Bridges.hrToCov D) v + 1 ≤ (L v).card :=
      fun v => by
        have hout_eq : CombinatorialNullstellensatz.outDeg (Bridges.hrToCov D) v = D.outDeg v := by
          unfold CombinatorialNullstellensatz.outDeg HoleRotation.Digraph.outDeg
            HoleRotation.Digraph.outDegOn HoleRotation.Digraph.outNbrsOn Bridges.hrToCov
          rfl
        rw [hout_eq]
        exact hL v
    obtain ⟨c, hcL, hcprop⟩ :=
      CombinatorialNullstellensatz.alon_tarsi_list_coloring (Bridges.hrToCov D) heul L hL'
    refine ⟨c, hcL, fun u v huv => ?_⟩
    rcases huv with h1 | h2
    · exact hcprop u v h1
    · exact (hcprop v u h2).symm

/-! ### Gale–Shapley Stable Matching Theorem & Bipartite Line-Digraph Kernel-Perfection -/

/-- A matching inside a bipartite edge set `U : Finset (A × B)`: each left vertex and each right
vertex appears in at most one edge of `M`. -/
def IsMatching {A B : Type*} (U M : Finset (A × B)) : Prop :=
  M ⊆ U ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- A matching `M` is stable in `U` under strict preference relations `prefA` (where `prefA a b₁ b₂`
means `a` strictly prefers `b₂` over `b₁`) and `prefB` (where `prefB b a₁ a₂` means `b` strictly
prefers `a₂` over `a₁`) if every unmatched edge `(a, b) ∈ U \ M` is blocked by an edge in `M`
strictly preferred by either `a` or `b`. -/
def IsStableMatching {A B : Type*} (U M : Finset (A × B))
    (prefA : A → B → B → Prop) (prefB : B → A → A → Prop) : Prop :=
  IsMatching U M ∧
  ∀ e ∈ U, e ∉ M →
    (∃ b' : B, (e.1, b') ∈ M ∧ prefA e.1 e.2 b') ∨
    (∃ a' : A, (a', e.2) ∈ M ∧ prefB e.2 e.1 a')

private lemma exists_max_of_strictTotalOrder {α : Type*} (r : α → α → Prop)
    [IsStrictTotalOrder α r] (S : Finset α) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → r x m := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs
      have ham : a ≠ m := fun h => ha (h ▸ hm)
      rcases trichotomous_of r a m with hlt | heq | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx hxm => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hlt
        · exact hmax x hxs hxm
      · exact (ham heq).elim
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx hxa => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact (hxa rfl).elim
        · by_cases hxm : x = m
          · rwa [hxm]
          · exact _root_.trans (hmax x hxs hxm) hgt
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun x hx hxa =>
        (hxa (Finset.mem_singleton.mp hx)).elim⟩

/-- **Gale–Shapley Stable Matching Theorem (Arbitrary Finite Bipartite Edge Sets):**
For EVERY finite bipartite edge set `U : Finset (A × B)` and ANY strict total preference orders
`prefA a` on `B` and `prefB b` on `A`, there exists a stable matching `M ⊆ U`. -/
theorem exists_stable_matching {A B : Type*} [DecidableEq A] [DecidableEq B]
    (U : Finset (A × B))
    (prefA : A → B → B → Prop) [∀ a, IsStrictTotalOrder B (prefA a)]
    (prefB : B → A → A → Prop) [∀ b, IsStrictTotalOrder A (prefB b)] :
    ∃ M : Finset (A × B), IsStableMatching U M prefA prefB := by
  let propOf : Finset (A × B) → Finset (A × B) := fun S =>
    S.filter fun e => ∀ b' : B, (e.1, b') ∈ S → b' ≠ e.2 → prefA e.1 b' e.2
  have hprop_sub : ∀ S, propOf S ⊆ S := fun S => Finset.filter_subset _ S
  have hprop_left_inj : ∀ S, ∀ e₁ ∈ propOf S, ∀ e₂ ∈ propOf S, e₁.1 = e₂.1 → e₁ = e₂ := by
    intro S e₁ h1 e₂ h2 heq
    rcases Finset.mem_filter.mp h1 with ⟨h1S, h1max⟩
    rcases Finset.mem_filter.mp h2 with ⟨h2S, h2max⟩
    apply Prod.ext heq
    by_contra hne
    have hlt1 : prefA e₁.1 e₂.2 e₁.2 := h1max e₂.2 (by rwa [heq]) (Ne.symm hne)
    have hlt2 : prefA e₁.1 e₁.2 e₂.2 := by
      have := h2max e₁.2 (by rwa [← heq]) hne
      rwa [← heq] at this
    exact irrefl_of (prefA e₁.1) e₁.2 (_root_.trans hlt2 hlt1)
  have hprop_top_exists : ∀ S (a : A) (b : B), (a, b) ∈ S → ∃ b' : B, (a, b') ∈ propOf S := by
    intro S a b hab
    let Sb : Finset B := (S.filter fun e => e.1 = a).image Prod.snd
    have hSb_ne : Sb.Nonempty := ⟨b, Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨hab, rfl⟩, rfl⟩⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_of_strictTotalOrder (prefA a) Sb hSb_ne
    rcases Finset.mem_image.mp hm with ⟨⟨a', b'⟩, hmem', rfl⟩
    rcases Finset.mem_filter.mp hmem' with ⟨hS', ha'⟩
    dsimp only at ha'
    subst ha'
    refine ⟨b', Finset.mem_filter.mpr ⟨hS', fun y hy hne => ?_⟩⟩
    exact hmax y (Finset.mem_image.mpr ⟨(a', y), Finset.mem_filter.mpr ⟨hy, rfl⟩, rfl⟩) hne
  suffices hstep : ∀ (n : ℕ) (S : Finset (A × B)),
      S.card = n → S ⊆ U →
      (∀ e ∈ U, e ∉ S → ∃ a' : A, (a', e.2) ∈ propOf S ∧ prefB e.2 e.1 a') →
      ∃ M : Finset (A × B), IsStableMatching U M prefA prefB by
    exact hstep U.card U rfl Finset.Subset.rfl (fun _ he hnot => (hnot he).elim)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hSU hInv
    by_cases hright : ∀ e₁ ∈ propOf S, ∀ e₂ ∈ propOf S, e₁.2 = e₂.2 → e₁ = e₂
    · refine ⟨propOf S, ⟨(hprop_sub S).trans hSU, hprop_left_inj S, hright⟩, fun e heU heNot => ?_⟩
      by_cases heS : e ∈ S
      · obtain ⟨b', hb'⟩ := hprop_top_exists S e.1 e.2 heS
        have hne : b' ≠ e.2 := fun hEq => heNot (by rw [← Prod.mk.eta (p := e), ← hEq]; exact hb')
        exact Or.inl ⟨b', hb', (Finset.mem_filter.mp hb').2 e.2 heS (Ne.symm hne)⟩
      · exact Or.inr (hInv e heU heS)
    · push Not at hright
      obtain ⟨e₁, he₁, e₂, he₂, h2eq, hne12⟩ := hright
      have h1ne : e₁.1 ≠ e₂.1 := fun h1 => hne12 (Prod.ext h1 h2eq)
      have he₂' : (e₂.1, e₁.2) ∈ propOf S := by rwa [h2eq, Prod.mk.eta]
      have hpair : ∃ a₁ a₂ b, (a₁, b) ∈ propOf S ∧ (a₂, b) ∈ propOf S ∧ a₁ ≠ a₂ ∧ prefB b a₁ a₂ := by
        rcases trichotomous_of (prefB e₁.2) e₁.1 e₂.1 with hlt | heq | hgt
        · exact ⟨e₁.1, e₂.1, e₁.2, he₁, he₂', h1ne, hlt⟩
        · exact (h1ne heq).elim
        · exact ⟨e₂.1, e₁.1, e₁.2, he₂', he₁, h1ne.symm, hgt⟩
      obtain ⟨a₁, a₂, b, ha₁P, ha₂P, ha12, hpref12⟩ := hpair
      let S' : Finset (A × B) := S.erase (a₁, b)
      have hS'_lt : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem (hprop_sub S ha₁P)
      have hS'_sub : S' ⊆ U := (Finset.erase_subset _ S).trans hSU
      have hprop_preserve : ∀ x y, x ≠ a₁ → ((x, y) ∈ propOf S' ↔ (x, y) ∈ propOf S) := by
        intro x y hx
        have hmem_iff : ∀ z : B, (x, z) ∈ S' ↔ (x, z) ∈ S := fun z =>
          ⟨fun h => Finset.erase_subset _ S h,
           fun h => Finset.mem_erase.mpr ⟨fun hEq => hx (congrArg Prod.fst hEq), h⟩⟩
        simp only [propOf, Finset.mem_filter, hmem_iff]
      have ha₂P' : (a₂, b) ∈ propOf S' := (hprop_preserve a₂ b ha12.symm).mpr ha₂P
      have hInv' : ∀ e ∈ U, e ∉ S' → ∃ a' : A, (a', e.2) ∈ propOf S' ∧ prefB e.2 e.1 a' := by
        intro e heU heNotS'
        by_cases heEq : e = (a₁, b)
        · subst heEq
          exact ⟨a₂, ha₂P', hpref12⟩
        · have heNotS : e ∉ S := fun heS => heNotS' (Finset.mem_erase.mpr ⟨heEq, heS⟩)
          obtain ⟨a', ha'P, hpref'⟩ := hInv e heU heNotS
          by_cases ha'1 : a' = a₁
          · subst ha'1
            have hbEq : e.2 = b := congrArg Prod.snd (hprop_left_inj S _ ha'P _ ha₁P rfl)
            rw [hbEq] at hpref' ⊢
            exact ⟨a₂, ha₂P', _root_.trans hpref' hpref12⟩
          · exact ⟨a', (hprop_preserve a' e.2 ha'1).mpr ha'P, hpref'⟩
      exact ih S'.card hS'_lt S' rfl hS'_sub hInv'

/-- The preference-oriented line digraph on a bipartite edge set `E : Finset (A × B)`:
two distinct edges sharing `a ∈ A` are directed toward `a`'s preferred partner, and two distinct
edges sharing `b ∈ B` are directed toward `b`'s preferred partner. -/
def bipartiteLineDigraph {A B : Type*} (E : Finset (A × B))
    (prefA : A → B → B → Prop) [∀ a, IsStrictTotalOrder B (prefA a)]
    (prefB : B → A → A → Prop) [∀ b, IsStrictTotalOrder A (prefB b)] :
    HoleRotation.Digraph {e : A × B // e ∈ E} where
  adj e₁ e₂ :=
    (e₁.1.1 = e₂.1.1 ∧ prefA e₁.1.1 e₁.1.2 e₂.1.2) ∨
    (e₁.1.2 = e₂.1.2 ∧ prefB e₁.1.2 e₁.1.1 e₂.1.1)
  loopless e := by
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact irrefl_of (prefA e.1.1) e.1.2 h
    · exact irrefl_of (prefB e.1.2) e.1.1 h

/-- **Bipartite Line-Digraph Kernel-Perfection (Gale–Shapley $\implies$ Kernel-Perfection):**
For EVERY finite bipartite edge set `E : Finset (A × B)` and ANY strict linear vertex preference
orders `prefA`, `prefB`, the oriented line digraph `bipartiteLineDigraph E prefA prefB` is
globally kernel-perfect (`IsKernelPerfect Finset.univ`). -/
theorem bipartiteLineDigraph_isKernelPerfect {A B : Type*} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B))
    (prefA : A → B → B → Prop) [∀ a, IsStrictTotalOrder B (prefA a)]
    (prefB : B → A → A → Prop) [∀ b, IsStrictTotalOrder A (prefB b)] :
    (bipartiteLineDigraph E prefA prefB).IsKernelPerfect Finset.univ := by
  intro U _
  let Uraw : Finset (A × B) := U.image Subtype.val
  obtain ⟨Mraw, ⟨hMU, hM1, hM2⟩, hstab⟩ := exists_stable_matching Uraw prefA prefB
  let K : Finset {e : A × B // e ∈ E} := U.filter fun e => e.1 ∈ Mraw
  refine ⟨K, Finset.filter_subset _ U, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ hadj
    have h1M : e₁.1 ∈ Mraw := (Finset.mem_filter.mp he₁).2
    have h2M : e₂.1 ∈ Mraw := (Finset.mem_filter.mp he₂).2
    rcases hadj with ⟨h1eq, hpref⟩ | ⟨h2eq, hpref⟩
    · have hEq : e₁.1 = e₂.1 := hM1 e₁.1 h1M e₂.1 h2M h1eq
      rw [hEq] at hpref
      exact irrefl_of (prefA e₂.1.1) e₂.1.2 hpref
    · have hEq : e₁.1 = e₂.1 := hM2 e₁.1 h1M e₂.1 h2M h2eq
      rw [hEq] at hpref
      exact irrefl_of (prefB e₂.1.2) e₂.1.1 hpref
  · intro e heU
    refine (bipartiteLineDigraph E prefA prefB).mem_closedInOn.mpr ⟨heU, ?_⟩
    by_cases heM : e.1 ∈ Mraw
    · exact Or.inl (Finset.mem_filter.mpr ⟨heU, heM⟩)
    · right
      have heRaw : e.1 ∈ Uraw := Finset.mem_image.mpr ⟨e, heU, rfl⟩
      rcases hstab e.1 heRaw heM with ⟨b', hb'M, hpref⟩ | ⟨a', ha'M, hpref⟩
      · obtain ⟨e', he'U, he'val⟩ := Finset.mem_image.mp (hMU hb'M)
        refine ⟨e', Finset.mem_filter.mpr ⟨he'U, he'val.symm ▸ hb'M⟩, Or.inl ⟨?_, ?_⟩⟩
        · exact (congrArg Prod.fst he'val).symm
        · rwa [he'val]
      · obtain ⟨e', he'U, he'val⟩ := Finset.mem_image.mp (hMU ha'M)
        refine ⟨e', Finset.mem_filter.mpr ⟨he'U, he'val.symm ▸ ha'M⟩, Or.inr ⟨?_, ?_⟩⟩
        · exact (congrArg Prod.snd he'val).symm
        · rwa [he'val]

/-- **König's Bipartite Edge-Coloring Theorem (All Finite Bipartite Simple Graphs):**
Every finite bipartite simple graph `G` with maximum degree `≤ Δ` admits a proper `Δ`-edge-coloring
of its edge set `{e : Sym2 V // e ∈ G.edgeFinset}`. Deduced directly from
`OrientationBalance.regular_bipartite_edge_coloring` via symmetric degree-padding. -/
theorem konig_bipartite_edge_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Δ : ℕ)
    (hBip : ∃ φ : V → Bool, ∀ u v : V, G.Adj u v → φ u ≠ φ v)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    ∃ col : {e : Sym2 V // e ∈ G.edgeFinset} → Fin Δ,
      ∀ e₁ e₂ : {e : Sym2 V // e ∈ G.edgeFinset}, e₁ ≠ e₂ →
        (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) → col e₁ ≠ col e₂ := by
  rcases hBip with ⟨φ, hφ⟩
  -- Build a `Δ`-regular bipartite multigraph on `(V, V)` from all oriented edges + diagonal pads.
  let RealE := {p : V × V // G.Adj p.1 p.2}
  let PadE := Σ v : V, Fin (Δ - G.degree v)
  let BEdge := RealE ⊕ PadE
  let leftEnd : BEdge → V := Sum.elim (fun p => p.1.1) (fun p => p.1)
  let rightEnd : BEdge → V := Sum.elim (fun p => p.1.2) (fun p => p.1)
  have hreal_left : ∀ v : V, (Finset.univ.filter fun p : RealE => p.1.1 = v).card = G.degree v := by
    intro v
    have hbij : (Finset.univ.filter fun p : RealE => p.1.1 = v).card =
        (G.neighborFinset v).card := by
      refine Finset.card_bij (fun p _ => p.1.2) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
        (fun w hw => ?_)
      · have h1 : p.1.1 = v := (Finset.mem_filter.mp hp).2
        exact (G.mem_neighborFinset v p.1.2).mpr (h1 ▸ p.2)
      · have h1 : p₁.1.1 = v := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.1 = v := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
      · have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        exact ⟨⟨(v, w), hadj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    exact hbij.trans rfl
  have hreal_right : ∀ v : V, (Finset.univ.filter fun p : RealE => p.1.2 = v).card = G.degree v := by
    intro v
    have hbij : (Finset.univ.filter fun p : RealE => p.1.2 = v).card =
        (G.neighborFinset v).card := by
      refine Finset.card_bij (fun p _ => p.1.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
        (fun w hw => ?_)
      · have h2 : p.1.2 = v := (Finset.mem_filter.mp hp).2
        exact (G.mem_neighborFinset v p.1.1).mpr ((h2 ▸ p.2).symm)
      · have h1 : p₁.1.2 = v := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.2 = v := (Finset.mem_filter.mp hp₂).2
        exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
      · have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        exact ⟨⟨(w, v), hadj.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    exact hbij.trans rfl
  have hpad_card : ∀ v : V, (Finset.univ.filter fun p : PadE => p.1 = v).card = Δ - G.degree v := by
    intro v
    have hbij : (Finset.univ.filter fun p : PadE => p.1 = v).card =
        (Finset.univ : Finset (Fin (Δ - G.degree v))).card := by
      refine Finset.card_bij (fun p hp => (Finset.mem_filter.mp hp).2 ▸ p.2)
        (fun _ _ => Finset.mem_univ _) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun i _ => ?_)
      · have h1 : p₁.1 = v := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 = v := (Finset.mem_filter.mp hp₂).2
        cases p₁ with
        | mk v₁ i₁ =>
          cases p₂ with
          | mk v₂ i₂ =>
            dsimp only at h1 h2 h
            subst h1; subst h2
            congr
      · exact ⟨⟨v, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsum_card : ∀ (p : RealE → Prop) (q : PadE → Prop),
      (Finset.univ.filter fun b : BEdge => Sum.elim p q b).card =
      (Finset.univ.filter p).card + (Finset.univ.filter q).card := by
    intro p q
    have hdisj : Disjoint
        ((Finset.univ.filter p).image (Sum.inl : RealE → BEdge))
        ((Finset.univ.filter q).image (Sum.inr : PadE → BEdge)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      cases h
    have heq : (Finset.univ.filter fun b : BEdge => Sum.elim p q b) =
        ((Finset.univ.filter p).image Sum.inl) ∪ ((Finset.univ.filter q).image Sum.inr) := by
      ext b
      cases b with
      | inl a =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl,
          Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, h, hEq⟩ => Sum.inl.inj hEq ▸ h⟩
      | inr c =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr,
          Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or]
        exact ⟨fun h => ⟨c, h, rfl⟩, fun ⟨_, h, hEq⟩ => Sum.inr.inj hEq ▸ h⟩
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hL_reg : ∀ v : V, (Finset.univ.filter fun b : BEdge => leftEnd b = v).card = Δ := fun v => by
    have h1 := hsum_card (fun p : RealE => p.1.1 = v) (fun p : PadE => p.1 = v)
    have hfilt : (Finset.univ.filter fun b : BEdge => leftEnd b = v) =
        (Finset.univ.filter fun b : BEdge => Sum.elim (fun p : RealE => p.1.1 = v) (fun p : PadE => p.1 = v) b) := by
      ext b; cases b <;> simp [leftEnd]
    rw [hfilt, h1]
    have hA : (Finset.univ.filter fun p : RealE => p.1.1 = v).card = G.degree v := hreal_left v
    have hB : (Finset.univ.filter fun p : PadE => p.1 = v).card = Δ - G.degree v := hpad_card v
    have hle := hΔ v
    convert (show G.degree v + (Δ - G.degree v) = Δ by omega) using 2
    · convert hA
    · convert hB
  have hR_reg : ∀ v : V, (Finset.univ.filter fun b : BEdge => rightEnd b = v).card = Δ := fun v => by
    have h1 := hsum_card (fun p : RealE => p.1.2 = v) (fun p : PadE => p.1 = v)
    have hfilt : (Finset.univ.filter fun b : BEdge => rightEnd b = v) =
        (Finset.univ.filter fun b : BEdge => Sum.elim (fun p : RealE => p.1.2 = v) (fun p : PadE => p.1 = v) b) := by
      ext b; cases b <;> simp [rightEnd]
    rw [hfilt, h1]
    have hA : (Finset.univ.filter fun p : RealE => p.1.2 = v).card = G.degree v := hreal_right v
    have hB : (Finset.univ.filter fun p : PadE => p.1 = v).card = Δ - G.degree v := hpad_card v
    have hle := hΔ v
    convert (show G.degree v + (Δ - G.degree v) = Δ by omega) using 2
    · convert hA
    · convert hB
  obtain ⟨colB, hcolL, hcolR⟩ :=
    OrientationBalance.regular_bipartite_edge_coloring Δ leftEnd rightEnd hL_reg hR_reg
  -- Orient each undirected edge `e ∈ G.edgeFinset` uniquely from `φ = false` to `φ = true`.
  have hdir_ex : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset},
      ∃ p : RealE, s(p.1.1, p.1.2) = e.1 ∧ φ p.1.1 = false ∧ φ p.1.2 = true := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne := hφ u v huv
      cases hfu : φ u <;> cases hfv : φ v
      · exact (hne (hfu.trans hfv.symm)).elim
      · exact ⟨⟨(u, v), huv⟩, rfl, hfu, hfv⟩
      · exact ⟨⟨(v, u), huv.symm⟩, Sym2.eq_swap, hfv, hfu⟩
      · exact (hne (hfu.trans hfv.symm)).elim
  let toReal : {e : Sym2 V // e ∈ G.edgeFinset} → RealE := fun e => (hdir_ex e).choose
  refine ⟨fun e => colB (Sum.inl (toReal e)), fun e₁ e₂ hne ⟨v, hv₁, hv₂⟩ hceq => ?_⟩
  have hspec₁ := (hdir_ex e₁).choose_spec
  have hspec₂ := (hdir_ex e₂).choose_spec
  have hv1' : v = (toReal e₁).1.1 ∨ v = (toReal e₁).1.2 := Sym2.mem_iff.mp (hspec₁.1 ▸ hv₁)
  have hv2' : v = (toReal e₂).1.1 ∨ v = (toReal e₂).1.2 := Sym2.mem_iff.mp (hspec₂.1 ▸ hv₂)
  have hreal_eq : toReal e₁ = toReal e₂ := by
    rcases hv1' with h1 | h1 <;> rcases hv2' with h2 | h2
    · have hl : leftEnd (Sum.inl (toReal e₁)) = leftEnd (Sum.inl (toReal e₂)) :=
        h1.symm.trans h2
      exact Sum.inl.inj (hcolL _ _ hl hceq)
    · exfalso
      have hfalse : φ v = false := h1 ▸ hspec₁.2.1
      have htrue : φ v = true := h2 ▸ hspec₂.2.2
      exact Bool.noConfusion (hfalse.symm.trans htrue)
    · exfalso
      have htrue : φ v = true := h1 ▸ hspec₁.2.2
      have hfalse : φ v = false := h2 ▸ hspec₂.2.1
      exact Bool.noConfusion (hfalse.symm.trans htrue)
    · have hr : rightEnd (Sum.inl (toReal e₁)) = rightEnd (Sum.inl (toReal e₂)) :=
        h1.symm.trans h2
      exact Sum.inl.inj (hcolR _ _ hr hceq)
  apply hne
  apply Subtype.ext
  dsimp only [toReal] at hreal_eq
  rw [← hspec₁.1, ← hspec₂.1, hreal_eq]

/-- The line graph `L(G)` of a finite simple graph `G` on vertex type
`{e : Sym2 V // e ∈ G.edgeFinset}`: two distinct edges are adjacent iff they share an endpoint. -/
def lineGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    SimpleGraph {e : Sym2 V // e ∈ G.edgeFinset} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ => ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Galvin's Theorem (1995) — List Edge-Coloring of Finite Bipartite Graphs (`χ_ℓ'(G) = Δ(G)`):**
For EVERY finite bipartite simple graph `G` with maximum degree `≤ Δ` and EVERY list assignment
`L` giving each edge at least `Δ` colors, `lineGraph G` admits a proper `L`-list-coloring. -/
theorem bipartite_lineGraph_hasListColoring {V C : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq C] (G : SimpleGraph V) (Δ : ℕ)
    (hBip : ∃ φ : V → Bool, ∀ u v : V, G.Adj u v → φ u ≠ φ v)
    (hΔ : ∀ v : V, G.degree v ≤ Δ)
    (L : {e : Sym2 V // e ∈ G.edgeFinset} → Finset C)
    (hL : ∀ e, Δ ≤ (L e).card) :
    HasListColoring (lineGraph G) L := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    have hno : ∀ e : {e : Sym2 V // e ∈ G.edgeFinset}, False := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        have hpos : 0 < G.degree u :=
          Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
        have := hΔ u; omega
    exact ⟨fun e => (hno e).elim, fun e => (hno e).elim, fun e => (hno e).elim⟩
  have hΔ_pos : 0 < Δ := Nat.pos_of_ne_zero hΔ0
  rcases hBip with ⟨φ, hφ⟩
  obtain ⟨col, hcol_prop⟩ := konig_bipartite_edge_coloring G Δ ⟨φ, hφ⟩ hΔ
  let A := {v : V // φ v = false}
  let B := {v : V // φ v = true}
  let E : Finset (A × B) := Finset.univ.filter fun p => G.Adj p.1.1 p.2.1
  let edgeOfAB : {p : A × B // p ∈ E} → {e : Sym2 V // e ∈ G.edgeFinset} := fun p =>
    ⟨s(p.1.1.1, p.1.2.1), G.mem_edgeFinset.mpr (Finset.mem_filter.mp p.2).2⟩
  have hedge_bij : Function.Bijective edgeOfAB := by
    constructor
    · intro p₁ p₂ hEq
      have hsym : s(p₁.1.1.1, p₁.1.2.1) = s(p₂.1.1.1, p₂.1.2.1) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      · exfalso
        have hfalse : φ p₁.1.1.1 = false := p₁.1.1.2
        have htrue : φ p₁.1.1.1 = true := h1 ▸ p₂.1.2.2
        exact Bool.noConfusion (hfalse.symm.trans htrue)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        have hne := hφ u v huv
        cases hfu : φ u <;> cases hfv : φ v
        · exact (hne (hfu.trans hfv.symm)).elim
        · exact ⟨⟨(⟨u, hfu⟩, ⟨v, hfv⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩,
            Subtype.ext rfl⟩
        · exact ⟨⟨(⟨v, hfv⟩, ⟨u, hfu⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩⟩,
            Subtype.ext Sym2.eq_swap⟩
        · exact (hne (hfu.trans hfv.symm)).elim
  let eqvE : {p : A × B // p ∈ E} ≃ {e : Sym2 V // e ∈ G.edgeFinset} :=
    Equiv.ofBijective edgeOfAB hedge_bij
  let colE : {p : A × B // p ∈ E} → Fin Δ := fun p => col (eqvE p)
  have hcolE_A : ∀ p₁ p₂ : {p : A × B // p ∈ E}, p₁.1.1 = p₂.1.1 → colE p₁ = colE p₂ → p₁ = p₂ := by
    intro p₁ p₂ h1 hceq
    by_contra hne
    have hne' : eqvE p₁ ≠ eqvE p₂ := fun h => hne (eqvE.injective h)
    have hshare : ∃ v : V, v ∈ (eqvE p₁).1 ∧ v ∈ (eqvE p₂).1 :=
      ⟨p₁.1.1.1, Sym2.mem_mk_left _ _, by rw [h1]; exact Sym2.mem_mk_left _ _⟩
    exact hcol_prop (eqvE p₁) (eqvE p₂) hne' hshare hceq
  have hcolE_B : ∀ p₁ p₂ : {p : A × B // p ∈ E}, p₁.1.2 = p₂.1.2 → colE p₁ = colE p₂ → p₁ = p₂ := by
    intro p₁ p₂ h2 hceq
    by_contra hne
    have hne' : eqvE p₁ ≠ eqvE p₂ := fun h => hne (eqvE.injective h)
    have hshare : ∃ v : V, v ∈ (eqvE p₁).1 ∧ v ∈ (eqvE p₂).1 :=
      ⟨p₁.1.2.1, Sym2.mem_mk_right _ _, by rw [h2]; exact Sym2.mem_mk_right _ _⟩
    exact hcol_prop (eqvE p₁) (eqvE p₂) hne' hshare hceq
  -- Build strict linear preference orders:
  -- Left vertices `a ∈ A` prefer SMALLER edge colors (`col(a, b₂) < col(a, b₁)`).
  -- Right vertices `b ∈ B` prefer LARGER edge colors (`col(a₁, b) < col(a₂, b)`).
  let idxA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let idxB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let keyA : A → B → ℕ × ℕ := fun a b =>
    if h : (a, b) ∈ E then (Δ - 1 - (colE ⟨(a, b), h⟩).val, (idxB b).val)
    else (Δ, (idxB b).val)
  let keyB : B → A → ℕ × ℕ := fun b a =>
    if h : (a, b) ∈ E then ((colE ⟨(a, b), h⟩).val, (idxA a).val)
    else (Δ, (idxA a).val)
  have hkeyA_inj : ∀ a : A, Function.Injective (keyA a) := fun a b₁ b₂ hEq => by
    have hsnd : (idxB b₁).val = (idxB b₂).val := by
      have h2 := congrArg Prod.snd hEq
      dsimp only [keyA] at h2
      split_ifs at h2 <;> exact h2
    exact idxB.injective (Fin.ext hsnd)
  have hkeyB_inj : ∀ b : B, Function.Injective (keyB b) := fun b a₁ a₂ hEq => by
    have hsnd : (idxA a₁).val = (idxA a₂).val := by
      have h2 := congrArg Prod.snd hEq
      dsimp only [keyB] at h2
      split_ifs at h2 <;> exact h2
    exact idxA.injective (Fin.ext hsnd)
  let prefA : A → B → B → Prop := fun a b₁ b₂ =>
    (keyA a b₁).1 < (keyA a b₂).1 ∨ ((keyA a b₁).1 = (keyA a b₂).1 ∧ (keyA a b₁).2 < (keyA a b₂).2)
  let prefB : B → A → A → Prop := fun b a₁ a₂ =>
    (keyB b a₁).1 < (keyB b a₂).1 ∨ ((keyB b a₁).1 = (keyB b a₂).1 ∧ (keyB b a₁).2 < (keyB b a₂).2)
  have : ∀ a : A, IsStrictTotalOrder B (prefA a) := fun a =>
    { irrefl := fun x h => by rcases h with h1 | ⟨_, h2⟩ <;> omega
      trans := fun x y z h1 h2 => by
        rcases h1 with h1a | ⟨h1e, h1b⟩ <;> rcases h2 with h2a | ⟨h2e, h2b⟩
        · exact Or.inl (lt_trans h1a h2a)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨h1e.trans h2e, lt_trans h1b h2b⟩
      trichotomous := fun x y hxy hyx => by
        rcases lt_trichotomy (keyA a x).1 (keyA a y).1 with h1 | h1 | h1
        · exact (hxy (Or.inl h1)).elim
        · rcases lt_trichotomy (keyA a x).2 (keyA a y).2 with h2 | h2 | h2
          · exact (hxy (Or.inr ⟨h1, h2⟩)).elim
          · exact hkeyA_inj a (Prod.ext h1 h2)
          · exact (hyx (Or.inr ⟨h1.symm, h2⟩)).elim
        · exact (hyx (Or.inl h1)).elim }
  have : ∀ b : B, IsStrictTotalOrder A (prefB b) := fun b =>
    { irrefl := fun x h => by rcases h with h1 | ⟨_, h2⟩ <;> omega
      trans := fun x y z h1 h2 => by
        rcases h1 with h1a | ⟨h1e, h1b⟩ <;> rcases h2 with h2a | ⟨h2e, h2b⟩
        · exact Or.inl (lt_trans h1a h2a)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨h1e.trans h2e, lt_trans h1b h2b⟩
      trichotomous := fun x y hxy hyx => by
        rcases lt_trichotomy (keyB b x).1 (keyB b y).1 with h1 | h1 | h1
        · exact (hxy (Or.inl h1)).elim
        · rcases lt_trichotomy (keyB b x).2 (keyB b y).2 with h2 | h2 | h2
          · exact (hxy (Or.inr ⟨h1, h2⟩)).elim
          · exact hkeyB_inj b (Prod.ext h1 h2)
          · exact (hyx (Or.inr ⟨h1.symm, h2⟩)).elim
        · exact (hyx (Or.inl h1)).elim }
  let D_L := bipartiteLineDigraph E prefA prefB
  have hKP : D_L.IsKernelPerfect Finset.univ := bipartiteLineDigraph_isKernelPerfect E prefA prefB
  -- Bound `D_L.outDeg p ≤ Δ - 1 < Δ` for every edge `p ∈ E`.
  have hout_lt : ∀ p : {p : A × B // p ∈ E}, D_L.outDeg p < Δ := by
    intro p
    let k := (colE p).val
    have hk_lt : k < Δ := (colE p).isLt
    let outA : Finset {q : A × B // q ∈ E} :=
      Finset.univ.filter fun q => p.1.1 = q.1.1 ∧ prefA p.1.1 p.1.2 q.1.2
    let outB : Finset {q : A × B // q ∈ E} :=
      Finset.univ.filter fun q => p.1.2 = q.1.2 ∧ prefB p.1.2 p.1.1 q.1.1
    have hout_sub : D_L.outNbrs p ⊆ outA ∪ outB := by
      intro q hq
      rcases (D_L.mem_outNbrsOn.mp hq).2 with hA | hB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
    have houtA_le : outA.card ≤ k := by
      have hinj : ∀ q ∈ outA, (colE q).val < k := by
        intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨h1eq, hpref⟩
        have hq_mem : (p.1.1, q.1.2) ∈ E := by rw [h1eq]; exact q.2
        have hp_mem : (p.1.1, p.1.2) ∈ E := p.2
        have hq_eq : (⟨(p.1.1, q.1.2), hq_mem⟩ : {x : A × B // x ∈ E}) = q :=
          Subtype.ext (Prod.ext h1eq rfl)
        have hkey_p : (keyA p.1.1 p.1.2).1 = Δ - 1 - k := by
          dsimp only [keyA]; rw [dite_eq_left hp_mem]
        have hkey_q : (keyA p.1.1 q.1.2).1 = Δ - 1 - (colE q).val := by
          dsimp only [keyA]; rw [dite_eq_left hq_mem, hq_eq]
        have hq_lt : (colE q).val < Δ := (colE q).isLt
        rcases hpref with hlt | ⟨heq1, hlt2⟩
        · rw [hkey_p, hkey_q] at hlt; omega
        · rw [hkey_p, hkey_q] at heq1
          have hceq : colE q = colE p := Fin.ext (by omega)
          have hqp : q = p := hcolE_A q p h1eq.symm hceq
          subst hqp
          exact (lt_irrefl _ hlt2).elim
      calc outA.card
          ≤ (Finset.range k).card := by
            refine Finset.card_le_card_of_injOn (fun q => (colE q).val)
              (fun q hq => Finset.mem_range.mpr (hinj q hq))
              (fun q₁ hq₁ q₂ hq₂ hEq => ?_)
            have h1 := (Finset.mem_filter.mp hq₁).2.1
            have h2 := (Finset.mem_filter.mp hq₂).2.1
            exact hcolE_A q₁ q₂ (h1.symm.trans h2) (Fin.ext hEq)
        _ = k := Finset.card_range k
    have houtB_le : outB.card ≤ Δ - 1 - k := by
      have hinj : ∀ q ∈ outB, k < (colE q).val := by
        intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨h2eq, hpref⟩
        have hq_mem : (q.1.1, p.1.2) ∈ E := by rw [h2eq]; exact q.2
        have hp_mem : (p.1.1, p.1.2) ∈ E := p.2
        have hq_eq : (⟨(q.1.1, p.1.2), hq_mem⟩ : {x : A × B // x ∈ E}) = q :=
          Subtype.ext (Prod.ext rfl h2eq)
        have hkey_p : (keyB p.1.2 p.1.1).1 = k := by
          dsimp only [keyB]; rw [dite_eq_left hp_mem]
        have hkey_q : (keyB p.1.2 q.1.1).1 = (colE q).val := by
          dsimp only [keyB]; rw [dite_eq_left hq_mem, hq_eq]
        rcases hpref with hlt | ⟨heq1, hlt2⟩
        · rwa [hkey_p, hkey_q] at hlt
        · rw [hkey_p, hkey_q] at heq1
          have hceq : colE q = colE p := Fin.ext heq1.symm
          have hqp : q = p := hcolE_B q p h2eq.symm hceq
          subst hqp
          exact (lt_irrefl _ hlt2).elim
      calc outB.card
          ≤ (Finset.Ioo k Δ).card := by
            refine Finset.card_le_card_of_injOn (fun q => (colE q).val)
              (fun q hq => Finset.mem_Ioo.mpr ⟨hinj q hq, (colE q).isLt⟩)
              (fun q₁ hq₁ q₂ hq₂ hEq => ?_)
            have h1 := (Finset.mem_filter.mp hq₁).2.1
            have h2 := (Finset.mem_filter.mp hq₂).2.1
            exact hcolE_B q₁ q₂ (h1.symm.trans h2) (Fin.ext hEq)
        _ = Δ - 1 - k := by rw [Nat.card_Ioo]; omega
    have htot : D_L.outDeg p ≤ outA.card + outB.card :=
      (Finset.card_le_card hout_sub).trans (Finset.card_union_le _ _)
    omega
  -- Apply Galvin's Kernel-Perfect List-Coloring Theorem to `D_L`!
  obtain ⟨cE, hcEL, hcEAdj⟩ :=
    hasListColoring_of_kernelPerfect_outDeg_lt D_L hKP (fun p => L (eqvE p))
      (fun p => lt_of_lt_of_le (hout_lt p) (hL (eqvE p)))
  refine ⟨fun e => cE (eqvE.symm e), fun e => ?_, fun e₁ e₂ ⟨hne, v, hv₁, hv₂⟩ => ?_⟩
  · simpa using hcEL (eqvE.symm e)
  · let p₁ := eqvE.symm e₁
    let p₂ := eqvE.symm e₂
    have hpne : p₁ ≠ p₂ := fun h => hne (eqvE.symm.injective h)
    have h1mem : v ∈ (eqvE p₁).1 := by simpa [p₁] using hv₁
    have h2mem : v ∈ (eqvE p₂).1 := by simpa [p₂] using hv₂
    have hv1' : v = p₁.1.1.1 ∨ v = p₁.1.2.1 := Sym2.mem_iff.mp h1mem
    have hv2' : v = p₂.1.1.1 ∨ v = p₂.1.2.1 := Sym2.mem_iff.mp h2mem
    have hundir : D_L.undirAdj p₁ p₂ := by
      rcases hv1' with h1 | h1 <;> rcases hv2' with h2 | h2
      · have hAeq : p₁.1.1 = p₂.1.1 := Subtype.ext (h1.symm.trans h2)
        have hBne : p₁.1.2 ≠ p₂.1.2 := fun hB => hpne (Subtype.ext (Prod.ext hAeq hB))
        rcases trichotomous_of (prefA p₁.1.1) p₁.1.2 p₂.1.2 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hAeq, hlt⟩)
        · exact (hBne heq).elim
        · exact Or.inr (Or.inl ⟨hAeq.symm, by rwa [← hAeq]⟩)
      · exfalso
        have hfalse : φ v = false := h1 ▸ p₁.1.1.2
        have htrue : φ v = true := h2 ▸ p₂.1.2.2
        exact Bool.noConfusion (hfalse.symm.trans htrue)
      · exfalso
        have htrue : φ v = true := h1 ▸ p₁.1.2.2
        have hfalse : φ v = false := h2 ▸ p₂.1.1.2
        exact Bool.noConfusion (hfalse.symm.trans htrue)
      · have hBeq : p₁.1.2 = p₂.1.2 := Subtype.ext (h1.symm.trans h2)
        have hAne : p₁.1.1 ≠ p₂.1.1 := fun hA => hpne (Subtype.ext (Prod.ext hA hBeq))
        rcases trichotomous_of (prefB p₁.1.2) p₁.1.1 p₂.1.1 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hBeq, hlt⟩)
        · exact (hAne heq).elim
        · exact Or.inr (Or.inr ⟨hBeq.symm, by rwa [← hBeq]⟩)
    exact hcEAdj p₁ p₂ hundir

/-- **Galvin's Theorem (`χ_ℓ'(G) = Δ(G)`):**
For EVERY finite bipartite simple graph `G` with maximum degree `≤ Δ`, its line graph `lineGraph G`
is `Δ`-choosable. -/
theorem bipartite_lineGraph_choosable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Δ : ℕ)
    (hBip : ∃ φ : V → Bool, ∀ u v : V, G.Adj u v → φ u ≠ φ v)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    IsKChoosable (lineGraph G) Δ :=
  fun _ _ L hL => bipartite_lineGraph_hasListColoring G Δ hBip hΔ L hL

/-- **Rectangular Dinitz Grid List-Coloring Theorem:**
For EVERY `m, n : ℕ`, EVERY color type `C`, and EVERY `m × n` grid of lists `L : Fin m → Fin n → Finset C`
with `∀ i j, max m n ≤ (L i j).card`, there exists a proper grid coloring `f : Fin m → Fin n → C`
with `f i j ∈ L i j` that is row-injective and column-injective. -/
theorem dinitz_grid_list_coloring {C : Type*} [DecidableEq C] (m n : ℕ)
    (L : Fin m → Fin n → Finset C) (hL : ∀ i j, max m n ≤ (L i j).card) :
    ∃ f : Fin m → Fin n → C,
      (∀ i j, f i j ∈ L i j) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → f i j₁ ≠ f i j₂) ∧
      (∀ i₁ i₂ j, i₁ ≠ i₂ → f i₁ j ≠ f i₂ j) := by
  let Kmn : SimpleGraph (Fin m ⊕ Fin n) :=
    { Adj := fun x y =>
        match x, y with
        | Sum.inl _, Sum.inr _ => True
        | Sum.inr _, Sum.inl _ => True
        | _, _ => False
      symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h => by cases x <;> exact h⟩ }
  have hBip : ∃ φ : Fin m ⊕ Fin n → Bool, ∀ u v, Kmn.Adj u v → φ u ≠ φ v :=
    ⟨Sum.elim (fun _ => false) (fun _ => true), fun u v h => by
      cases u <;> cases v <;> simp [Kmn] at h ⊢⟩
  have hΔ : ∀ v : Fin m ⊕ Fin n, Kmn.degree v ≤ max m n := by
    intro v
    cases v with
    | inl i =>
      have hcard : (Kmn.neighborFinset (Sum.inl i)).card ≤ n := by
        calc (Kmn.neighborFinset (Sum.inl i)).card
            ≤ (Finset.univ.image (Sum.inr : Fin n → Fin m ⊕ Fin n)).card := by
              refine Finset.card_le_card fun w hw => ?_
              have hadj := (Kmn.mem_neighborFinset _ _).mp hw
              cases w with
              | inl _ => exact False.elim hadj
              | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          _ = n := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
      exact hcard.trans (le_max_right m n)
    | inr j =>
      have hcard : (Kmn.neighborFinset (Sum.inr j)).card ≤ m := by
        calc (Kmn.neighborFinset (Sum.inr j)).card
            ≤ (Finset.univ.image (Sum.inl : Fin m → Fin m ⊕ Fin n)).card := by
              refine Finset.card_le_card fun w hw => ?_
              have hadj := (Kmn.mem_neighborFinset _ _).mp hw
              cases w with
              | inl i => exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
              | inr _ => exact False.elim hadj
          _ = m := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
      exact hcard.trans (le_max_left m n)
  let mkEdge : Fin m → Fin n → {e : Sym2 (Fin m ⊕ Fin n) // e ∈ Kmn.edgeFinset} := fun i j =>
    ⟨s(Sum.inl i, Sum.inr j), Kmn.mem_edgeFinset.mpr trivial⟩
  have hmk_bij : Function.Bijective (fun p : Fin m × Fin n => mkEdge p.1 p.2) := by
    constructor
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
      have hsym : s(Sum.inl i₁, Sum.inr j₁) = s(Sum.inl i₂, Sum.inr j₂) := congrArg Subtype.val hEq
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : Kmn.Adj u v := Kmn.mem_edgeFinset.mp he
        cases u with
        | inl i =>
          cases v with
          | inl _ => exact False.elim huv
          | inr j => exact ⟨(i, j), Subtype.ext rfl⟩
        | inr j =>
          cases v with
          | inl i => exact ⟨(i, j), Subtype.ext Sym2.eq_swap⟩
          | inr _ => exact False.elim huv
  let eqvGrid : Fin m × Fin n ≃ {e : Sym2 (Fin m ⊕ Fin n) // e ∈ Kmn.edgeFinset} :=
    Equiv.ofBijective _ hmk_bij
  let L_edge : {e : Sym2 (Fin m ⊕ Fin n) // e ∈ Kmn.edgeFinset} → Finset C :=
    fun e => L (eqvGrid.symm e).1 (eqvGrid.symm e).2
  have hL_edge : ∀ e, max m n ≤ (L_edge e).card := fun e =>
    hL (eqvGrid.symm e).1 (eqvGrid.symm e).2
  obtain ⟨c, hcL, hcAdj⟩ :=
    bipartite_lineGraph_hasListColoring Kmn (max m n) hBip hΔ L_edge hL_edge
  refine ⟨fun i j => c (mkEdge i j), fun i j => ?_, fun i j₁ j₂ hne => ?_, fun i₁ i₂ j hne => ?_⟩
  · have hmem := hcL (mkEdge i j)
    have hsym : eqvGrid.symm (mkEdge i j) = (i, j) := eqvGrid.symm_apply_apply (i, j)
    simpa [L_edge, hsym] using hmem
  · apply hcAdj (mkEdge i j₁) (mkEdge i j₂)
    refine ⟨fun hEq => hne (congrArg Prod.snd (eqvGrid.injective (show eqvGrid (i, j₁) = eqvGrid (i, j₂) from hEq))),
      Sum.inl i, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  · apply hcAdj (mkEdge i₁ j) (mkEdge i₂ j)
    refine ⟨fun hEq => hne (congrArg Prod.fst (eqvGrid.injective (show eqvGrid (i₁, j) = eqvGrid (i₂, j) from hEq))),
      Sum.inr j, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

/-- **Dinitz's Conjecture (Galvin 1995):**
Every `n × n` grid of `n`-element lists has a proper grid coloring with
distinct entries in every row and every column). -/
theorem dinitz_latin_square_list_coloring {C : Type*} [DecidableEq C] (n : ℕ)
    (L : Fin n → Fin n → Finset C) (hL : ∀ i j, n ≤ (L i j).card) :
    ∃ f : Fin n → Fin n → C,
      (∀ i j, f i j ∈ L i j) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → f i j₁ ≠ f i j₂) ∧
      (∀ i₁ i₂ j, i₁ ≠ i₂ → f i₁ j ≠ f i₂ j) :=
  dinitz_grid_list_coloring n n L (fun i j => by simpa using hL i j)

end GalvinAndDinitz

/-! ## Section 3: Exact Ring-Hub Triangulation (`triangulateCombMap`) & Cycle-Cut Surgery (`cutSubmap`) -/

section PlanarMapSurgery

open DATG.Core.PlanarDuality
open DATG.Core.MapContraction
open DATG.Core.Discharging

variable {D : Type*} [Fintype D] [DecidableEq D]

private lemma perm_apply_inv {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

private lemma vertOf_φ (M : CombMap D) (d : D) : M.vertOf (M.φ d) = M.vertOf (M.α d) := by
  rw [CombMap.φ_apply]
  have h := M.vertOf_σ (M.σ⁻¹ (M.α d))
  rw [perm_apply_inv] at h
  exact h.symm

/-- Every connected simple combinatorial map on at least `3` vertices has every face of degree
at least `3` (unconditionally, even in the presence of degree-`1` vertices). -/
theorem connected_simple_faceDeg_ge_three (M : CombMap D) (hconn : M.numComps = 1)
    (hS : M.IsSimpleMap) (hV3 : 3 ≤ M.numVertices) :
    ∀ f : M.Face, 3 ≤ M.faceDeg f := by
  intro f
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
  change 3 ≤ M.faceDeg (M.faceOf d)
  have hpos : 0 < M.faceDeg (M.faceOf d) := orbitSize_pos M.φ (M.faceOf d)
  have hne1 : M.faceDeg (M.faceOf d) ≠ 1 := by
    intro h1
    have hfix : M.φ d = d := by
      have hp := (orbit_pow_bijection M.φ d).2.1
      change (M.φ ^ M.faceDeg (M.faceOf d)) d = d at hp
      rw [h1, pow_one] at hp
      exact hp
    have hv : M.vertOf d = M.vertOf (M.α d) := by
      have := vertOf_φ M d
      rwa [hfix] at this
    exact hS.1 d hv
  have hne2 : M.faceDeg (M.faceOf d) ≠ 2 := by
    intro h2
    have hfix2 : M.φ (M.φ d) = d := by
      have hp := (orbit_pow_bijection M.φ d).2.1
      change (M.φ ^ M.faceDeg (M.faceOf d)) d = d at hp
      rw [h2] at hp
      simpa [pow_succ', Equiv.Perm.mul_apply] using hp
    by_cases hα : M.φ d = M.α d
    · have hσ1 : M.σ (M.α d) = M.α d := by
        have h := congrArg M.σ hα
        simpa [CombMap.φ_apply] using h.symm
      have hφ1 : M.φ (M.α d) = d := by rw [← hα]; exact hfix2
      have hσ0 : M.σ d = d := by
        have h := congrArg M.σ hφ1
        simpa [CombMap.φ_apply, M.α_invol] using h.symm
      have hall : ∀ z : D, z = d ∨ z = M.α d := fun z => by
        have hcomp : M.compRel d z := by
          apply M.compOf_eq_iff.mp
          have hsub : Subsingleton M.Comp :=
            Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
          exact hsub.elim _ _
        exact (CombMap.compRel_invariant (P := fun x => x = d ∨ x = M.α d)
          (fun x => by
            constructor
            · rintro (rfl | rfl); exact Or.inl hσ0; exact Or.inr hσ1
            · rintro (h | h)
              · exact Or.inl (M.σ.injective (h.trans hσ0.symm))
              · exact Or.inr (M.σ.injective (h.trans hσ1.symm)))
          (fun x => by
            constructor
            · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_invol d)
            · rintro (h | h)
              · exact Or.inr (by simpa [M.α_invol] using congrArg M.α h)
              · exact Or.inl (M.α.injective h))
          hcomp).mp (Or.inl rfl)
      have hVle2 : M.numVertices ≤ 2 := by
        have hsub : (Finset.univ : Finset M.Vertex) ⊆ {M.vertOf d, M.vertOf (M.α d)} := by
          intro v _
          obtain ⟨z, rfl⟩ := orbitOf_surjective M.σ v
          change M.vertOf z ∈ ({M.vertOf d, M.vertOf (M.α d)} : Finset M.Vertex)
          rcases hall z with rfl | rfl <;> simp
        calc M.numVertices = (Finset.univ : Finset M.Vertex).card := rfl
          _ ≤ ({M.vertOf d, M.vertOf (M.α d)} : Finset M.Vertex).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega
    · have hv1 : M.vertOf (M.φ d) = M.vertOf (M.α d) := vertOf_φ M d
      have hv2 : M.vertOf (M.α (M.φ d)) = M.vertOf (M.α (M.α d)) := by
        rw [M.α_invol]
        have := vertOf_φ M (M.φ d)
        rw [hfix2] at this
        exact this.symm
      exact hα (hS.2 (M.φ d) (M.α d) hv1 hv2)
  omega

/-! ### Exact Barycentric Ring-Hub Triangulation (`triangulateCombMap`) -/

private def triAlphaFun (M : CombMap D) : D × Fin 9 → D × Fin 9
  | (d, ⟨0, _⟩) => (M.α d, ⟨0, by omega⟩)
  | (d, ⟨1, _⟩) => (d, ⟨2, by omega⟩)
  | (d, ⟨2, _⟩) => (d, ⟨1, by omega⟩)
  | (d, ⟨3, _⟩) => (d, ⟨4, by omega⟩)
  | (d, ⟨4, _⟩) => (d, ⟨3, by omega⟩)
  | (d, ⟨5, _⟩) => (d, ⟨6, by omega⟩)
  | (d, ⟨6, _⟩) => (d, ⟨5, by omega⟩)
  | (d, ⟨7, _⟩) => (d, ⟨8, by omega⟩)
  | (d, ⟨8, _⟩) => (d, ⟨7, by omega⟩)

private lemma triAlphaFun_invol (M : CombMap D) (x : D × Fin 9) :
    triAlphaFun M (triAlphaFun M x) = x := by
  rcases x with ⟨d, ⟨i, hi⟩⟩
  interval_cases i <;> simp [triAlphaFun, M.α_invol]

private def triAlpha (M : CombMap D) : Equiv.Perm (D × Fin 9) where
  toFun := triAlphaFun M
  invFun := triAlphaFun M
  left_inv := triAlphaFun_invol M
  right_inv := triAlphaFun_invol M

private def triPhiFun (M : CombMap D) : D × Fin 9 → D × Fin 9
  | (d, ⟨0, _⟩) => (d, ⟨1, by omega⟩)
  | (d, ⟨1, _⟩) => (d, ⟨3, by omega⟩)
  | (d, ⟨3, _⟩) => (d, ⟨0, by omega⟩)
  | (d, ⟨4, _⟩) => (M.φ⁻¹ d, ⟨6, by omega⟩)
  | (d, ⟨6, _⟩) => (d, ⟨2, by omega⟩)
  | (d, ⟨2, _⟩) => (M.φ d, ⟨4, by omega⟩)
  | (d, ⟨5, _⟩) => (M.φ d, ⟨7, by omega⟩)
  | (d, ⟨7, _⟩) => (M.φ⁻¹ d, ⟨8, by omega⟩)
  | (d, ⟨8, _⟩) => (d, ⟨5, by omega⟩)

private def triPhiInvFun (M : CombMap D) : D × Fin 9 → D × Fin 9
  | (d, ⟨0, _⟩) => (d, ⟨3, by omega⟩)
  | (d, ⟨1, _⟩) => (d, ⟨0, by omega⟩)
  | (d, ⟨3, _⟩) => (d, ⟨1, by omega⟩)
  | (d, ⟨4, _⟩) => (M.φ⁻¹ d, ⟨2, by omega⟩)
  | (d, ⟨2, _⟩) => (d, ⟨6, by omega⟩)
  | (d, ⟨6, _⟩) => (M.φ d, ⟨4, by omega⟩)
  | (d, ⟨5, _⟩) => (d, ⟨8, by omega⟩)
  | (d, ⟨8, _⟩) => (M.φ d, ⟨7, by omega⟩)
  | (d, ⟨7, _⟩) => (M.φ⁻¹ d, ⟨5, by omega⟩)

private def triPhi (M : CombMap D) : Equiv.Perm (D × Fin 9) where
  toFun := triPhiFun M
  invFun := triPhiInvFun M
  left_inv x := by
    rcases x with ⟨d, ⟨i, hi⟩⟩
    interval_cases i
    all_goals dsimp only [triPhiFun, triPhiInvFun]
    · exact Prod.ext (perm_inv_apply M.φ d) rfl
    · exact Prod.ext (perm_apply_inv M.φ d) rfl
    · exact Prod.ext (perm_inv_apply M.φ d) rfl
    · exact Prod.ext (perm_apply_inv M.φ d) rfl
  right_inv x := by
    rcases x with ⟨d, ⟨i, hi⟩⟩
    interval_cases i
    all_goals dsimp only [triPhiFun, triPhiInvFun]
    · exact Prod.ext (perm_apply_inv M.φ d) rfl
    · exact Prod.ext (perm_inv_apply M.φ d) rfl
    · exact Prod.ext (perm_apply_inv M.φ d) rfl
    · exact Prod.ext (perm_inv_apply M.φ d) rfl

/-- **Exact Barycentric Ring-Hub Triangulation (`triangulateCombMap`):**
Simultaneously subdivides every face `f` of `M` by inserting a concentric ring of `faceDeg f`
vertices and a central hub vertex inside `f`, producing a `CombMap (D × Fin 9)` whose faces are
ALL triangles (`faceDeg = 3`) while preserving Euler characteristic, components, and planarity
exactly. -/
def triangulateCombMap (M : CombMap D) : CombMap (D × Fin 9) where
  α := triAlpha M
  σ := triAlpha M * (triPhi M)⁻¹
  α_invol := triAlphaFun_invol M
  α_ne x := by
    rcases x with ⟨d, ⟨i, hi⟩⟩
    interval_cases i
    · intro h
      exact M.α_ne d (congrArg Prod.fst h)
    all_goals
      intro h
      have h2 : ((triAlpha M (d, ⟨_, hi⟩)).2 : ℕ) = _ := congrArg (fun p => p.2.val) h
      dsimp only [triAlpha, triAlphaFun, Equiv.coe_fn_mk] at h2
      omega

lemma triangulateCombMap_φ (M : CombMap D) :
    (triangulateCombMap M).φ = triPhi M := by
  apply Equiv.ext
  intro x
  have hαinv : (triAlpha M)⁻¹ = triAlpha M := rfl
  change ((triAlpha M * (triPhi M)⁻¹)⁻¹ * triAlpha M) x = triPhi M x
  rw [mul_inv_rev, inv_inv, mul_assoc, hαinv]
  have hα2 : triAlpha M * triAlpha M = 1 := Equiv.ext (triAlphaFun_invol M)
  rw [hα2, mul_one]

private lemma triangulateCombMap_σ_apply (M : CombMap D) (d : D) :
    (triangulateCombMap M).σ (d, ⟨0, by omega⟩) = (d, ⟨4, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨4, by omega⟩) = (M.φ⁻¹ d, ⟨1, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨1, by omega⟩) = (M.α d, ⟨0, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨2, by omega⟩) = (d, ⟨5, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨5, by omega⟩) = (d, ⟨7, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨7, by omega⟩) = (M.φ⁻¹ d, ⟨6, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨6, by omega⟩) = (M.φ d, ⟨3, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨3, by omega⟩) = (d, ⟨2, by omega⟩) ∧
    (triangulateCombMap M).σ (d, ⟨8, by omega⟩) = (M.φ d, ⟨8, by omega⟩) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical vertex classifier `D × Fin 9 → M.Vertex ⊕ D ⊕ M.Face` identifying the three vertex
types of `triangulateCombMap M`: original vertices, ring vertices, and face hubs. -/
private def triVertClass (M : CombMap D) : D × Fin 9 → M.Vertex ⊕ D ⊕ M.Face
  | (d, ⟨0, _⟩) => Sum.inl (M.vertOf d)
  | (d, ⟨4, _⟩) => Sum.inl (M.vertOf d)
  | (d, ⟨1, _⟩) => Sum.inl (M.vertOf (M.α d))
  | (d, ⟨2, _⟩) => Sum.inr (Sum.inl d)
  | (d, ⟨3, _⟩) => Sum.inr (Sum.inl d)
  | (d, ⟨5, _⟩) => Sum.inr (Sum.inl d)
  | (d, ⟨7, _⟩) => Sum.inr (Sum.inl d)
  | (d, ⟨6, _⟩) => Sum.inr (Sum.inl (M.φ d))
  | (d, ⟨8, _⟩) => Sum.inr (Sum.inr (M.faceOf d))

private lemma triVertClass_σ (M : CombMap D) (x : D × Fin 9) :
    triVertClass M ((triangulateCombMap M).σ x) = triVertClass M x := by
  rcases x with ⟨d, ⟨i, hi⟩⟩
  have hστ := triangulateCombMap_σ_apply M d
  interval_cases i
  · rw [hστ.1]; rfl
  · rw [hστ.2.2.1]; rfl
  · rw [hστ.2.2.2.1]; rfl
  · rw [hστ.2.2.2.2.2.2.2.1]; rfl
  · rw [hστ.2.1]
    change Sum.inl (M.vertOf (M.α (M.φ⁻¹ d))) = Sum.inl (M.vertOf d)
    rw [M.φ_inv_apply, M.α_invol, M.vertOf_σ]
  · rw [hστ.2.2.2.2.1]; rfl
  · rw [hστ.2.2.2.2.2.2.1]; rfl
  · rw [hστ.2.2.2.2.2.1]
    change Sum.inr (Sum.inl (M.φ (M.φ⁻¹ d))) = Sum.inr (Sum.inl d)
    simp
  · rw [hστ.2.2.2.2.2.2.2.2]
    change Sum.inr (Sum.inr (M.faceOf (M.φ d))) = Sum.inr (Sum.inr (M.faceOf d))
    rw [M.faceOf_φ]

private lemma triVertClass_eq_iff (M : CombMap D) (x y : D × Fin 9) :
    (triangulateCombMap M).vertOf x = (triangulateCombMap M).vertOf y ↔
      triVertClass M x = triVertClass M y := by
  let T := triangulateCombMap M
  have hσ3_orig : ∀ d : D, (T.σ ^ 3) (d, ⟨0, by omega⟩) = (M.σ d, ⟨0, by omega⟩) := fun d => by
    have h := triangulateCombMap_σ_apply M
    change T.σ (T.σ (T.σ (d, ⟨0, by omega⟩))) = (M.σ d, ⟨0, by omega⟩)
    rw [(h d).1, (h d).2.1, (h (M.φ⁻¹ d)).2.2.1, M.φ_inv_apply, M.α_invol]
  have hσ_pow_orig : ∀ (k : ℕ) (d : D), (T.σ ^ (3 * k)) (d, ⟨0, by omega⟩) = ((M.σ ^ k) d, ⟨0, by omega⟩) := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hσ3_orig, ih, pow_succ, Equiv.Perm.mul_apply]
  have hσ_pow_hub : ∀ (k : ℕ) (d : D), (T.σ ^ k) (d, ⟨8, by omega⟩) = ((M.φ ^ k) d, ⟨8, by omega⟩) := by
    intro k
    induction k with
    | zero => intro d; simp
    | succ k ih =>
      intro d
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      exact (triangulateCombMap_σ_apply M _).2.2.2.2.2.2.2.2
  have hto_rep : ∀ z : D × Fin 9,
      match triVertClass M z with
      | Sum.inl v => ∃ d : D, M.vertOf d = v ∧ T.vertOf z = T.vertOf (d, ⟨0, by omega⟩)
      | Sum.inr (Sum.inl d) => T.vertOf z = T.vertOf (d, ⟨2, by omega⟩)
      | Sum.inr (Sum.inr f) => ∃ d : D, M.faceOf d = f ∧ T.vertOf z = T.vertOf (d, ⟨8, by omega⟩) := by
    rintro ⟨d, ⟨i, hi⟩⟩
    have h := triangulateCombMap_σ_apply M
    interval_cases i
    · exact ⟨d, rfl, rfl⟩
    · refine ⟨M.α d, rfl, ?_⟩
      exact (T.vertOf_σ (d, ⟨1, by omega⟩)).symm.trans (by rw [(h d).2.2.1])
    · rfl
    · exact (T.vertOf_σ (d, ⟨3, by omega⟩)).symm.trans (by rw [(h d).2.2.2.2.2.2.2.1])
    · refine ⟨d, rfl, ?_⟩
      have h0 := T.vertOf_σ (d, ⟨0, by omega⟩)
      rw [(h d).1] at h0
      exact h0
    · exact ((T.vertOf_σ (d, ⟨2, by omega⟩)).symm.trans (by rw [(h d).2.2.2.1])).symm
    · have h1 := T.vertOf_σ (d, ⟨6, by omega⟩)
      have h2 := T.vertOf_σ (M.φ d, ⟨3, by omega⟩)
      rw [(h d).2.2.2.2.2.2.1] at h1
      rw [(h (M.φ d)).2.2.2.2.2.2.2.1] at h2
      exact h1.symm.trans h2.symm
    · have h1 := T.vertOf_σ (d, ⟨2, by omega⟩)
      have h2 := T.vertOf_σ (d, ⟨5, by omega⟩)
      rw [(h d).2.2.2.1] at h1
      rw [(h d).2.2.2.2.1] at h2
      exact (h1.symm.trans h2.symm).symm
    · exact ⟨d, rfl, rfl⟩
  constructor
  · intro hEq
    have hsc : T.σ.SameCycle x y := orbitOf_eq_iff.mp hEq
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow T.σ x y).mp hsc
    rw [← hn]
    clear hn hEq hsc y
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, triVertClass_σ, ih]
  · intro hEq
    have hx := hto_rep x
    have hy := hto_rep y
    cases hcx : triVertClass M x with
    | inl v =>
      rw [hcx] at hx hEq
      rw [← hEq] at hy
      rcases hx with ⟨d₁, hd₁, htx⟩
      rcases hy with ⟨d₂, hd₂, hty⟩
      rw [htx, hty]
      have hsc : M.σ.SameCycle d₁ d₂ := orbitOf_eq_iff.mp (hd₁.trans hd₂.symm)
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ d₂).mp hsc
      exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow T.σ _ _).mpr
        ⟨3 * k, by rw [hσ_pow_orig, hk]⟩)
    | inr u =>
      cases u with
      | inl d =>
        rw [hcx] at hx hEq
        rw [← hEq] at hy
        exact hx.trans hy.symm
      | inr f =>
        rw [hcx] at hx hEq
        rw [← hEq] at hy
        rcases hx with ⟨d₁, hd₁, htx⟩
        rcases hy with ⟨d₂, hd₂, hty⟩
        rw [htx, hty]
        have hsc : M.φ.SameCycle d₁ d₂ := orbitOf_eq_iff.mp (hd₁.trans hd₂.symm)
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.φ d₁ d₂).mp hsc
        exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow T.σ _ _).mpr
          ⟨k, by rw [hσ_pow_hub, hk]⟩)

/-- Canonical face classifier `D × Fin 9 → D × Fin 3` for `triangulateCombMap M`. -/
private def triFaceClass (M : CombMap D) : D × Fin 9 → D × Fin 3
  | (d, ⟨0, _⟩) => (d, ⟨0, by omega⟩)
  | (d, ⟨1, _⟩) => (d, ⟨0, by omega⟩)
  | (d, ⟨3, _⟩) => (d, ⟨0, by omega⟩)
  | (d, ⟨4, _⟩) => (M.φ⁻¹ d, ⟨1, by omega⟩)
  | (d, ⟨6, _⟩) => (d, ⟨1, by omega⟩)
  | (d, ⟨2, _⟩) => (d, ⟨1, by omega⟩)
  | (d, ⟨5, _⟩) => (d, ⟨2, by omega⟩)
  | (d, ⟨7, _⟩) => (M.φ⁻¹ d, ⟨2, by omega⟩)
  | (d, ⟨8, _⟩) => (d, ⟨2, by omega⟩)

private lemma triFaceClass_φ (M : CombMap D) (x : D × Fin 9) :
    triFaceClass M ((triangulateCombMap M).φ x) = triFaceClass M x := by
  rw [triangulateCombMap_φ]
  rcases x with ⟨d, ⟨i, hi⟩⟩
  interval_cases i
  all_goals dsimp only [triPhi, triPhiFun, triFaceClass, Equiv.coe_fn_mk]
  · exact Prod.ext (perm_inv_apply M.φ d) rfl
  · exact Prod.ext (perm_inv_apply M.φ d) rfl

private lemma triFaceClass_eq_iff (M : CombMap D) (x y : D × Fin 9) :
    (triangulateCombMap M).faceOf x = (triangulateCombMap M).faceOf y ↔
      triFaceClass M x = triFaceClass M y := by
  let T := triangulateCombMap M
  have hTφ : ∀ z : D × Fin 9, T.φ z = triPhiFun M z := fun z => by
    change ((triangulateCombMap M).φ) z = triPhiFun M z
    rw [triangulateCombMap_φ]; rfl
  have hrep : ∀ z : D × Fin 9,
      T.faceOf z = match (triFaceClass M z).2 with
        | ⟨0, _⟩ => T.faceOf ((triFaceClass M z).1, ⟨0, by omega⟩)
        | ⟨1, _⟩ => T.faceOf ((triFaceClass M z).1, ⟨6, by omega⟩)
        | ⟨2, _⟩ => T.faceOf ((triFaceClass M z).1, ⟨5, by omega⟩) := by
    rintro ⟨d, ⟨i, hi⟩⟩
    interval_cases i
    · rfl
    · have h0 := T.faceOf_φ (d, ⟨0, by omega⟩); rw [hTφ] at h0; exact h0
    · have h6 := T.faceOf_φ (d, ⟨6, by omega⟩); rw [hTφ] at h6; exact h6
    · have h0 := T.faceOf_φ (d, ⟨0, by omega⟩); rw [hTφ] at h0
      have h1 := T.faceOf_φ (d, ⟨1, by omega⟩); rw [hTφ] at h1
      exact h1.trans h0
    · have h4 := T.faceOf_φ (d, ⟨4, by omega⟩); rw [hTφ] at h4; exact h4.symm
    · rfl
    · rfl
    · have h5 := T.faceOf_φ (M.φ⁻¹ d, ⟨5, by omega⟩); rw [hTφ] at h5
      dsimp only [triPhiFun] at h5
      rw [perm_apply_inv] at h5
      exact h5
    · have h8 := T.faceOf_φ (d, ⟨8, by omega⟩); rw [hTφ] at h8; exact h8.symm
  constructor
  · intro hEq
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow T.φ x y).mp (orbitOf_eq_iff.mp hEq)
    rw [← hn]
    clear hn hEq y
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, triFaceClass_φ, ih]
  · intro hEq
    rw [hrep x, hrep y, hEq]

/-- Every face of `triangulateCombMap M` has degree exactly `3`. -/
theorem triangulateCombMap_faceDeg (M : CombMap D) (f : (triangulateCombMap M).Face) :
    (triangulateCombMap M).faceDeg f = 3 := by
  let T := triangulateCombMap M
  obtain ⟨x, rfl⟩ := orbitOf_surjective T.φ f
  rcases hfc : triFaceClass M x with ⟨d, ⟨j, hj⟩⟩
  have hcard : (Finset.univ.filter fun y : D × Fin 9 => T.faceOf y = T.faceOf x).card =
      (Finset.univ.filter fun y : D × Fin 9 => triFaceClass M y = (d, ⟨j, hj⟩)).card := by
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [triFaceClass_eq_iff, hfc]
  change (Finset.univ.filter fun y : D × Fin 9 => T.faceOf y = T.faceOf x).card = 3
  rw [hcard]
  have hcard3 : ∀ (a b c : D × Fin 9), a.2.val ≠ b.2.val → a.2.val ≠ c.2.val → b.2.val ≠ c.2.val →
      ({a, b, c} : Finset (D × Fin 9)).card = 3 := fun a b c hab hac hbc => by
    have h1 : a ≠ b := fun h => hab (congrArg (fun p => p.2.val) h)
    have h2 : a ≠ c := fun h => hac (congrArg (fun p => p.2.val) h)
    have h3 : b ≠ c := fun h => hbc (congrArg (fun p => p.2.val) h)
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
  interval_cases j
  · have hset : (Finset.univ.filter fun y : D × Fin 9 => triFaceClass M y = (d, ⟨0, by omega⟩)) =
        {(d, ⟨0, by omega⟩), (d, ⟨1, by omega⟩), (d, ⟨3, by omega⟩)} := by
      ext ⟨z, ⟨k, hk⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      interval_cases k <;> simp [triFaceClass]
    rw [hset]
    exact hcard3 _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · have hset : (Finset.univ.filter fun y : D × Fin 9 => triFaceClass M y = (d, ⟨1, by omega⟩)) =
        {(M.φ d, ⟨4, by omega⟩), (d, ⟨6, by omega⟩), (d, ⟨2, by omega⟩)} := by
      ext ⟨z, ⟨k, hk⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      interval_cases k
      all_goals try (simp [triFaceClass]; done)
      · dsimp only [triFaceClass]
        rw [Prod.mk.injEq]
        constructor
        · rintro ⟨h, _⟩
          left; refine ⟨?_, rfl⟩
          rw [← h, perm_apply_inv]
        · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩)
          · exact ⟨by rw [h, perm_inv_apply], rfl⟩
          · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
          · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
    rw [hset]
    exact hcard3 _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · have hset : (Finset.univ.filter fun y : D × Fin 9 => triFaceClass M y = (d, ⟨2, by omega⟩)) =
        {(d, ⟨5, by omega⟩), (M.φ d, ⟨7, by omega⟩), (d, ⟨8, by omega⟩)} := by
      ext ⟨z, ⟨k, hk⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      interval_cases k
      all_goals try (simp [triFaceClass]; done)
      · dsimp only [triFaceClass]
        rw [Prod.mk.injEq]
        constructor
        · rintro ⟨h, _⟩
          right; left; refine ⟨?_, rfl⟩
          rw [← h, perm_apply_inv]
        · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
          · exact ⟨by rw [h, perm_inv_apply], rfl⟩
          · exact absurd (congrArg Fin.val h) (by dsimp only; omega)
    rw [hset]
    exact hcard3 _ _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)

/-- Complete invariant package for `triangulateCombMap M`:
exact `V`, `E`, `F`, `C`, `χ`, planarity equivalence, simplicity (when `M` is simple with
`3 ≤ faceDeg`), and an injective edge-preserving embedding `M.Vertex → (triangulateCombMap M).Vertex`. -/
theorem triangulateCombMap_props (M : CombMap D) :
    let T := triangulateCombMap M
    T.numVertices = M.numVertices + Fintype.card D + M.numFaces ∧
    T.numEdges = 9 * M.numEdges ∧
    T.numFaces = 3 * Fintype.card D ∧
    T.numComps = M.numComps ∧
    T.eulerChar = M.eulerChar ∧
    (T.IsPlanarMap ↔ M.IsPlanarMap) ∧
    (M.IsSimpleMap → (∀ f : M.Face, 3 ≤ M.faceDeg f) → T.IsSimpleMap) ∧
    ∃ ι : M.Vertex → T.Vertex,
      Function.Injective ι ∧
      ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → T.toSimpleGraph.Adj (ι u) (ι v) := by
  intro T
  -- 1. Exact vertex bijection `T.Vertex ≃ M.Vertex ⊕ D ⊕ M.Face`.
  let toClassV : T.Vertex → M.Vertex ⊕ D ⊕ M.Face :=
    Quotient.lift (triVertClass M) fun x y h => (triVertClass_eq_iff M x y).mp (orbitOf_eq_iff.mpr h)
  have htoClassV_bij : Function.Bijective toClassV := by
    constructor
    · intro u v h
      obtain ⟨x, rfl⟩ := orbitOf_surjective T.σ u
      obtain ⟨y, rfl⟩ := orbitOf_surjective T.σ v
      exact (triVertClass_eq_iff M x y).mpr h
    · rintro (v | d | f)
      · obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
        exact ⟨T.vertOf (d, ⟨0, by omega⟩), rfl⟩
      · exact ⟨T.vertOf (d, ⟨2, by omega⟩), rfl⟩
      · obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
        exact ⟨T.vertOf (d, ⟨8, by omega⟩), rfl⟩
  have hV : T.numVertices = M.numVertices + Fintype.card D + M.numFaces := by
    have hcard := Fintype.card_congr (Equiv.ofBijective toClassV htoClassV_bij)
    change Fintype.card T.Vertex = Fintype.card M.Vertex + Fintype.card D + Fintype.card M.Face
    rw [hcard, Fintype.card_sum, Fintype.card_sum]
    omega
  -- 2. Exact edge count `T.numEdges = 9 * M.numEdges`.
  have hE : T.numEdges = 9 * M.numEdges := by
    have h1 := T.two_mul_numEdges_eq_card
    have h2 := M.two_mul_numEdges_eq_card
    have h3 : Fintype.card (D × Fin 9) = 9 * Fintype.card D := by
      rw [Fintype.card_prod, Fintype.card_fin]; ring
    omega
  -- 3. Exact face count `T.numFaces = 3 * |D|`.
  let toClassF : T.Face → D × Fin 3 :=
    Quotient.lift (triFaceClass M) fun x y h => (triFaceClass_eq_iff M x y).mp (orbitOf_eq_iff.mpr h)
  have htoClassF_bij : Function.Bijective toClassF := by
    constructor
    · intro f₁ f₂ h
      obtain ⟨x, rfl⟩ := orbitOf_surjective T.φ f₁
      obtain ⟨y, rfl⟩ := orbitOf_surjective T.φ f₂
      exact (triFaceClass_eq_iff M x y).mpr h
    · rintro ⟨d, ⟨j, hj⟩⟩
      interval_cases j
      · exact ⟨T.faceOf (d, ⟨0, by omega⟩), rfl⟩
      · exact ⟨T.faceOf (d, ⟨6, by omega⟩), rfl⟩
      · exact ⟨T.faceOf (d, ⟨5, by omega⟩), rfl⟩
  have hF : T.numFaces = 3 * Fintype.card D := by
    have hcard := Fintype.card_congr (Equiv.ofBijective toClassF htoClassF_bij)
    change Fintype.card T.Face = 3 * Fintype.card D
    rw [hcard, Fintype.card_prod, Fintype.card_fin]
    ring
  -- 4. Exact component bijection `T.Comp ≃ M.Comp`.
  have hreach0 : ∀ (d : D) (i : Fin 9), T.compRel (d, i) (d, ⟨0, by omega⟩) := by
    intro d ⟨i, hi⟩
    have hσ := triangulateCombMap_σ_apply M d
    have h04 : T.compRel (d, ⟨0, by omega⟩) (d, ⟨4, by omega⟩) := by
      rw [← hσ.1]; exact T.compRel_σ _
    have h43 : T.compRel (d, ⟨4, by omega⟩) (d, ⟨3, by omega⟩) := T.compRel_α _
    have h32 : T.compRel (d, ⟨3, by omega⟩) (d, ⟨2, by omega⟩) := by
      rw [← hσ.2.2.2.2.2.2.2.1]; exact T.compRel_σ _
    have h21 : T.compRel (d, ⟨2, by omega⟩) (d, ⟨1, by omega⟩) := T.compRel_α _
    have h25 : T.compRel (d, ⟨2, by omega⟩) (d, ⟨5, by omega⟩) := by
      rw [← hσ.2.2.2.1]; exact T.compRel_σ _
    have h56 : T.compRel (d, ⟨5, by omega⟩) (d, ⟨6, by omega⟩) := T.compRel_α _
    have h57 : T.compRel (d, ⟨5, by omega⟩) (d, ⟨7, by omega⟩) := by
      rw [← hσ.2.2.2.2.1]; exact T.compRel_σ _
    have h78 : T.compRel (d, ⟨7, by omega⟩) (d, ⟨8, by omega⟩) := T.compRel_α _
    interval_cases i
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h04
        (Relation.EqvGen.trans _ _ _ h43 (Relation.EqvGen.trans _ _ _ h32 h21)))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h04
        (Relation.EqvGen.trans _ _ _ h43 h32))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h04 h43)
    · exact Relation.EqvGen.symm _ _ h04
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h04
        (Relation.EqvGen.trans _ _ _ h43 (Relation.EqvGen.trans _ _ _ h32 h25)))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h04
        (Relation.EqvGen.trans _ _ _ h43 (Relation.EqvGen.trans _ _ _ h32
          (Relation.EqvGen.trans _ _ _ h25 h56))))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h04
        (Relation.EqvGen.trans _ _ _ h43 (Relation.EqvGen.trans _ _ _ h32
          (Relation.EqvGen.trans _ _ _ h25 h57))))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h04
        (Relation.EqvGen.trans _ _ _ h43 (Relation.EqvGen.trans _ _ _ h32
          (Relation.EqvGen.trans _ _ _ h25 (Relation.EqvGen.trans _ _ _ h57 h78)))))
  have hcomp_fwd : ∀ x y : D × Fin 9, T.compRel x y → M.compRel x.1 y.1 := by
    intro x y h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · rcases u with ⟨d, ⟨i, hi⟩⟩
        have hσ := triangulateCombMap_σ_apply M d
        interval_cases i
        · rw [hσ.1]; exact Relation.EqvGen.refl d
        · rw [hσ.2.2.1]; exact M.compRel_α d
        · rw [hσ.2.2.2.1]; exact Relation.EqvGen.refl d
        · rw [hσ.2.2.2.2.2.2.2.1]; exact Relation.EqvGen.refl d
        · rw [hσ.2.1]
          have hφ := M.compRel_φ (M.φ⁻¹ d)
          rw [perm_apply_inv] at hφ
          exact Relation.EqvGen.symm _ _ hφ
        · rw [hσ.2.2.2.2.1]; exact Relation.EqvGen.refl d
        · rw [hσ.2.2.2.2.2.2.1]; exact M.compRel_φ d
        · rw [hσ.2.2.2.2.2.1]
          have hφ := M.compRel_φ (M.φ⁻¹ d)
          rw [perm_apply_inv] at hφ
          exact Relation.EqvGen.symm _ _ hφ
        · rw [hσ.2.2.2.2.2.2.2.2]; exact M.compRel_φ d
      · rcases u with ⟨d, ⟨i, hi⟩⟩
        interval_cases i
        · exact M.compRel_α d
        all_goals exact Relation.EqvGen.refl d
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hcomp_bwd : ∀ a b : D, M.compRel a b → T.compRel (a, ⟨0, by omega⟩) (b, ⟨0, by omega⟩) := by
    intro a b h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · have h3 : (T.σ ^ 3) (u, ⟨0, by omega⟩) = (M.σ u, ⟨0, by omega⟩) := by
          have hs := triangulateCombMap_σ_apply M
          change T.σ (T.σ (T.σ (u, ⟨0, by omega⟩))) = (M.σ u, ⟨0, by omega⟩)
          rw [(hs u).1, (hs u).2.1, (hs (M.φ⁻¹ u)).2.2.1, M.φ_inv_apply, M.α_invol]
        rw [← h3]
        exact T.compRel_of_sameCycle_σ ((sameCycle_iff_exists_nat_pow T.σ _ _).mpr ⟨3, rfl⟩)
      · exact T.compRel_α (u, ⟨0, by omega⟩)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let eqvComp : T.Comp ≃ M.Comp :=
    { toFun := Quotient.lift (fun x => M.compOf x.1) fun x y h => M.compOf_eq_iff.mpr (hcomp_fwd x y h)
      invFun := Quotient.lift (fun d => T.compOf (d, ⟨0, by omega⟩)) fun a b h =>
        T.compOf_eq_iff.mpr (hcomp_bwd a b h)
      left_inv := fun c => by
        obtain ⟨⟨d, i⟩, rfl⟩ := T.compOf_surjective c
        exact T.compOf_eq_iff.mpr (Relation.EqvGen.symm _ _ (hreach0 d i))
      right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
  have hC : T.numComps = M.numComps := Fintype.card_congr eqvComp
  -- 5. Euler characteristic & planarity.
  have hχ : T.eulerChar = M.eulerChar := by
    unfold CombMap.eulerChar
    have h2E := M.two_mul_numEdges_eq_card
    rw [hV, hE, hF]
    omega
  have hP_iff : T.IsPlanarMap ↔ M.IsPlanarMap := by
    unfold CombMap.IsPlanarMap
    rw [hχ, hC]
  -- 6. Simplicity when `M` is simple with `∀ f, 3 ≤ M.faceDeg f`.
  have hSimp : M.IsSimpleMap → (∀ f : M.Face, 3 ≤ M.faceDeg f) → T.IsSimpleMap := by
    intro hS hface3
    have hφ_ne : ∀ d : D, M.φ d ≠ d := fun d h => by
      have h1 : M.faceDeg (M.faceOf d) ≤ 1 := by
        have hbij := orbit_pow_bijection M.φ d
        by_contra hgt
        have h01 : (⟨0, by omega⟩ : Fin (M.faceDeg (M.faceOf d))) ≠ ⟨1, by omega⟩ := by
          intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
        exact h01 (hbij.1 (by simpa using h.symm))
      have := hface3 (M.faceOf d); omega
    have hφ2_ne : ∀ d : D, M.φ (M.φ d) ≠ d := fun d h => by
      have h2 : M.faceDeg (M.faceOf d) ≤ 2 := by
        have hbij := orbit_pow_bijection M.φ d
        by_contra hgt
        have h02 : (⟨0, by omega⟩ : Fin (M.faceDeg (M.faceOf d))) ≠ ⟨2, by omega⟩ := by
          intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
        exact h02 (hbij.1 (by simpa [pow_succ', Equiv.Perm.mul_apply] using h.symm))
      have := hface3 (M.faceOf d); omega
    constructor
    · rintro ⟨d, ⟨i, hi⟩⟩ hloop
      rw [triVertClass_eq_iff] at hloop
      interval_cases i
      · exact hS.1 d (Sum.inl.inj hloop)
      · cases hloop
      · cases hloop
      · cases hloop
      · cases hloop
      · exact (hφ_ne d) (Sum.inl.inj (Sum.inr.inj hloop)).symm
      · exact (hφ_ne d) (Sum.inl.inj (Sum.inr.inj hloop))
      · cases hloop
      · cases hloop
    · rintro ⟨d₁, ⟨i₁, hi₁⟩⟩ ⟨d₂, ⟨i₂, hi₂⟩⟩ h1 h2
      rw [triVertClass_eq_iff] at h1 h2
      interval_cases i₁ <;> interval_cases i₂
      all_goals try (exfalso; cases h1; done)
      all_goals try (exfalso; cases h2; done)
      -- Surviving diagonal/cross cases:
      · -- (0, 0)
        exact Prod.ext (hS.2 d₁ d₂ (Sum.inl.inj h1) (Sum.inl.inj h2)) rfl
      · -- (1, 1)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h2)) rfl
      · -- (1, 4)
        have hd : d₁ = d₂ := Sum.inl.inj (Sum.inr.inj h2)
        subst hd
        exact (hS.1 d₁ (Sum.inl.inj h1).symm).elim
      · -- (2, 2)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h1)) rfl
      · -- (2, 3)
        have hd : d₁ = d₂ := Sum.inl.inj (Sum.inr.inj h1)
        subst hd
        exact (hS.1 d₁ (Sum.inl.inj h2).symm).elim
      · -- (3, 2)
        have hd : d₁ = d₂ := Sum.inl.inj (Sum.inr.inj h1)
        subst hd
        exact (hS.1 d₁ (Sum.inl.inj h2)).elim
      · -- (3, 3)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h1)) rfl
      · -- (4, 1)
        have hd : d₁ = d₂ := Sum.inl.inj (Sum.inr.inj h2)
        subst hd
        exact (hS.1 d₁ (Sum.inl.inj h1)).elim
      · -- (4, 4)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h2)) rfl
      · -- (5, 5)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h1)) rfl
      · -- (5, 6)
        have h1' : d₁ = M.φ d₂ := Sum.inl.inj (Sum.inr.inj h1)
        have h2' : M.φ d₁ = d₂ := Sum.inl.inj (Sum.inr.inj h2)
        exact (hφ2_ne d₂ (h1' ▸ h2')).elim
      · -- (6, 5)
        have h1' : M.φ d₁ = d₂ := Sum.inl.inj (Sum.inr.inj h1)
        have h2' : d₁ = M.φ d₂ := Sum.inl.inj (Sum.inr.inj h2)
        exact (hφ2_ne d₁ (by rw [h1', ← h2'])).elim
      · -- (6, 6)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h2)) rfl
      · -- (7, 7)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h1)) rfl
      · -- (8, 8)
        exact Prod.ext (Sum.inl.inj (Sum.inr.inj h2)) rfl
  -- 7. Graph embedding `ι : M.Vertex → T.Vertex`.
  let ι : M.Vertex → T.Vertex :=
    Quotient.lift (fun d => T.vertOf (d, ⟨0, by omega⟩)) fun d₁ d₂ h =>
      (triVertClass_eq_iff M _ _).mpr (congrArg Sum.inl (orbitOf_eq_iff.mpr h))
  have hι_inj : Function.Injective ι := fun u v h => by
    obtain ⟨d₁, rfl⟩ := orbitOf_surjective M.σ u
    obtain ⟨d₂, rfl⟩ := orbitOf_surjective M.σ v
    exact Sum.inl.inj ((triVertClass_eq_iff M _ _).mp h)
  have hι_adj : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → T.toSimpleGraph.Adj (ι u) (ι v) := by
    rintro u v ⟨hne, d, rfl, rfl⟩
    exact ⟨fun h => hne (hι_inj h), (d, ⟨0, by omega⟩), rfl, rfl⟩
  exact ⟨hV, hE, hF, hC, hχ, hP_iff, hSimp, ι, hι_inj, hι_adj⟩

/-! ### Unified Algebraic Cycle-Cut Submap Surgery (`cutSubmap`) -/

/-- Surviving dart subtype of a cycle-cut submap determined by a simple cycle `c : Fin L → D`
and an interior face shore `F_in : Finset M.Face`. -/
abbrev CutDart (M : CombMap D) {L : ℕ} (c : Fin L → D) (F_in : Finset M.Face) : Type _ :=
  {d : D // M.faceOf d ∈ F_in ∨ ∃ k : Fin L, d = c k}

private def cutAlpha (M : CombMap D) {L : ℕ} (c : Fin L → D)
    (F_in : Finset M.Face)
    (hA : ∀ k : Fin L, M.faceOf (c k) ∉ F_in ∧ M.faceOf (M.α (c k)) ∈ F_in)
    (hB : ∀ z : D, (∀ k : Fin L, z ≠ c k) → (∀ k : Fin L, M.α z ≠ c k) →
      (M.faceOf z ∈ F_in ↔ M.faceOf (M.α z) ∈ F_in)) :
    Equiv.Perm (CutDart M c F_in) := by
  have hα_mem : ∀ x : CutDart M c F_in, M.faceOf (M.α x.1) ∈ F_in ∨ ∃ k : Fin L, M.α x.1 = c k := by
    intro x
    by_cases h1 : ∃ k : Fin L, x.1 = c k
    · rcases h1 with ⟨k, hk⟩
      exact Or.inl (hk ▸ (hA k).2)
    · by_cases h2 : ∃ k : Fin L, M.α x.1 = c k
      · exact Or.inr h2
      · push Not at h1 h2
        have hin : M.faceOf x.1 ∈ F_in := x.2.resolve_right (fun ⟨k, hk⟩ => h1 k hk)
        exact Or.inl ((hB x.1 h1 h2).mp hin)
  exact
    { toFun := fun x => ⟨M.α x.1, hα_mem x⟩
      invFun := fun x => ⟨M.α x.1, hα_mem x⟩
      left_inv := fun x => Subtype.ext (M.α_invol x.1)
      right_inv := fun x => Subtype.ext (M.α_invol x.1) }

private noncomputable def cutPhi (M : CombMap D) {L : ℕ} (hL : 1 ≤ L) (c : Fin L → D)
    (hc_inj : Function.Injective (fun k => M.vertOf (c k)))
    (F_in : Finset M.Face)
    (hA : ∀ k : Fin L, M.faceOf (c k) ∉ F_in ∧ M.faceOf (M.α (c k)) ∈ F_in) :
    Equiv.Perm (CutDart M c F_in) := by
  have hc_val_inj : Function.Injective c := fun i j h => hc_inj (congrArg M.vertOf h)
  let nextIdx : Fin L → Fin L := fun k => ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin L → Fin L := fun k => ⟨(k.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ k : Fin L, nextIdx (prevIdx k) = k := fun k => by
    apply Fin.ext; dsimp only [nextIdx, prevIdx]
    have hk := k.2
    rw [Nat.mod_add_mod, show k.val + L - 1 + 1 = k.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hprev_next : ∀ k : Fin L, prevIdx (nextIdx k) = k := fun k => by
    apply Fin.ext; dsimp only [nextIdx, prevIdx]
    have hk := k.2
    by_cases h : k.val + 1 < L
    · rw [Nat.mod_eq_of_lt h, show k.val + 1 + L - 1 = k.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hkL : k.val + 1 = L := by omega
      rw [hkL, Nat.mod_self, show 0 + L - 1 = k.val by omega, Nat.mod_eq_of_lt hk]
  exact
    { toFun := fun x =>
        if h : ∃ k : Fin L, x.1 = c k then
          ⟨c (nextIdx h.choose), Or.inr ⟨nextIdx h.choose, rfl⟩⟩
        else
          ⟨M.φ x.1, Or.inl (by rw [M.faceOf_φ]; exact x.2.resolve_right h)⟩
      invFun := fun x =>
        if h : ∃ k : Fin L, x.1 = c k then
          ⟨c (prevIdx h.choose), Or.inr ⟨prevIdx h.choose, rfl⟩⟩
        else
          ⟨M.φ⁻¹ x.1, Or.inl (by
            have hφ : M.faceOf (M.φ⁻¹ x.1) = M.faceOf x.1 := by
              have h1 := M.faceOf_φ (M.φ⁻¹ x.1)
              rw [perm_apply_inv] at h1
              exact h1.symm
            rw [hφ]; exact x.2.resolve_right h)⟩
      left_inv := fun x => by
        by_cases h : ∃ k : Fin L, x.1 = c k
        · dsimp only
          rw [dite_eq_left h]
          have h' : ∃ j : Fin L, c (nextIdx h.choose) = c j := ⟨nextIdx h.choose, rfl⟩
          rw [dite_eq_left h']
          apply Subtype.ext
          have hj : h'.choose = nextIdx h.choose := hc_val_inj h'.choose_spec.symm
          change c (prevIdx h'.choose) = x.1
          rw [hj, hprev_next, ← h.choose_spec]
        · dsimp only
          rw [dite_eq_right h]
          have hnot : ¬ ∃ j : Fin L, M.φ x.1 = c j := by
            rintro ⟨j, hj⟩
            have hin : M.faceOf (M.φ x.1) ∈ F_in := by
              rw [M.faceOf_φ]; exact x.2.resolve_right h
            exact (hA j).1 (hj ▸ hin)
          rw [dite_eq_right hnot]
          exact Subtype.ext (perm_inv_apply M.φ x.1)
      right_inv := fun x => by
        by_cases h : ∃ k : Fin L, x.1 = c k
        · dsimp only
          rw [dite_eq_left h]
          have h' : ∃ j : Fin L, c (prevIdx h.choose) = c j := ⟨prevIdx h.choose, rfl⟩
          rw [dite_eq_left h']
          apply Subtype.ext
          have hj : h'.choose = prevIdx h.choose := hc_val_inj h'.choose_spec.symm
          change c (nextIdx h'.choose) = x.1
          rw [hj, hnext_prev, ← h.choose_spec]
        · dsimp only
          rw [dite_eq_right h]
          have hnot : ¬ ∃ j : Fin L, M.φ⁻¹ x.1 = c j := by
            rintro ⟨j, hj⟩
            have hin : M.faceOf (M.φ⁻¹ x.1) ∈ F_in := by
              have hφ : M.faceOf (M.φ⁻¹ x.1) = M.faceOf x.1 := by
                have h1 := M.faceOf_φ (M.φ⁻¹ x.1)
                rw [perm_apply_inv] at h1
                exact h1.symm
              rw [hφ]; exact x.2.resolve_right h
            exact (hA j).1 (hj ▸ hin)
          rw [dite_eq_right hnot]
          exact Subtype.ext (perm_apply_inv M.φ x.1) }

/-- **Unified Algebraic Cycle-Cut Submap (`cutSubmap`):**
Given a simple cycle `c : Fin L → D` (`1 ≤ L`) and a face set `F_in` placing `M.faceOf (c k) ∉ F_in`,
`M.faceOf (M.α (c k)) ∈ F_in`, and invariant across all other edges, builds the submap on
`CutDart M c F_in` whose interior faces are verbatim `F_in` and whose single new outer face is
the `L`-cycle `c`. -/
noncomputable def cutSubmap (M : CombMap D) {L : ℕ} (hL : 1 ≤ L) (c : Fin L → D)
    (hc_inj : Function.Injective (fun k => M.vertOf (c k)))
    (F_in : Finset M.Face)
    (hA : ∀ k : Fin L, M.faceOf (c k) ∉ F_in ∧ M.faceOf (M.α (c k)) ∈ F_in)
    (hB : ∀ z : D, (∀ k : Fin L, z ≠ c k) → (∀ k : Fin L, M.α z ≠ c k) →
      (M.faceOf z ∈ F_in ↔ M.faceOf (M.α z) ∈ F_in)) :
    CombMap (CutDart M c F_in) where
  α := cutAlpha M c F_in hA hB
  σ := cutAlpha M c F_in hA hB * (cutPhi M hL c hc_inj F_in hA)⁻¹
  α_invol x := Subtype.ext (M.α_invol x.1)
  α_ne x h := M.α_ne x.1 (congrArg Subtype.val h)

private lemma cutSubmap_φ (M : CombMap D) {L : ℕ} (hL : 1 ≤ L) (c : Fin L → D)
    (hc_inj : Function.Injective (fun k => M.vertOf (c k)))
    (F_in : Finset M.Face)
    (hA : ∀ k : Fin L, M.faceOf (c k) ∉ F_in ∧ M.faceOf (M.α (c k)) ∈ F_in)
    (hB : ∀ z : D, (∀ k : Fin L, z ≠ c k) → (∀ k : Fin L, M.α z ≠ c k) →
      (M.faceOf z ∈ F_in ↔ M.faceOf (M.α z) ∈ F_in)) :
    (cutSubmap M hL c hc_inj F_in hA hB).φ = cutPhi M hL c hc_inj F_in hA := by
  apply Equiv.ext
  intro x
  change ((cutAlpha M c F_in hA hB * (cutPhi M hL c hc_inj F_in hA)⁻¹)⁻¹ *
    cutAlpha M c F_in hA hB) x = cutPhi M hL c hc_inj F_in hA x
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Complete structural invariants for `cutSubmap`:
exact `α` and `φ` actions, exact vertex-orbit equivalence `M_in.vertOf x = M_in.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1`,
simplicity inheritance, connectedness (`numComps = 1`), exact outer face `f_out` of degree `L` with
injective `vertOf`, and exact face count `F_in.card + 1` with all interior face degrees preserved! -/
theorem cutSubmap_props (M : CombMap D) (hconn : M.numComps = 1)
    {L : ℕ} (hL : 1 ≤ L) (c : Fin L → D)
    (hc_step : ∀ k : Fin L,
      M.vertOf (M.α (c k)) = M.vertOf (c ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hc_inj : Function.Injective (fun k => M.vertOf (c k)))
    (F_in : Finset M.Face)
    (hA : ∀ k : Fin L, M.faceOf (c k) ∉ F_in ∧ M.faceOf (M.α (c k)) ∈ F_in)
    (hB : ∀ z : D, (∀ k : Fin L, z ≠ c k) → (∀ k : Fin L, M.α z ≠ c k) →
      (M.faceOf z ∈ F_in ↔ M.faceOf (M.α z) ∈ F_in)) :
    let M_in := cutSubmap M hL c hc_inj F_in hA hB
    let d0 : CutDart M c F_in := ⟨c ⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
    let f_out : M_in.Face := M_in.faceOf d0
    (∀ x : CutDart M c F_in, (M_in.α x).1 = M.α x.1) ∧
    (∀ x y : CutDart M c F_in, M_in.vertOf x = M_in.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1) ∧
    (M.IsSimpleMap → M_in.IsSimpleMap) ∧
    M_in.numComps = 1 ∧
    (∀ x : CutDart M c F_in, M_in.faceOf x = f_out ↔ ∃ k : Fin L, x.1 = c k) ∧
    M_in.faceDeg f_out = L ∧
    (∀ x y : CutDart M c F_in, M_in.faceOf x = f_out → M_in.faceOf y = f_out →
      M_in.vertOf x = M_in.vertOf y → x = y) ∧
    (∀ x : CutDart M c F_in, M_in.faceOf x ≠ f_out →
      M.faceOf x.1 ∈ F_in ∧ M_in.faceDeg (M_in.faceOf x) = M.faceDeg (M.faceOf x.1)) ∧
    M_in.numFaces = F_in.card + 1 := by
  intro M_in d0 f_out
  have hc_val_inj : Function.Injective c := fun i j h => hc_inj (congrArg M.vertOf h)
  have hα_val : ∀ x : CutDart M c F_in, (M_in.α x).1 = M.α x.1 := fun _ => rfl
  let nextIdx : Fin L → Fin L := fun k => ⟨(k.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin L → Fin L := fun k => ⟨(k.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ k : Fin L, nextIdx (prevIdx k) = k := fun k => by
    apply Fin.ext; dsimp only [nextIdx, prevIdx]
    have hk := k.2
    rw [Nat.mod_add_mod, show k.val + L - 1 + 1 = k.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  have hφ_val : ∀ x : CutDart M c F_in,
      (M_in.φ x).1 = if h : ∃ j : Fin L, x.1 = c j then c (nextIdx h.choose) else M.φ x.1 := by
    intro x
    change ((cutSubmap M hL c hc_inj F_in hA hB).φ x).1 = _
    rw [cutSubmap_φ]
    dsimp only [cutPhi, Equiv.coe_fn_mk]
    split_ifs with h <;> rfl
  have hφ_cyc : ∀ k : Fin L, (M_in.φ ⟨c k, Or.inr ⟨k, rfl⟩⟩).1 = c (nextIdx k) := by
    intro k
    rw [hφ_val]
    have hex : ∃ j : Fin L, c k = c j := ⟨k, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg (fun j => c (nextIdx j)) (hc_val_inj hex.choose_spec.symm)
  have hφ_in : ∀ x : CutDart M c F_in, M.faceOf x.1 ∈ F_in → (M_in.φ x).1 = M.φ x.1 := by
    intro x hx
    have hnot : ¬ ∃ j : Fin L, x.1 = c j := fun ⟨j, hj⟩ => (hA j).1 (hj ▸ hx)
    rw [hφ_val, dite_eq_right hnot]
  have hσ_val : ∀ x : CutDart M c F_in,
      (M_in.σ x).1 =
        M.α (if h : ∃ j : Fin L, x.1 = c j then c (prevIdx h.choose) else M.φ⁻¹ x.1) := by
    intro x
    change (cutAlpha M c F_in hA hB ((cutPhi M hL c hc_inj F_in hA)⁻¹ x)).1 = _
    change M.α ((cutPhi M hL c hc_inj F_in hA).symm x).1 = _
    dsimp only [cutPhi, Equiv.symm_mk, Equiv.coe_fn_mk]
    split_ifs with h <;> rfl
  have hσ_cyc : ∀ k : Fin L, (M_in.σ ⟨c k, Or.inr ⟨k, rfl⟩⟩).1 = M.α (c (prevIdx k)) := by
    intro k
    rw [hσ_val]
    have hex : ∃ j : Fin L, c k = c j := ⟨k, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg (fun j => M.α (c (prevIdx j))) (hc_val_inj hex.choose_spec.symm)
  have hσ_in : ∀ x : CutDart M c F_in, M.faceOf x.1 ∈ F_in → (M_in.σ x).1 = M.σ x.1 := by
    intro x hx
    have hnot : ¬ ∃ j : Fin L, x.1 = c j := fun ⟨j, hj⟩ => (hA j).1 (hj ▸ hx)
    rw [hσ_val, dite_eq_right hnot, M.φ_inv_apply, M.α_invol]
  -- 1. `M.vertOf (M_in.σ x).1 = M.vertOf x.1` for ALL `x : CutDart`.
  have hσ_vert : ∀ x : CutDart M c F_in, M.vertOf (M_in.σ x).1 = M.vertOf x.1 := by
    intro x
    by_cases h : ∃ k : Fin L, x.1 = c k
    · rcases h with ⟨k, hk⟩
      have hx : x = ⟨c k, Or.inr ⟨k, rfl⟩⟩ := Subtype.ext hk
      rw [hx, hσ_cyc k, hc_step (prevIdx k)]
      exact congrArg (fun j => M.vertOf (c j)) (hnext_prev k)
    · rw [hσ_in x (x.2.resolve_right h), M.vertOf_σ]
  -- 2. Exact `vertOf` equivalence `M_in.vertOf x = M_in.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1`.
  have hV_iff : ∀ x y : CutDart M c F_in, M_in.vertOf x = M_in.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := by
    intro x y
    constructor
    · intro hEq
      obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M_in.σ x y).mp (orbitOf_eq_iff.mp hEq)
      rw [← hn]
      clear hn hEq y
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hσ_vert, ih]
    · intro hEq
      let v := M.vertOf x.1
      by_cases hon : ∃ k : Fin L, M.vertOf (c k) = v
      · obtain ⟨k₀, hk₀⟩ := hon
        let w_out : CutDart M c F_in := ⟨c k₀, Or.inr ⟨k₀, rfl⟩⟩
        have hreach_out : ∀ z : CutDart M c F_in, M.vertOf z.1 = v → M_in.vertOf z = M_in.vertOf w_out := by
          intro z hz
          by_cases hzc : z.1 = c k₀
          · exact congrArg M_in.vertOf (Subtype.ext hzc)
          · have hz_in : M.faceOf z.1 ∈ F_in := z.2.resolve_right fun ⟨j, hj⟩ => by
              have hjk : j = k₀ := hc_inj ((congrArg M.vertOf hj).symm.trans (hz.trans hk₀.symm))
              exact hzc (hj.trans (congrArg c hjk))
            have hex_n : ∃ n : ℕ, (M.σ ^ n) z.1 = c k₀ :=
              (sameCycle_iff_exists_nat_pow M.σ z.1 (c k₀)).mp (orbitOf_eq_iff.mp (hz.trans hk₀.symm))
            let n := Nat.find hex_n
            have hn_eq : (M.σ ^ n) z.1 = c k₀ := Nat.find_spec hex_n
            have hn_min : ∀ t < n, (M.σ ^ t) z.1 ≠ c k₀ := fun t ht => Nat.find_min hex_n ht
            have hwalk : ∀ t ≤ n,
                ((M_in.σ ^ t) z).1 = (M.σ ^ t) z.1 ∧
                (t < n → M.faceOf ((M.σ ^ t) z.1) ∈ F_in) := by
              intro t
              induction t with
              | zero => intro _; exact ⟨rfl, fun _ => hz_in⟩
              | succ t iht =>
                intro htle
                have ⟨hprev_eq, hprev_in⟩ := iht (Nat.le_of_succ_le htle)
                have ht_lt : t < n := Nat.lt_of_succ_le htle
                have hu_in : M.faceOf ((M_in.σ ^ t) z).1 ∈ F_in := hprev_eq ▸ hprev_in ht_lt
                have hstep_val : ((M_in.σ ^ (t + 1)) z).1 = (M.σ ^ (t + 1)) z.1 := by
                  rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                    hσ_in _ hu_in, hprev_eq]
                refine ⟨hstep_val, fun ht1_lt => ?_⟩
                let u := (M.σ ^ t) z.1
                have hα_in : M.faceOf (M.α (M.σ u)) ∈ F_in := by
                  rw [M.faceOf_α_σ]; exact hprev_in ht_lt
                have hnot1 : ∀ j : Fin L, M.σ u ≠ c j := fun j hj => by
                  have hvu : M.vertOf (M.σ u) = v := by
                    rw [M.vertOf_σ]
                    have hpowv : ∀ m : ℕ, M.vertOf ((M.σ ^ m) z.1) = v := fun m => by
                      induction m with
                      | zero => exact hz
                      | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ihm]
                    exact hpowv t
                  have hjk : j = k₀ := hc_inj ((congrArg M.vertOf hj).symm.trans (hvu.trans hk₀.symm))
                  rw [hjk] at hj
                  exact hn_min (t + 1) ht1_lt (by rw [pow_succ', Equiv.Perm.mul_apply]; exact hj)
                have hnot2 : ∀ j : Fin L, M.α (M.σ u) ≠ c j := fun j hj =>
                  (hA j).1 (hj ▸ hα_in)
                rw [pow_succ', Equiv.Perm.mul_apply]
                exact (hB (M.σ u) hnot1 hnot2).mpr hα_in
            have hzn : (M_in.σ ^ n) z = w_out := Subtype.ext ((hwalk n le_rfl).1.trans hn_eq)
            exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M_in.σ z w_out).mpr ⟨n, hzn⟩)
        exact (hreach_out x rfl).trans (hreach_out y hEq.symm).symm
      · push Not at hon
        have hx_in : M.faceOf x.1 ∈ F_in := x.2.resolve_right fun ⟨k, hk⟩ =>
          hon k (hk ▸ rfl)
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ x.1 y.1).mp (orbitOf_eq_iff.mp hEq)
        have hwalk : ∀ t : ℕ,
            ((M_in.σ ^ t) x).1 = (M.σ ^ t) x.1 ∧ M.faceOf ((M.σ ^ t) x.1) ∈ F_in := by
          intro t
          induction t with
          | zero => exact ⟨rfl, hx_in⟩
          | succ t iht =>
            have hstep : ((M_in.σ ^ (t + 1)) x).1 = (M.σ ^ (t + 1)) x.1 := by
              rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
                hσ_in _ (iht.1 ▸ iht.2), iht.1]
            refine ⟨hstep, ?_⟩
            let u := (M.σ ^ t) x.1
            have hα_in : M.faceOf (M.α (M.σ u)) ∈ F_in := by rw [M.faceOf_α_σ]; exact iht.2
            have hvu : M.vertOf (M.σ u) = v := by
              rw [M.vertOf_σ]
              have hpowv : ∀ m : ℕ, M.vertOf ((M.σ ^ m) x.1) = v := fun m => by
                induction m with
                | zero => rfl
                | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ihm]
              exact hpowv t
            have hnot1 : ∀ j : Fin L, M.σ u ≠ c j := fun j hj =>
              hon j ((congrArg M.vertOf hj).symm.trans hvu)
            have hnot2 : ∀ j : Fin L, M.α (M.σ u) ≠ c j := fun j hj => (hA j).1 (hj ▸ hα_in)
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact (hB (M.σ u) hnot1 hnot2).mpr hα_in
        exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M_in.σ x y).mpr
          ⟨n, Subtype.ext ((hwalk n).1.trans hn)⟩)
  -- 3. Simplicity inheritance.
  have hSimp : M.IsSimpleMap → M_in.IsSimpleMap := fun hS =>
    ⟨fun x h => hS.1 x.1 ((hV_iff x (M_in.α x)).mp h),
     fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1 ((hV_iff x y).mp h1)
       ((hV_iff (M_in.α x) (M_in.α y)).mp h2))⟩
  -- 4. Exact `M_in.φ` powers on `d0` (proving `faceOf x = f_out ↔ ∃ k, x.1 = c k`, `faceDeg f_out = L`).
  have hφ_pow_d0 : ∀ t : ℕ, ((M_in.φ ^ t) d0).1 = c ⟨t % L, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero => simp [d0]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hsub : (M_in.φ ^ t) d0 = ⟨c ⟨t % L, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨_, rfl⟩⟩ :=
        Subtype.ext ih
      rw [hsub, hφ_cyc]
      apply congrArg c
      apply Fin.ext
      dsimp only [nextIdx]
      rw [Nat.mod_add_mod]
  have hf_out_iff : ∀ x : CutDart M c F_in, M_in.faceOf x = f_out ↔ ∃ k : Fin L, x.1 = c k := by
    intro x
    constructor
    · intro hEq
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow M_in.φ d0 x).mp (orbitOf_eq_iff.mp hEq.symm)
      refine ⟨⟨t % L, Nat.mod_lt _ (by omega)⟩, ?_⟩
      rw [← ht, hφ_pow_d0 t]
    · rintro ⟨k, hk⟩
      have hEq : (M_in.φ ^ k.val) d0 = x := Subtype.ext (by
        rw [hφ_pow_d0 k.val, hk]
        exact congrArg c (Fin.ext (Nat.mod_eq_of_lt k.2)))
      exact (orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M_in.φ d0 x).mpr ⟨k.val, hEq⟩)).symm
  have hf_out_deg : M_in.faceDeg f_out = L := by
    change (Finset.univ.filter fun x : CutDart M c F_in => M_in.faceOf x = f_out).card = L
    have hbij : (Finset.univ.filter fun x : CutDart M c F_in => M_in.faceOf x = f_out).card =
        (Finset.univ : Finset (Fin L)).card := by
      refine Finset.card_bij (fun x hx => ((hf_out_iff x).mp (Finset.mem_filter.mp hx).2).choose)
        (fun _ _ => Finset.mem_univ _) (fun x₁ hx₁ x₂ hx₂ hEq => ?_) (fun k _ => ?_)
      · have h1 := ((hf_out_iff x₁).mp (Finset.mem_filter.mp hx₁).2).choose_spec
        have h2 := ((hf_out_iff x₂).mp (Finset.mem_filter.mp hx₂).2).choose_spec
        exact Subtype.ext (h1.trans ((congrArg c hEq).trans h2.symm))
      · refine ⟨⟨c k, Or.inr ⟨k, rfl⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hf_out_iff _).mpr ⟨k, rfl⟩⟩, ?_⟩
        exact hc_val_inj (((hf_out_iff _).mp ((hf_out_iff _).mpr ⟨k, rfl⟩)).choose_spec).symm
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hf_out_simple : ∀ x y : CutDart M c F_in, M_in.faceOf x = f_out → M_in.faceOf y = f_out →
      M_in.vertOf x = M_in.vertOf y → x = y := by
    intro x y hx hy hv
    obtain ⟨i, hi⟩ := (hf_out_iff x).mp hx
    obtain ⟨j, hj⟩ := (hf_out_iff y).mp hy
    have hmv : M.vertOf (c i) = M.vertOf (c j) := by
      rw [← hi, ← hj]; exact (hV_iff x y).mp hv
    exact Subtype.ext (hi.trans ((congrArg c (hc_inj hmv)).trans hj.symm))
  -- 5. Connectedness `M_in.numComps = 1`.
  have hC : M_in.numComps = 1 := by
    have hall_cyc : ∀ k : Fin L, M_in.compRel ⟨c k, Or.inr ⟨k, rfl⟩⟩ d0 := fun k => by
      have hf : M_in.faceOf ⟨c k, Or.inr ⟨k, rfl⟩⟩ = f_out := (hf_out_iff _).mpr ⟨k, rfl⟩
      exact M_in.compRel_of_sameCycle_φ (orbitOf_eq_iff.mp hf)
    let Bad : D → Prop := fun d => ∃ h : M.faceOf d ∈ F_in ∨ ∃ k : Fin L, d = c k,
      ¬ M_in.compRel ⟨d, h⟩ d0
    have hBad_α : ∀ d : D, Bad d ↔ Bad (M.α d) := fun d => by
      constructor <;> rintro ⟨h, hnot⟩
      · refine ⟨(M_in.α ⟨d, h⟩).2, fun hr => hnot (Relation.EqvGen.trans _ _ _ (M_in.compRel_α ⟨d, h⟩) hr)⟩
      · have hα_val_d : (M_in.α ⟨M.α d, h⟩).1 = d := (hα_val ⟨M.α d, h⟩).trans (M.α_invol d)
        have h' : M.faceOf d ∈ F_in ∨ ∃ k : Fin L, d = c k := hα_val_d ▸ (M_in.α ⟨M.α d, h⟩).2
        refine ⟨h', fun hr => hnot ?_⟩
        have hstep : M_in.compRel ⟨M.α d, h⟩ ⟨d, h'⟩ := by
          have hsub : M_in.α ⟨M.α d, h⟩ = ⟨d, h'⟩ := Subtype.ext hα_val_d
          rw [← hsub]
          exact M_in.compRel_α ⟨M.α d, h⟩
        exact Relation.EqvGen.trans _ _ _ hstep hr
    have hBad_in : ∀ d : D, Bad d → M.faceOf d ∈ F_in := fun d ⟨h, hnot⟩ =>
      h.resolve_right fun ⟨k, hk⟩ => hnot (by
        have hsub : (⟨d, h⟩ : CutDart M c F_in) = ⟨c k, Or.inr ⟨k, rfl⟩⟩ := Subtype.ext hk
        rw [hsub]; exact hall_cyc k)
    have hBad_σ : ∀ d : D, Bad d ↔ Bad (M.σ d) := fun d => by
      constructor
      · intro hB_d
        have hdin : M.faceOf d ∈ F_in := hBad_in d hB_d
        rcases hB_d with ⟨h, hnot⟩
        have hσval : (M_in.σ ⟨d, h⟩).1 = M.σ d := hσ_in ⟨d, h⟩ hdin
        refine ⟨hσval ▸ (M_in.σ ⟨d, h⟩).2, fun hr => hnot ?_⟩
        have hsub : (⟨M.σ d, hσval ▸ (M_in.σ ⟨d, h⟩).2⟩ : CutDart M c F_in) = M_in.σ ⟨d, h⟩ :=
          Subtype.ext hσval.symm
        rw [hsub] at hr
        exact Relation.EqvGen.trans _ _ _ (M_in.compRel_σ ⟨d, h⟩) hr
      · intro hB_σ
        have hσ_in' : M.faceOf (M.σ d) ∈ F_in := hBad_in (M.σ d) hB_σ
        rcases hB_σ with ⟨h, hnot⟩
        have hnot1 : ∀ k : Fin L, M.σ d ≠ c k := fun k hk => (hA k).1 (hk ▸ hσ_in')
        have hnot2 : ∀ k : Fin L, M.α (M.σ d) ≠ c k := fun k hk => by
          let j : Fin L := nextIdx k
          have hσj : (M_in.σ ⟨c j, Or.inr ⟨j, rfl⟩⟩).1 = M.σ d := by
            rw [hσ_cyc j]
            have hpj : prevIdx j = k := by
              apply Fin.ext; dsimp only [prevIdx, nextIdx, j]
              have hk2 := k.2
              by_cases hlt : k.val + 1 < L
              · rw [Nat.mod_eq_of_lt hlt, show k.val + 1 + L - 1 = k.val + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hk2]
              · have hkL : k.val + 1 = L := by omega
                rw [hkL, Nat.mod_self, show 0 + L - 1 = k.val by omega, Nat.mod_eq_of_lt hk2]
            rw [hpj, ← hk, M.α_invol]
          apply hnot
          have hsub : (⟨M.σ d, h⟩ : CutDart M c F_in) = M_in.σ ⟨c j, Or.inr ⟨j, rfl⟩⟩ :=
            Subtype.ext hσj.symm
          rw [hsub]
          exact Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (M_in.compRel_σ ⟨c j, Or.inr ⟨j, rfl⟩⟩)) (hall_cyc j)
        have hd_in : M.faceOf d ∈ F_in := by
          rw [← M.faceOf_α_σ d]
          exact (hB (M.σ d) hnot1 hnot2).mp hσ_in'
        refine ⟨Or.inl hd_in, fun hr => hnot ?_⟩
        have hσval : (M_in.σ ⟨d, Or.inl hd_in⟩).1 = M.σ d := hσ_in ⟨d, Or.inl hd_in⟩ hd_in
        have hsub : (⟨M.σ d, h⟩ : CutDart M c F_in) = M_in.σ ⟨d, Or.inl hd_in⟩ :=
          Subtype.ext hσval.symm
        rw [hsub]
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (M_in.compRel_σ ⟨d, Or.inl hd_in⟩)) hr
    have hsub : Subsingleton M_in.Comp := ⟨fun c₁ c₂ => by
      obtain ⟨x₁, rfl⟩ := M_in.compOf_surjective c₁
      obtain ⟨x₂, rfl⟩ := M_in.compOf_surjective c₂
      have hall : ∀ x : CutDart M c F_in, M_in.compRel x d0 := fun x => by
        by_contra hnot
        have hBad_x : Bad x.1 := ⟨x.2, hnot⟩
        have hMrel : M.compRel x.1 d0.1 := by
          apply M.compOf_eq_iff.mp
          have hsubM : Subsingleton M.Comp :=
            Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
          exact hsubM.elim _ _
        have hBad_0 : Bad d0.1 := (CombMap.compRel_invariant hBad_σ hBad_α hMrel).mp hBad_x
        exact hBad_0.2 (Relation.EqvGen.refl d0)
      exact M_in.compOf_eq_iff.mpr
        (Relation.EqvGen.trans _ _ _ (hall x₁) (Relation.EqvGen.symm _ _ (hall x₂)))⟩
    let _ : Unique M_in.Comp := ⟨⟨M_in.compOf d0⟩, fun _ => hsub.elim _ _⟩
    exact Fintype.card_unique
  -- 6. Exact interior faces & face count `F_in.card + 1`.
  have hφ_pow_in : ∀ (x : CutDart M c F_in), M.faceOf x.1 ∈ F_in →
      ∀ t : ℕ, ((M_in.φ ^ t) x).1 = (M.φ ^ t) x.1 := by
    intro x hx t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hfin : M.faceOf ((M_in.φ ^ t) x).1 ∈ F_in := by
        rw [ih]
        have hfp : ∀ m : ℕ, M.faceOf ((M.φ ^ m) x.1) = M.faceOf x.1 := fun m => by
          induction m with
          | zero => rfl
          | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, M.faceOf_φ, ihm]
        rw [hfp t]; exact hx
      rw [hφ_in _ hfin, ih]
  have hf_in_eq_iff : ∀ x y : CutDart M c F_in, M.faceOf x.1 ∈ F_in → M.faceOf y.1 ∈ F_in →
      (M_in.faceOf x = M_in.faceOf y ↔ M.faceOf x.1 = M.faceOf y.1) := by
    intro x y hx hy
    constructor
    · intro hEq
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow M_in.φ x y).mp (orbitOf_eq_iff.mp hEq)
      exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M.φ x.1 y.1).mpr
        ⟨t, (hφ_pow_in x hx t).symm.trans (congrArg Subtype.val ht)⟩)
    · intro hEq
      obtain ⟨t, ht⟩ := (sameCycle_iff_exists_nat_pow M.φ x.1 y.1).mp (orbitOf_eq_iff.mp hEq)
      exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M_in.φ x y).mpr
        ⟨t, Subtype.ext ((hφ_pow_in x hx t).trans ht)⟩)
  have hf_inner : ∀ x : CutDart M c F_in, M_in.faceOf x ≠ f_out →
      M.faceOf x.1 ∈ F_in ∧ M_in.faceDeg (M_in.faceOf x) = M.faceDeg (M.faceOf x.1) := by
    intro x hne
    have hx : M.faceOf x.1 ∈ F_in := x.2.resolve_right fun h => hne ((hf_out_iff x).mpr h)
    refine ⟨hx, ?_⟩
    change (Finset.univ.filter fun y : CutDart M c F_in => M_in.faceOf y = M_in.faceOf x).card =
      (Finset.univ.filter fun d : D => M.faceOf d = M.faceOf x.1).card
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => ?_)
    · have hfy : M_in.faceOf y = M_in.faceOf x := (Finset.mem_filter.mp hy).2
      have hy_in : M.faceOf y.1 ∈ F_in := y.2.resolve_right fun h =>
        hne (hfy.symm.trans ((hf_out_iff y).mpr h))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_in_eq_iff y x hy_in hx).mp hfy⟩
    · have hfd : M.faceOf d = M.faceOf x.1 := (Finset.mem_filter.mp hd).2
      have hdin : M.faceOf d ∈ F_in := hfd.symm ▸ hx
      exact ⟨⟨d, Or.inl hdin⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_in_eq_iff ⟨d, Or.inl hdin⟩ x hdin hx).mpr hfd⟩,
        rfl⟩
  have hF_count : M_in.numFaces = F_in.card + 1 := by
    have hsplit : M_in.numFaces =
        (Finset.univ.filter fun f : M_in.Face => f ≠ f_out).card + 1 := by
      have h1 : (Finset.univ : Finset M_in.Face) =
          insert f_out (Finset.univ.filter fun f : M_in.Face => f ≠ f_out) := by
        ext f; by_cases hf : f = f_out <;> simp [hf]
      have hnot : f_out ∉ Finset.univ.filter fun f : M_in.Face => f ≠ f_out := by simp
      change (Finset.univ : Finset M_in.Face).card = _
      conv_lhs => rw [h1]
      rw [Finset.card_insert_of_notMem hnot]
    rw [hsplit]
    congr 1
    refine Finset.card_bij
      (fun f hf => M.faceOf (orbitOf_surjective M_in.φ f).choose.1)
      (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ hEq => ?_) (fun f hf => ?_)
    · have hne : f ≠ f_out := (Finset.mem_filter.mp hf).2
      have hch : M_in.faceOf (orbitOf_surjective M_in.φ f).choose = f :=
        (orbitOf_surjective M_in.φ f).choose_spec
      exact (hf_inner _ (hch.symm ▸ hne)).1
    · have hne₁ : f₁ ≠ f_out := (Finset.mem_filter.mp hf₁).2
      have hne₂ : f₂ ≠ f_out := (Finset.mem_filter.mp hf₂).2
      have hch₁ : M_in.faceOf (orbitOf_surjective M_in.φ f₁).choose = f₁ :=
        (orbitOf_surjective M_in.φ f₁).choose_spec
      have hch₂ : M_in.faceOf (orbitOf_surjective M_in.φ f₂).choose = f₂ :=
        (orbitOf_surjective M_in.φ f₂).choose_spec
      have hin₁ := (hf_inner _ (hch₁.symm ▸ hne₁)).1
      have hin₂ := (hf_inner _ (hch₂.symm ▸ hne₂)).1
      rw [← hch₁, ← hch₂]
      exact (hf_in_eq_iff _ _ hin₁ hin₂).mpr hEq
    · obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
      let x : CutDart M c F_in := ⟨d, Or.inl hf⟩
      have hne : M_in.faceOf x ≠ f_out := fun h => by
        obtain ⟨k, hk⟩ := (hf_out_iff x).mp h
        exact (hA k).1 (hk ▸ hf)
      refine ⟨M_in.faceOf x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
      have hch : M_in.faceOf (orbitOf_surjective M_in.φ (M_in.faceOf x)).choose = M_in.faceOf x :=
        (orbitOf_surjective M_in.φ (M_in.faceOf x)).choose_spec
      have hin := (hf_inner _ (hch.symm ▸ hne)).1
      exact (hf_in_eq_iff _ x hin hf).mp hch
  exact ⟨hα_val, hV_iff, hSimp, hC, hf_out_iff, hf_out_deg, hf_out_simple, hf_inner, hF_count⟩

end PlanarMapSurgery

/-! ## Section 4: Planar Near-Triangulation Inductive List Coloring & Planar 5-Choosability -/

section PlanarFiveChoosability

open DATG.Core.PlanarDuality
open DATG.Core.MapContraction
open DATG.Core.Discharging

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A planar near-triangulation `(M, f₀)`: a connected simple planar combinatorial map `M` with a
designated outer face `f₀` bounded by a simple cycle of length `≥ 3` such that every interior face
`f ≠ f₀` is a triangle (`faceDeg f = 3`). -/
structure IsNearTriangulation (M : CombMap D) (f₀ : M.Face) : Prop where
  planar : M.IsPlanarMap
  simple : M.IsSimpleMap
  connected : M.numComps = 1
  outerDeg_ge_three : 3 ≤ M.faceDeg f₀
  outer_simple : ∀ x y : D, M.faceOf x = f₀ → M.faceOf y = f₀ → M.vertOf x = M.vertOf y → x = y
  inner_tri : ∀ f : M.Face, f ≠ f₀ → M.faceDeg f = 3

/-- The set of outer-cycle vertices incident to the outer face `f₀`. -/
noncomputable def outerVerts (M : CombMap D) (f₀ : M.Face) : Finset M.Vertex :=
  Finset.univ.filter fun v => ∃ d : D, M.faceOf d = f₀ ∧ M.vertOf d = v

lemma mem_outerVerts {M : CombMap D} {f₀ : M.Face} {v : M.Vertex} :
    v ∈ outerVerts M f₀ ↔ ∃ d : D, M.faceOf d = f₀ ∧ M.vertOf d = v := by
  simp [outerVerts]

/-- On a near-triangulation, no outer dart has its opposite dart on the outer face `f₀`. -/
lemma IsNearTriangulation.outer_no_bridge {M : CombMap D} {f₀ : M.Face}
    (hNT : IsNearTriangulation M f₀) {d : D} (hd : M.faceOf d = f₀) :
    M.faceOf (M.α d) ≠ f₀ := by
  intro hα
  have hφd_f : M.faceOf (M.φ d) = f₀ := (M.faceOf_φ d).trans hd
  have hφd_eq : M.φ d = M.α d :=
    hNT.outer_simple (M.φ d) (M.α d) hφd_f hα (vertOf_φ M d)
  have hφα_f : M.faceOf (M.φ (M.α d)) = f₀ := (M.faceOf_φ (M.α d)).trans hα
  have hφα_eq : M.φ (M.α d) = d :=
    hNT.outer_simple (M.φ (M.α d)) d hφα_f hd (by rw [vertOf_φ M (M.α d), M.α_invol])
  have h2 : (M.φ ^ 2) d = d := by
    change M.φ (M.φ d) = d
    rw [hφd_eq, hφα_eq]
  have hbij := orbit_pow_bijection M.φ d
  have hdeg : 3 ≤ orbitSize M.φ (orbitOf M.φ d) := by
    change 3 ≤ M.faceDeg (M.faceOf d); rw [hd]; exact hNT.outerDeg_ge_three
  have hne : (⟨0, by omega⟩ : Fin (orbitSize M.φ (orbitOf M.φ d))) ≠ ⟨2, by omega⟩ := by
    intro hEq; have hv := congrArg Fin.val hEq; dsimp only at hv; omega
  exact hne (hbij.1 (by simpa using h2.symm))

/-- Every near-triangulation has at least `3` vertices (and `outerVerts.card = faceDeg f₀`). -/
lemma IsNearTriangulation.outerVerts_card {M : CombMap D} {f₀ : M.Face}
    (hNT : IsNearTriangulation M f₀) :
    (outerVerts M f₀).card = M.faceDeg f₀ := by
  change (outerVerts M f₀).card = (Finset.univ.filter fun d : D => M.faceOf d = f₀).card
  symm
  refine Finset.card_bij (fun d _ => M.vertOf d) (fun d hd => ?_)
    (fun d₁ hd₁ d₂ hd₂ hEq => ?_) (fun v hv => ?_)
  · exact mem_outerVerts.mpr ⟨d, (Finset.mem_filter.mp hd).2, rfl⟩
  · exact hNT.outer_simple d₁ d₂ (Finset.mem_filter.mp hd₁).2 (Finset.mem_filter.mp hd₂).2 hEq
  · obtain ⟨d, hdf, hdv⟩ := mem_outerVerts.mp hv
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdf⟩, hdv⟩

/-- Every connected simple planar triangulation is a near-triangulation with respect to ANY face. -/
theorem IsNearTriangulation.of_triangulation {M : CombMap D}
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) (hconn : M.numComps = 1)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (f₀ : M.Face) :
    IsNearTriangulation M f₀ where
  planar := hP
  simple := hS
  connected := hconn
  outerDeg_ge_three := by rw [htri f₀]
  outer_simple := by
    intro x y hx hy hveq
    have hφ3 : ∀ z : D, M.φ (M.φ (M.φ z)) = z := triangulation_phi_cubed M htri
    have horb := orbit_pow_bijection M.φ x
    have hsz : orbitSize M.φ (orbitOf M.φ x) = 3 := htri (M.faceOf x)
    obtain ⟨k, hk⟩ := (horb.2.2 y).mp (hy.trans hx.symm)
    have hklt : k.val < 3 := by omega
    rcases k with ⟨kv, hkv⟩
    dsimp only at hk hklt
    interval_cases kv
    · simpa using hk
    · exfalso
      simp only [pow_one] at hk
      rw [← hk, vertOf_φ M x] at hveq
      exact hS.1 x hveq
    · exfalso
      change M.φ (M.φ x) = y at hk
      have hαy : M.vertOf (M.α y) = M.vertOf x := by
        rw [← vertOf_φ M y, ← hk, hφ3 x]
      exact hS.1 y (hveq.symm.trans hαy.symm)
  inner_tri := fun f _ => htri f

/-- Helper: cyclic power of `M.φ` keeps `faceOf` invariant. -/
private lemma faceOf_φ_pow (M : CombMap D) (d : D) (t : ℕ) :
    M.faceOf ((M.φ ^ t) d) = M.faceOf d := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, M.faceOf_φ, ih]

/-- Helper: cyclic power of `M.σ` keeps `vertOf` invariant. -/
private lemma vertOf_σ_pow (M : CombMap D) (d : D) (t : ℕ) :
    M.vertOf ((M.σ ^ t) d) = M.vertOf d := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]

/-- Helper: in a near-triangulation, if `M.faceOf z ≠ f₀` then `M.φ (M.φ z) = M.α (M.σ z)`
and `M.vertOf (M.α (M.φ z)) = M.vertOf (M.α (M.σ z))`. -/
private lemma inner_tri_step {M : CombMap D} {f₀ : M.Face}
    (hNT : IsNearTriangulation M f₀) {z : D} (hz : M.faceOf z ≠ f₀) :
    M.φ (M.φ z) = M.α (M.σ z) ∧
    M.vertOf (M.α (M.φ z)) = M.vertOf (M.α (M.σ z)) := by
  have h3 : (M.φ ^ 3) z = z := by
    have hp := (orbit_pow_bijection M.φ z).2.1
    change (M.φ ^ M.faceDeg (M.faceOf z)) z = z at hp
    rw [hNT.inner_tri (M.faceOf z) hz] at hp
    exact hp
  have hφ2 : M.φ (M.φ z) = M.α (M.σ z) := by
    have h1 : M.φ (M.φ (M.φ z)) = z := by simpa [pow_succ', Equiv.Perm.mul_apply] using h3
    have h2 : M.φ⁻¹ (M.φ (M.φ (M.φ z))) = M.φ⁻¹ z := congrArg (fun a => M.φ⁻¹ a) h1
    rw [perm_inv_apply, M.φ_inv_apply] at h2
    exact h2
  refine ⟨hφ2, ?_⟩
  rw [← vertOf_φ M (M.φ z), hφ2]

/-- **Lemma 4A — Chord-Splitting Lemma on Near-Triangulations:**
If a near-triangulation `(M, f₀)` has a chord `e` (`M.vertOf e ∈ outerVerts M f₀`,
`M.vertOf (M.α e) ∈ outerVerts M f₀`, `M.faceOf e ≠ f₀`, `M.faceOf (M.α e) ≠ f₀`), then `M`
decomposes into two strictly smaller planar near-triangulations `(M₁, f₁)` and `(M₂, f₂)` sharing
only the chord endpoints `{x, y}`, with the predesignated outer dart `d₁` lying on the outer face
`f₁` of `M₁` and the chord lying on both outer faces `f₁` and `f₂`. -/
private theorem nearTriangulation_chord_split {D : Type u} [Fintype D] [DecidableEq D]
    (M : CombMap D) (f₀ : M.Face) (hNT : IsNearTriangulation M f₀)
    (d₁ : D) (hd₁ : M.faceOf d₁ = f₀)
    (e : D) (he_x : M.vertOf e ∈ outerVerts M f₀) (he_y : M.vertOf (M.α e) ∈ outerVerts M f₀)
    (he_f1 : M.faceOf e ≠ f₀) (he_f2 : M.faceOf (M.α e) ≠ f₀) :
    ∃ (D₁ : Type u) (_ : Fintype D₁) (_ : DecidableEq D₁) (M₁ : CombMap D₁) (f₁ : M₁.Face)
      (D₂ : Type u) (_ : Fintype D₂) (_ : DecidableEq D₂) (M₂ : CombMap D₂) (f₂ : M₂.Face)
      (ι₁ : M₁.Vertex → M.Vertex) (ι₂ : M₂.Vertex → M.Vertex)
      (d₁' : D₁) (e₂ : D₂),
      IsNearTriangulation M₁ f₁ ∧ IsNearTriangulation M₂ f₂ ∧
      M₁.numVertices < M.numVertices ∧ M₂.numVertices < M.numVertices ∧
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧
      M₁.faceOf d₁' = f₁ ∧ ι₁ (M₁.vertOf d₁') = M.vertOf d₁ ∧
      ι₁ (M₁.vertOf (M₁.α d₁')) = M.vertOf (M.α d₁) ∧
      M₂.faceOf e₂ = f₂ ∧
      (∃ x₁ y₁ : M₁.Vertex,
        M₁.toSimpleGraph.Adj x₁ y₁ ∧
        ι₁ x₁ = ι₂ (M₂.vertOf e₂) ∧ ι₁ y₁ = ι₂ (M₂.vertOf (M₂.α e₂))) ∧
      (∀ v : M.Vertex, (∃ v₁, ι₁ v₁ = v) ∨ (∃ v₂, ι₂ v₂ = v)) ∧
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v →
        (∃ u₁ v₁, ι₁ u₁ = u ∧ ι₁ v₁ = v ∧ M₁.toSimpleGraph.Adj u₁ v₁) ∨
        (∃ u₂ v₂, ι₂ u₂ = u ∧ ι₂ v₂ = v ∧ M₂.toSimpleGraph.Adj u₂ v₂)) ∧
      (∀ v₁ v₂, ι₁ v₁ = ι₂ v₂ →
        ι₂ v₂ = ι₂ (M₂.vertOf e₂) ∨ ι₂ v₂ = ι₂ (M₂.vertOf (M₂.α e₂))) ∧
      (∀ v₁ ∈ outerVerts M₁ f₁, ι₁ v₁ ∈ outerVerts M f₀) ∧
      (∀ v₁ ∉ outerVerts M₁ f₁, ι₁ v₁ ∉ outerVerts M f₀) ∧
      (∀ v₂ ∈ outerVerts M₂ f₂, ι₂ v₂ ∈ outerVerts M f₀) ∧
      (∀ v₂ ∈ outerVerts M₂ f₂,
        v₂ ≠ M₂.vertOf e₂ → v₂ ≠ M₂.vertOf (M₂.α e₂) →
        ι₂ v₂ ≠ M.vertOf d₁ ∧ ι₂ v₂ ≠ M.vertOf (M.α d₁)) ∧
      (∀ v₂ ∉ outerVerts M₂ f₂, ι₂ v₂ ∉ outerVerts M f₀) := by
  -- First build the symmetric split `(M_A, M_B)` along `e` directly; then order them so `d₁` lies on `M₁`!
  obtain ⟨dx, hdx_f, hdx_v⟩ := mem_outerVerts.mp he_x
  obtain ⟨dy, hdy_f, hdy_v⟩ := mem_outerVerts.mp he_y
  let m := M.faceDeg f₀
  have hm3 : 3 ≤ m := hNT.outerDeg_ge_three
  have hbij_y := orbit_pow_bijection M.φ dy
  have hsz_y : orbitSize M.φ (orbitOf M.φ dy) = m := by
    change M.faceDeg (M.faceOf dy) = m; rw [hdy_f]
  have hφ_pow_m : (M.φ ^ m) dy = dy := by
    have := hbij_y.2.1; rwa [hsz_y] at this
  have hφ_inj_m : Function.Injective (fun k : Fin m => (M.φ ^ k.val) dy) := fun i j hEq => by
    have h := hbij_y.1 (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hEq
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hφ_cov_f0 : ∀ d : D, M.faceOf d = f₀ → ∃ k : Fin m, (M.φ ^ k.val) dy = d := fun d hd => by
    obtain ⟨k, hk⟩ := (hbij_y.2.2 d).mp (hd.trans hdy_f.symm)
    exact ⟨⟨k.val, by omega⟩, hk⟩
  obtain ⟨pFin, hp_eq⟩ := hφ_cov_f0 dx hdx_f
  let p := pFin.val
  have hp_lt : p < m := pFin.isLt
  have hp_ne0 : p ≠ 0 := by
    intro h0
    have hdxy : dy = dx := by simpa [p, h0] using hp_eq
    exact hNT.simple.1 e (hdx_v.symm.trans ((congrArg M.vertOf hdxy.symm).trans hdy_v))
  have hp_ne1 : p ≠ 1 := by
    intro h1
    have hφy : M.φ dy = dx := by simpa [p, h1] using hp_eq
    have hv1 : M.vertOf dy = M.vertOf (M.α e) := hdy_v
    have hv2 : M.vertOf (M.α dy) = M.vertOf (M.α (M.α e)) := by
      rw [M.α_invol, ← vertOf_φ M dy, hφy]; exact hdx_v
    have hdeq : dy = M.α e := hNT.simple.2 dy (M.α e) hv1 hv2
    exact he_f2 (hdeq ▸ hdy_f)
  have hp_ne_m1 : p + 1 ≠ m := by
    intro hm1
    have hφx : M.φ dx = dy := by
      rw [← hp_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
      change (M.φ ^ (p + 1)) dy = dy
      rw [hm1, hφ_pow_m]
    have hv1 : M.vertOf dx = M.vertOf e := hdx_v
    have hv2 : M.vertOf (M.α dx) = M.vertOf (M.α e) := by
      rw [← vertOf_φ M dx, hφx]; exact hdy_v
    have hdeq : dx = e := hNT.simple.2 dx e hv1 hv2
    exact he_f1 (hdeq ▸ hdx_f)
  have hp2 : 2 ≤ p := by omega
  let q := m - p
  have hq2 : 2 ≤ q := by omega
  have hpq : p + q = m := by omega
  -- Define the two complementary simple cycles `cA : Fin (p + 1) → D` and `cB : Fin (q + 1) → D`.
  let cA : Fin (p + 1) → D := fun k => if k.val < p then (M.φ ^ k.val) dy else e
  let cB : Fin (q + 1) → D := fun k => if k.val < q then (M.φ ^ (p + k.val)) dy else M.α e
  have hcA_vert_f0 : ∀ k : Fin (p + 1), M.vertOf (cA k) = M.vertOf ((M.φ ^ k.val) dy) := fun k => by
    dsimp only [cA]
    split_ifs with hk
    · rfl
    · have hkp : k.val = p := by omega
      rw [hkp]
      change M.vertOf e = M.vertOf ((M.φ ^ p) dy)
      rw [hp_eq, hdx_v]
  have hcA_inj : Function.Injective (fun k : Fin (p + 1) => M.vertOf (cA k)) := by
    intro i j hEq
    dsimp only at hEq
    rw [hcA_vert_f0 i, hcA_vert_f0 j] at hEq
    have hfeq := hNT.outer_simple _ _ ((faceOf_φ_pow M dy i.val).trans hdy_f)
      ((faceOf_φ_pow M dy j.val).trans hdy_f) hEq
    have hfi : i.val < m := by omega
    have hfj : j.val < m := by omega
    have hfin := hφ_inj_m (a₁ := ⟨i.val, hfi⟩) (a₂ := ⟨j.val, hfj⟩) hfeq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    exact Fin.ext hval
  have hcA_step : ∀ k : Fin (p + 1),
      M.vertOf (M.α (cA k)) = M.vertOf (cA ⟨(k.val + 1) % (p + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    by_cases hk : k.val < p
    · have hmod : (k.val + 1) % (p + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hcA_vert_f0 ⟨(k.val + 1) % (p + 1), _⟩]
      dsimp only [cA]
      rw [ite_eq_left hk, hmod, pow_succ', Equiv.Perm.mul_apply, vertOf_φ]
    · have hkp : k.val = p := by omega
      have hmod : (k.val + 1) % (p + 1) = 0 := by rw [hkp, Nat.mod_self]
      rw [hcA_vert_f0 ⟨(k.val + 1) % (p + 1), _⟩]
      dsimp only [cA]
      rw [ite_eq_right hk, hmod]
      simpa using hdy_v.symm
  have hcA_no_opp : ∀ i j : Fin (p + 1), cA i ≠ M.α (cA j) := by
    intro i j hEq
    dsimp only [cA] at hEq
    split_ifs at hEq with hi hj
    · have h1 : M.faceOf ((M.φ ^ i.val) dy) = f₀ := (faceOf_φ_pow M dy i.val).trans hdy_f
      have h2 : M.faceOf ((M.φ ^ j.val) dy) = f₀ := (faceOf_φ_pow M dy j.val).trans hdy_f
      exact hNT.outer_no_bridge h2 (hEq ▸ h1)
    · exact he_f2 (hEq ▸ ((faceOf_φ_pow M dy i.val).trans hdy_f))
    · have h2 : M.faceOf ((M.φ ^ j.val) dy) = f₀ := (faceOf_φ_pow M dy j.val).trans hdy_f
      have h3 : M.α e = (M.φ ^ j.val) dy := by rw [hEq, M.α_invol]
      exact he_f2 (h3 ▸ h2)
    · exact M.α_ne e hEq.symm
  -- Apply algebraic Jordan separation `simple_dicycle_dual_dicut_separation` to `cA`!
  obtain ⟨U, hU_cyc, hU_wall, hU_vert, _⟩ :=
    simple_dicycle_dual_dicut_separation M hNT.connected hNT.planar (by omega : 1 ≤ p + 1)
      cA hcA_step hcA_inj hcA_no_opp
  have hf0_in_U : f₀ ∈ U := by
    have h0 := (hU_cyc ⟨0, by omega⟩).1
    have hc0 : cA ⟨0, by omega⟩ = dy := by simp [cA, show 0 < p by omega]
    rwa [hc0, hdy_f] at h0
  have he_in_U : M.faceOf e ∈ U := by
    have hp' := (hU_cyc ⟨p, by omega⟩).1
    have hcp : cA ⟨p, by omega⟩ = e := by simp [cA]
    rwa [hcp] at hp'
  have hαe_not_U : M.faceOf (M.α e) ∉ U := by
    have hp' := (hU_cyc ⟨p, by omega⟩).2
    have hcp : cA ⟨p, by omega⟩ = e := by simp [cA]
    rwa [hcp] at hp'
  -- Partition interior faces into `F_A := Uᶜ` and `F_B := U \ {f₀}`.
  let F_A : Finset M.Face := Finset.univ.filter fun f => f ∉ U
  let F_B : Finset M.Face := Finset.univ.filter fun f => f ∈ U ∧ f ≠ f₀
  have hF_sum : F_A.card + F_B.card + 1 = M.numFaces := by
    have hdisj1 : Disjoint F_A F_B := by
      rw [Finset.disjoint_left]; intro f hfA hfB
      exact (Finset.mem_filter.mp hfA).2 (Finset.mem_filter.mp hfB).2.1
    have hnot : f₀ ∉ F_A ∪ F_B := by simp [F_A, F_B, hf0_in_U]
    have hunion : insert f₀ (F_A ∪ F_B) = Finset.univ := by
      ext f
      simp only [Finset.mem_insert, Finset.mem_union, F_A, F_B, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases hf : f = f₀
      · exact Or.inl hf
      · by_cases hU : f ∈ U
        · exact Or.inr (Or.inr ⟨hU, hf⟩)
        · exact Or.inr (Or.inl hU)
    change F_A.card + F_B.card + 1 = (Finset.univ : Finset M.Face).card
    rw [← hunion, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj1]
  -- Verify `(A)` and `(B)` for `(cA, F_A)`!
  have hA_A : ∀ k : Fin (p + 1), M.faceOf (cA k) ∉ F_A ∧ M.faceOf (M.α (cA k)) ∈ F_A := fun k => by
    have hk := hU_cyc k
    simp [F_A, hk.1, hk.2]
  have hB_A : ∀ z : D, (∀ k : Fin (p + 1), z ≠ cA k) → (∀ k : Fin (p + 1), M.α z ≠ cA k) →
      (M.faceOf z ∈ F_A ↔ M.faceOf (M.α z) ∈ F_A) := fun z h1 h2 => by
    simp only [F_A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (hU_wall z h1 h2)
  -- Verify `hcB_step`, `hcB_inj`, `(A)`, `(B)` for `(cB, F_B)`!
  have hcB_vert_f0 : ∀ k : Fin (q + 1),
      M.vertOf (cB k) = M.vertOf ((M.φ ^ ((p + k.val) % m)) dy) := fun k => by
    dsimp only [cB]
    split_ifs with hk
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have hkq : k.val = q := by omega
      rw [hkq, show (p + q) % m = 0 by rw [hpq, Nat.mod_self]]
      simpa using hdy_v.symm
  have hcB_inj : Function.Injective (fun k : Fin (q + 1) => M.vertOf (cB k)) := by
    intro i j hEq
    dsimp only at hEq
    rw [hcB_vert_f0 i, hcB_vert_f0 j] at hEq
    have hfeq := hNT.outer_simple _ _ ((faceOf_φ_pow M dy _).trans hdy_f)
      ((faceOf_φ_pow M dy _).trans hdy_f) hEq
    have hfin := hφ_inj_m (a₁ := ⟨(p + i.val) % m, Nat.mod_lt _ (by omega)⟩)
      (a₂ := ⟨(p + j.val) % m, Nat.mod_lt _ (by omega)⟩) hfeq
    have hmod := congrArg Fin.val hfin
    dsimp only at hmod
    have hi := i.2; have hj := j.2
    by_cases hiq : i.val < q <;> by_cases hjq : j.val < q
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact Fin.ext (by omega)
    · have hj_eq : j.val = q := by omega
      rw [Nat.mod_eq_of_lt (by omega), hj_eq, hpq, Nat.mod_self] at hmod
      omega
    · have hi_eq : i.val = q := by omega
      rw [hi_eq, hpq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · exact Fin.ext (by omega)
  have hcB_step : ∀ k : Fin (q + 1),
      M.vertOf (M.α (cB k)) = M.vertOf (cB ⟨(k.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    by_cases hk : k.val < q
    · have hmod : (k.val + 1) % (q + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hcB_vert_f0 ⟨(k.val + 1) % (q + 1), _⟩]
      dsimp only [cB]
      rw [ite_eq_left hk, hmod, ← vertOf_φ M, ← Equiv.Perm.mul_apply, ← pow_succ']
      by_cases hlast : k.val + 1 < q
      · rw [Nat.mod_eq_of_lt (by omega), show p + (k.val + 1) = p + k.val + 1 by omega]
      · have hkq : p + (k.val + 1) = m := by omega
        rw [show p + k.val + 1 = m by omega, hkq, Nat.mod_self, hφ_pow_m]
        simp
    · have hkq : k.val = q := by omega
      have hmod : (k.val + 1) % (q + 1) = 0 := by rw [hkq, Nat.mod_self]
      rw [hcB_vert_f0 ⟨(k.val + 1) % (q + 1), _⟩]
      dsimp only [cB]
      rw [ite_eq_right hk, M.α_invol, hmod, add_zero, Nat.mod_eq_of_lt hp_lt]
      change M.vertOf e = M.vertOf ((M.φ ^ p) dy)
      rw [hp_eq, hdx_v]
  have hA_B : ∀ k : Fin (q + 1), M.faceOf (cB k) ∉ F_B ∧ M.faceOf (M.α (cB k)) ∈ F_B := by
    intro k
    dsimp only [cB]
    split_ifs with hk
    · have hf_eq : M.faceOf ((M.φ ^ (p + k.val)) dy) = f₀ := (faceOf_φ_pow M dy _).trans hdy_f
      refine ⟨by simp [F_B, hf_eq], ?_⟩
      have hnot1 : ∀ j : Fin (p + 1), (M.φ ^ (p + k.val)) dy ≠ cA j := fun j hj => by
        dsimp only [cA] at hj
        split_ifs at hj with hjlt
        · have hfin := hφ_inj_m (a₁ := ⟨p + k.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hj
          have := congrArg Fin.val hfin; dsimp only at this; omega
        · exact he_f1 (hj ▸ hf_eq)
      have hnot2 : ∀ j : Fin (p + 1), M.α ((M.φ ^ (p + k.val)) dy) ≠ cA j := fun j hj => by
        dsimp only [cA] at hj
        split_ifs at hj with hjlt
        · exact hNT.outer_no_bridge hf_eq (hj.symm ▸ ((faceOf_φ_pow M dy j.val).trans hdy_f))
        · have h1 := congrArg M.α hj
          rw [M.α_invol] at h1
          exact he_f2 (h1 ▸ hf_eq)
      have hinU : M.faceOf (M.α ((M.φ ^ (p + k.val)) dy)) ∈ U :=
        (hU_wall _ hnot1 hnot2).mp (hf_eq ▸ hf0_in_U)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinU, hNT.outer_no_bridge hf_eq⟩
    · simp only [F_B, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol]
      exact ⟨fun h => hαe_not_U h.1, he_in_U, he_f1⟩
  have hB_B : ∀ z : D, (∀ k : Fin (q + 1), z ≠ cB k) → (∀ k : Fin (q + 1), M.α z ≠ cB k) →
      (M.faceOf z ∈ F_B ↔ M.faceOf (M.α z) ∈ F_B) := by
    intro z h1 h2
    have hnot_f0_B : ∀ d : D, M.faceOf d = f₀ → (∃ j : Fin (p + 1), d = cA j) ∨ (∃ k : Fin (q + 1), d = cB k) := by
      intro d hd
      obtain ⟨r, hr⟩ := hφ_cov_f0 d hd
      by_cases hrp : r.val < p
      · left; exact ⟨⟨r.val, by omega⟩, by simp [cA, hrp, hr]⟩
      · right; refine ⟨⟨r.val - p, by omega⟩, ?_⟩
        have hlt : r.val - p < q := by omega
        simp only [cB, hlt, ↓reduceIte, show p + (r.val - p) = r.val by omega, hr]
    by_cases hzA : ∃ j : Fin (p + 1), z = cA j
    · rcases hzA with ⟨j, rfl⟩
      have hjlt : j.val < p := by
        by_contra hge
        have hjp : j.val = p := by omega
        have hαeq : M.α (cA j) = cB ⟨q, by omega⟩ := by simp [cA, cB, hjp]
        exact h2 ⟨q, by omega⟩ hαeq
      have hf1 : M.faceOf (cA j) = f₀ := by simp [cA, hjlt, faceOf_φ_pow, hdy_f]
      have hf2 : M.faceOf (M.α (cA j)) ∉ U := (hU_cyc j).2
      simp [F_B, hf1, hf2]
    · by_cases hαzA : ∃ j : Fin (p + 1), M.α z = cA j
      · rcases hαzA with ⟨j, hj⟩
        have hjlt : j.val < p := by
          by_contra hge
          have hjp : j.val = p := by omega
          have hzeq : z = cB ⟨q, by omega⟩ := by
            have := congrArg M.α hj
            simpa [cA, cB, hjp, M.α_invol] using this
          exact h1 ⟨q, by omega⟩ hzeq
        have hf2 : M.faceOf (M.α z) = f₀ := by rw [hj]; simp [cA, hjlt, faceOf_φ_pow, hdy_f]
        have hf1 : M.faceOf z ∉ U := by
          have := (hU_cyc j).2
          rw [← hj, M.α_invol] at this; exact this
        simp [F_B, hf1, hf2]
      · push Not at hzA hαzA
        have hzf0 : M.faceOf z ≠ f₀ := fun h =>
          (hnot_f0_B z h).elim (fun ⟨j, hj⟩ => hzA j hj) (fun ⟨k, hk⟩ => h1 k hk)
        have hαzf0 : M.faceOf (M.α z) ≠ f₀ := fun h =>
          (hnot_f0_B (M.α z) h).elim (fun ⟨j, hj⟩ => hαzA j hj) (fun ⟨k, hk⟩ => h2 k hk)
        simp only [F_B, Finset.mem_filter, Finset.mem_univ, true_and, hzf0, hαzf0,
          ne_eq, not_false_eq_true, and_true]
        exact hU_wall z hzA hαzA
  -- Construct `M_A` and `M_B` via `cutSubmap`!
  let M_A := cutSubmap M (by omega : 1 ≤ p + 1) cA hcA_inj F_A hA_A hB_A
  let M_B := cutSubmap M (by omega : 1 ≤ q + 1) cB hcB_inj F_B hA_B hB_B
  have hPA := cutSubmap_props M hNT.connected (by omega : 1 ≤ p + 1) cA hcA_step hcA_inj F_A hA_A hB_A
  have hPB := cutSubmap_props M hNT.connected (by omega : 1 ≤ q + 1) cB hcB_step hcB_inj F_B hA_B hB_B
  dsimp only at hPA hPB
  let f_A : M_A.Face := M_A.faceOf ⟨cA ⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
  let f_B : M_B.Face := M_B.faceOf ⟨cB ⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
  -- Define injective vertex embeddings `ιA : M_A.Vertex → M.Vertex`, `ιB : M_B.Vertex → M.Vertex`.
  let ιA : M_A.Vertex → M.Vertex :=
    Quotient.lift (fun x => M.vertOf x.1) fun x y h => (hPA.2.1 x y).mp (orbitOf_eq_iff.mpr h)
  let ιB : M_B.Vertex → M.Vertex :=
    Quotient.lift (fun x => M.vertOf x.1) fun x y h => (hPB.2.1 x y).mp (orbitOf_eq_iff.mpr h)
  have hιA_inj : Function.Injective ιA := fun u v h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective M_A.σ u
    obtain ⟨y, rfl⟩ := orbitOf_surjective M_A.σ v
    exact (hPA.2.1 x y).mpr h
  have hιB_inj : Function.Injective ιB := fun u v h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective M_B.σ u
    obtain ⟨y, rfl⟩ := orbitOf_surjective M_B.σ v
    exact (hPB.2.1 x y).mpr h
  -- Exact dart partition: every dart belongs to `M_A` or `M_B`, and BOTH iff `d ∈ {e, M.α e}`!
  have hmem_dart_or : ∀ d : D,
      (M.faceOf d ∈ F_A ∨ ∃ k : Fin (p + 1), d = cA k) ∨
      (M.faceOf d ∈ F_B ∨ ∃ k : Fin (q + 1), d = cB k) := by
    intro d
    by_cases hU : M.faceOf d ∈ U
    · by_cases hf0 : M.faceOf d = f₀
      · obtain ⟨r, hr⟩ := hφ_cov_f0 d hf0
        by_cases hrp : r.val < p
        · exact Or.inl (Or.inr ⟨⟨r.val, by omega⟩, by simp [cA, hrp, hr]⟩)
        · exact Or.inr (Or.inr ⟨⟨r.val - p, by omega⟩, by
            have hlt : r.val - p < q := by omega
            simp only [cB, hlt, ↓reduceIte, show p + (r.val - p) = r.val by omega, hr]⟩)
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, hf0⟩))
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩))
  have hmem_dart_both : ∀ d : D,
      (M.faceOf d ∈ F_A ∨ ∃ k : Fin (p + 1), d = cA k) →
      (M.faceOf d ∈ F_B ∨ ∃ k : Fin (q + 1), d = cB k) →
      d = e ∨ d = M.α e := by
    intro d h1 h2
    rcases h1 with hFA | ⟨j, rfl⟩ <;> rcases h2 with hFB | ⟨k, hk⟩
    · exact ((Finset.mem_filter.mp hFA).2 (Finset.mem_filter.mp hFB).2.1).elim
    · dsimp only [cB] at hk
      split_ifs at hk with hklt
      · have hf : M.faceOf d = f₀ := hk ▸ ((faceOf_φ_pow M dy _).trans hdy_f)
        exact ((Finset.mem_filter.mp hFA).2 (hf ▸ hf0_in_U)).elim
      · exact Or.inr hk
    · dsimp only [cA] at hFB ⊢
      split_ifs at hFB ⊢ with hjlt
      · have hf : M.faceOf ((M.φ ^ j.val) dy) = f₀ := (faceOf_φ_pow M dy _).trans hdy_f
        exact ((Finset.mem_filter.mp hFB).2.2 hf).elim
      · exact Or.inl rfl
    · dsimp only [cA, cB] at hk ⊢
      split_ifs at hk ⊢ with hjlt hklt
      · have hfin := hφ_inj_m (a₁ := ⟨j.val, by omega⟩) (a₂ := ⟨p + k.val, by omega⟩) hk
        have := congrArg Fin.val hfin; dsimp only at this; omega
      · exact Or.inr hk
      · exact Or.inl rfl
      · exact Or.inl rfl
  -- Exact vertex intersection: `ιA u = ιB v → ιA u ∈ {M.vertOf e, M.vertOf (M.α e)}`!
  have hV_inter : ∀ (u : M_A.Vertex) (v : M_B.Vertex),
      ιA u = ιB v → ιA u = M.vertOf e ∨ ιA u = M.vertOf (M.α e) := by
    intro u v hEq
    obtain ⟨x, rfl⟩ := orbitOf_surjective M_A.σ u
    obtain ⟨y, rfl⟩ := orbitOf_surjective M_B.σ v
    change M.vertOf x.1 = M.vertOf y.1 at hEq
    change M.vertOf x.1 = M.vertOf e ∨ M.vertOf x.1 = M.vertOf (M.α e)
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne_e, hne_αe⟩
    by_cases hon : ∃ k : Fin (p + 1), M.vertOf (cA k) = M.vertOf x.1
    · obtain ⟨k, hk⟩ := hon
      have hk_pos : 0 < k.val := by
        by_contra h0
        have hk0 : k.val = 0 := by omega
        have hc0 : cA k = dy := by simp [cA, hk0, show 0 < p by omega]
        exact hne_αe (hk.symm.trans (hc0 ▸ hdy_v))
      have hk_lt : k.val < p := by
        by_contra hge
        have hkp : k.val = p := by omega
        have hcp : cA k = e := by simp [cA, hkp]
        exact hne_e (hk.symm.trans (hcp ▸ rfl))
      -- Both `cA (k - 1)` and `cA k` lie on `f₀`, so `M.σ (cA k) = M.α (cA (k - 1))`!
      let kp : Fin (p + 1) := ⟨k.val - 1, by omega⟩
      have hφ_kp : M.φ (cA kp) = cA k := by
        simp only [cA, kp, show k.val - 1 < p by omega, hk_lt, ↓reduceIte]
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show k.val - 1 + 1 = k.val by omega]
      have hσ_ck : M.σ (cA k) = M.α (cA kp) := by
        have h1 := congrArg M.σ hφ_kp
        rw [CombMap.φ_apply, perm_apply_inv] at h1
        exact h1.symm
      -- Show `M.faceOf y.1 ∈ F_B` (since `y.1` cannot lie on `cB`!)
      have hy_FB : M.faceOf y.1 ∈ F_B := y.2.resolve_right fun ⟨j, hj⟩ => by
        have hvB := hcB_vert_f0 j
        rw [← hj, ← hEq, ← hk, hcA_vert_f0 k] at hvB
        have hfeq := hNT.outer_simple _ _ ((faceOf_φ_pow M dy k.val).trans hdy_f)
          ((faceOf_φ_pow M dy _).trans hdy_f) hvB
        have hfin := hφ_inj_m (a₁ := ⟨k.val, by omega⟩)
          (a₂ := ⟨(p + j.val) % m, Nat.mod_lt _ (by omega)⟩) hfeq
        have hmod := congrArg Fin.val hfin; dsimp only at hmod
        have hj2 := j.2
        by_cases hjq : j.val < q
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · have hj_eq : j.val = q := by omega
          rw [hj_eq, hpq, Nat.mod_self] at hmod; omega
      have hy_ne_ck : y.1 ≠ cA k := fun h =>
        (Finset.mem_filter.mp hy_FB).2.2 (h ▸ (by simp [cA, hk_lt, faceOf_φ_pow, hdy_f]))
      -- Follow `M.σ` from `cA k` to `y.1`: step 1 leaves `U` and every subsequent step stays `∉ U`!
      obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ (cA k) y.1).mp
        (orbitOf_eq_iff.mp (hk.trans hEq))
      have hex_n : ∃ n : ℕ, (M.σ ^ n) (cA k) = y.1 := ⟨n, hn⟩
      let n₀ := Nat.find hex_n
      have hn₀_eq : (M.σ ^ n₀) (cA k) = y.1 := Nat.find_spec hex_n
      have hn₀_pos : 0 < n₀ := by
        by_contra h0
        have : n₀ = 0 := by omega
        rw [this] at hn₀_eq
        exact hy_ne_ck hn₀_eq.symm
      have hn₀_min : ∀ t, 0 < t → t < n₀ → (M.σ ^ t) (cA k) ≠ cA k := by
        intro t ht htn hcyc
        have hsub : (M.σ ^ (n₀ - t)) (cA k) = y.1 := by
          have h1 : (M.σ ^ (n₀ - t)) ((M.σ ^ t) (cA k)) = (M.σ ^ n₀) (cA k) := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt htn)]
          rw [hcyc] at h1
          exact h1.trans hn₀_eq
        exact Nat.find_min hex_n (by omega : n₀ - t < n₀) hsub
      have hnotU : ∀ t, 1 ≤ t → t ≤ n₀ → M.faceOf ((M.σ ^ t) (cA k)) ∉ U := by
        intro t
        induction t with
        | zero => intro h1 _; omega
        | succ t iht =>
          intro _ hle
          by_cases ht0 : t = 0
          · subst ht0
            rw [show (0 + 1 : ℕ) = 1 from rfl, pow_one, hσ_ck]
            exact (hU_cyc kp).2
          · have hprev : M.faceOf ((M.σ ^ t) (cA k)) ∉ U := iht (by omega) (by omega)
            let u := (M.σ ^ t) (cA k)
            have hα_notU : M.faceOf (M.α (M.σ u)) ∉ U := by rw [M.faceOf_α_σ]; exact hprev
            have hnot1 : ∀ j : Fin (p + 1), M.σ u ≠ cA j := fun j hj => by
              have hvu : M.vertOf (M.σ u) = M.vertOf (cA k) := by
                rw [M.vertOf_σ]; exact vertOf_σ_pow M (cA k) t
              have hjk : j = k := hcA_inj ((congrArg M.vertOf hj).symm.trans hvu)
              rw [hjk] at hj
              have hstep_eq : (M.σ ^ (t + 1)) (cA k) = cA k := by
                rw [pow_succ', Equiv.Perm.mul_apply]; exact hj
              by_cases ht1 : t + 1 = n₀
              · rw [ht1] at hstep_eq
                exact hy_ne_ck (hn₀_eq.symm.trans hstep_eq)
              · exact hn₀_min (t + 1) (by omega) (by omega) hstep_eq
            have hnot2 : ∀ j : Fin (p + 1), M.α (M.σ u) ≠ cA j := fun j hj =>
              hα_notU (hj ▸ (hU_cyc j).1)
            rw [pow_succ', Equiv.Perm.mul_apply]
            intro hinU
            exact hα_notU ((hU_wall (M.σ u) hnot1 hnot2).mp hinU)
      have hy_notU : M.faceOf y.1 ∉ U := hn₀_eq ▸ hnotU n₀ hn₀_pos le_rfl
      exact hy_notU (Finset.mem_filter.mp hy_FB).2.1
    · push Not at hon
      have hx_FA : M.faceOf x.1 ∈ F_A := x.2.resolve_right fun ⟨k, hk⟩ => hon k (hk ▸ rfl)
      have hx_notU : M.faceOf x.1 ∉ U := (Finset.mem_filter.mp hx_FA).2
      have hy_notU : M.faceOf y.1 ∉ U := by
        have hiff := hU_vert x.1 y.1 hEq (fun k h => hon k h.symm)
        exact fun h => hx_notU (hiff.mpr h)
      rcases y.2 with hFB | ⟨j, hj⟩
      · exact hy_notU (Finset.mem_filter.mp hFB).2.1
      · dsimp only [cB] at hj
        split_ifs at hj with hjlt
        · exact hy_notU (hj ▸ (faceOf_φ_pow M dy _).trans hdy_f ▸ hf0_in_U)
        · exact hne_αe (hEq.trans (hj ▸ rfl))
  -- Compute exact `V`, `E`, `F` sums to deduce `M_A.IsPlanarMap` and `M_B.IsPlanarMap`!
  let SA : Finset M.Vertex := Finset.univ.image ιA
  let SB : Finset M.Vertex := Finset.univ.image ιB
  have hSA_card : SA.card = M_A.numVertices := Finset.card_image_of_injective _ hιA_inj
  have hSB_card : SB.card = M_B.numVertices := Finset.card_image_of_injective _ hιB_inj
  have hS_union : SA ∪ SB = Finset.univ := by
    ext v
    simp only [SA, SB, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
    rcases hmem_dart_or d with hA | hB
    · exact Or.inl ⟨M_A.vertOf ⟨d, hA⟩, rfl⟩
    · exact Or.inr ⟨M_B.vertOf ⟨d, hB⟩, rfl⟩
  have hS_inter : SA ∩ SB = {M.vertOf e, M.vertOf (M.α e)} := by
    ext v
    simp only [SA, SB, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨w, hw⟩⟩
      exact hV_inter u w hw.symm
    · rintro (rfl | rfl)
      · refine ⟨⟨M_A.vertOf ⟨e, Or.inr ⟨⟨p, by omega⟩, by simp [cA]⟩⟩, rfl⟩,
          ⟨M_B.vertOf ⟨e, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_in_U, he_f1⟩)⟩, rfl⟩⟩
      · refine ⟨⟨M_A.vertOf ⟨M.α e, Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαe_not_U⟩)⟩, rfl⟩,
          ⟨M_B.vertOf ⟨M.α e, Or.inr ⟨⟨q, by omega⟩, by simp [cB]⟩⟩, rfl⟩⟩
  have hV_sum : M_A.numVertices + M_B.numVertices = M.numVertices + 2 := by
    have h1 := Finset.card_union_add_card_inter SA SB
    rw [hS_union, hS_inter, hSA_card, hSB_card, Finset.card_pair (hNT.simple.1 e)] at h1
    change M.numVertices + 2 = M_A.numVertices + M_B.numVertices at h1
    omega
  have hE_sum : M_A.numEdges + M_B.numEdges = M.numEdges + 1 := by
    let DA : Finset D := Finset.univ.filter fun d => M.faceOf d ∈ F_A ∨ ∃ k : Fin (p + 1), d = cA k
    let DB : Finset D := Finset.univ.filter fun d => M.faceOf d ∈ F_B ∨ ∃ k : Fin (q + 1), d = cB k
    have hDA_u : DA ∪ DB = Finset.univ := by
      ext d; simp only [DA, DB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hmem_dart_or d
    have hDA_i : DA ∩ DB = {e, M.α e} := by
      ext d
      simp only [DA, DB, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact hmem_dart_both d h1 h2
      · rintro (rfl | rfl)
        · exact ⟨Or.inr ⟨⟨p, by omega⟩, by simp [cA]⟩,
            Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_in_U, he_f1⟩)⟩
        · exact ⟨Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαe_not_U⟩),
            Or.inr ⟨⟨q, by omega⟩, by simp [cB]⟩⟩
    have hDsum : Fintype.card (CutDart M cA F_A) + Fintype.card (CutDart M cB F_B) =
        Fintype.card D + 2 := by
      have h1 := Finset.card_union_add_card_inter DA DB
      rw [hDA_u, hDA_i, Finset.card_pair (M.α_ne e).symm] at h1
      have hcA : Fintype.card (CutDart M cA F_A) = DA.card := Fintype.card_subtype _
      have hcB : Fintype.card (CutDart M cB F_B) = DB.card := Fintype.card_subtype _
      rw [hcA, hcB]; change DA.card + DB.card = (Finset.univ : Finset D).card + 2; omega
    have h1 := M_A.two_mul_numEdges_eq_card
    have h2 := M_B.two_mul_numEdges_eq_card
    have h3 := M.two_mul_numEdges_eq_card
    omega
  have hF_sum' : M_A.numFaces + M_B.numFaces = M.numFaces + 1 := by
    have h1 : M_A.numFaces = F_A.card + 1 := hPA.2.2.2.2.2.2.2.2
    have h2 : M_B.numFaces = F_B.card + 1 := hPB.2.2.2.2.2.2.2.2
    omega
  have hχ_sum : M_A.eulerChar + M_B.eulerChar = 4 := by
    have hχM : M.eulerChar = 2 := by
      have hP_eq : M.eulerChar = 2 * (M.numComps : ℤ) := hNT.planar
      rw [hNT.connected] at hP_eq; omega
    unfold CombMap.eulerChar at hχM ⊢
    omega
  have hχA_le : M_A.eulerChar ≤ 2 := by
    have := M_A.eulerChar_le_two_comps; rw [hPA.2.2.2.1] at this; omega
  have hχB_le : M_B.eulerChar ≤ 2 := by
    have := M_B.eulerChar_le_two_comps; rw [hPB.2.2.2.1] at this; omega
  have hPA_planar : M_A.IsPlanarMap := by
    unfold CombMap.IsPlanarMap; rw [hPA.2.2.2.1]; omega
  have hPB_planar : M_B.IsPlanarMap := by
    unfold CombMap.IsPlanarMap; rw [hPB.2.2.2.1]; omega
  have hNTA : IsNearTriangulation M_A f_A :=
    { planar := hPA_planar
      simple := hPA.2.2.1 hNT.simple
      connected := hPA.2.2.2.1
      outerDeg_ge_three := by rw [hPA.2.2.2.2.2.1]; omega
      outer_simple := hPA.2.2.2.2.2.2.1
      inner_tri := fun f hf => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M_A.φ f
        have h := hPA.2.2.2.2.2.2.2.1 x hf
        change M_A.faceDeg (M_A.faceOf x) = 3
        rw [h.2]
        have hf0_ne : M.faceOf x.1 ≠ f₀ := fun heq => (Finset.mem_filter.mp h.1).2 (heq ▸ hf0_in_U)
        exact hNT.inner_tri (M.faceOf x.1) hf0_ne }
  have hNTB : IsNearTriangulation M_B f_B :=
    { planar := hPB_planar
      simple := hPB.2.2.1 hNT.simple
      connected := hPB.2.2.2.1
      outerDeg_ge_three := by rw [hPB.2.2.2.2.2.1]; omega
      outer_simple := hPB.2.2.2.2.2.2.1
      inner_tri := fun f hf => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M_B.φ f
        have h := hPB.2.2.2.2.2.2.2.1 x hf
        change M_B.faceDeg (M_B.faceOf x) = 3
        rw [h.2]
        exact hNT.inner_tri (M.faceOf x.1) (Finset.mem_filter.mp h.1).2.2 }
  -- Strict vertex drop: `M.vertOf (M.φ dy) ∈ SA \ SB` and `M.vertOf (M.φ dx) ∈ SB \ SA`!
  have hVA_lt : M_A.numVertices < M.numVertices := by
    have hmemB : M.vertOf ((M.φ ^ (p + 1)) dy) ∈ SB := by
      refine Finset.mem_image.mpr ⟨M_B.vertOf ⟨cB ⟨1, by omega⟩, Or.inr ⟨⟨1, by omega⟩, rfl⟩⟩,
        Finset.mem_univ _, ?_⟩
      change M.vertOf (cB ⟨1, by omega⟩) = M.vertOf ((M.φ ^ (p + 1)) dy)
      simp [cB, show 1 < q by omega]
    have hnotA : M.vertOf ((M.φ ^ (p + 1)) dy) ∉ SA := by
      intro hmemA
      have hin := Finset.mem_inter.mpr ⟨hmemA, hmemB⟩
      rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with h1 | h2
      · have hEq := hNT.outer_simple _ _ ((faceOf_φ_pow M dy (p + 1)).trans hdy_f) hdx_f (h1.trans hdx_v.symm)
        have hfin := hφ_inj_m (a₁ := ⟨p + 1, by omega⟩) (a₂ := ⟨p, hp_lt⟩) (hEq.trans hp_eq.symm)
        have := congrArg Fin.val hfin; dsimp only at this; omega
      · have hEq := hNT.outer_simple _ _ ((faceOf_φ_pow M dy (p + 1)).trans hdy_f) hdy_f (h2.trans hdy_v.symm)
        have hfin := hφ_inj_m (a₁ := ⟨p + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) hEq
        have := congrArg Fin.val hfin; dsimp only at this; omega
    rw [← hSA_card]
    exact Finset.card_lt_card ⟨Finset.subset_univ SA, fun h => hnotA (h (Finset.mem_univ _))⟩
  have hVB_lt : M_B.numVertices < M.numVertices := by
    have hmemA : M.vertOf (M.φ dy) ∈ SA := by
      refine Finset.mem_image.mpr ⟨M_A.vertOf ⟨cA ⟨1, by omega⟩, Or.inr ⟨⟨1, by omega⟩, rfl⟩⟩,
        Finset.mem_univ _, ?_⟩
      change M.vertOf (cA ⟨1, by omega⟩) = M.vertOf (M.φ dy)
      simp [cA, show 1 < p by omega]
    have hnotB : M.vertOf (M.φ dy) ∉ SB := by
      intro hmemB
      have hin := Finset.mem_inter.mpr ⟨hmemA, hmemB⟩
      rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with h1 | h2
      · have hEq := hNT.outer_simple _ _ ((faceOf_φ_pow M dy 1).trans hdy_f) hdx_f (h1.trans hdx_v.symm)
        have hfin := hφ_inj_m (a₁ := ⟨1, by omega⟩) (a₂ := ⟨p, hp_lt⟩) (by simpa using hEq.trans hp_eq.symm)
        have := congrArg Fin.val hfin; dsimp only at this; omega
      · have hEq := hNT.outer_simple _ _ ((faceOf_φ_pow M dy 1).trans hdy_f) hdy_f (h2.trans hdy_v.symm)
        have hfin := hφ_inj_m (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using hEq)
        have := congrArg Fin.val hfin; dsimp only at this; omega
    rw [← hSB_card]
    exact Finset.card_lt_card ⟨Finset.subset_univ SB, fun h => hnotB (h (Finset.mem_univ _))⟩
  -- Outer-vertex characterization for `M_A` and `M_B`.
  have houterA_in : ∀ v₁ ∈ outerVerts M_A f_A, ιA v₁ ∈ outerVerts M f₀ := by
    intro v₁ hv₁
    obtain ⟨x, hxf, hxv⟩ := mem_outerVerts.mp hv₁
    obtain ⟨k, hk⟩ := (hPA.2.2.2.2.1 x).mp hxf
    rw [← hxv]
    change M.vertOf x.1 ∈ outerVerts M f₀
    rw [hk, hcA_vert_f0 k]
    exact mem_outerVerts.mpr ⟨(M.φ ^ k.val) dy, (faceOf_φ_pow M dy _).trans hdy_f, rfl⟩
  have houterA_out : ∀ v₁ ∉ outerVerts M_A f_A, ιA v₁ ∉ outerVerts M f₀ := by
    intro v₁ hv₁ hmem
    obtain ⟨d, hdf, hdv⟩ := mem_outerVerts.mp hmem
    obtain ⟨r, hr⟩ := hφ_cov_f0 d hdf
    by_cases hrp : r.val ≤ p
    · apply hv₁
      let x : CutDart M cA F_A := ⟨cA ⟨r.val, by omega⟩, Or.inr ⟨⟨r.val, by omega⟩, rfl⟩⟩
      refine mem_outerVerts.mpr ⟨x, (hPA.2.2.2.2.1 x).mpr ⟨⟨r.val, by omega⟩, rfl⟩, ?_⟩
      apply hιA_inj
      change M.vertOf (cA ⟨r.val, by omega⟩) = ιA v₁
      rw [hcA_vert_f0 ⟨r.val, by omega⟩, hr, hdv]
    · have hmemB : ιA v₁ ∈ SB := by
        refine Finset.mem_image.mpr
          ⟨M_B.vertOf ⟨cB ⟨r.val - p, by omega⟩, Or.inr ⟨⟨r.val - p, by omega⟩, rfl⟩⟩,
            Finset.mem_univ _, ?_⟩
        change M.vertOf (cB ⟨r.val - p, by omega⟩) = ιA v₁
        rw [hcB_vert_f0 ⟨r.val - p, by omega⟩,
          show (p + (r.val - p)) % m = r.val by
            rw [show p + (r.val - p) = r.val by omega, Nat.mod_eq_of_lt r.isLt],
          hr, hdv]
      have hmemA : ιA v₁ ∈ SA := Finset.mem_image_of_mem _ (Finset.mem_univ v₁)
      have hin := Finset.mem_inter.mpr ⟨hmemA, hmemB⟩
      rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
      apply hv₁
      rcases hin with h1 | h2
      · let x : CutDart M cA F_A := ⟨cA ⟨p, by omega⟩, Or.inr ⟨⟨p, by omega⟩, rfl⟩⟩
        refine mem_outerVerts.mpr ⟨x, (hPA.2.2.2.2.1 x).mpr ⟨⟨p, by omega⟩, rfl⟩, hιA_inj ?_⟩
        change M.vertOf (cA ⟨p, by omega⟩) = ιA v₁
        rw [h1]; simp [cA]
      · let x : CutDart M cA F_A := ⟨cA ⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
        refine mem_outerVerts.mpr ⟨x, (hPA.2.2.2.2.1 x).mpr ⟨⟨0, by omega⟩, rfl⟩, hιA_inj ?_⟩
        change M.vertOf (cA ⟨0, by omega⟩) = ιA v₁
        rw [h2]; simp [cA, show 0 < p by omega, hdy_v]
  have houterB_in : ∀ v₂ ∈ outerVerts M_B f_B, ιB v₂ ∈ outerVerts M f₀ := by
    intro v₂ hv₂
    obtain ⟨x, hxf, hxv⟩ := mem_outerVerts.mp hv₂
    obtain ⟨k, hk⟩ := (hPB.2.2.2.2.1 x).mp hxf
    rw [← hxv]
    change M.vertOf x.1 ∈ outerVerts M f₀
    rw [hk, hcB_vert_f0 k]
    exact mem_outerVerts.mpr ⟨(M.φ ^ ((p + k.val) % m)) dy, (faceOf_φ_pow M dy _).trans hdy_f, rfl⟩
  have houterB_out : ∀ v₂ ∉ outerVerts M_B f_B, ιB v₂ ∉ outerVerts M f₀ := by
    intro v₂ hv₂ hmem
    obtain ⟨d, hdf, hdv⟩ := mem_outerVerts.mp hmem
    obtain ⟨r, hr⟩ := hφ_cov_f0 d hdf
    by_cases hrp : p ≤ r.val
    · apply hv₂
      let x : CutDart M cB F_B := ⟨cB ⟨r.val - p, by omega⟩, Or.inr ⟨⟨r.val - p, by omega⟩, rfl⟩⟩
      refine mem_outerVerts.mpr ⟨x, (hPB.2.2.2.2.1 x).mpr ⟨⟨r.val - p, by omega⟩, rfl⟩, ?_⟩
      apply hιB_inj
      change M.vertOf (cB ⟨r.val - p, by omega⟩) = ιB v₂
      rw [hcB_vert_f0 ⟨r.val - p, by omega⟩,
        show (p + (r.val - p)) % m = r.val by
          rw [show p + (r.val - p) = r.val by omega, Nat.mod_eq_of_lt r.isLt],
        hr, hdv]
    · have hmemA : ιB v₂ ∈ SA := by
        refine Finset.mem_image.mpr
          ⟨M_A.vertOf ⟨cA ⟨r.val, by omega⟩, Or.inr ⟨⟨r.val, by omega⟩, rfl⟩⟩,
            Finset.mem_univ _, ?_⟩
        change M.vertOf (cA ⟨r.val, by omega⟩) = ιB v₂
        rw [hcA_vert_f0 ⟨r.val, by omega⟩, hr, hdv]
      have hmemB : ιB v₂ ∈ SB := Finset.mem_image_of_mem _ (Finset.mem_univ v₂)
      have hin := Finset.mem_inter.mpr ⟨hmemA, hmemB⟩
      rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
      apply hv₂
      rcases hin with h1 | h2
      · let x : CutDart M cB F_B := ⟨cB ⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
        refine mem_outerVerts.mpr ⟨x, (hPB.2.2.2.2.1 x).mpr ⟨⟨0, by omega⟩, rfl⟩, hιB_inj ?_⟩
        change M.vertOf (cB ⟨0, by omega⟩) = ιB v₂
        rw [h1, hcB_vert_f0 ⟨0, by omega⟩, add_zero, Nat.mod_eq_of_lt hp_lt, hp_eq, hdx_v]
      · let x : CutDart M cB F_B := ⟨cB ⟨q, by omega⟩, Or.inr ⟨⟨q, by omega⟩, rfl⟩⟩
        refine mem_outerVerts.mpr ⟨x, (hPB.2.2.2.2.1 x).mpr ⟨⟨q, by omega⟩, rfl⟩, hιB_inj ?_⟩
        change M.vertOf (cB ⟨q, by omega⟩) = ιB v₂
        rw [h2]; simp [cB]
  -- Edge coverage by `M_A` or `M_B`.
  have hedge_cov : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v →
      (∃ u₁ v₁, ιA u₁ = u ∧ ιA v₁ = v ∧ M_A.toSimpleGraph.Adj u₁ v₁) ∨
      (∃ u₂ v₂, ιB u₂ = u ∧ ιB v₂ = v ∧ M_B.toSimpleGraph.Adj u₂ v₂) := by
    rintro u v ⟨hne, d, hdu, hdv⟩
    rcases hmem_dart_or d with hA | hB
    · left
      let x : CutDart M cA F_A := ⟨d, hA⟩
      refine ⟨M_A.vertOf x, M_A.vertOf (M_A.α x), hdu, ?_, ?_⟩
      · change M.vertOf (M_A.α x).1 = v; rw [hPA.1 x]; exact hdv
      · exact ⟨fun h => hne (by
          have h1 := congrArg ιA h
          change M.vertOf x.1 = M.vertOf (M_A.α x).1 at h1
          rw [hPA.1 x, hdu, hdv] at h1; exact h1), x, rfl, rfl⟩
    · right
      let x : CutDart M cB F_B := ⟨d, hB⟩
      refine ⟨M_B.vertOf x, M_B.vertOf (M_B.α x), hdu, ?_, ?_⟩
      · change M.vertOf (M_B.α x).1 = v; rw [hPB.1 x]; exact hdv
      · exact ⟨fun h => hne (by
          have h1 := congrArg ιB h
          change M.vertOf x.1 = M.vertOf (M_B.α x).1 at h1
          rw [hPB.1 x, hdu, hdv] at h1; exact h1), x, rfl, rfl⟩
  -- Locate `d₁` on `f₀`: either on `cA` (`r < p`) or on `cB` (`p ≤ r`)!
  obtain ⟨r1, hr1⟩ := hφ_cov_f0 d₁ hd₁
  by_cases hr1p : r1.val < p
  · -- `d₁` lies on `M_A`, so take `(M₁, M₂) := (M_A, M_B)` and `e₂ := cB q = M.α e`!
    let d₁' : CutDart M cA F_A := ⟨cA ⟨r1.val, by omega⟩, Or.inr ⟨⟨r1.val, by omega⟩, rfl⟩⟩
    let eA : CutDart M cA F_A := ⟨cA ⟨p, by omega⟩, Or.inr ⟨⟨p, by omega⟩, rfl⟩⟩
    let eB : CutDart M cB F_B := ⟨cB ⟨q, by omega⟩, Or.inr ⟨⟨q, by omega⟩, rfl⟩⟩
    have hd₁'_eq : d₁'.1 = d₁ := by simp [d₁', cA, hr1p, hr1]
    have heA_eq : eA.1 = e := by simp [eA, cA]
    have heB_eq : eB.1 = M.α e := by simp [eB, cB]
    refine ⟨CutDart M cA F_A, inferInstance, inferInstance, M_A, f_A,
      CutDart M cB F_B, inferInstance, inferInstance, M_B, f_B,
      ιA, ιB, d₁', eB,
      hNTA, hNTB, hVA_lt, hVB_lt, hιA_inj, hιB_inj,
      (hPA.2.2.2.2.1 d₁').mpr ⟨⟨r1.val, by omega⟩, rfl⟩,
      by change M.vertOf d₁'.1 = M.vertOf d₁; rw [hd₁'_eq],
      by change M.vertOf (M_A.α d₁').1 = M.vertOf (M.α d₁); rw [hPA.1 d₁', hd₁'_eq],
      (hPB.2.2.2.2.1 eB).mpr ⟨⟨q, by omega⟩, rfl⟩,
      ?_, ?_, hedge_cov, ?_, houterA_in, houterA_out, houterB_in, ?_, houterB_out⟩
    · refine ⟨M_A.vertOf (M_A.α eA), M_A.vertOf eA, ?_, ?_, ?_⟩
      · exact ⟨fun h => hNT.simple.1 e (by
          have h1 := (hPA.2.1 (M_A.α eA) eA).mp h
          rw [hPA.1 eA, heA_eq] at h1; exact h1.symm),
          M_A.α eA, rfl, by rw [M_A.α_invol]⟩
      · change M.vertOf (M_A.α eA).1 = M.vertOf eB.1
        rw [hPA.1 eA, heA_eq, heB_eq]
      · change M.vertOf eA.1 = M.vertOf (M_B.α eB).1
        rw [hPB.1 eB, heA_eq, heB_eq, M.α_invol]
    · intro v
      have hv : v ∈ SA ∪ SB := hS_union.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩; exact Or.inl ⟨v₁, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨v₂, _, rfl⟩; exact Or.inr ⟨v₂, rfl⟩
    · intro v₁ v₂ hEq
      have h1 := hV_inter v₁ v₂ hEq
      rw [hEq] at h1
      change ιB v₂ = M.vertOf eB.1 ∨ ιB v₂ = M.vertOf (M_B.α eB).1
      rw [hPB.1 eB, heB_eq, M.α_invol]
      exact h1.symm
    · intro v₂ hv₂ hne1 hne2
      -- Both `M.vertOf d₁` and `M.vertOf (M.α d₁)` lie in `SA`!
      have hd1_inA : M.vertOf d₁ ∈ SA := Finset.mem_image.mpr
        ⟨M_A.vertOf d₁', Finset.mem_univ _, by change M.vertOf d₁'.1 = M.vertOf d₁; rw [hd₁'_eq]⟩
      have hd2_inA : M.vertOf (M.α d₁) ∈ SA := Finset.mem_image.mpr
        ⟨M_A.vertOf (M_A.α d₁'), Finset.mem_univ _, by
          change M.vertOf (M_A.α d₁').1 = M.vertOf (M.α d₁); rw [hPA.1 d₁', hd₁'_eq]⟩
      have hv2_inB : ιB v₂ ∈ SB := Finset.mem_image_of_mem _ (Finset.mem_univ v₂)
      have hne_pair : ιB v₂ ≠ M.vertOf e ∧ ιB v₂ ≠ M.vertOf (M.α e) := by
        refine ⟨fun h => hne2 (hιB_inj ?_), fun h => hne1 (hιB_inj ?_)⟩
        · change ιB v₂ = M.vertOf (M_B.α eB).1; rw [hPB.1 eB, heB_eq, M.α_invol]; exact h
        · change ιB v₂ = M.vertOf eB.1; rw [heB_eq]; exact h
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hin := Finset.mem_inter.mpr ⟨h ▸ hd1_inA, hv2_inB⟩
        rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
        exact hin.elim hne_pair.1 hne_pair.2
      · have hin := Finset.mem_inter.mpr ⟨h ▸ hd2_inA, hv2_inB⟩
        rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
        exact hin.elim hne_pair.1 hne_pair.2
  · -- `d₁` lies on `M_B`, so take `(M₁, M₂) := (M_B, M_A)` and `e₂ := cA p = e`!
    let d₁' : CutDart M cB F_B := ⟨cB ⟨r1.val - p, by omega⟩, Or.inr ⟨⟨r1.val - p, by omega⟩, rfl⟩⟩
    let eB : CutDart M cB F_B := ⟨cB ⟨q, by omega⟩, Or.inr ⟨⟨q, by omega⟩, rfl⟩⟩
    let eA : CutDart M cA F_A := ⟨cA ⟨p, by omega⟩, Or.inr ⟨⟨p, by omega⟩, rfl⟩⟩
    have hd₁'_eq : d₁'.1 = d₁ := by
      simp only [d₁', cB, show r1.val - p < q by omega, ↓reduceIte,
        show p + (r1.val - p) = r1.val by omega, hr1]
    have heA_eq : eA.1 = e := by simp [eA, cA]
    have heB_eq : eB.1 = M.α e := by simp [eB, cB]
    refine ⟨CutDart M cB F_B, inferInstance, inferInstance, M_B, f_B,
      CutDart M cA F_A, inferInstance, inferInstance, M_A, f_A,
      ιB, ιA, d₁', eA,
      hNTB, hNTA, hVB_lt, hVA_lt, hιB_inj, hιA_inj,
      (hPB.2.2.2.2.1 d₁').mpr ⟨⟨r1.val - p, by omega⟩, rfl⟩,
      by change M.vertOf d₁'.1 = M.vertOf d₁; rw [hd₁'_eq],
      by change M.vertOf (M_B.α d₁').1 = M.vertOf (M.α d₁); rw [hPB.1 d₁', hd₁'_eq],
      (hPA.2.2.2.2.1 eA).mpr ⟨⟨p, by omega⟩, rfl⟩,
      ?_, ?_, fun u v hadj => (hedge_cov u v hadj).symm, ?_,
      houterB_in, houterB_out, houterA_in, ?_, houterA_out⟩
    · refine ⟨M_B.vertOf (M_B.α eB), M_B.vertOf eB, ?_, ?_, ?_⟩
      · exact ⟨fun h => hNT.simple.1 e (by
          have h1 := (hPB.2.1 (M_B.α eB) eB).mp h
          rw [hPB.1 eB, heB_eq, M.α_invol] at h1; exact h1),
          M_B.α eB, rfl, by rw [M_B.α_invol]⟩
      · change M.vertOf (M_B.α eB).1 = M.vertOf eA.1
        rw [hPB.1 eB, heB_eq, heA_eq, M.α_invol]
      · change M.vertOf eB.1 = M.vertOf (M_A.α eA).1
        rw [hPA.1 eA, heB_eq, heA_eq]
    · intro v
      have hv : v ∈ SA ∪ SB := hS_union.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨v₂, _, rfl⟩; exact Or.inr ⟨v₂, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨v₁, _, rfl⟩; exact Or.inl ⟨v₁, rfl⟩
    · intro v₁ v₂ hEq
      have h1 := hV_inter v₂ v₁ hEq.symm
      change ιA v₂ = M.vertOf eA.1 ∨ ιA v₂ = M.vertOf (M_A.α eA).1
      rw [hPA.1 eA, heA_eq]
      exact h1
    · intro v₂ hv₂ hne1 hne2
      have hd1_inB : M.vertOf d₁ ∈ SB := Finset.mem_image.mpr
        ⟨M_B.vertOf d₁', Finset.mem_univ _, by change M.vertOf d₁'.1 = M.vertOf d₁; rw [hd₁'_eq]⟩
      have hd2_inB : M.vertOf (M.α d₁) ∈ SB := Finset.mem_image.mpr
        ⟨M_B.vertOf (M_B.α d₁'), Finset.mem_univ _, by
          change M.vertOf (M_B.α d₁').1 = M.vertOf (M.α d₁); rw [hPB.1 d₁', hd₁'_eq]⟩
      have hv2_inA : ιA v₂ ∈ SA := Finset.mem_image_of_mem _ (Finset.mem_univ v₂)
      have hne_pair : ιA v₂ ≠ M.vertOf e ∧ ιA v₂ ≠ M.vertOf (M.α e) := by
        refine ⟨fun h => hne1 (hιA_inj ?_), fun h => hne2 (hιA_inj ?_)⟩
        · change ιA v₂ = M.vertOf eA.1; rw [heA_eq]; exact h
        · change ιA v₂ = M.vertOf (M_A.α eA).1; rw [hPA.1 eA, heA_eq]; exact h
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hin := Finset.mem_inter.mpr ⟨hv2_inA, h ▸ hd1_inB⟩
        rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
        exact hin.elim hne_pair.1 hne_pair.2
      · have hin := Finset.mem_inter.mpr ⟨hv2_inA, h ▸ hd2_inB⟩
        rw [hS_inter, Finset.mem_insert, Finset.mem_singleton] at hin
        exact hin.elim hne_pair.1 hne_pair.2

/-- **Lemma 4B — Chordless Outer-Vertex Deletion on Near-Triangulations:**
If a near-triangulation `(M, f₀)` with `4 ≤ M.numVertices` has NO chord of `f₀`, then deleting the
outer neighbor `v := M.vertOf (M.φ⁻¹ d₁)` of `v₁ = M.vertOf d₁` yields a strictly smaller planar
near-triangulation `(M', f₀')` (`M'.numVertices + 1 = M.numVertices`) retaining `d₁` on `f₀'` and
exposing all interior neighbors of `v` on the new outer boundary `f₀'`. -/
private theorem nearTriangulation_delete_outer_vertex {D : Type u} [Fintype D] [DecidableEq D]
    (M : CombMap D) (f₀ : M.Face) (hNT : IsNearTriangulation M f₀)
    (hV4 : 4 ≤ M.numVertices) (d₁ : D) (hd₁ : M.faceOf d₁ = f₀)
    (hno_chord : ∀ e : D, M.vertOf e ∈ outerVerts M f₀ → M.vertOf (M.α e) ∈ outerVerts M f₀ →
      M.faceOf e = f₀ ∨ M.faceOf (M.α e) = f₀) :
    let v := M.vertOf (M.φ⁻¹ d₁)
    let w := M.vertOf (M.φ⁻¹ (M.φ⁻¹ d₁))
    v ≠ M.vertOf d₁ ∧ v ≠ M.vertOf (M.α d₁) ∧ v ∈ outerVerts M f₀ ∧
    ∃ (D' : Type u) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D') (f₀' : M'.Face)
      (ι : M'.Vertex → M.Vertex) (d₁' : D'),
      IsNearTriangulation M' f₀' ∧
      M'.numVertices + 1 = M.numVertices ∧
      Function.Injective ι ∧
      (∀ u' : M'.Vertex, ι u' ≠ v) ∧
      (∀ u : M.Vertex, u ≠ v → ∃ u' : M'.Vertex, ι u' = u) ∧
      M'.faceOf d₁' = f₀' ∧
      ι (M'.vertOf d₁') = M.vertOf d₁ ∧
      ι (M'.vertOf (M'.α d₁')) = M.vertOf (M.α d₁) ∧
      (∀ u' w' : M'.Vertex, M.toSimpleGraph.Adj (ι u') (ι w') → M'.toSimpleGraph.Adj u' w') ∧
      (∀ u : M.Vertex, M.toSimpleGraph.Adj v u → u ≠ M.vertOf d₁ → u ≠ w → u ∉ outerVerts M f₀) ∧
      (∀ u' ∈ outerVerts M' f₀', ι u' ∈ outerVerts M f₀ ∨
        (M.toSimpleGraph.Adj v (ι u') ∧ ι u' ≠ M.vertOf d₁ ∧ ι u' ≠ w)) ∧
      (∀ u' ∉ outerVerts M' f₀', ι u' ∉ outerVerts M f₀ ∧ ¬ M.toSimpleGraph.Adj v (ι u')) := by
  let dv := M.φ⁻¹ d₁
  let dw := M.φ⁻¹ dv
  let v := M.vertOf dv
  let w := M.vertOf dw
  let m := M.faceDeg f₀
  have hm3 : 3 ≤ m := hNT.outerDeg_ge_three
  have hdv_f : M.faceOf dv = f₀ := by
    have h := M.faceOf_φ dv; rw [perm_apply_inv] at h; exact h.symm.trans hd₁
  have hdw_f : M.faceOf dw = f₀ := by
    have h := M.faceOf_φ dw; rw [perm_apply_inv] at h; exact h.symm.trans hdv_f
  have hαdv_v : M.vertOf (M.α dv) = M.vertOf d₁ := by
    rw [← vertOf_φ M dv, perm_apply_inv]
  have hαdw_v : M.vertOf (M.α dw) = v := by
    rw [← vertOf_φ M dw, perm_apply_inv]
  have hσ_dv : M.σ dv = M.α dw := by
    have h : M.φ dw = dv := perm_apply_inv M.φ dv
    have h2 := congrArg M.σ h
    rw [CombMap.φ_apply, perm_apply_inv] at h2
    exact h2.symm
  -- Enumerate the outer face `f₀` starting from `d₁`.
  have hbij1 := orbit_pow_bijection M.φ d₁
  have hsz1 : orbitSize M.φ (orbitOf M.φ d₁) = m := by
    change M.faceDeg (M.faceOf d₁) = m; rw [hd₁]
  have hφ_m : (M.φ ^ m) d₁ = d₁ := by have := hbij1.2.1; rwa [hsz1] at this
  have hφ_inj : Function.Injective (fun t : Fin m => (M.φ ^ t.val) d₁) := fun i j hEq => by
    have h := hbij1.1 (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hEq
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hφ_cov_f0 : ∀ d : D, M.faceOf d = f₀ → ∃ r : Fin m, (M.φ ^ r.val) d₁ = d := fun d hd => by
    obtain ⟨r, hr⟩ := (hbij1.2.2 d).mp (hd.trans hd₁.symm)
    exact ⟨⟨r.val, by omega⟩, hr⟩
  have hdv_pow : (M.φ ^ (m - 1)) d₁ = dv := by
    apply M.φ.injective
    rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega, hφ_m]
  have hdw_pow : (M.φ ^ (m - 2)) d₁ = dw := by
    apply M.φ.injective
    rw [perm_apply_inv, ← hdv_pow, ← Equiv.Perm.mul_apply, ← pow_succ',
      show m - 2 + 1 = m - 1 by omega]
  have hv_ne1 : v ≠ M.vertOf d₁ := by
    rw [← hαdv_v]; exact hNT.simple.1 dv
  have hv_ne2 : v ≠ M.vertOf (M.α d₁) := by
    intro hEq
    rw [← vertOf_φ M d₁] at hEq
    have hdeq : dv = M.φ d₁ := hNT.outer_simple dv (M.φ d₁) hdv_f ((M.faceOf_φ d₁).trans hd₁) hEq
    have hfin := hφ_inj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨1, by omega⟩)
      (by simpa [hdv_pow] using hdeq)
    have := congrArg Fin.val hfin; dsimp only at this; omega
  have hv_out : v ∈ outerVerts M f₀ := mem_outerVerts.mpr ⟨dv, hdv_f, rfl⟩
  -- Enumerate darts at `v` starting from `M.α dw`: `z j = (M.σ ^ j) (M.α dw)`.
  let k := M.vertexDeg v
  have hbij_v := orbit_pow_bijection M.σ (M.α dw)
  have hsz_v : orbitSize M.σ (orbitOf M.σ (M.α dw)) = k := by
    change M.vertexDeg (M.vertOf (M.α dw)) = k; rw [hαdw_v]
  have hσ_k : (M.σ ^ k) (M.α dw) = M.α dw := by have := hbij_v.2.1; rwa [hsz_v] at this
  have hσ_inj : Function.Injective (fun j : Fin k => (M.σ ^ j.val) (M.α dw)) := fun i j hEq => by
    have h := hbij_v.1 (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hEq
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hk_ge2 : 2 ≤ k := by
    have hpos : 0 < k := by rw [← hsz_v]; exact orbitSize_pos M.σ _
    have hne1 : k ≠ 1 := by
      intro h1
      have hfix : M.σ (M.α dw) = M.α dw := by simpa [h1] using hσ_k
      have hdeq : dv = M.α dw := M.σ.injective (hσ_dv.trans hfix.symm)
      exact hNT.outer_no_bridge hdw_f (hdeq ▸ hdv_f)
    omega
  have hdv_σ : (M.σ ^ (k - 1)) (M.α dw) = dv := by
    apply M.σ.injective
    rw [hσ_dv, ← Equiv.Perm.mul_apply, ← pow_succ', show k - 1 + 1 = k by omega, hσ_k]
  -- Prove `3 ≤ k` using `hV4` and `hno_chord`!
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k = 2 := by omega
    have hσ_αdw : M.σ (M.α dw) = dv := by simpa [hk2] using hdv_σ
    have hf_ne : M.faceOf (M.α dw) ≠ f₀ := hNT.outer_no_bridge hdw_f
    have ⟨hφ2_eq, hαb_v⟩ := inner_tri_step hNT hf_ne
    let b0 := M.φ (M.α dw)
    have hb0_v1 : M.vertOf b0 = w := by
      dsimp only [b0]; rw [vertOf_φ, M.α_invol]
    have hb0_v2 : M.vertOf (M.α b0) = M.vertOf d₁ := by
      dsimp only [b0]; rw [hαb_v, hσ_αdw, hαdv_v]
    have hb0_f : M.faceOf b0 ≠ f₀ := by rw [show M.faceOf b0 = M.faceOf (M.α dw) from M.faceOf_φ _]; exact hf_ne
    have hαb0_f : M.faceOf (M.α b0) = f₀ :=
      (hno_chord b0 (hb0_v1 ▸ mem_outerVerts.mpr ⟨dw, hdw_f, rfl⟩)
        (hb0_v2 ▸ mem_outerVerts.mpr ⟨d₁, hd₁, rfl⟩)).resolve_left hb0_f
    have hαb0_eq : M.α b0 = d₁ := hNT.outer_simple (M.α b0) d₁ hαb0_f hd₁ hb0_v2
    have hb0_eq : b0 = M.α d₁ := by rw [← hαb0_eq, M.α_invol]
    have hφd1_eq : M.φ d₁ = dw :=
      hNT.outer_simple (M.φ d₁) dw ((M.faceOf_φ d₁).trans hd₁) hdw_f
        (by rw [vertOf_φ, ← hb0_eq, hb0_v1])
    -- The 6 darts `{d₁, dw, dv, M.α d₁, M.α dw, M.α dv}` are closed under `M.φ` and `M.α`!
    let S6 : Finset D := {d₁, dw, dv, M.α d₁, M.α dw, M.α dv}
    have hS6_α : ∀ d : D, d ∈ S6 ↔ M.α d ∈ S6 := by
      intro d
      have h1 : ∀ z ∈ S6, M.α z ∈ S6 := fun z hz => by
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M.α_invol]
      exact ⟨h1 d, fun h => by simpa [M.α_invol] using h1 (M.α d) h⟩
    have hS6_φ : ∀ d : D, d ∈ S6 → M.φ d ∈ S6 := fun d hd => by
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hφd1_eq]; simp
      · have : M.φ dw = dv := perm_apply_inv M.φ dv; rw [this]; simp
      · have : M.φ dv = d₁ := perm_apply_inv M.φ d₁; rw [this]; simp
      · have : M.φ (M.α d₁) = M.α dv := by
          rw [← hb0_eq]; exact hφ2_eq.trans (by rw [hσ_αdw])
        rw [this]; simp
      · have : M.φ (M.α dw) = M.α d₁ := hb0_eq; rw [this]; simp
      · have : M.φ (M.α dv) = M.α dw := by
          have h3 : (M.φ ^ 3) (M.α dw) = M.α dw := by
            have hp := (orbit_pow_bijection M.φ (M.α dw)).2.1
            change (M.φ ^ M.faceDeg (M.faceOf (M.α dw))) (M.α dw) = M.α dw at hp
            rw [hNT.inner_tri _ hf_ne] at hp; exact hp
          change M.φ (M.φ (M.φ (M.α dw))) = M.α dw at h3
          rwa [hφ2_eq, hσ_αdw] at h3
        rw [this]; simp
    have hS6_σ : ∀ d : D, d ∈ S6 ↔ M.σ d ∈ S6 := fun d => by
      have hφ_bij : ∀ z ∈ S6, M.φ⁻¹ z ∈ S6 := fun z hz => by
        have hsurj : S6.image M.φ = S6 := Finset.eq_of_subset_of_card_le
          (fun y hy => by rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact hS6_φ x hx)
          (by rw [Finset.card_image_of_injective _ M.φ.injective])
        rcases Finset.mem_image.mp (hsurj.symm ▸ hz) with ⟨x, hx, hfx⟩
        rw [← hfx, perm_inv_apply]; exact hx
      constructor
      · intro hd
        have : M.σ d = M.α (M.φ⁻¹ d) := by rw [M.φ_inv_apply, M.α_invol]
        rw [this]; exact (hS6_α _).mp (hφ_bij d hd)
      · intro hσd
        have : d = M.φ (M.α (M.σ d)) := by rw [← M.φ_inv_apply, perm_apply_inv]
        rw [this]; exact hS6_φ _ ((hS6_α _).mp hσd)
    have hall : ∀ z : D, z ∈ S6 := fun z => by
      have hcomp : M.compRel d₁ z := by
        apply M.compOf_eq_iff.mp
        have hsub : Subsingleton M.Comp :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hNT.connected)
        exact hsub.elim _ _
      exact (CombMap.compRel_invariant hS6_σ hS6_α hcomp).mp (by simp [S6])
    have hVle3 : M.numVertices ≤ 3 := by
      have hsub : (Finset.univ : Finset M.Vertex) ⊆ {M.vertOf d₁, w, v} := by
        intro u _
        obtain ⟨z, rfl⟩ := orbitOf_surjective M.σ u
        have hz := hall z
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hz
        change M.vertOf z ∈ ({M.vertOf d₁, w, v} : Finset M.Vertex)
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp [w]
        · simp [v]
        · rw [← hb0_eq, hb0_v1]; simp
        · rw [hαdw_v]; simp
        · rw [hαdv_v]; simp
      calc M.numVertices = (Finset.univ : Finset M.Vertex).card := rfl
        _ ≤ ({M.vertOf d₁, w, v} : Finset M.Vertex).card := Finset.card_le_card hsub
        _ ≤ 3 := Finset.card_le_three
    omega
  -- Now `k ≥ 3`! Define the `k - 1` darts `z j = (M.σ ^ j) (M.α dw)` and opposite darts `b j = M.φ (z j)`.
  let z : Fin (k - 1) → D := fun j => (M.σ ^ j.val) (M.α dw)
  let b : Fin (k - 1) → D := fun j => M.φ (z j)
  have hz_v : ∀ j : Fin (k - 1), M.vertOf (z j) = v := fun j =>
    (vertOf_σ_pow M (M.α dw) j.val).trans hαdw_v
  have hz_ne_dv : ∀ j : Fin (k - 1), z j ≠ dv := fun j h => by
    have hfin := hσ_inj (a₁ := ⟨j.val, by omega⟩) (a₂ := ⟨k - 1, by omega⟩) (h.trans hdv_σ.symm)
    have := congrArg Fin.val hfin; dsimp only at this; omega
  have hz_f_ne : ∀ j : Fin (k - 1), M.faceOf (z j) ≠ f₀ := fun j hf =>
    hz_ne_dv j (hNT.outer_simple (z j) dv hf hdv_f (hz_v j))
  have hb_vert : ∀ j : Fin (k - 1), M.vertOf (b j) = M.vertOf (M.α (z j)) := fun j => vertOf_φ M (z j)
  have hb_αvert : ∀ j : Fin (k - 1), M.vertOf (M.α (b j)) = M.vertOf (M.α (M.σ (z j))) := fun j =>
    (inner_tri_step hNT (hz_f_ne j)).2
  have hb_φ : ∀ j : Fin (k - 1), M.φ (b j) = M.α (M.σ (z j)) := fun j =>
    (inner_tri_step hNT (hz_f_ne j)).1
  have hz_nbr_inj : Function.Injective (fun j : Fin k => M.vertOf (M.α ((M.σ ^ j.val) (M.α dw)))) := by
    intro i j hEq
    have h1 : M.vertOf ((M.σ ^ i.val) (M.α dw)) = M.vertOf ((M.σ ^ j.val) (M.α dw)) :=
      (vertOf_σ_pow M _ i.val).trans (vertOf_σ_pow M _ j.val).symm
    exact hσ_inj (hNT.simple.2 _ _ h1 hEq)
  -- For `1 ≤ j < k - 1`, `M.vertOf (b j) ∉ outerVerts M f₀` (by `hno_chord`)!
  have hb_interior : ∀ j : Fin (k - 1), 0 < j.val → M.vertOf (b j) ∉ outerVerts M f₀ := by
    intro j hj hmem
    have hzj_f : M.faceOf (z j) ≠ f₀ := hz_f_ne j
    have hαzj_f : M.faceOf (M.α (z j)) ≠ f₀ := by
      intro hf
      -- `M.vertOf (M.α (z j)) ∈ outerVerts M f₀` and `M.vertOf (M.α (M.α (z j))) = v`,
      -- so `M.α (z j)` is an outer dart ending at `v`, hence `= dw`!
      have hφ_eq : M.φ (M.α (z j)) = dv :=
        hNT.outer_simple _ _ ((M.faceOf_φ _).trans hf) hdv_f
          (by rw [vertOf_φ, M.α_invol]; exact hz_v j)
      have hαeq : M.α (z j) = dw := M.φ.injective (hφ_eq.trans (perm_apply_inv M.φ dv).symm)
      have hzeq : z j = M.α dw := by rw [← hαeq, M.α_invol]
      have hfin := hσ_inj (a₁ := ⟨j.val, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using hzeq)
      have := congrArg Fin.val hfin; dsimp only at this; omega
    have hch := hno_chord (z j) (hz_v j ▸ hv_out) (hb_vert j ▸ hmem)
    exact hch.elim hzj_f hαzj_f
  -- Define `L := (m - 2) + (k - 1)` and the new outer cycle `c' : Fin L → D`!
  let L := (m - 2) + (k - 1)
  have hL3 : 3 ≤ L := by omega
  let c' : Fin L → D := fun t =>
    if h : t.val < m - 2 then (M.φ ^ t.val) d₁ else b ⟨t.val - (m - 2), by omega⟩
  have hc'_step : ∀ t : Fin L,
      M.vertOf (M.α (c' t)) = M.vertOf (c' ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases ht : t.val < m - 2
    · have hmod : (⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.val + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmod]
      dsimp only [c']
      rw [dite_eq_left ht]
      by_cases ht1 : t.val + 1 < m - 2
      · rw [dite_eq_left ht1, pow_succ', Equiv.Perm.mul_apply, vertOf_φ]
      · rw [dite_eq_right ht1]
        have hteq : t.val + 1 = m - 2 := by omega
        have hsub0 : (⟨t.val + 1 - (m - 2), by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hsub0, hb_vert]
        change M.vertOf (M.α ((M.φ ^ t.val) d₁)) = M.vertOf (M.α (M.α dw))
        rw [M.α_invol, ← vertOf_φ M, ← Equiv.Perm.mul_apply, ← pow_succ', hteq, hdw_pow]
    · let j : Fin (k - 1) := ⟨t.val - (m - 2), by omega⟩
      by_cases hlast : t.val + 1 < L
      · have hmod : (⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.val + 1, hlast⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlast)
        rw [hmod]
        dsimp only [c']
        rw [dite_eq_right ht, dite_eq_right (by omega : ¬ t.val + 1 < m - 2), hb_αvert j, hb_vert]
        congr 2
        change M.σ ((M.σ ^ (t.val - (m - 2))) (M.α dw)) = (M.σ ^ (t.val + 1 - (m - 2))) (M.α dw)
        rw [← Equiv.Perm.mul_apply, ← pow_succ', show t.val - (m - 2) + 1 = t.val + 1 - (m - 2) by omega]
      · have hteq : t.val + 1 = L := by omega
        have hmod : (⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hteq, Nat.mod_self])
        rw [hmod]
        dsimp only [c']
        rw [dite_eq_right ht, dite_eq_left (by omega : 0 < m - 2), hb_αvert j]
        have hσj : M.σ (z j) = dv := by
          change M.σ ((M.σ ^ (t.val - (m - 2))) (M.α dw)) = dv
          rw [← Equiv.Perm.mul_apply, ← pow_succ',
            show t.val - (m - 2) + 1 = k - 1 by omega, hdv_σ]
        rw [hσj, hαdv_v]; simp
  have hc'_inj : Function.Injective (fun t : Fin L => M.vertOf (c' t)) := by
    intro i j hEq
    by_cases hi : i.val < m - 2 <;> by_cases hj : j.val < m - 2
    · dsimp only [c'] at hEq
      rw [dite_eq_left hi, dite_eq_left hj] at hEq
      have hdeq := hNT.outer_simple _ _ ((faceOf_φ_pow M d₁ i.val).trans hd₁)
        ((faceOf_φ_pow M d₁ j.val).trans hd₁) hEq
      have hfin := hφ_inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hdeq
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      exact Fin.ext hval
    · dsimp only [c'] at hEq
      rw [dite_eq_left hi, dite_eq_right hj] at hEq
      let jj : Fin (k - 1) := ⟨j.val - (m - 2), by omega⟩
      have hmem : M.vertOf (b jj) ∈ outerVerts M f₀ :=
        hEq ▸ mem_outerVerts.mpr ⟨(M.φ ^ i.val) d₁, (faceOf_φ_pow M d₁ i.val).trans hd₁, rfl⟩
      have hjj0 : jj.val = 0 := by
        by_contra hne; exact hb_interior jj (by omega) hmem
      have hb0 : M.vertOf (b jj) = w := by
        rw [hb_vert jj]
        change M.vertOf (M.α ((M.σ ^ jj.val) (M.α dw))) = w
        rw [hjj0]; simp [M.α_invol, w]
      rw [hb0] at hEq
      have hdeq := hNT.outer_simple _ _ ((faceOf_φ_pow M d₁ i.val).trans hd₁) hdw_f hEq
      have hfin := hφ_inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨m - 2, by omega⟩) (hdeq.trans hdw_pow.symm)
      have := congrArg Fin.val hfin; dsimp only at this; omega
    · dsimp only [c'] at hEq
      rw [dite_eq_right hi, dite_eq_left hj] at hEq
      let ii : Fin (k - 1) := ⟨i.val - (m - 2), by omega⟩
      have hmem : M.vertOf (b ii) ∈ outerVerts M f₀ :=
        hEq.symm ▸ mem_outerVerts.mpr ⟨(M.φ ^ j.val) d₁, (faceOf_φ_pow M d₁ j.val).trans hd₁, rfl⟩
      have hii0 : ii.val = 0 := by
        by_contra hne; exact hb_interior ii (by omega) hmem
      have hb0 : M.vertOf (b ii) = w := by
        rw [hb_vert ii]
        change M.vertOf (M.α ((M.σ ^ ii.val) (M.α dw))) = w
        rw [hii0]; simp [M.α_invol, w]
      rw [hb0] at hEq
      have hdeq := hNT.outer_simple _ _ hdw_f ((faceOf_φ_pow M d₁ j.val).trans hd₁) hEq
      have hfin := hφ_inj (a₁ := ⟨m - 2, by omega⟩) (a₂ := ⟨j.val, by omega⟩) (hdw_pow.trans hdeq)
      have := congrArg Fin.val hfin; dsimp only at this; omega
    · dsimp only [c'] at hEq
      rw [dite_eq_right hi, dite_eq_right hj] at hEq
      rw [hb_vert, hb_vert] at hEq
      have hfin := hz_nbr_inj (a₁ := ⟨i.val - (m - 2), by omega⟩)
        (a₂ := ⟨j.val - (m - 2), by omega⟩) hEq
      have := congrArg Fin.val hfin; dsimp only at this
      exact Fin.ext (by omega)
  -- Deleted faces `F_del` = `{f₀}` ∪ `{M.faceOf (z j) | j < k - 1}` and kept faces `F_keep`.
  let F_del : Finset M.Face := insert f₀ (Finset.univ.image fun j : Fin (k - 1) => M.faceOf (z j))
  let F_keep : Finset M.Face := Finset.univ \ F_del
  -- Classify every dart lying in `F_del`: either incident to `v` OR on `c'`!
  have hface_z_darts : ∀ (j : Fin (k - 1)) (d : D), M.faceOf d = M.faceOf (z j) →
      d = z j ∨ d = b j ∨ d = M.α (M.σ (z j)) := by
    intro j d hd
    have horb := orbit_pow_bijection M.φ (z j)
    have hsz : orbitSize M.φ (orbitOf M.φ (z j)) = 3 := hNT.inner_tri _ (hz_f_ne j)
    obtain ⟨r, hr⟩ := (horb.2.2 d).mp hd
    have hr3 : r.val < 3 := by omega
    rcases r with ⟨rv, hrv⟩
    dsimp only at hr hr3
    interval_cases rv
    · exact Or.inl (by simpa using hr.symm)
    · exact Or.inr (Or.inl (by simpa [b] using hr.symm))
    · exact Or.inr (Or.inr (by
        change M.φ (M.φ (z j)) = d at hr
        rw [← hr]; exact (inner_tri_step hNT (hz_f_ne j)).1))
  have hf_del_card : F_del.card = k := by
    have hnot : f₀ ∉ Finset.univ.image (fun j : Fin (k - 1) => M.faceOf (z j)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j h => hz_f_ne j h
    have hinj : Function.Injective (fun j : Fin (k - 1) => M.faceOf (z j)) := by
      intro i j hEq
      rcases hface_z_darts j (z i) hEq with h1 | h2 | h3
      · have hfin := hσ_inj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h1
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      · exfalso
        have hv1 : M.vertOf (z i) = v := hz_v i
        have hv2 : M.vertOf (b j) = M.vertOf (M.α (z j)) := hb_vert j
        rw [h2, hv2] at hv1
        exact hNT.simple.1 (z j) ((hz_v j).trans hv1.symm)
      · exfalso
        have hv1 : M.vertOf (z i) = v := hz_v i
        have hσv : M.vertOf (M.σ (z j)) = v := (M.vertOf_σ (z j)).trans (hz_v j)
        rw [h3] at hv1
        exact hNT.simple.1 (M.σ (z j)) (hσv.trans hv1.symm)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin]
    omega
  -- Check that `c'` darts never touch `v`, and `c'` is disjoint from `α(c')`!
  have hc'_not_v : ∀ t : Fin L, M.vertOf (c' t) ≠ v ∧ M.vertOf (M.α (c' t)) ≠ v := by
    have hnot1 : ∀ t : Fin L, M.vertOf (c' t) ≠ v := fun t hEq => by
      by_cases ht : t.val < m - 2
      · dsimp only [c'] at hEq; rw [dite_eq_left ht] at hEq
        have hdeq := hNT.outer_simple _ _ ((faceOf_φ_pow M d₁ t.val).trans hd₁) hdv_f hEq
        have hfin := hφ_inj (a₁ := ⟨t.val, by omega⟩) (a₂ := ⟨m - 1, by omega⟩) (hdeq.trans hdv_pow.symm)
        have := congrArg Fin.val hfin; dsimp only at this; omega
      · dsimp only [c'] at hEq; rw [dite_eq_right ht, hb_vert] at hEq
        exact hNT.simple.1 (z ⟨t.val - (m - 2), by omega⟩) ((hz_v _).trans hEq.symm)
    exact fun t => ⟨hnot1 t, by rw [hc'_step t]; exact hnot1 _⟩
  have hc'_no_opp : ∀ s t : Fin L, c' s ≠ M.α (c' t) := by
    intro s t hEq
    have h1 : M.vertOf (c' s) = M.vertOf (c' ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
      rw [hEq, hc'_step t]
    have h2 : M.vertOf (c' ⟨(s.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = M.vertOf (c' t) := by
      rw [← hc'_step s, hEq, M.α_invol]
    have hi1 := congrArg Fin.val (hc'_inj h1)
    have hi2 := congrArg Fin.val (hc'_inj h2)
    dsimp only at hi1 hi2
    -- `s = (t + 1) % L` and `(s + 1) % L = t` implies `(t + 2) % L = t`, impossible for `L ≥ 3`!
    have hL2 : (t.val + 2) % L = t.val := by
      rw [show t.val + 2 = (t.val + 1) + 1 by omega, ← Nat.mod_add_mod, ← hi1, hi2]
    have hlt := t.isLt
    by_cases h : t.val + 2 < L
    · rw [Nat.mod_eq_of_lt h] at hL2; omega
    · have hsub : (t.val + 2) % L = t.val + 2 - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hL2; omega
  -- Verify `(A)` and `(B)` for `(c', F_keep)`!
  have hA' : ∀ t : Fin L, M.faceOf (c' t) ∉ F_keep ∧ M.faceOf (M.α (c' t)) ∈ F_keep := by
    intro t
    have hmem_del : M.faceOf (c' t) ∈ F_del := by
      dsimp only [c']
      split_ifs with ht
      · rw [(faceOf_φ_pow M d₁ t.val).trans hd₁]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨⟨t.val - (m - 2), by omega⟩, Finset.mem_univ _, ?_⟩
        exact (M.faceOf_φ _).symm
    refine ⟨by simp [F_keep, hmem_del], ?_⟩
    simp only [F_keep, Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hαdel
    rcases Finset.mem_insert.mp hαdel with hf0 | himg
    · obtain ⟨r, hr⟩ := hφ_cov_f0 (M.α (c' t)) hf0
      by_cases hr2 : r.val < m - 2
      · exact hc'_no_opp ⟨r.val, by omega⟩ t (by simp [c', hr2, hr])
      · have hrv : r.val = m - 2 ∨ r.val = m - 1 := by omega
        rcases hrv with h2 | h1
        · have hdw_eq : M.α (c' t) = dw := hr.symm.trans (by rw [h2, hdw_pow])
          exact (hc'_not_v t).1 (by rw [← M.α_invol (c' t), hdw_eq, hαdw_v])
        · have hdv_eq : M.α (c' t) = dv := hr.symm.trans (by rw [h1, hdv_pow])
          exact (hc'_not_v t).2 (hdv_eq ▸ rfl)
    · rcases Finset.mem_image.mp himg with ⟨j, _, hfj⟩
      rcases hface_z_darts j (M.α (c' t)) hfj.symm with h1 | h2 | h3
      · exact (hc'_not_v t).2 (h1 ▸ hz_v j)
      · exact hc'_no_opp ⟨(m - 2) + j.val, by omega⟩ t (by
          simp only [c', show ¬ (m - 2) + j.val < m - 2 by omega, ↓reduceDIte]
          have hj_eq : (⟨(m - 2) + j.val - (m - 2), by omega⟩ : Fin (k - 1)) = j :=
            Fin.ext (Nat.add_sub_cancel_left (m - 2) j.val)
          rw [hj_eq, h2])
      · have h1 := congrArg M.α h3
        rw [M.α_invol, M.α_invol] at h1
        exact (hc'_not_v t).1 (h1 ▸ (M.vertOf_σ (z j)).trans (hz_v j))
  have hB' : ∀ d : D, (∀ t : Fin L, d ≠ c' t) → (∀ t : Fin L, M.α d ≠ c' t) →
      (M.faceOf d ∈ F_keep ↔ M.faceOf (M.α d) ∈ F_keep) := by
    intro d h1 h2
    -- Show: if `d ∉ c'` then `M.faceOf d ∈ F_del ↔ M.vertOf d = v ∨ M.vertOf (M.α d) = v`!
    have hdel_iff : ∀ u : D, (∀ t : Fin L, u ≠ c' t) →
        (M.faceOf u ∈ F_del ↔ M.vertOf u = v ∨ M.vertOf (M.α u) = v) := by
      intro u hu
      constructor
      · intro hdel
        rcases Finset.mem_insert.mp hdel with hf0 | himg
        · obtain ⟨r, hr⟩ := hφ_cov_f0 u hf0
          by_cases hr2 : r.val < m - 2
          · exact (hu ⟨r.val, by omega⟩ (by simp [c', hr2, hr])).elim
          · have hrv : r.val = m - 2 ∨ r.val = m - 1 := by omega
            rcases hrv with h2' | h1'
            · right; rw [← hr, h2', hdw_pow, hαdw_v]
            · left; rw [← hr, h1', hdv_pow]
        · rcases Finset.mem_image.mp himg with ⟨j, _, hfj⟩
          rcases hface_z_darts j u hfj.symm with h | h | h
          · exact Or.inl (h ▸ hz_v j)
          · exfalso
            refine hu ⟨(m - 2) + j.val, by omega⟩ ?_
            simp only [c', show ¬ (m - 2) + j.val < m - 2 by omega, ↓reduceDIte]
            have hj_eq : (⟨(m - 2) + j.val - (m - 2), by omega⟩ : Fin (k - 1)) = j :=
              Fin.ext (Nat.add_sub_cancel_left (m - 2) j.val)
            rw [hj_eq, h]
          · right; rw [h, M.α_invol, M.vertOf_σ]; exact hz_v j
      · rintro (huv | hαuv)
        · obtain ⟨j, hj⟩ := (hbij_v.2.2 u).mp (huv.trans hαdw_v.symm)
          by_cases hjk : j.val < k - 1
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨⟨j.val, hjk⟩, Finset.mem_univ _, by simpa [z] using congrArg M.faceOf hj⟩)
          · have hjeq : j.val = k - 1 := by omega
            have hdv_eq : u = dv := hj.symm.trans (by rw [hjeq, hdv_σ])
            rw [hdv_eq, hdv_f]; exact Finset.mem_insert_self _ _
        · obtain ⟨j, hj⟩ := (hbij_v.2.2 (M.α u)).mp (hαuv.trans hαdw_v.symm)
          by_cases hj0 : j.val = 0
          · have hαeq : M.α u = M.α dw := hj.symm.trans (by rw [hj0]; simp)
            have hueq : u = dw := M.α.injective hαeq
            rw [hueq, hdw_f]; exact Finset.mem_insert_self _ _
          · let jp : Fin (k - 1) := ⟨j.val - 1, by omega⟩
            have hσjp : M.σ (z jp) = M.α u := by
              change M.σ ((M.σ ^ (j.val - 1)) (M.α dw)) = M.α u
              rw [← Equiv.Perm.mul_apply, ← pow_succ', show j.val - 1 + 1 = j.val by omega, hj]
            have hf_eq : M.faceOf u = M.faceOf (z jp) := by
              have hφ2 := (inner_tri_step hNT (hz_f_ne jp)).1
              rw [hσjp, M.α_invol] at hφ2
              rw [← hφ2, M.faceOf_φ, M.faceOf_φ]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨jp, Finset.mem_univ _, hf_eq.symm⟩)
    simp only [F_keep, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [hdel_iff d h1, hdel_iff (M.α d) h2, M.α_invol]
    tauto
  -- Construct `M'` via `cutSubmap`!
  let M' := cutSubmap M (by omega : 1 ≤ L) c' hc'_inj F_keep hA' hB'
  have hP' := cutSubmap_props M hNT.connected (by omega : 1 ≤ L) c' hc'_step hc'_inj F_keep hA' hB'
  dsimp only at hP'
  let d₁' : CutDart M c' F_keep := ⟨c' ⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, rfl⟩⟩
  let f₀' : M'.Face := M'.faceOf d₁'
  have hd₁'_val : d₁'.1 = d₁ := by simp [d₁', c', show 0 < m - 2 by omega]
  -- Exact dart characterization: `d ∈ CutDart M c' F_keep ↔ M.vertOf d ≠ v ∧ M.vertOf (M.α d) ≠ v`!
  have hcut_iff : ∀ d : D,
      (M.faceOf d ∈ F_keep ∨ ∃ t : Fin L, d = c' t) ↔ M.vertOf d ≠ v ∧ M.vertOf (M.α d) ≠ v := by
    intro d
    constructor
    · rintro (hkeep | ⟨t, rfl⟩)
      · refine ⟨fun hdv' => ?_, fun hαv' => ?_⟩
        · obtain ⟨j, hj⟩ := (hbij_v.2.2 d).mp (hdv'.trans hαdw_v.symm)
          have hdel : M.faceOf d ∈ F_del := by
            by_cases hjk : j.val < k - 1
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨⟨j.val, hjk⟩, Finset.mem_univ _, by simpa [z] using congrArg M.faceOf hj⟩)
            · have hjeq : j.val = k - 1 := by omega
              rw [← hj, hjeq, hdv_σ, hdv_f]; exact Finset.mem_insert_self _ _
          exact (Finset.mem_sdiff.mp hkeep).2 hdel
        · obtain ⟨j, hj⟩ := (hbij_v.2.2 (M.α d)).mp (hαv'.trans hαdw_v.symm)
          have hdel : M.faceOf d ∈ F_del := by
            by_cases hj0 : j.val = 0
            · have : d = dw := M.α.injective (hj.symm.trans (by rw [hj0]; simp))
              rw [this, hdw_f]; exact Finset.mem_insert_self _ _
            · let jp : Fin (k - 1) := ⟨j.val - 1, by omega⟩
              have hσjp : M.σ (z jp) = M.α d := by
                change M.σ ((M.σ ^ (j.val - 1)) (M.α dw)) = M.α d
                rw [← Equiv.Perm.mul_apply, ← pow_succ', show j.val - 1 + 1 = j.val by omega, hj]
              have hφ2 := (inner_tri_step hNT (hz_f_ne jp)).1
              rw [hσjp, M.α_invol] at hφ2
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨jp, Finset.mem_univ _, by rw [← hφ2, M.faceOf_φ, M.faceOf_φ]⟩)
          exact (Finset.mem_sdiff.mp hkeep).2 hdel
      · exact hc'_not_v t
    · rintro ⟨hdv', hαv'⟩
      by_cases hc : ∃ t : Fin L, d = c' t
      · exact Or.inr hc
      · left
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hdel => ?_⟩
        rcases Finset.mem_insert.mp hdel with hf0 | himg
        · obtain ⟨r, hr⟩ := hφ_cov_f0 d hf0
          by_cases hr2 : r.val < m - 2
          · exact hc ⟨⟨r.val, by omega⟩, by simp [c', hr2, hr]⟩
          · have hrv : r.val = m - 2 ∨ r.val = m - 1 := by omega
            rcases hrv with h2 | h1
            · exact hαv' (by rw [← hr, h2, hdw_pow, hαdw_v])
            · exact hdv' (by rw [← hr, h1, hdv_pow])
        · rcases Finset.mem_image.mp himg with ⟨j, _, hfj⟩
          rcases hface_z_darts j d hfj.symm with h | h | h
          · exact hdv' (h ▸ hz_v j)
          · refine hc ⟨⟨(m - 2) + j.val, by omega⟩, ?_⟩
            simp only [c', show ¬ (m - 2) + j.val < m - 2 by omega, ↓reduceDIte]
            have hj_eq : (⟨(m - 2) + j.val - (m - 2), by omega⟩ : Fin (k - 1)) = j :=
              Fin.ext (Nat.add_sub_cancel_left (m - 2) j.val)
            rw [hj_eq, h]
          · exact hαv' (by rw [h, M.α_invol, M.vertOf_σ]; exact hz_v j)
  -- Vertex embedding `ι : M'.Vertex → M.Vertex` hits EVERY vertex `≠ v`!
  let ι : M'.Vertex → M.Vertex :=
    Quotient.lift (fun x => M.vertOf x.1) fun x y h => (hP'.2.1 x y).mp (orbitOf_eq_iff.mpr h)
  have hι_inj : Function.Injective ι := fun u₁ u₂ h => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ u₁
    obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ u₂
    exact (hP'.2.1 x y).mpr h
  have hι_ne_v : ∀ u' : M'.Vertex, ι u' ≠ v := fun u' => by
    obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ u'
    exact ((hcut_iff x.1).mp x.2).1
  have hι_cov : ∀ u : M.Vertex, u ≠ v → ∃ u' : M'.Vertex, ι u' = u := by
    intro u huv
    by_cases hadj : M.toSimpleGraph.Adj v u
    · obtain ⟨_, d, hdv', hdu⟩ := hadj
      obtain ⟨j, hj⟩ := (hbij_v.2.2 d).mp (hdv'.trans hαdw_v.symm)
      by_cases hjk : j.val < k - 1
      · let t : Fin L := ⟨(m - 2) + j.val, by omega⟩
        refine ⟨M'.vertOf ⟨c' t, Or.inr ⟨t, rfl⟩⟩, ?_⟩
        change M.vertOf (c' t) = u
        simp only [c', t, show ¬ (m - 2) + j.val < m - 2 by omega, ↓reduceDIte]
        have hj_eq : (⟨(m - 2) + j.val - (m - 2), by omega⟩ : Fin (k - 1)) = ⟨j.val, hjk⟩ :=
          Fin.ext (Nat.add_sub_cancel_left (m - 2) j.val)
        rw [hj_eq, hb_vert]
        change M.vertOf (M.α ((M.σ ^ j.val) (M.α dw))) = u
        rw [hj, hdu]
      · have hjeq : j.val = k - 1 := by omega
        have hdeq : d = dv := hj.symm.trans (by rw [hjeq, hdv_σ])
        refine ⟨M'.vertOf d₁', ?_⟩
        change M.vertOf d₁'.1 = u
        rw [hd₁'_val, ← hαdv_v, ← hdeq, hdu]
    · obtain ⟨d, hdu⟩ := orbitOf_surjective M.σ u
      have hαne : M.vertOf (M.α d) ≠ v := fun h =>
        hadj ⟨huv.symm, M.α d, h, by rw [M.α_invol]; exact hdu⟩
      have hdv_ne : M.vertOf d ≠ v := fun h => huv (hdu.symm.trans h)
      have hmem : M.faceOf d ∈ F_keep ∨ ∃ t : Fin L, d = c' t :=
        (hcut_iff d).mpr ⟨hdv_ne, hαne⟩
      exact ⟨M'.vertOf ⟨d, hmem⟩, hdu⟩
  -- Compute exact `V'`, `E'`, `F'` to get `M'.eulerChar = 2` (`M'.IsPlanarMap`)!
  have hV' : M'.numVertices + 1 = M.numVertices := by
    have himg : (Finset.univ : Finset M'.Vertex).image ι = (Finset.univ : Finset M.Vertex).erase v := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun ⟨u', hu'⟩ => hu' ▸ hι_ne_v u', fun h => hι_cov u h⟩
    have hcard := Finset.card_image_of_injective (Finset.univ : Finset M'.Vertex) hι_inj
    rw [himg, Finset.card_erase_of_mem (Finset.mem_univ v)] at hcard
    change M.numVertices - 1 = M'.numVertices at hcard
    have hVpos : 1 ≤ M.numVertices := by omega
    omega
  have hE' : M'.numEdges + k = M.numEdges := by
    let Sv : Finset D := Finset.univ.filter fun d => M.vertOf d = v ∨ M.vertOf (M.α d) = v
    let S1 : Finset D := Finset.univ.filter fun d => M.vertOf d = v
    let S2 : Finset D := Finset.univ.filter fun d => M.vertOf (M.α d) = v
    have hSv_eq : Sv = S1 ∪ S2 := by ext d; simp [Sv, S1, S2]
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro d h1 h2
      exact hNT.simple.1 d ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hS2_card : S2.card = k := by
      have : S2 = S1.image M.α := by
        ext d; simp only [S1, S2, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨M.α d, h, M.α_invol d⟩, fun ⟨z, hz, hEq⟩ => by rw [← hEq, M.α_invol]; exact hz⟩
      rw [this, Finset.card_image_of_injective _ M.α.injective]; rfl
    have hSv_card : Sv.card = 2 * k := by
      rw [hSv_eq, Finset.card_union_of_disjoint hdisj, hS2_card]; change k + k = 2 * k; omega
    have hD' : Fintype.card (CutDart M c' F_keep) + 2 * k = Fintype.card D := by
      have hc1 : Fintype.card (CutDart M c' F_keep) =
          (Finset.univ.filter fun d : D => M.vertOf d ≠ v ∧ M.vertOf (M.α d) ≠ v).card := by
        rw [Fintype.card_subtype]
        congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcut_iff d
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
        (p := fun d : D => M.vertOf d = v ∨ M.vertOf (M.α d) = v)
      have hneg : (Finset.univ.filter fun d : D => ¬ (M.vertOf d = v ∨ M.vertOf (M.α d) = v)) =
          Finset.univ.filter fun d : D => M.vertOf d ≠ v ∧ M.vertOf (M.α d) ≠ v := by
        ext d; simp [not_or]
      rw [hneg, ← hc1] at hcomp
      change Sv.card + Fintype.card (CutDart M c' F_keep) = Fintype.card D at hcomp
      omega
    have h1 := M'.two_mul_numEdges_eq_card
    have h2 := M.two_mul_numEdges_eq_card
    omega
  have hF' : M'.numFaces + k = M.numFaces + 1 := by
    have h1 : M'.numFaces = F_keep.card + 1 := hP'.2.2.2.2.2.2.2.2
    have h2 : F_keep.card + F_del.card = M.numFaces := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F_del)
      change F_keep.card + F_del.card = M.numFaces at this
      exact this
    omega
  have hP'_planar : M'.IsPlanarMap := by
    have hχM : M.eulerChar = 2 := by
      have hP_eq : M.eulerChar = 2 * (M.numComps : ℤ) := hNT.planar
      rw [hNT.connected] at hP_eq; omega
    unfold CombMap.IsPlanarMap CombMap.eulerChar at hχM ⊢
    rw [hP'.2.2.2.1]; omega
  have hNT' : IsNearTriangulation M' f₀' :=
    { planar := hP'_planar
      simple := hP'.2.2.1 hNT.simple
      connected := hP'.2.2.2.1
      outerDeg_ge_three := by rw [hP'.2.2.2.2.2.1]; exact hL3
      outer_simple := hP'.2.2.2.2.2.2.1
      inner_tri := fun f hf => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M'.φ f
        have h := hP'.2.2.2.2.2.2.2.1 x hf
        change M'.faceDeg (M'.faceOf x) = 3
        rw [h.2]
        have hf0_ne : M.faceOf x.1 ≠ f₀ := fun heq =>
          (Finset.mem_sdiff.mp h.1).2 (heq ▸ Finset.mem_insert_self _ _)
        exact hNT.inner_tri (M.faceOf x.1) hf0_ne }
  -- Package all conclusions!
  refine ⟨hv_ne1, hv_ne2, hv_out,
    CutDart M c' F_keep, inferInstance, inferInstance, M', f₀', ι, d₁',
    hNT', hV', hι_inj, hι_ne_v, hι_cov, rfl,
    by change M.vertOf d₁'.1 = M.vertOf d₁; rw [hd₁'_val],
    by change M.vertOf (M'.α d₁').1 = M.vertOf (M.α d₁); rw [hP'.1 d₁', hd₁'_val],
    ?_, ?_, ?_, ?_⟩
  · intro u' w' ⟨hne, d, hdu, hdw'⟩
    have hmem : M.faceOf d ∈ F_keep ∨ ∃ t : Fin L, d = c' t :=
      (hcut_iff d).mpr ⟨hdu ▸ hι_ne_v u', hdw' ▸ hι_ne_v w'⟩
    let x : CutDart M c' F_keep := ⟨d, hmem⟩
    refine ⟨fun h => hne (congrArg ι h), x, hι_inj hdu, hι_inj ?_⟩
    change M.vertOf (M'.α x).1 = ι w'
    rw [hP'.1 x]; exact hdw'
  · intro u hadj hu1 huw
    obtain ⟨_, d, hdv', hdu⟩ := hadj
    obtain ⟨j, hj⟩ := (hbij_v.2.2 d).mp (hdv'.trans hαdw_v.symm)
    have hj_ne0 : j.val ≠ 0 := fun h0 => huw (by
      rw [← hdu, ← hj, h0]; simp only [pow_zero, Equiv.Perm.coe_one, id_eq, M.α_invol]; rfl)
    have hj_ne_last : j.val ≠ k - 1 := fun hl => hu1 (by
      rw [← hdu, ← hj, hl, hdv_σ, hαdv_v])
    have hj_lt_k : j.val < k := by rw [← hsz_v]; exact j.isLt
    have hjk : j.val < k - 1 := by omega
    have hu_eq : u = M.vertOf (b ⟨j.val, hjk⟩) := by
      rw [hb_vert, ← hdu]; congr 2; exact hj.symm
    rw [hu_eq]
    exact hb_interior ⟨j.val, hjk⟩ (by dsimp only; omega)
  · intro u' hu'
    obtain ⟨x, hxf, hxv⟩ := mem_outerVerts.mp hu'
    obtain ⟨t, ht⟩ := (hP'.2.2.2.2.1 x).mp hxf
    rw [← hxv]
    change M.vertOf x.1 ∈ outerVerts M f₀ ∨
      (M.toSimpleGraph.Adj v (M.vertOf x.1) ∧ M.vertOf x.1 ≠ M.vertOf d₁ ∧ M.vertOf x.1 ≠ w)
    rw [ht]
    by_cases hlt : t.val < m - 2
    · left; dsimp only [c']; rw [dite_eq_left hlt]
      exact mem_outerVerts.mpr ⟨(M.φ ^ t.val) d₁, (faceOf_φ_pow M d₁ t.val).trans hd₁, rfl⟩
    · let jj : Fin (k - 1) := ⟨t.val - (m - 2), by omega⟩
      dsimp only [c']; rw [dite_eq_right hlt]
      by_cases hj0 : jj.val = 0
      · left
        have hb0 : M.vertOf (b jj) = w := by
          rw [hb_vert jj]
          change M.vertOf (M.α ((M.σ ^ jj.val) (M.α dw))) = w
          rw [hj0]; simp [M.α_invol, w]
        rw [hb0]; exact mem_outerVerts.mpr ⟨dw, hdw_f, rfl⟩
      · right
        have hnot_out := hb_interior jj (by omega)
        refine ⟨⟨fun h => hNT.simple.1 (z jj) ((hz_v jj).trans (h.trans (hb_vert jj))),
            z jj, hz_v jj, (hb_vert jj).symm⟩,
          fun h => hnot_out (h ▸ mem_outerVerts.mpr ⟨d₁, hd₁, rfl⟩),
          fun h => hnot_out (h ▸ mem_outerVerts.mpr ⟨dw, hdw_f, rfl⟩)⟩
  · intro u' hu'
    refine ⟨fun hout => ?_, fun hadj => ?_⟩
    · obtain ⟨d, hdf, hdu⟩ := mem_outerVerts.mp hout
      obtain ⟨r, hr⟩ := hφ_cov_f0 d hdf
      apply hu'
      by_cases hr2 : r.val < m - 2
      · let t : Fin L := ⟨r.val, by omega⟩
        refine mem_outerVerts.mpr ⟨⟨c' t, Or.inr ⟨t, rfl⟩⟩,
          (hP'.2.2.2.2.1 _).mpr ⟨t, rfl⟩, hι_inj ?_⟩
        change M.vertOf (c' t) = ι u'
        simp only [c', t, hr2, ↓reduceDIte, hr, hdu]
      · have hrv : r.val = m - 2 ∨ r.val = m - 1 := by omega
        rcases hrv with h2 | h1
        · let t : Fin L := ⟨m - 2, by omega⟩
          refine mem_outerVerts.mpr ⟨⟨c' t, Or.inr ⟨t, rfl⟩⟩,
            (hP'.2.2.2.2.1 _).mpr ⟨t, rfl⟩, hι_inj ?_⟩
          change M.vertOf (c' t) = ι u'
          simp only [c', t, lt_irrefl, ↓reduceDIte]
          have h0 : (⟨m - 2 - (m - 2), by omega⟩ : Fin (k - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (Nat.sub_self (m - 2))
          rw [h0, hb_vert]
          change M.vertOf (M.α (M.α dw)) = ι u'
          rw [M.α_invol, ← hdw_pow, ← h2, hr, hdu]
        · exact (hι_ne_v u' (hdu.symm.trans (by rw [← hr, h1, hdv_pow]))).elim
    · obtain ⟨_, d, hdv', hdu⟩ := hadj
      obtain ⟨j, hj⟩ := (hbij_v.2.2 d).mp (hdv'.trans hαdw_v.symm)
      apply hu'
      by_cases hjk : j.val < k - 1
      · let t : Fin L := ⟨(m - 2) + j.val, by omega⟩
        refine mem_outerVerts.mpr ⟨⟨c' t, Or.inr ⟨t, rfl⟩⟩,
          (hP'.2.2.2.2.1 _).mpr ⟨t, rfl⟩, hι_inj ?_⟩
        change M.vertOf (c' t) = ι u'
        simp only [c', t, show ¬ (m - 2) + j.val < m - 2 by omega, ↓reduceDIte]
        have hj_eq : (⟨(m - 2) + j.val - (m - 2), by omega⟩ : Fin (k - 1)) = ⟨j.val, hjk⟩ :=
          Fin.ext (Nat.add_sub_cancel_left (m - 2) j.val)
        rw [hj_eq, hb_vert]
        change M.vertOf (M.α ((M.σ ^ j.val) (M.α dw))) = ι u'
        rw [hj, hdu]
      · have hjeq : j.val = k - 1 := by omega
        refine mem_outerVerts.mpr ⟨d₁', rfl, hι_inj ?_⟩
        change M.vertOf d₁'.1 = ι u'
        rw [hd₁'_val, ← hαdv_v, ← hdv_σ, ← hjeq, hj, hdu]

/-- **Planar Near-Triangulation Inductive List-Coloring Theorem (1994):**
For EVERY planar near-triangulation `(M, f₀)` with preassigned distinct colors `c₁ ≠ c₂` on two
adjacent outer vertices `v₁ = M.vertOf d₁`, `v₂ = M.vertOf (M.α d₁)` (`M.faceOf d₁ = f₀`), and
EVERY list assignment `L` giving size `≥ 3` to all other outer vertices and size `≥ 5` to all
interior vertices, there exists a proper `L`-list-coloring extending `(c₁, c₂)`. -/
theorem planar_nearTriangulation_listColorable {D : Type u} [Fintype D] [DecidableEq D]
    {C : Type v} [DecidableEq C]
    (M : CombMap D) (f₀ : M.Face) (hNT : IsNearTriangulation M f₀)
    (d₁ : D) (hd₁ : M.faceOf d₁ = f₀)
    (L : M.Vertex → Finset C) (c₁ c₂ : C) (hc₁₂ : c₁ ≠ c₂)
    (hL_outer : ∀ v ∈ outerVerts M f₀, v ≠ M.vertOf d₁ → v ≠ M.vertOf (M.α d₁) → 3 ≤ (L v).card)
    (hL_inner : ∀ v : M.Vertex, v ∉ outerVerts M f₀ → 5 ≤ (L v).card) :
    ∃ col : M.Vertex → C,
      col (M.vertOf d₁) = c₁ ∧
      col (M.vertOf (M.α d₁)) = c₂ ∧
      (∀ v : M.Vertex, v ≠ M.vertOf d₁ → v ≠ M.vertOf (M.α d₁) → col v ∈ L v) ∧
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → col u ≠ col v) := by
  suffices hInd : ∀ (n : ℕ) {D₀ : Type u} [Fintype D₀] [DecidableEq D₀]
      (M₀ : CombMap D₀) (f₀' : M₀.Face),
      M₀.numVertices = n → IsNearTriangulation M₀ f₀' →
      ∀ (d : D₀), M₀.faceOf d = f₀' →
      ∀ (L₀ : M₀.Vertex → Finset C) (a₁ a₂ : C), a₁ ≠ a₂ →
      (∀ v ∈ outerVerts M₀ f₀', v ≠ M₀.vertOf d → v ≠ M₀.vertOf (M₀.α d) → 3 ≤ (L₀ v).card) →
      (∀ v : M₀.Vertex, v ∉ outerVerts M₀ f₀' → 5 ≤ (L₀ v).card) →
      ∃ col : M₀.Vertex → C,
        col (M₀.vertOf d) = a₁ ∧
        col (M₀.vertOf (M₀.α d)) = a₂ ∧
        (∀ v : M₀.Vertex, v ≠ M₀.vertOf d → v ≠ M₀.vertOf (M₀.α d) → col v ∈ L₀ v) ∧
        (∀ u v : M₀.Vertex, M₀.toSimpleGraph.Adj u v → col u ≠ col v) from
    hInd M.numVertices M f₀ rfl hNT d₁ hd₁ L c₁ c₂ hc₁₂ hL_outer hL_inner
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D₀ _ _ M₀ f₀' hVeq hNT₀ d hd L₀ a₁ a₂ ha₁₂ hLo hLi
    have hVge3 : 3 ≤ M₀.numVertices := by
      have h1 : (outerVerts M₀ f₀').card ≤ M₀.numVertices := Finset.card_le_univ _
      rw [hNT₀.outerVerts_card] at h1
      exact hNT₀.outerDeg_ge_three.trans h1
    by_cases hV3 : M₀.numVertices ≤ 3
    · -- Base case: `M₀.numVertices = 3` (all 3 vertices lie on `f₀'`).
      have hcard_eq : (outerVerts M₀ f₀').card = M₀.numVertices := by
        rw [hNT₀.outerVerts_card]
        have h1 : (outerVerts M₀ f₀').card ≤ M₀.numVertices := Finset.card_le_univ _
        rw [hNT₀.outerVerts_card] at h1
        have h2 := hNT₀.outerDeg_ge_three
        omega
      have hall_out : ∀ v : M₀.Vertex, v ∈ outerVerts M₀ f₀' := fun v => by
        rw [Finset.eq_univ_of_card _ hcard_eq]; exact Finset.mem_univ v
      have hthird : ∀ v : M₀.Vertex, v ≠ M₀.vertOf d → v ≠ M₀.vertOf (M₀.α d) →
          ∃ c ∈ L₀ v, c ≠ a₁ ∧ c ≠ a₂ := by
        intro v hv1 hv2
        have hcard3 : 3 ≤ (L₀ v).card := hLo v (hall_out v) hv1 hv2
        have hlt : ({a₁, a₂} : Finset C).card < (L₀ v).card := by
          have := Finset.card_le_two (a := a₁) (b := a₂); omega
        obtain ⟨c, hcL, hcNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨c, hcL, fun h => hcNot (by simp [h]), fun h => hcNot (by simp [h])⟩
      let col : M₀.Vertex → C := fun v =>
        if h1 : v = M₀.vertOf d then a₁
        else if h2 : v = M₀.vertOf (M₀.α d) then a₂
        else (hthird v h1 h2).choose
      have hne_d : M₀.vertOf d ≠ M₀.vertOf (M₀.α d) := hNT₀.simple.1 d
      refine ⟨col, by simp [col], by simp [col, hne_d.symm], fun v hv1 hv2 => ?_, fun u v huv => ?_⟩
      · dsimp only [col]; rw [dite_eq_right hv1, dite_eq_right hv2]; exact (hthird v hv1 hv2).choose_spec.1
      · have hne_uv : u ≠ v := M₀.toSimpleGraph.ne_of_adj huv
        dsimp only [col]
        by_cases hu1 : u = M₀.vertOf d
        · by_cases hv1 : v = M₀.vertOf d
          · exact (hne_uv (hu1.trans hv1.symm)).elim
          · by_cases hv2 : v = M₀.vertOf (M₀.α d)
            · rw [dite_eq_left hu1, dite_eq_right hv1, dite_eq_left hv2]; exact ha₁₂
            · rw [dite_eq_left hu1, dite_eq_right hv1, dite_eq_right hv2]
              exact (hthird v hv1 hv2).choose_spec.2.1.symm
        · by_cases hu2 : u = M₀.vertOf (M₀.α d)
          · by_cases hv1 : v = M₀.vertOf d
            · rw [dite_eq_right hu1, dite_eq_left hu2, dite_eq_left hv1]; exact ha₁₂.symm
            · by_cases hv2 : v = M₀.vertOf (M₀.α d)
              · exact (hne_uv (hu2.trans hv2.symm)).elim
              · rw [dite_eq_right hu1, dite_eq_left hu2, dite_eq_right hv1, dite_eq_right hv2]
                exact (hthird v hv1 hv2).choose_spec.2.2.symm
          · by_cases hv1 : v = M₀.vertOf d
            · rw [dite_eq_right hu1, dite_eq_right hu2, dite_eq_left hv1]
              exact (hthird u hu1 hu2).choose_spec.2.1
            · by_cases hv2 : v = M₀.vertOf (M₀.α d)
              · rw [dite_eq_right hu1, dite_eq_right hu2, dite_eq_right hv1, dite_eq_left hv2]
                exact (hthird u hu1 hu2).choose_spec.2.2
              · exfalso
                -- Three distinct vertices `{M₀.vertOf d, M₀.vertOf (M₀.α d), u, v}` would give `numVertices ≥ 4`!
                have h4 : 4 ≤ ({M₀.vertOf d, M₀.vertOf (M₀.α d), u, v} : Finset M₀.Vertex).card := by
                  rw [Finset.card_insert_of_notMem (by simp [hne_d, Ne.symm hu1, Ne.symm hv1]),
                    Finset.card_insert_of_notMem (by simp [Ne.symm hu2, Ne.symm hv2]),
                    Finset.card_pair hne_uv]
                have hle : ({M₀.vertOf d, M₀.vertOf (M₀.α d), u, v} : Finset M₀.Vertex).card ≤ M₀.numVertices :=
                  Finset.card_le_univ _
                omega
    · -- Inductive step: `4 ≤ M₀.numVertices`.
      have hV4 : 4 ≤ M₀.numVertices := by omega
      by_cases hchord : ∃ e : D₀,
          M₀.vertOf e ∈ outerVerts M₀ f₀' ∧ M₀.vertOf (M₀.α e) ∈ outerVerts M₀ f₀' ∧
          M₀.faceOf e ≠ f₀' ∧ M₀.faceOf (M₀.α e) ≠ f₀'
      · -- Case 1: Outer cycle has a chord `e`! Split via Lemma 4A and color side 1 then side 2!
        obtain ⟨e, hex, hey, hef1, hef2⟩ := hchord
        obtain ⟨D₁, _, _, M₁, f₁, D₂, _, _, M₂, f₂, ι₁, ι₂, d₁', e₂,
          hNT1, hNT2, hV1_lt, hV2_lt, hι₁_inj, hι₂_inj, hd₁'f, hd₁'v1, hd₁'v2,
          he₂f, ⟨x₁, y₁, hxy1, hx1_eq, hy1_eq⟩, hVcov, hEcov, hInter,
          hO1_in, hO1_out, hO2_in, hO2_avoid, hO2_out⟩ :=
          nearTriangulation_chord_split M₀ f₀' hNT₀ d hd e hex hey hef1 hef2
        obtain ⟨col₁, hcol₁_1, hcol₁_2, hcol₁_L, hcol₁_adj⟩ :=
          ih M₁.numVertices (hVeq ▸ hV1_lt) M₁ f₁ rfl hNT1 d₁' hd₁'f
            (fun v₁ => L₀ (ι₁ v₁)) a₁ a₂ ha₁₂
            (fun v₁ hv₁ h1 h2 => hLo (ι₁ v₁) (hO1_in v₁ hv₁)
              (fun h => h1 (hι₁_inj (h.trans hd₁'v1.symm)))
              (fun h => h2 (hι₁_inj (h.trans hd₁'v2.symm))))
            (fun v₁ hv₁ => hLi (ι₁ v₁) (hO1_out v₁ hv₁))
        have hcol_xy_ne : col₁ x₁ ≠ col₁ y₁ := hcol₁_adj x₁ y₁ hxy1
        obtain ⟨col₂, hcol₂_1, hcol₂_2, hcol₂_L, hcol₂_adj⟩ :=
          ih M₂.numVertices (hVeq ▸ hV2_lt) M₂ f₂ rfl hNT2 e₂ he₂f
            (fun v₂ => L₀ (ι₂ v₂)) (col₁ x₁) (col₁ y₁) hcol_xy_ne
            (fun v₂ hv₂ h1 h2 =>
              have ⟨hn1, hn2⟩ := hO2_avoid v₂ hv₂ h1 h2
              hLo (ι₂ v₂) (hO2_in v₂ hv₂) hn1 hn2)
            (fun v₂ hv₂ => hLi (ι₂ v₂) (hO2_out v₂ hv₂))
        -- Glue `col₁` and `col₂` along `{x, y}`!
        have hagree : ∀ (v₁ : M₁.Vertex) (v₂ : M₂.Vertex), ι₁ v₁ = ι₂ v₂ → col₁ v₁ = col₂ v₂ := by
          intro v₁ v₂ hEq
          rcases hInter v₁ v₂ hEq with h1 | h2
          · have hv₂ : v₂ = M₂.vertOf e₂ := hι₂_inj h1
            have hv₁ : v₁ = x₁ := hι₁_inj (hEq.trans (h1.trans hx1_eq.symm))
            rw [hv₁, hv₂, hcol₂_1]
          · have hv₂ : v₂ = M₂.vertOf (M₂.α e₂) := hι₂_inj h2
            have hv₁ : v₁ = y₁ := hι₁_inj (hEq.trans (h2.trans hy1_eq.symm))
            rw [hv₁, hv₂, hcol₂_2]
        let col : M₀.Vertex → C := fun v =>
          if h1 : ∃ v₁ : M₁.Vertex, ι₁ v₁ = v then col₁ h1.choose
          else col₂ ((hVcov v).resolve_left h1).choose
        have hcol_eq1 : ∀ v₁ : M₁.Vertex, col (ι₁ v₁) = col₁ v₁ := fun v₁ => by
          have hex1 : ∃ u₁ : M₁.Vertex, ι₁ u₁ = ι₁ v₁ := ⟨v₁, rfl⟩
          dsimp only [col]; rw [dite_eq_left hex1]
          exact congrArg col₁ (hι₁_inj hex1.choose_spec)
        have hcol_eq2 : ∀ v₂ : M₂.Vertex, col (ι₂ v₂) = col₂ v₂ := fun v₂ => by
          by_cases hex1 : ∃ u₁ : M₁.Vertex, ι₁ u₁ = ι₂ v₂
          · dsimp only [col]; rw [dite_eq_left hex1]
            exact hagree hex1.choose v₂ hex1.choose_spec
          · dsimp only [col]; rw [dite_eq_right hex1]
            exact congrArg col₂ (hι₂_inj ((hVcov (ι₂ v₂)).resolve_left hex1).choose_spec)
        refine ⟨col, ?_, ?_, ?_, ?_⟩
        · rw [← hd₁'v1, hcol_eq1, hcol₁_1]
        · rw [← hd₁'v2, hcol_eq1, hcol₁_2]
        · intro v hv1 hv2
          rcases hVcov v with ⟨v₁, rfl⟩ | ⟨v₂, rfl⟩
          · rw [hcol_eq1]
            exact hcol₁_L v₁ (fun h => hv1 (by rw [h, hd₁'v1])) (fun h => hv2 (by rw [h, hd₁'v2]))
          · rw [hcol_eq2]
            by_cases heq1 : v₂ = M₂.vertOf e₂
            · rw [heq1, hcol₂_1, ← hx1_eq]
              exact hcol₁_L x₁ (fun h => hv1 (by rw [heq1, ← hx1_eq, h, hd₁'v1]))
                (fun h => hv2 (by rw [heq1, ← hx1_eq, h, hd₁'v2]))
            · by_cases heq2 : v₂ = M₂.vertOf (M₂.α e₂)
              · rw [heq2, hcol₂_2, ← hy1_eq]
                exact hcol₁_L y₁ (fun h => hv1 (by rw [heq2, ← hy1_eq, h, hd₁'v1]))
                  (fun h => hv2 (by rw [heq2, ← hy1_eq, h, hd₁'v2]))
              · exact hcol₂_L v₂ heq1 heq2
        · intro u v huv
          rcases hEcov u v huv with ⟨u₁, v₁, rfl, rfl, hadj1⟩ | ⟨u₂, v₂, rfl, rfl, hadj2⟩
          · rw [hcol_eq1, hcol_eq1]; exact hcol₁_adj u₁ v₁ hadj1
          · rw [hcol_eq2, hcol_eq2]; exact hcol₂_adj u₂ v₂ hadj2
      · -- Case 2: No chord! Delete outer neighbor `v` of `M₀.vertOf d` via Lemma 4B!
        push Not at hchord
        have hno_chord : ∀ e : D₀,
            M₀.vertOf e ∈ outerVerts M₀ f₀' → M₀.vertOf (M₀.α e) ∈ outerVerts M₀ f₀' →
            M₀.faceOf e = f₀' ∨ M₀.faceOf (M₀.α e) = f₀' := fun e hx hy => by
          by_contra hnot; push Not at hnot; exact hnot.2 (hchord e hx hy hnot.1)
        obtain ⟨hv_ne1, hv_ne2, hv_out, D', _, _, M', f₀'', ι, d₁',
          hNT', hV'_eq, hι_inj, hι_ne_v, hι_cov, hd₁'f, hd₁'v1, hd₁'v2,
          hE_lift, hnbr_inner, hO'_in, hO'_out⟩ :=
          nearTriangulation_delete_outer_vertex M₀ f₀' hNT₀ hV4 d hd hno_chord
        let v := M₀.vertOf (M₀.φ⁻¹ d)
        let w := M₀.vertOf (M₀.φ⁻¹ (M₀.φ⁻¹ d))
        -- Choose two distinct colors `x, y ∈ (L₀ v).erase a₁`!
        have hLv3 : 3 ≤ (L₀ v).card := hLo v hv_out hv_ne1 hv_ne2
        have herase_ge2 : 2 ≤ ((L₀ v).erase a₁).card := by
          have := Finset.pred_card_le_card_erase (s := L₀ v) (a := a₁); omega
        obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < ((L₀ v).erase a₁).card)
        have hxL : x ∈ L₀ v := Finset.erase_subset a₁ _ hx
        have hyL : y ∈ L₀ v := Finset.erase_subset a₁ _ hy
        have hxa1 : x ≠ a₁ := (Finset.mem_erase.mp hx).1
        have hya1 : y ≠ a₁ := (Finset.mem_erase.mp hy).1
        -- Shrink lists by `{x, y}` on all interior neighbors of `v`!
        let L' : M'.Vertex → Finset C := fun u' =>
          if M₀.toSimpleGraph.Adj v (ι u') ∧ ι u' ≠ M₀.vertOf d ∧ ι u' ≠ w then
            ((L₀ (ι u')).erase x).erase y
          else L₀ (ι u')
        have hL'_outer : ∀ u' ∈ outerVerts M' f₀'',
            u' ≠ M'.vertOf d₁' → u' ≠ M'.vertOf (M'.α d₁') → 3 ≤ (L' u').card := by
          intro u' hu' h1 h2
          dsimp only [L']
          split_ifs with hadj
          · have h5 : 5 ≤ (L₀ (ι u')).card := hLi (ι u') (hnbr_inner (ι u') hadj.1 hadj.2.1 hadj.2.2)
            have h1e := Finset.pred_card_le_card_erase (s := L₀ (ι u')) (a := x)
            have h2e := Finset.pred_card_le_card_erase (s := (L₀ (ι u')).erase x) (a := y)
            omega
          · rcases hO'_in u' hu' with hout | hbad
            · exact hLo (ι u') hout (fun h => h1 (hι_inj (h.trans hd₁'v1.symm)))
                (fun h => h2 (hι_inj (h.trans hd₁'v2.symm)))
            · exact (hadj hbad).elim
        have hL'_inner : ∀ u' : M'.Vertex, u' ∉ outerVerts M' f₀'' → 5 ≤ (L' u').card := by
          intro u' hu'
          have ⟨hnot_out, hnot_adj⟩ := hO'_out u' hu'
          dsimp only [L']
          rw [ite_eq_right (fun h => hnot_adj h.1)]
          exact hLi (ι u') hnot_out
        obtain ⟨col', hcol'_1, hcol'_2, hcol'_L, hcol'_adj⟩ :=
          ih M'.numVertices (by omega) M' f₀'' rfl hNT' d₁' hd₁'f L' a₁ a₂ ha₁₂ hL'_outer hL'_inner
        -- Find the preimage `w'` of `w` in `M'` (since `w ≠ v`!).
        have hw_ne_v : w ≠ v := by
          have hdv_f : M₀.faceOf (M₀.φ⁻¹ d) = f₀' := by
            have h := M₀.faceOf_φ (M₀.φ⁻¹ d); rw [perm_apply_inv] at h; exact h.symm.trans hd
          have hαdw : M₀.vertOf (M₀.α (M₀.φ⁻¹ (M₀.φ⁻¹ d))) = v := by
            rw [← vertOf_φ, perm_apply_inv]
          rw [← hαdw]; exact hNT₀.simple.1 (M₀.φ⁻¹ (M₀.φ⁻¹ d))
        obtain ⟨w', hw'⟩ := hι_cov w hw_ne_v
        let cv : C := if col' w' = x then y else x
        have hcv_L : cv ∈ L₀ v := by dsimp only [cv]; split_ifs <;> assumption
        have hcv_ne_a1 : cv ≠ a₁ := by dsimp only [cv]; split_ifs <;> assumption
        have hcv_ne_w : cv ≠ col' w' := by
          dsimp only [cv]; split_ifs with h
          · rw [h]; exact hxy_ne.symm
          · exact Ne.symm h
        have hcv_xy : cv = x ∨ cv = y := by dsimp only [cv]; split_ifs <;> simp
        let col : M₀.Vertex → C := fun u =>
          if hu : u = v then cv else col' (hι_cov u hu).choose
        have hcol_v : col v = cv := by simp [col]
        have hcol_ι : ∀ u' : M'.Vertex, col (ι u') = col' u' := fun u' => by
          have hne := hι_ne_v u'
          dsimp only [col]; rw [dite_eq_right hne]
          exact congrArg col' (hι_inj (hι_cov (ι u') hne).choose_spec)
        have hcol_w : col w = col' w' := by rw [← hw', hcol_ι]
        refine ⟨col, ?_, ?_, ?_, ?_⟩
        · rw [← hd₁'v1, hcol_ι, hcol'_1]
        · rw [← hd₁'v2, hcol_ι, hcol'_2]
        · intro u hu1 hu2
          by_cases huv : u = v
          · rwa [huv, hcol_v]
          · obtain ⟨u', rfl⟩ := hι_cov u huv
            rw [hcol_ι]
            have hmem := hcol'_L u' (fun h => hu1 (by rw [h, hd₁'v1]))
              (fun h => hu2 (by rw [h, hd₁'v2]))
            dsimp only [L'] at hmem
            split_ifs at hmem
            · exact Finset.erase_subset x _ (Finset.erase_subset y _ hmem)
            · exact hmem
        · intro u₁ u₂ hadj
          by_cases h1 : u₁ = v
          · subst h1
            have h2 : u₂ ≠ v := (M₀.toSimpleGraph.ne_of_adj hadj).symm
            rw [hcol_v]
            by_cases hu2_d : u₂ = M₀.vertOf d
            · rw [hu2_d, ← hd₁'v1, hcol_ι, hcol'_1]; exact hcv_ne_a1
            · by_cases hu2_w : u₂ = w
              · rw [hu2_w, hcol_w]; exact hcv_ne_w
              · obtain ⟨u₂', rfl⟩ := hι_cov u₂ h2
                rw [hcol_ι]
                have h2ne1 : u₂' ≠ M'.vertOf d₁' := fun h => hu2_d (by rw [h, hd₁'v1])
                have h2ne2 : u₂' ≠ M'.vertOf (M'.α d₁') := fun h => by
                  have hnot_out := hnbr_inner (ι u₂') hadj hu2_d hu2_w
                  rw [h, hd₁'v2] at hnot_out
                  exact hnot_out (mem_outerVerts.mpr ⟨M₀.φ d, (M₀.faceOf_φ d).trans hd, vertOf_φ M₀ d⟩)
                have hmem := hcol'_L u₂' h2ne1 h2ne2
                dsimp only [L'] at hmem
                rw [ite_eq_left ⟨hadj, hu2_d, hu2_w⟩] at hmem
                rcases hcv_xy with hcx | hcy
                · rw [hcx]; exact (Finset.mem_erase.mp (Finset.erase_subset y _ hmem)).1.symm
                · rw [hcy]; exact (Finset.mem_erase.mp hmem).1.symm
          · by_cases h2 : u₂ = v
            · subst h2
              rw [hcol_v]
              by_cases hu1_d : u₁ = M₀.vertOf d
              · rw [hu1_d, ← hd₁'v1, hcol_ι, hcol'_1]; exact hcv_ne_a1.symm
              · by_cases hu1_w : u₁ = w
                · rw [hu1_w, hcol_w]; exact hcv_ne_w.symm
                · obtain ⟨u₁', rfl⟩ := hι_cov u₁ h1
                  rw [hcol_ι]
                  have h1ne1 : u₁' ≠ M'.vertOf d₁' := fun h => hu1_d (by rw [h, hd₁'v1])
                  have h1ne2 : u₁' ≠ M'.vertOf (M'.α d₁') := fun h => by
                    have hnot_out := hnbr_inner (ι u₁') hadj.symm hu1_d hu1_w
                    rw [h, hd₁'v2] at hnot_out
                    exact hnot_out (mem_outerVerts.mpr ⟨M₀.φ d, (M₀.faceOf_φ d).trans hd, vertOf_φ M₀ d⟩)
                  have hmem := hcol'_L u₁' h1ne1 h1ne2
                  dsimp only [L'] at hmem
                  rw [ite_eq_left ⟨hadj.symm, hu1_d, hu1_w⟩] at hmem
                  rcases hcv_xy with hcx | hcy
                  · rw [hcx]; exact (Finset.mem_erase.mp (Finset.erase_subset y _ hmem)).1
                  · rw [hcy]; exact (Finset.mem_erase.mp hmem).1
            · obtain ⟨u₁', rfl⟩ := hι_cov u₁ h1
              obtain ⟨u₂', rfl⟩ := hι_cov u₂ h2
              rw [hcol_ι, hcol_ι]
              exact hcol'_adj u₁' u₂' (hE_lift u₁' u₂' hadj)

/-- Every connected simple planar combinatorial map is `5`-choosable. -/
theorem connected_simple_planar_five_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    IsKChoosable M.toSimpleGraph 5 := by
  by_cases hV5 : M.numVertices ≤ 5
  · exact isKChoosable_of_card_le M.toSimpleGraph hV5
  · have hV3 : 3 ≤ M.numVertices := by omega
    have hface3 := connected_simple_faceDeg_ge_three M hconn hS hV3
    let T := triangulateCombMap M
    have hT := triangulateCombMap_props M
    dsimp only at hT
    have hTP : T.IsPlanarMap := hT.2.2.2.2.2.1.mpr hP
    have hTS : T.IsSimpleMap := hT.2.2.2.2.2.2.1 hS hface3
    have hTC : T.numComps = 1 := hT.2.2.2.1.trans hconn
    obtain ⟨ι, hι_inj, hι_adj⟩ := hT.2.2.2.2.2.2.2
    have hT_choos : IsKChoosable T.toSimpleGraph 5 := by
      intro C _ L hL
      have hDne : Nonempty D := by
        by_contra hemp
        rw [not_nonempty_iff] at hemp
        have hV0 : M.numVertices = 0 := Fintype.card_eq_zero_iff.mpr
          ⟨fun v => let ⟨d, _⟩ := orbitOf_surjective M.σ v; hemp.elim d⟩
        omega
      obtain ⟨d₀⟩ := hDne
      let d₁ : D × Fin 9 := (d₀, ⟨0, by omega⟩)
      let f₀ : T.Face := T.faceOf d₁
      have hNT : IsNearTriangulation T f₀ :=
        IsNearTriangulation.of_triangulation hTP hTS hTC (triangulateCombMap_faceDeg M) f₀
      obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by have := hL (T.vertOf d₁); omega : 0 < (L (T.vertOf d₁)).card)
      have hL2_pos : 0 < ((L (T.vertOf (T.α d₁))).erase c₁).card := by
        have := Finset.pred_card_le_card_erase (s := L (T.vertOf (T.α d₁))) (a := c₁)
        have := hL (T.vertOf (T.α d₁)); omega
      obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp hL2_pos
      have hc₂L : c₂ ∈ L (T.vertOf (T.α d₁)) := Finset.erase_subset c₁ _ hc₂
      have hc₁₂ : c₁ ≠ c₂ := (Finset.mem_erase.mp hc₂).1.symm
      obtain ⟨col, h1, h2, hLcol, hadj⟩ :=
        planar_nearTriangulation_listColorable T f₀ hNT d₁ rfl L c₁ c₂ hc₁₂
          (fun v _ _ _ => by have := hL v; omega)
          (fun v _ => hL v)
      refine ⟨col, fun v => ?_, hadj⟩
      by_cases hv1 : v = T.vertOf d₁
      · rwa [hv1, h1]
      · by_cases hv2 : v = T.vertOf (T.α d₁)
        · rwa [hv2, h2]
        · exact hLcol v hv1 hv2
    exact hT_choos.of_inj_hom ι hι_inj hι_adj

/-- Every simple planar combinatorial map (connected or disconnected) is `5`-choosable. -/
theorem simple_planar_five_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    IsKChoosable M.toSimpleGraph 5 := by
  intro C _ L hL
  -- Color each connected component `M.compSub c` independently!
  have hcomp_col : ∀ c : M.Comp,
      ∃ col : (M.compSub c).Vertex → C,
        (∀ v : (M.compSub c).Vertex,
          col v ∈ L (M.vertOf (orbitOf_surjective (M.compSub c).σ v).choose.1)) ∧
        (∀ u v : (M.compSub c).Vertex, (M.compSub c).toSimpleGraph.Adj u v → col u ≠ col v) := by
    intro c
    let Mc := M.compSub c
    let Lc : Mc.Vertex → Finset C :=
      Quotient.lift (fun x => L (M.vertOf x.1)) fun x y h => by
        rw [(M.compSub_vertOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr h)]
    have hLc : ∀ v : Mc.Vertex, 5 ≤ (Lc v).card := fun v => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective Mc.σ v
      exact hL (M.vertOf x.1)
    obtain ⟨col, hcolL, hcolAdj⟩ :=
      connected_simple_planar_five_choosable Mc (M.compSub_numComps c)
        (M.isPlanarMap_compSub hP c) (M.isSimpleMap_compSub hS c) C Lc hLc
    refine ⟨col, fun v => ?_, hcolAdj⟩
    have hch := (orbitOf_surjective Mc.σ v).choose_spec
    have hmem := hcolL v
    have hLeq : Lc v = L (M.vertOf (orbitOf_surjective Mc.σ v).choose.1) := by
      conv_lhs => rw [← hch]
      rfl
    rwa [hLeq] at hmem
  let compOfV : M.Vertex → M.Comp :=
    Quotient.lift M.compOf fun x y h => M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ h)
  let liftV : ∀ v : M.Vertex, (M.compSub (compOfV v)).Vertex := fun v =>
    let d := (orbitOf_surjective M.σ v).choose
    (M.compSub (compOfV v)).vertOf ⟨d, by
      have hspec := (orbitOf_surjective M.σ v).choose_spec
      rw [← hspec]; rfl⟩
  let col : M.Vertex → C := fun v => (hcomp_col (compOfV v)).choose (liftV v)
  have hcol_comp : ∀ (c : M.Comp) (x : {z : D // M.compOf z = c}),
      col (M.vertOf x.1) = (hcomp_col c).choose ((M.compSub c).vertOf x) := by
    intro c x
    have aux : ∀ (c' : M.Comp) (v : M.Vertex) (hv : compOfV v = c')
        (hc : c' = c) (hv_x : v = M.vertOf x.1),
        let d := (orbitOf_surjective M.σ v).choose
        (hcomp_col c').choose ((M.compSub c').vertOf ⟨d, by
          have hspec : M.vertOf d = v := (orbitOf_surjective M.σ v).choose_spec
          rw [← hv, ← hspec]; rfl⟩) =
        (hcomp_col c).choose ((M.compSub c).vertOf x) := by
      intro c' v hv hc hv_x d
      subst hc
      exact congrArg (hcomp_col c').choose
        ((M.compSub_vertOf_eq_iff c' _ x).mpr ((orbitOf_surjective M.σ v).choose_spec.trans hv_x))
    exact aux (compOfV (M.vertOf x.1)) (M.vertOf x.1) rfl x.2 rfl
  refine ⟨col, fun v => ?_, fun u v huv => ?_⟩
  · have hmem := (hcomp_col (compOfV v)).choose_spec.1 (liftV v)
    have hch := (orbitOf_surjective (M.compSub (compOfV v)).σ (liftV v)).choose_spec
    have hveq : M.vertOf (orbitOf_surjective (M.compSub (compOfV v)).σ (liftV v)).choose.1 = v := by
      have h1 := (M.compSub_vertOf_eq_iff (compOfV v) _ _).mp hch
      exact h1.trans (orbitOf_surjective M.σ v).choose_spec
    rwa [hveq] at hmem
  · obtain ⟨hne, d, rfl, rfl⟩ := huv
    let c := M.compOf d
    let x : {z : D // M.compOf z = c} := ⟨d, rfl⟩
    let y : {z : D // M.compOf z = c} := ⟨M.α d, M.compOf_α d⟩
    rw [hcol_comp c x, hcol_comp c y]
    refine (hcomp_col c).choose_spec.2 ((M.compSub c).vertOf x) ((M.compSub c).vertOf y) ?_
    refine ⟨fun h => hne ((M.compSub_vertOf_eq_iff c x y).mp h), x, rfl, rfl⟩

/-- **Planar 5-Choosability Theorem (1994) — All Finite Planar Combinatorial Maps:**
EVERY finite planar combinatorial map `M : CombMap D` (allowing loops, parallel edges, and
multiple connected components — purely combinatorial proof!) has `IsKChoosable M.toSimpleGraph 5`. -/
theorem planar_combMap_five_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) :
    IsKChoosable M.toSimpleGraph 5 := by
  -- Transport `M` into `Type 0` via `Fintype.equivFin D` so `simplify_planar_map` applies.
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let M0 := combMapTransport M eD
  have hM0 := combMapTransport_props M eD
  dsimp only at hM0
  have hP0 : M0.IsPlanarMap := hM0.2.2.2.2.1.mpr hP
  obtain ⟨iso⟩ := hM0.2.2.2.2.2.2
  have hM0_choos : IsKChoosable M0.toSimpleGraph 5 := by
    intro C _ L hL
    obtain ⟨D', _, _, M', ι, hP', hS', _, hι_inj, hι_adj, hι_cov⟩ :=
      simplify_planar_map M0 hP0
    obtain ⟨col', hcol'L, hcol'Adj⟩ :=
      simple_planar_five_choosable M' hP' hS' C (fun v' => L (ι v')) (fun v' => hL (ι v'))
    have hdef : ∀ v : M0.Vertex, ∃ c : C, c ∈ L v := fun v =>
      Finset.card_pos.mp (by have := hL v; omega)
    let col : M0.Vertex → C := fun v =>
      if h : ∃ v' : M'.Vertex, ι v' = v then col' h.choose else (hdef v).choose
    have hcol_ι : ∀ v' : M'.Vertex, col (ι v') = col' v' := fun v' => by
      have hex : ∃ u' : M'.Vertex, ι u' = ι v' := ⟨v', rfl⟩
      dsimp only [col]; rw [dite_eq_left hex]
      exact congrArg col' (hι_inj hex.choose_spec)
    refine ⟨col, fun v => ?_, fun u v huv => ?_⟩
    · dsimp only [col]
      split_ifs with hex
      · have hmem : col' hex.choose ∈ L (ι hex.choose) := hcol'L hex.choose
        rwa [hex.choose_spec] at hmem
      · exact (hdef v).choose_spec
    · obtain ⟨u', v', rfl, rfl⟩ := hι_cov u v huv
      rw [hcol_ι, hcol_ι]
      exact hcol'Adj u' v' ((hι_adj u' v').mpr huv)
  exact hM0_choos.of_iso iso

/-- **Planar 5-Coloring Corollary:**
Every finite planar combinatorial map `M` admits a proper `5`-coloring. -/
theorem planar_combMap_five_colorable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) :
    ∃ c : M.Vertex → Fin 5, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → c u ≠ c v :=
  (planar_combMap_five_choosable M hP).colorable

end PlanarFiveChoosability

/-! ## Section 5: High-Girth & Bipartite Planar List Coloring -/

section HighGirthPlanarChoosability

open PlanarDuality Discharging

/-- A simple graph `G` has girth at least `g` (`HasGirthAtLeast G g`) if `G` contains no simple
cycle of length `k` with `3 ≤ k < g`. -/
def HasGirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ (k : ℕ), (hk3 : 3 ≤ k) → k < g →
    ∀ c : Fin k → V, Function.Injective c →
      ¬ (∀ i : Fin k, G.Adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩))

/-- Girth lower bounds are downward-monotone in `g`. -/
theorem HasGirthAtLeast.mono {V : Type*} {G : SimpleGraph V} {g₁ g₂ : ℕ}
    (hle : g₁ ≤ g₂) (hG : HasGirthAtLeast G g₂) : HasGirthAtLeast G g₁ :=
  fun k hk3 hkg => hG k hk3 (lt_of_lt_of_le hkg hle)

/-- Subgraphs inherit girth lower bounds via any injective graph homomorphism. -/
theorem HasGirthAtLeast.of_inj_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {g : ℕ}
    (f : V → W) (hf : Function.Injective f) (hadj : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v))
    (hH : HasGirthAtLeast H g) : HasGirthAtLeast G g := by
  intro k hk3 hkg c hc hcyc
  exact hH k hk3 hkg (f ∘ c) (hf.comp hc) fun i => hadj _ _ (hcyc i)

/-- Girth `≥ 4` is equivalent to being triangle-free. -/
theorem hasGirthAtLeast_four_iff_triangleFree {V : Type*} (G : SimpleGraph V) :
    HasGirthAtLeast G 4 ↔ ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
  constructor
  · intro hg u v w huv hvw huw
    let c : Fin 3 → V := ![u, v, w]
    have hc_inj : Function.Injective c := by
      intro i j hEq
      fin_cases i <;> fin_cases j <;> dsimp only [c] at hEq ⊢
      all_goals exfalso
      · exact G.ne_of_adj huv hEq
      · exact G.ne_of_adj huw hEq
      · exact (G.ne_of_adj huv).symm hEq
      · exact G.ne_of_adj hvw hEq
      · exact (G.ne_of_adj huw).symm hEq
      · exact (G.ne_of_adj hvw).symm hEq
    refine hg 3 le_rfl (by omega) c hc_inj fun i => ?_
    fin_cases i
    · exact huv
    · exact hvw
    · exact huw.symm
  · intro htf k hk3 hk4 c _ hcyc
    have hk : k = 3 := by omega
    subst hk
    have h01 := hcyc ⟨0, by omega⟩
    have h12 := hcyc ⟨1, by omega⟩
    have h20 := hcyc ⟨2, by omega⟩
    exact htf (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) h01 h12 h20.symm

/-- Girth `≥ 5` is equivalent to having neither `3`-cycles nor `4`-cycles. -/
theorem hasGirthAtLeast_five_iff_no_C3_C4 {V : Type*} (G : SimpleGraph V) :
    HasGirthAtLeast G 5 ↔
      (∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
      (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a) := by
  constructor
  · intro hg
    refine ⟨(hasGirthAtLeast_four_iff_triangleFree G).mp (hg.mono (by omega)), ?_⟩
    intro a b c d hac hbd hab hbc hcd hda
    let cyc : Fin 4 → V := ![a, b, c, d]
    have hinj : Function.Injective cyc := by
      intro i j hEq
      fin_cases i <;> fin_cases j <;> dsimp only [cyc] at hEq ⊢
      all_goals exfalso
      · exact G.ne_of_adj hab hEq
      · exact hac hEq
      · exact (G.ne_of_adj hda).symm hEq
      · exact (G.ne_of_adj hab).symm hEq
      · exact G.ne_of_adj hbc hEq
      · exact hbd hEq
      · exact hac.symm hEq
      · exact (G.ne_of_adj hbc).symm hEq
      · exact G.ne_of_adj hcd hEq
      · exact G.ne_of_adj hda hEq
      · exact hbd.symm hEq
      · exact (G.ne_of_adj hcd).symm hEq
    refine hg 4 (by omega) (by omega) cyc hinj fun i => ?_
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
    · exact hda
  · rintro ⟨h3, h4⟩ k hk3 hk5 c hc hcyc
    have hk : k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl
    · exact h3 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩)
        (hcyc ⟨0, by omega⟩) (hcyc ⟨1, by omega⟩) (by simpa using (hcyc ⟨2, by omega⟩).symm)
    · exact h4 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) (c ⟨3, by omega⟩)
        (fun h => by have := congrArg Fin.val (hc h); dsimp only at this; omega)
        (fun h => by have := congrArg Fin.val (hc h); dsimp only at this; omega)
        (hcyc ⟨0, by omega⟩) (hcyc ⟨1, by omega⟩) (hcyc ⟨2, by omega⟩) (by simpa using hcyc ⟨3, by omega⟩)

/-- **High-Girth Face-Degree Lower Bound (`g ≤ 6`):**
In any finite simple combinatorial map `M` with minimum vertex degree `≥ 2` and girth at least `g`
(`g ≤ 6`), every face has degree `≥ g`. -/
theorem hasGirthAtLeast_faceDeg_ge {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v)
    {g : ℕ} (hg6 : g ≤ 6) (hg : HasGirthAtLeast M.toSimpleGraph g) :
    ∀ f : M.Face, g ≤ M.faceDeg f := by
  -- Helper: in a simple map with min degree `≥ 2`, no dart satisfies `M.φ x = M.α x`.
  have hφ_ne_α : ∀ x : D, M.φ x ≠ M.α x := by
    intro x hEq
    have hσ_fix : M.σ (M.α x) = M.α x := by
      have h1 := congrArg M.σ hEq
      rw [CombMap.φ_apply, perm_apply_inv] at h1
      exact h1.symm
    have hdeg1 : M.vertexDeg (M.vertOf (M.α x)) ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha' : M.vertOf a = M.vertOf (M.α x) := (Finset.mem_filter.mp ha).2
      have hb' : M.vertOf b = M.vertOf (M.α x) := (Finset.mem_filter.mp hb).2
      have hfix_all : ∀ z : D, M.vertOf z = M.vertOf (M.α x) → z = M.α x := fun z hz => by
        obtain ⟨n, hn⟩ := (orbit_pow_bijection M.σ (M.α x)).2.2 z |>.mp hz
        have hpow : ∀ t : ℕ, (M.σ ^ t) (M.α x) = M.α x := fun t => by
          induction t with
          | zero => rfl
          | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ_fix]
        exact hn.symm.trans (hpow n.val)
      exact (hfix_all a ha').trans (hfix_all b hb').symm
    have := hmin (M.vertOf (M.α x))
    omega
  -- Helper: two darts at face-distance 1 or 2 cannot share a vertex.
  have hdist1 : ∀ x : D, M.vertOf x ≠ M.vertOf (M.φ x) := fun x h => by
    rw [vertOf_φ] at h; exact hS.1 x h
  have hdist2 : ∀ x : D, M.vertOf x ≠ M.vertOf (M.φ (M.φ x)) := fun x h => by
    rw [vertOf_φ] at h
    have h1 : M.vertOf (M.φ x) = M.vertOf (M.α x) := vertOf_φ M x
    have h2 : M.vertOf (M.α (M.φ x)) = M.vertOf (M.α (M.α x)) := by
      rw [M.α_invol]; exact h.symm
    exact hφ_ne_α x (hS.2 (M.φ x) (M.α x) h1 h2)
  intro f
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
  let k := M.faceDeg (M.faceOf d)
  have hbij := orbit_pow_bijection M.φ d
  have hpow_k : (M.φ ^ k) d = d := hbij.2.1
  have hk_pos : 0 < k := orbitSize_pos M.φ _
  have hk_ne1 : k ≠ 1 := fun h1 => hdist1 d (by simpa [h1] using congrArg M.vertOf hpow_k.symm)
  have hk_ne2 : k ≠ 2 := fun h2 => hdist2 d (by
    have hp : M.φ (M.φ d) = d := by simpa [h2, pow_succ', Equiv.Perm.mul_apply] using hpow_k
    exact congrArg M.vertOf hp.symm)
  by_contra hlt
  change ¬ g ≤ k at hlt
  have hk3 : 3 ≤ k := by omega
  have hkg : k < g := by omega
  have hk5 : k ≤ 5 := by omega
  let c : Fin k → M.Vertex := fun i => M.vertOf ((M.φ ^ i.val) d)
  have hpow_mod : ∀ n : ℕ, (M.φ ^ (n % k)) d = (M.φ ^ n) d := fun n => by
    have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    have hmul : ∀ q : ℕ, (M.φ ^ (k * q)) d = d := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_k, ih]
    conv_rhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hc_inj : Function.Injective c := by
    intro i j hEq
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have hstep : ∀ a b : Fin k, a.val < b.val → c a = c b → False := fun a b hab hce => by
      let diff := b.val - a.val
      have hdiff_rng : 1 ≤ diff ∧ diff ≤ k - 1 := by have := a.isLt; have := b.isLt; omega
      have hdiff_small : diff = 1 ∨ diff = 2 ∨ k - diff = 1 ∨ k - diff = 2 := by omega
      rcases hdiff_small with h1 | h2 | h1' | h2'
      · have hba : b.val = a.val + 1 := by omega
        apply hdist1 ((M.φ ^ a.val) d)
        dsimp only [c] at hce
        rw [hba, pow_succ', Equiv.Perm.mul_apply] at hce
        exact hce
      · have hba : b.val = a.val + 2 := by omega
        apply hdist2 ((M.φ ^ a.val) d)
        dsimp only [c] at hce
        rw [hba, pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hce
        exact hce
      · have hba : b.val + 1 = a.val + k := by omega
        apply hdist1 ((M.φ ^ b.val) d)
        dsimp only [c] at hce
        have h1 : M.φ ((M.φ ^ b.val) d) = (M.φ ^ a.val) d := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', hba, pow_add, Equiv.Perm.mul_apply, hpow_k]
        rw [h1]; exact hce.symm
      · have hba : b.val + 2 = a.val + k := by omega
        apply hdist2 ((M.φ ^ b.val) d)
        dsimp only [c] at hce
        have h2 : M.φ (M.φ ((M.φ ^ b.val) d)) = (M.φ ^ a.val) d := by
          have hstep1 : M.φ ((M.φ ^ b.val) d) = (M.φ ^ (b.val + 1)) d := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [hstep1, ← Equiv.Perm.mul_apply, ← pow_succ',
            show b.val + 1 + 1 = a.val + k by omega, pow_add, Equiv.Perm.mul_apply, hpow_k]
        rw [h2]; exact hce.symm
    rcases hlt_or with h | h
    · exact hstep i j h hEq
    · exact hstep j i h hEq.symm
  have hc_adj : ∀ i : Fin k,
      M.toSimpleGraph.Adj (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let x := (M.φ ^ i.val) d
    have hnext : c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = M.vertOf (M.α x) := by
      dsimp only [c]
      rw [hpow_mod (i.val + 1), pow_succ', Equiv.Perm.mul_apply, vertOf_φ]
    rw [hnext]
    exact ⟨hS.1 x, x, rfl, rfl⟩
  exact hg k hk3 hkg c hc_inj hc_adj

/-- **Universal High-Girth Planar Edge Bound (`3 ≤ g ≤ 6`, Pendant Vertices & Multiple Components Allowed):**
Every finite simple planar combinatorial map `M` of girth at least `g` (`3 ≤ g ≤ 6`) satisfies
`(g - 2) * M.numEdges ≤ g * (M.numVertices - M.numComps)`. -/
theorem planar_girth_numEdges_le.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D) {g : ℕ},
      3 ≤ g → g ≤ 6 →
      M.IsPlanarMap → M.IsSimpleMap → HasGirthAtLeast M.toSimpleGraph g →
      (g - 2) * M.numEdges ≤ g * (M.numVertices - M.numComps) := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D) {g : ℕ},
      Fintype.card D = n → 3 ≤ g → g ≤ 6 →
      M.IsPlanarMap → M.IsSimpleMap → HasGirthAtLeast M.toSimpleGraph g →
      (g - 2) * M.numEdges ≤ g * (M.numVertices - M.numComps) from
    fun {D} _ _ M {g} => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M g hn hg3 hg6 hP hS hg
    by_cases hE : IsEmpty D
    · have h0 : M.numEdges = 0 := by
        have h1 := M.two_mul_numEdges_eq_card
        have hc : Fintype.card D = 0 := Fintype.card_eq_zero
        omega
      rw [h0, mul_zero]; exact Nat.zero_le _
    · rw [not_isEmpty_iff] at hE
      by_cases hconn : M.numComps = 1
      · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
        · have hface := hasGirthAtLeast_faceDeg_ge M hS hmin hg6 hg
          have hbound := girth_planar_edge_bound M hconn hP hface
          obtain ⟨d₀⟩ := hE
          have hV2 : 2 ≤ M.numVertices := by
            have hne := hS.1 d₀
            have hpair : ({M.vertOf d₀, M.vertOf (M.α d₀)} : Finset M.Vertex).card ≤
                Fintype.card M.Vertex := Finset.card_le_univ _
            rw [Finset.card_pair hne] at hpair; exact hpair
          have h1 : ((g : ℤ) - 2) * (M.numEdges : ℤ) ≤ (g : ℤ) * ((M.numVertices : ℤ) - 1) := by
            have hg0 : (0 : ℤ) ≤ (g : ℤ) := by omega
            nlinarith
          have hnat : ((g - 2 : ℕ) : ℤ) = (g : ℤ) - 2 := by omega
          have hVnat : ((M.numVertices - 1 : ℕ) : ℤ) = (M.numVertices : ℤ) - 1 := by omega
          rw [hconn]
          rw [← hnat, ← hVnat] at h1
          exact_mod_cast h1
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := by
            have h1 : d₀ ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀⟩
            have h2 : M.σ d₀ ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orbitOf_apply M.σ d₀).trans hd₀⟩
            exact Finset.card_le_one.mp (by omega : M.vertexDeg v ≤ 1) _ h2 _ h1
          have hV2 : 2 ≤ M.numVertices := by
            have hne := hS.1 d₀
            have hpair : ({M.vertOf d₀, M.vertOf (M.α d₀)} : Finset M.Vertex).card ≤
                Fintype.card M.Vertex := Finset.card_le_univ _
            rw [Finset.card_pair hne] at hpair; exact hpair
          by_cases hfix1 : M.σ (M.α d₀) = M.α d₀
          · have hsub : Subsingleton M.Comp :=
              Fintype.card_le_one_iff_subsingleton.mp (by unfold CombMap.numComps at hconn; omega)
            have hall : ∀ d : D, d = d₀ ∨ d = M.α d₀ := fun d => by
              have hrel : M.compRel d₀ d := M.compOf_eq_iff.mp (hsub.elim _ _)
              exact (M.compRel_invariant (P := fun x => x = d₀ ∨ x = M.α d₀)
                (fun x => by
                  constructor
                  · rintro (rfl | rfl)
                    · exact Or.inl hσ0
                    · exact Or.inr hfix1
                  · rintro (h | h)
                    · exact Or.inl (M.σ.injective (h.trans hσ0.symm))
                    · exact Or.inr (M.σ.injective (h.trans hfix1.symm)))
                (fun x => by
                  constructor
                  · rintro (rfl | rfl)
                    · exact Or.inr rfl
                    · exact Or.inl (M.α_invol d₀)
                  · rintro (h | h)
                    · exact Or.inr (by rw [← h, M.α_invol])
                    · exact Or.inl (M.α.injective h))
                hrel).mp (Or.inl rfl)
            have hcardD : Fintype.card D = 2 := by
              have huniv : (Finset.univ : Finset D) = {d₀, M.α d₀} := by ext d; simp [hall d]
              rw [← Finset.card_univ, huniv, Finset.card_pair (M.α_ne d₀).symm]
            have hE1 : M.numEdges = 1 := by have := M.two_mul_numEdges_eq_card; omega
            rw [hE1, hconn, mul_one]
            have hge1 : 1 ≤ M.numVertices - 1 := by omega
            calc g - 2 ≤ g := Nat.sub_le g 2
              _ = g * 1 := (mul_one g).symm
              _ ≤ g * (M.numVertices - 1) := Nat.mul_le_mul_left g hge1
          · let d₁ := M.σ (M.α d₀)
            have hd1_ne0 : d₁ ≠ d₀ := fun h => M.α_ne d₀ (M.σ.injective (h.trans hσ0.symm))
            have hd1_neα : d₁ ≠ M.α d₀ := hfix1
            let M' := M.deleteEdge d₀
            have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
              have := M.deleteEdge_card d₀; omega
            let ι : M'.Vertex → M.Vertex :=
              Quotient.lift (fun x => M.vertOf x.1) fun x y h =>
                (M.deleteEdge_vertOf_eq_iff d₀ x y).mp (orbitOf_eq_iff.mpr h)
            have hι_inj : Function.Injective ι := fun u w hEq => by
              obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ u
              obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ w
              exact (M.deleteEdge_vertOf_eq_iff d₀ x y).mpr hEq
            have hι_adj : ∀ u w : M'.Vertex, M'.toSimpleGraph.Adj u w →
                M.toSimpleGraph.Adj (ι u) (ι w) := fun u w ⟨hne, x, hxu, hxw⟩ =>
              ⟨fun h => hne (hι_inj h), x.1, hxu ▸ rfl, hxw ▸ rfl⟩
            have hg' : HasGirthAtLeast M'.toSimpleGraph g := hg.of_inj_hom ι hι_inj hι_adj
            have hih := ih _ hcard_lt M' rfl hg3 hg6 (M.isPlanarMap_deleteEdge hP d₀)
              (M.isSimpleMap_deleteEdge hS d₀) hg'
            have hE' : M'.numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
            have hC' : 1 ≤ M'.numComps :=
              Fintype.card_pos_iff.mpr ⟨M'.compOf ⟨d₁, hd1_ne0, hd1_neα⟩⟩
            have hdrop : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 1 := by
              have hsp := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
              change (M.numVertices : ℤ) - (M'.numVertices : ℤ) = _ at hsp
              rw [ite_eq_right (fun h => hfix1 h.2), ite_eq_left (Or.inl ⟨hσ0, hfix1⟩)] at hsp
              exact hsp
            have hV' : M'.numVertices + 1 = M.numVertices := by omega
            have h1 : M'.numVertices - M'.numComps + 1 ≤ M.numVertices - 1 := by omega
            rw [hconn]
            calc (g - 2) * M.numEdges
                = (g - 2) * M'.numEdges + (g - 2) := by rw [← hE', mul_add, mul_one]
              _ ≤ g * (M'.numVertices - M'.numComps) + g :=
                  Nat.add_le_add hih (Nat.sub_le g 2)
              _ = g * (M'.numVertices - M'.numComps + 1) := by rw [mul_add, mul_one]
              _ ≤ g * (M.numVertices - 1) := Nat.mul_le_mul_left g h1
      · have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        have hcomp_bound : ∀ c : M.Comp,
            (g - 2) * (M.compSub c).numEdges + g ≤ g * (M.compSub c).numVertices := by
          intro c
          obtain ⟨d_c, hd_c⟩ := M.compOf_surjective c
          have hVc1 : 1 ≤ (M.compSub c).numVertices :=
            Fintype.card_pos_iff.mpr ⟨(M.compSub c).vertOf ⟨d_c, hd_c⟩⟩
          have hother : ∃ c' : M.Comp, c' ≠ c := by
            by_contra hall; push Not at hall
            have hsub : Subsingleton M.Comp := ⟨fun a b => (hall a).trans (hall b).symm⟩
            have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
            obtain ⟨d₀⟩ := hE
            have : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
            omega
          obtain ⟨c', hc'ne⟩ := hother
          obtain ⟨d', hd'⟩ := M.compOf_surjective c'
          have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
            rw [← hn]
            exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d')
              fun ⟨x, hx⟩ => hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
          let ι : (M.compSub c).Vertex → M.Vertex :=
            Quotient.lift (fun x => M.vertOf x.1) fun x y h =>
              (M.compSub_vertOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr h)
          have hι_inj : Function.Injective ι := fun u w hEq => by
            obtain ⟨x, rfl⟩ := orbitOf_surjective (M.compSub c).σ u
            obtain ⟨y, rfl⟩ := orbitOf_surjective (M.compSub c).σ w
            exact (M.compSub_vertOf_eq_iff c x y).mpr hEq
          have hι_adj : ∀ u w : (M.compSub c).Vertex, (M.compSub c).toSimpleGraph.Adj u w →
              M.toSimpleGraph.Adj (ι u) (ι w) := fun u w ⟨hne, x, hxu, hxw⟩ =>
            ⟨fun h => hne (hι_inj h), x.1, hxu ▸ rfl, hxw ▸ rfl⟩
          have hgc : HasGirthAtLeast (M.compSub c).toSimpleGraph g := hg.of_inj_hom ι hι_inj hι_adj
          have hih := ih _ hlt (M.compSub c) rfl hg3 hg6 (M.isPlanarMap_compSub hP c)
            (M.isSimpleMap_compSub hS c) hgc
          rw [M.compSub_numComps c] at hih
          have hsub : g * ((M.compSub c).numVertices - 1) + g = g * (M.compSub c).numVertices := by
            have := Nat.sub_add_cancel hVc1
            calc g * ((M.compSub c).numVertices - 1) + g
                = g * ((M.compSub c).numVertices - 1 + 1) := by rw [mul_add, mul_one]
              _ = g * (M.compSub c).numVertices := by rw [this]
          omega
        have hsum_ineq : (g - 2) * M.numEdges + g * M.numComps ≤ g * M.numVertices := by
          have hC_sum : ∑ _c : M.Comp, g = g * M.numComps := by
            simp [CombMap.numComps, mul_comm]
          rw [← hEsum, ← hVsum, ← hC_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun c _ => hcomp_bound c
        have hCV : M.numComps ≤ M.numVertices := by
          have h1 : ∑ _c : M.Comp, (1 : ℕ) ≤ ∑ c : M.Comp, (M.compSub c).numVertices :=
            Finset.sum_le_sum fun c _ => by
              obtain ⟨d_c, hd_c⟩ := M.compOf_surjective c
              exact Fintype.card_pos_iff.mpr ⟨(M.compSub c).vertOf ⟨d_c, hd_c⟩⟩
          simpa [CombMap.numComps, hVsum] using h1
        have hmul_sub : g * (M.numVertices - M.numComps) + g * M.numComps = g * M.numVertices := by
          rw [← mul_add, Nat.sub_add_cancel hCV]
        omega

/-- Specialization (`g = 5`): every finite simple planar map of girth `≥ 5` satisfies
`3 * E ≤ 5 * (V - C)`. -/
theorem planar_girth5_numEdges_le {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hg : HasGirthAtLeast M.toSimpleGraph 5) :
    3 * M.numEdges ≤ 5 * (M.numVertices - M.numComps) :=
  planar_girth_numEdges_le M (by omega) (by omega) hP hS hg

/-- Specialization (`g = 6`): every finite simple planar map of girth `≥ 6` satisfies
`2 * E ≤ 3 * (V - C)`. -/
theorem planar_girth6_numEdges_le {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hg : HasGirthAtLeast M.toSimpleGraph 6) :
    2 * M.numEdges ≤ 3 * (M.numVertices - M.numComps) := by
  have h := planar_girth_numEdges_le M (g := 6) (by omega) (by omega) hP hS hg
  omega

/-- Every nonempty finite simple planar map of girth `≥ 6` has a vertex of degree `≤ 2`. -/
theorem planar_girth6_exists_vertex_deg_le_two {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hne : Nonempty D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hg : HasGirthAtLeast M.toSimpleGraph 6) :
    ∃ v : M.Vertex, M.vertexDeg v ≤ 2 := by
  by_contra hge
  push Not at hge
  obtain ⟨d₀⟩ := hne
  have hC1 : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
  have hV1 : 1 ≤ M.numVertices := Fintype.card_pos_iff.mpr ⟨M.vertOf d₀⟩
  have hsum_ge : 3 * M.numVertices ≤ 2 * M.numEdges := by
    have h1 : ∑ _v : M.Vertex, (3 : ℕ) ≤ ∑ v : M.Vertex, M.vertexDeg v :=
      Finset.sum_le_sum fun v _ => hge v
    rw [M.sum_vertex_deg_eq_two_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    change M.numVertices * 3 ≤ 2 * M.numEdges at h1
    omega
  have hbound := planar_girth6_numEdges_le M hP hS hg
  omega

/-- Every nonempty finite simple planar map of girth `≥ 5` has a vertex of degree `≤ 3`. -/
theorem planar_girth5_exists_vertex_deg_le_three {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hne : Nonempty D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hg : HasGirthAtLeast M.toSimpleGraph 5) :
    ∃ v : M.Vertex, M.vertexDeg v ≤ 3 := by
  by_contra hge
  push Not at hge
  obtain ⟨d₀⟩ := hne
  have hC1 : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
  have hV1 : 1 ≤ M.numVertices := Fintype.card_pos_iff.mpr ⟨M.vertOf d₀⟩
  have hsum_ge : 4 * M.numVertices ≤ 2 * M.numEdges := by
    have h1 : ∑ _v : M.Vertex, (4 : ℕ) ≤ ∑ v : M.Vertex, M.vertexDeg v :=
      Finset.sum_le_sum fun v _ => hge v
    rw [M.sum_vertex_deg_eq_two_edges, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    change M.numVertices * 4 ≤ 2 * M.numEdges at h1
    omega
  have hbound := planar_girth5_numEdges_le M hP hS hg
  omega

/-- Helper: lifts any minimum-degree bound on simple planar submaps of girth `≥ g` to hereditary
`k`-degeneracy of `M.toSimpleGraph` (loops, parallel edges, and multiple components allowed). -/
private theorem planar_girth_degenerate_of_simple_minDeg {D : Type u} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) {g k : ℕ}
    (hg : HasGirthAtLeast M.toSimpleGraph g)
    (hminDeg : ∀ {D' : Type u} {_ : Fintype D'} {_ : DecidableEq D'} (M' : CombMap D'),
      Nonempty D' → M'.IsPlanarMap → M'.IsSimpleMap → HasGirthAtLeast M'.toSimpleGraph g →
      ∃ v' : M'.Vertex, M'.vertexDeg v' ≤ k) :
    IsDegenerate M.toSimpleGraph k := by
  intro S hS
  let G := M.toSimpleGraph
  by_cases hno_edge : ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w
  · obtain ⟨v, hv⟩ := hS
    refine ⟨v, hv, ?_⟩
    have hemp : S.filter (G.Adj v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
        hno_edge v hv w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
    rw [hemp]; simp
  · push Not at hno_edge
    let edgeKey : D → Sym2 M.Vertex := fun d => s(M.vertOf d, M.vertOf (M.α d))
    let inS : D → Prop := fun d =>
      M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S ∧ M.vertOf d ≠ M.vertOf (M.α d)
    let repOf : Sym2 M.Vertex → Option D := fun e =>
      if h : ∃ d : D, inS d ∧ edgeKey d = e then some h.choose else none
    have hrep_some : ∀ {e : Sym2 M.Vertex} {d₀ : D}, repOf e = some d₀ →
        inS d₀ ∧ edgeKey d₀ = e := fun {e d₀} hr => by
      dsimp only [repOf] at hr
      split_ifs at hr with h
      · exact (Option.some.inj hr) ▸ h.choose_spec
    have hrep_exists : ∀ {e : Sym2 M.Vertex}, (∃ d : D, inS d ∧ edgeKey d = e) →
        ∃ d₀ : D, repOf e = some d₀ ∧ inS d₀ ∧ edgeKey d₀ = e := fun h => by
      refine ⟨h.choose, ?_, h.choose_spec⟩
      dsimp only [repOf]; rw [dite_eq_left h]
    let keep : D → Prop := fun d =>
      ∃ d₀ : D, repOf (edgeKey d) = some d₀ ∧ (d = d₀ ∨ d = M.α d₀)
    have hkeep_inS : ∀ {d : D}, keep d → inS d := fun {d} ⟨d₀, hr, hor⟩ => by
      have hspec := (hrep_some hr).1
      rcases hor with rfl | rfl
      · exact hspec
      · exact ⟨hspec.2.1, by rw [M.α_invol]; exact hspec.1,
          by rw [M.α_invol]; exact hspec.2.2.symm⟩
    have hkeep_α : ∀ d : D, keep d → keep (M.α d) := fun d ⟨d₀, hr, hor⟩ => by
      have hkey : edgeKey (M.α d) = edgeKey d := by simp [edgeKey, M.α_invol, Sym2.eq_swap]
      refine ⟨d₀, hkey ▸ hr, ?_⟩
      rcases hor with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (M.α_invol d₀)
    let delSet : Finset D := Finset.univ.filter fun d => ¬ keep d
    have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
      simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      intro hk; exact hd (by simpa [M.α_invol] using hkeep_α (M.α d) hk)
    obtain ⟨M', hP', hV', hα'⟩ :=
      CombMap.deleteEdgeSet_planar_submap delSet.card M delSet rfl hdel_α hP
    have hkeep_iff : ∀ d : D, d ∉ delSet ↔ keep d := fun d => by simp [delSet]
    have hM'_loop : ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ M.vertOf (M.α x.1) :=
      fun x => (hkeep_inS ((hkeep_iff x.1).mp x.2)).2.2
    have hM'_simple : M'.IsSimpleMap := by
      refine ⟨fun x h => hM'_loop x (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
        fun x y h1 h2 => ?_⟩
      have hv1 : M.vertOf x.1 = M.vertOf y.1 := (hV' x y).mp h1
      have hv2 : M.vertOf (M.α x.1) = M.vertOf (M.α y.1) := by
        have := (hV' (M'.α x) (M'.α y)).mp h2; rwa [hα' x, hα' y] at this
      have hkey : edgeKey x.1 = edgeKey y.1 := by simp [edgeKey, hv1, hv2]
      obtain ⟨d₁, hr₁, hxor⟩ := (hkeep_iff x.1).mp x.2
      obtain ⟨d₂, hr₂, hyor⟩ := (hkeep_iff y.1).mp y.2
      have hd_eq : d₁ = d₂ := Option.some.inj (hr₁.symm.trans (hkey ▸ hr₂))
      subst hd_eq
      rcases hxor with hx0 | hx0 <;> rcases hyor with hy0 | hy0
      · exact Subtype.ext (hx0.trans hy0.symm)
      · exfalso
        have hbad : M.vertOf (M.α y.1) = M.vertOf y.1 := by
          have : M.α y.1 = x.1 := by rw [hy0, M.α_invol, hx0]
          rw [this, hv1]
        exact hM'_loop y hbad.symm
      · exfalso
        have hbad : M.vertOf (M.α x.1) = M.vertOf x.1 := by
          have : M.α x.1 = y.1 := by rw [hx0, M.α_invol, hy0]
          rw [this, hv1.symm]
        exact hM'_loop x hbad.symm
      · exact Subtype.ext (hx0.trans hy0.symm)
    -- `M'.toSimpleGraph` embeds injectively into `M.toSimpleGraph`, preserving girth `≥ g`!
    let ι : M'.Vertex → M.Vertex :=
      Quotient.lift (fun x => M.vertOf x.1) fun x y h => (hV' x y).mp (orbitOf_eq_iff.mpr h)
    have hι_inj : Function.Injective ι := fun u w hEq => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ u
      obtain ⟨y, rfl⟩ := orbitOf_surjective M'.σ w
      exact (hV' x y).mpr hEq
    have hι_adj : ∀ u w : M'.Vertex, M'.toSimpleGraph.Adj u w →
        M.toSimpleGraph.Adj (ι u) (ι w) := fun u w ⟨hne, x, hxu, hxw⟩ => by
      refine ⟨fun h => hne (hι_inj h), x.1, hxu ▸ rfl, ?_⟩
      have h1 : ι (M'.vertOf (M'.α x)) = ι w := congrArg ι hxw
      change M.vertOf (M'.α x).1 = ι w at h1
      rwa [hα' x] at h1
    have hg' : HasGirthAtLeast M'.toSimpleGraph g := hg.of_inj_hom ι hι_inj hι_adj
    have hex_kept_edge : ∀ {u w : M.Vertex}, u ∈ S → w ∈ S → G.Adj u w →
        ∃ d₀ : D, keep d₀ ∧ edgeKey d₀ = s(u, w) := by
      rintro u w hu hw ⟨hne, d, h1, h2⟩
      obtain ⟨d₀, hr, _, hk0⟩ := hrep_exists (e := s(u, w))
        ⟨d, ⟨h1.symm ▸ hu, h2.symm ▸ hw, h1.symm ▸ h2.symm ▸ hne⟩, by simp [edgeKey, h1, h2]⟩
      exact ⟨d₀, ⟨d₀, hk0.symm ▸ hr, Or.inl rfl⟩, hk0⟩
    by_cases hiso : ∃ v ∈ S, ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ v
    · obtain ⟨v, hvS, hvno⟩ := hiso
      refine ⟨v, hvS, ?_⟩
      have hemp : S.filter (G.Adj v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
        have hv_mem : v ∈ s(M.vertOf d₀, M.vertOf (M.α d₀)) := by
          change v ∈ edgeKey d₀; rw [hd0_key]; exact Sym2.mem_mk_left v w
        rcases Sym2.mem_iff.mp hv_mem with hv1 | hv2
        · exact hvno ⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩ hv1.symm
        · exact hvno ⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩ hv2.symm
      rw [hemp]; simp
    · push Not at hiso
      obtain ⟨v₀, hv₀S, _, _, _⟩ := hno_edge
      obtain ⟨x₀, _⟩ := hiso v₀ hv₀S
      have hne' : Nonempty {d : D // d ∉ delSet} := ⟨x₀⟩
      obtain ⟨v', hv'_deg⟩ := hminDeg M' hne' hP' hM'_simple hg'
      obtain ⟨xv, hxv⟩ := orbitOf_surjective M'.σ v'
      have hvS : M.vertOf xv.1 ∈ S := (hkeep_inS ((hkeep_iff xv.1).mp xv.2)).1
      refine ⟨M.vertOf xv.1, hvS, ?_⟩
      have hle : (S.filter (G.Adj (M.vertOf xv.1))).card ≤ M'.vertexDeg v' := by
        have hinj : ∀ w ∈ S.filter (G.Adj (M.vertOf xv.1)),
            ∃ y : {d : D // d ∉ delSet}, M'.vertOf y = v' ∧ M.vertOf (M.α y.1) = w := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
          obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
          have heq_sym : s(M.vertOf d₀, M.vertOf (M.α d₀)) = s(M.vertOf xv.1, w) := hd0_key
          rcases Sym2.eq_iff.mp heq_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩, ((hV' _ xv).mpr h1).trans hxv, h2⟩
          · exact ⟨⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩,
              ((hV' _ xv).mpr h2).trans hxv, by rwa [M.α_invol]⟩
        let f : M.Vertex → {d : D // d ∉ delSet} := fun w =>
          if h : w ∈ S.filter (G.Adj (M.vertOf xv.1)) then (hinj w h).choose else xv
        calc (S.filter (G.Adj (M.vertOf xv.1))).card
            ≤ (Finset.univ.filter fun y : {d : D // d ∉ delSet} => M'.vertOf y = v').card := by
              refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hfeq => ?_)
              · have hw' : w ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [f]; rw [dite_eq_left hw']
                exact (hinj w hw').choose_spec.1
              · have hw₁' : w₁ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₁
                have hw₂' : w₂ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₂
                dsimp only [f] at hfeq; rw [dite_eq_left hw₁', dite_eq_left hw₂'] at hfeq
                have h1 := (hinj w₁ hw₁').choose_spec.2
                have h2 := (hinj w₂ hw₂').choose_spec.2
                rw [hfeq] at h1; exact h1.symm.trans h2
          _ = M'.vertexDeg v' := rfl
      exact hle.trans hv'_deg

/-- **Planar Girth-≥ 6 2-Degeneracy Theorem:**
Every finite planar combinatorial map of girth at least `6` is `2`-degenerate. -/
theorem planar_girth6_two_degenerate {D : Type u} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 6) :
    IsDegenerate M.toSimpleGraph 2 :=
  planar_girth_degenerate_of_simple_minDeg M hP hg
    (fun {_} {_} {_} M' hne' hP' hS' hg' =>
      planar_girth6_exists_vertex_deg_le_two M' hne' hP' hS' hg')

/-- **Planar Girth-≥ 6 3-Choosability Theorem:**
Every finite planar combinatorial map of girth at least `6` is `3`-choosable. -/
theorem planar_girth6_three_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 6) :
    IsKChoosable M.toSimpleGraph 3 :=
  isKChoosable_of_isDegenerate (planar_girth6_two_degenerate M hP hg)

/-- **Planar Girth-≥ 6 3-Coloring Corollary:**
Every finite planar combinatorial map of girth at least `6` admits a proper `3`-coloring. -/
theorem planar_girth6_three_colorable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 6) :
    ∃ c : M.Vertex → Fin 3, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → c u ≠ c v :=
  (planar_girth6_three_choosable M hP hg).colorable

/-- **Planar Girth-≥ 6 3-Dichoosability Theorem:**
Every digraph whose underlying undirected graph is a subgraph of a planar map of girth `≥ 6`
is `3`-dichoosable (admits an acyclic `L`-list-coloring for all `3`-lists). -/
theorem planar_girth6_three_dichoosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 6)
    (H : HoleRotation.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, H.adj u v → M.toSimpleGraph.Adj u v) :
    IsKDichoosable H 3 := by
  intro C _ L hL
  obtain ⟨c, hcL, hcAdj⟩ := planar_girth6_three_choosable M hP hg C L hL
  exact ⟨c, isAcyclicListColoring_of_isListColoring H L c ⟨hcL, fun u v huv => by
    rcases huv with h | h
    · exact hcAdj u v (hsub u v h)
    · exact (hcAdj v u (hsub v u h)).symm⟩⟩

/-- **Planar Girth-≥ 5 3-Degeneracy Theorem:**
Every finite planar combinatorial map of girth at least `5` is `3`-degenerate. -/
theorem planar_girth5_three_degenerate {D : Type u} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 5) :
    IsDegenerate M.toSimpleGraph 3 :=
  planar_girth_degenerate_of_simple_minDeg M hP hg
    (fun {_} {_} {_} M' hne' hP' hS' hg' =>
      planar_girth5_exists_vertex_deg_le_three M' hne' hP' hS' hg')

/-- **Planar Girth-≥ 5 4-Choosability Theorem:**
Every finite planar combinatorial map of girth at least `5` is `4`-choosable. -/
theorem planar_girth5_four_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hg : HasGirthAtLeast M.toSimpleGraph 5) :
    IsKChoosable M.toSimpleGraph 4 :=
  isKChoosable_of_isDegenerate (planar_girth5_three_degenerate M hP hg)

/-- **Planar Bipartite 3-Choosability Theorem (Alon–Tarsi Bridge, All Planar Maps):**
Every finite planar combinatorial map `M` (allowing loops, parallel edges, and multiple components)
whose underlying simple graph is bipartite is `3`-choosable. -/
theorem planar_bipartite_three_choosable {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap)
    (hBip : ∃ φ : M.Vertex → Bool, ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v → φ u ≠ φ v) :
    IsKChoosable M.toSimpleGraph 3 := by
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let M0 := combMapTransport M eD
  have hM0 := combMapTransport_props M eD
  dsimp only at hM0
  have hP0 : M0.IsPlanarMap := hM0.2.2.2.2.1.mpr hP
  obtain ⟨iso⟩ := hM0.2.2.2.2.2.2
  have hBip0 : ∃ φ : M0.Vertex → Bool, ∀ u v : M0.Vertex, M0.toSimpleGraph.Adj u v → φ u ≠ φ v := by
    obtain ⟨φ, hφ⟩ := hBip
    exact ⟨fun v => φ (iso.symm v), fun u v huv => hφ _ _ (iso.symm.map_rel_iff.mpr huv)⟩
  have hM0_choos : IsKChoosable M0.toSimpleGraph 3 := by
    intro C _ L hL
    obtain ⟨D', _, _, M', ι, hP', hS', _, hι_inj, hι_adj, hι_cov⟩ :=
      simplify_planar_map M0 hP0
    have hBip' : ∃ φ : M'.Vertex → Bool, ∀ u v : M'.Vertex, M'.toSimpleGraph.Adj u v → φ u ≠ φ v := by
      obtain ⟨φ, hφ⟩ := hBip0
      exact ⟨fun v' => φ (ι v'), fun u' v' huv => hφ _ _ ((hι_adj u' v').mp huv)⟩
    obtain ⟨col', hcol'L, hcol'Adj⟩ :=
      Bridges.planar_bipartite_three_list_colorable M' hP' hS' hBip'
        (fun v' => L (ι v')) (fun v' => hL (ι v'))
    have hdef : ∀ v : M0.Vertex, ∃ c : C, c ∈ L v := fun v =>
      Finset.card_pos.mp (by have := hL v; omega)
    let col : M0.Vertex → C := fun v =>
      if h : ∃ v' : M'.Vertex, ι v' = v then col' h.choose else (hdef v).choose
    have hcol_ι : ∀ v' : M'.Vertex, col (ι v') = col' v' := fun v' => by
      have hex : ∃ u' : M'.Vertex, ι u' = ι v' := ⟨v', rfl⟩
      dsimp only [col]; rw [dite_eq_left hex]
      exact congrArg col' (hι_inj hex.choose_spec)
    refine ⟨col, fun v => ?_, fun u v huv => ?_⟩
    · dsimp only [col]
      split_ifs with hex
      · have hmem : col' hex.choose ∈ L (ι hex.choose) := hcol'L hex.choose
        rwa [hex.choose_spec] at hmem
      · exact (hdef v).choose_spec
    · obtain ⟨u', v', rfl, rfl⟩ := hι_cov u v huv
      rw [hcol_ι, hcol_ι]
      exact hcol'Adj u' v' ((hι_adj u' v').mpr huv)
  exact hM0_choos.of_iso iso

/-- **Kernel-Perfect Planar 3-Choosability Bridge:**
Any finite planar combinatorial map admitting a kernel-perfect orientation of maximum out-degree
`≤ 2` is `3`-choosable (unifying Galvin's kernel-perfection route with planar `3`-choosability). -/
theorem planar_three_choosable_of_kernelPerfect_outDeg_le_two {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (H : HoleRotation.Digraph M.Vertex)
    (hori : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ H.adj u v ∨ H.adj v u)
    (hkp : H.IsKernelPerfect Finset.univ)
    (hdeg : ∀ v : M.Vertex, H.outDeg v ≤ 2) :
    IsKChoosable M.toSimpleGraph 3 := by
  intro C _ L hL
  exact hasListColoring_simpleGraph_of_kernelPerfect_orientation M.toSimpleGraph H
    (fun u v huv => (hori u v).mp huv) hkp L
    fun v => by have := hdeg v; have := hL v; omega

end HighGirthPlanarChoosability

end DATG.Core.ListColoring
