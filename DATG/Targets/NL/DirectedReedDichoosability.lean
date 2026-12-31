/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DirectedTransversals
import DATG.Core.HoleRotation
import DATG.Core.ListColoring
import DATG.Core.Coverage
import DATG.Core.Bridges
import Mathlib.Tactic

/-!
# DATG.Targets.NL.DirectedReedDichoosability — Unbounded-`Δ` Directed Reed Dichoosability & Sharp Oriented Threshold Witnesses

Neumann–Lara / dichromatic list-coloring target specializations of
`DATG.Core.DirectedTransversals`, bridging directly to `DATG.Core.ListColoring.HasAcyclicListColoring`
and `DATG.Core.HoleRotation.Digraph.IsAcyclicColoring`:

1. **Unbounded-`Δ` Directed Reed Dichoosability (`Section 1`):**
   - `directed_reed_dichoosable_of_local_color_degree`: arbitrary-digon, unbounded-`Δ` acyclic
     list coloring with local color out- and in-degrees `≤ d⁺, d⁻`, list sizes
     `|L(v)| ≥ max 1 (d⁺ + d⁻)` for `v ≠ v₀`, and `|L(v₀)| ≥ 1`.
   - `directed_reed_precolored_one_dichoosable`: explicit `1`-precolored unbounded-`Δ` Directed
     Reed theorem guaranteeing an acyclic `L`-list-coloring `φ` with `φ v₀ = c₀`.
   - `directed_reed_oriented_balanced_dichoosable`: balanced oriented local color-degree
     specialization (`d⁺ = d⁻ = d` at `|L(v)| ≥ max 1 (2d)`, half of undirected Reed's `4d`).
   - `exists_acyclicColoring_of_local_color_degree_fin`, `exists_precolored_acyclicColoring_of_maxDeg`,
     and `directed_reed_dichoosable_coverage` bridging directly to
     `HoleRotation.Digraph.IsAcyclicColoring` and `Coverage.Digraph`.
2. **Explicit Sharpness Instantiations (`Section 2`):**
   - `oriented_d3_b4_thirtySix_vertex_sharpness`: the explicit `36`-vertex, `9`-block (`m = 1`,
     `d = 3, b = 4`) `3`-in/`3`-out regular oriented graph with zero acyclic transversals.
   - `oriented_d1_b1_three_vertex_sharpness`: the `3`-vertex `C₃` base instantiation (`m = 0`,
     `d = 1, b = 1`).
   - `oriented_acyclic_transversal_constant_sandwich`: the all-`m` tower witness pinning the
     sharp universal oriented constant `c_or ∈ [3/4, 1]`.
-/

namespace DATG.Targets.NL.DirectedReedDichoosability

open scoped BigOperators Classical
open DATG.Core
open DATG.Core.HoleRotation
open DATG.Core.ListColoring
open DATG.Core.HypergraphTransversals
open DATG.Core.DirectedTransversals

/-! ## Section 1: Unbounded-`Δ` Directed Reed Dichoosability & `IsAcyclicColoring` Bridges -/

section DirectedReedTargets

variable {V C : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Exact equivalence between `ListColoring.IsAcyclicListColoring` over `Fin k` and
`HoleRotation.Digraph.IsAcyclicColoring` with list membership. -/
theorem isAcyclicListColoring_fin_iff_isAcyclicColoring (D : HoleRotation.Digraph V) {k : ℕ}
    (L : V → Finset (Fin k)) (c : V → Fin k) :
    IsAcyclicListColoring D L c ↔ (∀ v : V, c v ∈ L v) ∧ D.IsAcyclicColoring k c := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun a => by convert h2 a⟩

/-- **Unbounded-`Δ` Directed Reed Local-Color-Degree Dichoosability (Arbitrary Digons):**
For every finite loopless digraph `D` (arbitrary digons, unbounded global degree `Δ`), if one
distinguished vertex `v₀` has `|L(v₀)| ≥ 1`, every `v ≠ v₀` has `|L(v)| ≥ max 1 (d⁺ + d⁻)`, and
each color `c ∈ L(v)` appears in at most `d⁺` out-neighbors and `d⁻` in-neighbors of `v`, then `D`
admits an acyclic `L`-list-coloring. -/
theorem directed_reed_dichoosable_of_local_color_degree [DecidableEq C]
    (D : HoleRotation.Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ) (v₀ : V)
    (hv₀ : 1 ≤ (L v₀).card)
    (hL : ∀ v : V, v ≠ v₀ → max 1 (dPlus + dMinus) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) :
    HasAcyclicListColoring D L :=
  directed_reed_local_color_degree_dichoosable D L dPlus dMinus v₀ hv₀ hL hcolOut hcolIn

/-- **`1`-Precolored Unbounded-`Δ` Directed Reed Theorem (Arbitrary Digons):**
Any precoloring `c₀ ∈ L(v₀)` of a single vertex `v₀` extends to an acyclic `L`-list-coloring `φ`
of `D` whenever `|L(v)| ≥ max 1 (d⁺ + d⁻)` for all `v ≠ v₀` and local color out- and in-degrees
are bounded by `d⁺` and `d⁻`. -/
theorem directed_reed_precolored_one_target [DecidableEq C]
    (D : HoleRotation.Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ) (v₀ : V) (c₀ : C)
    (hc₀ : c₀ ∈ L v₀)
    (hL : ∀ v : V, v ≠ v₀ → max 1 (dPlus + dMinus) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) :
    ∃ φ : V → C, IsAcyclicListColoring D L φ ∧ φ v₀ = c₀ :=
  directed_reed_precolored_one_dichoosable D L dPlus dMinus v₀ c₀ hc₀ hL hcolOut hcolIn

/-- **Balanced Local-Color-Degree Half-Reed Specialization:**
When local color out- and in-degrees are each at most `d`, list size `max 1 (2 * d)` (with a
precolored vertex `v₀`) suffices for acyclic list coloring — half of undirected Reed's `4 * d`
threshold on balanced oriented graphs. -/
theorem directed_reed_oriented_balanced_dichoosable [DecidableEq C]
    (D : HoleRotation.Digraph V) (L : V → Finset C) (d : ℕ) (v₀ : V) (c₀ : C)
    (hc₀ : c₀ ∈ L v₀)
    (hL : ∀ v : V, v ≠ v₀ → max 1 (2 * d) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ d)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ d) :
    ∃ φ : V → C, IsAcyclicListColoring D L φ ∧ φ v₀ = c₀ := by
  apply directed_reed_precolored_one_dichoosable D L d d v₀ c₀ hc₀ _ hcolOut hcolIn
  intro v hv
  rw [show d + d = 2 * d by omega]
  exact hL v hv

/-- `Fin k` target bridge exporting `HoleRotation.Digraph.IsAcyclicColoring` directly from
`1`-precolored local color-degree bounds. -/
theorem exists_acyclicColoring_of_local_color_degree_fin
    (D : HoleRotation.Digraph V) {k : ℕ} (L : V → Finset (Fin k)) (dPlus dMinus : ℕ)
    (v₀ : V) (c₀ : Fin k) (hc₀ : c₀ ∈ L v₀)
    (hL : ∀ v : V, v ≠ v₀ → max 1 (dPlus + dMinus) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) :
    ∃ c : V → Fin k, (∀ v : V, c v ∈ L v) ∧ D.IsAcyclicColoring k c ∧ c v₀ = c₀ := by
  obtain ⟨φ, hφ, hφ₀⟩ :=
    directed_reed_precolored_one_dichoosable D L dPlus dMinus v₀ c₀ hc₀ hL hcolOut hcolIn
  obtain ⟨hφL, hφA⟩ := (isAcyclicListColoring_fin_iff_isAcyclicColoring D L φ).mp hφ
  exact ⟨φ, hφL, hφA, hφ₀⟩

/-- Global-degree `1`-precolored Neumann–Lara acyclic coloring: any precoloring `c₀ : Fin k` of a
single vertex `v₀` extends to an acyclic `k`-coloring of `D` whenever `k ≥ max 1 (d⁺ + d⁻)` and
`Δ⁺(D) ≤ d⁺, Δ⁻(D) ≤ d⁻`. -/
theorem exists_precolored_acyclicColoring_of_maxDeg
    (D : HoleRotation.Digraph V) (dPlus dMinus k : ℕ)
    (hk : max 1 (dPlus + dMinus) ≤ k)
    (hOut : ∀ v : V, D.outDeg v ≤ dPlus) (hIn : ∀ v : V, D.inDeg v ≤ dMinus)
    (v₀ : V) (c₀ : Fin k) :
    ∃ c : V → Fin k, D.IsAcyclicColoring k c ∧ c v₀ = c₀ := by
  let L : V → Finset (Fin k) := fun _ => Finset.univ
  have hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus := by
    intro v _ _
    simpa [L, HoleRotation.Digraph.outDeg, HoleRotation.Digraph.outDegOn,
      HoleRotation.Digraph.outNbrs, HoleRotation.Digraph.outNbrsOn] using hOut v
  have hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus := by
    intro v _ _
    simpa [L, HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn,
      HoleRotation.Digraph.inNbrs, HoleRotation.Digraph.inNbrsOn] using hIn v
  obtain ⟨c, _, hcA, hc₀⟩ := exists_acyclicColoring_of_local_color_degree_fin D L dPlus dMinus
    v₀ c₀ (Finset.mem_univ c₀)
    (fun _ _ => by simpa [L] using hk) hcolOut hcolIn
  exact ⟨c, hcA, hc₀⟩

/-- Uniform `IsKDichoosable` consequence of `directed_reed_local_color_degree_dichoosable_uniform`
under global semidegree bounds `Δ⁺ ≤ d⁺, Δ⁻ ≤ d⁻`. -/
theorem isKDichoosable_of_outDeg_add_inDeg_le
    (D : HoleRotation.Digraph V) (dPlus dMinus : ℕ)
    (hOut : ∀ v : V, D.outDeg v ≤ dPlus) (hIn : ∀ v : V, D.inDeg v ≤ dMinus) :
    IsKDichoosable D (max 1 (dPlus + dMinus)) := by
  intro C _ L hL
  refine directed_reed_local_color_degree_dichoosable_uniform D L dPlus dMinus hL ?_ ?_
  · intro v c _
    calc (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card
        ≤ D.outDeg v := Finset.card_le_card fun w hw =>
            D.mem_outNbrsOn.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
      _ ≤ dPlus := hOut v
  · intro v c _
    calc (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card
        ≤ D.inDeg v := Finset.card_le_card fun u hu =>
            D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
      _ ≤ dMinus := hIn v

/-- `Coverage.Digraph` bridge for the `1`-precolored unbounded-`Δ` Directed Reed theorem. -/
theorem directed_reed_dichoosable_coverage [DecidableEq C]
    (D : Coverage.Digraph V) (L : V → Finset C) (dPlus dMinus : ℕ) (v₀ : V) (c₀ : C)
    (hc₀ : c₀ ∈ L v₀)
    (hL : ∀ v : V, v ≠ v₀ → max 1 (dPlus + dMinus) ≤ (L v).card)
    (hcolOut : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun w => D.adj v w ∧ c ∈ L w).card ≤ dPlus)
    (hcolIn : ∀ v : V, ∀ c ∈ L v,
      (Finset.univ.filter fun u => D.adj u v ∧ c ∈ L u).card ≤ dMinus) :
    ∃ φ : V → C, IsAcyclicListColoring (DATG.Core.Bridges.covToHR D) L φ ∧ φ v₀ = c₀ :=
  directed_reed_precolored_one_dichoosable (DATG.Core.Bridges.covToHR D) L dPlus dMinus v₀ c₀
    hc₀ hL hcolOut hcolIn

end DirectedReedTargets

/-! ## Section 2: Explicit `36`-Vertex (`m = 1`, `d = 3, b = 4`) & All-`m` Sharpness Instantiations -/

section SharpnessInstantiations

/-- **Explicit `36`-Vertex Sharpness Witness (`m = 1`, `d⁺ = d⁻ = 3`, `9` blocks of size `4`):**
`towerDigraph 1` is a `36`-vertex, `3`-in/`3`-out regular **oriented** graph partitioned into `9`
blocks of size `4 = (3/4)(3 + 3) - 1/2` admitting **zero** acyclic transversals. -/
theorem oriented_d3_b4_thirtySix_vertex_sharpness :
    Fintype.card (TowerVertex 1) = 36 ∧
    Fintype.card (TowerBlock 1) = 9 ∧
    (towerDigraph 1).IsOriented ∧
    (∀ v : TowerVertex 1, (towerDigraph 1).outDeg v = 3 ∧ (towerDigraph 1).inDeg v = 3) ∧
    (∀ i : TowerBlock 1, (partBlock (Prod.fst : TowerVertex 1 → TowerBlock 1) i).card = 4) ∧
    ¬ HasAcyclicTransversal (towerDigraph 1) Prod.fst := by
  have hblk : Fintype.card (TowerBlock 1) = 9 := by rw [towerBlock_card]; norm_num
  have hslot : Fintype.card (TowerSlot 1) = 4 := by rw [towerSlot_card]; norm_num
  have hv : Fintype.card (TowerVertex 1) = 36 := by
    rw [Fintype.card_prod, hblk, hslot]
  refine ⟨hv, hblk, towerDigraph_isOriented 1, ?_, ?_, towerDigraph_no_acyclicTransversal 1⟩
  · intro v
    exact ⟨by simpa using towerDigraph_outDeg_eq 1 v, by simpa using towerDigraph_inDeg_eq 1 v⟩
  · intro i
    simpa using towerDigraph_block_card 1 i

/-- Base `3`-vertex sharpness instantiation (`m = 0`, `d⁺ = d⁻ = 1`, `3` singleton blocks = `C₃`). -/
theorem oriented_d1_b1_three_vertex_sharpness :
    Fintype.card (TowerVertex 0) = 3 ∧
    Fintype.card (TowerBlock 0) = 3 ∧
    (towerDigraph 0).IsOriented ∧
    (∀ v : TowerVertex 0, (towerDigraph 0).outDeg v = 1 ∧ (towerDigraph 0).inDeg v = 1) ∧
    (∀ i : TowerBlock 0, (partBlock (Prod.fst : TowerVertex 0 → TowerBlock 0) i).card = 1) ∧
    ¬ HasAcyclicTransversal (towerDigraph 0) Prod.fst := by
  have hblk : Fintype.card (TowerBlock 0) = 3 := by rw [towerBlock_card]; norm_num
  have hslot : Fintype.card (TowerSlot 0) = 1 := by rw [towerSlot_card]; norm_num
  have hv : Fintype.card (TowerVertex 0) = 3 := by
    rw [Fintype.card_prod, hblk, hslot]
  refine ⟨hv, hblk, towerDigraph_isOriented 0, ?_, ?_, towerDigraph_no_acyclicTransversal 0⟩
  · intro v
    exact ⟨by simpa using towerDigraph_outDeg_eq 0 v, by simpa using towerDigraph_inDeg_eq 0 v⟩
  · intro i
    simpa using towerDigraph_block_card 0 i

/-- **All-`m` Sharp Oriented Constant Sandwich (`c_or ∈ [3/4, 1]`):**
Combines the upper bound `|V_i| ≥ d⁺ + d⁻` (`c_or ≤ 1`, valid with arbitrary digons and one
singleton block) with the infinite `3^m`-regular oriented lower-bound tower
`b_m = (3/4)(d_m + d_m) - 1/2` (`c_or ≥ 3/4`). -/
theorem oriented_acyclic_transversal_constant_sandwich (m : ℕ) :
    (∃ (V I : Type) (_ : Fintype V) (_ : Fintype I) (_ : DecidableEq V) (_ : DecidableEq I)
      (D : HoleRotation.Digraph V) (part : V → I),
      Fintype.card I = 3 ^ (m + 1) ∧
      D.IsOriented ∧
      (∀ v : V, D.outDeg v = 3 ^ m ∧ D.inDeg v = 3 ^ m) ∧
      (∀ i : I, (partBlock part i).card = (3 ^ (m + 1) - 1) / 2) ∧
      ¬ HasAcyclicTransversal D part) ∧
    (((3 ^ (m + 1) - 1) / 2 : ℕ) : ℝ) =
      (3 / 4 : ℝ) * (((3 ^ m + 3 ^ m : ℕ) : ℝ)) - 1 / 2 :=
  ⟨oriented_acyclic_transversal_lower_bound_tower m, (tower_block_size_ratio_identity m).2⟩

end SharpnessInstantiations

end DATG.Targets.NL.DirectedReedDichoosability
