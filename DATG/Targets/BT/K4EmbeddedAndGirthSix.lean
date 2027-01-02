/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DirectedConnectivity
import DATG.Core.SPaths
import DATG.Core.InCyclePacking
import DATG.Core.IntercyclicClassification
import DATG.Core.CyclePacking
import DATG.Targets.BT
import DATG.Targets.BT.ExactK3
import DATG.Targets.BT.AllKSevenAndHighGirth
import DATG.Targets.BT.K4InCycleStructure
import DATG.Targets.BT.K4TriangleExchange
import DATG.Targets.BT.K4TriangleFreeMiracle
import Mathlib.Tactic

/-!
# DATG.Targets.BT.K4EmbeddedAndGirthSix — All-`N` `MinCEK4` Embedding Kill (`Δ⁻(L → V) ≤ 3`), Bare `k = 3` / `δ⁺ ≥ 7` Deletion Stability (`τ ≥ 4, 5`, `ν* > 2, 3`), & McCuaig-Free Girth-6 Order Bounds (`29 ≤ N ≤ 93`, `ν* > 4`)

Unconditional, McCuaig-free Lean 4.35 formalization of the `BT(k = 4)` all-`N` structural theorems
from `Neon 179` (Theorems 1.1, 2.3, 3.2) and `Neon 175` (Theorem 2.3(3)):

1. **Section 1 — All-`N` `MinCEK4` Embedding Kill (`Δ⁻(L → V(H)) ≤ 3`, `Neon 179` Theorem 2.3):**
   - `minCEK4_nuTriOne_lowInDeg_le_three`: in any `ν_Δ(H) = 1` `MinCEK4` with triangle `T = {a, b, c}`
     and universal predecessors `L = U_H(T)`, every `z ∉ T` satisfies `|I_H(z) ∩ L| ≤ 3`.
   - `minCEK4_nuTriOne_low_internal_arcs_le_three_mul`: `∑_{v ∈ L} |O_H(v) ∩ L| ≤ 3 * |L|`.
   - `minCEK4_nuTriOne_low_escape_ge_card`: `|L| ≤ ∑_{v ∈ L} |O_H(v) \ (T ∪ L)|`.
   - `minCEK4_nuTriOne_swap_count_cap`: on every directed cycle `C` disjoint from `T`,
     `3 * |T₁(C)| + 2 * |T₂(C)| + |L ∩ C| ≤ 3 * |C|`.
2. **Section 2 — All-`N` Bare `k = 3` In-Cycle Stability (`τ ≥ 4`, `ν* > 2`) & `δ⁺ ≥ 7` Stability
   (`τ ≥ 5`, `ν* > 3`, `Neon 179` Theorem 1.1):**
   - `fvs_and_nuCycStar_of_delete_two_has_k`: universal bridge from `2`-deletion `k`-cycle stability
     to `k + 2 ≤ |F|` for every FVS `F` and `k * |V| / (|V| - 2) ≤ ν_cyc*(D)` (`k < ν_cyc*(D)`).
   - `bare_k3_inCycle_fvs_ge_four` & `bare_k3_inCycle_nuCycStar_gt_two` (via
     `IntercyclicClassification.hasDisjointDirCycles_two_after_delete_two_of_inCycle_degFour`).
   - `minOutDeg_seven_delete_two_has_three`, `minOutDeg_seven_fvs_ge_five`, &
     `minOutDeg_seven_nuCycStar_gt_three` (via `ExactK3.bermond_thomassen_k3`).
3. **Section 3 — Universal Arc-Dominated Fractional Packing Floor, McCuaig-Free Girth-`≥ 6`
   `MinCEK4` Order Floor `N ≥ 29` (`ν* ≥ 29/7 > 4`, `Neon 179` Theorem 3.2), & All-Acyclic
   Girth-6 Upper Bound `N ≤ 93` (`Neon 175` Theorem 2.3(3)):**
   - `arcDominated_nuCycStar_ge_div_maxOutDeg`: `|V| / Δ ≤ ν_cyc*(D)` for every arc-dominated
     digraph with `δ⁻ ≥ 1` and `Δ⁺ ≤ Δ`.
   - `arcDominated_allAcyclic_nuCycStar_ge_div_maxOutDeg_sub_one`: `|V| / (Δ - 1) ≤ ν_cyc*(D)` when
     every `O_D(x)` is acyclic (source-omission boost).
   - `minCEK4_girth6_card_ge_29` & `minCEK4_girth6_nuCycStar_gt_four`: every girth-`≥ 6` `MinCEK4`
     (including cyclic `O_H(t)`!) satisfies `29 ≤ N` and `4 < 29 / 7 ≤ ν_cyc*(H)`.
   - `minCEK4_girth6_allAcyclic_card_le_93`: every all-acyclic girth-`≥ 6` `MinCEK4` satisfies
     `N ≤ 93` (sharpening `AllKSevenAndHighGirth`'s `N ≤ 129` by 36 vertices, zero McCuaig).
-/

namespace DATG.Targets.BT.K4EmbeddedAndGirthSix

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.IntercyclicClassification
open DATG.Core.CyclePacking (IsDirectedCycle IsFracFVS IsFracCyclePacking CycleSet
  cycleIncidence tauFvsStar nuCycStar c3Free_outDeg_two_fifths)
open DATG.Targets.BT (HasKDisjointDirCycles)
open DATG.Targets.BT.ExactK3 (bermond_thomassen_k3 hasDisjointDirCycles_iff_hasKDisjointDirCycles)
open DATG.Targets.BT.AllKSevenAndHighGirth (MinCEK4)
open DATG.Targets.BT.K4TriangleExchange (minCEK4_nuTriOne_univPreds_no_four_fourth_target)
open DATG.Targets.BT.K4TriangleFreeMiracle (MinCycleLenGe minCycleLenGe_mono
  minCEK4_girth6_all_acyclic_unique_spanning_arborescence)

/-! ## Shared Cycle & Fractional-FVS Bridges -/

section CycleBridges

/-- Exact equivalence between `SPaths.IsDirWalk` and `CyclePacking.IsWalk`. -/
lemma isDirWalk_iff_isWalk {V : Type*} {D : Digraph V} :
    ∀ {l : List V}, IsDirWalk D l ↔ DATG.Core.CyclePacking.IsWalk D l
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: v :: t => and_congr Iff.rfl (isDirWalk_iff_isWalk (l := v :: t))

/-- Exact equivalence between `SPaths.IsDirCycle` and `CyclePacking.IsDirectedCycle`. -/
lemma isDirCycle_iff_isDirectedCycle {V : Type*} {D : Digraph V} {c : List V} :
    IsDirCycle D c ↔ IsDirectedCycle D c := by
  constructor
  · rintro ⟨hne, hnd, hw, hl⟩; exact ⟨hne, hnd, isDirWalk_iff_isWalk.mp hw, hl⟩
  · rintro ⟨hne, hnd, hw, hl⟩; exact ⟨hne, hnd, isDirWalk_iff_isWalk.mpr hw, hl⟩

/-- Lifting a directed cycle in an induced subdigraph `D.induce S` back to a directed cycle in `D`
whose vertices all lie in `S`. -/
lemma isDirCycle_lift_induce {V : Type*} {D : Digraph V} {S : Finset V}
    {c : List {v : V // v ∈ S}} (hc : IsDirCycle (D.induce S) c) :
    IsDirCycle D (c.map Subtype.val) ∧ ∀ v ∈ c.map Subtype.val, v ∈ S := by
  rcases hc with ⟨hne, hnd, hw, hl⟩
  have hne' : c.map Subtype.val ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  have hnd' : (c.map Subtype.val).Nodup := hnd.map Subtype.val_injective
  have hw' : IsDirWalk D (c.map Subtype.val) := by
    clear hne hnd hl hne' hnd'
    induction c with
    | nil => trivial
    | cons a t ih =>
      cases t with
      | nil => trivial
      | cons b r => exact ⟨hw.1, ih hw.2⟩
  have hl' : D.adj ((c.map Subtype.val).getLast hne') ((c.map Subtype.val).head hne') := by
    rw [List.getLast_map, List.head_map]; exact hl
  refine ⟨⟨hne', hnd', hw', hl'⟩, ?_⟩
  intro v hv
  rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
  exact x.2

/-- Exact minimax duality `nuCycStar D = tauFvsStar D` and lower-bound reduction from any uniform
lower bound `c ≤ ∑ v, x v` across all `IsFracFVS D x`. -/
lemma nuCycStar_ge_of_forall_isFracFVS {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hcyc : ∃ c : List V, IsDirCycle D c) {c₀ : ℝ}
    (hlb : ∀ x : V → ℝ, IsFracFVS D x → c₀ ≤ ∑ v : V, x v) :
    nuCycStar D = tauFvsStar D ∧ c₀ ≤ nuCycStar D := by
  obtain ⟨c_wit, hc_wit⟩ := hcyc
  have : Nonempty V := ⟨c_wit.head hc_wit.1⟩
  have : Nonempty (CycleSet D) :=
    ⟨⟨c_wit.toFinset, c_wit, isDirCycle_iff_isDirectedCycle.mp hc_wit, rfl⟩⟩
  have hrow_pos : ∀ C : CycleSet D, 0 < ∑ v : V, cycleIncidence D C v := by
    intro C
    rcases C with ⟨S, c, ⟨hne, hnd, hw, hl⟩, rfl⟩
    have hsum : ∑ v : V, cycleIncidence D ⟨c.toFinset, c, ⟨hne, hnd, hw, hl⟩, rfl⟩ v =
        (c.toFinset.card : ℝ) := by
      simp only [cycleIncidence, Finset.sum_boole, Nat.cast_inj]
      congr 1; ext x; simp
    rw [hsum]
    exact_mod_cast Finset.card_pos.mpr ⟨c.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  have hduality : nuCycStar D = tauFvsStar D :=
    (DATG.Core.DPCG.tauStar_eq_nuStar hrow_pos).symm
  have htau_ge : c₀ ≤ tauFvsStar D := by
    unfold tauFvsStar DATG.Core.DPCG.tauStar
    have hne_cov : {s : ℝ | ∃ x : V → ℝ, DATG.Core.DPCG.IsCover (cycleIncidence D) x ∧
        s = ∑ v : V, x v}.Nonempty := by
      refine ⟨(Fintype.card V : ℝ), fun _ => 1, ⟨fun _ => zero_le_one, fun C => ?_⟩, by simp⟩
      rcases C.2 with ⟨c, ⟨hne, _, _, _⟩, hS⟩
      change 1 ≤ ∑ v : V, cycleIncidence D C v * 1
      simp only [mul_one, cycleIncidence, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      have hpos : 1 ≤ C.1.card := Finset.card_pos.mpr
        ⟨c.head hne, hS ▸ List.mem_toFinset.mpr (List.head_mem hne)⟩
      exact_mod_cast hpos
    refine le_csInf hne_cov ?_
    rintro s ⟨x, hxCov, rfl⟩
    apply hlb x
    refine ⟨hxCov.1, fun c hc => ?_⟩
    let C : CycleSet D := ⟨c.toFinset, c, hc, rfl⟩
    have h1 := hxCov.2 C
    have hmat : DATG.Core.DPCG.matVec (cycleIncidence D) x C = ∑ v ∈ c.toFinset, x v := by
      simp only [DATG.Core.DPCG.matVec, cycleIncidence, C, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      congr 1; ext v; simp
    rwa [hmat] at h1
  exact ⟨hduality, hduality.symm ▸ htau_ge⟩

end CycleBridges

/-! ## Section 1: All-`N` `MinCEK4` Embedding Kill (`Δ⁻(L → V(H)) ≤ 3`, `Neon 179` Thm 2.3) -/

section MinCEK4EmbeddingKill

/-- **Low-In-Degree Ceiling (`Neon 179` Theorem 2.3(1)):**
In any `ν_Δ(H) = 1` `MinCEK4` (every two directed triangles intersect) with directed triangle
`T = {a, b, c}` and universal predecessor set `L = U_H(T)`, every vertex `z ∉ T` receives at most
`3` arcs from `L`: `|I_H(z) ∩ L| ≤ 3`. -/
theorem minCEK4_nuTriOne_lowInDeg_le_three {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hnu1 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin N, IsDirTriangle H a₁ b₁ c₁ → IsDirTriangle H a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    {a b c z : Fin N} (ht : IsDirTriangle H a b c) (hzT : z ∉ ({a, b, c} : Finset (Fin N))) :
    ((univPreds H {a, b, c}).filter fun u => H.adj u z).card ≤ 3 :=
  minCEK4_nuTriOne_univPreds_no_four_fourth_target hCE hnu1 ht hzT

/-- Helper: every universal predecessor of a directed triangle `T = {a, b, c}` lies outside `T`. -/
lemma univPreds_triangle_disjoint {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {a b c : V} (_ht : IsDirTriangle D a b c) :
    Disjoint (univPreds D {a, b, c}) ({a, b, c} : Finset V) := by
  rw [Finset.disjoint_left]
  intro u hu huT
  have hdom := mem_univPreds_iff.mp hu
  exact D.loopless u (hdom u huT)

/-- **Low-Subdigraph Internal Arc Ceiling (`Neon 179` Theorem 2.3(2a)):**
In any `ν_Δ(H) = 1` `MinCEK4`, letting `L = U_H(T)` for a directed triangle `T = {a, b, c}`,
`∑_{v ∈ L} |O_H(v) ∩ L| ≤ 3 * |L|`. -/
theorem minCEK4_nuTriOne_low_internal_arcs_le_three_mul {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hnu1 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin N, IsDirTriangle H a₁ b₁ c₁ → IsDirTriangle H a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    {a b c : Fin N} (ht : IsDirTriangle H a b c) :
    let L := univPreds H {a, b, c}
    ∑ v ∈ L, (L.filter fun w => H.adj v w).card ≤ 3 * L.card := by
  intro L
  have hdisj := univPreds_triangle_disjoint ht
  have hswap : ∑ v ∈ L, (L.filter fun w => H.adj v w).card =
      ∑ z ∈ L, (L.filter fun u => H.adj u z).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ z ∈ L, (L.filter fun u => H.adj u z).card
      ≤ ∑ _z ∈ L, 3 := Finset.sum_le_sum fun z hz =>
        minCEK4_nuTriOne_lowInDeg_le_three hCE hnu1 ht (Finset.disjoint_left.mp hdisj hz)
    _ = 3 * L.card := by simp [mul_comm]

/-- **Mandatory `L`-Escape Flux Floor (`Neon 179` Theorem 2.3(2b)):**
In any `ν_Δ(H) = 1` `MinCEK4` with triangle `T = {a, b, c}` and `L = U_H(T)`, the arcs leaving `L`
into `V \ (T ∪ L)` satisfy `|L| ≤ ∑_{v ∈ L} |O_H(v) \ (T ∪ L)|`. -/
theorem minCEK4_nuTriOne_low_escape_ge_card {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hnu1 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin N, IsDirTriangle H a₁ b₁ c₁ → IsDirTriangle H a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    {a b c : Fin N} (ht : IsDirTriangle H a b c) :
    let T : Finset (Fin N) := {a, b, c}
    let L := univPreds H T
    L.card ≤ ∑ v ∈ L, ((Finset.univ \ (T ∪ L)).filter fun w => H.adj v w).card := by
  intro T L
  have hdisj : Disjoint L T := univPreds_triangle_disjoint ht
  have hTcard : T.card = 3 := by
    dsimp only [T]
    rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.2.1.symm]), Finset.card_pair ht.2.1]
  have hdeg_split : ∀ v ∈ L,
      7 = 3 + (L.filter fun w => H.adj v w).card +
        ((Finset.univ \ (T ∪ L)).filter fun w => H.adj v w).card := by
    intro v hv
    have h7 : (Finset.univ.filter fun w => H.adj v w).card = 7 := hCE.out_regular_seven v
    have hTsub : T ⊆ Finset.univ.filter fun w => H.adj v w := fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, mem_univPreds_iff.mp hv w hw⟩
    have hpart : (Finset.univ.filter fun w => H.adj v w) =
        T ∪ (L.filter fun w => H.adj v w) ∪
          ((Finset.univ \ (T ∪ L)).filter fun w => H.adj v w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hvw
        by_cases hwT : w ∈ T
        · exact Or.inl (Or.inl hwT)
        · by_cases hwL : w ∈ L
          · exact Or.inl (Or.inr ⟨hwL, hvw⟩)
          · exact Or.inr ⟨by simp [hwT, hwL], hvw⟩
      · rintro ((hwT | ⟨_, hvw⟩) | ⟨_, hvw⟩)
        · exact mem_univPreds_iff.mp hv w hwT
        · exact hvw
        · exact hvw
    have hd1 : Disjoint T (L.filter fun w => H.adj v w) :=
      Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj.symm
    have hd2 : Disjoint (T ∪ (L.filter fun w => H.adj v w))
        ((Finset.univ \ (T ∪ L)).filter fun w => H.adj v w) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2
      rcases Finset.mem_union.mp hw1 with hwT | hwL
      · exact hnot (Finset.mem_union_left _ hwT)
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mp hwL).1)
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hTcard] at h7
    omega
  have hsum7 : 7 * L.card =
      3 * L.card + (∑ v ∈ L, (L.filter fun w => H.adj v w).card) +
        ∑ v ∈ L, ((Finset.univ \ (T ∪ L)).filter fun w => H.adj v w).card := by
    calc 7 * L.card = ∑ _v ∈ L, 7 := by simp [mul_comm]
      _ = ∑ v ∈ L, (3 + (L.filter fun w => H.adj v w).card +
            ((Finset.univ \ (T ∪ L)).filter fun w => H.adj v w).card) :=
          Finset.sum_congr rfl fun v hv => hdeg_split v hv
      _ = 3 * L.card + (∑ v ∈ L, (L.filter fun w => H.adj v w).card) +
            ∑ v ∈ L, ((Finset.univ \ (T ∪ L)).filter fun w => H.adj v w).card := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hint := minCEK4_nuTriOne_low_internal_arcs_le_three_mul hCE hnu1 ht
  change ∑ v ∈ L, (L.filter fun w => H.adj v w).card ≤ 3 * L.card at hint
  omega

/-- **Swap-Count Cap on Any `T`-Disjoint Directed Cycle (`Neon 179` Theorem 2.3(2c)):**
In any `ν_Δ(H) = 1` `MinCEK4` with triangle `T = {a, b, c}` and `L = U_H(T)`, on EVERY directed
cycle `C` disjoint from `T`, letting `T₁ = {u ∈ L \ C | 3 ≤ |O_H(u) ∩ C|}` and
`T₂ = {u ∈ L \ C | |O_H(u) ∩ C| = 2}`, we have
`3 * |T₁| + 2 * |T₂| + |L ∩ C| ≤ 3 * |C|`. -/
theorem minCEK4_nuTriOne_swap_count_cap {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H)
    (hnu1 : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin N, IsDirTriangle H a₁ b₁ c₁ → IsDirTriangle H a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    {a b c : Fin N} (ht : IsDirTriangle H a b c)
    {C : List (Fin N)} (hC : IsDirCycle H C)
    (hdisjCT : Disjoint C.toFinset ({a, b, c} : Finset (Fin N))) :
    let L := univPreds H {a, b, c}
    let T1 := (L \ C.toFinset).filter fun u => 3 ≤ (C.toFinset.filter fun z => H.adj u z).card
    let T2 := (L \ C.toFinset).filter fun u => (C.toFinset.filter fun z => H.adj u z).card = 2
    3 * T1.card + 2 * T2.card + (L ∩ C.toFinset).card ≤ 3 * C.length := by
  intro L T1 T2
  have hCcard : C.toFinset.card = C.length := List.toFinset_card_of_nodup hC.choose_spec.1
  -- Double count arcs `L → C`: `∑_{u ∈ L} |O_H(u) ∩ C| = ∑_{z ∈ C} |I_H(z) ∩ L| ≤ 3 * |C|`.
  have hupper : ∑ u ∈ L, (C.toFinset.filter fun z => H.adj u z).card ≤ 3 * C.length := by
    have hswap : ∑ u ∈ L, (C.toFinset.filter fun z => H.adj u z).card =
        ∑ z ∈ C.toFinset, (L.filter fun u => H.adj u z).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    calc ∑ z ∈ C.toFinset, (L.filter fun u => H.adj u z).card
        ≤ ∑ _z ∈ C.toFinset, 3 := Finset.sum_le_sum fun z hz =>
          minCEK4_nuTriOne_lowInDeg_le_three hCE hnu1 ht (Finset.disjoint_left.mp hdisjCT hz)
      _ = 3 * C.toFinset.card := by simp [mul_comm]
      _ = 3 * C.length := by rw [hCcard]
  -- Lower bound `∑_{u ∈ L} |O_H(u) ∩ C|` over the 3 disjoint subsets `T1`, `T2`, `L ∩ C` of `L`.
  have hd12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hd12C : Disjoint (T1 ∪ T2) (L ∩ C.toFinset) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have huC : u ∈ C.toFinset := (Finset.mem_inter.mp h2).2
    rcases Finset.mem_union.mp h1 with h | h
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 huC
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 huC
  have hsub : T1 ∪ T2 ∪ (L ∩ C.toFinset) ⊆ L := by
    intro u hu
    rcases Finset.mem_union.mp hu with h12 | hLC
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1
    · exact (Finset.mem_inter.mp hLC).1
  have hLC_ge : ∀ u ∈ L ∩ C.toFinset, 1 ≤ (C.toFinset.filter fun z => H.adj u z).card := by
    intro u hu
    have huC : u ∈ C := List.mem_toFinset.mp (Finset.mem_inter.mp hu).2
    obtain ⟨w, hwC, huw⟩ := dicycle_exists_succ hC huC
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwC, huw⟩⟩
  have hlb : 3 * T1.card + 2 * T2.card + (L ∩ C.toFinset).card ≤
      ∑ u ∈ L, (C.toFinset.filter fun z => H.adj u z).card := by
    calc 3 * T1.card + 2 * T2.card + (L ∩ C.toFinset).card
        = (∑ _u ∈ T1, 3) + (∑ _u ∈ T2, 2) + ∑ _u ∈ L ∩ C.toFinset, 1 := by simp [mul_comm]
      _ ≤ (∑ u ∈ T1, (C.toFinset.filter fun z => H.adj u z).card) +
          (∑ u ∈ T2, (C.toFinset.filter fun z => H.adj u z).card) +
          ∑ u ∈ L ∩ C.toFinset, (C.toFinset.filter fun z => H.adj u z).card := by
            gcongr with u hu u hu u hu
            · exact (Finset.mem_filter.mp hu).2
            · exact (Finset.mem_filter.mp hu).2.ge
            · exact hLC_ge u hu
      _ = ∑ u ∈ T1 ∪ T2 ∪ (L ∩ C.toFinset), (C.toFinset.filter fun z => H.adj u z).card := by
            rw [Finset.sum_union hd12C, Finset.sum_union hd12]
      _ ≤ ∑ u ∈ L, (C.toFinset.filter fun z => H.adj u z).card := Finset.sum_le_sum_of_subset hsub
  omega

end MinCEK4EmbeddingKill

/-! ## Section 2: All-`N` Bare `k = 3` In-Cycle Stability & `δ⁺ ≥ 7` Stability (`Neon 179` Thm 1.1) -/

section DeletionStability

/-- **Universal 2-Deletion Stability → Integral `τ ≥ k + 2` and Fractional `ν* ≥ k·n/(n-2) > k`:**
If deleting ANY subset `A` of size `≤ 2` from `D` leaves `k` pairwise vertex-disjoint directed
cycles (`k ≥ 1`, `|V| ≥ 3`), then:
1. Every feedback vertex set `F` of `D` has cardinality `≥ k + 2`;
2. `nuCycStar D = tauFvsStar D`, `(k * |V|) / (|V| - 2) ≤ nuCycStar D`, and `k < nuCycStar D`. -/
theorem fvs_and_nuCycStar_of_delete_two_has_k {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (hk : 1 ≤ k) (hcard : 3 ≤ Fintype.card V)
    (hdel : ∀ A : Finset V, A.card ≤ 2 → HasDisjointDirCycles (D.induce (Finset.univ \ A)) k) :
    (∀ F : Finset V, (∀ c : List V, IsDirCycle D c → ∃ v ∈ c, v ∈ F) → k + 2 ≤ F.card) ∧
    nuCycStar D = tauFvsStar D ∧
    ((k : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ≤ nuCycStar D) ∧
    (k : ℝ) < nuCycStar D := by
  -- First, `D` has at least one directed cycle (delete `∅`).
  have hcyc : ∃ c : List V, IsDirCycle D c := by
    obtain ⟨cs, hcs_cyc, _⟩ := hdel ∅ (by simp)
    have h0 := hcs_cyc ⟨0, by omega⟩
    exact ⟨(cs ⟨0, by omega⟩).map Subtype.val, (isDirCycle_lift_induce h0).1⟩
  -- Part 1: Integral FVS lower bound `k + 2 ≤ F.card`.
  have hfvs : ∀ F : Finset V, (∀ c : List V, IsDirCycle D c → ∃ v ∈ c, v ∈ F) → k + 2 ≤ F.card := by
    intro F hF
    by_contra hlt
    have hle : F.card ≤ k + 1 := by omega
    by_cases hF2 : 2 ≤ F.card
    · obtain ⟨A, hAF, hA2⟩ := Finset.exists_subset_card_eq hF2
      obtain ⟨cs, hcs_cyc, hcs_disj⟩ := hdel A (by omega)
      -- Each of the `k` disjoint cycles in `V \ A` contains a vertex of `F \ A`!
      have hhit : ∀ i : Fin k, ∃ v ∈ F \ A, v ∈ (cs i).map Subtype.val := by
        intro i
        obtain ⟨hcD, hsub⟩ := isDirCycle_lift_induce (hcs_cyc i)
        obtain ⟨v, hvc, hvF⟩ := hF _ hcD
        have hvS : v ∈ Finset.univ \ A := hsub v hvc
        exact ⟨v, Finset.mem_sdiff.mpr ⟨hvF, (Finset.mem_sdiff.mp hvS).2⟩, hvc⟩
      choose f hfFA hfc using hhit
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have h1 : f i ∈ (cs i).map Subtype.val := hfc i
        have h2 : f i ∈ (cs j).map Subtype.val := hij ▸ hfc j
        rcases List.mem_map.mp h1 with ⟨x₁, hx₁, hxv1⟩
        rcases List.mem_map.mp h2 with ⟨x₂, hx₂, hxv2⟩
        have hxeq : x₁ = x₂ := Subtype.ext (hxv1.trans hxv2.symm)
        exact hcs_disj i j hne x₁ hx₁ (hxeq ▸ hx₂)
      have hcard_le : k ≤ (F \ A).card := by
        have h1 : (Finset.univ.image f).card ≤ (F \ A).card :=
          Finset.card_le_card fun v hv => by
            rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfFA i
        rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at h1
      rw [Finset.card_sdiff_of_subset hAF, hA2] at hcard_le
      omega
    · -- `F.card ≤ 1`: delete `F` itself (`F.card ≤ 2`), obtaining a cycle disjoint from `F`!
      obtain ⟨cs, hcs_cyc, _⟩ := hdel F (by omega)
      obtain ⟨hcD, hsub⟩ := isDirCycle_lift_induce (hcs_cyc ⟨0, by omega⟩)
      obtain ⟨v, hvc, hvF⟩ := hF _ hcD
      exact (Finset.mem_sdiff.mp (hsub v hvc)).2 hvF
  -- Part 2: Fractional FVS lower bound `k * n / (n - 2) ≤ ∑ v, x v` for EVERY `IsFracFVS D x`.
  have hfrac : ∀ x : V → ℝ, IsFracFVS D x →
      (k : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ≤ ∑ v : V, x v := by
    intro x hx
    have hne : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨a₁, _, ha1_max⟩ := Finset.univ.exists_max_image x hne
    have hne2 : (Finset.univ.erase a₁).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ]; omega
    obtain ⟨a₂, ha2_mem, ha2_max⟩ := (Finset.univ.erase a₁).exists_max_image x hne2
    have ha12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha2_mem).1.symm
    let A : Finset V := {a₁, a₂}
    have hAcard : A.card = 2 := Finset.card_pair ha12
    -- Deleting `A` leaves `k` pairwise vertex-disjoint directed cycles in `V \ A`.
    obtain ⟨cs, hcs_cyc, hcs_disj⟩ := hdel A (by omega)
    have hrest_ge : (k : ℝ) ≤ ∑ v ∈ Finset.univ \ A, x v := by
      -- Sum `∑_{v ∈ C_i} x v ≥ 1` over `i : Fin k` using pairwise disjointness!
      let Cset : Fin k → Finset V := fun i => ((cs i).map Subtype.val).toFinset
      have hC_sub : ∀ i : Fin k, Cset i ⊆ Finset.univ \ A := fun i v hv =>
        (isDirCycle_lift_induce (hcs_cyc i)).2 v (List.mem_toFinset.mp hv)
      have hC_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) Cset := by
        intro i _ j _ hij
        change Disjoint (Cset i) (Cset j)
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rcases List.mem_map.mp (List.mem_toFinset.mp hvi) with ⟨x₁, hx₁, hxv1⟩
        rcases List.mem_map.mp (List.mem_toFinset.mp hvj) with ⟨x₂, hx₂, hxv2⟩
        exact hcs_disj i j hij x₁ hx₁ ((Subtype.ext (hxv1.trans hxv2.symm)) ▸ hx₂)
      have hbi : (Finset.univ.biUnion Cset) ⊆ Finset.univ \ A :=
        Finset.biUnion_subset.mpr fun i _ => hC_sub i
      have h1 : ∀ i : Fin k, (1 : ℝ) ≤ ∑ v ∈ Cset i, x v := fun i =>
        hx.2 _ (isDirCycle_iff_isDirectedCycle.mp (isDirCycle_lift_induce (hcs_cyc i)).1)
      calc (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin k, ∑ v ∈ Cset i, x v := Finset.sum_le_sum fun i _ => h1 i
        _ = ∑ v ∈ Finset.univ.biUnion Cset, x v := (Finset.sum_biUnion hC_disj).symm
        _ ≤ ∑ v ∈ Finset.univ \ A, x v := Finset.sum_le_sum_of_subset_of_nonneg hbi fun v _ _ => hx.1 v
    -- Top-2 average inequality: `2 * (∑ v ∈ univ \ A, x v) ≤ (n - 2) * (x a₁ + x a₂)`.
    have htop2 : 2 * (∑ v ∈ Finset.univ \ A, x v) ≤
        ((Fintype.card V : ℝ) - 2) * (x a₁ + x a₂) := by
      have hterm : ∀ v ∈ Finset.univ \ A, 2 * x v ≤ x a₁ + x a₂ := by
        intro v hv
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hv1 : v ≠ a₁ := fun h => hvA (by simp [A, h])
        have hle1 : x v ≤ x a₁ := ha1_max v (Finset.mem_univ v)
        have hle2 : x v ≤ x a₂ := ha2_max v (Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ v⟩)
        linarith
      have hcard_rest : ((Finset.univ \ A).card : ℝ) = (Fintype.card V : ℝ) - 2 := by
        have h1 : (Finset.univ \ A).card = Fintype.card V - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAcard]
        rw [h1, Nat.cast_sub (by omega)]; simp
      calc 2 * (∑ v ∈ Finset.univ \ A, x v)
          = ∑ v ∈ Finset.univ \ A, (2 * x v) := by rw [Finset.mul_sum]
        _ ≤ ∑ _v ∈ Finset.univ \ A, (x a₁ + x a₂) := Finset.sum_le_sum hterm
        _ = ((Finset.univ \ A).card : ℝ) * (x a₁ + x a₂) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card V : ℝ) - 2) * (x a₁ + x a₂) := by rw [hcard_rest]
    have hsplit : ∑ v : V, x v = x a₁ + x a₂ + ∑ v ∈ Finset.univ \ A, x v := by
      rw [← Finset.sum_sdiff (Finset.subset_univ A), Finset.sum_pair ha12, add_comm]
    have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
      linarith
    rw [div_le_iff₀ hden_pos]
    nlinarith
  obtain ⟨hdual, hnu_ge⟩ := nuCycStar_ge_of_forall_isFracFVS hcyc hfrac
  have hgt : (k : ℝ) < nuCycStar D := by
    have hden_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstrict : (k : ℝ) < (k : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) := by
      rw [lt_div_iff₀ hden_pos]; nlinarith
    exact lt_of_lt_of_le hstrict hnu_ge
  exact ⟨hfvs, hdual, hnu_ge, hgt⟩

/-- **Bare `k = 3` In-Cycle Stability (`Neon 179` Theorem 1.1(1)):**
Every finite nonempty oriented digraph `H` with `δ⁺(H) ≥ 4` and `InCycleAtDeg H 4` satisfies:
1. Every feedback vertex set `F` of `H` has size **`|F| ≥ 4`**;
2. **`nuCycStar H = tauFvsStar H ≥ 2 * |V| / (|V| - 2) > 2`**! -/
theorem bare_k3_inCycle_fvs_ge_four_and_nuCycStar_gt_two
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : Digraph V} (hori : IsOriented H) (hdeg : ∀ v : V, 4 ≤ outDeg H v)
    (hinc : InCycleAtDeg H 4) :
    (∀ F : Finset V, (∀ c : List V, IsDirCycle H c → ∃ v ∈ c, v ∈ F) → 4 ≤ F.card) ∧
    nuCycStar H = tauFvsStar H ∧
    ((2 : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ≤ nuCycStar H) ∧
    (2 : ℝ) < nuCycStar H := by
  have hcard9 : 9 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsum : 4 * Fintype.card V ≤ ∑ v : V, outDeg H v := by
      calc 4 * Fintype.card V = ∑ _v : V, 4 := by simp [mul_comm]
        _ ≤ ∑ v : V, outDeg H v := Finset.sum_le_sum fun v _ => hdeg v
    have hori_ub : 2 * ∑ v : V, outDeg H v ≤ Fintype.card V * (Fintype.card V - 1) := by
      -- Each unordered pair `{u, v}` carries at most one arc in an oriented digraph!
      have hswap : ∑ v : V, (Finset.univ.filter fun u => H.adj u v).card =
          ∑ v : V, outDeg H v := by
        unfold outDeg; simp only [Finset.card_filter]; exact Finset.sum_comm
      have hpair : ∀ v : V, outDeg H v + (Finset.univ.filter fun u => H.adj u v).card ≤
          Fintype.card V - 1 := by
        intro v
        have hdisj : Disjoint (Finset.univ.filter fun u => H.adj v u)
            (Finset.univ.filter fun u => H.adj u v) := by
          rw [Finset.disjoint_left]; intro u h1 h2
          exact hori v u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hsub : (Finset.univ.filter fun u => H.adj v u) ∪
            (Finset.univ.filter fun u => H.adj u v) ⊆ Finset.univ.erase v := by
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_erase.mpr ⟨fun h => H.loopless v (h ▸ (Finset.mem_filter.mp h1).2), Finset.mem_univ u⟩
          · exact Finset.mem_erase.mpr ⟨fun h => H.loopless v (h ▸ (Finset.mem_filter.mp h2).2), Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ] at hc
        exact hc
      calc 2 * ∑ v : V, outDeg H v
          = (∑ v : V, outDeg H v) + ∑ v : V, (Finset.univ.filter fun u => H.adj u v).card := by
            rw [hswap]; ring
        _ = ∑ v : V, (outDeg H v + (Finset.univ.filter fun u => H.adj u v).card) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ _v : V, (Fintype.card V - 1) := Finset.sum_le_sum fun v _ => hpair v
        _ = Fintype.card V * (Fintype.card V - 1) := by simp
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have h8 : 8 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by omega
    rw [mul_comm (Fintype.card V)] at h8
    have hle := Nat.le_of_mul_le_mul_right h8 hpos
    omega
  have h := fvs_and_nuCycStar_of_delete_two_has_k (D := H) (k := 2) (by omega) (by omega)
    (fun A hA => hasDisjointDirCycles_two_after_delete_two_of_inCycle_degFour hori hdeg hinc hA)
  simpa using h

/-- **Unconditional `2`-Deletion Stability at `δ⁺ ≥ 7` (`Neon 179` Theorem 1.1(2a)):**
Deleting ANY subset `A` of size `≤ 2` from ANY finite nonempty digraph `D` with `δ⁺(D) ≥ 7` leaves
`3` pairwise vertex-disjoint directed cycles in `D.induce (univ \ A)` (via `ExactK3.bermond_thomassen_k3`). -/
theorem minOutDeg_seven_delete_two_has_three {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hdeg : ∀ v : V, 7 ≤ outDeg D v) {A : Finset V} (hA : A.card ≤ 2) :
    HasDisjointDirCycles (D.induce (Finset.univ \ A)) 3 := by
  have hcard8 : 8 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
    have := hdeg v₀; unfold outDeg at this; omega
  let S : Finset V := Finset.univ \ A
  have hScard : 0 < S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]; omega
  have : Nonempty {v : V // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hScard; exact ⟨⟨v, hv⟩⟩
  have hdegS : ∀ u : {v : V // v ∈ S}, 5 ≤ outDeg (D.induce S) u := by
    intro u
    have hcard_eq : outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
      unfold outDeg
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    rw [hcard_eq]
    have hsub : (Finset.univ.filter fun w => D.adj u.1 w) ⊆ (S.filter fun w => D.adj u.1 w) ∪ A := by
      intro w hw
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_right _ hwA
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩, (Finset.mem_filter.mp hw).2⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := hdeg u.1; unfold outDeg at this; omega
  exact (hasDisjointDirCycles_iff_hasKDisjointDirCycles _ 3).mpr
    (bermond_thomassen_k3 (D.induce S) hdegS)

/-- **All-`N` `δ⁺ ≥ 7` Integral & Fractional Stability (`Neon 179` Theorem 1.1(2)):**
Every finite nonempty digraph `D` (digons allowed!) with `δ⁺(D) ≥ 7` satisfies:
1. Every feedback vertex set `F` of `D` has size **`|F| ≥ 5`**;
2. **`nuCycStar D = tauFvsStar D ≥ 3 * |V| / (|V| - 2) > 3`**! -/
theorem minOutDeg_seven_fvs_ge_five_and_nuCycStar_gt_three
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hdeg : ∀ v : V, 7 ≤ outDeg D v) :
    (∀ F : Finset V, (∀ c : List V, IsDirCycle D c → ∃ v ∈ c, v ∈ F) → 5 ≤ F.card) ∧
    nuCycStar D = tauFvsStar D ∧
    ((3 : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 2) ≤ nuCycStar D) ∧
    (3 : ℝ) < nuCycStar D := by
  have hcard8 : 8 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
    have := hdeg v₀; unfold outDeg at this; omega
  have h := fvs_and_nuCycStar_of_delete_two_has_k (D := D) (k := 3) (by omega) (by omega)
    (fun A hA => minOutDeg_seven_delete_two_has_three hdeg hA)
  simpa using h

end DeletionStability

/-! ## Section 3: Universal Arc-Dominated Fractional Floor, Girth-6 `MinCEK4` `N ≥ 29` (`ν* > 4`), & All-Acyclic `N ≤ 93` -/

section GirthSixOrderAndFractional

/-- **Universal Arc-Dominated Fractional Cycle Packing Floor (`Neon 179` Theorem 3.2(1a)):**
For EVERY nonempty finite arc-dominated digraph `D` with `δ⁻(D) ≥ 1` and `Δ⁺(D) ≤ Δ` (`0 < Δ`),
`nuCycStar D = tauFvsStar D` and **`|V| / Δ ≤ nuCycStar D`**! -/
theorem arcDominated_nuCycStar_ge_div_maxOutDeg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hdom : IsArcDominated D)
    (hin : ∀ v : V, ∃ u : V, D.adj u v)
    {Δ : ℕ} (hΔ : 0 < Δ) (hout : ∀ v : V, outDeg D v ≤ Δ) :
    nuCycStar D = tauFvsStar D ∧ (Fintype.card V : ℝ) / (Δ : ℝ) ≤ nuCycStar D := by
  have hexC : ∀ v : V, ∃ c : List V, IsInducedDirCycle D c ∧ ∀ u ∈ c, D.adj u v := fun v =>
    arcDominated_inNeighbors_has_induced_dirCycle hdom (hin v)
  choose C hC_ind hC_in using hexC
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine nuCycStar_ge_of_forall_isFracFVS ⟨C v₀, (hC_ind v₀).1⟩ fun x hx => ?_
  have hrow : ∀ v : V, (1 : ℝ) ≤ ∑ u ∈ Finset.univ.filter (fun u => D.adj u v), x u := by
    intro v
    have h1 : (1 : ℝ) ≤ ∑ u ∈ (C v).toFinset, x u :=
      hx.2 (C v) (isDirCycle_iff_isDirectedCycle.mp (hC_ind v).1)
    have hsub : (C v).toFinset ⊆ Finset.univ.filter fun u => D.adj u v := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hC_in v u (List.mem_toFinset.mp hu)⟩
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hx.1 u)
  have hsum : (Fintype.card V : ℝ) ≤ (Δ : ℝ) * ∑ u : V, x u := by
    calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ ∑ v : V, ∑ u ∈ Finset.univ.filter (fun u => D.adj u v), x u :=
            Finset.sum_le_sum fun v _ => hrow v
      _ = ∑ v : V, ∑ u : V, if D.adj u v then x u else 0 := by
            simp only [Finset.sum_filter]
      _ = ∑ u : V, ∑ v : V, if D.adj u v then x u else 0 := Finset.sum_comm
      _ = ∑ u : V, (outDeg D u : ℝ) * x u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      _ ≤ ∑ u : V, (Δ : ℝ) * x u := Finset.sum_le_sum fun u _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast hout u) (hx.1 u)
      _ = (Δ : ℝ) * ∑ u : V, x u := (Finset.mul_sum _ _ _).symm
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  rwa [div_le_iff₀ hΔ_pos, mul_comm]

/-- **All-Acyclic Source-Omission Boost (`Neon 179` Theorem 3.2(1b)):**
If additionally every open out-neighborhood `O_D(x)` is acyclic (`AcyclicOn D (outNeighbors D x)`)
and nonempty (`1 ≤ outDeg D x ≤ Δ`, `1 < Δ`), then **`|V| / (Δ - 1) ≤ nuCycStar D`**! -/
theorem arcDominated_allAcyclic_nuCycStar_ge_div_maxOutDeg_sub_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hdom : IsArcDominated D)
    (hin : ∀ v : V, ∃ u : V, D.adj u v)
    (hacyc : ∀ x : V, AcyclicOn D (outNeighbors D x))
    {Δ : ℕ} (hΔ : 1 < Δ) (hout_pos : ∀ v : V, 1 ≤ outDeg D v) (hout : ∀ v : V, outDeg D v ≤ Δ) :
    nuCycStar D = tauFvsStar D ∧ (Fintype.card V : ℝ) / ((Δ : ℝ) - 1) ≤ nuCycStar D := by
  have hexC : ∀ v : V, ∃ c : List V, IsInducedDirCycle D c ∧ ∀ u ∈ c, D.adj u v := fun v =>
    arcDominated_inNeighbors_has_induced_dirCycle hdom (hin v)
  choose C hC_ind hC_in using hexC
  -- Every `O_D(u)` is nonempty and acyclic, so it has a source `s_u ∈ O_D(u)` which cannot have `u ∈ C s_u`!
  have hex_src : ∀ u : V, ∃ s ∈ outNeighbors D u, u ∉ C s := by
    intro u
    have hne : (outNeighbors D u).Nonempty := by
      have hc : (outNeighbors D u).card = outDeg D u := rfl
      exact Finset.card_pos.mp (hc ▸ hout_pos u)
    obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (outNeighbors D u).card
      (D.induce (outNeighbors D u)) (Fintype.card_coe _) (hacyc u)
    have hne_sub : (Finset.univ : Finset {w : V // w ∈ outNeighbors D u}).Nonempty := by
      obtain ⟨w, hw⟩ := hne; exact ⟨⟨w, hw⟩, Finset.mem_univ _⟩
    obtain ⟨s, _, hs_min⟩ := Finset.univ.exists_min_image (fun w => (ord w).val) hne_sub
    refine ⟨s.1, s.2, fun huC => ?_⟩
    obtain ⟨w, hwC, huw⟩ := dicycle_exists_succ (hC_ind s.1).1 huC
    have hwO : w ∈ outNeighbors D u := Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩
    have hws : D.adj w s.1 := hC_in s.1 w hwC
    have hlt : (ord ⟨w, hwO⟩).val < (ord s).val := hord ⟨w, hwO⟩ s hws
    have hle : (ord s).val ≤ (ord ⟨w, hwO⟩).val := hs_min ⟨w, hwO⟩ (Finset.mem_univ _)
    omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine nuCycStar_ge_of_forall_isFracFVS ⟨C v₀, (hC_ind v₀).1⟩ fun x hx => ?_
  have hmem_le : ∀ u : V, (Finset.univ.filter fun v : V => u ∈ C v).card ≤ Δ - 1 := by
    intro u
    obtain ⟨s, hsO, hus⟩ := hex_src u
    have hsub : (Finset.univ.filter fun v : V => u ∈ C v) ⊆ (outNeighbors D u).erase s := by
      intro v hv
      have huvC : u ∈ C v := (Finset.mem_filter.mp hv).2
      have hne : v ≠ s := fun h => hus (h ▸ huvC)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hC_in v u huvC⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hsO] at hc
    have hle : (outNeighbors D u).card ≤ Δ := hout u
    omega
  have hsum : (Fintype.card V : ℝ) ≤ ((Δ : ℝ) - 1) * ∑ u : V, x u := by
    calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ ∑ v : V, ∑ u ∈ (C v).toFinset, x u := Finset.sum_le_sum fun v _ =>
            hx.2 (C v) (isDirCycle_iff_isDirectedCycle.mp (hC_ind v).1)
      _ = ∑ v : V, ∑ u : V, if u ∈ C v then x u else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter]; congr 1; ext u; simp
      _ = ∑ u : V, ∑ v : V, if u ∈ C v then x u else 0 := Finset.sum_comm
      _ = ∑ u : V, ((Finset.univ.filter fun v : V => u ∈ C v).card : ℝ) * x u := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u : V, ((Δ : ℝ) - 1) * x u := Finset.sum_le_sum fun u _ => by
            have hle : ((Finset.univ.filter fun v : V => u ∈ C v).card : ℝ) ≤ (Δ : ℝ) - 1 := by
              have h1 : (Finset.univ.filter fun v : V => u ∈ C v).card ≤ Δ - 1 := hmem_le u
              have h2 : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
              rw [← h2]; exact_mod_cast h1
            exact mul_le_mul_of_nonneg_right hle (hx.1 u)
      _ = ((Δ : ℝ) - 1) * ∑ u : V, x u := (Finset.mul_sum _ _ _).symm
  have hden_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (1 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  rwa [div_le_iff₀ hden_pos, mul_comm]

/-- Helper: every girth-`≥ 6` digraph on `≤ 5` vertices is acyclic (contains no directed cycle). -/
private lemma acyclic_of_minCycleLenGe_six_of_card_le_five {V : Type*} [Fintype V]
    {D : Digraph V} (hg6 : MinCycleLenGe D 6) (hcard : Fintype.card V ≤ 5) :
    ∀ c : List V, ¬ IsDirCycle D c := by
  intro c hc
  have hlen : 6 ≤ c.length := hg6 c hc
  have hle : c.length ≤ Fintype.card V := hc.choose_spec.1.length_le_card
  omega

/-- Helper: a finite nonempty acyclic digraph has a sink (a vertex of out-degree `0`). -/
private lemma exists_sink_of_no_dirCycle {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hacyc : ∀ c : List V, ¬ IsDirCycle D c) :
    ∃ s : V, ∀ w : V, ¬ D.adj s w := by
  by_contra hno
  push Not at hno
  have hdeg : ∀ v : V, 1 ≤ outDeg D v := fun v => by
    obtain ⟨w, hvw⟩ := hno v
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩⟩
  obtain ⟨c, hc⟩ := DATG.Core.CyclePacking.exists_directedCycle_of_minOutDeg_pos D hdeg
  exact hacyc c (isDirCycle_iff_isDirectedCycle.mpr hc)

/-- Helper: in any girth-`≥ 6` digraph `G`, every directed cycle in `G.op` has length `≥ 6`. -/
private lemma minCycleLenGe_op {V : Type*} {G : Digraph V} {g : ℕ} (hg : MinCycleLenGe G g) :
    MinCycleLenGe G.op g := by
  intro c hc
  rcases hc with ⟨hne, hnd, hw, hl⟩
  have hrev_ne : c.reverse ≠ [] := by simp [hne]
  have hrev_nd : c.reverse.Nodup := List.nodup_reverse.mpr hnd
  have hrev_walk : ∀ {l : List V}, IsDirWalk G.op l → IsDirWalk G l.reverse := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b r =>
        intro hw'
        have hstep : IsDirWalk G (b :: r).reverse := ih hw'.2
        have hba : G.adj b a := hw'.1
        have hconcat : ∀ {p : List V} (hp : p ≠ []), IsDirWalk G p → G.adj (p.getLast hp) a →
            IsDirWalk G (p ++ [a]) := by
          intro p
          induction p with
          | nil => intro hp; exact (hp rfl).elim
          | cons x xs ihp =>
            cases xs with
            | nil =>
              intro _ _ hxa; exact ⟨hxa, trivial⟩
            | cons y ys =>
              intro _ hpx hlast
              exact ⟨hpx.1, ihp (List.cons_ne_nil _ _) hpx.2
                (by simpa [List.getLast_cons (List.cons_ne_nil y ys)] using hlast)⟩
        have hlast_eq : (b :: r).reverse.getLast (by simp) = b := by
          simp
        rw [List.reverse_cons]
        exact hconcat (by simp) hstep (hlast_eq ▸ hba)
  have hrev_last : G.adj (c.reverse.getLast hrev_ne) (c.reverse.head hrev_ne) := by
    rw [List.getLast_reverse, List.head_reverse]; exact hl
  have hcyc : IsDirCycle G c.reverse := ⟨hrev_ne, hrev_nd, hrev_walk hw, hrev_last⟩
  have := hg c.reverse hcyc
  simpa using this

/-- Helper: every girth-`≥ 6` digraph on `7` vertices has minimum out-degree `≤ 1`
(`Neon 179` Thm 3.2, Step 1). -/
private lemma girth6_card_seven_minOutDeg_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hg6 : MinCycleLenGe G 6) (hcard : Fintype.card V = 7) :
    ∃ s : V, outDeg G s ≤ 1 := by
  by_contra hge2
  push Not at hge2
  have hdeg : ∀ v : V, 2 ≤ outDeg G v := fun v => hge2 v
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  -- No digons, no 3-cycles, no 4-cycles!
  have hori : IsOriented G := fun u v huv hvu => by
    have hne_uv : u ≠ v := fun h => G.loopless u (h ▸ huv)
    have hc : IsDirCycle G [u, v] := ⟨by simp, by simp [hne_uv], ⟨huv, trivial⟩, hvu⟩
    have := hg6 [u, v] hc; simp at this
  have hno3 : ∀ a b c : V, G.adj a b → G.adj b c → ¬ G.adj c a := fun a b c hab hbc hca => by
    have h1 : a ≠ b := fun h => G.loopless a (h ▸ hab)
    have h2 : b ≠ c := fun h => G.loopless b (h ▸ hbc)
    have h3 : c ≠ a := fun h => G.loopless c (h ▸ hca)
    have hc : IsDirCycle G [a, b, c] := ⟨by simp, by simp [h1, h2, h3.symm], ⟨hab, hbc, trivial⟩, hca⟩
    have := hg6 [a, b, c] hc; simp at this
  have hno4 : ∀ a b c d : V, G.adj a b → G.adj b c → G.adj c d → ¬ G.adj d a := by
    intro a b c d hab hbc hcd hda
    have h1 : a ≠ b := fun h => G.loopless a (h ▸ hab)
    have h2 : b ≠ c := fun h => G.loopless b (h ▸ hbc)
    have h3 : c ≠ d := fun h => G.loopless c (h ▸ hcd)
    have h4 : d ≠ a := fun h => G.loopless d (h ▸ hda)
    have h13 : a ≠ c := fun h => hori a b hab (h ▸ hbc)
    have h24 : b ≠ d := fun h => hori b c hbc (h ▸ hcd)
    have hc : IsDirCycle G [a, b, c, d] :=
      ⟨by simp, by simp [h1, h13, h4.symm, h2, h24, h3], ⟨hab, hbc, hcd, trivial⟩, hda⟩
    have := hg6 [a, b, c, d] hc; simp at this
  -- Pick `u` with `inDeg G u ≥ 2` (by `∑ inDeg = ∑ outDeg ≥ 2 * 7`).
  have hex_u : ∃ u : V, 2 ≤ inDeg G u := by
    by_contra hlt; push Not at hlt
    have hsum_eq : ∑ v : V, inDeg G v = ∑ v : V, outDeg G v := by
      unfold inDeg outDeg; simp only [Finset.card_filter]; exact Finset.sum_comm
    have h1 : ∑ v : V, inDeg G v ≤ Fintype.card V := by
      calc ∑ v : V, inDeg G v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => by have := hlt v; omega
        _ = Fintype.card V := by simp
    have h2 : 2 * Fintype.card V ≤ ∑ v : V, outDeg G v := by
      calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V, outDeg G v := Finset.sum_le_sum fun v _ => hdeg v
    omega
  obtain ⟨u, hu_in⟩ := hex_u
  let P2 : Finset V := outNeighbors G u
  let P3 : Finset V := inNeighbors G u
  let R : Finset V := Finset.univ \ (insert u (P2 ∪ P3))
  have hP2_ge : 2 ≤ P2.card := hdeg u
  have hP3_ge : 2 ≤ P3.card := hu_in
  have hd_uP2 : u ∉ P2 := fun h => G.loopless u (Finset.mem_filter.mp h).2
  have hd_uP3 : u ∉ P3 := fun h => G.loopless u (Finset.mem_filter.mp h).2
  have hd_P23 : Disjoint P2 P3 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hori u x (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hcard_ins : (insert u (P2 ∪ P3)).card = 1 + P2.card + P3.card := by
    rw [Finset.card_insert_of_notMem (by simp [hd_uP2, hd_uP3]), Finset.card_union_of_disjoint hd_P23]
    omega
  have hR_card : R.card = 7 - (1 + P2.card + P3.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hcard_ins]
  have hP2_le4 : P2.card ≤ 4 := by
    have : (insert u (P2 ∪ P3)).card ≤ 7 := by rw [← hcard]; exact Finset.card_le_univ _
    omega
  -- `G.induce P2` has `≤ 4 ≤ 5` vertices, hence is acyclic and has a sink `y ∈ P2`!
  have : Nonempty {v : V // v ∈ P2} := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < P2.card); exact ⟨⟨x, hx⟩⟩
  have hP2_g6 : MinCycleLenGe (G.induce P2) 6 := fun c hc => by
    have h1 := hg6 _ (isDirCycle_lift_induce hc).1; simpa using h1
  obtain ⟨y, hy_sink⟩ := exists_sink_of_no_dirCycle
    (acyclic_of_minCycleLenGe_six_of_card_le_five hP2_g6 (by rw [Fintype.card_coe]; omega))
  -- Every out-neighbor of `y.1` lies in `R`!
  have hy_to_R : outNeighbors G y.1 ⊆ R := by
    intro w hw
    have hyw : G.adj y.1 w := (Finset.mem_filter.mp hw).2
    have huy : G.adj u y.1 := (Finset.mem_filter.mp y.2).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_union, not_or]
    refine ⟨fun h => hori u y.1 huy (h ▸ hyw),
      fun h => hy_sink ⟨w, h⟩ hyw,
      fun h => hno3 u y.1 w huy hyw (Finset.mem_filter.mp h).2⟩
  have hR_ge2 : 2 ≤ R.card := (hdeg y.1).trans (Finset.card_le_card hy_to_R)
  have hP2_eq2 : P2.card = 2 := by omega
  have hR_eq2 : R.card = 2 := by omega
  have hy_eq_R : outNeighbors G y.1 = R :=
    Finset.eq_of_subset_of_card_le hy_to_R (by rw [hR_eq2]; exact hdeg y.1)
  -- Now `G.induce R` has `2 ≤ 5` vertices, hence has a sink `r ∈ R`!
  have : Nonempty {v : V // v ∈ R} := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < R.card); exact ⟨⟨x, hx⟩⟩
  have hR_g6 : MinCycleLenGe (G.induce R) 6 := fun c hc => by
    have h1 := hg6 _ (isDirCycle_lift_induce hc).1; simpa using h1
  obtain ⟨r, hr_sink⟩ := exists_sink_of_no_dirCycle
    (acyclic_of_minCycleLenGe_six_of_card_le_five hR_g6 (by rw [Fintype.card_coe]; omega))
  -- Since `y → R`, we have `y.1 → r.1` and `u → y.1 → r.1`. Every out-neighbor of `r.1` lies in `P2`!
  have hrO : r.1 ∈ outNeighbors G y.1 := by rw [hy_eq_R]; exact r.2
  have hyr : G.adj y.1 r.1 := (Finset.mem_filter.mp hrO).2
  have huy : G.adj u y.1 := (Finset.mem_filter.mp y.2).2
  have hr_to_P2 : outNeighbors G r.1 ⊆ P2 := by
    intro w hw
    have hrw : G.adj r.1 w := (Finset.mem_filter.mp hw).2
    by_contra hwP2
    have hw_notR : w ∉ R := fun h => hr_sink ⟨w, h⟩ hrw
    have hw_ins : w ∈ insert u (P2 ∪ P3) := by
      by_contra h
      exact hw_notR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
    rcases Finset.mem_insert.mp hw_ins with hwu | hw23
    · rw [hwu] at hrw; exact hno3 u y.1 r.1 huy hyr hrw
    · rcases Finset.mem_union.mp hw23 with hw2 | hw3
      · exact hwP2 hw2
      · exact hno4 u y.1 r.1 w huy hyr hrw (Finset.mem_filter.mp hw3).2
  have hr_eq_P2 : outNeighbors G r.1 = P2 :=
    Finset.eq_of_subset_of_card_le hr_to_P2 (by rw [hP2_eq2]; exact hdeg r.1)
  have hyO : y.1 ∈ outNeighbors G r.1 := by rw [hr_eq_P2]; exact y.2
  have hry : G.adj r.1 y.1 := (Finset.mem_filter.mp hyO).2
  exact hori y.1 r.1 hyr hry

/-- Helper: every girth-`≥ 6` digraph with `δ⁺ ≥ r ∈ {2, 3}` has `|V| ≥ 3*r + 1`. -/
private lemma girth6_card_ge_three_mul_add_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hg6 : MinCycleLenGe G 6) {r : ℕ} (hr2 : 2 ≤ r) (hr3 : r ≤ 3)
    (hdeg : ∀ v : V, r ≤ outDeg G v) :
    3 * r + 1 ≤ Fintype.card V := by
  have hori : IsOriented G := fun u v huv hvu => by
    have hne : u ≠ v := fun h => G.loopless u (h ▸ huv)
    have := hg6 [u, v] ⟨by simp, by simp [hne], ⟨huv, trivial⟩, hvu⟩; simp at this
  have hno3 : ∀ a b c : V, G.adj a b → G.adj b c → ¬ G.adj c a := fun a b c hab hbc hca => by
    have h1 : a ≠ b := fun h => G.loopless a (h ▸ hab)
    have h2 : b ≠ c := fun h => G.loopless b (h ▸ hbc)
    have h3 : c ≠ a := fun h => G.loopless c (h ▸ hca)
    have := hg6 [a, b, c] ⟨by simp, by simp [h1, h2, h3.symm], ⟨hab, hbc, trivial⟩, hca⟩; simp at this
  -- Pick `u` with `inDeg G u ≥ r`.
  have hex_u : ∃ u : V, r ≤ inDeg G u := by
    by_contra hlt; push Not at hlt
    have hsum_eq : ∑ v : V, inDeg G v = ∑ v : V, outDeg G v := by
      unfold inDeg outDeg; simp only [Finset.card_filter]; exact Finset.sum_comm
    have h1 : ∑ v : V, inDeg G v ≤ (r - 1) * Fintype.card V := by
      calc ∑ v : V, inDeg G v ≤ ∑ _v : V, (r - 1) :=
            Finset.sum_le_sum fun v _ => by have := hlt v; omega
        _ = (r - 1) * Fintype.card V := by simp [mul_comm]
    have h2 : r * Fintype.card V ≤ ∑ v : V, outDeg G v := by
      calc r * Fintype.card V = ∑ _v : V, r := by simp [mul_comm]
        _ ≤ ∑ v : V, outDeg G v := Finset.sum_le_sum fun v _ => hdeg v
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hle : r * Fintype.card V ≤ (r - 1) * Fintype.card V := by omega
    have := Nat.le_of_mul_le_mul_right hle hpos
    omega
  obtain ⟨u, hu_in⟩ := hex_u
  let O : Finset V := outNeighbors G u
  let I : Finset V := inNeighbors G u
  have hd_uO : u ∉ O := fun h => G.loopless u (Finset.mem_filter.mp h).2
  have hd_uI : u ∉ I := fun h => G.loopless u (Finset.mem_filter.mp h).2
  have hd_OI : Disjoint O I := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hori u x (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hbase : 1 + O.card + I.card ≤ Fintype.card V := by
    have h1 : (insert u (O ∪ I)).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [hd_uO, hd_uI]), Finset.card_union_of_disjoint hd_OI] at h1
    omega
  by_cases hO6 : 6 ≤ O.card
  · have : r ≤ I.card := hu_in
    omega
  · -- `|O| ≤ 5`, so `G.induce O` is acyclic and has a sink `y ∈ O`, whose `≥ r` out-neighbors lie outside `{u} ∪ O ∪ I`!
    have hO_pos : 0 < O.card := by have : r ≤ O.card := hdeg u; omega
    have : Nonempty {v : V // v ∈ O} := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hO_pos; exact ⟨⟨x, hx⟩⟩
    have hO_g6 : MinCycleLenGe (G.induce O) 6 := fun c hc => by
      have h1 := hg6 _ (isDirCycle_lift_induce hc).1; simpa using h1
    obtain ⟨y, hy_sink⟩ := exists_sink_of_no_dirCycle
      (acyclic_of_minCycleLenGe_six_of_card_le_five hO_g6 (by rw [Fintype.card_coe]; omega))
    have hy_out : outNeighbors G y.1 ⊆ Finset.univ \ (insert u (O ∪ I)) := by
      intro w hw
      have hyw : G.adj y.1 w := (Finset.mem_filter.mp hw).2
      have huy : G.adj u y.1 := (Finset.mem_filter.mp y.2).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨fun h => hori u y.1 huy (h ▸ hyw),
        fun h => hy_sink ⟨w, h⟩ hyw,
        fun h => hno3 u y.1 w huy hyw (Finset.mem_filter.mp h).2⟩
    have hR : r ≤ (Finset.univ \ (insert u (O ∪ I))).card :=
      (hdeg y.1).trans (Finset.card_le_card hy_out)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_insert_of_notMem (by simp [hd_uO, hd_uI]), Finset.card_union_of_disjoint hd_OI] at hR
    have : r ≤ O.card := hdeg u
    have : r ≤ I.card := hu_in
    omega

/-- **McCuaig-Free Girth-`≥ 6` `MinCEK4` Order Floor (`N ≥ 29`, `Neon 179` Theorem 3.2(2)):**
EVERY girth-`≥ 6` `MinCEK4 N H` (including cyclic out-neighborhoods `O_H(t)`!) satisfies
**`29 ≤ N`**! -/
theorem minCEK4_girth6_card_ge_29 {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) (hg6 : MinCycleLenGe H 6) :
    29 ≤ N := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hCE.n_pos
  -- Basic short-cycle exclusions from `MinCycleLenGe H 6`.
  have hori := hCE.oriented
  have hno3 : ∀ a b c : Fin N, H.adj a b → H.adj b c → ¬ H.adj c a := fun a b c hab hbc hca => by
    have h1 : a ≠ b := fun h => H.loopless a (h ▸ hab)
    have h2 : b ≠ c := fun h => H.loopless b (h ▸ hbc)
    have h3 : c ≠ a := fun h => H.loopless c (h ▸ hca)
    have := hg6 [a, b, c] ⟨by simp, by simp [h1, h2, h3.symm], ⟨hab, hbc, trivial⟩, hca⟩; simp at this
  have hno4 : ∀ a b c d : Fin N, H.adj a b → H.adj b c → H.adj c d → ¬ H.adj d a := by
    intro a b c d hab hbc hcd hda
    have h1 : a ≠ b := fun h => H.loopless a (h ▸ hab)
    have h2 : b ≠ c := fun h => H.loopless b (h ▸ hbc)
    have h3 : c ≠ d := fun h => H.loopless c (h ▸ hcd)
    have h4 : d ≠ a := fun h => H.loopless d (h ▸ hda)
    have h13 : a ≠ c := fun h => hori a b hab (h ▸ hbc)
    have h24 : b ≠ d := fun h => hori b c hbc (h ▸ hcd)
    have := hg6 [a, b, c, d] ⟨by simp, by simp [h1, h13, h4.symm, h2, h24, h3],
      ⟨hab, hbc, hcd, trivial⟩, hda⟩; simp at this
  have hno5 : ∀ a b c d e : Fin N,
      H.adj a b → H.adj b c → H.adj c d → H.adj d e → ¬ H.adj e a := by
    intro a b c d e hab hbc hcd hde hea
    have h12 : a ≠ b := fun h => H.loopless a (h ▸ hab)
    have h23 : b ≠ c := fun h => H.loopless b (h ▸ hbc)
    have h34 : c ≠ d := fun h => H.loopless c (h ▸ hcd)
    have h45 : d ≠ e := fun h => H.loopless d (h ▸ hde)
    have h51 : e ≠ a := fun h => H.loopless e (h ▸ hea)
    have h13 : a ≠ c := fun h => hori a b hab (h ▸ hbc)
    have h24 : b ≠ d := fun h => hori b c hbc (h ▸ hcd)
    have h35 : c ≠ e := fun h => hori c d hcd (h ▸ hde)
    have h41 : d ≠ a := fun h => hori d e hde (h ▸ hea)
    have h52 : e ≠ b := fun h => hori e a hea (h ▸ hab)
    have := hg6 [a, b, c, d, e]
      ⟨by simp, by simp [h12, h13, h41.symm, h51.symm, h23, h24, h52.symm, h34, h35, h45],
       ⟨hab, hbc, hcd, hde, trivial⟩, hea⟩
    simp at this
  -- Every vertex `u` has an in-cycle `C_u ⊆ I_H(u)` of length `≥ 6`, hence `6 ≤ inDeg H u`!
  have hin6 : ∀ u : Fin N, 6 ≤ inDeg H u := by
    intro u
    have hex_in : ∃ x : Fin N, H.adj x u := by
      have hpos : 0 < inDeg H u := by have := hCE.inDeg_ge_three u; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos; exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hex_in
    have hlen : 6 ≤ c.toFinset.card := by
      rw [List.toFinset_card_of_nodup hc_ind.1.choose_spec.1]; exact hg6 c hc_ind.1
    have hsub : c.toFinset ⊆ inNeighbors H u := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc_in x (List.mem_toFinset.mp hx)⟩
    exact hlen.trans (Finset.card_le_card hsub)
  -- Pick `v` with `7 ≤ inDeg H v` (since `∑ inDeg = ∑ outDeg = 7 * N`).
  have hex_v : ∃ v : Fin N, 7 ≤ inDeg H v := by
    by_contra hlt; push Not at hlt
    have hsum_eq : ∑ u : Fin N, inDeg H u = ∑ u : Fin N, outDeg H u := by
      unfold inDeg outDeg; simp only [Finset.card_filter]; exact Finset.sum_comm
    have h1 : ∑ u : Fin N, inDeg H u ≤ 6 * N := by
      calc ∑ u : Fin N, inDeg H u ≤ ∑ _u : Fin N, 6 :=
            Finset.sum_le_sum fun u _ => by have := hlt u; omega
        _ = 6 * N := by simp [mul_comm]
    have h2 : ∑ u : Fin N, outDeg H u = 7 * N := by
      calc ∑ u : Fin N, outDeg H u = ∑ _u : Fin N, 7 :=
            Finset.sum_congr rfl fun u _ => hCE.out_regular_seven u
        _ = 7 * N := by simp [mul_comm]
    have := hCE.n_pos; omega
  obtain ⟨v, hv_in7⟩ := hex_v
  -- Define the 5 layers around `v`.
  let O1 : Finset (Fin N) := outNeighbors H v
  let I1 : Finset (Fin N) := inNeighbors H v
  let O2 : Finset (Fin N) := Finset.univ.filter fun u => u ≠ v ∧ u ∉ O1 ∧ ∃ x ∈ O1, H.adj x u
  let I2 : Finset (Fin N) := Finset.univ.filter fun u => u ≠ v ∧ u ∉ I1 ∧ ∃ y ∈ I1, H.adj u y
  let A : Finset (Fin N) := O1 ∪ O2
  let S : Finset (Fin N) := insert v (I1 ∪ I2)
  have hO1_card : O1.card = 7 := hCE.out_regular_seven v
  have hI1_ge7 : 7 ≤ I1.card := hv_in7
  -- Pairwise disjointness and ZERO arcs `A → S`!
  have hv_notO1 : v ∉ O1 := fun h => H.loopless v (Finset.mem_filter.mp h).2
  have hv_notI1 : v ∉ I1 := fun h => H.loopless v (Finset.mem_filter.mp h).2
  have hv_notI2 : v ∉ I2 := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hd_O12 : Disjoint O1 O2 := by
    rw [Finset.disjoint_left]; intro u hu1 hu2; exact (Finset.mem_filter.mp hu2).2.2.1 hu1
  have hd_I12 : Disjoint I1 I2 := by
    rw [Finset.disjoint_left]; intro u hu1 hu2; exact (Finset.mem_filter.mp hu2).2.2.1 hu1
  have hd_AS : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro u huA huS
    rcases Finset.mem_union.mp huA with huO1 | huO2
    · have hvu : H.adj v u := (Finset.mem_filter.mp huO1).2
      rcases Finset.mem_insert.mp huS with huv | huI12
      · rw [huv] at hvu; exact H.loopless v hvu
      · rcases Finset.mem_union.mp huI12 with huI1 | huI2
        · exact hori v u hvu (Finset.mem_filter.mp huI1).2
        · obtain ⟨y, hyI1, huy⟩ := (Finset.mem_filter.mp huI2).2.2.2
          exact hno3 v u y hvu huy (Finset.mem_filter.mp hyI1).2
    · obtain ⟨huv, _, x, hxO1, hxu⟩ := (Finset.mem_filter.mp huO2).2
      have hvx : H.adj v x := (Finset.mem_filter.mp hxO1).2
      rcases Finset.mem_insert.mp huS with rfl | huI12
      · exact huv rfl
      · rcases Finset.mem_union.mp huI12 with huI1 | huI2
        · exact hno3 v x u hvx hxu (Finset.mem_filter.mp huI1).2
        · obtain ⟨y, hyI1, huy⟩ := (Finset.mem_filter.mp huI2).2.2.2
          exact hno4 v x u y hvx hxu huy (Finset.mem_filter.mp hyI1).2
  have hno_AS : ∀ a ∈ A, ∀ s ∈ S, ¬ H.adj a s := by
    intro a haA s hsS has
    rcases Finset.mem_union.mp haA with haO1 | haO2
    · have hva : H.adj v a := (Finset.mem_filter.mp haO1).2
      rcases Finset.mem_insert.mp hsS with hsv | hsI12
      · rw [hsv] at has; exact hori v a hva has
      · rcases Finset.mem_union.mp hsI12 with hsI1 | hsI2
        · exact hno3 v a s hva has (Finset.mem_filter.mp hsI1).2
        · obtain ⟨y, hyI1, hsy⟩ := (Finset.mem_filter.mp hsI2).2.2.2
          exact hno4 v a s y hva has hsy (Finset.mem_filter.mp hyI1).2
    · obtain ⟨_, _, x, hxO1, hxa⟩ := (Finset.mem_filter.mp haO2).2
      have hvx : H.adj v x := (Finset.mem_filter.mp hxO1).2
      rcases Finset.mem_insert.mp hsS with hsv | hsI12
      · rw [hsv] at has; exact hno3 v x a hvx hxa has
      · rcases Finset.mem_union.mp hsI12 with hsI1 | hsI2
        · exact hno4 v x a s hvx hxa has (Finset.mem_filter.mp hsI1).2
        · obtain ⟨y, hyI1, hsy⟩ := (Finset.mem_filter.mp hsI2).2.2.2
          exact hno5 v x a s y hvx hxa has hsy (Finset.mem_filter.mp hyI1).2
  -- Step 1: `|A| ≥ 13` (since `|O1| = 7` has a vertex `s₁` with `outDeg_{O1}(s₁) ≤ 1`, so `|O2| ≥ 6`).
  have hA_ge13 : 13 ≤ A.card := by
    have hO1_g6 : MinCycleLenGe (H.induce O1) 6 := fun c hc => by
      have h1 := hg6 _ (isDirCycle_lift_induce hc).1; simpa using h1
    obtain ⟨s₁, hs1_le1⟩ := girth6_card_seven_minOutDeg_le_one hO1_g6 (by rw [Fintype.card_coe, hO1_card])
    have hs1_inO1 : (O1.filter fun w => H.adj s₁.1 w).card ≤ 1 := by
      have heq : outDeg (H.induce O1) s₁ = (O1.filter fun w => H.adj s₁.1 w).card := by
        unfold outDeg
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwO1, hadj⟩
          exact ⟨⟨w, hwO1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      omega
    have hsub : outNeighbors H s₁.1 ⊆ (O1.filter fun w => H.adj s₁.1 w) ∪ O2 := by
      intro w hw
      have hsw : H.adj s₁.1 w := (Finset.mem_filter.mp hw).2
      by_cases hwO1 : w ∈ O1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwO1, hsw⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, hwO1, s₁.1, s₁.2, hsw⟩)
        intro hwv; rw [hwv] at hsw; exact hori v s₁.1 (Finset.mem_filter.mp s₁.2).2 hsw
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h7 : (outNeighbors H s₁.1).card = 7 := hCE.out_regular_seven s₁.1
    rw [Finset.card_union_of_disjoint hd_O12]
    omega
  -- Step 2: `|S| ≥ 13` (i.e. `12 ≤ I1.card + I2.card`).
  have hS_ge13 : 13 ≤ S.card := by
    have hScard : S.card = 1 + I1.card + I2.card := by
      rw [Finset.card_insert_of_notMem (by simp [hv_notI1, hv_notI2]), Finset.card_union_of_disjoint hd_I12]
      omega
    suffices h12 : 12 ≤ I1.card + I2.card by omega
    -- Helper: if some `y ∈ I1` has `inDeg_{I1}(y) ≤ r`, then `6 - r ≤ I2.card`.
    have hI2_of_inDeg : ∀ (y : {x : Fin N // x ∈ I1}) (r : ℕ),
        outDeg ((H.induce I1).op) y ≤ r → 6 - r ≤ I2.card := by
      intro y r hr
      have hy_inI1 : (I1.filter fun w => H.adj w y.1).card ≤ r := by
        have heq : outDeg ((H.induce I1).op) y = (I1.filter fun w => H.adj w y.1).card := by
          unfold outDeg
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwI1, hadj⟩
            exact ⟨⟨w, hwI1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
        omega
      have hsub : inNeighbors H y.1 ⊆ (I1.filter fun w => H.adj w y.1) ∪ I2 := by
        intro w hw
        have hwy : H.adj w y.1 := (Finset.mem_filter.mp hw).2
        by_cases hwI1 : w ∈ I1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwI1, hwy⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, hwI1, y.1, y.2, hwy⟩)
          intro hwv; rw [hwv] at hwy; exact hori y.1 v (Finset.mem_filter.mp y.2).2 hwy
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h6 : 6 ≤ (inNeighbors H y.1).card := hin6 y.1
      omega
    have hI1_op_g6 : MinCycleLenGe ((H.induce I1).op) 6 :=
      minCycleLenGe_op fun c hc => by have h1 := hg6 _ (isDirCycle_lift_induce hc).1; simpa using h1
    have : Nonempty {x : Fin N // x ∈ I1} := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I1.card); exact ⟨⟨x, hx⟩⟩
    by_cases hm7 : I1.card = 7
    · obtain ⟨y, hy⟩ := girth6_card_seven_minOutDeg_le_one hI1_op_g6 (by rw [Fintype.card_coe, hm7])
      have := hI2_of_inDeg y 1 hy; omega
    · by_cases hm9 : I1.card ≤ 9
      · have hex : ∃ y : {x : Fin N // x ∈ I1}, outDeg ((H.induce I1).op) y ≤ 2 := by
          by_contra h3; push Not at h3
          have hc := girth6_card_ge_three_mul_add_one hI1_op_g6 (r := 3) (by omega) le_rfl h3
          rw [Fintype.card_coe] at hc; omega
        obtain ⟨y, hy⟩ := hex
        have := hI2_of_inDeg y 2 hy; omega
      · by_cases hm11 : I1.card ≤ 11
        · -- `m ∈ {10, 11}`: apply `CyclePacking.c3Free_outDeg_two_fifths` (`5*r + 3 ≤ 2*m`)!
          have hg4 : ∀ c : List {x : Fin N // x ∈ I1},
              IsDirectedCycle ((H.induce I1).op) c → 4 ≤ c.length := fun c hc => by
            have := hI1_op_g6 c (isDirCycle_iff_isDirectedCycle.mpr hc); omega
          by_cases hm10 : I1.card = 10
          · have hex : ∃ y : {x : Fin N // x ∈ I1}, outDeg ((H.induce I1).op) y ≤ 3 := by
              by_contra h4; push Not at h4
              have h5 := c3Free_outDeg_two_fifths ((H.induce I1).op) 4 (by omega) h4 hg4
              rw [Fintype.card_coe] at h5; omega
            obtain ⟨y, hy⟩ := hex
            have := hI2_of_inDeg y 3 hy; omega
          · have hm11' : I1.card = 11 := by omega
            have hex : ∃ y : {x : Fin N // x ∈ I1}, outDeg ((H.induce I1).op) y ≤ 4 := by
              by_contra h5; push Not at h5
              have h5' := c3Free_outDeg_two_fifths ((H.induce I1).op) 5 (by omega) h5 hg4
              rw [Fintype.card_coe] at h5'; omega
            obtain ⟨y, hy⟩ := hex
            have := hI2_of_inDeg y 4 hy; omega
        · omega
  -- Step 3: `W := univ \ S = A ⊔ B` has `|B| ≥ 3`, else `δ⁺(H[A]) ≥ 5` gives `3` disjoint cycles
  -- in `A` plus the in-cycle `C_v ⊆ I1 ⊆ S`, contradicting `hCE.no_four_cycles`!
  let W : Finset (Fin N) := Finset.univ \ S
  let B : Finset (Fin N) := W \ A
  have hAW : A ⊆ W := fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, Finset.disjoint_left.mp hd_AS ha⟩
  have hB_ge3 : 3 ≤ B.card := by
    by_contra hB2
    have hBle : B.card ≤ 2 := by omega
    have hAne : Nonempty {u : Fin N // u ∈ A} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card); exact ⟨⟨a, ha⟩⟩
    have hdegA : ∀ a : {u : Fin N // u ∈ A}, 5 ≤ outDeg (H.induce A) a := by
      intro a
      have heq : outDeg (H.induce A) a = (A.filter fun w => H.adj a.1 w).card := by
        unfold outDeg
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwA, hadj⟩
          exact ⟨⟨w, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      rw [heq]
      have hsub : outNeighbors H a.1 ⊆ (A.filter fun w => H.adj a.1 w) ∪ B := by
        intro w hw
        have haw : H.adj a.1 w := (Finset.mem_filter.mp hw).2
        have hw_notS : w ∉ S := fun hs => hno_AS a.1 a.2 w hs haw
        have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notS⟩
        by_cases hwA : w ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwA, haw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwW, hwA⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h7 : (outNeighbors H a.1).card = 7 := hCE.out_regular_seven a.1
      omega
    -- Unconditional `BT(k = 3)` gives 3 disjoint cycles inside `A`!
    obtain ⟨cs3, hcs3_cyc, hcs3_disj⟩ := bermond_thomassen_k3 (H.induce A) hdegA
    -- Plus an in-cycle `C_v ⊆ I1 ⊆ S`!
    have hex_in : ∃ x : Fin N, H.adj x v := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I1.card)
      exact ⟨x, (Finset.mem_filter.mp hx).2⟩
    obtain ⟨Cv, hCv_ind, hCv_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hex_in
    -- Combine into 4 pairwise vertex-disjoint directed cycles in `H`, contradicting `hCE.no_four_cycles`!
    apply hCE.no_four_cycles
    refine ⟨fun i : Fin 4 =>
        if h : i.1 < 3 then (cs3 ⟨i.1, h⟩).map Subtype.val else Cv, ?_, ?_⟩
    · intro i
      by_cases h : i.1 < 3
      · simp only [h, ↓reduceDIte]
        exact (isDirCycle_lift_induce (hcs3_cyc ⟨i.1, h⟩)).1
      · simp only [h, ↓reduceDIte]
        exact hCv_ind.1
    · intro i j hij x hxi hxj
      by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
      · simp only [hi, hj, ↓reduceDIte] at hxi hxj
        rcases List.mem_map.mp hxi with ⟨a₁, ha₁, rfl⟩
        rcases List.mem_map.mp hxj with ⟨a₂, ha₂, haeq⟩
        have hne : (⟨i.1, hi⟩ : Fin 3) ≠ ⟨j.1, hj⟩ := fun h =>
          hij (Fin.ext (congrArg (fun z : Fin 3 => z.1) h))
        exact hcs3_disj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne a₁ ha₁ ((Subtype.ext haeq.symm) ▸ ha₂)
      · simp only [hi, hj, ↓reduceDIte] at hxi hxj
        have hxA : x ∈ A := (isDirCycle_lift_induce (hcs3_cyc ⟨i.1, hi⟩)).2 x hxi
        have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hCv_in x hxj⟩))
        exact Finset.disjoint_left.mp hd_AS hxA hxS
      · simp only [hi, hj, ↓reduceDIte] at hxi hxj
        have hxA : x ∈ A := (isDirCycle_lift_induce (hcs3_cyc ⟨j.1, hj⟩)).2 x hxj
        have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hCv_in x hxi⟩))
        exact Finset.disjoint_left.mp hd_AS hxA hxS
      · exact hij (Fin.ext (by omega))
  -- Combine `N = |S| + |W| = |S| + |A| + |B| ≥ 13 + 13 + 3 = 29`!
  have hW_card : W.card = A.card + B.card := by
    have : B.card = W.card - A.card := Finset.card_sdiff_of_subset hAW
    have hle : A.card ≤ W.card := Finset.card_le_card hAW
    omega
  have hN_eq : N = S.card + W.card := by
    have : W.card = N - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hle : S.card ≤ N := by
      have := Finset.card_le_univ S; simpa using this
    omega
  omega

/-- **McCuaig-Free Girth-`≥ 6` `MinCEK4` Fractional Packing Theorem (`Neon 179` Theorem 3.2(2)):**
EVERY girth-`≥ 6` `MinCEK4 N H` satisfies `nuCycStar H = tauFvsStar H`,
**`29 / 7 ≤ (N : ℝ) / 7 ≤ nuCycStar H`**, and **`4 < nuCycStar H`**! -/
theorem minCEK4_girth6_nuCycStar_gt_four {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) (hg6 : MinCycleLenGe H 6) :
    nuCycStar H = tauFvsStar H ∧
    (29 / 7 : ℝ) ≤ (N : ℝ) / 7 ∧
    (N : ℝ) / 7 ≤ nuCycStar H ∧
    (4 : ℝ) < nuCycStar H := by
  have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; exact hCE.n_pos)
  have hN29 : 29 ≤ N := minCEK4_girth6_card_ge_29 hCE hg6
  have hin : ∀ v : Fin N, ∃ u : Fin N, H.adj u v := fun v => by
    have hpos : 0 < inDeg H v := by have := hCE.inDeg_ge_three v; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨hdual, hnu⟩ := arcDominated_nuCycStar_ge_div_maxOutDeg hCE.arc_dominated hin (Δ := 7)
    (by omega) (fun v => (hCE.out_regular_seven v).le)
  rw [Fintype.card_fin] at hnu
  have h29 : (29 / 7 : ℝ) ≤ (N : ℝ) / 7 := by
    have : (29 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN29
    linarith
  have hgt4 : (4 : ℝ) < nuCycStar H := by linarith
  exact ⟨hdual, h29, hnu, hgt4⟩

/-- **McCuaig-Free All-Acyclic Girth-6 `MinCEK4` Upper Bound (`N ≤ 93`, `Neon 175` Thm 2.3(3)):**
In EVERY girth-`≥ 6` `MinCEK4 N H` whose open out-neighborhoods `O_H(x)` are all acyclic,
every in-cycle `C_y` has length `6` and every vertex `x` lies in exactly `6` in-cycles, so the
in-cycle intersection graph has maximum degree `≤ 30` and independence number `≤ 3`, forcing
**`N ≤ 93`** (cutting `AllKSevenAndHighGirth`'s `N ≤ 129` by `36` vertices, zero McCuaig)! -/
theorem minCEK4_girth6_allAcyclic_card_le_93 {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) (hg6 : MinCycleLenGe H 6)
    (hacyc : ∀ x : Fin N, AcyclicOn H (outNeighbors H x)) :
    N ≤ 93 := by
  obtain ⟨f, C, hC, hf, _, _⟩ :=
    minCEK4_girth6_all_acyclic_unique_spanning_arborescence hCE hg6 hacyc
  -- For every `x`, `M x := {z | x ∈ C z}` has cardinality exactly `6` (`outNeighbors H x \ {f x}`).
  let M : Fin N → Finset (Fin N) := fun x => Finset.univ.filter fun z => x ∈ C z
  have hM_card : ∀ x : Fin N, (M x).card = 6 := by
    intro x
    have hMeq : M x = (outNeighbors H x).erase (f x) := by
      ext z
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hxz
        have hxz_adj : H.adj x z := (hC z).2.2 x hxz
        have hzO : z ∈ outNeighbors H x := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz_adj⟩
        exact ⟨((hf x).2.2.2 z hzO).mp hxz, hzO⟩
      · rintro ⟨hne, hzO⟩
        exact ((hf x).2.2.2 z hzO).mpr hne
    rw [hMeq, Finset.card_erase_of_mem (hf x).1]
    have h7 : (outNeighbors H x).card = 7 := hCE.out_regular_seven x
    omega
  -- Closed neighborhood in the in-cycle intersection graph: `Nbh y = {z | ¬ Disjoint (C y) (C z)}`.
  let Nbh : Fin N → Finset (Fin N) := fun y =>
    Finset.univ.filter fun z => ¬ Disjoint (C y).toFinset (C z).toFinset
  have hNbh_le : ∀ y : Fin N, (Nbh y).card ≤ 31 := by
    intro y
    have hsub : Nbh y ⊆ insert y ((C y).toFinset.biUnion fun x => (M x).erase y) := by
      intro z hz
      by_cases hzy : z = y
      · exact Finset.mem_insert.mpr (Or.inl hzy)
      · refine Finset.mem_insert.mpr (Or.inr ?_)
        have hnd := (Finset.mem_filter.mp hz).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxy, hxz⟩ := hnd
        exact Finset.mem_biUnion.mpr ⟨x, hxy,
          Finset.mem_erase.mpr ⟨hzy, Finset.mem_filter.mpr ⟨Finset.mem_univ z, List.mem_toFinset.mp hxz⟩⟩⟩
    have hcard_Cy : (C y).toFinset.card = 6 := by
      rw [List.toFinset_card_of_nodup (hC y).1.1.choose_spec.1, (hC y).2.1]
    have hmem_y : ∀ x ∈ (C y).toFinset, y ∈ M x := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, List.mem_toFinset.mp hx⟩
    calc (Nbh y).card
        ≤ (insert y ((C y).toFinset.biUnion fun x => (M x).erase y)).card :=
            Finset.card_le_card hsub
      _ ≤ 1 + ((C y).toFinset.biUnion fun x => (M x).erase y).card := by
            have := Finset.card_insert_le y ((C y).toFinset.biUnion fun x => (M x).erase y); omega
      _ ≤ 1 + ∑ x ∈ (C y).toFinset, ((M x).erase y).card := by
            gcongr; exact Finset.card_biUnion_le
      _ = 1 + ∑ _x ∈ (C y).toFinset, 5 := by
            congr 1; refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.card_erase_of_mem (hmem_y x hx), hM_card x]
      _ = 31 := by simp [hcard_Cy]
  -- Greedy independent-set packing: if `N ≥ 94`, we pick `4` pairwise non-adjacent vertices in `Nbh`,
  -- yielding `4` pairwise vertex-disjoint directed cycles `C y₀, C y₁, C y₂, C y₃`, contradiction!
  by_contra hgt
  have h94 : 94 ≤ N := by omega
  have hne0 : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨y0, _⟩ := hne0
  let R1 : Finset (Fin N) := Finset.univ \ Nbh y0
  have hR1_card : 63 ≤ R1.card := by
    have h1 := hNbh_le y0
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega : 0 < R1.card)
  let R2 : Finset (Fin N) := R1 \ Nbh y1
  have hR2_card : 32 ≤ R2.card := by
    have h1 : (R1 ∩ Nbh y1).card ≤ 31 := (Finset.card_le_card Finset.inter_subset_right).trans (hNbh_le y1)
    have h2 : R2.card + (R1 ∩ Nbh y1).card = R1.card := Finset.card_sdiff_add_card_inter R1 (Nbh y1)
    omega
  obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by omega : 0 < R2.card)
  let R3 : Finset (Fin N) := R2 \ Nbh y2
  have hR3_card : 1 ≤ R3.card := by
    have h1 : (R2 ∩ Nbh y2).card ≤ 31 := (Finset.card_le_card Finset.inter_subset_right).trans (hNbh_le y2)
    have h2 : R3.card + (R2 ∩ Nbh y2).card = R2.card := Finset.card_sdiff_add_card_inter R2 (Nbh y2)
    omega
  obtain ⟨y3, hy3⟩ := Finset.card_pos.mp (by omega : 0 < R3.card)
  have hdisj_of_notMem : ∀ a b : Fin N, b ∉ Nbh a → Disjoint (C a).toFinset (C b).toFinset := by
    intro a b hb
    by_contra hnd
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnd⟩)
  have hd01 : Disjoint (C y0).toFinset (C y1).toFinset :=
    hdisj_of_notMem y0 y1 (Finset.mem_sdiff.mp hy1).2
  have hd02 : Disjoint (C y0).toFinset (C y2).toFinset :=
    hdisj_of_notMem y0 y2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy2).1).2
  have hd12 : Disjoint (C y1).toFinset (C y2).toFinset :=
    hdisj_of_notMem y1 y2 (Finset.mem_sdiff.mp hy2).2
  have hd03 : Disjoint (C y0).toFinset (C y3).toFinset :=
    hdisj_of_notMem y0 y3 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy3).1).1).2
  have hd13 : Disjoint (C y1).toFinset (C y3).toFinset :=
    hdisj_of_notMem y1 y3 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy3).1).2
  have hd23 : Disjoint (C y2).toFinset (C y3).toFinset :=
    hdisj_of_notMem y2 y3 (Finset.mem_sdiff.mp hy3).2
  apply hCE.no_four_cycles
  refine ⟨![C y0, C y1, C y2, C y3], ?_, ?_⟩
  · intro i; fin_cases i <;> exact (hC _).1.1
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact Finset.disjoint_left.mp hd01 (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd02 (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd03 (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd01.symm (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd12 (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd13 (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd02.symm (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd12.symm (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd23 (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd03.symm (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd13.symm (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)
    · exact Finset.disjoint_left.mp hd23.symm (List.mem_toFinset.mpr hvi) (List.mem_toFinset.mpr hvj)

end GirthSixOrderAndFractional

end DATG.Targets.BT.K4EmbeddedAndGirthSix
