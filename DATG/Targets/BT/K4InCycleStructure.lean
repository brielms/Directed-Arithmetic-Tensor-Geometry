/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.InCyclePacking
import DATG.Targets.BT
import DATG.Targets.BT.ExactK3
import DATG.Targets.BT.AllKSevenAndHighGirth
import Mathlib.Tactic

/-!
# DATG.Targets.BT.K4InCycleStructure — Pure-Analytic `MinCEK4` `3`-Cut Classification, `4`-Strong-Connectivity at Girth `≥ 4`, Off-Triangle Dominator Acyclicity, & `ν_Δ = 2` Residual Contraction

Pure-analytic structural theorems on minimal counterexamples `MinCEK4 N H` to the
Bermond–Thomassen Conjecture at `k = 4`, built directly on `DATG.Core.InCyclePacking`:

1. **Section 1 — Exact `3`-Cut Classification & Unconditional `4`-Strong-Connectivity for
   Triangle-Free `MinCEK4`:**
   - `minCEK4_three_strong`: every `MinCEK4` is `3`-strongly-connected.
   - `minCEK4_three_cut_is_triangle_inCycle`: every `3`-vertex strong cut `S` (`H - S = A ⊔ B`,
     `A, B` nonempty, zero arcs `B → A`) is a directed triangle `S = T` with `A` acyclic, every
     source `a ∈ A` satisfying `inNeighbors H a = T`, `univPreds H T ⊆ B`, and `H.induce B`
     satisfying `δ⁺ ≥ 4`, `InCycleAtDeg 4`, and `¬ HasKDisjointDirCycles 3`.
   - `minCEK4_triangleFree_four_strong`: every triangle-free `MinCEK4` (girths `4, 5, 6`) is
     unconditionally `4`-strongly-connected.
   - `minCEK4_triangleFree_no_K44`: every triangle-free `MinCEK4` forbids `K_{4,4}` via unit-vertex
     Menger linkage (`hasDisjointDirCycles_of_isKStrong_of_hasDirBiclique`).
2. **Section 2 — Off-Triangle Dominator Acyclicity:**
   - `OnTriangle H z` (`z` lies on a directed triangle of `H`).
   - `minCEK4_offTri_outNbr_intercyclic`: for every `z` with `¬ OnTriangle H z`,
     `H.induce (outNeighbors H z)` has no two vertex-disjoint directed cycles.
   - `minCEK4_offTri_outNbr_sdiff_acyclic`: for every directed triangle `T = {a, b, c}` and
     universal predecessor `z ∈ univPreds H T` with `¬ OnTriangle H z`,
     `outNeighbors H z \ T` is a `4`-vertex acyclic subdigraph.
   - `minCEK4_offTri_univPreds_cycle_no_arc_from_tri` and
     `minCEK4_offTri_univPreds_cycle_extPred_receives_arc`: structural constraints on any cycle
     `C_Z ⊆ univPreds H T` disjoint from all directed triangles and on induced cycles in `E(C_Z)`.
3. **Section 3 — `ν_Δ = 2` Triangle-Free Orientation-Preserving Residual Contraction:**
   - `minCEK4_nuTriTwo_residual_structure`: deleting two vertex-disjoint triangles `T₁, T₂` when
     no third disjoint triangle exists leaves a nonempty, triangle-free, intercyclic orientation
     `H_res` with `vcycNum H_res = 1`.
   - `minCEK4_nuTriTwo_residual_contractArc_oriented_intercyclic`: out-pruned contraction of any
     arc `u → v` of `H_res` yields a nonempty intercyclic orientation `H'` with `vcycNum H' = 1`.
-/

namespace DATG.Targets.BT.K4InCycleStructure

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Targets.BT (HasKDisjointDirCycles vcycNum contractArc
  bermond_thomassen_k2 hasKDisjointDirCycles_of_contractArc
  vcycNum_eq_of_le_of_not_succ)
open DATG.Targets.BT.AllKSevenAndHighGirth (MinCEK4)

/-! ## Section 1: Exact `3`-Cut Classification & `4`-Strong-Connectivity at Girth `≥ 4` -/

section ThreeCutAndFourStrong

/-- Exact equivalence between `BT.HasKDisjointDirCycles` and `SPaths.HasDisjointDirCycles`. -/
lemma hasKDisjointDirCycles_iff_hasDisjointDirCycles {V : Type*} (D : Digraph V) (k : ℕ) :
    HasKDisjointDirCycles D k ↔ HasDisjointDirCycles D k :=
  Iff.rfl

/-- Helper: if a directed cycle `c` lies inside `A ∪ B` (`Disjoint A B`) with zero arcs `B → A`
and meets `B`, then every vertex of `c` lies in `B`. -/
private lemma dicycle_subset_right_of_no_arc_right_left {V : Type*} [DecidableEq V]
    {D : Digraph V} {A B : Finset V}
    (hnoBA : ∀ b ∈ B, ∀ a ∈ A, ¬ D.adj b a)
    {c : List V} (hc : IsDirCycle D c) (hcAB : ∀ v ∈ c, v ∈ A ∨ v ∈ B)
    {x₀ : V} (hx₀c : x₀ ∈ c) (hx₀B : x₀ ∈ B) :
    ∀ v ∈ c, v ∈ B := by
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp hx₀c
  have hlen_pos : 0 < c.length := by omega
  have hwalkB : ∀ d : ℕ, c[(i₀ + d) % c.length]'(Nat.mod_lt _ hlen_pos) ∈ B := by
    intro d
    induction d with
    | zero =>
      have hmod : (i₀ + 0) % c.length = i₀ := by simpa using Nat.mod_eq_of_lt hi₀
      have hge : c[(i₀ + 0) % c.length]'(Nat.mod_lt _ hlen_pos) = c[i₀]'hi₀ := by congr 1
      rw [hge, hget₀]; exact hx₀B
    | succ d ih =>
      let idx := (i₀ + d) % c.length
      have hidx_lt : idx < c.length := Nat.mod_lt _ hlen_pos
      have hadj := dicycle_adj_succ hc idx hidx_lt
      have hmod_eq : (idx + 1) % c.length = (i₀ + (d + 1)) % c.length := by
        dsimp only [idx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hge : c[(idx + 1) % c.length]'(Nat.mod_lt _ hlen_pos) =
          c[(i₀ + (d + 1)) % c.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
      rw [hge] at hadj
      rcases hcAB _ (List.getElem_mem (Nat.mod_lt _ hlen_pos)) with hA | hB
      · exact False.elim (hnoBA _ ih _ hA hadj)
      · exact hB
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  let d : ℕ := (j + c.length - i₀) % c.length
  have hmod : (i₀ + d) % c.length = j := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i₀ + (j + c.length - i₀) = j + c.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hge : c[(i₀ + d) % c.length]'(Nat.mod_lt _ hlen_pos) = c[j]'hj := by congr 1
  exact hge ▸ hwalkB d

/-- Core anatomy of any strong cut `S` of size `≤ 3` in a `MinCEK4`. -/
private theorem minCEK4_cut_le_three_anatomy {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {S A B : Finset (Fin N)} (hSle : S.card ≤ 3) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : Disjoint A B) (_hSA : Disjoint S A) (hSB : Disjoint S B)
    (huniv : S ∪ A ∪ B = Finset.univ) (hnoBA : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) :
    S.card = 3 ∧
    (∃ t₁ t₂ t₃ : Fin N, IsDirTriangle H t₁ t₂ t₃ ∧ S = {t₁, t₂, t₃}) ∧
    AcyclicOn H A ∧
    (∀ a ∈ A, (∀ u ∈ A, ¬ H.adj u a) → inNeighbors H a = S) ∧
    univPreds H S ⊆ B ∧
    IsOriented (H.induce B) ∧
    (∀ b : {v : Fin N // v ∈ B}, 4 ≤ outDeg (H.induce B) b) ∧
    (∀ b : {v : Fin N // v ∈ B}, outDeg (H.induce B) b = 4 ↔ b.1 ∈ univPreds H S) ∧
    InCycleAtDeg (H.induce B) 4 ∧
    ¬ HasKDisjointDirCycles (H.induce B) 3 := by
  have : Nonempty {v : Fin N // v ∈ B} := by obtain ⟨b, hb⟩ := hBne; exact ⟨⟨b, hb⟩⟩
  -- Exact out-degree split for `b ∈ B`: `7 = outDeg (H.induce B) b + |S ∩ outNeighbors H b|`.
  have hB_out_split : ∀ b : {v : Fin N // v ∈ B},
      outDeg (H.induce B) b + (S.filter fun w => H.adj b.1 w).card = 7 := fun b => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj : Disjoint (B.filter fun w => H.adj b.1 w) (S.filter fun w => H.adj b.1 w) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact Finset.disjoint_right.mp hSB (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj]
    have heq : (B.filter fun w => H.adj b.1 w) ∪ (S.filter fun w => H.adj b.1 w) =
        outNeighbors H b.1 := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hbw
        have hwall : w ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ w
        simp only [Finset.mem_union] at hwall
        rcases hwall with (hwS | hwA) | hwB
        · exact Or.inr ⟨hwS, hbw⟩
        · exact False.elim (hnoBA b.1 b.2 w hwA hbw)
        · exact Or.inl ⟨hwB, hbw⟩
    rw [heq, card_outNeighbors, hCE.out_regular_seven b.1]
  have hB_deg4 : ∀ b : {v : Fin N // v ∈ B}, 4 ≤ outDeg (H.induce B) b := fun b => by
    have hsp := hB_out_split b
    have hle : (S.filter fun w => H.adj b.1 w).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- By `bermond_thomassen_k2`, `H.induce B` contains `2` disjoint cycles `C₁, C₂`.
  have hB2 : HasKDisjointDirCycles (H.induce B) 2 :=
    bermond_thomassen_k2 (H.induce B) fun b => by have := hB_deg4 b; omega
  obtain ⟨CB, hCB_cyc, hCB_inB, hCB_disj⟩ := lift_hasDisjointDirCycles_from_induce hB2
  -- `A` must be acyclic, else `K ⊆ A`, `C' ⊆ E(K)`, `CB 0`, `CB 1` yield `4` disjoint cycles in `H`.
  have hAacyc : AcyclicOn H A := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c₀ hc₀ hc₀A
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₀
    have hK_A : ∀ v ∈ K, v ∈ A := fun v hv => hc₀A v (hK_sub v hv)
    obtain ⟨C', hC'_cyc, hC'_prop⟩ := external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hK_ind
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hK_ind.1 hC'_cyc (hCB_cyc 0) (hCB_cyc 1)
      (fun v hvK hvC' => (hC'_prop v hvC').1 hvK)
      (fun v hvK hv0 => Finset.disjoint_left.mp hAB (hK_A v hvK) (hCB_inB 0 v hv0))
      (fun v hvK hv1 => Finset.disjoint_left.mp hAB (hK_A v hvK) (hCB_inB 1 v hv1))
      (fun v hvC' hv0 => by
        obtain ⟨_, x, hxK, hvx⟩ := hC'_prop v hvC'
        exact hnoBA v (hCB_inB 0 v hv0) x (hK_A x hxK) hvx)
      (fun v hvC' hv1 => by
        obtain ⟨_, x, hxK, hvx⟩ := hC'_prop v hvC'
        exact hnoBA v (hCB_inB 1 v hv1) x (hK_A x hxK) hvx)
      (hCB_disj 0 1 (by decide)))
  -- Every source `a ∈ A` satisfies `inNeighbors H a ⊆ S`, forcing `S.card = 3` and `inNeighbors H a = S`.
  have hsrc_in_sub : ∀ a ∈ A, (∀ u ∈ A, ¬ H.adj u a) → inNeighbors H a ⊆ S := by
    intro a haA hasrc u hu
    have hua : H.adj u a := mem_inNeighbors_iff.mp hu
    have huall : u ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ u
    simp only [Finset.mem_union] at huall
    rcases huall with (huS | huA) | huB
    · exact huS
    · exact False.elim (hasrc u huA hua)
    · exact False.elim (hnoBA u huB a haA hua)
  obtain ⟨a₀, ha₀A, ha₀src⟩ := exists_source_on hAacyc hAne
  have hS3 : S.card = 3 := by
    have hle := Finset.card_le_card (hsrc_in_sub a₀ ha₀A ha₀src)
    rw [card_inNeighbors] at hle
    have h3 := hCE.inDeg_ge_three a₀
    omega
  have hsrc_in_eq : ∀ a ∈ A, (∀ u ∈ A, ¬ H.adj u a) → inNeighbors H a = S := fun a haA hasrc =>
    Finset.eq_of_subset_of_card_le (hsrc_in_sub a haA hasrc)
      (by rw [card_inNeighbors, hS3]; exact hCE.inDeg_ge_three a)
  -- `S = inNeighbors H a₀` is a directed triangle.
  have hS_tri : ∃ t₁ t₂ t₃ : Fin N, IsDirTriangle H t₁ t₂ t₃ ∧ S = {t₁, t₂, t₃} := by
    have hin_a₀ : ∃ u : Fin N, H.adj u a₀ := by
      have hpos : 0 < inDeg H a₀ := by have := hCE.inDeg_ge_three a₀; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨cT, hcT_ind, hcT_in⟩ :=
      arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_a₀
    have hcT_sub_S : cT.toFinset ⊆ S := fun u hu =>
      hsrc_in_eq a₀ ha₀A ha₀src ▸ mem_inNeighbors_iff.mpr (hcT_in u (List.mem_toFinset.mp hu))
    have hlen3 := oriented_dicycle_length_ge_three hCE.oriented hcT_ind.1
    have hle3 := Finset.card_le_card hcT_sub_S
    rw [List.toFinset_card_of_nodup hcT_ind.1.choose_spec.1, hS3] at hle3
    have hcT3 : cT.length = 3 := by omega
    have hset_eq : cT.toFinset = S := Finset.eq_of_subset_of_card_le hcT_sub_S
      (by rw [List.toFinset_card_of_nodup hcT_ind.1.choose_spec.1, hS3]; exact hlen3)
    have hcT_cyc := hcT_ind.1
    generalize hcTeq : cT = c at hcT3 hset_eq hcT_cyc
    rcases hcT_cyc with ⟨_, _, hw, hcl⟩
    match c, hcT3 with
    | [t₁, t₂, t₃], _ =>
      simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.head_cons] at hw hcl
      refine ⟨t₁, t₂, t₃, isDirTriangle_of_adj hw.1 hw.2.1 hcl, ?_⟩
      simpa using hset_eq.symm
  -- `univPreds H S ⊆ B`.
  have hU_sub_B : univPreds H S ⊆ B := by
    intro z hzU
    have hz_not_S : z ∉ S := Finset.disjoint_left.mp (disjoint_univPreds_self H S) hzU
    have hzall : z ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ z
    simp only [Finset.mem_union] at hzall
    rcases hzall with (hzS | hzA) | hzB
    · exact False.elim (hz_not_S hzS)
    · -- No `S → z` (orientation) and no `B → z` (`hnoBA`), so `inNeighbors H z ⊆ A`, contradicting `hAacyc`.
      have hin_z : ∃ u : Fin N, H.adj u z := by
        have hpos : 0 < inDeg H z := by have := hCE.inDeg_ge_three z; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, (Finset.mem_filter.mp hu).2⟩
      obtain ⟨cz, hcz_ind, hcz_in⟩ :=
        arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_z
      refine False.elim (acyclicOn_iff_no_dirCycle_in.mp hAacyc cz hcz_ind.1 fun u hu => ?_)
      have huz : H.adj u z := hcz_in u hu
      have huall : u ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ u
      simp only [Finset.mem_union] at huall
      rcases huall with (huS | huA) | huB
      · exact False.elim (hCE.oriented z u ((mem_univPreds_iff.mp hzU) u huS) huz)
      · exact huA
      · exact False.elim (hnoBA u huB z hzA huz)
    · exact hzB
  have horiB : IsOriented (H.induce B) := fun u v huv hvu => hCE.oriented u.1 v.1 huv hvu
  have hB_deg4_iff : ∀ b : {v : Fin N // v ∈ B},
      outDeg (H.induce B) b = 4 ↔ b.1 ∈ univPreds H S := fun b => by
    have hsp := hB_out_split b
    rw [mem_univPreds_iff]
    constructor
    · intro h4 s hsS
      have hcard3 : (S.filter fun w => H.adj b.1 w).card = 3 := by omega
      have heq : (S.filter fun w => H.adj b.1 w) = S :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hsF : s ∈ S.filter fun w => H.adj b.1 w := heq.symm ▸ hsS
      exact (Finset.mem_filter.mp hsF).2
    · intro hall
      have heq : (S.filter fun w => H.adj b.1 w) = S := by
        ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hall w
      rw [heq, hS3] at hsp
      omega
  have hB_inCycle : InCycleAtDeg (H.induce B) 4 := by
    intro b hb4
    have hbU : b.1 ∈ univPreds H S := (hB_deg4_iff b).mp hb4
    have hin_b : ∃ u : Fin N, H.adj u b.1 := by
      have hpos : 0 < inDeg H b.1 := by have := hCE.inDeg_ge_three b.1; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨cb, hcb_ind, hcb_in⟩ :=
      arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_b
    have hcb_AB : ∀ u ∈ cb, u ∈ A ∨ u ∈ B := fun u hu => by
      have hub : H.adj u b.1 := hcb_in u hu
      have huall : u ∈ S ∪ A ∪ B := huniv ▸ Finset.mem_univ u
      simp only [Finset.mem_union] at huall
      rcases huall with (huS | huA) | huB
      · exact False.elim (hCE.oriented b.1 u ((mem_univPreds_iff.mp hbU) u huS) hub)
      · exact Or.inl huA
      · exact Or.inr huB
    have hexB : ∃ x₀ ∈ cb, x₀ ∈ B := by
      by_contra hnone
      push Not at hnone
      exact acyclicOn_iff_no_dirCycle_in.mp hAacyc cb hcb_ind.1 fun u hu =>
        (hcb_AB u hu).resolve_right (hnone u hu)
    obtain ⟨x₀, hx₀c, hx₀B⟩ := hexB
    have hcb_B : ∀ u ∈ cb, u ∈ B :=
      dicycle_subset_right_of_no_arc_right_left hnoBA hcb_ind.1 hcb_AB hx₀c hx₀B
    obtain ⟨cb', hcb', hmap⟩ := restrict_dirCycle_to_induce (S := B) hcb_ind.1 hcb_B
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨cb', hcb', fun u hu => ?_⟩
    exact hcb_in u.1 (hmap ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)
  have hB_no3 : ¬ HasKDisjointDirCycles (H.induce B) 3 := by
    intro h3
    obtain ⟨C3, hC3_cyc, hC3_inB, hC3_disj⟩ := lift_hasDisjointDirCycles_from_induce h3
    obtain ⟨t₁, t₂, t₃, htri, hSeq⟩ := hS_tri
    have htri_inS : ∀ v ∈ [t₁, t₂, t₃], v ∈ S := fun v hv => by
      rw [hSeq]; simpa using hv
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      htri.isDirCycle (hC3_cyc 0) (hC3_cyc 1) (hC3_cyc 2)
      (fun v hvt hv0 => Finset.disjoint_left.mp hSB (htri_inS v hvt) (hC3_inB 0 v hv0))
      (fun v hvt hv1 => Finset.disjoint_left.mp hSB (htri_inS v hvt) (hC3_inB 1 v hv1))
      (fun v hvt hv2 => Finset.disjoint_left.mp hSB (htri_inS v hvt) (hC3_inB 2 v hv2))
      (hC3_disj 0 1 (by decide)) (hC3_disj 0 2 (by decide)) (hC3_disj 1 2 (by decide)))
  exact ⟨hS3, hS_tri, hAacyc, hsrc_in_eq, hU_sub_B, horiB, hB_deg4, hB_deg4_iff, hB_inCycle, hB_no3⟩

/-- **Every `MinCEK4` is `3`-Strongly-Connected.** -/
theorem minCEK4_three_strong {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H) :
    IsKStrong H 3 := by
  rw [isKStrong_iff_no_small_cut]
  refine ⟨by rw [Fintype.card_fin]; have := hCE.card_ge_fifteen; omega, ?_⟩
  intro S A B hS3 hAne hBne hAB hSA hSB huniv
  by_contra hnoBA
  push Not at hnoBA
  have hcard3 := (minCEK4_cut_le_three_anatomy hCE (by omega) hAne hBne hAB hSA hSB huniv hnoBA).1
  omega

/-- **Exact `3`-Cut Classification for `MinCEK4`:**
Every `3`-vertex strong cut `S` (`H - S = A ⊔ B`, `A, B` nonempty, zero arcs `B → A`) is a
directed triangle `S = T`, `A` is acyclic, every source `a ∈ A` satisfies `inNeighbors H a = T`,
`univPreds H T ⊆ B`, and `H.induce B` is a `δ⁺ ≥ 4`, `InCycleAtDeg 4`, `ν ≤ 2` orientation. -/
theorem minCEK4_three_cut_is_triangle_inCycle {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {S A B : Finset (Fin N)} (hS3 : S.card = 3) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : Disjoint A B) (hSA : Disjoint S A) (hSB : Disjoint S B)
    (huniv : S ∪ A ∪ B = Finset.univ) (hnoBA : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) :
    (∃ t₁ t₂ t₃ : Fin N, IsDirTriangle H t₁ t₂ t₃ ∧ S = {t₁, t₂, t₃}) ∧
    AcyclicOn H A ∧
    (∀ a ∈ A, (∀ u ∈ A, ¬ H.adj u a) → inNeighbors H a = S) ∧
    univPreds H S ⊆ B ∧
    IsOriented (H.induce B) ∧
    (∀ b : {v : Fin N // v ∈ B}, 4 ≤ outDeg (H.induce B) b) ∧
    (∀ b : {v : Fin N // v ∈ B}, outDeg (H.induce B) b = 4 ↔ b.1 ∈ univPreds H S) ∧
    InCycleAtDeg (H.induce B) 4 ∧
    ¬ HasKDisjointDirCycles (H.induce B) 3 :=
  (minCEK4_cut_le_three_anatomy hCE hS3.le hAne hBne hAB hSA hSB huniv hnoBA).2

/-- **Unconditional `4`-Strong-Connectivity for Triangle-Free `MinCEK4` (Girths `4, 5, 6`):**
Every triangle-free `MinCEK4` is `4`-strongly-connected. -/
theorem minCEK4_triangleFree_four_strong {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (htf : IsTriangleFree H) :
    IsKStrong H 4 := by
  rw [isKStrong_iff_no_small_cut]
  refine ⟨by rw [Fintype.card_fin]; have := hCE.card_ge_fifteen; omega, ?_⟩
  intro S A B hS4 hAne hBne hAB hSA hSB huniv
  by_contra hnoBA
  push Not at hnoBA
  obtain ⟨t₁, t₂, t₃, htri, _⟩ :=
    (minCEK4_cut_le_three_anatomy hCE (by omega) hAne hBne hAB hSA hSB huniv hnoBA).2.1
  exact isTriangleFree_iff_no_isDirTriangle.mp htf t₁ t₂ t₃ htri

/-- **Forbidden `K_{4,4}` for Triangle-Free `MinCEK4` (Girths `4, 5, 6`):**
No triangle-free `MinCEK4` contains a complete directed biclique `K_{4,4}`. -/
theorem minCEK4_triangleFree_no_K44 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (htf : IsTriangleFree H) :
    ¬ HasDirBiclique H 4 4 := fun hbic =>
  hCE.no_four_cycles (hasDisjointDirCycles_of_isKStrong_of_hasDirBiclique
    (minCEK4_triangleFree_four_strong hCE htf) hbic)

end ThreeCutAndFourStrong

/-! ## Section 2: Off-Triangle Dominator Acyclicity -/

section OffTriangleStructure

/-- Vertex `z` lies on at least one directed triangle of `D`. -/
def OnTriangle {V : Type*} (D : Digraph V) (z : V) : Prop :=
  ∃ a b : V, D.adj z a ∧ D.adj a b ∧ D.adj b z

/-- **Off-Triangle Out-Neighborhood Intercyclicity:**
In any `MinCEK4`, if `z` lies on no directed triangle (`¬ OnTriangle H z`), then
`H.induce (outNeighbors H z)` has no two pairwise vertex-disjoint directed cycles. -/
theorem minCEK4_offTri_outNbr_intercyclic {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {z : Fin N} (hnoTri : ¬ OnTriangle H z) :
    ¬ HasKDisjointDirCycles (H.induce (outNeighbors H z)) 2 := by
  intro h2
  obtain ⟨K, hK_cyc, hK_out, hK_disj⟩ := lift_hasDisjointDirCycles_from_induce h2
  have hin_z : ∃ u : Fin N, H.adj u z := by
    have hpos : 0 < inDeg H z := by have := hCE.inDeg_ge_three z; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  obtain ⟨Cz, hCz_ind, hCz_in⟩ :=
    arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_z
  obtain ⟨C', hC'_cyc, hC'_prop⟩ :=
    external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hCz_ind
  refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad (hK_cyc 0) (hK_cyc 1) hCz_ind.1 hC'_cyc
    (hK_disj 0 1 (by decide))
    (fun v hv0 hvC => hCE.oriented z v (mem_outNeighbors_iff.mp (hK_out 0 v hv0)) (hCz_in v hvC))
    (fun v hv0 hvC' => by
      obtain ⟨_, p, hpCz, hvp⟩ := hC'_prop v hvC'
      exact hnoTri ⟨v, p, mem_outNeighbors_iff.mp (hK_out 0 v hv0), hvp, hCz_in p hpCz⟩)
    (fun v hv1 hvC => hCE.oriented z v (mem_outNeighbors_iff.mp (hK_out 1 v hv1)) (hCz_in v hvC))
    (fun v hv1 hvC' => by
      obtain ⟨_, p, hpCz, hvp⟩ := hC'_prop v hvC'
      exact hnoTri ⟨v, p, mem_outNeighbors_iff.mp (hK_out 1 v hv1), hvp, hCz_in p hpCz⟩)
    (fun v hvCz hvC' => (hC'_prop v hvC').1 hvCz))

/-- **Off-Triangle Dominator Acyclicity:**
In any `MinCEK4`, for any directed triangle `T = {a, b, c}` and any universal predecessor
`z ∈ univPreds H T` lying on no directed triangle (`¬ OnTriangle H z`), `outNeighbors H z \ T`
is a `4`-vertex acyclic subdigraph. -/
theorem minCEK4_offTri_outNbr_sdiff_acyclic {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {a b c z : Fin N} (htri : IsDirTriangle H a b c)
    (hzU : z ∈ univPreds H {a, b, c}) (hnoTri : ¬ OnTriangle H z) :
    AcyclicOn H (outNeighbors H z \ {a, b, c}) ∧ (outNeighbors H z \ {a, b, c}).card = 4 := by
  have hT_sub : ({a, b, c} : Finset (Fin N)) ⊆ outNeighbors H z := fun t ht =>
    mem_outNeighbors_iff.mpr ((mem_univPreds_iff.mp hzU) t ht)
  have hT_card : ({a, b, c} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hcard4 : (outNeighbors H z \ {a, b, c}).card = 4 := by
    rw [Finset.card_sdiff_of_subset hT_sub, card_outNeighbors, hCE.out_regular_seven z, hT_card]
  refine ⟨?_, hcard4⟩
  rw [acyclicOn_iff_no_dirCycle_in]
  intro K hK hKsub
  obtain ⟨T', hT', hT'map⟩ := restrict_dirCycle_to_induce (S := outNeighbors H z) htri.isDirCycle
    fun v hv => hT_sub (by simpa using hv)
  obtain ⟨K', hK', hK'map⟩ := restrict_dirCycle_to_induce (S := outNeighbors H z) hK
    fun v hv => (Finset.mem_sdiff.mp (hKsub v hv)).1
  refine minCEK4_offTri_outNbr_intercyclic hCE hnoTri
    (hasDisjointDirCycles_two_of_pair hT' hK' fun v hvT hvK => ?_)
  have hvT' : v.1 ∈ [a, b, c] := hT'map ▸ List.mem_map.mpr ⟨v, hvT, rfl⟩
  have hvK' : v.1 ∈ K := hK'map ▸ List.mem_map.mpr ⟨v, hvK, rfl⟩
  exact (Finset.mem_sdiff.mp (hKsub v.1 hvK')).2 (by simpa using hvT')

/-- **Zero Arcs from `T` to `E(C_Z)` for an Off-Triangle Dominator Cycle `C_Z ⊆ univPreds H T`:**
No vertex of `T` lies in or sends an arc to any external predecessor of `C_Z`. -/
theorem minCEK4_offTri_univPreds_cycle_no_arc_from_tri {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {a b c : Fin N} {CZ : List (Fin N)}
    (hCZ_sub : ∀ z ∈ CZ, z ∈ univPreds H {a, b, c} ∧ ¬ OnTriangle H z)
    {u : Fin N} (hu : ∃ z ∈ CZ, H.adj u z) :
    u ∉ ({a, b, c} : Finset (Fin N)) ∧ ∀ t ∈ ({a, b, c} : Finset (Fin N)), ¬ H.adj t u := by
  obtain ⟨z, hzCZ, huz⟩ := hu
  obtain ⟨hzU, hzNoTri⟩ := hCZ_sub z hzCZ
  refine ⟨fun huT => hCE.oriented z u ((mem_univPreds_iff.mp hzU) u huT) huz, fun t htT htu => ?_⟩
  exact hzNoTri ⟨t, u, (mem_univPreds_iff.mp hzU) t htT, htu, huz⟩

/-- **Forced Arc from `C_Z` to Every Induced Cycle in `E(C_Z)`:**
For any directed triangle `T = {a, b, c}` and any cycle `C_Z ⊆ univPreds H T` disjoint from all
triangles, every induced directed cycle `C₂` contained in the external predecessors `E(C_Z)` must
receive at least one arc from `C_Z`. -/
theorem minCEK4_offTri_univPreds_cycle_extPred_receives_arc {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {a b c : Fin N} (htri : IsDirTriangle H a b c)
    {CZ C₂ : List (Fin N)} (hCZ : IsDirCycle H CZ)
    (hCZ_sub : ∀ z ∈ CZ, z ∈ univPreds H {a, b, c} ∧ ¬ OnTriangle H z)
    (hC₂_ind : IsInducedDirCycle H C₂)
    (hC₂_ext : ∀ u ∈ C₂, u ∉ CZ ∧ ∃ z ∈ CZ, H.adj u z) :
    ∃ z ∈ CZ, ∃ w ∈ C₂, H.adj z w := by
  by_contra hno
  push Not at hno
  obtain ⟨C₃, hC₃_cyc, hC₃_prop⟩ :=
    external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hC₂_ind
  refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad htri.isDirCycle hCZ hC₂_ind.1 hC₃_cyc
    (fun v hvT hvCZ =>
      Finset.disjoint_left.mp (disjoint_univPreds_self H {a, b, c}) (hCZ_sub v hvCZ).1
        (by simpa using hvT))
    (fun v hvT hvC₂ =>
      (minCEK4_offTri_univPreds_cycle_no_arc_from_tri hCE hCZ_sub (hC₂_ext v hvC₂).2).1
        (by simpa using hvT))
    (fun v hvT hvC₃ => by
      obtain ⟨_, w, hwC₂, hvw⟩ := hC₃_prop v hvC₃
      exact (minCEK4_offTri_univPreds_cycle_no_arc_from_tri hCE hCZ_sub (hC₂_ext w hwC₂).2).2
        v (by simpa using hvT) hvw)
    (fun v hvCZ hvC₂ => (hC₂_ext v hvC₂).1 hvCZ)
    (fun v hvCZ hvC₃ => by
      obtain ⟨_, w, hwC₂, hvw⟩ := hC₃_prop v hvC₃
      exact hno v hvCZ w hwC₂ hvw)
    (fun v hvC₂ hvC₃ => (hC₃_prop v hvC₃).1 hvC₂))

end OffTriangleStructure

/-! ## Section 3: `ν_Δ = 2` Triangle-Free Orientation-Preserving Residual Contraction -/

section NuTriTwoResidualContraction

/-- **Structure of the Residual `H_res = H - (T₁ ∪ T₂)` under `ν_Δ = 2`:**
Deleting two vertex-disjoint directed triangles `T₁, T₂` from a `MinCEK4` when no third disjoint
triangle exists yields a nonempty, triangle-free, intercyclic orientation (`vcycNum = 1`) with
`δ⁺(H_res) ≥ 1`. -/
theorem minCEK4_nuTriTwo_residual_structure {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin N}
    (ht₁ : IsDirTriangle H a₁ b₁ c₁) (ht₂ : IsDirTriangle H a₂ b₂ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    (hnoTri3 : IsTriangleFree (H.induce (Finset.univ \ ({a₁, b₁, c₁} ∪ {a₂, b₂, c₂})))) :
    let P : Finset (Fin N) := {a₁, b₁, c₁} ∪ {a₂, b₂, c₂}
    let R : Finset (Fin N) := Finset.univ \ P
    let Hres := H.induce R
    9 ≤ R.card ∧
    Nonempty {v : Fin N // v ∈ R} ∧
    IsOriented Hres ∧
    IsTriangleFree Hres ∧
    (∀ w : {v : Fin N // v ∈ R}, 1 ≤ outDeg Hres w) ∧
    HasKDisjointDirCycles Hres 1 ∧
    ¬ HasKDisjointDirCycles Hres 2 ∧
    vcycNum Hres = 1 := by
  intro P R Hres
  have hT₁_card : ({a₁, b₁, c₁} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ht₁.1, ht₁.2.2.1.symm]), Finset.card_pair ht₁.2.1]
  have hT₂_card : ({a₂, b₂, c₂} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ht₂.1, ht₂.2.2.1.symm]), Finset.card_pair ht₂.2.1]
  have hP_card : P.card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, hT₁_card, hT₂_card]
  have hR_card : 9 ≤ R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hP_card]
    have := hCE.card_ge_fifteen; omega
  have hRne : Nonempty {v : Fin N // v ∈ R} := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    exact ⟨⟨w, hw⟩⟩
  have horiR : IsOriented Hres := fun u v huv hvu => hCE.oriented u.1 v.1 huv hvu
  have hdegR : ∀ w : {v : Fin N // v ∈ R}, 1 ≤ outDeg Hres w := fun w => by
    rw [outDeg_induce_eq_filter_card]
    have hsub : outNeighbors H w.1 ⊆ (R.filter fun x => H.adj w.1 x) ∪ P := by
      intro x hx
      have hwx : H.adj w.1 x := mem_outNeighbors_iff.mp hx
      by_cases hxP : x ∈ P
      · exact Finset.mem_union_right _ hxP
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxP⟩, hwx⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_outNeighbors, hCE.out_regular_seven w.1, hP_card] at hle
    omega
  have hhas1 : HasKDisjointDirCycles Hres 1 := by
    obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos Hres hdegR
    exact ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  have hno2 : ¬ HasKDisjointDirCycles Hres 2 := by
    intro h2
    obtain ⟨C2, hC2_cyc, hC2_inR, hC2_disj⟩ := lift_hasDisjointDirCycles_from_induce h2
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
      ht₁.isDirCycle ht₂.isDirCycle (hC2_cyc 0) (hC2_cyc 1)
      (fun v hv1 hv2 => Finset.disjoint_left.mp hdisj (by simpa using hv1) (by simpa using hv2))
      (fun v hv1 hvC => (Finset.mem_sdiff.mp (hC2_inR 0 v hvC)).2
        (Finset.mem_union_left _ (by simpa using hv1)))
      (fun v hv1 hvC => (Finset.mem_sdiff.mp (hC2_inR 1 v hvC)).2
        (Finset.mem_union_left _ (by simpa using hv1)))
      (fun v hv2 hvC => (Finset.mem_sdiff.mp (hC2_inR 0 v hvC)).2
        (Finset.mem_union_right _ (by simpa using hv2)))
      (fun v hv2 hvC => (Finset.mem_sdiff.mp (hC2_inR 1 v hvC)).2
        (Finset.mem_union_right _ (by simpa using hv2)))
      (hC2_disj 0 1 (by decide)))
  exact ⟨hR_card, hRne, horiR, hnoTri3, hdegR, hhas1, hno2, vcycNum_eq_of_le_of_not_succ hhas1 hno2⟩

/-- **Triangle-Free Orientation-Preserving Residual Contraction (`ν_Δ = 2`):**
Contracting any arc `u → v` of the residual `H_res = H - (T₁ ∪ T₂)` yields a nonempty intercyclic
**orientation** `H' = contractArc H_res u v` (zero digons, `δ⁺(H') ≥ 1`, and `vcycNum H' = 1`). -/
theorem minCEK4_nuTriTwo_residual_contractArc_oriented_intercyclic {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {a₁ b₁ c₁ a₂ b₂ c₂ : Fin N}
    (ht₁ : IsDirTriangle H a₁ b₁ c₁) (ht₂ : IsDirTriangle H a₂ b₂ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset (Fin N)) {a₂, b₂, c₂})
    (hnoTri3 : IsTriangleFree (H.induce (Finset.univ \ ({a₁, b₁, c₁} ∪ {a₂, b₂, c₂}))))
    {u v : {x : Fin N // x ∈ Finset.univ \ ({a₁, b₁, c₁} ∪ {a₂, b₂, c₂})}}
    (huv : (H.induce (Finset.univ \ ({a₁, b₁, c₁} ∪ {a₂, b₂, c₂}))).adj u v) :
    let Hres := H.induce (Finset.univ \ ({a₁, b₁, c₁} ∪ {a₂, b₂, c₂}))
    let H' := contractArc Hres u v
    Nonempty {w : {x : Fin N // x ∈ Finset.univ \ ({a₁, b₁, c₁} ∪ {a₂, b₂, c₂})} // w ≠ u} ∧
    IsOriented H' ∧
    (∀ w, 1 ≤ outDeg H' w) ∧
    HasKDisjointDirCycles H' 1 ∧
    ¬ HasKDisjointDirCycles H' 2 ∧
    vcycNum H' = 1 := by
  intro Hres H'
  obtain ⟨_, _, horiR, htfR, hdegR, _, hno2R, _⟩ :=
    minCEK4_nuTriTwo_residual_structure hCE ht₁ ht₂ hdisj hnoTri3
  have hne_vu : v ≠ u := fun h => Hres.loopless u (h ▸ huv)
  have hne' : Nonempty {w : {x : Fin N // x ∈ Finset.univ \ ({a₁, b₁, c₁} ∪ {a₂, b₂, c₂})} // w ≠ u} :=
    ⟨⟨v, hne_vu⟩⟩
  have hori' : IsOriented H' :=
    isOriented_contractArcOutPruned_of_triangleFree horiR htfR huv
  have hdeg' : ∀ w, 1 ≤ outDeg H' w := by
    intro w
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (hdegR w.1)
    have hwz : Hres.adj w.1 z := (Finset.mem_filter.mp hz).2
    by_cases hwv : w.1 = v
    · have hzu : z ≠ u := fun h => horiR u v huv (hwv ▸ h ▸ hwz)
      have hne_wz : w ≠ ⟨z, hzu⟩ := fun h => Hres.loopless w.1 (congrArg Subtype.val h ▸ hwz)
      refine Finset.card_pos.mpr ⟨⟨z, hzu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_wz, ?_⟩⟩
      simp only [hwv, ↓reduceIte]; exact hwv ▸ hwz
    · by_cases hzu : z = u
      · subst hzu
        have hne_wv : w ≠ ⟨v, hne_vu⟩ := fun h => hwv (congrArg Subtype.val h)
        refine Finset.card_pos.mpr ⟨⟨v, hne_vu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_wv, ?_⟩⟩
        simp only [hwv, ↓reduceIte]; exact Or.inr hwz
      · have hne_wz : w ≠ ⟨z, hzu⟩ := fun h => Hres.loopless w.1 (congrArg Subtype.val h ▸ hwz)
        refine Finset.card_pos.mpr ⟨⟨z, hzu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_wz, ?_⟩⟩
        by_cases hzv : z = v
        · simp only [hwv, hzv, ↓reduceIte]; exact Or.inl (hzv ▸ hwz)
        · simp only [hwv, hzv, ↓reduceIte]; exact hwz
  have hhas1' : HasKDisjointDirCycles H' 1 := by
    obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos H' hdeg'
    exact ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  have hno2' : ¬ HasKDisjointDirCycles H' 2 := fun h2 =>
    hno2R (hasKDisjointDirCycles_of_contractArc huv h2)
  exact ⟨hne', hori', hdeg', hhas1', hno2', vcycNum_eq_of_le_of_not_succ hhas1' hno2'⟩

end NuTriTwoResidualContraction

end DATG.Targets.BT.K4InCycleStructure
