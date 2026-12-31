/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DirectedConnectivity
import DATG.Core.SPaths
import DATG.Core.InCyclePacking
import DATG.Core.IntercyclicClassification
import DATG.Core.FeedbackEntrances
import DATG.Core.EndpointAssignment
import DATG.Core.ArcDomRepair
import DATG.Targets.BT
import DATG.Targets.BT.ExactK3
import DATG.Targets.BT.AllKSevenAndHighGirth
import DATG.Targets.BT.K4InCycleStructure
import DATG.Targets.BT.K4FourExceptions
import DATG.Targets.BT.K4TriangleExchange
import DATG.Targets.BT.K4TriangleFreeMiracle
import DATG.Targets.BT.K4Rotation
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# DATG.Targets.BT.K4BoundedDamage — Bounded-Damage Triangle-Free Packing, Budgeted Hall Repair, `ν_Δ = 2` Exchange Dichotomy, & `ν_Δ = 3` Extended Exchange and Gate Collapse

Unconditional Lean 4 formalization of Wall 1 structural and packing theorems for minimal
counterexamples `MinCEK4` to the Bermond–Thomassen Conjecture at `k = 4`:

1. **Section 1 — Bounded-Damage Triangle-Free Master Suite (Theorem 2):**
   - `IsBoundedDamage` and `minCEK4_delete_triangle_isBoundedDamage`.
   - `external_predecessor_cycle_of_induced_offB`: local external predecessor cycle lemma off `B`.
   - `bounded_damage_acyclic_outNeighbors_offB`: `O_H(v)`-acyclicity and source-omission cap on `U₀`.
   - `bounded_damage_triangleFree_master_double_count`: exact `ℕ`-clean and `ℤ`-form source-omission
     master double-count recovering `5 * |V| ≤ ∑ outDeg` at `B = ∅`.
   - `mantel_nine_undominated_cap_in_H_minus_T`: Mantel-9 undominated-arc cap (`≤ 9` per `O_H(t_i)`,
     `≤ min 27 (|B|^2 / 4)` total, undirected triangle-free).
   - `bounded_damage_shortest_cycle_three_hit_ceiling`: shortest-cycle `3`-hit ceiling,
     consecutive-triple rigidity, unique exit `c_i`, and `K_{3,3}`-freeness cap `≤ 2` at `B = ∅`.
2. **Section 2 — Zero-Exception `≤ 7`-to-`5` Assignment, Budgeted Hall (`2Δ ≤ |L|`), & 30-Vertex
   Non-Pruning Control (Theorem 3):**
   - `zero_exception_le7_to_5_assignment`: zero-exception `≤ 7`-to-`5` endpoint assignment lemma.
   - `triangleFree_arcDominated_budgeted_hall_three_cycles`: Hall defect `2 * Δ ≤ |L|` forces
     `HasDisjointDirCycles H 3`.
   - `bounded_damage_triangleFree_budgeted_hall_bound`: bounded-damage transfer bound.
   - `h30Digraph` & `sharp_triangleFree_30_no_pruning`: explicit `30`-vertex triangle-free,
     arc-dominated, `3`-strong, `K_{3,3}`-free non-pruning control with `|L| = 5`, `∑ d⁺ = 190`,
     all single-arc deletion closures dropping `δ⁺ < 4`, and `HasDisjointDirCycles h30Digraph 3`.
3. **Section 3 — `ν_Δ = 2` Exact Intercyclic Bad-Row Cap & `(3, 2)` Exchange Dichotomy (Theorem 4):**
   - `minCEK4_nuTriTwo_bad_row_cap`, `minCEK4_nuTriTwo_exchange_dichotomy`, and profile locks
     `pair_scc_profile_32_lock`, `pair_scc_profile_31_lock`, `pair_scc_profile_22_lock`.
4. **Section 4 — `ν_Δ = 3` Extended Move-1+2 Profile Massacre & `(3, 3, 1)` Gate Collapse (Theorem 5):**
   - `minCEK4_nuTriThree_extended_profile_massacre` and `minCEK4_sink331_gate_collapse`.
5. **Section 5 — Bounded-Damage Inclusion in `k = 3` In-Cycle & Cut Classification (Theorem 6):**
   - `bounded_damage_nu_le_two_is_k3_incycle_ce` and `bounded_damage_cut_classification`.
-/

namespace DATG.Targets.BT.K4BoundedDamage

open Finset
open scoped BigOperators

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.IntercyclicClassification
open DATG.Core.FeedbackEntrances
open DATG.Core.EndpointAssignment
open DATG.Targets.BT (HasKDisjointDirCycles)
open DATG.Targets.BT.AllKSevenAndHighGirth (MinCEK4)
open DATG.Targets.BT.K4InCycleStructure (OnTriangle minCEK4_three_strong
  minCEK4_three_cut_is_triangle_inCycle hasKDisjointDirCycles_iff_hasDisjointDirCycles)
open DATG.Targets.BT.K4FourExceptions (minCEK4_univPreds_triangle_ge_five
  minCEK4_two_cycle_inCycle_test)
open DATG.Targets.BT.K4TriangleExchange (LabTriTriple IsLabDisjTriple triVerts tripleVerts
  replacePos triHitCount IsSink322 IsSink331 Swap322 mem_triVerts_iff mem_tripleVerts_iff
  triVerts_eq_triple isLabDisjTriple_tri_isDirTriangle isLabDisjTriple_triVerts_card
  isLabDisjTriple_tripleVerts_card isLabDisjTriple_triVerts_disjoint tripleVerts_eq_biUnion
  isLabDisjTriple_complement_nonempty_and_acyclic isSink322_miss_spec swap322_preserves_valid
  swap322_ne occSet fixedPos changePos fixedVerts changeVerts outsideVerts
  fixedPos_disjoint_changePos mem_outsideVerts_of_not_mem
  minCEK4_no_K44_on_Y minCEK4_double_dominator_in_Y_and_card_le_three
  minCEK4_three_cut_complete_and_disjoint_Y)
open DATG.Targets.BT.K4TriangleFreeMiracle (MinCycleLenGe
  shortest_cycle_zero_entrance_of_hit_ge_three)
open DATG.Targets.BT.K4Rotation (ReachesInSet IsSurvivingSinkType minCEK4_sink_gates)

/-! ## Section 1: Bounded-Damage Framework & Triangle-Free Master Suite (Theorem 2) -/

section BoundedDamageMasterSuite

open scoped Classical

variable {V : Type*}

/-- Abstract bounded-damage orientation `(H, B, r)` modeled on deleting a directed triangle `T`
from a `MinCEK4`: oriented, `δ⁺ ≥ 4`, degree payback `d⁺(v) ≥ 4 + r(v)` with `1 ≤ r(v) ≤ 3` on `B`,
cyclic in-neighborhoods off `B`, and arc domination for every arc with at least one endpoint off `B`. -/
structure IsBoundedDamage [Fintype V] [DecidableEq V]
    (H : Digraph V) (B : Finset V) (r : V → ℕ) : Prop where
  hori : IsOriented H
  hdeg : ∀ v : V, 4 ≤ outDeg H v
  hr_pos : ∀ v ∈ B, 1 ≤ r v ∧ r v ≤ 3
  hr_zero : ∀ v : V, v ∉ B → r v = 0
  hpayback : ∀ v ∈ B, 4 + r v ≤ outDeg H v
  hincyc : ∀ v : V, v ∉ B → HasInCycle H v
  hdom_offB : ∀ u v : V, H.adj u v → (u ∉ B ∨ v ∉ B) → ∃ p : V, H.adj p u ∧ H.adj p v

/-- Deleting any directed triangle `T = {t₀, t₁, t₂}` from a `MinCEK4` produces a nonempty
bounded-damage orientation `(H, B, r)` with `∑ v ∈ B, r v = 18` and `|B| ≤ 18` and `ν(H) ≤ 2`. -/
theorem minCEK4_delete_triangle_isBoundedDamage {N : ℕ} {D : Digraph (Fin N)} (hCE : MinCEK4 N D)
    {t₀ t₁ t₂ : Fin N} (htri : IsDirTriangle D t₀ t₁ t₂) :
    let T : Finset (Fin N) := {t₀, t₁, t₂}
    let R : Finset (Fin N) := Finset.univ \ T
    let H : Digraph {v : Fin N // v ∈ R} := D.induce R
    let B : Finset {v : Fin N // v ∈ R} := Finset.univ.filter fun v => ∃ t ∈ T, D.adj t v.1
    let r : {v : Fin N // v ∈ R} → ℕ := fun v => (T.filter fun t => D.adj t v.1).card
    Nonempty {v : Fin N // v ∈ R} ∧
    IsBoundedDamage H B r ∧
    ¬ HasDisjointDirCycles H 3 ∧
    ∑ v ∈ B, r v = 18 ∧
    B.card ≤ 18 := by
  intro T R H B r
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hRcard : 12 ≤ R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
    have := hCE.card_ge_fifteen; omega
  have hRne : Nonempty {v : Fin N // v ∈ R} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < R.card); exact ⟨⟨v, hv⟩⟩
  have hori : IsOriented H := fun u v huv hvu => hCE.oriented u.1 v.1 huv hvu
  have hsplit : ∀ v : {x : Fin N // x ∈ R},
      outDeg H v + (T.filter fun t => D.adj v.1 t).card = 7 := fun v => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj : Disjoint (R.filter fun w => D.adj v.1 w) (T.filter fun t => D.adj v.1 t) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj]
    have heq : (R.filter fun w => D.adj v.1 w) ∪ (T.filter fun t => D.adj v.1 t) =
        outNeighbors D v.1 := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, R,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hwT : w ∈ T <;> tauto
    rw [heq, card_outNeighbors, hCE.out_regular_seven v.1]
  have hhr_le3 : ∀ v : {x : Fin N // x ∈ R},
      (T.filter fun t => D.adj v.1 t).card + r v ≤ 3 := fun v => by
    have hdisj : Disjoint (T.filter fun t => D.adj v.1 t) (T.filter fun t => D.adj t v.1) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact hCE.oriented v.1 t (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans hTcard.le
  have hpay : ∀ v : {x : Fin N // x ∈ R}, 4 + r v ≤ outDeg H v := fun v => by
    have h1 := hsplit v; have h2 := hhr_le3 v; omega
  have hBD : IsBoundedDamage H B r := by
    refine ⟨hori, fun v => by have := hpay v; omega, ?_, ?_, fun v _ => hpay v, ?_, ?_⟩
    · intro v hvB
      obtain ⟨t, htT, htv⟩ := (Finset.mem_filter.mp hvB).2
      exact ⟨Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htT, htv⟩⟩,
        (Finset.card_filter_le _ _).trans hTcard.le⟩
    · intro v hvB
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ v, t,
        (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩)
    · intro v hvB
      have hin_ex : ∃ u : Fin N, D.adj u v.1 := by
        have hpos : 0 < inDeg D v.1 := by have := hCE.inDeg_ge_three v.1; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos; exact ⟨u, (Finset.mem_filter.mp hu).2⟩
      obtain ⟨cy, hcy_ind, hcy_in⟩ :=
        arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated hin_ex
      have hcy_R : ∀ x ∈ cy, x ∈ R := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxT =>
          hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ v, x, hxT, hcy_in x hx⟩)⟩
      obtain ⟨cy', hcy', hmap⟩ := restrict_dirCycle_to_induce (S := R) hcy_ind.1 hcy_R
      exact hasInCycle_iff_exists_dirCycle_in.mpr ⟨cy', hcy', fun u hu =>
        hcy_in u.1 (hmap ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)⟩
    · intro u v huv hor
      obtain ⟨p, hpu, hpv⟩ := hCE.arc_dominated u.1 v.1 huv
      have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpT => by
        rcases hor with huB | hvB
        · exact huB (Finset.mem_filter.mpr ⟨Finset.mem_univ u, p, hpT, hpu⟩)
        · exact hvB (Finset.mem_filter.mpr ⟨Finset.mem_univ v, p, hpT, hpv⟩)⟩
      exact ⟨⟨p, hpR⟩, hpu, hpv⟩
  have hno3 : ¬ HasDisjointDirCycles H 3 := by
    intro h3
    obtain ⟨C, hC_cyc, hC_inR, hC_disj⟩ := lift_hasDisjointDirCycles_from_induce h3
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad htri.isDirCycle
      (hC_cyc 0) (hC_cyc 1) (hC_cyc 2)
      (fun v h1 h2 => (Finset.mem_sdiff.mp (hC_inR 0 v h2)).2 (by simpa [T] using h1))
      (fun v h1 h2 => (Finset.mem_sdiff.mp (hC_inR 1 v h2)).2 (by simpa [T] using h1))
      (fun v h1 h2 => (Finset.mem_sdiff.mp (hC_inR 2 v h2)).2 (by simpa [T] using h1))
      (hC_disj 0 1 (by decide)) (hC_disj 0 2 (by decide)) (hC_disj 1 2 (by decide)))
  have hsum18 : ∑ v ∈ B, r v = 18 := by
    have hsum_univ : ∑ v ∈ B, r v = ∑ v : {x : Fin N // x ∈ R}, r v := by
      refine Finset.sum_subset (Finset.subset_univ B) fun v _ hvB => hBD.hr_zero v hvB
    rw [hsum_univ]
    have hcomm : ∑ v : {x : Fin N // x ∈ R}, (T.filter fun t => D.adj t v.1).card =
        ∑ t ∈ T, (R.filter fun x => D.adj t x).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_bij (fun (v : {x : Fin N // x ∈ R}) _ => v.1)
        (fun v _ => v.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hcomm]
    have hout6 : ∀ t ∈ T, (R.filter fun x => D.adj t x).card = 6 := by
      intro t htT
      have hTin : (T.filter fun x => D.adj t x).card = 1 := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
        rcases htT with h | h | h
        · rw [h]
          have heq : T.filter (fun x => D.adj t₀ x) = {t₁} := by
            ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx | hx, hadj⟩
              · rw [hx] at hadj; exact (D.loopless _ hadj).elim
              · exact hx
              · rw [hx] at hadj; exact (hCE.oriented t₂ t₀ htri.2.2.2.2.2 hadj).elim
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), htri.2.2.2.1⟩
          rw [heq, Finset.card_singleton]
        · rw [h]
          have heq : T.filter (fun x => D.adj t₁ x) = {t₂} := by
            ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx | hx, hadj⟩
              · rw [hx] at hadj; exact (hCE.oriented t₀ t₁ htri.2.2.2.1 hadj).elim
              · rw [hx] at hadj; exact (D.loopless _ hadj).elim
              · exact hx
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), htri.2.2.2.2.1⟩
          rw [heq, Finset.card_singleton]
        · rw [h]
          have heq : T.filter (fun x => D.adj t₂ x) = {t₀} := by
            ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx | hx, hadj⟩
              · exact hx
              · rw [hx] at hadj; exact (hCE.oriented t₁ t₂ htri.2.2.2.2.1 hadj).elim
              · rw [hx] at hadj; exact (D.loopless _ hadj).elim
            · rintro rfl; exact ⟨Or.inl rfl, htri.2.2.2.2.2⟩
          rw [heq, Finset.card_singleton]
      have hdisj : Disjoint (R.filter fun x => D.adj t x) (T.filter fun x => D.adj t x) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hun : (R.filter fun x => D.adj t x) ∪ (T.filter fun x => D.adj t x) = outNeighbors D t := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, R,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hxT : x ∈ T <;> tauto
      have h7 : (outNeighbors D t).card = 7 := by rw [card_outNeighbors, hCE.out_regular_seven t]
      rw [← hun, Finset.card_union_of_disjoint hdisj, hTin] at h7
      omega
    calc ∑ t ∈ T, (R.filter fun x => D.adj t x).card
        = ∑ _t ∈ T, 6 := Finset.sum_congr rfl hout6
      _ = 18 := by simp [hTcard]
  have hBle18 : B.card ≤ 18 := by
    calc B.card = ∑ _v ∈ B, 1 := by simp
      _ ≤ ∑ v ∈ B, r v := Finset.sum_le_sum fun v hv => (hBD.hr_pos v hv).1
      _ = 18 := hsum18
  exact ⟨hRne, hBD, hno3, hsum18, hBle18⟩

/-- **Local External Predecessor Cycle Lemma off `B`:**
If `D` is oriented, `K` is an induced directed cycle, and every arc incident to `K` (having at
least one endpoint in `K`) is dominated in `D`, then the external predecessor set `E_D(K)` contains
a simple directed cycle. -/
theorem external_predecessor_cycle_of_induced_offB [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D)
    {K : List V} (hK : IsInducedDirCycle D K)
    (hdomK : ∀ u v : V, D.adj u v → (u ∈ K ∨ v ∈ K) → ∃ p : V, D.adj p u ∧ D.adj p v) :
    ∃ c : List V, IsDirCycle D c ∧ ∀ v ∈ c, v ∉ K ∧ ∃ x ∈ K, D.adj v x := by
  let X : Finset V := K.toFinset
  let S : Finset V := Finset.univ.filter fun v : V => v ∉ X ∧ ∃ x ∈ X, D.adj v x
  have hlen2 : 2 ≤ K.length := dicycle_length_ge_two hK.1
  have hSne : S.Nonempty := by
    have h01 : D.adj (K[0]'(by omega)) (K[1]'(by omega)) :=
      isDirWalk_adj_getElem hK.1.choose_spec.2.1 0 (by omega)
    obtain ⟨w, hw0, hw1⟩ := hdomK _ _ h01 (Or.inl (List.getElem_mem _))
    have hw_notX : w ∉ X := by
      intro hwX
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hwX)
      have h0 := hK.2 k 0 hk (by omega) hw0
      have h1 := hK.2 k 1 hk (by omega) hw1
      omega
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_notX, K[0]'(by omega),
      List.mem_toFinset.mpr (List.getElem_mem _), hw0⟩⟩
  have : Nonempty {v : V // v ∈ S} := by obtain ⟨v, hv⟩ := hSne; exact ⟨⟨v, hv⟩⟩
  have hminS : ∀ v : {v : V // v ∈ S}, ∃ u : {v : V // v ∈ S}, (D.induce S).adj u v := by
    intro v
    by_contra hno_inS
    push Not at hno_inS
    obtain ⟨hv_notX, x₀, hx₀X, hvx₀⟩ := (Finset.mem_filter.mp v.2).2
    let Y : Finset V := X.filter fun x => D.adj v.1 x ∨ D.adj x v.1
    have hx₀Y : x₀ ∈ Y := Finset.mem_filter.mpr ⟨hx₀X, Or.inl hvx₀⟩
    have hY_step : ∀ y ∈ Y, ∃ z ∈ X, D.adj z y ∧ D.adj z v.1 := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyX, hvy | hyv⟩
      · obtain ⟨z, hzv, hzy⟩ := hdomK v.1 y hvy (Or.inr (List.mem_toFinset.mp hyX))
        have hzX : z ∈ X := by
          by_contra hz_notX
          exact hno_inS ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_notX, y, hyX, hzy⟩⟩ hzv
        exact ⟨z, hzX, hzy, hzv⟩
      · obtain ⟨z, hzy, hzv⟩ := hdomK y v.1 hyv (Or.inl (List.mem_toFinset.mp hyX))
        have hzX : z ∈ X := by
          by_contra hz_notX
          exact hno_inS ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_notX, y, hyX, hzy⟩⟩ hzv
        exact ⟨z, hzX, hzy, hzv⟩
    have hx₀_K : x₀ ∈ K := List.mem_toFinset.mp hx₀X
    obtain ⟨i₀, hi₀, hc_i₀⟩ := List.mem_iff_getElem.mp hx₀_K
    have hpred_v : ∀ (k : ℕ) (hk : k < K.length), K[k]'hk ∈ Y →
        D.adj (K[(k + K.length - 1) % K.length]'(Nat.mod_lt _ (by omega))) v.1 := by
      intro k hk hkY
      obtain ⟨z, hzX, hzk, hzv⟩ := hY_step (K[k]'hk) hkY
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hzX)
      have hsucc := hK.2 m k hm hk hzk
      have hm_eq : m = (k + K.length - 1) % K.length := by
        by_cases hm1 : m + 1 < K.length
        · rw [Nat.mod_eq_of_lt hm1] at hsucc
          have hsum : k + K.length - 1 = m + K.length := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have hmlast : m = K.length - 1 := by omega
          have hmod0 : (m + 1) % K.length = 0 := by rw [show m + 1 = K.length by omega, Nat.mod_self]
          rw [hmod0] at hsucc
          subst hsucc
          simp [Nat.mod_eq_of_lt (by omega : K.length - 1 < K.length), hmlast]
      have hge : K[(k + K.length - 1) % K.length]'(Nat.mod_lt _ (by omega)) = K[m]'hm := by
        congr 1; exact hm_eq.symm
      exact hge ▸ hzv
    have hwalk_back : ∀ t : ℕ, 1 ≤ t →
        D.adj (K[(i₀ + t * (K.length - 1)) % K.length]'(Nat.mod_lt _ (by omega))) v.1 := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0
          have h1 : (i₀ + 1 * (K.length - 1)) % K.length = (i₀ + K.length - 1) % K.length := by
            congr 1; omega
          have hge : K[(i₀ + 1 * (K.length - 1)) % K.length]'(Nat.mod_lt _ (by omega)) =
              K[(i₀ + K.length - 1) % K.length]'(Nat.mod_lt _ (by omega)) := by congr 1
          rw [hge]
          exact hpred_v i₀ hi₀ (hc_i₀ ▸ hx₀Y)
        · have hadj_t := ih (by omega)
          let k := (i₀ + t * (K.length - 1)) % K.length
          have hk : k < K.length := Nat.mod_lt _ (by omega)
          have hkY : K[k]'hk ∈ Y :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hk), Or.inr hadj_t⟩
          have hstep := hpred_v k hk hkY
          have hmod_eq : (k + K.length - 1) % K.length = (i₀ + (t + 1) * (K.length - 1)) % K.length := by
            dsimp only [k]
            have h1 : (i₀ + t * (K.length - 1)) % K.length + K.length - 1 =
                (i₀ + t * (K.length - 1)) % K.length + (K.length - 1) := by omega
            rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; ring
          have hge : K[(k + K.length - 1) % K.length]'(Nat.mod_lt _ (by omega)) =
              K[(i₀ + (t + 1) * (K.length - 1)) % K.length]'(Nat.mod_lt _ (by omega)) := by
            congr 1
          exact hge ▸ hstep
    have hback_full := hwalk_back K.length (by omega)
    have hmod_id : (i₀ + K.length * (K.length - 1)) % K.length = i₀ := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi₀]
    have hge : K[(i₀ + K.length * (K.length - 1)) % K.length]'(Nat.mod_lt _ (by omega)) = x₀ := by
      rw [← hc_i₀]; congr 1
    exact hori v.1 x₀ hvx₀ (hge ▸ hback_full)
  obtain ⟨c₀, hc₀⟩ := exists_dirCycle_of_minInDeg_pos (D.induce S) hminS
  obtain ⟨hcD, hcS⟩ := lift_dirCycle_from_induce hc₀
  refine ⟨c₀.map Subtype.val, hcD, fun v hv => ?_⟩
  obtain ⟨hv_notX, x, hxX, hvx⟩ := (Finset.mem_filter.mp (hcS v hv)).2
  exact ⟨fun h => hv_notX (List.mem_toFinset.mpr h), x, List.mem_toFinset.mp hxX, hvx⟩

/-- **Theorem 2(a) (Purely Internal `O_H(v)`-Acyclicity off `B`-Feeders & Source-Omission Cap):**
In a finite triangle-free orientation `H` with `¬ HasDisjointDirCycles H 3` and damaged set `B`
such that arcs with at least one endpoint off `B` are dominated in `H`, every `v ∈ U := univ \ B`
having `1 ≤ outDeg H v` and an induced in-cycle `C v` disjoint from `B` satisfies:
1. `AcyclicOn H (outNeighbors H v)`, and
2. `|{y ∈ U : v ∈ C y}| ≤ outDeg H v - 1`. -/
theorem bounded_damage_acyclic_outNeighbors_offB [Fintype V] [DecidableEq V]
    {H : Digraph V} (hori : IsOriented H) (htf : IsTriangleFree H)
    (hnu : ¬ HasDisjointDirCycles H 3)
    {B : Finset V}
    (hdom_offB : ∀ u v : V, H.adj u v → (u ∉ B ∨ v ∉ B) → ∃ p : V, H.adj p u ∧ H.adj p v)
    (C : V → List V)
    (hC_ind : ∀ y : V, y ∉ B → IsInducedDirCycle H (C y) ∧ ∀ x ∈ C y, H.adj x y)
    {v : V} (hvB : v ∉ B) (hv_deg : 1 ≤ outDeg H v) (hv_disjB : ∀ x ∈ C v, x ∉ B) :
    AcyclicOn H (outNeighbors H v) ∧
    ((Finset.univ \ B).filter fun y => v ∈ C y).card ≤ outDeg H v - 1 := by
  have hacyc : AcyclicOn H (outNeighbors H v) := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro K₀ hK₀ hK₀_out
    obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hK₀
    have hK_out : ∀ x ∈ K, H.adj v x := fun x hx => mem_outNeighbors_iff.mp (hK₀_out x (hK_sub x hx))
    have hCv_ind := (hC_ind v hvB).1
    have hCv_in := (hC_ind v hvB).2
    have hdomCv : ∀ a b : V, H.adj a b → (a ∈ C v ∨ b ∈ C v) → ∃ p : V, H.adj p a ∧ H.adj p b :=
      fun a b hab hor => hdom_offB a b hab (hor.imp (hv_disjB a) (hv_disjB b))
    obtain ⟨C', hC'_cyc, hC'_prop⟩ := external_predecessor_cycle_of_induced_offB hori hCv_ind hdomCv
    refine hnu (hasDisjointDirCycles_three_of_triple hK_ind.1 hCv_ind.1 hC'_cyc
      (fun u huK huCv => hori v u (hK_out u huK) (hCv_in u huCv))
      (fun u huK huC' => by
        obtain ⟨_, p, hpCv, hup⟩ := hC'_prop u huC'
        exact htf v u p ⟨hK_out u huK, hup, hCv_in p hpCv⟩)
      (fun u huCv huC' => (hC'_prop u huC').1 huCv))
  refine ⟨hacyc, ?_⟩
  have hne : (outNeighbors H v).Nonempty := Finset.card_pos.mp (by rwa [card_outNeighbors])
  obtain ⟨yStar, hyStar_out, hyStar_omit⟩ := exists_outNbr_not_in_cycle_of_acyclic hne hacyc
  have hsub : ((Finset.univ \ B).filter fun y => v ∈ C y) ⊆ (outNeighbors H v).erase yStar := by
    intro y hy
    obtain ⟨hyU, hvy⟩ := Finset.mem_filter.mp hy
    have hyB : y ∉ B := (Finset.mem_sdiff.mp hyU).2
    refine Finset.mem_erase.mpr ⟨fun heq => ?_, mem_outNeighbors_iff.mpr ((hC_ind y hyB).2 v hvy)⟩
    subst heq
    exact hyStar_omit (C y) (hC_ind y hyB).1.1 (hC_ind y hyB).2 hvy
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hyStar_out, card_outNeighbors] at hle

/-- **Theorem 2(b) (Exact Bounded-Damage Source-Omission Master Double-Count):**
In a finite triangle-free orientation `H` with `¬ HasDisjointDirCycles H 3` and damaged set `B`
such that every `v ∈ U := univ \ B` has `1 ≤ outDeg H v` and an induced in-cycle `C v`, and every
arc with at least one endpoint in `U` is dominated in `H`, setting `U₀ := {v ∈ U | C v ∩ B = ∅}`,
`U₁ := U \ U₀`, `S := ∑ y ∈ U₁, |(C y) ∩ B|`, and `e(U₁, B) := ∑ z ∈ U₁, |O_H(z) ∩ B|`:
1. `ℕ`-clean exact inequality:
   `5 * U.card + e(U₁, B) ≤ (∑ z ∈ U, outDeg H z) + U₁.card + S`
2. Chain to `B`-exits:
   `U₁.card + S ≤ 2 * S` and `2 * S ≤ 2 * ∑ w ∈ B, (U.filter fun u => H.adj w u).card`
3. Exact `ℤ` form:
   `(∑ z ∈ U, (5 - (outDeg H z : ℤ))) + (e(U₁, B) : ℤ) ≤ (U₁.card + S : ℤ)`. -/
theorem bounded_damage_triangleFree_master_double_count [Fintype V] [DecidableEq V]
    {H : Digraph V} (hori : IsOriented H) (htf : IsTriangleFree H)
    (hnu : ¬ HasDisjointDirCycles H 3)
    {B : Finset V}
    (hdegU : ∀ v : V, v ∉ B → 1 ≤ outDeg H v)
    (hdom_offB : ∀ u v : V, H.adj u v → (u ∉ B ∨ v ∉ B) → ∃ p : V, H.adj p u ∧ H.adj p v)
    (C : V → List V)
    (hC_ind : ∀ y : V, y ∉ B → IsInducedDirCycle H (C y) ∧ ∀ x ∈ C y, H.adj x y) :
    let U : Finset V := Finset.univ \ B
    let U₀ : Finset V := U.filter fun v => ∀ x ∈ C v, x ∉ B
    let U₁ : Finset V := U \ U₀
    let eU₁B : ℕ := ∑ z ∈ U₁, (B.filter fun w => H.adj z w).card
    let S : ℕ := ∑ y ∈ U₁, ((C y).toFinset ∩ B).card
    5 * U.card + eU₁B ≤ (∑ z ∈ U, outDeg H z) + U₁.card + S ∧
    U₁.card + S ≤ 2 * S ∧
    2 * S ≤ 2 * ∑ w ∈ B, (U.filter fun u => H.adj w u).card ∧
    (∑ z ∈ U, ((5 : ℤ) - (outDeg H z : ℤ))) + (eU₁B : ℤ) ≤ (U₁.card : ℤ) + (S : ℤ) := by
  intro U U₀ U₁ eU₁B S
  have hU₀_sub : U₀ ⊆ U := Finset.filter_subset _ _
  have hU_split : U₀ ∪ U₁ = U := Finset.union_sdiff_of_subset hU₀_sub
  have hU_disj : Disjoint U₀ U₁ := Finset.disjoint_sdiff
  have hU_card : U₀.card + U₁.card = U.card := by
    rw [← Finset.card_union_of_disjoint hU_disj, hU_split]
  -- Lower bound `4 * |U| ≤ ∑_{y ∈ U} |C y|`.
  have h4U : 4 * U.card ≤ ∑ y ∈ U, (C y).length := by
    calc 4 * U.card = ∑ _y ∈ U, 4 := by simp [mul_comm]
      _ ≤ ∑ y ∈ U, (C y).length := Finset.sum_le_sum fun y hy =>
          triangleFree_oriented_dicycle_length_ge_four hori htf
            (hC_ind y (Finset.mem_sdiff.mp hy).2).1.1
  -- Double-count `∑_{y ∈ U} |C y| = ∑_{z : V} |{y ∈ U : z ∈ C y}|`.
  have hdc : ∑ y ∈ U, (C y).length = ∑ z : V, (U.filter fun y => z ∈ C y).card := by
    calc ∑ y ∈ U, (C y).length
        = ∑ y ∈ U, (C y).toFinset.card :=
            Finset.sum_congr rfl fun y hy =>
              (List.toFinset_card_of_nodup (hC_ind y (Finset.mem_sdiff.mp hy).2).1.1.choose_spec.1).symm
      _ = ∑ y ∈ U, ∑ z : V, if z ∈ C y then 1 else 0 :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1; ext z; simp
      _ = ∑ z : V, ∑ y ∈ U, if z ∈ C y then 1 else 0 := Finset.sum_comm
      _ = ∑ z : V, (U.filter fun y => z ∈ C y).card :=
            Finset.sum_congr rfl fun z _ => by rw [Finset.sum_boole, Nat.cast_id]
  -- Split `Finset.univ = U ⊔ B` and `U = U₀ ⊔ U₁`.
  have hUB_disj : Disjoint U B := Finset.sdiff_disjoint
  have hUB_eq : U ∪ B = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ B)
  have hsum_split : ∑ z : V, (U.filter fun y => z ∈ C y).card =
      (∑ z ∈ U₀, (U.filter fun y => z ∈ C y).card) +
      (∑ z ∈ U₁, (U.filter fun y => z ∈ C y).card) +
      (∑ w ∈ B, (U.filter fun y => w ∈ C y).card) := by
    rw [← hUB_eq, Finset.sum_union hUB_disj, ← hU_split, Finset.sum_union hU_disj]
  -- Show `∑ w ∈ B, |{y ∈ U : w ∈ C y}| = S`.
  have hS_eq : ∑ w ∈ B, (U.filter fun y => w ∈ C y).card = S := by
    have h1 : ∑ w ∈ B, (U.filter fun y => w ∈ C y).card =
        ∑ y ∈ U, ((C y).toFinset ∩ B).card := by
      calc ∑ w ∈ B, (U.filter fun y => w ∈ C y).card
          = ∑ w ∈ B, ∑ y ∈ U, if w ∈ C y then 1 else 0 :=
              Finset.sum_congr rfl fun w _ => by rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ y ∈ U, ∑ w ∈ B, if w ∈ C y then 1 else 0 := Finset.sum_comm
        _ = ∑ y ∈ U, ((C y).toFinset ∩ B).card :=
              Finset.sum_congr rfl fun y _ => by
                rw [Finset.sum_boole, Nat.cast_id]
                congr 1; ext w; simp [and_comm]
    rw [h1, ← hU_split, Finset.sum_union hU_disj]
    have hzero : ∑ y ∈ U₀, ((C y).toFinset ∩ B).card = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact (Finset.mem_filter.mp hy).2 w (List.mem_toFinset.mp (Finset.mem_inter.mp hw).1)
        (Finset.mem_inter.mp hw).2
    rw [hzero, zero_add]
  -- Bound on `U₀` via Theorem 2(a).
  have hU₀_bound : (∑ z ∈ U₀, (U.filter fun y => z ∈ C y).card) + U₀.card ≤
      ∑ z ∈ U₀, outDeg H z := by
    have hpt : ∀ z ∈ U₀, (U.filter fun y => z ∈ C y).card + 1 ≤ outDeg H z := fun z hz => by
      have hzB : z ∉ B := (Finset.mem_sdiff.mp (hU₀_sub hz)).2
      have hle : (U.filter fun y => z ∈ C y).card ≤ outDeg H z - 1 :=
        (bounded_damage_acyclic_outNeighbors_offB hori htf hnu hdom_offB C hC_ind
          hzB (hdegU z hzB) (Finset.mem_filter.mp hz).2).2
      have hd1 := hdegU z hzB
      omega
    calc (∑ z ∈ U₀, (U.filter fun y => z ∈ C y).card) + U₀.card
        = ∑ z ∈ U₀, ((U.filter fun y => z ∈ C y).card + 1) := by rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ z ∈ U₀, outDeg H z := Finset.sum_le_sum hpt
  -- Bound on `U₁` via `|{y ∈ U : z ∈ C y}| + |O_H(z) ∩ B| ≤ outDeg H z`.
  have hU₁_bound : (∑ z ∈ U₁, (U.filter fun y => z ∈ C y).card) + eU₁B ≤
      ∑ z ∈ U₁, outDeg H z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hsubU : (U.filter fun y => z ∈ C y) ⊆ U.filter fun y => H.adj z y := fun y hy => by
      obtain ⟨hyU, hzy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyU, (hC_ind y (Finset.mem_sdiff.mp hyU).2).2 z hzy⟩
    have hdisj_z : Disjoint (U.filter fun y => H.adj z y) (B.filter fun w => H.adj z w) :=
      hUB_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hun_z : (U.filter fun y => H.adj z y) ∪ (B.filter fun w => H.adj z w) = outNeighbors H z := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, U,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hyB : y ∈ B <;> tauto
    have hle1 := Finset.card_le_card hsubU
    have hsum_deg : (U.filter fun y => H.adj z y).card + (B.filter fun w => H.adj z w).card =
        outDeg H z := by
      rw [← Finset.card_union_of_disjoint hdisj_z, hun_z, card_outNeighbors]
    omega
  have hdeg_split : (∑ z ∈ U₀, outDeg H z) + (∑ z ∈ U₁, outDeg H z) = ∑ z ∈ U, outDeg H z := by
    rw [← Finset.sum_union hU_disj, hU_split]
  have hmain_nat : 5 * U.card + eU₁B ≤ (∑ z ∈ U, outDeg H z) + U₁.card + S := by omega
  have hU₁_le_S : U₁.card ≤ S := by
    calc U₁.card = ∑ _y ∈ U₁, 1 := by simp
      _ ≤ ∑ y ∈ U₁, ((C y).toFinset ∩ B).card := Finset.sum_le_sum fun y hy => by
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hy).1
          have hnot0 : y ∉ U₀ := (Finset.mem_sdiff.mp hy).2
          have hex : ∃ w ∈ C y, w ∈ B := by
            by_contra hno; push Not at hno
            exact hnot0 (Finset.mem_filter.mpr ⟨hyU, hno⟩)
          obtain ⟨w, hwC, hwB⟩ := hex
          exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hwC, hwB⟩⟩
  have hS_le_B : S ≤ ∑ w ∈ B, (U.filter fun u => H.adj w u).card := by
    rw [← hS_eq]
    refine Finset.sum_le_sum fun w _ => Finset.card_le_card fun y hy => ?_
    obtain ⟨hyU, hwy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyU, (hC_ind y (Finset.mem_sdiff.mp hyU).2).2 w hwy⟩
  have hmain_int : (∑ z ∈ U, ((5 : ℤ) - (outDeg H z : ℤ))) + (eU₁B : ℤ) ≤
      (U₁.card : ℤ) + (S : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcast : (5 * U.card + eU₁B : ℤ) ≤ (∑ z ∈ U, (outDeg H z : ℤ)) + (U₁.card : ℤ) + (S : ℤ) := by
      exact_mod_cast hmain_nat
    linarith
  exact ⟨hmain_nat, by omega, by omega, hmain_int⟩

/-- Helper (Mantel's Theorem for oriented triangle-free arc sets): an oriented arc set `E ⊆ S ×ˢ S`
containing no undirected triangle satisfies `4 * E.card ≤ S.card ^ 2`, i.e.,
`E.card ≤ S.card ^ 2 / 4`. -/
private lemma mantel_oriented_arc_bound [DecidableEq V]
    {S : Finset V} {E : Finset (V × V)}
    (hEsub : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (hno_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hori : ∀ a b : V, (a, b) ∈ E → (b, a) ∉ E)
    (htf_undir : ∀ a b c : V,
      ((a, b) ∈ E ∨ (b, a) ∈ E) → ((b, c) ∈ E ∨ (c, b) ∈ E) → ¬ ((a, c) ∈ E ∨ (c, a) ∈ E)) :
    4 * E.card ≤ S.card ^ 2 := by
  let nbr : V → Finset V := fun x => S.filter fun y => (x, y) ∈ E ∨ (y, x) ∈ E
  have hdeg_sum_pair : ∀ e ∈ E, (nbr e.1).card + (nbr e.2).card ≤ S.card := by
    intro e he
    have hdisj : Disjoint (nbr e.1) (nbr e.2) := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      exact htf_undir e.1 e.2 c (Or.inl he)
        (Finset.mem_filter.mp hc2).2 (Finset.mem_filter.mp hc1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  -- Double-count `∑_{v ∈ S} deg(v) = 2 * |E|`.
  have hsum_deg : ∑ v ∈ S, (nbr v).card = 2 * E.card := by
    have hsplit : ∀ v ∈ S, (nbr v).card =
        (E.filter fun e => e.1 = v).card + (E.filter fun e => e.2 = v).card := by
      intro v _
      let F₁ := S.filter fun y => (v, y) ∈ E
      let F₂ := S.filter fun y => (y, v) ∈ E
      have hdisj : Disjoint F₁ F₂ := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact hori v y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : F₁ ∪ F₂ = nbr v := by
        ext y; simp only [F₁, F₂, nbr, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hun, Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun y _ => (v, y))
          (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)
          (fun e he => ⟨e.2, Finset.mem_filter.mpr
            ⟨(hEsub e (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp he).1⟩,
            Prod.ext (Finset.mem_filter.mp he).2.symm rfl⟩)
      · refine Finset.card_bij (fun y _ => (y, v))
          (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
          (fun e he => ⟨e.1, Finset.mem_filter.mpr
            ⟨(hEsub e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp he).1⟩,
            Prod.ext rfl (Finset.mem_filter.mp he).2.symm⟩)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      ← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun e he => (hEsub e he).1),
      ← Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun e he => (hEsub e he).2),
      two_mul]
  -- Double-count `∑_{v ∈ S} deg(v)^2 = ∑_{e ∈ E} (deg(e.1) + deg(e.2))`.
  have hsum_sq : ∑ v ∈ S, (nbr v).card ^ 2 = ∑ e ∈ E, ((nbr e.1).card + (nbr e.2).card) := by
    have hsplit : ∀ v ∈ S, (nbr v).card ^ 2 =
        (∑ e ∈ E.filter (fun e => e.1 = v), (nbr v).card) +
        (∑ e ∈ E.filter (fun e => e.2 = v), (nbr v).card) := by
      intro v _
      have hcard : (nbr v).card =
          (E.filter fun e => e.1 = v).card + (E.filter fun e => e.2 = v).card := by
        let F₁ := S.filter fun y => (v, y) ∈ E
        let F₂ := S.filter fun y => (y, v) ∈ E
        have hdisj : Disjoint F₁ F₂ := by
          rw [Finset.disjoint_left]; intro y h1 h2
          exact hori v y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : F₁ ∪ F₂ = nbr v := by
          ext y; simp only [F₁, F₂, nbr, Finset.mem_union, Finset.mem_filter]; tauto
        rw [← hun, Finset.card_union_of_disjoint hdisj]
        congr 1
        · refine Finset.card_bij (fun y _ => (v, y))
            (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).2)
            (fun e he => ⟨e.2, Finset.mem_filter.mpr
              ⟨(hEsub e (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp he).1⟩,
              Prod.ext (Finset.mem_filter.mp he).2.symm rfl⟩)
        · refine Finset.card_bij (fun y _ => (y, v))
            (fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
            (fun e he => ⟨e.1, Finset.mem_filter.mpr
              ⟨(hEsub e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp he).1⟩,
              Prod.ext rfl (Finset.mem_filter.mp he).2.symm⟩)
      simp only [Finset.sum_const, smul_eq_mul]
      rw [sq, ← add_mul, ← hcard]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · calc ∑ v ∈ S, ∑ _e ∈ E.filter (fun e => e.1 = v), (nbr v).card
          = ∑ v ∈ S, ∑ e ∈ E.filter (fun e => e.1 = v), (nbr e.1).card :=
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e he => by
                rw [(Finset.mem_filter.mp he).2]
        _ = ∑ e ∈ E, (nbr e.1).card :=
              Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun e he => (hEsub e he).1)
                (f := fun e => (nbr e.1).card)
    · calc ∑ v ∈ S, ∑ _e ∈ E.filter (fun e => e.2 = v), (nbr v).card
          = ∑ v ∈ S, ∑ e ∈ E.filter (fun e => e.2 = v), (nbr e.2).card :=
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e he => by
                rw [(Finset.mem_filter.mp he).2]
        _ = ∑ e ∈ E, (nbr e.2).card :=
              Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (fun e he => (hEsub e he).2)
                (f := fun e => (nbr e.2).card)
  have hcs : (∑ v ∈ S, (nbr v).card) ^ 2 ≤ S.card * ∑ v ∈ S, (nbr v).card ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, (((nbr u).card : ℤ) - ((nbr v).card : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    have hexpand : ∑ u ∈ S, ∑ v ∈ S, (((nbr u).card : ℤ) - ((nbr v).card : ℤ)) ^ 2 =
        2 * (S.card : ℤ) * (∑ u ∈ S, ((nbr u).card : ℤ) ^ 2) -
        2 * (∑ u ∈ S, ((nbr u).card : ℤ)) ^ 2 := by
      have hsub : ∀ u v : V, (((nbr u).card : ℤ) - ((nbr v).card : ℤ)) ^ 2 =
          ((nbr u).card : ℤ) ^ 2 + ((nbr v).card : ℤ) ^ 2 -
          2 * (((nbr u).card : ℤ) * ((nbr v).card : ℤ)) := fun u v => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hz : (∑ u ∈ S, ((nbr u).card : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, ((nbr u).card : ℤ) ^ 2 := by
      linarith
    exact_mod_cast hz
  have hsq_ub : ∑ v ∈ S, (nbr v).card ^ 2 ≤ E.card * S.card := by
    rw [hsum_sq]
    calc ∑ e ∈ E, ((nbr e.1).card + (nbr e.2).card)
        ≤ ∑ _e ∈ E, S.card := Finset.sum_le_sum hdeg_sum_pair
      _ = E.card * S.card := by simp
  have _ := hno_loop
  by_cases hE0 : E.card = 0
  · simp [hE0]
  · have hpos : 0 < E.card := Nat.pos_of_ne_zero hE0
    have hmul : (2 * E.card) ^ 2 ≤ S.card * (E.card * S.card) := by
      rw [← hsum_deg]; exact hcs.trans (Nat.mul_le_mul_left S.card hsq_ub)
    have hmul' : (4 * E.card) * E.card ≤ (S.card ^ 2) * E.card := by linarith
    exact Nat.le_of_mul_le_mul_right hmul' hpos

/-- **Theorem 2(c) (Mantel-9 Undominated-Arc Cap in `H = D - T`):**
When `H = D.induce (univ \ T)` is a triangle-free residual of a directed triangle `T = {t₀, t₁, t₂}`
in a `MinCEK4 N D`, the set `Undom` of undominated arcs of `H` satisfies:
1. Every `(u, v) ∈ Undom` lies inside `O_H(t_i) × O_H(t_i)` for some `t_i ∈ T`;
2. `Undom` forms an undirected triangle-free subgraph of `H`;
3. Inside each `O_H(t_i)` (`|O_H(t_i)| = 6`), at most `9` undominated arcs occur;
4. Globally, `Undom.card ≤ min 27 (B.card ^ 2 / 4)` (and in particular `Undom.card ≤ 27`). -/
theorem mantel_nine_undominated_cap_in_H_minus_T {N : ℕ} {D : Digraph (Fin N)} (hCE : MinCEK4 N D)
    {t₀ t₁ t₂ : Fin N} (htri : IsDirTriangle D t₀ t₁ t₂)
    (htf : IsTriangleFree (D.induce (Finset.univ \ ({t₀, t₁, t₂} : Finset (Fin N))))) :
    let T : Finset (Fin N) := {t₀, t₁, t₂}
    let R : Finset (Fin N) := Finset.univ \ T
    let H : Digraph {v : Fin N // v ∈ R} := D.induce R
    let Undom : Finset ({v : Fin N // v ∈ R} × {v : Fin N // v ∈ R}) :=
      (arcFinset H).filter fun e => ¬ ∃ p : {v : Fin N // v ∈ R}, H.adj p e.1 ∧ H.adj p e.2
    let O_H : Fin N → Finset {v : Fin N // v ∈ R} := fun t => Finset.univ.filter fun v => D.adj t v.1
    let B : Finset {v : Fin N // v ∈ R} := Finset.univ.filter fun v => ∃ t ∈ T, D.adj t v.1
    (∀ e ∈ Undom, ∃ t ∈ T, e.1 ∈ O_H t ∧ e.2 ∈ O_H t) ∧
    (∀ a b c : {v : Fin N // v ∈ R},
      ((a, b) ∈ Undom ∨ (b, a) ∈ Undom) →
      ((b, c) ∈ Undom ∨ (c, b) ∈ Undom) →
      ¬ ((a, c) ∈ Undom ∨ (c, a) ∈ Undom)) ∧
    (∀ t ∈ T, (O_H t).card = 6 ∧ (Undom.filter fun e => e.1 ∈ O_H t ∧ e.2 ∈ O_H t).card ≤ 9) ∧
    Undom.card ≤ min 27 (B.card ^ 2 / 4) := by
  intro T R H Undom O_H B
  have horiH : IsOriented H := fun u v huv hvu => hCE.oriented u.1 v.1 huv hvu
  have hcover : ∀ e ∈ Undom, ∃ t ∈ T, e.1 ∈ O_H t ∧ e.2 ∈ O_H t := by
    intro e he
    obtain ⟨harc, hnoH⟩ := Finset.mem_filter.mp he
    have hadj : D.adj e.1.1 e.2.1 := (Finset.mem_filter.mp harc).2
    obtain ⟨p, hpu, hpv⟩ := hCE.arc_dominated e.1.1 e.2.1 hadj
    have hpT : p ∈ T := by
      by_contra hpnotT
      exact hnoH ⟨⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnotT⟩⟩, hpu, hpv⟩
    exact ⟨p, hpT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩⟩
  have hno_tri_undir : ∀ a b c : {v : Fin N // v ∈ R},
      ((a, b) ∈ Undom ∨ (b, a) ∈ Undom) →
      ((b, c) ∈ Undom ∨ (c, b) ∈ Undom) →
      ¬ ((a, c) ∈ Undom ∨ (c, a) ∈ Undom) := by
    intro a b c h1 h2 h3
    have hadj_of : ∀ {x y : {v : Fin N // v ∈ R}}, (x, y) ∈ Undom → H.adj x y := fun h =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have hkill : ∀ {x y z : {v : Fin N // v ∈ R}}, H.adj x y → H.adj x z → (y, z) ∈ Undom → False :=
      fun {x _ _} hxy hxz hyz => (Finset.mem_filter.mp hyz).2 ⟨x, hxy, hxz⟩
    rcases h1 with hab | hba <;> rcases h2 with hbc | hcb <;> rcases h3 with hac | hca
    · exact hkill (hadj_of hab) (hadj_of hac) hbc
    · exact htf a b c ⟨hadj_of hab, hadj_of hbc, hadj_of hca⟩
    · exact hkill (hadj_of hac) (hadj_of hab) hcb
    · exact hkill (hadj_of hca) (hadj_of hcb) hab
    · exact hkill (hadj_of hba) (hadj_of hbc) hac
    · exact hkill (hadj_of hbc) (hadj_of hba) hca
    · exact htf a c b ⟨hadj_of hac, hadj_of hcb, hadj_of hba⟩
    · exact hkill (hadj_of hcb) (hadj_of hca) hba
  have hori_U : ∀ a b : {v : Fin N // v ∈ R}, (a, b) ∈ Undom → (b, a) ∉ Undom := fun a b h1 h2 =>
    horiH a b (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  have hnoloop_U : ∀ e ∈ Undom, e.1 ≠ e.2 := fun e he h =>
    H.loopless e.1 (h ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2)
  have hperT : ∀ t ∈ T, (O_H t).card = 6 ∧
      (Undom.filter fun e => e.1 ∈ O_H t ∧ e.2 ∈ O_H t).card ≤ 9 := by
    intro t htT
    have hcard6 : (O_H t).card = 6 := by
      have hbij : (O_H t).card = (R.filter fun x => D.adj t x).card :=
        Finset.card_bij (fun v _ => v.1)
          (fun v hv => Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      rw [hbij]
      have hTin : (T.filter fun x => D.adj t x).card = 1 := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at htT
        rcases htT with h | h | h
        · rw [h]
          have heq : T.filter (fun x => D.adj t₀ x) = {t₁} := by
            ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx | hx, hadj⟩
              · rw [hx] at hadj; exact (D.loopless _ hadj).elim
              · exact hx
              · rw [hx] at hadj; exact (hCE.oriented t₂ t₀ htri.2.2.2.2.2 hadj).elim
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), htri.2.2.2.1⟩
          rw [heq, Finset.card_singleton]
        · rw [h]
          have heq : T.filter (fun x => D.adj t₁ x) = {t₂} := by
            ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx | hx, hadj⟩
              · rw [hx] at hadj; exact (hCE.oriented t₀ t₁ htri.2.2.2.1 hadj).elim
              · rw [hx] at hadj; exact (D.loopless _ hadj).elim
              · exact hx
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), htri.2.2.2.2.1⟩
          rw [heq, Finset.card_singleton]
        · rw [h]
          have heq : T.filter (fun x => D.adj t₂ x) = {t₀} := by
            ext x; simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hx | hx | hx, hadj⟩
              · exact hx
              · rw [hx] at hadj; exact (hCE.oriented t₁ t₂ htri.2.2.2.2.1 hadj).elim
              · rw [hx] at hadj; exact (D.loopless _ hadj).elim
            · rintro rfl; exact ⟨Or.inl rfl, htri.2.2.2.2.2⟩
          rw [heq, Finset.card_singleton]
      have hdisj : Disjoint (R.filter fun x => D.adj t x) (T.filter fun x => D.adj t x) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hun : (R.filter fun x => D.adj t x) ∪ (T.filter fun x => D.adj t x) = outNeighbors D t := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, R,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hxT : x ∈ T <;> tauto
      have h7 : (outNeighbors D t).card = 7 := by rw [card_outNeighbors, hCE.out_regular_seven t]
      rw [← hun, Finset.card_union_of_disjoint hdisj, hTin] at h7
      omega
    refine ⟨hcard6, ?_⟩
    have hm := mantel_oriented_arc_bound (S := O_H t)
      (E := Undom.filter fun e => e.1 ∈ O_H t ∧ e.2 ∈ O_H t)
      (fun e he => (Finset.mem_filter.mp he).2)
      (fun e he => hnoloop_U e (Finset.mem_filter.mp he).1)
      (fun a b h1 h2 => hori_U a b (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)
      (fun a b c h1 h2 h3 => hno_tri_undir a b c
        (h1.imp (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1))
        (h2.imp (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1))
        (h3.imp (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)))
    rw [hcard6] at hm
    omega
  have hle27 : Undom.card ≤ 27 := by
    have hsub : Undom ⊆ T.biUnion fun t => Undom.filter fun e => e.1 ∈ O_H t ∧ e.2 ∈ O_H t := by
      intro e he
      obtain ⟨t, htT, h1, h2⟩ := hcover e he
      exact Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_filter.mpr ⟨he, h1, h2⟩⟩
    have hTcard : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
    calc Undom.card
        ≤ (T.biUnion fun t => Undom.filter fun e => e.1 ∈ O_H t ∧ e.2 ∈ O_H t).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t ∈ T, (Undom.filter fun e => e.1 ∈ O_H t ∧ e.2 ∈ O_H t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ T, 9 := Finset.sum_le_sum fun t ht => (hperT t ht).2
      _ = 27 := by simp [hTcard]
  have hleB : Undom.card ≤ B.card ^ 2 / 4 := by
    have hsubB : ∀ e ∈ Undom, e.1 ∈ B ∧ e.2 ∈ B := fun e he => by
      obtain ⟨t, htT, h1, h2⟩ := hcover e he
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htT, (Finset.mem_filter.mp h1).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, htT, (Finset.mem_filter.mp h2).2⟩⟩
    have hm := mantel_oriented_arc_bound hsubB hnoloop_U hori_U hno_tri_undir
    omega
  exact ⟨hcover, hno_tri_undir, hperT, Nat.le_min.mpr ⟨hle27, hleB⟩⟩

/-- Private walk helper: every nonempty closed directed walk contains a simple directed cycle of
at most its length. -/
private lemma exists_dirCycle_of_closed_walk_bd {D : Digraph V} :
    ∀ {l : List V} (hne : l ≠ []),
      IsDirWalk D l → D.adj (l.getLast hne) (l.head hne) →
      ∃ c : List V, IsDirCycle D c ∧ c.length ≤ l.length := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    intro hne hw hcl
    by_cases hnd : l.Nodup
    · exact ⟨l, ⟨hne, hnd, hw, hcl⟩, hn.le⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split_list hnd
      let sub : List V := a :: l₂
      have hsub_ne : sub ≠ [] := List.cons_ne_nil a l₂
      have hsub_lt : sub.length < n := by rw [← hn]; simp [sub]; omega
      have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((sub ++ [a]) ++ l₃) := by
        simp [sub, List.append_assoc]
      have hw_sa : IsDirWalk D (sub ++ [a]) := by
        rw [hsplit] at hw
        exact isDirWalk_of_append_left (isDirWalk_of_append_right hw)
      have hsub_w : IsDirWalk D sub := isDirWalk_of_append_left hw_sa
      have hsub_cl : D.adj (sub.getLast hsub_ne) (sub.head hsub_ne) := by
        have hdrop : sub ++ [a] = sub.dropLast ++ sub.getLast hsub_ne :: a :: [] := by
          have := List.dropLast_append_getLast hsub_ne
          calc sub ++ [a] = (sub.dropLast ++ [sub.getLast hsub_ne]) ++ [a] := by rw [this]
            _ = sub.dropLast ++ sub.getLast hsub_ne :: a :: [] := by simp [List.append_assoc]
        rw [hdrop] at hw_sa
        simpa [sub] using isDirWalk_adj_of_cons_append hw_sa
      obtain ⟨c, hc, hcle⟩ := ih sub.length hsub_lt rfl hsub_ne hsub_w hsub_cl
      exact ⟨c, hc, hcle.trans (le_of_lt hsub_lt)⟩

/-- Private helper: cyclic arc walk along `C` from `C[j]` to `C[i]`, length `((i + g - j) % g) + 1`. -/
private lemma dicycle_arc_walk_bd {D : Digraph V} {C : List V} (hC : IsDirCycle D C)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) :
    let d : ℕ := (i + C.length - j) % C.length
    ∃ p : List V, ∃ hp : p ≠ [],
      p.length = d + 1 ∧ IsDirWalk D p ∧ p.head hp = C[j]'hj ∧ p.getLast hp = C[i]'hi := by
  intro d
  have hlen_pos : 0 < C.length := by omega
  let p : List V := List.ofFn fun t : Fin (d + 1) => C[(j + t.1) % C.length]'(Nat.mod_lt _ hlen_pos)
  have hplen : p.length = d + 1 := List.length_ofFn
  have hp_ne : p ≠ [] := by intro h; rw [h] at hplen; simp at hplen
  have hp_head : p.head hp_ne = C[j]'hj := by
    rw [List.head_eq_getElem_zero hp_ne]
    simp only [p, List.getElem_ofFn, add_zero, Nat.mod_eq_of_lt hj]
  have hp_last : p.getLast hp_ne = C[i]'hi := by
    rw [List.getLast_eq_getElem hp_ne]
    simp only [p, List.getElem_ofFn]
    congr 1
    have hidx : p.length - 1 = d := by omega
    rw [hidx]; dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j + (i + C.length - j) = i + C.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hstep_walk : ∀ (l : List V),
      (∀ (t : ℕ) (ht : t + 1 < l.length), D.adj (l[t]'(by omega)) (l[t + 1]'ht)) → IsDirWalk D l := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons a r ih =>
      cases r with
      | nil => intro _; trivial
      | cons b r' => intro h; exact ⟨h 0 (by simp), ih fun t ht => h (t + 1) (by simpa using ht)⟩
  have hp_walk : IsDirWalk D p := by
    refine hstep_walk p fun t ht => ?_
    simp only [p, List.getElem_ofFn]
    have hadj := dicycle_adj_succ hC ((j + t) % C.length) (Nat.mod_lt _ hlen_pos)
    have hmod : ((j + t) % C.length + 1) % C.length = (j + (t + 1)) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hge : C[((j + t) % C.length + 1) % C.length]'(Nat.mod_lt _ hlen_pos) =
        C[(j + (t + 1)) % C.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
    exact hge ▸ hadj
  exact ⟨p, hp_ne, hplen, hp_walk, hp_head, hp_last⟩

private lemma mod_sub_eq_index_bd {g i j r : ℕ}
    (hi : i < g) (hj : j < g) (hr : r ≤ g) (hmod : (i + g - j) % g = g - r) :
    j = (i + r) % g := by
  have hj_add : (j + (i + g - j) % g) % g = i := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j + (i + g - j) = i + g := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [hmod] at hj_add
  calc j = (j + g) % g := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    _ = (j + (g - r) + r) % g := by congr 1; omega
    _ = ((j + (g - r)) % g + r % g) % g := Nat.add_mod _ _ _
    _ = (i % g + r % g) % g := by rw [hj_add, Nat.mod_eq_of_lt hi]
    _ = (i + r) % g := (Nat.add_mod i r g).symm

/-- **Theorem 2(d) (Shortest-Cycle `3`-Hit Ceiling & Consecutive-Triple Rigidity):**
Let `H` be a finite triangle-free orientation with `MinCycleLenGe H g` (`4 ≤ g`),
`¬ HasDisjointDirCycles H 3`, damaged set `B`, and off-`B` arc domination. For any shortest cycle
`C` (`C.length = g`) and any `v ∉ C` having an induced in-cycle `Cv ⊆ inNeighbors H v` disjoint
from `B`:
1. `(outNeighbors H v ∩ C.toFinset).card ≤ 3`;
2. If `(outNeighbors H v ∩ C.toFinset).card = 3`, then there exists a unique index `i : Fin C.length`
   such that `outNeighbors H v ∩ C.toFinset = {C[(i+1)%g], C[(i+2)%g], C[(i+3)%g]}` AND every arc
   from `C` to `Cv` leaves the unique vertex `C[i.1]`;
3. When `B = ∅` (so `IsArcDominated H`) and `∀ x, 4 ≤ outDeg H x`, each consecutive triple
   `{C[(i+1)%g], C[(i+2)%g], C[(i+3)%g]}` has at most `2` three-hitters outside `C`. -/
theorem bounded_damage_shortest_cycle_three_hit_ceiling [Fintype V] [DecidableEq V]
    {H : Digraph V} (hori : IsOriented H)
    (hnu : ¬ HasDisjointDirCycles H 3)
    {g : ℕ} (hg4 : 4 ≤ g) (hg : MinCycleLenGe H g)
    {C : List V} (hC : IsDirCycle H C) (hClen : C.length = g)
    {B : Finset V}
    (hdom_offB : ∀ u v : V, H.adj u v → (u ∉ B ∨ v ∉ B) → ∃ p : V, H.adj p u ∧ H.adj p v)
    {v : V} (hvC : v ∉ C) {Cv : List V} (hCv_ind : IsInducedDirCycle H Cv)
    (hCv_in : ∀ x ∈ Cv, H.adj x v) (hCv_disjB : ∀ x ∈ Cv, x ∉ B) :
    have hpos : 0 < C.length := by omega
    (outNeighbors H v ∩ C.toFinset).card ≤ 3 ∧
    ((outNeighbors H v ∩ C.toFinset).card = 3 →
      ∃ i : Fin C.length,
        outNeighbors H v ∩ C.toFinset =
          {C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
           C[(i.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
           C[(i.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} ∧
        ∀ c ∈ C, ∀ p ∈ Cv, H.adj c p → c = C[i.1]'i.2) ∧
    (B = ∅ → (∀ x : V, 4 ≤ outDeg H x) →
      ∀ i : Fin C.length,
        (Finset.univ.filter fun u : V => u ∉ C ∧
          ({C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
            C[(i.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
            C[(i.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} : Finset V) ⊆ outNeighbors H u).card ≤ 2) := by
  have hpos : 0 < C.length := by omega
  -- Helper: any `c_i → p → v` restricts `O_H(v) ∩ C` into the consecutive triple `{c_{i+1}, c_{i+2}, c_{i+3}}`.
  have hdist2_sub : ∀ (i : Fin C.length) (p : V), H.adj (C[i.1]'i.2) p → H.adj p v →
      outNeighbors H v ∩ C.toFinset ⊆
        {C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
         C[(i.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
         C[(i.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} := by
    intro i p hcip hpv w hw
    rcases Finset.mem_inter.mp hw with ⟨hwO, hwC⟩
    have hvw : H.adj v w := mem_outNeighbors_iff.mp hwO
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hwC)
    obtain ⟨q, hq_ne, hq_len, hq_walk, hq_head, hq_last⟩ := dicycle_arc_walk_bd hC i.2 hj
    have hvq_walk : IsDirWalk H (v :: q) := by
      cases q with
      | nil => exact (hq_ne rfl).elim
      | cons a r =>
        have ha : a = C[j]'hj := by simpa using hq_head
        exact ⟨ha ▸ hvw, hq_walk⟩
    have hpvq_walk : IsDirWalk H (p :: v :: q) := ⟨hpv, hvq_walk⟩
    have hpvq_cl : H.adj ((p :: v :: q).getLast (List.cons_ne_nil p _))
        ((p :: v :: q).head (List.cons_ne_nil p _)) := by
      rw [List.getLast_cons (List.cons_ne_nil v q), List.getLast_cons hq_ne, List.head_cons, hq_last]
      exact hcip
    obtain ⟨c', hc', hc'_le⟩ := exists_dirCycle_of_closed_walk_bd (List.cons_ne_nil p _) hpvq_walk hpvq_cl
    have hc'_ge : g ≤ c'.length := hg c' hc'
    simp only [List.length_cons, hq_len] at hc'_le
    have hd_lt : (i.1 + C.length - j) % C.length < C.length := Nat.mod_lt _ hpos
    have hcases : (i.1 + C.length - j) % C.length = C.length - 1 ∨
        (i.1 + C.length - j) % C.length = C.length - 2 ∨
        (i.1 + C.length - j) % C.length = C.length - 3 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with hd1 | hd2 | hd3
    · left; have hj1 := mod_sub_eq_index_bd i.2 hj (by omega) hd1; congr 1
    · right; left; have hj2 := mod_sub_eq_index_bd i.2 hj (by omega) hd2; congr 1
    · right; right; have hj3 := mod_sub_eq_index_bd i.2 hj (by omega) hd3; congr 1
  -- Helper: when `3 ≤ |O_H(v) ∩ C|`, there exists an arc `C[i] → p ∈ Cv`.
  have hex_arc_of_ge3 : 3 ≤ (outNeighbors H v ∩ C.toFinset).card →
      ∃ i : Fin C.length, ∃ p ∈ Cv, H.adj (C[i.1]'i.2) p := by
    intro h3
    have hno_ent := shortest_cycle_zero_entrance_of_hit_ge_three hg hC hClen hvC h3
    have hdomCv : ∀ a b : V, H.adj a b → (a ∈ Cv ∨ b ∈ Cv) → ∃ p : V, H.adj p a ∧ H.adj p b :=
      fun a b hab hor => hdom_offB a b hab (hor.imp (hCv_disjB a) (hCv_disjB b))
    obtain ⟨C', hC'_cyc, hC'_prop⟩ := external_predecessor_cycle_of_induced_offB hori hCv_ind hdomCv
    have hex_meet : ∃ c ∈ C, c ∈ C' := by
      by_contra hno; push Not at hno
      exact hnu (hasDisjointDirCycles_three_of_triple hC hCv_ind.1 hC'_cyc
        (fun x hxC hxCv => hno_ent x hxC (hCv_in x hxCv)) hno
        (fun x hxCv hxC' => (hC'_prop x hxC').1 hxCv))
    obtain ⟨c, hcC, hcC'⟩ := hex_meet
    obtain ⟨_, p, hpCv, hcp⟩ := hC'_prop c hcC'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcC
    exact ⟨⟨i, hi⟩, p, hpCv, hcp⟩
  -- Helper: a consecutive triple `{i+1, i+2, i+3}` mod `g` (`g ≥ 4`) has size `3` and uniquely determines `i`.
  have htriple_card : ∀ i : Fin C.length,
      ({C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
        C[(i.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
        C[(i.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} : Finset V).card = 3 := by
    intro i
    have hinj := List.nodup_iff_injective_getElem.mp hC.choose_spec.1
    have hne : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ 3 →
        C[(i.1 + a) % C.length]'(Nat.mod_lt _ hpos) ≠
        C[(i.1 + b) % C.length]'(Nat.mod_lt _ hpos) := fun a b ha hab hb heq => by
      have hfin := congrArg Fin.val (hinj (a₁ := ⟨(i.1 + a) % C.length, Nat.mod_lt _ hpos⟩)
        (a₂ := ⟨(i.1 + b) % C.length, Nat.mod_lt _ hpos⟩) heq)
      dsimp only at hfin
      have hsub : (b - a) % C.length = 0 := by
        have h1 : (i.1 + a + (b - a)) % C.length = (i.1 + b) % C.length := by congr 1; omega
        rw [Nat.add_mod, hfin] at h1
        have hlt : b - a < C.length := by omega
        have hi_lt : (i.1 + b) % C.length < C.length := Nat.mod_lt _ hpos
        rw [Nat.mod_eq_of_lt hlt] at h1
        by_cases hsum : (i.1 + b) % C.length + (b - a) < C.length
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have heq2 : (i.1 + b) % C.length + (b - a) =
              ((i.1 + b) % C.length + (b - a) - C.length) + C.length := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      rw [Nat.mod_eq_of_lt (by omega : b - a < C.length)] at hsub; omega
    rw [Finset.card_insert_of_notMem (by simp [hne 1 2 (by omega) (by omega) (by omega),
          hne 1 3 (by omega) (by omega) (by omega)]),
      Finset.card_pair (hne 2 3 (by omega) (by omega) (by omega))]
  have htriple_unique : ∀ i₁ i₂ : Fin C.length,
      ({C[(i₁.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
        C[(i₁.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
        C[(i₁.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} : Finset V) =
      {C[(i₂.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
       C[(i₂.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
       C[(i₂.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} → i₁ = i₂ := by
    intro i₁ i₂ heq
    have hinj := List.nodup_iff_injective_getElem.mp hC.choose_spec.1
    have hmem_idx : ∀ a : ℕ, 1 ≤ a → a ≤ 3 →
        (i₁.1 + a) % C.length = (i₂.1 + 1) % C.length ∨
        (i₁.1 + a) % C.length = (i₂.1 + 2) % C.length ∨
        (i₁.1 + a) % C.length = (i₂.1 + 3) % C.length := fun a ha1 ha3 => by
      have hm : C[(i₁.1 + a) % C.length]'(Nat.mod_lt _ hpos) ∈
          ({C[(i₂.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
            C[(i₂.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
            C[(i₂.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} : Finset V) := by
        rw [← heq]; interval_cases a <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · left
        exact congrArg Fin.val (hinj (a₁ := ⟨(i₁.1 + a) % C.length, Nat.mod_lt _ hpos⟩)
          (a₂ := ⟨(i₂.1 + 1) % C.length, Nat.mod_lt _ hpos⟩) h)
      · right; left
        exact congrArg Fin.val (hinj (a₁ := ⟨(i₁.1 + a) % C.length, Nat.mod_lt _ hpos⟩)
          (a₂ := ⟨(i₂.1 + 2) % C.length, Nat.mod_lt _ hpos⟩) h)
      · right; right
        exact congrArg Fin.val (hinj (a₁ := ⟨(i₁.1 + a) % C.length, Nat.mod_lt _ hpos⟩)
          (a₂ := ⟨(i₂.1 + 3) % C.length, Nat.mod_lt _ hpos⟩) h)
    -- `i₁.1 + 1` must equal `i₂.1 + 1` mod `g`, since `i₁.1 + 2, i₁.1 + 3` are also in the triple!
    have hshift : ∀ x y : ℕ, x < C.length → y < C.length →
        (x + 1) % C.length = (y + 1) % C.length → x = y := fun x y hx hy h => by
      by_cases hx1 : x + 1 < C.length <;> by_cases hy1 : y + 1 < C.length
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at h; omega
      · have : y + 1 = C.length := by omega
        rw [Nat.mod_eq_of_lt hx1, this, Nat.mod_self] at h; omega
      · have : x + 1 = C.length := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt hy1] at h; omega
      · omega
    have hstep_mod : ∀ a k : ℕ, ((a % C.length) + k) % C.length = (a + k) % C.length :=
      fun a k => by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hmod_ne : ∀ b : ℕ, 1 ≤ b → b ≤ 3 → (i₂.1 + 4) % C.length ≠ (i₂.1 + b) % C.length :=
      fun b hb1 hb3 heq4 => by
        have hlt : 4 - b < C.length := by omega
        have h1 : ((i₂.1 + b) % C.length + (4 - b)) % C.length = (i₂.1 + 4) % C.length := by
          rw [hstep_mod]; congr 1; omega
        rw [← heq4] at h1
        have hr : (i₂.1 + 4) % C.length < C.length := Nat.mod_lt _ hpos
        by_cases hsum : (i₂.1 + 4) % C.length + (4 - b) < C.length
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have heq2 : (i₂.1 + 4) % C.length + (4 - b) =
              ((i₂.1 + 4) % C.length + (4 - b) - C.length) + C.length := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    rcases hmem_idx 1 le_rfl (by omega) with h1 | h2 | h3
    · exact Fin.ext (hshift i₁.1 i₂.1 i₁.2 i₂.2 h1)
    · exfalso
      have h3_eq : (i₁.1 + 3) % C.length = (i₂.1 + 4) % C.length := by
        calc (i₁.1 + 3) % C.length = ((i₁.1 + 1) + 2) % C.length := by congr 1
          _ = ((i₁.1 + 1) % C.length + 2) % C.length := (hstep_mod _ _).symm
          _ = ((i₂.1 + 2) % C.length + 2) % C.length := by rw [h2]
          _ = (i₂.1 + 4) % C.length := by rw [hstep_mod]
      rcases hmem_idx 3 (by omega) le_rfl with ha | hb | hc
      · exact hmod_ne 1 le_rfl (by omega) (h3_eq.symm.trans ha)
      · exact hmod_ne 2 (by omega) (by omega) (h3_eq.symm.trans hb)
      · exact hmod_ne 3 (by omega) le_rfl (h3_eq.symm.trans hc)
    · exfalso
      have h2_eq : (i₁.1 + 2) % C.length = (i₂.1 + 4) % C.length := by
        calc (i₁.1 + 2) % C.length = ((i₁.1 + 1) + 1) % C.length := by congr 1
          _ = ((i₁.1 + 1) % C.length + 1) % C.length := (hstep_mod _ _).symm
          _ = ((i₂.1 + 3) % C.length + 1) % C.length := by rw [h3]
          _ = (i₂.1 + 4) % C.length := by rw [hstep_mod]
      rcases hmem_idx 2 (by omega) (by omega) with ha | hb | hc
      · exact hmod_ne 1 le_rfl (by omega) (h2_eq.symm.trans ha)
      · exact hmod_ne 2 (by omega) (by omega) (h2_eq.symm.trans hb)
      · exact hmod_ne 3 (by omega) le_rfl (h2_eq.symm.trans hc)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h3 : 3 ≤ (outNeighbors H v ∩ C.toFinset).card
    · obtain ⟨i, p, hpCv, hcip⟩ := hex_arc_of_ge3 h3
      exact (Finset.card_le_card (hdist2_sub i p hcip (hCv_in p hpCv))).trans (htriple_card i).le
    · omega
  · intro heq3
    obtain ⟨i, p₀, hp₀Cv, hcip₀⟩ := hex_arc_of_ge3 heq3.ge
    have hEqTriple : outNeighbors H v ∩ C.toFinset =
        {C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
         C[(i.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
         C[(i.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} :=
      Finset.eq_of_subset_of_card_le (hdist2_sub i p₀ hcip₀ (hCv_in p₀ hp₀Cv))
        (by rw [htriple_card i, heq3])
    refine ⟨i, hEqTriple, fun c hcC p hpCv hcp => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcC
    have hEq2 : outNeighbors H v ∩ C.toFinset =
        {C[(j + 1) % C.length]'(Nat.mod_lt _ hpos),
         C[(j + 2) % C.length]'(Nat.mod_lt _ hpos),
         C[(j + 3) % C.length]'(Nat.mod_lt _ hpos)} :=
      Finset.eq_of_subset_of_card_le (hdist2_sub ⟨j, hj⟩ p hcp (hCv_in p hpCv))
        (by rw [htriple_card ⟨j, hj⟩, heq3])
    have hij : (⟨j, hj⟩ : Fin C.length) = i := htriple_unique ⟨j, hj⟩ i (hEq2.symm.trans hEqTriple)
    cases hij; rfl
  · intro hBemp hdeg4 i
    have : Nonempty V := ⟨v⟩
    have hdom : IsArcDominated H := fun a b hab =>
      hdom_offB a b hab (Or.inl (by rw [hBemp]; simp))
    have hnoK33 := arcDominated_degFour_nu_le_two_no_K33 hori hdom hdeg4 hnu
    by_contra hgt2
    have hge3 : 3 ≤ (Finset.univ.filter fun u : V => u ∉ C ∧
        ({C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
          C[(i.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
          C[(i.1 + 3) % C.length]'(Nat.mod_lt _ hpos)} : Finset V) ⊆ outNeighbors H u).card := by omega
    obtain ⟨U, hUsub, hU3⟩ := Finset.exists_subset_card_eq hge3
    let W : Finset V :=
      {C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos),
       C[(i.1 + 2) % C.length]'(Nat.mod_lt _ hpos),
       C[(i.1 + 3) % C.length]'(Nat.mod_lt _ hpos)}
    refine hnoK33 ⟨U, W, ?_, hU3, htriple_card i, fun u hu w hw =>
      mem_outNeighbors_iff.mp ((Finset.mem_filter.mp (hUsub hu)).2.2 hw)⟩
    rw [Finset.disjoint_left]; intro u huU huW
    have hu_notC := (Finset.mem_filter.mp (hUsub huU)).2.1
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at huW
    rcases huW with rfl | rfl | rfl <;> exact hu_notC (List.getElem_mem _)

end BoundedDamageMasterSuite

/-! ## Section 2: Zero-Exception `≤ 7`-to-`5` Assignment, Budgeted Hall (`2Δ ≤ |L|`), & 30-Vertex Control (Theorem 3) -/

section BudgetedHallAndControl

section AbstractAssignment

open scoped Classical

/-- Helper: Hall assignment with prescribed per-server slot capacities `cap : S → ℕ`. -/
private lemma exists_exact_cap_assignment_bd {S P : Type*} [Fintype S] [DecidableEq S] [DecidableEq P]
    (Req : Finset (Finset P)) (elig : Finset P → Finset S) (cap : S → ℕ)
    (htot : Req.card = ∑ x : S, cap x)
    (hhall : ∀ Y : Finset S, (Req.filter fun r => elig r ⊆ Y).card ≤ ∑ x ∈ Y, cap x) :
    ∃ f : {r : Finset P // r ∈ Req} → S,
      (∀ r, f r ∈ elig r.1) ∧
      ∀ x : S, (Finset.univ.filter fun r => f r = x).card = cap x := by
  let Slot := Σ x : S, Fin (cap x)
  let nbr : {r : Finset P // r ∈ Req} → Finset Slot := fun r =>
    Finset.univ.filter fun s => s.1 ∈ elig r.1
  have hhall_nbr : ∀ A : Finset {r : Finset P // r ∈ Req}, A.card ≤ (A.biUnion nbr).card := by
    intro A
    let Y : Finset S := A.biUnion fun r => elig r.1
    have hA_sub : A.image Subtype.val ⊆ Req.filter fun r => elig r ⊆ Y := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨r', hr'A, rfl⟩
      exact Finset.mem_filter.mpr ⟨r'.2, fun x hx => Finset.mem_biUnion.mpr ⟨r', hr'A, hx⟩⟩
    have hbi_eq : A.biUnion nbr = Finset.univ.filter fun s : Slot => s.1 ∈ Y := by
      ext s; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, nbr, Y]
    have hslot_card : (Finset.univ.filter fun s : Slot => s.1 ∈ Y).card = ∑ x ∈ Y, cap x := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun s : Slot => s.1 ∈ Y) (f := Sigma.fst) (t := Y)
        (fun s hs => (Finset.mem_filter.mp hs).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Fintype.card_fin (cap x), ← Finset.card_univ]
      refine Finset.card_bij (fun (s : Slot) hs =>
        (Fin.cast (congrArg cap (Finset.mem_filter.mp hs).2) s.2))
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ hs₁ s₂ hs₂ h => ?_)
        (fun j _ => ⟨⟨x, j⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨x, j⟩ : Slot), hx⟩, rfl⟩, rfl⟩)
      have h1 : s₁.1 = x := (Finset.mem_filter.mp hs₁).2
      have h2 : s₂.1 = x := (Finset.mem_filter.mp hs₂).2
      cases s₁ with | mk x₁ j₁ =>
      cases s₂ with | mk x₂ j₂ =>
      dsimp only at h1 h2 h; subst h1; subst h2; simpa using h
    calc A.card = (A.image Subtype.val).card := (Finset.card_image_of_injective A Subtype.val_injective).symm
      _ ≤ (Req.filter fun r => elig r ⊆ Y).card := Finset.card_le_card hA_sub
      _ ≤ ∑ x ∈ Y, cap x := hhall Y
      _ = (Finset.univ.filter fun s : Slot => s.1 ∈ Y).card := hslot_card.symm
      _ = (A.biUnion nbr).card := by rw [hbi_eq]
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall_nbr
  let f : {r : Finset P // r ∈ Req} → S := fun r => (φ r).1
  have hle : ∀ x : S, (Finset.univ.filter fun r => f r = x).card ≤ cap x := by
    intro x
    have hsub_img : (Finset.univ.filter fun r => f r = x).image φ ⊆
        Finset.univ.filter fun s : Slot => s.1 = x := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    have hcard_fib : (Finset.univ.filter fun s : Slot => s.1 = x).card = cap x := by
      rw [← Fintype.card_fin (cap x), ← Finset.card_univ]
      refine Finset.card_bij (fun (s : Slot) hs =>
        Fin.cast (congrArg cap (Finset.mem_filter.mp hs).2) s.2)
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ hs₁ s₂ hs₂ h => ?_)
        (fun j _ => ⟨⟨x, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      have h1 : s₁.1 = x := (Finset.mem_filter.mp hs₁).2
      have h2 : s₂.1 = x := (Finset.mem_filter.mp hs₂).2
      cases s₁ with | mk x₁ j₁ =>
      cases s₂ with | mk x₂ j₂ =>
      dsimp only at h1 h2 h; subst h1; subst h2; simp only [Fin.cast_refl, id_eq] at h; subst h; rfl
    calc (Finset.univ.filter fun r => f r = x).card
        = ((Finset.univ.filter fun r => f r = x).image φ).card :=
          (Finset.card_image_of_injOn fun _ _ _ _ h => hφ_inj h).symm
      _ ≤ (Finset.univ.filter fun s : Slot => s.1 = x).card := Finset.card_le_card hsub_img
      _ = cap x := hcard_fib
  have hsum_eq : ∑ x : S, (Finset.univ.filter fun r => f r = x).card = ∑ x : S, cap x := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _),
      Finset.card_univ, Fintype.card_coe, htot]
  refine ⟨f, fun r => (Finset.mem_filter.mp (hφ_mem r)).2, fun x => ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le (fun y _ => hle y)).mp hsum_eq x (Finset.mem_univ x)

/-- **Theorem 3 (Lemma 3.1 — Zero-Exception `≤ 7`-to-`5` Assignment Lemma):**
Given `m ≥ 2` servers with target sets `tgt`, at least one server `x₀` with `(tgt x₀).card ≤ 7`,
and `2 * m + 1` distinct `2`-element target requests satisfying strict proper-subset slack
`|{r : elig r ⊆ Y}| ≤ 2 * |Y| - 1` for every nonempty proper subset `Y ⊂ univ`, EVERY request can
be assigned to an eligible server so that EVERY server's assigned endpoint union has cardinality at
most `5` — with ZERO exceptions. -/
theorem zero_exception_le7_to_5_assignment
    {S P : Type*} [Fintype S] [DecidableEq S] [DecidableEq P]
    (hm : 2 ≤ Fintype.card S)
    (tgt : S → Finset P) (x₀ : S) (hx₀ : (tgt x₀).card ≤ 7)
    (Req : Finset (Finset P)) (hreq2 : ∀ r ∈ Req, r.card = 2)
    (elig : Finset P → Finset S)
    (helig_ne : ∀ r ∈ Req, (elig r).Nonempty)
    (helig_sub : ∀ r ∈ Req, ∀ x ∈ elig r, r ⊆ tgt x)
    (hcard : Req.card = 2 * Fintype.card S + 1)
    (hslack : ∀ Y : Finset S, Y.Nonempty → Y ≠ Finset.univ →
      (Req.filter fun r => elig r ⊆ Y).card ≤ 2 * Y.card - 1) :
    ∃ assign : {r : Finset P // r ∈ Req} → S,
      (∀ r, assign r ∈ elig r.1) ∧
      ∀ x : S, ((Finset.univ.filter fun r => assign r = x).biUnion fun r => r.1).card ≤ 5 := by
  let Y₀ : Finset S := Finset.univ.erase x₀
  have hY₀_card : Y₀.card = Fintype.card S - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
  have hY₀_ne : Y₀.Nonempty := Finset.card_pos.mp (by omega)
  have hY₀_prop : Y₀ ≠ Finset.univ := fun h => by
    have : x₀ ∈ Y₀ := h ▸ Finset.mem_univ x₀
    exact (Finset.mem_erase.mp this).1 rfl
  let Inc₀ : Finset (Finset P) := Req.filter fun r => x₀ ∈ elig r
  have hsplit : Inc₀.card + (Req.filter fun r => elig r ⊆ Y₀).card = Req.card := by
    have hnot : (Req.filter fun r => x₀ ∉ elig r) = Req.filter fun r => elig r ⊆ Y₀ := by
      ext r; simp only [Finset.mem_filter, Y₀, Finset.subset_iff, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun ⟨hR, hnot⟩ => ⟨hR, fun x hx heq => hnot (heq ▸ hx)⟩,
        fun ⟨hR, hsub⟩ => ⟨hR, fun hx => hsub hx rfl⟩⟩
    rw [← hnot]
    exact Finset.card_filter_add_card_filter_not (s := Req) (p := fun r => x₀ ∈ elig r)
  have hY₀_le := hslack Y₀ hY₀_ne hY₀_prop
  have hInc₀_ge4 : 4 ≤ Inc₀.card := by omega
  -- Pigeonhole on `≤ 7` targets of `x₀`: two distinct incident requests share an endpoint!
  have hex_share : ∃ r₁ ∈ Inc₀, ∃ r₂ ∈ Inc₀, r₁ ≠ r₂ ∧ ¬ Disjoint r₁ r₂ := by
    by_contra hpw
    push Not at hpw
    have hsub_tgt : Inc₀.biUnion id ⊆ tgt x₀ :=
      Finset.biUnion_subset.mpr fun r hr =>
        helig_sub r (Finset.mem_filter.mp hr).1 x₀ (Finset.mem_filter.mp hr).2
    have hbi_card : (Inc₀.biUnion id).card = ∑ r ∈ Inc₀, r.card :=
      Finset.card_biUnion fun a ha b hb hab => hpw a ha b hb hab
    have hsum2 : ∑ r ∈ Inc₀, r.card = 2 * Inc₀.card := by
      calc ∑ r ∈ Inc₀, r.card = ∑ _r ∈ Inc₀, 2 :=
            Finset.sum_congr rfl fun r hr => hreq2 r (Finset.mem_filter.mp hr).1
        _ = 2 * Inc₀.card := by simp [mul_comm]
    have hle := Finset.card_le_card hsub_tgt
    omega
  obtain ⟨r₁, hr₁I, r₂, hr₂I, hr12, hnotdisj⟩ := hex_share
  have hr₁R : r₁ ∈ Req := (Finset.mem_filter.mp hr₁I).1
  have hr₂R : r₂ ∈ Req := (Finset.mem_filter.mp hr₂I).1
  have hx₀_r₁ : x₀ ∈ elig r₁ := (Finset.mem_filter.mp hr₁I).2
  have hx₀_r₂ : x₀ ∈ elig r₂ := (Finset.mem_filter.mp hr₂I).2
  have hunion_le3 : (r₁ ∪ r₂).card ≤ 3 := by
    have h1 := Finset.card_union_add_card_inter r₁ r₂
    have hinter_pos : 0 < (r₁ ∩ r₂).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff.mp hnotdisj |>.imp fun p hp => Finset.mem_inter.mpr hp)
    rw [hreq2 r₁ hr₁R, hreq2 r₂ hr₂R] at h1
    omega
  let Req' : Finset (Finset P) := (Req.erase r₁).erase r₂
  let cap : S → ℕ := fun x => if x = x₀ then 1 else 2
  have hReq'_card : Req'.card = 2 * Fintype.card S - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12.symm, hr₂R⟩),
      Finset.card_erase_of_mem hr₁R, hcard]
    omega
  have hcap_sum : ∀ Y : Finset S, ∑ x ∈ Y, cap x = if x₀ ∈ Y then 2 * Y.card - 1 else 2 * Y.card := by
    intro Y
    by_cases hxY : x₀ ∈ Y
    · simp only [hxY, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hxY]
      have hrest : ∑ x ∈ Y.erase x₀, cap x = 2 * (Y.card - 1) := by
        calc ∑ x ∈ Y.erase x₀, cap x
            = ∑ _x ∈ Y.erase x₀, 2 := Finset.sum_congr rfl fun x hx => by
                simp [cap, (Finset.mem_erase.mp hx).1]
          _ = 2 * (Y.card - 1) := by rw [Finset.sum_const, Finset.card_erase_of_mem hxY, smul_eq_mul, mul_comm]
      have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨x₀, hxY⟩
      simp only [cap, ↓reduceIte] at hrest ⊢
      omega
    · simp only [hxY, ↓reduceIte]
      calc ∑ x ∈ Y, cap x = ∑ _x ∈ Y, 2 := Finset.sum_congr rfl fun x hx => by
            have : x ≠ x₀ := fun h => hxY (h ▸ hx)
            simp [cap, this]
        _ = 2 * Y.card := by simp [mul_comm]
  have htot : Req'.card = ∑ x : S, cap x := by
    rw [hcap_sum Finset.univ, Finset.card_univ, hReq'_card]
    simp [Finset.mem_univ]
  have hhall : ∀ Y : Finset S, (Req'.filter fun r => elig r ⊆ Y).card ≤ ∑ x ∈ Y, cap x := by
    intro Y
    by_cases hYe : Y = ∅
    · subst hYe
      have h0 : (Req'.filter fun r => elig r ⊆ ∅).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨x, hx⟩ := helig_ne r (Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.mem_filter.mp hr).1))
        exact Finset.notMem_empty x ((Finset.mem_filter.mp hr).2 hx)
      rw [h0]; exact Nat.zero_le _
    · by_cases hYu : Y = Finset.univ
      · subst hYu; rw [← htot]; exact Finset.card_filter_le _ _
      · have hsub : (Req'.filter fun r => elig r ⊆ Y) ⊆ Req.filter fun r => elig r ⊆ Y :=
          Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hle := (Finset.card_le_card hsub).trans
          (hslack Y (Finset.nonempty_iff_ne_empty.mpr hYe) hYu)
        rw [hcap_sum Y]; split_ifs <;> omega
  obtain ⟨f, hf_elig, hf_cap⟩ := exists_exact_cap_assignment_bd Req' elig cap htot hhall
  let assign : {r : Finset P // r ∈ Req} → S := fun r =>
    if h1 : r.1 = r₁ then x₀
    else if h2 : r.1 = r₂ then x₀
    else f ⟨r.1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, r.2⟩⟩⟩
  refine ⟨assign, fun r => ?_, fun x => ?_⟩
  · dsimp only [assign]
    split_ifs with h1 h2
    · exact h1 ▸ hx₀_r₁
    · exact h2 ▸ hx₀_r₂
    · exact hf_elig _
  · by_cases hxx₀ : x = x₀
    · rw [hxx₀]
      have hcap1 : (Finset.univ.filter fun r : {r : Finset P // r ∈ Req'} => f r = x₀).card = 1 := by
        simpa [cap] using hf_cap x₀
      obtain ⟨r₃, hr₃_eq⟩ := Finset.card_eq_one.mp hcap1
      have hsub5 : ((Finset.univ.filter fun r : {r : Finset P // r ∈ Req} => assign r = x₀).biUnion
          fun r => r.1) ⊆ (r₁ ∪ r₂) ∪ r₃.1 := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
        have hax : assign r = x₀ := (Finset.mem_filter.mp hr).2
        dsimp only [assign] at hax
        split_ifs at hax with h1 h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (h1 ▸ hpr))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (h2 ▸ hpr))
        · have hr' : (⟨r.1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, r.2⟩⟩⟩ :
              {r : Finset P // r ∈ Req'}) ∈ Finset.univ.filter (fun u => f u = x₀) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩
          rw [hr₃_eq, Finset.mem_singleton] at hr'
          have hreq : r.1 = r₃.1 := congrArg Subtype.val hr'
          exact Finset.mem_union_right _ (hreq ▸ hpr)
      have hle := (Finset.card_le_card hsub5).trans (Finset.card_union_le _ _)
      have hr₃_2 : r₃.1.card = 2 :=
        hreq2 r₃.1 (Finset.erase_subset _ _ (Finset.erase_subset _ _ r₃.2))
      omega
    · have hcap2 : (Finset.univ.filter fun r : {r : Finset P // r ∈ Req'} => f r = x).card = 2 := by
        simpa [cap, hxx₀] using hf_cap x
      have hfilt_le2 : (Finset.univ.filter fun r : {r : Finset P // r ∈ Req} => assign r = x).card ≤ 2 := by
        have hsub_img : (Finset.univ.filter fun r : {r : Finset P // r ∈ Req} => assign r = x).image Subtype.val ⊆
            (Finset.univ.filter fun r : {r : Finset P // r ∈ Req'} => f r = x).image Subtype.val := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
          have hax : assign r = x := (Finset.mem_filter.mp hr).2
          dsimp only [assign] at hax
          split_ifs at hax with h1 h2
          · exact (hxx₀ hax.symm).elim
          · exact (hxx₀ hax.symm).elim
          · exact Finset.mem_image.mpr
              ⟨⟨r.1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, r.2⟩⟩⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax⟩, rfl⟩
        have hle := Finset.card_le_card hsub_img
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective, hcap2] at hle
        exact hle
      calc ((Finset.univ.filter fun r => assign r = x).biUnion fun r => r.1).card
          ≤ ∑ r ∈ Finset.univ.filter (fun r => assign r = x), r.1.card := Finset.card_biUnion_le
        _ = ∑ _r ∈ Finset.univ.filter (fun r => assign r = x), 2 :=
            Finset.sum_congr rfl fun r _ => hreq2 r.1 r.2
        _ = 2 * (Finset.univ.filter fun r => assign r = x).card := by simp [mul_comm]
        _ ≤ 5 := by omega

/-- Helper: pad a subset `M ⊆ outNeighbors D x` to size `k` whenever `M.card ≤ k ≤ outDeg D x`. -/
private lemma exists_superset_card_of_outNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {x : V} {M : Finset V} {k : ℕ}
    (hMsub : M ⊆ outNeighbors D x) (hMle : M.card ≤ k) (hk : k ≤ outDeg D x) :
    ∃ K : Finset V, M ⊆ K ∧ K ⊆ outNeighbors D x ∧ K.card = k := by
  have hdiff : k - M.card ≤ (outNeighbors D x \ M).card := by
    rw [Finset.card_sdiff_of_subset hMsub, card_outNeighbors]; omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint M E :=
    Finset.disjoint_of_subset_right hEsub Finset.disjoint_sdiff
  refine ⟨M ∪ E, Finset.subset_union_left,
    Finset.union_subset hMsub (hEsub.trans Finset.sdiff_subset), ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega

/-- Core Budgeted Hall Pruning Lemma on a designated high-degree server subset `F ⊆ {v | 6 ≤ outDeg H v}`:
if every `S ⊆ F` confines at most `2 * S.card + Δ` arcs of `E_F(S) = {e ∈ arcFinset H | I(e.1) ∩ I(e.2) ⊆ S}`
and every arc of `E_F(F)` has at least one common predecessor in `F`, then there exists a spanning
subdigraph `H'` of `H` keeping all rows outside `F` intact, keeping every arc of `H'` dominated by
a vertex outside `F` OR by its assigned server in `F`, with `5 ≤ outDeg H' x ≤ outDeg H x` on `F`,
and total excess above `5` on `F` bounded by `0` if `Δ = 0` and by `2 * Δ - 1` if `1 ≤ Δ`. -/
private lemma budgeted_hall_pruning_on_subset {V : Type*} [Fintype V] [DecidableEq V]
    {H : Digraph V} {F : Finset V} (hF6 : ∀ x ∈ F, 6 ≤ outDeg H x)
    {Δ : ℕ}
    (hdefect : ∀ S : Finset V, S ⊆ F →
      ((arcFinset H).filter fun e =>
        (inNeighbors H e.1 ∩ inNeighbors H e.2).Nonempty ∧
        inNeighbors H e.1 ∩ inNeighbors H e.2 ⊆ S).card ≤ 2 * S.card + Δ) :
    ∃ H' : Digraph V,
      (∀ u v : V, H'.adj u v → H.adj u v) ∧
      (∀ u : V, u ∉ F → ∀ v : V, H'.adj u v ↔ H.adj u v) ∧
      (∀ x ∈ F, 5 ≤ outDeg H' x) ∧
      (∀ u v : V, H'.adj u v → (∃ p : V, H.adj p u ∧ H.adj p v) →
        ∃ p : V, H'.adj p u ∧ H'.adj p v) ∧
      (∑ x ∈ F, (outDeg H' x - 5)) ≤ if Δ = 0 then 0 else 2 * Δ - 1 := by
  let Req : Finset (V × V) :=
    (arcFinset H).filter fun e =>
      (inNeighbors H e.1 ∩ inNeighbors H e.2).Nonempty ∧
      inNeighbors H e.1 ∩ inNeighbors H e.2 ⊆ F
  let Slot := ({x : V // x ∈ F} × Fin 2) ⊕ Fin Δ
  let nbr : {e : V × V // e ∈ Req} → Finset Slot := fun e =>
    Finset.univ.filter fun s =>
      match s with
      | Sum.inl (x, _) => x.1 ∈ inNeighbors H e.1.1 ∩ inNeighbors H e.1.2
      | Sum.inr _ => True
  have hhall : ∀ A : Finset {e : V × V // e ∈ Req}, A.card ≤ (A.biUnion nbr).card := by
    intro A
    by_cases hAe : A = ∅
    · simp [hAe]
    · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
      let S : Finset V := A.biUnion fun e => inNeighbors H e.1.1 ∩ inNeighbors H e.1.2
      have hSF : S ⊆ F := Finset.biUnion_subset.mpr fun e _ => (Finset.mem_filter.mp e.2).2.2
      have hA_sub : A.image Subtype.val ⊆
          (arcFinset H).filter fun e =>
            (inNeighbors H e.1 ∩ inNeighbors H e.2).Nonempty ∧
            inNeighbors H e.1 ∩ inNeighbors H e.2 ⊆ S := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he'A, rfl⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp e'.2).1, (Finset.mem_filter.mp e'.2).2.1,
          fun x hx => Finset.mem_biUnion.mpr ⟨e', he'A, hx⟩⟩
      have hbi_eq : A.biUnion nbr =
          Finset.univ.filter fun s : Slot =>
            match s with
            | Sum.inl (x, _) => x.1 ∈ S
            | Sum.inr _ => True := by
        ext s
        cases s with
        | inl p =>
          rcases p with ⟨x, j⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, nbr, S]
        | inr j =>
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, nbr,
            and_true, iff_true]
          exact hAne
      have hslot_card : (Finset.univ.filter fun s : Slot =>
            match s with
            | Sum.inl (x, _) => x.1 ∈ S
            | Sum.inr _ => True).card = 2 * S.card + Δ := by
        let Left := Finset.univ.filter fun s : Slot => ∃ p : {x : V // x ∈ F} × Fin 2, s = Sum.inl p ∧ p.1.1 ∈ S
        let Right := Finset.univ.filter fun s : Slot => ∃ j : Fin Δ, s = Sum.inr j
        have hdisj : Disjoint Left Right := by
          rw [Finset.disjoint_left]; intro s h1 h2
          rcases (Finset.mem_filter.mp h1).2 with ⟨p, rfl, _⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨j, hEq⟩
          cases hEq
        have hun : Left ∪ Right = Finset.univ.filter fun s : Slot =>
            match s with
            | Sum.inl (x, _) => x.1 ∈ S
            | Sum.inr _ => True := by
          ext s; cases s with
          | inl p =>
            simp only [Left, Right, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, reduceCtorEq, exists_false, or_false]
            exact ⟨by rintro ⟨q, hq, hqS⟩; cases hq; exact hqS, fun hpS => ⟨p, rfl, hpS⟩⟩
          | inr j => simp [Left, Right]
        rw [← hun, Finset.card_union_of_disjoint hdisj]
        have hL : Left.card = 2 * S.card := by
          have hbij : Left.card = (S ×ˢ (Finset.univ : Finset (Fin 2))).card :=
            Finset.card_bij
              (fun s hs => match s, hs with
                | Sum.inl (x, j), _ => (x.1, j)
                | Sum.inr j, hs => False.elim (by
                    rcases (Finset.mem_filter.mp hs).2 with ⟨p, hEq, _⟩; cases hEq))
              (fun s hs => by
                cases s with
                | inl p =>
                  rcases (Finset.mem_filter.mp hs).2 with ⟨q, hEq, hqS⟩
                  cases hEq
                  exact Finset.mem_product.mpr ⟨hqS, Finset.mem_univ _⟩
                | inr j =>
                  rcases (Finset.mem_filter.mp hs).2 with ⟨q, hEq, _⟩; cases hEq)
              (fun s₁ hs₁ s₂ hs₂ h => by
                cases s₁ with
                | inl p₁ =>
                  cases s₂ with
                  | inl p₂ =>
                    rcases p₁ with ⟨x₁, j₁⟩; rcases p₂ with ⟨x₂, j₂⟩
                    have h1 := Prod.mk.inj h
                    exact congrArg Sum.inl (Prod.ext (Subtype.ext h1.1) h1.2)
                  | inr j₂ => rcases (Finset.mem_filter.mp hs₂).2 with ⟨q, hEq, _⟩; cases hEq
                | inr j₁ => rcases (Finset.mem_filter.mp hs₁).2 with ⟨q, hEq, _⟩; cases hEq)
              (fun p hp => by
                rcases Finset.mem_product.mp hp with ⟨hpS, _⟩
                exact ⟨Sum.inl (⟨p.1, hSF hpS⟩, p.2),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p.1, hSF hpS⟩, p.2⟩, rfl, hpS⟩, rfl⟩)
          rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
        have hR : Right.card = Δ := by
          rw [← Fintype.card_fin Δ, ← Finset.card_univ]
          refine Finset.card_bij
            (fun s hs => match s, hs with
              | Sum.inr j, _ => j
              | Sum.inl _, hs => False.elim (by
                  rcases (Finset.mem_filter.mp hs).2 with ⟨j, hEq⟩; cases hEq))
            (fun _ _ => Finset.mem_univ _)
            (fun s₁ hs₁ s₂ hs₂ h => by
              cases s₁ with
              | inr j₁ =>
                cases s₂ with
                | inr j₂ => exact congrArg Sum.inr h
                | inl _ => rcases (Finset.mem_filter.mp hs₂).2 with ⟨j, hEq⟩; cases hEq
              | inl _ => rcases (Finset.mem_filter.mp hs₁).2 with ⟨j, hEq⟩; cases hEq)
            (fun j _ => ⟨Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩, rfl⟩)
        rw [hL, hR]
      calc A.card = (A.image Subtype.val).card :=
            (Finset.card_image_of_injective A Subtype.val_injective).symm
        _ ≤ ((arcFinset H).filter fun e =>
              (inNeighbors H e.1 ∩ inNeighbors H e.2).Nonempty ∧
              inNeighbors H e.1 ∩ inNeighbors H e.2 ⊆ S).card :=
            Finset.card_le_card hA_sub
        _ ≤ 2 * S.card + Δ := hdefect S hSF
        _ = (A.biUnion nbr).card := by rw [hbi_eq, hslot_card]
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall
  let isExtra : {e : V × V // e ∈ Req} → Bool := fun e =>
    match φ e with
    | Sum.inl _ => false
    | Sum.inr _ => true
  let assign : {e : V × V // e ∈ Req} → V := fun e =>
    match φ e with
    | Sum.inl (x, _) => x.1
    | Sum.inr _ => (Finset.mem_filter.mp e.2).2.1.choose
  have hassign_in : ∀ e : {e : V × V // e ∈ Req}, assign e ∈ inNeighbors H e.1.1 ∩ inNeighbors H e.1.2 := by
    intro e
    have hm := (Finset.mem_filter.mp (hφ_mem e)).2
    dsimp only [assign]
    cases hφ : φ e with
    | inl p => rw [hφ] at hm; exact hm
    | inr j => exact (Finset.mem_filter.mp e.2).2.1.choose_spec
  have hassign_F : ∀ e : {e : V × V // e ∈ Req}, assign e ∈ F := fun e =>
    (Finset.mem_filter.mp e.2).2.2 (hassign_in e)
  let regSet : V → Finset {e : V × V // e ∈ Req} := fun x =>
    Finset.univ.filter fun e => assign e = x ∧ isExtra e = false
  let extSet : V → Finset {e : V × V // e ∈ Req} := fun x =>
    Finset.univ.filter fun e => assign e = x ∧ isExtra e = true
  have hreg_le2 : ∀ x ∈ F, (regSet x).card ≤ 2 := by
    intro x hxF
    have hsub : (regSet x).image φ ⊆
        (Finset.univ : Finset (Fin 2)).image fun j => (Sum.inl (⟨x, hxF⟩, j) : Slot) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
      obtain ⟨hax, hex⟩ := (Finset.mem_filter.mp he).2
      cases hφ : φ e with
      | inl p =>
        rcases p with ⟨y, j⟩
        dsimp only [assign] at hax; rw [hφ] at hax
        have hyx : y = ⟨x, hxF⟩ := Subtype.ext hax
        subst hyx
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      | inr j => dsimp only [isExtra] at hex; rw [hφ] at hex; simp at hex
    calc (regSet x).card
        = ((regSet x).image φ).card := (Finset.card_image_of_injOn fun _ _ _ _ h => hφ_inj h).symm
      _ ≤ ((Finset.univ : Finset (Fin 2)).image fun j => (Sum.inl (⟨x, hxF⟩, j) : Slot)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
      _ = 2 := by simp
  have hsum_ext_le : ∑ x ∈ F, (extSet x).card ≤ Δ := by
    let allExt : Finset {e : V × V // e ∈ Req} := Finset.univ.filter fun e => isExtra e = true
    have hfib : allExt.card = ∑ x ∈ F, (extSet x).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := assign) (t := F) (fun e _ => hassign_F e)]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ext e; simp [allExt, extSet, and_comm]
    rw [← hfib]
    have hsub : allExt.image φ ⊆ (Finset.univ : Finset (Fin Δ)).image Sum.inr := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
      have hex : isExtra e = true := (Finset.mem_filter.mp he).2
      cases hφ : φ e with
      | inl _ => dsimp only [isExtra] at hex; rw [hφ] at hex; simp at hex
      | inr j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    calc allExt.card = (allExt.image φ).card :=
          (Finset.card_image_of_injOn fun _ _ _ _ h => hφ_inj h).symm
      _ ≤ ((Finset.univ : Finset (Fin Δ)).image Sum.inr).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin Δ)).card := Finset.card_image_le
      _ = Δ := by simp
  have hex_keep : ∀ x ∈ F, ∃ K : Finset V,
      (∀ e : {e : V × V // e ∈ Req}, assign e = x → e.1.1 ∈ K ∧ e.1.2 ∈ K) ∧
      K ⊆ outNeighbors H x ∧
      5 ≤ K.card ∧
      K.card - 5 ≤ if (extSet x).card = 0 then 0 else 2 * (extSet x).card - 1 := by
    intro x hxF
    let fib : Finset {e : V × V // e ∈ Req} := regSet x ∪ extSet x
    let M : Finset V := fib.biUnion fun e => ({e.1.1, e.1.2} : Finset V)
    have hfib_assign : ∀ e ∈ fib, assign e = x := fun e he => by
      simp only [fib, regSet, extSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hfib_of_assign : ∀ e : {e : V × V // e ∈ Req}, assign e = x → e ∈ fib := fun e he => by
      simp only [fib, regSet, extSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases isExtra e
      · exact Or.inl ⟨he, rfl⟩
      · exact Or.inr ⟨he, rfl⟩
    have hM_sub : M ⊆ outNeighbors H x := by
      refine Finset.biUnion_subset.mpr fun e he => ?_
      have hx_in : x ∈ inNeighbors H e.1.1 ∩ inNeighbors H e.1.2 :=
        (hfib_assign e he) ▸ hassign_in e
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).1)
      · exact mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp (Finset.mem_inter.mp hx_in).2)
    have htot_x : fib.card = (regSet x).card + (extSet x).card := by
      have hdisj : Disjoint (regSet x) (extSet x) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        have a := (Finset.mem_filter.mp h1).2.2
        have b := (Finset.mem_filter.mp h2).2.2
        rw [a] at b; simp at b
      exact Finset.card_union_of_disjoint hdisj
    have hM_le : M.card ≤ 4 + 2 * (extSet x).card := by
      have hbi : M.card ≤ 2 * fib.card := by
        calc M.card
            ≤ ∑ e ∈ fib, ({e.1.1, e.1.2} : Finset V).card := Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ fib, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
          _ = 2 * fib.card := by simp [mul_comm]
      have hr2 := hreg_le2 x hxF
      omega
    have hk_le : max 5 M.card ≤ outDeg H x := by
      have h1 := hF6 x hxF
      have h2 : M.card ≤ outDeg H x := by rw [← card_outNeighbors]; exact Finset.card_le_card hM_sub
      omega
    obtain ⟨K, hMK, hKO, hKcard⟩ := exists_superset_card_of_outNeighbors hM_sub (le_max_right 5 M.card) hk_le
    refine ⟨K, fun e he =>
      ⟨hMK (Finset.mem_biUnion.mpr ⟨e, hfib_of_assign e he, Finset.mem_insert_self _ _⟩),
       hMK (Finset.mem_biUnion.mpr ⟨e, hfib_of_assign e he, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)⟩,
      hKO, by omega, ?_⟩
    rw [hKcard]
    split_ifs with h0
    · rw [h0] at hM_le; omega
    · omega
  let keep : V → Finset V := fun x => if hx : x ∈ F then (hex_keep x hx).choose else outNeighbors H x
  let H' : Digraph V :=
    { adj := fun u v => H.adj u v ∧ (u ∈ F → v ∈ keep u)
      loopless := fun v h => H.loopless v h.1 }
  have hout_F : ∀ x ∈ F, outNeighbors H' x = keep x := by
    intro x hxF
    have hspec := (hex_keep x hxF).choose_spec
    ext v; simp only [mem_outNeighbors_iff, H', keep, hxF, ↓reduceDIte]
    exact ⟨fun h => h.2 trivial, fun hv => ⟨mem_outNeighbors_iff.mp (hspec.2.1 hv), fun _ => hv⟩⟩
  refine ⟨H', fun _ _ h => h.1, fun u hu v => by simp [H', hu], fun x hxF => ?_, ?_, ?_⟩
  · rw [← card_outNeighbors, hout_F x hxF]
    simpa [keep, hxF] using (hex_keep x hxF).choose_spec.2.2.1
  · intro u v huv ⟨p₀, hp₀u, hp₀v⟩
    have hne_par : (inNeighbors H u ∩ inNeighbors H v).Nonempty :=
      ⟨p₀, Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hp₀u, mem_inNeighbors_iff.mpr hp₀v⟩⟩
    by_cases hreq : (u, v) ∈ Req
    · let p : V := assign ⟨(u, v), hreq⟩
      have hpF : p ∈ F := hassign_F ⟨(u, v), hreq⟩
      have hpin := hassign_in ⟨(u, v), hreq⟩
      have hspec := (hex_keep p hpF).choose_spec
      obtain ⟨hu_ch, hv_ch⟩ := hspec.1 ⟨(u, v), hreq⟩ rfl
      have huK : u ∈ keep p := by simp only [keep, hpF, ↓reduceDIte]; exact hu_ch
      have hvK : v ∈ keep p := by simp only [keep, hpF, ↓reduceDIte]; exact hv_ch
      exact ⟨p, ⟨mem_inNeighbors_iff.mp (Finset.mem_inter.mp hpin).1, fun _ => huK⟩,
        ⟨mem_inNeighbors_iff.mp (Finset.mem_inter.mp hpin).2, fun _ => hvK⟩⟩
    · have hex_notF : ∃ p ∈ inNeighbors H u ∩ inNeighbors H v, p ∉ F := by
        by_contra hall; push Not at hall
        exact hreq (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.1⟩, hne_par, hall⟩)
      obtain ⟨p, hpin, hpnotF⟩ := hex_notF
      exact ⟨p, ⟨mem_inNeighbors_iff.mp (Finset.mem_inter.mp hpin).1, fun h => (hpnotF h).elim⟩,
        ⟨mem_inNeighbors_iff.mp (Finset.mem_inter.mp hpin).2, fun h => (hpnotF h).elim⟩⟩
  · have hpt_cost : ∀ x ∈ F, outDeg H' x - 5 ≤
        if (extSet x).card = 0 then 0 else 2 * (extSet x).card - 1 := fun x hxF => by
      rw [← card_outNeighbors, hout_F x hxF]
      simpa [keep, hxF] using (hex_keep x hxF).choose_spec.2.2.2
    split_ifs with hΔ0
    · subst hΔ0
      have h0 : ∀ x ∈ F, (extSet x).card = 0 := fun x hxF => by
        have hle : (extSet x).card ≤ ∑ y ∈ F, (extSet y).card :=
          Finset.single_le_sum (f := fun y => (extSet y).card) (fun _ _ => Nat.zero_le _) hxF
        omega
      calc ∑ x ∈ F, (outDeg H' x - 5)
          ≤ ∑ _x ∈ F, 0 := Finset.sum_le_sum fun x hx => by
              have hpt := hpt_cost x hx; simp only [h0 x hx, ↓reduceIte] at hpt; exact hpt
        _ = 0 := by simp
    · by_cases hall0 : ∀ x ∈ F, (extSet x).card = 0
      · have hzero : ∑ x ∈ F, (outDeg H' x - 5) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hpt := hpt_cost x hx; simp only [hall0 x hx, ↓reduceIte] at hpt; omega
        omega
      · push Not at hall0
        obtain ⟨x₀, hx₀F, hx₀_pos⟩ := hall0
        rw [← Finset.add_sum_erase _ _ hx₀F]
        have hx₀_le : outDeg H' x₀ - 5 ≤ 2 * (extSet x₀).card - 1 := by
          have hpt := hpt_cost x₀ hx₀F
          simp only [hx₀_pos, ↓reduceIte] at hpt
          exact hpt
        have hrest_le : ∑ x ∈ F.erase x₀, (outDeg H' x - 5) ≤
            ∑ x ∈ F.erase x₀, (2 * (extSet x).card) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hpt := hpt_cost x (Finset.mem_erase.mp hx).2
          split_ifs at hpt <;> omega
        have hsum_all : (extSet x₀).card + ∑ x ∈ F.erase x₀, (extSet x).card =
            ∑ x ∈ F, (extSet x).card :=
          Finset.add_sum_erase F (fun x => (extSet x).card) hx₀F
        rw [← Finset.mul_sum] at hrest_le
        omega

/-- **Theorem 3(a) (Budgeted Hall Defect Criterion `2Δ ≤ |L|` for Triangle-Free Arc-Dominated Orientations):**
In any finite nonempty triangle-free arc-dominated orientation `H` with `δ⁺(H) ≥ 4`, low set
`L = {v | outDeg H v = 4}` (`1 ≤ L.card`), and `F₆ = {v | 6 ≤ outDeg H v}`, if the Hall defect `Δ`
satisfies `∀ S ⊆ F₆, |E₆(S)| ≤ 2 * |S| + Δ` and `2 * Δ ≤ |L|`, then `HasDisjointDirCycles H 3`. -/
theorem triangleFree_arcDominated_budgeted_hall_three_cycles
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : Digraph V} (hori : IsOriented H) (hdom : IsArcDominated H)
    (htf : IsTriangleFree H) (hdeg : ∀ v : V, 4 ≤ outDeg H v)
    {Δ : ℕ}
    (hdefect : ∀ S : Finset V, S ⊆ (Finset.univ.filter fun v : V => 6 ≤ outDeg H v) →
      ((arcFinset H).filter fun e => inNeighbors H e.1 ∩ inNeighbors H e.2 ⊆ S).card ≤
        2 * S.card + Δ)
    (hLpos : 1 ≤ (Finset.univ.filter fun v : V => outDeg H v = 4).card)
    (hbudget : 2 * Δ ≤ (Finset.univ.filter fun v : V => outDeg H v = 4).card) :
    HasDisjointDirCycles H 3 := by
  let L : Finset V := Finset.univ.filter fun v => outDeg H v = 4
  let F₅ : Finset V := Finset.univ.filter fun v => outDeg H v = 5
  let F₆ : Finset V := Finset.univ.filter fun v => 6 ≤ outDeg H v
  have hdefect' : ∀ S : Finset V, S ⊆ F₆ →
      ((arcFinset H).filter fun e =>
        (inNeighbors H e.1 ∩ inNeighbors H e.2).Nonempty ∧
        inNeighbors H e.1 ∩ inNeighbors H e.2 ⊆ S).card ≤ 2 * S.card + Δ := fun S hS =>
    (Finset.card_le_card fun e he => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩).trans (hdefect S hS)
  obtain ⟨H', hsub, hout_keep, hdeg5_F₆, hdom_pres, hcost⟩ :=
    budgeted_hall_pruning_on_subset (H := H) (F := F₆)
      (fun x hx => (Finset.mem_filter.mp hx).2) hdefect'
  have hori' : IsOriented H' := fun u v huv hvu => hori u v (hsub u v huv) (hsub v u hvu)
  have htf' : IsTriangleFree H' := fun a b c ⟨h1, h2, h3⟩ =>
    htf a b c ⟨hsub a b h1, hsub b c h2, hsub c a h3⟩
  have hdom' : IsArcDominated H' := fun u v huv => hdom_pres u v huv (hdom u v (hsub u v huv))
  have hout_eq_notF₆ : ∀ u : V, u ∉ F₆ → outDeg H' u = outDeg H u := fun u hu => by
    unfold outDeg; congr 1; ext v; simp [hout_keep u hu v]
  have hdeg1' : ∀ v : V, 1 ≤ outDeg H' v := fun v => by
    by_cases hv : v ∈ F₆
    · have := hdeg5_F₆ v hv; omega
    · rw [hout_eq_notF₆ v hv]; have := hdeg v; omega
  have hdisj_LF₅ : Disjoint L F₅ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hdisj_LF₆ : Disjoint (L ∪ F₅) F₆ := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hL | h5
    · have a := (Finset.mem_filter.mp hL).2; omega
    · have b := (Finset.mem_filter.mp h5).2; omega
  have huniv : (L ∪ F₅) ∪ F₆ = Finset.univ := by
    ext v; simp only [L, F₅, F₆, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hdeg v; omega
  have hcard_sum : L.card + F₅.card + F₆.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj_LF₅, ← Finset.card_union_of_disjoint hdisj_LF₆,
      huniv, Finset.card_univ]
  have hsum_L : ∑ v ∈ L, outDeg H' v = 4 * L.card := by
    calc ∑ v ∈ L, outDeg H' v
        = ∑ _v ∈ L, 4 := Finset.sum_congr rfl fun v hv => by
            have hv_not : v ∉ F₆ := Finset.disjoint_left.mp hdisj_LF₆ (Finset.mem_union_left _ hv)
            rw [hout_eq_notF₆ v hv_not, (Finset.mem_filter.mp hv).2]
      _ = 4 * L.card := by simp [mul_comm]
  have hsum_F₅ : ∑ v ∈ F₅, outDeg H' v = 5 * F₅.card := by
    calc ∑ v ∈ F₅, outDeg H' v
        = ∑ _v ∈ F₅, 5 := Finset.sum_congr rfl fun v hv => by
            have hv_not : v ∉ F₆ := Finset.disjoint_left.mp hdisj_LF₆ (Finset.mem_union_right _ hv)
            rw [hout_eq_notF₆ v hv_not, (Finset.mem_filter.mp hv).2]
      _ = 5 * F₅.card := by simp [mul_comm]
  have hsum_F₆ : ∑ x ∈ F₆, outDeg H' x = 5 * F₆.card + ∑ x ∈ F₆, (outDeg H' x - 5) := by
    calc ∑ x ∈ F₆, outDeg H' x
        = ∑ x ∈ F₆, (5 + (outDeg H' x - 5)) :=
            Finset.sum_congr rfl fun x hx => by have := hdeg5_F₆ x hx; omega
      _ = (∑ _x ∈ F₆, 5) + ∑ x ∈ F₆, (outDeg H' x - 5) := Finset.sum_add_distrib
      _ = 5 * F₆.card + ∑ x ∈ F₆, (outDeg H' x - 5) := by simp [mul_comm]
  have hsum_lt : ∑ v : V, outDeg H' v < 5 * Fintype.card V := by
    rw [← huniv, Finset.sum_union hdisj_LF₆, Finset.sum_union hdisj_LF₅,
      hsum_L, hsum_F₅, hsum_F₆]
    have hLpos' : 1 ≤ L.card := hLpos
    have hbudget' : 2 * Δ ≤ L.card := hbudget
    split_ifs at hcost <;> omega
  exact hasDisjointDirCycles_of_subdigraph hsub
    (three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card hori' hdom' htf' hdeg1' hsum_lt)

/-- **Theorem 3(c) (Bounded-Damage Transfer of Budgeted Hall Pruning):**
In any finite triangle-free bounded-damage orientation `(H, B, r)` with `¬ HasDisjointDirCycles H 3`,
applying Budgeted Hall pruning to `F₆* = {v ∈ univ \ B | 6 ≤ outDeg H v}` preserves all
bounded-damage axioms on `B` and yields
`|L| ≤ (if Δ = 0 then 0 else 2 * Δ - 1) + 2 * ∑ w ∈ B, |(univ \ B).filter (H.adj w ·)|`. -/
theorem bounded_damage_triangleFree_budgeted_hall_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : Digraph V} {B : Finset V} {r : V → ℕ}
    (hBD : IsBoundedDamage H B r) (htf : IsTriangleFree H)
    (hnu : ¬ HasDisjointDirCycles H 3)
    {Δ : ℕ}
    (hdefect : ∀ S : Finset V, S ⊆ ((Finset.univ \ B).filter fun v : V => 6 ≤ outDeg H v) →
      ((arcFinset H).filter fun e =>
        (inNeighbors H e.1 ∩ inNeighbors H e.2).Nonempty ∧
        inNeighbors H e.1 ∩ inNeighbors H e.2 ⊆ S).card ≤ 2 * S.card + Δ) :
    let U : Finset V := Finset.univ \ B
    let L : Finset V := Finset.univ.filter fun v : V => outDeg H v = 4
    L.card ≤ (if Δ = 0 then 0 else 2 * Δ - 1) + 2 * ∑ w ∈ B, (U.filter fun u => H.adj w u).card := by
  intro U L
  let F₆star : Finset V := U.filter fun v => 6 ≤ outDeg H v
  let F₅star : Finset V := U.filter fun v => outDeg H v = 5
  obtain ⟨H', hsub, hout_keep, hdeg5_F₆, hdom_pres, hcost⟩ :=
    budgeted_hall_pruning_on_subset (H := H) (F := F₆star)
      (fun x hx => (Finset.mem_filter.mp hx).2) hdefect
  have hori' : IsOriented H' := fun u v huv hvu => hBD.hori u v (hsub u v huv) (hsub v u hvu)
  have htf' : IsTriangleFree H' := fun a b c ⟨h1, h2, h3⟩ =>
    htf a b c ⟨hsub a b h1, hsub b c h2, hsub c a h3⟩
  have hnu' : ¬ HasDisjointDirCycles H' 3 := fun h3 => hnu (hasDisjointDirCycles_of_subdigraph hsub h3)
  have hout_eq_notF : ∀ u : V, u ∉ F₆star → outDeg H' u = outDeg H u := fun u hu => by
    unfold outDeg; congr 1; ext v; simp [hout_keep u hu v]
  have hdegU' : ∀ v : V, v ∉ B → 1 ≤ outDeg H' v := fun v _ => by
    by_cases hv : v ∈ F₆star
    · have := hdeg5_F₆ v hv; omega
    · rw [hout_eq_notF v hv]; have := hBD.hdeg v; omega
  have hdom_offB' : ∀ u v : V, H'.adj u v → (u ∉ B ∨ v ∉ B) → ∃ p : V, H'.adj p u ∧ H'.adj p v :=
    fun u v huv hor => hdom_pres u v huv (hBD.hdom_offB u v (hsub u v huv) hor)
  -- Every `y ∉ B` retains an induced in-cycle in `H'`.
  have hex_inCyc' : ∀ y : V, y ∉ B → ∃ c : List V, IsInducedDirCycle H' c ∧ ∀ x ∈ c, H'.adj x y := by
    intro y hyB
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdegU' y hyB)
    obtain ⟨p₀, hp₀y, _⟩ := hdom_offB' y w (Finset.mem_filter.mp hw).2 (Or.inl hyB)
    have : Nonempty {x : V // x ∈ inNeighbors H' y} := ⟨⟨p₀, mem_inNeighbors_iff.mpr hp₀y⟩⟩
    have hmin : ∀ x : {x : V // x ∈ inNeighbors H' y},
        ∃ p : {x : V // x ∈ inNeighbors H' y}, (H'.induce (inNeighbors H' y)).adj p x := by
      intro x
      obtain ⟨p, hpx, hpy⟩ := hdom_offB' x.1 y (mem_inNeighbors_iff.mp x.2) (Or.inr hyB)
      exact ⟨⟨p, mem_inNeighbors_iff.mpr hpy⟩, hpx⟩
    obtain ⟨c₀, hc₀⟩ := exists_dirCycle_of_minInDeg_pos (H'.induce (inNeighbors H' y)) hmin
    obtain ⟨hcD, hcIn⟩ := lift_dirCycle_from_induce hc₀
    obtain ⟨c, hc_ind, hc_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hcD
    exact ⟨c, hc_ind, fun x hx => mem_inNeighbors_iff.mp (hcIn x (hc_sub x hx))⟩
  let C' : V → List V := fun y => if hy : y ∉ B then (hex_inCyc' y hy).choose else []
  have hC'_ind : ∀ y : V, y ∉ B → IsInducedDirCycle H' (C' y) ∧ ∀ x ∈ C' y, H'.adj x y := fun y hy => by
    simpa [C', hy] using (hex_inCyc' y hy).choose_spec
  obtain ⟨hdc1, hdc2, hdc3, _⟩ :=
    bounded_damage_triangleFree_master_double_count hori' htf' hnu' hdegU' hdom_offB' C' hC'_ind
  -- `L ⊆ U` because every `v ∈ B` has `5 ≤ outDeg H v`.
  have hL_sub_U : L ⊆ U := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
      have h4 := (Finset.mem_filter.mp hv).2
      have h1 := (hBD.hr_pos v hvB).1
      have hpay := hBD.hpayback v hvB
      omega⟩
  have hdisj_LF₅ : Disjoint L F₅star := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hdisj_LF₆ : Disjoint (L ∪ F₅star) F₆star := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hL | h5
    · have a := (Finset.mem_filter.mp hL).2; omega
    · have b := (Finset.mem_filter.mp h5).2; omega
  have hU_eq : (L ∪ F₅star) ∪ F₆star = U := by
    ext v; simp only [L, F₅star, F₆star, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((h4 | ⟨hvU, _⟩) | ⟨hvU, _⟩)
      · exact hL_sub_U (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h4⟩)
      · exact hvU
      · exact hvU
    · intro hvU
      have h4 := hBD.hdeg v
      by_cases h4' : outDeg H v = 4
      · exact Or.inl (Or.inl h4')
      · by_cases h5' : outDeg H v = 5
        · exact Or.inl (Or.inr ⟨hvU, h5'⟩)
        · exact Or.inr ⟨hvU, by omega⟩
  have hcard_U : L.card + F₅star.card + F₆star.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj_LF₅, ← Finset.card_union_of_disjoint hdisj_LF₆, hU_eq]
  have hsum_U : ∑ z ∈ U, outDeg H' z + L.card = 5 * U.card + ∑ x ∈ F₆star, (outDeg H' x - 5) := by
    have hL : ∑ v ∈ L, outDeg H' v = 4 * L.card := by
      calc ∑ v ∈ L, outDeg H' v
          = ∑ _v ∈ L, 4 := Finset.sum_congr rfl fun v hv => by
              have hv_not : v ∉ F₆star := Finset.disjoint_left.mp hdisj_LF₆ (Finset.mem_union_left _ hv)
              rw [hout_eq_notF v hv_not, (Finset.mem_filter.mp hv).2]
        _ = 4 * L.card := by simp [mul_comm]
    have h5 : ∑ v ∈ F₅star, outDeg H' v = 5 * F₅star.card := by
      calc ∑ v ∈ F₅star, outDeg H' v
          = ∑ _v ∈ F₅star, 5 := Finset.sum_congr rfl fun v hv => by
              have hv_not : v ∉ F₆star := Finset.disjoint_left.mp hdisj_LF₆ (Finset.mem_union_right _ hv)
              rw [hout_eq_notF v hv_not, (Finset.mem_filter.mp hv).2]
        _ = 5 * F₅star.card := by simp [mul_comm]
    have h6 : ∑ x ∈ F₆star, outDeg H' x = 5 * F₆star.card + ∑ x ∈ F₆star, (outDeg H' x - 5) := by
      calc ∑ x ∈ F₆star, outDeg H' x
          = ∑ x ∈ F₆star, (5 + (outDeg H' x - 5)) :=
              Finset.sum_congr rfl fun x hx => by have := hdeg5_F₆ x hx; omega
        _ = (∑ _x ∈ F₆star, 5) + ∑ x ∈ F₆star, (outDeg H' x - 5) := Finset.sum_add_distrib
        _ = 5 * F₆star.card + ∑ x ∈ F₆star, (outDeg H' x - 5) := by simp [mul_comm]
    have hsum_all : ∑ z ∈ U, outDeg H' z =
        4 * L.card + 5 * F₅star.card + (5 * F₆star.card + ∑ x ∈ F₆star, (outDeg H' x - 5)) := by
      rw [← hU_eq, Finset.sum_union hdisj_LF₆, Finset.sum_union hdisj_LF₅, hL, h5, h6]
    omega
  have hB_eq : ∑ w ∈ B, (U.filter fun u => H'.adj w u).card =
      ∑ w ∈ B, (U.filter fun u => H.adj w u).card := by
    refine Finset.sum_congr rfl fun w hwB => ?_
    have hw_notF : w ∉ F₆star := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hwB
    congr 1; ext u; simp [hout_keep w hw_notF u]
  have hdc1' : 5 * U.card ≤ (∑ z ∈ U, outDeg H' z) + 2 * ∑ w ∈ B, (U.filter fun u => H.adj w u).card := by
    change 5 * U.card + _ ≤ (∑ z ∈ U, outDeg H' z) + _ + _ at hdc1
    change _ ≤ 2 * ∑ w ∈ B, (U.filter fun u => H'.adj w u).card at hdc3
    rw [hB_eq] at hdc3
    omega
  omega

end AbstractAssignment

/-! ### Explicit `30`-Vertex Non-Pruning Triangle-Free Control (`H_30`) -/

section ControlH30

/-- Exact computable adjacency for `H_30`: circulant `C_25[1, 2, 8, 10, 11, 19]` on `0..24` plus
`5` low vertices `25 + k` (`k ∈ 0..4`) receiving from `{0, 1, 3, 14} + 5k mod 25` and sending to
`{5, 8, 10, 11} + 5k mod 25`. -/
def h30AdjB (u v : ℕ) : Bool :=
  if u < 25 then
    if v < 25 then
      let d := (v + 25 - u) % 25
      d == 1 || d == 2 || d == 8 || d == 10 || d == 11 || d == 19
    else if v < 30 then
      let sh := 5 * (v - 25)
      let d := (u + 25 - sh) % 25
      d == 0 || d == 1 || d == 3 || d == 14
    else false
  else if u < 30 then
    if v < 25 then
      let sh := 5 * (u - 25)
      let d := (v + 25 - sh) % 25
      d == 5 || d == 8 || d == 10 || d == 11
    else false
  else false

/-- The explicit `30`-vertex triangle-free arc-dominated locked pruning control `H_30`. -/
def h30Digraph : Digraph (Fin 30) where
  adj u v := h30AdjB u.1 v.1 = true
  loopless := by decide

private instance (u v : Fin 30) : Decidable (h30Digraph.adj u v) :=
  inferInstanceAs (Decidable (h30AdjB u.1 v.1 = true))

/-- `ℤ/5ℤ` rotational automorphism of `H_30`: shifts core vertices by `+5 mod 25` and rotates
the `5` low vertices cyclically. -/
private def h30ShiftNat (u : ℕ) : ℕ :=
  if u < 25 then (u + 5) % 25 else 25 + (u - 25 + 1) % 5

private def h30ShiftInvNat (u : ℕ) : ℕ :=
  if u < 25 then (u + 20) % 25 else 25 + (u - 25 + 4) % 5

private def h30Shift : Fin 30 ≃ Fin 30 where
  toFun u := ⟨h30ShiftNat u.1, by
    dsimp only [h30ShiftNat]; split_ifs <;> omega⟩
  invFun u := ⟨h30ShiftInvNat u.1, by
    dsimp only [h30ShiftInvNat]; split_ifs <;> omega⟩
  left_inv := by decide
  right_inv := by decide

private def h30Reps : List ℕ := [0, 1, 2, 3, 4, 25]

private def h30OutList : ℕ → List ℕ
  | 0 => [1, 2, 8, 10, 11, 19, 25]
  | 1 => [2, 3, 9, 11, 12, 20, 25]
  | 2 => [3, 4, 10, 12, 13, 21]
  | 3 => [4, 5, 11, 13, 14, 22, 25]
  | 4 => [5, 6, 12, 14, 15, 23, 28]
  | 5 => [6, 7, 13, 15, 16, 24, 26]
  | 6 => [0, 7, 8, 14, 16, 17, 26]
  | 7 => [1, 8, 9, 15, 17, 18]
  | 8 => [2, 9, 10, 16, 18, 19, 26]
  | 9 => [3, 10, 11, 17, 19, 20, 29]
  | 10 => [4, 11, 12, 18, 20, 21, 27]
  | 11 => [5, 12, 13, 19, 21, 22, 27]
  | 12 => [6, 13, 14, 20, 22, 23]
  | 13 => [7, 14, 15, 21, 23, 24, 27]
  | 14 => [0, 8, 15, 16, 22, 24, 25]
  | 15 => [0, 1, 9, 16, 17, 23, 28]
  | 16 => [1, 2, 10, 17, 18, 24, 28]
  | 17 => [0, 2, 3, 11, 18, 19]
  | 18 => [1, 3, 4, 12, 19, 20, 28]
  | 19 => [2, 4, 5, 13, 20, 21, 26]
  | 20 => [3, 5, 6, 14, 21, 22, 29]
  | 21 => [4, 6, 7, 15, 22, 23, 29]
  | 22 => [5, 7, 8, 16, 23, 24]
  | 23 => [0, 6, 8, 9, 17, 24, 29]
  | 24 => [0, 1, 7, 9, 10, 18, 27]
  | 25 => [5, 8, 10, 11]
  | 26 => [10, 13, 15, 16]
  | 27 => [15, 18, 20, 21]
  | 28 => [0, 1, 20, 23]
  | 29 => [0, 3, 5, 6]
  | _ => []

private def h30InList : ℕ → List ℕ
  | 0 => [6, 14, 15, 17, 23, 24, 28, 29]
  | 1 => [0, 7, 15, 16, 18, 24, 28]
  | 2 => [0, 1, 8, 16, 17, 19]
  | 3 => [1, 2, 9, 17, 18, 20, 29]
  | 4 => [2, 3, 10, 18, 19, 21]
  | 5 => [3, 4, 11, 19, 20, 22, 25, 29]
  | 6 => [4, 5, 12, 20, 21, 23, 29]
  | 7 => [5, 6, 13, 21, 22, 24]
  | 8 => [0, 6, 7, 14, 22, 23, 25]
  | 9 => [1, 7, 8, 15, 23, 24]
  | 10 => [0, 2, 8, 9, 16, 24, 25, 26]
  | 11 => [0, 1, 3, 9, 10, 17, 25]
  | 12 => [1, 2, 4, 10, 11, 18]
  | 13 => [2, 3, 5, 11, 12, 19, 26]
  | 14 => [3, 4, 6, 12, 13, 20]
  | 15 => [4, 5, 7, 13, 14, 21, 26, 27]
  | 16 => [5, 6, 8, 14, 15, 22, 26]
  | 17 => [6, 7, 9, 15, 16, 23]
  | 18 => [7, 8, 10, 16, 17, 24, 27]
  | 19 => [0, 8, 9, 11, 17, 18]
  | 20 => [1, 9, 10, 12, 18, 19, 27, 28]
  | 21 => [2, 10, 11, 13, 19, 20, 27]
  | 22 => [3, 11, 12, 14, 20, 21]
  | 23 => [4, 12, 13, 15, 21, 22, 28]
  | 24 => [5, 13, 14, 16, 22, 23]
  | 25 => [0, 1, 3, 14]
  | 26 => [5, 6, 8, 19]
  | 27 => [10, 11, 13, 24]
  | 28 => [4, 15, 16, 18]
  | 29 => [9, 20, 21, 23]
  | _ => []

/-- Minimal witness cascades for all `38` orbit-representative arcs `(u, v)` (`u ∈ {0, 1, 2, 3, 4, 25}`)
of `H_30`: `(bad, tail)` where deleting `(u, v)` forces every arc in `tail` in order, dropping
`outDeg bad < 4`. -/
private def h30CascadeOf : ℕ → ℕ → (ℕ × List (ℕ × ℕ))
  | 0, 1 => (25, [(1, 25), (3, 25), (25, 5)])
  | 0, 2 => (2, [(8, 2), (16, 2), (1, 2), (2, 10), (17, 2), (2, 3), (2, 12)])
  | 0, 8 => (26, [(8, 19), (19, 26), (5, 26), (26, 13)])
  | 0, 10 => (25, [(25, 10)])
  | 0, 11 => (25, [(1, 11), (9, 11), (17, 11), (3, 11), (25, 11)])
  | 0, 19 => (26, [(8, 19), (19, 26), (5, 26), (26, 13)])
  | 0, 25 => (25, [(25, 10)])
  | 1, 2 => (12, [(2, 12), (10, 12), (18, 12), (1, 12), (4, 12), (12, 6), (12, 14), (12, 20)])
  | 1, 3 => (25, [(3, 25), (25, 5)])
  | 1, 9 => (27, [(9, 20), (10, 20), (27, 20)])
  | 1, 11 => (25, [(9, 11), (17, 11), (0, 11), (3, 11), (25, 11)])
  | 1, 12 => (12, [(2, 12), (10, 12), (11, 12), (18, 12), (12, 13), (12, 20), (12, 22)])
  | 1, 20 => (27, [(9, 20), (10, 20), (27, 20)])
  | 1, 25 => (25, [(3, 25), (25, 5)])
  | 2, 3 => (27, [(3, 13), (11, 13), (13, 27), (27, 15)])
  | 2, 4 => (4, [(10, 4), (18, 4), (3, 4), (4, 12), (4, 28), (19, 4), (4, 5), (4, 14)])
  | 2, 10 => (2, [(10, 4), (10, 12), (18, 4), (18, 12), (1, 12), (19, 4), (2, 4), (2, 12)])
  | 2, 12 => (12, [(10, 12), (18, 12), (1, 12), (4, 12), (12, 6), (12, 14), (12, 20)])
  | 2, 13 => (13, [(3, 13), (11, 13), (12, 13), (13, 27), (19, 13), (13, 14), (13, 21), (13, 23)])
  | 2, 21 => (27, [(10, 21), (11, 21), (19, 21), (13, 21), (27, 21)])
  | 3, 4 => (14, [(4, 14), (12, 14), (20, 14), (3, 14), (6, 14), (14, 0), (14, 8), (14, 16), (14, 22)])
  | 3, 5 => (25, [(25, 5)])
  | 3, 11 => (27, [(11, 13), (13, 27), (27, 15)])
  | 3, 13 => (27, [(11, 13), (13, 27), (27, 15)])
  | 3, 14 => (25, [(14, 25), (0, 25), (25, 8)])
  | 3, 22 => (22, [(11, 22), (12, 22), (20, 22), (14, 22), (21, 22), (22, 5), (22, 7), (22, 8)])
  | 3, 25 => (25, [(25, 5)])
  | 4, 5 => (26, [(5, 15), (26, 15)])
  | 4, 6 => (29, [(12, 6), (20, 6), (21, 6), (23, 6), (29, 6)])
  | 4, 12 => (12, [(12, 6), (12, 14), (12, 23)])
  | 4, 14 => (14, [(12, 14), (20, 14), (3, 14), (6, 14), (14, 0), (14, 8), (14, 16), (14, 22)])
  | 4, 15 => (26, [(5, 15), (26, 15)])
  | 4, 23 => (23, [(12, 23), (13, 23), (21, 23), (15, 23), (22, 23), (23, 6), (23, 29), (23, 8), (23, 9)])
  | 4, 28 => (28, [(15, 28), (28, 0)])
  | 25, 5 => (25, [])
  | 25, 8 => (25, [])
  | 25, 10 => (25, [])
  | 25, 11 => (25, [])
  | _, _ => (0, [])

private def h30StepExpand (nbr : ℕ → List ℕ) (s₁ s₂ : ℕ) (vis : List ℕ) : List ℕ :=
  (List.range 30).filter fun v =>
    v != s₁ && v != s₂ && (vis.contains v || vis.any fun u => (nbr u).contains v)

private def h30ReachAll4 (nbr : ℕ → List ℕ) (s₁ s₂ root : ℕ) : Bool :=
  let v1 := h30StepExpand nbr s₁ s₂ [root]
  let v2 := h30StepExpand nbr s₁ s₂ v1
  let v3 := h30StepExpand nbr s₁ s₂ v2
  let v4 := h30StepExpand nbr s₁ s₂ v3
  (List.range 30).all fun v => v == s₁ || v == s₂ || v4.contains v

private def h30CheckThreeStrongReps : Bool :=
  h30Reps.all fun s₁ =>
    (List.range 30).all fun s₂ =>
      let root := if s₁ != 0 && s₂ != 0 then 0 else if s₁ != 1 && s₂ != 1 then 1 else 2
      h30ReachAll4 h30OutList s₁ s₂ root && h30ReachAll4 h30InList s₁ s₂ root

private def h30CheckNoK33Reps : Bool :=
  h30Reps.all fun u₁ =>
    (List.range 30).all fun u₂ =>
      if u₂ == u₁ then true else
      let c12 := (h30OutList u₁).filter (h30AdjB u₂)
      if c12.length ≤ 2 then true else
      (List.range 30).all fun u₃ =>
        if u₃ == u₁ || u₃ == u₂ then true else
        (c12.filter (h30AdjB u₃)).length ≤ 2

private def h30CheckOriReps : Bool :=
  h30Reps.all fun u => (h30OutList u).all fun v => !(h30AdjB v u)

private def h30CheckTFReps : Bool :=
  h30Reps.all fun u => (h30OutList u).all fun v => (h30OutList v).all fun w => !(h30AdjB w u)

private def h30CheckDomReps : Bool :=
  h30Reps.all fun u => (h30OutList u).all fun v => (h30InList u).any fun p => h30AdjB p v

private def h30CheckListsEq : Bool :=
  (List.range 30).all fun u =>
    ((List.range 30).all fun v =>
      (h30OutList u).contains v == h30AdjB u v &&
      (h30InList u).contains v == h30AdjB v u) &&
    (h30OutList u).Nodup

private def h30CheckCascadeSteps : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | _, [] => true
  | seen, (a, b) :: rest =>
    a < 30 && b < 30 && h30AdjB a b &&
    ((h30InList a).all fun p => !(h30AdjB p b) || seen.contains (p, a) || seen.contains (p, b)) &&
    h30CheckCascadeSteps ((a, b) :: seen) rest

private def h30CheckAllCascadesReps : Bool :=
  h30Reps.all fun u =>
    (h30OutList u).all fun v =>
      let (bad, tail) := h30CascadeOf u v
      let allE := (u, v) :: tail
      bad < 30 && allE.Nodup &&
      h30CheckCascadeSteps [(u, v)] tail &&
      (h30OutList bad).length - (allE.filter fun e => e.1 == bad).length < 4

private theorem h30_shift_adj :
    ∀ u v : Fin 30, h30Digraph.adj (h30Shift u) (h30Shift v) ↔ h30Digraph.adj u v := by
  decide +kernel

private theorem h30_orbit_to_rep :
    ∀ u : Fin 30, ∃ k : Fin 5, ((h30Shift^[k.1] u).1 ∈ h30Reps) := by
  decide +kernel

private theorem h30_lists_ok : h30CheckListsEq = true := by decide +kernel
private theorem h30_ori_ok : h30CheckOriReps = true := by decide +kernel
private theorem h30_tf_ok : h30CheckTFReps = true := by decide +kernel
private theorem h30_dom_ok : h30CheckDomReps = true := by decide +kernel
private theorem h30_noK33_ok : h30CheckNoK33Reps = true := by decide +kernel
private theorem h30_threeStrong_ok : h30CheckThreeStrongReps = true := by decide +kernel
private theorem h30_cascades_ok : h30CheckAllCascadesReps = true := by decide +kernel

private lemma h30_shift_iter_adj (k : ℕ) (u v : Fin 30) :
    h30Digraph.adj (h30Shift^[k] u) (h30Shift^[k] v) ↔ h30Digraph.adj u v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h30_shift_adj, ih]

private lemma h30_outList_iff (u v : Fin 30) :
    (h30OutList u.1).contains v.1 = true ↔ h30Digraph.adj u v := by
  have h := h30_lists_ok
  simp only [h30CheckListsEq, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := ((h u.1 u.2).1 v.1 v.2).1
  change (h30OutList u.1).contains v.1 = true ↔ h30AdjB u.1 v.1 = true
  rw [h1]

private lemma h30_inList_iff (u v : Fin 30) :
    (h30InList u.1).contains v.1 = true ↔ h30Digraph.adj v u := by
  have h := h30_lists_ok
  simp only [h30CheckListsEq, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := ((h u.1 u.2).1 v.1 v.2).2
  change (h30InList u.1).contains v.1 = true ↔ h30AdjB v.1 u.1 = true
  rw [h1]

private lemma h30_outList_lt (u : Fin 30) : ∀ x ∈ h30OutList u.1, x < 30 := by
  revert u; decide +kernel

private lemma h30_inList_lt (u : Fin 30) : ∀ x ∈ h30InList u.1, x < 30 := by
  revert u; decide +kernel

private lemma h30_outDeg_eq_len (u : Fin 30) : outDeg h30Digraph u = (h30OutList u.1).length := by
  have hnd : (h30OutList u.1).Nodup := by
    have h := h30_lists_ok
    simp only [h30CheckListsEq, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
    exact decide_eq_true_eq.mp (h u.1 u.2).2
  rw [← List.toFinset_card_of_nodup hnd, ← card_outNeighbors]
  refine Finset.card_bij (fun v _ => v.1)
    (fun v hv => List.mem_toFinset.mpr (List.contains_iff_mem.mp ((h30_outList_iff u v).mpr (mem_outNeighbors_iff.mp hv))))
    (fun _ _ _ _ h => Fin.ext h)
    (fun x hx => by
      have hxm : x ∈ h30OutList u.1 := List.mem_toFinset.mp hx
      have hlt : x < 30 := h30_outList_lt u x hxm
      exact ⟨⟨x, hlt⟩, mem_outNeighbors_iff.mpr ((h30_outList_iff u ⟨x, hlt⟩).mp (List.contains_iff_mem.mpr hxm)), rfl⟩)

private lemma h30_expand_fwd (s₁ s₂ : Fin 30)
    (r : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))}) (vis : List ℕ)
    (hinv : ∀ x ∈ vis, ∃ hx : x < 30, ∃ hS : (⟨x, hx⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)),
      (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches r ⟨⟨x, hx⟩, hS⟩) :
    ∀ x ∈ h30StepExpand h30OutList s₁.1 s₂.1 vis,
      ∃ hx : x < 30, ∃ hS : (⟨x, hx⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)),
        (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches r ⟨⟨x, hx⟩, hS⟩ := by
  intro x hx
  obtain ⟨hx30, hcond⟩ := List.mem_filter.mp hx
  have hxlt : x < 30 := List.mem_range.mp hx30
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at hcond
  obtain ⟨⟨hne1, hne2⟩, hold | hstep⟩ := hcond
  · exact hinv x (List.contains_iff_mem.mp hold)
  · obtain ⟨u, hu_vis, huv⟩ := List.any_eq_true.mp hstep
    obtain ⟨hult, huS, hreach⟩ := hinv u hu_vis
    have hxS : (⟨x, hxlt⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hne1 (congrArg Fin.val h), fun h => hne2 (congrArg Fin.val h)⟩⟩
    exact ⟨hxlt, hxS, hreach.tail ((h30_outList_iff ⟨u, hult⟩ ⟨x, hxlt⟩).mp huv)⟩

private lemma h30_expand_rev (s₁ s₂ : Fin 30)
    (r : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))}) (vis : List ℕ)
    (hinv : ∀ x ∈ vis, ∃ hx : x < 30, ∃ hS : (⟨x, hx⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)),
      (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches ⟨⟨x, hx⟩, hS⟩ r) :
    ∀ x ∈ h30StepExpand h30InList s₁.1 s₂.1 vis,
      ∃ hx : x < 30, ∃ hS : (⟨x, hx⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)),
        (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches ⟨⟨x, hx⟩, hS⟩ r := by
  intro x hx
  obtain ⟨hx30, hcond⟩ := List.mem_filter.mp hx
  have hxlt : x < 30 := List.mem_range.mp hx30
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at hcond
  obtain ⟨⟨hne1, hne2⟩, hold | hstep⟩ := hcond
  · exact hinv x (List.contains_iff_mem.mp hold)
  · obtain ⟨u, hu_vis, hvu⟩ := List.any_eq_true.mp hstep
    obtain ⟨hult, huS, hreach⟩ := hinv u hu_vis
    have hxS : (⟨x, hxlt⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hne1 (congrArg Fin.val h), fun h => hne2 (congrArg Fin.val h)⟩⟩
    have hadj : (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).adj
        ⟨⟨x, hxlt⟩, hxS⟩ ⟨⟨u, hult⟩, huS⟩ := (h30_inList_iff ⟨u, hult⟩ ⟨x, hxlt⟩).mp hvu
    exact ⟨hxlt, hxS, Relation.ReflTransGen.head hadj hreach⟩

private lemma h30_reachAll4_fwd_sound (s₁ s₂ : Fin 30)
    (r : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))})
    (hchk : h30ReachAll4 h30OutList s₁.1 s₂.1 r.1.1 = true)
    (v : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))}) :
    (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches r v := by
  let v1 := h30StepExpand h30OutList s₁.1 s₂.1 [r.1.1]
  let v2 := h30StepExpand h30OutList s₁.1 s₂.1 v1
  let v3 := h30StepExpand h30OutList s₁.1 s₂.1 v2
  let v4 := h30StepExpand h30OutList s₁.1 s₂.1 v3
  have hinit : ∀ x ∈ [r.1.1], ∃ hx : x < 30, ∃ hS : (⟨x, hx⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)),
      (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches r ⟨⟨x, hx⟩, hS⟩ := by
    intro x hx; rcases List.mem_singleton.mp hx with rfl
    exact ⟨r.1.2, r.2, Relation.ReflTransGen.refl⟩
  have hf4 := h30_expand_fwd s₁ s₂ r v3 (h30_expand_fwd s₁ s₂ r v2
    (h30_expand_fwd s₁ s₂ r v1 (h30_expand_fwd s₁ s₂ r [r.1.1] hinit)))
  have hchk' : ((List.range 30).all fun x => x == s₁.1 || x == s₂.1 || v4.contains x) = true := hchk
  rw [List.all_eq_true] at hchk'
  have hv_ok := hchk' v.1.1 (List.mem_range.mpr v.1.2)
  simp only [Bool.or_eq_true, beq_iff_eq] at hv_ok
  have hv_ne : v.1.1 ≠ s₁.1 ∧ v.1.1 ≠ s₂.1 := by
    have h := (Finset.mem_sdiff.mp v.2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨fun he => h.1 (Fin.ext he), fun he => h.2 (Fin.ext he)⟩
  have hv_mem : v.1.1 ∈ v4 := List.contains_iff_mem.mp (hv_ok.resolve_left (by tauto))
  obtain ⟨_, _, hreach⟩ := hf4 v.1.1 hv_mem
  exact hreach

private lemma h30_reachAll4_rev_sound (s₁ s₂ : Fin 30)
    (r : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))})
    (hchk : h30ReachAll4 h30InList s₁.1 s₂.1 r.1.1 = true)
    (u : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))}) :
    (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches u r := by
  let v1 := h30StepExpand h30InList s₁.1 s₂.1 [r.1.1]
  let v2 := h30StepExpand h30InList s₁.1 s₂.1 v1
  let v3 := h30StepExpand h30InList s₁.1 s₂.1 v2
  let v4 := h30StepExpand h30InList s₁.1 s₂.1 v3
  have hinit : ∀ x ∈ [r.1.1], ∃ hx : x < 30, ∃ hS : (⟨x, hx⟩ : Fin 30) ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)),
      (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches ⟨⟨x, hx⟩, hS⟩ r := by
    intro x hx; rcases List.mem_singleton.mp hx with rfl
    exact ⟨r.1.2, r.2, Relation.ReflTransGen.refl⟩
  have hr4 := h30_expand_rev s₁ s₂ r v3 (h30_expand_rev s₁ s₂ r v2
    (h30_expand_rev s₁ s₂ r v1 (h30_expand_rev s₁ s₂ r [r.1.1] hinit)))
  have hchk' : ((List.range 30).all fun x => x == s₁.1 || x == s₂.1 || v4.contains x) = true := hchk
  rw [List.all_eq_true] at hchk'
  have hu_ok := hchk' u.1.1 (List.mem_range.mpr u.1.2)
  simp only [Bool.or_eq_true, beq_iff_eq] at hu_ok
  have hu_ne : u.1.1 ≠ s₁.1 ∧ u.1.1 ≠ s₂.1 := by
    have h := (Finset.mem_sdiff.mp u.2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨fun he => h.1 (Fin.ext he), fun he => h.2 (Fin.ext he)⟩
  have hu_mem : u.1.1 ∈ v4 := List.contains_iff_mem.mp (hu_ok.resolve_left (by tauto))
  obtain ⟨_, _, hreach⟩ := hr4 u.1.1 hu_mem
  exact hreach

private lemma h30_isOriented : IsOriented h30Digraph := by
  intro u v huv hvu
  obtain ⟨k, hk⟩ := h30_orbit_to_rep u
  have h1 := (h30_shift_iter_adj k.1 u v).mpr huv
  have h2 := (h30_shift_iter_adj k.1 v u).mpr hvu
  have hchk := h30_ori_ok
  simp only [h30CheckOriReps, List.all_eq_true, Bool.not_eq_true'] at hchk
  have hmem : (h30Shift^[k.1] v).1 ∈ h30OutList (h30Shift^[k.1] u).1 :=
    List.contains_iff_mem.mp ((h30_outList_iff _ _).mpr h1)
  have hfalse := hchk _ hk _ hmem
  change h30AdjB (h30Shift^[k.1] v).1 (h30Shift^[k.1] u).1 = true at h2
  rw [hfalse] at h2; cases h2

private lemma h30_isTriangleFree : IsTriangleFree h30Digraph := by
  intro a b c ⟨hab, hbc, hca⟩
  obtain ⟨k, hk⟩ := h30_orbit_to_rep a
  have h1 := (h30_shift_iter_adj k.1 a b).mpr hab
  have h2 := (h30_shift_iter_adj k.1 b c).mpr hbc
  have h3 := (h30_shift_iter_adj k.1 c a).mpr hca
  have hchk := h30_tf_ok
  simp only [h30CheckTFReps, List.all_eq_true, Bool.not_eq_true'] at hchk
  have hm1 : (h30Shift^[k.1] b).1 ∈ h30OutList (h30Shift^[k.1] a).1 :=
    List.contains_iff_mem.mp ((h30_outList_iff _ _).mpr h1)
  have hm2 : (h30Shift^[k.1] c).1 ∈ h30OutList (h30Shift^[k.1] b).1 :=
    List.contains_iff_mem.mp ((h30_outList_iff _ _).mpr h2)
  have hfalse := hchk _ hk _ hm1 _ hm2
  change h30AdjB (h30Shift^[k.1] c).1 (h30Shift^[k.1] a).1 = true at h3
  rw [hfalse] at h3; cases h3

private lemma h30_isArcDominated : IsArcDominated h30Digraph := by
  intro u v huv
  obtain ⟨k, hk⟩ := h30_orbit_to_rep u
  have h1 := (h30_shift_iter_adj k.1 u v).mpr huv
  have hchk := h30_dom_ok
  simp only [h30CheckDomReps, List.all_eq_true, List.any_eq_true] at hchk
  have hm : (h30Shift^[k.1] v).1 ∈ h30OutList (h30Shift^[k.1] u).1 :=
    List.contains_iff_mem.mp ((h30_outList_iff _ _).mpr h1)
  obtain ⟨p, hp_in, hpv⟩ := hchk _ hk _ hm
  have hplt : p < 30 := h30_inList_lt _ p hp_in
  let p' : Fin 30 := ⟨p, hplt⟩
  have hp'u : h30Digraph.adj p' (h30Shift^[k.1] u) :=
    (h30_inList_iff _ p').mp (List.contains_iff_mem.mpr hp_in)
  have hp'v : h30Digraph.adj p' (h30Shift^[k.1] v) := hpv
  let q : Fin 30 := h30Shift.symm^[k.1] p'
  have hq_shift : h30Shift^[k.1] q = p' := by
    dsimp only [q]
    have hcomp : ∀ n (x : Fin 30), h30Shift^[n] (h30Shift.symm^[n] x) = x := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, h30Shift.apply_symm_apply]
    exact hcomp k.1 p'
  exact ⟨q, (h30_shift_iter_adj k.1 q u).mp (hq_shift ▸ hp'u),
    (h30_shift_iter_adj k.1 q v).mp (hq_shift ▸ hp'v)⟩

private lemma h30_isKStrong_three : IsKStrong h30Digraph 3 := by
  have hpair_sc : ∀ s₁ s₂ : Fin 30,
      (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).IsStronglyConnected := by
    intro s₁ s₂
    obtain ⟨k, hk⟩ := h30_orbit_to_rep s₁
    let t₁ := h30Shift^[k.1] s₁
    let t₂ := h30Shift^[k.1] s₂
    have hchk := h30_threeStrong_ok
    simp only [h30CheckThreeStrongReps, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hchk
    obtain ⟨hfwd, hrev⟩ := hchk t₁.1 hk t₂.1 t₂.2
    let rootN : ℕ :=
      if (t₁.1 != 0) = true ∧ (t₂.1 != 0) = true then 0
      else if (t₁.1 != 1) = true ∧ (t₂.1 != 1) = true then 1 else 2
    have hroot_lt : rootN < 30 := by dsimp only [rootN]; split_ifs <;> omega
    have hroot_ne : (⟨rootN, hroot_lt⟩ : Fin 30) ≠ t₁ ∧ (⟨rootN, hroot_lt⟩ : Fin 30) ≠ t₂ := by
      dsimp only [rootN]
      split_ifs with h0 h1
      · simp only [bne_iff_ne] at h0
        exact ⟨fun h => h0.1 (congrArg Fin.val h).symm, fun h => h0.2 (congrArg Fin.val h).symm⟩
      · simp only [bne_iff_ne] at h1
        exact ⟨fun h => h1.1 (congrArg Fin.val h).symm, fun h => h1.2 (congrArg Fin.val h).symm⟩
      · simp only [bne_iff_ne, not_and_or, not_not] at h0 h1
        have ht12 : (t₁.1 = 0 ∧ t₂.1 = 1) ∨ (t₁.1 = 1 ∧ t₂.1 = 0) ∨ (t₁.1 = 0 ∧ t₁.1 = 1) ∨ (t₂.1 = 0 ∧ t₂.1 = 1) := by
          rcases h0 with h | h <;> rcases h1 with h' | h' <;> omega
        constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp only at this <;> omega
    let rootV : {x : Fin 30 // x ∈ Finset.univ \ ({t₁, t₂} : Finset (Fin 30))} :=
      ⟨⟨rootN, hroot_lt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hroot_ne.1, hroot_ne.2]⟩⟩
    have hsc_t : (h30Digraph.induce (Finset.univ \ ({t₁, t₂} : Finset (Fin 30)))).IsStronglyConnected :=
      fun u v => (h30_reachAll4_rev_sound t₁ t₂ rootV hrev u).trans
        (h30_reachAll4_fwd_sound t₁ t₂ rootV hfwd v)
    have hshift_inj : Function.Injective (fun x : Fin 30 => h30Shift^[k.1] x) :=
      h30Shift.injective.iterate k.1
    intro u v
    have hu' : h30Shift^[k.1] u.1 ∈ Finset.univ \ ({t₁, t₂} : Finset (Fin 30)) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp u.2).2 ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, t₁, t₂] at hm ⊢
      rcases hm with h | h
      · exact Or.inl (hshift_inj h)
      · exact Or.inr (hshift_inj h)
    have hv' : h30Shift^[k.1] v.1 ∈ Finset.univ \ ({t₁, t₂} : Finset (Fin 30)) := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp v.2).2 ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, t₁, t₂] at hm ⊢
      rcases hm with h | h
      · exact Or.inl (hshift_inj h)
      · exact Or.inr (hshift_inj h)
    have hreach' := hsc_t ⟨h30Shift^[k.1] u.1, hu'⟩ ⟨h30Shift^[k.1] v.1, hv'⟩
    have hpull : ∀ (a b : {x : Fin 30 // x ∈ Finset.univ \ ({t₁, t₂} : Finset (Fin 30))}),
        (h30Digraph.induce (Finset.univ \ ({t₁, t₂} : Finset (Fin 30)))).Reaches a b →
        ∀ (a₀ b₀ : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))}),
          h30Shift^[k.1] a₀.1 = a.1 → h30Shift^[k.1] b₀.1 = b.1 →
          (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches a₀ b₀ := by
      intro a b hr
      induction hr with
      | refl =>
        intro a₀ b₀ ha hb
        have heq : a₀ = b₀ := Subtype.ext (hshift_inj (ha.trans hb.symm))
        rw [heq]; exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        intro a₀ b₀ ha hb
        let x₀_val : Fin 30 := h30Shift.symm^[k.1] x.1
        have hx₀_eq : h30Shift^[k.1] x₀_val = x.1 := by
          dsimp only [x₀_val]
          have hcomp : ∀ n (z : Fin 30), h30Shift^[n] (h30Shift.symm^[n] z) = z := by
            intro n; induction n with
            | zero => intro _; rfl
            | succ n ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, h30Shift.apply_symm_apply]
          exact hcomp k.1 x.1
        have hx₀_S : x₀_val ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)) := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp x.2).2 ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, t₁, t₂] at hm ⊢
          rcases hm with h | h
          · exact Or.inl (hx₀_eq.symm.trans (congrArg _ h))
          · exact Or.inr (hx₀_eq.symm.trans (congrArg _ h))
        exact (ih a₀ ⟨x₀_val, hx₀_S⟩ ha hx₀_eq).tail
          ((h30_shift_iter_adj k.1 x₀_val b₀.1).mp (hx₀_eq.symm ▸ hb.symm ▸ hxy))
    exact hpull _ _ hreach' u v rfl rfl
  rw [isKStrong_iff_no_small_cut]
  refine ⟨by decide, fun S A B hS3 hAne hBne hAB hSA hSB huniv => ?_⟩
  obtain ⟨a₀, ha₀A⟩ := hAne
  obtain ⟨b₀, hb₀B⟩ := hBne
  have hex_pair : ∃ s₁ s₂ : Fin 30, S ⊆ {s₁, s₂} ∧ b₀ ∉ ({s₁, s₂} : Finset (Fin 30)) ∧
      a₀ ∉ ({s₁, s₂} : Finset (Fin 30)) := by
    by_cases hS0 : S.card = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0; subst hSe
      have hne_z : (Finset.univ \ ({b₀, a₀} : Finset (Fin 30))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_two (a := b₀) (b := a₀); omega
      obtain ⟨z, hz⟩ := hne_z
      have hnot := (Finset.mem_sdiff.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨z, z, Finset.empty_subset _, by simp [Ne.symm hnot.1], by simp [Ne.symm hnot.2]⟩
    · by_cases hS1 : S.card = 1
      · obtain ⟨s₁, hSe⟩ := Finset.card_eq_one.mp hS1
        have hs₁ : s₁ ∈ S := hSe ▸ Finset.mem_singleton_self s₁
        have hb1 : b₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hSB (h ▸ hs₁) hb₀B
        have ha1 : a₀ ≠ s₁ := fun h => Finset.disjoint_left.mp hSA (h ▸ hs₁) ha₀A
        exact ⟨s₁, s₁, by rw [hSe]; simp, by simp [hb1], by simp [ha1]⟩
      · obtain ⟨s₁, s₂, _, hSe⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
        exact ⟨s₁, s₂, hSe.le,
          fun h => Finset.disjoint_left.mp hSB (hSe.symm ▸ h) hb₀B,
          fun h => Finset.disjoint_left.mp hSA (hSe.symm ▸ h) ha₀A⟩
  obtain ⟨s₁, s₂, hSsub, hb_not, ha_not⟩ := hex_pair
  have hbM : b₀ ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb_not⟩
  have haM : a₀ ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30)) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha_not⟩
  have hreach := hpair_sc s₁ s₂ ⟨b₀, hbM⟩ ⟨a₀, haM⟩
  have hcross : ∀ y : {x : Fin 30 // x ∈ Finset.univ \ ({s₁, s₂} : Finset (Fin 30))},
      (h30Digraph.induce (Finset.univ \ ({s₁, s₂} : Finset (Fin 30)))).Reaches ⟨b₀, hbM⟩ y →
      y.1 ∈ A → ∃ b ∈ B, ∃ a ∈ A, h30Digraph.adj b a := by
    intro y hr
    induction hr with
    | refl => intro hA; exact (Finset.disjoint_left.mp hAB hA hb₀B).elim
    | @tail u v _ huv ih =>
      intro hvA
      have hu_notS : u.1 ∉ S := fun h => (Finset.mem_sdiff.mp u.2).2 (hSsub h)
      have hall : u.1 ∈ S ∪ A ∪ B := by rw [huniv]; exact Finset.mem_univ u.1
      simp only [Finset.mem_union] at hall
      rcases hall with (huS | huA) | huB
      · exact (hu_notS huS).elim
      · exact ih huA
      · exact ⟨u.1, huB, v.1, hvA, huv⟩
  exact hcross ⟨a₀, haM⟩ hreach ha₀A

private lemma h30_no_K33 : ¬ HasDirBiclique h30Digraph 3 3 := by
  rintro ⟨U, W, _, hU3, hW3, hUW⟩
  obtain ⟨u₁, u₂, u₃, h12, h13, h23, hUeq⟩ := Finset.card_eq_three.mp hU3
  obtain ⟨k, hk⟩ := h30_orbit_to_rep u₁
  have hshift_inj : Function.Injective (fun x : Fin 30 => h30Shift^[k.1] x) :=
    h30Shift.injective.iterate k.1
  let v₁ := h30Shift^[k.1] u₁
  let v₂ := h30Shift^[k.1] u₂
  let v₃ := h30Shift^[k.1] u₃
  have hv12 : v₂.1 ≠ v₁.1 := fun h => h12 (hshift_inj (Fin.ext h)).symm
  have hv13 : v₃.1 ≠ v₁.1 := fun h => h13 (hshift_inj (Fin.ext h)).symm
  have hv23 : v₃.1 ≠ v₂.1 := fun h => h23 (hshift_inj (Fin.ext h)).symm
  have hchk := h30_noK33_ok
  simp only [h30CheckNoK33Reps, List.all_eq_true, List.mem_range] at hchk
  have hc1 := hchk v₁.1 hk v₂.1 v₂.2
  simp only [beq_false_of_ne hv12, Bool.false_eq_true, ↓reduceIte] at hc1
  have hsub12 : (W.image fun w => (h30Shift^[k.1] w).1) ⊆
      ((h30OutList v₁.1).filter (h30AdjB v₂.1)).toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hwW, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.contains_iff_mem.mp ((h30_outList_iff v₁ _).mpr
      ((h30_shift_iter_adj k.1 u₁ w).mpr (hUW u₁ (by rw [hUeq]; simp) w hwW))), ?_⟩
    exact (h30_shift_iter_adj k.1 u₂ w).mpr (hUW u₂ (by rw [hUeq]; simp) w hwW)
  have hcard_img : (W.image fun w => (h30Shift^[k.1] w).1).card = 3 := by
    rw [Finset.card_image_of_injective W (fun a b h => hshift_inj (Fin.ext h)), hW3]
  have h12_ge3 : 3 ≤ ((h30OutList v₁.1).filter (h30AdjB v₂.1)).length := by
    have h1 := Finset.card_le_card hsub12
    have h2 := List.toFinset_card_le ((h30OutList v₁.1).filter (h30AdjB v₂.1))
    omega
  have hnot_le2 : ¬ (((h30OutList v₁.1).filter (h30AdjB v₂.1)).length ≤ 2) := by omega
  simp only [hnot_le2, ↓reduceIte, List.all_eq_true, List.mem_range] at hc1
  have hc2 := hc1 v₃.1 v₃.2
  simp only [beq_false_of_ne hv13, beq_false_of_ne hv23, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, decide_eq_true_eq] at hc2
  have hsub123 : (W.image fun w => (h30Shift^[k.1] w).1) ⊆
      (((h30OutList v₁.1).filter (h30AdjB v₂.1)).filter (h30AdjB v₃.1)).toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨w, hwW, rfl⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_toFinset.mp (hsub12 (Finset.mem_image.mpr ⟨w, hwW, rfl⟩)),
      (h30_shift_iter_adj k.1 u₃ w).mpr (hUW u₃ (by rw [hUeq]; simp) w hwW)⟩
  have h1 := Finset.card_le_card hsub123
  have h2 := List.toFinset_card_le (((h30OutList v₁.1).filter (h30AdjB v₂.1)).filter (h30AdjB v₃.1))
  omega

private lemma h30_outDeg_ge_four : ∀ v : Fin 30, 4 ≤ outDeg h30Digraph v := fun v => by
  rw [h30_outDeg_eq_len v]; fin_cases v <;> decide

private lemma h30_low_card_five :
    (Finset.univ.filter fun v : Fin 30 => outDeg h30Digraph v = 4).card = 5 := by
  have heq : (Finset.univ.filter fun v : Fin 30 => outDeg h30Digraph v = 4) =
      Finset.univ.filter fun v : Fin 30 => (h30OutList v.1).length = 4 := by
    ext v; simp [h30_outDeg_eq_len v]
  rw [heq]; decide

private lemma h30_sum_outDeg_eq_190 : ∑ v : Fin 30, outDeg h30Digraph v = 190 := by
  have heq : ∑ v : Fin 30, outDeg h30Digraph v = ∑ v : Fin 30, (h30OutList v.1).length :=
    Finset.sum_congr rfl fun v _ => h30_outDeg_eq_len v
  rw [heq]; decide

private lemma h30_cascade_steps_sound (L : Finset (Fin 30 × Fin 30))
    (hdomL : IsArcDominated (prunedDigraph h30Digraph L)) :
    ∀ (rest seen : List (ℕ × ℕ)),
      (∀ e ∈ seen, ∃ ha : e.1 < 30, ∃ hb : e.2 < 30, (⟨e.1, ha⟩, ⟨e.2, hb⟩) ∈ L) →
      h30CheckCascadeSteps seen rest = true →
      ∀ e ∈ rest, ∃ ha : e.1 < 30, ∃ hb : e.2 < 30, (⟨e.1, ha⟩, ⟨e.2, hb⟩) ∈ L := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ he; cases he
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    intro seen hseen hst e he
    simp only [h30CheckCascadeSteps, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hst
    obtain ⟨⟨⟨⟨ha30, hb30⟩, hab⟩, hpar⟩, htl⟩ := hst
    have habL : (⟨a, ha30⟩, ⟨b, hb30⟩) ∈ L := by
      by_contra hab_notL
      obtain ⟨p, ⟨hpa, hpa_notL⟩, ⟨hpb, hpb_notL⟩⟩ := hdomL ⟨a, ha30⟩ ⟨b, hb30⟩ ⟨hab, hab_notL⟩
      have hpa' : p.1 ∈ h30InList a :=
        List.contains_iff_mem.mp ((h30_inList_iff ⟨a, ha30⟩ p).mpr hpa)
      have hpb' : h30AdjB p.1 b = true := hpb
      rcases hpar p.1 hpa' with (hf | h1) | h2
      · rw [hf] at hpb'; cases hpb'
      · obtain ⟨_, _, hm⟩ := hseen (p.1, a) (List.contains_iff_mem.mp h1)
        exact hpa_notL hm
      · obtain ⟨_, _, hm⟩ := hseen (p.1, b) (List.contains_iff_mem.mp h2)
        exact hpb_notL hm
    rcases List.mem_cons.mp he with rfl | hetl
    · exact ⟨ha30, hb30, habL⟩
    · exact ih ((a, b) :: seen) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨ha30, hb30, habL⟩
        · exact hseen x hx') htl e hetl

private lemma h30_cascade_steps_adj :
    ∀ (rest seen : List (ℕ × ℕ)), h30CheckCascadeSteps seen rest = true →
      ∀ x ∈ rest, h30AdjB x.1 x.2 = true := by
  intro rest
  induction rest with
  | nil => intro _ _ _ hx; cases hx
  | cons p r ih =>
    rcases p with ⟨x1, x2⟩
    intro seen hs x hx
    simp only [h30CheckCascadeSteps, Bool.and_eq_true] at hs
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact hs.1.1.2
    · exact ih _ hs.2 x hxr

private lemma h30_closed_drop_rep (L : Finset (Fin 30 × Fin 30)) (hcl : IsDeletionClosed h30Digraph L)
    (u v : Fin 30) (huRep : u.1 ∈ h30Reps) (huv : h30Digraph.adj u v) (huvL : (u, v) ∈ L) :
    ∃ z : Fin 30, outDeg (prunedDigraph h30Digraph L) z < 4 := by
  have hdomL : IsArcDominated (prunedDigraph h30Digraph L) :=
    (isArcDominated_prunedDigraph_iff_isDeletionClosed h30Digraph L).mpr hcl
  have hchk := h30_cascades_ok
  simp only [h30CheckAllCascadesReps, List.all_eq_true, Bool.and_eq_true] at hchk
  have hv_out : v.1 ∈ h30OutList u.1 := List.contains_iff_mem.mp ((h30_outList_iff u v).mpr huv)
  have hspec := hchk u.1 huRep v.1 hv_out
  generalize hcas : h30CascadeOf u.1 v.1 = pair at hspec
  rcases pair with ⟨bad, tail⟩
  simp only [decide_eq_true_eq] at hspec
  obtain ⟨⟨⟨hbad30, hnd⟩, hsteps⟩, hdrop⟩ := hspec
  have hallL : ∀ e ∈ (u.1, v.1) :: tail,
      ∃ ha : e.1 < 30, ∃ hb : e.2 < 30, (⟨e.1, ha⟩, ⟨e.2, hb⟩) ∈ L := fun e he => by
    rcases List.mem_cons.mp he with rfl | htl
    · exact ⟨u.2, v.2, huvL⟩
    · exact h30_cascade_steps_sound L hdomL tail [(u.1, v.1)] (fun x hx => by
        rcases List.mem_singleton.mp hx with rfl; exact ⟨u.2, v.2, huvL⟩) hsteps e htl
  let badF : Fin 30 := ⟨bad, hbad30⟩
  let delBad : Finset (Fin 30) :=
    (((u.1, v.1) :: tail).filter fun e => e.1 == bad).toFinset.biUnion fun e =>
      if h : e.2 < 30 then {⟨e.2, h⟩} else ∅
  have hdel_card : delBad.card = (((u.1, v.1) :: tail).filter fun e => e.1 == bad).length := by
    have hnd_f : (((u.1, v.1) :: tail).filter fun e => e.1 == bad).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine (Finset.card_bij (fun e he =>
        let hlt := (hallL e (List.mem_filter.mp (List.mem_toFinset.mp he)).1).2.choose
        (⟨e.2, hlt⟩ : Fin 30))
      (fun e he => by
        have hlt := (hallL e (List.mem_filter.mp (List.mem_toFinset.mp he)).1).2.choose
        exact Finset.mem_biUnion.mpr ⟨e, he, by simp [hlt]⟩)
      (fun e₁ he₁ e₂ he₂ h => by
        have hb1 : e₁.1 = bad := beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp he₁)).2
        have hb2 : e₂.1 = bad := beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp he₂)).2
        exact Prod.ext (hb1.trans hb2.symm) (congrArg Fin.val h))
      (fun w hw => by
        rcases Finset.mem_biUnion.mp hw with ⟨e, he, hw'⟩
        have hlt := (hallL e (List.mem_filter.mp (List.mem_toFinset.mp he)).1).2.choose
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton] at hw'
        exact ⟨e, he, hw'.symm⟩)).symm
  have hdel_sub : delBad ⊆ outNeighbors h30Digraph badF := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨e, he, hwe⟩
    have he_mem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have h1 : e.1 = bad := beq_iff_eq.mp he_mem.2
    obtain ⟨ha, hb, _⟩ := hallL e he_mem.1
    simp only [hb, ↓reduceDIte, Finset.mem_singleton] at hwe
    subst hwe
    have hadj_e : h30Digraph.adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ := by
      rcases List.mem_cons.mp he_mem.1 with rfl | htl
      · exact huv
      · exact h30_cascade_steps_adj tail [(u.1, v.1)] hsteps e htl
    exact mem_outNeighbors_iff.mpr (by
      have hbad_eq : badF = ⟨e.1, ha⟩ := Fin.ext h1.symm
      rw [hbad_eq]; exact hadj_e)
  have hdisj_pruned : Disjoint (outNeighbors (prunedDigraph h30Digraph L) badF) delBad := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rcases Finset.mem_biUnion.mp hw2 with ⟨e, he, hwe⟩
    have he_mem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have h1 : e.1 = bad := beq_iff_eq.mp he_mem.2
    obtain ⟨ha, hb, heL⟩ := hallL e he_mem.1
    simp only [hb, ↓reduceDIte, Finset.mem_singleton] at hwe
    subst hwe
    have hnotL := (mem_outNeighbors_iff.mp hw1).2
    have hbad_eq : badF = ⟨e.1, ha⟩ := Fin.ext h1.symm
    exact hnotL (hbad_eq.symm ▸ heL)
  have hun_sub : outNeighbors (prunedDigraph h30Digraph L) badF ∪ delBad ⊆
      outNeighbors h30Digraph badF :=
    Finset.union_subset (fun w hw => mem_outNeighbors_iff.mpr (mem_outNeighbors_iff.mp hw).1) hdel_sub
  have hle := Finset.card_le_card hun_sub
  rw [Finset.card_union_of_disjoint hdisj_pruned, card_outNeighbors, card_outNeighbors,
    h30_outDeg_eq_len badF, hdel_card] at hle
  have hbad_val : badF.1 = bad := rfl
  rw [hbad_val] at hle
  exact ⟨badF, by omega⟩

private lemma h30_closed_drop_all (L : Finset (Fin 30 × Fin 30)) (hcl : IsDeletionClosed h30Digraph L)
    (u v : Fin 30) (huv : h30Digraph.adj u v) (huvL : (u, v) ∈ L) :
    ∃ z : Fin 30, outDeg (prunedDigraph h30Digraph L) z < 4 := by
  obtain ⟨k, hk⟩ := h30_orbit_to_rep u
  let σ : Fin 30 ≃ Fin 30 :=
    { toFun := fun x => h30Shift^[k.1] x
      invFun := fun x => h30Shift.symm^[k.1] x
      left_inv := fun x => by
        have hcomp : ∀ n (z : Fin 30), h30Shift.symm^[n] (h30Shift^[n] z) = z := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, h30Shift.symm_apply_apply]
        exact hcomp k.1 x
      right_inv := fun x => by
        have hcomp : ∀ n (z : Fin 30), h30Shift^[n] (h30Shift.symm^[n] z) = z := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, h30Shift.apply_symm_apply]
        exact hcomp k.1 x }
  have hσ_adj : ∀ a b : Fin 30, h30Digraph.adj (σ a) (σ b) ↔ h30Digraph.adj a b :=
    h30_shift_iter_adj k.1
  let L' : Finset (Fin 30 × Fin 30) := L.image fun e => (σ e.1, σ e.2)
  have hL'_mem : ∀ a b : Fin 30, (σ a, σ b) ∈ L' ↔ (a, b) ∈ L := fun a b => by
    simp only [L', Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨e, heL, h1, h2⟩ => by
      have ha : e.1 = a := σ.injective h1
      have hb : e.2 = b := σ.injective h2
      have he_eq : e = (a, b) := Prod.ext ha hb
      exact he_eq ▸ heL, fun h => ⟨(a, b), h, rfl, rfl⟩⟩
  have hL'_cl : IsDeletionClosed h30Digraph L' := by
    rw [← isArcDominated_prunedDigraph_iff_isDeletionClosed] at hcl ⊢
    intro a b ⟨hab, hab_notL'⟩
    have hab0 : h30Digraph.adj (σ.symm a) (σ.symm b) := (hσ_adj _ _).mp (by simpa using hab)
    have hab0_notL : (σ.symm a, σ.symm b) ∉ L := fun h =>
      hab_notL' (by simpa using (hL'_mem (σ.symm a) (σ.symm b)).mpr h)
    obtain ⟨p, ⟨hpa, hpa_notL⟩, ⟨hpb, hpb_notL⟩⟩ := hcl (σ.symm a) (σ.symm b) ⟨hab0, hab0_notL⟩
    refine ⟨σ p, ⟨by simpa using (hσ_adj p (σ.symm a)).mpr hpa, fun h => hpa_notL ?_⟩,
      ⟨by simpa using (hσ_adj p (σ.symm b)).mpr hpb, fun h => hpb_notL ?_⟩⟩
    · exact (hL'_mem p (σ.symm a)).mp (by simpa using h)
    · exact (hL'_mem p (σ.symm b)).mp (by simpa using h)
  obtain ⟨z', hz'⟩ := h30_closed_drop_rep L' hL'_cl (σ u) (σ v) hk ((hσ_adj u v).mpr huv)
    ((hL'_mem u v).mpr huvL)
  refine ⟨σ.symm z', ?_⟩
  have hdeg_eq : outDeg (prunedDigraph h30Digraph L) (σ.symm z') =
      outDeg (prunedDigraph h30Digraph L') z' := by
    rw [← card_outNeighbors, ← card_outNeighbors]
    refine Finset.card_bij (fun w _ => σ w)
      (fun w hw => by
        obtain ⟨h1, h2⟩ := mem_outNeighbors_iff.mp hw
        exact mem_outNeighbors_iff.mpr ⟨by simpa using (hσ_adj (σ.symm z') w).mpr h1,
          fun hm => h2 ((hL'_mem (σ.symm z') w).mp (by simpa using hm))⟩)
      (fun _ _ _ _ h => σ.injective h)
      (fun w hw => by
        obtain ⟨h1, h2⟩ := mem_outNeighbors_iff.mp hw
        refine ⟨σ.symm w, mem_outNeighbors_iff.mpr ⟨(hσ_adj _ _).mp (by simpa using h1),
          fun hm => h2 (by simpa using (hL'_mem (σ.symm z') (σ.symm w)).mpr hm)⟩, by simp⟩)
  omega

private lemma h30_no_pruning :
    ¬ ∃ D' : Digraph (Fin 30),
      (∀ u v : Fin 30, D'.adj u v → h30Digraph.adj u v) ∧
      IsArcDominated D' ∧ (∀ v : Fin 30, 4 ≤ outDeg D' v) ∧
      ∑ v : Fin 30, outDeg D' v < 5 * 30 := by
  rintro ⟨D', hsub, hdom', hdeg4', hsum_lt⟩
  have hex_miss : ∃ u v : Fin 30, h30Digraph.adj u v ∧ ¬ D'.adj u v := by
    by_contra hall; push Not at hall
    have heq_deg : ∀ v : Fin 30, outDeg D' v = outDeg h30Digraph v := fun v => by
      rw [← card_outNeighbors, ← card_outNeighbors]
      congr 1; ext w; simp only [mem_outNeighbors_iff]; exact ⟨hsub v w, hall v w⟩
    have hsum_eq : ∑ v : Fin 30, outDeg D' v = 190 := by
      rw [Finset.sum_congr rfl fun v _ => heq_deg v, h30_sum_outDeg_eq_190]
    omega
  obtain ⟨u, v, huv, huv_not⟩ := hex_miss
  let L : Finset (Fin 30 × Fin 30) := arcFinset h30Digraph \ arcFinset D'
  have hpruned_eq : prunedDigraph h30Digraph L = D' := by
    ext a b
    simp only [prunedDigraph, L, Finset.mem_sdiff, arcFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, not_and, not_not]
    exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun h => ⟨hsub a b h, fun _ => h⟩⟩
  have hLcl : IsDeletionClosed h30Digraph L :=
    (isArcDominated_prunedDigraph_iff_isDeletionClosed h30Digraph L).mp (hpruned_eq.symm ▸ hdom')
  have huvL : (u, v) ∈ L := by
    simp only [L, Finset.mem_sdiff, arcFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨huv, huv_not⟩
  obtain ⟨z, hz⟩ := h30_closed_drop_all L hLcl u v huv huvL
  rw [hpruned_eq] at hz
  have := hdeg4' z; omega

private lemma h30_has_three_cycles : HasDisjointDirCycles h30Digraph 3 := by
  let c0 : List (Fin 30) := [0, 1, 3, 14]
  let c1 : List (Fin 30) := [4, 5, 7, 18]
  let c2 : List (Fin 30) := [8, 9, 11, 22]
  have hc0 : IsDirCycle h30Digraph c0 :=
    ⟨List.cons_ne_nil _ _, by decide, ⟨by decide, by decide, by decide, trivial⟩, by decide⟩
  have hc1 : IsDirCycle h30Digraph c1 :=
    ⟨List.cons_ne_nil _ _, by decide, ⟨by decide, by decide, by decide, trivial⟩, by decide⟩
  have hc2 : IsDirCycle h30Digraph c2 :=
    ⟨List.cons_ne_nil _ _, by decide, ⟨by decide, by decide, by decide, trivial⟩, by decide⟩
  exact hasDisjointDirCycles_three_of_triple hc0 hc1 hc2
    (by intro v h1 h2; fin_cases v <;> simp [c0, c1] at h1 h2)
    (by intro v h1 h2; fin_cases v <;> simp [c0, c2] at h1 h2)
    (by intro v h1 h2; fin_cases v <;> simp [c1, c2] at h1 h2)

/-- **Theorem 3 (Disproof 3.2 — Explicit `30`-Vertex Totally Locked Triangle-Free Control `H_30`):**
`h30Digraph` on `Fin 30` is oriented, triangle-free, arc-dominated, `3`-strongly-connected,
`K_{3,3}`-free, with `δ⁺ ≥ 4`, exactly `5` low vertices of out-degree `4`, total out-degree
`190 > 5 * 30`, yet EVERY single-arc deletion closure drops `δ⁺ < 4`, so ZERO proper spanning
arc-dominated subdigraphs with `δ⁺ ≥ 4` exist (and in particular ZERO spanning arc-dominated
prunings with `∑ outDeg < 5 * 30`), while `HasDisjointDirCycles h30Digraph 3`. -/
theorem sharp_triangleFree_30_no_pruning :
    IsOriented h30Digraph ∧
    IsTriangleFree h30Digraph ∧
    IsArcDominated h30Digraph ∧
    IsKStrong h30Digraph 3 ∧
    ¬ HasDirBiclique h30Digraph 3 3 ∧
    (∀ v : Fin 30, 4 ≤ outDeg h30Digraph v) ∧
    (Finset.univ.filter fun v : Fin 30 => outDeg h30Digraph v = 4).card = 5 ∧
    ∑ v : Fin 30, outDeg h30Digraph v = 190 ∧
    (∀ u v : Fin 30, h30Digraph.adj u v →
      ∃ z : Fin 30,
        outDeg (prunedDigraph h30Digraph (least_closed_deletions h30Digraph {(u, v)})) z < 4) ∧
    (¬ ∃ D' : Digraph (Fin 30),
      (∀ u v : Fin 30, D'.adj u v → h30Digraph.adj u v) ∧
      IsArcDominated D' ∧ (∀ v : Fin 30, 4 ≤ outDeg D' v) ∧
      ∑ v : Fin 30, outDeg D' v < 5 * 30) ∧
    HasDisjointDirCycles h30Digraph 3 :=
  ⟨h30_isOriented, h30_isTriangleFree, h30_isArcDominated, h30_isKStrong_three, h30_no_K33,
    h30_outDeg_ge_four, h30_low_card_five, h30_sum_outDeg_eq_190,
    fun u v huv => h30_closed_drop_all _ (isDeletionClosed_least_closed_deletions h30Digraph _) u v huv
      (subset_least_closed_deletions h30Digraph _ (Finset.mem_singleton_self _)),
    h30_no_pruning, h30_has_three_cycles⟩

end ControlH30

end BudgetedHallAndControl

/-! ## Section 3: `ν_Δ = 2` Exact Intercyclic Bad-Row Cap & `(3, 2)` Triangle-Exchange Dichotomy (Theorem 4) -/

section NuTriTwoExchange

open scoped Classical

private lemma bd_tri_card {V : Type*} [DecidableEq V] {D : Digraph V} {a b c : V}
    (ht : IsDirTriangle D a b c) : ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.2.1.symm]), Finset.card_pair ht.2.1]

private lemma bd_onTriangle_of_tri {V : Type*} {D : Digraph V} {a b c : V}
    (ht : IsDirTriangle D a b c) : OnTriangle D a ∧ OnTriangle D b ∧ OnTriangle D c :=
  ⟨⟨b, c, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩,
   ⟨c, a, ht.2.2.2.2.1, ht.2.2.2.2.2, ht.2.2.2.1⟩,
   ⟨a, b, ht.2.2.2.2.2, ht.2.2.2.1, ht.2.2.2.2.1⟩⟩

private lemma bd_minCEK4_inCycle {N : ℕ} {D : Digraph (Fin N)} (hCE : MinCEK4 N D) (v : Fin N) :
    ∃ c : List (Fin N), IsInducedDirCycle D c ∧ ∀ x ∈ c, D.adj x v := by
  have hpos : 0 < inDeg D v := by have := hCE.inDeg_ge_three v; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact arcDominated_inNeighbors_has_induced_dirCycle hCE.arc_dominated ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma bd_fin3_add_one_add_one (j : Fin 3) : (j + 1 : Fin 3) + 1 = j + 2 := by
  fin_cases j <;> decide

private lemma bd_fin3_add_two_add_one (j : Fin 3) : (j + 2 : Fin 3) + 1 = j := by
  fin_cases j <;> decide

private lemma bd_fin3_sub_one_add_one (j : Fin 3) : (j - 1 : Fin 3) + 1 = j := by
  fin_cases j <;> decide

private lemma bd_fin3_sub_one_add_two (j : Fin 3) : (j - 1 : Fin 3) + 2 = j + 1 := by
  fin_cases j <;> decide

private lemma bd_fin3_add_one_ne (j : Fin 3) : (j + 1 : Fin 3) ≠ j := by
  fin_cases j <;> decide

private lemma bd_fin3_add_two_ne (j : Fin 3) : (j + 2 : Fin 3) ≠ j := by
  fin_cases j <;> decide

private lemma bd_fin3_add_two_ne_add_one (j : Fin 3) : (j + 2 : Fin 3) ≠ j + 1 := by
  fin_cases j <;> decide

private lemma bd_fin3_add_one_add_two (j : Fin 3) : (j + 1 : Fin 3) + 2 = j := by
  fin_cases j <;> decide

private lemma bd_fin3_third_eq {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

private lemma bd_fin3_eq_add_one_or_add_two {j b : Fin 3} (h : b ≠ j) :
    b = j + 1 ∨ b = j + 2 := by
  fin_cases j <;> fin_cases b <;> simp_all

private lemma bd_fin3_eq_or_add_one_of_ne_add_two {j b : Fin 3} (h : b ≠ j + 2) :
    b = j ∨ b = j + 1 := by
  fin_cases j <;> fin_cases b <;> simp_all

private lemma bd_fin3_eq_add_two_of_ne {j b : Fin 3} (h0 : b ≠ j) (h1 : b ≠ j + 1) :
    b = j + 2 := by
  fin_cases j <;> fin_cases b <;> simp_all

private lemma bd_fin3_mem_three (x k : Fin 3) : x = k - 1 ∨ x = k ∨ x = k + 1 := by
  fin_cases x <;> fin_cases k <;> decide

private lemma bd_isDirTriangle_of_cycle_len_three {V : Type*} [DecidableEq V] {D : Digraph V}
    {c : List V} (hc : IsDirCycle D c) (hlen : c.length = 3) :
    ∃ x y z : V, IsDirTriangle D x y z ∧ c.toFinset = {x, y, z} := by
  rcases hc with ⟨_, hnd, hw, hcl⟩
  cases c with
  | nil => simp at hlen
  | cons x r =>
    cases r with
    | nil => simp at hlen
    | cons y r' =>
      cases r' with
      | nil => simp at hlen
      | cons z r'' =>
        cases r'' with
        | nil =>
          have htri : IsDirTriangle D x y z :=
            isDirTriangle_of_adj hw.1 hw.2.1 (by simpa using hcl)
          exact ⟨x, y, z, htri, by ext v; simp⟩
        | cons _ _ => simp at hlen

private lemma bd_exists_labTriTriple_of_three_disjoint_triangles {N : ℕ} {H : Digraph (Fin N)}
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : Fin N}
    (htA : IsDirTriangle H a₀ a₁ a₂) (htB : IsDirTriangle H b₀ b₁ b₂) (htC : IsDirTriangle H c₀ c₁ c₂)
    (hAB : Disjoint ({a₀, a₁, a₂} : Finset (Fin N)) {b₀, b₁, b₂})
    (hAC : Disjoint ({a₀, a₁, a₂} : Finset (Fin N)) {c₀, c₁, c₂})
    (hBC : Disjoint ({b₀, b₁, b₂} : Finset (Fin N)) {c₀, c₁, c₂}) :
    ∃ t : LabTriTriple N, IsLabDisjTriple H t := by
  let t : LabTriTriple N := fun i j =>
    match i, j with
    | 0, 0 => a₀ | 0, 1 => a₁ | 0, 2 => a₂
    | 1, 0 => b₀ | 1, 1 => b₁ | 1, 2 => b₂
    | 2, 0 => c₀ | 2, 1 => c₁ | 2, 2 => c₂
  refine ⟨t, ?_, ?_⟩
  · intro p₁ p₂ heq
    rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
    dsimp only at heq
    let rowSet : Fin 3 → Finset (Fin N) := fun i =>
      match i with
      | 0 => {a₀, a₁, a₂}
      | 1 => {b₀, b₁, b₂}
      | 2 => {c₀, c₁, c₂}
    have hmem : ∀ i j : Fin 3, t i j ∈ rowSet i := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [t, rowSet]
    have hrow_disj : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → Disjoint (rowSet i₁) (rowSet i₂) := by
      intro i₁ i₂ hne
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [rowSet]
      · exact (hne rfl).elim
      · exact hAB
      · exact hAC
      · exact hAB.symm
      · exact (hne rfl).elim
      · exact hBC
      · exact hAC.symm
      · exact hBC.symm
      · exact (hne rfl).elim
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hrow_disj i₁ i₂ hne) (hmem i₁ j₁) (heq ▸ hmem i₂ j₂)
    subst hi_eq
    have hj_eq : j₁ = j₂ := by
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases j₂
      all_goals try rfl
      all_goals dsimp only [t] at heq
      all_goals first
        | exact (htA.1 heq).elim | exact (htA.1 heq.symm).elim
        | exact (htA.2.1 heq).elim | exact (htA.2.1 heq.symm).elim
        | exact (htA.2.2.1 heq).elim | exact (htA.2.2.1 heq.symm).elim
        | exact (htB.1 heq).elim | exact (htB.1 heq.symm).elim
        | exact (htB.2.1 heq).elim | exact (htB.2.1 heq.symm).elim
        | exact (htB.2.2.1 heq).elim | exact (htB.2.2.1 heq.symm).elim
        | exact (htC.1 heq).elim | exact (htC.1 heq.symm).elim
        | exact (htC.2.1 heq).elim | exact (htC.2.1 heq.symm).elim
        | exact (htC.2.2.1 heq).elim | exact (htC.2.2.1 heq.symm).elim
    exact Prod.ext rfl hj_eq
  · intro i j
    fin_cases i <;> fin_cases j
    · exact htA.2.2.2.1
    · exact htA.2.2.2.2.1
    · exact htA.2.2.2.2.2
    · exact htB.2.2.2.1
    · exact htB.2.2.2.2.1
    · exact htB.2.2.2.2.2
    · exact htC.2.2.2.1
    · exact htC.2.2.2.2.1
    · exact htC.2.2.2.2.2

/-- **Theorem 4(a) (Exact Intercyclic Pairwise Bad-Row Cap, All `ν_Δ ≥ 2`):**
For any two vertex-disjoint directed triangles `A = {a₁, a₂, a₃}` and `B = {b₁, b₂, b₃}` in a
`MinCEK4 N D`, let `P = A ∪ B`, `R = univ \ P`, `K = D.induce R`, `W = U_D(A) ∩ U_D(B)`, and
for each `p ∈ P`, `S_of p = {v ∈ R | O_D(v) ∩ P = P \ {p} ∧ D.adj p v}`, with
`S_A = ⋃_{p ∈ A} S_of p`, `S_B = ⋃_{p ∈ B} S_of p`, and `S_bad = S_A ∪ S_B`. Then:
1. `∀ v : {x // x ∈ R}, 1 ≤ outDeg K v ∧ (outDeg K v = 1 ↔ v.1 ∈ W)`;
2. `∀ v ∈ W ∪ S_bad, OnTriangle D v`;
3. every `v : {x // x ∈ R}` outside `W ∪ S_bad` has `3 ≤ outDeg K v ∨ (outDeg K v = 2 ∧ HasInCycle K v)`;
4. for distinct `p, q ∈ A` (and symmetrically for distinct `p, q ∈ B`), `W.card + (S_of p).card + (S_of q).card ≤ 3`;
5. `2 * S_A.card + 3 * W.card ≤ 9`, `2 * S_B.card + 3 * W.card ≤ 9`, and `W.card = 3 → S_bad = ∅`. -/
theorem minCEK4_nuTriTwo_bad_row_cap {N : ℕ} {D : Digraph (Fin N)} (hCE : MinCEK4 N D)
    {a₁ a₂ a₃ b₁ b₂ b₃ : Fin N}
    (htA : IsDirTriangle D a₁ a₂ a₃) (htB : IsDirTriangle D b₁ b₂ b₃)
    (hdisj : Disjoint ({a₁, a₂, a₃} : Finset (Fin N)) {b₁, b₂, b₃}) :
    let A : Finset (Fin N) := {a₁, a₂, a₃}
    let B : Finset (Fin N) := {b₁, b₂, b₃}
    let P : Finset (Fin N) := A ∪ B
    let R : Finset (Fin N) := Finset.univ \ P
    let K : Digraph {v : Fin N // v ∈ R} := D.induce R
    let W : Finset (Fin N) := univPreds D A ∩ univPreds D B
    let S_of : Fin N → Finset (Fin N) := fun p =>
      R.filter fun v => (P.filter fun x => D.adj v x) = P.erase p ∧ D.adj p v
    let S_A : Finset (Fin N) := A.biUnion S_of
    let S_B : Finset (Fin N) := B.biUnion S_of
    let S_bad : Finset (Fin N) := S_A ∪ S_B
    (∀ v : {x : Fin N // x ∈ R}, 1 ≤ outDeg K v ∧ (outDeg K v = 1 ↔ v.1 ∈ W)) ∧
    (∀ v ∈ W ∪ S_bad, OnTriangle D v) ∧
    (∀ v : {x : Fin N // x ∈ R}, v.1 ∉ W ∪ S_bad →
      3 ≤ outDeg K v ∨ (outDeg K v = 2 ∧ HasInCycle K v)) ∧
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → W.card + (S_of p).card + (S_of q).card ≤ 3) ∧
    (∀ p ∈ B, ∀ q ∈ B, p ≠ q → W.card + (S_of p).card + (S_of q).card ≤ 3) ∧
    2 * S_A.card + 3 * W.card ≤ 9 ∧
    2 * S_B.card + 3 * W.card ≤ 9 ∧
    (W.card = 3 → S_bad = ∅) := by
  intro A B P R K W S_of S_A S_B S_bad
  have hA3 : A.card = 3 := bd_tri_card htA
  have hB3 : B.card = 3 := bd_tri_card htB
  have hP6 : P.card = 6 := by rw [Finset.card_union_of_disjoint hdisj, hA3, hB3]
  have hsplit : ∀ v : {x : Fin N // x ∈ R},
      outDeg K v + (P.filter fun x => D.adj v.1 x).card = 7 := fun v => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj_RP : Disjoint (R.filter fun x => D.adj v.1 x) (P.filter fun x => D.adj v.1 x) :=
      Finset.sdiff_disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj_RP]
    have heq : (R.filter fun x => D.adj v.1 x) ∪ (P.filter fun x => D.adj v.1 x) = outNeighbors D v.1 := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, R,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxP : x ∈ P <;> tauto
    rw [heq, card_outNeighbors, hCE.out_regular_seven v.1]
  have hdeg1 : ∀ v : {x : Fin N // x ∈ R}, 1 ≤ outDeg K v ∧ (outDeg K v = 1 ↔ v.1 ∈ W) := by
    intro v
    have hsp := hsplit v
    have hle6 : (P.filter fun x => D.adj v.1 x).card ≤ 6 := (Finset.card_filter_le _ _).trans hP6.le
    refine ⟨by omega, ?_⟩
    constructor
    · intro h1
      have heqP : P.filter (fun x => D.adj v.1 x) = P :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      refine Finset.mem_inter.mpr ⟨mem_univPreds_iff.mpr fun x hxA => ?_,
        mem_univPreds_iff.mpr fun x hxB => ?_⟩
      · exact (Finset.mem_filter.mp (heqP.symm ▸ (show x ∈ P from Finset.mem_union_left B hxA))).2
      · exact (Finset.mem_filter.mp (heqP.symm ▸ (show x ∈ P from Finset.mem_union_right A hxB))).2
    · intro hvW
      obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hvW
      have heqP : P.filter (fun x => D.adj v.1 x) = P := by
        ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hxP
        rcases Finset.mem_union.mp hxP with hxA | hxB
        · exact (mem_univPreds_iff.mp hvA) x hxA
        · exact (mem_univPreds_iff.mp hvB) x hxB
      rw [heqP, hP6] at hsp; omega
  have hW_Y : ∀ v ∈ W, OnTriangle D v :=
    (minCEK4_double_dominator_in_Y_and_card_le_three hCE htA htB hdisj).1
  have hSof_Y : ∀ p ∈ P, ∀ v ∈ S_of p, OnTriangle D v := by
    intro p hpP v hv
    obtain ⟨_, hhit, hpv⟩ := Finset.mem_filter.mp hv
    have hex_pred : ∃ pm ∈ P, pm ≠ p ∧ D.adj pm p := by
      rcases Finset.mem_union.mp hpP with hpA | hpB
      · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hpA
        rcases hpA with rfl | rfl | rfl
        · exact ⟨a₃, Finset.mem_union_left B (by simp [A]), htA.2.2.1, htA.2.2.2.2.2⟩
        · exact ⟨a₁, Finset.mem_union_left B (by simp [A]), htA.1, htA.2.2.2.1⟩
        · exact ⟨a₂, Finset.mem_union_left B (by simp [A]), htA.2.1, htA.2.2.2.2.1⟩
      · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hpB
        rcases hpB with rfl | rfl | rfl
        · exact ⟨b₃, Finset.mem_union_right A (by simp [B]), htB.2.2.1, htB.2.2.2.2.2⟩
        · exact ⟨b₁, Finset.mem_union_right A (by simp [B]), htB.1, htB.2.2.2.1⟩
        · exact ⟨b₂, Finset.mem_union_right A (by simp [B]), htB.2.1, htB.2.2.2.2.1⟩
    obtain ⟨pm, hpmP, hpm_ne, hpmp⟩ := hex_pred
    have hvpm : D.adj v pm := (Finset.mem_filter.mp (hhit.symm ▸ Finset.mem_erase.mpr ⟨hpm_ne, hpmP⟩)).2
    exact ⟨pm, p, hvpm, hpmp, hpv⟩
  have hWS_Y : ∀ v ∈ W ∪ S_bad, OnTriangle D v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvW | hvS
    · exact hW_Y v hvW
    · rcases Finset.mem_union.mp hvS with hvA | hvB
      · rcases Finset.mem_biUnion.mp hvA with ⟨p, hpA, hvp⟩
        exact hSof_Y p (Finset.mem_union_left B hpA) v hvp
      · rcases Finset.mem_biUnion.mp hvB with ⟨p, hpB, hvp⟩
        exact hSof_Y p (Finset.mem_union_right A hpB) v hvp
  have hout_inCyc : ∀ v : {x : Fin N // x ∈ R}, v.1 ∉ W ∪ S_bad →
      3 ≤ outDeg K v ∨ (outDeg K v = 2 ∧ HasInCycle K v) := by
    intro v hv_not
    by_cases h3 : 3 ≤ outDeg K v
    · exact Or.inl h3
    · right
      have h1 := (hdeg1 v).1
      have hne1 : outDeg K v ≠ 1 := fun h => hv_not (Finset.mem_union_left _ ((hdeg1 v).2.mp h))
      have h2 : outDeg K v = 2 := by omega
      refine ⟨h2, ?_⟩
      have hhit5 : (P.filter fun x => D.adj v.1 x).card = 5 := by have := hsplit v; omega
      have hmiss1 : (P.filter fun x => ¬ D.adj v.1 x).card = 1 := by
        have hs := Finset.card_filter_add_card_filter_not (s := P) (p := fun x => D.adj v.1 x)
        omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hmiss1
      have hp_mem : p ∈ P.filter fun x => ¬ D.adj v.1 x := hp_eq.symm ▸ Finset.mem_singleton_self p
      obtain ⟨hpP, hvp_not⟩ := Finset.mem_filter.mp hp_mem
      have hfilt_er : P.filter (fun x => D.adj v.1 x) = P.erase p := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxP, hvx⟩; exact ⟨fun h => hvp_not (h ▸ hvx), hxP⟩
        · rintro ⟨hne, hxP⟩
          refine ⟨hxP, ?_⟩
          by_contra hnot
          have hm : x ∈ ({p} : Finset (Fin N)) := hp_eq ▸ Finset.mem_filter.mpr ⟨hxP, hnot⟩
          exact hne (Finset.mem_singleton.mp hm)
      have hnot_pv : ¬ D.adj p v.1 := by
        intro hpv
        have hvS : v.1 ∈ S_of p := Finset.mem_filter.mpr ⟨v.2, hfilt_er, hpv⟩
        apply hv_not
        rcases Finset.mem_union.mp hpP with hpA | hpB
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hpA, hvS⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpB, hvS⟩))
      have hnoP_in : ∀ q ∈ P, ¬ D.adj q v.1 := by
        intro q hqP hqv
        by_cases hqp : q = p
        · exact hnot_pv (hqp ▸ hqv)
        · have hvq : D.adj v.1 q :=
            (Finset.mem_filter.mp (hfilt_er.symm ▸ Finset.mem_erase.mpr ⟨hqp, hqP⟩)).2
          exact hCE.oriented v.1 q hvq hqv
      obtain ⟨Cv, hCv_ind, hCv_in⟩ := bd_minCEK4_inCycle hCE v.1
      have hCv_R : ∀ u ∈ Cv, u ∈ R := fun u hu =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huP => hnoP_in u huP (hCv_in u hu)⟩
      obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := R) hCv_ind.1 hCv_R
      exact hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun u hu =>
        hCv_in u.1 (hmap ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)⟩
  -- Pairwise disjointness among `W` and `{S_of p | p ∈ P}`.
  have hW_disj_Sof : ∀ p ∈ P, Disjoint W (S_of p) := by
    intro p hpP; rw [Finset.disjoint_left]; intro v hvW hvS
    have hpv : D.adj p v := (Finset.mem_filter.mp hvS).2.2
    have hvp : D.adj v p := by
      rcases Finset.mem_union.mp hpP with hpA | hpB
      · exact (mem_univPreds_iff.mp (Finset.mem_inter.mp hvW).1) p hpA
      · exact (mem_univPreds_iff.mp (Finset.mem_inter.mp hvW).2) p hpB
    exact hCE.oriented p v hpv hvp
  have hSof_disj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (S_of p) (S_of q) := by
    intro p hpP q _ hpq; rw [Finset.disjoint_left]; intro v hvp hvq
    have h1 := (Finset.mem_filter.mp hvp).2.2
    have h2 : D.adj v p :=
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hvq).2.1.symm ▸ Finset.mem_erase.mpr ⟨hpq, hpP⟩)).2
    exact hCE.oriented p v h1 h2
  -- Pairwise cap `|W| + |S_p| + |S_q| ≤ 3` on `A` and on `B`.
  have hcapA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → W.card + (S_of p).card + (S_of q).card ≤ 3 := by
    intro p hpA q hqA hpq
    have hex_r : ∃ r ∈ A, r ≠ p ∧ r ≠ q := by
      have hne_rem : (A.erase p |>.erase q).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqA⟩),
          Finset.card_erase_of_mem hpA, hA3]; omega
      obtain ⟨r, hr⟩ := hne_rem
      exact ⟨r, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr), Finset.ne_of_mem_erase hr⟩
    obtain ⟨r, hrA, hrp, hrq⟩ := hex_r
    let U : Finset (Fin N) := W ∪ S_of p ∪ S_of q
    let V : Finset (Fin N) := insert r B
    have hr_notB : r ∉ B := Finset.disjoint_left.mp hdisj hrA
    have hV4 : 4 ≤ V.card := by rw [Finset.card_insert_of_notMem hr_notB, hB3]
    have hUY : ∀ u ∈ U, OnTriangle D u := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_union.mp h1 with hW | hp
        · exact hW_Y u hW
        · exact hSof_Y p (Finset.mem_union_left B hpA) u hp
      · exact hSof_Y q (Finset.mem_union_left B hqA) u h2
    have hUV : ∀ u ∈ U, ∀ v ∈ V, D.adj u v := by
      intro u hu v hv
      have hvP : v ∈ P := by
        rcases Finset.mem_insert.mp hv with rfl | hvB
        · exact Finset.mem_union_left B hrA
        · exact Finset.mem_union_right A hvB
      have hvp : v ≠ p := by
        rcases Finset.mem_insert.mp hv with rfl | hvB
        · exact hrp
        · exact fun h => Finset.disjoint_left.mp hdisj hpA (h ▸ hvB)
      have hvq : v ≠ q := by
        rcases Finset.mem_insert.mp hv with rfl | hvB
        · exact hrq
        · exact fun h => Finset.disjoint_left.mp hdisj hqA (h ▸ hvB)
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_union.mp h1 with hW | hp
        · rcases Finset.mem_insert.mp hv with rfl | hvB
          · exact (mem_univPreds_iff.mp (Finset.mem_inter.mp hW).1) v hrA
          · exact (mem_univPreds_iff.mp (Finset.mem_inter.mp hW).2) v hvB
        · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).2.1.symm ▸
            Finset.mem_erase.mpr ⟨hvp, hvP⟩)).2
      · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp h2).2.1.symm ▸
          Finset.mem_erase.mpr ⟨hvq, hvP⟩)).2
    have hU_le3 : U.card ≤ 3 := by
      by_contra hgt
      exact minCEK4_no_K44_on_Y hCE hUY (by omega) hV4 hUV
    have hcardU : U.card = W.card + (S_of p).card + (S_of q).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hW_disj_Sof q (Finset.mem_union_left B hqA),
             hSof_disj p (Finset.mem_union_left B hpA) q (Finset.mem_union_left B hqA) hpq⟩),
          Finset.card_union_of_disjoint (hW_disj_Sof p (Finset.mem_union_left B hpA))]
    omega
  have hcapB : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → W.card + (S_of p).card + (S_of q).card ≤ 3 := by
    intro p hpB q hqB hpq
    have hex_r : ∃ r ∈ B, r ≠ p ∧ r ≠ q := by
      have hne_rem : (B.erase p |>.erase q).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqB⟩),
          Finset.card_erase_of_mem hpB, hB3]; omega
      obtain ⟨r, hr⟩ := hne_rem
      exact ⟨r, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr),
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr), Finset.ne_of_mem_erase hr⟩
    obtain ⟨r, hrB, hrp, hrq⟩ := hex_r
    let U : Finset (Fin N) := W ∪ S_of p ∪ S_of q
    let V : Finset (Fin N) := insert r A
    have hr_notA : r ∉ A := Finset.disjoint_right.mp hdisj hrB
    have hV4 : 4 ≤ V.card := by rw [Finset.card_insert_of_notMem hr_notA, hA3]
    have hUY : ∀ u ∈ U, OnTriangle D u := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_union.mp h1 with hW | hp
        · exact hW_Y u hW
        · exact hSof_Y p (Finset.mem_union_right A hpB) u hp
      · exact hSof_Y q (Finset.mem_union_right A hqB) u h2
    have hUV : ∀ u ∈ U, ∀ v ∈ V, D.adj u v := by
      intro u hu v hv
      have hvP : v ∈ P := by
        rcases Finset.mem_insert.mp hv with rfl | hvA
        · exact Finset.mem_union_right A hrB
        · exact Finset.mem_union_left B hvA
      have hvp : v ≠ p := by
        rcases Finset.mem_insert.mp hv with rfl | hvA
        · exact hrp
        · exact fun h => Finset.disjoint_right.mp hdisj hpB (h ▸ hvA)
      have hvq : v ≠ q := by
        rcases Finset.mem_insert.mp hv with rfl | hvA
        · exact hrq
        · exact fun h => Finset.disjoint_right.mp hdisj hqB (h ▸ hvA)
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_union.mp h1 with hW | hp
        · rcases Finset.mem_insert.mp hv with rfl | hvA
          · exact (mem_univPreds_iff.mp (Finset.mem_inter.mp hW).2) v hrB
          · exact (mem_univPreds_iff.mp (Finset.mem_inter.mp hW).1) v hvA
        · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).2.1.symm ▸
            Finset.mem_erase.mpr ⟨hvp, hvP⟩)).2
      · exact (Finset.mem_filter.mp ((Finset.mem_filter.mp h2).2.1.symm ▸
          Finset.mem_erase.mpr ⟨hvq, hvP⟩)).2
    have hU_le3 : U.card ≤ 3 := by
      by_contra hgt
      exact minCEK4_no_K44_on_Y hCE hUY (by omega) hV4 hUV
    have hcardU : U.card = W.card + (S_of p).card + (S_of q).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hW_disj_Sof q (Finset.mem_union_right A hqB),
             hSof_disj p (Finset.mem_union_right A hpB) q (Finset.mem_union_right A hqB) hpq⟩),
          Finset.card_union_of_disjoint (hW_disj_Sof p (Finset.mem_union_right A hpB))]
    omega
  have hSA_card : S_A.card = (S_of a₁).card + (S_of a₂).card + (S_of a₃).card := by
    have hpw : Set.PairwiseDisjoint (A : Set (Fin N)) S_of := fun p hp q hq hpq =>
      hSof_disj p (Finset.mem_union_left B hp) q (Finset.mem_union_left B hq) hpq
    rw [Finset.card_biUnion hpw]
    rw [Finset.sum_insert (by simp [htA.1, htA.2.2.1.symm]),
        Finset.sum_pair htA.2.1]
    ring
  have hSB_card : S_B.card = (S_of b₁).card + (S_of b₂).card + (S_of b₃).card := by
    have hpw : Set.PairwiseDisjoint (B : Set (Fin N)) S_of := fun p hp q hq hpq =>
      hSof_disj p (Finset.mem_union_right A hp) q (Finset.mem_union_right A hq) hpq
    rw [Finset.card_biUnion hpw]
    rw [Finset.sum_insert (by simp [htB.1, htB.2.2.1.symm]),
        Finset.sum_pair htB.2.1]
    ring
  have hSA_le : 2 * S_A.card + 3 * W.card ≤ 9 := by
    have h12 := hcapA a₁ (by simp [A]) a₂ (by simp [A]) htA.1
    have h13 := hcapA a₁ (by simp [A]) a₃ (by simp [A]) htA.2.2.1.symm
    have h23 := hcapA a₂ (by simp [A]) a₃ (by simp [A]) htA.2.1
    omega
  have hSB_le : 2 * S_B.card + 3 * W.card ≤ 9 := by
    have h12 := hcapB b₁ (by simp [B]) b₂ (by simp [B]) htB.1
    have h13 := hcapB b₁ (by simp [B]) b₃ (by simp [B]) htB.2.2.1.symm
    have h23 := hcapB b₂ (by simp [B]) b₃ (by simp [B]) htB.2.1
    omega
  have hW3_emp : W.card = 3 → S_bad = ∅ := fun hW3 => by
    have hA0 : S_A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hB0 : S_B = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [S_bad, hA0, hB0]
  exact ⟨hdeg1, hWS_Y, hout_inCyc, hcapA, hcapB, hSA_le, hSB_le, hW3_emp⟩

/-- A labeled pair of cyclically ordered triples of vertices in `Fin N`. -/
abbrev LabTriPair (N : ℕ) := Fin 2 → Fin 3 → Fin N

/-- Vertex set of triangle `i` in a labeled pair `s`. -/
def pairTriVerts {N : ℕ} (s : LabTriPair N) (i : Fin 2) : Finset (Fin N) :=
  Finset.univ.image fun j : Fin 3 => s i j

/-- Union of all `6` vertices of a labeled pair `s`. -/
def pairVerts {N : ℕ} (s : LabTriPair N) : Finset (Fin N) :=
  Finset.univ.image fun p : Fin 2 × Fin 3 => s p.1 p.2

/-- Replace position `(i, j)` of a labeled pair `s` by `v`. -/
def replacePairPos {N : ℕ} (s : LabTriPair N) (i : Fin 2) (j : Fin 3) (v : Fin N) : LabTriPair N :=
  fun i' j' => if i' = i ∧ j' = j then v else s i' j'

/-- `s` is a valid labeled pair of two vertex-disjoint directed triangles in `H`. -/
def IsLabDisjPair {N : ℕ} (H : Digraph (Fin N)) (s : LabTriPair N) : Prop :=
  Function.Injective (fun p : Fin 2 × Fin 3 => s p.1 p.2) ∧
  ∀ (i : Fin 2) (j : Fin 3), H.adj (s i j) (s i (j + 1))

/-- Bad degree-2 row `v ∈ S_{s i j}(s)` for a labeled disjoint triangle pair `s`:
`v ∉ pairVerts s`, `s i j → v`, and `v` hits all `5` other vertices of `pairVerts s`. -/
def IsBadRow2 {N : ℕ} (H : Digraph (Fin N)) (s : LabTriPair N) (i : Fin 2) (j : Fin 3)
    (v : Fin N) : Prop :=
  v ∉ pairVerts s ∧
  H.adj (s i j) v ∧
  ∀ (a : Fin 2) (b : Fin 3), (a, b) ≠ (i, j) → H.adj v (s a b)

/-- Allowed `(3, 2)` triangle-exchange move: for `v ∈ S_{s i j}(s)`, replace `s i (j + 1)` by `v`. -/
def SwapPair32 {N : ℕ} (H : Digraph (Fin N)) (s s' : LabTriPair N) : Prop :=
  IsLabDisjPair H s ∧
  ∃ (v : Fin N) (i : Fin 2) (j : Fin 3),
    IsBadRow2 H s i j v ∧ s' = replacePairPos s i (j + 1) v

lemma mem_pairTriVerts_iff {N : ℕ} {s : LabTriPair N} {i : Fin 2} {x : Fin N} :
    x ∈ pairTriVerts s i ↔ ∃ j : Fin 3, s i j = x := by
  simp [pairTriVerts]

lemma mem_pairVerts_iff {N : ℕ} {s : LabTriPair N} {x : Fin N} :
    x ∈ pairVerts s ↔ ∃ (i : Fin 2) (j : Fin 3), s i j = x := by
  simp [pairVerts]

lemma pairTriVerts_eq_triple {N : ℕ} (s : LabTriPair N) (i : Fin 2) (j : Fin 3) :
    pairTriVerts s i = {s i j, s i (j + 1), s i (j + 2)} := by
  ext x; simp only [mem_pairTriVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩; fin_cases j <;> fin_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨j, rfl⟩
    · exact ⟨j + 1, rfl⟩
    · exact ⟨j + 2, rfl⟩

lemma pairVerts_eq_union {N : ℕ} (s : LabTriPair N) :
    pairVerts s = pairTriVerts s 0 ∪ pairTriVerts s 1 := by
  ext x; simp only [mem_pairVerts_iff, Finset.mem_union, mem_pairTriVerts_iff]
  constructor
  · rintro ⟨i, j, rfl⟩; fin_cases i
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨0, j, rfl⟩
    · exact ⟨1, j, rfl⟩

lemma isLabDisjPair_tri_isDirTriangle {N : ℕ} {H : Digraph (Fin N)} {s : LabTriPair N}
    (hs : IsLabDisjPair H s) (i : Fin 2) (j : Fin 3) :
    IsDirTriangle H (s i j) (s i (j + 1)) (s i (j + 2)) :=
  isDirTriangle_of_adj (hs.2 i j) (by simpa [bd_fin3_add_one_add_one j] using hs.2 i (j + 1))
    (by simpa [bd_fin3_add_two_add_one j] using hs.2 i (j + 2))

lemma isLabDisjPair_triVerts_card {N : ℕ} {H : Digraph (Fin N)} {s : LabTriPair N}
    (hs : IsLabDisjPair H s) (i : Fin 2) : (pairTriVerts s i).card = 3 := by
  rw [pairTriVerts, Finset.card_image_of_injective _ fun j₁ j₂ h =>
    (Prod.mk.inj (hs.1 h)).2, Finset.card_univ, Fintype.card_fin]

lemma isLabDisjPair_pairVerts_card {N : ℕ} {H : Digraph (Fin N)} {s : LabTriPair N}
    (hs : IsLabDisjPair H s) : (pairVerts s).card = 6 := by
  rw [pairVerts, Finset.card_image_of_injective _ hs.1, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

lemma isLabDisjPair_triVerts_disjoint {N : ℕ} {H : Digraph (Fin N)} {s : LabTriPair N}
    (hs : IsLabDisjPair H s) {i₁ i₂ : Fin 2} (hne : i₁ ≠ i₂) :
    Disjoint (pairTriVerts s i₁) (pairTriVerts s i₂) := by
  rw [Finset.disjoint_left]; intro x h1 h2
  rcases mem_pairTriVerts_iff.mp h1 with ⟨j₁, rfl⟩
  rcases mem_pairTriVerts_iff.mp h2 with ⟨j₂, heq⟩
  exact hne (Prod.mk.inj (hs.1 heq.symm)).1

lemma swapPair32_preserves_valid {N : ℕ} {H : Digraph (Fin N)}
    {s s' : LabTriPair N} (hsw : SwapPair32 H s s') : IsLabDisjPair H s' := by
  obtain ⟨hs, v, i, j, ⟨hv_not, hij, hhit⟩, rfl⟩ := hsw
  have hv_j2 : H.adj v (s i (j + 2)) := hhit i (j + 2)
    (fun h => bd_fin3_add_two_ne j (Prod.mk.inj h).2)
  refine ⟨?_, ?_⟩
  · intro p₁ p₂ heq
    dsimp only [replacePairPos] at heq
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    · exact (hv_not (heq ▸ mem_pairVerts_iff.mpr ⟨p₂.1, p₂.2, rfl⟩)).elim
    · exact (hv_not (heq.symm ▸ mem_pairVerts_iff.mpr ⟨p₁.1, p₁.2, rfl⟩)).elim
    · exact hs.1 heq
  · intro a b
    dsimp only [replacePairPos]
    by_cases ha : a = i
    · subst ha
      by_cases hb1 : b = j + 1
      · subst hb1
        simp only [true_and, ↓reduceIte, bd_fin3_add_one_add_one j, bd_fin3_add_two_ne_add_one j]
        exact hv_j2
      · by_cases hb2 : b + 1 = j + 1
        · have hbj : b = j := by fin_cases b <;> fin_cases j <;> simp_all
          subst hbj
          simp only [true_and, hb1, ↓reduceIte]
          exact hij
        · simp only [true_and, hb1, hb2, ↓reduceIte]
          exact hs.2 a b
    · simp only [ha, false_and, ↓reduceIte]
      exact hs.2 a b

lemma swapPair32_ne {N : ℕ} {H : Digraph (Fin N)} {s s' : LabTriPair N}
    (hsw : SwapPair32 H s s') : s ≠ s' := by
  obtain ⟨_, v, i, j, ⟨hv_not, _, _⟩, rfl⟩ := hsw
  intro heq
  have h1 : s i (j + 1) = replacePairPos s i (j + 1) v i (j + 1) := by rw [← heq]
  simp only [replacePairPos, and_self, ↓reduceIte] at h1
  exact hv_not (h1 ▸ mem_pairVerts_iff.mpr ⟨i, j + 1, rfl⟩)

/-- A nontrivial terminal strongly connected component of the `(3, 2)` pair-exchange state graph. -/
structure IsTerminalPairExchangeSCC {N : ℕ} (H : Digraph (Fin N))
    (C : Finset (LabTriPair N)) : Prop where
  hcard : 2 ≤ C.card
  hvalid : ∀ s ∈ C, IsLabDisjPair H s
  hstrong : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (SwapPair32 H) s t
  hclosed : ∀ s ∈ C, ∀ s' : LabTriPair N, SwapPair32 H s s' → s' ∈ C

/-- Occupant set of position `p = (i, j)` across all states of `C`. -/
def pairOccSet {N : ℕ} (C : Finset (LabTriPair N)) (p : Fin 2 × Fin 3) : Finset (Fin N) :=
  C.image fun s => s p.1 p.2

/-- Fixed positions of a `(3, 2)` exchange SCC `C`. -/
def pairFixedPos {N : ℕ} (C : Finset (LabTriPair N)) : Finset (Fin 2 × Fin 3) :=
  Finset.univ.filter fun p => (pairOccSet C p).card = 1

/-- Changing positions of a `(3, 2)` exchange SCC `C`. -/
def pairChangePos {N : ℕ} (C : Finset (LabTriPair N)) : Finset (Fin 2 × Fin 3) :=
  Finset.univ.filter fun p => 2 ≤ (pairOccSet C p).card

/-- Fixed vertex set `P` of `C`. -/
def pairFixedVerts {N : ℕ} (C : Finset (LabTriPair N)) : Finset (Fin N) :=
  (pairFixedPos C).biUnion (pairOccSet C)

/-- Changing vertex set `W` of `C`. -/
def pairChangeVerts {N : ℕ} (C : Finset (LabTriPair N)) : Finset (Fin N) :=
  (pairChangePos C).biUnion (pairOccSet C)

/-- Outside vertex set `S = V \ (P ∪ W)` of `C`. -/
def pairOutsideVerts {N : ℕ} (C : Finset (LabTriPair N)) : Finset (Fin N) :=
  Finset.univ \ (pairFixedVerts C ∪ pairChangeVerts C)

lemma pairFixedPos_disjoint_pairChangePos {N : ℕ} (C : Finset (LabTriPair N)) :
    Disjoint (pairFixedPos C) (pairChangePos C) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega

namespace IsTerminalPairExchangeSCC

lemma nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) : C.Nonempty :=
  Finset.card_pos.mp (by have := hC.hcard; omega)

lemma occSet_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) (p : Fin 2 × Fin 3) : (pairOccSet C p).Nonempty :=
  hC.nonempty.image _

lemma mem_occSet_iff {N : ℕ} {C : Finset (LabTriPair N)} {p : Fin 2 × Fin 3} {x : Fin N} :
    x ∈ pairOccSet C p ↔ ∃ s ∈ C, s p.1 p.2 = x := by
  simp [pairOccSet]

lemma fixedPos_or_changePos {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) (p : Fin 2 × Fin 3) :
    p ∈ pairFixedPos C ∨ p ∈ pairChangePos C := by
  have hpos : 1 ≤ (pairOccSet C p).card := Finset.card_pos.mpr (hC.occSet_nonempty p)
  simp only [pairFixedPos, pairChangePos, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma mem_fixedPos_iff {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) (p : Fin 2 × Fin 3) :
    p ∈ pairFixedPos C ↔ ∃ x : Fin N, ∀ s ∈ C, s p.1 p.2 = x := by
  simp only [pairFixedPos, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    refine ⟨x, fun s hs => Finset.mem_singleton.mp (hx ▸ mem_occSet_iff.mpr ⟨s, hs, rfl⟩)⟩
  · rintro ⟨x, hx⟩
    have heq : pairOccSet C p = {x} := by
      ext y; simp only [mem_occSet_iff, Finset.mem_singleton]
      exact ⟨fun ⟨s, hs, hsy⟩ => hsy.symm.trans (hx s hs), fun hy => by
        obtain ⟨s, hs⟩ := hC.nonempty; exact ⟨s, hs, (hx s hs).trans hy.symm⟩⟩
    rw [heq, Finset.card_singleton]

lemma changePos_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) : (pairChangePos C).Nonempty := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (show 1 < C.card by have := hC.hcard; omega)
  have hex : ∃ p : Fin 2 × Fin 3, s₁ p.1 p.2 ≠ s₂ p.1 p.2 := by
    by_contra hall; push Not at hall
    exact hne (funext fun i => funext fun j => hall (i, j))
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩⟩
  have hsub : ({s₁ p.1 p.2, s₂ p.1 p.2} : Finset (Fin N)) ⊆ pairOccSet C p := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_occSet_iff.mpr ⟨s₁, hs₁, rfl⟩
    · exact mem_occSet_iff.mpr ⟨s₂, hs₂, rfl⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hp] at hle

lemma fixedVerts_disjoint_changeVerts {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) : Disjoint (pairFixedVerts C) (pairChangeVerts C) := by
  rw [Finset.disjoint_left]; intro x hxP hxW
  rcases Finset.mem_biUnion.mp hxP with ⟨p, hpF, hxp⟩
  rcases Finset.mem_biUnion.mp hxW with ⟨q, hqC, hxq⟩
  obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
  rcases mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
  have hxy : x = y := h1.symm.trans (hy s₁ hs₁)
  rcases mem_occSet_iff.mp hxq with ⟨s₂, hs₂, h2⟩
  have hpq : p = q := (hC.hvalid s₂ hs₂).1 ((hy s₂ hs₂).trans (hxy.symm.trans h2.symm))
  exact Finset.disjoint_left.mp (pairFixedPos_disjoint_pairChangePos C) hpF (hpq ▸ hqC)

lemma pairVerts_between_P_PW {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) {s : LabTriPair N} (hs : s ∈ C) :
    pairFixedVerts C ⊆ pairVerts s ∧ pairVerts s ⊆ pairFixedVerts C ∪ pairChangeVerts C := by
  constructor
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, hpF, hxp⟩
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
    rcases mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
    exact mem_pairVerts_iff.mpr ⟨p.1, p.2, (hy s hs).trans ((hy s₁ hs₁).symm.trans h1)⟩
  · intro x hx
    rcases mem_pairVerts_iff.mp hx with ⟨i, j, rfl⟩
    rcases hC.fixedPos_or_changePos (i, j) with hpF | hpC
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i, j), hpF, mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), hpC, mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)

lemma changeVerts_onTriangle {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) {w : Fin N} (hw : w ∈ pairChangeVerts C) :
    OnTriangle H w := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, _, hwp⟩
  rcases mem_occSet_iff.mp hwp with ⟨s, hs, rfl⟩
  exact (bd_onTriangle_of_tri (isLabDisjPair_tri_isDirTriangle (hC.hvalid s hs) p.1 p.2)).1

private lemma exists_swap_crossing {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriPair N)}
    (hC : IsTerminalPairExchangeSCC H C) {Q : LabTriPair N → Prop}
    {s₁ s₂ : LabTriPair N} (hs₁ : s₁ ∈ C) (hs₂ : s₂ ∈ C)
    (hQ₁ : ¬ Q s₁) (hQ₂ : Q s₂) :
    ∃ s ∈ C, ∃ s' ∈ C, SwapPair32 H s s' ∧ ¬ Q s ∧ Q s' := by
  have hreach := hC.hstrong s₁ hs₁ s₂ hs₂
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hQ₁ hQ₂).elim
  | @head a b hab _ ih =>
    have hbC : b ∈ C := hC.hclosed a hs₁ b hab
    by_cases hQb : Q b
    · exact ⟨a, hs₁, b, hbC, hab, hQ₁, hQb⟩
    · exact ih hbC hQb

lemma exists_entry_step {N : ℕ} {H : Digraph (Fin N)}
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {p : Fin 2 × Fin 3} (hp : p ∈ pairChangePos C) {w : Fin N} (hw : w ∈ pairOccSet C p) :
    ∃ s ∈ C, ∃ s' ∈ C,
      SwapPair32 H s s' ∧
      IsBadRow2 H s p.1 (p.2 - 1) w ∧
      s' = replacePairPos s p.1 p.2 w ∧
      H.adj w (s p.1 p.2) := by
  rcases mem_occSet_iff.mp hw with ⟨s₂, hs₂, hs₂w⟩
  have hgt1 : 1 < (pairOccSet C p).card := by have := (Finset.mem_filter.mp hp).2; omega
  obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne hgt1 w
  rcases mem_occSet_iff.mp hu with ⟨s₁, hs₁, hs₁u⟩
  obtain ⟨s, hs, s', hs', hsw, hne, heq⟩ :=
    hC.exists_swap_crossing (Q := fun st => st p.1 p.2 = w) hs₁ hs₂ (by rw [hs₁u]; exact huw) hs₂w
  obtain ⟨hvalid, v, i, j, hbad, rfl⟩ := hsw
  have hpos_eq : p.1 = i ∧ p.2 = j + 1 := by
    by_contra hnp
    simp only [replacePairPos, hnp, ↓reduceIte] at heq
    exact hne heq
  rcases hpos_eq with ⟨hp1, hp2⟩
  have hv_eq : v = w := by simpa [replacePairPos, hp1, hp2] using heq
  subst hv_eq
  have hj_eq : p.2 - 1 = j := by rw [hp2]; fin_cases j <;> decide
  have hw_disp : H.adj v (s p.1 p.2) := by
    rw [hp1, hp2]
    exact hbad.2.2 i (j + 1) (fun h => bd_fin3_add_one_ne j (Prod.mk.inj h).2)
  exact ⟨s, hs, replacePairPos s i (j + 1) v, hs', ⟨hvalid, v, i, j, hbad, rfl⟩,
    by rw [hp1, hj_eq]; exact hbad, by rw [hp1, hp2], hw_disp⟩

lemma occSet_has_cycle {N : ℕ} {H : Digraph (Fin N)}
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {p : Fin 2 × Fin 3} (hp : p ∈ pairChangePos C) :
    ∃ c : List (Fin N), IsDirCycle H c ∧ ∀ v ∈ c, v ∈ pairOccSet C p := by
  have : Nonempty {v : Fin N // v ∈ pairOccSet C p} := by
    obtain ⟨w, hw⟩ := hC.occSet_nonempty p; exact ⟨⟨w, hw⟩⟩
  have hdeg : ∀ w : {v : Fin N // v ∈ pairOccSet C p}, 1 ≤ outDeg (H.induce (pairOccSet C p)) w := fun w => by
    rw [outDeg_induce_eq_filter_card]
    obtain ⟨s, hs, _, _, _, _, _, hw_disp⟩ := hC.exists_entry_step hp w.2
    exact Finset.card_pos.mpr ⟨s p.1 p.2, Finset.mem_filter.mpr
      ⟨mem_occSet_iff.mpr ⟨s, hs, rfl⟩, hw_disp⟩⟩
  obtain ⟨c', hc'⟩ := exists_dirCycle_of_minOutDeg_pos (H.induce (pairOccSet C p)) hdeg
  exact ⟨c'.map Subtype.val, lift_dirCycle_from_induce hc'⟩

lemma occSet_card_ge_three {N : ℕ} {H : Digraph (Fin N)} (hori : IsOriented H)
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {p : Fin 2 × Fin 3} (hp : p ∈ pairChangePos C) :
    3 ≤ (pairOccSet C p).card := by
  obtain ⟨c, hc, hc_in⟩ := hC.occSet_has_cycle hp
  have hlen3 := oriented_dicycle_length_ge_three hori hc
  have hle := Finset.card_le_card (show c.toFinset ⊆ pairOccSet C p from
    fun v hv => hc_in v (List.mem_toFinset.mp hv))
  rw [List.toFinset_card_of_nodup hc.choose_spec.1] at hle; omega

lemma W_miss_P_le_one {N : ℕ} {H : Digraph (Fin N)}
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {w : Fin N} (hw : w ∈ pairChangeVerts C) :
    (pairFixedVerts C \ outNeighbors H w).card ≤ 1 := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
  obtain ⟨s, hs, _, _, _, hbad, _, _⟩ := hC.exists_entry_step hpC hwp
  have hsub : pairFixedVerts C \ outNeighbors H w ⊆ {s p.1 (p.2 - 1)} := by
    intro x hx
    obtain ⟨hxP, hxno⟩ := Finset.mem_sdiff.mp hx
    rcases mem_pairVerts_iff.mp ((hC.pairVerts_between_P_PW hs).1 hxP) with ⟨a, b, rfl⟩
    rw [Finset.mem_singleton]
    by_contra hne
    have hne_pair : (a, b) ≠ (p.1, p.2 - 1) := fun h => hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
    exact hxno (mem_outNeighbors_iff.mpr (hbad.2.2 a b hne_pair))
  exact (Finset.card_le_card hsub).trans (by simp)

lemma W_inNbr_P_le_one {N : ℕ} {H : Digraph (Fin N)} (hori : IsOriented H)
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {w : Fin N} (hw : w ∈ pairChangeVerts C) :
    (inNeighbors H w ∩ pairFixedVerts C).card ≤ 1 := by
  have hsub : inNeighbors H w ∩ pairFixedVerts C ⊆ pairFixedVerts C \ outNeighbors H w := by
    intro x hx
    obtain ⟨hxin, hxP⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxP, fun hxout =>
      hori x w (mem_inNeighbors_iff.mp hxin) (mem_outNeighbors_iff.mp hxout)⟩
  exact (Finset.card_le_card hsub).trans (hC.W_miss_P_le_one hw)

/-- **Fixed-Vertex Exit Identity for `(3, 2)` Pair-Exchange SCCs:**
for a fixed position `(i, j)` with unique occupant `f`, `O_H(f) ∩ W` is empty if `(i, j + 1)`
is fixed and equals `pairOccSet C (i, j + 1)` if `(i, j + 1)` is changing. -/
lemma fixed_outNbr_inter_W {N : ℕ} {H : Digraph (Fin N)} (hori : IsOriented H)
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {i : Fin 2} {j : Fin 3} {f : Fin N} (hf : ∀ s ∈ C, s i j = f) :
    ((i, j + 1) ∈ pairFixedPos C → outNeighbors H f ∩ pairChangeVerts C = ∅) ∧
    ((i, j + 1) ∈ pairChangePos C → outNeighbors H f ∩ pairChangeVerts C = pairOccSet C (i, j + 1)) := by
  have hfw_occ : ∀ w ∈ pairChangeVerts C, H.adj f w → w ∈ pairOccSet C (i, j + 1) := by
    intro w hw hfw
    rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
    obtain ⟨s, hs, _, _, _, hbad, _, _⟩ := hC.exists_entry_step hpC hwp
    have hnot_wf : ¬ H.adj w (s i j) := by rw [hf s hs]; exact hori f w hfw
    have hpair_eq : (i, j) = (p.1, p.2 - 1) := by
      by_contra hne; exact hnot_wf (hbad.2.2 i j hne)
    have hp1 : p.1 = i := (Prod.mk.inj hpair_eq).1.symm
    have hp2 : p.2 = j + 1 := by
      have hsub : p.2 - 1 = j := (Prod.mk.inj hpair_eq).2.symm
      rw [← hsub, bd_fin3_sub_one_add_one]
    have hp_eq : p = (i, j + 1) := Prod.ext hp1 hp2
    rwa [hp_eq] at hwp
  constructor
  · intro hnextF
    ext w; simp only [Finset.mem_inter, mem_outNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
    intro hfw hwW
    have hwP : w ∈ pairFixedVerts C := Finset.mem_biUnion.mpr ⟨(i, j + 1), hnextF, hfw_occ w hwW hfw⟩
    exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hwP hwW
  · intro hnextC
    ext w; simp only [Finset.mem_inter, mem_outNeighbors_iff]
    constructor
    · rintro ⟨hfw, hwW⟩; exact hfw_occ w hwW hfw
    · intro hw_occ
      rcases mem_occSet_iff.mp hw_occ with ⟨s, hs, rfl⟩
      exact ⟨by rw [← hf s hs]; exact (hC.hvalid s hs).2 i j,
        Finset.mem_biUnion.mpr ⟨(i, j + 1), hnextC, hw_occ⟩⟩

end IsTerminalPairExchangeSCC

/-- **Theorem 4(b) (`(3, 2)` Triangle-Exchange Termination/Periodicity Dichotomy, All `N`):**
From any valid labeled pair `s₀` of two vertex-disjoint directed triangles in a `MinCEK4 N H`,
reaching a sink strong component of the `(3, 2)` pair-exchange state graph yields either:
- **Outcome 1 (Fixed Point):** a valid pair `s` reachable from `s₀` with ZERO bad degree-2 rows
  (`∀ i j v, ¬ IsBadRow2 H s i j v`) and `1 ≤ |U_H(T_0) ∩ U_H(T_1)| ≤ 3`; OR
- **Outcome 2 (Periodic `(3, 2)` SCC):** a nontrivial terminal `(3, 2)` exchange SCC `C` reachable
  from `s₀` where every changing position has a directed cycle in its occupant set, every `w ∈ W`
  satisfies `|I_H(w) ∩ P| ≤ 1`, and the Fixed-Vertex Exit Identity holds on every fixed position. -/
theorem minCEK4_nuTriTwo_exchange_dichotomy {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s₀ : LabTriPair N} (hs₀ : IsLabDisjPair H s₀) :
    (∃ s : LabTriPair N,
      Relation.ReflTransGen (SwapPair32 H) s₀ s ∧
      IsLabDisjPair H s ∧
      (∀ (i : Fin 2) (j : Fin 3) (v : Fin N), ¬ IsBadRow2 H s i j v) ∧
      1 ≤ (univPreds H (pairTriVerts s 0) ∩ univPreds H (pairTriVerts s 1)).card ∧
      (univPreds H (pairTriVerts s 0) ∩ univPreds H (pairTriVerts s 1)).card ≤ 3) ∨
    (∃ C : Finset (LabTriPair N),
      IsTerminalPairExchangeSCC H C ∧
      (∃ s ∈ C, Relation.ReflTransGen (SwapPair32 H) s₀ s) ∧
      (∀ p ∈ pairChangePos C, ∃ c : List (Fin N), IsDirCycle H c ∧ ∀ v ∈ c, v ∈ pairOccSet C p) ∧
      (∀ w ∈ pairChangeVerts C, (inNeighbors H w ∩ pairFixedVerts C).card ≤ 1) ∧
      (∀ (i : Fin 2) (j : Fin 3) (f : Fin N), (∀ s ∈ C, s i j = f) →
        ((i, j + 1) ∈ pairFixedPos C → outNeighbors H f ∩ pairChangeVerts C = ∅) ∧
        ((i, j + 1) ∈ pairChangePos C → outNeighbors H f ∩ pairChangeVerts C = pairOccSet C (i, j + 1)))) := by
  let Reach := {s : LabTriPair N // Relation.ReflTransGen (SwapPair32 H) s₀ s}
  let G : Digraph Reach :=
    { adj := fun a b => SwapPair32 H a.1 b.1
      loopless := fun a h => swapPair32_ne h rfl }
  have : Nonempty Reach := ⟨⟨s₀, Relation.ReflTransGen.refl⟩⟩
  have hvalid_reach : ∀ a : Reach, IsLabDisjPair H a.1 := by
    intro ⟨s, hs⟩
    induction hs with
    | refl => exact hs₀
    | tail _ hstep _ => exact swapPair32_preserves_valid hstep
  have hG_reaches_lift : ∀ {a b : Reach}, G.Reaches a b → Relation.ReflTransGen (SwapPair32 H) a.1 b.1 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head x y hxy _ ih => exact Relation.ReflTransGen.head hxy ih
  obtain ⟨u, hu_closed⟩ := exists_sink_scc G
  let C : Finset (LabTriPair N) := (scc G u).image Subtype.val
  have hu_mem : u ∈ scc G u := mem_scc_iff.mpr (stronglyReachable_refl G u)
  have huC : u.1 ∈ C := Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
  by_cases hC1 : C.card = 1
  · left
    have hno_swap : ∀ s' : LabTriPair N, ¬ SwapPair32 H u.1 s' := by
      intro s' hsw
      let b : Reach := ⟨s', u.2.trans (Relation.ReflTransGen.single hsw)⟩
      have hbC : s' ∈ C := Finset.mem_image.mpr ⟨b, hu_closed u hu_mem b hsw, rfl⟩
      exact swapPair32_ne hsw (Finset.card_le_one.mp hC1.le u.1 huC s' hbC)
    have hu_val : IsLabDisjPair H u.1 := hvalid_reach u
    have hno_bad : ∀ (i : Fin 2) (j : Fin 3) (v : Fin N), ¬ IsBadRow2 H u.1 i j v :=
      fun i j v hbad => hno_swap (replacePairPos u.1 i (j + 1) v) ⟨hu_val, v, i, j, hbad, rfl⟩
    have ht0 := isLabDisjPair_tri_isDirTriangle hu_val 0 0
    have ht1 := isLabDisjPair_tri_isDirTriangle hu_val 1 0
    have h01_disj : Disjoint (pairTriVerts u.1 0) (pairTriVerts u.1 1) :=
      isLabDisjPair_triVerts_disjoint hu_val (by decide)
    have hW_le3 : (univPreds H (pairTriVerts u.1 0) ∩ univPreds H (pairTriVerts u.1 1)).card ≤ 3 := by
      rw [pairTriVerts_eq_triple u.1 0 0, pairTriVerts_eq_triple u.1 1 0] at h01_disj ⊢
      exact (minCEK4_double_dominator_in_Y_and_card_le_three hCE ht0 ht1 h01_disj).2
    have hW_ge1 : 1 ≤ (univPreds H (pairTriVerts u.1 0) ∩ univPreds H (pairTriVerts u.1 1)).card := by
      have hset0 : ([u.1 0 0, u.1 0 1, u.1 0 2] : List (Fin N)).toFinset = pairTriVerts u.1 0 := by
        rw [pairTriVerts_eq_triple u.1 0 0]; ext x; simp
      have hset1 : ([u.1 1 0, u.1 1 1, u.1 1 2] : List (Fin N)).toFinset = pairTriVerts u.1 1 := by
        rw [pairTriVerts_eq_triple u.1 1 0]; ext x; simp
      have hdisj_list : ∀ v : Fin N, v ∈ ([u.1 0 0, u.1 0 1, u.1 0 2] : List (Fin N)) →
          v ∉ [u.1 1 0, u.1 1 1, u.1 1 2] := fun v h1 h2 =>
        Finset.disjoint_left.mp h01_disj (hset0 ▸ List.mem_toFinset.mpr h1) (hset1 ▸ List.mem_toFinset.mpr h2)
      have hun_eq : ([u.1 0 0, u.1 0 1, u.1 0 2] : List (Fin N)).toFinset ∪
          ([u.1 1 0, u.1 1 1, u.1 1 2] : List (Fin N)).toFinset = pairVerts u.1 := by
        rw [hset0, hset1, pairVerts_eq_union]
      have hRne : (Finset.univ \ (([u.1 0 0, u.1 0 1, u.1 0 2] : List (Fin N)).toFinset ∪
          ([u.1 1 0, u.1 1 1, u.1 1 2] : List (Fin N)).toFinset)).Nonempty := by
        rw [hun_eq, ← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, isLabDisjPair_pairVerts_card hu_val]
        have := hCE.card_ge_fifteen; omega
      obtain ⟨z, hz_not, hcase⟩ := minCEK4_two_cycle_inCycle_test hCE ht0.isDirCycle ht1.isDirCycle hdisj_list hRne
      have h01 : (0 : Fin 3) + 1 = 1 := rfl
      have h02 : (0 : Fin 3) + 2 = 2 := rfl
      simp only [h01, h02] at hz_not hcase
      rw [hun_eq] at hz_not hcase
      rcases hcase with h6 | ⟨h5, p, hpP, hpz⟩
      · have heq : (pairVerts u.1).filter (fun q => H.adj z q) = pairVerts u.1 :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [isLabDisjPair_pairVerts_card hu_val]; exact h6)
        refine Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨mem_univPreds_iff.mpr fun x hx => ?_,
          mem_univPreds_iff.mpr fun x hx => ?_⟩⟩
        · exact (Finset.mem_filter.mp (heq.symm ▸ (pairVerts_eq_union u.1 ▸ Finset.mem_union_left _ hx))).2
        · exact (Finset.mem_filter.mp (heq.symm ▸ (pairVerts_eq_union u.1 ▸ Finset.mem_union_right _ hx))).2
      · exfalso
        rcases mem_pairVerts_iff.mp hpP with ⟨i, j, rfl⟩
        have hsub_er : (pairVerts u.1).filter (fun q => H.adj z q) ⊆ (pairVerts u.1).erase (u.1 i j) :=
          fun q hq => Finset.mem_erase.mpr
            ⟨fun h => hCE.oriented _ _ hpz (h ▸ (Finset.mem_filter.mp hq).2), (Finset.mem_filter.mp hq).1⟩
        have heq_er : (pairVerts u.1).filter (fun q => H.adj z q) = (pairVerts u.1).erase (u.1 i j) :=
          Finset.eq_of_subset_of_card_le hsub_er
            (by rw [Finset.card_erase_of_mem (mem_pairVerts_iff.mpr ⟨i, j, rfl⟩),
                isLabDisjPair_pairVerts_card hu_val, h5])
        refine hno_bad i j z ⟨hz_not, hpz, fun a b hab => ?_⟩
        have hne_v : u.1 a b ≠ u.1 i j := fun h => hab (hu_val.1 h)
        exact (Finset.mem_filter.mp (heq_er.symm ▸ Finset.mem_erase.mpr
          ⟨hne_v, mem_pairVerts_iff.mpr ⟨a, b, rfl⟩⟩)).2
    exact ⟨u.1, u.2, hu_val, hno_bad, hW_ge1, hW_le3⟩
  · right
    have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨u.1, huC⟩
    have hC : IsTerminalPairExchangeSCC H C :=
      { hcard := by omega
        hvalid := fun s hs => by rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩; exact hvalid_reach a
        hstrong := fun s hs t ht => by
          rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
          exact hG_reaches_lift ((stronglyReachable_trans (stronglyReachable_symm (mem_scc_iff.mp ha))
            (mem_scc_iff.mp hb)).1)
        hclosed := fun s hs s' hsw => by
          rcases Finset.mem_image.mp hs with ⟨a, ha, rfl⟩
          let b : Reach := ⟨s', a.2.trans (Relation.ReflTransGen.single hsw)⟩
          exact Finset.mem_image.mpr ⟨b, hu_closed a ha b hsw, rfl⟩ }
    exact ⟨C, hC, ⟨u.1, huC, u.2⟩,
      fun p hp => hC.occSet_has_cycle hp,
      fun w hw => hC.W_inNbr_P_le_one hCE.oriented hw,
      fun i j f hf => hC.fixed_outNbr_inter_W hCE.oriented hf⟩

/-- **Theorem 4(b) — Profile `(3, 2)` Lock:**
In a periodic `(3, 2)` exchange SCC with triangle `i₀` fully fixed (`A`) and triangle `i₁` having
`(i₁, j₁) = r`, `(i₁, j₁ + 1) = f` fixed and `(i₁, j₁ + 2)` changing, `W` is a `3`-vertex directed
triangle disjoint from `A` with `W → A` completely, `f → W`, and for every `w ∈ W`,
`univPreds H {r, f, w} ⊆ pairOutsideVerts C` with `5 ≤ (univPreds H {r, f, w}).card`. -/
theorem pair_scc_profile_32_lock {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {s₀ : LabTriPair N} (hs₀ : s₀ ∈ C)
    {i₀ i₁ : Fin 2} {j₁ : Fin 3} (h01 : i₀ ≠ i₁)
    (hi₀ : ∀ j : Fin 3, (i₀, j) ∈ pairFixedPos C)
    (hr_fix : (i₁, j₁) ∈ pairFixedPos C) (hf_fix : (i₁, j₁ + 1) ∈ pairFixedPos C)
    (ha_chg : (i₁, j₁ + 2) ∈ pairChangePos C) :
    let A := pairTriVerts s₀ i₀
    let r := s₀ i₁ j₁
    let f := s₀ i₁ (j₁ + 1)
    let W := pairChangeVerts C
    (∃ w₁ w₂ w₃ : Fin N, IsDirTriangle H w₁ w₂ w₃ ∧ W = {w₁, w₂, w₃}) ∧
    Disjoint W A ∧
    (∀ w ∈ W, ∀ a ∈ A, H.adj w a) ∧
    (∀ w ∈ W, H.adj f w) ∧
    (∀ w ∈ W, univPreds H {r, f, w} ⊆ pairOutsideVerts C ∧ 5 ≤ (univPreds H {r, f, w}).card) := by
  intro A r f W
  have hr_eq : ∀ s ∈ C, s i₁ j₁ = r := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁)).mp hr_fix
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf_eq : ∀ s ∈ C, s i₁ (j₁ + 1) = f := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁ + 1)).mp hf_fix
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hA_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₀ j = s₀ i₀ j := fun j s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j)
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hW_eq_occ : W = pairOccSet C (i₁, j₁ + 2) := by
    ext w; simp only [W, pairChangeVerts, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a, b⟩, habC, hwo⟩
      have ha1 : a = i₁ := by
        by_contra hne
        have ha0 : a = i₀ := by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases a <;> simp_all
        exact Finset.disjoint_left.mp (pairFixedPos_disjoint_pairChangePos C) (ha0 ▸ hi₀ b) habC
      subst ha1
      have hb2 : b = j₁ + 2 := by
        by_contra hne
        rcases bd_fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
        · exact Finset.disjoint_left.mp (pairFixedPos_disjoint_pairChangePos C) hr_fix habC
        · exact Finset.disjoint_left.mp (pairFixedPos_disjoint_pairChangePos C) hf_fix habC
      rwa [hb2] at hwo
    · intro hwo; exact ⟨(i₁, j₁ + 2), ha_chg, hwo⟩
  have hW_hit_rA : ∀ w ∈ W, ∀ x ∈ insert r A, H.adj w x := by
    intro w hw x hx
    rw [hW_eq_occ] at hw
    obtain ⟨s, hs, _, _, _, hbad, _, _⟩ := hC.exists_entry_step ha_chg hw
    have hsub1 : (j₁ + 2 : Fin 3) - 1 = j₁ + 1 := by fin_cases j₁ <;> decide
    rw [hsub1] at hbad
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · rw [← hr_eq s hs]
      exact hbad.2.2 i₁ j₁ (fun h => bd_fin3_add_one_ne j₁ (Prod.mk.inj h).2.symm)
    · rcases mem_pairTriVerts_iff.mp hxA with ⟨j, rfl⟩
      rw [← hA_eq j s hs]
      exact hbad.2.2 i₀ j (fun h => h01 (Prod.mk.inj h).1)
  have hr_notA : r ∉ A :=
    Finset.disjoint_right.mp (isLabDisjPair_triVerts_disjoint (hC.hvalid s₀ hs₀) h01)
      (mem_pairTriVerts_iff.mpr ⟨j₁, rfl⟩)
  have hTarget4 : 4 ≤ (insert r A).card := by
    rw [Finset.card_insert_of_notMem hr_notA, isLabDisjPair_triVerts_card (hC.hvalid s₀ hs₀) i₀]
  have hW_le3 : W.card ≤ 3 := by
    by_contra hgt
    have hW4 : 4 ≤ W.card := by omega
    exact minCEK4_no_K44_on_Y hCE (U := W) (fun w hw => hC.changeVerts_onTriangle hw) hW4 hTarget4 hW_hit_rA
  obtain ⟨c, hc, hc_occ⟩ := hC.occSet_has_cycle ha_chg
  have hlen3 : c.length = 3 := by
    have hge3 := oriented_dicycle_length_ge_three hCE.oriented hc
    have hle := Finset.card_le_card (show c.toFinset ⊆ W from
      fun v hv => hW_eq_occ.symm ▸ hc_occ v (List.mem_toFinset.mp hv))
    rw [List.toFinset_card_of_nodup hc.choose_spec.1] at hle; omega
  obtain ⟨w₁, w₂, w₃, htriW, hceq⟩ := bd_isDirTriangle_of_cycle_len_three hc hlen3
  have hWeq : W = {w₁, w₂, w₃} := by
    rw [← hceq]
    refine (Finset.eq_of_subset_of_card_le
      (fun v hv => hW_eq_occ.symm ▸ hc_occ v (List.mem_toFinset.mp hv)) ?_).symm
    rw [List.toFinset_card_of_nodup hc.choose_spec.1, hlen3]; exact hW_le3
  have hA_sub_P : A ⊆ pairFixedVerts C := fun a ha => by
    rcases mem_pairTriVerts_iff.mp ha with ⟨j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨(i₀, j), hi₀ j, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  have hWA_disj : Disjoint W A := Finset.disjoint_of_subset_right hA_sub_P hC.fixedVerts_disjoint_changeVerts.symm
  have hfW : ∀ w ∈ W, H.adj f w := fun w hw => by
    rw [hW_eq_occ] at hw
    rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hw with ⟨s, hs, rfl⟩
    have h1 := (hC.hvalid s hs).2 i₁ (j₁ + 1)
    rw [hf_eq s hs, bd_fin3_add_one_add_one] at h1; exact h1
  have hP_eq : pairFixedVerts C = A ∪ {r, f} := by
    ext x; simp only [pairFixedVerts, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, A, mem_pairTriVerts_iff]
    constructor
    · rintro ⟨⟨a, b⟩, habF, hxo⟩
      rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hxo with ⟨s, hs, rfl⟩
      by_cases ha0 : a = i₀
      · subst ha0; exact Or.inl ⟨b, (hA_eq b s hs).symm⟩
      · have ha1 : a = i₁ := by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases a <;> simp_all
        subst ha1
        have hb : b = j₁ ∨ b = j₁ + 1 := by
          by_contra hno; push Not at hno
          exact Finset.disjoint_left.mp (pairFixedPos_disjoint_pairChangePos C) habF
            (bd_fin3_eq_add_two_of_ne hno.1 hno.2 ▸ ha_chg)
        rcases hb with rfl | rfl
        · exact Or.inr (Or.inl (hr_eq s hs))
        · exact Or.inr (Or.inr (hf_eq s hs))
    · rintro (⟨j, rfl⟩ | rfl | rfl)
      · exact ⟨(i₀, j), hi₀ j, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
      · exact ⟨(i₁, j₁), hr_fix, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
      · exact ⟨(i₁, j₁ + 1), hf_fix, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  refine ⟨⟨w₁, w₂, w₃, htriW, hWeq⟩, hWA_disj,
    fun w hw a ha => hW_hit_rA w hw a (Finset.mem_insert_of_mem ha), hfW, fun w hw => ?_⟩
  have htri_rfw : IsDirTriangle H r f w := by
    rw [hW_eq_occ] at hw
    rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hw with ⟨s, hs, rfl⟩
    have h0 := isLabDisjPair_tri_isDirTriangle (hC.hvalid s hs) i₁ j₁
    rwa [hr_eq s hs, hf_eq s hs] at h0
  refine ⟨fun u hu => ?_, minCEK4_univPreds_triangle_ge_five hCE htri_rfw⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huPW => ?_⟩
  rcases Finset.mem_union.mp huPW with huP | huW
  · rw [hP_eq] at huP
    rcases Finset.mem_union.mp huP with huA | hurf
    · exact hCE.oriented w u (hW_hit_rA w hw u (Finset.mem_insert_of_mem huA))
        ((mem_univPreds_iff.mp hu) w (by simp))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hurf
      rcases hurf with rfl | rfl
      · exact H.loopless r ((mem_univPreds_iff.mp hu) r (by simp))
      · exact H.loopless f ((mem_univPreds_iff.mp hu) f (by simp))
  · exact hCE.oriented f u (hfW u huW) ((mem_univPreds_iff.mp hu) f (by simp))

/-- **Theorem 4(b) — Profile `(3, 1)` Lock (under `ν_Δ = 2`):**
In a periodic `(3, 2)` exchange SCC with `¬ ∃ t : LabTriTriple N, IsLabDisjTriple H t`, triangle
`i₀` fully fixed (`A`), triangle `i₁` having `(i₁, j₁) = f` fixed and `O₁ = occ(i₁, j₁ + 1)`,
`O₂ = occ(i₁, j₁ + 2)` changing:
- `Disjoint O₁ O₂` and `W = O₁ ∪ O₂`;
- `O₂` is a directed triangle disjoint from `A`;
- `O₁` contains a directed cycle `C₁` of length `≥ 4`, `4 ≤ O₁.card ≤ 7`, and `univ \ (A ∪ O₂ ∪ C₁)`
  is acyclic;
- every `b₂ ∈ O₂` receives at most `3` arcs from `O₁`. -/
theorem pair_scc_profile_31_lock {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (hnu2 : ¬ ∃ t : LabTriTriple N, IsLabDisjTriple H t)
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {s₀ : LabTriPair N} (hs₀ : s₀ ∈ C)
    {i₀ i₁ : Fin 2} {j₁ : Fin 3} (h01 : i₀ ≠ i₁)
    (hi₀ : ∀ j : Fin 3, (i₀, j) ∈ pairFixedPos C)
    (hf_fix : (i₁, j₁) ∈ pairFixedPos C)
    (h1_chg : (i₁, j₁ + 1) ∈ pairChangePos C)
    (h2_chg : (i₁, j₁ + 2) ∈ pairChangePos C) :
    let A := pairTriVerts s₀ i₀
    let O₁ := pairOccSet C (i₁, j₁ + 1)
    let O₂ := pairOccSet C (i₁, j₁ + 2)
    Disjoint O₁ O₂ ∧
    pairChangeVerts C = O₁ ∪ O₂ ∧
    (∃ x y z : Fin N, IsDirTriangle H x y z ∧ O₂ = {x, y, z}) ∧
    Disjoint O₂ A ∧
    4 ≤ O₁.card ∧ O₁.card ≤ 7 ∧
    (∃ C₁ : List (Fin N), IsDirCycle H C₁ ∧ 4 ≤ C₁.length ∧ (∀ v ∈ C₁, v ∈ O₁) ∧
      AcyclicOn H (Finset.univ \ (A ∪ O₂ ∪ C₁.toFinset))) ∧
    (∀ b₂ ∈ O₂, (O₁.filter fun b₁ => H.adj b₁ b₂).card ≤ 3) := by
  intro A O₁ O₂
  set f := s₀ i₁ j₁
  have hf_eq : ∀ s ∈ C, s i₁ j₁ = f := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁)).mp hf_fix
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hA_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₀ j = s₀ i₀ j := fun j s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j)
    exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf_O₁ : ∀ w ∈ O₁, H.adj f w := fun w hw => by
    rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hw with ⟨s, hs, rfl⟩
    have h1 := (hC.hvalid s hs).2 i₁ j₁; rwa [hf_eq s hs] at h1
  have hO₂_f : ∀ w ∈ O₂, H.adj w f := fun w hw => by
    rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hw with ⟨s, hs, rfl⟩
    have h1 := (hC.hvalid s hs).2 i₁ (j₁ + 2)
    rwa [bd_fin3_add_two_add_one, hf_eq s hs] at h1
  have hO12_disj : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hCE.oriented f w (hf_O₁ w h1) (hO₂_f w h2)
  have hW_eq : pairChangeVerts C = O₁ ∪ O₂ := by
    ext w; simp only [pairChangeVerts, Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨a, b⟩, habC, hwo⟩
      have ha1 : a = i₁ := by
        by_contra hne
        have ha0 : a = i₀ := by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases a <;> simp_all
        exact Finset.disjoint_left.mp (pairFixedPos_disjoint_pairChangePos C) (ha0 ▸ hi₀ b) habC
      subst ha1
      have hbne : b ≠ j₁ := fun h =>
        Finset.disjoint_left.mp (pairFixedPos_disjoint_pairChangePos C) (h ▸ hf_fix) habC
      rcases bd_fin3_eq_add_one_or_add_two hbne with rfl | rfl
      · exact Or.inl hwo
      · exact Or.inr hwo
    · rintro (h1 | h2)
      · exact ⟨(i₁, j₁ + 1), h1_chg, h1⟩
      · exact ⟨(i₁, j₁ + 2), h2_chg, h2⟩
  have hO₂_hit_fA : ∀ w ∈ O₂, ∀ x ∈ insert f A, H.adj w x := by
    intro w hw x hx
    obtain ⟨s, hs, _, _, _, hbad, _, _⟩ := hC.exists_entry_step h2_chg hw
    have hsub1 : (j₁ + 2 : Fin 3) - 1 = j₁ + 1 := by fin_cases j₁ <;> decide
    rw [hsub1] at hbad
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact hO₂_f w hw
    · rcases mem_pairTriVerts_iff.mp hxA with ⟨j, rfl⟩
      rw [← hA_eq j s hs]
      exact hbad.2.2 i₀ j (fun h => h01 (Prod.mk.inj h).1)
  have hf_notA : f ∉ A :=
    Finset.disjoint_right.mp (isLabDisjPair_triVerts_disjoint (hC.hvalid s₀ hs₀) h01)
      (mem_pairTriVerts_iff.mpr ⟨j₁, rfl⟩)
  have hTarget4 : 4 ≤ (insert f A).card := by
    rw [Finset.card_insert_of_notMem hf_notA, isLabDisjPair_triVerts_card (hC.hvalid s₀ hs₀) i₀]
  have hO₂_Y : ∀ w ∈ O₂, OnTriangle H w := fun w hw =>
    hC.changeVerts_onTriangle (hW_eq.symm ▸ Finset.mem_union_right _ hw)
  have hO₂_le3 : O₂.card ≤ 3 := by
    by_contra hgt
    exact minCEK4_no_K44_on_Y hCE hO₂_Y (by omega) hTarget4 hO₂_hit_fA
  obtain ⟨c₂, hc₂, hc₂_in⟩ := hC.occSet_has_cycle h2_chg
  have hlen2 : c₂.length = 3 := by
    have hge3 := oriented_dicycle_length_ge_three hCE.oriented hc₂
    have hle := Finset.card_le_card (show c₂.toFinset ⊆ O₂ from
      fun v hv => hc₂_in v (List.mem_toFinset.mp hv))
    rw [List.toFinset_card_of_nodup hc₂.choose_spec.1] at hle; omega
  obtain ⟨x, y, z, htri₂, hc₂eq⟩ := bd_isDirTriangle_of_cycle_len_three hc₂ hlen2
  have hO₂_eq : O₂ = {x, y, z} := by
    rw [← hc₂eq]
    refine (Finset.eq_of_subset_of_card_le (fun v hv => hc₂_in v (List.mem_toFinset.mp hv)) ?_).symm
    rw [List.toFinset_card_of_nodup hc₂.choose_spec.1, hlen2]; exact hO₂_le3
  have hA_sub_P : A ⊆ pairFixedVerts C := fun a ha => by
    rcases mem_pairTriVerts_iff.mp ha with ⟨j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨(i₀, j), hi₀ j, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  have hO₂_disj_A : Disjoint O₂ A :=
    Finset.disjoint_of_subset_left (show O₂ ⊆ pairChangeVerts C from by rw [hW_eq]; exact Finset.subset_union_right)
      (Finset.disjoint_of_subset_right hA_sub_P hC.fixedVerts_disjoint_changeVerts.symm)
  have hO₁_disj_A : Disjoint O₁ A :=
    Finset.disjoint_of_subset_left (show O₁ ⊆ pairChangeVerts C from by rw [hW_eq]; exact Finset.subset_union_left)
      (Finset.disjoint_of_subset_right hA_sub_P hC.fixedVerts_disjoint_changeVerts.symm)
  obtain ⟨C₁, hC₁, hC₁_in⟩ := hC.occSet_has_cycle h1_chg
  have hC₁_len4 : 4 ≤ C₁.length := by
    have hge3 := oriented_dicycle_length_ge_three hCE.oriented hC₁
    by_contra hlt4
    have hlen3 : C₁.length = 3 := by omega
    obtain ⟨u₁, u₂, u₃, htri₁, hC₁eq⟩ := bd_isDirTriangle_of_cycle_len_three hC₁ hlen3
    have hsubO₁ : ({u₁, u₂, u₃} : Finset (Fin N)) ⊆ O₁ := fun v hv => hC₁_in v (List.mem_toFinset.mp (hC₁eq.symm ▸ hv))
    have htA := isLabDisjPair_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₀ 0
    have hAeq : A = {s₀ i₀ 0, s₀ i₀ 1, s₀ i₀ 2} := pairTriVerts_eq_triple s₀ i₀ 0
    exact hnu2 (bd_exists_labTriTriple_of_three_disjoint_triangles htA htri₂ htri₁
      (hAeq ▸ hO₂_eq ▸ hO₂_disj_A.symm)
      (hAeq ▸ (Finset.disjoint_of_subset_left hsubO₁ hO₁_disj_A).symm)
      (hO₂_eq ▸ Finset.disjoint_of_subset_right hsubO₁ hO12_disj.symm))
  have hO₁_ge4 : 4 ≤ O₁.card := by
    have hle := Finset.card_le_card (show C₁.toFinset ⊆ O₁ from fun v hv => hC₁_in v (List.mem_toFinset.mp hv))
    rw [List.toFinset_card_of_nodup hC₁.choose_spec.1] at hle; omega
  have hO₁_le7 : O₁.card ≤ 7 := by
    have hsub : O₁ ⊆ outNeighbors H f := fun w hw => mem_outNeighbors_iff.mpr (hf_O₁ w hw)
    exact (Finset.card_le_card hsub).trans (by rw [card_outNeighbors, hCE.out_regular_seven f])
  have hrem_acyc : AcyclicOn H (Finset.univ \ (A ∪ O₂ ∪ C₁.toFinset)) := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcR
    have htA := isLabDisjPair_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₀ 0
    have hAeq : A = {s₀ i₀ 0, s₀ i₀ 1, s₀ i₀ 2} := pairTriVerts_eq_triple s₀ i₀ 0
    refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad htA.isDirCycle htri₂.isDirCycle hC₁ hc
      ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals intro v h1 h2
    · exact Finset.disjoint_left.mp hO₂_disj_A (by rw [hO₂_eq]; simpa using h2) (by rw [hAeq]; simpa using h1)
    · exact Finset.disjoint_left.mp hO₁_disj_A (hC₁_in v h2) (by rw [hAeq]; simpa using h1)
    · exact (Finset.mem_sdiff.mp (hcR v h2)).2 (Finset.mem_union_left _ (Finset.mem_union_left _
        (by rw [hAeq]; simpa using h1)))
    · exact Finset.disjoint_left.mp hO12_disj (hC₁_in v h2) (by rw [hO₂_eq]; simpa using h1)
    · exact (Finset.mem_sdiff.mp (hcR v h2)).2 (Finset.mem_union_left _ (Finset.mem_union_right _
        (by rw [hO₂_eq]; simpa using h1)))
    · exact (Finset.mem_sdiff.mp (hcR v h2)).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr h1))
  have hO₁_to_O₂_le3 : ∀ b₂ ∈ O₂, (O₁.filter fun b₁ => H.adj b₁ b₂).card ≤ 3 := by
    intro b₂ hb₂
    by_contra hgt
    have hb₂_notA : b₂ ∉ A := Finset.disjoint_left.mp hO₂_disj_A hb₂
    have hV4 : 4 ≤ (insert b₂ A).card := by
      rw [Finset.card_insert_of_notMem hb₂_notA, isLabDisjPair_triVerts_card (hC.hvalid s₀ hs₀) i₀]
    have hU4 : 4 ≤ (O₁.filter fun b₁ => H.adj b₁ b₂).card := by omega
    refine minCEK4_no_K44_on_Y hCE (U := O₁.filter fun b₁ => H.adj b₁ b₂)
      (fun b₁ hb₁ => hC.changeVerts_onTriangle (hW_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hb₁).1))
      hU4 hV4 fun b₁ hb₁ v hv => ?_
    obtain ⟨hb₁O₁, hb₁b₂⟩ := Finset.mem_filter.mp hb₁
    rcases Finset.mem_insert.mp hv with rfl | hvA
    · exact hb₁b₂
    · obtain ⟨s, hs, _, _, _, hbad, _, _⟩ := hC.exists_entry_step h1_chg hb₁O₁
      rcases mem_pairTriVerts_iff.mp hvA with ⟨j, rfl⟩
      rw [← hA_eq j s hs]
      exact hbad.2.2 i₀ j (fun h => h01 (Prod.mk.inj h).1)
  exact ⟨hO12_disj, hW_eq, ⟨x, y, z, htri₂, hO₂_eq⟩, hO₂_disj_A, hO₁_ge4, hO₁_le7,
    ⟨C₁, hC₁, hC₁_len4, hC₁_in, hrem_acyc⟩, hO₁_to_O₂_le3⟩

/-- **Theorem 4(b) — Profile `(2, 2)` Lock (under `ν_Δ = 2`):**
In a periodic `(3, 2)` exchange SCC with `¬ ∃ t : LabTriTriple N, IsLabDisjTriple H t`, where
triangle `0` has `(0, j₀), (0, j₀ + 1)` fixed and `O₁ = occ(0, j₀ + 2)` changing, and triangle `1`
has `(1, j₁), (1, j₁ + 1)` fixed and `O₂ = occ(1, j₁ + 2)` changing:
- `Disjoint O₁ O₂`;
- at least one of `O₁, O₂` equals the vertex set of an induced (chordless) directed cycle;
- for every `a ∈ O₁` and `b ∈ O₂`, `H.induce (pairChangeVerts C \ {a, b})` is triangle-free. -/
theorem pair_scc_profile_22_lock {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    (hnu2 : ¬ ∃ t : LabTriTriple N, IsLabDisjTriple H t)
    {C : Finset (LabTriPair N)} (hC : IsTerminalPairExchangeSCC H C)
    {s₀ : LabTriPair N} (hs₀ : s₀ ∈ C)
    {j₀ j₁ : Fin 3}
    (hr₀ : (0, j₀) ∈ pairFixedPos C) (hf₀ : (0, j₀ + 1) ∈ pairFixedPos C)
    (ha₀ : (0, j₀ + 2) ∈ pairChangePos C)
    (hr₁ : (1, j₁) ∈ pairFixedPos C) (hf₁ : (1, j₁ + 1) ∈ pairFixedPos C)
    (ha₁ : (1, j₁ + 2) ∈ pairChangePos C) :
    let O₁ := pairOccSet C (0, j₀ + 2)
    let O₂ := pairOccSet C (1, j₁ + 2)
    Disjoint O₁ O₂ ∧
    ((∃ C₁ : List (Fin N), IsInducedDirCycle H C₁ ∧ C₁.toFinset = O₁) ∨
     (∃ C₂ : List (Fin N), IsInducedDirCycle H C₂ ∧ C₂.toFinset = O₂)) ∧
    (∀ a ∈ O₁, ∀ b ∈ O₂, IsTriangleFree (H.induce (pairChangeVerts C \ ({a, b} : Finset (Fin N))))) := by
  intro O₁ O₂
  set r₀ := s₀ 0 j₀; set f₀ := s₀ 0 (j₀ + 1)
  set r₁ := s₀ 1 j₁; set f₁ := s₀ 1 (j₁ + 1)
  have hr₀_eq : ∀ s ∈ C, s 0 j₀ = r₀ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (0, j₀)).mp hr₀; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf₀_eq : ∀ s ∈ C, s 0 (j₀ + 1) = f₀ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (0, j₀ + 1)).mp hf₀; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hr₁_eq : ∀ s ∈ C, s 1 j₁ = r₁ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (1, j₁)).mp hr₁; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf₁_eq : ∀ s ∈ C, s 1 (j₁ + 1) = f₁ := fun s hs => by
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (1, j₁ + 1)).mp hf₁; exact (hy s hs).trans (hy s₀ hs₀).symm
  have hf01_ne : f₀ ≠ f₁ := fun h => by
    have := (Prod.mk.inj ((hC.hvalid s₀ hs₀).1 h)).1; cases this
  have hO12_disj : Disjoint O₁ O₂ := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have hwW : w ∈ pairChangeVerts C := Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, hw1⟩
    have hf₀w : H.adj f₀ w := by
      rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hw1 with ⟨s, hs, rfl⟩
      have h := (hC.hvalid s hs).2 0 (j₀ + 1); rwa [hf₀_eq s hs, bd_fin3_add_one_add_one] at h
    have hf₁w : H.adj f₁ w := by
      rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hw2 with ⟨s, hs, rfl⟩
      have h := (hC.hvalid s hs).2 1 (j₁ + 1); rwa [hf₁_eq s hs, bd_fin3_add_one_add_one] at h
    have hsub : ({f₀, f₁} : Finset (Fin N)) ⊆ inNeighbors H w ∩ pairFixedVerts C := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hf₀w,
          Finset.mem_biUnion.mpr ⟨(0, j₀ + 1), hf₀, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩⟩
      · exact Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hf₁w,
          Finset.mem_biUnion.mpr ⟨(1, j₁ + 1), hf₁, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩⟩
    have hle := (Finset.card_le_card hsub).trans (hC.W_inNbr_P_le_one hCE.oriented hwW)
    rw [Finset.card_pair hf01_ne] at hle; omega
  have htri_a : ∀ a ∈ O₁, IsDirTriangle H r₀ f₀ a := fun a ha => by
    rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp ha with ⟨s, hs, rfl⟩
    have h := isLabDisjPair_tri_isDirTriangle (hC.hvalid s hs) 0 j₀
    rwa [hr₀_eq s hs, hf₀_eq s hs] at h
  have htri_b : ∀ b ∈ O₂, IsDirTriangle H r₁ f₁ b := fun b hb => by
    rcases IsTerminalPairExchangeSCC.mem_occSet_iff.mp hb with ⟨s, hs, rfl⟩
    have h := isLabDisjPair_tri_isDirTriangle (hC.hvalid s hs) 1 j₁
    rwa [hr₁_eq s hs, hf₁_eq s hs] at h
  have hrf_in_P : ∀ x ∈ ({r₀, f₀, r₁, f₁} : Finset (Fin N)), x ∈ pairFixedVerts C := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨(0, j₀), hr₀, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(0, j₀ + 1), hf₀, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(1, j₁), hr₁, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(1, j₁ + 1), hf₁, IsTerminalPairExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  have h01_Pdisj : Disjoint ({r₀, f₀} : Finset (Fin N)) {r₁, f₁} := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      exact (by cases (Prod.mk.inj ((hC.hvalid s₀ hs₀).1 h)).1)
  obtain ⟨c₁, hc₁, hc₁_in⟩ := hC.occSet_has_cycle ha₀
  obtain ⟨C₁, hC₁_ind, hC₁_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₁
  have hC₁_O₁ : C₁.toFinset ⊆ O₁ := fun v hv => hc₁_in v (hC₁_sub v (List.mem_toFinset.mp hv))
  obtain ⟨c₂, hc₂, hc₂_in⟩ := hC.occSet_has_cycle ha₁
  obtain ⟨C₂, hC₂_ind, hC₂_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₂
  have hC₂_O₂ : C₂.toFinset ⊆ O₂ := fun v hv => hc₂_in v (hC₂_sub v (List.mem_toFinset.mp hv))
  have hchord : (∃ K : List (Fin N), IsInducedDirCycle H K ∧ K.toFinset = O₁) ∨
      (∃ K : List (Fin N), IsInducedDirCycle H K ∧ K.toFinset = O₂) := by
    by_cases h1 : O₁ \ C₁.toFinset = ∅
    · exact Or.inl ⟨C₁, hC₁_ind, Finset.Subset.antisymm hC₁_O₁ (Finset.sdiff_eq_empty_iff_subset.mp h1)⟩
    · by_cases h2 : O₂ \ C₂.toFinset = ∅
      · exact Or.inr ⟨C₂, hC₂_ind, Finset.Subset.antisymm hC₂_O₂ (Finset.sdiff_eq_empty_iff_subset.mp h2)⟩
      · exfalso
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h1
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h2
        obtain ⟨haO₁, ha_notC₁⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hbO₂, hb_notC₂⟩ := Finset.mem_sdiff.mp hb
        refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hC₁_ind.1 hC₂_ind.1
          (htri_a a haO₁).isDirCycle (htri_b b hbO₂).isDirCycle ?_ ?_ ?_ ?_ ?_ ?_)
        all_goals intro v hv1 hv2
        · exact Finset.disjoint_left.mp hO12_disj (hC₁_O₁ (List.mem_toFinset.mpr hv1))
            (hC₂_O₂ (List.mem_toFinset.mpr hv2))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P r₀ (by simp)) (Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, hC₁_O₁ (List.mem_toFinset.mpr hv1)⟩)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P f₀ (by simp)) (Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, hC₁_O₁ (List.mem_toFinset.mpr hv1)⟩)
          · exact ha_notC₁ (List.mem_toFinset.mpr hv1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P r₁ (by simp)) (Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, hC₁_O₁ (List.mem_toFinset.mpr hv1)⟩)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P f₁ (by simp)) (Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, hC₁_O₁ (List.mem_toFinset.mpr hv1)⟩)
          · exact Finset.disjoint_left.mp hO12_disj (hC₁_O₁ (List.mem_toFinset.mpr hv1)) hbO₂
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P r₀ (by simp)) (Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hC₂_O₂ (List.mem_toFinset.mpr hv1)⟩)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P f₀ (by simp)) (Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hC₂_O₂ (List.mem_toFinset.mpr hv1)⟩)
          · exact Finset.disjoint_left.mp hO12_disj haO₁ (hC₂_O₂ (List.mem_toFinset.mpr hv1))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv2
          rcases hv2 with rfl | rfl | rfl
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P r₁ (by simp)) (Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hC₂_O₂ (List.mem_toFinset.mpr hv1)⟩)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P f₁ (by simp)) (Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hC₂_O₂ (List.mem_toFinset.mpr hv1)⟩)
          · exact hb_notC₂ (List.mem_toFinset.mpr hv1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1 hv2
          rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
          · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_self r₀ {f₀}) (by rw [h]; simp)
          · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_self r₀ {f₀}) (by rw [h]; simp)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P r₀ (by simp)) (h ▸ Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hbO₂⟩)
          · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self f₀)) (by rw [h]; simp)
          · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self f₀)) (by rw [h]; simp)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P f₀ (by simp)) (h ▸ Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hbO₂⟩)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P r₁ (by simp)) (h.symm ▸ Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, haO₁⟩)
          · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
              (hrf_in_P f₁ (by simp)) (h.symm ▸ Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, haO₁⟩)
          · exact Finset.disjoint_left.mp hO12_disj haO₁ (h ▸ hbO₂)
  refine ⟨hO12_disj, hchord, fun a haO₁ b hbO₂ x y z ⟨hxy, hyz, hzx⟩ => ?_⟩
  have htriW : IsDirTriangle H x.1 y.1 z.1 := isDirTriangle_of_adj hxy hyz hzx
  refine hnu2 (bd_exists_labTriTriple_of_three_disjoint_triangles (htri_a a haO₁) (htri_b b hbO₂) htriW ?_ ?_ ?_)
  · rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_self r₀ {f₀}) (by rw [h]; simp)
    · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_self r₀ {f₀}) (by rw [h]; simp)
    · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
        (hrf_in_P r₀ (by simp)) (h ▸ Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hbO₂⟩)
    · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self f₀)) (by rw [h]; simp)
    · exact Finset.disjoint_left.mp h01_Pdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self f₀)) (by rw [h]; simp)
    · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
        (hrf_in_P f₀ (by simp)) (h ▸ Finset.mem_biUnion.mpr ⟨(1, j₁ + 2), ha₁, hbO₂⟩)
    · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
        (hrf_in_P r₁ (by simp)) (h.symm ▸ Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, haO₁⟩)
    · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
        (hrf_in_P f₁ (by simp)) (h.symm ▸ Finset.mem_biUnion.mpr ⟨(0, j₀ + 2), ha₀, haO₁⟩)
    · exact Finset.disjoint_left.mp hO12_disj haO₁ (h ▸ hbO₂)
  · rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h2 with rfl | rfl | rfl
    · obtain ⟨hxW, hx_not⟩ := Finset.mem_sdiff.mp x.2
      rcases h1 with h | h | h
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P r₀ (by simp)) (h ▸ hxW)
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P f₀ (by simp)) (h ▸ hxW)
      · exact hx_not (by simp [h])
    · obtain ⟨hyW, hy_not⟩ := Finset.mem_sdiff.mp y.2
      rcases h1 with h | h | h
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P r₀ (by simp)) (h ▸ hyW)
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P f₀ (by simp)) (h ▸ hyW)
      · exact hy_not (by simp [h])
    · obtain ⟨hzW, hz_not⟩ := Finset.mem_sdiff.mp z.2
      rcases h1 with h | h | h
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P r₀ (by simp)) (h ▸ hzW)
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P f₀ (by simp)) (h ▸ hzW)
      · exact hz_not (by simp [h])
  · rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h2 with rfl | rfl | rfl
    · obtain ⟨hxW, hx_not⟩ := Finset.mem_sdiff.mp x.2
      rcases h1 with h | h | h
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P r₁ (by simp)) (h ▸ hxW)
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P f₁ (by simp)) (h ▸ hxW)
      · exact hx_not (by simp [h])
    · obtain ⟨hyW, hy_not⟩ := Finset.mem_sdiff.mp y.2
      rcases h1 with h | h | h
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P r₁ (by simp)) (h ▸ hyW)
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P f₁ (by simp)) (h ▸ hyW)
      · exact hy_not (by simp [h])
    · obtain ⟨hzW, hz_not⟩ := Finset.mem_sdiff.mp z.2
      rcases h1 with h | h | h
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P r₁ (by simp)) (h ▸ hzW)
      · exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts (hrf_in_P f₁ (by simp)) (h ▸ hzW)
      · exact hz_not (by simp [h])

end NuTriTwoExchange

/-! ## Section 4: `ν_Δ = 3` Extended Move-1+2 Profile Massacre & `(3, 3, 1)` Surviving-Basin Gate Collapse (Theorem 5) -/

section ExtendedExchangeAndGates

open scoped Classical

/-- Helper: earliest witness of a predicate on an acyclic finite set. -/
private lemma bd_exists_earliest_on_acyclic {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (hA : AcyclicOn D S) {P : V → Prop} (hex : ∃ x ∈ S, P x) :
    ∃ x ∈ S, P x ∧ ∀ y ∈ S, D.adj y x → ¬ P y := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic S.card (D.induce S)
    (Fintype.card_coe S) hA
  let T : Finset {v : V // v ∈ S} := Finset.univ.filter fun v => P v.1
  have hTne : T.Nonempty := by
    obtain ⟨x, hxS, hPx⟩ := hex
    exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPx⟩⟩
  obtain ⟨m, hmT, hm_min⟩ := Finset.exists_min_image T (fun v => (ord v).val) hTne
  refine ⟨m.1, m.2, (Finset.mem_filter.mp hmT).2, fun y hyS hyx hPy => ?_⟩
  have hlt : (ord ⟨y, hyS⟩).val < (ord m).val := hord ⟨y, hyS⟩ m hyx
  have hle : (ord m).val ≤ (ord ⟨y, hyS⟩).val :=
    hm_min ⟨y, hyS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPy⟩)
  omega

/-- Helper: any nonempty acyclic set has a sink (a vertex with no out-neighbor inside the set). -/
private lemma bd_exists_sink_on_acyclic {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {S : Finset V} (hA : AcyclicOn D S) (hSne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ D.adj x y := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic S.card (D.induce S)
    (Fintype.card_coe S) hA
  have hne : (Finset.univ : Finset {v : V // v ∈ S}).Nonempty := by
    obtain ⟨x, hx⟩ := hSne; exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun v : {v : V // v ∈ S} => (ord v).val) hne
  refine ⟨m.1, m.2, fun y hyS hmy => ?_⟩
  have hlt : (ord m).val < (ord ⟨y, hyS⟩).val := hord m ⟨y, hyS⟩ hmy
  have hle : (ord ⟨y, hyS⟩).val ≤ (ord m).val := hm_max ⟨y, hyS⟩ (Finset.mem_univ _)
  omega

/-- Helper: crossing arc along a directed cycle between a `P`-vertex and a `¬ P`-vertex. -/
private lemma bd_dicycle_exists_arc_crossing {V : Type*} {D : Digraph V} {c : List V}
    (hc : IsDirCycle D c) {P : V → Prop} {x y : V}
    (hx : x ∈ c) (hPx : P x) (hy : y ∈ c) (hny : ¬ P y) :
    ∃ u ∈ c, ∃ v ∈ c, D.adj u v ∧ P u ∧ ¬ P v := by
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
  have hlen_pos : 0 < c.length := by omega
  by_contra hno; push Not at hno
  have hall : ∀ d : ℕ, P (c[(ix + d) % c.length]'(Nat.mod_lt _ hlen_pos)) := by
    intro d; induction d with
    | zero =>
      have hge : c[(ix + 0) % c.length]'(Nat.mod_lt _ hlen_pos) = c[ix]'hix := by
        congr 1; simp [Nat.mod_eq_of_lt hix]
      rwa [hge]
    | succ d ih =>
      let idx := (ix + d) % c.length
      have hadj := dicycle_adj_succ hc idx (Nat.mod_lt _ hlen_pos)
      have hmod : (idx + 1) % c.length = (ix + (d + 1)) % c.length := by
        dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hge : c[(idx + 1) % c.length]'(Nat.mod_lt _ hlen_pos) =
          c[(ix + (d + 1)) % c.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
      rw [hge] at hadj
      exact hno _ (List.getElem_mem _) _ (List.getElem_mem _) hadj ih
  let d := (iy + c.length - ix) % c.length
  have hmod : (ix + d) % c.length = iy := by
    dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : ix + (iy + c.length - ix) = iy + c.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
  have hge : c[(ix + d) % c.length]'(Nat.mod_lt _ hlen_pos) = c[iy]'hiy := by congr 1
  exact hny (hge ▸ hall d)

/-- Helper: double-count arcs between two sets `A` and `B`. -/
private lemma bd_sum_inDeg_eq_sum_outDeg_on {V : Type*} [DecidableEq V]
    (D : Digraph V) (A B : Finset V) :
    ∑ b ∈ B, (A.filter fun a => D.adj a b).card =
    ∑ a ∈ A, (B.filter fun b => D.adj a b).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

/-- Helper: from any vertex `v` in an acyclic finite set `R`, there is a simple directed path in
`R` from `v` to a sink of `R`. -/
private lemma bd_exists_path_to_sink_on_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {R : Finset V} (hA : AcyclicOn D R) :
    ∀ v ∈ R, ∃ w ∈ R, (∀ u ∈ R, ¬ D.adj w u) ∧ ReachesInSet D R v w := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic R.card (D.induce R)
    (Fintype.card_coe R) hA
  have hind : ∀ (k : ℕ) (v : {x : V // x ∈ R}), R.card - (ord v).val ≤ k →
      ∃ w ∈ R, (∀ u ∈ R, ¬ D.adj w u) ∧ ReachesInSet D R v.1 w := by
    intro k; induction k with
    | zero =>
      intro v hle
      have : (ord v).val < R.card := (ord v).isLt
      omega
    | succ k ih =>
      intro v hle
      by_cases hsink : ∀ u ∈ R, ¬ D.adj v.1 u
      · exact ⟨v.1, v.2, hsink, [v.1], List.cons_ne_nil _ _, List.nodup_singleton _, trivial,
          rfl, rfl, fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact v.2⟩
      · push Not at hsink
        obtain ⟨u, huR, hvu⟩ := hsink
        have hlt : (ord v).val < (ord ⟨u, huR⟩).val := hord v ⟨u, huR⟩ hvu
        obtain ⟨w, hwR, hwsink, p, hne, hnd, hw, hhd, hlast, hpR⟩ :=
          ih ⟨u, huR⟩ (by omega)
        have hv_not_p : v.1 ∉ p := by
          intro hvp
          have hwalk_ord : ∀ (l : List V) (hlne : l ≠ []) (hlR : ∀ x ∈ l, x ∈ R),
              IsDirWalk D l → ∀ (x : V) (hx : x ∈ l),
                (ord ⟨l.head hlne, hlR _ (List.head_mem hlne)⟩).val ≤ (ord ⟨x, hlR x hx⟩).val := by
            intro l; induction l with
            | nil => intro hlne; exact (hlne rfl).elim
            | cons a r ih_l =>
              intro _ hlR hwl x hx
              rcases List.mem_cons.mp hx with rfl | hxr
              · exact le_rfl
              · cases r with
                | nil => cases hxr
                | cons b r' =>
                  have hab : (ord ⟨a, hlR a List.mem_cons_self⟩).val <
                      (ord ⟨b, hlR b (List.mem_cons_of_mem _ List.mem_cons_self)⟩).val :=
                    hord ⟨a, _⟩ ⟨b, _⟩ hwl.1
                  have hle' := ih_l (List.cons_ne_nil b r')
                    (fun z hz => hlR z (List.mem_cons_of_mem _ hz)) hwl.2 x hxr
                  simpa using (le_of_lt hab).trans hle'
          have h1 := hwalk_ord p hne hpR hw v.1 hvp
          have hhd_eq : (⟨p.head hne, hpR _ (List.head_mem hne)⟩ : {x : V // x ∈ R}) = ⟨u, huR⟩ :=
            Subtype.ext hhd
          rw [hhd_eq] at h1
          have hv_eq : (⟨v.1, hpR v.1 hvp⟩ : {x : V // x ∈ R}) = v := Subtype.ext rfl
          rw [hv_eq] at h1
          omega
        refine ⟨w, hwR, hwsink, v.1 :: p, List.cons_ne_nil _ _,
          List.nodup_cons.mpr ⟨hv_not_p, hnd⟩, ?_, rfl, by simpa [List.getLast_cons hne] using hlast,
          fun x hx => by rcases List.mem_cons.mp hx with rfl | hxp; exact v.2; exact hpR x hxp⟩
        cases p with
        | nil => exact (hne rfl).elim
        | cons a r =>
          have ha : a = u := by simpa using hhd
          exact ⟨ha ▸ hvu, hw⟩
  intro v hvR
  exact hind R.card ⟨v, hvR⟩ (Nat.sub_le _ _)

/-- A Move-2 `(3, 3, 1)` swap sink `v` on triangle `i` after root `s i j`:
`v ∉ tripleVerts s`, `v` is a sink of `H - tripleVerts s`, `s i j → v → s i (j + 2)`, and `v`
hits every vertex of `tripleVerts s` except `s i j` and `s i (j + 1)`. -/
def IsMove2Sink {N : ℕ} (H : Digraph (Fin N)) (s : LabTriTriple N) (i j : Fin 3) (v : Fin N) : Prop :=
  v ∉ tripleVerts s ∧
  (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) ∧
  H.adj (s i j) v ∧
  H.adj v (s i (j + 2)) ∧
  ∀ a b : Fin 3, (a, b) ≠ (i, j) → (a, b) ≠ (i, j + 1) → H.adj v (s a b)

/-- Move-2 `(3, 3, 1)` swap replacing `s i (j + 1)` by a Move-2 sink `v`. -/
def Swap331 {N : ℕ} (H : Digraph (Fin N)) (s s' : LabTriTriple N) : Prop :=
  IsLabDisjTriple H s ∧
  ∃ (v : Fin N) (i j : Fin 3), IsMove2Sink H s i j v ∧ s' = replacePos s i (j + 1) v

/-- Extended Move-1 + Move-2 swap transition (`Swap322 ∨ Swap331`). -/
def SwapExt {N : ℕ} (H : Digraph (Fin N)) (s s' : LabTriTriple N) : Prop :=
  Swap322 H s s' ∨ Swap331 H s s'

/-- A nontrivial terminal strongly connected component of the extended Move-1 + Move-2 exchange
state graph. -/
structure IsTerminalExtExchangeSCC {N : ℕ} (H : Digraph (Fin N))
    (C : Finset (LabTriTriple N)) : Prop where
  hcard : 2 ≤ C.card
  hvalid : ∀ s ∈ C, IsLabDisjTriple H s
  hstrong : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (SwapExt H) s t
  hclosed : ∀ s ∈ C, ∀ s' : LabTriTriple N, SwapExt H s s' → s' ∈ C

lemma isMove2Sink_isSink331 {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s : LabTriTriple N} (hs : IsLabDisjTriple H s) {i j : Fin 3} {v : Fin N}
    (hm2 : IsMove2Sink H s i j v) :
    IsSink331 H s v ∧ triHitCount H s v i = 1 ∧ ∀ i' : Fin 3, i' ≠ i → triHitCount H s v i' = 3 := by
  obtain ⟨hv_not, hsink, hij, hvj2, hhit⟩ := hm2
  have hout_sub : outNeighbors H v ⊆ tripleVerts s := fun u hu => by
    by_contra hu_not; exact hsink u hu_not (mem_outNeighbors_iff.mp hu)
  have hother3 : ∀ i' : Fin 3, i' ≠ i → triHitCount H s v i' = 3 := by
    intro i' hi'
    have heq : (triVerts s i').filter (fun x => H.adj v x) = triVerts s i' := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx; rcases mem_triVerts_iff.mp hx with ⟨b, rfl⟩
      exact hhit i' b (fun h => hi' (Prod.mk.inj h).1) (fun h => hi' (Prod.mk.inj h).1)
    unfold triHitCount; rw [heq, isLabDisjTriple_triVerts_card hs i']
  have hi_not_j : ¬ H.adj v (s i j) := hCE.oriented (s i j) v hij
  have hi_not_j1 : ¬ H.adj v (s i (j + 1)) := by
    intro hvj1
    -- Then `v` would have `≥ 8` out-neighbors in `tripleVerts s`, contradicting `outDeg H v = 7`!
    have hsub : (tripleVerts s).erase (s i j) ⊆ outNeighbors H v := by
      intro x hx
      obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
      rcases mem_tripleVerts_iff.mp hxT with ⟨a, b, rfl⟩
      refine mem_outNeighbors_iff.mpr ?_
      by_cases hab : (a, b) = (i, j + 1)
      · rw [(Prod.mk.inj hab).1, (Prod.mk.inj hab).2]; exact hvj1
      · exact hhit a b (fun h => hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])) hab
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_tripleVerts_iff.mpr ⟨i, j, rfl⟩),
      isLabDisjTriple_tripleVerts_card hs, card_outNeighbors, hCE.out_regular_seven v] at hle
    omega
  have hi1 : triHitCount H s v i = 1 := by
    have heq : (triVerts s i).filter (fun x => H.adj v x) = {s i (j + 2)} := by
      ext x; simp only [Finset.mem_filter, mem_triVerts_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨b, rfl⟩, hvb⟩
        have hb : b = j + 2 := bd_fin3_eq_add_two_of_ne
          (fun h => hi_not_j (h ▸ hvb)) (fun h => hi_not_j1 (h ▸ hvb))
        rw [hb]
      · rintro rfl; exact ⟨⟨j + 2, rfl⟩, hvj2⟩
    unfold triHitCount; rw [heq, Finset.card_singleton]
  exact ⟨⟨hv_not, hsink, i, hi1, hother3⟩, hi1, hother3⟩

namespace IsTerminalExtExchangeSCC

lemma nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) : C.Nonempty :=
  Finset.card_pos.mp (by have := hC.hcard; omega)

lemma occSet_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) (p : Fin 3 × Fin 3) : (occSet C p).Nonempty :=
  hC.nonempty.image _

lemma mem_occSet_iff {N : ℕ} {C : Finset (LabTriTriple N)} {p : Fin 3 × Fin 3} {x : Fin N} :
    x ∈ occSet C p ↔ ∃ s ∈ C, s p.1 p.2 = x := by
  simp [occSet]

lemma fixedPos_or_changePos {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) (p : Fin 3 × Fin 3) :
    p ∈ fixedPos C ∨ p ∈ changePos C := by
  have hpos : 1 ≤ (occSet C p).card := Finset.card_pos.mpr (hC.occSet_nonempty p)
  simp only [fixedPos, changePos, Finset.mem_filter, Finset.mem_univ, true_and]; omega

lemma mem_fixedPos_iff {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) (p : Fin 3 × Fin 3) :
    p ∈ fixedPos C ↔ ∃ x : Fin N, ∀ s ∈ C, s p.1 p.2 = x := by
  simp only [fixedPos, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    exact ⟨x, fun s hs => Finset.mem_singleton.mp (hx ▸ mem_occSet_iff.mpr ⟨s, hs, rfl⟩)⟩
  · rintro ⟨x, hx⟩
    have heq : occSet C p = {x} := by
      ext y; simp only [mem_occSet_iff, Finset.mem_singleton]
      exact ⟨fun ⟨s, hs, hsy⟩ => hsy.symm.trans (hx s hs), fun hy => by
        obtain ⟨s, hs⟩ := hC.nonempty; exact ⟨s, hs, (hx s hs).trans hy.symm⟩⟩
    rw [heq, Finset.card_singleton]

lemma changePos_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) : (changePos C).Nonempty := by
  obtain ⟨s₁, hs₁, s₂, hs₂, hne⟩ := Finset.one_lt_card.mp (show 1 < C.card by have := hC.hcard; omega)
  have hex : ∃ p : Fin 3 × Fin 3, s₁ p.1 p.2 ≠ s₂ p.1 p.2 := by
    by_contra hall; push Not at hall
    exact hne (funext fun i => funext fun j => hall (i, j))
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩⟩
  have hsub : ({s₁ p.1 p.2, s₂ p.1 p.2} : Finset (Fin N)) ⊆ occSet C p := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_occSet_iff.mpr ⟨s₁, hs₁, rfl⟩
    · exact mem_occSet_iff.mpr ⟨s₂, hs₂, rfl⟩
  have hle := Finset.card_le_card hsub; rwa [Finset.card_pair hp] at hle

lemma changeVerts_nonempty {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) : (changeVerts C).Nonempty := by
  obtain ⟨p, hp⟩ := hC.changePos_nonempty
  obtain ⟨w, hw⟩ := hC.occSet_nonempty p
  exact ⟨w, Finset.mem_biUnion.mpr ⟨p, hp, hw⟩⟩

lemma fixedVerts_disjoint_changeVerts {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) : Disjoint (fixedVerts C) (changeVerts C) := by
  rw [Finset.disjoint_left]; intro x hxP hxW
  rcases Finset.mem_biUnion.mp hxP with ⟨p, hpF, hxp⟩
  rcases Finset.mem_biUnion.mp hxW with ⟨q, hqC, hxq⟩
  obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
  rcases mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
  have hxy : x = y := h1.symm.trans (hy s₁ hs₁)
  rcases mem_occSet_iff.mp hxq with ⟨s₂, hs₂, h2⟩
  have hpq : p = q := (hC.hvalid s₂ hs₂).1 ((hy s₂ hs₂).trans (hxy.symm.trans h2.symm))
  exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hpF (hpq ▸ hqC)

lemma fixedVerts_card_eq_fixedPos_card {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) : (fixedVerts C).card = (fixedPos C).card := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  have hpw : Set.PairwiseDisjoint (fixedPos C : Set (Fin 3 × Fin 3)) (occSet C) := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨y₁, hy₁⟩ := (hC.mem_fixedPos_iff p₁).mp hp₁
    obtain ⟨y₂, hy₂⟩ := (hC.mem_fixedPos_iff p₂).mp hp₂
    rcases mem_occSet_iff.mp hx1 with ⟨s₁, hs₁, h1⟩
    rcases mem_occSet_iff.mp hx2 with ⟨s₂, hs₂, h2⟩
    exact hne ((hC.hvalid s₀ hs₀).1 (((hy₁ s₀ hs₀).trans ((hy₁ s₁ hs₁).symm.trans h1)).trans
      ((hy₂ s₀ hs₀).trans ((hy₂ s₂ hs₂).symm.trans h2)).symm))
  rw [fixedVerts, Finset.card_biUnion hpw]
  calc ∑ p ∈ fixedPos C, (occSet C p).card
      = ∑ _p ∈ fixedPos C, 1 := Finset.sum_congr rfl fun p hp => (Finset.mem_filter.mp hp).2
    _ = (fixedPos C).card := by simp

lemma tripleVerts_between_P_PW {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) {s : LabTriTriple N} (hs : s ∈ C) :
    fixedVerts C ⊆ tripleVerts s ∧ tripleVerts s ⊆ fixedVerts C ∪ changeVerts C := by
  constructor
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨p, hpF, hxp⟩
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff p).mp hpF
    rcases mem_occSet_iff.mp hxp with ⟨s₁, hs₁, h1⟩
    exact mem_tripleVerts_iff.mpr ⟨p.1, p.2, (hy s hs).trans ((hy s₁ hs₁).symm.trans h1)⟩
  · intro x hx
    rcases mem_tripleVerts_iff.mp hx with ⟨i, j, rfl⟩
    rcases hC.fixedPos_or_changePos (i, j) with hpF | hpC
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i, j), hpF, mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, j), hpC, mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)

lemma outsideVerts_acyclic {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C) :
    AcyclicOn H (outsideVerts C) := by
  obtain ⟨s, hs⟩ := hC.nonempty
  have hsub : outsideVerts C ⊆ Finset.univ \ tripleVerts s := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hT =>
      (Finset.mem_sdiff.mp hx).2 ((hC.tripleVerts_between_P_PW hs).2 hT)⟩
  exact acyclicOn_subset hsub (isLabDisjTriple_complement_nonempty_and_acyclic hCE (hC.hvalid s hs)).2

lemma changeVerts_onTriangle {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) {w : Fin N} (hw : w ∈ changeVerts C) : OnTriangle H w := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, _, hwp⟩
  rcases mem_occSet_iff.mp hwp with ⟨s, hs, rfl⟩
  exact (bd_onTriangle_of_tri (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) p.1 p.2)).1

private lemma exists_swap_crossing {N : ℕ} {H : Digraph (Fin N)} {C : Finset (LabTriTriple N)}
    (hC : IsTerminalExtExchangeSCC H C) {Q : LabTriTriple N → Prop}
    {s₁ s₂ : LabTriTriple N} (hs₁ : s₁ ∈ C) (hs₂ : s₂ ∈ C)
    (hQ₁ : ¬ Q s₁) (hQ₂ : Q s₂) :
    ∃ s ∈ C, ∃ s' ∈ C, SwapExt H s s' ∧ ¬ Q s ∧ Q s' := by
  have hreach := hC.hstrong s₁ hs₁ s₂ hs₂
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hQ₁ hQ₂).elim
  | @head a b hab _ ih =>
    have hbC : b ∈ C := hC.hclosed a hs₁ b hab
    by_cases hQb : Q b
    · exact ⟨a, hs₁, b, hbC, hab, hQ₁, hQb⟩
    · exact ih hbC hQb

lemma exists_entry_step {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {p : Fin 3 × Fin 3} (hp : p ∈ changePos C) {w : Fin N} (hw : w ∈ occSet C p) :
    ∃ s ∈ C, ∃ s' ∈ C,
      s' = replacePos s p.1 p.2 w ∧
      w ∉ tripleVerts s ∧
      (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj w u) ∧
      H.adj (s p.1 (p.2 - 1)) w ∧
      H.adj w (s p.1 (p.2 + 1)) ∧
      ((IsSink322 H s w ∧ H.adj w (s p.1 p.2)) ∨ IsMove2Sink H s p.1 (p.2 - 1) w) := by
  rcases mem_occSet_iff.mp hw with ⟨s₂, hs₂, hs₂w⟩
  have hgt1 : 1 < (occSet C p).card := by have := (Finset.mem_filter.mp hp).2; omega
  obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne hgt1 w
  rcases mem_occSet_iff.mp hu with ⟨s₁, hs₁, hs₁u⟩
  obtain ⟨s, hs, s', hs', hsw, hne, heq⟩ :=
    hC.exists_swap_crossing (Q := fun st => st p.1 p.2 = w) hs₁ hs₂ (by rw [hs₁u]; exact huw) hs₂w
  rcases hsw with ⟨hvalid, v, i, j, hv322, hij, rfl⟩ | ⟨_, v, i, j, hm2, rfl⟩
  · have hpos_eq : p.1 = i ∧ p.2 = j + 1 := by
      by_contra hnp; simp only [replacePos, hnp, ↓reduceIte] at heq; exact hne heq
    rcases hpos_eq with ⟨hp1, hp2⟩
    have hv_eq : v = w := by simpa [replacePos, hp1, hp2] using heq
    subst hv_eq
    have hj_eq : p.2 - 1 = j := by rw [hp2]; fin_cases j <;> decide
    obtain ⟨i', j', hi'_nei, _, hhit⟩ := isSink322_miss_spec hCE hvalid hv322 hij
    have hw_disp : H.adj v (s p.1 p.2) := by
      rw [hp1, hp2]
      exact hhit i (j + 1) (fun h => bd_fin3_add_one_ne j (Prod.mk.inj h).2)
        (fun h => hi'_nei (Prod.mk.inj h).1.symm)
    have hw_next : H.adj v (s p.1 (p.2 + 1)) := by
      rw [hp1, hp2, bd_fin3_add_one_add_one]
      exact hhit i (j + 2) (fun h => bd_fin3_add_two_ne j (Prod.mk.inj h).2)
        (fun h => hi'_nei (Prod.mk.inj h).1.symm)
    exact ⟨s, hs, replacePos s i (j + 1) v, hs', by rw [hp1, hp2], hv322.1, hv322.2.1,
      by rw [hp1, hj_eq]; exact hij, hw_next, Or.inl ⟨hv322, hw_disp⟩⟩
  · have hpos_eq : p.1 = i ∧ p.2 = j + 1 := by
      by_contra hnp; simp only [replacePos, hnp, ↓reduceIte] at heq; exact hne heq
    rcases hpos_eq with ⟨hp1, hp2⟩
    have hv_eq : v = w := by simpa [replacePos, hp1, hp2] using heq
    subst hv_eq
    have hj_eq : p.2 - 1 = j := by rw [hp2]; fin_cases j <;> decide
    have hw_next : H.adj v (s p.1 (p.2 + 1)) := by
      rw [hp1, hp2, bd_fin3_add_one_add_one]; exact hm2.2.2.2.1
    exact ⟨s, hs, replacePos s i (j + 1) v, hs', by rw [hp1, hp2], hm2.1, hm2.2.1,
      by rw [hp1, hj_eq]; exact hm2.2.2.1, hw_next, Or.inr (by rw [hp1, hj_eq]; exact hm2)⟩

lemma no_W_to_S {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w u : Fin N} (hw : w ∈ changeVerts C) (hu : u ∈ outsideVerts C) :
    ¬ H.adj w u := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
  obtain ⟨s, hs, _, _, _, _, hsink, _, _, _⟩ := hC.exists_entry_step hCE hpC hwp
  exact hsink u fun hT => (Finset.mem_sdiff.mp hu).2 ((hC.tripleVerts_between_P_PW hs).2 hT)

lemma W_outNbr_sub_PW {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    outNeighbors H w ⊆ fixedVerts C ∪ changeVerts C := fun u hu => by
  by_contra hnot
  exact hC.no_W_to_S hCE hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩) (mem_outNeighbors_iff.mp hu)

lemma W_miss_P_le_two {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    (fixedVerts C \ outNeighbors H w).card ≤ 2 := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
  obtain ⟨s, hs, _, _, _, _, _, hpre, _, hcase⟩ := hC.exists_entry_step hCE hpC hwp
  rcases hcase with ⟨hw322, _⟩ | hm2
  · obtain ⟨i', j', _, _, hhit⟩ := isSink322_miss_spec hCE (hC.hvalid s hs) hw322 hpre
    have hsub : fixedVerts C \ outNeighbors H w ⊆ {s p.1 (p.2 - 1), s i' j'} := by
      intro x hx
      obtain ⟨hxP, hxno⟩ := Finset.mem_sdiff.mp hx
      rcases mem_tripleVerts_iff.mp ((hC.tripleVerts_between_P_PW hs).1 hxP) with ⟨a, b, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne; push Not at hne
      exact hxno (mem_outNeighbors_iff.mpr (hhit a b
        (fun h => hne.1 (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))
        (fun h => hne.2 (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : fixedVerts C \ outNeighbors H w ⊆ {s p.1 (p.2 - 1)} := by
      intro x hx
      obtain ⟨hxP, hxno⟩ := Finset.mem_sdiff.mp hx
      rcases mem_tripleVerts_iff.mp ((hC.tripleVerts_between_P_PW hs).1 hxP) with ⟨a, b, rfl⟩
      rw [Finset.mem_singleton]
      by_contra hne
      have hne1 : (a, b) ≠ (p.1, p.2 - 1) := fun h => hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
      have hne2 : (a, b) ≠ (p.1, (p.2 - 1) + 1) := by
        rw [bd_fin3_sub_one_add_one]
        intro h
        have hW : s a b ∈ changeVerts C := Finset.mem_biUnion.mpr
          ⟨p, hpC, mem_occSet_iff.mpr ⟨s, hs, by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]⟩⟩
        exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hxP hW
      exact hxno (mem_outNeighbors_iff.mpr (hm2.2.2.2.2 a b hne1 hne2))
    exact (Finset.card_le_card hsub).trans (by simp)

lemma W_inNbr_P_le_two {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    (inNeighbors H w ∩ fixedVerts C).card ≤ 2 := by
  have hsub : inNeighbors H w ∩ fixedVerts C ⊆ fixedVerts C \ outNeighbors H w := by
    intro x hx; obtain ⟨hxin, hxP⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxP, fun hxout =>
      hCE.oriented x w (mem_inNeighbors_iff.mp hxin) (mem_outNeighbors_iff.mp hxout)⟩
  exact (Finset.card_le_card hsub).trans (hC.W_miss_P_le_two hCE hw)

lemma W_outDeg_add_P_eq_seven {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) :
    ((changeVerts C).filter fun u => H.adj w u).card +
      ((fixedVerts C).filter fun u => H.adj w u).card = 7 := by
  have hdisj : Disjoint ((changeVerts C).filter fun u => H.adj w u)
      ((fixedVerts C).filter fun u => H.adj w u) :=
    hC.fixedVerts_disjoint_changeVerts.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.card_union_of_disjoint hdisj]
  have heq : ((changeVerts C).filter fun u => H.adj w u) ∪
      ((fixedVerts C).filter fun u => H.adj w u) = outNeighbors H w := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hwu
      rcases Finset.mem_union.mp (hC.W_outNbr_sub_PW hCE hw (mem_outNeighbors_iff.mpr hwu)) with hP | hW
      · exact Or.inr ⟨hP, hwu⟩
      · exact Or.inl ⟨hW, hwu⟩
  rw [heq, card_outNeighbors, hCE.out_regular_seven w]

/-- **Fixed-Vertex Exit Identity for Extended Move-1 + Move-2 Exchange SCCs.** -/
lemma fixed_outNbr_inter_W {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {i j : Fin 3} {f : Fin N} (hf : ∀ s ∈ C, s i j = f) :
    ((i, j + 1) ∈ fixedPos C → outNeighbors H f ∩ changeVerts C = ∅) ∧
    ((i, j + 1) ∈ changePos C → outNeighbors H f ∩ changeVerts C = occSet C (i, j + 1)) := by
  have hfw_occ : ∀ w ∈ changeVerts C, H.adj f w → w ∈ occSet C (i, j + 1) := by
    intro w hw hfw
    rcases Finset.mem_biUnion.mp hw with ⟨p, hpC, hwp⟩
    obtain ⟨s, hs, _, _, _, _, _, _, _, hcase⟩ := hC.exists_entry_step hCE hpC hwp
    rcases hcase with ⟨hw322, _⟩ | hm2
    · have hsw : SwapExt H s (replacePos s i (j + 1) w) :=
        Or.inl ⟨hC.hvalid s hs, w, i, j, hw322, by rw [hf s hs]; exact hfw, rfl⟩
      exact mem_occSet_iff.mpr ⟨replacePos s i (j + 1) w, hC.hclosed s hs _ hsw, by simp [replacePos]⟩
    · have hnot_wf : ¬ H.adj w (s i j) := by rw [hf s hs]; exact hCE.oriented f w hfw
      have hij_fixed : (i, j) ∈ fixedPos C := (hC.mem_fixedPos_iff (i, j)).mpr ⟨f, hf⟩
      have hne2 : (i, j) ≠ (p.1, (p.2 - 1) + 1) := by
        rw [bd_fin3_sub_one_add_one]
        intro h; exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hij_fixed (h ▸ hpC)
      have heq1 : (i, j) = (p.1, p.2 - 1) := by
        by_contra hne1; exact hnot_wf (hm2.2.2.2.2 i j hne1 hne2)
      have hp1 : p.1 = i := (Prod.mk.inj heq1).1.symm
      have hp2 : p.2 = j + 1 := by
        have hsub : p.2 - 1 = j := (Prod.mk.inj heq1).2.symm
        rw [← hsub, bd_fin3_sub_one_add_one]
      have hp_eq : p = (i, j + 1) := Prod.ext hp1 hp2
      rwa [hp_eq] at hwp
  constructor
  · intro hnextF
    ext w; simp only [Finset.mem_inter, mem_outNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
    intro hfw hwW
    have hwP : w ∈ fixedVerts C := Finset.mem_biUnion.mpr ⟨(i, j + 1), hnextF, hfw_occ w hwW hfw⟩
    exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hwP hwW
  · intro hnextC
    ext w; simp only [Finset.mem_inter, mem_outNeighbors_iff]
    constructor
    · rintro ⟨hfw, hwW⟩; exact hfw_occ w hwW hfw
    · intro hw_occ
      rcases mem_occSet_iff.mp hw_occ with ⟨s, hs, rfl⟩
      exact ⟨by rw [← hf s hs]; exact (hC.hvalid s hs).2 i j,
        Finset.mem_biUnion.mpr ⟨(i, j + 1), hnextC, hw_occ⟩⟩

lemma W_inDeg_ge_six {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) : 6 ≤ inDeg H w := by
  rcases Finset.mem_biUnion.mp hw with ⟨p, _, hwp⟩
  rcases mem_occSet_iff.mp hwp with ⟨s, hs, rfl⟩
  set f := s p.1 (p.2 - 1)
  set b := s p.1 (p.2 + 1)
  have htri : IsDirTriangle H f (s p.1 p.2) b := by
    have h0 := isLabDisjTriple_tri_isDirTriangle (hC.hvalid s hs) p.1 (p.2 - 1)
    simpa [bd_fin3_sub_one_add_one p.2, bd_fin3_sub_one_add_two p.2] using h0
  have h5 := minCEK4_univPreds_triangle_ge_five hCE htri
  have hf_notU : f ∉ univPreds H {f, s p.1 p.2, b} := fun h =>
    H.loopless f ((mem_univPreds_iff.mp h) f (by simp))
  have hsub : insert f (univPreds H {f, s p.1 p.2, b}) ⊆ inNeighbors H (s p.1 p.2) := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxU
    · exact mem_inNeighbors_iff.mpr htri.2.2.2.1
    · exact mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp hxU) _ (by simp))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hf_notU, card_inNeighbors] at hle; omega

lemma earliest_arc_S_to_W {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) (hex : ∃ u ∈ outsideVerts C, H.adj u w) :
    ∃ u ∈ outsideVerts C, H.adj u w ∧
      (fixedVerts C ∩ inNeighbors H w).Nonempty ∧
      (∀ t : Fin N, H.adj w t → ¬ H.adj t u) := by
  obtain ⟨u, huS, huw, hu_early⟩ :=
    bd_exists_earliest_on_acyclic (hC.outsideVerts_acyclic hCE) (P := fun x => H.adj x w) hex
  have hsubP : inNeighbors H u ∩ inNeighbors H w ⊆ fixedVerts C ∩ inNeighbors H w := by
    intro p hp; obtain ⟨hpu, hpw⟩ := Finset.mem_inter.mp hp
    refine Finset.mem_inter.mpr ⟨?_, hpw⟩
    by_cases hpP : p ∈ fixedVerts C
    · exact hpP
    · by_cases hpW : p ∈ changeVerts C
      · exact (hC.no_W_to_S hCE hpW huS (mem_inNeighbors_iff.mp hpu)).elim
      · exact (hu_early p (mem_outsideVerts_of_not_mem hpP hpW) (mem_inNeighbors_iff.mp hpu)
          (mem_inNeighbors_iff.mp hpw)).elim
  obtain ⟨p₀, hp₀u, hp₀w⟩ := hCE.arc_dominated u w huw
  have hPne : (fixedVerts C ∩ inNeighbors H w).Nonempty :=
    ⟨p₀, hsubP (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hp₀u, mem_inNeighbors_iff.mpr hp₀w⟩)⟩
  have hle2 : (inNeighbors H u ∩ inNeighbors H w).card ≤ 2 := by
    have h1 := Finset.card_le_card hsubP
    have h2 := hC.W_inNbr_P_le_two hCE hw
    rw [Finset.inter_comm (fixedVerts C)] at h1; omega
  refine ⟨u, huS, huw, hPne, fun t hwt htu => ?_⟩
  have h5 := minCEK4_univPreds_triangle_ge_five hCE (isDirTriangle_of_adj huw hwt htu)
  have hUsub : univPreds H {u, w, t} ⊆ inNeighbors H u ∩ inNeighbors H w := fun z hz =>
    Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp hz) u (by simp)),
      mem_inNeighbors_iff.mpr ((mem_univPreds_iff.mp hz) w (by simp))⟩
  have hle := Finset.card_le_card hUsub; omega

lemma no_S_to_W_of_P_inNbr_empty {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {w : Fin N} (hw : w ∈ changeVerts C) (hemp : fixedVerts C ∩ inNeighbors H w = ∅) :
    ∀ u ∈ outsideVerts C, ¬ H.adj u w := fun u huS huw => by
  obtain ⟨_, _, _, hne, _⟩ := hC.earliest_arc_S_to_W hCE hw ⟨u, huS, huw⟩
  rw [hemp] at hne; exact Finset.not_nonempty_empty hne

/-- Whenever `|P| ≤ 4` in an extended Move-1 + Move-2 terminal SCC, `S = ∅`. -/
lemma outsideVerts_empty_of_fixed_le_four {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    (hPle4 : (fixedVerts C).card ≤ 4) : outsideVerts C = ∅ := by
  set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
  have hPW_disj : Disjoint P W := hC.fixedVerts_disjoint_changeVerts
  have hWne : W.Nonempty := hC.changeVerts_nonempty
  by_contra hSne_ne
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne_ne
  by_cases hPle3 : P.card ≤ 3
  · have hPS : Disjoint P S := Finset.disjoint_left.mpr fun x hxP hxS =>
      (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_left _ hxP)
    have hWS : Disjoint W S := Finset.disjoint_left.mpr fun x hxW hxS =>
      (Finset.mem_sdiff.mp hxS).2 (Finset.mem_union_right _ hxW)
    have huniv : P ∪ S ∪ W = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, S, outsideVerts, Finset.mem_sdiff]; tauto
    have hnoWS : ∀ w ∈ W, ∀ u ∈ S, ¬ H.adj w u := fun w hw u hu => hC.no_W_to_S hCE hw hu
    have hP3 : P.card = 3 := by
      by_contra hne3
      obtain ⟨w, hwW, u, huS, hwu⟩ :=
        ((isKStrong_iff_no_small_cut H 3).mp (minCEK4_three_strong hCE)).2
          P S W (by omega) hSne hWne hWS.symm hPS hPW_disj huniv
      exact hnoWS w hwW u huS hwu
    obtain ⟨hPS_all, hSW_miss_P, _⟩ :=
      minCEK4_three_cut_complete_and_disjoint_Y hCE hP3 hSne hWne hWS.symm hPS hPW_disj huniv hnoWS
    have hSprop : S ≠ Finset.univ := fun heq => by
      obtain ⟨w, hwW⟩ := hWne; exact Finset.disjoint_left.mp hWS hwW (by rw [heq]; exact Finset.mem_univ w)
    obtain ⟨u, huS, v, hv_notS, huv⟩ :=
      (isStronglyConnected_iff_cut H).mp hCE.strongly_connected S hSne hSprop
    have hvPW : v ∈ P ∪ W := by
      by_contra hnot; exact hv_notS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
    rcases Finset.mem_union.mp hvPW with hvP | hvW
    · exact hCE.oriented v u (hPS_all v hvP u huS) huv
    · have hmiss2 := hC.W_miss_P_le_two hCE hvW
      have hex_hit : ∃ p ∈ P, H.adj v p := by
        by_contra hno; push Not at hno
        have heq : P \ outNeighbors H v = P := by
          ext p; simp only [Finset.mem_sdiff, mem_outNeighbors_iff, and_iff_left_iff_imp]; exact hno p
        rw [heq, hP3] at hmiss2; omega
      obtain ⟨p, hpP, hvp⟩ := hex_hit
      exact hSW_miss_P u huS v hvW huv p hpP hvp
  · have hP4 : P.card = 4 := by omega
    have : Nonempty {v : Fin N // v ∈ W} := by obtain ⟨w, hw⟩ := hWne; exact ⟨⟨w, hw⟩⟩
    have hWdeg3 : ∀ w : {v : Fin N // v ∈ W}, 3 ≤ outDeg (H.induce W) w := fun w => by
      rw [outDeg_induce_eq_filter_card]
      have hsp : (W.filter fun u => H.adj w.1 u).card + (P.filter fun u => H.adj w.1 u).card = 7 :=
        hC.W_outDeg_add_P_eq_seven hCE w.2
      have hPle : (P.filter fun u => H.adj w.1 u).card ≤ P.card := Finset.card_filter_le _ _
      omega
    obtain ⟨CY, hCY_cyc, hCY_inW, hCY_disj⟩ :=
      lift_hasDisjointDirCycles_from_induce (hasDisjointDirCycles_two_of_minOutDeg_ge_three (H.induce W) hWdeg3)
    obtain ⟨CW₁, hCW₁, hCW₁_sub, _⟩ := exists_induced_dirCycle_of_dirCycle (hCY_cyc 0)
    obtain ⟨CW₂, hCW₂, hCW₂_sub, _⟩ := exists_induced_dirCycle_of_dirCycle (hCY_cyc 1)
    have hCW₁W : ∀ v ∈ CW₁, v ∈ W := fun v hv => hCY_inW 0 v (hCW₁_sub v hv)
    have hCW₂W : ∀ v ∈ CW₂, v ∈ W := fun v hv => hCY_inW 1 v (hCW₂_sub v hv)
    have hCW_disj : ∀ v : Fin N, v ∈ CW₁ → v ∉ CW₂ :=
      fun v h1 h2 => hCY_disj 0 1 (by decide) v (hCW₁_sub v h1) (hCW₂_sub v h2)
    have hSacyc : AcyclicOn H S := hC.outsideVerts_acyclic hCE
    have hS_inP3 : ∀ s ∈ S, 3 ≤ (P.filter fun p => H.adj p s).card := by
      by_cases hSP : ∃ s ∈ S, ∃ t ∈ P, H.adj s t
      · obtain ⟨s₀, hs₀S, ⟨t, htP, hs₀t⟩, hs₀_early⟩ :=
          bd_exists_earliest_on_acyclic hSacyc (P := fun x => ∃ p ∈ P, H.adj x p) hSP
        obtain ⟨Cs₀, hCs₀_ind, hCs₀_in⟩ := bd_minCEK4_inCycle hCE s₀
        have hCs₀_PS : ∀ u ∈ Cs₀, u ∈ P ∨ u ∈ S := fun u hu => by
          by_cases huP : u ∈ P; · exact Or.inl huP
          · by_cases huW : u ∈ W
            · exact (hC.no_W_to_S hCE huW hs₀S (hCs₀_in u hu)).elim
            · exact Or.inr (mem_outsideVerts_of_not_mem huP huW)
        have hexP : ∃ p ∈ Cs₀, p ∈ P := by
          by_contra hnoP; push Not at hnoP
          exact acyclicOn_iff_no_dirCycle_in.mp hSacyc Cs₀ hCs₀_ind.1 fun u hu =>
            (hCs₀_PS u hu).resolve_left (hnoP u hu)
        have hCs₀_P : ∀ u ∈ Cs₀, u ∈ P := by
          intro u hu; by_contra hu_notP
          obtain ⟨p₁, hp₁c, hp₁P⟩ := hexP
          obtain ⟨x, hxc, y, hyc, hxy, hx_notP, hyP⟩ :=
            bd_dicycle_exists_arc_crossing hCs₀_ind.1 (P := fun v => v ∉ P) hu hu_notP hp₁c (not_not.mpr hp₁P)
          exact hs₀_early x ((hCs₀_PS x hxc).resolve_left hx_notP) (hCs₀_in x hxc) ⟨y, not_not.mp hyP, hxy⟩
        let K : Finset (Fin N) := P.erase t
        have hK3 : K.card = 3 := by rw [Finset.card_erase_of_mem htP, hP4]
        have hCs₀_eqK : Cs₀.toFinset = K := Finset.eq_of_subset_of_card_le
          (fun u hu => Finset.mem_erase.mpr
            ⟨fun hut => hCE.oriented s₀ t hs₀t (hut ▸ hCs₀_in u (List.mem_toFinset.mp hu)),
             hCs₀_P u (List.mem_toFinset.mp hu)⟩)
          (by rw [List.toFinset_card_of_nodup hCs₀_ind.1.choose_spec.1, hK3]
              exact oriented_dicycle_length_ge_three hCE.oriented hCs₀_ind.1)
        have hno_tK : ∀ k ∈ K, ¬ H.adj t k := by
          intro k hk htk
          have hks₀ : H.adj k s₀ := hCs₀_in k (List.mem_toFinset.mp (hCs₀_eqK.symm ▸ hk))
          have h5 := minCEK4_univPreds_triangle_ge_five hCE (isDirTriangle_of_adj hs₀t htk hks₀)
          have hUsubP : univPreds H {s₀, t, k} ⊆ P := by
            intro z hz
            have hzs₀ := (mem_univPreds_iff.mp hz) s₀ (by simp)
            have hzt := (mem_univPreds_iff.mp hz) t (by simp)
            by_cases hzP : z ∈ P; · exact hzP
            · by_cases hzW : z ∈ W
              · exact (hC.no_W_to_S hCE hzW hs₀S hzs₀).elim
              · exact (hs₀_early z (mem_outsideVerts_of_not_mem hzP hzW) hzs₀ ⟨t, htP, hzt⟩).elim
          have hle := Finset.card_le_card hUsubP; omega
        have hmeets_K : ∀ cy : List (Fin N), IsDirCycle H cy → (∀ v ∈ cy, v ∈ P ∨ v ∈ S) →
            ∃ k ∈ cy, k ∈ K := by
          intro cy hcy hcyPS; by_contra hnoK; push Not at hnoK
          refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hcy hCs₀_ind.1 hCW₁.1 hCW₂.1
            ?_ ?_ ?_ ?_ ?_ hCW_disj)
          all_goals intro v h1 h2
          · exact hnoK v h1 (hCs₀_eqK ▸ List.mem_toFinset.mpr h2)
          · rcases hcyPS v h1 with hP | hS
            · exact Finset.disjoint_left.mp hPW_disj hP (hCW₁W v h2)
            · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ (hCW₁W v h2))
          · rcases hcyPS v h1 with hP | hS
            · exact Finset.disjoint_left.mp hPW_disj hP (hCW₂W v h2)
            · exact (Finset.mem_sdiff.mp hS).2 (Finset.mem_union_right _ (hCW₂W v h2))
          · exact Finset.disjoint_left.mp hPW_disj (hCs₀_P v h1) (hCW₁W v h2)
          · exact Finset.disjoint_left.mp hPW_disj (hCs₀_P v h1) (hCW₂W v h2)
        have hno_SK : ∀ u ∈ S, ∀ k ∈ K, ¬ H.adj u k := by
          by_contra hex; push Not at hex
          obtain ⟨u, huS, ⟨k₀, hk₀K, huk₀⟩, hu_early⟩ :=
            bd_exists_earliest_on_acyclic hSacyc (P := fun x => ∃ k ∈ K, H.adj x k) hex
          obtain ⟨Cu, hCu_ind, hCu_in⟩ := bd_minCEK4_inCycle hCE u
          have hCu_PS : ∀ x ∈ Cu, x ∈ P ∨ x ∈ S := fun x hx => by
            by_cases hxP : x ∈ P; · exact Or.inl hxP
            · by_cases hxW : x ∈ W
              · exact (hC.no_W_to_S hCE hxW huS (hCu_in x hx)).elim
              · exact Or.inr (mem_outsideVerts_of_not_mem hxP hxW)
          obtain ⟨k₁, hk₁c, hk₁K⟩ := hmeets_K Cu hCu_ind.1 hCu_PS
          have hCu_K : ∀ x ∈ Cu, x ∈ K := by
            intro x hx; by_contra hx_notK
            obtain ⟨a, hac, b, _, hab, ha_notK, hbK⟩ :=
              bd_dicycle_exists_arc_crossing hCu_ind.1 (P := fun v => v ∉ K) hx hx_notK hk₁c (not_not.mpr hk₁K)
            rcases hCu_PS a hac with haP | haS
            · have hat : a = t := by by_contra hne; exact ha_notK (Finset.mem_erase.mpr ⟨hne, haP⟩)
              exact hno_tK b (not_not.mp hbK) (hat ▸ hab)
            · exact hu_early a haS (hCu_in a hac) ⟨b, not_not.mp hbK, hab⟩
          have hCu_eqK : Cu.toFinset = K := Finset.eq_of_subset_of_card_le
            (fun x hx => hCu_K x (List.mem_toFinset.mp hx))
            (by rw [List.toFinset_card_of_nodup hCu_ind.1.choose_spec.1, hK3]
                exact oriented_dicycle_length_ge_three hCE.oriented hCu_ind.1)
          exact hCE.oriented u k₀ huk₀ (hCu_in k₀ (List.mem_toFinset.mp (hCu_eqK.symm ▸ hk₀K)))
        intro s hsS
        obtain ⟨Cs, hCs_ind, hCs_in⟩ := bd_minCEK4_inCycle hCE s
        have hCs_PS : ∀ x ∈ Cs, x ∈ P ∨ x ∈ S := fun x hx => by
          by_cases hxP : x ∈ P; · exact Or.inl hxP
          · by_cases hxW : x ∈ W
            · exact (hC.no_W_to_S hCE hxW hsS (hCs_in x hx)).elim
            · exact Or.inr (mem_outsideVerts_of_not_mem hxP hxW)
        obtain ⟨k₁, hk₁c, hk₁K⟩ := hmeets_K Cs hCs_ind.1 hCs_PS
        have hCs_K : ∀ x ∈ Cs, x ∈ K := by
          intro x hx; by_contra hx_notK
          obtain ⟨a, hac, b, _, hab, ha_notK, hbK⟩ :=
            bd_dicycle_exists_arc_crossing hCs_ind.1 (P := fun v => v ∉ K) hx hx_notK hk₁c (not_not.mpr hk₁K)
          rcases hCs_PS a hac with haP | haS
          · have hat : a = t := by by_contra hne; exact ha_notK (Finset.mem_erase.mpr ⟨hne, haP⟩)
            exact hno_tK b (not_not.mp hbK) (hat ▸ hab)
          · exact hno_SK a haS b (not_not.mp hbK) hab
        have hle := Finset.card_le_card (show Cs.toFinset ⊆ P.filter fun p => H.adj p s from
          fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hCs_K x (List.mem_toFinset.mp hx)),
            hCs_in x (List.mem_toFinset.mp hx)⟩)
        rw [List.toFinset_card_of_nodup hCs_ind.1.choose_spec.1] at hle
        exact (oriented_dicycle_length_ge_three hCE.oriented hCs_ind.1).trans hle
      · push Not at hSP
        intro s hsS
        obtain ⟨Cs, hCs_ind, hCs_in⟩ := bd_minCEK4_inCycle hCE s
        have hCs_PS : ∀ x ∈ Cs, x ∈ P ∨ x ∈ S := fun x hx => by
          by_cases hxP : x ∈ P; · exact Or.inl hxP
          · by_cases hxW : x ∈ W
            · exact (hC.no_W_to_S hCE hxW hsS (hCs_in x hx)).elim
            · exact Or.inr (mem_outsideVerts_of_not_mem hxP hxW)
        have hexP : ∃ p ∈ Cs, p ∈ P := by
          by_contra hnoP; push Not at hnoP
          exact acyclicOn_iff_no_dirCycle_in.mp hSacyc Cs hCs_ind.1 fun u hu =>
            (hCs_PS u hu).resolve_left (hnoP u hu)
        have hCs_P : ∀ x ∈ Cs, x ∈ P := by
          intro x hx; by_contra hx_notP
          obtain ⟨p₁, hp₁c, hp₁P⟩ := hexP
          obtain ⟨a, hac, b, _, hab, ha_notP, hbP⟩ :=
            bd_dicycle_exists_arc_crossing hCs_ind.1 (P := fun v => v ∉ P) hx hx_notP hp₁c (not_not.mpr hp₁P)
          exact hSP a ((hCs_PS a hac).resolve_left ha_notP) b (not_not.mp hbP) hab
        have hle := Finset.card_le_card (show Cs.toFinset ⊆ P.filter fun p => H.adj p s from
          fun x hx => Finset.mem_filter.mpr ⟨hCs_P x (List.mem_toFinset.mp hx), hCs_in x (List.mem_toFinset.mp hx)⟩)
        rw [List.toFinset_card_of_nodup hCs_ind.1.choose_spec.1] at hle
        exact (oriented_dicycle_length_ge_three hCE.oriented hCs_ind.1).trans hle
    -- Hence zero arcs `S → W` (else `earliest_arc_S_to_W` gives a forbidden triangle `(u, w, p)`).
    have hnoSW : ∀ u ∈ S, ∀ w ∈ W, ¬ H.adj u w := by
      intro u₀ hu₀S w hwW hu₀w
      obtain ⟨u, huS, _, _, hno_tri⟩ := hC.earliest_arc_S_to_W hCE hwW ⟨u₀, hu₀S, hu₀w⟩
      have h3 := hS_inP3 u huS
      have hmiss2 : (P \ outNeighbors H w).card ≤ 2 := hC.W_miss_P_le_two hCE hwW
      have hhit2 : 2 ≤ (P.filter fun p => H.adj w p).card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := P) (p := fun p => H.adj w p)
        have hmiss_eq : (P.filter fun p => ¬ H.adj w p) = P \ outNeighbors H w := by
          ext p; simp [mem_outNeighbors_iff]
        rw [hmiss_eq] at hsum; omega
      have hinter_pos : 0 < ((P.filter fun p => H.adj p u) ∩ (P.filter fun p => H.adj w p)).card := by
        have hu := Finset.card_union_add_card_inter (P.filter fun p => H.adj p u) (P.filter fun p => H.adj w p)
        have hle := Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset (fun p => H.adj p u) P)
          (Finset.filter_subset (fun p => H.adj w p) P))
        omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hinter_pos
      exact hno_tri p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
    -- A sink `s*` of the nonempty DAG `S` sends all `7` arcs into `P` (`|P| = 4`), contradiction!
    obtain ⟨sstar, hsstarS, hsinkS⟩ := bd_exists_sink_on_acyclic hSacyc hSne
    have hsubP : outNeighbors H sstar ⊆ P := by
      intro x hx
      have hsx := mem_outNeighbors_iff.mp hx
      by_contra hx_notP
      by_cases hxW : x ∈ W
      · exact hnoSW sstar hsstarS x hxW hsx
      · exact hsinkS x (mem_outsideVerts_of_not_mem hx_notP hxW) hsx
    have hle := Finset.card_le_card hsubP
    rw [card_outNeighbors, hCE.out_regular_seven sstar, hP4] at hle; omega

/-- Whenever two distinct triangles `i₁ ≠ i₂` are fully fixed in an extended Move-1+2 terminal SCC,
the changing vertex set `changeVerts C` is acyclic. -/
lemma changeVerts_acyclic_of_two_fixed_triangles {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C)
    {i₁ i₂ : Fin 3} (hne : i₁ ≠ i₂)
    (hi₁ : ∀ j : Fin 3, (i₁, j) ∈ fixedPos C) (hi₂ : ∀ j : Fin 3, (i₂, j) ∈ fixedPos C) :
    AcyclicOn H (changeVerts C) := by
  obtain ⟨s₀, hs₀⟩ := hC.nonempty
  have hno_from_T : ∀ (i : Fin 3), (∀ j : Fin 3, (i, j) ∈ fixedPos C) →
      ∀ v ∈ triVerts s₀ i, ∀ w ∈ changeVerts C, ¬ H.adj v w := by
    intro i hi v hv w hw hvw
    rcases mem_triVerts_iff.mp hv with ⟨j, rfl⟩
    obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i, j)).mp (hi j)
    have hf : ∀ s ∈ C, s i j = s₀ i j := fun s hs => (hy s hs).trans (hy s₀ hs₀).symm
    have hemp := (hC.fixed_outNbr_inter_W hCE hf).1 (hi (j + 1))
    have hm : w ∈ outNeighbors H (s₀ i j) ∩ changeVerts C := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hvw, hw⟩
    rw [hemp] at hm; simp at hm
  have hT_P : ∀ (i : Fin 3), (∀ j : Fin 3, (i, j) ∈ fixedPos C) →
      triVerts s₀ i ⊆ fixedVerts C := fun i hi x hx => by
    rcases mem_triVerts_iff.mp hx with ⟨j, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨(i, j), hi j, mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  rw [acyclicOn_iff_no_dirCycle_in]
  intro c hc hcW
  obtain ⟨K, hK_ind, hK_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc
  have hKW : ∀ v ∈ K, v ∈ changeVerts C := fun v hv => hcW v (hK_sub v hv)
  obtain ⟨C', hC'_cyc, hC'_prop⟩ :=
    external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hK_ind
  refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad
    (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₁ 0).isDirCycle
    (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₂ 0).isDirCycle
    hK_ind.1 hC'_cyc ?_ ?_ ?_ ?_ ?_ ?_)
  · intro v h1 h2
    exact Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint (hC.hvalid s₀ hs₀) hne)
      (by rw [triVerts_eq_triple s₀ i₁ 0]; simpa using h1)
      (by rw [triVerts_eq_triple s₀ i₂ 0]; simpa using h2)
  · intro v h1 hK
    exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
      (hT_P i₁ hi₁ (by rw [triVerts_eq_triple s₀ i₁ 0]; simpa using h1)) (hKW v hK)
  · intro v h1 hC'
    obtain ⟨_, w, hwK, hvw⟩ := hC'_prop v hC'
    exact hno_from_T i₁ hi₁ v (by rw [triVerts_eq_triple s₀ i₁ 0]; simpa using h1) w (hKW w hwK) hvw
  · intro v h2 hK
    exact Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts
      (hT_P i₂ hi₂ (by rw [triVerts_eq_triple s₀ i₂ 0]; simpa using h2)) (hKW v hK)
  · intro v h2 hC'
    obtain ⟨_, w, hwK, hvw⟩ := hC'_prop v hC'
    exact hno_from_T i₂ hi₂ v (by rw [triVerts_eq_triple s₀ i₂ 0]; simpa using h2) w (hKW w hwK) hvw
  · exact fun v hK hC' => (hC'_prop v hC').1 hK

end IsTerminalExtExchangeSCC

/-- **Theorem 5A (`ν_Δ = 3` Extended Move-1+2 Profile Massacre & `(3, 3, 2)` Lock, All `N`):**
For ANY nontrivial terminal SCC `C` of the extended Move-1 + Move-2 exchange graph in a `MinCEK4`:
1. **Fixed-Predecessor Exit Massacre (`6` profiles):** No terminal SCC has `|P| ≤ 4` with any
   triangle having `≥ 2` fixed positions (eliminating `(3,1,0), (2,2,0), (2,1,1), (3,0,0), (2,1,0), (2,0,0)`).
2. **Profile `(3, 3, 0)` impossible.**
3. **Profile `(3, 3, 1)` impossible.**
4. **Profile `(3, 2, 0)` impossible.**
5. **Profile `(3, 3, 2)` lock:** `W` is acyclic, contains a Move-2 entrant `w*`, and satisfies
   `W.card ≤ 5` (and `W.card ≤ 3` if every `w ∈ W` enters via Move 2). -/
theorem minCEK4_nuTriThree_extended_profile_massacre {N : ℕ} {H : Digraph (Fin N)}
    (hCE : MinCEK4 N H) {C : Finset (LabTriTriple N)} (hC : IsTerminalExtExchangeSCC H C) :
    -- (1) All 6 profiles with |P| ≤ 4 and max triangle fixed count ≥ 2 are impossible:
    ((fixedVerts C).card ≤ 4 →
      ∀ i : Fin 3, (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ fixedPos C).card ≤ 1) ∧
    -- (2) Profile (3, 3, 0) is impossible:
    (∀ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (∀ j : Fin 3, (i₁, j) ∈ fixedPos C) → (∀ j : Fin 3, (i₂, j) ∈ fixedPos C) →
      (∀ j : Fin 3, (i₀, j) ∈ changePos C) → False) ∧
    -- (3) Profile (3, 3, 1) is impossible:
    (∀ i₀ i₁ i₂ j₀ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (∀ j : Fin 3, (i₁, j) ∈ fixedPos C) → (∀ j : Fin 3, (i₂, j) ∈ fixedPos C) →
      (i₀, j₀) ∈ fixedPos C → (i₀, j₀ + 1) ∈ changePos C → (i₀, j₀ + 2) ∈ changePos C → False) ∧
    -- (4) Profile (3, 2, 0) is impossible:
    (∀ i₀ i₁ i₂ j₁ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (∀ j : Fin 3, (i₀, j) ∈ fixedPos C) →
      (i₁, j₁) ∈ fixedPos C → (i₁, j₁ + 1) ∈ fixedPos C → (i₁, j₁ + 2) ∈ changePos C →
      (∀ j : Fin 3, (i₂, j) ∈ changePos C) → False) ∧
    -- (5) Profile (3, 3, 2) structural lock:
    (∀ i₀ i₁ i₂ j₀ : Fin 3, i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      (∀ j : Fin 3, (i₁, j) ∈ fixedPos C) → (∀ j : Fin 3, (i₂, j) ∈ fixedPos C) →
      (i₀, j₀) ∈ fixedPos C → (i₀, j₀ + 1) ∈ fixedPos C → (i₀, j₀ + 2) ∈ changePos C →
      AcyclicOn H (changeVerts C) ∧
      (∃ wstar ∈ changeVerts C, ∃ s ∈ C, IsMove2Sink H s i₀ (j₀ + 1) wstar) ∧
      (changeVerts C).card ≤ 5 ∧
      ((∀ w ∈ changeVerts C, ∃ s ∈ C, IsMove2Sink H s i₀ (j₀ + 1) w) → (changeVerts C).card ≤ 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Fixed-Predecessor Exit Massacre for |P| ≤ 4, p₁ ≥ 2.
    intro hPle4 i
    by_contra hge2
    have hSemp := hC.outsideVerts_empty_of_fixed_le_four hCE hPle4
    have hex_adj : ∃ j : Fin 3, (i, j) ∈ fixedPos C ∧ (i, j + 1) ∈ fixedPos C := by
      have hgt1' : 1 < (Finset.univ.filter fun j : Fin 3 => (i, j) ∈ fixedPos C).card := by omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1'
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      rcases bd_fin3_eq_add_one_or_add_two hne.symm with rfl | rfl
      · exact ⟨j₁, h1, h2⟩
      · exact ⟨j₁ + 2, h2, by rwa [bd_fin3_add_two_add_one]⟩
    obtain ⟨j, hjF, hj1F⟩ := hex_adj
    obtain ⟨r, hr⟩ := (hC.mem_fixedPos_iff (i, j)).mp hjF
    have hemp := (hC.fixed_outNbr_inter_W hCE hr).1 hj1F
    have hrP : r ∈ fixedVerts C := by
      obtain ⟨s₀, hs₀⟩ := hC.nonempty
      exact Finset.mem_biUnion.mpr ⟨(i, j), hjF, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, hr s₀ hs₀⟩⟩
    have hsubP : outNeighbors H r ⊆ (fixedVerts C).erase r := by
      intro x hx
      have hrx : H.adj r x := mem_outNeighbors_iff.mp hx
      refine Finset.mem_erase.mpr ⟨fun h => by rw [h] at hrx; exact H.loopless r hrx, ?_⟩
      by_contra hx_notP
      by_cases hxW : x ∈ changeVerts C
      · have hm : x ∈ outNeighbors H r ∩ changeVerts C := Finset.mem_inter.mpr ⟨hx, hxW⟩
        rw [hemp] at hm; simp at hm
      · have hxS : x ∈ outsideVerts C := mem_outsideVerts_of_not_mem hx_notP hxW
        rw [hSemp] at hxS; simp at hxS
    have hle := Finset.card_le_card hsubP
    rw [card_outNeighbors, hCE.out_regular_seven r, Finset.card_erase_of_mem hrP] at hle; omega
  · -- (2) Profile (3, 3, 0).
    intro i₀ i₁ i₂ _ _ h12 hi₁ hi₂ hi₀
    have hWacyc := hC.changeVerts_acyclic_of_two_fixed_triangles hCE h12 hi₁ hi₂
    obtain ⟨s₀, hs₀⟩ := hC.nonempty
    refine acyclicOn_iff_no_dirCycle_in.mp hWacyc [s₀ i₀ 0, s₀ i₀ 1, s₀ i₀ 2]
      (isLabDisjTriple_tri_isDirTriangle (hC.hvalid s₀ hs₀) i₀ 0).isDirCycle fun v hv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨(i₀, 0), hi₀ 0, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(i₀, 1), hi₀ 1, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(i₀, 2), hi₀ 2, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
  · -- (3) Profile (3, 3, 1).
    intro i₀ i₁ i₂ j₀ h01 h02 h12 hi₁ hi₂ hf_fix h1_chg h2_chg
    have hWacyc := hC.changeVerts_acyclic_of_two_fixed_triangles hCE h12 hi₁ hi₂
    obtain ⟨s₀, hs₀⟩ := hC.nonempty
    set f := s₀ i₀ j₀
    have hf_eq : ∀ s ∈ C, s i₀ j₀ = f := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j₀)).mp hf_fix; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hT1_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₁ j = s₀ i₁ j := fun j s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j)).mp (hi₁ j); exact (hy s hs).trans (hy s₀ hs₀).symm
    have hT2_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₂ j = s₀ i₂ j := fun j s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₂, j)).mp (hi₂ j); exact (hy s hs).trans (hy s₀ hs₀).symm
    obtain ⟨b, hb_occ⟩ := hC.occSet_nonempty (i₀, j₀ + 2)
    have hbW : b ∈ changeVerts C := Finset.mem_biUnion.mpr ⟨(i₀, j₀ + 2), h2_chg, hb_occ⟩
    have hbf : H.adj b f := by
      rcases IsTerminalExtExchangeSCC.mem_occSet_iff.mp hb_occ with ⟨s, hs, rfl⟩
      have h := (hC.hvalid s hs).2 i₀ (j₀ + 2); rwa [bd_fin3_add_two_add_one, hf_eq s hs] at h
    have hP_eq : fixedVerts C = triVerts s₀ i₁ ∪ triVerts s₀ i₂ ∪ {f} := by
      ext x; simp only [fixedVerts, Finset.mem_biUnion, Finset.mem_union, Finset.mem_singleton, mem_triVerts_iff]
      constructor
      · rintro ⟨⟨a, c⟩, hacF, hxo⟩
        rcases IsTerminalExtExchangeSCC.mem_occSet_iff.mp hxo with ⟨s, hs, rfl⟩
        by_cases ha1 : a = i₁
        · subst ha1; exact Or.inl (Or.inl ⟨c, (hT1_eq c s hs).symm⟩)
        · by_cases ha2 : a = i₂
          · subst ha2; exact Or.inl (Or.inr ⟨c, (hT2_eq c s hs).symm⟩)
          · have ha0 : a = i₀ := bd_fin3_third_eq h12 h01.symm h02.symm ha1 ha2
            subst ha0
            have hc0 : c = j₀ := by
              by_contra hne
              rcases bd_fin3_eq_add_one_or_add_two hne with rfl | rfl
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hacF h1_chg
              · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hacF h2_chg
            subst hc0; exact Or.inr (hf_eq s hs)
      · rintro ((⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl)
        · exact ⟨(i₁, j), hi₁ j, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
        · exact ⟨(i₂, j), hi₂ j, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
        · exact ⟨(i₀, j₀), hf_fix, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
    have hb_noP : fixedVerts C ∩ inNeighbors H b = ∅ := by
      ext p; simp only [Finset.mem_inter, mem_inNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
      intro hpP hpb
      rw [hP_eq] at hpP
      simp only [Finset.mem_union] at hpP
      rcases hpP with (hpT1 | hpT2) | hpf
      · rcases mem_triVerts_iff.mp hpT1 with ⟨j, rfl⟩
        have hemp := (hC.fixed_outNbr_inter_W hCE (hT1_eq j)).1 (hi₁ (j + 1))
        have hm : b ∈ outNeighbors H (s₀ i₁ j) ∩ changeVerts C := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpb, hbW⟩
        rw [hemp] at hm; simp at hm
      · rcases mem_triVerts_iff.mp hpT2 with ⟨j, rfl⟩
        have hemp := (hC.fixed_outNbr_inter_W hCE (hT2_eq j)).1 (hi₂ (j + 1))
        have hm : b ∈ outNeighbors H (s₀ i₂ j) ∩ changeVerts C := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpb, hbW⟩
        rw [hemp] at hm; simp at hm
      · rw [Finset.mem_singleton.mp hpf] at hpb
        exact hCE.oriented b f hbf hpb
    have hb_noS := hC.no_S_to_W_of_P_inNbr_empty hCE hbW hb_noP
    obtain ⟨Cb, hCb_ind, hCb_in⟩ := bd_minCEK4_inCycle hCE b
    refine acyclicOn_iff_no_dirCycle_in.mp hWacyc Cb hCb_ind.1 fun u hu => ?_
    by_contra hu_notW
    by_cases huP : u ∈ fixedVerts C
    · have hm : u ∈ fixedVerts C ∩ inNeighbors H b := Finset.mem_inter.mpr ⟨huP, mem_inNeighbors_iff.mpr (hCb_in u hu)⟩
      rw [hb_noP] at hm; simp at hm
    · exact hb_noS u (mem_outsideVerts_of_not_mem huP hu_notW) (hCb_in u hu)
  · -- (4) Profile (3, 2, 0).
    intro i₀ i₁ i₂ j₁ h01 h02 h12 hi₀ hr_fix hf_fix ha_chg hi₂
    obtain ⟨s₀, hs₀⟩ := hC.nonempty
    set P := fixedVerts C; set W := changeVerts C; set S := outsideVerts C
    set r := s₀ i₁ j₁; set f := s₀ i₁ (j₁ + 1)
    set A := occSet C (i₁, j₁ + 2); set L := W \ A
    have hr_eq : ∀ s ∈ C, s i₁ j₁ = r := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁)).mp hr_fix; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hf_eq : ∀ s ∈ C, s i₁ (j₁ + 1) = f := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j₁ + 1)).mp hf_fix; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hT_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₀ j = s₀ i₀ j := fun j s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j)).mp (hi₀ j); exact (hy s hs).trans (hy s₀ hs₀).symm
    have hj1_wrap : (j₁ + 1 : Fin 3) + 1 = j₁ + 2 := bd_fin3_add_one_add_one j₁
    have hf_outW : outNeighbors H f ∩ W = A := by
      have := (hC.fixed_outNbr_inter_W hCE hf_eq).2 (by rwa [hj1_wrap])
      rwa [hj1_wrap] at this
    have hA_le7 : A.card ≤ 7 := by
      rw [← hf_outW]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (by rw [card_outNeighbors, hCE.out_regular_seven f])
    have hP_eq : P = triVerts s₀ i₀ ∪ {r, f} := by
      ext x; simp only [P, fixedVerts, Finset.mem_biUnion, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, mem_triVerts_iff]
      constructor
      · rintro ⟨⟨a, b⟩, habF, hx⟩
        rcases IsTerminalExtExchangeSCC.mem_occSet_iff.mp hx with ⟨s, hs, rfl⟩
        by_cases ha0 : a = i₀
        · subst ha0; exact Or.inl ⟨b, (hT_eq b s hs).symm⟩
        · have ha1 : a = i₁ := by
            by_contra hne
            exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF
              (bd_fin3_third_eq h01 h02 h12 ha0 hne ▸ hi₂ b)
          subst ha1
          have hb : b = j₁ ∨ b = j₁ + 1 := by
            by_contra hno; push Not at hno
            exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) habF
              (bd_fin3_eq_add_two_of_ne hno.1 hno.2 ▸ ha_chg)
          rcases hb with rfl | rfl
          · exact Or.inr (Or.inl (hr_eq s hs))
          · exact Or.inr (Or.inr (hf_eq s hs))
      · rintro (⟨j, rfl⟩ | rfl | rfl)
        · exact ⟨(i₀, j), hi₀ j, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
        · exact ⟨(i₁, j₁), hr_fix, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
        · exact ⟨(i₁, j₁ + 1), hf_fix, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s₀, hs₀, rfl⟩⟩
    have hL_noP_in : ∀ x ∈ L, P ∩ inNeighbors H x = ∅ := by
      intro x hxL; obtain ⟨hxW, hxnotA⟩ := Finset.mem_sdiff.mp hxL
      ext p; simp only [Finset.mem_inter, mem_inNeighbors_iff, Finset.notMem_empty, iff_false, not_and]
      intro hpP hpx; rw [hP_eq] at hpP
      rcases Finset.mem_union.mp hpP with hpT | hprf
      · rcases mem_triVerts_iff.mp hpT with ⟨j, rfl⟩
        have hemp := (hC.fixed_outNbr_inter_W hCE (hT_eq j)).1 (hi₀ (j + 1))
        have hm : x ∈ outNeighbors H (s₀ i₀ j) ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpx, hxW⟩
        rw [hemp] at hm; simp at hm
      · rcases Finset.mem_insert.mp hprf with rfl | hpf
        · have hemp := (hC.fixed_outNbr_inter_W hCE hr_eq).1 hf_fix
          have hm : x ∈ outNeighbors H r ∩ W := Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpx, hxW⟩
          rw [hemp] at hm; simp at hm
        · rw [Finset.mem_singleton.mp hpf] at hpx
          exact hxnotA (hf_outW ▸ Finset.mem_inter.mpr ⟨mem_outNeighbors_iff.mpr hpx, hxW⟩)
    have hL_noS_in : ∀ x ∈ L, ∀ u ∈ S, ¬ H.adj u x := fun x hxL =>
      hC.no_S_to_W_of_P_inNbr_empty hCE (Finset.mem_sdiff.mp hxL).1 (hL_noP_in x hxL)
    have hL_inW6 : ∀ x ∈ L, 6 ≤ (W.filter fun w => H.adj w x).card := by
      intro x hxL
      have h6 := hC.W_inDeg_ge_six hCE (Finset.mem_sdiff.mp hxL).1
      have hsub : inNeighbors H x ⊆ W.filter fun w => H.adj w x := by
        intro u hu; have hux := mem_inNeighbors_iff.mp hu
        refine Finset.mem_filter.mpr ⟨?_, hux⟩
        by_cases huW : u ∈ W; · exact huW
        · by_cases huP : u ∈ P
          · have hm : u ∈ P ∩ inNeighbors H x := Finset.mem_inter.mpr ⟨huP, hu⟩
            rw [hL_noP_in x hxL] at hm; simp at hm
          · exact (hL_noS_in x hxL u (mem_outsideVerts_of_not_mem huP huW) hux).elim
      have hle := Finset.card_le_card hsub; rw [card_inNeighbors] at hle; omega
    have hL_mem_i2 : ∀ s ∈ C, ∀ c d : Fin 3, s c d ∈ L → c = i₂ := by
      intro s hs c d hyL
      by_contra hne
      have hynotP : s c d ∉ P := fun hP =>
        Finset.disjoint_left.mp hC.fixedVerts_disjoint_changeVerts hP (Finset.mem_sdiff.mp hyL).1
      by_cases hc0 : c = i₀
      · subst hc0; exact hynotP (Finset.mem_biUnion.mpr ⟨(c, d), hi₀ d,
          IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
      · have hc1 : c = i₁ := bd_fin3_third_eq h02 h01 h12.symm hc0 hne
        subst hc1
        rcases hC.fixedPos_or_changePos (c, d) with hF | hCh
        · exact hynotP (Finset.mem_biUnion.mpr ⟨(c, d), hF, IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩⟩)
        · have hd : d = j₁ + 2 := by
            by_contra hned
            rcases bd_fin3_eq_or_add_one_of_ne_add_two hned with rfl | rfl
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hr_fix hCh
            · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) hf_fix hCh
          exact (Finset.mem_sdiff.mp hyL).2 (hd ▸ IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩)
    have hL_out_le2 : ∀ x ∈ L, (L.filter fun y => H.adj x y).card ≤ 2 := by
      intro x hxL; obtain ⟨hxW, hxnotA⟩ := Finset.mem_sdiff.mp hxL
      rcases Finset.mem_biUnion.mp hxW with ⟨⟨a, b⟩, habC, hx_occ⟩
      have ha2 : a = i₂ := by
        rcases IsTerminalExtExchangeSCC.mem_occSet_iff.mp hx_occ with ⟨s, hs, rfl⟩
        exact hL_mem_i2 s hs a b hxL
      subst ha2
      obtain ⟨s, hs, _, _, _, _, hsink, hpre, _, _⟩ := hC.exists_entry_step hCE habC hx_occ
      have hsub : (L.filter fun y => H.adj x y) ⊆ {s a b, s a (b + 1)} := by
        intro y hy; obtain ⟨hyL, hxy⟩ := Finset.mem_filter.mp hy
        have hyT : y ∈ tripleVerts s := by by_contra hnot; exact hsink y hnot hxy
        rcases mem_tripleVerts_iff.mp hyT with ⟨c, d, rfl⟩
        have hc2 : c = a := hL_mem_i2 s hs c d hyL
        subst hc2
        have hd_ne : d ≠ b - 1 := fun h => hCE.oriented _ _ hpre (h ▸ hxy)
        rcases bd_fin3_mem_three d b with h | rfl | rfl
        · exact (hd_ne h).elim
        · simp
        · simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hA_out_le3 : ∀ a ∈ A, (L.filter fun y => H.adj a y).card ≤ 3 := by
      intro a haA
      obtain ⟨s, hs, _, _, _, _, hsink, _, _, _⟩ := hC.exists_entry_step hCE ha_chg haA
      have hsub : (L.filter fun y => H.adj a y) ⊆ triVerts s i₂ := by
        intro y hy; obtain ⟨hyL, hay⟩ := Finset.mem_filter.mp hy
        have hyT : y ∈ tripleVerts s := by by_contra hnot; exact hsink y hnot hay
        rcases mem_tripleVerts_iff.mp hyT with ⟨c, d, rfl⟩
        exact hL_mem_i2 s hs c d hyL ▸ mem_triVerts_iff.mpr ⟨d, rfl⟩
      exact (Finset.card_le_card hsub).trans (isLabDisjTriple_triVerts_card (hC.hvalid s hs) i₂).le
    have hA_sub_W : A ⊆ W := fun a ha => Finset.mem_biUnion.mpr ⟨(i₁, j₁ + 2), ha_chg, ha⟩
    have hW_eq_LA : W = L ∪ A := by
      ext x; simp only [L, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => by tauto, fun h => h.elim And.left (fun ha => hA_sub_W ha)⟩
    have hL_le5 : L.card ≤ 5 := by
      have h1 : 6 * L.card ≤ ∑ x ∈ L, (W.filter fun w => H.adj w x).card := by
        calc 6 * L.card = ∑ _x ∈ L, 6 := by simp [mul_comm]
          _ ≤ ∑ x ∈ L, (W.filter fun w => H.adj w x).card := Finset.sum_le_sum hL_inW6
      rw [bd_sum_inDeg_eq_sum_outDeg_on H W L, hW_eq_LA, Finset.sum_union Finset.sdiff_disjoint] at h1
      change 6 * L.card ≤ (∑ x ∈ L, (L.filter fun y => H.adj x y).card) +
        ∑ a ∈ A, (L.filter fun y => H.adj a y).card at h1
      have h2 : ∑ x ∈ L, (L.filter fun y => H.adj x y).card ≤ 2 * L.card := by
        calc ∑ x ∈ L, (L.filter fun y => H.adj x y).card ≤ ∑ _x ∈ L, 2 := Finset.sum_le_sum hL_out_le2
          _ = 2 * L.card := by simp [mul_comm]
      have h3 : ∑ a ∈ A, (L.filter fun y => H.adj a y).card ≤ 3 * A.card := by
        calc ∑ a ∈ A, (L.filter fun y => H.adj a y).card ≤ ∑ _a ∈ A, 3 := Finset.sum_le_sum hA_out_le3
          _ = 3 * A.card := by simp [mul_comm]
      omega
    have hL_miss_f : ∀ x ∈ L, ¬ H.adj x f := by
      intro x hxL hxf
      have h6 := hL_inW6 x hxL
      have hex_A : ∃ z ∈ A, H.adj z x := by
        by_contra hno; push Not at hno
        have hsub : (W.filter fun w => H.adj w x) ⊆ L.erase x := fun w hw => by
          obtain ⟨hwW, hwx⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨fun h => H.loopless x (h ▸ hwx),
            Finset.mem_sdiff.mpr ⟨hwW, fun hwA => hno w hwA hwx⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxL] at hle; omega
      obtain ⟨z, hzA, hzx⟩ := hex_A
      have hfz : H.adj f z := mem_outNeighbors_iff.mp (Finset.mem_inter.mp (hf_outW.symm ▸ hzA)).1
      have h5 := minCEK4_univPreds_triangle_ge_five hCE (isDirTriangle_of_adj hfz hzx hxf)
      have hUsub : univPreds H {f, z, x} ⊆ L.erase x := by
        intro u hu
        have huf := (mem_univPreds_iff.mp hu) f (by simp)
        have hux := (mem_univPreds_iff.mp hu) x (by simp)
        have huW : u ∈ W := by
          by_contra hu_notW
          by_cases huP : u ∈ P
          · have hm : u ∈ P ∩ inNeighbors H x := Finset.mem_inter.mpr ⟨huP, mem_inNeighbors_iff.mpr hux⟩
            rw [hL_noP_in x hxL] at hm; simp at hm
          · exact hL_noS_in x hxL u (mem_outsideVerts_of_not_mem huP hu_notW) hux
        refine Finset.mem_erase.mpr ⟨fun h => H.loopless x (h ▸ hux), Finset.mem_sdiff.mpr ⟨huW, fun huA => ?_⟩⟩
        exact hCE.oriented f u (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (hf_outW.symm ▸ huA)).1) huf
      have hle := Finset.card_le_card hUsub
      rw [Finset.card_erase_of_mem hxL] at hle; omega
    have hW_miss_f : ∀ w ∈ W, ¬ H.adj w f := fun w hw => by
      by_cases hwA : w ∈ A
      · exact hCE.oriented f w (mem_outNeighbors_iff.mp (Finset.mem_inter.mp (hf_outW.symm ▸ hwA)).1)
      · exact hL_miss_f w (Finset.mem_sdiff.mpr ⟨hw, hwA⟩)
    let Occ2 : Finset (Fin N) := occSet C (i₂, 0) ∪ occSet C (i₂, 1) ∪ occSet C (i₂, 2)
    have hOcc2_sub_W : Occ2 ⊆ W := fun w hw => by
      simp only [Occ2, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · exact Finset.mem_biUnion.mpr ⟨(i₂, 0), hi₂ 0, h⟩
      · exact Finset.mem_biUnion.mpr ⟨(i₂, 1), hi₂ 1, h⟩
      · exact Finset.mem_biUnion.mpr ⟨(i₂, 2), hi₂ 2, h⟩
    have hOcc2_ge4 : 4 ≤ Occ2.card := by
      obtain ⟨w₀, hw₀⟩ := hC.occSet_nonempty (i₂, 0)
      obtain ⟨s, hs, _, _, _, hw₀_notT, _, _, _, _⟩ := hC.exists_entry_step hCE (hi₂ 0) hw₀
      have hw₀_not2 : w₀ ∉ triVerts s i₂ := fun hm =>
        hw₀_notT (tripleVerts_eq_biUnion s ▸ Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, hm⟩)
      have hsub : insert w₀ (triVerts s i₂) ⊆ Occ2 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hw₀)
        · rcases mem_triVerts_iff.mp hxT with ⟨j, rfl⟩
          fin_cases j
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩))
          · exact Finset.mem_union_right _ (IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw₀_not2, isLabDisjTriple_triVerts_card (hC.hvalid s hs) i₂] at hle; omega
    let Target4 : Finset (Fin N) := insert r (triVerts s₀ i₀)
    have hr_notT : r ∉ triVerts s₀ i₀ :=
      Finset.disjoint_right.mp (isLabDisjTriple_triVerts_disjoint (hC.hvalid s₀ hs₀) h01)
        (mem_triVerts_iff.mpr ⟨j₁, rfl⟩)
    have hTarget4 : 4 ≤ Target4.card := by
      rw [Finset.card_insert_of_notMem hr_notT, isLabDisjTriple_triVerts_card (hC.hvalid s₀ hs₀) i₀]
    refine minCEK4_no_K44_on_Y hCE (fun w hw => hC.changeVerts_onTriangle (hOcc2_sub_W hw))
      hOcc2_ge4 hTarget4 fun w hw x hx => ?_
    have hex_b : ∃ b : Fin 3, w ∈ occSet C (i₂, b) := by
      simp only [Occ2, Finset.mem_union] at hw
      rcases hw with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨b, hwb⟩ := hex_b
    obtain ⟨s, hs, _, _, _, _, _, hpre, _, hcase⟩ := hC.exists_entry_step hCE (hi₂ b) hwb
    have hw_not_f : ¬ H.adj w (s i₁ (j₁ + 1)) := by
      rw [hf_eq s hs]; exact hW_miss_f w (hOcc2_sub_W hw)
    rcases hcase with ⟨hw322, _⟩ | hm2
    · obtain ⟨i', j', _, _, hhit⟩ := isSink322_miss_spec hCE (hC.hvalid s hs) hw322 hpre
      have hpair_eq : (i', j') = (i₁, j₁ + 1) := by
        by_contra hne
        exact hw_not_f (hhit i₁ (j₁ + 1) (fun h => h12 (Prod.mk.inj h).1) (fun h => hne h.symm))
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · rw [← hr_eq s hs]
        exact hhit i₁ j₁ (fun h => h12 (Prod.mk.inj h).1)
          (fun h => bd_fin3_add_one_ne j₁ (Prod.mk.inj (h.trans hpair_eq)).2.symm)
      · rcases mem_triVerts_iff.mp hxT with ⟨j, rfl⟩
        rw [← hT_eq j s hs]
        exact hhit i₀ j (fun h => h02 (Prod.mk.inj h).1)
          (fun h => h01 (Prod.mk.inj (h.trans hpair_eq)).1)
    · exact (hw_not_f (hm2.2.2.2.2 i₁ (j₁ + 1)
        (fun h => h12 (Prod.mk.inj h).1) (fun h => h12 (Prod.mk.inj h).1))).elim
  · -- (5) Profile (3, 3, 2) structural lock.
    intro i₀ i₁ i₂ j₀ h01 h02 h12 hi₁ hi₂ ha0_fix ha1_fix ha2_chg
    have hWacyc := hC.changeVerts_acyclic_of_two_fixed_triangles hCE h12 hi₁ hi₂
    obtain ⟨s₀, hs₀⟩ := hC.nonempty
    set a₀ := s₀ i₀ j₀; set a₁ := s₀ i₀ (j₀ + 1)
    have ha0_eq : ∀ s ∈ C, s i₀ j₀ = a₀ := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j₀)).mp ha0_fix; exact (hy s hs).trans (hy s₀ hs₀).symm
    have ha1_eq : ∀ s ∈ C, s i₀ (j₀ + 1) = a₁ := fun s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₀, j₀ + 1)).mp ha1_fix; exact (hy s hs).trans (hy s₀ hs₀).symm
    have hT1_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₁ j = s₀ i₁ j := fun j s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₁, j)).mp (hi₁ j); exact (hy s hs).trans (hy s₀ hs₀).symm
    have hT2_eq : ∀ j : Fin 3, ∀ s ∈ C, s i₂ j = s₀ i₂ j := fun j s hs => by
      obtain ⟨y, hy⟩ := (hC.mem_fixedPos_iff (i₂, j)).mp (hi₂ j); exact (hy s hs).trans (hy s₀ hs₀).symm
    have hW_eq_occ : changeVerts C = occSet C (i₀, j₀ + 2) := by
      ext w; simp only [changeVerts, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨a, b⟩, habC, hwo⟩
        have ha0 : a = i₀ := by
          by_contra hne
          by_cases ha1 : a = i₁
          · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) (ha1 ▸ hi₁ b) habC
          · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C)
              (bd_fin3_third_eq h01 h02 h12 hne ha1 ▸ hi₂ b) habC
        subst ha0
        have hb2 : b = j₀ + 2 := by
          by_contra hne
          rcases bd_fin3_eq_or_add_one_of_ne_add_two hne with rfl | rfl
          · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) ha0_fix habC
          · exact Finset.disjoint_left.mp (fixedPos_disjoint_changePos C) ha1_fix habC
        rwa [hb2] at hwo
      · intro hwo; exact ⟨(i₀, j₀ + 2), ha2_chg, hwo⟩
    have hsub1 : (j₀ + 2 : Fin 3) - 1 = j₀ + 1 := by fin_cases j₀ <;> decide
    obtain ⟨wstar, hwstarW, hwstar_sink⟩ := bd_exists_sink_on_acyclic hWacyc hC.changeVerts_nonempty
    have hwstar_m2 : ∃ s ∈ C, IsMove2Sink H s i₀ (j₀ + 1) wstar := by
      obtain ⟨s, hs, _, _, _, _, _, _, _, hcase⟩ :=
        hC.exists_entry_step hCE ha2_chg (hW_eq_occ ▸ hwstarW)
      rcases hcase with ⟨_, hw_disp⟩ | hm2
      · exfalso
        have hdispW : s i₀ (j₀ + 2) ∈ changeVerts C :=
          hW_eq_occ.symm ▸ IsTerminalExtExchangeSCC.mem_occSet_iff.mpr ⟨s, hs, rfl⟩
        exact hwstar_sink _ hdispW hw_disp
      · rw [hsub1] at hm2; exact ⟨s, hs, hm2⟩
    let W₁ : Finset (Fin N) := (changeVerts C).filter fun w => ∀ x ∈ insert a₀ (triVerts s₀ i₁), H.adj w x
    let W₂ : Finset (Fin N) := (changeVerts C).filter fun w => ∀ x ∈ insert a₀ (triVerts s₀ i₂), H.adj w x
    have ha0_not1 : a₀ ∉ triVerts s₀ i₁ :=
      Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint (hC.hvalid s₀ hs₀) h01)
        (mem_triVerts_iff.mpr ⟨j₀, rfl⟩)
    have ha0_not2 : a₀ ∉ triVerts s₀ i₂ :=
      Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint (hC.hvalid s₀ hs₀) h02)
        (mem_triVerts_iff.mpr ⟨j₀, rfl⟩)
    have hW1_le3 : W₁.card ≤ 3 := by
      by_contra hgt
      have hW1_4 : 4 ≤ W₁.card := by omega
      refine minCEK4_no_K44_on_Y hCE (U := W₁)
        (fun w hw => hC.changeVerts_onTriangle (Finset.mem_filter.mp hw).1)
        hW1_4 (by rw [Finset.card_insert_of_notMem ha0_not1, isLabDisjTriple_triVerts_card (hC.hvalid s₀ hs₀) i₁])
        fun w hw x hx => (Finset.mem_filter.mp hw).2 x hx
    have hW2_le3 : W₂.card ≤ 3 := by
      by_contra hgt
      have hW2_4 : 4 ≤ W₂.card := by omega
      refine minCEK4_no_K44_on_Y hCE (U := W₂)
        (fun w hw => hC.changeVerts_onTriangle (Finset.mem_filter.mp hw).1)
        hW2_4 (by rw [Finset.card_insert_of_notMem ha0_not2, isLabDisjTriple_triVerts_card (hC.hvalid s₀ hs₀) i₂])
        fun w hw x hx => (Finset.mem_filter.mp hw).2 x hx
    have hm2_mem_both : ∀ w ∈ changeVerts C, (∃ s ∈ C, IsMove2Sink H s i₀ (j₀ + 1) w) → w ∈ W₁ ∩ W₂ := by
      intro w hwW ⟨s, hs, hm2⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hwW, fun x hx => ?_⟩,
        Finset.mem_filter.mpr ⟨hwW, fun x hx => ?_⟩⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxT
        · rw [← ha0_eq s hs, ← bd_fin3_add_one_add_two j₀]; exact hm2.2.2.2.1
        · rcases mem_triVerts_iff.mp hxT with ⟨j, rfl⟩
          rw [← hT1_eq j s hs]
          exact hm2.2.2.2.2 i₁ j (fun h => h01 (Prod.mk.inj h).1.symm) (fun h => h01 (Prod.mk.inj h).1.symm)
      · rcases Finset.mem_insert.mp hx with rfl | hxT
        · rw [← ha0_eq s hs, ← bd_fin3_add_one_add_two j₀]; exact hm2.2.2.2.1
        · rcases mem_triVerts_iff.mp hxT with ⟨j, rfl⟩
          rw [← hT2_eq j s hs]
          exact hm2.2.2.2.2 i₂ j (fun h => h02 (Prod.mk.inj h).1.symm) (fun h => h02 (Prod.mk.inj h).1.symm)
    have hW_sub_un : changeVerts C ⊆ W₁ ∪ W₂ := by
      intro w hwW
      obtain ⟨s, hs, _, _, _, _, _, hpre, hnext, hcase⟩ :=
        hC.exists_entry_step hCE ha2_chg (hW_eq_occ ▸ hwW)
      have hwa0 : H.adj w a₀ := by
        rw [← ha0_eq s hs, ← bd_fin3_add_two_add_one j₀]; exact hnext
      rcases hcase with ⟨hw322, _⟩ | hm2
      · obtain ⟨i', j', hi'_ne0, _, hhit⟩ := isSink322_miss_spec hCE (hC.hvalid s hs) hw322 hpre
        by_cases hi'1 : i' = i₁
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwW, fun x hx => ?_⟩)
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hwa0
          · rcases mem_triVerts_iff.mp hxT with ⟨j, rfl⟩
            rw [← hT2_eq j s hs]
            exact hhit i₂ j (fun h => h02 (Prod.mk.inj h).1.symm) (fun h => h12 (hi'1 ▸ (Prod.mk.inj h).1.symm))
        · have hi'2 : i' = i₂ := bd_fin3_third_eq h01 h02 h12 hi'_ne0 hi'1
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwW, fun x hx => ?_⟩)
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hwa0
          · rcases mem_triVerts_iff.mp hxT with ⟨j, rfl⟩
            rw [← hT1_eq j s hs]
            exact hhit i₁ j (fun h => h01 (Prod.mk.inj h).1.symm) (fun h => h12 (hi'2 ▸ (Prod.mk.inj h).1))
      · rw [hsub1] at hm2
        exact Finset.mem_union_left _ (Finset.mem_inter.mp (hm2_mem_both w hwW ⟨s, hs, hm2⟩)).1
    have hW_le5 : (changeVerts C).card ≤ 5 := by
      have h1 := Finset.card_le_card hW_sub_un
      have h2 := Finset.card_union_add_card_inter W₁ W₂
      have h3 : 1 ≤ (W₁ ∩ W₂).card := Finset.card_pos.mpr ⟨wstar, hm2_mem_both wstar hwstarW hwstar_m2⟩
      omega
    have hpure_le3 : (∀ w ∈ changeVerts C, ∃ s ∈ C, IsMove2Sink H s i₀ (j₀ + 1) w) →
        (changeVerts C).card ≤ 3 := fun hpure => by
      have hsub : changeVerts C ⊆ W₁ := fun w hw => (Finset.mem_inter.mp (hm2_mem_both w hw (hpure w hw))).1
      exact (Finset.card_le_card hsub).trans hW1_le3
    exact ⟨hWacyc, ⟨wstar, hwstarW, hwstar_m2⟩, hW_le5, hpure_le3⟩

/-- **At Most One Double-Dominator per Triangle (in `MinCEK4`):**
For any valid labeled triple `s` of three pairwise vertex-disjoint directed triangles in a
`MinCEK4 N H`, at most one vertex of `triVerts s i` can send zero arcs into
`R = Finset.univ \ tripleVerts s`. -/
theorem minCEK4_at_most_one_no_R_exit_in_triangle {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s : LabTriTriple N} (hs : IsLabDisjTriple H s) (i : Fin 3) :
    ((triVerts s i).filter fun x => ∀ v : Fin N, v ∉ tripleVerts s → ¬ H.adj x v).card ≤ 1 := by
  by_contra hgt1
  have hgt1' : 1 < ((triVerts s i).filter fun x => ∀ v : Fin N, v ∉ tripleVerts s → ¬ H.adj x v).card := by omega
  obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp hgt1'
  obtain ⟨hxT, hx_noR⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyT, hy_noR⟩ := Finset.mem_filter.mp hy
  rcases mem_triVerts_iff.mp hxT with ⟨jx, rfl⟩
  rcases mem_triVerts_iff.mp hyT with ⟨jy, rfl⟩
  have hjne : jx ≠ jy := fun h => hxy_ne (by rw [h])
  -- Either `s i jx → s i jy` or `s i jy → s i jx`; reduce to `u → v` with both sending zero arcs to `R`.
  have hkill : ∀ j : Fin 3,
      (∀ w : Fin N, w ∉ tripleVerts s → ¬ H.adj (s i j) w) →
      (∀ w : Fin N, w ∉ tripleVerts s → ¬ H.adj (s i (j + 1)) w) → False := by
    intro j hu_noR hv_noR
    set u := s i j; set v := s i (j + 1); set w₀ := s i (j + 2)
    have huv : H.adj u v := hs.2 i j
    have hv_out_sub : outNeighbors H v ⊆ ((tripleVerts s).erase v).erase u := by
      intro z hz
      have hvz := mem_outNeighbors_iff.mp hz
      have hzT : z ∈ tripleVerts s := by by_contra hnot; exact hv_noR z hnot hvz
      exact Finset.mem_erase.mpr ⟨fun h => hCE.oriented u v huv (h ▸ hvz),
        Finset.mem_erase.mpr ⟨fun h => H.loopless v (h ▸ hvz), hzT⟩⟩
    have hu_in_T : u ∈ (tripleVerts s).erase v := Finset.mem_erase.mpr
      ⟨fun h => bd_fin3_add_one_ne j (Prod.mk.inj (hs.1 h)).2.symm, mem_tripleVerts_iff.mpr ⟨i, j, rfl⟩⟩
    have hv_out_eq : outNeighbors H v = ((tripleVerts s).erase v).erase u :=
      Finset.eq_of_subset_of_card_le hv_out_sub (by
        rw [Finset.card_erase_of_mem hu_in_T,
          Finset.card_erase_of_mem (mem_tripleVerts_iff.mpr ⟨i, j + 1, rfl⟩),
          isLabDisjTriple_tripleVerts_card hs, card_outNeighbors, hCE.out_regular_seven v])
    obtain ⟨Cv, hCv_ind, hCv_in⟩ := bd_minCEK4_inCycle hCE v
    have hCv_uR : ∀ z ∈ Cv, z = u ∨ z ∉ tripleVerts s := fun z hz => by
      by_cases hzT : z ∈ tripleVerts s
      · left; by_contra hzu
        have hzv : z ≠ v := fun h => H.loopless v (h ▸ hCv_in z hz)
        have hvz : H.adj v z := mem_outNeighbors_iff.mp
          (hv_out_eq.symm ▸ Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzv, hzT⟩⟩)
        exact hCE.oriented v z hvz (hCv_in z hz)
      · exact Or.inr hzT
    have hu_not_Cv : u ∉ Cv := by
      intro huCv
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp huCv
      have hpos : 0 < Cv.length := by omega
      have hstep := dicycle_adj_succ hCv_ind.1 idx hidx
      rw [hget] at hstep
      let nextV := Cv[(idx + 1) % Cv.length]'(Nat.mod_lt _ hpos)
      have hnext_mem : nextV ∈ Cv := List.getElem_mem _
      have hnext_ne_u : nextV ≠ u := fun h => H.loopless u (h ▸ hstep)
      exact hu_noR nextV ((hCv_uR nextV hnext_mem).resolve_left hnext_ne_u) hstep
    exact acyclicOn_iff_no_dirCycle_in.mp (isLabDisjTriple_complement_nonempty_and_acyclic hCE hs).2
      Cv hCv_ind.1 fun z hz => Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ z, (hCv_uR z hz).resolve_left fun h => hu_not_Cv (h ▸ hz)⟩
  rcases bd_fin3_eq_add_one_or_add_two hjne.symm with rfl | rfl
  · exact hkill jx hx_noR hy_noR
  · exact hkill (jx + 2) hy_noR (by rwa [bd_fin3_add_two_add_one])

/-- **Theorem 5B (`(3, 3, 1)` Surviving-Basin Gate Collapse, `M ≠ ∅` Refinement, & Sink-Gate
Separation, All `N`):**
Using `DATG.Targets.BT.K4Rotation.minCEK4_sink_gates` on any `(3, 3, 1)`-only sink triple `s` in a
`MinCEK4 N H` (`R = univ \ tripleVerts s`, `K₀ = sinks of R`, `Q = Z 0 ∪ Z 1 ∪ Z 2`,
`M = multi-type reachers in R \ Q`, `B = univ \ (M ∪ Q)`):
1. **`M ≠ ∅` Refinement & Bounded-Damage Inheritance on `B`:**
   `Disjoint M K₀`; every sink `m*` of `M` sends arcs to at least two distinct vertices `b₁, b₂ ∈ B ∩ R`
   reaching surviving sinks of distinct types; if `Q ⊆ tripleVerts s` then `m*` sends zero arcs to `K₀`
   and at least `4` arcs into `B ∩ R`; and `(H.induce B, B_dmg, r_B)` is a bounded-damage orientation
   with `B_dmg = {b ∈ B | ∃ x ∈ Q ∪ M, H.adj x b.1}` and `r_B b = 3` on `O_H(M) ∩ B` (`outDeg = 7`),
   `r_B b = |Q ∩ I_H(b)|` on `(O_H(Q) \ O_H(M)) ∩ B`.
2. **Single-Type Forced Internal Gates:**
   If every sink of `R` has the same `1`-hit triangle `i₀`, then for every `j ≠ i₀`,
   `(Z j).card = 1 ∧ Z j ⊆ R` (both gates lie strictly inside `R`).
3. **Surviving-Basin Entrance Collapse, Move-2 `Y`-Lock, & Stuck-Sink Gate Dichotomy:**
   Whenever `M = ∅` and `Disjoint Q (triVerts s j₁ ∪ triVerts s j₂)` (`i₀, j₁, j₂` pairwise distinct):
   - the surviving basin `A_surv = {v ∈ R \ Q | v reaches a surviving type-`i₀` sink in R \ Q}`
     satisfies `A_surv ⊆ {v | ∃ t ∈ triVerts s i₀, H.adj t v}` and `A_surv.card ≤ 18`;
   - for every Move-2 sink `sv ∈ R \ Q` (`IsMove2Sink H s i₀ j sv`), every `u ∈ U_H(s i₀ (j+2), s i₀ j, sv) \ Q`
     lies in `A_surv`, receives `s i₀ (j + 1) → u`, and forms the directed triangle `(s i₀ j, s i₀ (j+1), u)`;
   - for every stuck sink `v ∈ R \ Q` (`IsSurvivingSinkType H s Q i₀ v`, `H.adj v (s i₀ j₀)`,
     `¬ H.adj (s i₀ (j₀ + 1)) v`), `v` has an induced in-cycle `Cv` with
     `Cv.toFinset ∩ tripleVerts s = {s i₀ (j₀ + 2)}` and either
     `∃ t ∈ triVerts s j₁ ∪ triVerts s j₂, H.adj t (s i₀ (j₀ + 2))` or
     `∃ z ∈ Z j₁ ∪ Z j₂, z ∈ Cv ∧ H.adj z v`.
4. **Sink-Gate Separation & Universal-Predecessor Count:**
   For any `i : Fin 3`, if `b ∈ Z i ∩ K₀`, zero simple paths in `R` go from `triVerts s i` to
   `(R ∩ univPreds H (triVerts s i)).erase b`; and for distinct `j₁ ≠ j₂`,
   `2 ≤ max (R ∩ univPreds H (triVerts s j₁)).card (R ∩ univPreds H (triVerts s j₂)).card`. -/
theorem minCEK4_sink331_gate_collapse {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {s : LabTriTriple N} (hs : IsLabDisjTriple H s)
    (h331_only : ∀ v : Fin N, v ∉ tripleVerts s →
      (∀ u : Fin N, u ∉ tripleVerts s → ¬ H.adj v u) → IsSink331 H s v) :
    let R : Finset (Fin N) := Finset.univ \ tripleVerts s
    let K₀ : Finset (Fin N) := R.filter fun v => ∀ u ∈ R, ¬ H.adj v u
    ∃ Z : Fin 3 → Finset (Fin N),
      (∀ i : Fin 3, Z i ⊆ triVerts s i ∪ R ∧ (Z i).card ≤ 1 ∧
        ∀ p : List (Fin N), ∀ hne : p ≠ [],
          p.Nodup → IsDirWalk H p → p.head hne ∈ triVerts s i →
          (∀ u ∈ p.tail, u ∈ R) → p.getLast hne ∈ R ∩ univPreds H (triVerts s i) →
          ∃ z ∈ p, z ∈ Z i) ∧
      let Q : Finset (Fin N) := Z 0 ∪ Z 1 ∪ Z 2
      let M : Finset (Fin N) := (R \ Q).filter fun v =>
        ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
          (∃ t₁ : Fin N, IsSurvivingSinkType H s Q i₁ t₁ ∧ ReachesInSet H (R \ Q) v t₁) ∧
          (∃ t₂ : Fin N, IsSurvivingSinkType H s Q i₂ t₂ ∧ ReachesInSet H (R \ Q) v t₂)
      let B : Finset (Fin N) := Finset.univ \ (M ∪ Q)
      -- (1) M ≠ ∅ refinement & bounded-damage inheritance on B:
      (M.Nonempty →
        Disjoint M K₀ ∧
        (∀ mstar ∈ M, (∀ m ∈ M, ¬ H.adj mstar m) →
          (∃ b₁ ∈ B ∩ R, ∃ b₂ ∈ B ∩ R, b₁ ≠ b₂ ∧ H.adj mstar b₁ ∧ H.adj mstar b₂ ∧
            ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
              (∃ t₁ : Fin N, IsSurvivingSinkType H s Q i₁ t₁ ∧ ReachesInSet H (R \ Q) b₁ t₁) ∧
              (∃ t₂ : Fin N, IsSurvivingSinkType H s Q i₂ t₂ ∧ ReachesInSet H (R \ Q) b₂ t₂)) ∧
          (Q ⊆ tripleVerts s →
            (∀ v ∈ K₀, ¬ H.adj mstar v) ∧
            4 ≤ ((B ∩ R).filter fun b => H.adj mstar b).card)) ∧
        let Bdmg : Finset {v : Fin N // v ∈ B} :=
          Finset.univ.filter fun b => ∃ x ∈ Q ∪ M, H.adj x b.1
        let rB : {v : Fin N // v ∈ B} → ℕ := fun b =>
          if ∃ m ∈ M, H.adj m b.1 then 3 else (Q.filter fun q => H.adj q b.1).card
        IsBoundedDamage (H.induce B) Bdmg rB ∧
        (∀ b : {v : Fin N // v ∈ B}, (∃ m ∈ M, H.adj m b.1) → outDeg (H.induce B) b = 7)) ∧
      -- (2) Single-type forced internal gates:
      (∀ i₀ : Fin 3, (∀ v ∈ K₀, triHitCount H s v i₀ = 1 ∧ ∀ j : Fin 3, j ≠ i₀ → triHitCount H s v j = 3) →
        ∀ j : Fin 3, j ≠ i₀ → (Z j).card = 1 ∧ Z j ⊆ R) ∧
      -- (3) Surviving-basin entrance collapse, Move-2 Y-lock, & stuck-sink gate dichotomy:
      (∀ i₀ j₁ j₂ : Fin 3, i₀ ≠ j₁ → i₀ ≠ j₂ → j₁ ≠ j₂ →
        M = ∅ → Disjoint Q (triVerts s j₁ ∪ triVerts s j₂) →
        let Asurv : Finset (Fin N) := (R \ Q).filter fun v =>
          ∃ t : Fin N, IsSurvivingSinkType H s Q i₀ t ∧ ReachesInSet H (R \ Q) v t
        (∀ v ∈ Asurv, ∃ t ∈ triVerts s i₀, H.adj t v) ∧
        Asurv.card ≤ 18 ∧
        (∀ (j : Fin 3) (sv : Fin N), sv ∈ R \ Q → IsMove2Sink H s i₀ j sv →
          ∀ u ∈ univPreds H {s i₀ (j + 2), s i₀ j, sv} \ Q,
            u ∈ Asurv ∧ H.adj (s i₀ (j + 1)) u ∧ IsDirTriangle H (s i₀ j) (s i₀ (j + 1)) u) ∧
        (∀ (j₀ : Fin 3) (v : Fin N), IsSurvivingSinkType H s Q i₀ v →
          H.adj v (s i₀ j₀) → ¬ H.adj (s i₀ (j₀ + 1)) v →
          ∃ Cv : List (Fin N), IsInducedDirCycle H Cv ∧ (∀ x ∈ Cv, H.adj x v) ∧
            Cv.toFinset ∩ tripleVerts s = {s i₀ (j₀ + 2)} ∧
            ((∃ t ∈ triVerts s j₁ ∪ triVerts s j₂, H.adj t (s i₀ (j₀ + 2))) ∨
             (∃ z ∈ Z j₁ ∪ Z j₂, z ∈ Cv ∧ H.adj z v)))) ∧
      -- (4) Sink-gate separation & universal-predecessor count:
      ((∀ (i : Fin 3) (b : Fin N), b ∈ Z i → b ∈ K₀ →
        ∀ p : List (Fin N), ∀ hne : p ≠ [],
          p.Nodup → IsDirWalk H p → p.head hne ∈ triVerts s i →
          (∀ u ∈ p.tail, u ∈ R) → p.getLast hne ∈ (R ∩ univPreds H (triVerts s i)).erase b → False) ∧
       (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
        2 ≤ max (R ∩ univPreds H (triVerts s j₁)).card (R ∩ univPreds H (triVerts s j₂)).card)) := by
  intro R K₀
  have hR_acyc : AcyclicOn H R := (isLabDisjTriple_complement_nonempty_and_acyclic hCE hs).2
  obtain ⟨Z, hZ, hgates⟩ := minCEK4_sink_gates hCE hs h331_only
  refine ⟨Z, hZ, ?_, ?_, ?_, ?_⟩
  · -- Part (1): M ≠ ∅ refinement & bounded-damage inheritance on B.
    intro hMne
    set Q : Finset (Fin N) := Z 0 ∪ Z 1 ∪ Z 2
    set M : Finset (Fin N) := (R \ Q).filter fun v =>
      ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
        (∃ t₁ : Fin N, IsSurvivingSinkType H s Q i₁ t₁ ∧ ReachesInSet H (R \ Q) v t₁) ∧
        (∃ t₂ : Fin N, IsSurvivingSinkType H s Q i₂ t₂ ∧ ReachesInSet H (R \ Q) v t₂)
    set B : Finset (Fin N) := Finset.univ \ (M ∪ Q)
    rcases hgates with hMempty | ⟨hQ3, hZ1, hZdisj, _, _, _, _, hnoBM, hQM, hM_noTri, hMB_missQ,
        horiB, hdegB4, _, _⟩
    · exact (Finset.nonempty_iff_ne_empty.mp hMne hMempty).elim
    have hK₀_Y : ∀ v ∈ K₀, OnTriangle H v := by
      intro v hv
      obtain ⟨hvR, hvsink⟩ := Finset.mem_filter.mp hv
      have hv_notT : v ∉ tripleVerts s := (Finset.mem_sdiff.mp hvR).2
      obtain ⟨_, _, i₀, _, h3⟩ := h331_only v hv_notT fun u hu => hvsink u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
      let j₁ := i₀ + 1; let j₂ := i₀ + 2
      have h10 : j₁ ≠ i₀ := bd_fin3_add_one_ne i₀
      have h20 : j₂ ≠ i₀ := bd_fin3_add_two_ne i₀
      have h12 : j₁ ≠ j₂ := (bd_fin3_add_two_ne_add_one i₀).symm
      have hvU1 : v ∈ univPreds H (triVerts s j₁) := mem_univPreds_iff.mpr fun x hx => by
        have heq : (triVerts s j₁).filter (fun w => H.adj v w) = triVerts s j₁ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [isLabDisjTriple_triVerts_card hs j₁]; exact (h3 j₁ h10).ge)
        exact (Finset.mem_filter.mp (heq.symm ▸ hx)).2
      have hvU2 : v ∈ univPreds H (triVerts s j₂) := mem_univPreds_iff.mpr fun x hx => by
        have heq : (triVerts s j₂).filter (fun w => H.adj v w) = triVerts s j₂ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [isLabDisjTriple_triVerts_card hs j₂]; exact (h3 j₂ h20).ge)
        exact (Finset.mem_filter.mp (heq.symm ▸ hx)).2
      have hdisj12 := isLabDisjTriple_triVerts_disjoint hs h12
      rw [triVerts_eq_triple s j₁ 0] at hvU1 hdisj12
      rw [triVerts_eq_triple s j₂ 0] at hvU2 hdisj12
      exact (minCEK4_double_dominator_in_Y_and_card_le_three hCE
        (isLabDisjTriple_tri_isDirTriangle hs j₁ 0) (isLabDisjTriple_tri_isDirTriangle hs j₂ 0) hdisj12).1
        v (Finset.mem_inter.mpr ⟨hvU1, hvU2⟩)
    have hM_disj_K₀ : Disjoint M K₀ := Finset.disjoint_left.mpr fun v hvM hvK => hM_noTri v hvM (hK₀_Y v hvK)
    have hmsink : ∀ mstar ∈ M, (∀ m ∈ M, ¬ H.adj mstar m) →
        (∃ b₁ ∈ B ∩ R, ∃ b₂ ∈ B ∩ R, b₁ ≠ b₂ ∧ H.adj mstar b₁ ∧ H.adj mstar b₂ ∧
          ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
            (∃ t₁ : Fin N, IsSurvivingSinkType H s Q i₁ t₁ ∧ ReachesInSet H (R \ Q) b₁ t₁) ∧
            (∃ t₂ : Fin N, IsSurvivingSinkType H s Q i₂ t₂ ∧ ReachesInSet H (R \ Q) b₂ t₂)) ∧
        (Q ⊆ tripleVerts s →
          (∀ v ∈ K₀, ¬ H.adj mstar v) ∧
          4 ≤ ((B ∩ R).filter fun b => H.adj mstar b).card) := by
      intro mstar hmM hm_sink
      have hex_step : ∀ (i : Fin 3) (t : Fin N), IsSurvivingSinkType H s Q i t →
          ReachesInSet H (R \ Q) mstar t →
          ∃ b ∈ B ∩ R, H.adj mstar b ∧ ReachesInSet H (R \ Q) b t := by
        intro i t ht hreach
        obtain ⟨p, hne, hnd, hw, hhd, hlast, hpRQ⟩ := hreach
        have htK₀ : t ∈ K₀ := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht.1).1,
          fun u hu => ht.2.1 u (Finset.mem_sdiff.mp hu).2⟩
        have hne_mt : mstar ≠ t := fun h => Finset.disjoint_left.mp hM_disj_K₀ hmM (h ▸ htK₀)
        cases p with
        | nil => exact (hne rfl).elim
        | cons a r =>
          have ha : a = mstar := by simpa using hhd
          subst a
          cases r with
          | nil => exact (hne_mt (by simpa using hlast)).elim
          | cons b r' =>
            have hab : H.adj mstar b := hw.1
            have hbRQ : b ∈ R \ Q := hpRQ b (List.mem_cons_of_mem _ List.mem_cons_self)
            have hb_notM : b ∉ M := fun hbM => hm_sink b hbM hab
            have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
              by simp [hb_notM, (Finset.mem_sdiff.mp hbRQ).2]⟩
            refine ⟨b, Finset.mem_inter.mpr ⟨hbB, (Finset.mem_sdiff.mp hbRQ).1⟩, hab,
              b :: r', List.cons_ne_nil _ _, (List.nodup_cons.mp hnd).2, hw.2, rfl,
              by simpa using hlast, fun x hx => hpRQ x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨_, i₁, i₂, hi12, ⟨t₁, ht₁, hr₁⟩, ⟨t₂, ht₂, hr₂⟩⟩ := Finset.mem_filter.mp hmM
      obtain ⟨b₁, hb₁BR, hmb₁, hrb₁⟩ := hex_step i₁ t₁ ht₁ hr₁
      obtain ⟨b₂, hb₂BR, hmb₂, hrb₂⟩ := hex_step i₂ t₂ ht₂ hr₂
      have hb12_ne : b₁ ≠ b₂ := by
        intro heq; subst heq
        have hb₁RQ : b₁ ∈ R \ Q := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hb₁BR).2,
          fun hbQ => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb₁BR).1).2 (Finset.mem_union_right _ hbQ)⟩
        have hb₁M : b₁ ∈ M := Finset.mem_filter.mpr ⟨hb₁RQ, i₁, i₂, hi12, ⟨t₁, ht₁, hrb₁⟩, ⟨t₂, ht₂, hrb₂⟩⟩
        exact hm_sink b₁ hb₁M hmb₁
      refine ⟨⟨b₁, hb₁BR, b₂, hb₂BR, hb12_ne, hmb₁, hmb₂, i₁, i₂, hi12, ⟨t₁, ht₁, hrb₁⟩, ⟨t₂, ht₂, hrb₂⟩⟩, ?_⟩
      intro hQ_subT
      have hZ_sub_Q1 : ∀ i : Fin 3, Z i ⊆ Q := fun i x hx => by
        fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        · exact Finset.mem_union_right _ hx
      have hZi_sub : ∀ i : Fin 3, ∃ j : Fin 3, Z i = {s i j} := fun i => by
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hZ1 i)
        have hqQ : q ∈ Q := hZ_sub_Q1 i (hq.symm ▸ Finset.mem_singleton_self q)
        have hqT : q ∈ tripleVerts s := hQ_subT hqQ
        have hq_in := (hZ i).1 (hq.symm ▸ Finset.mem_singleton_self q)
        rcases Finset.mem_union.mp hq_in with hqTi | hqR
        · rcases mem_triVerts_iff.mp hqTi with ⟨j, rfl⟩; exact ⟨j, hq⟩
        · exact ((Finset.mem_sdiff.mp hqR).2 hqT).elim
      have hnoK₀ : ∀ v ∈ K₀, ¬ H.adj mstar v := by
        intro v hvK hmv
        have hvR := (Finset.mem_filter.mp hvK).1
        have hv_notM : v ∉ M := Finset.disjoint_right.mp hM_disj_K₀ hvK
        have hv_notQ : v ∉ Q := fun hQ => (Finset.mem_sdiff.mp hvR).2 (hQ_subT hQ)
        have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hv_notM, hv_notQ]⟩
        obtain ⟨_, _, i₀, _, h3⟩ := h331_only v (Finset.mem_sdiff.mp hvR).2 fun u hu =>
          (Finset.mem_filter.mp hvK).2 u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
        let j₁ := i₀ + 1
        obtain ⟨k, hZk⟩ := hZi_sub j₁
        have hqQ : s j₁ k ∈ Q := hZ_sub_Q1 j₁ (hZk.symm ▸ Finset.mem_singleton_self _)
        have heqT : (triVerts s j₁).filter (fun w => H.adj v w) = triVerts s j₁ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [isLabDisjTriple_triVerts_card hs j₁]; exact (h3 j₁ (bd_fin3_add_one_ne i₀)).ge)
        exact hMB_missQ mstar hmM v hvB hmv (s j₁ k) hqQ
          (Finset.mem_filter.mp (heqT.symm ▸ mem_triVerts_iff.mpr ⟨k, rfl⟩)).2
      refine ⟨hnoK₀, ?_⟩
      -- Show `mstar` hits at most `1` vertex in each `triVerts s i`, hence `≤ 3` in `tripleVerts s`,
      -- leaving `≥ 4` in `B ∩ R`.
      have hhit_le1 : ∀ i : Fin 3, ((triVerts s i).filter fun x => H.adj mstar x).card ≤ 1 := by
        intro i
        obtain ⟨j, hZj⟩ := hZi_sub i
        have hqjQ : s i j ∈ Q := hZ_sub_Q1 i (hZj.symm ▸ Finset.mem_singleton_self _)
        have hnot_j : ¬ H.adj mstar (s i j) := hCE.oriented _ _ (hQM (s i j) hqjQ mstar hmM)
        have hnot_jpred : ¬ H.adj mstar (s i (j - 1)) := by
          intro hmp
          have hp_notM : s i (j - 1) ∉ M := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).2
              (mem_tripleVerts_iff.mpr ⟨i, j - 1, rfl⟩)
          have hp_notQ : s i (j - 1) ∉ Q := by
            intro hpQ
            have hex_i' : ∃ i' : Fin 3, s i (j - 1) ∈ Z i' := by
              simp only [Q, Finset.mem_union] at hpQ
              rcases hpQ with (h | h) | h
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩
            obtain ⟨i', hi'⟩ := hex_i'
            obtain ⟨j', hZi'⟩ := hZi_sub i'
            have hmem_s : s i (j - 1) = s i' j' := Finset.mem_singleton.mp (hZi' ▸ hi')
            have heq : (i, j - 1) = (i', j') := hs.1 hmem_s
            have hi_eq : i = i' := (Prod.mk.inj heq).1
            subst hi_eq
            have hj_eq : j = j' := by
              have hmem_j : s i j = s i j' :=
                Finset.mem_singleton.mp (hZi' ▸ hZj.symm ▸ Finset.mem_singleton_self _)
              exact (Prod.mk.inj (hs.1 hmem_j)).2
            have hcontr : (j - 1 : Fin 3) = j := (Prod.mk.inj heq).2.trans hj_eq.symm
            fin_cases j <;> simp at hcontr
          have hpB : s i (j - 1) ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hp_notM, hp_notQ]⟩
          have hpq : H.adj (s i (j - 1)) (s i j) := by
            have h := hs.2 i (j - 1); rwa [bd_fin3_sub_one_add_one] at h
          exact hMB_missQ mstar hmM (s i (j - 1)) hpB hmp (s i j) hqjQ hpq
        have hsub : (triVerts s i).filter (fun x => H.adj mstar x) ⊆ {s i (j + 1)} := by
          intro x hx; obtain ⟨hxT, hmx⟩ := Finset.mem_filter.mp hx
          rcases mem_triVerts_iff.mp hxT with ⟨k, rfl⟩
          rw [Finset.mem_singleton]
          rcases bd_fin3_mem_three k j with rfl | rfl | rfl
          · exact (hnot_jpred hmx).elim
          · exact (hnot_j hmx).elim
          · rfl
        exact (Finset.card_le_card hsub).trans (by simp)
      have hhitT_le3 : ((tripleVerts s).filter fun x => H.adj mstar x).card ≤ 3 := by
        have hsub : (tripleVerts s).filter (fun x => H.adj mstar x) ⊆
            Finset.univ.biUnion fun i : Fin 3 => (triVerts s i).filter fun x => H.adj mstar x := by
          intro x hx; obtain ⟨hxT, hmx⟩ := Finset.mem_filter.mp hx
          rcases mem_tripleVerts_iff.mp hxT with ⟨i, j, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨mem_triVerts_iff.mpr ⟨j, rfl⟩, hmx⟩⟩
        calc ((tripleVerts s).filter fun x => H.adj mstar x).card
            ≤ ∑ i : Fin 3, ((triVerts s i).filter fun x => H.adj mstar x).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin 3, 1 := Finset.sum_le_sum fun i _ => hhit_le1 i
          _ = 3 := by simp
      have hout_sub : outNeighbors H mstar ⊆
          ((B ∩ R).filter fun b => H.adj mstar b) ∪ ((tripleVerts s).filter fun x => H.adj mstar x) := by
        intro x hx; have hmx := mem_outNeighbors_iff.mp hx
        by_cases hxT : x ∈ tripleVerts s
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxT, hmx⟩)
        · have hx_notQ : x ∉ Q := fun hQ => hxT (hQ_subT hQ)
          have hx_notM : x ∉ M := fun hM => hm_sink x hM hmx
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx_notM, hx_notQ]⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩⟩, hmx⟩)
      have hle := (Finset.card_le_card hout_sub).trans (Finset.card_union_le _ _)
      rw [card_outNeighbors, hCE.out_regular_seven mstar] at hle; omega
    -- Bounded-damage inheritance on `B`:
    let Bdmg : Finset {v : Fin N // v ∈ B} := Finset.univ.filter fun b => ∃ x ∈ Q ∪ M, H.adj x b.1
    let rB : {v : Fin N // v ∈ B} → ℕ := fun b =>
      if ∃ m ∈ M, H.adj m b.1 then 3 else (Q.filter fun q => H.adj q b.1).card
    have hB_split : ∀ b : {v : Fin N // v ∈ B},
        outDeg (H.induce B) b + (Q.filter fun q => H.adj b.1 q).card = 7 := fun b => by
      rw [outDeg_induce_eq_filter_card]
      have hdisj_BQ : Disjoint (B.filter fun w => H.adj b.1 w) (Q.filter fun q => H.adj b.1 q) :=
        Finset.disjoint_left.mpr fun w h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2
            (Finset.mem_union_right _ (Finset.mem_filter.mp h2).1)
      rw [← Finset.card_union_of_disjoint hdisj_BQ, ← hCE.out_regular_seven b.1, ← card_outNeighbors]
      congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hbw
        by_cases hwQ : w ∈ Q
        · exact Or.inr ⟨hwQ, hbw⟩
        · by_cases hwM : w ∈ M
          · exact (hnoBM b.1 b.2 w hwM hbw).elim
          · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwM, hwQ]⟩, hbw⟩
    have hM_out7 : ∀ b : {v : Fin N // v ∈ B}, (∃ m ∈ M, H.adj m b.1) → outDeg (H.induce B) b = 7 := by
      intro b ⟨m, hmM, hmb⟩
      have hemp : Q.filter (fun q => H.adj b.1 q) = ∅ := Finset.filter_eq_empty_iff.mpr
        fun q hqQ => hMB_missQ m hmM b.1 b.2 hmb q hqQ
      have hsp := hB_split b; rw [hemp, Finset.card_empty] at hsp; omega
    have hBD_B : IsBoundedDamage (H.induce B) Bdmg rB :=
      { hori := horiB
        hdeg := hdegB4
        hr_pos := fun b hb => by
          obtain ⟨x, hxQM, hxb⟩ := (Finset.mem_filter.mp hb).2
          dsimp only [rB]
          split_ifs with hM_in
          · omega
          · rcases Finset.mem_union.mp hxQM with hxQ | hxM
            · exact ⟨Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxQ, hxb⟩⟩,
                (Finset.card_filter_le _ _).trans hQ3.le⟩
            · exact (hM_in ⟨x, hxM, hxb⟩).elim
        hr_zero := fun b hb => by
          have hno : ∀ x ∈ Q ∪ M, ¬ H.adj x b.1 := fun x hx hxb =>
            hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, x, hx, hxb⟩)
          dsimp only [rB]
          have h1 : ¬ ∃ m ∈ M, H.adj m b.1 := fun ⟨m, hm, hmb⟩ => hno m (Finset.mem_union_right _ hm) hmb
          simp only [h1, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun q hq => hno q (Finset.mem_union_left _ hq)
        hpayback := fun b _ => by
          dsimp only [rB]
          split_ifs with hM_in
          · rw [hM_out7 b hM_in]
          · have hdisj_io : Disjoint (Q.filter fun q => H.adj b.1 q) (Q.filter fun q => H.adj q b.1) :=
              Finset.disjoint_left.mpr fun q h1 h2 =>
                hCE.oriented b.1 q (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            have hle3 : (Q.filter fun q => H.adj b.1 q).card + (Q.filter fun q => H.adj q b.1).card ≤ 3 := by
              rw [← Finset.card_union_of_disjoint hdisj_io, ← hQ3]
              exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            have hsp := hB_split b; omega
        hincyc := fun b hb => by
          have hno : ∀ x ∈ Q ∪ M, ¬ H.adj x b.1 := fun x hx hxb =>
            hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, x, hx, hxb⟩)
          obtain ⟨Cb, hCb_ind, hCb_in⟩ := bd_minCEK4_inCycle hCE b.1
          have hCb_B : ∀ u ∈ Cb, u ∈ B := fun u hu =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hQM' => by
              rcases Finset.mem_union.mp hQM' with hM' | hQ'
              · exact hno u (Finset.mem_union_right _ hM') (hCb_in u hu)
              · exact hno u (Finset.mem_union_left _ hQ') (hCb_in u hu)⟩
          obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := B) hCb_ind.1 hCb_B
          exact hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun u hu =>
            hCb_in u.1 (hmap ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)⟩
        hdom_offB := fun u v huv hor => by
          obtain ⟨p, hpu, hpv⟩ := hCE.arc_dominated u.1 v.1 huv
          have hpB : p ∈ B := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, fun hpMQ => ?_⟩
            have hpQM : p ∈ Q ∪ M := by
              rcases Finset.mem_union.mp hpMQ with hM' | hQ'
              · exact Finset.mem_union_right _ hM'
              · exact Finset.mem_union_left _ hQ'
            rcases hor with hu_not | hv_not
            · exact hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, p, hpQM, hpu⟩)
            · exact hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, p, hpQM, hpv⟩)
          exact ⟨⟨p, hpB⟩, hpu, hpv⟩ }
    exact ⟨hM_disj_K₀, hmsink, hBD_B, hM_out7⟩
  · -- Part (2): Single-type forced internal gates (`K₀ = K_{i₀}` → `Z j ⊆ R`, `|Z j| = 1` for `j ≠ i₀`).
    clear hgates
    intro i₀ hsingle j hjne
    have hZsub := (hZ j).1
    have hZle1 := (hZ j).2.1
    have hZgate := (hZ j).2.2
    -- Prove `Z j` meets `R`; since `|Z j| ≤ 1`, that forces `|Z j| = 1 ∧ Z j ⊆ R`!
    have hZ_meets_R : (Z j ∩ R).Nonempty := by
      by_contra hnoR
      rw [Finset.not_nonempty_iff_eq_empty] at hnoR
      have hZ_disj_R : Disjoint (Z j) R := Finset.disjoint_iff_inter_eq_empty.mpr hnoR
      have hrem_ge2 : 2 ≤ (triVerts s j \ Z j).card := by
        have hle := Finset.card_le_card (show triVerts s j ⊆ (triVerts s j \ Z j) ∪ Z j from
          fun x hx => by by_cases h : x ∈ Z j <;> simp [hx, h])
        have hu := hle.trans (Finset.card_union_le _ _)
        rw [isLabDisjTriple_triVerts_card hs j] at hu; omega
      have hno_R_exit : ∀ x ∈ triVerts s j \ Z j, ∀ v : Fin N, v ∉ tripleVerts s → ¬ H.adj x v := by
        intro x hx v hv_notT hxv
        obtain ⟨hxT, hx_notZ⟩ := Finset.mem_sdiff.mp hx
        have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notT⟩
        obtain ⟨w, hwR, hwsink, q, hqne, hqnd, hqw, hqhd, hqlast, hqR⟩ :=
          bd_exists_path_to_sink_on_acyclic hR_acyc v hvR
        have hwK₀ : w ∈ K₀ := Finset.mem_filter.mpr ⟨hwR, hwsink⟩
        have hw_hits_j : triHitCount H s w j = 3 := (hsingle w hwK₀).2 j hjne
        have hwU : w ∈ univPreds H (triVerts s j) := mem_univPreds_iff.mpr fun t ht => by
          have heq : (triVerts s j).filter (fun u => H.adj w u) = triVerts s j :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (by rw [isLabDisjTriple_triVerts_card hs j]; exact hw_hits_j.ge)
          exact (Finset.mem_filter.mp (heq.symm ▸ ht)).2
        have hx_not_q : x ∉ q := fun hxq =>
          (Finset.mem_sdiff.mp (hqR x hxq)).2 (tripleVerts_eq_biUnion s ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxT⟩)
        have hwalk_xq : IsDirWalk H (x :: q) := by
          cases q with
          | nil => exact (hqne rfl).elim
          | cons a r => have ha : a = v := by simpa using hqhd
                        exact ⟨ha ▸ hxv, hqw⟩
        obtain ⟨z, hzp, hzZ⟩ := hZgate (x :: q) (List.cons_ne_nil x q)
          (List.nodup_cons.mpr ⟨hx_not_q, hqnd⟩) hwalk_xq hxT
          (fun u hu => hqR u hu)
          (by rw [List.getLast_cons hqne, hqlast]; exact Finset.mem_inter.mpr ⟨hwR, hwU⟩)
        rcases List.mem_cons.mp hzp with rfl | hzq
        · exact hx_notZ hzZ
        · exact Finset.disjoint_left.mp hZ_disj_R hzZ (hqR z hzq)
      have hcap := minCEK4_at_most_one_no_R_exit_in_triangle hCE hs j
      have hsub : triVerts s j \ Z j ⊆ (triVerts s j).filter fun x => ∀ v : Fin N, v ∉ tripleVerts s → ¬ H.adj x v :=
        fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hno_R_exit x hx⟩
      have hle := (Finset.card_le_card hsub).trans hcap; omega
    obtain ⟨z, hz⟩ := hZ_meets_R
    obtain ⟨hzZ, hzR⟩ := Finset.mem_inter.mp hz
    have hZeq : Z j = {z} := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hzZ)
      (by simpa using hZle1) |>.symm
    exact ⟨by rw [hZeq, Finset.card_singleton], by rw [hZeq]; exact Finset.singleton_subset_iff.mpr hzR⟩
  · -- Part (3): Surviving-basin entrance collapse, Move-2 Y-lock, & stuck-sink gate dichotomy.
    clear hgates
    intro i₀ j₁ j₂ h01 h02 h12 _ hQ_disj12
    set Q : Finset (Fin N) := Z 0 ∪ Z 1 ∪ Z 2
    set Asurv : Finset (Fin N) := (R \ Q).filter fun v =>
      ∃ t : Fin N, IsSurvivingSinkType H s Q i₀ t ∧ ReachesInSet H (R \ Q) v t
    have hZ_sub_Q : ∀ i : Fin 3, Z i ⊆ Q := fun i x hx => by
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · exact Finset.mem_union_right _ hx
    have hno_RQ_to_A : ∀ u ∈ R \ Q, ∀ v ∈ Asurv, H.adj u v → u ∈ Asurv := by
      intro u huRQ v hvA huv
      obtain ⟨_, t, ht, hvt⟩ := Finset.mem_filter.mp hvA
      obtain ⟨p, hne, hnd, hw, hhd, hlast, hpRQ⟩ := hvt
      have hu_not_p : u ∉ p := by
        intro hup
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hup
        have hcyc_nd : (u :: l₁).Nodup := by
          rw [List.nodup_cons]
          have hnd_a := List.nodup_append.mp hnd
          exact ⟨fun h => hnd_a.2.2 u h u List.mem_cons_self rfl, hnd_a.1⟩
        have hcyc_w : IsDirWalk H (u :: l₁) := by
          cases l₁ with
          | nil => trivial
          | cons a r =>
            have ha : a = v := by simpa using hhd
            have hpref : ∀ {x y : List (Fin N)}, IsDirWalk H (x ++ y) → IsDirWalk H x := by
              intro x; induction x with
              | nil => intro _ _; trivial
              | cons c cs ih => intro y hxy; cases cs with | nil => trivial | cons d ds => exact ⟨hxy.1, ih hxy.2⟩
            exact ⟨ha ▸ huv, hpref hw⟩
        have hcyc_cl : H.adj ((u :: l₁).getLast (List.cons_ne_nil u l₁)) u := by
          cases l₁ with
          | nil =>
            have hvu : v = u := by simpa using hhd.symm
            exact (H.loopless u (hvu ▸ huv)).elim
          | cons a r =>
            have hstep : ∀ {x y : List (Fin N)} (hx : x ≠ []) (hy : y ≠ []),
                IsDirWalk H (x ++ y) → H.adj (x.getLast hx) (y.head hy) := by
              intro x; induction x with
              | nil => intro _ hx; exact (hx rfl).elim
              | cons c cs ih =>
                intro y _ hy hxy; cases cs with
                | nil => cases y with | nil => exact (hy rfl).elim | cons d ds => exact hxy.1
                | cons d ds => simpa using ih (List.cons_ne_nil d ds) hy hxy.2
            simpa using hstep (List.cons_ne_nil a r) (List.cons_ne_nil u l₂) hw
        refine acyclicOn_iff_no_dirCycle_in.mp hR_acyc (u :: l₁)
          ⟨List.cons_ne_nil u l₁, hcyc_nd, hcyc_w, hcyc_cl⟩ fun x hx => ?_
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact (Finset.mem_sdiff.mp huRQ).1
        · exact (Finset.mem_sdiff.mp (hpRQ x (List.mem_append_left _ hx1))).1
      refine Finset.mem_filter.mpr ⟨huRQ, t, ht, u :: p, List.cons_ne_nil u p,
        List.nodup_cons.mpr ⟨hu_not_p, hnd⟩, ?_, rfl, by simpa [List.getLast_cons hne] using hlast,
        fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxp
          · exact huRQ
          · exact hpRQ x hxp⟩
      cases p with
      | nil => exact (hne rfl).elim
      | cons a r =>
        have ha : a = v := by simpa using hhd
        exact ⟨ha ▸ huv, hw⟩
    have hno_Tj_to_A : ∀ j : Fin 3, j = j₁ ∨ j = j₂ → ∀ x ∈ triVerts s j, ∀ v ∈ Asurv, ¬ H.adj x v := by
      intro j hj x hxT v hvA hxv
      obtain ⟨_, t, ht, p, hne, hnd, hw, hhd, hlast, hpRQ⟩ := Finset.mem_filter.mp hvA
      have hj_ne0 : j ≠ i₀ := by
        rcases hj with rfl | rfl
        · exact h01.symm
        · exact h02.symm
      have ht_U : t ∈ univPreds H (triVerts s j) := mem_univPreds_iff.mpr fun w hwT => by
        have heq : (triVerts s j).filter (fun u => H.adj t u) = triVerts s j :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [isLabDisjTriple_triVerts_card hs j]; exact (ht.2.2.2 j hj_ne0).ge)
        exact (Finset.mem_filter.mp (heq.symm ▸ hwT)).2
      have hx_not_p : x ∉ p := fun hxp =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hpRQ x hxp)).1).2
          (tripleVerts_eq_biUnion s ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxT⟩)
      have hwalk_xp : IsDirWalk H (x :: p) := by
        cases p with
        | nil => exact (hne rfl).elim
        | cons a r =>
          have ha : a = v := by simpa using hhd
          exact ⟨ha ▸ hxv, hw⟩
      obtain ⟨z, hzp, hzZ⟩ := (hZ j).2.2 (x :: p) (List.cons_ne_nil x p)
        (List.nodup_cons.mpr ⟨hx_not_p, hnd⟩) hwalk_xp hxT
        (fun u hu => (Finset.mem_sdiff.mp (hpRQ u hu)).1)
        (by rw [List.getLast_cons hne, hlast]; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ht.1).1, ht_U⟩)
      have hzQ : z ∈ Q := hZ_sub_Q j hzZ
      rcases List.mem_cons.mp hzp with rfl | hzp'
      · exact Finset.disjoint_left.mp hQ_disj12 hzQ (by
          rcases hj with rfl | rfl
          · exact Finset.mem_union_left _ hxT
          · exact Finset.mem_union_right _ hxT)
      · exact (Finset.mem_sdiff.mp (hpRQ z hzp')).2 hzQ
    have hA_in_OT0 : ∀ v ∈ Asurv, ∃ t ∈ triVerts s i₀, H.adj t v := by
      intro v hvA
      obtain ⟨Cv, hCv_ind, hCv_in⟩ := bd_minCEK4_inCycle hCE v
      by_contra hnoT0; push Not at hnoT0
      refine acyclicOn_iff_no_dirCycle_in.mp hR_acyc Cv hCv_ind.1 fun u hu => ?_
      have huv := hCv_in u hu
      by_contra hu_notR
      have huT : u ∈ tripleVerts s := by
        by_contra hnot; exact hu_notR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
      rcases mem_tripleVerts_iff.mp huT with ⟨a, b, rfl⟩
      by_cases ha0 : a = i₀
      · subst ha0; exact hnoT0 (s a b) (mem_triVerts_iff.mpr ⟨b, rfl⟩) huv
      · by_cases ha1 : a = j₁
        · subst ha1; exact hno_Tj_to_A a (Or.inl rfl) (s a b) (mem_triVerts_iff.mpr ⟨b, rfl⟩) v hvA huv
        · have ha2 : a = j₂ := bd_fin3_third_eq h01 h02 h12 ha0 ha1
          subst ha2; exact hno_Tj_to_A a (Or.inr rfl) (s a b) (mem_triVerts_iff.mpr ⟨b, rfl⟩) v hvA huv
    have hA_le18 : Asurv.card ≤ 18 := by
      have hsub : Asurv ⊆ (triVerts s i₀).biUnion fun t => R.filter fun v => H.adj t v := fun v hv => by
        obtain ⟨t, htT, htv⟩ := hA_in_OT0 v hv
        exact Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1, htv⟩⟩
      have hper6 : ∀ t ∈ triVerts s i₀, (R.filter fun v => H.adj t v).card ≤ 6 := fun t ht => by
        rcases mem_triVerts_iff.mp ht with ⟨j, rfl⟩
        have hsucc_in : s i₀ (j + 1) ∈ outNeighbors H (s i₀ j) := mem_outNeighbors_iff.mpr (hs.2 i₀ j)
        have hsub_er : R.filter (fun v => H.adj (s i₀ j) v) ⊆ (outNeighbors H (s i₀ j)).erase (s i₀ (j + 1)) :=
          fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
              (h ▸ mem_tripleVerts_iff.mpr ⟨i₀, j + 1, rfl⟩),
            mem_outNeighbors_iff.mpr (Finset.mem_filter.mp hv).2⟩
        have hle := Finset.card_le_card hsub_er
        rw [Finset.card_erase_of_mem hsucc_in, card_outNeighbors, hCE.out_regular_seven] at hle; exact hle
      calc Asurv.card
          ≤ ∑ t ∈ triVerts s i₀, (R.filter fun v => H.adj t v).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ triVerts s i₀, 6 := Finset.sum_le_sum hper6
        _ = 18 := by simp [isLabDisjTriple_triVerts_card hs i₀]
    have hm2_lock : ∀ (j : Fin 3) (sv : Fin N), sv ∈ R \ Q → IsMove2Sink H s i₀ j sv →
        ∀ u ∈ univPreds H {s i₀ (j + 2), s i₀ j, sv} \ Q,
          u ∈ Asurv ∧ H.adj (s i₀ (j + 1)) u ∧ IsDirTriangle H (s i₀ j) (s i₀ (j + 1)) u := by
      intro j sv hsvRQ hm2 u hu
      obtain ⟨huU, hu_notQ⟩ := Finset.mem_sdiff.mp hu
      have hu_j2 : H.adj u (s i₀ (j + 2)) := (mem_univPreds_iff.mp huU) _ (by simp)
      have hu_j : H.adj u (s i₀ j) := (mem_univPreds_iff.mp huU) _ (by simp)
      have hu_sv : H.adj u sv := (mem_univPreds_iff.mp huU) _ (by simp)
      have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huT => by
        rcases mem_tripleVerts_iff.mp huT with ⟨a, b, rfl⟩
        by_cases ha0 : a = i₀
        · subst a
          rcases bd_fin3_mem_three b (j + 1) with hb | rfl | hb
          · have hb' : b = j := by rw [hb]; fin_cases j <;> decide
            subst hb'; exact H.loopless _ hu_j
          · exact hCE.oriented _ _ (hs.2 i₀ j) hu_j
          · have hb' : b = j + 2 := by rw [hb, bd_fin3_add_one_add_one]
            subst hb'; exact H.loopless _ hu_j2
        · exact hCE.oriented sv (s a b)
            (hm2.2.2.2.2 a b (fun h => ha0 (Prod.mk.inj h).1) (fun h => ha0 (Prod.mk.inj h).1)) hu_sv⟩
      obtain ⟨hsv331, hsv1, hsv3⟩ := isMove2Sink_isSink331 hCE hs hm2
      have hsv_surv : IsSurvivingSinkType H s Q i₀ sv := ⟨hsvRQ, hsv331.2.1, hsv1, hsv3⟩
      have hsvA : sv ∈ Asurv := Finset.mem_filter.mpr ⟨hsvRQ, sv, hsv_surv,
        [sv], List.cons_ne_nil _ _, List.nodup_singleton _, trivial, rfl, rfl,
        fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hsvRQ⟩
      have huA : u ∈ Asurv := hno_RQ_to_A u (Finset.mem_sdiff.mpr ⟨huR, hu_notQ⟩) sv hsvA hu_sv
      obtain ⟨t, htT, htu⟩ := hA_in_OT0 u huA
      rcases mem_triVerts_iff.mp htT with ⟨b, rfl⟩
      have hb_eq : b = j + 1 := by
        by_contra hne
        rcases bd_fin3_mem_three b (j + 1) with hb | hb | hb
        · have hb' : b = j := by rw [hb]; fin_cases j <;> decide
          exact hCE.oriented u (s i₀ j) hu_j (hb' ▸ htu)
        · exact hne hb
        · have hb' : b = j + 2 := by rw [hb, bd_fin3_add_one_add_one]
          exact hCE.oriented u (s i₀ (j + 2)) hu_j2 (hb' ▸ htu)
      subst hb_eq
      exact ⟨huA, htu, isDirTriangle_of_adj (hs.2 i₀ j) htu hu_j⟩
    have hstuck : ∀ (j₀ : Fin 3) (v : Fin N), IsSurvivingSinkType H s Q i₀ v →
        H.adj v (s i₀ j₀) → ¬ H.adj (s i₀ (j₀ + 1)) v →
        ∃ Cv : List (Fin N), IsInducedDirCycle H Cv ∧ (∀ x ∈ Cv, H.adj x v) ∧
          Cv.toFinset ∩ tripleVerts s = {s i₀ (j₀ + 2)} ∧
          ((∃ t ∈ triVerts s j₁ ∪ triVerts s j₂, H.adj t (s i₀ (j₀ + 2))) ∨
           (∃ z ∈ Z j₁ ∪ Z j₂, z ∈ Cv ∧ H.adj z v)) := by
      intro j₀ v hv_surv hv_j0 hnot_j1
      obtain ⟨Cv, hCv_ind, hCv_in⟩ := bd_minCEK4_inCycle hCE v
      have hv_hits_other : ∀ (j : Fin 3), j ≠ i₀ → ∀ x ∈ triVerts s j, H.adj v x := fun j hj x hx => by
        have heq : (triVerts s j).filter (fun u => H.adj v u) = triVerts s j :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [isLabDisjTriple_triVerts_card hs j]; exact (hv_surv.2.2.2 j hj).ge)
        exact (Finset.mem_filter.mp (heq.symm ▸ hx)).2
      have hCv_sub : Cv.toFinset ∩ tripleVerts s ⊆ {s i₀ (j₀ + 2)} := by
        intro x hx; obtain ⟨hxC, hxT⟩ := Finset.mem_inter.mp hx
        have hxv := hCv_in x (List.mem_toFinset.mp hxC)
        rcases mem_tripleVerts_iff.mp hxT with ⟨a, b, rfl⟩
        have ha0 : a = i₀ := by
          by_contra hne
          exact hCE.oriented v (s a b) (hv_hits_other a hne _ (mem_triVerts_iff.mpr ⟨b, rfl⟩)) hxv
        subst a
        rw [Finset.mem_singleton]
        have hb : b = j₀ + 2 := bd_fin3_eq_add_two_of_ne
          (fun h => hCE.oriented v (s i₀ j₀) hv_j0 (h ▸ hxv))
          (fun h => hnot_j1 (h ▸ hxv))
        rw [hb]
      have hCv_inter_ne : (Cv.toFinset ∩ tripleVerts s).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine acyclicOn_iff_no_dirCycle_in.mp hR_acyc Cv hCv_ind.1 fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxT => by
            have hm : x ∈ Cv.toFinset ∩ tripleVerts s := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, hxT⟩
            rw [hemp] at hm; simp at hm⟩
      have hCv_inter_eq : Cv.toFinset ∩ tripleVerts s = {s i₀ (j₀ + 2)} := by
        obtain ⟨x, hx⟩ := hCv_inter_ne
        have hxeq : x = s i₀ (j₀ + 2) := Finset.mem_singleton.mp (hCv_sub hx)
        exact Finset.Subset.antisymm hCv_sub (Finset.singleton_subset_iff.mpr (hxeq ▸ hx))
      obtain ⟨C', hC'_cyc, hC'_prop⟩ :=
        external_predecessor_cycle_of_induced hCE.oriented hCE.arc_dominated hCv_ind
      have hCv_disj_12 : ∀ j : Fin 3, j ≠ i₀ → ∀ x ∈ Cv, x ∉ triVerts s j := fun j hj x hx hxT =>
        hCE.oriented v x (hv_hits_other j hj x hxT) (hCv_in x hx)
      have hex_t : ∃ t ∈ C', t ∈ triVerts s j₁ ∪ triVerts s j₂ := by
        by_contra hno; push Not at hno
        refine hCE.no_four_cycles (hasDisjointDirCycles_four_of_quad hCv_ind.1 hC'_cyc
          (isLabDisjTriple_tri_isDirTriangle hs j₁ 0).isDirCycle
          (isLabDisjTriple_tri_isDirTriangle hs j₂ 0).isDirCycle ?_ ?_ ?_ ?_ ?_ ?_)
        · exact fun x hx1 hx2 => (hC'_prop x hx2).1 hx1
        · exact fun x hx1 hx2 => hCv_disj_12 j₁ h01.symm x hx1 (by rw [triVerts_eq_triple s j₁ 0]; simpa using hx2)
        · exact fun x hx1 hx2 => hCv_disj_12 j₂ h02.symm x hx1 (by rw [triVerts_eq_triple s j₂ 0]; simpa using hx2)
        · exact fun x hx1 hx2 => hno x hx1 (Finset.mem_union_left _ (by rw [triVerts_eq_triple s j₁ 0]; simpa using hx2))
        · exact fun x hx1 hx2 => hno x hx1 (Finset.mem_union_right _ (by rw [triVerts_eq_triple s j₂ 0]; simpa using hx2))
        · exact fun x hx1 hx2 => Finset.disjoint_left.mp (isLabDisjTriple_triVerts_disjoint hs h12)
            (by rw [triVerts_eq_triple s j₁ 0]; simpa using hx1) (by rw [triVerts_eq_triple s j₂ 0]; simpa using hx2)
      obtain ⟨t, htC', ht12⟩ := hex_t
      obtain ⟨_, u, huCv, htu⟩ := hC'_prop t htC'
      refine ⟨Cv, hCv_ind, hCv_in, hCv_inter_eq, ?_⟩
      by_cases hu_eq : u = s i₀ (j₀ + 2)
      · exact Or.inl ⟨t, ht12, hu_eq ▸ htu⟩
      · right
        have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huT => by
          have hm : u ∈ Cv.toFinset ∩ tripleVerts s := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr huCv, huT⟩
          rw [hCv_inter_eq, Finset.mem_singleton] at hm; exact hu_eq hm⟩
        have huv : H.adj u v := hCv_in u huCv
        have huv_ne : u ≠ v := fun h => H.loopless u (h ▸ huv)
        have hvR : v ∈ R := (Finset.mem_sdiff.mp hv_surv.1).1
        have hv_notQ : v ∉ Q := (Finset.mem_sdiff.mp hv_surv.1).2
        have ht_notR : t ∉ R := fun htR =>
          (Finset.mem_sdiff.mp htR).2 (by
            rcases Finset.mem_union.mp ht12 with ht1 | ht2
            · exact tripleVerts_eq_biUnion s ▸ Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, ht1⟩
            · exact tripleVerts_eq_biUnion s ▸ Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, ht2⟩)
        have htu_ne : t ≠ u := fun h => ht_notR (h ▸ huR)
        have htv_ne : t ≠ v := fun h => ht_notR (h ▸ hvR)
        have hnd3 : ([t, u, v] : List (Fin N)).Nodup := by
          simp [htu_ne, htv_ne, huv_ne]
        have hwalk3 : IsDirWalk H [t, u, v] := ⟨htu, huv, trivial⟩
        rcases Finset.mem_union.mp ht12 with ht1 | ht2
        · have hvU : v ∈ univPreds H (triVerts s j₁) := mem_univPreds_iff.mpr (hv_hits_other j₁ h01.symm)
          obtain ⟨z, hzp, hzZ⟩ := (hZ j₁).2.2 [t, u, v] (List.cons_ne_nil _ _) hnd3 hwalk3 ht1
            (fun w hw => by
              simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact huR
              · exact hvR)
            (Finset.mem_inter.mpr ⟨hvR, hvU⟩)
          have hzQ : z ∈ Q := hZ_sub_Q j₁ hzZ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
          rcases hzp with hz | hz | hz
          · rw [hz] at hzQ
            exact (Finset.disjoint_left.mp hQ_disj12 hzQ (Finset.mem_union_left _ ht1)).elim
          · rw [hz] at hzZ
            exact ⟨u, Finset.mem_union_left _ hzZ, huCv, huv⟩
          · rw [hz] at hzQ
            exact (hv_notQ hzQ).elim
        · have hvU : v ∈ univPreds H (triVerts s j₂) := mem_univPreds_iff.mpr (hv_hits_other j₂ h02.symm)
          obtain ⟨z, hzp, hzZ⟩ := (hZ j₂).2.2 [t, u, v] (List.cons_ne_nil _ _) hnd3 hwalk3 ht2
            (fun w hw => by
              simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact huR
              · exact hvR)
            (Finset.mem_inter.mpr ⟨hvR, hvU⟩)
          have hzQ : z ∈ Q := hZ_sub_Q j₂ hzZ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
          rcases hzp with hz | hz | hz
          · rw [hz] at hzQ
            exact (Finset.disjoint_left.mp hQ_disj12 hzQ (Finset.mem_union_right _ ht2)).elim
          · rw [hz] at hzZ
            exact ⟨u, Finset.mem_union_right _ hzZ, huCv, huv⟩
          · rw [hz] at hzQ
            exact (hv_notQ hzQ).elim
    exact ⟨hA_in_OT0, hA_le18, hm2_lock, hstuck⟩
  · -- Part (4): Sink-gate separation & universal-predecessor count.
    clear hgates
    constructor
    · intro i b hbZ hbK p hne hnd hw hhd htail hlast
      have hZeq : Z i = {b} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbZ)
        (by simpa using (hZ i).2.1)).symm
      obtain ⟨z, hzp, hzZ⟩ := (hZ i).2.2 p hne hnd hw hhd htail (Finset.mem_of_mem_erase hlast)
      have hzb : z = b := Finset.mem_singleton.mp (hZeq ▸ hzZ)
      rw [hzb] at hzp
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hzp
      have hlast_ne : p.getLast hne ≠ b := Finset.ne_of_mem_erase hlast
      have hidx_lt : idx + 1 < p.length := by
        by_contra hge
        have heq_idx : idx = p.length - 1 := by omega
        apply hlast_ne
        rw [List.getLast_eq_getElem hne]
        have : p[p.length - 1]'(by omega) = p[idx]'hidx := by congr 1; exact heq_idx.symm
        exact this.trans hget
      have hstep := isDirWalk_adj_getElem hw idx hidx_lt
      rw [hget] at hstep
      have hnext_tail : p[idx + 1]'hidx_lt ∈ p.tail := by
        cases p with
        | nil => exact (hne rfl).elim
        | cons a r => simp
      exact (Finset.mem_filter.mp hbK).2 _ (htail _ hnext_tail) hstep
    · intro j₁ j₂ h12
      have hex_i₀ : ∃ i₀ : Fin 3, i₀ ≠ j₁ ∧ i₀ ≠ j₂ := by
        fin_cases j₁ <;> fin_cases j₂
        · exact (h12 rfl).elim
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact (h12 rfl).elim
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact (h12 rfl).elim
      obtain ⟨i₀, h01, h02⟩ := hex_i₀
      set U₁ := univPreds H (triVerts s j₁)
      set U₂ := univPreds H (triVerts s j₂)
      have h5_1 : 5 ≤ U₁.card := by
        have ht := isLabDisjTriple_tri_isDirTriangle hs j₁ 0
        have h := minCEK4_univPreds_triangle_ge_five hCE ht
        rwa [← triVerts_eq_triple s j₁ 0] at h
      have h5_2 : 5 ≤ U₂.card := by
        have ht := isLabDisjTriple_tri_isDirTriangle hs j₂ 0
        have h := minCEK4_univPreds_triangle_ge_five hCE ht
        rwa [← triVerts_eq_triple s j₂ 0] at h
      by_contra hlt2
      change ¬ (2 ≤ max (R ∩ U₁).card (R ∩ U₂).card) at hlt2
      have hR1_le1 : (R ∩ U₁).card ≤ 1 := by omega
      have hR2_le1 : (R ∩ U₂).card ≤ 1 := by omega
      have hU₁_sub : U₁ ⊆ (R ∩ U₁) ∪ (U₁ ∩ triVerts s i₀) ∪ (U₁ ∩ triVerts s j₂) := by
        intro x hx
        by_cases hxT : x ∈ tripleVerts s
        · rcases mem_tripleVerts_iff.mp hxT with ⟨a, b, rfl⟩
          have ha_ne1 : a ≠ j₁ := fun h => Finset.disjoint_left.mp (disjoint_univPreds_self H (triVerts s j₁))
            hx (h ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩)
          by_cases ha0 : a = i₀
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hx, ha0 ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩⟩))
          · have ha2 : a = j₂ := bd_fin3_third_eq h01 h02 h12 ha0 ha_ne1
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, ha2 ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩, hx⟩))
      have h12_pos : 0 < (U₁ ∩ triVerts s j₂).card := by
        have hle := (Finset.card_le_card hU₁_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h0le3 : (U₁ ∩ triVerts s i₀).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (isLabDisjTriple_triVerts_card hs i₀).le
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp h12_pos
      obtain ⟨hxU₁, hxT2⟩ := Finset.mem_inter.mp hx
      have hU₂_sub : U₂ ⊆ (R ∩ U₂) ∪ triVerts s i₀ := by
        intro y hy
        by_cases hyT : y ∈ tripleVerts s
        · rcases mem_tripleVerts_iff.mp hyT with ⟨a, b, rfl⟩
          have ha_ne2 : a ≠ j₂ := fun h => Finset.disjoint_left.mp (disjoint_univPreds_self H (triVerts s j₂))
            hy (h ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩)
          have ha_ne1 : a ≠ j₁ := fun h =>
            hCE.oriented x (s a b) ((mem_univPreds_iff.mp hxU₁) _ (h ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩))
              ((mem_univPreds_iff.mp hy) x hxT2)
          have ha0 : a = i₀ := bd_fin3_third_eq h12 h01.symm h02.symm ha_ne1 ha_ne2
          exact Finset.mem_union_right _ (ha0 ▸ mem_triVerts_iff.mpr ⟨b, rfl⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyT⟩, hy⟩)
      have hle2 := (Finset.card_le_card hU₂_sub).trans (Finset.card_union_le _ _)
      rw [isLabDisjTriple_triVerts_card hs i₀] at hle2; omega

end ExtendedExchangeAndGates

/-! ## Section 5: Bounded-Damage Inclusion in `k = 3` In-Cycle & Cut Classification (Theorem 6) -/

section BoundedDamageInclusionAndCuts

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 6(a) (Exact Inclusion of Bounded-Damage `ν ≤ 2` Orientations in `k = 3` In-Cycle):**
Every finite bounded-damage orientation `(H, B, r)` with `¬ HasDisjointDirCycles H 3` satisfies
`IsOriented H`, `∀ v, 4 ≤ outDeg H v`, `InCycleAtDeg H 4`, `¬ HasDisjointDirCycles H 3`, and
every low vertex (`outDeg H w = 4`) lies strictly in `univ \ B`. -/
theorem bounded_damage_nu_le_two_is_k3_incycle_ce
    {H : Digraph V} {B : Finset V} {r : V → ℕ}
    (hBD : IsBoundedDamage H B r) (hnu : ¬ HasDisjointDirCycles H 3) :
    IsOriented H ∧
    (∀ v : V, 4 ≤ outDeg H v) ∧
    InCycleAtDeg H 4 ∧
    ¬ HasDisjointDirCycles H 3 ∧
    (∀ v ∈ B, 5 ≤ outDeg H v) ∧
    (Finset.univ.filter fun w : V => outDeg H w = 4) ⊆ Finset.univ \ B := by
  have hB5 : ∀ v ∈ B, 5 ≤ outDeg H v := fun v hvB => by
    have h1 := (hBD.hr_pos v hvB).1
    have hpay := hBD.hpayback v hvB
    omega
  have hlow_offB : ∀ w : V, outDeg H w = 4 → w ∉ B := fun w hw4 hwB => by
    have := hB5 w hwB; omega
  refine ⟨hBD.hori, hBD.hdeg, fun w hw4 => hBD.hincyc w (hlow_offB w hw4), hnu, hB5, fun w hw => ?_⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hlow_offB w (Finset.mem_filter.mp hw).2⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper: if a directed cycle lies in `X ∪ Y` with zero arcs `Y → X` and meets `Y`, then it
lies wholly inside `Y`. -/
private lemma dicycle_in_Y_of_no_Y_to_X {D : Digraph V} {X Y : Finset V}
    (hnoYX : ∀ y ∈ Y, ∀ x ∈ X, ¬ D.adj y x)
    {c : List V} (hc : IsDirCycle D c) (hcXY : ∀ v ∈ c, v ∈ X ∨ v ∈ Y)
    {y₀ : V} (hy₀c : y₀ ∈ c) (hy₀Y : y₀ ∈ Y) : ∀ v ∈ c, v ∈ Y := by
  obtain ⟨i₀, hi₀, hget₀⟩ := List.mem_iff_getElem.mp hy₀c
  have hlen_pos : 0 < c.length := by omega
  have hwalkY : ∀ d : ℕ, c[(i₀ + d) % c.length]'(Nat.mod_lt _ hlen_pos) ∈ Y := by
    intro d; induction d with
    | zero =>
      have hge : c[(i₀ + 0) % c.length]'(Nat.mod_lt _ hlen_pos) = c[i₀]'hi₀ := by
        congr 1; simp [Nat.mod_eq_of_lt hi₀]
      rw [hge, hget₀]; exact hy₀Y
    | succ d ih =>
      let idx := (i₀ + d) % c.length
      have hadj := dicycle_adj_succ hc idx (Nat.mod_lt _ hlen_pos)
      have hmod : (idx + 1) % c.length = (i₀ + (d + 1)) % c.length := by
        dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hge : c[(idx + 1) % c.length]'(Nat.mod_lt _ hlen_pos) =
          c[(i₀ + (d + 1)) % c.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
      rw [hge] at hadj
      rcases hcXY _ (List.getElem_mem _) with hX | hY
      · exact (hnoYX _ ih _ hX hadj).elim
      · exact hY
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  let d := (j + c.length - i₀) % c.length
  have hmod : (i₀ + d) % c.length = j := by
    dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i₀ + (j + c.length - i₀) = j + c.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hge : c[(i₀ + d) % c.length]'(Nat.mod_lt _ hlen_pos) = c[j]'hj := by congr 1
  exact hge ▸ hwalkY d

/-- **Theorem 6(b) (Bounded-Damage `0`-, `1`-, and `2`-Cut Classification):**
In any finite bounded-damage orientation `(H, B, r)` with `¬ HasDisjointDirCycles H 3`:
1. **`0`-cut (Sink SCC `S = scc H u₀`):** `Finset.univ \ S` is acyclic and every source of
   `Finset.univ \ S` lies in `B`.
2. **`1`-cut (`H - {q} = X ⊔ Y`, no `Y → X`):** `X` is acyclic and every source of `X` lies in `B`.
3. **`2`-cut (`H - Q = X ⊔ Y`, `Q.card = 2`, no `Y → X`):** Either `X` is acyclic with every
   source of `X` in `B`, OR `X` contains a directed cycle, in which case:
   - every induced directed cycle `K ⊆ X` meets `B`;
   - at least `3` low vertices `w ∈ Y` satisfy `outDeg H w = 4`, `w ∉ B`, and `Q ⊆ outNeighbors H w`;
   - at least one such low `w ∈ Y` has an in-cycle `C_w` contained wholly inside `X`. -/
theorem bounded_damage_cut_classification
    {H : Digraph V} {B : Finset V} {r : V → ℕ}
    (hBD : IsBoundedDamage H B r) (hnu : ¬ HasDisjointDirCycles H 3) :
    (∀ u₀ : V, H.IsOutClosed (scc H u₀) →
      AcyclicOn H (Finset.univ \ scc H u₀) ∧
      ∀ a ∈ Finset.univ \ scc H u₀, (∀ u ∈ Finset.univ \ scc H u₀, ¬ H.adj u a) → a ∈ B) ∧
    (∀ (q : V) (X Y : Finset V), X.Nonempty → Y.Nonempty →
      Disjoint X Y → q ∉ X → q ∉ Y → insert q (X ∪ Y) = Finset.univ →
      (∀ y ∈ Y, ∀ x ∈ X, ¬ H.adj y x) →
      AcyclicOn H X ∧ ∀ a ∈ X, (∀ u ∈ X, ¬ H.adj u a) → a ∈ B) ∧
    (∀ (Q X Y : Finset V), Q.card = 2 → X.Nonempty → Y.Nonempty →
      Disjoint X Y → Disjoint Q X → Disjoint Q Y → Q ∪ X ∪ Y = Finset.univ →
      (∀ y ∈ Y, ∀ x ∈ X, ¬ H.adj y x) →
      (AcyclicOn H X ∧ ∀ a ∈ X, (∀ u ∈ X, ¬ H.adj u a) → a ∈ B) ∨
      ((∀ K : List V, IsInducedDirCycle H K → (∀ v ∈ K, v ∈ X) → ∃ v ∈ K, v ∈ B) ∧
       3 ≤ (Y.filter fun w => outDeg H w = 4 ∧ w ∉ B ∧ Q ⊆ outNeighbors H w).card ∧
       ∃ w ∈ Y, outDeg H w = 4 ∧ w ∉ B ∧ Q ⊆ outNeighbors H w ∧
         ∃ cw : List V, IsDirCycle H cw ∧ (∀ v ∈ cw, H.adj v w) ∧ (∀ v ∈ cw, v ∈ X))) := by
  have hinc4 : InCycleAtDeg H 4 := (bounded_damage_nu_le_two_is_k3_incycle_ce hBD hnu).2.2.1
  have hB5 : ∀ v ∈ B, 5 ≤ outDeg H v := (bounded_damage_nu_le_two_is_k3_incycle_ce hBD hnu).2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: 0-cut (Sink SCC).
    intro u₀ hclosed
    have hred := sink_scc_inCycle_reduction hBD.hori hBD.hdeg hinc4 hnu hclosed
    refine ⟨hred.2.2.2.2.2, fun a haR hasrc => ?_⟩
    by_contra ha_notB
    obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hBD.hincyc a ha_notB)
    have hne : c ≠ [] := hc.choose
    let u := c.head hne
    have hua : H.adj u a := hcin u (List.head_mem hne)
    by_cases huS : u ∈ scc H u₀
    · exact (Finset.mem_sdiff.mp haR).2 (hclosed u huS a hua)
    · exact hasrc u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩) hua
  · -- Part 2: 1-cut.
    intro q X Y _ hYne hXY hqX hqY huniv hnoYX
    have : Nonempty {v : V // v ∈ Y} := by obtain ⟨y, hy⟩ := hYne; exact ⟨⟨y, hy⟩⟩
    have hdegY3 : ∀ y : {v : V // v ∈ Y}, 3 ≤ outDeg (H.induce Y) y := fun y => by
      rw [outDeg_induce_eq_filter_card]
      have hsub : outNeighbors H y.1 ⊆ insert q (Y.filter fun w => H.adj y.1 w) := by
        intro w hw
        have hyw := mem_outNeighbors_iff.mp hw
        have hall : w ∈ insert q (X ∪ Y) := by rw [huniv]; exact Finset.mem_univ w
        rcases Finset.mem_insert.mp hall with rfl | hXYw
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_union.mp hXYw with hX | hY
          · exact (hnoYX y.1 y.2 w hX hyw).elim
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hY, hyw⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [card_outNeighbors] at hle
      have := hBD.hdeg y.1; omega
    obtain ⟨CY, hCY_cyc, hCY_inY, hCY_disj⟩ :=
      lift_hasDisjointDirCycles_from_induce (hasDisjointDirCycles_two_of_minOutDeg_ge_three (H.induce Y) hdegY3)
    have hXacyc : AcyclicOn H X := by
      rw [acyclicOn_iff_no_dirCycle_in]
      intro c hc hcX
      exact hnu (hasDisjointDirCycles_three_of_triple hc (hCY_cyc 0) (hCY_cyc 1)
        (fun v h1 h2 => Finset.disjoint_left.mp hXY (hcX v h1) (hCY_inY 0 v h2))
        (fun v h1 h2 => Finset.disjoint_left.mp hXY (hcX v h1) (hCY_inY 1 v h2))
        (hCY_disj 0 1 (by decide)))
    refine ⟨hXacyc, fun a haX hasrc => ?_⟩
    by_contra ha_notB
    obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hBD.hincyc a ha_notB)
    have hsub1 : c.toFinset ⊆ {q} := fun u hu => by
      have hua : H.adj u a := hcin u (List.mem_toFinset.mp hu)
      have hall : u ∈ insert q (X ∪ Y) := by rw [huniv]; exact Finset.mem_univ u
      rcases Finset.mem_insert.mp hall with rfl | hXYu
      · exact Finset.mem_singleton_self _
      · rcases Finset.mem_union.mp hXYu with hX | hY
        · exact (hasrc u hX hua).elim
        · exact (hnoYX u hY a haX hua).elim
    have hle1 := Finset.card_le_card hsub1
    rw [List.toFinset_card_of_nodup hc.choose_spec.1, Finset.card_singleton] at hle1
    have hlen3 := oriented_dicycle_length_ge_three hBD.hori hc
    omega
  · -- Part 3: 2-cut.
    intro Q X Y hQ2 _ hYne hXY hQX hQY huniv hnoYX
    by_cases hXacyc : AcyclicOn H X
    · left
      refine ⟨hXacyc, fun a haX hasrc => ?_⟩
      by_contra ha_notB
      obtain ⟨c, hc, hcin⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hBD.hincyc a ha_notB)
      have hsubQ : c.toFinset ⊆ Q := fun u hu => by
        have hua : H.adj u a := hcin u (List.mem_toFinset.mp hu)
        have hall : u ∈ Q ∪ X ∪ Y := by rw [huniv]; exact Finset.mem_univ u
        simp only [Finset.mem_union] at hall
        rcases hall with (hQ | hX) | hY
        · exact hQ
        · exact (hasrc u hX hua).elim
        · exact (hnoYX u hY a haX hua).elim
      have hle2 := Finset.card_le_card hsubQ
      rw [List.toFinset_card_of_nodup hc.choose_spec.1, hQ2] at hle2
      have hlen3 := oriented_dicycle_length_ge_three hBD.hori hc
      omega
    · right
      have hex_cX : ∃ c₀ : List V, IsDirCycle H c₀ ∧ ∀ v ∈ c₀, v ∈ X := by
        rw [acyclicOn_iff_no_dirCycle_in] at hXacyc
        push Not at hXacyc
        exact hXacyc
      obtain ⟨c₀, hc₀, hc₀X⟩ := hex_cX
      have : Nonempty {v : V // v ∈ Y} := by obtain ⟨y, hy⟩ := hYne; exact ⟨⟨y, hy⟩⟩
      have horiY : IsOriented (H.induce Y) := fun a b hab hba => hBD.hori a.1 b.1 hab hba
      have hsplitY : ∀ y : {v : V // v ∈ Y},
          outDeg (H.induce Y) y + (Q.filter fun q => H.adj y.1 q).card = outDeg H y.1 := fun y => by
        rw [outDeg_induce_eq_filter_card]
        have hdisj : Disjoint (Y.filter fun w => H.adj y.1 w) (Q.filter fun q => H.adj y.1 q) :=
          hQY.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
        congr 1; ext w
        simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hyw
          have hall : w ∈ Q ∪ X ∪ Y := by rw [huniv]; exact Finset.mem_univ w
          simp only [Finset.mem_union] at hall
          rcases hall with (hQ | hX) | hY
          · exact Or.inr ⟨hQ, hyw⟩
          · exact (hnoYX y.1 y.2 w hX hyw).elim
          · exact Or.inl ⟨hY, hyw⟩
      have hdegY2 : ∀ y : {v : V // v ∈ Y}, 2 ≤ outDeg (H.induce Y) y := fun y => by
        have hsp := hsplitY y
        have hle2 : (Q.filter fun q => H.adj y.1 q).card ≤ 2 :=
          (Finset.card_filter_le _ _).trans hQ2.le
        have h4 := hBD.hdeg y.1; omega
      have hY_no2 : ¬ HasDisjointDirCycles (H.induce Y) 2 := by
        intro h2
        obtain ⟨CY, hCY_cyc, hCY_inY, hCY_disj⟩ := lift_hasDisjointDirCycles_from_induce h2
        exact hnu (hasDisjointDirCycles_three_of_triple hc₀ (hCY_cyc 0) (hCY_cyc 1)
          (fun v h1 h2 => Finset.disjoint_left.mp hXY (hc₀X v h1) (hCY_inY 0 v h2))
          (fun v h1 h2 => Finset.disjoint_left.mp hXY (hc₀X v h1) (hCY_inY 1 v h2))
          (hCY_disj 0 1 (by decide)))
      have hlow_equiv : ∀ y : {v : V // v ∈ Y}, outDeg (H.induce Y) y = 2 →
          outDeg H y.1 = 4 ∧ y.1 ∉ B ∧ Q ⊆ outNeighbors H y.1 := fun y hy2 => by
        have hsp := hsplitY y
        have hle2 : (Q.filter fun q => H.adj y.1 q).card ≤ 2 :=
          (Finset.card_filter_le _ _).trans hQ2.le
        have h4 := hBD.hdeg y.1
        have hy4 : outDeg H y.1 = 4 := by omega
        have hq_eq : Q.filter (fun q => H.adj y.1 q) = Q :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        refine ⟨hy4, fun hyB => by have := hB5 y.1 hyB; omega, fun q hqQ => ?_⟩
        exact mem_outNeighbors_iff.mpr (Finset.mem_filter.mp (hq_eq.symm ▸ hqQ)).2
      -- (i) Every induced cycle `K ⊆ X` meets `B`.
      have hK_meets_B : ∀ K : List V, IsInducedDirCycle H K → (∀ v ∈ K, v ∈ X) → ∃ v ∈ K, v ∈ B := by
        intro K hK hKX
        by_contra hnoB; push Not at hnoB
        have hdomK : ∀ u v : V, H.adj u v → (u ∈ K ∨ v ∈ K) → ∃ p : V, H.adj p u ∧ H.adj p v :=
          fun u v huv hor => hBD.hdom_offB u v huv (hor.imp (hnoB u) (hnoB v))
        obtain ⟨C', hC'_cyc, hC'_prop⟩ := external_predecessor_cycle_of_induced_offB hBD.hori hK hdomK
        obtain ⟨cyY', hcyY'⟩ := exists_dirCycle_of_minOutDeg_pos (H.induce Y)
          fun y => by have := hdegY2 y; omega
        obtain ⟨hcyY, hcyY_inY⟩ := lift_dirCycle_from_induce hcyY'
        exact hnu (hasDisjointDirCycles_three_of_triple hK.1 hC'_cyc hcyY
          (fun v h1 h2 => (hC'_prop v h2).1 h1)
          (fun v h1 h2 => Finset.disjoint_left.mp hXY (hKX v h1) (hcyY_inY v h2))
          (fun v h1 h2 => by
            obtain ⟨_, x, hxK, hvx⟩ := hC'_prop v h1
            exact hnoYX v (hcyY_inY v h2) x (hKX x hxK) hvx))
      -- (ii) At least `3` low vertices in `Y` hit all of `Q`.
      have hge3 : 3 ≤ (Y.filter fun w => outDeg H w = 4 ∧ w ∉ B ∧ Q ⊆ outNeighbors H w).card := by
        by_contra hlt3
        have hle2_Y : (Finset.univ.filter fun y : {v : V // v ∈ Y} => outDeg (H.induce Y) y = 2).card ≤ 2 := by
          have hle : (Finset.univ.filter fun y : {v : V // v ∈ Y} => outDeg (H.induce Y) y = 2).card ≤
              (Y.filter fun w => outDeg H w = 4 ∧ w ∉ B ∧ Q ⊆ outNeighbors H w).card := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
            intro y hy
            exact Finset.mem_filter.mpr ⟨y.2, hlow_equiv y (Finset.mem_filter.mp hy).2⟩
          omega
        exact hY_no2 (hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions
          (H.induce Y) hdegY2 hle2_Y)
      -- (iii) Some low `w ∈ Y` has acyclic `I_Y(w)`, forcing `C_w ⊆ X`.
      have hex_lowX : ∃ w ∈ Y, outDeg H w = 4 ∧ w ∉ B ∧ Q ⊆ outNeighbors H w ∧
          ∃ cw : List V, IsDirCycle H cw ∧ (∀ v ∈ cw, H.adj v w) ∧ (∀ v ∈ cw, v ∈ X) := by
        have hnot_inc : ¬ InCycleAtDeg (H.induce Y) 2 := fun hinc =>
          hY_no2 (two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (H.induce Y) horiY hdegY2 hinc)
        unfold InCycleAtDeg at hnot_inc
        push Not at hnot_inc
        obtain ⟨w, hw2, hw_noY⟩ := hnot_inc
        obtain ⟨hw4, hw_notB, hwQ⟩ := hlow_equiv w hw2
        obtain ⟨cw, hcw, hcw_in⟩ := hasInCycle_iff_exists_dirCycle_in.mp (hBD.hincyc w.1 hw_notB)
        have hcw_XY : ∀ v ∈ cw, v ∈ X ∨ v ∈ Y := fun v hv => by
          have hall : v ∈ Q ∪ X ∪ Y := by rw [huniv]; exact Finset.mem_univ v
          simp only [Finset.mem_union] at hall
          rcases hall with (hQ | hX) | hY
          · exact (hBD.hori w.1 v (mem_outNeighbors_iff.mp (hwQ hQ)) (hcw_in v hv)).elim
          · exact Or.inl hX
          · exact Or.inr hY
        have hcw_X : ∀ v ∈ cw, v ∈ X := fun v hv => by
          by_contra hv_notX
          have hvY : v ∈ Y := (hcw_XY v hv).resolve_left hv_notX
          have hallY : ∀ u ∈ cw, u ∈ Y := dicycle_in_Y_of_no_Y_to_X hnoYX hcw hcw_XY hv hvY
          obtain ⟨cw', hcw', hmap⟩ := restrict_dirCycle_to_induce (S := Y) hcw hallY
          exact hw_noY (hasInCycle_iff_exists_dirCycle_in.mpr ⟨cw', hcw', fun u hu =>
            hcw_in u.1 (hmap ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)⟩)
        exact ⟨w.1, w.2, hw4, hw_notB, hwQ, cw, hcw, hcw_in, hcw_X⟩
      exact ⟨hK_meets_B, hge3, hex_lowX⟩

end BoundedDamageInclusionAndCuts

end DATG.Targets.BT.K4BoundedDamage


