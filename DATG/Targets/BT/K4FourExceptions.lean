/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DirectedConnectivity
import DATG.Core.SPaths
import DATG.Core.InCyclePacking
import DATG.Core.IntercyclicClassification
import DATG.Targets.BT
import DATG.Targets.BT.ExactK3
import DATG.Targets.BT.AllKSevenAndHighGirth
import DATG.Targets.BT.K4FourExceptionsCert
import Mathlib.Tactic

/-!
# DATG.Targets.BT.K4FourExceptions — Exact Sharp Four-Exception Theorem (`e_gen = e_ori = 4`), `|U(T)| ≥ 5`, & Two-Cycle Test (4)

Unconditional, 100% self-contained Lean 4 formalization of the exact sharp four-exception
Bermond–Thomassen `k = 3` theorem (`e_gen = e_ori = 4`) and its immediate `δ⁺ ≥ 7` / `MinCEK4`
consequences, built directly on the pure-analytic intercyclic packing engine
`DATG.Core.IntercyclicClassification` and the zero-import pure-GMP kernel certificate
`DATG.Targets.BT.K4FourExceptionsCert`:

1. **Section 1 — Minimal Four-Exception Structure (`MinCEK3Four`) & Structural Invariants:**
   - Strong connectivity, `3`-strong-connectivity, forbidden `K_{3, 3}`, triangle existence,
     cycle-witness lemma (`exists_witness_of_dom_induced_cycle`), Triangle Supporter Equation (1)
     (`triangle_supporter_low`), supporter-on-triangle (`supporter_on_triangle`), and Triangle
     Universal-Predecessor Equation (2) (`triangle_univPreds_lower_bound`).
2. **Section 2 — Pure-GMP Bit Arithmetic & Certificate Soundness:**
   - Exact soundness of `K4FourExceptionsCert.checkProof` against `MinCEK3Four`, proving
     `no_three_low_triangle` and `no_two_low_triangle` with zero trusted evaluation and zero gaps.
3. **Section 3 — Forced 4-Cycle Finale, Minimal Reduction, & Exact Four-Exception Theorem:**
   - `not_minCEK3Four` (the forced chordless 4-cycle on the four lows, universal high dominator,
     predecessor propagation, and 6-exit contradiction).
   - `bermond_thomassen_k3_four_exceptions`: every finite nonempty simple loopless digraph (digons
     allowed) with `∀ v, 4 ≤ outDeg D v` and at most `4` vertices of out-degree `4` contains
     `3` pairwise vertex-disjoint directed cycles.
4. **Section 4 — Exact Sharpness at `e = 5` (Both General & Oriented):**
   - `bidir_K5_five_exceptions_no_three` (`K_5^↔`, 5 lows, `vcycNum = 2`).
   - `sharpOriented30` & `oriented_30_five_exceptions_no_three` (explicit 30-vertex oriented graph
     with `δ⁺ = 4`, exactly `5` out-degree-4 vertices, and `vcycNum = 2`), establishing the exact
     sharp threshold `e_gen = e_ori = 4`.
5. **Section 5 — Unconditional `δ⁺ ≥ 7` & `MinCEK4` Payoffs:**
   - `induced_cycle_four_hit_or_five_three_hitters` & `minCEK4_induced_cycle_four_hit_or_five_three_hitters`
     (Formula (3)).
   - `univPreds_triangle_ge_five_of_minOutDeg_seven_no_four` & `minCEK4_univPreds_triangle_ge_five`
     (`|U(T)| ≥ 5` on every directed triangle).
   - `two_cycle_inCycle_test` & `minCEK4_two_cycle_inCycle_test` (Two-Cycle Test (4)).
-/

namespace DATG.Targets.BT.K4FourExceptions

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.IntercyclicClassification
open DATG.Targets.BT
open DATG.Targets.BT.ExactK3 (completeBidirFive completeBidirFive_outDeg
  completeBidirFive_not_three completeBidir_five_vcyc_two)
open DATG.Targets.BT.AllKSevenAndHighGirth
open DATG.Targets.BT.K4FourExceptionsCert

/-! ## Section 1: Minimal Four-Exception Structure (`MinCEK3Four`) & Structural Invariants -/

section MinCEK3FourStructure

/-- Reduced invariants of a minimal counterexample to the four-exception Bermond–Thomassen
`k = 3` theorem on `Fin n`: exactly `4` low vertices `L` of out-degree `4`, all remaining
vertices of out-degree `5`, oriented, arc-dominated, and lacking `3` vertex-disjoint directed
cycles. -/
structure MinCEK3Four (n : ℕ) (D : Digraph (Fin n)) (L : Finset (Fin n)) : Prop where
  hn : 0 < n
  hL_card : L.card = 4
  hL_deg : ∀ v ∈ L, outDeg D v = 4
  hH_deg : ∀ v : Fin n, v ∉ L → outDeg D v = 5
  hori : IsOriented D
  hdom : IsArcDominated D
  hno3 : ¬ HasKDisjointDirCycles D 3

namespace MinCEK3Four

lemma nonempty {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) : Nonempty (Fin n) :=
  ⟨⟨0, h.hn⟩⟩

lemma outDeg_ge_four {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) (v : Fin n) : 4 ≤ outDeg D v := by
  by_cases hv : v ∈ L
  · rw [h.hL_deg v hv]
  · rw [h.hH_deg v hv]; omega

lemma outDeg_le_five {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) (v : Fin n) : outDeg D v ≤ 5 := by
  by_cases hv : v ∈ L
  · rw [h.hL_deg v hv]; omega
  · rw [h.hH_deg v hv]

lemma mem_L_iff {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) (v : Fin n) : v ∈ L ↔ outDeg D v = 4 := by
  constructor
  · exact h.hL_deg v
  · intro h4; by_contra hv; have := h.hH_deg v hv; omega

lemma card_ge_nine {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) : 9 ≤ n := by
  have := h.nonempty
  have hle := oriented_card_ge_of_minOutDeg h.hori h.outDeg_ge_four
  rwa [Fintype.card_fin] at hle

lemma stronglyConnected {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) : D.IsStronglyConnected := by
  have := h.nonempty
  exact arcDominated_stronglyConnected_of_nu_le_two h.hori h.hdom
    (fun v => by have := h.outDeg_ge_four v; omega) h.hno3

lemma three_strong {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) : IsKStrong D 3 := by
  have := h.nonempty
  exact arcDominated_degFour_nu_le_two_three_strong h.hori h.hdom h.outDeg_ge_four h.hno3

lemma no_K33 {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) : ¬ HasDirBiclique D 3 3 := by
  have := h.nonempty
  exact arcDominated_degFour_nu_le_two_no_K33 h.hori h.hdom h.outDeg_ge_four h.hno3

lemma exists_inNbr {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) (v : Fin n) : ∃ u : Fin n, D.adj u v :=
  exists_inNbr_of_arcDominated h.hdom (fun x => by have := h.outDeg_ge_four x; omega) v

lemma exists_triangle {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) : ∃ a b c : Fin n, IsDirTriangle D a b c := by
  have := h.nonempty
  by_contra hno
  have htf : IsTriangleFree D := isTriangleFree_iff_no_isDirTriangle.mpr fun a b c ht =>
    hno ⟨a, b, c, ht⟩
  have hsum : ∑ v : Fin n, outDeg D v < 5 * Fintype.card (Fin n) := by
    have hpt : ∀ v : Fin n, outDeg D v + (if v ∈ L then 1 else 0) = 5 := fun v => by
      by_cases hv : v ∈ L
      · simp only [hv, ↓reduceIte]; rw [h.hL_deg v hv]
      · simp only [hv, ↓reduceIte]; rw [h.hH_deg v hv]
    have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun v _ => hpt v
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Nat.cast_id] at htot
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin, h.hL_card] at htot ⊢
    omega
  exact h.hno3 (three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card
    h.hori h.hdom htf (fun v => by have := h.outDeg_ge_four v; omega) hsum)

/-- Every directed triangle in an oriented digraph is an induced directed cycle. -/
lemma triangle_isInducedDirCycle {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) {a b c : Fin n} (htri : IsDirTriangle D a b c) :
    IsInducedDirCycle D [a, b, c] := by
  refine ⟨htri.isDirCycle, fun i j hi hj hadj => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi hj ⊢
  interval_cases i <;> interval_cases j <;> simp at hadj ⊢
  · exact False.elim (D.loopless a hadj)
  · exact False.elim (h.hori c a htri.2.2.2.2.2 hadj)
  · exact False.elim (h.hori a b htri.2.2.2.1 hadj)
  · exact False.elim (D.loopless b hadj)
  · exact False.elim (h.hori b c htri.2.2.2.2.1 hadj)
  · exact False.elim (D.loopless c hadj)

/-- **Cycle-Witness Lemma:** If `z` dominates an induced directed cycle `K`, then there exist
`x ∈ K` and `y ∉ K` with `x → y → z` (forming a witness triangle `z → x → y → z`). -/
lemma exists_witness_of_dom_induced_cycle {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) {K : List (Fin n)} (hK : IsInducedDirCycle D K)
    {z : Fin n} (hz : ∀ x ∈ K, D.adj z x) :
    ∃ x ∈ K, ∃ y : Fin n, y ∉ K ∧ D.adj x y ∧ D.adj y z := by
  obtain ⟨cy, hcy_ind, hcy_in⟩ :=
    arcDominated_inNeighbors_has_induced_dirCycle h.hdom (h.exists_inNbr z)
  have hdisj : ∀ v, v ∈ K → v ∉ cy := fun v hvK hvcy =>
    h.hori z v (hz v hvK) (hcy_in v hvcy)
  obtain ⟨⟨x, hxK, y, hycy, hxy⟩, _⟩ :=
    mutual_arcs_of_disjoint_induced_of_nu_le_two h.hori h.hdom h.hno3 hK hcy_ind hdisj
  exact ⟨x, hxK, y, fun hyK => hdisj y hyK hycy, hxy, hcy_in y hycy⟩

/-- Specialization of the cycle-witness lemma to a directed triangle `(a, b, c)`. -/
lemma exists_witness_of_dom_triangle {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) {a b c z : Fin n} (htri : IsDirTriangle D a b c)
    (hza : D.adj z a) (hzb : D.adj z b) (hzc : D.adj z c) :
    ∃ x : Fin n, (x = a ∨ x = b ∨ x = c) ∧ ∃ y : Fin n, D.adj x y ∧ D.adj y z := by
  have hzK : ∀ x ∈ ([a, b, c] : List (Fin n)), D.adj z x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl; exact hza; exact hzb; exact hzc
  obtain ⟨x, hxK, y, _, hxy, hyz⟩ :=
    h.exists_witness_of_dom_induced_cycle (h.triangle_isInducedDirCycle htri) hzK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxK
  exact ⟨x, hxK, y, hxy, hyz⟩

/-- **Triangle Equation (1) (Supporter Low):**
Every directed triangle `(a, b, c)` in `MinCEK3Four` is supported by at least one outside low
`w ∈ L \ {a, b, c}` that either dominates `{a, b, c}` or hits two vertices and receives from
the missed third vertex. -/
theorem triangle_supporter_low {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) {a b c : Fin n} (htri : IsDirTriangle D a b c) :
    ∃ w ∈ L, w ≠ a ∧ w ≠ b ∧ w ≠ c ∧
      ((D.adj w a ∧ D.adj w b ∧ D.adj w c) ∨
       (D.adj a w ∧ D.adj w b ∧ D.adj w c) ∨
       (D.adj b w ∧ D.adj w a ∧ D.adj w c) ∨
       (D.adj c w ∧ D.adj w a ∧ D.adj w b)) := by
  by_contra hno_sup
  push Not at hno_sup
  let T : Finset (Fin n) := {a, b, c}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]),
      Finset.card_pair htri.2.1]
  let S : Finset (Fin n) := Finset.univ \ T
  have hn9 := h.card_ge_nine
  have hScard : 0 < S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
    omega
  have : Nonempty {v : Fin n // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hScard; exact ⟨⟨v, hv⟩⟩
  have horiS : IsOriented (D.induce S) := fun u v huv hvu => h.hori u.1 v.1 huv hvu
  have hsplit : ∀ u : {v : Fin n // v ∈ S},
      outDeg D u.1 = outDeg (D.induce S) u + (outNeighbors D u.1 ∩ T).card := fun u => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (outNeighbors D u.1 ∩ T) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_inter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, mem_outNeighbors_iff,
      S, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
    intro u
    have hs := hsplit u
    have hle3 : (outNeighbors D u.1 ∩ T).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_right).trans hTcard.le
    by_cases huL : u.1 ∈ L
    · have hu_ne : u.1 ≠ a ∧ u.1 ≠ b ∧ u.1 ≠ c := by
        have hm := (Finset.mem_sdiff.mp u.2).2
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact hm
      have hle2 : (outNeighbors D u.1 ∩ T).card ≤ 2 := by
        by_contra hgt2
        have heqT : outNeighbors D u.1 ∩ T = T :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hTcard]; omega)
        have hit : ∀ x ∈ T, D.adj u.1 x := fun x hx =>
          mem_outNeighbors_iff.mp (Finset.mem_inter.mp (heqT.symm ▸ hx)).1
        exact (hno_sup u.1 huL hu_ne.1 hu_ne.2.1 hu_ne.2.2).1
          (hit a (by simp [T])) (hit b (by simp [T])) (hit c (by simp [T]))
      rw [h.hL_deg u.1 huL] at hs; omega
    · rw [h.hH_deg u.1 huL] at hs; omega
  have hincS : InCycleAtDeg (D.induce S) 2 := by
    intro u hu2
    have hs := hsplit u
    obtain ⟨cy, hcy_ind, hcy_in⟩ :=
      arcDominated_inNeighbors_has_induced_dirCycle h.hdom (h.exists_inNbr u.1)
    have hcy_inS : ∀ v ∈ cy, v ∈ S := by
      intro v hv
      have hvu : D.adj v u.1 := hcy_in v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvT => ?_⟩
      by_cases huL : u.1 ∈ L
      · have hu_ne : u.1 ≠ a ∧ u.1 ≠ b ∧ u.1 ≠ c := by
          have hm := (Finset.mem_sdiff.mp u.2).2
          simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact hm
        rw [h.hL_deg u.1 huL, hu2] at hs
        have hsub_t : outNeighbors D u.1 ∩ T ⊆ T.erase v := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hEq => h.hori v u.1 hvu
            (hEq ▸ mem_outNeighbors_iff.mp (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
        have heq_er : outNeighbors D u.1 ∩ T = T.erase v :=
          Finset.eq_of_subset_of_card_le hsub_t (by rw [Finset.card_erase_of_mem hvT, hTcard]; omega)
        have hit_er : ∀ x ∈ T.erase v, D.adj u.1 x := fun x hx =>
          mem_outNeighbors_iff.mp (Finset.mem_inter.mp (heq_er.symm ▸ hx)).1
        have hnos := hno_sup u.1 huL hu_ne.1 hu_ne.2.1 hu_ne.2.2
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl | rfl
        · exact hnos.2.1 hvu (hit_er b (by simp [T, htri.1.symm])) (hit_er c (by simp [T, htri.2.2.1]))
        · exact hnos.2.2.1 hvu (hit_er a (by simp [T, htri.1])) (hit_er c (by simp [T, htri.2.1.symm]))
        · exact hnos.2.2.2 hvu (hit_er a (by simp [T, htri.2.2.1.symm])) (hit_er b (by simp [T, htri.2.1]))
      · rw [h.hH_deg u.1 huL, hu2] at hs
        have heqT : outNeighbors D u.1 ∩ T = T :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hTcard]; omega)
        have huv : D.adj u.1 v := mem_outNeighbors_iff.mp (Finset.mem_inter.mp (heqT.symm ▸ hvT)).1
        exact h.hori v u.1 hvu huv
    obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hcy_ind.1 hcy_inS
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun v hv => ?_⟩
    exact hcy_in v.1 (hmap ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hS2 := two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce S) horiS hdegS hincS
  obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
  exact h.hno3 (hasDisjointDirCycles_three_of_triple htri.isDirCycle (hC₂_cyc 0) (hC₂_cyc 1)
    (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [T, hv1]))
    (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [T, hv1]))
    (hC₂_disj 0 1 (by decide)))

/-- Every supporter low supplied by Triangle Equation (1) lies on a directed triangle. -/
lemma supporter_on_triangle {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) {a b c w : Fin n} (htri : IsDirTriangle D a b c)
    (hcase : (D.adj w a ∧ D.adj w b ∧ D.adj w c) ∨
             (D.adj a w ∧ D.adj w b ∧ D.adj w c) ∨
             (D.adj b w ∧ D.adj w a ∧ D.adj w c) ∨
             (D.adj c w ∧ D.adj w a ∧ D.adj w b)) :
    ∃ x y : Fin n, IsDirTriangle D w x y := by
  rcases hcase with ⟨hwa, hwb, hwc⟩ | ⟨haw, hwb, hwc⟩ | ⟨hbw, hwa, hwc⟩ | ⟨hcw, hwa, hwb⟩
  · obtain ⟨x, hx, y, hxy, hyw⟩ := h.exists_witness_of_dom_triangle htri hwa hwb hwc
    have hwx : D.adj w x := by rcases hx with rfl | rfl | rfl; exact hwa; exact hwb; exact hwc
    exact ⟨x, y, isDirTriangle_of_adj hwx hxy hyw⟩
  · exact ⟨c, a, isDirTriangle_of_adj hwc htri.2.2.2.2.2 haw⟩
  · exact ⟨a, b, isDirTriangle_of_adj hwa htri.2.2.2.1 hbw⟩
  · exact ⟨b, c, isDirTriangle_of_adj hwb htri.2.2.2.2.1 hcw⟩

/-- **Triangle Equation (2) (Universal-Predecessor Lower Bound):**
If no low dominates a directed triangle `T = {a, b, c}`, then
`|U(T)| + #{w ∈ L \ T : |O(w) ∩ T| = 2} ≥ 3`. -/
theorem triangle_univPreds_lower_bound {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (h : MinCEK3Four n D L) {a b c : Fin n} (htri : IsDirTriangle D a b c)
    (hno_low_dom : ∀ w ∈ L, ¬ (D.adj w a ∧ D.adj w b ∧ D.adj w c)) :
    3 ≤ (univPreds D {a, b, c}).card +
        ((L \ {a, b, c}).filter fun w => (({a, b, c} : Finset (Fin n)).filter fun x => D.adj w x).card = 2).card := by
  let T : Finset (Fin n) := {a, b, c}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]),
      Finset.card_pair htri.2.1]
  let S : Finset (Fin n) := Finset.univ \ T
  have hn9 := h.card_ge_nine
  have hScard : 0 < S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
    omega
  have : Nonempty {v : Fin n // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hScard; exact ⟨⟨v, hv⟩⟩
  have hsplit : ∀ u : {v : Fin n // v ∈ S},
      outDeg D u.1 = outDeg (D.induce S) u + (T.filter fun x => D.adj u.1 x).card := fun u => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (T.filter fun x => D.adj u.1 x) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff,
      S, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hT_dom_iff : ∀ u : Fin n,
      (T.filter fun x => D.adj u x).card = 3 ↔ D.adj u a ∧ D.adj u b ∧ D.adj u c := by
    intro u; constructor
    · intro hc
      have heq : T.filter (fun x => D.adj u x) = T :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hTcard, hc])
      have hall : ∀ x ∈ T, D.adj u x := fun x hx => (Finset.mem_filter.mp (heq.symm ▸ hx)).2
      exact ⟨hall a (by simp [T]), hall b (by simp [T]), hall c (by simp [T])⟩
    · intro ⟨ha, hb, hc⟩
      have heq : T.filter (fun x => D.adj u x) = T := by
        ext x; simp only [Finset.mem_filter, T, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl | rfl) <;> assumption
      rw [heq, hTcard]
  have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
    intro u
    have hs := hsplit u
    have hle3 : (T.filter fun x => D.adj u.1 x).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans hTcard.le
    by_cases huL : u.1 ∈ L
    · have hne3 : (T.filter fun x => D.adj u.1 x).card ≠ 3 := fun hc =>
        hno_low_dom u.1 huL ((hT_dom_iff u.1).mp hc)
      rw [h.hL_deg u.1 huL] at hs; omega
    · rw [h.hH_deg u.1 huL] at hs; omega
  have hge3 : 3 ≤ (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card := by
    by_contra hlt
    have hexc : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 2 := by
      omega
    have hS2 := hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions (D.induce S) hdegS hexc
    obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
    exact h.hno3 (hasDisjointDirCycles_three_of_triple htri.isDirCycle (hC₂_cyc 0) (hC₂_cyc 1)
      (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [T, hv1]))
      (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [T, hv1]))
      (hC₂_disj 0 1 (by decide)))
  let twos : Finset (Fin n) :=
    (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).image Subtype.val
  have htwos_card : 3 ≤ twos.card := by
    rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  have hsub : twos ⊆ univPreds D T ∪ ((L \ T).filter fun w => (T.filter fun x => D.adj w x).card = 2) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have hu2 := (Finset.mem_filter.mp hu).2
    have hs := hsplit u
    by_cases huL : u.1 ∈ L
    · rw [h.hL_deg u.1 huL, hu2] at hs
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨huL, (Finset.mem_sdiff.mp u.2).2⟩, by omega⟩)
    · rw [h.hH_deg u.1 huL, hu2] at hs
      have hdom3 := (hT_dom_iff u.1).mp (by omega)
      refine Finset.mem_union_left _ (mem_univPreds_iff.mpr fun y hy => ?_)
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl; exact hdom3.1; exact hdom3.2.1; exact hdom3.2.2
  exact htwos_card.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))

end MinCEK3Four

end MinCEK3FourStructure

/-! ## Section 2: Pure-GMP Bit Arithmetic & Certificate Soundness -/

section CertSoundness

private lemma hasBit_eq_true_iff (g k : ℕ) : hasBit g k = true ↔ (g / 2 ^ k) % 2 = 1 := by
  unfold hasBit
  exact (Nat.beq_eq_true_eq _ _).to_iff

private lemma hasBit_eq_false_iff (g k : ℕ) : hasBit g k = false ↔ (g / 2 ^ k) % 2 = 0 := by
  unfold hasBit
  have hlt : (g / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h
    by_contra hne
    have h1 : (g / 2 ^ k) % 2 = 1 := by omega
    rw [h1] at h; cases h
  · intro h; rw [h]; rfl

private lemma hasBit_setBit_self (g k : ℕ) : hasBit (setBit g k) k = true := by
  unfold setBit
  cases hb : hasBit g k with
  | true => simp [hb]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hasBit_eq_false_iff] at hb
    rw [hasBit_eq_true_iff]
    rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2))]
    omega

private lemma hasBit_setBit_ne {g k j : ℕ} (hjk : j ≠ k) :
    hasBit (setBit g k) j = hasBit g j := by
  unfold setBit
  cases hb : hasBit g k with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hasBit_eq_false_iff] at hb
    unfold hasBit
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · -- `j < k`: `2 ^ k = (2 * 2 ^ (k - j - 1)) * 2 ^ j`, so adding `2 ^ k` shifts quotient by an even number.
      have hpow : 2 ^ k = (2 * 2 ^ (k - j - 1)) * 2 ^ j := by
        calc 2 ^ k = 2 ^ (1 + (k - j - 1) + j) := by congr 1; omega
          _ = 2 ^ 1 * 2 ^ (k - j - 1) * 2 ^ j := by rw [Nat.pow_add, Nat.pow_add]
          _ = (2 * 2 ^ (k - j - 1)) * 2 ^ j := by simp
      have hdiv : (g + 2 ^ k) / 2 ^ j = g / 2 ^ j + 2 * 2 ^ (k - j - 1) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      rw [hdiv]
      have hmod : (g / 2 ^ j + 2 * 2 ^ (k - j - 1)) % 2 = (g / 2 ^ j) % 2 := by
        rw [Nat.add_mul_mod_self_left]
      rw [hmod]
    · -- `k < j`: bit `k` of `g % 2 ^ j` is `0`, so `g % 2 ^ j + 2 ^ k < 2 ^ j`, hence quotient by `2 ^ j` is unchanged.
      set q := g / 2 ^ j
      set r := g % 2 ^ j
      have hgj : g = r + 2 ^ j * q := (Nat.mod_add_div g (2 ^ j)).symm
      have hr_lt : r < 2 ^ j := Nat.mod_lt g (Nat.pow_pos (by decide : 0 < 2))
      have hpow_j : 2 ^ j = 2 ^ (j - k) * 2 ^ k := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpow_even : 2 ^ (j - k) = 2 * 2 ^ (j - k - 1) := by
        calc 2 ^ (j - k) = 2 ^ (1 + (j - k - 1)) := by congr 1; omega
          _ = 2 ^ 1 * 2 ^ (j - k - 1) := Nat.pow_add 2 1 (j - k - 1)
          _ = 2 * 2 ^ (j - k - 1) := by simp
      have hdiv_g : g / 2 ^ k = r / 2 ^ k + 2 ^ (j - k) * q := by
        conv_lhs => rw [hgj, hpow_j, mul_assoc, mul_comm (2 ^ k) q, ← mul_assoc]
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
      have hrmod : (r / 2 ^ k) % 2 = 0 := by
        rw [hdiv_g, hpow_even, mul_assoc, Nat.add_mul_mod_self_left] at hb
        exact hb
      have hrdiv_lt : r / 2 ^ k < 2 ^ (j - k) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
        rwa [← hpow_j]
      have hrdiv_add2 : r / 2 ^ k + 2 ≤ 2 ^ (j - k) := by omega
      have hr_add_lt : r + 2 ^ k < 2 ^ j := by
        have hdecomp : r = r % 2 ^ k + 2 ^ k * (r / 2 ^ k) := (Nat.mod_add_div r (2 ^ k)).symm
        have hmod_lt : r % 2 ^ k < 2 ^ k := Nat.mod_lt r (Nat.pow_pos (by decide : 0 < 2))
        have hmul_le : (r / 2 ^ k + 2) * 2 ^ k ≤ 2 ^ (j - k) * 2 ^ k :=
          Nat.mul_le_mul_right (2 ^ k) hrdiv_add2
        rw [← hpow_j] at hmul_le
        have hlin : r + 2 ^ k < (r / 2 ^ k + 2) * 2 ^ k := by
          have : (r / 2 ^ k + 2) * 2 ^ k = 2 ^ k * (r / 2 ^ k) + 2 ^ k + 2 ^ k := by ring
          omega
        omega
      have hdiv_eq : (g + 2 ^ k) / 2 ^ j = q := by
        have h1 : g + 2 ^ k = (r + 2 ^ k) + 2 ^ j * q := by omega
        rw [h1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 2)),
          Nat.div_eq_of_lt hr_add_lt, Nat.zero_add]
      rw [hdiv_eq]

private lemma hasArc_addArc_iff {g a b u v : ℕ} (hb : b < STRIDE) (hv : v < STRIDE) :
    hasArc (addArc g a b) u v = true ↔ (u = a ∧ v = b) ∨ hasArc g u v = true := by
  unfold hasArc addArc
  by_cases hidx : u * STRIDE + v = a * STRIDE + b
  · have huv : u = a ∧ v = b := by unfold STRIDE at hb hv hidx; omega
    rw [hidx, hasBit_setBit_self]
    simp [huv]
  · have hne : ¬ (u = a ∧ v = b) := fun ⟨h1, h2⟩ => hidx (by rw [h1, h2])
    rw [hasBit_setBit_ne hidx]
    simp [hne]

private lemma popcountGo_eq_card (k x : ℕ) :
    popcountGo k x = ((Finset.range k).filter fun j => (x / 2 ^ j) % 2 = 1).card := by
  induction k generalizing x with
  | zero => simp [popcountGo]
  | succ k ih =>
    unfold popcountGo
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Nat.beq_refl, ↓reduceIte]
      symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; simp
    · have hbf : Nat.beq x 0 = false := Bool.eq_false_iff.mpr fun h => hx0 (Nat.eq_of_beq_eq_true h)
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, ih (x / 2)]
      have hbij : ((Finset.range (k + 1)).filter fun j => (x / 2 ^ j) % 2 = 1) =
          (if x % 2 = 1 then ({0} : Finset ℕ) else ∅) ∪
          (((Finset.range k).filter fun j => ((x / 2) / 2 ^ j) % 2 = 1).image (· + 1)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases m with
        | zero =>
          split_ifs with hm
          · simp [hm]
          · simp [hm]
        | succ m =>
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, mul_comm]
          have hdiv : x / 2 ^ (m + 1) = (x / 2) / 2 ^ m := by rw [hpow, Nat.div_div_eq_div_mul]
          split_ifs <;> simp [hdiv]
      rw [hbij]
      have hdisj : Disjoint (if x % 2 = 1 then ({0} : Finset ℕ) else ∅)
          (((Finset.range k).filter fun j => ((x / 2) / 2 ^ j) % 2 = 1).image (· + 1)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz2 with ⟨_, _, rfl⟩
        split_ifs at hz1 <;> simp at hz1
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
      have hlt2 : x % 2 < 2 := Nat.mod_lt x (by decide)
      split_ifs with hm <;> simp <;> omega

private lemma mod_two_pow_div_mod2 (a v : ℕ) (hv : v < STRIDE) :
    (a % 2 ^ STRIDE / 2 ^ v) % 2 = (a / 2 ^ v) % 2 := by
  have hpow_split : 2 ^ STRIDE = 2 ^ (STRIDE - v) * 2 ^ v := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow_even : 2 ^ (STRIDE - v) = 2 * 2 ^ (STRIDE - v - 1) := by
    calc 2 ^ (STRIDE - v) = 2 ^ (1 + (STRIDE - v - 1)) := by congr 1; omega
      _ = 2 ^ 1 * 2 ^ (STRIDE - v - 1) := Nat.pow_add 2 1 (STRIDE - v - 1)
      _ = 2 * 2 ^ (STRIDE - v - 1) := by simp
  have ha_eq : a = a % 2 ^ STRIDE + (2 ^ (STRIDE - v) * (a / 2 ^ STRIDE)) * 2 ^ v := by
    have h1 : 2 ^ STRIDE * (a / 2 ^ STRIDE) = (2 ^ (STRIDE - v) * (a / 2 ^ STRIDE)) * 2 ^ v := by
      rw [hpow_split]; ring
    rw [← h1, Nat.mod_add_div]
  have ha_div : a / 2 ^ v = a % 2 ^ STRIDE / 2 ^ v + 2 ^ (STRIDE - v) * (a / 2 ^ STRIDE) := by
    conv_lhs => rw [ha_eq]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
  rw [ha_div, hpow_even, mul_assoc, Nat.add_mul_mod_self_left]

private lemma rowOutDeg_eq_card (g u : ℕ) :
    rowOutDeg g u = ((Finset.range STRIDE).filter fun v => hasArc g u v = true).card := by
  unfold rowOutDeg rowMask
  rw [popcountGo_eq_card]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_range, hasArc, hasBit_eq_true_iff]
  have hpow16 : (65536 : ℕ) = 2 ^ STRIDE := rfl
  have htot_div : g / 2 ^ (u * STRIDE + v) = (g / 2 ^ (u * STRIDE)) / 2 ^ v := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  constructor <;> rintro ⟨hv, hmod⟩
  · refine ⟨hv, ?_⟩
    rw [htot_div, ← mod_two_pow_div_mod2 _ v hv]
    simpa [hpow16] using hmod
  · refine ⟨hv, ?_⟩
    rw [htot_div] at hmod
    rw [hpow16, mod_two_pow_div_mod2 _ v hv]
    exact hmod

private lemma mem_of_memNatB {xs : List ℕ} {v : ℕ} (h : memNatB xs v = true) : v ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x r ih =>
    simp only [memNatB] at h
    split at h
    · rename_i heq; exact List.mem_cons.mpr (Or.inl (Nat.eq_of_beq_eq_true heq).symm)
    · exact List.mem_cons.mpr (Or.inr (ih h))

private lemma not_mem_of_memNatB {xs : List ℕ} {v : ℕ} (h : memNatB xs v = false) : v ∉ xs := by
  induction xs with
  | nil => simp
  | cons x r ih =>
    simp only [memNatB] at h
    split at h
    · cases h
    · rename_i hne
      intro hm; rcases List.mem_cons.mp hm with rfl | hr
      · simp at hne
      · exact ih h hr

private lemma nodup_of_nodupB {xs : List ℕ} (h : nodupB xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x r ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_memNatB h.1, ih h.2⟩

private lemma ne_of_beq_false {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := by
  intro heq; subst heq; simp at h

private lemma lt_of_ble_succ {a b : ℕ} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

/-- Embedding of a partial orientation `(N, g)` into `MinCEK3Four n D L`, mapping `0, 1, 2, 3`
bijectively onto `L` and `4, ..., N - 1` injectively into `V \ L`. -/
private structure ValidState {n : ℕ} (D : Digraph (Fin n)) (L : Finset (Fin n))
    (N g : ℕ) (f : ℕ → Fin n) : Prop where
  hN_ge : 4 ≤ N
  hN_le : N ≤ STRIDE
  hinj : ∀ u v, u < N → v < N → f u = f v → u = v
  hL_eq : ∀ u, u < 4 → f u ∈ L
  hH_eq : ∀ u, 4 ≤ u → u < N → f u ∉ L
  harc : ∀ u v, u < STRIDE → v < STRIDE → hasArc g u v = true → D.adj (f u) (f v)
  hbd : ∀ u v, u < STRIDE → v < STRIDE → hasArc g u v = true → u < N ∧ v < N

private lemma validState_low_surj {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {N g : ℕ} {f : ℕ → Fin n}
    (hV : ValidState D L N g f) {x : Fin n} (hx : x ∈ L) :
    ∃ w : ℕ, w < 4 ∧ f w = x := by
  have hsub : (Finset.range 4).image f ⊆ L := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact hV.hL_eq u (Finset.mem_range.mp hu)
  have hcard : ((Finset.range 4).image f).card = 4 := by
    rw [Finset.card_image_of_injOn (fun u hu v hv =>
      hV.hinj u v ((Finset.mem_range.mp hu).trans_le hV.hN_ge)
        ((Finset.mem_range.mp hv).trans_le hV.hN_ge)), Finset.card_range]
  have heq : (Finset.range 4).image f = L :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hCE.hL_card])
  rcases Finset.mem_image.mp (heq.symm ▸ hx) with ⟨w, hw, hfw⟩
  exact ⟨w, Finset.mem_range.mp hw, hfw⟩

private lemma validState_extend_one {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {N g : ℕ} {f : ℕ → Fin n}
    (hV : ValidState D L N g f) (hN1 : N + 1 ≤ STRIDE) (y : Fin n) :
    ∃ (j : ℕ) (f' : ℕ → Fin n),
      j < N + 1 ∧
      f' j = y ∧
      (∀ u, u < N → f' u = f u) ∧
      ValidState D L (max N (j + 1)) g f' := by
  by_cases hex : ∃ j, j < N ∧ f j = y
  · obtain ⟨j, hj, hfj⟩ := hex
    have hmax : max N (j + 1) = N := Nat.max_eq_left (by omega)
    refine ⟨j, f, by omega, hfj, fun _ _ => rfl, ?_⟩
    rwa [hmax]
  · push Not at hex
    have hNge : 4 ≤ N := hV.hN_ge
    have hy_notL : y ∉ L := fun hyL => by
      obtain ⟨w, hw4, hfw⟩ := validState_low_surj hCE hV hyL
      exact hex w (hw4.trans_le hNge) hfw
    let f' : ℕ → Fin n := fun i => if i = N then y else f i
    have hmax : max N (N + 1) = N + 1 := Nat.max_eq_right (Nat.le_succ N)
    refine ⟨N, f', Nat.lt_succ_self N, by simp [f'], fun u hu => by simp [f', Nat.ne_of_lt hu], ?_⟩
    rw [hmax]
    refine ⟨by omega, hN1, ?_, fun u hu4 => by simp [f', show u ≠ N by omega]; exact hV.hL_eq u hu4,
      ?_, ?_, ?_⟩
    · intro u v hu hv heq
      by_cases huN : u = N <;> by_cases hvN : v = N
      · exact huN.trans hvN.symm
      · subst huN; simp [f', hvN] at heq; exact (hex v (by omega) heq.symm).elim
      · subst hvN; simp [f', huN] at heq; exact (hex u (by omega) heq).elim
      · simp [f', huN, hvN] at heq; exact hV.hinj u v (by omega) (by omega) heq
    · intro u hu4 huN
      by_cases hEq : u = N
      · subst hEq; simpa [f'] using hy_notL
      · simp [f', hEq]; exact hV.hH_eq u hu4 (by omega)
    · intro u v hu hv huv
      have ⟨hub, hvb⟩ := hV.hbd u v hu hv huv
      simp only [f', show u ≠ N by omega, show v ≠ N by omega, ↓reduceIte]
      exact hV.harc u v hu hv huv
    · intro u v hu hv huv
      have ⟨hub, hvb⟩ := hV.hbd u v hu hv huv
      exact ⟨by omega, by omega⟩

private lemma tryAddArc_some_of_valid {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {N g u v : ℕ} {f : ℕ → Fin n}
    (hV : ValidState D L N g f)
    (hu : u < N) (hv : v < N) (huv : D.adj (f u) (f v)) :
    tryAddArc N g u v = some (N, addArc g u v) ∧ ValidState D L N (addArc g u v) f := by
  have huS : u < STRIDE := hu.trans_le hV.hN_le
  have hvS : v < STRIDE := hv.trans_le hV.hN_le
  have hne : u ≠ v := fun h => D.loopless (f u) (h ▸ huv)
  have hneqB : Nat.beq u v = false := Bool.eq_false_iff.mpr fun h => hne (Nat.eq_of_beq_eq_true h)
  have hble_u : Nat.ble (u + 1) STRIDE = true := Nat.ble_eq_true_of_le (by omega)
  have hble_v : Nat.ble (v + 1) STRIDE = true := Nat.ble_eq_true_of_le (by omega)
  have hnorev : hasArc g v u = false := by
    by_contra hrev
    have ht : hasArc g v u = true := Bool.eq_true_of_not_eq_false hrev
    exact hCE.hori (f u) (f v) huv (hV.harc v u hvS huS ht)
  have hmax : max N (max u v + 1) = N := Nat.max_eq_left (by omega)
  have hV' : ValidState D L N (addArc g u v) f := by
    refine ⟨hV.hN_ge, hV.hN_le, hV.hinj, hV.hL_eq, hV.hH_eq, ?_, ?_⟩
    · intro x y hx hy hxy
      rcases (hasArc_addArc_iff hvS hy).mp hxy with ⟨rfl, rfl⟩ | hold
      · exact huv
      · exact hV.harc x y hx hy hold
    · intro x y hx hy hxy
      rcases (hasArc_addArc_iff hvS hy).mp hxy with ⟨rfl, rfl⟩ | hold
      · exact ⟨hu, hv⟩
      · exact hV.hbd x y hx hy hold
  have hdeg_le : rowOutDeg (addArc g u v) u ≤ capOf u := by
    rw [rowOutDeg_eq_card]
    let S_out := (Finset.range STRIDE).filter fun y => hasArc (addArc g u v) u y = true
    have hsub : S_out.image f ⊆ outNeighbors D (f u) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      rcases Finset.mem_filter.mp hy with ⟨hyR, hay⟩
      exact mem_outNeighbors_iff.mpr (hV'.harc u y huS (Finset.mem_range.mp hyR) hay)
    have hinjOn : Set.InjOn f (S_out : Set ℕ) := fun x hx y hy hxy => by
      rcases Finset.mem_filter.mp hx with ⟨hxR, hax⟩
      rcases Finset.mem_filter.mp hy with ⟨hyR, hay⟩
      exact hV'.hinj x y (hV'.hbd u x huS (Finset.mem_range.mp hxR) hax).2
        (hV'.hbd u y huS (Finset.mem_range.mp hyR) hay).2 hxy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinjOn, card_outNeighbors] at hle
    have hcap : outDeg D (f u) = capOf u := by
      unfold capOf
      by_cases hu4 : u < 4
      · rw [Nat.ble_eq_true_of_le (by omega)]; simp [hCE.hL_deg (f u) (hV.hL_eq u hu4)]
      · have hbf : Nat.ble (u + 1) 4 = false := Bool.eq_false_iff.mpr fun h =>
          hu4 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h))
        rw [hbf]; simp [hCE.hH_deg (f u) (hV.hH_eq u (by omega) hu)]
    change S_out.card ≤ capOf u
    omega
  have hble_deg : Nat.ble (rowOutDeg (addArc g u v) u) (capOf u) = true :=
    Nat.ble_eq_true_of_le hdeg_le
  refine ⟨?_, hV'⟩
  unfold tryAddArc
  simp [hneqB, hble_u, hble_v, hnorev, hmax, hble_deg]

private lemma tryExtend_some_of_valid {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {N : ℕ} {f : ℕ → Fin n} :
    ∀ (arcs : List (ℕ × ℕ)) (g : ℕ),
      ValidState D L N g f →
      (∀ e ∈ arcs, e.1 < N ∧ e.2 < N ∧ D.adj (f e.1) (f e.2)) →
      ∃ g', tryExtend N g arcs = some (N, g') ∧ ValidState D L N g' f
  | [], g, hV, _ => ⟨g, rfl, hV⟩
  | (u, v) :: rest, g, hV, harcs => by
    have ⟨hu, hv, huv⟩ := harcs (u, v) List.mem_cons_self
    have ⟨hstep, hV'⟩ := tryAddArc_some_of_valid hCE hV hu hv huv
    obtain ⟨g', hrest, hV''⟩ := tryExtend_some_of_valid hCE rest (addArc g u v) hV'
      (fun e he => harcs e (List.mem_cons_of_mem _ he))
    exact ⟨g', by simp [tryExtend, hstep, hrest], hV''⟩

/-- Soundness of `tryExtend` starting from a state `(N, g)` where `f` has already been extended
to cover `N' = max N (j + 1)` for a single possibly-fresh vertex `j`. -/
private lemma tryExtend_some_of_valid_grow {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {N N' g : ℕ} {f : ℕ → Fin n}
    (hNN' : N ≤ N') (hV' : ValidState D L N' g f)
    {arcs : List (ℕ × ℕ)}
    (harcs : ∀ e ∈ arcs, e.1 < N' ∧ e.2 < N' ∧ D.adj (f e.1) (f e.2)) :
    ∃ (Nout g' : ℕ), tryExtend N g arcs = some (Nout, g') ∧ Nout ≤ N' ∧ ValidState D L N' g' f := by
  have go : ∀ (l : List (ℕ × ℕ)) (m g₀ : ℕ),
      m ≤ N' → ValidState D L N' g₀ f →
      (∀ e ∈ l, e.1 < N' ∧ e.2 < N' ∧ D.adj (f e.1) (f e.2)) →
      ∃ (Nout g' : ℕ), tryExtend m g₀ l = some (Nout, g') ∧ Nout ≤ N' ∧ ValidState D L N' g' f := by
    intro l; induction l with
    | nil => intro m g₀ hm hV₀ _; exact ⟨m, g₀, rfl, hm, hV₀⟩
    | cons e rest ih =>
      rcases e with ⟨u, v⟩
      intro m g₀ hm hV₀ hl
      have ⟨hu, hv, huv⟩ := hl (u, v) List.mem_cons_self
      have ⟨hstep', hV₁⟩ := tryAddArc_some_of_valid hCE hV₀ hu hv huv
      -- Compare `tryAddArc m g₀ u v` with `tryAddArc N' g₀ u v`: only the output size differs!
      have huS : u < STRIDE := hu.trans_le hV₀.hN_le
      have hvS : v < STRIDE := hv.trans_le hV₀.hN_le
      have hne : u ≠ v := fun h => D.loopless (f u) (h ▸ huv)
      have hneqB : Nat.beq u v = false := Bool.eq_false_iff.mpr fun h => hne (Nat.eq_of_beq_eq_true h)
      have hble_u : Nat.ble (u + 1) STRIDE = true := Nat.ble_eq_true_of_le (by omega)
      have hble_v : Nat.ble (v + 1) STRIDE = true := Nat.ble_eq_true_of_le (by omega)
      have hnorev : hasArc g₀ v u = false := by
        by_contra hrev
        exact hCE.hori (f u) (f v) huv (hV₀.harc v u hvS huS (Bool.eq_true_of_not_eq_false hrev))
      have hdegB : Nat.ble (rowOutDeg (addArc g₀ u v) u) (capOf u) = true := by
        unfold tryAddArc at hstep'
        simp [hneqB, hble_u, hble_v, hnorev] at hstep'
        exact Nat.ble_eq_true_of_le hstep'.1
      have hstep_m : tryAddArc m g₀ u v = some (max m (max u v + 1), addArc g₀ u v) := by
        unfold tryAddArc; simp [hneqB, hble_u, hble_v, hnorev, hdegB]
      have hm' : max m (max u v + 1) ≤ N' := by omega
      obtain ⟨Nout, g', hrest, hNout, hV₂⟩ := ih (max m (max u v + 1)) (addArc g₀ u v) hm' hV₁
        (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      exact ⟨Nout, g', by simp [tryExtend, hstep_m, hrest], hNout, hV₂⟩
  exact go arcs N g hNN' hV' harcs

private lemma tryAddArc_fst {m g u v Nout g' : ℕ}
    (h : tryAddArc m g u v = some (Nout, g')) :
    Nout = max m (max u v + 1) := by
  unfold tryAddArc at h
  dsimp only at h
  split_ifs at h
  cases h
  rfl

private lemma tryExtend_fst_ge : ∀ (arcs : List (ℕ × ℕ)) (m g Nout g' : ℕ),
    tryExtend m g arcs = some (Nout, g') →
    m ≤ Nout ∧ ∀ e ∈ arcs, e.1 + 1 ≤ Nout ∧ e.2 + 1 ≤ Nout
  | [], m, g, Nout, g', h => by
    simp only [tryExtend, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.le, fun _ he => (List.not_mem_nil he).elim⟩
  | (u, v) :: rest, m, g, Nout, g', h => by
    simp only [tryExtend] at h
    cases h1 : tryAddArc m g u v with
    | none => simp [h1] at h
    | some p =>
      rw [h1] at h
      have hp1 := tryAddArc_fst h1
      have ⟨hm', hrest⟩ := tryExtend_fst_ge rest p.1 p.2 Nout g' h
      refine ⟨by omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · exact ⟨by omega, by omega⟩
      · exact hrest e hmem

private lemma checkCycle_sound {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    {N g : ℕ} {f : ℕ → Fin n} (hV : ValidState D L N g f)
    {c : List ℕ} (hc : checkCycle N g c = true) (hnd : c.Nodup) :
    IsDirCycle D (c.map f) := by
  cases c with
  | nil => simp [checkCycle] at hc
  | cons a tl =>
    cases tl with
    | nil => simp [checkCycle] at hc
    | cons b r =>
      simp only [checkCycle, Bool.and_eq_true, List.all_eq_true] at hc
      rcases hc with ⟨hall, hwc⟩
      have hltN : ∀ x ∈ a :: b :: r, x < N := fun x hx => lt_of_ble_succ (hall x hx)
      have hinj_c : ∀ x ∈ a :: b :: r, ∀ y ∈ a :: b :: r, f x = f y → x = y :=
        fun x hx y hy => hV.hinj x y (hltN x hx) (hltN y hy)
      have hnd_map : ((a :: b :: r).map f).Nodup := by
        have go : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
          intro l; induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons x rest ih =>
            intro hnd' hinj'
            rw [List.nodup_cons] at hnd'
            rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, ih hnd'.2 fun u hu v hv =>
              hinj' u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)⟩
            rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
            exact hnd'.1 (hinj' y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy ▸ hy)
        exact go (a :: b :: r) hnd hinj_c
      have hwalk_close : ∀ (l : List ℕ) (hne : l ≠ []),
          (∀ x ∈ l, x < N) → checkWalkClose g a l = true →
          IsDirWalk D (l.map f) ∧ D.adj (f (l.getLast hne)) (f a) := by
        intro l; induction l with
        | nil => intro hne _ _; exact (hne rfl).elim
        | cons x rest ih =>
          cases rest with
          | nil =>
            intro _ hlt hw
            simp only [checkWalkClose] at hw
            exact ⟨trivial, hV.harc x a ((hlt x List.mem_cons_self).trans_le hV.hN_le)
              ((hltN a List.mem_cons_self).trans_le hV.hN_le) hw⟩
          | cons y rest' =>
            intro _ hlt hw
            simp only [checkWalkClose, Bool.and_eq_true] at hw
            have ⟨hw', hcl'⟩ := ih (List.cons_ne_nil y rest')
              (fun z hz => hlt z (List.mem_cons_of_mem _ hz)) hw.2
            exact ⟨⟨hV.harc x y ((hlt x List.mem_cons_self).trans_le hV.hN_le)
              ((hlt y (List.mem_cons_of_mem _ List.mem_cons_self)).trans_le hV.hN_le) hw.1, hw'⟩, hcl'⟩
      have ⟨hw, hcl⟩ := hwalk_close (a :: b :: r) (List.cons_ne_nil _ _) hltN hwc
      refine ⟨List.cons_ne_nil _ _, hnd_map, hw, ?_⟩
      rw [List.getLast_map, List.head_map, List.head_cons]
      exact hcl

private lemma checkList_forall {allowPrior : Bool} :
    ∀ {ts : List (ℕ × ℕ)} {ps : List Proof},
      checkList allowPrior ts ps = true →
      ∀ t ∈ ts, ∃ p ∈ ps, checkProof allowPrior t.1 t.2 p = true
  | [], [], _ => fun _ h => by cases h
  | [], _ :: _, h => by simp [checkList] at h
  | _ :: _, [], h => by simp [checkList] at h
  | (n', g') :: ts, p :: ps, h => by
    simp only [checkList, Bool.and_eq_true] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hrest
    · exact ⟨p, List.mem_cons_self, h.1⟩
    · obtain ⟨q, hq, hchk⟩ := checkList_forall h.2 t hrest
      exact ⟨q, List.mem_cons_of_mem _ hq, hchk⟩

/-- Helper: check `checkOneLowDisq` soundness for a single low `w < 4`. -/
private lemma checkOneLowDisq_sound {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {N g a b c w : ℕ} {f : ℕ → Fin n}
    (hV : ValidState D L N g f)
    (ha : a < N) (hb : b < N) (hc : c < N) (hw4 : w < 4)
    {d : LowDisq} {p : ℕ} (hchk : checkOneLowDisq N g a b c w d = some p) :
    p = 1 ∨
    (p = 0 ∧ ¬ (f w ∈ L \ {f a, f b, f c} ∧
      (({f a, f b, f c} : Finset (Fin n)).filter fun x => D.adj (f w) x).card = 2)) := by
  have hwN : w < N := hw4.trans_le hV.hN_ge
  have hwS : w < STRIDE := hwN.trans_le hV.hN_le
  cases d with
  | pot =>
    simp only [checkOneLowDisq, Option.some.injEq] at hchk
    exact Or.inl hchk.symm
  | inTri =>
    simp only [checkOneLowDisq] at hchk
    split at hchk
    · rename_i hcond
      simp only [Option.some.injEq] at hchk
      refine Or.inr ⟨hchk.symm, fun ⟨hmem, _⟩ => ?_⟩
      have hnotT := (Finset.mem_sdiff.mp hmem).2
      simp only [Bool.or_eq_true] at hcond
      rcases hcond with (h1 | h2) | h3
      · exact hnotT (by simp [Nat.eq_of_beq_eq_true h1])
      · exact hnotT (by simp [Nat.eq_of_beq_eq_true h2])
      · exact hnotT (by simp [Nat.eq_of_beq_eq_true h3])
    · cases hchk
  | in2 t1 t2 =>
    simp only [checkOneLowDisq] at hchk
    split at hchk
    · rename_i hcond
      simp only [Option.some.injEq] at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨h1, h2⟩, hne⟩, ha1⟩, ha2⟩
      have ht1_mem : f t1 ∈ ({f a, f b, f c} : Finset (Fin n)) ∧ t1 < N := by
        rcases h1 with (heq | heq) | heq <;> rw [Nat.eq_of_beq_eq_true heq]
        · exact ⟨by simp, ha⟩
        · exact ⟨by simp, hb⟩
        · exact ⟨by simp, hc⟩
      have ht2_mem : f t2 ∈ ({f a, f b, f c} : Finset (Fin n)) ∧ t2 < N := by
        rcases h2 with (heq | heq) | heq <;> rw [Nat.eq_of_beq_eq_true heq]
        · exact ⟨by simp, ha⟩
        · exact ⟨by simp, hb⟩
        · exact ⟨by simp, hc⟩
      have hne_ft : f t1 ≠ f t2 := fun h => ne_of_beq_false hne (hV.hinj t1 t2 ht1_mem.2 ht2_mem.2 h)
      have hadj1 : D.adj (f t1) (f w) := hV.harc t1 w (ht1_mem.2.trans_le hV.hN_le) hwS ha1
      have hadj2 : D.adj (f t2) (f w) := hV.harc t2 w (ht2_mem.2.trans_le hV.hN_le) hwS ha2
      refine Or.inr ⟨hchk.symm, fun ⟨_, hcard2⟩ => ?_⟩
      let T : Finset (Fin n) := {f a, f b, f c}
      have hT_le3 : T.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      have hsub : (T.filter fun x => D.adj (f w) x) ⊆ T \ {f t1, f t2} := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxT, hwx⟩
        refine Finset.mem_sdiff.mpr ⟨hxT, fun h12 => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h12
        rcases h12 with rfl | rfl
        · exact hCE.hori (f t1) (f w) hadj1 hwx
        · exact hCE.hori (f t2) (f w) hadj2 hwx
      have hpair_sub : ({f t1, f t2} : Finset (Fin n)) ⊆ T := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact ht1_mem.1; exact ht2_mem.1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne_ft] at hle
      change (T.filter fun x => D.adj (f w) x).card = 2 at hcard2
      omega
    · cases hchk
  | out3 y1 y2 y3 =>
    simp only [checkOneLowDisq] at hchk
    split at hchk
    · rename_i hcond
      simp only [Option.some.injEq] at hchk
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hne12⟩, hne23⟩, hne13⟩
      rcases h1 with ⟨⟨⟨⟨hy1N, hy1a⟩, hy1b⟩, hy1c⟩, ha1⟩
      rcases h2 with ⟨⟨⟨⟨hy2N, hy2a⟩, hy2b⟩, hy2c⟩, ha2⟩
      rcases h3 with ⟨⟨⟨⟨hy3N, hy3a⟩, hy3b⟩, hy3c⟩, ha3⟩
      have h1N := lt_of_ble_succ hy1N
      have h2N := lt_of_ble_succ hy2N
      have h3N := lt_of_ble_succ hy3N
      have h12 : f y1 ≠ f y2 := fun h => ne_of_beq_false hne12 (hV.hinj y1 y2 h1N h2N h)
      have h23 : f y2 ≠ f y3 := fun h => ne_of_beq_false hne23 (hV.hinj y2 y3 h2N h3N h)
      have h13 : f y1 ≠ f y3 := fun h => ne_of_beq_false hne13 (hV.hinj y1 y3 h1N h3N h)
      let T : Finset (Fin n) := {f a, f b, f c}
      have hY_disj : Disjoint ({f y1, f y2, f y3} : Finset (Fin n)) (T.filter fun x => D.adj (f w) x) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hxT := (Finset.mem_filter.mp hx2).1
        simp only [Finset.mem_insert, Finset.mem_singleton, T] at hx1 hxT
        rcases hx1 with h1 | h1 | h1 <;> rcases hxT with h2 | h2 | h2
        · exact ne_of_beq_false hy1a (hV.hinj y1 a h1N ha (h1.symm.trans h2))
        · exact ne_of_beq_false hy1b (hV.hinj y1 b h1N hb (h1.symm.trans h2))
        · exact ne_of_beq_false hy1c (hV.hinj y1 c h1N hc (h1.symm.trans h2))
        · exact ne_of_beq_false hy2a (hV.hinj y2 a h2N ha (h1.symm.trans h2))
        · exact ne_of_beq_false hy2b (hV.hinj y2 b h2N hb (h1.symm.trans h2))
        · exact ne_of_beq_false hy2c (hV.hinj y2 c h2N hc (h1.symm.trans h2))
        · exact ne_of_beq_false hy3a (hV.hinj y3 a h3N ha (h1.symm.trans h2))
        · exact ne_of_beq_false hy3b (hV.hinj y3 b h3N hb (h1.symm.trans h2))
        · exact ne_of_beq_false hy3c (hV.hinj y3 c h3N hc (h1.symm.trans h2))
      have hsub : ({f y1, f y2, f y3} : Finset (Fin n)) ∪ (T.filter fun x => D.adj (f w) x) ⊆
          outNeighbors D (f w) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hY | hTf
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl | rfl
          · exact mem_outNeighbors_iff.mpr (hV.harc w y1 hwS (h1N.trans_le hV.hN_le) ha1)
          · exact mem_outNeighbors_iff.mpr (hV.harc w y2 hwS (h2N.trans_le hV.hN_le) ha2)
          · exact mem_outNeighbors_iff.mpr (hV.harc w y3 hwS (h3N.trans_le hV.hN_le) ha3)
        · exact mem_outNeighbors_iff.mpr (Finset.mem_filter.mp hTf).2
      have hYcard : ({f y1, f y2, f y3} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      refine Or.inr ⟨hchk.symm, fun ⟨_, hcard2⟩ => ?_⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hY_disj, hYcard, card_outNeighbors,
        hCE.hL_deg (f w) (hV.hL_eq w hw4)] at hle
      change (T.filter fun x => D.adj (f w) x).card = 2 at hcard2
      omega
    · cases hchk

mutual
private def proofSize : Proof → ℕ
  | .biclique _ _ _ _ _ _ => 1
  | .prior _ _ _ => 1
  | .packing _ _ _ => 1
  | .support _ _ _ brs => 1 + proofListSize brs
  | .witness _ _ _ _ brs => 1 + proofListSize brs
  | .count _ _ _ _ _ brs => 1 + proofListSize brs

private def proofListSize : List Proof → ℕ
  | [] => 0
  | q :: qs => proofSize q + proofListSize qs
end

private lemma proofSize_le_listSize : ∀ {q : Proof} {brs : List Proof},
    q ∈ brs → proofSize q ≤ proofListSize brs
  | _, [], h => by cases h
  | q, a :: qs, h => by
    simp only [proofListSize]
    rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have := proofSize_le_listSize hr; omega

/-- **Master Pure-Kernel Certificate Soundness Theorem:**
Every proof tree accepted by `K4FourExceptionsCert.checkProof` refutes any embedding of `(N, g)`
into `MinCEK3Four n D L` (given `no_three_low_triangle` whenever `allowPrior = true`). -/
private theorem checkProof_sound {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {allowPrior : Bool}
    (hprior : allowPrior = true →
      ∀ a b c : Fin n, IsDirTriangle D a b c → a ∈ L → b ∈ L → c ∈ L → False)
    (p : Proof) :
    ∀ (N g : ℕ) (f : ℕ → Fin n),
      ValidState D L N g f →
      checkProof allowPrior N g p = true →
      False := by
  suffices hmain : ∀ (sz : ℕ) (p : Proof), proofSize p = sz →
      ∀ (N g : ℕ) (f : ℕ → Fin n),
        ValidState D L N g f → checkProof allowPrior N g p = true → False from
    hmain (proofSize p) p rfl
  intro sz
  induction sz using Nat.strong_induction_on with
  | h sz ih =>
    intro p hsz
    cases p with
  | biclique u1 u2 u3 v1 v2 v3 =>
    intro N g f hV hchk
    simp only [checkProof, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu1, hu2⟩, hu3⟩, hv1⟩, hv2⟩, hv3⟩,
      hu12⟩, hu23⟩, hu13⟩, hv12⟩, hv23⟩, hv13⟩,
      h11⟩, h12⟩, h13⟩, h21⟩, h22⟩, h23⟩, h31⟩, h32⟩, h33⟩
    have hu1N := lt_of_ble_succ hu1; have hu2N := lt_of_ble_succ hu2; have hu3N := lt_of_ble_succ hu3
    have hv1N := lt_of_ble_succ hv1; have hv2N := lt_of_ble_succ hv2; have hv3N := lt_of_ble_succ hv3
    have hU12 : f u1 ≠ f u2 := fun h => ne_of_beq_false hu12 (hV.hinj u1 u2 hu1N hu2N h)
    have hU23 : f u2 ≠ f u3 := fun h => ne_of_beq_false hu23 (hV.hinj u2 u3 hu2N hu3N h)
    have hU13 : f u1 ≠ f u3 := fun h => ne_of_beq_false hu13 (hV.hinj u1 u3 hu1N hu3N h)
    have hW12 : f v1 ≠ f v2 := fun h => ne_of_beq_false hv12 (hV.hinj v1 v2 hv1N hv2N h)
    have hW23 : f v2 ≠ f v3 := fun h => ne_of_beq_false hv23 (hV.hinj v2 v3 hv2N hv3N h)
    have hW13 : f v1 ≠ f v3 := fun h => ne_of_beq_false hv13 (hV.hinj v1 v3 hv1N hv3N h)
    let U : Finset (Fin n) := {f u1, f u2, f u3}
    let W : Finset (Fin n) := {f v1, f v2, f v3}
    have hall_adj : ∀ x ∈ U, ∀ y ∈ W, D.adj x y := by
      intro x hx y hy
      simp only [U, W, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hV.harc u1 v1 (hu1N.trans_le hV.hN_le) (hv1N.trans_le hV.hN_le) h11
      · exact hV.harc u1 v2 (hu1N.trans_le hV.hN_le) (hv2N.trans_le hV.hN_le) h12
      · exact hV.harc u1 v3 (hu1N.trans_le hV.hN_le) (hv3N.trans_le hV.hN_le) h13
      · exact hV.harc u2 v1 (hu2N.trans_le hV.hN_le) (hv1N.trans_le hV.hN_le) h21
      · exact hV.harc u2 v2 (hu2N.trans_le hV.hN_le) (hv2N.trans_le hV.hN_le) h22
      · exact hV.harc u2 v3 (hu2N.trans_le hV.hN_le) (hv3N.trans_le hV.hN_le) h23
      · exact hV.harc u3 v1 (hu3N.trans_le hV.hN_le) (hv1N.trans_le hV.hN_le) h31
      · exact hV.harc u3 v2 (hu3N.trans_le hV.hN_le) (hv2N.trans_le hV.hN_le) h32
      · exact hV.harc u3 v3 (hu3N.trans_le hV.hN_le) (hv3N.trans_le hV.hN_le) h33
    have hdisj : Disjoint U W := Finset.disjoint_left.mpr fun x hxU hxW =>
      D.loopless x (hall_adj x hxU x hxW)
    have hUcard : U.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hU12, hU13]), Finset.card_pair hU23]
    have hWcard : W.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hW12, hW13]), Finset.card_pair hW23]
    exact hCE.no_K33 ⟨U, W, hdisj, hUcard, hWcard, hall_adj⟩
  | prior a b c =>
    intro N g f hV hchk
    simp only [checkProof, checkTri, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨halw, ha4⟩, hb4⟩, hc4⟩, ⟨⟨⟨⟨⟨⟨⟨⟨haN, hbN⟩, hcN⟩, _⟩, _⟩, _⟩, hab⟩, hbc⟩, hca⟩⟩
    have ha4' := lt_of_ble_succ ha4; have hb4' := lt_of_ble_succ hb4; have hc4' := lt_of_ble_succ hc4
    have htri := isDirTriangle_of_adj
      (hV.harc a b ((lt_of_ble_succ haN).trans_le hV.hN_le) ((lt_of_ble_succ hbN).trans_le hV.hN_le) hab)
      (hV.harc b c ((lt_of_ble_succ hbN).trans_le hV.hN_le) ((lt_of_ble_succ hcN).trans_le hV.hN_le) hbc)
      (hV.harc c a ((lt_of_ble_succ hcN).trans_le hV.hN_le) ((lt_of_ble_succ haN).trans_le hV.hN_le) hca)
    exact hprior halw (f a) (f b) (f c) htri (hV.hL_eq a ha4') (hV.hL_eq b hb4') (hV.hL_eq c hc4')
  | packing c1 c2 c3 =>
    intro N g f hV hchk
    simp only [checkProof, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hndAll⟩
    have hnd := nodup_of_nodupB hndAll
    rw [List.nodup_append] at hnd
    rcases hnd with ⟨hnd12, hnd3, hdisj12_3⟩
    rw [List.nodup_append] at hnd12
    rcases hnd12 with ⟨hnd1, hnd2, hdisj1_2⟩
    have hcyc1 := checkCycle_sound hV hc1 hnd1
    have hcyc2 := checkCycle_sound hV hc2 hnd2
    have hcyc3 := checkCycle_sound hV hc3 hnd3
    have hlt_of_cyc : ∀ {c : List ℕ}, checkCycle N g c = true → ∀ x ∈ c, x < N := by
      intro c hc; cases c with
      | nil => simp [checkCycle] at hc
      | cons a tl => cases tl with
        | nil => simp [checkCycle] at hc
        | cons b r =>
          simp only [checkCycle, Bool.and_eq_true, List.all_eq_true] at hc
          intro x hx; exact lt_of_ble_succ (hc.1 x hx)
    refine hCE.hno3 (hasDisjointDirCycles_three_of_triple hcyc1 hcyc2 hcyc3 ?_ ?_ ?_)
    · intro v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨y, hy, hfy⟩
      exact hdisj1_2 x hx y hy (hV.hinj x y (hlt_of_cyc hc1 x hx) (hlt_of_cyc hc2 y hy) hfy.symm)
    · intro v hv1 hv3
      rcases List.mem_map.mp hv1 with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hv3 with ⟨y, hy, hfy⟩
      exact hdisj12_3 x (List.mem_append_left _ hx) y hy
        (hV.hinj x y (hlt_of_cyc hc1 x hx) (hlt_of_cyc hc3 y hy) hfy.symm)
    · intro v hv2 hv3
      rcases List.mem_map.mp hv2 with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hv3 with ⟨y, hy, hfy⟩
      exact hdisj12_3 x (List.mem_append_right _ hx) y hy
        (hV.hinj x y (hlt_of_cyc hc2 x hx) (hlt_of_cyc hc3 y hy) hfy.symm)
  | support a b c brs =>
    intro N g f hV hchk
    simp only [checkProof] at hchk
    split at hchk
    · rename_i htriB
      simp only [checkTri, Bool.and_eq_true] at htriB
      rcases htriB with ⟨⟨⟨⟨⟨⟨⟨⟨haN, hbN⟩, hcN⟩, _⟩, _⟩, _⟩, hab⟩, hbc⟩, hca⟩
      have ha := lt_of_ble_succ haN; have hb := lt_of_ble_succ hbN; have hc := lt_of_ble_succ hcN
      have htri := isDirTriangle_of_adj
        (hV.harc a b (ha.trans_le hV.hN_le) (hb.trans_le hV.hN_le) hab)
        (hV.harc b c (hb.trans_le hV.hN_le) (hc.trans_le hV.hN_le) hbc)
        (hV.harc c a (hc.trans_le hV.hN_le) (ha.trans_le hV.hN_le) hca)
      obtain ⟨wD, hwD_L, hwD_a, hwD_b, hwD_c, hsup⟩ := hCE.triangle_supporter_low htri
      obtain ⟨w, hw4, rfl⟩ := validState_low_surj hCE hV hwD_L
      have hwN : w < N := hw4.trans_le hV.hN_ge
      have hwa : w ≠ a := fun h => hwD_a (congrArg f h)
      have hwb : w ≠ b := fun h => hwD_b (congrArg f h)
      have hwc : w ≠ c := fun h => hwD_c (congrArg f h)
      have hnot_in : (Nat.beq w a || Nat.beq w b || Nat.beq w c) = false := by
        have h1 : Nat.beq w a = false := Bool.eq_false_iff.mpr fun h => hwa (Nat.eq_of_beq_eq_true h)
        have h2 : Nat.beq w b = false := Bool.eq_false_iff.mpr fun h => hwb (Nat.eq_of_beq_eq_true h)
        have h3 : Nat.beq w c = false := Bool.eq_false_iff.mpr fun h => hwc (Nat.eq_of_beq_eq_true h)
        simp [h1, h2, h3]
      have hmem_supp : ∀ {t : ℕ × ℕ}, t ∈ supportTargetsForLow N g a b c w →
          t ∈ supportTargets N g a b c := by
        intro t ht
        unfold supportTargets
        interval_cases w <;> simp [ht]
      have hdispatch : ∀ (arcs : List (ℕ × ℕ)),
          (tryExtend N g arcs ∈
            [tryExtend N g [(w, a), (w, b), (w, c)],
             tryExtend N g [(a, w), (w, b), (w, c)],
             tryExtend N g [(b, w), (w, a), (w, c)],
             tryExtend N g [(c, w), (w, a), (w, b)]]) →
          (∀ e ∈ arcs, e.1 < N ∧ e.2 < N ∧ D.adj (f e.1) (f e.2)) →
          False := by
        intro arcs hmem_opt harcs
        obtain ⟨g', htr, hV'⟩ := tryExtend_some_of_valid hCE arcs g hV harcs
        have hmem_fl : (N, g') ∈ supportTargetsForLow N g a b c w := by
          unfold supportTargetsForLow
          rw [hnot_in]; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, id_eq]
          exact ⟨some (N, g'), htr ▸ hmem_opt, rfl⟩
        obtain ⟨q, hq_mem, hq_chk⟩ := checkList_forall hchk (N, g') (hmem_supp hmem_fl)
        exact ih (proofSize q) (by have := proofSize_le_listSize hq_mem; simp [proofSize] at hsz; omega)
          q rfl N g' f hV' hq_chk
      rcases hsup with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hdispatch [(w, a), (w, b), (w, c)] (by simp) (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩)
      · exact hdispatch [(a, w), (w, b), (w, c)] (by simp) (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩)
      · exact hdispatch [(b, w), (w, a), (w, c)] (by simp) (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩)
      · exact hdispatch [(c, w), (w, a), (w, b)] (by simp) (by
          intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption, by assumption⟩)
    · cases hchk
  | witness a b c z brs =>
    intro N g f hV hchk
    simp only [checkProof] at hchk
    split at hchk
    · rename_i hcond
      simp only [checkTri, Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hN1B, ⟨⟨⟨⟨⟨⟨⟨⟨haN, hbN⟩, hcN⟩, _⟩, _⟩, _⟩, hab⟩, hbc⟩, hca⟩⟩, hzN⟩, hza⟩, hzb⟩, hzc⟩
      have hN1 : N + 1 ≤ STRIDE := Nat.le_of_ble_eq_true hN1B
      have ha := lt_of_ble_succ haN; have hb := lt_of_ble_succ hbN
      have hc := lt_of_ble_succ hcN; have hz := lt_of_ble_succ hzN
      have htri := isDirTriangle_of_adj
        (hV.harc a b (ha.trans_le hV.hN_le) (hb.trans_le hV.hN_le) hab)
        (hV.harc b c (hb.trans_le hV.hN_le) (hc.trans_le hV.hN_le) hbc)
        (hV.harc c a (hc.trans_le hV.hN_le) (ha.trans_le hV.hN_le) hca)
      obtain ⟨xD, hxD, yD, hxy, hyz⟩ := hCE.exists_witness_of_dom_triangle htri
        (hV.harc z a (hz.trans_le hV.hN_le) (ha.trans_le hV.hN_le) hza)
        (hV.harc z b (hz.trans_le hV.hN_le) (hb.trans_le hV.hN_le) hzb)
        (hV.harc z c (hz.trans_le hV.hN_le) (hc.trans_le hV.hN_le) hzc)
      obtain ⟨j, f', hj, hfj, hf'_old, hV'⟩ := validState_extend_one hCE hV hN1 yD
      let N' := max N (j + 1)
      have hNN' : N ≤ N' := le_max_left _ _
      have hbranch : ∀ (i : ℕ), i < N → (i = a ∨ i = b ∨ i = c) → D.adj (f i) yD → False := by
        intro i hi hor hiy
        have hiy' : D.adj (f' i) (f' j) := by rw [hf'_old i hi, hfj]; exact hiy
        have hjz' : D.adj (f' j) (f' z) := by rw [hfj, hf'_old z hz]; exact hyz
        obtain ⟨Nout, g', htr, hNout_le, hV''⟩ := tryExtend_some_of_valid_grow hCE hNN' hV'
          (arcs := [(i, j), (j, z)]) (by
            intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact ⟨hi.trans_le hNN', by omega, hiy'⟩
            · exact ⟨by omega, hz.trans_le hNN', hjz'⟩)
        have hNout_eq : Nout = N' := by
          have ⟨hm, he⟩ := tryExtend_fst_ge _ _ _ _ _ htr
          have hj1 := (he (i, j) (by simp)).2
          omega
        subst hNout_eq
        have hmem_I : (N', g') ∈ witnessTargetsForI N g z i := by
          unfold witnessTargetsForI
          rw [List.mem_filterMap]
          exact ⟨j, List.mem_range.mpr hj, htr⟩
        have hmem_W : (N', g') ∈ witnessTargets N g a b c z := by
          unfold witnessTargets
          rcases hor with rfl | rfl | rfl <;> simp [hmem_I]
        obtain ⟨q, hq_mem, hq_chk⟩ := checkList_forall hchk (N', g') hmem_W
        exact ih (proofSize q) (by have := proofSize_le_listSize hq_mem; simp [proofSize] at hsz; omega)
          q rfl N' g' f' hV'' hq_chk
      rcases hxD with rfl | rfl | rfl
      · exact hbranch a ha (Or.inl rfl) hxy
      · exact hbranch b hb (Or.inr (Or.inl rfl)) hxy
      · exact hbranch c hc (Or.inr (Or.inr rfl)) hxy
    · cases hchk
  | count a b c ds disq brs =>
    intro N g f hV hchk
    simp only [checkProof] at hchk
    split at hchk
    · rename_i hcond
      simp only [checkTri, Bool.and_eq_true, List.all_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hN1B, ⟨⟨⟨⟨⟨⟨⟨⟨haN, hbN⟩, hcN⟩, _⟩, _⟩, _⟩, hab⟩, hbc⟩, hca⟩⟩, hds_ndB⟩, hds_all⟩
      have hN1 : N + 1 ≤ STRIDE := Nat.le_of_ble_eq_true hN1B
      have ha := lt_of_ble_succ haN; have hb := lt_of_ble_succ hbN; have hc := lt_of_ble_succ hcN
      have hds_nd := nodup_of_nodupB hds_ndB
      have htri := isDirTriangle_of_adj
        (hV.harc a b (ha.trans_le hV.hN_le) (hb.trans_le hV.hN_le) hab)
        (hV.harc b c (hb.trans_le hV.hN_le) (hc.trans_le hV.hN_le) hbc)
        (hV.harc c a (hc.trans_le hV.hN_le) (ha.trans_le hV.hN_le) hca)
      cases hdisq : checkLowDisqs N g a b c disq with
      | none => simp only [hdisq] at hchk; cases hchk
      | some pot =>
        simp only [hdisq] at hchk
        split at hchk
        · rename_i hlt_potB
          have hlt_pot : ds.length + pot < 3 := lt_of_ble_succ hlt_potB
          -- Helper: dispatch any valid new dominator `zD ∈ univPreds D {f a, f b, f c}` not in `ds.image f`.
          have hdispatch_dom : ∀ (zD : Fin n),
              D.adj zD (f a) → D.adj zD (f b) → D.adj zD (f c) →
              (∀ d ∈ ds, f d ≠ zD) → False := by
            intro zD hza hzb hzc hz_not_ds
            obtain ⟨z, f', hz, hfz, hf'_old, hV'⟩ := validState_extend_one hCE hV hN1 zD
            let N' := max N (z + 1)
            have hNN' : N ≤ N' := le_max_left _ _
            have hza' : D.adj (f' z) (f' a) := by rw [hfz, hf'_old a ha]; exact hza
            have hzb' : D.adj (f' z) (f' b) := by rw [hfz, hf'_old b hb]; exact hzb
            have hzc' : D.adj (f' z) (f' c) := by rw [hfz, hf'_old c hc]; exact hzc
            have hza_ne : z ≠ a := fun h => D.loopless (f' z) (h ▸ hza')
            have hzb_ne : z ≠ b := fun h => D.loopless (f' z) (h ▸ hzb')
            have hzc_ne : z ≠ c := fun h => D.loopless (f' z) (h ▸ hzc')
            have hz_not_ds' : z ∉ ds := fun hmem => by
              have hd_prop := hds_all z hmem
              have hzN := lt_of_ble_succ hd_prop.1.1.1.2
              exact hz_not_ds z hmem ((hf'_old z hzN).symm.trans hfz)
            obtain ⟨Nout, g', htr, hNout_le, hV''⟩ := tryExtend_some_of_valid_grow hCE hNN' hV'
              (arcs := [(z, a), (z, b), (z, c)]) (by
                intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl | rfl
                · exact ⟨by omega, ha.trans_le hNN', hza'⟩
                · exact ⟨by omega, hb.trans_le hNN', hzb'⟩
                · exact ⟨by omega, hc.trans_le hNN', hzc'⟩)
            have hNout_eq : Nout = N' := by
              have ⟨hm, he⟩ := tryExtend_fst_ge _ _ _ _ _ htr
              have hz1 := (he (z, a) (by simp)).1
              omega
            subst hNout_eq
            have hskip : (Nat.beq z a || Nat.beq z b || Nat.beq z c || memNatB ds z) = false := by
              have h1 : Nat.beq z a = false := Bool.eq_false_iff.mpr fun h => hza_ne (Nat.eq_of_beq_eq_true h)
              have h2 : Nat.beq z b = false := Bool.eq_false_iff.mpr fun h => hzb_ne (Nat.eq_of_beq_eq_true h)
              have h3 : Nat.beq z c = false := Bool.eq_false_iff.mpr fun h => hzc_ne (Nat.eq_of_beq_eq_true h)
              have h4 : memNatB ds z = false := Bool.eq_false_iff.mpr fun h => hz_not_ds' (mem_of_memNatB h)
              simp [h1, h2, h3, h4]
            have hmem_C : (N', g') ∈ countTargets N g a b c ds := by
              unfold countTargets
              rw [List.mem_filterMap]
              exact ⟨z, List.mem_range.mpr hz, by simp [hskip, htr]⟩
            obtain ⟨q, hq_mem, hq_chk⟩ := checkList_forall hchk (N', g') hmem_C
            exact ih (proofSize q) (by have := proofSize_le_listSize hq_mem; simp [proofSize] at hsz; omega)
              q rfl N' g' f' hV'' hq_chk
          -- Split on whether some low dominates `{f a, f b, f c}`.
          by_cases hlow_dom : ∃ w ∈ L, D.adj w (f a) ∧ D.adj w (f b) ∧ D.adj w (f c)
          · obtain ⟨wD, hwD_L, hwa, hwb, hwc⟩ := hlow_dom
            refine hdispatch_dom wD hwa hwb hwc fun d hd hfd => ?_
            have hd_prop := hds_all d hd
            exact hV.hH_eq d (Nat.le_of_ble_eq_true hd_prop.1.1.1.1) (lt_of_ble_succ hd_prop.1.1.1.2)
              (hfd ▸ hwD_L)
          · push Not at hlow_dom
            have hlb := hCE.triangle_univPreds_lower_bound htri
              (fun w hwL ⟨h1, h2, h3⟩ => hlow_dom w hwL h1 h2 h3)
            -- Bound the double-hitting lows in `L \ {f a, f b, f c}` by `pot`.
            let badLows : Finset (Fin n) :=
              (L \ {f a, f b, f c}).filter fun w =>
                (({f a, f b, f c} : Finset (Fin n)).filter fun x => D.adj w x).card = 2
            have hbad_le : badLows.card ≤ pot := by
              match disq, hdisq with
              | [d0, d1, d2, d3], hdisq =>
                simp only [checkLowDisqs] at hdisq
                cases h0 : checkOneLowDisq N g a b c 0 d0 <;>
                cases h1 : checkOneLowDisq N g a b c 1 d1 <;>
                cases h2 : checkOneLowDisq N g a b c 2 d2 <;>
                cases h3 : checkOneLowDisq N g a b c 3 d3 <;>
                simp [h0, h1, h2, h3] at hdisq
                rename_i p0 p1 p2 p3
                have hs0 := checkOneLowDisq_sound hCE hV ha hb hc (by decide : 0 < 4) h0
                have hs1 := checkOneLowDisq_sound hCE hV ha hb hc (by decide : 1 < 4) h1
                have hs2 := checkOneLowDisq_sound hCE hV ha hb hc (by decide : 2 < 4) h2
                have hs3 := checkOneLowDisq_sound hCE hV ha hb hc (by decide : 3 < 4) h3
                let S_pot : Finset ℕ := (Finset.range 4).filter fun w => f w ∈ badLows
                have hcard_eq : badLows.card = S_pot.card := by
                  refine Finset.card_bij (fun x _ => (validState_low_surj hCE hV
                      (Finset.mem_sdiff.mp (Finset.mem_filter.mp ‹_›).1).1).choose) ?_ ?_ ?_
                  · intro x hx
                    have hsp := (validState_low_surj hCE hV
                      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).choose_spec
                    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp.1, hsp.2.symm ▸ hx⟩
                  · intro x1 hx1 x2 hx2 heq
                    have h1' := (validState_low_surj hCE hV
                      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).1).choose_spec
                    have h2' := (validState_low_surj hCE hV
                      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).1).choose_spec
                    rw [← h1'.2, ← h2'.2, heq]
                  · intro w hw
                    rcases Finset.mem_filter.mp hw with ⟨hw4, hfw⟩
                    refine ⟨f w, hfw, ?_⟩
                    have hsp := (validState_low_surj hCE hV
                      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hfw).1).1).choose_spec
                    exact hV.hinj _ w (hsp.1.trans_le hV.hN_ge) ((Finset.mem_range.mp hw4).trans_le hV.hN_ge) hsp.2
                have hS_le : S_pot.card ≤ p0 + p1 + p2 + p3 := by
                  have hsum_card : S_pot.card = ∑ w ∈ Finset.range 4, if f w ∈ badLows then 1 else 0 := by
                    rw [Finset.sum_boole, Nat.cast_id]
                  rw [hsum_card]
                  have h4 : ∑ w ∈ Finset.range 4, (if f w ∈ badLows then 1 else 0) =
                      (if f 0 ∈ badLows then 1 else 0) + (if f 1 ∈ badLows then 1 else 0) +
                      (if f 2 ∈ badLows then 1 else 0) + (if f 3 ∈ badLows then 1 else 0) := by
                    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
                  rw [h4]
                  have hb0 : (if f 0 ∈ badLows then 1 else 0) ≤ p0 := by
                    rcases hs0 with rfl | ⟨rfl, hnot⟩
                    · split_ifs <;> omega
                    · have : f 0 ∉ badLows := fun hm => hnot (Finset.mem_filter.mp hm)
                      simp [this]
                  have hb1 : (if f 1 ∈ badLows then 1 else 0) ≤ p1 := by
                    rcases hs1 with rfl | ⟨rfl, hnot⟩
                    · split_ifs <;> omega
                    · have : f 1 ∉ badLows := fun hm => hnot (Finset.mem_filter.mp hm)
                      simp [this]
                  have hb2 : (if f 2 ∈ badLows then 1 else 0) ≤ p2 := by
                    rcases hs2 with rfl | ⟨rfl, hnot⟩
                    · split_ifs <;> omega
                    · have : f 2 ∉ badLows := fun hm => hnot (Finset.mem_filter.mp hm)
                      simp [this]
                  have hb3 : (if f 3 ∈ badLows then 1 else 0) ≤ p3 := by
                    rcases hs3 with rfl | ⟨rfl, hnot⟩
                    · split_ifs <;> omega
                    · have : f 3 ∉ badLows := fun hm => hnot (Finset.mem_filter.mp hm)
                      simp [this]
                  omega
                omega
            have hds_card : (ds.toFinset.image f).card = ds.length := by
              rw [Finset.card_image_of_injOn (fun x hx y hy => by
                have hxN := lt_of_ble_succ (hds_all x (List.mem_toFinset.mp hx)).1.1.1.2
                have hyN := lt_of_ble_succ (hds_all y (List.mem_toFinset.mp hy)).1.1.1.2
                exact hV.hinj x y hxN hyN), List.toFinset_card_of_nodup hds_nd]
            have hlt_U : (ds.toFinset.image f).card < (univPreds D {f a, f b, f c}).card := by
              change 3 ≤ (univPreds D {f a, f b, f c}).card + badLows.card at hlb
              omega
            obtain ⟨zD, hzU, hz_not_img⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_U
            have hzdom := mem_univPreds_iff.mp hzU
            exact hdispatch_dom zD (hzdom (f a) (by simp)) (hzdom (f b) (by simp)) (hzdom (f c) (by simp))
              fun d hd hfd => hz_not_img (Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr hd, hfd⟩)
        · cases hchk
    · cases hchk

private lemma beq_true_iff (a b : ℕ) : (Nat.beq a b = true) ↔ a = b :=
  (Nat.beq_eq_true_eq a b).to_iff

private def checkStart3Arcs : Bool :=
  (List.range STRIDE).all fun u =>
    (List.range STRIDE).all fun v =>
      !hasArc startThreeLowG u v ||
      (Nat.beq u 0 && (Nat.beq v 1 || Nat.beq v 4)) ||
      (Nat.beq u 1 && (Nat.beq v 2 || Nat.beq v 4)) ||
      (Nat.beq u 2 && (Nat.beq v 0 || Nat.beq v 4)) ||
      (Nat.beq u 3 && (Nat.beq v 0 || Nat.beq v 1 || Nat.beq v 2)) ||
      (Nat.beq u 4 && Nat.beq v 3)

private lemma checkStart3Arcs_true : checkStart3Arcs = true := by decide +kernel

private lemma startThreeLowG_arcs :
    ∀ u < STRIDE, ∀ v < STRIDE, hasArc startThreeLowG u v = true →
      (u = 0 ∧ (v = 1 ∨ v = 4)) ∨ (u = 1 ∧ (v = 2 ∨ v = 4)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 4)) ∨ (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
      (u = 4 ∧ v = 3) := by
  intro u hu v hv huv
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkStart3Arcs_true u (List.mem_range.mpr hu))
    v (List.mem_range.mpr hv)
  simp only [huv, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_true_iff] at h
  tauto

private def checkStart2Arcs : Bool :=
  (List.range STRIDE).all fun u =>
    (List.range STRIDE).all fun v =>
      !hasArc startTwoLowG u v ||
      (Nat.beq u 0 && Nat.beq v 1) ||
      (Nat.beq u 1 && Nat.beq v 4) ||
      (Nat.beq u 4 && Nat.beq v 0)

private lemma checkStart2Arcs_true : checkStart2Arcs = true := by decide +kernel

private lemma startTwoLowG_arcs :
    ∀ u < STRIDE, ∀ v < STRIDE, hasArc startTwoLowG u v = true →
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 0) := by
  intro u hu v hv huv
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkStart2Arcs_true u (List.mem_range.mpr hu))
    v (List.mem_range.mpr hv)
  simp only [huv, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_true_iff] at h
  tauto

private def mapFive {α : Type*} (x0 x1 x2 x3 x4 : α) : ℕ → α
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => x4

private lemma inj_five {α : Type*} {x0 x1 x2 x3 x4 : α}
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4)
    {u v : ℕ} (hu : u < 5) (hv : v < 5)
    (heq : mapFive x0 x1 x2 x3 x4 u = mapFive x0 x1 x2 x3 x4 v) : u = v := by
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | exact (h01 heq).elim | exact (h01 heq.symm).elim |
    exact (h02 heq).elim | exact (h02 heq.symm).elim |
    exact (h03 heq).elim | exact (h03 heq.symm).elim |
    exact (h04 heq).elim | exact (h04 heq.symm).elim |
    exact (h12 heq).elim | exact (h12 heq.symm).elim |
    exact (h13 heq).elim | exact (h13 heq.symm).elim |
    exact (h14 heq).elim | exact (h14 heq.symm).elim |
    exact (h23 heq).elim | exact (h23 heq.symm).elim |
    exact (h24 heq).elim | exact (h24 heq.symm).elim |
    exact (h34 heq).elim | exact (h34 heq.symm).elim

private lemma finset_quad_rot {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α) = {b, c, a, d} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- **3-Low Triangle Elimination:** No directed triangle in `MinCEK3Four` consists of `3` lows. -/
theorem no_three_low_triangle {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {a b c : Fin n} (htri : IsDirTriangle D a b c)
    (haL : a ∈ L) (hbL : b ∈ L) (hcL : c ∈ L) : False := by
  -- First prove that the unique fourth low `l3` must dominate `{a, b, c}`.
  have hsub_abc : ({a, b, c} : Finset (Fin n)) ⊆ L := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact haL; exact hbL; exact hcL
  have habc_card : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  obtain ⟨l3, hl3_L, hl3_a, hl3_b, hl3_c, hsup⟩ := hCE.triangle_supporter_low htri
  have hL_eq : L = {a, b, c, l3} := by
    have hsub4 : ({a, b, c, l3} : Finset (Fin n)) ⊆ L := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact haL; exact hbL; exact hcL; exact hl3_L
    have hc4 : ({a, b, c, l3} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm, hl3_a.symm]),
        Finset.card_insert_of_notMem (by simp [htri.2.1, hl3_b.symm]),
        Finset.card_pair hl3_c.symm]
    exact (Finset.eq_of_subset_of_card_le hsub4 (by rw [hc4, hCE.hL_card])).symm
  -- Helper ruling out the non-dominating support case `x → l3, l3 → y, l3 → z` on `x → y → z → x`.
  have hno_miss : ∀ x y z : Fin n, IsDirTriangle D x y z → L = {x, y, z, l3} →
      D.adj x l3 → D.adj l3 y → D.adj l3 z → False := by
    intro x y z ht hLeq hxl3 hl3y hl3z
    have ht' := isDirTriangle_of_adj hl3z ht.2.2.2.2.2 hxl3
    obtain ⟨w, hwL, hwl3, hwz, hwx, hwcase⟩ := hCE.triangle_supporter_low ht'
    rw [hLeq] at hwL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwL
    have hwy : w = y := by
      rcases hwL with rfl | rfl | rfl | rfl
      · exact (hwx rfl).elim
      · rfl
      · exact (hwz rfl).elim
      · exact (hwl3 rfl).elim
    subst hwy
    rcases hwcase with ⟨h1, _, _⟩ | ⟨_, _, h3⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · exact hCE.hori l3 w hl3y h1
    · exact hCE.hori x w ht.2.2.2.1 h3
    · exact hCE.hori l3 w hl3y h1
    · exact hCE.hori l3 w hl3y h1
  have hl3_dom : D.adj l3 a ∧ D.adj l3 b ∧ D.adj l3 c := by
    rcases hsup with hdom | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hdom
    · exact False.elim (hno_miss a b c htri hL_eq h1 h2 h3)
    · exact False.elim (hno_miss b c a (isDirTriangle_of_adj htri.2.2.2.2.1 htri.2.2.2.2.2 htri.2.2.2.1)
        (hL_eq.trans (finset_quad_rot a b c l3)) h1 h3 h2)
    · exact False.elim (hno_miss c a b (isDirTriangle_of_adj htri.2.2.2.2.2 htri.2.2.2.1 htri.2.2.2.2.1)
        (hL_eq.trans ((finset_quad_rot a b c l3).trans (finset_quad_rot b c a l3))) h1 h2 h3)
  -- Rotate `(a, b, c)` so the witness of `l3` starts at `l0`: `l0 → v4 → l3`, and deduce `l0, l1, l2 → v4`.
  obtain ⟨x, hx, v4, hxv4, hv4l3⟩ := hCE.exists_witness_of_dom_triangle htri hl3_dom.1 hl3_dom.2.1 hl3_dom.2.2
  have hfinish : ∀ l0 l1 l2 : Fin n, IsDirTriangle D l0 l1 l2 → L = {l0, l1, l2, l3} →
      D.adj l3 l0 → D.adj l3 l1 → D.adj l3 l2 → D.adj l0 v4 → False := by
    intro l0 l1 l2 ht hLeq h30 h31 h32 h04
    have hstep : ∀ u v w : Fin n, IsDirTriangle D u v w → L = {u, v, w, l3} →
        D.adj l3 u → D.adj l3 v → D.adj l3 w → D.adj u v4 → D.adj w v4 := by
      intro u v w ht' hLeq' h3u h3v h3w hu4
      have htri4 := isDirTriangle_of_adj h3u hu4 hv4l3
      obtain ⟨q, hqL, hql3, hqu, hq4, hqcase⟩ := hCE.triangle_supporter_low htri4
      rw [hLeq'] at hqL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqL
      have hq_not_3 : ¬ D.adj q l3 := fun h => by
        rcases hqL with rfl | rfl | rfl | rfl
        · exact hqu rfl
        · exact hCE.hori l3 q h3v h
        · exact hCE.hori l3 q h3w h
        · exact hql3 rfl
      have hq_u_4 : D.adj q u ∧ D.adj q v4 := by
        rcases hqcase with ⟨h1, _, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
        · exact (hq_not_3 h1).elim
        · exact ⟨h2, h3⟩
        · exact (hq_not_3 h1).elim
        · exact (hq_not_3 h1).elim
      rcases hqL with rfl | rfl | rfl | rfl
      · exact (hqu rfl).elim
      · exact (hCE.hori u q ht'.2.2.2.1 hq_u_4.1).elim
      · exact hq_u_4.2
      · exact (hql3 rfl).elim
    have h24 : D.adj l2 v4 := hstep l0 l1 l2 ht hLeq h30 h31 h32 h04
    have h14 : D.adj l1 v4 := hstep l2 l0 l1
      (isDirTriangle_of_adj ht.2.2.2.2.2 ht.2.2.2.1 ht.2.2.2.2.1)
      (hLeq.trans ((finset_quad_rot l0 l1 l2 l3).trans (finset_quad_rot l1 l2 l0 l3))) h32 h30 h31 h24
    have hv4_notL : v4 ∉ L := by
      rw [hLeq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => D.loopless l0 (h ▸ h04), fun h => D.loopless l1 (h ▸ h14),
        fun h => D.loopless l2 (h ▸ h24), fun h => D.loopless l3 (h ▸ hv4l3)⟩
    have hl3_ne0 : l3 ≠ l0 := fun h => D.loopless l0 (h ▸ h30)
    have hl3_ne1 : l3 ≠ l1 := fun h => D.loopless l1 (h ▸ h31)
    have hl3_ne2 : l3 ≠ l2 := fun h => D.loopless l2 (h ▸ h32)
    let f : ℕ → Fin n := mapFive l0 l1 l2 l3 v4
    have hV : ValidState D L 5 startThreeLowG f := by
      refine ⟨by omega, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · intro u v hu hv heq
        have h04_ne : l0 ≠ v4 := fun h => D.loopless l0 (h ▸ h04)
        have h14_ne : l1 ≠ v4 := fun h => D.loopless l1 (h ▸ h14)
        have h24_ne : l2 ≠ v4 := fun h => D.loopless l2 (h ▸ h24)
        have h34_ne : l3 ≠ v4 := fun h => D.loopless l3 (h.symm ▸ hv4l3)
        exact inj_five ht.1 ht.2.2.1.symm hl3_ne0.symm h04_ne
          ht.2.1 hl3_ne1.symm h14_ne hl3_ne2.symm h24_ne h34_ne hu hv heq
      · intro u hu4; rw [hLeq]
        rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · intro u hu4 hu5
        have hu4eq : u = 4 := by omega
        subst hu4eq; exact hv4_notL
      · intro u v hu hv huv
        rcases startThreeLowG_arcs u hu v hv huv with
          ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
        · exact ht.2.2.2.1
        · exact h04
        · exact ht.2.2.2.2.1
        · exact h14
        · exact ht.2.2.2.2.2
        · exact h24
        · exact h30
        · exact h31
        · exact h32
        · exact hv4l3
      · intro u v hu hv huv
        rcases startThreeLowG_arcs u hu v hv huv with
          ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by omega, by omega⟩
    exact checkProof_sound hCE (by simp) certThreeLow 5 startThreeLowG f hV certThreeLow_valid
  rcases hx with hx0 | hx0 | hx0
  · rw [hx0] at hxv4
    exact hfinish a b c htri hL_eq hl3_dom.1 hl3_dom.2.1 hl3_dom.2.2 hxv4
  · rw [hx0] at hxv4
    exact hfinish b c a (isDirTriangle_of_adj htri.2.2.2.2.1 htri.2.2.2.2.2 htri.2.2.2.1)
      (hL_eq.trans (finset_quad_rot a b c l3)) hl3_dom.2.1 hl3_dom.2.2 hl3_dom.1 hxv4
  · rw [hx0] at hxv4
    exact hfinish c a b (isDirTriangle_of_adj htri.2.2.2.2.2 htri.2.2.2.1 htri.2.2.2.2.1)
      (hL_eq.trans ((finset_quad_rot a b c l3).trans (finset_quad_rot b c a l3)))
      hl3_dom.2.2 hl3_dom.1 hl3_dom.2.1 hxv4

/-- **2-Low Triangle Elimination:** No directed triangle in `MinCEK3Four` contains two lows. -/
theorem no_two_low_triangle {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) {a b c : Fin n} (htri : IsDirTriangle D a b c)
    (haL : a ∈ L) (hbL : b ∈ L) : False := by
  have hc_notL : c ∉ L := fun hcL => no_three_low_triangle hCE htri haL hbL hcL
  let rest : Finset (Fin n) := L \ {a, b}
  have hsub2 : ({a, b} : Finset (Fin n)) ⊆ L := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact haL; exact hbL
  have hrest_card : rest.card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub2, hCE.hL_card, Finset.card_pair htri.1]
  obtain ⟨l2, l3, h23, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
  have hl2_mem : l2 ∈ rest := hrest_eq.symm ▸ Finset.mem_insert_self _ _
  have hl3_mem : l3 ∈ rest := hrest_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hl2_L : l2 ∈ L := (Finset.mem_sdiff.mp hl2_mem).1
  have hl3_L : l3 ∈ L := (Finset.mem_sdiff.mp hl3_mem).1
  have hl2_ab : l2 ≠ a ∧ l2 ≠ b := by
    have := (Finset.mem_sdiff.mp hl2_mem).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  have hl3_ab : l3 ≠ a ∧ l3 ≠ b := by
    have := (Finset.mem_sdiff.mp hl3_mem).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
  have h2c : l2 ≠ c := fun h => hc_notL (h ▸ hl2_L)
  have h3c : l3 ≠ c := fun h => hc_notL (h ▸ hl3_L)
  let f : ℕ → Fin n := mapFive a b l2 l3 c
  have hV : ValidState D L 5 startTwoLowG f := by
    refine ⟨by omega, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv heq
      exact inj_five htri.1 hl2_ab.1.symm hl3_ab.1.symm htri.2.2.1.symm
        hl2_ab.2.symm hl3_ab.2.symm htri.2.1 h23 h2c h3c hu hv heq
    · intro u hu4
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl
      · exact haL
      · exact hbL
      · exact hl2_L
      · exact hl3_L
    · intro u hu4 hu5
      have hu4eq : u = 4 := by omega
      subst hu4eq; exact hc_notL
    · intro u v hu hv huv
      rcases startTwoLowG_arcs u hu v hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htri.2.2.2.1
      · exact htri.2.2.2.2.1
      · exact htri.2.2.2.2.2
    · intro u v hu hv huv
      rcases startTwoLowG_arcs u hu v hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨by omega, by omega⟩
  exact checkProof_sound hCE (fun _ x y z ht hx hy hz => no_three_low_triangle hCE ht hx hy hz)
    certTwoLow 5 startTwoLowG f hV certTwoLow_valid

end CertSoundness

/-! ## Section 3: Forced 4-Cycle Finale, Minimal Reduction, & Exact Four-Exception Theorem -/

section FourExceptionMain

/-- **Forced 4-Cycle Finale (Astra #137 §5):** No `MinCEK3Four` counterexample exists. -/
theorem not_minCEK3Four {n : ℕ} {D : Digraph (Fin n)} {L : Finset (Fin n)}
    (hCE : MinCEK3Four n D L) : False := by
  -- Step 1: The set `L'` of lows on triangles is nonempty with internal `δ⁻ ≥ 1`, forcing a
  -- chordless directed 4-cycle `ℓ 0 → ℓ 1 → ℓ 2 → ℓ 3 → ℓ 0` spanning `L`.
  let L' : Finset (Fin n) := L.filter fun s => ∃ x y : Fin n, IsDirTriangle D s x y
  have hL'_ne : L'.Nonempty := by
    obtain ⟨a, b, c, htri⟩ := hCE.exists_triangle
    obtain ⟨w, hwL, _, _, _, hcase⟩ := hCE.triangle_supporter_low htri
    exact ⟨w, Finset.mem_filter.mpr ⟨hwL, hCE.supporter_on_triangle htri hcase⟩⟩
  have hL'_le4 : L'.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ L)).trans hCE.hL_card.le
  have : Nonempty {v : Fin n // v ∈ L'} := by obtain ⟨s, hs⟩ := hL'_ne; exact ⟨⟨s, hs⟩⟩
  have hL'_in : ∀ s : {v : Fin n // v ∈ L'}, ∃ w : {v : Fin n // v ∈ L'}, (D.induce L').adj w s := by
    intro s
    have hsL : s.1 ∈ L := (Finset.mem_filter.mp s.2).1
    obtain ⟨x, y, htri⟩ := (Finset.mem_filter.mp s.2).2
    obtain ⟨w, hwL, _, _, _, hcase⟩ := hCE.triangle_supporter_low htri
    have hwL' : w ∈ L' := Finset.mem_filter.mpr ⟨hwL, hCE.supporter_on_triangle htri hcase⟩
    have hws : D.adj w s.1 := by
      rcases hcase with ⟨h1, _, _⟩ | ⟨hsw, _, hwy⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · exact h1
      · exact False.elim (no_two_low_triangle hCE
          (isDirTriangle_of_adj hsw hwy htri.2.2.2.2.2) hsL hwL)
      · exact h1
      · exact h1
    exact ⟨⟨w, hwL'⟩, hws⟩
  obtain ⟨cL', hcL'⟩ := exists_dirCycle_of_minInDeg_pos (D.induce L') hL'_in
  obtain ⟨cL, hcL, hcL_in⟩ : ∃ cL : List (Fin n), IsDirCycle D cL ∧ ∀ v ∈ cL, v ∈ L' :=
    ⟨cL'.map Subtype.val, lift_dirCycle_from_induce hcL'⟩
  have hcL_inL : ∀ v ∈ cL, v ∈ L := fun v hv => (Finset.mem_filter.mp (hcL_in v hv)).1
  have hlen_ge3 : 3 ≤ cL.length := oriented_dicycle_length_ge_three hCE.hori hcL
  have hlen_le4 : cL.length ≤ 4 := by
    have hsub : cL.toFinset ⊆ L := fun v hv => hcL_inL v (List.mem_toFinset.mp hv)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hcL.choose_spec.1, hCE.hL_card] at hle
    exact hle
  have hlen_ne3 : cL.length ≠ 3 := by
    intro h3
    rcases hcL with ⟨_, _, hw, hcl⟩
    match cL, h3, hcL_inL with
    | [x, y, z], _, hin =>
      simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.head_cons] at hw hcl
      exact no_three_low_triangle hCE (isDirTriangle_of_adj hw.1 hw.2.1 hcl)
        (hin x (by simp)) (hin y (by simp)) (hin z (by simp))
  have hlen4 : cL.length = 4 := by omega
  let ℓ : Fin 4 → Fin n := fun i => cL[i.val]'(by omega)
  have hℓ_inj : Function.Injective ℓ := fun i j heq => by
    have hinj := List.nodup_iff_injective_getElem.mp hcL.choose_spec.1
    have hfin := hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
    exact Fin.ext (congrArg (Fin.val : Fin cL.length → ℕ) hfin)
  have hℓ_L : ∀ i : Fin 4, ℓ i ∈ L := fun i => hcL_inL (ℓ i) (List.getElem_mem _)
  have hL_eq_img : L = Finset.univ.image ℓ := by
    have hsub : Finset.univ.image ℓ ⊆ L := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hℓ_L i
    have hcard : (Finset.univ.image ℓ).card = 4 := by
      rw [Finset.card_image_of_injective _ hℓ_inj, Finset.card_univ, Fintype.card_fin]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hCE.hL_card])).symm
  have hℓ_succ : ∀ i : Fin 4, D.adj (ℓ i) (ℓ (i + 1)) := fun i => by
    have hadj := dicycle_adj_succ hcL i.val (by omega)
    have hmod : (i.val + 1) % cL.length = (i + 1).val := by
      rw [hlen4]; fin_cases i <;> rfl
    convert hadj using 2
    exact hmod.symm
  -- Chordlessness: `D.adj (ℓ i) (ℓ j)` implies `j = i + 1`!
  have hℓ_chordless : ∀ i j : Fin 4, D.adj (ℓ i) (ℓ j) → j = i + 1 := by
    intro i j hadj
    by_contra hne
    have hcases : j = i ∨ j = i + 2 ∨ j = i + 3 := by
      revert hne; fin_cases i <;> fin_cases j <;> decide
    rcases hcases with hji | hji | hji
    · rw [hji] at hadj; exact D.loopless (ℓ i) hadj
    · rw [hji] at hadj
      have h3 : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
      have h4 : i + 3 + 1 = i := by fin_cases i <;> decide
      have hadj2 : D.adj (ℓ (i + 2)) (ℓ (i + 3)) := by
        have h := hℓ_succ (i + 2); rwa [h3] at h
      have hadj3 : D.adj (ℓ (i + 3)) (ℓ i) := by
        have h := hℓ_succ (i + 3); rwa [h4] at h
      exact no_three_low_triangle hCE
        (isDirTriangle_of_adj hadj hadj2 hadj3)
        (hℓ_L i) (hℓ_L (i + 2)) (hℓ_L (i + 3))
    · rw [hji] at hadj
      have h4 : i + 3 + 1 = i := by fin_cases i <;> decide
      have hadj3 : D.adj (ℓ (i + 3)) (ℓ i) := by
        have h := hℓ_succ (i + 3); rwa [h4] at h
      exact hCE.hori (ℓ (i + 3)) (ℓ i) hadj3 hadj
  have h4cyc_ind : IsInducedDirCycle D [ℓ 0, ℓ 1, ℓ 2, ℓ 3] := by
    have hEq : cL = [ℓ 0, ℓ 1, ℓ 2, ℓ 3] := by
      refine List.ext_getElem (by simp [hlen4]) fun i hi _ => ?_
      have hi4 : i < 4 := by omega
      interval_cases i <;> rfl
    refine ⟨hEq ▸ hcL, fun i j hi hj hadj => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi hj ⊢
    have hjeq := hℓ_chordless ⟨i, hi⟩ ⟨j, hj⟩ (by
      interval_cases i <;> interval_cases j <;> exact hadj)
    have hval := congrArg Fin.val hjeq
    interval_cases i <;> exact hval
  -- Step 2: Some high `v ∉ L` dominates all four lows `L`.
  have hex_v : ∃ v : Fin n, v ∉ L ∧ ∀ i : Fin 4, D.adj v (ℓ i) := by
    by_contra hno_v
    push Not at hno_v
    let S : Finset (Fin n) := Finset.univ \ L
    have hn9 := hCE.card_ge_nine
    have hScard : 0 < S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCE.hL_card]
      omega
    have : Nonempty {v : Fin n // v ∈ S} := by obtain ⟨x, hx⟩ := Finset.card_pos.mp hScard; exact ⟨⟨x, hx⟩⟩
    have horiS : IsOriented (D.induce S) := fun u w huw hwu => hCE.hori u.1 w.1 huw hwu
    have hsplit : ∀ u : {v : Fin n // v ∈ S},
        5 = outDeg (D.induce S) u + (L.filter fun x => D.adj u.1 x).card := fun u => by
      have hu_notL : u.1 ∉ L := (Finset.mem_sdiff.mp u.2).2
      rw [← hCE.hH_deg u.1 hu_notL, outDeg_induce_eq_filter_card]
      have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (L.filter fun x => D.adj u.1 x) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
      congr 1; ext w
      simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, S,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hhit_le3 : ∀ u : {v : Fin n // v ∈ S}, (L.filter fun x => D.adj u.1 x).card ≤ 3 := by
      intro u
      by_contra hgt
      have hle4 : (L.filter fun x => D.adj u.1 x).card ≤ 4 :=
        (Finset.card_filter_le _ _).trans hCE.hL_card.le
      have heqL : L.filter (fun x => D.adj u.1 x) = L :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hCE.hL_card]; omega)
      obtain ⟨i, hni⟩ := hno_v u.1 (Finset.mem_sdiff.mp u.2).2
      exact hni (Finset.mem_filter.mp (heqL.symm ▸ hℓ_L i)).2
    have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := fun u => by
      have := hsplit u; have := hhit_le3 u; omega
    have hincS : InCycleAtDeg (D.induce S) 2 := by
      intro u hu2
      have h3 : (L.filter fun x => D.adj u.1 x).card = 3 := by have := hsplit u; omega
      obtain ⟨cy, hcy_ind, hcy_in⟩ :=
        arcDominated_inNeighbors_has_induced_dirCycle hCE.hdom (hCE.exists_inNbr u.1)
      have hcy_inS : ∀ w ∈ cy, w ∈ S := by
        intro w hw
        have hwu : D.adj w u.1 := hcy_in w hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwL => ?_⟩
        rw [hL_eq_img] at hwL
        rcases Finset.mem_image.mp hwL with ⟨i, _, rfl⟩
        have hnot_out : ℓ i ∉ L.filter (fun x => D.adj u.1 x) := fun hm =>
          hCE.hori (ℓ i) u.1 hwu (Finset.mem_filter.mp hm).2
        have hsub_er : L.filter (fun x => D.adj u.1 x) ⊆ L.erase (ℓ i) := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hEq => hnot_out (hEq ▸ hx), (Finset.mem_filter.mp hx).1⟩
        have heq_er : L.filter (fun x => D.adj u.1 x) = L.erase (ℓ i) :=
          Finset.eq_of_subset_of_card_le hsub_er (by rw [Finset.card_erase_of_mem (hℓ_L i), hCE.hL_card, h3])
        have hne_prev : ℓ (i + 3) ≠ ℓ i := fun h => by
          have := hℓ_inj h; fin_cases i <;> cases this
        have hu_prev : D.adj u.1 (ℓ (i + 3)) :=
          (Finset.mem_filter.mp (heq_er.symm ▸ Finset.mem_erase.mpr ⟨hne_prev, hℓ_L (i + 3)⟩)).2
        have hprev_i : D.adj (ℓ (i + 3)) (ℓ i) := by
          have h4 : i + 3 + 1 = i := by fin_cases i <;> decide
          have h := hℓ_succ (i + 3); rwa [h4] at h
        exact no_two_low_triangle hCE
          (isDirTriangle_of_adj hprev_i hwu hu_prev) (hℓ_L (i + 3)) (hℓ_L i)
      obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hcy_ind.1 hcy_inS
      refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun x hx => ?_⟩
      exact hcy_in x.1 (hmap ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hS2 := two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce S) horiS hdegS hincS
    obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
    exact hCE.hno3 (hasDisjointDirCycles_three_of_triple hcL (hC₂_cyc 0) (hC₂_cyc 1)
      (fun x hx1 hx2 => (Finset.mem_sdiff.mp (hC₂_inS 0 x hx2)).2 (hcL_inL x hx1))
      (fun x hx1 hx2 => (Finset.mem_sdiff.mp (hC₂_inS 1 x hx2)).2 (hcL_inL x hx1))
      (hC₂_disj 0 1 (by decide)))
  obtain ⟨v, hv_notL, hv_dom⟩ := hex_v
  -- Step 3: Propagation Lemma — any `p → v` receiving from some low receives from ALL four lows!
  have hprop : ∀ (p : Fin n), D.adj p v → (∃ i : Fin 4, D.adj (ℓ i) p) → ∀ j : Fin 4, D.adj (ℓ j) p := by
    intro p hpv ⟨i₀, hi₀⟩
    have hstep : ∀ k : Fin 4, D.adj (ℓ k) p → D.adj (ℓ (k + 3)) p := by
      intro k hkp
      have htri := isDirTriangle_of_adj (hv_dom k) hkp hpv
      obtain ⟨w, hwL, _, _, _, hcase⟩ := hCE.triangle_supporter_low htri
      rw [hL_eq_img] at hwL
      rcases Finset.mem_image.mp hwL with ⟨m, _, rfl⟩
      have hnot_wv : ¬ D.adj (ℓ m) v := fun h => hCE.hori v (ℓ m) (hv_dom m) h
      have hmw : D.adj (ℓ m) (ℓ k) ∧ D.adj (ℓ m) p := by
        rcases hcase with ⟨h1, _, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
        · exact (hnot_wv h1).elim
        · exact ⟨h2, h3⟩
        · exact (hnot_wv h1).elim
        · exact (hnot_wv h1).elim
      have hkm := hℓ_chordless m k hmw.1
      have hmeq : m = k + 3 := by revert hkm; fin_cases m <;> fin_cases k <;> decide
      exact hmeq ▸ hmw.2
    have h1 := hstep i₀ hi₀
    have h2 := hstep (i₀ + 3) h1
    have h3 := hstep (i₀ + 3 + 3) h2
    intro j
    fin_cases i₀ <;> fin_cases j <;> first | exact hi₀ | exact h1 | exact h2 | exact h3
  -- Step 4: Obtain witness `p ∉ L` with `p → v` and `∀ j, ℓ j → p`.
  have hv_dom_list : ∀ x ∈ ([ℓ 0, ℓ 1, ℓ 2, ℓ 3] : List (Fin n)), D.adj v x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl; exact hv_dom 0; exact hv_dom 1; exact hv_dom 2; exact hv_dom 3
  obtain ⟨xL, hxL_mem, p, hp_notL_list, hxp, hpv⟩ :=
    hCE.exists_witness_of_dom_induced_cycle h4cyc_ind hv_dom_list
  have hex_i : ∃ i : Fin 4, D.adj (ℓ i) p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL_mem
    rcases hxL_mem with rfl | rfl | rfl | rfl
    · exact ⟨0, hxp⟩
    · exact ⟨1, hxp⟩
    · exact ⟨2, hxp⟩
    · exact ⟨3, hxp⟩
  have hp_all : ∀ j : Fin 4, D.adj (ℓ j) p := hprop p hpv hex_i
  have hp_notL : p ∉ L := fun hpL => by
    rw [hL_eq_img] at hpL
    rcases Finset.mem_image.mp hpL with ⟨j, _, rfl⟩
    exact D.loopless (ℓ j) (hp_all j)
  -- Step 5: Apply Equation (2) to `T = (v, ℓ 0, p)` to get a high dominator `z` receiving from NO low.
  have hT_v0p := isDirTriangle_of_adj (hv_dom 0) (hp_all 0) hpv
  have hno_low_dom : ∀ w ∈ L, ¬ (D.adj w v ∧ D.adj w (ℓ 0) ∧ D.adj w p) := fun w hwL ⟨hwv, _, _⟩ => by
    rw [hL_eq_img] at hwL
    rcases Finset.mem_image.mp hwL with ⟨j, _, rfl⟩
    exact hCE.hori v (ℓ j) (hv_dom j) hwv
  have hlb := hCE.triangle_univPreds_lower_bound hT_v0p hno_low_dom
  have hbad_sub : ((L \ {v, ℓ 0, p}).filter fun w =>
      (({v, ℓ 0, p} : Finset (Fin n)).filter fun x => D.adj w x).card = 2) ⊆ {ℓ 3} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwS, hcard2⟩
    rcases Finset.mem_sdiff.mp hwS with ⟨hwL, hw_notT⟩
    rw [hL_eq_img] at hwL
    rcases Finset.mem_image.mp hwL with ⟨j, _, rfl⟩
    have hv_not : v ∉ ({v, ℓ 0, p} : Finset (Fin n)).filter (fun x => D.adj (ℓ j) x) := fun hm =>
      hCE.hori v (ℓ j) (hv_dom j) (Finset.mem_filter.mp hm).2
    have hsub2 : ({v, ℓ 0, p} : Finset (Fin n)).filter (fun x => D.adj (ℓ j) x) ⊆ {ℓ 0, p} := by
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT ⊢
      rcases hxT with rfl | rfl | rfl
      · exact (hv_not hx).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have heq2 : ({v, ℓ 0, p} : Finset (Fin n)).filter (fun x => D.adj (ℓ j) x) = {ℓ 0, p} :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [hcard2]; exact Finset.card_insert_le _ _)
    have hj0 : D.adj (ℓ j) (ℓ 0) :=
      (Finset.mem_filter.mp (heq2.symm ▸ Finset.mem_insert_self _ _)).2
    have h0eq := hℓ_chordless j 0 hj0
    have hj3 : j = 3 := by revert h0eq; fin_cases j <;> decide
    exact Finset.mem_singleton.mpr (congrArg ℓ hj3)
  have hbad_le1 : ((L \ {v, ℓ 0, p}).filter fun w =>
      (({v, ℓ 0, p} : Finset (Fin n)).filter fun x => D.adj w x).card = 2).card ≤ 1 :=
    (Finset.card_le_card hbad_sub).trans (by simp)
  have hU_pos : 0 < (univPreds D {v, ℓ 0, p}).card := by omega
  obtain ⟨z, hzU⟩ := Finset.card_pos.mp hU_pos
  have hzv : D.adj z v := (mem_univPreds_iff.mp hzU) v (by simp)
  have hz0 : D.adj z (ℓ 0) := (mem_univPreds_iff.mp hzU) (ℓ 0) (by simp)
  have hzp : D.adj z p := (mem_univPreds_iff.mp hzU) p (by simp)
  have hz_notL : z ∉ L := fun hzL => hno_low_dom z hzL ⟨hzv, hz0, hzp⟩
  have hz_no_low_in : ∀ j : Fin 4, ¬ D.adj (ℓ j) z := fun j hjz =>
    hCE.hori z (ℓ 0) hz0 (hprop z hzv ⟨j, hjz⟩ 0)
  -- Step 6: Witness on `(v, ℓ 0, p)` + 4-cycle propagation forces `z → {ℓ 0, ℓ 1, ℓ 2, ℓ 3, v, p}` (`6 ≤ 5`)!
  obtain ⟨r, hr, s, hrs, hsz⟩ := hCE.exists_witness_of_dom_triangle hT_v0p hzv hz0 hzp
  have hex_k : ∃ k : Fin 4, D.adj z (ℓ k) ∧ D.adj (ℓ k) s := by
    rcases hr with hr0 | hr0 | hr0
    · -- `r = v` impossible: triangle `(z, v, s)` has no low hitting `z` or `v`.
      rw [hr0] at hrs
      have htzvs := isDirTriangle_of_adj hzv hrs hsz
      obtain ⟨w, hwL, _, _, _, hcase⟩ := hCE.triangle_supporter_low htzvs
      rw [hL_eq_img] at hwL
      rcases Finset.mem_image.mp hwL with ⟨j, _, rfl⟩
      rcases hcase with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · exact (hz_no_low_in j h1).elim
      · exact (hCE.hori v (ℓ j) (hv_dom j) h2).elim
      · exact (hz_no_low_in j h1).elim
      · exact (hz_no_low_in j h1).elim
    · rw [hr0] at hrs; exact ⟨0, hz0, hrs⟩
    · -- `r = p`: supporter `ℓ k` of `(z, p, s)` cannot hit `z`, so `z → ℓ k → s`!
      rw [hr0] at hrs
      have htzps := isDirTriangle_of_adj hzp hrs hsz
      obtain ⟨w, hwL, _, _, _, hcase⟩ := hCE.triangle_supporter_low htzps
      rw [hL_eq_img] at hwL
      rcases Finset.mem_image.mp hwL with ⟨k, _, rfl⟩
      rcases hcase with ⟨h1, _, _⟩ | ⟨hzk, _, hks⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · exact (hz_no_low_in k h1).elim
      · exact ⟨k, hzk, hks⟩
      · exact (hz_no_low_in k h1).elim
      · exact (hz_no_low_in k h1).elim
  obtain ⟨k₀, hzk₀, hk₀s⟩ := hex_k
  have hstep_z : ∀ m : Fin 4, D.adj z (ℓ m) ∧ D.adj (ℓ m) s →
      D.adj z (ℓ (m + 3)) ∧ D.adj (ℓ (m + 3)) s := by
    intro m ⟨hzm, hms⟩
    have ht := isDirTriangle_of_adj hzm hms hsz
    obtain ⟨w, hwL, _, _, _, hcase⟩ := hCE.triangle_supporter_low ht
    rw [hL_eq_img] at hwL
    rcases Finset.mem_image.mp hwL with ⟨q, _, rfl⟩
    rcases hcase with ⟨h1, _, _⟩ | ⟨hzq, hqm, hqs⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
    · exact (hz_no_low_in q h1).elim
    · have hmeq := hℓ_chordless q m hqm
      have hqeq : q = m + 3 := by revert hmeq; fin_cases q <;> fin_cases m <;> decide
      exact hqeq ▸ ⟨hzq, hqs⟩
    · exact (hz_no_low_in q h1).elim
    · exact (hz_no_low_in q h1).elim
  have hz_step1 := hstep_z k₀ ⟨hzk₀, hk₀s⟩
  have hz_step2 := hstep_z (k₀ + 3) hz_step1
  have hz_step3 := hstep_z (k₀ + 3 + 3) hz_step2
  have hz_allL : ∀ j : Fin 4, D.adj z (ℓ j) := fun j => by
    fin_cases k₀ <;> fin_cases j <;>
      first | exact hzk₀ | exact hz_step1.1 | exact hz_step2.1 | exact hz_step3.1
  have hsub6 : insert v (insert p L) ⊆ outNeighbors D z := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxL
    · exact mem_outNeighbors_iff.mpr hzv
    · exact mem_outNeighbors_iff.mpr hzp
    · rw [hL_eq_img] at hxL
      rcases Finset.mem_image.mp hxL with ⟨j, _, rfl⟩
      exact mem_outNeighbors_iff.mpr (hz_allL j)
  have hvp_ne : v ≠ p := fun h => D.loopless v (h ▸ hpv)
  have hcard6 : (insert v (insert p L)).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [hvp_ne, hv_notL]),
      Finset.card_insert_of_notMem hp_notL, hCE.hL_card]
  have hle5 := Finset.card_le_card hsub6
  rw [hcard6, card_outNeighbors, hCE.hH_deg z hz_notL] at hle5
  omega

/-- General-digraph minimal reduction on `Fin n` proving the four-exception theorem. -/
private lemma bermond_thomassen_k3_four_exceptions_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m →
      (∀ v : Fin n, 4 ≤ outDeg D v) →
      (Finset.univ.filter fun v : Fin n => outDeg D v = 4).card ≤ 4 →
      HasKDisjointDirCycles D 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hdeg4 hexc
      by_contra hno3
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let L : Finset (Fin n) := Finset.univ.filter fun v => outDeg D v = 4
      -- Step 1: Every vertex has `outDeg D v ≤ 5`.
      have hout_le5 : ∀ v : Fin n, outDeg D v ≤ 5 := by
        intro v
        by_contra hgt
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v)
        have hvw : D.adj v w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, w), hmem⟩
          omega
        have hout' : ∀ u : Fin n, outDeg D' u = if u = v then outDeg D v - 1 else outDeg D u := by
          intro u; by_cases huv : u = v
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj u x) =
                (Finset.univ.filter fun x => D.adj u x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            simp only [↓reduceIte]; unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            simp only [huv, ↓reduceIte]; unfold outDeg; rw [heq]
        have hdeg4' : ∀ u : Fin n, 4 ≤ outDeg D' u := fun u => by
          rw [hout' u]; split_ifs with huv; omega; exact hdeg4 u
        have hexc' : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4).card ≤ 4 := by
          have hsub : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4) ⊆ L := by
            intro u hu; have h4 := (Finset.mem_filter.mp hu).2
            rw [hout' u] at h4; split_ifs at h4 with huv
            · omega
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h4⟩
          exact (Finset.card_le_card hsub).trans hexc
        exact hno3 (hasKDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg4' hexc'))
      -- Step 2: `6 ≤ n` and `L.card = 4` (pruning a high vertex's arc if `L.card ≤ 3`).
      have hout_lt_n : ∀ v : Fin n, outDeg D v ≤ n - 1 := fun v => by
        have hsub : outNeighbors D v ⊆ Finset.univ.erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => by subst h; exact D.loopless _ (mem_outNeighbors_iff.mp hu),
            Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [card_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin] at hc
        exact hc
      have hn6 : 6 ≤ n := by
        have hn5 : 5 ≤ n := by have := hdeg4 ⟨0, hn⟩; have := hout_lt_n ⟨0, hn⟩; omega
        by_contra hlt6
        have hn5' : n = 5 := by omega
        have hall4 : L = Finset.univ := by
          ext v; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := hdeg4 v; have := hout_lt_n v; omega
        have hc : L.card ≤ 4 := hexc
        rw [hall4, Finset.card_univ, Fintype.card_fin, hn5'] at hc
        omega
      have hL_card : L.card = 4 := by
        by_contra hne4
        have hle3 : L.card ≤ 3 := by change L.card ≤ 4 at hexc; omega
        have hex_hi : ∃ v₀ : Fin n, v₀ ∉ L := by
          by_contra hall; push Not at hall
          have hsub : (Finset.univ : Finset (Fin n)) ⊆ L := fun v _ => hall v
          have hc := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at hc; omega
        obtain ⟨v₀, hv₀_notL⟩ := hex_hi
        have hv₀_deg5 : outDeg D v₀ = 5 := by
          have h4 := hdeg4 v₀; have h5 := hout_le5 v₀
          have hne : outDeg D v₀ ≠ 4 := fun h => hv₀_notL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v₀)
        have hvw : D.adj v₀ w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v₀ w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v₀, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v₀, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v₀, w), hmem⟩
          omega
        have hout' : ∀ u : Fin n, outDeg D' u = if u = v₀ then outDeg D v₀ - 1 else outDeg D u := by
          intro u; by_cases huv : u = v₀
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj u x) =
                (Finset.univ.filter fun x => D.adj u x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            simp only [↓reduceIte]; unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            simp only [huv, ↓reduceIte]; unfold outDeg; rw [heq]
        have hdeg4' : ∀ u : Fin n, 4 ≤ outDeg D' u := fun u => by
          rw [hout' u]; split_ifs with huv; omega; exact hdeg4 u
        have hexc' : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4).card ≤ 4 := by
          have hsub : (Finset.univ.filter fun u : Fin n => outDeg D' u = 4) ⊆ insert v₀ L := by
            intro u hu; have h4 := (Finset.mem_filter.mp hu).2
            rw [hout' u] at h4; split_ifs at h4 with huv
            · subst huv; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h4⟩)
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
        exact hno3 (hasKDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg4' hexc'))
      have hH_deg : ∀ v : Fin n, v ∉ L → outDeg D v = 5 := fun v hv => by
        have h4 := hdeg4 v; have h5 := hout_le5 v
        have hne4 : outDeg D v ≠ 4 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        omega
      -- Helper: apply `ih_n` on `{v : Fin n // v ≠ x}`.
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 4 ≤ outDeg D' u) →
          (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 4).card ≤ 4 →
          HasKDisjointDirCycles D' 3 := by
        intro x D' hdeg' hexc'
        have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
          have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
            simpa [Fintype.card_subtype_compl] using
              (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
          rw [Fintype.card_fin] at h1; omega
        let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} := (Fintype.equivFinOfCardEq hcard').symm
        let D'' := D'.comap e
        have hout_eq : ∀ i, outDeg D'' i = outDeg D' (e i) := fun i => by
          refine Finset.card_bij (fun j _ => e j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => e.injective h) fun w hw => ?_
          refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
          simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
        have hdeg'' : ∀ i, 4 ≤ outDeg D'' i := fun i => by rw [hout_eq i]; exact hdeg' (e i)
        have hexc'' : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 4).card ≤ 4 := by
          have hbij : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 4).card =
              (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 4).card := by
            refine Finset.card_bij (fun i _ => e i)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun u hu => ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hu).2⟩,
                e.apply_symm_apply u⟩)
          rw [hbij]; exact hexc'
        exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
          (ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg'' hexc'')
      -- Step 3: Every non-digon arc `x → y` has a common predecessor via `contractArcOutPruned`.
      have hdom_nondigon : ∀ x y : Fin n, D.adj x y → ¬ D.adj y x → ∃ p : Fin n, D.adj p x ∧ D.adj p y := by
        intro x y hxy hnyx
        by_contra hno_u; push Not at hno_u
        have hout_ge : ∀ a : {v : Fin n // v ≠ x},
            outDeg D a.1 ≤ outDeg (contractArcOutPruned D x y) a := by
          intro a
          by_cases hay : a.1 = y
          · refine Finset.card_le_card_of_injOn (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
            · intro w hw
              have hyw : D.adj y w := hay ▸ (Finset.mem_filter.mp hw).2
              have hwx : w ≠ x := fun h => hnyx (h ▸ hyw)
              have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
              simp only [hwx, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
              simp only [hay, ↓reduceIte]; exact hyw
            · intro w₁ hw₁ w₂ hw₂ heq
              have hw₁x : w₁ ≠ x := fun h => hnyx (h ▸ hay ▸ (Finset.mem_filter.mp hw₁).2)
              have hw₂x : w₂ ≠ x := fun h => hnyx (h ▸ hay ▸ (Finset.mem_filter.mp hw₂).2)
              simp only [hw₁x, hw₂x, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
          · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
            let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
            refine Finset.card_le_card_of_injOn (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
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
              · simp only [h1, h2, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
        have hdeg_c : ∀ a, 4 ≤ outDeg (contractArcOutPruned D x y) a := fun a => (hdeg4 a.1).trans (hout_ge a)
        have hexc_c : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
            outDeg (contractArcOutPruned D x y) a = 4).card ≤ 4 := by
          have hle : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
              outDeg (contractArcOutPruned D x y) a = 4).card ≤ L.card := by
            refine Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
              (fun _ _ _ _ h => Subtype.ext h)
            have h4 := (Finset.mem_filter.mp ha).2; have hge := hout_ge a; have h4a := hdeg4 a.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          exact hle.trans hexc
        exact hno3 (hasDisjointDirCycles_of_contractArcOutPruned hxy
          (hrec_sub x (contractArcOutPruned D x y) hdeg_c hexc_c))
      -- Step 4: Digon hitter bound — every digon `{a, b}` has `≥ 3` outside lows hitting both ends!
      have hdigon_hitters : ∀ a b : Fin n, D.adj a b → D.adj b a →
          3 ≤ ((L \ {a, b}).filter fun w => D.adj w a ∧ D.adj w b).card := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        let S : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hScard : S.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        have : Nonempty {v : Fin n // v ∈ S} := by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨v, hv⟩⟩
        have hsplit : ∀ u : {v : Fin n // v ∈ S},
            outDeg D u.1 = outDeg (D.induce S) u + (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card := fun u => by
          rw [outDeg_induce_eq_filter_card]
          have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
          rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
          congr 1; ext w
          simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, S,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := fun u => by
          have hs := hsplit u
          have hle2 : (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card ≤ 2 :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hab_ne])
          have := hdeg4 u.1; omega
        have hge3 : 3 ≤ (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card := by
          by_contra hlt
          have hS2 := hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions (D.induce S) hdegS (by omega)
          obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
          exact hno3 (hasDisjointDirCycles_three_of_triple (isDirCycle_digon hab hba) (hC₂_cyc 0) (hC₂_cyc 1)
            (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [hv1]))
            (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [hv1]))
            (hC₂_disj 0 1 (by decide)))
        refine hge3.trans (Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h))
        intro u hu
        have hu2 := (Finset.mem_filter.mp hu).2
        have hs := hsplit u
        have hle2 : (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card ≤ 2 :=
          (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hab_ne])
        have h4 := hdeg4 u.1
        have huL : u.1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have h2eq : (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card = 2 := by omega
        have heq_ab : ({a, b} : Finset (Fin n)).filter (fun x => D.adj u.1 x) = {a, b} :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_pair hab_ne, h2eq])
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huL, (Finset.mem_sdiff.mp u.2).2⟩,
          (Finset.mem_filter.mp (heq_ab.symm ▸ Finset.mem_insert_self a {b})).2,
          (Finset.mem_filter.mp (heq_ab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2⟩
      -- Immediate consequences: `IsArcDominated D`, and NO digon has two low ends!
      have hdom : IsArcDominated D := by
        intro x y hxy
        by_cases hyx : D.adj y x
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hdigon_hitters x y hxy hyx))
          exact ⟨w, (Finset.mem_filter.mp hw).2⟩
        · exact hdom_nondigon x y hxy hyx
      have hno_low_digon : ∀ a b : Fin n, D.adj a b → D.adj b a → ¬ (a ∈ L ∧ b ∈ L) := by
        intro a b hab hba ⟨haL, hbL⟩
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        have hge3 := hdigon_hitters a b hab hba
        have hle := Finset.card_filter_le (L \ {a, b}) (fun w => D.adj w a ∧ D.adj w b)
        have hsub : ({a, b} : Finset (Fin n)) ⊆ L := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact haL; exact hbL
        rw [Finset.card_sdiff_of_subset hsub, hL_card, Finset.card_pair hab_ne] at hle
        omega
      -- Step 5: No two vertex-disjoint digons exist (Astra #137 §3).
      have hno_disj_digons : ∀ a b c d : Fin n, D.adj a b → D.adj b a → D.adj c d → D.adj d c →
          ¬ Disjoint ({a, b} : Finset (Fin n)) {c, d} := by
        intro a b c d hab hba hcd hdc hdisj
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        have hcd_ne : c ≠ d := fun h => D.loopless c (h ▸ hcd)
        let P : Finset (Fin n) := {a, b} ∪ {c, d}
        have hPcard : P.card = 4 := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hab_ne, Finset.card_pair hcd_ne]
        let H1 := (L \ {a, b}).filter fun w => D.adj w a ∧ D.adj w b
        let H2 := (L \ {c, d}).filter fun w => D.adj w c ∧ D.adj w d
        have hH1_ge3 : 3 ≤ H1.card := hdigon_hitters a b hab hba
        have hH2_ge3 : 3 ≤ H2.card := hdigon_hitters c d hcd hdc
        have hPL_le2 : (L ∩ P).card ≤ 2 := by
          have h1 : (L ∩ {a, b}).card ≤ 1 := by
            by_contra hgt
            have heq : L ∩ {a, b} = {a, b} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair hab_ne]; omega)
            exact hno_low_digon a b hab hba
              ⟨(Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self _ _)).1,
               (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1⟩
          have h2 : (L ∩ {c, d}).card ≤ 1 := by
            by_contra hgt
            have heq : L ∩ {c, d} = {c, d} :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair hcd_ne]; omega)
            exact hno_low_digon c d hcd hdc
              ⟨(Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_self _ _)).1,
               (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1⟩
          have hu : L ∩ P = (L ∩ {a, b}) ∪ (L ∩ {c, d}) := Finset.inter_union_distrib_left _ _ _
          rw [hu]; exact (Finset.card_union_le _ _).trans (by omega)
        -- Every vertex in `H1 ∩ H2` lies in `L \ P` and hits all four vertices of `P`!
        -- Count `|(H1 \ P) ∩ (H2 \ P)|`: note `|H1 ∩ P| ≤ |L ∩ {c, d}|` and `|H2 ∩ P| ≤ |L ∩ {a, b}|`.
        have hH1_out : 3 - (L ∩ {c, d}).card ≤ (H1 \ P).card := by
          have hsub : H1 ∩ P ⊆ L ∩ {c, d} := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxH1, hxP⟩
            rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hxH1).1 with ⟨hxL, hx_notab⟩
            rcases Finset.mem_union.mp hxP with hab' | hcd'
            · exact (hx_notab hab').elim
            · exact Finset.mem_inter.mpr ⟨hxL, hcd'⟩
          have hle := Finset.card_le_card hsub
          have hpart := Finset.card_sdiff_add_card_inter H1 P
          omega
        have hH2_out : 3 - (L ∩ {a, b}).card ≤ (H2 \ P).card := by
          have hsub : H2 ∩ P ⊆ L ∩ {a, b} := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxH2, hxP⟩
            rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hxH2).1 with ⟨hxL, hx_notcd⟩
            rcases Finset.mem_union.mp hxP with hab' | hcd'
            · exact Finset.mem_inter.mpr ⟨hxL, hab'⟩
            · exact (hx_notcd hcd').elim
          have hle := Finset.card_le_card hsub
          have hpart := Finset.card_sdiff_add_card_inter H2 P
          omega
        have hLP_eq : (L ∩ P).card = (L ∩ {a, b}).card + (L ∩ {c, d}).card := by
          have hdisj_int : Disjoint (L ∩ {a, b}) (L ∩ {c, d}) :=
            Finset.disjoint_left.mpr fun x h1 h2 =>
              Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
          rw [show L ∩ P = (L ∩ {a, b}) ∪ (L ∩ {c, d}) from Finset.inter_union_distrib_left _ _ _,
            Finset.card_union_of_disjoint hdisj_int]
        have hL_sdiff_P : (L \ P).card = 4 - (L ∩ P).card := by
          have hpart := Finset.card_sdiff_add_card_inter L P
          omega
        have hboth_ge2 : 2 ≤ ((H1 \ P) ∩ (H2 \ P)).card := by
          have hu_sub : (H1 \ P) ∪ (H2 \ P) ⊆ L \ P := by
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1).1,
                (Finset.mem_sdiff.mp h1).2⟩
            · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).1,
                (Finset.mem_sdiff.mp h2).2⟩
          have hu_le := Finset.card_le_card hu_sub
          have hinc_ex := Finset.card_union_add_card_inter (H1 \ P) (H2 \ P)
          omega
        obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq hboth_ge2
        obtain ⟨s, t, hst, hS2eq⟩ := Finset.card_eq_two.mp hS2card
        have hs_mem := hS2sub (hS2eq.symm ▸ Finset.mem_insert_self s {t})
        have ht_mem := hS2sub (hS2eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t))
        have hout_eq_P : ∀ u, u ∈ (H1 \ P) ∩ (H2 \ P) → u ∈ L ∧ u ∉ P ∧ outNeighbors D u = P := by
          intro u hu
          rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
          have huL := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu1).1).1).1
          have hu_notP := (Finset.mem_sdiff.mp hu1).2
          have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu2).1).2
          have hP_sub : P ⊆ outNeighbors D u := by
            intro x hx; simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with (rfl | rfl) | (rfl | rfl)
            · exact mem_outNeighbors_iff.mpr h1.1
            · exact mem_outNeighbors_iff.mpr h1.2
            · exact mem_outNeighbors_iff.mpr h2.1
            · exact mem_outNeighbors_iff.mpr h2.2
          have hu4 : outDeg D u = 4 := (Finset.mem_filter.mp huL).2
          exact ⟨huL, hu_notP, (Finset.eq_of_subset_of_card_le hP_sub (by rw [card_outNeighbors, hu4, hPcard])).symm⟩
        obtain ⟨hsL, hs_notP, hs_out⟩ := hout_eq_P s hs_mem
        obtain ⟨htL, ht_notP, ht_out⟩ := hout_eq_P t ht_mem
        -- `inNeighbors D s` contains a directed cycle `cs`, which MUST meet `P` at some `p`.
        obtain ⟨cs, hcs_ind, hcs_in⟩ :=
          arcDominated_inNeighbors_has_induced_dirCycle hdom
            (exists_inNbr_of_arcDominated hdom (fun v => by have := hdeg4 v; omega) s)
        have hcs_meets_P : ∃ p ∈ cs, p ∈ P := by
          by_contra hnoP; push Not at hnoP
          refine hno3 (hasDisjointDirCycles_three_of_triple
            (isDirCycle_digon hab hba) (isDirCycle_digon hcd hdc) hcs_ind.1 ?_ ?_ ?_)
          · intro v hv1 hv2
            exact Finset.disjoint_left.mp hdisj (by simpa using hv1) (by simpa using hv2)
          · intro v hv1 hv3
            exact hnoP v hv3 (Finset.mem_union_left _ (by simp at hv1; simp [hv1]))
          · intro v hv2 hv3
            exact hnoP v hv3 (Finset.mem_union_right _ (by simp at hv2; simp [hv2]))
        obtain ⟨p, hp_cs, hp_P⟩ := hcs_meets_P
        have hps : D.adj p s := hcs_in p hp_cs
        have hsp : D.adj s p := mem_outNeighbors_iff.mp (hs_out.symm ▸ hp_P)
        have hdig_ps := hdigon_hitters p s hps hsp
        -- Neither `s` nor `t` can belong to `(L \ {p, s}).filter (hits p and s)`: `t`'s exits are `P`, missing `s`!
        have ht_not_s : ¬ D.adj t s := fun hts => ht_notP (by
          have : s ∈ outNeighbors D t := mem_outNeighbors_iff.mpr hts
          rw [ht_out] at this; exact False.elim (hs_notP this))
        have hsub_ps : ((L \ {p, s}).filter fun w => D.adj w p ∧ D.adj w s) ⊆ L \ {s, t} := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, _, hws⟩
          rcases Finset.mem_sdiff.mp hwS with ⟨hwL, hw_notps⟩
          refine Finset.mem_sdiff.mpr ⟨hwL, fun hst_mem => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hst_mem
          rcases hst_mem with rfl | rfl
          · exact hw_notps (by simp)
          · exact ht_not_s hws
        have hsub_st : ({s, t} : Finset (Fin n)) ⊆ L := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hsL; exact htL
        have hle := Finset.card_le_card hsub_ps
        rw [Finset.card_sdiff_of_subset hsub_st, hL_card, Finset.card_pair hst] at hle
        omega
      -- Step 6: `IsOriented D` (pick a digon with a low end if any exists, delete it, apply Section 2!).
      have hori : IsOriented D := by
        by_contra hnot_ori
        unfold IsOriented at hnot_ori
        push Not at hnot_ori
        -- Choose a digon `(a, b)` with `a ∈ L` if ANY digon has a low end.
        have hex_dig : ∃ a b : Fin n, D.adj a b ∧ D.adj b a ∧
            ((∃ x y : Fin n, D.adj x y ∧ D.adj y x ∧ x ∈ L) → a ∈ L) := by
          by_cases hlow : ∃ x y : Fin n, D.adj x y ∧ D.adj y x ∧ x ∈ L
          · obtain ⟨x, y, hxy, hyx, hxL⟩ := hlow
            exact ⟨x, y, hxy, hyx, fun _ => hxL⟩
          · obtain ⟨x, y, hxy, hyx⟩ := hnot_ori
            exact ⟨x, y, hxy, hyx, fun h => (hlow h).elim⟩
        obtain ⟨a, b, hab, hba, hpref⟩ := hex_dig
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        let S : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hScard : S.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        have : Nonempty {v : Fin n // v ∈ S} := by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨v, hv⟩⟩
        have horiS : IsOriented (D.induce S) := fun u w huw hwu =>
          hno_disj_digons a b u.1 w.1 hab hba huw hwu (by
            rw [Finset.disjoint_right]; intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (Finset.mem_sdiff.mp u.2).2
            · exact (Finset.mem_sdiff.mp w.2).2)
        have hsplit : ∀ u : {v : Fin n // v ∈ S},
            outDeg D u.1 = outDeg (D.induce S) u + (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card := fun u => by
          rw [outDeg_induce_eq_filter_card]
          have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
          rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
          congr 1; ext w
          simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, S,
            Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := fun u => by
          have hs := hsplit u
          have hle2 : (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card ≤ 2 :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hab_ne])
          have := hdeg4 u.1; omega
        have hincS : InCycleAtDeg (D.induce S) 2 := by
          intro u hu2
          have hs := hsplit u
          have hle2 : (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card ≤ 2 :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hab_ne])
          have h4 := hdeg4 u.1
          have huL : u.1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          have h2eq : (({a, b} : Finset (Fin n)).filter fun x => D.adj u.1 x).card = 2 := by omega
          have heq_ab : ({a, b} : Finset (Fin n)).filter (fun x => D.adj u.1 x) = {a, b} :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_pair hab_ne, h2eq])
          have hua : D.adj u.1 a := (Finset.mem_filter.mp (heq_ab.symm ▸ Finset.mem_insert_self a {b})).2
          have hub : D.adj u.1 b :=
            (Finset.mem_filter.mp (heq_ab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
          have hno_au : ¬ D.adj a u.1 := fun hau => by
            have haL : a ∈ L := hpref ⟨u.1, a, hua, hau, huL⟩
            exact hno_low_digon a u.1 hau hua ⟨haL, huL⟩
          have hno_bu : ¬ D.adj b u.1 := fun hbu => by
            have haL : a ∈ L := hpref ⟨u.1, b, hub, hbu, huL⟩
            have hbu_hit := hdigon_hitters b u.1 hbu hub
            have hbu_ne : b ≠ u.1 := fun h => D.loopless b (h ▸ hbu)
            have hb_notL : b ∉ L := fun hbL => hno_low_digon a b hab hba ⟨haL, hbL⟩
            have hL_sdiff_bu : L \ {b, u.1} = L.erase u.1 := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_erase, not_or]
              exact ⟨fun ⟨hxL, _, hxu⟩ => ⟨hxu, hxL⟩, fun ⟨hxu, hxL⟩ => ⟨hxL, fun h => hb_notL (h ▸ hxL), hxu⟩⟩
            have heq_all : ((L \ {b, u.1}).filter fun w => D.adj w b ∧ D.adj w u.1) = L.erase u.1 := by
              rw [hL_sdiff_bu] at hbu_hit ⊢
              exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (by rw [Finset.card_erase_of_mem huL, hL_card]; omega)
            have ha_ne_u : a ≠ u.1 := fun h => (Finset.mem_sdiff.mp u.2).2 (by simp [h])
            have ha_in : a ∈ (L \ {b, u.1}).filter fun w => D.adj w b ∧ D.adj w u.1 := by
              rw [heq_all]; exact Finset.mem_erase.mpr ⟨ha_ne_u, haL⟩
            exact hno_au (Finset.mem_filter.mp ha_in).2.2
          obtain ⟨cy, hcy_ind, hcy_in⟩ :=
            arcDominated_inNeighbors_has_induced_dirCycle hdom
              (exists_inNbr_of_arcDominated hdom (fun v => by have := hdeg4 v; omega) u.1)
          have hcy_inS : ∀ v ∈ cy, v ∈ S := fun v hv => by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvab => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvab
            rcases hvab with rfl | rfl
            · exact hno_au (hcy_in v hv)
            · exact hno_bu (hcy_in v hv)
          obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := S) hcy_ind.1 hcy_inS
          refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun v hv => ?_⟩
          exact hcy_in v.1 (hmap ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
        have hS2 := two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce S) horiS hdegS hincS
        obtain ⟨C₂, hC₂_cyc, hC₂_inS, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hS2
        exact hno3 (hasDisjointDirCycles_three_of_triple (isDirCycle_digon hab hba) (hC₂_cyc 0) (hC₂_cyc 1)
          (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 0 v hv2)).2 (by simp at hv1; simp [hv1]))
          (fun v hv1 hv2 => (Finset.mem_sdiff.mp (hC₂_inS 1 v hv2)).2 (by simp at hv1; simp [hv1]))
          (hC₂_disj 0 1 (by decide)))
      -- Step 7: All `MinCEK3Four` hypotheses hold — invoke `not_minCEK3Four`!
      exact not_minCEK3Four ⟨hn, hL_card, fun v hv => (Finset.mem_filter.mp hv).2, hH_deg, hori, hdom, hno3⟩

/-- **Exact Sharp Four-Exception Bermond–Thomassen `k = 3` Theorem (Unconditional, General Loopless Digraphs):**
Every finite nonempty simple loopless digraph `D` (digons allowed) with minimum out-degree at least
`4` and at most `4` vertices of out-degree `4` contains `3` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_k3_four_exceptions
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg4 : ∀ v : V, 4 ≤ outDeg D v)
    (hexc : (Finset.univ.filter fun v : V => outDeg D v = 4).card ≤ 4) :
    HasKDisjointDirCycles D 3 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hout_eq : ∀ i, outDeg D' i = outDeg D (e i) := fun i => by
    refine Finset.card_bij (fun j _ => e j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective h) fun w hw => ?_
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2
  have hdeg' : ∀ i, 4 ≤ outDeg D' i := fun i => by rw [hout_eq i]; exact hdeg4 (e i)
  have hexc' : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 4).card ≤ 4 := by
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 4).card =
        (Finset.univ.filter fun v : V => outDeg D v = 4).card := by
      refine Finset.card_bij (fun i _ => e i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun v hv => ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2⟩,
          e.apply_symm_apply v⟩)
    rw [hbij]; exact hexc
  exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
    (bermond_thomassen_k3_four_exceptions_fin
      (Fintype.card V) Fintype.card_pos (arcFinset D').card D' rfl hdeg' hexc')

end FourExceptionMain

/-! ## Section 4: Exact Sharpness at `e = 5` (Both General & Oriented — `e_gen = e_ori = 4`) -/

section ExactSharpness

/-- **General Sharpness at `e = 5` (`K_5^↔`):**
The complete bidirected `5`-vertex digraph has `δ⁺ = 4`, exactly `5` vertices of out-degree `4`,
no `3` vertex-disjoint directed cycles, and `vcycNum = 2`. -/
theorem bidir_K5_five_exceptions_no_three :
    (∀ v : Fin 5, 4 ≤ outDeg completeBidirFive v) ∧
    (Finset.univ.filter fun v : Fin 5 => outDeg completeBidirFive v = 4).card = 5 ∧
    ¬ HasKDisjointDirCycles completeBidirFive 3 ∧
    vcycNum completeBidirFive = 2 := by
  refine ⟨fun v => (completeBidirFive_outDeg v).ge, ?_,
    completeBidirFive_not_three, completeBidir_five_vcyc_two.2⟩
  have heq : (Finset.univ.filter fun v : Fin 5 => outDeg completeBidirFive v = 4) = Finset.univ := by
    ext v; simp [completeBidirFive_outDeg v]
  rw [heq, Finset.card_univ, Fintype.card_fin]

/-- Explicit 30-vertex oriented sharpness witness at `e = 5` (Astra #137 §5):
`0..4` are the `5` base vertices; each base `i < 5` owns a private 5-vertex chain block
`5 + 5 * i, ..., 9 + 5 * i`, sends to its own block (`outDeg = 5`), and each block point sends
to the `4` bases other than `i` plus its forward chain successor (if not the last block point). -/
def sharpOriented30 : Digraph (Fin 30) where
  adj u v :=
    (u.val < 5 ∧ 5 + 5 * u.val ≤ v.val ∧ v.val < 10 + 5 * u.val) ∨
    (5 ≤ u.val ∧
      ((v.val < 5 ∧ v.val ≠ (u.val - 5) / 5) ∨
       ((u.val - 5) % 5 < 4 ∧ v.val = u.val + 1)))
  loopless u h := by rcases h with ⟨h1, h2, _⟩ | ⟨h1, ⟨h2, _⟩ | ⟨_, h3⟩⟩ <;> omega

lemma sharpOriented30_isOriented : IsOriented sharpOriented30 := by
  intro u v huv hvu
  rcases huv with ⟨hu5, hv1, hv2⟩ | ⟨hu5, ⟨hv5, hvne⟩ | ⟨hmod, hv1⟩⟩ <;>
  rcases hvu with ⟨hv5', hu1, hu2⟩ | ⟨hv5', ⟨hu5', hune⟩ | ⟨hmod', hu1⟩⟩ <;>
  omega

private lemma sharpOriented30_bases_card :
    (Finset.univ.filter fun v : Fin 30 => v.val < 5).card = 5 := by
  have hbij : (Finset.univ.filter fun v : Fin 30 => v.val < 5).card = Fintype.card (Fin 5) := by
    refine Finset.card_bij (fun v hv => (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin 5))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h))
      (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
  rw [hbij, Fintype.card_fin]

lemma sharpOriented30_outDeg (u : Fin 30) :
    outDeg sharpOriented30 u = if 5 ≤ u.val ∧ (u.val - 5) % 5 = 4 then 4 else 5 := by
  unfold outDeg
  by_cases hu5 : u.val < 5
  · have hcond : ¬ (5 ≤ u.val ∧ (u.val - 5) % 5 = 4) := fun h => by omega
    simp only [hcond, ↓reduceIte]
    have hbij : (Finset.univ.filter fun v : Fin 30 => sharpOriented30.adj u v).card = Fintype.card (Fin 5) := by
      refine Finset.card_bij
        (fun v hv => (⟨v.val - (5 + 5 * u.val), by
          have hadj := (Finset.mem_filter.mp hv).2
          rcases hadj with ⟨_, h1, h2⟩ | ⟨h1, _⟩ <;> omega⟩ : Fin 5))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hval : a.val - (5 + 5 * u.val) = b.val - (5 + 5 * u.val) := congrArg Fin.val heq
          apply Fin.ext
          rcases ha' with ⟨_, h1a, h2a⟩ | ⟨h1a, _⟩ <;> rcases hb' with ⟨_, h1b, h2b⟩ | ⟨h1b, _⟩ <;> omega)
        (fun k _ => ⟨⟨5 + 5 * u.val + k.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hu5, by dsimp only; omega, by dsimp only; omega⟩⟩,
          Fin.ext (by simp)⟩)
    rw [hbij, Fintype.card_fin]
  · let B : Finset (Fin 30) := Finset.univ.filter fun v : Fin 30 => v.val < 5
    let own : Fin 30 := ⟨(u.val - 5) / 5, by omega⟩
    have hown_mem : own ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [own]; omega⟩
    have hBerase : (B.erase own).card = 4 := by
      rw [Finset.card_erase_of_mem hown_mem, sharpOriented30_bases_card]
    by_cases hlast : (u.val - 5) % 5 = 4
    · have hcond : 5 ≤ u.val ∧ (u.val - 5) % 5 = 4 := ⟨by omega, hlast⟩
      simp only [hcond, and_self, ↓reduceIte]
      have heq : (Finset.univ.filter fun v : Fin 30 => sharpOriented30.adj u v) = B.erase own := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, B, own]
        constructor
        · rintro (⟨h1, _, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, _⟩⟩)
          · omega
          · exact ⟨fun h => h2 (congrArg Fin.val h), h1⟩
          · omega
        · rintro ⟨hne, hv5⟩
          exact Or.inr ⟨by omega, Or.inl ⟨hv5, fun h => hne (Fin.ext h)⟩⟩
      rw [heq, hBerase]
    · have hcond : ¬ (5 ≤ u.val ∧ (u.val - 5) % 5 = 4) := fun h => hlast h.2
      simp only [hcond, ↓reduceIte]
      let nxt : Fin 30 := ⟨u.val + 1, by omega⟩
      have hnxt_notB : nxt ∉ B.erase own := fun h => by
        have hv5 := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
        simp [nxt] at hv5; omega
      have heq : (Finset.univ.filter fun v : Fin 30 => sharpOriented30.adj u v) = insert nxt (B.erase own) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, B, own, nxt]
        constructor
        · rintro (⟨h1, _, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨_, h2⟩⟩)
          · omega
          · exact Or.inr ⟨fun h => h2 (congrArg Fin.val h), h1⟩
          · exact Or.inl (Fin.ext h2)
        · rintro (rfl | ⟨hne, hv5⟩)
          · exact Or.inr ⟨by omega, Or.inr ⟨by omega, rfl⟩⟩
          · exact Or.inr ⟨by omega, Or.inl ⟨hv5, fun h => hne (Fin.ext h)⟩⟩
      rw [heq, Finset.card_insert_of_notMem hnxt_notB, hBerase]

/-- Every simple directed cycle in `sharpOriented30` visits at least `2` distinct base vertices
in `{0, 1, 2, 3, 4}`. -/
private lemma sharpOriented30_cycle_ge_two_bases {c : List (Fin 30)}
    (hc : IsDirCycle sharpOriented30 c) :
    2 ≤ (c.toFinset.filter fun v : Fin 30 => v.val < 5).card := by
  -- First show `c` cannot stay entirely inside `{v | 5 ≤ v.val}` (where every arc strictly increases `v.val`).
  have hex_base : ∃ u ∈ c, u.val < 5 := by
    by_contra hno; push Not at hno
    have hstep_inc : ∀ l : List (Fin 30), IsDirWalk sharpOriented30 l →
        (∀ x ∈ l, 5 ≤ x.val) → ∀ (hne : l ≠ []),
        (l.head hne).val ≤ (l.getLast hne).val := by
      intro l; induction l with
      | nil => intro _ _ hne; exact (hne rfl).elim
      | cons a rest ih =>
        cases rest with
        | nil => intro _ _ _; exact le_rfl
        | cons b r =>
          intro hw hall _
          have hab : sharpOriented30.adj a b := hw.1
          have ha5 := hall a List.mem_cons_self
          have hb5 := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hba : b.val = a.val + 1 := by
            rcases hab with ⟨h1, _, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, h3⟩⟩ <;> omega
          have hih := ih hw.2 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (List.cons_ne_nil b r)
          simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r)] at hih ⊢
          omega
    rcases hc with ⟨hne, _, hw, hcl⟩
    have hle := hstep_inc c hw hno hne
    have hlast5 := hno (c.getLast hne) (List.getLast_mem hne)
    have hhead5 := hno (c.head hne) (List.head_mem hne)
    rcases hcl with ⟨h1, _, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, h3⟩⟩ <;> omega
  obtain ⟨u, hu_c, hu5⟩ := hex_base
  obtain ⟨r, hrot, _, hmem⟩ := dicycle_rotate hc hu_c
  -- Rotate `c` to start at base `u`: walk through `u`'s block until exiting to a distinct base `w ≠ u`!
  have hwalk_exit : ∀ (l : List (Fin 30)) (a : Fin 30),
      IsDirWalk sharpOriented30 (a :: l) →
      sharpOriented30.adj ((a :: l).getLast (List.cons_ne_nil _ _)) u →
      5 + 5 * u.val ≤ a.val → a.val < 10 + 5 * u.val →
      ∃ w ∈ a :: l, w.val < 5 ∧ w ≠ u := by
    intro l; induction l with
    | nil =>
      intro a _ hcl ha1 ha2
      simp only [List.getLast_singleton] at hcl
      have hau : u.val ≠ (a.val - 5) / 5 := by
        rcases hcl with ⟨h1, _, _⟩ | ⟨_, ⟨_, hne⟩ | ⟨_, h3⟩⟩ <;> omega
      omega
    | cons b rest ih =>
      intro a hw hcl ha1 ha2
      have hab : sharpOriented30.adj a b := hw.1
      have ha_owner : (a.val - 5) / 5 = u.val := by omega
      rcases hab with ⟨h1, _, _⟩ | ⟨_, ⟨hb5, hbne⟩ | ⟨hmod, hb1⟩⟩
      · omega
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hb5, fun h => hbne (by rw [h, ha_owner])⟩
      · obtain ⟨w, hw_mem, hw5, hwu⟩ := ih b hw.2
          (by simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hcl) (by omega) (by omega)
        exact ⟨w, List.mem_cons_of_mem _ hw_mem, hw5, hwu⟩
  rcases hrot with ⟨_, _, hw, hcl⟩
  cases r with
  | nil =>
    simp only [List.getLast_singleton, List.head_cons] at hcl
    exact (sharpOriented30.loopless u hcl).elim
  | cons a rest =>
    have hua : sharpOriented30.adj u a := hw.1
    have ha_blk : 5 + 5 * u.val ≤ a.val ∧ a.val < 10 + 5 * u.val := by
      rcases hua with ⟨_, h1, h2⟩ | ⟨h1, _⟩ <;> omega
    have hcl' : sharpOriented30.adj ((a :: rest).getLast (List.cons_ne_nil _ _)) u := by
      simpa [List.getLast_cons (List.cons_ne_nil a rest), List.head_cons] using hcl
    obtain ⟨w, hw_ar, hw5, hwu⟩ := hwalk_exit rest a hw.2 hcl' ha_blk.1 ha_blk.2
    have hw_c : w ∈ c := (hmem w).mp (List.mem_cons_of_mem u hw_ar)
    have hsub : ({u, w} : Finset (Fin 30)) ⊆ c.toFinset.filter fun v : Fin 30 => v.val < 5 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu_c, hu5⟩
      · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw_c, hw5⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_pair hwu.symm] at hle

/-- **Oriented Sharpness at `e = 5` (`sharpOriented30`):**
Explicit `30`-vertex **oriented** digraph with minimum out-degree `4`, exactly `5` vertices of
out-degree `4`, no `3` pairwise vertex-disjoint directed cycles, and exact `vcycNum = 2`,
proving the exact sharp threshold `e_gen = e_ori = 4`. -/
theorem oriented_30_five_exceptions_no_three :
    IsOriented sharpOriented30 ∧
    (∀ v : Fin 30, 4 ≤ outDeg sharpOriented30 v) ∧
    (Finset.univ.filter fun v : Fin 30 => outDeg sharpOriented30 v = 4).card = 5 ∧
    ¬ HasKDisjointDirCycles sharpOriented30 3 ∧
    vcycNum sharpOriented30 = 2 := by
  have hdeg4 : ∀ v : Fin 30, 4 ≤ outDeg sharpOriented30 v := fun v => by
    rw [sharpOriented30_outDeg v]; split_ifs <;> omega
  have hfive : (Finset.univ.filter fun v : Fin 30 => outDeg sharpOriented30 v = 4).card = 5 := by
    have heq : (Finset.univ.filter fun v : Fin 30 => outDeg sharpOriented30 v = 4) =
        ({⟨9, by omega⟩, ⟨14, by omega⟩, ⟨19, by omega⟩, ⟨24, by omega⟩, ⟨29, by omega⟩} : Finset (Fin 30)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sharpOriented30_outDeg v,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases v <;> decide
    rw [heq]
    repeat rw [Finset.card_insert_of_notMem (by simp)]
    simp
  have hno3 : ¬ HasKDisjointDirCycles sharpOriented30 3 := by
    rintro ⟨C, hC, hdisj⟩
    let B : Fin 3 → Finset (Fin 30) := fun i => (C i).toFinset.filter fun v => v.val < 5
    have hpw : Pairwise (fun i j : Fin 3 => Disjoint (B i) (B j)) := fun i j hij => by
      dsimp only; rw [Finset.disjoint_left]; intro v h1 h2
      exact hdisj i j hij v (List.mem_toFinset.mp (Finset.mem_filter.mp h1).1)
        (List.mem_toFinset.mp (Finset.mem_filter.mp h2).1)
    have hsub : Finset.univ.biUnion B ⊆ Finset.univ.filter fun v : Fin 30 => v.val < 5 := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hi).2⟩
    have hbases_card := sharpOriented30_bases_card
    have h6 : 6 ≤ (Finset.univ.biUnion B).card := by
      rw [Finset.card_biUnion (fun i _ j _ hij => hpw hij)]
      calc 6 = ∑ _i : Fin 3, 2 := by decide
        _ ≤ ∑ i : Fin 3, (B i).card := Finset.sum_le_sum fun i _ => sharpOriented30_cycle_ge_two_bases (hC i)
    have hle := Finset.card_le_card hsub
    omega
  have hhas2 : HasKDisjointDirCycles sharpOriented30 2 := by
    have hc1 : IsDirCycle sharpOriented30 [⟨0, by omega⟩, ⟨5, by omega⟩, ⟨1, by omega⟩, ⟨10, by omega⟩] := by
      refine ⟨List.cons_ne_nil _ _, by decide, ⟨?_, ?_, ?_, trivial⟩, ?_⟩ <;>
        unfold sharpOriented30 <;> decide
    have hc2 : IsDirCycle sharpOriented30 [⟨2, by omega⟩, ⟨15, by omega⟩, ⟨3, by omega⟩, ⟨20, by omega⟩] := by
      refine ⟨List.cons_ne_nil _ _, by decide, ⟨?_, ?_, ?_, trivial⟩, ?_⟩ <;>
        unfold sharpOriented30 <;> decide
    refine hasDisjointDirCycles_two_of_pair hc1 hc2 fun v h1 h2 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;> cases h
  exact ⟨sharpOriented30_isOriented, hdeg4, hfive, hno3,
    vcycNum_eq_of_le_of_not_succ hhas2 hno3⟩

end ExactSharpness

/-! ## Section 5: Unconditional `δ⁺ ≥ 7` & `MinCEK4` Payoffs (Astra #137 §6) -/

section MinCEK4Payoffs

/-- **Formula (3) (Induced-Cycle Heavy-Hitter Dichotomy):**
In any finite nonempty simple loopless digraph `D` (digons allowed) with `∀ v, 7 ≤ outDeg D v`
and `¬ HasKDisjointDirCycles D 4`, for every induced directed cycle `A`, EITHER some external
vertex `z ∉ A` sends at least `4` arcs into `A`, OR at least `5` external vertices `z ∉ A` each
send exactly `3` arcs into `A`. -/
theorem induced_cycle_four_hit_or_five_three_hitters
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg7 : ∀ v : V, 7 ≤ outDeg D v) (hno4 : ¬ HasKDisjointDirCycles D 4)
    {A : List V} (hA : IsInducedDirCycle D A) :
    (∃ z : V, z ∉ A ∧ 4 ≤ (A.toFinset.filter fun a => D.adj z a).card) ∨
    5 ≤ (Finset.univ.filter fun z : V => z ∉ A ∧ (A.toFinset.filter fun a => D.adj z a).card = 3).card := by
  let W : Finset V := Finset.univ \ A.toFinset
  have hWne : W.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ v : V, v ∈ A := fun v => by
      have hv : v ∉ W := by rw [hemp]; simp
      have hm := Finset.mem_sdiff.not.mp hv
      simp only [Finset.mem_univ, true_and, not_not, List.mem_toFinset] at hm
      exact hm
    have hlen2 : 2 ≤ A.length := dicycle_length_ge_two hA.1
    let v₀ : V := A[0]'(by omega)
    have hsub : outNeighbors D v₀ ⊆ {A[1 % A.length]'(Nat.mod_lt _ (by omega))} := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hall w)
      have hj_eq := hA.2 0 j (by omega) hj (mem_outNeighbors_iff.mp hw)
      simp only [Finset.mem_singleton]; congr 1
    have hle := Finset.card_le_card hsub
    rw [card_outNeighbors, Finset.card_singleton] at hle
    have := hdeg7 v₀; omega
  have : Nonempty {v : V // v ∈ W} := by obtain ⟨x, hx⟩ := hWne; exact ⟨⟨x, hx⟩⟩
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno4hit, hlt5⟩
  have hsplit : ∀ u : {v : V // v ∈ W},
      outDeg D u.1 = outDeg (D.induce W) u + (A.toFinset.filter fun a => D.adj u.1 a).card := fun u => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj : Disjoint (W.filter fun w => D.adj u.1 w) (A.toFinset.filter fun a => D.adj u.1 a) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, W,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdeg4W : ∀ u : {v : V // v ∈ W}, 4 ≤ outDeg (D.induce W) u := fun u => by
    have hu_notA : u.1 ∉ A := fun hm => (Finset.mem_sdiff.mp u.2).2 (List.mem_toFinset.mpr hm)
    have hlt4 := hno4hit u.1 hu_notA
    have hs := hsplit u; have h7 := hdeg7 u.1; omega
  have hexcW : (Finset.univ.filter fun u : {v : V // v ∈ W} => outDeg (D.induce W) u = 4).card ≤ 4 := by
    have hle : (Finset.univ.filter fun u : {v : V // v ∈ W} => outDeg (D.induce W) u = 4).card ≤
        (Finset.univ.filter fun z : V => z ∉ A ∧ (A.toFinset.filter fun a => D.adj z a).card = 3).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro u hu
      have hu_notA : u.1 ∉ A := fun hm => (Finset.mem_sdiff.mp u.2).2 (List.mem_toFinset.mpr hm)
      have hu4 := (Finset.mem_filter.mp hu).2
      have hlt4 := hno4hit u.1 hu_notA
      have hs := hsplit u; have h7 := hdeg7 u.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notA, by omega⟩
    omega
  have hW3 := bermond_thomassen_k3_four_exceptions (D.induce W) hdeg4W hexcW
  obtain ⟨C₃, hC₃_cyc, hC₃_inW, hC₃_disj⟩ := lift_hasDisjointDirCycles_from_induce hW3
  exact hno4 (hasDisjointDirCycles_four_of_quad hA.1 (hC₃_cyc 0) (hC₃_cyc 1) (hC₃_cyc 2)
    (fun v hvA hv0 => (Finset.mem_sdiff.mp (hC₃_inW 0 v hv0)).2 (List.mem_toFinset.mpr hvA))
    (fun v hvA hv1 => (Finset.mem_sdiff.mp (hC₃_inW 1 v hv1)).2 (List.mem_toFinset.mpr hvA))
    (fun v hvA hv2 => (Finset.mem_sdiff.mp (hC₃_inW 2 v hv2)).2 (List.mem_toFinset.mpr hvA))
    (hC₃_disj 0 1 (by decide)) (hC₃_disj 0 2 (by decide)) (hC₃_disj 1 2 (by decide)))

/-- Specialization of Formula (3) to `MinCEK4 N H`. -/
theorem minCEK4_induced_cycle_four_hit_or_five_three_hitters
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {A : List (Fin N)} (hA : IsInducedDirCycle H A) :
    (∃ z : Fin N, z ∉ A ∧ 4 ≤ (A.toFinset.filter fun a => H.adj z a).card) ∨
    5 ≤ (Finset.univ.filter fun z : Fin N => z ∉ A ∧ (A.toFinset.filter fun a => H.adj z a).card = 3).card := by
  have : Nonempty (Fin N) := ⟨⟨0, hCE.n_pos⟩⟩
  exact induced_cycle_four_hit_or_five_three_hitters H
    (fun v => (hCE.out_regular_seven v).ge) hCE.no_four_cycles hA

/-- **Flagship BT `k = 4` Payoff (`|U(T)| ≥ 5`):**
In ANY finite nonempty simple loopless digraph `D` (digons allowed) with `∀ v, 7 ≤ outDeg D v`
and `¬ HasKDisjointDirCycles D 4`, EVERY directed triangle `T = (a, b, c)` has at least `5`
universal predecessors (`5 ≤ (univPreds D {a, b, c}).card`). -/
theorem univPreds_triangle_ge_five_of_minOutDeg_seven_no_four
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg7 : ∀ v : V, 7 ≤ outDeg D v) (hno4 : ¬ HasKDisjointDirCycles D 4)
    {a b c : V} (htri : IsDirTriangle D a b c) :
    5 ≤ (univPreds D {a, b, c}).card := by
  let T : Finset V := {a, b, c}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hV_ge8 : 8 ≤ Fintype.card V := by
    let v₀ : V := Classical.arbitrary V
    have hsub : outNeighbors D v₀ ⊆ Finset.univ.erase v₀ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (mem_outNeighbors_iff.mp hw : D.adj v₀ w)), Finset.mem_univ w⟩
    have hc := Finset.card_le_card hsub
    rw [card_outNeighbors, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
    have := hdeg7 v₀; omega
  let W : Finset V := Finset.univ \ T
  have hWcard : 0 < W.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hTcard]; omega
  have : Nonempty {v : V // v ∈ W} := by obtain ⟨x, hx⟩ := Finset.card_pos.mp hWcard; exact ⟨⟨x, hx⟩⟩
  by_contra hlt5
  have hsplit : ∀ u : {v : V // v ∈ W},
      outDeg D u.1 = outDeg (D.induce W) u + (T.filter fun x => D.adj u.1 x).card := fun u => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj : Disjoint (W.filter fun w => D.adj u.1 w) (T.filter fun x => D.adj u.1 x) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, W,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdeg4W : ∀ u : {v : V // v ∈ W}, 4 ≤ outDeg (D.induce W) u := fun u => by
    have hs := hsplit u
    have hle3 : (T.filter fun x => D.adj u.1 x).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans hTcard.le
    have := hdeg7 u.1; omega
  have hexcW : (Finset.univ.filter fun u : {v : V // v ∈ W} => outDeg (D.induce W) u = 4).card ≤ 4 := by
    have hle : (Finset.univ.filter fun u : {v : V // v ∈ W} => outDeg (D.induce W) u = 4).card ≤
        (univPreds D T).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro u hu
      have hu4 := (Finset.mem_filter.mp hu).2
      have hs := hsplit u; have h7 := hdeg7 u.1
      have hle3 : (T.filter fun x => D.adj u.1 x).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans hTcard.le
      have heqT : T.filter (fun x => D.adj u.1 x) = T :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hTcard]; omega)
      exact mem_univPreds_iff.mpr fun x hx => (Finset.mem_filter.mp (heqT.symm ▸ hx)).2
    have hlt5' : (univPreds D T).card < 5 := Nat.lt_of_not_le hlt5
    omega
  have hW3 := bermond_thomassen_k3_four_exceptions (D.induce W) hdeg4W hexcW
  obtain ⟨C₃, hC₃_cyc, hC₃_inW, hC₃_disj⟩ := lift_hasDisjointDirCycles_from_induce hW3
  exact hno4 (hasDisjointDirCycles_four_of_quad htri.isDirCycle (hC₃_cyc 0) (hC₃_cyc 1) (hC₃_cyc 2)
    (fun v hvT hv0 => (Finset.mem_sdiff.mp (hC₃_inW 0 v hv0)).2 (by simp at hvT; simp [T, hvT]))
    (fun v hvT hv1 => (Finset.mem_sdiff.mp (hC₃_inW 1 v hv1)).2 (by simp at hvT; simp [T, hvT]))
    (fun v hvT hv2 => (Finset.mem_sdiff.mp (hC₃_inW 2 v hv2)).2 (by simp at hvT; simp [T, hvT]))
    (hC₃_disj 0 1 (by decide)) (hC₃_disj 0 2 (by decide)) (hC₃_disj 1 2 (by decide)))

/-- **Flagship `MinCEK4` Triangle Universal-Predecessor Bound (`|U(T)| ≥ 5`):**
Every directed triangle `T = (a, b, c)` in any `MinCEK4 N H` has at least `5` universal
predecessors. -/
theorem minCEK4_univPreds_triangle_ge_five
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {a b c : Fin N} (htri : IsDirTriangle H a b c) :
    5 ≤ (univPreds H {a, b, c}).card := by
  have : Nonempty (Fin N) := ⟨⟨0, hCE.n_pos⟩⟩
  exact univPreds_triangle_ge_five_of_minOutDeg_seven_no_four H
    (fun v => (hCE.out_regular_seven v).ge) hCE.no_four_cycles htri

/-- **Two-Cycle Test (4):**
In any finite oriented arc-dominated digraph `D` with `∀ v, 7 ≤ outDeg D v` and
`¬ HasKDisjointDirCycles D 4`, for any two vertex-disjoint directed cycles `A, B` whose union
`P = A.toFinset ∪ B.toFinset` has nonempty complement, there exists `z ∉ P` such that EITHER
`6 ≤ |O(z) ∩ P|`, OR (`|O(z) ∩ P| = 5` AND `∃ p ∈ P, D.adj p z`). -/
theorem two_cycle_inCycle_test
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg7 : ∀ v : V, 7 ≤ outDeg D v) (hno4 : ¬ HasKDisjointDirCycles D 4)
    {A B : List V} (hA : IsDirCycle D A) (hB : IsDirCycle D B)
    (hAB : ∀ v, v ∈ A → v ∉ B)
    (hWne : (Finset.univ \ (A.toFinset ∪ B.toFinset)).Nonempty) :
    ∃ z : V, z ∉ (A.toFinset ∪ B.toFinset) ∧
      (6 ≤ ((A.toFinset ∪ B.toFinset).filter fun p => D.adj z p).card ∨
       (((A.toFinset ∪ B.toFinset).filter fun p => D.adj z p).card = 5 ∧
        ∃ p ∈ (A.toFinset ∪ B.toFinset), D.adj p z)) := by
  let P : Finset V := A.toFinset ∪ B.toFinset
  let W : Finset V := Finset.univ \ P
  have : Nonempty {v : V // v ∈ W} := by obtain ⟨x, hx⟩ := hWne; exact ⟨⟨x, hx⟩⟩
  by_contra hno
  push Not at hno
  have horiW : IsOriented (D.induce W) := fun u v huv hvu => hori u.1 v.1 huv hvu
  have hsplit : ∀ u : {v : V // v ∈ W},
      outDeg D u.1 = outDeg (D.induce W) u + (P.filter fun p => D.adj u.1 p).card := fun u => by
    rw [outDeg_induce_eq_filter_card]
    have hdisj : Disjoint (W.filter fun w => D.adj u.1 w) (P.filter fun p => D.adj u.1 p) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj, ← card_outNeighbors]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter, mem_outNeighbors_iff, W,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdeg2W : ∀ u : {v : V // v ∈ W}, 2 ≤ outDeg (D.induce W) u := fun u => by
    have hnotP : u.1 ∉ P := (Finset.mem_sdiff.mp u.2).2
    have hlt6 : (P.filter fun p => D.adj u.1 p).card < 6 := (hno u.1 hnotP).1
    have hs := hsplit u; have h7 := hdeg7 u.1; omega
  have hincW : InCycleAtDeg (D.induce W) 2 := by
    intro u hu2
    have hnotP : u.1 ∉ P := (Finset.mem_sdiff.mp u.2).2
    have hlt6 : (P.filter fun p => D.adj u.1 p).card < 6 := (hno u.1 hnotP).1
    have hs := hsplit u; have h7 := hdeg7 u.1
    have h5 : (P.filter fun p => D.adj u.1 p).card = 5 := by omega
    have hno_inP : ∀ p ∈ P, ¬ D.adj p u.1 := (hno u.1 hnotP).2 h5
    obtain ⟨cy, hcy_ind, hcy_in⟩ :=
      arcDominated_inNeighbors_has_induced_dirCycle hdom
        (exists_inNbr_of_arcDominated hdom (fun v => by have := hdeg7 v; omega) u.1)
    have hcy_inW : ∀ v ∈ cy, v ∈ W := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvP => hno_inP v hvP (hcy_in v hv)⟩
    obtain ⟨c', hc', hmap⟩ := restrict_dirCycle_to_induce (S := W) hcy_ind.1 hcy_inW
    refine hasInCycle_iff_exists_dirCycle_in.mpr ⟨c', hc', fun v hv => ?_⟩
    exact hcy_in v.1 (hmap ▸ List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hW2 := two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle (D.induce W) horiW hdeg2W hincW
  obtain ⟨C₂, hC₂_cyc, hC₂_inW, hC₂_disj⟩ := lift_hasDisjointDirCycles_from_induce hW2
  exact hno4 (hasDisjointDirCycles_four_of_quad hA hB (hC₂_cyc 0) (hC₂_cyc 1)
    hAB
    (fun v hvA hv0 => (Finset.mem_sdiff.mp (hC₂_inW 0 v hv0)).2
      (Finset.mem_union_left _ (List.mem_toFinset.mpr hvA)))
    (fun v hvA hv1 => (Finset.mem_sdiff.mp (hC₂_inW 1 v hv1)).2
      (Finset.mem_union_left _ (List.mem_toFinset.mpr hvA)))
    (fun v hvB hv0 => (Finset.mem_sdiff.mp (hC₂_inW 0 v hv0)).2
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hvB)))
    (fun v hvB hv1 => (Finset.mem_sdiff.mp (hC₂_inW 1 v hv1)).2
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hvB)))
    (hC₂_disj 0 1 (by decide)))

/-- Specialization of Two-Cycle Test (4) to `MinCEK4 N H`. -/
theorem minCEK4_two_cycle_inCycle_test
    {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {A B : List (Fin N)} (hA : IsDirCycle H A) (hB : IsDirCycle H B)
    (hAB : ∀ v, v ∈ A → v ∉ B)
    (hWne : (Finset.univ \ (A.toFinset ∪ B.toFinset)).Nonempty) :
    ∃ z : Fin N, z ∉ (A.toFinset ∪ B.toFinset) ∧
      (6 ≤ ((A.toFinset ∪ B.toFinset).filter fun p => H.adj z p).card ∨
       (((A.toFinset ∪ B.toFinset).filter fun p => H.adj z p).card = 5 ∧
        ∃ p ∈ (A.toFinset ∪ B.toFinset), H.adj p z)) :=
  two_cycle_inCycle_test H hCE.oriented hCE.arc_dominated
    (fun v => (hCE.out_regular_seven v).ge) hCE.no_four_cycles hA hB hAB hWne

end MinCEK4Payoffs

end DATG.Targets.BT.K4FourExceptions
