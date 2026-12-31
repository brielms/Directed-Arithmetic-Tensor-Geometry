/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.BT.K3OneExceptionBase
import DATG.Targets.BT.K3OneExceptionPair
import DATG.Targets.BT.K3OneExceptionCenter

/-!
# DATG.Targets.BT.K3OneException — Bermond–Thomassen `k = 3` With One Out-Degree-4 Exception (McCuaig-Free)

Unconditional, McCuaig-free Lean 4.35 closure of the strengthened Bermond–Thomassen theorem for
`k = 3` allowing one out-degree-4 exception (`e_gen = e_ori ≥ 1`, strictly strengthening
Lichiardopol–Pór–Sereni 2009 `δ⁺ ≥ 5 ⇒ ν ≥ 3`):

1. `bermond_thomassen_k3_one_exception`: Every finite nonempty simple loopless digraph `D`
   (arbitrary digons allowed) with `∀ v, 4 ≤ outDeg D v` and at most one vertex of out-degree `4`
   contains three vertex-disjoint directed cycles (`HasKDisjointDirCycles D 3`).
2. `univPreds_triangle_ge_two_of_minOutDeg_seven_no_four`: Immediate `δ⁺ ≥ 7` corollary — in any
   finite simple loopless digraph with `δ⁺ ≥ 7` and no four vertex-disjoint directed cycles, every
   directed triangle has at least **two** universal predecessors (`2 ≤ |U(T)|`), unconditionally
   and without McCuaig's intercyclic classification.

Architecture:
- `DATG.Targets.BT.K3OneExceptionBase`: minimal counterexample reduction (`MinCEK3One`),
  triangle existence (`exists_triangle`), and universal predecessor bound (`universal_pred_bound`).
- `DATG.Targets.BT.K3OneExceptionPair`: 100% pure-analytic elimination of disjoint directed
  triangles (`MinCEK3One.no_disjoint_triangles`).
- `DATG.Targets.BT.K3OneExceptionCenter` + `K3OneExceptionCenterCert`: bitmask pure-kernel
  elimination of pairwise intersecting directed triangles and common-center configurations
  (`no_intersecting_triangles_one_exception`).
-/

namespace DATG.Targets.BT.K3OneException

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Targets.BT
open DATG.Targets.BT.ExactK3

/-- **Bermond–Thomassen `k = 3` With One Out-Degree-4 Exception (Unconditional, McCuaig-Free):**
Every finite nonempty simple loopless digraph `D` (digons allowed) with minimum out-degree `≥ 4`
and at most one vertex of out-degree `4` contains three vertex-disjoint directed cycles. -/
theorem bermond_thomassen_k3_one_exception
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hexc : (Finset.univ.filter fun v : V => outDeg D v = 4).card ≤ 1) :
    HasKDisjointDirCycles D 3 := by
  by_contra hno
  obtain ⟨n, D', w, h⟩ := exists_minCEK3One_of_counterexample D hdeg hexc hno
  have htri : ∃ a b c : Fin n, IsTriangle D' a b c := h.exists_triangle
  have hinter : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n,
      IsTriangle D' a₁ b₁ c₁ → IsTriangle D' a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin n)) {a₂, b₂, c₂} :=
    fun a₁ b₁ c₁ a₂ b₂ c₂ ht₁ ht₂ hdisj =>
      h.no_disjoint_triangles ⟨a₁, b₁, c₁, a₂, b₂, c₂, ht₁, ht₂, hdisj⟩
  exact DATG.Targets.BT.K3OneExceptionCenter.no_intersecting_triangles_one_exception
    n D' w h.hn h.hout_w h.hout_hi h.hin1 h.hno3 h.hori h.hdom htri hinter

/-- **Immediate `δ⁺ ≥ 7` Universal-Predecessor Floor (Unconditional, McCuaig-Free):**
In any finite simple loopless digraph `D` with minimum out-degree `≥ 7` and no four
vertex-disjoint directed cycles, every directed triangle `(a, b, c)` has at least two
universal predecessors (`2 ≤ |U({a, b, c})|`). -/
theorem univPreds_triangle_ge_two_of_minOutDeg_seven_no_four
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V)
    (hdeg : ∀ v : V, 7 ≤ outDeg D v)
    (hno4 : ¬ HasKDisjointDirCycles D 4)
    {a b c : V} (htri : IsTriangle D a b c) :
    2 ≤ (univPreds D a b c).card := by
  by_contra hlt
  have hle1 : (univPreds D a b c).card ≤ 1 := by omega
  let T : Finset V := {a, b, c}
  let S : Finset V := Finset.univ \ T
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hV_ge8 : 8 ≤ Fintype.card V := by
    have hsub : Finset.univ.filter (fun w => D.adj a w) ⊆ Finset.univ.erase a := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => D.loopless a (h ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ w⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hc
    have h7 := hdeg a
    unfold outDeg at h7
    omega
  have hScard : 5 ≤ S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hTcard]
    omega
  have : Nonempty {v : V // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨v, hv⟩⟩
  have hdegS : ∀ u : {v : V // v ∈ S}, 4 ≤ outDeg (D.induce S) u := fun u => by
    have hs := outDeg_split_sdiff D T u
    change outDeg D u.1 = outDeg (D.induce S) u + (T.filter fun x => D.adj u.1 x).card at hs
    have hle3 : (T.filter fun x => D.adj u.1 x).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans hTcard.le
    have h7 := hdeg u.1
    omega
  have hexcS : (Finset.univ.filter fun u : {v : V // v ∈ S} => outDeg (D.induce S) u = 4).card ≤ 1 := by
    refine (Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
      (fun _ _ _ _ heq => Subtype.ext heq)).trans hle1
    have h4 := (Finset.mem_filter.mp hu).2
    have hs := outDeg_split_sdiff D T u
    change outDeg D u.1 = outDeg (D.induce S) u + (T.filter fun x => D.adj u.1 x).card at hs
    have h7 := hdeg u.1
    have hcard3 : (T.filter fun x => D.adj u.1 x).card = 3 := by
      have hle3 : (T.filter fun x => D.adj u.1 x).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans hTcard.le
      omega
    have hfilt_eq : T.filter (fun x => D.adj u.1 x) = T :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hTcard, hcard3])
    have hall : ∀ x ∈ T, D.adj u.1 x := fun x hx => (Finset.mem_filter.mp (hfilt_eq.symm ▸ hx)).2
    exact mem_univPreds.mpr ⟨hall a (by simp [T]), hall b (by simp [T]), hall c (by simp [T])⟩
  obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k3_one_exception (D.induce S) hdegS hexcS
  let f : Fin 4 → List V := fun i =>
    if h0 : i = 0 then [a, b, c] else (C ⟨i.val - 1, by omega⟩).map Subtype.val
  refine hno4 ⟨f, ?_, ?_⟩
  · intro i
    by_cases h0 : i = 0
    · simp only [f, h0, ↓reduceDIte]
      exact htri.isDirCycle
    · simp only [f, h0, ↓reduceDIte]
      exact (lift_dirCycle_from_induce (hC ⟨i.val - 1, by omega⟩)).1
  · intro i j hij v hvi hvj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact hij (hi0.trans hj0.symm)
    · simp only [f, hi0, hj0, ↓reduceDIte] at hvi hvj
      have hvS := (lift_dirCycle_from_induce (hC ⟨j.val - 1, by omega⟩)).2 v hvj
      exact (Finset.mem_sdiff.mp hvS).2 (by simpa [T] using hvi)
    · simp only [f, hi0, hj0, ↓reduceDIte] at hvi hvj
      have hvS := (lift_dirCycle_from_induce (hC ⟨i.val - 1, by omega⟩)).2 v hvi
      exact (Finset.mem_sdiff.mp hvS).2 (by simpa [T] using hvj)
    · simp only [f, hi0, hj0, ↓reduceDIte] at hvi hvj
      rcases List.mem_map.mp hvi with ⟨x₁, hx₁, rfl⟩
      rcases List.mem_map.mp hvj with ⟨x₂, hx₂, heq⟩
      have hne_idx : (⟨i.val - 1, by omega⟩ : Fin 3) ≠ ⟨j.val - 1, by omega⟩ := by
        intro hEq; apply hij
        apply Fin.ext
        have hval := congrArg Fin.val hEq
        dsimp at hval
        have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
        omega
      exact hCdisj _ _ hne_idx x₁ hx₁ (Subtype.ext heq ▸ hx₂)

end DATG.Targets.BT.K3OneException
