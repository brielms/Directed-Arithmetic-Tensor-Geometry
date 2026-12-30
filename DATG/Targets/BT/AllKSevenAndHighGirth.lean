/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.BT
import DATG.Targets.BT.ExactK3
import DATG.Core.SPaths
import DATG.Core.DirectedTreewidth
import DATG.Core.BlossomMatching
import DATG.Core.LovaszTheta
import DATG.Core.PlanarDuality
import DATG.Core.CyclePacking
import DATG.Core.VariablePriceBalls
import DATG.Core.DirectedConnectivity
import Mathlib.Tactic

/-!
# DATG.Targets.BT.AllKSevenAndHighGirth — All-`k` Bermond–Thomassen Sparse/Topological/Minor Closures, `k = 4` Minimal Counterexample Anatomy, & Exact High-Girth Oriented Equivalence

Formalization of **Astra #131 Front 3 (`B1`–`B3`)** and **Neon #113 Objective 2**:

1. **Section 1 — Exact Pure-`ℕ` Erdős–Gallai Matching–Edge Bound (`BT-EG`):**
   - `erdos_gallai_matching_edge_bound`: directly from `BlossomMatching.tutte_berge_formula`,
     proves `2 * |E(H)| ≤ max (2 * s * (2 * s + 1)) (s * (2 * n - s - 1))` whenever `ν(H) ≤ s`.
2. **Section 2 — All-`k` Bootstrap (`BT-Meta`), `< 7|V|` Closure (`BT-7`), Alon Counting Bound,
   & Necessary Induced-Subgraph / Minor Obstruction (`B1`):**
   - `bermond_thomassen_allK_bootstrap` and `bermond_thomassen_allK_of_edge_lt_seven_mul`
     (via `ExactK3.bermond_thomassen_k3` at `k₀ = 3`).
   - `caro_wei_indep_bound` (exact permutation averaging over `Equiv.Perm (Fin N)`) and
     `alon_arcDominated_order_bound`.
   - `bt_allK_induced_obstruction`, `bt_allK_minor_obstruction`, and `bt_allK_obstruction`.
3. **Section 3 — Unconditional All-`k` Closures (Arbitrary Digons Allowed!), `k = 4` Anatomy,
   & Sharp Toroidal Three-Digon Theorem:**
   - `MAD < 14`, order `|V| ≤ 2k + 6`, Euler genus `γ ≤ 21`, orientable `CombMap` genus `g ≤ 10`,
     arbitrary-genus large-`k`, minor min-degree `≤ 9`, treewidth `≤ 9` (`HasTreeDecomp` & partial
     `9`-trees), elementary self-contained `K₆`-minor-free (`c = 3 → K₅`, `c = 6 → K₆`),
     conditional `K₉`-minor-free (explicit Song–Thomas `7m - 27` hypothesis), BT `k = 4` with any
     digon + `MinCE_k4` invariants (`15 ≤ N ≤ 129`), and sharp Toroidal `δ⁺ ≥ 5` Three-Digon
     Theorem with explicit 42-dart toroidal `K₇` map.
4. **Section 4 — Root-Layer Routing Lift (`B2`), Exact Six-Invariant Transfer, High-Girth
   Oriented Threshold Equivalence, & Exact Sharpness (`B3`):**
   - `routedLift D d L`: preserves `δ⁺ ≥ d`, `d`-out-regularity, strong connectivity, achieves
     bipartite orientation of directed girth `L * directedGirth D` for even `L ≥ 2`, and preserves
     `(vcycNum, nuCycStar, fvsNum, tauFvsStar, lovaszTheta, schrijverTheta)` identically.
   - `highGirth_bipartite_oriented_forces_iff` and `minForcingOutDeg_highGirth_eq`.
   - Exact sharpness on routed `K_{2k-1}^↔` (`k ≥ 3`) via explicit PSD certificate
     `X = (I + A/(n-3)) / M`, proving exact oriented threshold `5` at `k = 3`, `≥ 7` at `k = 4`,
     and uniqueness of the binary optimal threshold-2 price `1_roots` with zero variance.
-/

namespace DATG.Targets.BT.AllKSevenAndHighGirth

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.BlossomMatching
open DATG.Core.DirectedTreewidth
open DATG.Core.PlanarDuality
open DATG.Core.SPaths
open DATG.Targets.BT
open DATG.Targets.BT.ExactK3

/-! ## Section 1: Exact Pure-`ℕ` Erdős–Gallai Matching–Edge Bound (`BT-EG`) -/

section ErdosGallai

/-- Elementary degree bound: in any finite simple graph `H` on `n` vertices,
`2 * |E(H)| ≤ n * (n - 1)`. -/
lemma two_mul_edgeFinset_card_le_mul_pred {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    2 * H.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hdeg : ∀ v : V, H.degree v ≤ Fintype.card V - 1 := fun v => by
    have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset H v w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hc := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hc
    exact hc
  calc 2 * H.edgeFinset.card = ∑ v : V, H.degree v := H.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : V, (Fintype.card V - 1) := Finset.sum_le_sum fun v _ => hdeg v
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

/-- **Exact Erdős–Gallai Matching–Edge Bound (1959) via `BlossomMatching.tutte_berge_formula`:**
For every finite simple graph `H` on `n = |V|` vertices and every `s : ℕ`, if `matchingNumber H ≤ s`,
then `2 * |E(H)| ≤ max (2 * s * (2 * s + 1)) (s * (2 * n - s - 1))`. -/
theorem erdos_gallai_matching_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {s : ℕ} (hν : matchingNumber H ≤ s) :
    2 * H.edgeFinset.card ≤ max (2 * s * (2 * s + 1)) (s * (2 * Fintype.card V - s - 1)) := by
  set n := Fintype.card V
  by_cases hn : n ≤ 2 * s
  · refine le_trans ?_ (le_max_left _ _)
    calc 2 * H.edgeFinset.card ≤ n * (n - 1) := two_mul_edgeFinset_card_le_mul_pred H
      _ ≤ (2 * s) * (2 * s + 1) := Nat.mul_le_mul hn (by omega)
  · have hn_ge : 2 * s + 1 ≤ n := by omega
    set t := matchingNumber H
    obtain ⟨U, hTB⟩ := tutte_berge_formula H
    let G' := deleteVerts H U
    set u := U.card
    set q := oddComponents G'
    set r := Fintype.card G'.ConnectedComponent
    have hcard_del : Fintype.card {v : V // v ∉ U} = n - u := card_vertDel U
    have hsum_comp : ∑ C : G'.ConnectedComponent, (compVerts G' C).card = n - u := by
      rw [sum_compVerts_card G', hcard_del]
    have hcomp_pos : ∀ C : G'.ConnectedComponent, 1 ≤ (compVerts G' C).card := fun C =>
      Finset.card_pos.mpr (compVerts_nonempty G' C)
    have hr_le : r ≤ n - u := by
      calc r = ∑ _C : G'.ConnectedComponent, 1 := by simp [r]
        _ ≤ ∑ C : G'.ConnectedComponent, (compVerts G' C).card := Finset.sum_le_sum fun C _ => hcomp_pos C
        _ = n - u := hsum_comp
    have hq_le_r : q ≤ r := by
      unfold q oddComponents
      exact Finset.card_le_univ _
    have hu_le_n : u ≤ n := Finset.card_le_univ U
    have hu_le_t : u ≤ t := by omega
    have hr_pos : 1 ≤ r := by
      have hne_del : Nonempty {v : V // v ∉ U} := Fintype.card_pos_iff.mp (by omega)
      exact Fintype.card_pos_iff.mpr ⟨G'.connectedComponentMk (Classical.arbitrary _)⟩
    have hc_le : ∀ C : G'.ConnectedComponent, (compVerts G' C).card ≤ 2 * t - 2 * u + 1 := by
      intro C
      have hsum_rest : r - 1 ≤ ∑ C' ∈ Finset.univ.erase C, (compVerts G' C').card := by
        calc r - 1 = (Finset.univ.erase C).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ]
          _ = ∑ _C' ∈ Finset.univ.erase C, 1 := by simp
          _ ≤ ∑ C' ∈ Finset.univ.erase C, (compVerts G' C').card :=
              Finset.sum_le_sum fun C' _ => hcomp_pos C'
      have hadd := Finset.add_sum_erase Finset.univ (fun C' => (compVerts G' C').card) (Finset.mem_univ C)
      rw [hsum_comp] at hadd
      omega
    -- Bound `2 * |E(H)| = ∑_{v ∈ U} deg(v) + ∑_{v ∈ Uᶜ} deg(v)`.
    have hsum_U : ∑ v ∈ U, H.degree v ≤ u * (n - 1) := by
      calc ∑ v ∈ U, H.degree v ≤ ∑ _v ∈ U, (n - 1) := Finset.sum_le_sum fun v _ => by
            have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
              Finset.mem_erase.mpr ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset H v w).mp hw)).symm,
                Finset.mem_univ w⟩
            have hc := Finset.card_le_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ] at hc
            exact hc
        _ = u * (n - 1) := by simp [u]
    have hdeg_out : ∀ x : {v : V // v ∉ U},
        H.degree x.1 ≤ u + ((compVerts G' (G'.connectedComponentMk x)).card - 1) := by
      intro x
      let C := G'.connectedComponentMk x
      have hsub : H.neighborFinset x.1 ⊆ U ∪ ((compVerts G' C).erase x).image Subtype.val := by
        intro w hw
        have hadj : H.Adj x.1 w := (SimpleGraph.mem_neighborFinset H x.1 w).mp hw
        by_cases hwU : w ∈ U
        · exact Finset.mem_union_left _ hwU
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, hwU⟩, ?_, rfl⟩)
          refine Finset.mem_erase.mpr ⟨fun heq => H.ne_of_adj hadj (congrArg Subtype.val heq).symm, ?_⟩
          rw [mem_compVerts]
          exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (show G'.Adj ⟨w, hwU⟩ x from hadj.symm))
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
      have himg : (((compVerts G' C).erase x).image Subtype.val).card ≤ (compVerts G' C).card - 1 := by
        calc (((compVerts G' C).erase x).image Subtype.val).card
            ≤ ((compVerts G' C).erase x).card := Finset.card_image_le
          _ = (compVerts G' C).card - 1 := Finset.card_erase_of_mem (mem_compVerts.mpr rfl)
      change H.degree x.1 ≤ u + ((compVerts G' C).card - 1)
      omega
    have hsum_compl : ∑ v ∈ Uᶜ, H.degree v ≤
        u * (n - u) + ∑ C : G'.ConnectedComponent, (compVerts G' C).card * ((compVerts G' C).card - 1) := by
      have hcoe : ∑ v ∈ Uᶜ, H.degree v = ∑ x : {v : V // v ∉ U}, H.degree x.1 := by
        rw [← Finset.sum_coe_sort Uᶜ]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_compl) _ _ (fun _ => rfl)
      rw [hcoe]
      calc ∑ x : {v : V // v ∉ U}, H.degree x.1
          ≤ ∑ x : {v : V // v ∉ U}, (u + ((compVerts G' (G'.connectedComponentMk x)).card - 1)) :=
              Finset.sum_le_sum fun x _ => hdeg_out x
        _ = (n - u) * u + ∑ x : {v : V // v ∉ U}, ((compVerts G' (G'.connectedComponentMk x)).card - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard_del, smul_eq_mul]
        _ = u * (n - u) + ∑ C : G'.ConnectedComponent,
              (compVerts G' C).card * ((compVerts G' C).card - 1) := by
              rw [mul_comm (n - u) u]
              congr 1
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := G'.connectedComponentMk) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun C _ => ?_
              have hfilt : Finset.univ.filter (fun x => G'.connectedComponentMk x = C) = compVerts G' C := rfl
              rw [hfilt]
              calc ∑ x ∈ compVerts G' C, ((compVerts G' (G'.connectedComponentMk x)).card - 1)
                  = ∑ _x ∈ compVerts G' C, ((compVerts G' C).card - 1) :=
                      Finset.sum_congr rfl fun x hx => by rw [mem_compVerts.mp hx]
                _ = (compVerts G' C).card * ((compVerts G' C).card - 1) := by simp
    have hsum_pred : ∑ C : G'.ConnectedComponent, ((compVerts G' C).card - 1) = n - u - r := by
      have hadd : (∑ C : G'.ConnectedComponent, ((compVerts G' C).card - 1)) + r = n - u := by
        calc (∑ C : G'.ConnectedComponent, ((compVerts G' C).card - 1)) + r
            = ∑ C : G'.ConnectedComponent, ((compVerts G' C).card - 1 + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
          _ = ∑ C : G'.ConnectedComponent, (compVerts G' C).card :=
                Finset.sum_congr rfl fun C _ => Nat.sub_add_cancel (hcomp_pos C)
          _ = n - u := hsum_comp
      omega
    have hsum_sq : ∑ C : G'.ConnectedComponent, (compVerts G' C).card * ((compVerts G' C).card - 1) ≤
        (2 * t - 2 * u + 1) * (2 * t - 2 * u) := by
      calc ∑ C : G'.ConnectedComponent, (compVerts G' C).card * ((compVerts G' C).card - 1)
          ≤ ∑ C : G'.ConnectedComponent, (2 * t - 2 * u + 1) * ((compVerts G' C).card - 1) :=
              Finset.sum_le_sum fun C _ => Nat.mul_le_mul_right _ (hc_le C)
        _ = (2 * t - 2 * u + 1) * ∑ C : G'.ConnectedComponent, ((compVerts G' C).card - 1) := by
              rw [← Finset.mul_sum]
        _ = (2 * t - 2 * u + 1) * (n - u - r) := by rw [hsum_pred]
        _ ≤ (2 * t - 2 * u + 1) * (2 * t - 2 * u) := Nat.mul_le_mul_left _ (by omega)
    have h2E_nat : 2 * H.edgeFinset.card ≤
        u * (n - 1) + u * (n - u) + (2 * t - 2 * u + 1) * (2 * t - 2 * u) := by
      have hsplit : 2 * H.edgeFinset.card = (∑ v ∈ U, H.degree v) + ∑ v ∈ Uᶜ, H.degree v := by
        rw [← H.sum_degrees_eq_twice_card_edges, Finset.sum_add_sum_compl]
      omega
    -- Quadratic convexity in `ℤ`: `F(u) ≤ max (F 0) (F t) ≤ max (2s(2s+1)) (s(2n-s-1))`.
    have h2E_int : (2 * H.edgeFinset.card : ℤ) ≤
        max (2 * (s : ℤ) * (2 * (s : ℤ) + 1)) ((s : ℤ) * (2 * (n : ℤ) - (s : ℤ) - 1)) := by
      set nZ : ℤ := (n : ℤ)
      set sZ : ℤ := (s : ℤ)
      set tZ : ℤ := (t : ℤ)
      set uZ : ℤ := (u : ℤ)
      have h2E' : (2 * H.edgeFinset.card : ℤ) ≤
          uZ * (2 * nZ - uZ - 1) + (2 * tZ - 2 * uZ + 1) * (2 * tZ - 2 * uZ) := by
        have hcast : ((u * (n - 1) + u * (n - u) + (2 * t - 2 * u + 1) * (2 * t - 2 * u) : ℕ) : ℤ) =
            uZ * (2 * nZ - uZ - 1) + (2 * tZ - 2 * uZ + 1) * (2 * tZ - 2 * uZ) := by
          have h1 : 1 ≤ n := by omega
          have h2 : u ≤ n := hu_le_n
          have h3 : 2 * u ≤ 2 * t := by omega
          push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
          ring
        have hleZ : (2 * H.edgeFinset.card : ℤ) ≤
            ((u * (n - 1) + u * (n - u) + (2 * t - 2 * u + 1) * (2 * t - 2 * u) : ℕ) : ℤ) := by
          exact_mod_cast h2E_nat
        linarith
      let F : ℤ → ℤ := fun x => x * (2 * nZ - x - 1) + (2 * tZ - 2 * x + 1) * (2 * tZ - 2 * x)
      have hF0 : F 0 = 2 * tZ * (2 * tZ + 1) := by dsimp only [F]; ring
      have hFt : F tZ = tZ * (2 * nZ - tZ - 1) := by dsimp only [F]; ring
      have hconv : (tZ - uZ) * F 0 + uZ * F tZ - tZ * F uZ = 3 * tZ * uZ * (tZ - uZ) := by
        dsimp only [F]; ring
      have hu0 : 0 ≤ uZ := Int.natCast_nonneg u
      have hut : uZ ≤ tZ := Int.ofNat_le.mpr hu_le_t
      have hts : tZ ≤ sZ := Int.ofNat_le.mpr hν
      have hsn : 2 * sZ + 1 ≤ nZ := by dsimp only [sZ, nZ]; exact_mod_cast hn_ge
      have hFu_le : F uZ ≤ max (F 0) (F tZ) := by
        by_cases ht0 : tZ = 0
        · have hu0' : uZ = 0 := by omega
          rw [hu0']; exact le_max_left _ _
        · have ht_pos : 0 < tZ := by omega
          have h3nn : 0 ≤ 3 * tZ * uZ * (tZ - uZ) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt ht_pos)) hu0) (sub_nonneg.mpr hut)
          have hm1 : F 0 ≤ max (F 0) (F tZ) := le_max_left _ _
          have hm2 : F tZ ≤ max (F 0) (F tZ) := le_max_right _ _
          have h1 : (tZ - uZ) * F 0 ≤ (tZ - uZ) * max (F 0) (F tZ) :=
            mul_le_mul_of_nonneg_left hm1 (sub_nonneg.mpr hut)
          have h2 : uZ * F tZ ≤ uZ * max (F 0) (F tZ) :=
            mul_le_mul_of_nonneg_left hm2 hu0
          have hsum_m : (tZ - uZ) * max (F 0) (F tZ) + uZ * max (F 0) (F tZ) = tZ * max (F 0) (F tZ) := by ring
          have hmul : tZ * F uZ ≤ tZ * max (F 0) (F tZ) := by linarith
          exact le_of_mul_le_mul_left hmul ht_pos
      have hF0_le : F 0 ≤ 2 * sZ * (2 * sZ + 1) := by
        rw [hF0]
        exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have hFt_le : F tZ ≤ sZ * (2 * nZ - sZ - 1) := by
        rw [hFt]
        have hdiff : sZ * (2 * nZ - sZ - 1) - tZ * (2 * nZ - tZ - 1) =
            (sZ - tZ) * (2 * nZ - sZ - tZ - 1) := by ring
        have hnn : 0 ≤ (sZ - tZ) * (2 * nZ - sZ - tZ - 1) := mul_nonneg (by omega) (by omega)
        linarith
      have hmax_le : max (F 0) (F tZ) ≤ max (2 * sZ * (2 * sZ + 1)) (sZ * (2 * nZ - sZ - 1)) :=
        max_le_max hF0_le hFt_le
      have h2E'' : (2 * H.edgeFinset.card : ℤ) ≤ F uZ := h2E'
      linarith
    have hsub_le : s + 1 ≤ 2 * n := by omega
    have hcast_rhs : ((max (2 * s * (2 * s + 1)) (s * (2 * n - s - 1)) : ℕ) : ℤ) =
        max (2 * (s : ℤ) * (2 * (s : ℤ) + 1)) ((s : ℤ) * (2 * (n : ℤ) - (s : ℤ) - 1)) := by
      have h1 : s ≤ 2 * n := by omega
      have h2 : 1 ≤ 2 * n - s := by omega
      push_cast [Nat.cast_max, Nat.cast_sub h1, Nat.cast_sub h2]
      rfl
    have hfinal : ((2 * H.edgeFinset.card : ℕ) : ℤ) ≤
        ((max (2 * s * (2 * s + 1)) (s * (2 * n - s - 1)) : ℕ) : ℤ) := by
      rw [hcast_rhs]; exact_mod_cast h2E_int
    exact_mod_cast hfinal

end ErdosGallai

/-! ## Section 2: `BT-Meta`, `BT-7`, Alon Counting Bound, & Necessary Minor / Induced-Subgraph Obstruction (`B1`) -/

section BootstrapAndObstruction

/-- Helper: lift `k` disjoint cycles from an induced subdigraph `D.induce W` to `D` with all
cycle vertices lying inside `W`. -/
lemma lift_hasKDisjointDirCycles_from_induce {V : Type*} {D : Digraph V} {W : Finset V} {k : ℕ}
    (h : HasKDisjointDirCycles (D.induce W) k) :
    ∃ C : Fin k → List V,
      (∀ i : Fin k, BT.IsDirCycle D (C i)) ∧
      (∀ i : Fin k, ∀ v ∈ C i, v ∈ W) ∧
      ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j := by
  obtain ⟨C, hC, hdisj⟩ := h
  refine ⟨fun i => (C i).map Subtype.val, fun i => (lift_dirCycle_from_induce (hC i)).1,
    fun i => (lift_dirCycle_from_induce (hC i)).2, fun i j hij v hvi hvj => ?_⟩
  rcases List.mem_map.mp hvi with ⟨a, ha, rfl⟩
  rcases List.mem_map.mp hvj with ⟨b, hb, heq⟩
  exact hdisj i j hij a ha (Subtype.ext heq ▸ hb)

/-- Helper: lower bound on `outDeg` after deleting a vertex subset `S`. -/
lemma outDeg_induce_sdiff_ge {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) (u : {v : V // v ∈ (Finset.univ \ S)}) :
    outDeg D u.1 - S.card ≤ outDeg (D.induce (Finset.univ \ S)) u := by
  have hsub : (Finset.univ.filter fun w => D.adj u.1 w) ⊆
      ((Finset.univ.filter fun w : {v : V // v ∈ Finset.univ \ S} => (D.induce (Finset.univ \ S)).adj u w).image Subtype.val) ∪ S := by
    intro w hw
    have huw : D.adj u.1 w := (Finset.mem_filter.mp hw).2
    by_cases hwS : w ∈ S
    · exact Finset.mem_union_right _ hwS
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩⟩, ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
  change outDeg D u.1 ≤ outDeg (D.induce (Finset.univ \ S)) u + S.card at hc
  omega

/-- Helper: combining `r` disjoint digons from a matching `M'` with `k₀` disjoint cycles in
`D.induce (univ \ coveredVerts M')` produces `r + k₀` disjoint cycles in `D`. -/
lemma hasKDisjointDirCycles_add_of_digon_matching {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {M' : Finset (Sym2 V)} (hM' : IsMatching (digonGraph D) M')
    {k₀ : ℕ} (hrest : HasKDisjointDirCycles (D.induce (Finset.univ \ coveredVerts M')) k₀) :
    HasKDisjointDirCycles D (M'.card + k₀) := by
  obtain ⟨C₂, hC₂_cyc, hC₂_inW, hC₂_disj⟩ := lift_hasKDisjointDirCycles_from_induce hrest
  let e : Fin M'.card ≃ {ed : Sym2 V // ed ∈ M'} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe M')).symm
  have hex_pair : ∀ i : Fin M'.card, ∃ u v : V, (e i).1 = s(u, v) ∧ D.adj u v ∧ D.adj v u := by
    intro i
    have hed : (e i).1 ∈ (digonGraph D).edgeFinset := hM'.1 (e i).2
    induction h : (e i).1 using Sym2.ind with
    | h u v =>
      rw [h] at hed
      have hadj : D.adj u v ∧ D.adj v u := SimpleGraph.mem_edgeFinset.mp hed
      exact ⟨u, v, rfl, hadj.1, hadj.2⟩
  choose u v huv_eq huv_adj hvu_adj using hex_pair
  let C₁ : Fin M'.card → List V := fun i => [u i, v i]
  have hC₁_cov : ∀ (i : Fin M'.card) (x : V), x ∈ C₁ i → x ∈ coveredVerts M' := by
    intro i x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, (e i).1, (e i).2, ?_⟩
    rw [huv_eq i, Sym2.mem_iff]
    simpa [C₁] using hx
  let C : Fin (M'.card + k₀) → List V := fun idx =>
    if h : idx.val < M'.card then C₁ ⟨idx.val, h⟩
    else C₂ ⟨idx.val - M'.card, by omega⟩
  refine ⟨C, fun idx => ?_, fun i j hij x hxi hxj => ?_⟩
  · dsimp only [C]
    split_ifs with h
    · exact isDirCycle_digon (huv_adj _) (hvu_adj _)
    · exact hC₂_cyc _
  · dsimp only [C] at hxi hxj
    split_ifs at hxi hxj with hi hj hj
    · have hx1 : x ∈ (e ⟨i.val, hi⟩).1 := by
        rw [huv_eq _, Sym2.mem_iff]; simpa [C₁] using hxi
      have hx2 : x ∈ (e ⟨j.val, hj⟩).1 := by
        rw [huv_eq _, Sym2.mem_iff]; simpa [C₁] using hxj
      have heq_ed := hM'.edge_unique (e ⟨i.val, hi⟩).2 (e ⟨j.val, hj⟩).2 hx1 hx2
      have hfin := e.injective (Subtype.ext heq_ed)
      have hval := congrArg Fin.val hfin
      exact hij (Fin.ext hval)
    · exact (Finset.mem_sdiff.mp (hC₂_inW _ x hxj)).2 (hC₁_cov _ x hxi)
    · exact (Finset.mem_sdiff.mp (hC₂_inW _ x hxi)).2 (hC₁_cov _ x hxj)
    · have hne2 : (⟨i.val - M'.card, by omega⟩ : Fin k₀) ≠ ⟨j.val - M'.card, by omega⟩ := by
        intro heq; apply hij; apply Fin.ext
        have : i.val - M'.card = j.val - M'.card := congrArg Fin.val heq
        omega
      exact hC₂_disj _ _ hne2 x hxi hxj

/-- **Theorem BT-Meta (Universal `k₀`-to-All-`k` Sparse Bermond–Thomassen Bootstrap):**
If Bermond–Thomassen holds for all `1 ≤ j ≤ k₀` on nonempty induced subdigraphs of `D`, and
`|E(U(D))| < (2 * k₀ + 1) * |V(D)|`, then `D` satisfies Bermond–Thomassen for EVERY `k ≥ 1`
(with arbitrary digons allowed!). -/
theorem bermond_thomassen_allK_bootstrap {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hBT : ∀ (W : Finset V) [Nonempty {v : V // v ∈ W}] (j : ℕ),
      1 ≤ j → j ≤ k₀ → (∀ v : {v : V // v ∈ W}, 2 * j - 1 ≤ outDeg (D.induce W) v) →
      HasKDisjointDirCycles (D.induce W) j)
    (hedge : (underlyingGraph D).edgeFinset.card < (2 * k₀ + 1) * Fintype.card V)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  set n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have harc_lb : (2 * k - 1) * n ≤ (arcFinset D).card := by
    rw [← sum_outDeg_eq_arcFinset_card]
    calc (2 * k - 1) * n = ∑ _v : V, (2 * k - 1) := by simp [n, mul_comm]
      _ ≤ ∑ v : V, outDeg D v := Finset.sum_le_sum fun v _ => hdeg v
  have hid := arcFinset_card_eq_underlying_add_digon D
  have hdig_le : (digonGraph D).edgeFinset.card ≤ (underlyingGraph D).edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono (digonGraph_le_underlyingGraph D))
  by_cases hkle : k ≤ k₀
  · have : Nonempty {v : V // v ∈ (Finset.univ : Finset V)} :=
      ⟨⟨Classical.arbitrary V, Finset.mem_univ _⟩⟩
    have hdegU : ∀ v : {v : V // v ∈ (Finset.univ : Finset V)},
        2 * k - 1 ≤ outDeg (D.induce Finset.univ) v := by
      intro v
      have heq : outDeg (D.induce Finset.univ) v = outDeg D v.1 := by
        refine Finset.card_bij (fun w _ => w.1)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, Finset.mem_univ w⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hw).2⟩, rfl⟩)
      rw [heq]; exact hdeg v.1
    exact hasKDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective (fun _ _ h => h)
      (hBT Finset.univ k hk hkle hdegU)
  · by_cases hkhi : 2 * k₀ + 2 ≤ k
    · have h1 : (4 * k₀ + 3) * n ≤ (2 * k - 1) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : 2 * ((2 * k₀ + 1) * n) + n = (4 * k₀ + 3) * n := by ring
      omega
    · -- Intermediate regime `k₀ + 1 ≤ k ≤ 2 * k₀ + 1`: force `r = k - k₀` disjoint digons via `BT-EG`!
      set r := k - k₀
      set s := r - 1
      have hr1 : 1 ≤ r := by omega
      have hn_ge : 2 * k ≤ n := by
        let v₀ : V := Classical.arbitrary V
        have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
        have := hdeg v₀
        change 2 * k - 1 ≤ (Finset.univ.filter fun u => D.adj v₀ u).card at this
        omega
      have h2sn : 2 * s * n + 1 ≤ (digonGraph D).edgeFinset.card := by
        have hEq : 2 * k - 1 = 2 * s + (2 * k₀ + 1) := by omega
        rw [hEq, Nat.add_mul] at harc_lb
        omega
      have hmatch_ge : r ≤ matchingNumber (digonGraph D) := by
        by_contra hlt
        have hle_s : matchingNumber (digonGraph D) ≤ s := by omega
        have hEG := erdos_gallai_matching_edge_bound (digonGraph D) hle_s
        change 2 * (digonGraph D).edgeFinset.card ≤ max (2 * s * (2 * s + 1)) (s * (2 * n - s - 1)) at hEG
        have h4sn : 4 * s * n + 2 ≤ 2 * (digonGraph D).edgeFinset.card := by
          have : 4 * s * n = 2 * (2 * s * n) := by ring
          omega
        have hcase1 : 2 * s * (2 * s + 1) < 4 * s * n + 2 := by
          have hn2s : 2 * s + 2 ≤ n := by omega
          nlinarith
        have hcase2 : s * (2 * n - s - 1) < 4 * s * n + 2 := by
          have hle1 : s * (2 * n - s - 1) ≤ s * (2 * n) := Nat.mul_le_mul_left s (by omega)
          nlinarith
        have hmax_lt : max (2 * s * (2 * s + 1)) (s * (2 * n - s - 1)) < 4 * s * n + 2 :=
          max_lt hcase1 hcase2
        omega
      obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching (digonGraph D)
      obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hMcard.symm ▸ hmatch_ge)
      have hM' : IsMatching (digonGraph D) M' := hM.subset hM'sub
      let W := Finset.univ \ coveredVerts M'
      have hcov_card : (coveredVerts M').card = 2 * r := by
        rw [hM'.card_coveredVerts, hM'card]
      have hWcard : W.card = n - 2 * r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcov_card]
      have : Nonempty {v : V // v ∈ W} := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        exact ⟨⟨x, hx⟩⟩
      have hdegW : ∀ u : {v : V // v ∈ W}, 2 * k₀ - 1 ≤ outDeg (D.induce W) u := fun u => by
        have h1 := outDeg_induce_sdiff_ge D (coveredVerts M') u
        change outDeg D u.1 - (coveredVerts M').card ≤ outDeg (D.induce W) u at h1
        have h2 := hdeg u.1
        rw [hcov_card] at h1
        omega
      have hrest := hBT W k₀ hk₀ le_rfl hdegW
      have htot := hasKDisjointDirCycles_add_of_digon_matching hM' hrest
      rw [hM'card, show r + k₀ = k by omega] at htot
      exact htot

/-- **Theorem BT-7 (Unconditional All-`k` Closure for `|E(U(D))| < 7|V|`, Arbitrary Digons!):**
Every finite nonempty loopless digraph `D` (digons allowed) with `(underlyingGraph D).edgeFinset.card < 7 * |V|`
satisfies the Bermond–Thomassen Conjecture for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_of_edge_lt_seven_mul {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V)
    (hedge : (underlyingGraph D).edgeFinset.card < 7 * Fintype.card V)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  refine bermond_thomassen_allK_bootstrap D (k₀ := 3) (by omega) ?_ hedge hk hdeg
  intro W _ j hj1 hj3 hdegW
  have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce W) hdegW
    exact ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  · exact bermond_thomassen_k2 (D.induce W) hdegW
  · exact bermond_thomassen_k3 (D.induce W) hdegW

/-! ### Directed Girth & Alon's Random-Ordering Counting Bound (Caro–Wei) -/

/-- Directed girth of a digraph `D`: minimum length of a simple directed cycle in `D` (`0` if acyclic). -/
noncomputable def directedGirth {V : Type*} (D : Digraph V) : ℕ :=
  sInf {m : ℕ | ∃ c : List V, BT.IsDirCycle D c ∧ c.length = m}

lemma directedGirth_le_of_isDirCycle {V : Type*} {D : Digraph V} {c : List V}
    (hc : BT.IsDirCycle D c) : directedGirth D ≤ c.length :=
  Nat.sInf_le ⟨c, hc, rfl⟩

lemma exists_isDirCycle_length_eq_directedGirth {V : Type*} {D : Digraph V}
    (hex : ∃ c : List V, BT.IsDirCycle D c) :
    ∃ c : List V, BT.IsDirCycle D c ∧ c.length = directedGirth D := by
  obtain ⟨c₀, hc₀⟩ := hex
  exact Nat.sInf_mem (s := {m : ℕ | ∃ c : List V, BT.IsDirCycle D c ∧ c.length = m}) ⟨c₀.length, c₀, hc₀, rfl⟩

lemma three_le_directedGirth_of_oriented {V : Type*} {D : Digraph V}
    (hori : IsOriented D) (hex : ∃ c : List V, BT.IsDirCycle D c) :
    3 ≤ directedGirth D := by
  obtain ⟨c, hc, hlen⟩ := exists_isDirCycle_length_eq_directedGirth hex
  rw [← hlen]
  exact oriented_dicycle_length_ge_three hori hc

/-- **Caro–Wei / Alon Random-Ordering Theorem (Exact Permutation Averaging over `S_N`):**
Every finite simple graph `G` on `Fin N` admits an independent set `I` of size at least
`∑ v : Fin N, 1 / (deg_G(v) + 1)`. -/
theorem caro_wei_indep_bound {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ I : Finset (Fin N),
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∑ v : Fin N, (1 : ℝ) / ((G.degree v : ℝ) + 1) ≤ (I.card : ℝ) := by
  let indOf : Equiv.Perm (Fin N) → Finset (Fin N) := fun σ =>
    Finset.univ.filter fun v => ∀ w : Fin N, G.Adj v w → σ v < σ w
  have hind_valid : ∀ σ : Equiv.Perm (Fin N), ∀ u ∈ indOf σ, ∀ v ∈ indOf σ, ¬ G.Adj u v := by
    intro σ u hu v hv hadj
    have h1 := (Finset.mem_filter.mp hu).2 v hadj
    have h2 := (Finset.mem_filter.mp hv).2 u hadj.symm
    exact lt_asymm h1 h2
  -- For each vertex `v`, exactly `|S_N| / (deg(v) + 1)` permutations place `v` before all its neighbors.
  have hfib_card : ∀ v : Fin N,
      (G.degree v + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ indOf σ).card =
        Fintype.card (Equiv.Perm (Fin N)) := by
    intro v
    let Sv : Finset (Fin N) := insert v (G.neighborFinset v)
    have hv_not_nbr : v ∉ G.neighborFinset v := fun h =>
      G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h)
    have hSv_card : Sv.card = G.degree v + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_nbr, SimpleGraph.card_neighborFinset_eq_degree]
    -- Partition `Equiv.Perm (Fin N)` by which `u ∈ Sv` minimizes `σ u`.
    let argmin : Equiv.Perm (Fin N) → Fin N := fun σ =>
      (Finset.exists_min_image Sv σ ⟨v, Finset.mem_insert_self _ _⟩).choose
    have hargmin_spec : ∀ σ : Equiv.Perm (Fin N),
        argmin σ ∈ Sv ∧ ∀ w ∈ Sv, σ (argmin σ) ≤ σ w := fun σ =>
      (Finset.exists_min_image Sv σ ⟨v, Finset.mem_insert_self _ _⟩).choose_spec
    have hargmin_eq_iff : ∀ (σ : Equiv.Perm (Fin N)) (u : Fin N), u ∈ Sv →
        (argmin σ = u ↔ ∀ w ∈ Sv, w ≠ u → σ u < σ w) := by
      intro σ u huSv
      constructor
      · intro h w hw hne
        have hle := (hargmin_spec σ).2 w hw
        rw [h] at hle
        exact lt_of_le_of_ne hle (fun heq => hne (σ.injective heq).symm)
      · intro hmin
        by_contra hne
        have h1 : σ u < σ (argmin σ) := hmin (argmin σ) (hargmin_spec σ).1 hne
        have h2 : σ (argmin σ) ≤ σ u := (hargmin_spec σ).2 u huSv
        exact not_lt_of_ge h2 h1
    have hv_mem_iff : ∀ σ : Equiv.Perm (Fin N), v ∈ indOf σ ↔ argmin σ = v := by
      intro σ
      rw [hargmin_eq_iff σ v (Finset.mem_insert_self _ _)]
      simp only [indOf, Finset.mem_filter, Finset.mem_univ, true_and, Sv, Finset.mem_insert,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro h w hw hne
        rcases hw with rfl | hadj
        · exact (hne rfl).elim
        · exact h w hadj
      · intro h w hadj
        exact h w (Or.inr hadj) (G.ne_of_adj hadj).symm
    -- Every fiber `{σ | argmin σ = u}` (`u ∈ Sv`) has the exact same size as `{σ | argmin σ = v}`
    -- via right-multiplication by `Equiv.swap v u`.
    have hfiber_eq : ∀ u ∈ Sv,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => argmin σ = u).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => argmin σ = v).card := by
      intro u huSv
      refine Finset.card_bij (fun σ _ => σ * Equiv.swap v u) ?_ ?_ ?_
      · intro σ hσ
        have hmin_u : ∀ w ∈ Sv, w ≠ u → σ u < σ w :=
          (hargmin_eq_iff σ u huSv).mp (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hargmin_eq_iff _ v (Finset.mem_insert_self _ _)).mpr ?_⟩
        intro w hwSv hwv
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
        by_cases hwu : w = u
        · subst hwu
          rw [Equiv.swap_apply_right]
          exact hmin_u v (Finset.mem_insert_self _ _) (Ne.symm hwv)
        · rw [Equiv.swap_apply_of_ne_of_ne hwv hwu]
          exact hmin_u w hwSv hwu
      · intro σ₁ _ σ₂ _ heq
        exact mul_right_cancel heq
      · intro τ hτ
        refine ⟨τ * Equiv.swap v u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hargmin_eq_iff _ u huSv).mpr ?_⟩, by simp [mul_assoc]⟩
        have hmin_v : ∀ w ∈ Sv, w ≠ v → τ v < τ w :=
          (hargmin_eq_iff τ v (Finset.mem_insert_self _ _)).mp (Finset.mem_filter.mp hτ).2
        intro w hwSv hwu
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
        by_cases hwv : w = v
        · subst hwv
          rw [Equiv.swap_apply_left]
          exact hmin_v u huSv (Ne.symm hwu)
        · rw [Equiv.swap_apply_of_ne_of_ne hwv hwu]
          exact hmin_v w hwSv hwv
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin N))))
      (t := Sv) (f := argmin) (fun σ _ => (hargmin_spec σ).1)
    rw [Finset.card_univ] at hpart
    calc (G.degree v + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ indOf σ).card
        = Sv.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => argmin σ = v).card := by
            rw [hSv_card]
            congr 1
            apply congrArg Finset.card
            ext σ
            simp [hv_mem_iff σ]
      _ = ∑ u ∈ Sv, (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => argmin σ = u).card := by
            rw [← smul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun u hu => (hfiber_eq u hu).symm
      _ = Fintype.card (Equiv.Perm (Fin N)) := hpart.symm
  -- Pick the permutation `σ₀` maximizing `(indOf σ).card`.
  have hperm_ne : (Finset.univ : Finset (Equiv.Perm (Fin N))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ₀, _, hσ₀_max⟩ := Finset.exists_max_image Finset.univ (fun σ => (indOf σ).card) hperm_ne
  refine ⟨indOf σ₀, hind_valid σ₀, ?_⟩
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hdouble : (∑ σ : Equiv.Perm (Fin N), ((indOf σ).card : ℝ)) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ∑ v : Fin N, (1 : ℝ) / ((G.degree v : ℝ) + 1) := by
    have hswap : (∑ σ : Equiv.Perm (Fin N), ((indOf σ).card : ℝ)) =
        ∑ v : Fin N, ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ indOf σ).card : ℝ) := by
      calc (∑ σ : Equiv.Perm (Fin N), ((indOf σ).card : ℝ))
          = ∑ σ : Equiv.Perm (Fin N), ∑ v : Fin N, if v ∈ indOf σ then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_boole]
              congr 1; apply congrArg Finset.card; ext v; simp
        _ = ∑ v : Fin N, ∑ σ : Equiv.Perm (Fin N), if v ∈ indOf σ then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ v : Fin N, ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ indOf σ).card : ℝ) := by
              refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfv : ((G.degree v : ℝ) + 1) *
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => v ∈ indOf σ).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by exact_mod_cast hfib_card v
    have hd_pos : (0 : ℝ) < (G.degree v : ℝ) + 1 := by positivity
    rw [mul_one_div, eq_div_iff (ne_of_gt hd_pos), mul_comm]
    exact hfv
  have havg : ∑ σ : Equiv.Perm (Fin N), ((indOf σ).card : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((indOf σ₀).card : ℝ) := by
    calc ∑ σ : Equiv.Perm (Fin N), ((indOf σ).card : ℝ)
        ≤ ∑ _σ : Equiv.Perm (Fin N), ((indOf σ₀).card : ℝ) :=
            Finset.sum_le_sum fun σ _ => Nat.cast_le.mpr (hσ₀_max σ (Finset.mem_univ _))
      _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * ((indOf σ₀).card : ℝ) := by simp
  nlinarith

/-- **Alon's Counting Order Bound for Arc-Dominated Digraphs:**
If `H : Digraph (Fin N)` (`0 < N`) is arc-dominated, every vertex has an in-neighbor,
`∀ v, outDeg H v ≤ d`, and `¬ HasKDisjointDirCycles H j` (`1 ≤ j`), then
`N ≤ (j - 1) * (d * (d - 1) + 1)`. -/
theorem alon_arcDominated_order_bound {N d j : ℕ} (hN : 0 < N) (hj : 1 ≤ j)
    (H : Digraph (Fin N)) (hdom : IsArcDominated H) (hin : ∀ v : Fin N, ∃ u : Fin N, H.adj u v)
    (hout : ∀ v : Fin N, outDeg H v ≤ d) (hno : ¬ HasKDisjointDirCycles H j) :
    N ≤ (j - 1) * (d * (d - 1) + 1) := by
  -- Auxiliary conflict graph: `v ~ w` iff `v ≠ w` and `N⁻(v) ∩ N⁻(w) ≠ ∅`.
  let Gaux : SimpleGraph (Fin N) :=
    { Adj := fun v w => v ≠ w ∧ ∃ u : Fin N, H.adj u v ∧ H.adj u w
      symm := ⟨fun _ _ ⟨hne, u, h1, h2⟩ => ⟨hne.symm, u, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  obtain ⟨I, hI_indep, hI_bound⟩ := caro_wei_indep_bound Gaux
  -- Every vertex `v ∈ I` has an induced directed cycle inside `inNeighbors H v`, and these are pairwise disjoint!
  have hI_le : I.card ≤ j - 1 := by
    by_contra hgt
    have hj_le : j ≤ I.card := by omega
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hj_le
    let e : Fin j ≃ {v : Fin N // v ∈ J} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJcard])).symm
    choose cyc hcyc_ind hcyc_in using fun v : Fin N =>
      arcDominated_inNeighbors_has_induced_dirCycle hdom (hin v)
    refine hno ⟨fun i => cyc (e i).1, fun i => (hcyc_ind (e i).1).1, fun i₁ i₂ hne x hx₁ hx₂ => ?_⟩
    have hne_v : (e i₁).1 ≠ (e i₂).1 := fun h => hne (e.injective (Subtype.ext h))
    exact hI_indep (e i₁).1 (hJsub (e i₁).2) (e i₂).1 (hJsub (e i₂).2)
      ⟨hne_v, x, hcyc_in (e i₁).1 x hx₁, hcyc_in (e i₂).1 x hx₂⟩
  -- Double-count `∑ v, Gaux.degree v ≤ N * d * (d - 1)`.
  have hdeg_sum : ∑ v : Fin N, Gaux.degree v ≤ N * (d * (d - 1)) := by
    let T : Finset (Fin N × Fin N × Fin N) :=
      Finset.univ.filter fun t => t.2.1 ≠ t.2.2 ∧ H.adj t.1 t.2.1 ∧ H.adj t.1 t.2.2
    let P : Finset (Fin N × Fin N) := Finset.univ.filter fun p => Gaux.Adj p.1 p.2
    have hP_card : P.card = ∑ v : Fin N, Gaux.degree v := by
      have h1 : ∀ v : Fin N, (P.filter fun p => p.1 = v).card = Gaux.degree v := fun v => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          have ⟨hP, hfst⟩ := Finset.mem_filter.mp hp
          exact (SimpleGraph.mem_neighborFinset Gaux v p.2).mpr (hfst ▸ (Finset.mem_filter.mp hP).2)
        · intro p₁ hp₁ p₂ hp₂ h2
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
        · intro w hw
          exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (SimpleGraph.mem_neighborFinset Gaux v w).mp hw⟩, rfl⟩, rfl⟩
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun v _ => h1 v
    have hP_le_T : P.card ≤ T.card := by
      have hsub : P ⊆ T.image (fun t => (t.2.1, t.2.2)) := by
        intro ⟨v, w⟩ hp
        obtain ⟨hne, u, huv, huw⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_image.mpr ⟨(u, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, huv, huw⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hT_le : T.card ≤ N * (d * (d - 1)) := by
      have hfib : ∀ u : Fin N, (T.filter fun t => t.1 = u).card ≤ d * (d - 1) := fun u => by
        let O := outNeighbors H u
        have hsub : (T.filter fun t => t.1 = u).image (fun t => (t.2.1, t.2.2)) ⊆
            (O ×ˢ O).filter fun p => p.1 ≠ p.2 := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨⟨u', v, w⟩, ht, rfl⟩
          rcases Finset.mem_filter.mp ht with ⟨htT, rfl⟩
          rcases (Finset.mem_filter.mp htT).2 with ⟨hne, huv, huw⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩⟩, hne⟩
        have hinj : Set.InjOn (fun t : Fin N × Fin N × Fin N => (t.2.1, t.2.2)) (T.filter fun t => t.1 = u) := by
          intro a ha b hb heq
          have ha1 : a.1 = u := (Finset.mem_filter.mp ha).2
          have hb1 : b.1 = u := (Finset.mem_filter.mp hb).2
          exact Prod.ext (ha1.trans hb1.symm) heq
        have hc1 : (T.filter fun t => t.1 = u).card ≤ ((O ×ˢ O).filter fun p => p.1 ≠ p.2).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
        have hdiag : ((O ×ˢ O).filter fun p => p.1 = p.2).card = O.card := by
          refine Finset.card_bij (fun p _ => p.1)
            (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
            (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2)))
            (fun x hx => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩)
        have hpart := Finset.card_filter_add_card_filter_not (s := O ×ˢ O) (p := fun p : Fin N × Fin N => p.1 = p.2)
        rw [hdiag, Finset.card_product] at hpart
        have hO_le : O.card ≤ d := hout u
        have hmul_sub : O.card * (O.card - 1) + O.card = O.card * O.card := by
          cases hOc : O.card with
          | zero => simp
          | succ m => simp [Nat.mul_succ]
        have hne_eq : ((O ×ˢ O).filter fun p => p.1 ≠ p.2).card = O.card * (O.card - 1) := by
          have : ((O ×ˢ O).filter fun p => p.1 ≠ p.2) = (O ×ˢ O).filter fun p => ¬ p.1 = p.2 := rfl
          rw [this]; omega
        calc (T.filter fun t => t.1 = u).card
            ≤ O.card * (O.card - 1) := hne_eq ▸ hc1
          _ ≤ d * (d - 1) := Nat.mul_le_mul hO_le (Nat.sub_le_sub_right hO_le 1)
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      calc ∑ u : Fin N, (T.filter fun t => t.1 = u).card
          ≤ ∑ _u : Fin N, (d * (d - 1)) := Finset.sum_le_sum fun u _ => hfib u
        _ = N * (d * (d - 1)) := by simp
    omega
  -- Cauchy–Schwarz: `N² ≤ (∑ 1/(d_v + 1)) * (∑ (d_v + 1)) ≤ |I| * N * (d(d-1) + 1)`.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun v => (Real.sqrt ((Gaux.degree v : ℝ) + 1))⁻¹)
    (fun v => Real.sqrt ((Gaux.degree v : ℝ) + 1))
  have hlhs : (∑ v : Fin N, (Real.sqrt ((Gaux.degree v : ℝ) + 1))⁻¹ *
      Real.sqrt ((Gaux.degree v : ℝ) + 1)) = (N : ℝ) := by
    calc ∑ v : Fin N, (Real.sqrt ((Gaux.degree v : ℝ) + 1))⁻¹ * Real.sqrt ((Gaux.degree v : ℝ) + 1)
        = ∑ _v : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun v _ => by
            have hpos : (0 : ℝ) < Real.sqrt ((Gaux.degree v : ℝ) + 1) :=
              Real.sqrt_pos.mpr (by positivity)
            exact inv_mul_cancel₀ (ne_of_gt hpos)
      _ = (N : ℝ) := by simp
  have hrhs1 : ∑ v : Fin N, ((Real.sqrt ((Gaux.degree v : ℝ) + 1))⁻¹) ^ 2 =
      ∑ v : Fin N, (1 : ℝ) / ((Gaux.degree v : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hrhs2 : ∑ v : Fin N, (Real.sqrt ((Gaux.degree v : ℝ) + 1)) ^ 2 =
      ∑ v : Fin N, ((Gaux.degree v : ℝ) + 1) :=
    Finset.sum_congr rfl fun v _ => Real.sq_sqrt (by positivity)
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsum2_le : ∑ v : Fin N, ((Gaux.degree v : ℝ) + 1) ≤ (N : ℝ) * ((d * (d - 1) + 1 : ℕ) : ℝ) := by
    have hnat : ∑ v : Fin N, (Gaux.degree v + 1) ≤ N * (d * (d - 1) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, Nat.mul_add, mul_one]
      omega
    exact_mod_cast hnat
  have hI_leR : (I.card : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hI_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum2_nn : (0 : ℝ) ≤ ∑ v : Fin N, ((Gaux.degree v : ℝ) + 1) :=
    Finset.sum_nonneg fun v _ => by positivity
  have hsum1_nn : (0 : ℝ) ≤ ∑ v : Fin N, (1 : ℝ) / ((Gaux.degree v : ℝ) + 1) :=
    Finset.sum_nonneg fun v _ => by positivity
  have hI_bound' : ∑ v : Fin N, (1 : ℝ) / ((Gaux.degree v : ℝ) + 1) ≤ (I.card : ℝ) := by
    convert hI_bound
  have hNsq : (N : ℝ) ^ 2 ≤ ((j - 1 : ℕ) : ℝ) * ((N : ℝ) * ((d * (d - 1) + 1 : ℕ) : ℝ)) := by
    calc (N : ℝ) ^ 2
        ≤ (∑ v : Fin N, (1 : ℝ) / ((Gaux.degree v : ℝ) + 1)) *
            ∑ v : Fin N, ((Gaux.degree v : ℝ) + 1) := hcs
      _ ≤ (I.card : ℝ) * ∑ v : Fin N, ((Gaux.degree v : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hI_bound' hsum2_nn
      _ ≤ ((j - 1 : ℕ) : ℝ) * ((N : ℝ) * ((d * (d - 1) + 1 : ℕ) : ℝ)) :=
            mul_le_mul hI_leR hsum2_le hsum2_nn (Nat.cast_nonneg _)
  have hN_leR : (N : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * ((d * (d - 1) + 1 : ℕ) : ℝ) := by nlinarith
  exact_mod_cast hN_leR

/-! ### Helper Lemmas for `B1`: Minor Preservation Under Out-Pruned Contraction & Open-Neighborhood Cycles -/

/-- Out-pruned arc contraction `contractArcOutPruned D x y` produces a shadow that is a minor of
`underlyingGraph D`. -/
lemma hasMinor_underlying_contractArcOutPruned {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {x y : V} (hxy : D.adj x y) :
    HasMinor (underlyingGraph D) (underlyingGraph (contractArcOutPruned D x y)) := by
  let br : {v : V // v ≠ x} → Finset V := fun a => if a.1 = y then {x, y} else {a.1}
  refine ⟨br, fun a => by dsimp only [br]; split_ifs <;> simp, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only [br]
    split_ifs with ha hb hb
    · exact (hab (Subtype.ext (ha.trans hb.symm))).elim
    · rw [Finset.disjoint_right]
      intro z hz1 hz2
      rw [Finset.mem_singleton] at hz1; subst hz1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with hzx | hzy
      · exact b.2 hzx
      · exact hb hzy
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_singleton] at hz1; subst hz1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
      rcases hz2 with hzx | hzy
      · exact a.2 hzx
      · exact ha hzy
    · exact Finset.disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
  · intro a
    by_cases ha : a.1 = y
    · have hbr : br a = {x, y} := by simp [br, ha]
      rw [hbr]
      refine @SimpleGraph.Connected.mk _ _ (fun p q => ?_) ⟨⟨x, by simp⟩⟩
      have hreach_x : ∀ z : (({x, y} : Finset V) : Set V),
          ((underlyingGraph D).induce (({x, y} : Finset V) : Set V)).Reachable
            ⟨x, by simp⟩ z := fun z => by
        rcases Finset.mem_insert.mp z.2 with hzx | hzy
        · have : z = ⟨x, by simp⟩ := Subtype.ext hzx; rw [this]
        · have hzy' : z.1 = y := Finset.mem_singleton.mp hzy
          have : z = ⟨y, by simp⟩ := Subtype.ext hzy'
          rw [this]
          exact SimpleGraph.Adj.reachable (show (underlyingGraph D).Adj x y from Or.inl hxy)
      exact (hreach_x p).symm.trans (hreach_x q)
    · have hbr : br a = {a.1} := by simp [br, ha]
      rw [hbr]
      refine @SimpleGraph.Connected.mk _ _ (fun p q => ?_) ⟨⟨a.1, by simp⟩⟩
      have hp : p.1 = a.1 := Finset.mem_singleton.mp p.2
      have hq : q.1 = a.1 := Finset.mem_singleton.mp q.2
      have : p = q := Subtype.ext (hp.trans hq.symm)
      rw [this]
  · have hdir : ∀ a b : {v : V // v ≠ x}, (contractArcOutPruned D x y).adj a b →
        ∃ u ∈ br a, ∃ v ∈ br b, (underlyingGraph D).Adj u v := by
      intro a b hab
      have h2 := hab.2
      dsimp only [br]
      split_ifs at h2 with hay hby
      · have hby' : b.1 ≠ y := fun h => hab.1 (Subtype.ext (hay.trans h.symm))
        simp only [hay, hby', ↓reduceIte]
        exact ⟨y, by simp, b.1, by simp, Or.inl h2⟩
      · simp only [hay, hby, ↓reduceIte]
        rcases h2 with h2y | h2x
        · exact ⟨a.1, by simp, y, by simp, Or.inl h2y⟩
        · exact ⟨a.1, by simp, x, by simp, Or.inl h2x⟩
      · simp only [hay, hby, ↓reduceIte]
        exact ⟨a.1, by simp, b.1, by simp, Or.inl h2⟩
    intro a b hab
    rcases hab with h1 | h2
    · exact hdir a b h1
    · obtain ⟨u, hu, v, hv, huv⟩ := hdir b a h2
      exact ⟨v, hv, u, hu, huv.symm⟩

/-- Every finite simple graph is a minor of any supergraph on the same vertex type. -/
lemma hasMinor_of_le_self {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (hle : G₂ ≤ G₁) : HasMinor G₁ G₂ := by
  refine ⟨fun v => {v}, fun v => Finset.singleton_nonempty v,
    fun _ _ h => Finset.disjoint_singleton.mpr h, fun v => ?_, fun u v huv =>
      ⟨u, Finset.mem_singleton_self u, v, Finset.mem_singleton_self v, hle huv⟩⟩
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun p q => ?_⟩
  have : p = q := Subtype.ext ((Finset.mem_singleton.mp p.2).trans (Finset.mem_singleton.mp q.2).symm)
  rw [this]

/-- In a finite strongly connected digraph on `N ≥ 2` vertices, every vertex has an in-neighbor. -/
lemma exists_inNeighbor_of_isStronglyConnected {V : Type*} [Fintype V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) (h2 : 2 ≤ Fintype.card V) (v : V) :
    ∃ u : V, D.adj u v := by
  have hex : ∃ w : V, w ≠ v := by
    by_contra hall; push Not at hall
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b => (hall a).trans (hall b).symm⟩
    omega
  obtain ⟨w, hwv⟩ := hex
  have hreach := hsc w v
  rcases Relation.ReflTransGen.cases_tail hreach with heq | ⟨u, _, huv⟩
  · exact (hwv heq.symm).elim
  · exact ⟨u, huv⟩

/-- Every directed cycle of length `≥ 3` inside the open neighborhood of `v` in `underlyingGraph H`
induces a simple undirected cycle in `(underlyingGraph H).induce {u | (underlyingGraph H).Adj v u}`. -/
lemma hasUndirCycle_openNbr_of_inNbr_dirCycle {V : Type*} [Fintype V] [DecidableEq V]
    {H : Digraph V} {v : V} {c : List V} (hc : BT.IsDirCycle H c)
    (hlen3 : 3 ≤ c.length) (hcin : ∀ x ∈ c, H.adj x v) :
    HasUndirCycleOfLen ((underlyingGraph H).induce {u : V | (underlyingGraph H).Adj v u}) c.length := by
  rcases hc with ⟨hne, hnd, hwalk, hclose⟩
  have hmem_nbr : ∀ i : Fin c.length, (underlyingGraph H).Adj v (c[i.val]'i.isLt) := fun i =>
    Or.inr (hcin _ (List.getElem_mem i.isLt))
  let φFun : Fin c.length → {u : V // (underlyingGraph H).Adj v u} :=
    fun i => ⟨c[i.val]'i.isLt, hmem_nbr i⟩
  have hφ_inj : Function.Injective φFun := fun i j hij => by
    have hval : c[i.val]'i.isLt = c[j.val]'j.isLt := congrArg Subtype.val hij
    exact List.nodup_iff_injective_getElem.mp hnd hval
  have hstep : ∀ (l : List V), IsDirWalk H l → ∀ (i : ℕ) (hi : i + 1 < l.length),
      H.adj (l[i]'(by omega)) (l[i + 1]'hi) := by
    intro l
    induction l with
    | nil => intro _ _ hi; simp at hi
    | cons a t ih =>
      intro hw i hi
      cases t with
      | nil => simp at hi
      | cons b rest =>
        cases i with
        | zero => exact hw.1
        | succ i' => exact ih hw.2 i' (by simpa using hi)
  refine ⟨hlen3, ⟨φFun, hφ_inj⟩, fun i => ?_⟩
  change (underlyingGraph H).Adj (c[i.val]'i.isLt) (c[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega)))
  by_cases hlast : i.val + 1 < c.length
  · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt hlast
    have heq : c[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[i.val + 1]'hlast := by
      congr 1
    rw [heq]
    exact Or.inl (hstep c hwalk i.val hlast)
  · have hi_last : i.val = c.length - 1 := by omega
    have hmod : (i.val + 1) % c.length = 0 := by rw [show i.val + 1 = c.length by omega, Nat.mod_self]
    have h1 : c[i.val]'i.isLt = c.getLast hne := by
      rw [List.getLast_eq_getElem hne]; congr 1
    have h2 : c[(i.val + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c.head hne := by
      rw [List.head_eq_getElem_zero hne]; congr 1
    rw [h1, h2]
    exact Or.inl hclose

/-- **Astra #131 `B1` Part 1 (All-`k` Induced-Subgraph Obstruction):**
If `δ⁺(D) ≥ 2 * k - 1` (`k ≥ 1`) yet `¬ HasKDisjointDirCycles D k`, then there exist `4 ≤ j ≤ k`
and `W : Finset V` with `W.card = |V| - 2 * (k - j)` and `4 * j - 1 ≤ W.card` such that
`D.induce W` is oriented and `((underlyingGraph D).induce (W : Set V))` has at least
`(2 * j - 1) * W.card` (hence at least `7 * W.card`) edges. -/
theorem bt_allK_induced_obstruction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v)
    (hno : ¬ HasKDisjointDirCycles D k) :
    ∃ j : ℕ, 4 ≤ j ∧ j ≤ k ∧ ∃ W : Finset V,
      W.card = Fintype.card V - 2 * (k - j) ∧
      4 * j - 1 ≤ W.card ∧
      IsOriented (D.induce W) ∧
      (2 * j - 1) * W.card ≤ ((underlyingGraph D).induce (W : Set V)).edgeFinset.card := by
  -- Strong induction on `j` peeling digons from subsets `W ⊆ Finset.univ`.
  suffices hpeel : ∀ (j : ℕ), 1 ≤ j → j ≤ k →
      ∀ (W : Finset V), W.card = Fintype.card V - 2 * (k - j) →
      (∀ v : {v : V // v ∈ W}, 2 * j - 1 ≤ outDeg (D.induce W) v) →
      ¬ HasKDisjointDirCycles (D.induce W) j →
      ∃ j' : ℕ, 4 ≤ j' ∧ j' ≤ j ∧ ∃ W' : Finset V,
        W'.card = Fintype.card V - 2 * (k - j') ∧
        4 * j' - 1 ≤ W'.card ∧
        IsOriented (D.induce W') ∧
        (2 * j' - 1) * W'.card ≤ ((underlyingGraph D).induce (W' : Set V)).edgeFinset.card by
    have hdegU : ∀ v : {v : V // v ∈ (Finset.univ : Finset V)},
        2 * k - 1 ≤ outDeg (D.induce Finset.univ) v := fun v => by
      have heq : outDeg (D.induce Finset.univ) v = outDeg D v.1 := by
        refine Finset.card_bij (fun w _ => w.1)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun w hw => ⟨⟨w, Finset.mem_univ w⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hw).2⟩, rfl⟩)
      rw [heq]; exact hdeg v.1
    have hnoU : ¬ HasKDisjointDirCycles (D.induce Finset.univ) k := fun h =>
      hno (hasKDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective (fun _ _ h => h) h)
    exact hpeel k hk le_rfl Finset.univ (by simp) hdegU hnoU
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj1 hjk W hWcard hdegW hnoW
    -- `W` must be nonempty: if `W = ∅`, then `|V| ≤ 2 * (k - j)`, impossible since `|V| ≥ 2k`!
    have hV_ge : 2 * k ≤ Fintype.card V := by
      let v₀ : V := Classical.arbitrary V
      have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
      have := hdeg v₀
      change 2 * k - 1 ≤ (Finset.univ.filter fun u => D.adj v₀ u).card at this
      omega
    have hW_pos : 0 < W.card := by omega
    have : Nonempty {v : V // v ∈ W} := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hW_pos
      exact ⟨⟨x, hx⟩⟩
    -- Demands `j = 1, 2, 3` cannot fail!
    have hj4 : 4 ≤ j := by
      by_contra hlt4
      have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos (D.induce W) hdegW
        exact hnoW ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
      · exact hnoW (bermond_thomassen_k2 (D.induce W) hdegW)
      · exact hnoW (bermond_thomassen_k3 (D.induce W) hdegW)
    by_cases hori : IsOriented (D.induce W)
    · have hcard_ge := oriented_card_ge_of_minOutDeg hori hdegW
      rw [Fintype.card_coe] at hcard_ge
      have hdig0 : (digonGraph (D.induce W)).edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | h u v =>
          have h := SimpleGraph.mem_edgeFinset.mp he
          exact hori u v h.1 h.2
      have hid := arcFinset_card_eq_underlying_add_digon (D.induce W)
      have harc_lb : (2 * j - 1) * W.card ≤ (arcFinset (D.induce W)).card := by
        rw [← sum_outDeg_eq_arcFinset_card]
        calc (2 * j - 1) * W.card = ∑ _v : {v : V // v ∈ W}, (2 * j - 1) := by
                simp [mul_comm]
          _ ≤ ∑ v : {v : V // v ∈ W}, outDeg (D.induce W) v := Finset.sum_le_sum fun v _ => hdegW v
      have hedge_eq : ((underlyingGraph D).induce (W : Set V)).edgeFinset.card =
          (underlyingGraph (D.induce W)).edgeFinset.card := rfl
      exact ⟨j, hj4, le_rfl, W, hWcard, by omega, hori, by omega⟩
    · -- Peel a digon `{x, y}` from `W` and recurse at `j - 1`!
      unfold IsOriented at hori
      push Not at hori
      obtain ⟨x, y, hxy, hyx⟩ := hori
      have hxy_ne : x.1 ≠ y.1 := fun h => by
        have hxy' : D.adj x.1 y.1 := hxy
        exact D.loopless y.1 (h ▸ hxy')
      let W' := (W.erase x.1).erase y.1
      have hW'sub : W' ⊆ W := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hW'card : W'.card = Fintype.card V - 2 * (k - (j - 1)) := by
        have hy_er : y.1 ∈ W.erase x.1 := Finset.mem_erase.mpr ⟨hxy_ne.symm, y.2⟩
        rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem x.2]
        omega
      have hdegW' : ∀ u : {v : V // v ∈ W'}, 2 * (j - 1) - 1 ≤ outDeg (D.induce W') u := by
        intro u
        let uW : {v : V // v ∈ W} := ⟨u.1, hW'sub u.2⟩
        have hsub : (Finset.univ.filter fun w : {v : V // v ∈ W} => (D.induce W).adj uW w) ⊆
            ((Finset.univ.filter fun w : {v : V // v ∈ W'} => (D.induce W').adj u w).image
              (fun w => (⟨w.1, hW'sub w.2⟩ : {v : V // v ∈ W}))) ∪ {x, y} := by
          intro w hw
          have huw : D.adj u.1 w.1 := (Finset.mem_filter.mp hw).2
          by_cases hwx : w = x
          · simp [hwx]
          · by_cases hwy : w = y
            · simp [hwy]
            · have hwW' : w.1 ∈ W' :=
                Finset.mem_erase.mpr ⟨fun h => hwy (Subtype.ext h),
                  Finset.mem_erase.mpr ⟨fun h => hwx (Subtype.ext h), w.2⟩⟩
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨w.1, hwW'⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, Subtype.ext rfl⟩)
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have himg_inj : Function.Injective (fun w : {v : V // v ∈ W'} => (⟨w.1, hW'sub w.2⟩ : {v : V // v ∈ W})) :=
          fun _ _ h => by have hv := congrArg Subtype.val h; exact Subtype.ext hv
        rw [Finset.card_image_of_injective _ himg_inj] at hc
        have hpair : ({x, y} : Finset {v : V // v ∈ W}).card ≤ 2 := Finset.card_le_two
        have hjW := hdegW uW
        change 2 * j - 1 ≤ (Finset.univ.filter fun w : {v : V // v ∈ W} => (D.induce W).adj uW w).card at hjW
        change 2 * (j - 1) - 1 ≤ (Finset.univ.filter fun w : {v : V // v ∈ W'} => (D.induce W').adj u w).card
        omega
      have hnoW' : ¬ HasKDisjointDirCycles (D.induce W') (j - 1) := by
        intro h
        obtain ⟨C', hC'_cyc, hC'_disj⟩ := h
        let liftC : List {v : V // v ∈ W'} → List {v : V // v ∈ W} :=
          List.map fun z => ⟨z.1, hW'sub z.2⟩
        have hwalk_l : ∀ l : List {v : V // v ∈ W'},
            IsDirWalk (D.induce W') l → IsDirWalk (D.induce W) (liftC l) := by
          intro l; induction l with
          | nil => intro _; trivial
          | cons a t ih => cases t with | nil => intro _; trivial | cons b r => intro hw; exact ⟨hw.1, ih hw.2⟩
        have hinj : Function.Injective (fun z : {v : V // v ∈ W'} => (⟨z.1, hW'sub z.2⟩ : {v : V // v ∈ W})) :=
          fun _ _ h => by have hv := congrArg Subtype.val h; exact Subtype.ext hv
        let C : Fin j → List {v : V // v ∈ W} := fun i =>
          if hlt : i.val < j - 1 then liftC (C' ⟨i.val, hlt⟩) else [x, y]
        refine hnoW ⟨C, fun i => ?_, fun i₁ i₂ hne z hz₁ hz₂ => ?_⟩
        · dsimp only [C]
          split_ifs with hlt
          · rcases hC'_cyc ⟨i.val, hlt⟩ with ⟨hne', hnd', hw', hcl'⟩
            refine ⟨by intro hm; exact hne' (List.map_eq_nil_iff.mp hm), hnd'.map hinj,
              hwalk_l _ hw', ?_⟩
            change D.adj _ _
            rw [List.getLast_map, List.head_map]; exact hcl'
          · exact isDirCycle_digon hxy hyx
        · dsimp only [C] at hz₁ hz₂
          split_ifs at hz₁ hz₂ with h1 h2 h2
          · rcases List.mem_map.mp hz₁ with ⟨a, ha, rfl⟩
            rcases List.mem_map.mp hz₂ with ⟨b, hb, heq⟩
            have hne' : (⟨i₁.val, h1⟩ : Fin (j - 1)) ≠ ⟨i₂.val, h2⟩ := fun h => by
              have hv := congrArg Fin.val h; exact hne (Fin.ext hv)
            exact hC'_disj _ _ hne' a ha (hinj heq ▸ hb)
          · rcases List.mem_map.mp hz₁ with ⟨a, _, rfl⟩
            have hmem : a.1 = x.1 ∨ a.1 = y.1 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₂
              exact hz₂.elim (fun h => Or.inl (congrArg Subtype.val h))
                (fun h => Or.inr (congrArg Subtype.val h))
            have haW' := a.2
            rcases hmem with hx' | hy'
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp haW').2).1 hx'
            · exact (Finset.mem_erase.mp haW').1 hy'
          · rcases List.mem_map.mp hz₂ with ⟨a, _, rfl⟩
            have hmem : a.1 = x.1 ∨ a.1 = y.1 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz₁
              exact hz₁.elim (fun h => Or.inl (congrArg Subtype.val h))
                (fun h => Or.inr (congrArg Subtype.val h))
            have haW' := a.2
            rcases hmem with hx' | hy'
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp haW').2).1 hx'
            · exact (Finset.mem_erase.mp haW').1 hy'
          · exact hne (Fin.ext (by omega))
      obtain ⟨j', hj'4, hj'le, W'', hW''card, hW''ge, hori'', hedge''⟩ :=
        ih (j - 1) (by omega) (by omega) (by omega) W' hW'card hdegW' hnoW'
      exact ⟨j', hj'4, by omega, W'', hW''card, hW''ge, hori'', hedge''⟩

/-- **Astra #131 `B1` Part 2 (All-`k` Necessary Minor Obstruction):**
If `δ⁺(D) ≥ 2 * k - 1` (`k ≥ 1`) yet `¬ HasKDisjointDirCycles D k`, then there exist `4 ≤ j ≤ k`,
`N > 0`, and a digraph `H : Digraph (Fin N)` such that:
- `HasMinor (underlyingGraph D) (underlyingGraph H)`,
- `H` is strongly connected, arc-dominated, oriented, and `(2 * j - 1)`-out-regular,
- `¬ HasKDisjointDirCycles H j`,
- `3 ≤ directedGirth H`,
- `∀ v, directedGirth H ≤ inDeg H v` and `∀ v, 2 * j - 1 + directedGirth H ≤ undirDeg (underlyingGraph H) v`
  (hence `10 ≤ undirDeg (underlyingGraph H) v`),
- every open neighborhood of `underlyingGraph H` contains an undirected cycle,
- `4 * j - 1 ≤ N ≤ (j - 1) * ((2 * j - 1) * (2 * j - 2) + 1)`. -/
theorem bt_allK_minor_obstruction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v)
    (hno : ¬ HasKDisjointDirCycles D k) :
    ∃ (j N : ℕ) (_ : 0 < N) (H : Digraph (Fin N)),
      4 ≤ j ∧ j ≤ k ∧
      HasMinor (underlyingGraph D) (underlyingGraph H) ∧
      H.IsStronglyConnected ∧
      IsArcDominated H ∧
      IsOriented H ∧
      (∀ v : Fin N, outDeg H v = 2 * j - 1) ∧
      ¬ HasKDisjointDirCycles H j ∧
      3 ≤ directedGirth H ∧
      (∀ v : Fin N, directedGirth H ≤ inDeg H v) ∧
      (∀ v : Fin N, 2 * j - 1 + directedGirth H ≤ undirDeg (underlyingGraph H) v) ∧
      (∀ v : Fin N, ∃ len : ℕ,
        HasUndirCycleOfLen ((underlyingGraph H).induce {u : Fin N | (underlyingGraph H).Adj v u}) len) ∧
      4 * j - 1 ≤ N ∧
      N ≤ (j - 1) * ((2 * j - 1) * (2 * j - 2) + 1) := by
  let Valid (N m : ℕ) : Prop :=
    0 < N ∧ ∃ (j : ℕ) (H : Digraph (Fin N)),
      1 ≤ j ∧ j ≤ k ∧
      HasMinor (underlyingGraph D) (underlyingGraph H) ∧
      (∀ v : Fin N, 2 * j - 1 ≤ outDeg H v) ∧
      ¬ HasKDisjointDirCycles H j ∧
      (arcFinset H).card = m
  -- Existence: transport `D` to `Fin (Fintype.card V)`.
  have hexN : ∃ N : ℕ, ∃ m : ℕ, Valid N m := by
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let D₀ : Digraph (Fin (Fintype.card V)) := D.comap e
    have hminor0 : HasMinor (underlyingGraph D) (underlyingGraph D₀) := by
      refine ⟨fun i => {e i}, fun i => Finset.singleton_nonempty _,
        fun _ _ h => Finset.disjoint_singleton.mpr (fun heq => h (e.injective heq)),
        fun i => ?_, fun i j hij => ⟨e i, Finset.mem_singleton_self _, e j, Finset.mem_singleton_self _, hij⟩⟩
      have : Nonempty (({e i} : Finset V) : Set V) := ⟨⟨e i, Finset.mem_singleton_self _⟩⟩
      refine ⟨fun p q => ?_⟩
      have : p = q := Subtype.ext ((Finset.mem_singleton.mp p.2).trans (Finset.mem_singleton.mp q.2).symm)
      rw [this]
    have hdeg0 : ∀ i : Fin (Fintype.card V), 2 * k - 1 ≤ outDeg D₀ i := fun i => by
      have heq : outDeg D₀ i = outDeg D (e i) := by
        refine Finset.card_bij (fun w _ => e w)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => e.injective h)
          (fun w hw => ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [D₀, Digraph.comap] using (Finset.mem_filter.mp hw).2⟩, e.apply_symm_apply w⟩)
      rw [heq]; exact hdeg (e i)
    have hno0 : ¬ HasKDisjointDirCycles D₀ k := fun h =>
      hno (hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h)
    exact ⟨Fintype.card V, (arcFinset D₀).card, Fintype.card_pos, k, D₀, hk, le_rfl,
      hminor0, hdeg0, hno0, rfl⟩
  let N := Nat.find hexN
  have hN_spec : ∃ m : ℕ, Valid N m := Nat.find_spec hexN
  let m := Nat.find hN_spec
  have hN_min : ∀ N' < N, ∀ m', ¬ Valid N' m' := fun N' hlt m' hv =>
    Nat.find_min hexN hlt ⟨m', hv⟩
  have hm_min : ∀ m' < m, ¬ Valid N m' := fun m' hlt hv =>
    Nat.find_min hN_spec hlt hv
  obtain ⟨hN_pos, j, H, hj1, hjk, hminor, hdegH, hnoH, hmH⟩ := Nat.find_spec hN_spec
  have : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  -- Helper to contradict `hN_min` from any failure on a finite type `W` with `0 < |W| < N`.
  have hcontra_small : ∀ {W : Type} [Fintype W] [DecidableEq W] (H' : Digraph W) (j' : ℕ),
      0 < Fintype.card W → Fintype.card W < N →
      1 ≤ j' → j' ≤ k →
      HasMinor (underlyingGraph H) (underlyingGraph H') →
      (∀ w : W, 2 * j' - 1 ≤ outDeg H' w) →
      ¬ HasKDisjointDirCycles H' j' → False := by
    intro W _ _ H' j' hWpos hWlt hj'1 hj'k hmHH' hdeg' hno'
    let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    let H'' := H'.comap e
    have hiso : underlyingGraph H'' ≃g underlyingGraph H' := ⟨e, fun {_ _} => Iff.rfl⟩
    have hm1 : HasMinor (underlyingGraph H) (underlyingGraph H'') := by
      refine hasMinor_trans hmHH' ⟨fun i => {e i}, fun i => Finset.singleton_nonempty _,
        fun _ _ h => Finset.disjoint_singleton.mpr (fun heq => h (e.injective heq)),
        fun i => ?_, fun a b hab => ⟨e a, Finset.mem_singleton_self _, e b, Finset.mem_singleton_self _, hab⟩⟩
      have : Nonempty (({e i} : Finset W) : Set W) := ⟨⟨e i, Finset.mem_singleton_self _⟩⟩
      refine ⟨fun p q => ?_⟩
      have : p = q := Subtype.ext ((Finset.mem_singleton.mp p.2).trans (Finset.mem_singleton.mp q.2).symm)
      rw [this]
    have hmD : HasMinor (underlyingGraph D) (underlyingGraph H'') := hasMinor_trans hminor hm1
    have hdeg'' : ∀ i, 2 * j' - 1 ≤ outDeg H'' i := fun i => by
      have heq : outDeg H'' i = outDeg H' (e i) := by
        refine Finset.card_bij (fun w _ => e w)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => e.injective h)
          (fun w hw => ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [H'', Digraph.comap] using (Finset.mem_filter.mp hw).2⟩, e.apply_symm_apply w⟩)
      rw [heq]; exact hdeg' (e i)
    have hno'' : ¬ HasKDisjointDirCycles H'' j' := fun h =>
      hno' (hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h)
    exact hN_min (Fintype.card W) hWlt (arcFinset H'').card
      ⟨hWpos, j', H'', hj'1, hj'k, hmD, hdeg'', hno'', rfl⟩
  -- 1. `4 ≤ j` (demands 1, 2, 3 cannot fail).
  have hj4 : 4 ≤ j := by
    by_contra hlt4
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos H hdegH
      exact hnoH ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
    · exact hnoH (bermond_thomassen_k2 H hdegH)
    · exact hnoH (bermond_thomassen_k3 H hdegH)
  -- 2. `H` is strongly connected (else pass to a sink SCC using `exists_sink_scc` and `dirCyclePackNum_eq_sum_sccs`).
  have hsc : H.IsStronglyConnected := by
    obtain ⟨u₀, hu₀_out⟩ := exists_sink_scc H
    let C₀ : SCC H := Quotient.mk (sccSetoid H) u₀
    let S := sccVerts H C₀
    have hSeq : S = scc H u₀ := by
      ext v
      simp only [S, sccVerts, Finset.mem_filter, Finset.mem_univ, true_and, mem_scc_iff, C₀]
      exact ⟨fun h => stronglyReachable_symm (Quotient.exact h),
             fun h => Quotient.sound (stronglyReachable_symm h)⟩
    have hS_ne : S.Nonempty := hSeq ▸ scc_nonempty H u₀
    by_cases hSuniv : S = Finset.univ
    · intro x y
      have hx : x ∈ scc H u₀ := hSeq ▸ (hSuniv ▸ Finset.mem_univ x)
      have hy : y ∈ scc H u₀ := hSeq ▸ (hSuniv ▸ Finset.mem_univ y)
      exact (mem_scc_iff.mp hx).2.trans (mem_scc_iff.mp hy).1
    · exfalso
      have hSlt : Fintype.card {v : Fin N // v ∈ S} < N := by
        rw [Fintype.card_coe]
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSuniv)
        simpa using hlt
      have hSpos : 0 < Fintype.card {v : Fin N // v ∈ S} := by
        rw [Fintype.card_coe]; exact Finset.card_pos.mpr hS_ne
      have hdegS : ∀ v : {v : Fin N // v ∈ S}, 2 * j - 1 ≤ outDeg (H.induce S) v := fun v => by
        have heq : outDeg (H.induce S) v = outDeg H v.1 := by
          refine Finset.card_bij (fun w _ => w.1)
            (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
          have hvw : H.adj v.1 w := (Finset.mem_filter.mp hw).2
          have hwS : w ∈ S := hSeq ▸ hu₀_out v.1 (hSeq ▸ v.2) w hvw
          exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, rfl⟩
        rw [heq]; exact hdegH v.1
      have hnoS : ¬ HasKDisjointDirCycles (H.induce S) j := by
        intro hS_has
        have hle_pack : j ≤ dirCyclePackNum (H.induce S) :=
          (hasDisjointDirCycles_iff_le_packNum (H.induce S) j).mp hS_has
        have hsum_scc := dirCyclePackNum_eq_sum_sccs H
        have hsingle : dirCyclePackNum (H.induce S) ≤ dirCyclePackNum H := by
          rw [hsum_scc]
          exact Finset.single_le_sum (f := fun C : SCC H => dirCyclePackNum (H.induce (sccVerts H C)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ C₀)
        exact hnoH ((hasDisjointDirCycles_iff_le_packNum H j).mpr (hle_pack.trans hsingle))
      exact hcontra_small (H.induce S) j hSpos hSlt hj1 hjk (hasMinor_induce (underlyingGraph H) S) hdegS hnoS
  -- 3. `H` is oriented (else delete a digon and lower demand `j ↦ j - 1`).
  have hori : IsOriented H := by
    intro x y hxy hyx
    have hxy_ne : x ≠ y := fun h => H.loopless x (h ▸ hxy)
    have hN_ge : 2 * j ≤ N := by
      have hsub : (Finset.univ.filter fun u => H.adj x u) ⊆ Finset.univ.erase x := fun u hu =>
        Finset.mem_erase.mpr ⟨fun h => H.loopless x (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hc
      have := hdegH x
      change 2 * j - 1 ≤ (Finset.univ.filter fun u => H.adj x u).card at this
      omega
    let W := Finset.univ \ ({x, y} : Finset (Fin N))
    have hWcard : W.card = N - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hxy_ne]
    have hdegW : ∀ u : {v : Fin N // v ∈ W}, 2 * (j - 1) - 1 ≤ outDeg (H.induce W) u := fun u => by
      have h1 := outDeg_induce_sdiff_ge H {x, y} u
      change outDeg H u.1 - ({x, y} : Finset (Fin N)).card ≤ outDeg (H.induce W) u at h1
      have h2 := hdegH u.1
      rw [Finset.card_pair hxy_ne] at h1
      omega
    have hnoW : ¬ HasKDisjointDirCycles (H.induce W) (j - 1) := by
      intro h
      let M' : Finset (Sym2 (Fin N)) := {s(x, y)}
      have hM' : IsMatching (digonGraph H) M' := by
        refine ⟨Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr ⟨hxy, hyx⟩), fun v => ?_⟩
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [M'])
      have hcov_eq : coveredVerts M' = {x, y} := by
        ext v; simp [coveredVerts, IsCovered, M', Sym2.mem_iff]
      have hWeq : Finset.univ \ coveredVerts M' = W := by rw [hcov_eq]
      have hrest : HasKDisjointDirCycles (H.induce (Finset.univ \ coveredVerts M')) (j - 1) :=
        hWeq.symm ▸ h
      have htot := hasKDisjointDirCycles_add_of_digon_matching hM' hrest
      rw [Finset.card_singleton, show 1 + (j - 1) = j by omega] at htot
      exact hnoH htot
    exact hcontra_small (H.induce W) (j - 1) (by rw [Fintype.card_coe]; omega)
      (by rw [Fintype.card_coe]; omega) (by omega) (by omega)
      (hasMinor_induce (underlyingGraph H) W) hdegW hnoW
  -- 4. `H` is exactly `(2 * j - 1)`-out-regular (by arc-count minimality `hm_min`).
  have hout_reg : ∀ v : Fin N, outDeg H v = 2 * j - 1 := by
    intro v
    have hge := hdegH v
    by_contra hne
    have hgt : 2 * j ≤ outDeg H v := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg H v)
    have hvw : H.adj v w := (Finset.mem_filter.mp hw).2
    let H' := deleteArc H v w
    have hH'_sub : ∀ a b, H'.adj a b → H.adj a b := fun _ _ h => h.1
    have harc' : arcFinset H' = (arcFinset H).erase (v, w) := by
      ext ⟨a, b⟩; simp [arcFinset, H', deleteArc, and_comm]
    have hm_lt : (arcFinset H').card < m := by
      have hmem : (v, w) ∈ arcFinset H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
      rw [harc', Finset.card_erase_of_mem hmem, hmH]
      have hpos : 0 < (arcFinset H).card := Finset.card_pos.mpr ⟨(v, w), hmem⟩
      omega
    have hdeg' : ∀ u : Fin N, 2 * j - 1 ≤ outDeg H' u := fun u => by
      by_cases huv : u = v
      · subst huv
        have heq : (Finset.univ.filter fun x => H'.adj u x) =
            (Finset.univ.filter fun x => H.adj u x).erase w := by
          ext x; simp [H', deleteArc, and_comm]
        unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
        change 2 * j - 1 ≤ outDeg H u - 1; omega
      · have heq : (Finset.univ.filter fun x => H'.adj u x) = Finset.univ.filter fun x => H.adj u x := by
          ext x; simp [H', deleteArc, huv]
        unfold outDeg; rw [heq]; exact hdegH u
    have hminor' : HasMinor (underlyingGraph D) (underlyingGraph H') :=
      hasMinor_trans hminor (hasMinor_of_le_self fun a b hab => hab.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    have hno' : ¬ HasKDisjointDirCycles H' j := fun h => hnoH (hasKDisjointDirCycles_of_subdigraph hH'_sub h)
    exact hm_min (arcFinset H').card hm_lt ⟨hN_pos, j, H', hj1, hjk, hminor', hdeg', hno', rfl⟩
  -- 5. `H` is arc-dominated (via `contractArcOutPruned` and `hasDisjointDirCycles_of_contractArcOutPruned`).
  have hdom : IsArcDominated H := by
    intro x y hxy
    by_contra hno_u
    push Not at hno_u
    let H' := contractArcOutPruned H x y
    have hdeg' : ∀ a : {v : Fin N // v ≠ x}, 2 * j - 1 ≤ outDeg H' a := by
      intro a
      by_cases hay : a.1 = y
      · have hle : outDeg H y ≤ outDeg H' a := by
          refine Finset.card_le_card_of_injOn (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
          · intro w hw
            have hyw : H.adj y w := (Finset.mem_filter.mp hw).2
            have hwx : w ≠ x := fun h => hori x y hxy (h ▸ hyw)
            have hwy : w ≠ y := fun h => H.loopless y (h ▸ hyw)
            simp only [hwx, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
            simp only [hay, ↓reduceIte]; exact hyw
          · intro w₁ hw₁ w₂ hw₂ heq
            have hw₁x : w₁ ≠ x := fun h => hori x y hxy (h ▸ (Finset.mem_filter.mp hw₁).2)
            have hw₂x : w₂ ≠ x := fun h => hori x y hxy (h ▸ (Finset.mem_filter.mp hw₂).2)
            simp only [hw₁x, hw₂x, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
        have := hdegH y; omega
      · have hne_yx : y ≠ x := fun h => H.loopless x (h ▸ hxy)
        let y' : {v : Fin N // v ≠ x} := ⟨y, hne_yx⟩
        have hle : outDeg H a.1 ≤ outDeg H' a := by
          refine Finset.card_le_card_of_injOn (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
          · intro w hw
            have haw : H.adj a.1 w := (Finset.mem_filter.mp hw).2
            by_cases hwx : w = x
            · subst hwx; simp only [↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hay (congrArg Subtype.val h), ?_⟩
              simp only [hay, y', ↓reduceIte]; exact Or.inr haw
            · simp only [hwx, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => H.loopless a.1 (congrArg Subtype.val h ▸ haw), ?_⟩
              by_cases hwy : w = y
              · simp only [hay, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ haw)
              · simp only [hay, hwy, ↓reduceIte]; exact haw
          · intro w₁ hw₁ w₂ hw₂ heq
            have ha1 : H.adj a.1 w₁ := (Finset.mem_filter.mp hw₁).2
            have ha2 : H.adj a.1 w₂ := (Finset.mem_filter.mp hw₂).2
            by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
            · exact h1.trans h2.symm
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hw2y : w₂ = y := (congrArg Subtype.val heq).symm
              exact False.elim (hno_u a.1 (h1 ▸ ha1) (hw2y ▸ ha2))
            · simp only [h1, h2, ↓reduceDIte] at heq
              have hw1y : w₁ = y := congrArg Subtype.val heq
              exact False.elim (hno_u a.1 (h2 ▸ ha2) (hw1y ▸ ha1))
            · simp only [h1, h2, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
        have := hdegH a.1; omega
    have hno' : ¬ HasKDisjointDirCycles H' j := fun h =>
      hnoH (hasDisjointDirCycles_of_contractArcOutPruned hxy h)
    have hcard_sub : Fintype.card {v : Fin N // v ≠ x} = N - 1 := by
      have h1 : Fintype.card {v : Fin N // v ≠ x} + 1 = Fintype.card (Fin N) := by
        simpa [Fintype.card_subtype_compl] using (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin N)))
      rw [Fintype.card_fin] at h1; omega
    have hN2 : 2 ≤ N := by
      have := oriented_card_ge_of_minOutDeg hori hdegH; rw [Fintype.card_fin] at this; omega
    exact hcontra_small H' j (by omega) (by omega) hj1 hjk
      (hasMinor_underlying_contractArcOutPruned hxy) hdeg' hno'
  -- 6. Order lower bound `4 * j - 1 ≤ N`, in-degree `≥ directedGirth H ≥ 3`, shadow degree `≥ 2j - 1 + g`,
  --    open-neighborhood cycles, and Alon upper bound!
  have hN_lb : 4 * j - 1 ≤ N := by
    have h := oriented_card_ge_of_minOutDeg hori hdegH
    rw [Fintype.card_fin] at h; omega
  have hin_ex : ∀ v : Fin N, ∃ u : Fin N, H.adj u v :=
    exists_inNeighbor_of_isStronglyConnected hsc (by rw [Fintype.card_fin]; omega)
  have hex_cyc : ∃ c : List (Fin N), BT.IsDirCycle H c :=
    exists_dirCycle_of_minOutDeg_pos H (fun v => by have := hdegH v; omega)
  have hg3 : 3 ≤ directedGirth H := three_le_directedGirth_of_oriented hori hex_cyc
  have hin_ge_g : ∀ v : Fin N, directedGirth H ≤ inDeg H v := fun v => by
    obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom (hin_ex v)
    have hle_len : directedGirth H ≤ c.length := directedGirth_le_of_isDirCycle hc_ind.1
    have hsub : c.toFinset ⊆ inNeighbors H v := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc_in x (List.mem_toFinset.mp hx)⟩
    have hc_le := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hc_ind.1.2.1] at hc_le
    exact hle_len.trans hc_le
  have hundir_ge : ∀ v : Fin N, 2 * j - 1 + directedGirth H ≤ undirDeg (underlyingGraph H) v := fun v => by
    have hunion : (Finset.univ.filter fun u => (underlyingGraph H).Adj v u) =
        outNeighbors H v ∪ inNeighbors H v := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, outNeighbors, inNeighbors]
      rfl
    have hdisj : Disjoint (outNeighbors H v) (inNeighbors H v) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hori v u (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
    have hcard : undirDeg (underlyingGraph H) v = outDeg H v + inDeg H v := by
      unfold undirDeg
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      rfl
    have h1 := hout_reg v
    have h2 := hin_ge_g v
    omega
  have hopennbr_cyc : ∀ v : Fin N, ∃ len : ℕ,
      HasUndirCycleOfLen ((underlyingGraph H).induce {u : Fin N | (underlyingGraph H).Adj v u}) len := fun v => by
    obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom (hin_ex v)
    exact ⟨c.length, hasUndirCycle_openNbr_of_inNbr_dirCycle hc_ind.1
      (oriented_dicycle_length_ge_three hori hc_ind.1) hc_in⟩
  have hN_ub : N ≤ (j - 1) * ((2 * j - 1) * (2 * j - 2) + 1) := by
    have h := alon_arcDominated_order_bound hN_pos hj1 H hdom hin_ex (fun v => (hout_reg v).le) hnoH
    have hsub : 2 * j - 1 - 1 = 2 * j - 2 := by omega
    rwa [hsub] at h
  exact ⟨j, N, hN_pos, H, hj4, hjk, hminor, hsc, hdom, hori, hout_reg, hnoH,
    hg3, hin_ge_g, hundir_ge, hopennbr_cyc, hN_lb, hN_ub⟩

/-- **Astra #131 `B1` Combined Theorem (`bt_allK_obstruction`):**
If `δ⁺(D) ≥ 2 * k - 1` (`k ≥ 1`) yet `¬ HasKDisjointDirCycles D k` (digons allowed), then BOTH:
1. Some induced undirected shadow on `m = |V| - 2*(k - j) ≥ 4*j - 1` vertices (`4 ≤ j ≤ k`) has
   at least `(2 * j - 1) * m ≥ 7 * m` edges; AND
2. Some minor of `underlyingGraph D` is the shadow of a strongly connected, arc-dominated, oriented,
   `(2 * j' - 1)`-out-regular digraph `H` (`4 ≤ j' ≤ k`) with `¬ HasKDisjointDirCycles H j'`,
   directed girth `g ≥ 3`, minimum shadow degree `≥ 2 * j' - 1 + g ≥ 10`, every open neighborhood
   containing a cycle, and `4 * j' - 1 ≤ N ≤ (j' - 1) * ((2 * j' - 1) * (2 * j' - 2) + 1)`. -/
theorem bt_allK_obstruction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v)
    (hno : ¬ HasKDisjointDirCycles D k) :
    (∃ j : ℕ, 4 ≤ j ∧ j ≤ k ∧ ∃ W : Finset V,
      W.card = Fintype.card V - 2 * (k - j) ∧
      4 * j - 1 ≤ W.card ∧
      IsOriented (D.induce W) ∧
      (2 * j - 1) * W.card ≤ ((underlyingGraph D).induce (W : Set V)).edgeFinset.card) ∧
    (∃ (j N : ℕ) (_ : 0 < N) (H : Digraph (Fin N)),
      4 ≤ j ∧ j ≤ k ∧
      HasMinor (underlyingGraph D) (underlyingGraph H) ∧
      H.IsStronglyConnected ∧
      IsArcDominated H ∧
      IsOriented H ∧
      (∀ v : Fin N, outDeg H v = 2 * j - 1) ∧
      ¬ HasKDisjointDirCycles H j ∧
      3 ≤ directedGirth H ∧
      (∀ v : Fin N, directedGirth H ≤ inDeg H v) ∧
      (∀ v : Fin N, 2 * j - 1 + directedGirth H ≤ undirDeg (underlyingGraph H) v) ∧
      (∀ v : Fin N, ∃ len : ℕ,
        HasUndirCycleOfLen ((underlyingGraph H).induce {u : Fin N | (underlyingGraph H).Adj v u}) len) ∧
      4 * j - 1 ≤ N ∧
      N ≤ (j - 1) * ((2 * j - 1) * (2 * j - 2) + 1)) :=
  ⟨bt_allK_induced_obstruction D hk hdeg hno, bt_allK_minor_obstruction D hk hdeg hno⟩

end BootstrapAndObstruction

/-! ## Section 3: Unconditional All-`k` Closures (Arbitrary Digons Allowed), `k = 4` Anatomy, & Sharp Toroidal Three-Digon Theorem -/

section AllKClosuresAndK4Anatomy

/-! ### 3.1 `MAD < 14`, Small Order `|V| ≤ 2k + 6`, Euler Genus `γ ≤ 21`, & Orientable `CombMap` Genus `g ≤ 10` -/

/-- **All-`k` `MAD < 14` Bermond–Thomassen Closure (Arbitrary Digons Allowed):**
If every nonempty induced undirected shadow of `D` satisfies `|E(U(D)[W])| < 7 * |W|`
(equivalently `MAD(U(D)) < 14`), then `D` satisfies Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_of_mad_lt_fourteen {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V)
    (hmad : ∀ W : Finset V, W.Nonempty → ((underlyingGraph D).induce (W : Set V)).edgeFinset.card < 7 * W.card)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  by_contra hno
  obtain ⟨j, hj4, _, W, _, hWge, _, hedge⟩ := bt_allK_induced_obstruction D hk hdeg hno
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hlt := hmad W hWne
  have h7 : 7 * W.card ≤ (2 * j - 1) * W.card := Nat.mul_le_mul_right W.card (by omega)
  omega

/-- **All-`k` Small-Order (`|V| ≤ 2k + 6`) Bermond–Thomassen Closure (Arbitrary Digons Allowed):**
Every finite nonempty loopless digraph on at most `2 * k + 6` vertices with `δ⁺(D) ≥ 2 * k - 1`
contains `k` pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_allK_of_card_le_two_k_add_six {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card V ≤ 2 * k + 6)
    (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  by_contra hno
  obtain ⟨j, hj4, hjk, W, hWcard, hWge, _, _⟩ := bt_allK_induced_obstruction D hk hdeg hno
  omega

/-- Euler surface edge bound predicate for Euler genus `γ` (for orientable genus `g`, `γ = 2 * g`):
every induced subgraph on `|W| ≥ 3` vertices satisfies `|E(G[W])| + 6 ≤ 3 * |W| + 3 * γ`. -/
def SatisfiesEulerGenusBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (γ : ℕ) : Prop :=
  ∀ W : Finset V, 3 ≤ W.card → (G.induce (W : Set V)).edgeFinset.card + 6 ≤ 3 * W.card + 3 * γ

/-- **All-`k` Euler Surface Edge-Bound Closure (`γ ≤ 21`, Global Form, Digons Allowed):**
Any finite nonempty loopless digraph whose shadow satisfies the Euler surface edge bound
`3 ≤ |V| → |E(U(D))| + 6 ≤ 3 * |V| + 3 * γ` with `γ ≤ 21` satisfies Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_of_eulerSurface_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) {γ : ℕ} (hγ : γ ≤ 21)
    (heuler : 3 ≤ Fintype.card V → (underlyingGraph D).edgeFinset.card + 6 ≤ 3 * Fintype.card V + 3 * γ)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  have hedge : (underlyingGraph D).edgeFinset.card < 7 * Fintype.card V := by
    by_cases h14 : Fintype.card V ≤ 14
    · have h2E := two_mul_edgeFinset_card_le_mul_pred (underlyingGraph D)
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      have h13 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * 13 :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · have h15 : 15 ≤ Fintype.card V := by omega
      have hE := heuler (by omega)
      omega
  exact bermond_thomassen_allK_of_edge_lt_seven_mul D hedge hk hdeg

/-- **All-`k` Euler Genus `γ ≤ 21` Closure (Induced Surface-Bound Form, Digons Allowed):**
Every finite nonempty loopless digraph whose shadow obeys `SatisfiesEulerGenusBound (underlyingGraph D) γ`
with `γ ≤ 21` satisfies Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_of_eulerGenus_le_21 {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) {γ : ℕ} (hγ : γ ≤ 21)
    (heuler : SatisfiesEulerGenusBound (underlyingGraph D) γ)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  by_contra hno
  obtain ⟨j, hj4, _, W, _, hWge, _, hedge⟩ := bt_allK_induced_obstruction D hk hdeg hno
  have hE := heuler W (by omega)
  have h7 : 7 * W.card ≤ (2 * j - 1) * W.card := Nat.mul_le_mul_right W.card (by omega)
  omega

private lemma simpleMap_numEdges_eq_card {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) :
    M.numEdges = M.toSimpleGraph.edgeFinset.card := by
  unfold CombMap.numEdges numOrbits
  rw [← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun e : M.Edge =>
    (⟨Quotient.lift (fun d : D => s(M.vertOf d, M.vertOf (M.α d))) (fun x y h => by
      obtain ⟨k, hk⟩ := h
      have hpow : ∀ m : ℤ, (M.α ^ m) x = x ∨ (M.α ^ m) x = M.α x := fun m => by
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

private lemma simpleMap_two_mul_edges_le {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) :
    2 * M.numEdges ≤ M.numVertices * (M.numVertices - 1) := by
  rw [simpleMap_numEdges_eq_card M hS]
  exact two_mul_edgeFinset_card_le_mul_pred M.toSimpleGraph

private lemma map_genus_deleteEdge_le {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) : (M.deleteEdge d₀).genus ≤ M.genus := by
  have h1 := M.euler_poincare_formula
  have h2 := (M.deleteEdge d₀).euler_poincare_formula
  rcases M.deleteEdge_genus_step d₀ with h | h <;> omega

private lemma map_sum_compSub_genus {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) : ∑ c : M.Comp, (M.compSub c).genus = M.genus := by
  have hsum := M.eulerChar_eq_sum_compSub
  have heul := M.euler_poincare_formula
  have hcomp_eul : ∀ c : M.Comp, (M.compSub c).eulerChar = 2 - 2 * ((M.compSub c).genus : ℤ) := by
    intro c
    have := (M.compSub c).euler_poincare_formula
    rw [M.compSub_numComps c] at this
    simpa using this
  have h1 : ∑ c : M.Comp, (M.compSub c).eulerChar =
      ∑ c : M.Comp, (2 - 2 * ((M.compSub c).genus : ℤ)) :=
    Finset.sum_congr rfl fun c _ => hcomp_eul c
  rw [← hsum, heul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at h1
  have h2 : (∑ c : M.Comp, ((M.compSub c).genus : ℤ)) = (M.genus : ℤ) := by
    change 2 * (M.numComps : ℤ) - 2 * (M.genus : ℤ) =
      (M.numComps : ℤ) * 2 - 2 * ∑ c : M.Comp, ((M.compSub c).genus : ℤ) at h1
    linarith
  exact_mod_cast h2

/-- **Lemma BT-Genus (Disconnected-Safe Simple Genus-`g` Edge Bound on `CombMap`):**
Every finite simple combinatorial map `M` (connected or disconnected) with `3 ≤ M.numVertices`
obeys `M.numEdges + 6 ≤ 3 * M.numVertices + 6 * M.genus`. -/
theorem simple_genus_numEdges_le.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsSimpleMap → 3 ≤ M.numVertices →
      M.numEdges + 6 ≤ 3 * M.numVertices + 6 * M.genus := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsSimpleMap → 3 ≤ M.numVertices →
      M.numEdges + 6 ≤ 3 * M.numVertices + 6 * M.genus from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hS hV3
    by_cases hV4 : M.numVertices ≤ 4
    · have hc := simpleMap_two_mul_edges_le M hS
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
        · have hb := M.edge_bound_of_face_deg_ge (g := 3) (M.simple_faceDeg_ge_three hS hmin)
          rw [hconn] at hb
          omega
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := by
            have h1 : d₀ ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, hd₀⟩
            have h2 : M.σ d₀ ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orbitOf_apply M.σ d₀).trans hd₀⟩
            exact Finset.card_le_one.mp (by omega : M.vertexDeg v ≤ 1) _ h2 _ h1
          have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            have := M.deleteEdge_card d₀; omega
          have hE' : (M.deleteEdge d₀).numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
          have hVdrop : (M.deleteEdge d₀).numVertices + 1 ≤ M.numVertices ∧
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
          have hih := ih _ hcard_lt (M.deleteEdge d₀) rfl (M.isSimpleMap_deleteEdge hS d₀) (by omega)
          have hg' := map_genus_deleteEdge_le M d₀
          omega
      · have hpos_c : 1 ≤ M.numComps := by
          obtain ⟨d₀⟩ := hne; exact Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
        have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        have hGsum : ∑ c : M.Comp, (M.compSub c).genus = M.genus := map_sum_compSub_genus M
        have hcomp_bound : ∀ c : M.Comp,
            (M.compSub c).numEdges + 5 ≤ 3 * (M.compSub c).numVertices + 6 * (M.compSub c).genus := by
          intro c
          obtain ⟨dc, hdc⟩ := M.compOf_surjective c
          have hSc := M.isSimpleMap_compSub hS c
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
            have hih := ih _ hlt (M.compSub c) rfl hSc hVc3
            omega
          · have hVc_eq : (M.compSub c).numVertices = 2 := by omega
            have hc := simpleMap_two_mul_edges_le (M.compSub c) hSc
            rw [hVc_eq] at hc; omega
        have hsum_le := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hcomp_bound c
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hEsum, hVsum, hGsum] at hsum_le
        change M.numEdges + M.numComps * 5 ≤ 3 * M.numVertices + 6 * M.genus at hsum_le
        omega

/-- **Corollary BT-Genus10 (All Simple Orientable Maps of Genus `g ≤ 10`, All `k ≥ 1`, Digons Allowed):**
10× topological jump over `BT.bermond_thomassen_allK_toroidal`. -/
theorem bermond_thomassen_allK_genus_le_ten {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hG : M.genus ≤ 10) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : M.Vertex, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  refine bermond_thomassen_allK_of_eulerSurface_edge_bound D (γ := 2 * M.genus) (by omega) ?_ hk hdeg
  intro hV3
  have h1 : (underlyingGraph D).edgeFinset.card ≤ M.numEdges := by
    rw [simpleMap_numEdges_eq_card M hS]
    exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hemb)
  have h2 := simple_genus_numEdges_le M hS hV3
  change M.numEdges + 6 ≤ 3 * Fintype.card M.Vertex + 6 * M.genus at h2
  omega

/-- **Corollary BT-GenusAny (Arbitrary Orientable Genus `g`, Large `k`):**
For EVERY finite simple combinatorial map `M` of arbitrary genus `g`, Bermond–Thomassen holds
unconditionally for every `k ≥ 1` satisfying `k ≤ 3` or `3 * M.genus ≤ 4 * k + 2`. -/
theorem bermond_thomassen_genus_largeK {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hS : M.IsSimpleMap) [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    {k : ℕ} (hk : 1 ≤ k) (hk_cond : k ≤ 3 ∨ 3 * M.genus ≤ 4 * k + 2)
    (hdeg : ∀ v : M.Vertex, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  rcases hk_cond with hle3 | hlarge
  · have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos D hdeg
      exact ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
    · exact bermond_thomassen_k2 D hdeg
    · exact bermond_thomassen_k3 D hdeg
  · by_cases hle3 : k ≤ 3
    · have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨c, hc⟩ := exists_dirCycle_of_minOutDeg_pos D hdeg
        exact ⟨fun _ => c, fun _ => hc, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
      · exact bermond_thomassen_k2 D hdeg
      · exact bermond_thomassen_k3 D hdeg
    · have hn_ge : 2 * k ≤ Fintype.card M.Vertex := by
        let v₀ : M.Vertex := Classical.arbitrary M.Vertex
        have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
        have := hdeg v₀
        change 2 * k - 1 ≤ (Finset.univ.filter fun u => D.adj v₀ u).card at this
        omega
      have h1 : (underlyingGraph D).edgeFinset.card ≤ M.numEdges := by
        rw [simpleMap_numEdges_eq_card M hS]
        exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hemb)
      have hnv : M.numVertices = Fintype.card M.Vertex := rfl
      have h2 := simple_genus_numEdges_le M hS (by omega)
      change M.numEdges + 6 ≤ 3 * Fintype.card M.Vertex + 6 * M.genus at h2
      have hedge : (underlyingGraph D).edgeFinset.card < 7 * Fintype.card M.Vertex := by omega
      exact bermond_thomassen_allK_of_edge_lt_seven_mul D hedge hk hdeg

/-! ### 3.2 Minor Min-Degree `≤ 9`, Tree Decompositions (`tw ≤ 9`), Partial `9`-Trees, `7`-Degenerate, & `≤ 4`-Apex Planar -/

/-- **All-`k` Minor-Min-Degree-`≤ 9` Bermond–Thomassen Closure (Arbitrary Digons Allowed):**
If every nonempty minor of `underlyingGraph D` has a vertex of degree at most `9`, then `D`
satisfies Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_of_minor_minDeg_le_nine {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V)
    (hmin9 : ∀ (N : ℕ), 0 < N → ∀ (H : SimpleGraph (Fin N)),
      HasMinor (underlyingGraph D) H → ∃ v : Fin N, undirDeg H v ≤ 9)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  by_contra hno
  obtain ⟨j, N, hN, H, hj4, _, hminor, _, _, _, _, _, hg3, _, hundir_ge, _, _, _⟩ :=
    bt_allK_minor_obstruction D hk hdeg hno
  obtain ⟨v, hv9⟩ := hmin9 N hN (underlyingGraph H) hminor
  have hv10 := hundir_ge v
  omega

/-- **Minor Closure of Treewidth (`HasTreeDecomp`):**
If `G` admits a tree decomposition of width `≤ w` and `HasMinor G H`, then `H` admits a tree
decomposition of width `≤ w` on the very same host tree. -/
theorem hasTreeDecomp_minor {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {w : ℕ}
    (htd : HasTreeDecomp G w) (hm : HasMinor G H) :
    HasTreeDecomp H w := by
  rcases htd with ⟨T, hFT, tr, bag, htree, hcard, hvcov, hecov, hrun⟩
  rcases hm with ⟨br, hne, hdisj, hconn, hadj⟩
  let bagH : T → Finset W := fun t => Finset.univ.filter fun u : W => (br u ∩ bag t).Nonempty
  refine ⟨T, hFT, tr, bagH, htree, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases hne_bag : (bagH t).Nonempty
    · have hex : ∀ u : W, u ∈ bagH t → ∃ x : V, x ∈ br u ∧ x ∈ bag t := fun u hu => by
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2
        exact ⟨x, Finset.mem_inter.mp hx⟩
      obtain ⟨u₀, hu₀⟩ := hne_bag
      let pick : W → V := fun u =>
        if hu : u ∈ bagH t then (hex u hu).choose else (hex u₀ hu₀).choose
      have hle : (bagH t).card ≤ (bag t).card := by
        refine Finset.card_le_card_of_injOn pick ?_ ?_
        · intro u hu
          have hu' : u ∈ bagH t := hu
          simp only [pick, hu', ↓reduceDIte]
          exact (hex u hu').choose_spec.2
        · intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ bagH t := hu₁
          have hu₂' : u₂ ∈ bagH t := hu₂
          simp only [pick, hu₁', hu₂', ↓reduceDIte] at heq
          by_contra hne_u
          have h1 : (hex u₁ hu₁').choose ∈ br u₁ := (hex u₁ hu₁').choose_spec.1
          have h2 : (hex u₁ hu₁').choose ∈ br u₂ := heq ▸ (hex u₂ hu₂').choose_spec.1
          exact Finset.disjoint_left.mp (hdisj hne_u) h1 h2
      exact hle.trans (hcard t)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_bag, Finset.card_empty]
      exact Nat.zero_le _
  · intro u
    obtain ⟨x, hx⟩ := hne u
    obtain ⟨t, ht⟩ := hvcov x
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ u, x, Finset.mem_inter.mpr ⟨hx, ht⟩⟩⟩
  · intro u₁ u₂ hu
    obtain ⟨x, hx, y, hy, hxy⟩ := hadj u₁ u₂ hu
    obtain ⟨t, hxt, hyt⟩ := hecov x y hxy
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, x, Finset.mem_inter.mpr ⟨hx, hxt⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, y, Finset.mem_inter.mpr ⟨hy, hyt⟩⟩⟩
  · intro u
    obtain ⟨x₀, hx₀⟩ := hne u
    obtain ⟨t₀, ht₀⟩ := hvcov x₀
    have hne_sub : Nonempty {t : T // u ∈ bagH t} :=
      ⟨⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u, x₀, Finset.mem_inter.mpr ⟨hx₀, ht₀⟩⟩⟩⟩
    -- Lift reachability inside `tr.induce {t | x ∈ bag t}` (for any `x ∈ br u`) to `tr.induce {t | u ∈ bagH t}`.
    have hsame_x : ∀ (x : V) (hx : x ∈ br u) (ta tb : T) (hta : x ∈ bag ta) (htb : x ∈ bag tb),
        (tr.induce {t : T | u ∈ bagH t}).Reachable
          ⟨ta, Finset.mem_filter.mpr ⟨Finset.mem_univ u, x, Finset.mem_inter.mpr ⟨hx, hta⟩⟩⟩
          ⟨tb, Finset.mem_filter.mpr ⟨Finset.mem_univ u, x, Finset.mem_inter.mpr ⟨hx, htb⟩⟩⟩ := by
      intro x hx ta tb hta htb
      obtain ⟨pw⟩ := (hrun x) ⟨ta, hta⟩ ⟨tb, htb⟩
      let emb : (tr.induce {t : T | x ∈ bag t}) →g (tr.induce {t : T | u ∈ bagH t}) :=
        ⟨fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ u, x, Finset.mem_inter.mpr ⟨hx, z.2⟩⟩⟩,
         fun h => h⟩
      exact ⟨pw.map emb⟩
    -- Lift any walk in `G.induce (br u)` to reachability in `tr.induce {t | u ∈ bagH t}`.
    have hwalk_reach : ∀ {a b : (br u : Set V)}, (G.induce (br u : Set V)).Walk a b →
        ∀ (ta tb : T) (hta : a.1 ∈ bag ta) (htb : b.1 ∈ bag tb),
          (tr.induce {t : T | u ∈ bagH t}).Reachable
            ⟨ta, Finset.mem_filter.mpr ⟨Finset.mem_univ u, a.1, Finset.mem_inter.mpr ⟨a.2, hta⟩⟩⟩
            ⟨tb, Finset.mem_filter.mpr ⟨Finset.mem_univ u, b.1, Finset.mem_inter.mpr ⟨b.2, htb⟩⟩⟩ := by
      intro a b pw
      induction pw with
      | @nil a =>
        intro ta tb hta htb
        exact hsame_x a.1 a.2 ta tb hta htb
      | @cons a c b hac rest ih =>
        intro ta tb hta htb
        obtain ⟨tm, hma, hmc⟩ := hecov a.1 c.1 hac
        exact (hsame_x a.1 a.2 ta tm hta hma).trans (ih tm tb hmc htb)
    refine @SimpleGraph.Connected.mk _ _ (fun t₁ t₂ => ?_) hne_sub
    obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp t₁.2).2
    obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp t₂.2).2
    rcases Finset.mem_inter.mp hx₁ with ⟨hx₁_br, hx₁_bag⟩
    rcases Finset.mem_inter.mp hx₂ with ⟨hx₂_br, hx₂_bag⟩
    obtain ⟨pw⟩ := (hconn u) ⟨x₁, hx₁_br⟩ ⟨x₂, hx₂_br⟩
    exact hwalk_reach pw t₁.1 t₂.1 hx₁_bag hx₂_bag

/-- Every finite tree on `≥ 2` vertices contains a leaf (a vertex with a unique neighbor). -/
private lemma exists_leaf_of_isTree {T : Type*} [Fintype T] [DecidableEq T]
    {tr : SimpleGraph T} (htree : tr.IsTree) (h2 : 2 ≤ Fintype.card T) :
    ∃ ℓ p : T, ℓ ≠ p ∧ tr.Adj ℓ p ∧ ∀ t : T, tr.Adj ℓ t → t = p := by
  let Lset : Finset ℕ := (Finset.range (Fintype.card T + 1)).filter fun m =>
    ∃ (a b : T) (q : tr.Walk a b), q.IsPath ∧ q.length = m
  have h1_mem : 1 ∈ Lset := by
    have hex : ∃ a b : T, a ≠ b := by
      by_contra hall; push Not at hall
      have : Fintype.card T ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨hall⟩
      omega
    obtain ⟨a, b, hab⟩ := hex
    obtain ⟨pw⟩ := htree.connected a b
    match pw.toPath.val with
    | .nil => exact (hab rfl).elim
    | .cons (v := c) hac _ =>
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a, c,
        SimpleGraph.Walk.cons hac SimpleGraph.Walk.nil, ?_, rfl⟩
      rw [SimpleGraph.Walk.isPath_def]
      simp [tr.ne_of_adj hac]
  obtain ⟨m, hmL, hm_max⟩ := Lset.exists_max_image id ⟨1, h1_mem⟩
  have hm1 : 1 ≤ m := by
    have := hm_max 1 h1_mem
    simpa using this
  obtain ⟨a, b, q, hq_path, hq_len⟩ := (Finset.mem_filter.mp hmL).2
  cases hq : q with
  | nil => subst hq; simp at hq_len; omega
  | @cons _ c _ hac rest =>
    subst hq
    refine ⟨a, c, tr.ne_of_adj hac, hac, fun d had => ?_⟩
    by_contra hdc
    by_cases hdin : d ∈ (SimpleGraph.Walk.cons hac rest).support
    · -- `d` already lies in `rest.support`, closing a cycle in `tr`, contradicting `htree.isAcyclic`!
      have hda : d ≠ a := (tr.ne_of_adj had).symm
      have hd_rest : d ∈ rest.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hdin
        exact hdin.resolve_left hda
      let r : tr.Walk c d := rest.takeUntil d hd_rest
      have hrest_path : rest.IsPath := hq_path.of_cons
      have hr_path : r.IsPath := hrest_path.takeUntil hd_rest
      have ha_not_rest : a ∉ rest.support := by
        have hnd := hq_path.support_nodup
        rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have ha_not_r : a ∉ r.support := fun ha =>
        ha_not_rest (SimpleGraph.Walk.support_takeUntil_subset_support rest hd_rest ha)
      let p : tr.Walk a d := SimpleGraph.Walk.cons hac r
      have hp_path : p.IsPath := hr_path.cons ha_not_r
      let cyc : tr.Walk d d := SimpleGraph.Walk.cons had.symm p
      have hcyc_ne : cyc ≠ SimpleGraph.Walk.nil := by simp [cyc]
      have hda_not_p : s(d, a) ∉ p.edges := by
        simp only [p, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hda h1
          · exact hdc h1
        · intro hmem
          exact ha_not_r (SimpleGraph.Walk.fst_mem_support_of_mem_edges r (by rwa [Sym2.eq_swap] at hmem))
      have hcyc_trail : cyc.IsTrail := by
        rw [SimpleGraph.Walk.isTrail_def]
        exact List.nodup_cons.mpr ⟨hda_not_p, hp_path.edges_nodup⟩
      have hcyc_isCycle : cyc.IsCycle := by
        refine ⟨⟨hcyc_trail, hcyc_ne⟩, ?_⟩
        simpa [cyc, SimpleGraph.Walk.support_cons] using hp_path.support_nodup
      exact htree.isAcyclic cyc hcyc_isCycle
    · -- Prepending `d ~ a` gives a strictly longer path!
      let q' : tr.Walk d b := SimpleGraph.Walk.cons had.symm (SimpleGraph.Walk.cons hac rest)
      have hq'_path : q'.IsPath := hq_path.cons hdin
      have hq'_len_le : q'.length ≤ Fintype.card T := by
        have hnd := hq'_path.support_nodup
        have hcard : q'.support.toFinset.card ≤ Fintype.card T := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hnd, SimpleGraph.Walk.length_support] at hcard
        omega
      have hm1_mem : m + 1 ∈ Lset := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by simp [q', ← hq_len] at hq'_len_le ⊢; omega),
         d, b, q', hq'_path, by simp [q', hq_len]⟩
      have := hm_max (m + 1) hm1_mem
      simp at this

/-- A degree-1 leaf `ℓ` of a graph `tr` can never appear on a simple path whose endpoints differ from `ℓ`. -/
private lemma leaf_not_mem_path_support {T : Type*} {tr : SimpleGraph T} {ℓ p : T}
    (hleaf : ∀ t : T, tr.Adj ℓ t → t = p) :
    ∀ {a b : T} (q : tr.Walk a b), q.IsPath → a ≠ ℓ → b ≠ ℓ → ℓ ∉ q.support := by
  intro a b q
  induction q with
  | nil =>
    intro _ ha _ hmem
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
    exact ha hmem.symm
  | @cons u v b huv rest ih =>
    intro hq hu hb hmem
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact hu rfl
    · by_cases hv : v = ℓ
      · subst hv
        cases rest with
        | nil => exact hb rfl
        | @cons _ w _ hlw rest' =>
          have hup : u = p := hleaf u huv.symm
          have hwp : w = p := hleaf w hlw
          have hnd := hq.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (by simp [hup.trans hwp.symm])
      · exact ih hq.of_cons hv hb hmem'

/-- **Treewidth Degeneracy:** Every finite nonempty simple graph `H` admitting a tree decomposition
of width `≤ w` contains a vertex of degree `≤ w`. -/
theorem hasTreeDecomp_exists_deg_le {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {H : SimpleGraph W} {w : ℕ} (htd : HasTreeDecomp H w) :
    ∃ v : W, undirDeg H v ≤ w := by
  rcases htd with ⟨T, hFT, tr, bag, htree, hcard, hvcov, hecov, hrun⟩
  suffices hind : ∀ (m : ℕ) (T : Type) [Fintype T] [DecidableEq T]
      (tr : SimpleGraph T) (bag : T → Finset W),
      Fintype.card T = m →
      tr.IsTree →
      (∀ t : T, (bag t).card ≤ w + 1) →
      (∀ v : W, ∃ t : T, v ∈ bag t) →
      (∀ u v : W, H.Adj u v → ∃ t : T, u ∈ bag t ∧ v ∈ bag t) →
      (∀ v : W, (tr.induce {t : T | v ∈ bag t}).Connected) →
      ∃ v : W, undirDeg H v ≤ w by
    classical
    exact hind (Fintype.card T) T tr bag rfl htree hcard hvcov hecov hrun
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T _ _ tr bag hm htree hcard hvcov hecov hrun
    by_cases hm1 : m ≤ 1
    · obtain ⟨t₀, _⟩ := hvcov (Classical.arbitrary W)
      have hall_in : ∀ v : W, v ∈ bag t₀ := fun v => by
        obtain ⟨t, ht⟩ := hvcov v
        have hteq : t = t₀ := by
          have : Subsingleton T := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim t t₀
        exact hteq ▸ ht
      let v₀ : W := Classical.arbitrary W
      have hsub : (Finset.univ.filter fun u => H.Adj v₀ u) ⊆ (bag t₀).erase v₀ := fun u hu =>
        Finset.mem_erase.mpr ⟨(H.ne_of_adj (Finset.mem_filter.mp hu).2).symm, hall_in u⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (hall_in v₀)] at hc
      have hbt := hcard t₀
      exact ⟨v₀, by unfold undirDeg; omega⟩
    · have h2 : 2 ≤ Fintype.card T := by omega
      obtain ⟨ℓ, p, hℓp, hadj_ℓp, hleaf⟩ := exists_leaf_of_isTree htree h2
      by_cases hsub_bag : bag ℓ ⊆ bag p
      · -- Delete leaf `ℓ`: all vertices/edges in `bag ℓ` are already covered by `bag p`.
        let T' := {t : T // t ≠ ℓ}
        let tr' : SimpleGraph T' := tr.induce {t : T | t ≠ ℓ}
        let bag' : T' → Finset W := fun t => bag t.1
        have hcard_T' : Fintype.card T' < m := by
          have h1 : Fintype.card T' + 1 = Fintype.card T := by
            simpa [T', Fintype.card_subtype_compl] using (Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card T))
          omega
        -- Helper: pull any `tr`-walk avoiding `ℓ` back to `tr'`.
        have hpull : ∀ {a b : T} (q : tr.Walk a b), ℓ ∉ q.support →
            ∀ (ha : a ≠ ℓ) (hb : b ≠ ℓ), tr'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro _ ha hb; exact SimpleGraph.Reachable.refl _
          | @cons u v b huv rest ih =>
            intro hno hu hb
            have hv : v ≠ ℓ := fun h => hno (by
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
              right; rw [← h]; exact SimpleGraph.Walk.start_mem_support rest)
            have hno' : ℓ ∉ rest.support := fun h => hno (List.mem_cons_of_mem u h)
            exact (SimpleGraph.Adj.reachable (show tr'.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)).trans (ih hno' hv hb)
        have htree' : tr'.IsTree := by
          have : Nonempty T' := ⟨⟨p, hℓp.symm⟩⟩
          refine ⟨⟨fun a b => ?_⟩, ?_⟩
          · obtain ⟨q⟩ := htree.connected a.1 b.1
            exact hpull q.toPath.val (leaf_not_mem_path_support hleaf q.toPath.val q.toPath.prop a.2 b.2) a.2 b.2
          · intro v c hc
            let emb : tr' →g tr := ⟨Subtype.val, fun h => h⟩
            exact htree.isAcyclic (c.map emb) (hc.map (f := emb) Subtype.val_injective)
        have hvcov' : ∀ v : W, ∃ t : T', v ∈ bag' t := fun v => by
          obtain ⟨t, ht⟩ := hvcov v
          by_cases htℓ : t = ℓ
          · exact ⟨⟨p, hℓp.symm⟩, hsub_bag (htℓ ▸ ht)⟩
          · exact ⟨⟨t, htℓ⟩, ht⟩
        have hecov' : ∀ u v : W, H.Adj u v → ∃ t : T', u ∈ bag' t ∧ v ∈ bag' t := fun u v huv => by
          obtain ⟨t, hut, hvt⟩ := hecov u v huv
          by_cases htℓ : t = ℓ
          · exact ⟨⟨p, hℓp.symm⟩, hsub_bag (htℓ ▸ hut), hsub_bag (htℓ ▸ hvt)⟩
          · exact ⟨⟨t, htℓ⟩, hut, hvt⟩
        have hrun' : ∀ v : W, (tr'.induce {t : T' | v ∈ bag' t}).Connected := by
          intro v
          obtain ⟨t₀, ht₀⟩ := hvcov' v
          refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) ⟨⟨t₀, ht₀⟩⟩
          obtain ⟨q⟩ := (hrun v) ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
          let qP := q.toPath.val
          have hqP_path : qP.IsPath := q.toPath.prop
          let emb : (tr.induce {t : T | v ∈ bag t}) →g tr := ⟨Subtype.val, fun h => h⟩
          have hmap_path : (qP.map emb).IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
            exact hqP_path.support_nodup.map Subtype.val_injective
          have hno_ℓ : ℓ ∉ (qP.map emb).support :=
            leaf_not_mem_path_support hleaf (qP.map emb) hmap_path a.1.2 b.1.2
          have hpull_sub : ∀ {x y : {t : T // v ∈ bag t}} (r : (tr.induce {t : T | v ∈ bag t}).Walk x y),
              ℓ ∉ (r.map emb).support →
              ∀ (hx : x.1 ≠ ℓ) (hy : y.1 ≠ ℓ),
                (tr'.induce {t : T' | v ∈ bag' t}).Reachable ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩ := by
            intro x y r
            induction r with
            | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
            | @cons x z y hxz rest ih =>
              intro hno hx hy
              have hz : z.1 ≠ ℓ := fun h => hno (by
                simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons]
                right; rw [← h]; exact SimpleGraph.Walk.start_mem_support _)
              have hno' : ℓ ∉ (rest.map emb).support := fun h => hno (List.mem_cons_of_mem _ h)
              exact (SimpleGraph.Adj.reachable
                (show (tr'.induce {t : T' | v ∈ bag' t}).Adj ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨z.1, hz⟩, z.2⟩ from hxz)).trans
                (ih hno' hz hy)
          exact hpull_sub qP hno_ℓ a.1.2 b.1.2
        exact ih (Fintype.card T') hcard_T' T' tr' bag' rfl htree' (fun t => hcard t.1) hvcov' hecov' hrun'
      · -- There exists a vertex `v ∈ bag ℓ \ bag p`; it appears ONLY in `bag ℓ`, so `deg_H(v) ≤ w`!
        rw [Finset.not_subset] at hsub_bag
        obtain ⟨v, hvℓ, hvp⟩ := hsub_bag
        have hv_only : ∀ t : T, v ∈ bag t → t = ℓ := by
          intro t hvt
          by_contra htℓ
          obtain ⟨q⟩ := (hrun v) ⟨ℓ, hvℓ⟩ ⟨t, hvt⟩
          match q with
          | .nil => exact (htℓ rfl).elim
          | .cons (v := z) hℓz _ =>
            have hzp : z.1 = p := hleaf z.1 hℓz
            exact hvp (hzp ▸ z.2)
        have hsub : (Finset.univ.filter fun u => H.Adj v u) ⊆ (bag ℓ).erase v := by
          intro u hu
          have hvu : H.Adj v u := (Finset.mem_filter.mp hu).2
          obtain ⟨t, hvt, hut⟩ := hecov v u hvu
          have htℓ := hv_only t hvt
          exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hvu).symm, htℓ ▸ hut⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hvℓ] at hc
        have hbℓ := hcard ℓ
        exact ⟨v, by unfold undirDeg; omega⟩

/-- **All-`k` Treewidth-`≤ 9` Bermond–Thomassen Closure (Arbitrary Digons Allowed):**
Every finite nonempty loopless digraph whose underlying shadow admits a tree decomposition of
width `≤ 9` satisfies Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_of_hasTreeDecomp_nine {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (htd : HasTreeDecomp (underlyingGraph D) 9)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  refine bermond_thomassen_allK_of_minor_minDeg_le_nine D (fun N hN H hm => ?_) hk hdeg
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact hasTreeDecomp_exists_deg_le (hasTreeDecomp_minor htd hm)

/-- **All-`k` Partial-`9`-Tree Bermond–Thomassen Closure (Arbitrary Digons Allowed):**
Every finite nonempty loopless digraph whose shadow is a partial `9`-tree (`tw ≤ 9`, arbitrary
digons allowed!) satisfies Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_partialNineTree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (h9 : IsPartialKTree (underlyingGraph D) 9)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k :=
  bermond_thomassen_allK_of_hasTreeDecomp_nine D (isPartialKTree_hasTreeDecomp h9) hk hdeg

/-- **All-`k` `7`-Degenerate Bermond–Thomassen Closure (Arbitrary Digons Allowed):**
Every finite nonempty loopless digraph whose shadow is `7`-degenerate satisfies Bermond–Thomassen
for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_sevenDegenerate {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V)
    (hdeg7 : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter ((underlyingGraph D).Adj v)).card ≤ 7)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  have hedge : (underlyingGraph D).edgeFinset.card < 7 * Fintype.card V := by
    let G := underlyingGraph D
    have hpeel : ∀ (m : ℕ) (S : Finset V), S.card = m → 1 ≤ m →
        (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card + 7 ≤ 7 * m := by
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
              exact hab ((Finset.mem_singleton.mp (heS a (Sym2.mem_mk_left _ _))).trans
                (Finset.mem_singleton.mp (heS b (Sym2.mem_mk_right _ _))).symm)
          rw [hemp]; simp
        · obtain ⟨z, hzS, hzdeg⟩ := hdeg7 S (Finset.card_pos.mp (by omega))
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
          have hz_deg' : (S.filter (G.Adj z)).card ≤ 7 := hzdeg
          omega
    have hall := hpeel (Fintype.card V) Finset.univ Finset.card_univ Fintype.card_pos
    have hfilt : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) = G.edgeFinset := by
      ext e; simp
    rw [hfilt] at hall
    change G.edgeFinset.card < 7 * Fintype.card V
    omega
  exact bermond_thomassen_allK_of_edge_lt_seven_mul D hedge hk hdeg

/-- **All-`k` `≤ 4`-Apex `K₅`-Minor-Free Bermond–Thomassen Closure (Arbitrary Digons Allowed):**
If deleting at most `4` apex vertices leaves a `K₅`-minor-free (e.g. planar) graph, then `D`
satisfies Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_apexFourK5MinorFree {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (A : Finset V) (hA : A.card ≤ 4)
    (hfree : K5MinorFree ((underlyingGraph D).induce (Aᶜ : Set V)))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  let G := underlyingGraph D
  set n := Fintype.card V
  set r := A.card
  have hedge : G.edgeFinset.card < 7 * n := by
    by_cases hnr : n ≤ r + 2
    · have h2E : 2 * G.edgeFinset.card ≤ n * (n - 1) := two_mul_edgeFinset_card_le_mul_pred G
      have hpos : 1 ≤ n := Fintype.card_pos
      have : n * (n - 1) ≤ n * 5 := Nat.mul_le_mul_left n (by omega)
      omega
    · -- Split `G.edgeFinset` into edges inside `Aᶜ` (`≤ 3(n - r) - 6`) and edges meeting `A` (`≤ r(n - r) + r(r - 1)/2`).
      let Gc := G.induce (Aᶜ : Set V)
      have hcard_c : Fintype.card {v : V // v ∈ (Aᶜ : Set V)} = n - r := by
        simp [n, r]
      have hEc : Gc.edgeFinset.card ≤ 3 * (n - r) - 6 := by
        have h := k5MinorFree_edgeFinset_card_le hfree (by rw [hcard_c]; omega)
        rwa [hcard_c] at h
      have hinner_c : (innerEdges G Aᶜ).card ≤ Gc.edgeFinset.card := by
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [Finset.card_compl]; omega : 0 < Aᶜ.card)
        let x0c : {v : V // v ∈ (Aᶜ : Set V)} := ⟨x₀, Finset.mem_compl.mp hx₀⟩
        refine Finset.card_le_card_of_injOn (fun e =>
          if h : ∀ v ∈ e, v ∈ (Aᶜ : Set V) then
            e.pmap (fun v hv => ⟨v, hv⟩) h
          else s(x0c, x0c)) ?_ ?_
        · intro e he
          have ⟨heG, heAc⟩ := mem_innerEdges.mp he
          have heAc' : ∀ v ∈ e, v ∈ (Aᶜ : Set V) := fun v hv => Finset.mem_compl.mp (heAc v hv)
          dsimp only
          split_ifs
          induction e using Sym2.ind with
          | h u v =>
            have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
            exact SimpleGraph.mem_edgeFinset.mpr huv
        · intro e₁ he₁ e₂ he₂ heq
          have h1 : ∀ v ∈ e₁, v ∈ (Aᶜ : Set V) := fun v hv => Finset.mem_compl.mp ((mem_innerEdges.mp he₁).2 v hv)
          have h2 : ∀ v ∈ e₂, v ∈ (Aᶜ : Set V) := fun v hv => Finset.mem_compl.mp ((mem_innerEdges.mp he₂).2 v hv)
          dsimp only at heq
          split_ifs at heq
          have hmap := congrArg (Sym2.map Subtype.val) heq
          simpa using hmap
      have hsum_deg_A : ∑ v ∈ A, G.degree v ≤ r * (n - 1) := by
        calc ∑ v ∈ A, G.degree v ≤ ∑ _v ∈ A, (n - 1) := Finset.sum_le_sum fun v _ => by
              have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
                Finset.mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w).mp hw)).symm,
                  Finset.mem_univ w⟩
              have hc := Finset.card_le_card hsub
              rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
                Finset.card_univ] at hc
              exact hc
          _ = r * (n - 1) := by simp [r]
      have hhsA : 2 * (innerEdges G A).card + (cutEdges G A).card = ∑ v ∈ A, G.degree v := by
        have h := sum_incident_eq_two_inner_add_cut G A (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
        have hdeg_inc : ∀ v : V, (incidentEdges G v).card = G.degree v := fun v => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun e he =>
            if h : ∃ w, e = s(v, w) then h.choose else v) ?_ ?_ ?_
          · intro e he
            rcases mem_incidentEdges.mp he with ⟨heG, hve⟩
            have hex : ∃ w, e = s(v, w) := by
              induction e using Sym2.ind with
              | h a b =>
                rcases Sym2.mem_iff.mp hve with rfl | rfl
                · exact ⟨b, rfl⟩
                · exact ⟨a, Sym2.eq_swap⟩
            simp only [hex, ↓reduceDIte]
            have hadj : G.Adj v hex.choose := SimpleGraph.mem_edgeFinset.mp (hex.choose_spec ▸ heG)
            exact (SimpleGraph.mem_neighborFinset G v _).mpr hadj
          · intro e₁ he₁ e₂ he₂ heq
            rcases mem_incidentEdges.mp he₁ with ⟨_, hv1⟩
            rcases mem_incidentEdges.mp he₂ with ⟨_, hv2⟩
            have h1 : ∃ w, e₁ = s(v, w) := by
              induction e₁ using Sym2.ind with
              | h a b => rcases Sym2.mem_iff.mp hv1 with rfl | rfl; exact ⟨b, rfl⟩; exact ⟨a, Sym2.eq_swap⟩
            have h2 : ∃ w, e₂ = s(v, w) := by
              induction e₂ using Sym2.ind with
              | h a b => rcases Sym2.mem_iff.mp hv2 with rfl | rfl; exact ⟨b, rfl⟩; exact ⟨a, Sym2.eq_swap⟩
            simp only [h1, h2, ↓reduceDIte] at heq
            rw [h1.choose_spec, h2.choose_spec, heq]
          · intro w hw
            have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
            refine ⟨s(v, w), mem_incidentEdges.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hvw, Sym2.mem_mk_left _ _⟩, ?_⟩
            have h1 : ∃ w', s(v, w) = s(v, w') := ⟨w, rfl⟩
            simp only [h1, ↓reduceDIte]
            rcases Sym2.eq_iff.mp h1.choose_spec with ⟨_, h⟩ | ⟨_, h2⟩
            · exact h.symm
            · exact (G.ne_of_adj hvw h2.symm).elim
        rw [Finset.sum_congr rfl fun v _ => hdeg_inc v] at h
        omega
      have hpart : G.edgeFinset ⊆ innerEdges G Aᶜ ∪ (innerEdges G A ∪ cutEdges G A) := by
        intro e he
        induction e using Sym2.ind with
        | h u v =>
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_innerEdges.mpr
              ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_cutEdges.mpr ⟨he, u, hu, v, hv, rfl⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_cutEdges.mpr ⟨he, v, hv, u, hu, Sym2.eq_swap⟩))
          · exact Finset.mem_union_left _ (mem_innerEdges.mpr
              ⟨he, fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›⟩)
      have hle_sum : G.edgeFinset.card ≤ (innerEdges G Aᶜ).card + (innerEdges G A).card + (cutEdges G A).card := by
        have h1 := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le (innerEdges G A) (cutEdges G A)
        omega
      have hr_le : r * (n - 1) ≤ 4 * n := by
        have h1 : r * (n - 1) ≤ 4 * (n - 1) := Nat.mul_le_mul_right (n - 1) hA
        omega
      omega
  exact bermond_thomassen_allK_of_edge_lt_seven_mul D hedge hk hdeg

/-! ### 3.3 Elementary Self-Contained `K₆`-Minor-Free Closure (`c = 3 → K₅`, `c = 6 → K₆`) & Conditional `K₉`-Minor-Free -/

/-- **Neighborhood-Contraction Minor Lemma (Astra #131 `B1`):**
For every positive integer `c ≥ 1` and every finite nonempty simple graph `G` with
`c * |V(G)| ≤ |E(G)|`, there exists a minor `H` of `G` on `Fin N` (`N ≥ 2`) having at least one
edge and such that every edge `{u, v}` of `H` lies in at least `c` triangles (has `≥ c` common
neighbors). -/
theorem exists_minor_every_edge_commonNeighbors_ge {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {c : ℕ} (hc : 1 ≤ c) (hedge : c * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ (N : ℕ) (_ : 0 < N) (H : SimpleGraph (Fin N)),
      HasMinor G H ∧
      H.edgeFinset.Nonempty ∧
      ∀ u v : Fin N, H.Adj u v →
        c ≤ (Finset.univ.filter fun w : Fin N => H.Adj u w ∧ H.Adj v w).card := by
  let Valid (N : ℕ) : Prop :=
    0 < N ∧ ∃ H : SimpleGraph (Fin N), HasMinor G H ∧ c * N ≤ H.edgeFinset.card
  have hex : ∃ N : ℕ, Valid N := by
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let G₀ : SimpleGraph (Fin (Fintype.card V)) :=
      { Adj := fun i j => G.Adj (e i) (e j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun i h => G.loopless.irrefl (e i) h⟩ }
    have hm : HasMinor G G₀ := by
      refine ⟨fun i => {e i}, fun i => Finset.singleton_nonempty _,
        fun _ _ h => Finset.disjoint_singleton.mpr (fun heq => h (e.injective heq)),
        fun i => ?_, fun a b hab => ⟨e a, Finset.mem_singleton_self _, e b, Finset.mem_singleton_self _, hab⟩⟩
      have : Nonempty (({e i} : Finset V) : Set V) := ⟨⟨e i, Finset.mem_singleton_self _⟩⟩
      refine ⟨fun p q => ?_⟩
      have : p = q := Subtype.ext ((Finset.mem_singleton.mp p.2).trans (Finset.mem_singleton.mp q.2).symm)
      rw [this]
    have hEeq : G.edgeFinset.card = G₀.edgeFinset.card := by
      refine Finset.card_bij (fun ed _ => ed.map e.symm)
        (fun ed hed => by
          induction ed using Sym2.ind with
          | h a b => exact SimpleGraph.mem_edgeFinset.mpr (by simpa [G₀] using SimpleGraph.mem_edgeFinset.mp hed))
        (fun _ _ _ _ h => Sym2.map.injective e.symm.injective h)
        (fun ed hed => by
          induction ed using Sym2.ind with
          | h i j =>
            have hij : G₀.Adj i j := (SimpleGraph.mem_edgeFinset (G := G₀)).mp hed
            exact ⟨s(e i, e j), SimpleGraph.mem_edgeFinset.mpr hij, by simp⟩)
    exact ⟨Fintype.card V, Fintype.card_pos, G₀, hm, hEeq ▸ hedge⟩
  let N := Nat.find hex
  obtain ⟨hN_pos, H, hminor, hE_H⟩ := Nat.find_spec hex
  have hN_min : ∀ N' < N, ¬ Valid N' := fun N' hlt => Nat.find_min hex hlt
  have hE_ne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by nlinarith)
  refine ⟨N, hN_pos, H, hminor, hE_ne, fun u v huv => ?_⟩
  by_contra hlt_c
  let CN : Finset (Fin N) := Finset.univ.filter fun w : Fin N => H.Adj u w ∧ H.Adj v w
  have hCN_le : CN.card ≤ c - 1 := by
    change ¬ c ≤ CN.card at hlt_c
    omega
  have huv_ne : u ≠ v := H.ne_of_adj huv
  have hN2 : 2 ≤ N := by
    have hsub : ({u, v} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_pair huv_ne, Finset.card_univ, Fintype.card_fin] at hc2
    exact hc2
  -- Contract edge `{u, v}` by merging `u` into `v` on `{x : Fin N // x ≠ u}`.
  let V' := {x : Fin N // x ≠ u}
  let v' : V' := ⟨v, huv_ne.symm⟩
  let H' : SimpleGraph V' :=
    { Adj := fun a b => a ≠ b ∧
        if a.1 = v then H.Adj v b.1 ∨ H.Adj u b.1
        else if b.1 = v then H.Adj a.1 v ∨ H.Adj a.1 u
        else H.Adj a.1 b.1
      symm := ⟨fun a b ⟨hne, h⟩ => by
        refine ⟨hne.symm, ?_⟩
        by_cases hav : a.1 = v <;> by_cases hbv : b.1 = v
        · exact (hne (Subtype.ext (hav.trans hbv.symm))).elim
        · simp only [hav, hbv, ↓reduceIte] at h ⊢
          exact h.elim (fun h1 => Or.inl h1.symm) (fun h1 => Or.inr h1.symm)
        · simp only [hav, hbv, ↓reduceIte] at h ⊢
          exact h.elim (fun h1 => Or.inl h1.symm) (fun h1 => Or.inr h1.symm)
        · simp only [hav, hbv, ↓reduceIte] at h ⊢
          exact h.symm⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  -- `HasMinor H H'` via branch `{u, v}` at `v'` and `{a.1}` elsewhere.
  have hminor_HH' : HasMinor H H' := by
    let br : V' → Finset (Fin N) := fun a => if a.1 = v then {u, v} else {a.1}
    refine ⟨br, fun a => by dsimp only [br]; split_ifs <;> simp, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [br]
      split_ifs with ha hb hb
      · exact (hab (Subtype.ext (ha.trans hb.symm))).elim
      · rw [Finset.disjoint_right]; intro z hz1 hz2
        rw [Finset.mem_singleton] at hz1; subst hz1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with hzu | hzv; exact b.2 hzu; exact hb hzv
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        rw [Finset.mem_singleton] at hz1; subst hz1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with hzu | hzv; exact a.2 hzu; exact ha hzv
      · exact Finset.disjoint_singleton.mpr (fun h => hab (Subtype.ext h))
    · intro a
      by_cases ha : a.1 = v
      · have hbr : br a = {u, v} := by simp [br, ha]
        rw [hbr]
        refine @SimpleGraph.Connected.mk _ _ (fun p q => ?_) ⟨⟨u, by simp⟩⟩
        have hreach : ∀ z : (({u, v} : Finset (Fin N)) : Set (Fin N)),
            (H.induce (({u, v} : Finset (Fin N)) : Set (Fin N))).Reachable ⟨u, by simp⟩ z := fun z => by
          rcases Finset.mem_insert.mp z.2 with hzu | hzv
          · have : z = ⟨u, by simp⟩ := Subtype.ext hzu; rw [this]
          · have hzv' : z.1 = v := Finset.mem_singleton.mp hzv
            have : z = ⟨v, by simp⟩ := Subtype.ext hzv'
            rw [this]; exact SimpleGraph.Adj.reachable huv
        exact (hreach p).symm.trans (hreach q)
      · have hbr : br a = {a.1} := by simp [br, ha]
        rw [hbr]
        refine @SimpleGraph.Connected.mk _ _ (fun p q => ?_) ⟨⟨a.1, by simp⟩⟩
        have : p = q := Subtype.ext ((Finset.mem_singleton.mp p.2).trans (Finset.mem_singleton.mp q.2).symm)
        rw [this]
    · intro a b ⟨hne, h⟩
      dsimp only [br]
      by_cases hav : a.1 = v <;> by_cases hbv : b.1 = v
      · exact (hne (Subtype.ext (hav.trans hbv.symm))).elim
      · simp only [hav, hbv, ↓reduceIte] at h ⊢
        rcases h with h1 | h2
        · exact ⟨v, by simp, b.1, by simp, h1⟩
        · exact ⟨u, by simp, b.1, by simp, h2⟩
      · simp only [hav, hbv, ↓reduceIte] at h ⊢
        rcases h with h1 | h2
        · exact ⟨a.1, by simp, v, by simp, h1⟩
        · exact ⟨a.1, by simp, u, by simp, h2⟩
      · simp only [hav, hbv, ↓reduceIte] at h ⊢
        exact ⟨a.1, by simp, b.1, by simp, h⟩
  -- Edge count loss: deleting `{s(u, v)} ∪ CN.image (s(u, ·))` leaves edges injecting into `H'.edgeFinset`!
  let Lost : Finset (Sym2 (Fin N)) := insert s(u, v) (CN.image fun w => s(u, w))
  have hLost_card : Lost.card ≤ 1 + CN.card := by
    calc Lost.card ≤ 1 + (CN.image fun w => s(u, w)).card := by
            have h1 : Lost.card ≤ (CN.image fun w => s(u, w)).card + 1 := Finset.card_insert_le _ _
            omega
      _ ≤ 1 + CN.card := Nat.add_le_add_left Finset.card_image_le 1
  let proj : Fin N → V' := fun x => if h : x = u then v' else ⟨x, h⟩
  have hproj_inj_edges : (H.edgeFinset \ Lost).card ≤ H'.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (Sym2.map proj) ?_ ?_
    · intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heH, heNotLost⟩
      induction e using Sym2.ind with
      | h a b =>
        have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp heH
        have hab_ne : a ≠ b := H.ne_of_adj hab
        simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        change H'.Adj (proj a) (proj b)
        by_cases hau : a = u
        · subst hau
          have hbu : b ≠ a := hab_ne.symm
          have hbv : b ≠ v := fun h => heNotLost (by subst h; exact Finset.mem_insert_self _ _)
          have h1 : proj a = v' := by simp [proj]
          have h2 : proj b = ⟨b, hbu⟩ := by simp [proj, hbu]
          rw [h1, h2]
          refine ⟨fun h => hbv (congrArg Subtype.val h).symm, ?_⟩
          simp only [v', ↓reduceIte]; exact Or.inr hab
        · by_cases hbu : b = u
          · subst hbu
            have hav : a ≠ v := fun h => heNotLost (by subst h; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)
            have h1 : proj a = ⟨a, hau⟩ := by simp [proj, hau]
            have h2 : proj b = v' := by simp [proj]
            rw [h1, h2]
            refine ⟨fun h => hav (congrArg Subtype.val h), ?_⟩
            simp only [hav, v', ↓reduceIte]; exact Or.inr hab
          · have h1 : proj a = ⟨a, hau⟩ := by simp [proj, hau]
            have h2 : proj b = ⟨b, hbu⟩ := by simp [proj, hbu]
            rw [h1, h2]
            refine ⟨fun h => hab_ne (congrArg Subtype.val h), ?_⟩
            by_cases hav : a = v
            · simp only [hav, ↓reduceIte]; exact Or.inl (hav ▸ hab)
            · by_cases hbv : b = v
              · simp only [hav, hbv, ↓reduceIte]; exact Or.inl (hbv ▸ hab)
              · simp only [hav, hbv, ↓reduceIte]; exact hab
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_sdiff.mp he₁ with ⟨he₁H, he₁NL⟩
      rcases Finset.mem_sdiff.mp he₂ with ⟨he₂H, he₂NL⟩
      have hne_u_eq : ∀ x y : Fin N, x ≠ u → y ≠ u → proj x = proj y → x = y := by
        intro x y hx hy h
        simp only [proj, hx, hy, ↓reduceDIte] at h
        exact congrArg Subtype.val h
      have hne_u_v : ∀ x : Fin N, x ≠ u → proj x = v' → x = v := by
        intro x hx h
        simp only [proj, hx, ↓reduceDIte] at h
        exact congrArg Subtype.val h
      induction e₁ using Sym2.ind with
      | h a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | h a₂ b₂ =>
          have ha₁b₁ : H.Adj a₁ b₁ := SimpleGraph.mem_edgeFinset.mp he₁H
          have ha₂b₂ : H.Adj a₂ b₂ := SimpleGraph.mem_edgeFinset.mp he₂H
          have hmap : s(proj a₁, proj b₁) = s(proj a₂, proj b₂) := heq
          -- Helper: no edge of `H.edgeFinset \ Lost` can map to the same `Sym2 V'` as an edge incident to `u` unless identical.
          have hno_cross : ∀ x y w : Fin N, H.Adj u x → s(u, x) ∉ Lost →
              H.Adj y w → y ≠ u → w ≠ u → s(proj u, proj x) = s(proj y, proj w) → False := by
            intro x y w hux huxNL hyw hyu hwu hm
            have hxu : x ≠ u := (H.ne_of_adj hux).symm
            have hpu : proj u = v' := by simp [proj]
            rw [hpu, Sym2.eq_iff] at hm
            rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hyv : y = v := hne_u_v y hyu h1.symm
              have hxw : x = w := hne_u_eq x w hxu hwu h2
              subst hyv; subst hxw
              exact huxNL (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hux, hyw⟩, rfl⟩))
            · have hwv : w = v := hne_u_v w hwu h1.symm
              have hxy : x = y := hne_u_eq x y hxu hyu h2
              subst hwv; subst hxy
              exact huxNL (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hux, hyw.symm⟩, rfl⟩))
          by_cases ha₁u : a₁ = u
          · subst ha₁u
            have hb₁u : b₁ ≠ a₁ := (H.ne_of_adj ha₁b₁).symm
            by_cases ha₂u : a₂ = a₁
            · subst ha₂u
              have hb₂u : b₂ ≠ a₂ := (H.ne_of_adj ha₂b₂).symm
              rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
              · rw [hne_u_eq b₁ b₂ hb₁u hb₂u h2]
              · have hb₂v : b₂ = v := hne_u_v b₂ hb₂u (by simpa [proj] using h1.symm)
                exact (he₂NL (by subst hb₂v; exact Finset.mem_insert_self _ _)).elim
            · by_cases hb₂u : b₂ = a₁
              · subst hb₂u
                rw [Sym2.eq_swap (a := proj a₂)] at hmap
                rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                · rw [hne_u_eq b₁ a₂ hb₁u ha₂u h2, Sym2.eq_swap]
                · have ha₂v : a₂ = v := hne_u_v a₂ ha₂u (by simpa [proj] using h1.symm)
                  exact (he₂NL (by subst ha₂v; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)).elim
              · exact (hno_cross b₁ a₂ b₂ ha₁b₁ he₁NL ha₂b₂ ha₂u hb₂u hmap).elim
          · by_cases hb₁u : b₁ = u
            · subst hb₁u
              rw [Sym2.eq_swap (a := proj a₁)] at hmap
              rw [Sym2.eq_swap (a := a₁)] at he₁NL
              by_cases ha₂u : a₂ = b₁
              · subst ha₂u
                have hb₂u : b₂ ≠ a₂ := (H.ne_of_adj ha₂b₂).symm
                rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                · rw [hne_u_eq a₁ b₂ ha₁u hb₂u h2, Sym2.eq_swap]
                · have hb₂v : b₂ = v := hne_u_v b₂ hb₂u (by simpa [proj] using h1.symm)
                  exact (he₂NL (by subst hb₂v; exact Finset.mem_insert_self _ _)).elim
              · by_cases hb₂u : b₂ = b₁
                · subst hb₂u
                  rw [Sym2.eq_swap (a := proj a₂)] at hmap
                  rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                  · rw [hne_u_eq a₁ a₂ ha₁u ha₂u h2]
                  · have ha₂v : a₂ = v := hne_u_v a₂ ha₂u (by simpa [proj] using h1.symm)
                    exact (he₂NL (by subst ha₂v; rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)).elim
                · exact (hno_cross a₁ a₂ b₂ ha₁b₁.symm he₁NL ha₂b₂ ha₂u hb₂u hmap).elim
            · by_cases ha₂u : a₂ = u
              · subst ha₂u
                exact (hno_cross b₂ a₁ b₁ ha₂b₂ he₂NL ha₁b₁ ha₁u hb₁u hmap.symm).elim
              · by_cases hb₂u : b₂ = u
                · subst hb₂u
                  rw [Sym2.eq_swap (a := proj a₂)] at hmap
                  rw [Sym2.eq_swap (a := a₂)] at he₂NL
                  exact (hno_cross a₂ a₁ b₁ ha₂b₂.symm he₂NL ha₁b₁ ha₁u hb₁u hmap.symm).elim
                · rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [hne_u_eq a₁ a₂ ha₁u ha₂u h1, hne_u_eq b₁ b₂ hb₁u hb₂u h2]
                  · rw [hne_u_eq a₁ b₂ ha₁u hb₂u h1, hne_u_eq b₁ a₂ hb₁u ha₂u h2, Sym2.eq_swap]
  have hE'_ge : c * (N - 1) ≤ H'.edgeFinset.card := by
    have hsdiff : H.edgeFinset.card - Lost.card ≤ (H.edgeFinset \ Lost).card :=
      Finset.le_card_sdiff Lost H.edgeFinset
    have hmul : c * (N - 1) + c = c * N := by
      rw [Nat.mul_sub_one]; have : c ≤ c * N := Nat.le_mul_of_pos_right c hN_pos; omega
    have hEH' : c * N ≤ H.edgeFinset.card := hE_H
    omega
  -- Transport `H'` to `Fin (N - 1)` and contradict minimality of `N`!
  have hcard_V' : Fintype.card V' = N - 1 := by
    have h1 : Fintype.card V' + 1 = Fintype.card (Fin N) := by
      simpa [V', Fintype.card_subtype_compl] using (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin N)))
    rw [Fintype.card_fin] at h1; omega
  let e' : Fin (N - 1) ≃ V' := (Fintype.equivFinOfCardEq hcard_V').symm
  let H'' : SimpleGraph (Fin (N - 1)) :=
    { Adj := fun i j => H'.Adj (e' i) (e' j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => H'.loopless.irrefl (e' i) h⟩ }
  have hminor_H'' : HasMinor G H'' := by
    refine hasMinor_trans (hasMinor_trans hminor hminor_HH')
      ⟨fun i => {e' i}, fun i => Finset.singleton_nonempty _,
       fun _ _ h => Finset.disjoint_singleton.mpr (fun heq => h (e'.injective heq)), fun i => ?_,
       fun a b hab => ⟨e' a, Finset.mem_singleton_self _, e' b, Finset.mem_singleton_self _, hab⟩⟩
    have : Nonempty (({e' i} : Finset V') : Set V') := ⟨⟨e' i, Finset.mem_singleton_self _⟩⟩
    refine ⟨fun p q => ?_⟩
    have : p = q := Subtype.ext ((Finset.mem_singleton.mp p.2).trans (Finset.mem_singleton.mp q.2).symm)
    rw [this]
  have hE''_eq : H'.edgeFinset.card = H''.edgeFinset.card := by
    refine Finset.card_bij (fun ed _ => ed.map e'.symm)
      (fun ed hed => by
        induction ed using Sym2.ind with
        | h a b => exact SimpleGraph.mem_edgeFinset.mpr (by simpa [H''] using SimpleGraph.mem_edgeFinset.mp hed))
      (fun _ _ _ _ h => Sym2.map.injective e'.symm.injective h)
      (fun ed hed => by
        induction ed using Sym2.ind with
        | h i j =>
          have hij : H''.Adj i j := (SimpleGraph.mem_edgeFinset (G := H'')).mp hed
          exact ⟨s(e' i, e' j), SimpleGraph.mem_edgeFinset.mpr hij, by simp⟩)
  have hE''_ge : c * (N - 1) ≤ H''.edgeFinset.card := by
    have heq' : H'.edgeFinset.card = H''.edgeFinset.card := by convert hE''_eq
    omega
  exact hN_min (N - 1) (by omega) ⟨by omega, H'', hminor_H'', by convert hE''_ge⟩

/-- **Center-Adjoining Lemma:** If the open neighborhood of `v` in `G` has a `K_t`-minor, then
`G` has a `K_{t + 1}`-minor. -/
theorem hasCompleteMinor_succ_of_openNbr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (v : V) {t : ℕ}
    (hm : HasMinor (G.induce {u : V | G.Adj v u}) (⊤ : SimpleGraph (Fin t))) :
    HasMinor G (⊤ : SimpleGraph (Fin (t + 1))) := by
  rcases hm with ⟨br, hne, hdisj, hconn, hadj⟩
  let br' : Fin (t + 1) → Finset V := fun i =>
    if h : i.val < t then (br ⟨i.val, h⟩).image Subtype.val else {v}
  refine ⟨br', ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [br']
    split_ifs with h
    · exact (hne _).image Subtype.val
    · exact Finset.singleton_nonempty v
  · intro i j hij
    dsimp only [br']
    split_ifs with hi hj hj
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, hb, heq⟩
      have hne' : (⟨i.val, hi⟩ : Fin t) ≠ ⟨j.val, hj⟩ := fun h => by
        have hv := congrArg Fin.val h; exact hij (Fin.ext hv)
      exact Finset.disjoint_left.mp (hdisj hne') ha (Subtype.ext heq ▸ hb)
    · rw [Finset.disjoint_right]; intro x hx1 hx2
      rw [Finset.mem_singleton] at hx1; subst hx1
      rcases Finset.mem_image.mp hx2 with ⟨a, _, ha⟩
      have hax : G.Adj x a.1 := a.2
      rw [ha] at hax
      exact G.loopless.irrefl x hax
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_singleton] at hx1; subst hx1
      rcases Finset.mem_image.mp hx2 with ⟨a, _, ha⟩
      have hax : G.Adj x a.1 := a.2
      rw [ha] at hax
      exact G.loopless.irrefl x hax
    · exact (hij (Fin.ext (by omega))).elim
  · intro i
    by_cases hi : i.val < t
    · have hbr : br' i = (br ⟨i.val, hi⟩).image Subtype.val := by simp [br', hi]
      rw [hbr]
      refine @SimpleGraph.Connected.mk _ _ (fun x y => ?_) (((hne ⟨i.val, hi⟩).image Subtype.val).to_subtype)
      rcases Finset.mem_image.mp x.2 with ⟨a, ha, hx⟩
      rcases Finset.mem_image.mp y.2 with ⟨b, hb, hy⟩
      obtain ⟨pw⟩ := (hconn ⟨i.val, hi⟩) ⟨a, ha⟩ ⟨b, hb⟩
      let emb : ((G.induce {u : V | G.Adj v u}).induce (br ⟨i.val, hi⟩ : Set _)) →g
          (G.induce (((br ⟨i.val, hi⟩).image Subtype.val : Finset V) : Set V)) :=
        ⟨fun z => ⟨z.1.1, Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩⟩, fun h => h⟩
      have hr := (pw.map emb).reachable
      have hx' : emb ⟨a, ha⟩ = x := Subtype.ext hx
      have hy' : emb ⟨b, hb⟩ = y := Subtype.ext hy
      rwa [hx', hy'] at hr
    · have hbr : br' i = {v} := by simp [br', hi]
      rw [hbr]
      refine @SimpleGraph.Connected.mk _ _ (fun x y => ?_) ⟨⟨v, Finset.mem_singleton_self v⟩⟩
      have : x = y := Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
      rw [this]
  · intro i j hij
    have hne_ij : i ≠ j := hij
    dsimp only [br']
    split_ifs with hi hj hj
    · have hne' : (⟨i.val, hi⟩ : Fin t) ≠ ⟨j.val, hj⟩ := fun h => by
        have hv := congrArg Fin.val h; exact hne_ij (Fin.ext hv)
      obtain ⟨a, ha, b, hb, hab⟩ := hadj _ _ hne'
      exact ⟨a.1, Finset.mem_image.mpr ⟨a, ha, rfl⟩, b.1, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hab⟩
    · obtain ⟨a, ha⟩ := hne ⟨i.val, hi⟩
      exact ⟨a.1, Finset.mem_image.mpr ⟨a, ha, rfl⟩, v, Finset.mem_singleton_self v, a.2.symm⟩
    · obtain ⟨b, hb⟩ := hne ⟨j.val, hj⟩
      exact ⟨v, Finset.mem_singleton_self v, b.1, Finset.mem_image.mpr ⟨b, hb, rfl⟩, b.2⟩
    · exact (hne_ij (Fin.ext (by omega))).elim

/-- **Elementary `c = 3 → K₅`-Minor Theorem (Self-Contained via `DirectedTreewidth`):**
Every finite nonempty simple graph `G` with `3 * |V(G)| ≤ |E(G)|` contains a `K₅`-minor. -/
theorem hasK5Minor_of_three_mul_card_le_edges {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hedge : 3 * Fintype.card V ≤ G.edgeFinset.card) :
    HasK5Minor G := by
  obtain ⟨N, _, H, hminor, hE_ne, htri⟩ := exists_minor_every_edge_commonNeighbors_ge G (c := 3) (by omega) hedge
  obtain ⟨e, he⟩ := hE_ne
  induction e using Sym2.ind with
  | h u₀ v₀ =>
    have huv₀ : H.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp he
    let Hu := H.induce {x : Fin N | H.Adj u₀ x}
    have : Nonempty ({x : Fin N | H.Adj u₀ x} : Set (Fin N)) := ⟨⟨v₀, huv₀⟩⟩
    have hdeg3 : ∀ x : {x : Fin N // H.Adj u₀ x}, 3 ≤ undirDeg Hu x := fun x => by
      have h3 := htri u₀ x.1 x.2
      have heq : (Finset.univ.filter fun w : Fin N => H.Adj u₀ w ∧ H.Adj x.1 w).card = undirDeg Hu x := by
        unfold undirDeg
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2.1⟩)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      omega
    have hK4 : HasK4Minor Hu := by
      by_contra hfree
      have hpt2 : IsPartialKTree Hu 2 := k4MinorFree_isPartialTwoTree hfree
      obtain ⟨x, _, hx2⟩ := isPartialKTree_degenerate hpt2 Finset.univ Finset.univ_nonempty
      have hx3 := hdeg3 x
      change (Finset.univ.filter (Hu.Adj x)).card ≤ 2 at hx2
      change 3 ≤ (Finset.univ.filter (Hu.Adj x)).card at hx3
      omega
    exact hasMinor_trans hminor (hasCompleteMinor_succ_of_openNbr u₀ hK4)

/-- **Elementary `c = 6 → K₆`-Minor Theorem (100% Self-Contained):**
Every finite nonempty simple graph `G` with `6 * |V(G)| ≤ |E(G)|` contains a `K₆`-minor. -/
theorem hasK6Minor_of_six_mul_card_le_edges {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (hedge : 6 * Fintype.card V ≤ G.edgeFinset.card) :
    HasMinor G (⊤ : SimpleGraph (Fin 6)) := by
  obtain ⟨N, _, H, hminor, hE_ne, htri⟩ := exists_minor_every_edge_commonNeighbors_ge G (c := 6) (by omega) hedge
  obtain ⟨e, he⟩ := hE_ne
  induction e using Sym2.ind with
  | h u₀ v₀ =>
    have huv₀ : H.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp he
    let Hu := H.induce {x : Fin N | H.Adj u₀ x}
    have : Nonempty ({x : Fin N | H.Adj u₀ x} : Set (Fin N)) := ⟨⟨v₀, huv₀⟩⟩
    have hdeg6 : ∀ x : {x : Fin N // H.Adj u₀ x}, 6 ≤ Hu.degree x := fun x => by
      have h6 := htri u₀ x.1 x.2
      have heq : (Finset.univ.filter fun w : Fin N => H.Adj u₀ w ∧ H.Adj x.1 w).card = Hu.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2.1⟩)
          (fun w hw => (SimpleGraph.mem_neighborFinset Hu x _).mpr (Finset.mem_filter.mp hw).2.2)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun y hy => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
            (SimpleGraph.mem_neighborFinset Hu x y).mp hy⟩, rfl⟩)
      omega
    have h3E : 3 * Fintype.card ({x : Fin N | H.Adj u₀ x} : Set (Fin N)) ≤ Hu.edgeFinset.card := by
      have hhs : ∑ x : ({x : Fin N | H.Adj u₀ x} : Set (Fin N)), Hu.degree x = 2 * Hu.edgeFinset.card := by
        convert Hu.sum_degrees_eq_twice_card_edges
      have hsum : 6 * Fintype.card ({x : Fin N | H.Adj u₀ x} : Set (Fin N)) ≤
          ∑ x : ({x : Fin N | H.Adj u₀ x} : Set (Fin N)), Hu.degree x := by
        calc 6 * Fintype.card ({x : Fin N | H.Adj u₀ x} : Set (Fin N))
            = ∑ _x : ({x : Fin N | H.Adj u₀ x} : Set (Fin N)), 6 := by simp [mul_comm]
          _ ≤ ∑ x : ({x : Fin N | H.Adj u₀ x} : Set (Fin N)), Hu.degree x :=
              Finset.sum_le_sum fun x _ => hdeg6 x
      rw [hhs] at hsum
      omega
    have hK5 : HasK5Minor Hu := hasK5Minor_of_three_mul_card_le_edges Hu h3E
    exact hasMinor_trans hminor (hasCompleteMinor_succ_of_openNbr u₀ hK5)

/-- **Unconditional All-`k` `$K₆$-Minor-Free` Bermond–Thomassen Closure (100% Self-Contained,
Arbitrary Digons Allowed!):** -/
theorem bermond_thomassen_allK_k6MinorFree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hfree : ¬ HasMinor (underlyingGraph D) (⊤ : SimpleGraph (Fin 6)))
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  have hedge : (underlyingGraph D).edgeFinset.card < 7 * Fintype.card V := by
    have hlt6 : (underlyingGraph D).edgeFinset.card < 6 * Fintype.card V := by
      by_contra hge
      exact hfree (hasK6Minor_of_six_mul_card_le_edges (underlyingGraph D) (not_lt.mp hge))
    omega
  exact bermond_thomassen_allK_of_edge_lt_seven_mul D hedge hk hdeg

/-- **Conditional All-`k` `$K₉$-Minor-Free` Bermond–Thomassen Corollary (Song–Thomas 2006):**
Taking the Song–Thomas extremal edge bound `9 ≤ |V| → K₉-minor-free → |E| ≤ 7|V| - 27` as an
explicit theorem hypothesis, every `$K₉$-minor-free` digraph (arbitrary digons allowed!) obeys
Bermond–Thomassen for ALL `k ≥ 1`. -/
theorem bermond_thomassen_allK_k9MinorFree_of_songThomas {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V)
    (hfree : ¬ HasMinor (underlyingGraph D) (⊤ : SimpleGraph (Fin 9)))
    (hSongThomas : 9 ≤ Fintype.card V → ¬ HasMinor (underlyingGraph D) (⊤ : SimpleGraph (Fin 9)) →
      (underlyingGraph D).edgeFinset.card ≤ 7 * Fintype.card V - 27)
    {k : ℕ} (hk : 1 ≤ k) (hdeg : ∀ v : V, 2 * k - 1 ≤ outDeg D v) :
    HasKDisjointDirCycles D k := by
  have hedge : (underlyingGraph D).edgeFinset.card < 7 * Fintype.card V := by
    by_cases h9 : 9 ≤ Fintype.card V
    · have hst := hSongThomas h9 hfree; omega
    · have h2E := two_mul_edgeFinset_card_le_mul_pred (underlyingGraph D)
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      have h7 : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * 7 :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  exact bermond_thomassen_allK_of_edge_lt_seven_mul D hedge hk hdeg

/-! ### 3.4 Bermond–Thomassen `k = 4` with Any Digon & Complete `MinCE_k4` Invariants (`15 ≤ N ≤ 129`) -/

/-- **BT `k = 4` with ANY Digon:**
Every finite nonempty loopless digraph with `δ⁺(D) ≥ 7` that contains at least one digon
`x ↔ y` satisfies `HasKDisjointDirCycles D 4`. -/
theorem bermond_thomassen_k4_of_has_digon {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 7 ≤ outDeg D v)
    (hdig : ∃ x y : V, D.adj x y ∧ D.adj y x) :
    HasKDisjointDirCycles D 4 := by
  obtain ⟨x, y, hxy, hyx⟩ := hdig
  have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
  have hn_ge8 : 8 ≤ Fintype.card V := by
    have hsub : (Finset.univ.filter fun u => D.adj x u) ⊆ Finset.univ.erase x := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => D.loopless x (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hc
    have := hdeg x
    change 7 ≤ (Finset.univ.filter fun u => D.adj x u).card at this
    omega
  let M' : Finset (Sym2 V) := {s(x, y)}
  have hM' : IsMatching (digonGraph D) M' := by
    refine ⟨Finset.singleton_subset_iff.mpr (SimpleGraph.mem_edgeFinset.mpr ⟨hxy, hyx⟩), fun v => ?_⟩
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [M'])
  have hcov : coveredVerts M' = {x, y} := by
    ext v; simp [coveredVerts, IsCovered, M', Sym2.mem_iff]
  let W := Finset.univ \ coveredVerts M'
  have hWcard : W.card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcov, Finset.card_pair hxy_ne]
  have : Nonempty {v : V // v ∈ W} := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    exact ⟨⟨w, hw⟩⟩
  have hdegW : ∀ u : {v : V // v ∈ W}, 5 ≤ outDeg (D.induce W) u := fun u => by
    have h1 := outDeg_induce_sdiff_ge D (coveredVerts M') u
    change outDeg D u.1 - (coveredVerts M').card ≤ outDeg (D.induce W) u at h1
    have hcard_cov : (coveredVerts M').card = 2 := by rw [hcov, Finset.card_pair hxy_ne]
    have h2 := hdeg u.1
    rw [hcard_cov] at h1
    omega
  have h3 := bermond_thomassen_k3 (D.induce W) hdegW
  have h4 := hasKDisjointDirCycles_add_of_digon_matching hM' h3
  simpa [M'] using h4

/-- Complete invariants of a minimal `k = 4` Bermond–Thomassen counterexample (`MinCE_k4`). -/
structure MinCEK4 (N : ℕ) (H : Digraph (Fin N)) : Prop where
  n_pos : 0 < N
  strongly_connected : H.IsStronglyConnected
  out_regular_seven : ∀ v : Fin N, outDeg H v = 7
  oriented : IsOriented H
  arc_dominated : IsArcDominated H
  no_four_cycles : ¬ HasKDisjointDirCycles H 4
  inDeg_ge_three : ∀ v : Fin N, 3 ≤ inDeg H v
  undirDeg_ge_ten : ∀ v : Fin N, 10 ≤ undirDeg (underlyingGraph H) v
  card_ge_fifteen : 15 ≤ N
  card_le_129 : N ≤ 129

/-- **Complete `MinCE_k4` Reduction Theorem:**
Any counterexample `D` to Bermond–Thomassen at `k = 4` (`δ⁺(D) ≥ 7`, `¬ HasKDisjointDirCycles D 4`)
contains a minor `H` on `Fin N` satisfying ALL `MinCEK4` invariants (`7`-out-regular, strongly
connected, oriented, arc-dominated, `δ⁻ ≥ 3`, shadow `δ ≥ 10`, `15 ≤ N ≤ 129`). -/
theorem minCE_k4_obstruction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 7 ≤ outDeg D v)
    (hno : ¬ HasKDisjointDirCycles D 4) :
    ∃ (N : ℕ) (H : Digraph (Fin N)),
      HasMinor (underlyingGraph D) (underlyingGraph H) ∧ MinCEK4 N H := by
  obtain ⟨j, N, hN, H, hj4, hjk, hminor, hsc, hdom, hori, hout_reg, hnoH,
    hg3, hin_ge_g, hundir_ge, _, hN_lb, hN_ub⟩ := bt_allK_minor_obstruction D (k := 4) (by omega) hdeg hno
  have hj_eq : j = 4 := by omega
  subst hj_eq
  refine ⟨N, H, hminor, ⟨hN, hsc, hout_reg, hori, hdom, hnoH,
    fun v => hg3.trans (hin_ge_g v),
    fun v => by have := hundir_ge v; omega,
    by omega, by omega⟩⟩

/-- **External 3-Arc Cycle Dominator in `MinCE_k4` (Neon #113 `BT4-1(7)`):**
In any `MinCEK4 N H`, every induced directed cycle `c` has an external vertex `z ∉ c` sending at
least `3` arcs into `c`. -/
theorem minCE_k4_induced_cycle_dominator {N : ℕ} {H : Digraph (Fin N)} (hCE : MinCEK4 N H)
    {c : List (Fin N)} (hc : IsInducedDirCycle H c) :
    ∃ z : Fin N, z ∉ c ∧ 3 ≤ (c.toFinset.filter fun x => H.adj z x).card := by
  let W : Finset (Fin N) := Finset.univ \ c.toFinset
  have hWne : W.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ v : Fin N, v ∈ c := fun v => by
      have : v ∉ W := by rw [hemp]; simp
      have hv := (Finset.mem_sdiff.not.mp this)
      simp only [Finset.mem_univ, true_and, not_not, List.mem_toFinset] at hv
      exact hv
    have hlen2 : 2 ≤ c.length := dicycle_length_ge_two hc.1
    let v₀ : Fin N := c[0]'(by omega)
    have hsub : (Finset.univ.filter fun w => H.adj v₀ w) ⊆ {c[1 % c.length]'(Nat.mod_lt _ (by omega))} := by
      intro w hw
      have hvw : H.adj v₀ w := (Finset.mem_filter.mp hw).2
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (hall w)
      have hj_eq := hc.2 0 j (by omega) hj hvw
      simp only [Finset.mem_singleton]
      congr 1
    have hle1 : outDeg H v₀ ≤ 1 := by
      unfold outDeg
      exact (Finset.card_le_card hsub).trans (by simp)
    have h7 := hCE.out_regular_seven v₀
    omega
  by_contra hno_dom
  push Not at hno_dom
  have : Nonempty {v : Fin N // v ∈ W} := by
    obtain ⟨w, hw⟩ := hWne; exact ⟨⟨w, hw⟩⟩
  have hdegW : ∀ u : {v : Fin N // v ∈ W}, 5 ≤ outDeg (H.induce W) u := by
    intro u
    have hu_not_c : u.1 ∉ c := fun h => (Finset.mem_sdiff.mp u.2).2 (List.mem_toFinset.mpr h)
    have hle2 : (c.toFinset.filter fun x => H.adj u.1 x).card ≤ 2 := by
      have := hno_dom u.1 hu_not_c; omega
    have hsub : (Finset.univ.filter fun x => H.adj u.1 x) ⊆
        ((Finset.univ.filter fun x : {v : Fin N // v ∈ W} => (H.induce W).adj u x).image Subtype.val) ∪
          (c.toFinset.filter fun x => H.adj u.1 x) := by
      intro x hx
      have hux : H.adj u.1 x := (Finset.mem_filter.mp hx).2
      by_cases hxc : x ∈ c.toFinset
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxc, hux⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxc⟩⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩, rfl⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hcard
    have h7 := hCE.out_regular_seven u.1
    change outDeg H u.1 ≤ outDeg (H.induce W) u + (c.toFinset.filter fun x => H.adj u.1 x).card at hcard
    omega
  obtain ⟨C3, hC3_cyc, hC3_W, hC3_disj⟩ :=
    lift_hasKDisjointDirCycles_from_induce (bermond_thomassen_k3 (H.induce W) hdegW)
  refine hCE.no_four_cycles ⟨fun i => if h : i.val < 3 then C3 ⟨i.val, h⟩ else c, ?_, ?_⟩
  · intro i; dsimp only; split_ifs with h
    · exact hC3_cyc _
    · exact hc.1
  · intro i j hij v hvi hvj
    dsimp only at hvi hvj
    split_ifs at hvi hvj with hi hj hj
    · have hne' : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := fun h => by
        have hv := congrArg Fin.val h; exact hij (Fin.ext hv)
      exact hC3_disj _ _ hne' v hvi hvj
    · exact (Finset.mem_sdiff.mp (hC3_W _ v hvi)).2 (List.mem_toFinset.mpr hvj)
    · exact (Finset.mem_sdiff.mp (hC3_W _ v hvj)).2 (List.mem_toFinset.mpr hvi)
    · exact hij (Fin.ext (by omega))

/-! ### 3.5 Sharp Toroidal `δ⁺ ≥ 5` Three-Digon Theorem & Explicit 42-Dart Toroidal `K₇` Map -/

/-- **Sharp Toroidal `δ⁺ ≥ 5` Three-Digon Theorem (Neon #113):**
Every finite nonempty simple toroidal (`M.genus ≤ 1`) digraph `D` with `δ⁺(D) ≥ 5` contains at
least `3` pairwise vertex-disjoint digons (`3 ≤ matchingNumber (digonGraph D)` and hence
`HasKDisjointDirCycles D 3` via three 2-cycles directly). -/
theorem toroidal_deltaOut_ge_five_three_digons {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hG : M.genus ≤ 1) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    (hdeg : ∀ v : M.Vertex, 5 ≤ outDeg D v) :
    3 ≤ matchingNumber (digonGraph D) ∧ HasKDisjointDirCycles D 3 := by
  set n := Fintype.card M.Vertex
  have hn6 : 6 ≤ n := by
    let v₀ : M.Vertex := Classical.arbitrary M.Vertex
    have hsub : (Finset.univ.filter fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
      Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hc
    have := hdeg v₀
    change 5 ≤ (Finset.univ.filter fun u => D.adj v₀ u).card at this
    omega
  have hU_le : (underlyingGraph D).edgeFinset.card ≤ 3 * n := by
    calc (underlyingGraph D).edgeFinset.card
        ≤ M.toSimpleGraph.edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono hemb)
      _ = M.numEdges := (simpleMap_numEdges_eq_card M hS).symm
      _ ≤ 3 * M.numVertices := simple_toroidal_numEdges_le_three_mul M hG hS
  have harc_lb : 5 * n ≤ (arcFinset D).card := by
    rw [← sum_outDeg_eq_arcFinset_card]
    calc 5 * n = ∑ _v : M.Vertex, 5 := by simp [n, mul_comm]
      _ ≤ ∑ v : M.Vertex, outDeg D v := Finset.sum_le_sum fun v _ => hdeg v
  have hid := arcFinset_card_eq_underlying_add_digon D
  have h2dig : 4 * n ≤ 2 * (digonGraph D).edgeFinset.card := by omega
  have h3 : 3 ≤ matchingNumber (digonGraph D) := by
    by_contra hlt
    have hle2 : matchingNumber (digonGraph D) ≤ 2 := by omega
    have hEG := erdos_gallai_matching_edge_bound (digonGraph D) hle2
    have hmax_lt : max (2 * 2 * (2 * 2 + 1)) (2 * (2 * n - 2 - 1)) < 4 * n :=
      max_lt (by omega) (by omega)
    omega
  exact ⟨h3, hasKDisjointDirCycles_of_digon_matching h3⟩

/-- Complete bidirected digraph `K_n^↔` on `Fin n` (`adj u v ↔ u ≠ v`). -/
def completeBidir (n : ℕ) : Digraph (Fin n) where
  adj u v := u ≠ v
  loopless _ h := h rfl

lemma completeBidir_outDeg (n : ℕ) (v : Fin n) : outDeg (completeBidir n) v = n - 1 := by
  have heq : (Finset.univ.filter fun u : Fin n => (completeBidir n).adj v u) = Finset.univ.erase v := by
    ext u; rw [Finset.mem_filter, Finset.mem_erase]; simp [completeBidir, ne_comm]
  unfold outDeg
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Differences `3^i mod 7` (`[1, 3, 2, 6, 4, 5]`) generating the Heawood 7-vertex toroidal
triangulation of `K₇`. -/
def k7Diff : Fin 6 → Fin 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 5

/-- Fixed-point-free edge involution `α(v, i) = (v + 3^i mod 7, i + 3 mod 6)` on the 42 darts of `K₇`. -/
def k7AlphaFn (d : Fin 7 × Fin 6) : Fin 7 × Fin 6 :=
  (⟨(d.1.val + (k7Diff d.2).val) % 7, Nat.mod_lt _ (by omega)⟩,
   ⟨(d.2.val + 3) % 6, Nat.mod_lt _ (by omega)⟩)

/-- Cyclic vertex rotation `σ(v, i) = (v, i + 1 mod 6)` on the 42 darts of `K₇`. -/
def k7SigmaFn (d : Fin 7 × Fin 6) : Fin 7 × Fin 6 :=
  (d.1, ⟨(d.2.val + 1) % 6, Nat.mod_lt _ (by omega)⟩)

private lemma k7Alpha_invol : ∀ d : Fin 7 × Fin 6, k7AlphaFn (k7AlphaFn d) = d := by decide
private lemma k7Alpha_ne : ∀ d : Fin 7 × Fin 6, k7AlphaFn d ≠ d := by decide
private lemma k7Sigma_inv : ∀ d : Fin 7 × Fin 6,
    k7SigmaFn (d.1, ⟨(d.2.val + 5) % 6, Nat.mod_lt _ (by omega)⟩) = d := by decide
private lemma k7Sigma_inv' : ∀ d : Fin 7 × Fin 6,
    ((k7SigmaFn d).1, ⟨((k7SigmaFn d).2.val + 5) % 6, Nat.mod_lt _ (by omega)⟩) = d := by decide

/-- Explicit 42-dart toroidal triangulation `CombMap (Fin 7 × Fin 6)` of `K₇`
(`V = 7, E = 21, F = 14, C = 1, χ = 0, genus = 1`). -/
def k7TorusMap : CombMap (Fin 7 × Fin 6) where
  α := ⟨k7AlphaFn, k7AlphaFn, k7Alpha_invol, k7Alpha_invol⟩
  σ := ⟨k7SigmaFn, fun d => (d.1, ⟨(d.2.val + 5) % 6, Nat.mod_lt _ (by omega)⟩),
        k7Sigma_inv', k7Sigma_inv⟩
  α_invol := k7Alpha_invol
  α_ne := k7Alpha_ne

private lemma k7_face_order3 :
    ∀ d : Fin 7 × Fin 6, (k7TorusMap.φ ^ 3) d = d ∧ k7TorusMap.φ d ≠ d := by decide

private lemma k7_sigma_pow (v : Fin 7) (i : Fin 6) :
    (k7TorusMap.σ ^ i.val) (v, 0) = (v, i) := by
  fin_cases v <;> fin_cases i <;> decide

private lemma k7_simple_b :
    (∀ d : Fin 7 × Fin 6, d.1 ≠ (k7AlphaFn d).1) ∧
    (∀ d₁ d₂ : Fin 7 × Fin 6, d₁.1 = d₂.1 → (k7AlphaFn d₁).1 = (k7AlphaFn d₂).1 → d₁ = d₂) := by
  decide

private lemma k7_adj_b :
    ∀ u v : Fin 7, u ≠ v → ∃ i : Fin 6, (k7AlphaFn (u, i)).1 = v := by decide

/-- **Sharpness Certificate for Toroidal `δ⁺ ≥ 5` Three-Digon Theorem (`K₇^↔`):**
The 42-dart Heawood torus map `k7TorusMap` is a simple toroidal triangulation (`genus = 1`,
`V = 7`, `E = 21`, `F = 14`, `C = 1`) whose underlying graph is `K₇`, and `completeBidir 7`
has `∀ v, outDeg = 6`, `matchingNumber (digonGraph) = 3`, and `vcycNum = 3`. -/
theorem completeBidirSeven_toroidal_sharp :
    k7TorusMap.genus = 1 ∧
    k7TorusMap.IsSimpleMap ∧
    k7TorusMap.numVertices = 7 ∧
    k7TorusMap.numEdges = 21 ∧
    k7TorusMap.numFaces = 14 ∧
    k7TorusMap.numComps = 1 ∧
    (∀ v : Fin 7, outDeg (completeBidir 7) v = 6) ∧
    matchingNumber (digonGraph (completeBidir 7)) = 3 ∧
    vcycNum (completeBidir 7) = 3 := by
  have hσ_fst : ∀ (k : ℕ) (d : Fin 7 × Fin 6), ((k7TorusMap.σ ^ k) d).1 = d.1 := by
    intro k d; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih
  have hvert_iff : ∀ d₁ d₂ : Fin 7 × Fin 6, k7TorusMap.vertOf d₁ = k7TorusMap.vertOf d₂ ↔ d₁.1 = d₂.1 := by
    intro d₁ d₂
    constructor
    · intro h
      obtain ⟨k, hk⟩ := orbitOf_eq_iff.mp h
      have hpow_fst : ∀ (m : ℤ) (d : Fin 7 × Fin 6), ((k7TorusMap.σ ^ m) d).1 = d.1 := fun m d => by
        induction m using Int.induction_on with
        | zero => rfl
        | succ n ih => rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact ih
        | pred n ih =>
          rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply]
          exact ih
      have := hpow_fst k d₁; rw [hk] at this; exact this.symm
    · intro h
      have h1 : k7TorusMap.vertOf (d₁.1, 0) = k7TorusMap.vertOf d₁ :=
        orbitOf_eq_iff.mpr ⟨(d₁.2.val : ℤ), by simpa [zpow_natCast] using k7_sigma_pow d₁.1 d₁.2⟩
      have h2 : k7TorusMap.vertOf (d₂.1, 0) = k7TorusMap.vertOf d₂ :=
        orbitOf_eq_iff.mpr ⟨(d₂.2.val : ℤ), by simpa [zpow_natCast] using k7_sigma_pow d₂.1 d₂.2⟩
      rw [← h1, ← h2, h]
  have hV : k7TorusMap.numVertices = 7 := by
    unfold CombMap.numVertices numOrbits
    have hbij : Function.Bijective (fun v : Fin 7 => k7TorusMap.vertOf (v, 0)) := by
      refine ⟨fun u v h => (hvert_iff (u, 0) (v, 0)).mp h, fun q => ?_⟩
      obtain ⟨d, rfl⟩ := orbitOf_surjective k7TorusMap.σ q
      exact ⟨d.1, (hvert_iff (d.1, 0) d).mpr rfl⟩
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hE : k7TorusMap.numEdges = 21 := by
    have h := k7TorusMap.two_mul_numEdges_eq_card
    have hcard : Fintype.card (Fin 7 × Fin 6) = 42 := by decide
    omega
  have hF : k7TorusMap.numFaces = 14 := by
    have hsum := k7TorusMap.sum_face_deg_eq_two_edges
    have hdeg3 : ∀ f : k7TorusMap.Face, k7TorusMap.faceDeg f = 3 := by
      intro f
      obtain ⟨d, rfl⟩ := orbitOf_surjective k7TorusMap.φ f
      have h3 := k7_face_order3 d
      have hmem : ∀ x : Fin 7 × Fin 6, orbitOf k7TorusMap.φ x = orbitOf k7TorusMap.φ d ↔
          x = d ∨ x = k7TorusMap.φ d ∨ x = (k7TorusMap.φ ^ 2) d := by
        intro x
        constructor
        · intro hx
          obtain ⟨m, hm⟩ := orbitOf_eq_iff.mp hx.symm
          have hmod3 : ∀ k : ℤ, (k7TorusMap.φ ^ k) d = (k7TorusMap.φ ^ (k % 3).toNat) d := fun k => by
            have hdiv : k = 3 * (k / 3) + k % 3 := by omega
            have hrem_nn : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
            have hpow3 : ∀ q : ℤ, (k7TorusMap.φ ^ (3 * q)) d = d := fun q => by
              induction q using Int.induction_on with
              | zero => simp
              | succ n ih =>
                rw [show 3 * ((n : ℤ) + 1) = 3 + 3 * (n : ℤ) by ring, zpow_add, Equiv.Perm.mul_apply, ih]
                exact h3.1
              | pred n ih =>
                have hinv : (k7TorusMap.φ ^ (-3 : ℤ)) d = d := by
                  have h1 : (k7TorusMap.φ ^ (3 : ℤ)) ((k7TorusMap.φ ^ (-3 : ℤ)) d) = d := by
                    rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp
                  have h2 : (k7TorusMap.φ ^ (3 : ℤ)) d = d := h3.1
                  exact (k7TorusMap.φ ^ (3 : ℤ)).injective (h1.trans h2.symm)
                rw [show 3 * (-(n : ℤ) - 1) = (-3 : ℤ) + 3 * (-(n : ℤ)) by ring, zpow_add,
                  Equiv.Perm.mul_apply, ih, hinv]
            conv_lhs => rw [hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, hpow3]
            rw [← zpow_natCast, Int.toNat_of_nonneg hrem_nn]
          rw [hmod3 m] at hm
          have hlt3 : (m % 3).toNat < 3 := by
            have := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 3); omega
          interval_cases (m % 3).toNat
          · exact Or.inl hm.symm
          · exact Or.inr (Or.inl hm.symm)
          · exact Or.inr (Or.inr hm.symm)
        · rintro (rfl | rfl | rfl)
          · rfl
          · exact orbitOf_apply k7TorusMap.φ d
          · exact orbitOf_eq_iff.mpr ⟨(-2 : ℤ), by
              rw [show (k7TorusMap.φ ^ 2) d = (k7TorusMap.φ ^ (2 : ℤ)) d from rfl,
                ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
      have hset : (Finset.univ.filter fun x => orbitOf k7TorusMap.φ x = orbitOf k7TorusMap.φ d) =
          {d, k7TorusMap.φ d, (k7TorusMap.φ ^ 2) d} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; exact hmem x
      have hne01 : d ≠ k7TorusMap.φ d := h3.2.symm
      have hne02 : d ≠ (k7TorusMap.φ ^ 2) d := fun h => by
        have := congrArg k7TorusMap.φ h
        have h3' : k7TorusMap.φ ((k7TorusMap.φ ^ 2) d) = d := by
          simpa [pow_succ', Equiv.Perm.mul_apply] using h3.1
        rw [h3'] at this; exact h3.2 this
      have hne12 : k7TorusMap.φ d ≠ (k7TorusMap.φ ^ 2) d := fun h =>
        h3.2 (k7TorusMap.φ.injective (by simpa [pow_succ', Equiv.Perm.mul_apply] using h.symm))
      unfold CombMap.faceDeg orbitSize
      have hnotmem : d ∉ ({k7TorusMap.φ d, (k7TorusMap.φ ^ 2) d} : Finset (Fin 7 × Fin 6)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩
      rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_pair hne12]
    rw [Finset.sum_congr rfl fun f _ => hdeg3 f, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    change k7TorusMap.numFaces * 3 = 2 * k7TorusMap.numEdges at hsum
    omega
  have hC : k7TorusMap.numComps = 1 := by
    have hcomp_v : ∀ d₁ d₂ : Fin 7 × Fin 6, d₁.1 = d₂.1 → k7TorusMap.compOf d₁ = k7TorusMap.compOf d₂ := by
      intro d₁ d₂ h
      have hstep : ∀ (k : ℕ) (d : Fin 7 × Fin 6), k7TorusMap.compOf ((k7TorusMap.σ ^ k) d) = k7TorusMap.compOf d := by
        intro k d; induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, k7TorusMap.compOf_σ]; exact ih
      have h1 := hstep d₁.2.val (d₁.1, 0); rw [k7_sigma_pow] at h1
      have h2 := hstep d₂.2.val (d₂.1, 0); rw [k7_sigma_pow] at h2
      rw [h1, h2, h]
    have hall0 : ∀ d : Fin 7 × Fin 6, k7TorusMap.compOf d = k7TorusMap.compOf (0, 0) := by
      intro d
      by_cases hd0 : d.1 = 0
      · exact hcomp_v d (0, 0) hd0
      · obtain ⟨i, hi⟩ := k7_adj_b d.1 0 hd0
        calc k7TorusMap.compOf d = k7TorusMap.compOf (d.1, i) := hcomp_v d (d.1, i) rfl
          _ = k7TorusMap.compOf (k7TorusMap.α (d.1, i)) := (k7TorusMap.compOf_α (d.1, i)).symm
          _ = k7TorusMap.compOf (0, 0) := hcomp_v (k7TorusMap.α (d.1, i)) (0, 0) hi
    exact Fintype.card_eq_one_iff.mpr ⟨k7TorusMap.compOf (0, 0), fun c => by
      obtain ⟨d, rfl⟩ := k7TorusMap.compOf_surjective c
      exact hall0 d⟩
  have hS : k7TorusMap.IsSimpleMap := by
    refine ⟨fun d h => k7_simple_b.1 d ((hvert_iff d (k7TorusMap.α d)).mp h),
      fun d₁ d₂ h1 h2 => k7_simple_b.2 d₁ d₂ ((hvert_iff d₁ d₂).mp h1)
        ((hvert_iff (k7TorusMap.α d₁) (k7TorusMap.α d₂)).mp h2)⟩
  have hgenus : k7TorusMap.genus = 1 := by
    have heul := k7TorusMap.euler_poincare_formula
    unfold CombMap.eulerChar at heul
    omega
  have hout6 : ∀ v : Fin 7, outDeg (completeBidir 7) v = 6 := fun v => completeBidir_outDeg 7 v
  have hmatch_ge3 : 3 ≤ matchingNumber (digonGraph (completeBidir 7)) := by
    let M : Finset (Sym2 (Fin 7)) := {s(0, 1), s(2, 3), s(4, 5)}
    have hM : IsMatching (digonGraph (completeBidir 7)) M := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;>
          exact SimpleGraph.mem_edgeFinset.mpr ⟨Fin.ne_of_val_ne (by decide), Fin.ne_of_val_ne (by decide)⟩
      · intro v
        fin_cases v <;> decide
    have hcard : M.card = 3 := by decide
    exact hcard ▸ hM.card_le_matchingNumber
  have hmatch_le3 : matchingNumber (digonGraph (completeBidir 7)) ≤ 3 := by
    obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching (digonGraph (completeBidir 7))
    have h2 := hM.two_mul_card_le
    rw [Fintype.card_fin] at h2
    omega
  have hvcyc3 : vcycNum (completeBidir 7) = 3 := by
    refine vcycNum_eq_of_le_of_not_succ (hasKDisjointDirCycles_of_digon_matching hmatch_ge3) ?_
    intro h4
    have h2 := hasKDisjointDirCycles_two_mul_le h4
    rw [Fintype.card_fin] at h2
    omega
  exact ⟨hgenus, hS, hV, hE, hF, hC, hout6, by omega, hvcyc3⟩

end AllKClosuresAndK4Anatomy

/-! ## Section 4: Root-Layer Routing Lift (`B2`), Exact Six-Invariant Transfer, High-Girth Oriented BT Equivalence, & Sharpness (`B3`) -/

section HighGirthRoutingAndSharpness

open DATG.Core

/-! ### 4.1 Integral FVS, Cycle Conflict Graph, & Clique-Substitution Invariance of `ϑ` and `ϑ'` -/

/-- A feedback vertex set (directed cycle transversal) of `D`: meets every simple directed cycle. -/
def IsFVS {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ c : List V, BT.IsDirCycle D c → ∃ v ∈ c, v ∈ S

/-- Integral feedback vertex number `h(D) = τ_cyc(D)`. -/
noncomputable def fvsNum {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, IsFVS D S ∧ S.card = m}

lemma fvsNum_le_of_isFVS {V : Type*} [Fintype V] {D : Digraph V} {S : Finset V} (hS : IsFVS D S) :
    fvsNum D ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma exists_isFVS_card_eq_fvsNum {V : Type*} [Fintype V] (D : Digraph V) :
    ∃ S : Finset V, IsFVS D S ∧ S.card = fvsNum D := by
  refine Nat.sInf_mem (s := {m : ℕ | ∃ S : Finset V, IsFVS D S ∧ S.card = m})
    ⟨Fintype.card V, Finset.univ, fun c hc => ⟨c.head hc.choose, List.head_mem _, Finset.mem_univ _⟩,
      Finset.card_univ⟩

/-- Conflict graph of all directed cycle vertex sets (`CyclePacking.CycleSet D`) under vertex
intersection. -/
def cycleConflictGraph {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    SimpleGraph (CyclePacking.CycleSet D) :=
  LovaszTheta.conflictGraph (fun C : CyclePacking.CycleSet D => C.1)

/-- **Clique-Substitution Invariance of Lovász `ϑ` and Schrijver `ϑ'`:**
If `π : W → V` admits a section `ι : V → W` (`π ∘ ι = id`) and distinct `a ≠ b : W` are adjacent
in `G'` iff `π a = π b ∨ G.Adj (π a) (π b)` (each vertex of `G` is replaced by a clique with
complete joins across original edges), then `ϑ(G') = ϑ(G)` and `ϑ'(G') = ϑ'(G)`. -/
theorem theta_cliqueSubst {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (π : W → V) (ι : V → W) (hsec : ∀ v : V, π (ι v) = v)
    (hadj_iff : ∀ a b : W, a ≠ b → (G'.Adj a b ↔ π a = π b ∨ G.Adj (π a) (π b))) :
    LovaszTheta.lovaszTheta G' = LovaszTheta.lovaszTheta G ∧
    LovaszTheta.schrijverTheta G' = LovaszTheta.schrijverTheta G := by
  by_cases hV : Nonempty V
  · have hW : Nonempty W := ⟨ι (Classical.arbitrary V)⟩
    have hι_inj : Function.Injective ι := fun u v h => by
      have := congrArg π h; rwa [hsec u, hsec v] at this
    -- Pushforward `B ↦ P B Pᵀ` preserving primal/Schrijver feasibility and entry sum.
    let pushMat (B : Matrix W W ℝ) : Matrix V V ℝ :=
      Matrix.of fun u v =>
        ∑ a ∈ Finset.univ.filter (fun x : W => π x = u),
          ∑ b ∈ Finset.univ.filter (fun y : W => π y = v), B a b
    have hpush_feas : ∀ (B : Matrix W W ℝ), LovaszTheta.IsPrimalFeasible G' B →
        LovaszTheta.IsPrimalFeasible G (pushMat B) ∧
        (∑ u : V, ∑ v : V, pushMat B u v = ∑ a : W, ∑ b : W, B a b) := by
      intro B hB
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
        refine ⟨?_, fun x => ?_⟩
        · ext u v
          simp only [pushMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
          refine (Finset.sum_comm (f := fun a b => B a b)).trans ?_
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            LovaszTheta.isHermitian_symm hB.1.isHermitian a b
        · have hquad : dotProduct x (Matrix.mulVec (pushMat B) x) =
              dotProduct (x ∘ π) (Matrix.mulVec B (x ∘ π)) := by
            simp only [dotProduct, Matrix.mulVec, pushMat, Matrix.of_apply, Function.comp_apply]
            have h1 : ∀ u : V, x u * ∑ v : V,
                (∑ a ∈ Finset.univ.filter (fun z => π z = u),
                  ∑ b ∈ Finset.univ.filter (fun z => π z = v), B a b) * x v =
                ∑ a ∈ Finset.univ.filter (fun z => π z = u),
                  ∑ v : V, ∑ b ∈ Finset.univ.filter (fun z => π z = v), x (π a) * (B a b * x (π b)) := by
              intro u
              rw [Finset.mul_sum]
              calc ∑ v : V, x u * ((∑ a ∈ Finset.univ.filter (fun z => π z = u),
                      ∑ b ∈ Finset.univ.filter (fun z => π z = v), B a b) * x v)
                  = ∑ v : V, ∑ a ∈ Finset.univ.filter (fun z => π z = u),
                      ∑ b ∈ Finset.univ.filter (fun z => π z = v), x (π a) * (B a b * x (π b)) := by
                      refine Finset.sum_congr rfl fun v _ => ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun a ha => ?_
                      rw [Finset.sum_mul, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun b hb => ?_
                      have hau : π a = u := (Finset.mem_filter.mp ha).2
                      have hbv : π b = v := (Finset.mem_filter.mp hb).2
                      rw [hau, hbv]
                _ = ∑ a ∈ Finset.univ.filter (fun z => π z = u), ∑ v : V,
                      ∑ b ∈ Finset.univ.filter (fun z => π z = v), x (π a) * (B a b * x (π b)) :=
                      Finset.sum_comm
            rw [Finset.sum_congr rfl fun u _ => h1 u]
            rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
              (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
              (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
          rw [hquad]
          exact ((LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg B).mp hB.1).2 (x ∘ π)
      · -- Trace 1: off-diagonal entries within a fiber vanish because fibers are cliques in `G'`.
        have hdiag : ∀ u : V, pushMat B u u =
            ∑ a ∈ Finset.univ.filter (fun x : W => π x = u), B a a := fun u => by
          simp only [pushMat, Matrix.of_apply]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.sum_eq_single a]
          · intro b hb hba
            have hπeq : π a = π b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
            exact hB.2.2 a b ((hadj_iff a b hba.symm).mpr (Or.inl hπeq))
          · intro hna; exact (hna ha).elim
        calc (pushMat B).trace = ∑ u : V, pushMat B u u := rfl
          _ = ∑ u : V, ∑ a ∈ Finset.univ.filter (fun x : W => π x = u), B a a :=
                Finset.sum_congr rfl fun u _ => hdiag u
          _ = ∑ a : W, B a a :=
                Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
                  (fun _ _ => Finset.mem_univ _) (fun a => B a a)
          _ = 1 := hB.2.1
      · intro u v huv
        simp only [pushMat, Matrix.of_apply]
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
        have hau : π a = u := (Finset.mem_filter.mp ha).2
        have hbv : π b = v := (Finset.mem_filter.mp hb).2
        have hab : a ≠ b := fun h => G.ne_of_adj huv (hau.symm.trans (congrArg π h |>.trans hbv))
        exact hB.2.2 a b ((hadj_iff a b hab).mpr (Or.inr (hau.symm ▸ hbv.symm ▸ huv)))
      · calc ∑ u : V, ∑ v : V, pushMat B u v
            = ∑ u : V, ∑ a ∈ Finset.univ.filter (fun x : W => π x = u),
                ∑ v : V, ∑ b ∈ Finset.univ.filter (fun y : W => π y = v), B a b :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_comm
          _ = ∑ a : W, ∑ v : V, ∑ b ∈ Finset.univ.filter (fun y : W => π y = v), B a b :=
                Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a => ∑ v : V, ∑ b ∈ Finset.univ.filter (fun y : W => π y = v), B a b)
          _ = ∑ a : W, ∑ b : W, B a b := Finset.sum_congr rfl fun a _ =>
                Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := π)
                  (fun _ _ => Finset.mem_univ _) (fun b => B a b)
    -- Pullback `A ↦ liftMat A` supported on `ι(V) × ι(V)`.
    let liftMat (A : Matrix V V ℝ) : Matrix W W ℝ :=
      Matrix.of fun a b => if ι (π a) = a ∧ ι (π b) = b then A (π a) (π b) else 0
    have hsum_img : ∀ f : W → ℝ, (∀ a : W, ι (π a) ≠ a → f a = 0) →
        ∑ a : W, f a = ∑ u : V, f (ι u) := fun f hf0 => by
      have hfilt : ∑ a : W, f a = ∑ a ∈ Finset.univ.image ι, f a := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hf0 a fun heq => ?_
        exact ha (Finset.mem_image.mpr ⟨π a, Finset.mem_univ _, heq⟩)
      rw [hfilt, Finset.sum_image (fun u _ v _ h => hι_inj h)]
    have hlift_feas : ∀ (A : Matrix V V ℝ), LovaszTheta.IsPrimalFeasible G A →
        LovaszTheta.IsPrimalFeasible G' (liftMat A) ∧
        (∑ a : W, ∑ b : W, liftMat A a b = ∑ u : V, ∑ v : V, A u v) := by
      intro A hA
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
        refine ⟨?_, fun y => ?_⟩
        · ext a b
          simp only [liftMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
          by_cases ha : ι (π a) = a <;> by_cases hb : ι (π b) = b
          · simp only [ha, hb, and_self, ↓reduceIte]
            exact LovaszTheta.isHermitian_symm hA.1.isHermitian (π a) (π b)
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
        · have hquad : dotProduct y (Matrix.mulVec (liftMat A) y) =
              dotProduct (y ∘ ι) (Matrix.mulVec A (y ∘ ι)) := by
            simp only [dotProduct, Matrix.mulVec, liftMat, Matrix.of_apply, Function.comp_apply]
            rw [hsum_img (fun a => y a * ∑ b : W, (if ι (π a) = a ∧ ι (π b) = b then A (π a) (π b) else 0) * y b)
              (fun a ha => by simp [ha])]
            refine Finset.sum_congr rfl fun u _ => ?_
            congr 1
            rw [hsum_img (fun b => (if ι (π (ι u)) = ι u ∧ ι (π b) = b then A (π (ι u)) (π b) else 0) * y b)
              (fun b hb => by simp [hb])]
            refine Finset.sum_congr rfl fun v _ => by simp [hsec]
          rw [hquad]
          exact ((LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg A).mp hA.1).2 (y ∘ ι)
      · calc (liftMat A).trace = ∑ a : W, liftMat A a a := rfl
          _ = ∑ u : V, liftMat A (ι u) (ι u) := hsum_img (fun a => liftMat A a a) (fun a ha => by simp [liftMat, ha])
          _ = ∑ u : V, A u u := Finset.sum_congr rfl fun u _ => by simp [liftMat, hsec]
          _ = 1 := hA.2.1
      · intro a b hab
        simp only [liftMat, Matrix.of_apply]
        split_ifs with h
        · rcases (hadj_iff a b (G'.ne_of_adj hab)).mp hab with hπeq | hGadj
          · exact (G'.ne_of_adj hab (h.1.symm.trans ((congrArg ι hπeq).trans h.2))).elim
          · exact hA.2.2 (π a) (π b) hGadj
        · rfl
      · rw [hsum_img (fun a => ∑ b : W, liftMat A a b) (fun a ha => Finset.sum_eq_zero fun b _ => by simp [liftMat, ha])]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hsum_img (fun b => liftMat A (ι u) b) (fun b hb => by simp [liftMat, hb])]
        refine Finset.sum_congr rfl fun v _ => by simp [liftMat, hsec]
    constructor
    · rw [← LovaszTheta.lovaszThetaPrimal_eq_lovaszTheta G', ← LovaszTheta.lovaszThetaPrimal_eq_lovaszTheta G]
      apply le_antisymm
      · refine csSup_le (LovaszTheta.lovaszThetaPrimal_nonempty G') ?_
        rintro _ ⟨B, hB, rfl⟩
        obtain ⟨hP, hsum⟩ := hpush_feas B hB
        exact le_csSup (LovaszTheta.lovaszThetaPrimal_bddAbove G) ⟨pushMat B, hP, hsum.symm⟩
      · refine csSup_le (LovaszTheta.lovaszThetaPrimal_nonempty G) ?_
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨hL, hsum⟩ := hlift_feas A hA
        exact le_csSup (LovaszTheta.lovaszThetaPrimal_bddAbove G') ⟨liftMat A, hL, hsum.symm⟩
    · apply le_antisymm
      · refine csSup_le (LovaszTheta.schrijverTheta_nonempty G') ?_
        rintro _ ⟨B, hB, rfl⟩
        obtain ⟨hP, hsum⟩ := hpush_feas B hB.1
        have hnn : ∀ u v : V, 0 ≤ pushMat B u v := fun u v =>
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hB.2 a b
        exact le_csSup (LovaszTheta.schrijverTheta_bddAbove G) ⟨pushMat B, ⟨hP, hnn⟩, hsum.symm⟩
      · refine csSup_le (LovaszTheta.schrijverTheta_nonempty G) ?_
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨hL, hsum⟩ := hlift_feas A hA.1
        have hnn : ∀ a b : W, 0 ≤ liftMat A a b := fun a b => by
          simp only [liftMat, Matrix.of_apply]; split_ifs; exact hA.2 _ _; exact le_rfl
        exact le_csSup (LovaszTheta.schrijverTheta_bddAbove G') ⟨liftMat A, ⟨hL, hnn⟩, hsum.symm⟩
  · have hEV : IsEmpty V := not_nonempty_iff.mp hV
    have hEW : IsEmpty W := ⟨fun w => hEV.elim (π w)⟩
    rw [LovaszTheta.lovaszTheta_empty G', LovaszTheta.lovaszTheta_empty G,
      LovaszTheta.schrijverTheta_empty G', LovaszTheta.schrijverTheta_empty G]
    exact ⟨rfl, rfl⟩

/-! ### 4.2 Root-Layer Routing Lift `routedLift D d L` (`B2`, Astra #131) -/

/-- Vertices of the root-layer routing lift `routedLift D d L`:
- `.root v`: retained original vertex `v : V`;
- `.layer v ℓ i`: the `i`-th vertex (`i : Fin d`) in private layer `ℓ : Fin (L v - 1)` after `v`. -/
inductive RoutedVert (V : Type*) (d : ℕ) (L : V → ℕ)
  | root (v : V)
  | layer (v : V) (ℓ : Fin (L v - 1)) (i : Fin d)
deriving DecidableEq

/-- The unique base root `v : V` owning a vertex of `routedLift D d L`. -/
def rootOf {V : Type*} {d : ℕ} {L : V → ℕ} : RoutedVert V d L → V
  | .root v => v
  | .layer v _ _ => v

/-- Layer depth of a vertex (`0` for roots, `ℓ + 1` for layer `ℓ`). -/
def depthOf {V : Type*} {d : ℕ} {L : V → ℕ} : RoutedVert V d L → ℕ
  | .root _ => 0
  | .layer _ ℓ _ => ℓ.val + 1

/-- Explicit equivalence `RoutedVert V d L ≃ V ⊕ (Σ v : V, Fin (L v - 1) × Fin d)`. -/
def routedVertEquiv (V : Type*) (d : ℕ) (L : V → ℕ) :
    RoutedVert V d L ≃ V ⊕ (Σ v : V, Fin (L v - 1) × Fin d) where
  toFun
    | .root v => Sum.inl v
    | .layer v ℓ i => Sum.inr ⟨v, ℓ, i⟩
  invFun
    | Sum.inl v => .root v
    | Sum.inr ⟨v, ℓ, i⟩ => .layer v ℓ i
  left_inv
    | .root _ => rfl
    | .layer _ _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _, _⟩ => rfl

instance instFintypeRoutedVert {V : Type*} [Fintype V] (d : ℕ) (L : V → ℕ) :
    Fintype (RoutedVert V d L) :=
  Fintype.ofEquiv _ (routedVertEquiv V d L).symm

/-- Exact vertex count of `routedLift D d L`: `|V| + d * ∑ v, (L v - 1)`. -/
theorem card_routedVert {V : Type*} [Fintype V] (d : ℕ) (L : V → ℕ) :
    Fintype.card (RoutedVert V d L) = Fintype.card V + d * ∑ v : V, (L v - 1) := by
  rw [Fintype.card_congr (routedVertEquiv V d L), Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

lemma depthOf_lt {V : Type*} {d : ℕ} {L : V → ℕ} (hL : ∀ v, 1 ≤ L v) (x : RoutedVert V d L) :
    depthOf x < L (rootOf x) := by
  cases x with
  | root v => exact hL v
  | layer v ℓ _ => have := ℓ.isLt; simp only [depthOf, rootOf]; omega

lemma eq_root_of_depthOf_eq_zero {V : Type*} {d : ℕ} {L : V → ℕ} {x : RoutedVert V d L}
    (h : depthOf x = 0) : x = .root (rootOf x) := by
  cases x with
  | root v => rfl
  | layer v ℓ i => simp [depthOf] at h

/-- **Root-Layer Routing Lift `routedLift D d L` (Astra #131 `B2`):**
Each root `v` is followed by `L v - 1` private layers of `d` vertices each; each layer connects
completely forward to the next, and the final layer (or `v` itself when `L v = 1`) connects
completely to `{.root w | D.adj v w}`. -/
def routedLift {V : Type*} (D : Digraph V) (d : ℕ) (L : V → ℕ) : Digraph (RoutedVert V d L) where
  adj x y :=
    if depthOf x + 1 < L (rootOf x) then
      rootOf y = rootOf x ∧ depthOf y = depthOf x + 1
    else
      depthOf y = 0 ∧ D.adj (rootOf x) (rootOf y)
  loopless x h := by
    split_ifs at h with hlt
    · have := h.2; omega
    · exact D.loopless (rootOf x) h.2

/-- Exact out-degree formula in `routedLift D d L`. -/
theorem outDeg_routedLift {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (d : ℕ) (L : V → ℕ) (_hL : ∀ v, 1 ≤ L v) (x : RoutedVert V d L) :
    outDeg (routedLift D d L) x =
      if depthOf x + 1 < L (rootOf x) then d else outDeg D (rootOf x) := by
  unfold outDeg
  split_ifs with hlt
  · by_cases hd0 : d = 0
    · subst hd0
      simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hadj : (routedLift D 0 L).adj x y := (Finset.mem_filter.mp hy).2
      simp only [routedLift, hlt, ↓reduceIte] at hadj
      cases y with
      | root _ => simp [depthOf] at hadj
      | layer _ _ i => exact Fin.elim0 i
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      trans (Fintype.card (Fin d))
      · refine Finset.card_bij (fun y hy => match y with
          | .root _ => ⟨0, hd_pos⟩
          | .layer _ _ i => i) ?_ ?_ ?_
        · intro y hy
          have hadj : (routedLift D d L).adj x y := (Finset.mem_filter.mp hy).2
          simp only [routedLift, hlt, ↓reduceIte] at hadj
          cases y with
          | root _ => simp [depthOf] at hadj
          | layer _ _ i => exact Finset.mem_univ i
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 : (routedLift D d L).adj x y₁ := (Finset.mem_filter.mp hy₁).2
          have h2 : (routedLift D d L).adj x y₂ := (Finset.mem_filter.mp hy₂).2
          simp only [routedLift, hlt, ↓reduceIte] at h1 h2
          cases y₁ with
          | root _ => simp [depthOf] at h1
          | layer v₁ ℓ₁ i₁ =>
            cases y₂ with
            | root _ => simp [depthOf] at h2
            | layer v₂ ℓ₂ i₂ =>
              simp only [rootOf, depthOf] at h1 h2
              have hv : v₁ = v₂ := h1.1.trans h2.1.symm
              subst hv
              have hℓ : ℓ₁ = ℓ₂ := Fin.ext (by omega)
              have hi : i₁ = i₂ := heq
              rw [hℓ, hi]
        · intro i _
          refine ⟨.layer (rootOf x) ⟨depthOf x, by omega⟩ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [routedLift, hlt, ↓reduceIte]
          simp only [rootOf, depthOf, and_self]
      · exact Fintype.card_fin d
  · refine Finset.card_bij (fun y _ => rootOf y) ?_ ?_ ?_
    · intro y hy
      have hadj : (routedLift D d L).adj x y := (Finset.mem_filter.mp hy).2
      simp only [routedLift, hlt, ↓reduceIte] at hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : (routedLift D d L).adj x y₁ := (Finset.mem_filter.mp hy₁).2
      have h2 : (routedLift D d L).adj x y₂ := (Finset.mem_filter.mp hy₂).2
      simp only [routedLift, hlt, ↓reduceIte] at h1 h2
      rw [eq_root_of_depthOf_eq_zero h1.1, eq_root_of_depthOf_eq_zero h2.1, heq]
    · intro w hw
      refine ⟨.root w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [routedLift, hlt, ↓reduceIte]
      exact ⟨rfl, (Finset.mem_filter.mp hw).2⟩

/-- `routedLift D d L` preserves minimum out-degree `≥ d`. -/
theorem minOutDeg_routedLift {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {d : ℕ} (L : V → ℕ) (hL : ∀ v, 1 ≤ L v)
    (hdeg : ∀ v : V, d ≤ outDeg D v) (x : RoutedVert V d L) :
    d ≤ outDeg (routedLift D d L) x := by
  rw [outDeg_routedLift D d L hL x]
  split_ifs
  · exact le_rfl
  · exact hdeg (rootOf x)

/-- `routedLift D d L` preserves exact `d`-out-regularity. -/
theorem outRegular_routedLift {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {d : ℕ} (L : V → ℕ) (hL : ∀ v, 1 ≤ L v)
    (hreg : ∀ v : V, outDeg D v = d) (x : RoutedVert V d L) :
    outDeg (routedLift D d L) x = d := by
  rw [outDeg_routedLift D d L hL x]
  split_ifs
  · rfl
  · exact hreg (rootOf x)

/-- `routedLift D d L` preserves strong connectivity whenever `d ≥ 1` and `δ⁺(D) ≥ 1`. -/
theorem isStronglyConnected_routedLift {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {d : ℕ} (hd : 1 ≤ d) (L : V → ℕ) (hL : ∀ v, 1 ≤ L v)
    (hdeg : ∀ v : V, 1 ≤ outDeg D v) (hsc : D.IsStronglyConnected) :
    (routedLift D d L).IsStronglyConnected := by
  let R := routedLift D d L
  have hstep_to_root : ∀ (k : ℕ) (x : RoutedVert V d L) (w : V),
      L (rootOf x) - 1 - depthOf x = k → D.adj (rootOf x) w → R.Reaches x (.root w) := by
    intro k
    induction k with
    | zero =>
      intro x w hk hxw
      have hlt := depthOf_lt hL x
      have hnot : ¬ depthOf x + 1 < L (rootOf x) := by omega
      refine Relation.ReflTransGen.single ?_
      simp only [R, routedLift, hnot, ↓reduceIte]
      exact ⟨rfl, hxw⟩
    | succ k ih =>
      intro x w hk hxw
      have hlt : depthOf x + 1 < L (rootOf x) := by omega
      let x' : RoutedVert V d L := .layer (rootOf x) ⟨depthOf x, by omega⟩ ⟨0, hd⟩
      have hadj : R.adj x x' := by
        simp only [R, routedLift, hlt, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      have hrem' : L (rootOf x') - 1 - depthOf x' = k := by
        have hr' : rootOf x' = rootOf x := rfl
        have hd' : depthOf x' = depthOf x + 1 := rfl
        rw [hr', hd']; omega
      exact Relation.ReflTransGen.head hadj (ih x' w hrem' hxw)
  have hroot_reach : ∀ u v : V, D.Reaches u v → R.Reaches (.root u) (.root v) := by
    intro u v huv
    induction huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      exact (hstep_to_root (L a - 1) (.root a) b (by simp [rootOf, depthOf]) hab).trans ih
  have hroot_to_fiber : ∀ y : RoutedVert V d L, R.Reaches (.root (rootOf y)) y := by
    intro y
    cases y with
    | root v => exact Relation.ReflTransGen.refl
    | layer v ℓ i =>
      suffices h : ∀ (t : ℕ) (ht : t ≤ ℓ.val),
          R.Reaches (.root v) (.layer v ⟨t, lt_of_le_of_lt ht ℓ.isLt⟩ (if t = ℓ.val then i else ⟨0, hd⟩)) by
        simpa [rootOf] using h ℓ.val le_rfl
      intro t
      induction t with
      | zero =>
        intro ht
        have h2 : 1 < L v := by have := ℓ.isLt; omega
        exact Relation.ReflTransGen.single (by simp [R, routedLift, rootOf, depthOf, h2])
      | succ t ih =>
        intro ht
        have hlt : t + 1 + 1 < L v := by have := ℓ.isLt; omega
        have hprev := ih (by omega)
        have hstep : R.adj (.layer v ⟨t, lt_of_le_of_lt (by omega) ℓ.isLt⟩ (if t = ℓ.val then i else ⟨0, hd⟩))
            (.layer v ⟨t + 1, lt_of_le_of_lt ht ℓ.isLt⟩ (if t + 1 = ℓ.val then i else ⟨0, hd⟩)) := by
          simp [R, routedLift, rootOf, depthOf, hlt]
        exact hprev.trans (Relation.ReflTransGen.single hstep)
  intro x y
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg (rootOf x))
  have hxw : D.adj (rootOf x) w := (Finset.mem_filter.mp hw).2
  exact (hstep_to_root _ x w rfl hxw).trans ((hroot_reach w (rootOf y) (hsc w (rootOf y))).trans (hroot_to_fiber y))

/-- `routedLift D d L` is strictly oriented whenever at most one root has `L v = 1`
(in particular whenever `∀ v, 2 ≤ L v`). -/
theorem isOriented_routedLift {V : Type*} (D : Digraph V) (d : ℕ) (L : V → ℕ)
    (hL : ∀ v, 1 ≤ L v) (hL_one : ∀ u v : V, u ≠ v → 2 ≤ L u ∨ 2 ≤ L v) :
    IsOriented (routedLift D d L) := by
  intro x y hxy hyx
  have hx_lt := depthOf_lt hL x
  have hy_lt := depthOf_lt hL y
  by_cases h1 : depthOf x + 1 < L (rootOf x)
  · simp only [routedLift, h1, ↓reduceIte] at hxy
    by_cases h2 : depthOf y + 1 < L (rootOf y)
    · simp only [routedLift, h2, ↓reduceIte] at hyx; omega
    · simp only [routedLift, h2, ↓reduceIte] at hyx
      rw [hxy.1] at hyx; exact D.loopless (rootOf x) hyx.2
  · simp only [routedLift, h1, ↓reduceIte] at hxy
    by_cases h2 : depthOf y + 1 < L (rootOf y)
    · simp only [routedLift, h2, ↓reduceIte] at hyx
      rw [hyx.1] at hxy; exact D.loopless (rootOf y) hxy.2
    · simp only [routedLift, h2, ↓reduceIte] at hyx
      have hne : rootOf x ≠ rootOf y := fun h => D.loopless (rootOf x) (h ▸ hxy.2)
      rcases hL_one (rootOf x) (rootOf y) hne with hx2 | hy2 <;> omega

/-- For constant even `ℓ ≥ 2`, `routedLift D d (fun _ => ℓ)` is bipartite (properly 2-colored by
depth parity). -/
theorem isBipartite_routedLift_const_even {V : Type*} (D : Digraph V) (d ℓ : ℕ)
    (hℓ2 : 2 ≤ ℓ) (heven : Even ℓ) :
    ∃ col : RoutedVert V d (fun _ => ℓ) → Bool,
      ∀ x y, (routedLift D d (fun _ => ℓ)).adj x y → col x ≠ col y := by
  refine ⟨fun x => decide (Odd (depthOf x)), fun x y hxy => ?_⟩
  dsimp only
  have hxlt := depthOf_lt (L := fun _ => ℓ) (fun _ => by omega) x
  by_cases h1 : depthOf x + 1 < ℓ
  · simp only [routedLift, h1, ↓reduceIte] at hxy
    rw [hxy.2]
    rcases Nat.even_or_odd (depthOf x) with hev | hodd
    · have h1' : ¬ Odd (depthOf x) := Nat.not_odd_iff_even.mpr hev
      have h2' : Odd (depthOf x + 1) := hev.add_one
      simp [h1', h2']
    · have h2' : ¬ Odd (depthOf x + 1) := Nat.not_odd_iff_even.mpr (hodd.add_one)
      simp [hodd, h2']
  · simp only [routedLift, h1, ↓reduceIte] at hxy
    have hdx : depthOf x = ℓ - 1 := by omega
    rw [hdx, hxy.1]
    rcases heven with ⟨k, hk⟩
    have hodd : Odd (ℓ - 1) := ⟨k - 1, by omega⟩
    have hnot0 : ¬ Odd (0 : ℕ) := by decide
    simp [hodd, hnot0]

/-! ### 4.3 Cycle Projection, Lifting, Exact Directed Girth, & Exact Six-Invariant Transfer -/

/-- Project a vertex list in `routedLift D d L` onto the sequence of roots it visits. -/
def projRoots {V : Type*} {d : ℕ} {L : V → ℕ} (c : List (RoutedVert V d L)) : List V :=
  c.filterMap fun x => match x with
    | .root v => some v
    | .layer _ _ _ => none

lemma mem_projRoots_iff {V : Type*} {d : ℕ} {L : V → ℕ} {c : List (RoutedVert V d L)} {v : V} :
    v ∈ projRoots c ↔ RoutedVert.root v ∈ c := by
  simp only [projRoots, List.mem_filterMap]
  constructor
  · rintro ⟨x, hxc, hx⟩
    cases x with
    | root u => simp only [Option.some.injEq] at hx; exact hx ▸ hxc
    | layer _ _ _ => simp at hx
  · intro h
    exact ⟨.root v, h, rfl⟩

lemma projRoots_append {V : Type*} {d : ℕ} {L : V → ℕ} (l₁ l₂ : List (RoutedVert V d L)) :
    projRoots (l₁ ++ l₂) = projRoots l₁ ++ projRoots l₂ := by
  simp [projRoots, List.filterMap_append]

lemma nodup_projRoots {V : Type*} {d : ℕ} {L : V → ℕ} {c : List (RoutedVert V d L)}
    (hnd : c.Nodup) : (projRoots c).Nodup := by
  induction c with
  | nil => simp [projRoots]
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    cases x with
    | root v =>
      change (v :: projRoots t).Nodup
      rw [List.nodup_cons]
      exact ⟨fun hv => hnd.1 (mem_projRoots_iff.mp hv), ih hnd.2⟩
    | layer _ _ _ =>
      simpa [projRoots] using ih hnd.2

/-- Every directed walk in `routedLift D d L` projects to a directed walk in `D`, and tracks the
first projected root from its head. -/
private lemma projRoots_isDirWalk_aux {V : Type*} {D : Digraph V} {d : ℕ} {L : V → ℕ} :
    ∀ (w : List (RoutedVert V d L)), IsDirWalk (routedLift D d L) w →
      IsDirWalk D (projRoots w) ∧
      ∀ (hw : w ≠ []) (hr : projRoots w ≠ []),
        (depthOf (w.head hw) = 0 → (projRoots w).head hr = rootOf (w.head hw)) ∧
        (depthOf (w.head hw) ≠ 0 → D.adj (rootOf (w.head hw)) ((projRoots w).head hr))
  | [], _ => ⟨trivial, fun hw => (hw rfl).elim⟩
  | [x], _ => by
    cases x with
    | root v =>
      refine ⟨trivial, fun _ _ => ⟨fun _ => rfl, fun h => (h rfl).elim⟩⟩
    | layer _ _ _ =>
      refine ⟨trivial, fun _ hr => (hr rfl).elim⟩
  | x :: y :: rest, hw => by
    obtain ⟨hxy, hrest⟩ := hw
    obtain ⟨hwalk_y, hhead_y⟩ := projRoots_isDirWalk_aux (y :: rest) hrest
    have hstep_to_first : ∀ (hr : projRoots (y :: rest) ≠ []),
        D.adj (rootOf x) ((projRoots (y :: rest)).head hr) := by
      intro hr
      have hy := hhead_y (List.cons_ne_nil y rest) hr
      by_cases hlt : depthOf x + 1 < L (rootOf x)
      · simp only [routedLift, hlt, ↓reduceIte] at hxy
        have hdy_ne : depthOf y ≠ 0 := by omega
        have hadj := hy.2 hdy_ne
        simpa [hxy.1] using hadj
      · simp only [routedLift, hlt, ↓reduceIte] at hxy
        have hhd := hy.1 hxy.1
        simpa [hhd] using hxy.2
    cases x with
    | root u =>
      have hproj : projRoots (RoutedVert.root u :: y :: rest) = u :: projRoots (y :: rest) := rfl
      refine ⟨?_, fun _ hr => ⟨fun _ => by simp [projRoots, rootOf], fun h => (h rfl).elim⟩⟩
      rw [hproj]
      cases hpr : projRoots (y :: rest) with
      | nil => trivial
      | cons v t =>
        refine ⟨?_, hpr ▸ hwalk_y⟩
        have hne : projRoots (y :: rest) ≠ [] := by rw [hpr]; exact List.cons_ne_nil _ _
        have hstep := hstep_to_first hne
        simpa [hpr, rootOf] using hstep
    | layer u ℓ i =>
      have hproj : projRoots (RoutedVert.layer u ℓ i :: y :: rest) = projRoots (y :: rest) := rfl
      refine ⟨by rwa [hproj], fun _ hr => ⟨fun h => by simp [depthOf] at h, fun _ => ?_⟩⟩
      have hne : projRoots (y :: rest) ≠ [] := by rwa [← hproj]
      have hstep := hstep_to_first hne
      simpa [hproj] using hstep

/-- Every simple directed cycle in `routedLift D d L` visits at least one root. -/
lemma routedLift_cycle_has_root {V : Type*} [DecidableEq V] {D : Digraph V} {d : ℕ} {L : V → ℕ}
    {c : List (RoutedVert V d L)} (hc : BT.IsDirCycle (routedLift D d L) c) :
    ∃ v : V, RoutedVert.root v ∈ c := by
  rcases hc with ⟨hne, _, hwalk, hclose⟩
  have hS_ne : c.toFinset.Nonempty := by
    refine ⟨c.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  obtain ⟨x, hxS, hx_max⟩ := c.toFinset.exists_max_image depthOf hS_ne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxS)
  have hlen2 : 2 ≤ c.length := dicycle_length_ge_two ⟨hne, ‹_›, hwalk, hclose⟩
  let j := (i + 1) % c.length
  have hj : j < c.length := Nat.mod_lt _ (by omega)
  have hstep : ∀ (l : List (RoutedVert V d L)), IsDirWalk (routedLift D d L) l →
      ∀ (k : ℕ) (hk : k + 1 < l.length), (routedLift D d L).adj (l[k]'(by omega)) (l[k + 1]'hk) := by
    intro l; induction l with
    | nil => intro _ _ hk; simp at hk
    | cons a t ih =>
      intro hw k hk; cases t with
      | nil => simp at hk
      | cons b r => cases k with | zero => exact hw.1 | succ k' => exact ih hw.2 k' (by simpa using hk)
  have hadj : (routedLift D d L).adj (c[i]'hi) (c[j]'hj) := by
    by_cases hlast : i + 1 < c.length
    · have hjeq : j = i + 1 := Nat.mod_eq_of_lt hlast
      have hg : c[j]'hj = c[i + 1]'hlast := by congr 1
      rw [hg]; exact hstep c hwalk i hlast
    · have hilast : i = c.length - 1 := by omega
      have hj0 : j = 0 := by dsimp only [j]; rw [show i + 1 = c.length by omega, Nat.mod_self]
      have h1 : c[i]'hi = c.getLast hne := by rw [List.getLast_eq_getElem hne]; congr 1
      have h2 : c[j]'hj = c.head hne := by rw [List.head_eq_getElem_zero hne]; congr 1
      rw [h1, h2]; exact hclose
  by_cases hlt : depthOf (c[i]'hi) + 1 < L (rootOf (c[i]'hi))
  · simp only [routedLift, hlt, ↓reduceIte] at hadj
    have hle := hx_max (c[j]'hj) (List.mem_toFinset.mpr (List.getElem_mem hj))
    omega
  · simp only [routedLift, hlt, ↓reduceIte] at hadj
    exact ⟨rootOf (c[j]'hj), (eq_root_of_depthOf_eq_zero hadj.1) ▸ List.getElem_mem hj⟩

/-- **Cycle Projection Theorem:** Every simple directed cycle `c` in `routedLift D d L` projects
to a simple directed cycle `projRoots c` in `D`, with `c.toFinset.image rootOf = (projRoots c).toFinset`
and exact length `c.length = ∑ v ∈ (projRoots c).toFinset, L v`. -/
theorem routedLift_projRoots_spec {V : Type*} [DecidableEq V] {D : Digraph V} {d : ℕ} {L : V → ℕ}
    (hL : ∀ v, 1 ≤ L v) {c : List (RoutedVert V d L)} (hc : BT.IsDirCycle (routedLift D d L) c) :
    BT.IsDirCycle D (projRoots c) ∧
    c.toFinset.image rootOf = (projRoots c).toFinset ∧
    c.length = ∑ v ∈ (projRoots c).toFinset, L v := by
  have hlen2 : 2 ≤ c.length := dicycle_length_ge_two hc
  have hstep_cyc : ∀ (i : ℕ) (hi : i < c.length),
      (routedLift D d L).adj (c[i]'hi) (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
    rcases hc with ⟨hne, _, hwalk, hclose⟩
    have hstep : ∀ (l : List (RoutedVert V d L)), IsDirWalk (routedLift D d L) l →
        ∀ (k : ℕ) (hk : k + 1 < l.length), (routedLift D d L).adj (l[k]'(by omega)) (l[k + 1]'hk) := by
      intro l; induction l with
      | nil => intro _ _ hk; simp at hk
      | cons a t ih =>
        intro hw k hk; cases t with
        | nil => simp at hk
        | cons b r => cases k with | zero => exact hw.1 | succ k' => exact ih hw.2 k' (by simpa using hk)
    intro i hi
    by_cases hlast : i + 1 < c.length
    · have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hlast
      have hg : c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[i + 1]'hlast := by congr 1
      rw [hg]; exact hstep c hwalk i hlast
    · have hilast : i = c.length - 1 := by omega
      have hmod : (i + 1) % c.length = 0 := by rw [show i + 1 = c.length by omega, Nat.mod_self]
      have h1 : c[i]'hi = c.getLast hne := by rw [List.getLast_eq_getElem hne]; congr 1
      have h2 : c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c.head hne := by
        rw [List.head_eq_getElem_zero hne]; congr 1
      rw [h1, h2]; exact hclose
  -- 1. `IsDirCycle D (projRoots c)` via `c ++ c`!
  have hproj_cyc : BT.IsDirCycle D (projRoots c) := by
    rcases hc with ⟨hne, hnd, hwalk, hclose⟩
    obtain ⟨v₀, hv₀⟩ := routedLift_cycle_has_root ⟨hne, hnd, hwalk, hclose⟩
    have hne_r : projRoots c ≠ [] := fun h => by
      have := mem_projRoots_iff.mpr hv₀; rw [h] at this; simp at this
    have hwalk_cc : IsDirWalk (routedLift D d L) (c ++ c) :=
      isDirWalk_append_arc hne hne hwalk hwalk hclose
    have hwalk_rr : IsDirWalk D (projRoots c ++ projRoots c) := by
      rw [← projRoots_append]
      exact (projRoots_isDirWalk_aux (c ++ c) hwalk_cc).1
    have hclose_r : D.adj ((projRoots c).getLast hne_r) ((projRoots c).head hne_r) := by
      have haux : ∀ (l₁ l₂ : List V) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
          IsDirWalk D (l₁ ++ l₂) → D.adj (l₁.getLast h1) (l₂.head h2) := by
        intro l₁; induction l₁ with
        | nil => intro _ h1; exact (h1 rfl).elim
        | cons a t ih =>
          intro l₂ _ h2 hw
          cases t with
          | nil =>
            cases l₂ with
            | nil => exact (h2 rfl).elim
            | cons b r => exact hw.1
          | cons b s =>
            simpa [List.getLast_cons (List.cons_ne_nil b s)] using
              ih l₂ (List.cons_ne_nil b s) h2 hw.2
      exact haux (projRoots c) (projRoots c) hne_r hne_r hwalk_rr
    exact ⟨hne_r, nodup_projRoots hnd, (projRoots_isDirWalk_aux c hwalk).1, hclose_r⟩
  -- 2. Backward step along `c` from any vertex of `depthOf = k` reaches `.root (rootOf x)` in `k` steps!
  have hback : ∀ (t : ℕ) (i : ℕ) (hi : i < c.length), t ≤ depthOf (c[i]'hi) →
      let idx := (i + t * (c.length - 1)) % c.length
      rootOf (c[idx]'(Nat.mod_lt _ (by omega))) = rootOf (c[i]'hi) ∧
      depthOf (c[idx]'(Nat.mod_lt _ (by omega))) = depthOf (c[i]'hi) - t := by
    intro t
    induction t with
    | zero =>
      intro i hi _
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hi, Nat.sub_zero, and_self]
    | succ t ih =>
      intro i hi ht
      obtain ⟨hr, hd⟩ := ih i hi (by omega)
      let idx := (i + t * (c.length - 1)) % c.length
      let prev := (i + (t + 1) * (c.length - 1)) % c.length
      have hprev_succ : (prev + 1) % c.length = idx := by
        dsimp only [prev, idx]
        have h1 : (i + (t + 1) * (c.length - 1) + 1) = (i + t * (c.length - 1)) + c.length := by
          rw [Nat.add_mul, one_mul]; omega
        rw [Nat.mod_add_mod, h1, Nat.add_mod_right]
      have hadj := hstep_cyc prev (Nat.mod_lt _ (by omega))
      have hg : c[(prev + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[idx]'(Nat.mod_lt _ (by omega)) := by
        congr 1
      rw [hg] at hadj
      by_cases hlt : depthOf (c[prev]'(Nat.mod_lt _ (by omega))) + 1 < L (rootOf (c[prev]'(Nat.mod_lt _ (by omega))))
      · simp only [routedLift, hlt, ↓reduceIte] at hadj
        dsimp only [idx, prev] at hadj
        exact ⟨hadj.1.symm.trans hr, by omega⟩
      · simp only [routedLift, hlt, ↓reduceIte] at hadj
        dsimp only [idx, prev] at hadj
        omega
  -- 3. `c.toFinset.image rootOf = (projRoots c).toFinset`.
  have himg : c.toFinset.image rootOf = (projRoots c).toFinset := by
    ext v
    simp only [Finset.mem_image, List.mem_toFinset, mem_projRoots_iff]
    constructor
    · rintro ⟨x, hxc, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxc
      have hb := hback (depthOf (c[i]'hi)) i hi le_rfl
      have hroot := eq_root_of_depthOf_eq_zero (by simpa using hb.2)
      rw [hb.1] at hroot
      exact hroot ▸ List.getElem_mem (Nat.mod_lt _ (by omega))
    · intro hv
      exact ⟨.root v, hv, rfl⟩
  -- 4. Forward block from any root index `i` (`c[i] = .root v`):
  have hfwd : ∀ (i : ℕ) (hi : i < c.length) (v : V), c[i]'hi = .root v →
      ∀ (k : ℕ), k < L v →
        rootOf (c[(i + k) % c.length]'(Nat.mod_lt _ (by omega))) = v ∧
        depthOf (c[(i + k) % c.length]'(Nat.mod_lt _ (by omega))) = k := by
    intro i hi v hci k
    induction k with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hi, hci, rootOf, depthOf, and_self]
    | succ k ih =>
      intro hk
      obtain ⟨hr, hd⟩ := ih (by omega)
      have hadj := hstep_cyc ((i + k) % c.length) (Nat.mod_lt _ (by omega))
      have hmod : ((i + k) % c.length + 1) % c.length = (i + (k + 1)) % c.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hg : c[((i + k) % c.length + 1) % c.length]'(Nat.mod_lt _ (by omega)) =
          c[(i + (k + 1)) % c.length]'(Nat.mod_lt _ (by omega)) := by congr 1
      rw [hg] at hadj
      have hlt : depthOf (c[(i + k) % c.length]'(Nat.mod_lt _ (by omega))) + 1 <
          L (rootOf (c[(i + k) % c.length]'(Nat.mod_lt _ (by omega)))) := by rw [hr, hd]; exact hk
      simp only [routedLift, hlt, ↓reduceIte] at hadj
      exact ⟨hadj.1.trans hr, by omega⟩
  -- 5. Exact fiber cardinality `(c.toFinset.filter (rootOf · = v)).card = L v` for `v ∈ projRoots c`!
  have hfib_card : ∀ v ∈ (projRoots c).toFinset,
      (c.toFinset.filter fun x => rootOf x = v).card = L v := by
    intro v hv
    have hv_mem : RoutedVert.root v ∈ c := mem_projRoots_iff.mp (List.mem_toFinset.mp hv)
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hv_mem
    have hnd := hc.choose_spec.1
    rw [← Fintype.card_fin (L v)]
    refine Finset.card_bij (fun x hx => ⟨depthOf x, by
      have hx_r : rootOf x = v := (Finset.mem_filter.mp hx).2
      rw [← hx_r]; exact depthOf_lt hL x⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have hd_eq : depthOf x₁ = depthOf x₂ := congrArg Fin.val heq
      have hr₁ : rootOf x₁ = v := (Finset.mem_filter.mp hx₁).2
      have hr₂ : rootOf x₂ = v := (Finset.mem_filter.mp hx₂).2
      obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hx₁).1)
      obtain ⟨j₂, hj₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hx₂).1)
      have hb₁ := hback (depthOf (c[j₁]'hj₁)) j₁ hj₁ le_rfl
      have hb₂ := hback (depthOf (c[j₂]'hj₂)) j₂ hj₂ le_rfl
      have hroot₁ : c[(j₁ + depthOf (c[j₁]'hj₁) * (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega)) = .root v := by
        have := eq_root_of_depthOf_eq_zero (by simpa using hb₁.2); rwa [hb₁.1, hr₁] at this
      have hroot₂ : c[(j₂ + depthOf (c[j₂]'hj₂) * (c.length - 1)) % c.length]'(Nat.mod_lt _ (by omega)) = .root v := by
        have := eq_root_of_depthOf_eq_zero (by simpa using hb₂.2); rwa [hb₂.1, hr₂] at this
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hidx₁ : (j₁ + depthOf (c[j₁]'hj₁) * (c.length - 1)) % c.length = i := by
        have hfin := hinj (a₁ := ⟨_, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) (hroot₁.trans hci.symm)
        exact congrArg Fin.val hfin
      have hidx₂ : (j₂ + depthOf (c[j₂]'hj₂) * (c.length - 1)) % c.length = i := by
        have hfin := hinj (a₁ := ⟨_, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) (hroot₂.trans hci.symm)
        exact congrArg Fin.val hfin
      -- Recover `j₁ = (i + depthOf x₁) % c.length = (i + depthOf x₂) % c.length = j₂`!
      have hrec : ∀ (j : ℕ) (hj : j < c.length) (k : ℕ),
          (j + k * (c.length - 1)) % c.length = i → j = (i + k) % c.length := by
        intro j hj k hmod
        have hsum : (j + k * (c.length - 1) + k) = j + k * c.length := by
          have : k * (c.length - 1) + k = k * c.length := by
            rw [Nat.mul_sub_one]; have : k ≤ k * c.length := Nat.le_mul_of_pos_right k (by omega); omega
          omega
        calc j = j % c.length := (Nat.mod_eq_of_lt hj).symm
          _ = (j + k * c.length) % c.length := (Nat.add_mul_mod_self_right j k c.length).symm
          _ = (j + k * (c.length - 1) + k) % c.length := by rw [hsum]
          _ = ((j + k * (c.length - 1)) % c.length + k) % c.length := (Nat.mod_add_mod _ _ _).symm
          _ = (i + k) % c.length := by rw [hmod]
      have hj_eq : j₁ = j₂ :=
        (hrec j₁ hj₁ _ hidx₁).trans (by rw [hd_eq]; exact (hrec j₂ hj₂ _ hidx₂).symm)
      subst hj_eq; rfl
    · intro k _
      obtain ⟨hr, hd⟩ := hfwd i hi v hci k.val k.isLt
      refine ⟨c[(i + k.val) % c.length]'(Nat.mod_lt _ (by omega)),
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hr⟩, Fin.ext hd⟩
  have hlen : c.length = ∑ v ∈ (projRoots c).toFinset, L v := by
    rw [← List.toFinset_card_of_nodup hc.choose_spec.1]
    rw [Finset.card_eq_sum_card_fiberwise (f := rootOf) (t := (projRoots c).toFinset)
      (fun x hx => himg ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
    exact Finset.sum_congr rfl fun v hv => hfib_card v hv
  exact ⟨hproj_cyc, himg, hlen⟩

/-- Single root-block `[.root v, .layer v 0 (pick v 0), ..., .layer v (L v - 2) (pick v (L v - 2))]`. -/
def routedBlock {V : Type*} (d : ℕ) (L : V → ℕ) (pick : ∀ v : V, Fin (L v - 1) → Fin d) (v : V) :
    List (RoutedVert V d L) :=
  .root v :: (List.finRange (L v - 1)).map (fun ℓ => .layer v ℓ (pick v ℓ))

/-- Lift a base cycle `c₀` in `D` to a cycle in `routedLift D d L` using layer selector `pick`. -/
def liftCycleWith {V : Type*} (d : ℕ) (L : V → ℕ) (pick : ∀ v : V, Fin (L v - 1) → Fin d)
    (c₀ : List V) : List (RoutedVert V d L) :=
  c₀.flatMap (routedBlock d L pick)

lemma mem_routedBlock_rootOf {V : Type*} {d : ℕ} {L : V → ℕ}
    {pick : ∀ v : V, Fin (L v - 1) → Fin d} {v : V} {x : RoutedVert V d L}
    (hx : x ∈ routedBlock d L pick v) : rootOf x = v := by
  simp only [routedBlock, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨ℓ, _, rfl⟩ <;> rfl

lemma routedBlock_nodup {V : Type*} {d : ℕ} {L : V → ℕ}
    (pick : ∀ v : V, Fin (L v - 1) → Fin d) (v : V) :
    (routedBlock d L pick v).Nodup := by
  unfold routedBlock
  rw [List.nodup_cons]
  refine ⟨by simp, (List.nodup_finRange (L v - 1)).map fun a b h => ?_⟩
  cases h; rfl

lemma routedBlock_length {V : Type*} {d : ℕ} {L : V → ℕ} (v : V) (hL : 1 ≤ L v)
    (pick : ∀ v : V, Fin (L v - 1) → Fin d) :
    (routedBlock d L pick v).length = L v := by
  simp only [routedBlock, List.length_cons, List.length_map, List.length_finRange]; omega

lemma projRoots_routedBlock {V : Type*} {d : ℕ} {L : V → ℕ}
    (pick : ∀ v : V, Fin (L v - 1) → Fin d) (v : V) :
    projRoots (routedBlock d L pick v) = [v] := by
  have hnil : ∀ l : List (Fin (L v - 1)),
      projRoots (l.map fun ℓ => RoutedVert.layer v ℓ (pick v ℓ)) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  exact congrArg (v :: ·) (hnil (List.finRange (L v - 1)))

lemma routedBlock_getLast_spec {V : Type*} {d : ℕ} {L : V → ℕ}
    (v : V) (hLv : 1 ≤ L v) (pick : ∀ v : V, Fin (L v - 1) → Fin d) :
    let b := routedBlock d L pick v
    rootOf (b.getLast (List.cons_ne_nil _ _)) = v ∧
    depthOf (b.getLast (List.cons_ne_nil _ _)) + 1 = L v := by
  intro b
  have hlen : b.length = L v := routedBlock_length v hLv pick
  have hroot : rootOf (b.getLast (List.cons_ne_nil _ _)) = v :=
    mem_routedBlock_rootOf (List.getLast_mem (List.cons_ne_nil _ _))
  refine ⟨hroot, ?_⟩
  have hb_ne : b ≠ [] := List.cons_ne_nil _ _
  rw [List.getLast_eq_getElem hb_ne]
  by_cases h1 : L v = 1
  · have hb : b = [.root v] := by simp [b, routedBlock, h1]
    simp [hb, depthOf, h1]
  · have h2 : 2 ≤ L v := by omega
    have hidx : b.length - 1 = (L v - 2) + 1 := by omega
    have hg : b[b.length - 1]'(by omega) =
        ((List.finRange (L v - 1)).map (fun ℓ => RoutedVert.layer v ℓ (pick v ℓ)))[L v - 2]'(by simp; omega) := by
      have : b[b.length - 1]'(by omega) = b[(L v - 2) + 1]'(by omega) := by congr 1
      rw [this]; rfl
    rw [hg, List.getElem_map, List.getElem_finRange]
    simp only [depthOf, Fin.val_cast]; omega

lemma routedBlock_isDirWalk {V : Type*} {D : Digraph V} {d : ℕ} {L : V → ℕ}
    (v : V) (hLv : 1 ≤ L v) (pick : ∀ v : V, Fin (L v - 1) → Fin d) :
    IsDirWalk (routedLift D d L) (routedBlock d L pick v) := by
  have haux : ∀ (l : List (Fin (L v - 1))),
      (∀ (i : ℕ) (hi : i + 1 < l.length), (l[i + 1]'hi).val = (l[i]'(by omega)).val + 1) →
      IsDirWalk (routedLift D d L) (l.map fun ℓ => RoutedVert.layer v ℓ (pick v ℓ)) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b r =>
        intro hconsec
        have hab : b.val = a.val + 1 := hconsec 0 (by simp)
        have hlt : a.val + 1 + 1 < L v := by have := b.isLt; omega
        refine ⟨by simp [routedLift, rootOf, depthOf, hlt, hab], ih fun i hi => hconsec (i + 1) (by simpa using hi)⟩
  have htail : IsDirWalk (routedLift D d L) ((List.finRange (L v - 1)).map fun ℓ => RoutedVert.layer v ℓ (pick v ℓ)) :=
    haux (List.finRange (L v - 1)) fun i hi => by simp
  unfold routedBlock
  cases hfr : List.finRange (L v - 1) with
  | nil => trivial
  | cons a r =>
    have ha0 : a.val = 0 := by
      have h0 : (List.finRange (L v - 1))[0]'(by rw [hfr]; simp) = ⟨0, by
        have hpos : 0 < (List.finRange (L v - 1)).length := by rw [hfr]; simp
        rw [List.length_finRange] at hpos; exact hpos⟩ := by simp
      have h1 : (List.finRange (L v - 1))[0]'(by rw [hfr]; simp) = a := by simp [hfr]
      rw [h1] at h0; exact congrArg Fin.val h0
    have hlt : 0 + 1 < L v := by have := a.isLt; omega
    rw [hfr] at htail
    exact ⟨by simp [routedLift, rootOf, depthOf, hlt, ha0], htail⟩

/-- **Cycle Lifting Theorem:** For every simple directed cycle `c₀` of `D` and every layer selector
`pick`, `liftCycleWith d L pick c₀` is a simple directed cycle of `routedLift D d L` projecting
identically to `c₀`, with length `∑ v ∈ c₀.toFinset, L v`. -/
theorem liftCycleWith_spec {V : Type*} [DecidableEq V] {D : Digraph V} {d : ℕ} {L : V → ℕ}
    (hL : ∀ v, 1 ≤ L v) (pick : ∀ v : V, Fin (L v - 1) → Fin d)
    {c₀ : List V} (hc₀ : BT.IsDirCycle D c₀) :
    BT.IsDirCycle (routedLift D d L) (liftCycleWith d L pick c₀) ∧
    projRoots (liftCycleWith d L pick c₀) = c₀ ∧
    (liftCycleWith d L pick c₀).length = ∑ v ∈ c₀.toFinset, L v := by
  let R := routedLift D d L
  rcases hc₀ with ⟨hne, hnd, hwalk, hclose⟩
  have hproj : ∀ l : List V, projRoots (liftCycleWith d L pick l) = l := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      change projRoots (routedBlock d L pick a ++ liftCycleWith d L pick t) = a :: t
      rw [projRoots_append, projRoots_routedBlock, ih]; rfl
  have hflat_ne : ∀ l : List V, l ≠ [] → liftCycleWith d L pick l ≠ [] := fun l hl => by
    cases l with
    | nil => exact (hl rfl).elim
    | cons a t => simp [liftCycleWith, routedBlock]
  have hflat_head : ∀ (l : List V) (hl : l ≠ []),
      (liftCycleWith d L pick l).head (hflat_ne l hl) = .root (l.head hl) := fun l hl => by
    cases l with
    | nil => exact (hl rfl).elim
    | cons a t => simp [liftCycleWith, routedBlock]
  have hflat_last : ∀ (l : List V) (hl : l ≠ []),
      (liftCycleWith d L pick l).getLast (hflat_ne l hl) =
        (routedBlock d L pick (l.getLast hl)).getLast (List.cons_ne_nil _ _) := by
    intro l
    induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons a t ih =>
      intro _
      cases t with
      | nil => simp [liftCycleWith]
      | cons b r =>
        have hne_br : b :: r ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast_cons hne_br]
        calc (liftCycleWith d L pick (a :: b :: r)).getLast (hflat_ne (a :: b :: r) (List.cons_ne_nil _ _))
            = (routedBlock d L pick a ++ liftCycleWith d L pick (b :: r)).getLast
                (List.append_ne_nil_of_right_ne_nil _ (hflat_ne (b :: r) hne_br)) := rfl
          _ = (liftCycleWith d L pick (b :: r)).getLast (hflat_ne (b :: r) hne_br) :=
                List.getLast_append_of_ne_nil _ (hflat_ne (b :: r) hne_br)
          _ = (routedBlock d L pick ((b :: r).getLast hne_br)).getLast (List.cons_ne_nil _ _) := ih hne_br
  have hflat_walk : ∀ l : List V, IsDirWalk D l → IsDirWalk R (liftCycleWith d L pick l) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; simpa [liftCycleWith] using routedBlock_isDirWalk (D := D) a (hL a) pick
      | cons b r =>
        intro hw
        have hne_br : b :: r ≠ [] := List.cons_ne_nil _ _
        change IsDirWalk R (routedBlock d L pick a ++ liftCycleWith d L pick (b :: r))
        refine isDirWalk_append_arc (List.cons_ne_nil _ _) (hflat_ne (b :: r) hne_br)
          (routedBlock_isDirWalk a (hL a) pick) (ih hw.2) ?_
        rw [hflat_head (b :: r) hne_br, List.head_cons]
        obtain ⟨hr, hd⟩ := routedBlock_getLast_spec a (hL a) pick
        have hnot : ¬ depthOf ((routedBlock d L pick a).getLast (List.cons_ne_nil _ _)) + 1 <
            L (rootOf ((routedBlock d L pick a).getLast (List.cons_ne_nil _ _))) := by rw [hr]; omega
        simp only [R, routedLift, hnot, ↓reduceIte]
        exact ⟨rfl, hr.symm ▸ hw.1⟩
  have hflat_nd : ∀ l : List V, l.Nodup → (liftCycleWith d L pick l).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp [liftCycleWith]
    | cons a t ih =>
      intro hnd'
      rw [List.nodup_cons] at hnd'
      simp only [liftCycleWith, List.flatMap_cons, List.nodup_append]
      refine ⟨routedBlock_nodup pick a, ih hnd'.2, fun x hx y hy heq => ?_⟩
      subst heq
      rw [List.mem_flatMap] at hy
      obtain ⟨b, hbt, hxb⟩ := hy
      have ha : rootOf x = a := mem_routedBlock_rootOf hx
      have hb : rootOf x = b := mem_routedBlock_rootOf hxb
      exact hnd'.1 ((ha.symm.trans hb) ▸ hbt)
  have hcyc : BT.IsDirCycle R (liftCycleWith d L pick c₀) := by
    refine ⟨hflat_ne c₀ hne, hflat_nd c₀ hnd, hflat_walk c₀ hwalk, ?_⟩
    rw [hflat_last c₀ hne, hflat_head c₀ hne]
    obtain ⟨hr, hd⟩ := routedBlock_getLast_spec (c₀.getLast hne) (hL (c₀.getLast hne)) pick
    have hnot : ¬ depthOf ((routedBlock d L pick (c₀.getLast hne)).getLast (List.cons_ne_nil _ _)) + 1 <
        L (rootOf ((routedBlock d L pick (c₀.getLast hne)).getLast (List.cons_ne_nil _ _))) := by
      rw [hr]; omega
    simp only [R, routedLift, hnot, ↓reduceIte]
    exact ⟨rfl, hr.symm ▸ hclose⟩
  have hspec := routedLift_projRoots_spec hL hcyc
  rw [hproj c₀] at hspec
  exact ⟨hcyc, hproj c₀, hspec.2.2⟩

/-- **Exact Directed Girth Scaling under Constant Routing Lift:**
For `d ≥ 1`, `ℓ ≥ 1`, and any digraph `D` containing at least one directed cycle,
`directedGirth (routedLift D d (fun _ => ℓ)) = ℓ * directedGirth D`. -/
theorem directedGirth_routedLift_const {V : Type*} [DecidableEq V]
    (D : Digraph V) {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    (hex : ∃ c : List V, BT.IsDirCycle D c) :
    directedGirth (routedLift D d (fun _ => ℓ)) = ℓ * directedGirth D := by
  let L : V → ℕ := fun _ => ℓ
  let pick : ∀ v : V, Fin (L v - 1) → Fin d := fun _ _ => ⟨0, hd⟩
  obtain ⟨c₀, hc₀, hc₀_len⟩ := exists_isDirCycle_length_eq_directedGirth hex
  obtain ⟨hlift_cyc, _, hlift_len⟩ := liftCycleWith_spec (fun _ => hℓ) pick hc₀
  have hle : directedGirth (routedLift D d L) ≤ ℓ * directedGirth D := by
    have h1 := directedGirth_le_of_isDirCycle hlift_cyc
    have hsum : ∑ _v ∈ c₀.toFinset, ℓ = ℓ * c₀.length := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup hc₀.choose_spec.1, smul_eq_mul, mul_comm]
    rw [hlift_len, hsum, hc₀_len] at h1
    exact h1
  have hge : ℓ * directedGirth D ≤ directedGirth (routedLift D d L) := by
    obtain ⟨c, hc, hclen⟩ := exists_isDirCycle_length_eq_directedGirth ⟨_, hlift_cyc⟩
    obtain ⟨hproj_cyc, _, hlen_eq⟩ := routedLift_projRoots_spec (fun _ => hℓ) hc
    have hsum : ∑ _v ∈ (projRoots c).toFinset, ℓ = ℓ * (projRoots c).length := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup hproj_cyc.choose_spec.1, smul_eq_mul, mul_comm]
    have hdg := directedGirth_le_of_isDirCycle hproj_cyc
    rw [← hclen, hlen_eq, hsum]
    exact Nat.mul_le_mul_left ℓ hdg
  exact le_antisymm hle hge

/-- **Astra #131 `B2` Main Theorem — Exact Preservation of ALL SIX Invariants:**
For EVERY finite digraph `D`, `d ≥ 1`, and `L : V → ℕ` with `∀ v, 1 ≤ L v`, the routing lift
`R = routedLift D d L` satisfies:
`(p, p*, h, h*, ϑ, ϑ')(R) = (p, p*, h, h*, ϑ, ϑ')(D)`! -/
theorem routedLift_six_invariants {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {d : ℕ} (hd : 1 ≤ d) (L : V → ℕ) (hL : ∀ v, 1 ≤ L v) :
    vcycNum (routedLift D d L) = vcycNum D ∧
    CyclePacking.nuCycStar (routedLift D d L) = CyclePacking.nuCycStar D ∧
    fvsNum (routedLift D d L) = fvsNum D ∧
    CyclePacking.tauFvsStar (routedLift D d L) = CyclePacking.tauFvsStar D ∧
    LovaszTheta.lovaszTheta (cycleConflictGraph (routedLift D d L)) =
      LovaszTheta.lovaszTheta (cycleConflictGraph D) ∧
    LovaszTheta.schrijverTheta (cycleConflictGraph (routedLift D d L)) =
      LovaszTheta.schrijverTheta (cycleConflictGraph D) := by
  let R := routedLift D d L
  let pick : ∀ v : V, Fin (L v - 1) → Fin d := fun _ _ => ⟨0, hd⟩
  -- 1. `vcycNum R = vcycNum D`
  have hp_eq : vcycNum R = vcycNum D := by
    apply le_antisymm
    · rw [← hasKDisjointDirCycles_iff_le_vcycNum]
      obtain ⟨C, hC, hdisj⟩ := hasKDisjointDirCycles_vcycNum R
      refine ⟨fun i => projRoots (C i), fun i => (routedLift_projRoots_spec hL (hC i)).1,
        fun i j hij v hvi hvj => ?_⟩
      exact hdisj i j hij (.root v) (mem_projRoots_iff.mp hvi) (mem_projRoots_iff.mp hvj)
    · rw [← hasKDisjointDirCycles_iff_le_vcycNum]
      obtain ⟨C, hC, hdisj⟩ := hasKDisjointDirCycles_vcycNum D
      refine ⟨fun i => liftCycleWith d L pick (C i), fun i => (liftCycleWith_spec hL pick (hC i)).1,
        fun i j hij x hxi hxj => ?_⟩
      have hi_mem : rootOf x ∈ C i := by
        have hspec := routedLift_projRoots_spec hL (liftCycleWith_spec hL pick (hC i)).1
        rw [(liftCycleWith_spec hL pick (hC i)).2.1] at hspec
        have : rootOf x ∈ (C i).toFinset := hspec.2.1 ▸ Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hxi, rfl⟩
        exact List.mem_toFinset.mp this
      have hj_mem : rootOf x ∈ C j := by
        have hspec := routedLift_projRoots_spec hL (liftCycleWith_spec hL pick (hC j)).1
        rw [(liftCycleWith_spec hL pick (hC j)).2.1] at hspec
        have : rootOf x ∈ (C j).toFinset := hspec.2.1 ▸ Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hxj, rfl⟩
        exact List.mem_toFinset.mp this
      exact hdisj i j hij (rootOf x) hi_mem hj_mem
  -- 2. `fvsNum R = fvsNum D`
  have hh_eq : fvsNum R = fvsNum D := by
    apply le_antisymm
    · obtain ⟨S, hS_fvs, hS_card⟩ := exists_isFVS_card_eq_fvsNum D
      have hT_fvs : IsFVS R (S.image RoutedVert.root) := by
        intro c hc
        obtain ⟨v, hvc, hvS⟩ := hS_fvs (projRoots c) (routedLift_projRoots_spec hL hc).1
        exact ⟨.root v, mem_projRoots_iff.mp hvc, Finset.mem_image.mpr ⟨v, hvS, rfl⟩⟩
      calc fvsNum R ≤ (S.image RoutedVert.root).card := fvsNum_le_of_isFVS hT_fvs
        _ ≤ S.card := Finset.card_image_le
        _ = fvsNum D := hS_card
    · obtain ⟨T, hT_fvs, hT_card⟩ := exists_isFVS_card_eq_fvsNum R
      have hS_fvs : IsFVS D (T.image rootOf) := by
        intro c₀ hc₀
        obtain ⟨hlift_cyc, hproj_eq, _⟩ := liftCycleWith_spec hL pick hc₀
        obtain ⟨x, hx_lift, hxT⟩ := hT_fvs _ hlift_cyc
        have hroot_mem : rootOf x ∈ c₀ := by
          have hspec := routedLift_projRoots_spec hL hlift_cyc
          rw [hproj_eq] at hspec
          exact List.mem_toFinset.mp (hspec.2.1 ▸ Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx_lift, rfl⟩)
        exact ⟨rootOf x, hroot_mem, Finset.mem_image.mpr ⟨x, hxT, rfl⟩⟩
      calc fvsNum D ≤ (T.image rootOf).card := fvsNum_le_of_isFVS hS_fvs
        _ ≤ T.card := Finset.card_image_le
        _ = fvsNum R := hT_card
  -- 3. Canonical CycleSet projection `π : CycleSet R → CycleSet D` and section `ι : CycleSet D → CycleSet R`
  let π : CyclePacking.CycleSet R → CyclePacking.CycleSet D := fun C =>
    ⟨C.1.image rootOf, by
      obtain ⟨c, hc, hcS⟩ := C.2
      have hspec := routedLift_projRoots_spec hL ((isDirCycle_iff_cyclePacking R c).mpr hc)
      exact ⟨projRoots c, (isDirCycle_iff_cyclePacking D _).mp hspec.1, (hcS ▸ hspec.2.1).symm⟩⟩
  let ι : CyclePacking.CycleSet D → CyclePacking.CycleSet R := fun C =>
    ⟨C.1.biUnion (fun v => (routedBlock d L pick v).toFinset), by
      obtain ⟨c₀, hc₀, hc₀S⟩ := C.2
      obtain ⟨hlift_cyc, _, _⟩ := liftCycleWith_spec hL pick ((isDirCycle_iff_cyclePacking D c₀).mpr hc₀)
      refine ⟨liftCycleWith d L pick c₀, (isDirCycle_iff_cyclePacking R _).mp hlift_cyc, ?_⟩
      ext x
      simp only [List.mem_toFinset, liftCycleWith, List.mem_flatMap, Finset.mem_biUnion, ← hc₀S]⟩
  have hsec : ∀ C : CyclePacking.CycleSet D, π (ι C) = C := fun C => by
    apply Subtype.ext
    ext v
    simp only [π, ι, Finset.mem_image, Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · rintro ⟨x, ⟨u, huC, hxu⟩, rfl⟩
      rwa [mem_routedBlock_rootOf hxu]
    · intro hvC
      exact ⟨.root v, ⟨v, hvC, List.mem_cons_self⟩, rfl⟩
  have hroot_in_C : ∀ (C : CyclePacking.CycleSet R) (v : V), v ∈ (π C).1 → RoutedVert.root v ∈ C.1 := by
    intro C v hv
    obtain ⟨c, hc, hcS⟩ := C.2
    have hspec := routedLift_projRoots_spec hL ((isDirCycle_iff_cyclePacking R c).mpr hc)
    have hv' : v ∈ (projRoots c).toFinset := by
      have : (π C).1 = c.toFinset.image rootOf := by simp [π, hcS]
      rw [this, hspec.2.1] at hv; exact hv
    rw [← hcS, List.mem_toFinset]
    exact mem_projRoots_iff.mp (List.mem_toFinset.mp hv')
  -- 4. Exact clique-substitution structure of `cycleConflictGraph R` over `cycleConflictGraph D`!
  have hadj_iff : ∀ C₁ C₂ : CyclePacking.CycleSet R, C₁ ≠ C₂ →
      ((cycleConflictGraph R).Adj C₁ C₂ ↔ π C₁ = π C₂ ∨ (cycleConflictGraph D).Adj (π C₁) (π C₂)) := by
    intro C₁ C₂ hne
    have hdisj_iff : Disjoint C₁.1 C₂.1 ↔ Disjoint (π C₁).1 (π C₂).1 := by
      constructor
      · intro hd
        rw [Finset.disjoint_left] at hd ⊢
        intro v hv1 hv2
        exact hd (hroot_in_C C₁ v hv1) (hroot_in_C C₂ v hv2)
      · intro hd
        rw [Finset.disjoint_left] at hd ⊢
        intro x hx1 hx2
        exact hd (Finset.mem_image.mpr ⟨x, hx1, rfl⟩) (Finset.mem_image.mpr ⟨x, hx2, rfl⟩)
    have hnonempty : ∀ C : CyclePacking.CycleSet D, C.1.Nonempty := fun C => by
      obtain ⟨c, hc, hcS⟩ := C.2
      exact ⟨c.head hc.choose, hcS ▸ List.mem_toFinset.mpr (List.head_mem _)⟩
    simp only [cycleConflictGraph, LovaszTheta.conflictGraph, hne, ne_eq, not_false_eq_true, true_and]
    rw [hdisj_iff]
    constructor
    · intro hndisj
      by_cases hπ : π C₁ = π C₂
      · exact Or.inl hπ
      · exact Or.inr ⟨hπ, hndisj⟩
    · rintro (hπ | ⟨_, hndisj⟩)
      · rw [hπ]
        obtain ⟨v, hv⟩ := hnonempty (π C₂)
        exact Finset.not_disjoint_iff.mpr ⟨v, hv, hv⟩
      · exact hndisj
  obtain ⟨hϑ_eq, hϑ'_eq⟩ := theta_cliqueSubst π ι hsec hadj_iff
  -- 5. `tauFvsStar R = tauFvsStar D` and `nuCycStar R = nuCycStar D`
  have htau_eq : CyclePacking.tauFvsStar R = CyclePacking.tauFvsStar D := by
    have hmat_eq : ∀ {W : Type _} [Fintype W] [DecidableEq W] (G : Digraph W) (x : W → ℝ)
        (C : CyclePacking.CycleSet G),
        DPCG.matVec (CyclePacking.cycleIncidence G) x C = ∑ v ∈ C.1, x v := fun G x C => by
      simp only [DPCG.matVec, CyclePacking.cycleIncidence, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcov_ne : ∀ {W : Type _} [Fintype W] [DecidableEq W] (G : Digraph W),
        {s : ℝ | ∃ x : W → ℝ, DPCG.IsCover (CyclePacking.cycleIncidence G) x ∧ s = ∑ v : W, x v}.Nonempty := by
      intro W _ _ G
      refine ⟨(Fintype.card W : ℝ), fun _ => 1, ⟨fun _ => zero_le_one, fun C => ?_⟩, by simp⟩
      rw [hmat_eq G]
      obtain ⟨c, hc, hcS⟩ := C.2
      have hpos : 1 ≤ C.1.card := Finset.card_pos.mpr ⟨c.head hc.choose, hcS ▸ List.mem_toFinset.mpr (List.head_mem _)⟩
      simpa using (Nat.cast_le (α := ℝ).mpr hpos)
    have hcov_bdd : ∀ {W : Type _} [Fintype W] [DecidableEq W] (G : Digraph W),
        BddBelow {s : ℝ | ∃ x : W → ℝ, DPCG.IsCover (CyclePacking.cycleIncidence G) x ∧ s = ∑ v : W, x v} := by
      intro W _ _ G
      exact ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact Finset.sum_nonneg fun v _ => hx.1 v⟩
    unfold CyclePacking.tauFvsStar DPCG.tauStar
    apply le_antisymm
    · refine le_csInf (hcov_ne D) ?_
      rintro _ ⟨x, hx, rfl⟩
      let xR : RoutedVert V d L → ℝ := fun a => match a with | .root v => x v | .layer _ _ _ => 0
      have hxR : DPCG.IsCover (CyclePacking.cycleIncidence R) xR := by
        refine ⟨fun a => by cases a <;> simp [xR, hx.1], fun C => ?_⟩
        rw [hmat_eq R]
        have hsub : (π C).1.image RoutedVert.root ⊆ C.1 := fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
          exact hroot_in_C C v hv
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := xR) hsub fun a _ _ => by
          cases a with | root v => exact hx.1 v | layer _ _ _ => exact le_rfl
        have hinj : Function.Injective (RoutedVert.root (V := V) (d := d) (L := L)) := fun a b h => by cases h; rfl
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hle
        have hcov := hx.2 (π C)
        rw [hmat_eq D] at hcov
        exact hcov.trans hle
      have hsum : ∑ a : RoutedVert V d L, xR a = ∑ v : V, x v := by
        rw [← Equiv.sum_comp (routedVertEquiv V d L).symm, Fintype.sum_sum_type]
        have h0 : ∑ p : (Σ v : V, Fin (L v - 1) × Fin d), xR ((routedVertEquiv V d L).symm (Sum.inr p)) = 0 :=
          Finset.sum_eq_zero fun p _ => rfl
        rw [h0, add_zero]; rfl
      exact csInf_le (hcov_bdd R) ⟨xR, hxR, hsum.symm⟩
    · refine le_csInf (hcov_ne R) ?_
      rintro _ ⟨xR, hxR, rfl⟩
      let xD : V → ℝ := fun v => ∑ a ∈ Finset.univ.filter (fun z : RoutedVert V d L => rootOf z = v), xR a
      have hxD : DPCG.IsCover (CyclePacking.cycleIncidence D) xD := by
        refine ⟨fun v => Finset.sum_nonneg fun a _ => hxR.1 a, fun C => ?_⟩
        rw [hmat_eq D]
        have hsub : (ι C).1 ⊆ C.1.biUnion (fun v => Finset.univ.filter fun a : RoutedVert V d L => rootOf a = v) := by
          intro a ha
          rcases Finset.mem_biUnion.mp ha with ⟨v, hvC, hav⟩
          exact Finset.mem_biUnion.mpr ⟨v, hvC, Finset.mem_filter.mpr ⟨Finset.mem_univ a,
            mem_routedBlock_rootOf (List.mem_toFinset.mp hav)⟩⟩
        have hdisj : Set.PairwiseDisjoint (C.1 : Set V)
            (fun v => Finset.univ.filter fun a : RoutedVert V d L => rootOf a = v) := by
          intro u _ v _ huv
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro a ha1 ha2
          exact huv ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
        have hsum_eq : ∑ v ∈ C.1, xD v =
            ∑ a ∈ C.1.biUnion (fun v => Finset.univ.filter fun z : RoutedVert V d L => rootOf z = v), xR a :=
          (Finset.sum_biUnion hdisj).symm
        rw [hsum_eq]
        have hcov := hxR.2 (ι C)
        rw [hmat_eq R] at hcov
        exact hcov.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hxR.1 a)
      have hsum : ∑ v : V, xD v = ∑ a : RoutedVert V d L, xR a :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := rootOf)
          (fun _ _ => Finset.mem_univ _) xR
      exact csInf_le (hcov_bdd D) ⟨xD, hxD, hsum.symm⟩
  have hnu_eq : CyclePacking.nuCycStar R = CyclePacking.nuCycStar D := by
    by_cases hC : Nonempty (CyclePacking.CycleSet D)
    · have : Nonempty (CyclePacking.CycleSet D) := hC
      have : Nonempty (CyclePacking.CycleSet R) := ⟨ι (Classical.arbitrary _)⟩
      have hVne : Nonempty V := by
        obtain ⟨c, hc, _⟩ := (Classical.arbitrary (CyclePacking.CycleSet D)).2
        exact ⟨c.head hc.choose⟩
      have : Nonempty (RoutedVert V d L) := ⟨.root (Classical.arbitrary V)⟩
      have hrow_pos : ∀ {W : Type _} [Fintype W] [DecidableEq W] (G : Digraph W) (C : CyclePacking.CycleSet G),
          0 < ∑ v : W, CyclePacking.cycleIncidence G C v := by
        intro W _ _ G C
        obtain ⟨c, hc, hcS⟩ := C.2
        have hsum : ∑ v : W, CyclePacking.cycleIncidence G C v = (C.1.card : ℝ) := by
          simp only [CyclePacking.cycleIncidence, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c.head hc.choose, hcS ▸ List.mem_toFinset.mpr (List.head_mem _)⟩)
      have hD_dual : CyclePacking.tauFvsStar D = CyclePacking.nuCycStar D :=
        DPCG.tauStar_eq_nuStar (hrow_pos D)
      have hR_dual : CyclePacking.tauFvsStar R = CyclePacking.nuCycStar R :=
        DPCG.tauStar_eq_nuStar (hrow_pos R)
      rw [← hR_dual, ← hD_dual, htau_eq]
    · have hED : IsEmpty (CyclePacking.CycleSet D) := not_nonempty_iff.mp hC
      have hER : IsEmpty (CyclePacking.CycleSet R) := ⟨fun C => hED.elim (π C)⟩
      have hnu0 : ∀ {W : Type _} [Fintype W] [DecidableEq W] (G : Digraph W) [IsEmpty (CyclePacking.CycleSet G)],
          CyclePacking.nuCycStar G = 0 := by
        intro W _ _ G hE
        unfold CyclePacking.nuCycStar DPCG.nuStar
        have hset : {s : ℝ | ∃ y : CyclePacking.CycleSet G → ℝ, DPCG.IsPack (CyclePacking.cycleIncidence G) y ∧
            s = ∑ C : CyclePacking.CycleSet G, y C} = {0} := by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨y, _, rfl⟩; simp
          · rintro rfl
            exact ⟨fun C => hE.elim C, ⟨fun C => hE.elim C, fun v => by simp [DPCG.matTVec]⟩, by simp⟩
        rw [hset, csSup_singleton]
      rw [hnu0 R, hnu0 D]
  exact ⟨hp_eq, hnu_eq, hh_eq, htau_eq, hϑ_eq, hϑ'_eq⟩

/-! ### 4.4 High-Girth Oriented BT Threshold Equivalence Theorem (`B2` Corollary) -/

/-- Out-degree `d` forces `k` pairwise vertex-disjoint directed cycles over ALL finite nonempty
loopless digraphs (arbitrary digons allowed). -/
def ForcesKCycles (k d : ℕ) : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
    (∀ v : Fin n, d ≤ outDeg D v) → HasKDisjointDirCycles D k

/-- Out-degree `d` forces `k` pairwise vertex-disjoint directed cycles over all finite nonempty
strongly connected, bipartite, oriented digraphs of directed girth at least `g`. -/
def ForcesKCyclesHighGirthBipartiteOriented (k g d : ℕ) : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
    D.IsStronglyConnected →
    IsOriented D →
    (∃ col : Fin n → Bool, ∀ u v : Fin n, D.adj u v → col u ≠ col v) →
    (∀ c : List (Fin n), BT.IsDirCycle D c → g ≤ c.length) →
    (∀ v : Fin n, d ≤ outDeg D v) →
    HasKDisjointDirCycles D k

/-- Least forcing out-degree for `k` disjoint directed cycles over all finite nonempty digraphs. -/
noncomputable def minForcingOutDeg (k : ℕ) : ℕ :=
  sInf {d : ℕ | ForcesKCycles k d}

/-- Least forcing out-degree for `k` disjoint directed cycles over strongly connected bipartite
orientations of directed girth at least `g`. -/
noncomputable def minForcingOutDegHighGirth (k g : ℕ) : ℕ :=
  sInf {d : ℕ | ForcesKCyclesHighGirthBipartiteOriented k g d}

/-- Even directed cycle `C_{2m}` on `Fin (2 * m)` (`m ≥ 2`): strongly connected, bipartite,
oriented, girth `2 * m`, `outDeg = 1`, and `vcycNum = 1`. -/
private def evenDirCycle (m : ℕ) (_hm : 2 ≤ m) : Digraph (Fin (2 * m)) where
  adj u v := v.val = (u.val + 1) % (2 * m)
  loopless u h := by
    have hu := u.isLt
    by_cases hlast : u.val + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt hlast] at h; omega
    · rw [show u.val + 1 = 2 * m by omega, Nat.mod_self] at h; omega

private lemma evenDirCycle_props (m : ℕ) (hm : 2 ≤ m) :
    (evenDirCycle m hm).IsStronglyConnected ∧
    IsOriented (evenDirCycle m hm) ∧
    (∃ col : Fin (2 * m) → Bool, ∀ u v, (evenDirCycle m hm).adj u v → col u ≠ col v) ∧
    (∀ c : List (Fin (2 * m)), BT.IsDirCycle (evenDirCycle m hm) c → 2 * m ≤ c.length) ∧
    (∀ v : Fin (2 * m), outDeg (evenDirCycle m hm) v = 1) ∧
    ¬ HasKDisjointDirCycles (evenDirCycle m hm) 2 := by
  let C := evenDirCycle m hm
  have hstep : ∀ (k : ℕ) (u : Fin (2 * m)),
      C.Reaches u ⟨(u.val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
    intro k; induction k with
    | zero => intro u; simp only [Nat.add_zero, Nat.mod_eq_of_lt u.isLt, Fin.eta]; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro u
      have hadj : C.adj ⟨(u.val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩
          ⟨(u.val + (k + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
        change (u.val + (k + 1)) % (2 * m) = ((u.val + k) % (2 * m) + 1) % (2 * m)
        rw [Nat.mod_add_mod, Nat.add_assoc]
      exact (ih u).trans (Relation.ReflTransGen.single hadj)
  have hsc : C.IsStronglyConnected := fun u v => by
    have h := hstep (2 * m + v.val - u.val) u
    have hmod : (u.val + (2 * m + v.val - u.val)) % (2 * m) = v.val := by
      have : u.val + (2 * m + v.val - u.val) = v.val + 2 * m := by have := u.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    have hfin : (⟨(u.val + (2 * m + v.val - u.val)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = v :=
      Fin.ext hmod
    rwa [hfin] at h
  have hori : IsOriented C := fun u v huv hvu => by
    change v.val = (u.val + 1) % (2 * m) at huv
    change u.val = (v.val + 1) % (2 * m) at hvu
    have h2 : u.val = (u.val + 2) % (2 * m) := by
      calc u.val = (v.val + 1) % (2 * m) := hvu
        _ = ((u.val + 1) % (2 * m) + 1) % (2 * m) := by rw [huv]
        _ = (u.val + 2) % (2 * m) := by rw [Nat.mod_add_mod, Nat.add_assoc]
    have hu := u.isLt
    by_cases hlt : u.val + 2 < 2 * m
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · have hsub : u.val + 2 = (u.val + 2 - 2 * m) + 2 * m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hbip : ∃ col : Fin (2 * m) → Bool, ∀ u v, C.adj u v → col u ≠ col v := by
    refine ⟨fun u => decide (Odd u.val), fun u v huv => ?_⟩
    dsimp only
    change v.val = (u.val + 1) % (2 * m) at huv
    have hu := u.isLt
    by_cases hlt : u.val + 1 < 2 * m
    · rw [Nat.mod_eq_of_lt hlt] at huv; rw [huv]
      rcases Nat.even_or_odd u.val with hev | hodd
      · simp [Nat.not_odd_iff_even.mpr hev, hev.add_one]
      · simp [hodd, Nat.not_odd_iff_even.mpr hodd.add_one]
    · have hulast : u.val = 2 * m - 1 := by omega
      rw [show u.val + 1 = 2 * m by omega, Nat.mod_self] at huv
      rw [hulast, huv]
      have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      have hnot0 : ¬ Odd (0 : ℕ) := by decide
      simp [hodd, hnot0]
  have hall_mem : ∀ (c : List (Fin (2 * m))), BT.IsDirCycle C c → ∀ v : Fin (2 * m), v ∈ c := by
    intro c hc
    have hsucc_mem : ∀ x ∈ c, (⟨(x.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ∈ c := by
      intro x hxc
      rcases hc with ⟨hne, _, hwalk, hclose⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxc
      have hlen2 := dicycle_length_ge_two ⟨hne, ‹_›, hwalk, hclose⟩
      have hstep_c : ∀ (l : List (Fin (2 * m))), IsDirWalk C l →
          ∀ (k : ℕ) (hk : k + 1 < l.length), C.adj (l[k]'(by omega)) (l[k + 1]'hk) := by
        intro l; induction l with
        | nil => intro _ _ hk; simp at hk
        | cons a t ih =>
          intro hw k hk; cases t with
          | nil => simp at hk
          | cons b r => cases k with | zero => exact hw.1 | succ k' => exact ih hw.2 k' (by simpa using hk)
      by_cases hlast : i + 1 < c.length
      · have hadj := hstep_c c hwalk i hlast
        have heq : (⟨((c[i]'hi).val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = c[i + 1]'hlast :=
          Fin.ext hadj.symm
        rw [heq]; exact List.getElem_mem hlast
      · have hilast : i = c.length - 1 := by omega
        have h1 : c[i]'hi = c.getLast hne := by rw [List.getLast_eq_getElem hne]; congr 1
        have heq : (⟨((c[i]'hi).val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = c.head hne := by
          rw [h1]; exact Fin.ext hclose.symm
        rw [heq]; exact List.head_mem hne
    have hpow_mem : ∀ (k : ℕ) (x : Fin (2 * m)), x ∈ c →
        (⟨(x.val + k) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ∈ c := by
      intro k; induction k with
      | zero => intro x hx; simpa [Nat.mod_eq_of_lt x.isLt] using hx
      | succ k ih =>
        intro x hx
        have h1 := hsucc_mem _ (ih x hx)
        have hmod : ((x.val + k) % (2 * m) + 1) % (2 * m) = (x.val + (k + 1)) % (2 * m) := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        have hfin : (⟨((x.val + k) % (2 * m) + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
            ⟨(x.val + (k + 1)) % (2 * m), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        rwa [hfin] at h1
    intro v
    let x₀ := c.head hc.choose
    have hx₀ : x₀ ∈ c := List.head_mem hc.choose
    have h := hpow_mem (2 * m + v.val - x₀.val) x₀ hx₀
    have hmod : (x₀.val + (2 * m + v.val - x₀.val)) % (2 * m) = v.val := by
      have : x₀.val + (2 * m + v.val - x₀.val) = v.val + 2 * m := by have := x₀.isLt; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    have hfin : (⟨(x₀.val + (2 * m + v.val - x₀.val)) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) = v :=
      Fin.ext hmod
    rwa [hfin] at h
  have hgirth : ∀ c : List (Fin (2 * m)), BT.IsDirCycle C c → 2 * m ≤ c.length := fun c hc => by
    have huniv : c.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v =>
      List.mem_toFinset.mpr (hall_mem c hc v)
    have hcard := congrArg Finset.card huniv
    rw [List.toFinset_card_of_nodup hc.choose_spec.1, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hout1 : ∀ v : Fin (2 * m), outDeg C v = 1 := fun v => by
    have heq : (Finset.univ.filter fun u : Fin (2 * m) => C.adj v u) =
        {⟨(v.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, C, evenDirCycle]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    unfold outDeg; rw [heq, Finset.card_singleton]
  have hno2 : ¬ HasKDisjointDirCycles C 2 := by
    rintro ⟨Cs, hCs, hdisj⟩
    exact hdisj 0 1 (by decide) ⟨0, by omega⟩ (hall_mem _ (hCs 0) _) (hall_mem _ (hCs 1) _)
  exact ⟨hsc, hori, hbip, hgirth, hout1, hno2⟩

/-- **Astra #131 `B2` High-Girth Oriented BT Threshold Equivalence (Pointwise Form):**
For EVERY `k ≥ 2`, EVERY directed girth floor `g`, and EVERY out-degree `d`, `d` forces `k`
vertex-disjoint directed cycles over strongly connected bipartite orientations of directed girth
`≥ g` IF AND ONLY IF `d` forces `k` vertex-disjoint directed cycles over ALL finite digraphs! -/
theorem highGirth_bipartite_oriented_forces_iff {k : ℕ} (hk : 2 ≤ k) (g d : ℕ) :
    ForcesKCyclesHighGirthBipartiteOriented k g d ↔ ForcesKCycles k d := by
  constructor
  · intro hHG
    by_cases hd0 : d = 0
    · subst hd0
      -- `ForcesKCyclesHighGirthBipartiteOriented k g 0` is impossible (witnessed by `evenDirCycle`).
      exfalso
      let m := max 2 g
      have hm : 2 ≤ m := le_max_left _ _
      obtain ⟨hsc, hori, hbip, hgirth, _, hno2⟩ := evenDirCycle_props m hm
      have hhas := hHG (2 * m) (by omega) (evenDirCycle m hm) hsc hori hbip
        (fun c hc => le_trans (by omega : g ≤ 2 * m) (hgirth c hc)) (fun _ => Nat.zero_le _)
      exact hno2 (hasKDisjointDirCycles_mono_k hk hhas)
    · have hd1 : 1 ≤ d := by omega
      intro n hn D hdeg
      by_contra hno
      -- Pass to a sink SCC `D₁ = D.induce (scc D u₀)`.
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨u₀, hu₀_out⟩ := exists_sink_scc D
      let S := scc D u₀
      have hSne : S.Nonempty := scc_nonempty D u₀
      let D₁ := D.induce S
      have hD₁_sc : D₁.IsStronglyConnected := scc_induce_isStronglyConnected D u₀
      have hD₁_deg : ∀ v : {v : Fin n // v ∈ S}, d ≤ outDeg D₁ v := fun v => by
        have heq : outDeg D₁ v = outDeg D v.1 := by
          refine Finset.card_bij (fun w _ => w.1)
            (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
          have hvw : D.adj v.1 w := (Finset.mem_filter.mp hw).2
          exact ⟨⟨w, hu₀_out v.1 v.2 w hvw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, rfl⟩
        rw [heq]; exact hdeg v.1
      have hD₁_no : ¬ HasKDisjointDirCycles D₁ k := fun h =>
        hno (hasKDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective (fun _ _ h => h) h)
      -- Apply constant even routing lift `ℓ = 2 * max 1 g`!
      let ℓ := 2 * max 1 g
      have hℓ2 : 2 ≤ ℓ := by omega
      have hℓ_even : Even ℓ := ⟨max 1 g, by dsimp only [ℓ]; ring⟩
      let R := routedLift D₁ d (fun _ => ℓ)
      have hR_sc : R.IsStronglyConnected :=
        isStronglyConnected_routedLift D₁ hd1 (fun _ => ℓ) (fun _ => by omega)
          (fun v => hd1.trans (hD₁_deg v)) hD₁_sc
      have hR_ori : IsOriented R :=
        isOriented_routedLift D₁ d (fun _ => ℓ) (fun _ => by omega) (fun _ _ _ => Or.inl hℓ2)
      have hR_bip := isBipartite_routedLift_const_even D₁ d ℓ hℓ2 hℓ_even
      have hR_deg : ∀ x, d ≤ outDeg R x := minOutDeg_routedLift D₁ (fun _ => ℓ) (fun _ => by omega) hD₁_deg
      have hR_girth : ∀ c : List (RoutedVert {v : Fin n // v ∈ S} d (fun _ => ℓ)),
          BT.IsDirCycle R c → g ≤ c.length := by
        intro c hc
        obtain ⟨hproj_cyc, _, hlen⟩ := routedLift_projRoots_spec (fun _ => by omega) hc
        have hlen2 := dicycle_length_ge_two hproj_cyc
        have hsum : ∑ _v ∈ (projRoots c).toFinset, ℓ = ℓ * (projRoots c).length := by
          rw [Finset.sum_const, List.toFinset_card_of_nodup hproj_cyc.choose_spec.1, smul_eq_mul, mul_comm]
        rw [hlen, hsum]
        have : ℓ * 2 ≤ ℓ * (projRoots c).length := Nat.mul_le_mul_left ℓ hlen2
        omega
      have hR_no : ¬ HasKDisjointDirCycles R k := by
        rw [hasKDisjointDirCycles_iff_le_vcycNum, (routedLift_six_invariants D₁ hd1 (fun _ => ℓ) (fun _ => by omega)).1,
          ← hasKDisjointDirCycles_iff_le_vcycNum]
        exact hD₁_no
      -- Transport `R` to `Fin (Fintype.card _)` and contradict `hHG`.
      let N := Fintype.card (RoutedVert {v : Fin n // v ∈ S} d (fun _ => ℓ))
      have hNpos : 0 < N := by
        obtain ⟨u, hu⟩ := hSne
        exact Fintype.card_pos_iff.mpr ⟨RoutedVert.root ⟨u, hu⟩⟩
      let e : Fin N ≃ RoutedVert {v : Fin n // v ∈ S} d (fun _ => ℓ) := (Fintype.equivFin _).symm
      let Rfin := R.comap e
      have hRfin_sc : Rfin.IsStronglyConnected := fun a b => by
        have hre := hR_sc (e a) (e b)
        have hmap : ∀ x y, R.Reaches x y → Rfin.Reaches (e.symm x) (e.symm y) := fun x y h => by
          induction h using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head p q hpq _ ih =>
            exact Relation.ReflTransGen.head (by simpa [Rfin, Digraph.comap] using hpq) ih
        simpa using hmap (e a) (e b) hre
      have hRfin_ori : IsOriented Rfin := fun a b h1 h2 => hR_ori (e a) (e b) h1 h2
      have hRfin_bip : ∃ col : Fin N → Bool, ∀ a b, Rfin.adj a b → col a ≠ col b := by
        obtain ⟨col, hcol⟩ := hR_bip
        exact ⟨col ∘ e, fun a b hab => hcol (e a) (e b) hab⟩
      have hRfin_girth : ∀ c : List (Fin N), BT.IsDirCycle Rfin c → g ≤ c.length := by
        intro c hc
        have hwalk_m : ∀ l : List (Fin N), IsDirWalk Rfin l → IsDirWalk R (l.map e) := by
          intro l; induction l with
          | nil => intro _; trivial
          | cons a t ih => cases t with | nil => intro _; trivial | cons b r => intro hw; exact ⟨hw.1, ih hw.2⟩
        rcases hc with ⟨hne, hnd, hw, hcl⟩
        have hcR : BT.IsDirCycle R (c.map e) :=
          ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h), hnd.map e.injective, hwalk_m c hw,
           by rw [List.getLast_map, List.head_map]; exact hcl⟩
        simpa using hR_girth (c.map e) hcR
      have hRfin_deg : ∀ a : Fin N, d ≤ outDeg Rfin a := fun a => by
        have heq : outDeg Rfin a = outDeg R (e a) := by
          refine Finset.card_bij (fun b _ => e b)
            (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h => e.injective h)
            (fun x hx => ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [Rfin, Digraph.comap] using (Finset.mem_filter.mp hx).2⟩, e.apply_symm_apply x⟩)
        rw [heq]; exact hR_deg (e a)
      have hhas := hHG N hNpos Rfin hRfin_sc hRfin_ori hRfin_bip hRfin_girth hRfin_deg
      exact hR_no (hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) hhas)
  · intro hAll n hn D _ _ _ _ hdeg
    exact hAll n hn D hdeg

/-- **High-Girth Oriented BT Least Forcing Degree Equality:**
For EVERY `k ≥ 2` and EVERY directed girth floor `g`, the least forcing out-degree over strongly
connected bipartite orientations of directed girth `≥ g` equals the unrestricted least forcing
out-degree. -/
theorem minForcingOutDeg_highGirth_eq {k : ℕ} (hk : 2 ≤ k) (g : ℕ) :
    minForcingOutDegHighGirth k g = minForcingOutDeg k := by
  unfold minForcingOutDegHighGirth minForcingOutDeg
  congr 1
  ext d
  exact highGirth_bipartite_oriented_forces_iff hk g d

/-! ### 4.5 Exact Sharpness on `K_{2k-1}^↔` & Routed Lifts, Oriented `k = 3, 4` Thresholds, & Binary Optimal-Price Uniqueness (`B3`) -/

/-- Exact strongly-connected property of `completeBidir n`. -/
lemma completeBidir_isStronglyConnected (n : ℕ) : (completeBidir n).IsStronglyConnected := fun u v => by
  by_cases h : u = v
  · subst h; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h

/-- Exact directed girth `2` of `completeBidir n` for `n ≥ 2`. -/
lemma completeBidir_directedGirth {n : ℕ} (hn : 2 ≤ n) :
    directedGirth (completeBidir n) = 2 := by
  have h2 : BT.IsDirCycle (completeBidir n) [⟨0, by omega⟩, ⟨1, by omega⟩] :=
    isDirCycle_digon (by intro h; simp only [Fin.mk.injEq] at h; omega)
      (by intro h; simp only [Fin.mk.injEq] at h; omega)
  have hle : directedGirth (completeBidir n) ≤ 2 := directedGirth_le_of_isDirCycle h2
  obtain ⟨c, hc, hlen⟩ := exists_isDirCycle_length_eq_directedGirth ⟨_, h2⟩
  have hge := dicycle_length_ge_two hc
  omega

/-- Exact six invariants `(p, p*, h, h*, ϑ, ϑ')` on `completeBidir n` for EVERY `n ≥ 4`:
- `vcycNum = n / 2`
- `nuCycStar = n / 2`
- `fvsNum = n - 1`
- `tauFvsStar = n / 2`
- `lovaszTheta (cycleConflictGraph (completeBidir n)) = n / 2`
- `schrijverTheta (cycleConflictGraph (completeBidir n)) = n / 2`
using the explicit entrywise-nonnegative PSD matrix `X = (I + A / (n - 3)) / M` on digon pairs
proved PSD via a direct sum-of-squares identity. -/
theorem completeBidir_six_invariants {n : ℕ} (hn : 4 ≤ n) :
    vcycNum (completeBidir n) = n / 2 ∧
    CyclePacking.nuCycStar (completeBidir n) = (n : ℝ) / 2 ∧
    fvsNum (completeBidir n) = n - 1 ∧
    CyclePacking.tauFvsStar (completeBidir n) = (n : ℝ) / 2 ∧
    LovaszTheta.lovaszTheta (cycleConflictGraph (completeBidir n)) = (n : ℝ) / 2 ∧
    LovaszTheta.schrijverTheta (cycleConflictGraph (completeBidir n)) = (n : ℝ) / 2 := by
  let D := completeBidir n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- 1. `vcycNum D = n / 2`.
  have hvcyc : vcycNum D = n / 2 := by
    refine vcycNum_eq_of_le_of_not_succ ?_ ?_
    · refine ⟨fun i : Fin (n / 2) => [⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩],
        fun i => isDirCycle_digon (by intro h; simp only [Fin.mk.injEq] at h; omega)
          (by intro h; simp only [Fin.mk.injEq] at h; omega),
        fun i j hij x hxi hxj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases hxi with rfl | rfl <;> rcases hxj with h | h <;>
        (simp only [Fin.mk.injEq] at h; omega)
    · intro h
      have h2 := hasKDisjointDirCycles_two_mul_le h
      rw [Fintype.card_fin] at h2
      omega
  -- 2. `fvsNum D = n - 1`.
  have hfvs : fvsNum D = n - 1 := by
    let S₀ : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
    have hS₀_fvs : IsFVS D S₀ := by
      intro c hc
      have hlen2 := dicycle_length_ge_two hc
      have hcard : 2 ≤ c.toFinset.card := by
        rw [List.toFinset_card_of_nodup hc.choose_spec.1]; exact hlen2
      have hnot_sub : ¬ c.toFinset ⊆ ({⟨0, by omega⟩} : Finset (Fin n)) := fun hsub => by
        have := Finset.card_le_card hsub; simp at this; omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨v, hv_c, hv_ne0⟩ := hnot_sub
      refine ⟨v, List.mem_toFinset.mp hv_c, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩⟩
      simpa using hv_ne0
    have hS₀_card : S₀.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hle : fvsNum D ≤ n - 1 := hS₀_card ▸ fvsNum_le_of_isFVS hS₀_fvs
    have hge : n - 1 ≤ fvsNum D := by
      obtain ⟨S, hSfvs, hSc⟩ := exists_isFVS_card_eq_fvsNum D
      by_contra hlt
      have hcompl_ge2 : 2 ≤ (Finset.univ \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
      have hcyc : BT.IsDirCycle D [u, v] := isDirCycle_digon huv huv.symm
      obtain ⟨w, hwc, hwS⟩ := hSfvs [u, v] hcyc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwc
      rcases hwc with rfl | rfl
      · exact (Finset.mem_sdiff.mp hu).2 hwS
      · exact (Finset.mem_sdiff.mp hv).2 hwS
    omega
  -- 3. `tauFvsStar D ≤ n / 2` via constant cover `x _ = 1 / 2`.
  have hrow_card_ge2 : ∀ C : CyclePacking.CycleSet D, 2 ≤ C.1.card := fun C => by
    obtain ⟨c, hc, hcS⟩ := C.2
    have hnd : c.Nodup := hc.choose_spec.1
    have hne : c ≠ [] := hc.choose
    have hlen2 : 2 ≤ c.length := by
      cases c with
      | nil => exact (hne rfl).elim
      | cons a t =>
        cases t with
        | nil =>
          have hcl := hc.choose_spec.2.2
          simp only [List.getLast_singleton, List.head_cons] at hcl
          exact (D.loopless a hcl).elim
        | cons b r => simp
    rw [← hcS, List.toFinset_card_of_nodup hnd]; exact hlen2
  have htau_le : CyclePacking.tauFvsStar D ≤ (n : ℝ) / 2 := by
    have hcov_bdd : BddBelow {s : ℝ | ∃ x : Fin n → ℝ,
        DPCG.IsCover (CyclePacking.cycleIncidence D) x ∧ s = ∑ v : Fin n, x v} :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact Finset.sum_nonneg fun v _ => hx.1 v⟩
    have hx_cov : DPCG.IsCover (CyclePacking.cycleIncidence D) (fun _ : Fin n => (1 / 2 : ℝ)) := by
      refine ⟨fun _ => by norm_num, fun C => ?_⟩
      have hmat : DPCG.matVec (CyclePacking.cycleIncidence D) (fun _ : Fin n => (1 / 2 : ℝ)) C =
          (C.1.card : ℝ) / 2 := by
        simp only [DPCG.matVec, CyclePacking.cycleIncidence, ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hmat]
      have h2 : (2 : ℝ) ≤ (C.1.card : ℝ) := by exact_mod_cast hrow_card_ge2 C
      linarith
    have hsum : ∑ _v : Fin n, (1 / 2 : ℝ) = (n : ℝ) / 2 := by
      simp [div_eq_mul_inv]
    exact csInf_le hcov_bdd ⟨fun _ => 1 / 2, hx_cov, hsum.symm⟩
  -- 4. Strong duality & Lovász sandwich: `ϑ'(D) ≤ ϑ(D) ≤ ν*(D) = τ*(D) ≤ n / 2`.
  have hrow_pos : ∀ C : CyclePacking.CycleSet D, 0 < ∑ v : Fin n, CyclePacking.cycleIncidence D C v := fun C => by
    have hsum : ∑ v : Fin n, CyclePacking.cycleIncidence D C v = (C.1.card : ℝ) := by
      simp only [CyclePacking.cycleIncidence, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum]
    have := hrow_card_ge2 C
    exact Nat.cast_pos.mpr (by omega)
  have htau_eq_nu : CyclePacking.tauFvsStar D = CyclePacking.nuCycStar D := by
    have hpair0 : CyclePacking.CycleSet D :=
      ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, [⟨0, by omega⟩, ⟨1, by omega⟩],
        ⟨List.cons_ne_nil _ _, by simp [Fin.ext_iff],
         ⟨by intro h; simp only [Fin.mk.injEq] at h; omega, trivial⟩,
         by simp [D, completeBidir]⟩, by simp⟩
    have : Nonempty (CyclePacking.CycleSet D) := ⟨hpair0⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact DPCG.tauStar_eq_nuStar hrow_pos
  have hϑ_le_nu : LovaszTheta.lovaszTheta (cycleConflictGraph D) ≤ CyclePacking.nuCycStar D := by
    have hsand := LovaszTheta.hypergraph_nu_le_lovaszTheta_le_nuStar
      (fun C : CyclePacking.CycleSet D => C.1)
      (fun C => Finset.card_pos.mp (by have := hrow_card_ge2 C; omega))
    exact hsand.2
  have hϑ'_le_ϑ : LovaszTheta.schrijverTheta (cycleConflictGraph D) ≤
      LovaszTheta.lovaszTheta (cycleConflictGraph D) :=
    LovaszTheta.schrijverTheta_le_lovaszTheta _
  -- 5. Explicit Schrijver-feasible PSD matrix `X = (I + A/(n-3))/M` on digon pairs `P` giving `n/2 ≤ ϑ'(D)`!
  let P : Finset (CyclePacking.CycleSet D) := Finset.univ.filter fun C => C.1.card = 2
  have hpair_mem : ∀ S : Finset (Fin n), S.card = 2 →
      ∃ c : List (Fin n), CyclePacking.IsDirectedCycle D c ∧ c.toFinset = S := fun S hSc => by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hSc
    exact ⟨[u, v], ⟨List.cons_ne_nil _ _, by simp [huv], ⟨huv, trivial⟩, by simp [D, completeBidir, huv.symm]⟩, by simp⟩
  -- Bijection between `P` and `Finset.univ.powersetCard 2`.
  have hP_card_nat : P.card = Nat.choose n 2 := by
    trans (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card
    · refine Finset.card_bij (fun C _ => C.1) ?_ ?_ ?_
      · intro C hC
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hC).2⟩
      · intro C₁ _ C₂ _ heq; exact Subtype.ext heq
      · intro S hS
        have hSc : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
        exact ⟨⟨S, hpair_mem S hSc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc⟩, rfl⟩
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let M : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
  have hM_eq : (P.card : ℝ) = M := by
    rw [hP_card_nat, Nat.choose_two_right]
    have h2dvd : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_div h2dvd (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
    push_cast [Nat.cast_sub h1]
    rfl
  have hM_pos : 0 < M := by
    dsimp only [M]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  let X : Matrix (CyclePacking.CycleSet D) (CyclePacking.CycleSet D) ℝ :=
    Matrix.of fun C₁ C₂ =>
      if C₁ ∈ P ∧ C₂ ∈ P then
        if C₁ = C₂ then 1 / M
        else if Disjoint C₁.1 C₂.1 then 1 / (((n : ℝ) - 3) * M)
        else 0
      else 0
  -- Entry formula on `P × P`: `((n - 3) * M) * X C₁ C₂ = (if C₁ = C₂ then n - 2 else 0) + 1 - |C₁ ∩ C₂|`.
  have hX_scaled : ∀ C₁ ∈ P, ∀ C₂ ∈ P,
      ((n : ℝ) - 3) * M * X C₁ C₂ =
        (if C₁ = C₂ then (n : ℝ) - 2 else 0) + 1 -
          ∑ v : Fin n, (if v ∈ C₁.1 then (1 : ℝ) else 0) * (if v ∈ C₂.1 then 1 else 0) := by
    intro C₁ hC₁ C₂ hC₂
    have hcard_inter : ∑ v : Fin n, (if v ∈ C₁.1 then (1 : ℝ) else 0) * (if v ∈ C₂.1 then 1 else 0) =
        ((C₁.1 ∩ C₂.1).card : ℝ) := by
      have h1 : ∀ v : Fin n, (if v ∈ C₁.1 then (1 : ℝ) else 0) * (if v ∈ C₂.1 then 1 else 0) =
          if v ∈ C₁.1 ∩ C₂.1 then 1 else 0 := fun v => by
        by_cases h1' : v ∈ C₁.1 <;> by_cases h2' : v ∈ C₂.1 <;> simp [h1', h2']
      simp_rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard_inter]
    have hc1 : C₁.1.card = 2 := (Finset.mem_filter.mp hC₁).2
    have hc2 : C₂.1.card = 2 := (Finset.mem_filter.mp hC₂).2
    simp only [X, Matrix.of_apply, hC₁, hC₂, and_self, ↓reduceIte]
    by_cases heq : C₁ = C₂
    · subst heq
      simp only [↓reduceIte, Finset.inter_self, hc1, Nat.cast_ofNat]
      field_simp [ne_of_gt hM_pos]
      ring
    · simp only [heq, ↓reduceIte]
      by_cases hdisj : Disjoint C₁.1 C₂.1
      · simp only [hdisj, ↓reduceIte, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          Finset.card_empty, Nat.cast_zero]
        field_simp [ne_of_gt hn3_pos, ne_of_gt hM_pos]
        ring
      · simp only [hdisj, ↓reduceIte]
        have hinter1 : (C₁.1 ∩ C₂.1).card = 1 := by
          have hpos : 0 < (C₁.1 ∩ C₂.1).card := by
            rw [Finset.card_pos]; exact Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, hx1, hx2⟩ => ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
          have hle2 : (C₁.1 ∩ C₂.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hc1)
          have hne2 : (C₁.1 ∩ C₂.1).card ≠ 2 := fun h2 => by
            have heq1 : C₁.1 ∩ C₂.1 = C₁.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have heq2 : C₁.1 ∩ C₂.1 = C₂.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
            exact heq (Subtype.ext (heq1.symm.trans heq2))
          omega
        rw [hinter1]; norm_num
  -- `X` is Schrijver-feasible (`PSD`, `trace = 1`, zero on edges, entrywise `≥ 0`).
  have hX_feas : LovaszTheta.IsSchrijverFeasible (cycleConflictGraph D) X := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · -- PSD via exact sum-of-squares identity!
      rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
      refine ⟨?_, fun x => ?_⟩
      · ext C₁ C₂
        simp only [X, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
        by_cases h1 : C₁ ∈ P <;> by_cases h2 : C₂ ∈ P
        · simp only [h1, h2, and_self, ↓reduceIte]
          by_cases heq : C₁ = C₂
          · subst heq; simp
          · have heq' : C₂ ≠ C₁ := Ne.symm heq
            simp only [heq, heq', ↓reduceIte]
            by_cases hd : Disjoint C₁.1 C₂.1
            · simp [hd, hd.symm]
            · have hd' : ¬ Disjoint C₂.1 C₁.1 := fun h => hd h.symm
              simp [hd, hd']
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · -- Multiply by `((n - 3) * M) > 0` and write as an explicit sum of squares!
        have hfac_pos : 0 < ((n : ℝ) - 3) * M := mul_pos hn3_pos hM_pos
        suffices hq : 0 ≤ ((n : ℝ) - 3) * M * dotProduct x (Matrix.mulVec X x) by
          exact nonneg_of_mul_nonneg_right hq hfac_pos
        let S : ℝ := ∑ e ∈ P, x e
        let s : Fin n → ℝ := fun v => ∑ e ∈ P, if v ∈ e.1 then x e else 0
        let y : Fin n → ℝ := fun v => s v - 2 * S / (n : ℝ)
        have hsum_s : ∑ v : Fin n, s v = 2 * S := by
          calc ∑ v : Fin n, s v
              = ∑ e ∈ P, ∑ v : Fin n, (if v ∈ e.1 then x e else 0) := Finset.sum_comm
            _ = ∑ e ∈ P, (e.1.card : ℝ) * x e := Finset.sum_congr rfl fun e _ => by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                    Finset.sum_const, nsmul_eq_mul]
            _ = ∑ e ∈ P, (2 : ℝ) * x e := Finset.sum_congr rfl fun e he => by
                  rw [(Finset.mem_filter.mp he).2]; norm_num
            _ = 2 * S := by rw [← Finset.mul_sum]
        have hsum_y : ∑ v : Fin n, y v = 0 := by
          simp only [y, Finset.sum_sub_distrib, hsum_s, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hn_pos]
          ring
        have hsum_s_sq : ∑ v : Fin n, (s v) ^ 2 = (∑ v : Fin n, (y v) ^ 2) + 4 * S ^ 2 / (n : ℝ) := by
          have hterm : ∀ v : Fin n, (s v) ^ 2 =
              (y v) ^ 2 + (4 * S / (n : ℝ)) * y v + (2 * S / (n : ℝ)) ^ 2 := fun v => by
            have : s v = y v + 2 * S / (n : ℝ) := by simp [y]
            rw [this]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_y, mul_zero, add_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hn_pos]
          ring
        have hquad_expand : ((n : ℝ) - 3) * M * dotProduct x (Matrix.mulVec X x) =
            ((n : ℝ) - 2) * (∑ e ∈ P, (x e) ^ 2) + S ^ 2 - ∑ v : Fin n, (s v) ^ 2 := by
          have h0 : dotProduct x (Matrix.mulVec X x) =
              ∑ C₁ ∈ P, ∑ C₂ ∈ P, x C₁ * (X C₁ C₂ * x C₂) := by
            simp only [dotProduct, Matrix.mulVec]
            calc ∑ C₁ : CyclePacking.CycleSet D, x C₁ * ∑ C₂ : CyclePacking.CycleSet D, X C₁ C₂ * x C₂
                = ∑ C₁ : CyclePacking.CycleSet D, ∑ C₂ : CyclePacking.CycleSet D, x C₁ * (X C₁ C₂ * x C₂) :=
                    Finset.sum_congr rfl fun C₁ _ => Finset.mul_sum _ _ _
              _ = ∑ C₁ ∈ P, ∑ C₂ : CyclePacking.CycleSet D, x C₁ * (X C₁ C₂ * x C₂) := by
                    symm; refine Finset.sum_subset (Finset.subset_univ P) fun C₁ _ hC₁ => ?_
                    exact Finset.sum_eq_zero fun C₂ _ => by simp [X, hC₁]
              _ = ∑ C₁ ∈ P, ∑ C₂ ∈ P, x C₁ * (X C₁ C₂ * x C₂) := by
                    refine Finset.sum_congr rfl fun C₁ _ => ?_
                    symm; refine Finset.sum_subset (Finset.subset_univ P) fun C₂ _ hC₂ => ?_
                    simp [X, hC₂]
          rw [h0, Finset.mul_sum]
          have hstep1 : ∑ C₁ ∈ P, ((n : ℝ) - 3) * M * ∑ C₂ ∈ P, x C₁ * (X C₁ C₂ * x C₂) =
              ∑ C₁ ∈ P, ∑ C₂ ∈ P,
                ((if C₁ = C₂ then ((n : ℝ) - 2) * (x C₁) ^ 2 else 0) +
                  x C₁ * x C₂ -
                  ∑ v : Fin n, (if v ∈ C₁.1 then x C₁ else 0) * (if v ∈ C₂.1 then x C₂ else 0)) := by
            refine Finset.sum_congr rfl fun C₁ hC₁ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun C₂ hC₂ => ?_
            have hsc := hX_scaled C₁ hC₁ C₂ hC₂
            have h1 : ((n : ℝ) - 3) * M * (x C₁ * (X C₁ C₂ * x C₂)) =
                (((n : ℝ) - 3) * M * X C₁ C₂) * (x C₁ * x C₂) := by ring
            rw [h1, hsc]
            have hprod_sum : (∑ v : Fin n, (if v ∈ C₁.1 then (1 : ℝ) else 0) * (if v ∈ C₂.1 then 1 else 0)) *
                (x C₁ * x C₂) =
                ∑ v : Fin n, (if v ∈ C₁.1 then x C₁ else 0) * (if v ∈ C₂.1 then x C₂ else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => by
                by_cases hv1 : v ∈ C₁.1 <;> by_cases hv2 : v ∈ C₂.1 <;> simp [hv1, hv2]
            split_ifs with heq
            · subst heq; linarith
            · linarith
          rw [hstep1]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hdiag_term : ∑ C₁ ∈ P, ∑ C₂ ∈ P, (if C₁ = C₂ then ((n : ℝ) - 2) * (x C₁) ^ 2 else 0) =
              ((n : ℝ) - 2) * ∑ e ∈ P, (x e) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun C₁ hC₁ => by simp [hC₁]
          have hJ_term : ∑ C₁ ∈ P, ∑ C₂ ∈ P, x C₁ * x C₂ = S ^ 2 := by
            dsimp only [S]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun C₁ _ => (Finset.mul_sum _ _ _).symm
          have hB_term : ∑ C₁ ∈ P, ∑ C₂ ∈ P, ∑ v : Fin n,
              (if v ∈ C₁.1 then x C₁ else 0) * (if v ∈ C₂.1 then x C₂ else 0) =
              ∑ v : Fin n, (s v) ^ 2 := by
            calc ∑ C₁ ∈ P, ∑ C₂ ∈ P, ∑ v : Fin n, (if v ∈ C₁.1 then x C₁ else 0) * (if v ∈ C₂.1 then x C₂ else 0)
                = ∑ C₁ ∈ P, ∑ v : Fin n, ∑ C₂ ∈ P, (if v ∈ C₁.1 then x C₁ else 0) * (if v ∈ C₂.1 then x C₂ else 0) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ v : Fin n, ∑ C₁ ∈ P, ∑ C₂ ∈ P, (if v ∈ C₁.1 then x C₁ else 0) * (if v ∈ C₂.1 then x C₂ else 0) :=
                    Finset.sum_comm
              _ = ∑ v : Fin n, (s v) ^ 2 := Finset.sum_congr rfl fun v _ => by
                    dsimp only [s]
                    rw [sq, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun C₁ _ => (Finset.mul_sum _ _ _).symm
          rw [hdiag_term, hJ_term, hB_term]
        -- Cross term `∑ e ∈ P, x e * (∑ v ∈ e.1, y v) = ∑ v, (y v)^2`.
        have hcross : ∑ e ∈ P, x e * (∑ v ∈ e.1, y v) = ∑ v : Fin n, (y v) ^ 2 := by
          have hrew : ∀ e ∈ P, x e * (∑ v ∈ e.1, y v) =
              ∑ v : Fin n, (if v ∈ e.1 then x e else 0) * y v := fun e _ => by
            rw [Finset.mul_sum]
            have h1 : ∀ v : Fin n, (if v ∈ e.1 then x e else 0) * y v =
                if v ∈ e.1 then x e * y v else 0 := fun v => by split_ifs <;> ring
            simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          calc ∑ e ∈ P, x e * (∑ v ∈ e.1, y v)
              = ∑ e ∈ P, ∑ v : Fin n, (if v ∈ e.1 then x e else 0) * y v := Finset.sum_congr rfl hrew
            _ = ∑ v : Fin n, ∑ e ∈ P, (if v ∈ e.1 then x e else 0) * y v := Finset.sum_comm
            _ = ∑ v : Fin n, s v * y v := Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul]
            _ = ∑ v : Fin n, ((y v) ^ 2 + (2 * S / (n : ℝ)) * y v) := Finset.sum_congr rfl fun v _ => by
                  have : s v = y v + 2 * S / (n : ℝ) := by simp [y]
                  rw [this]; ring
            _ = ∑ v : Fin n, (y v) ^ 2 := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_y, mul_zero, add_zero]
        -- Quadratic term `∑ e ∈ P, (∑ v ∈ e.1, y v)^2 = (n - 2) * ∑ v, (y v)^2`.
        have hquad_y : ∑ e ∈ P, (∑ v ∈ e.1, y v) ^ 2 = ((n : ℝ) - 2) * ∑ v : Fin n, (y v) ^ 2 := by
          have hexp : ∀ e ∈ P, (∑ v ∈ e.1, y v) ^ 2 =
              ∑ v : Fin n, ∑ w : Fin n, if v ∈ e.1 ∧ w ∈ e.1 then y v * y w else 0 := fun e _ => by
            rw [sq, Finset.sum_mul]
            have h1 : ∀ v : Fin n, (∑ w : Fin n, if v ∈ e.1 ∧ w ∈ e.1 then y v * y w else 0) =
                if v ∈ e.1 then y v * ∑ w ∈ e.1, y w else 0 := fun v => by
              by_cases hv : v ∈ e.1
              · simp only [hv, true_and, ↓reduceIte, ← Finset.sum_filter,
                  Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
              · simp [hv]
            simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          calc ∑ e ∈ P, (∑ v ∈ e.1, y v) ^ 2
              = ∑ e ∈ P, ∑ v : Fin n, ∑ w : Fin n, if v ∈ e.1 ∧ w ∈ e.1 then y v * y w else 0 :=
                  Finset.sum_congr rfl hexp
            _ = ∑ v : Fin n, ∑ e ∈ P, ∑ w : Fin n, if v ∈ e.1 ∧ w ∈ e.1 then y v * y w else 0 :=
                  Finset.sum_comm
            _ = ∑ v : Fin n, ∑ w : Fin n, ∑ e ∈ P, if v ∈ e.1 ∧ w ∈ e.1 then y v * y w else 0 :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ v : Fin n, ∑ w : Fin n,
                  (if v = w then ((n : ℝ) - 1) * (y v) ^ 2 else y v * y w) := by
                refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                by_cases hvw : v = w
                · subst hvw
                  have hcnt : (P.filter fun e => v ∈ e.1 ∧ v ∈ e.1).card = n - 1 := by
                    trans (Finset.univ.erase v : Finset (Fin n)).card
                    · refine Finset.card_bij (fun e he =>
                        if h : ∃ u, u ≠ v ∧ e.1 = {v, u} then h.choose else v) ?_ ?_ ?_
                      · intro e he
                        have hP := (Finset.mem_filter.mp he).1
                        have hv_in := (Finset.mem_filter.mp he).2.1
                        have hc2 : e.1.card = 2 := (Finset.mem_filter.mp hP).2
                        have hex : ∃ u, u ≠ v ∧ e.1 = {v, u} := by
                          obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp hc2
                          rw [heab] at hv_in
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
                          rcases hv_in with rfl | rfl
                          · exact ⟨b, hab.symm, heab⟩
                          · exact ⟨a, hab, heab.trans (Finset.pair_comm a v)⟩
                        simp only [hex, ↓reduceDIte]
                        exact Finset.mem_erase.mpr ⟨hex.choose_spec.1, Finset.mem_univ _⟩
                      · intro e₁ he₁ e₂ he₂ heq
                        have hex1 : ∃ u, u ≠ v ∧ e₁.1 = {v, u} := by
                          obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2
                          have hv_in := (Finset.mem_filter.mp he₁).2.1
                          rw [heab] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
                          rcases hv_in with rfl | rfl
                          · exact ⟨b, hab.symm, heab⟩
                          · exact ⟨a, hab, heab.trans (Finset.pair_comm a v)⟩
                        have hex2 : ∃ u, u ≠ v ∧ e₂.1 = {v, u} := by
                          obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he₂).1).2
                          have hv_in := (Finset.mem_filter.mp he₂).2.1
                          rw [heab] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
                          rcases hv_in with rfl | rfl
                          · exact ⟨b, hab.symm, heab⟩
                          · exact ⟨a, hab, heab.trans (Finset.pair_comm a v)⟩
                        simp only [hex1, hex2, ↓reduceDIte] at heq
                        exact Subtype.ext (hex1.choose_spec.2.trans (by rw [heq]; exact hex2.choose_spec.2.symm))
                      · intro u hu
                        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
                        have hSc : ({v, u} : Finset (Fin n)).card = 2 := Finset.card_pair huv.symm
                        let e₀ : CyclePacking.CycleSet D := ⟨{v, u}, hpair_mem {v, u} hSc⟩
                        refine ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc⟩,
                          by simp [e₀]⟩, ?_⟩
                        have hex : ∃ u', u' ≠ v ∧ e₀.1 = {v, u'} := ⟨u, huv, rfl⟩
                        simp only [hex, ↓reduceDIte]
                        have hmem : hex.choose ∈ ({v, u} : Finset (Fin n)) := by
                          have : hex.choose ∈ ({v, hex.choose} : Finset (Fin n)) := by simp
                          rwa [← hex.choose_spec.2] at this
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                        exact hmem.resolve_left hex.choose_spec.1
                    · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
                  rw [hcnt]
                  simp only [↓reduceIte]
                  have h1 : 1 ≤ n := by omega
                  rw [Nat.cast_sub h1, Nat.cast_one, sq]
                · have hcnt : (P.filter fun e => v ∈ e.1 ∧ w ∈ e.1).card = 1 := by
                    have hSc : ({v, w} : Finset (Fin n)).card = 2 := Finset.card_pair hvw
                    let e₀ : CyclePacking.CycleSet D := ⟨{v, w}, hpair_mem {v, w} hSc⟩
                    have hfilt_eq : (P.filter fun e => v ∈ e.1 ∧ w ∈ e.1) = {e₀} := by
                      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
                      constructor
                      · rintro ⟨heP, hv, hw⟩
                        have hsub : ({v, w} : Finset (Fin n)) ⊆ e.1 := fun z hz => by
                          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                          rcases hz with rfl | rfl; exact hv; exact hw
                        have heq : ({v, w} : Finset (Fin n)) = e.1 :=
                          Finset.eq_of_subset_of_card_le hsub (by rw [hSc, (Finset.mem_filter.mp heP).2])
                        exact Subtype.ext heq.symm
                      · rintro rfl
                        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc⟩, by simp [e₀], by simp [e₀]⟩
                    rw [hfilt_eq, Finset.card_singleton]
                  rw [hcnt]
                  simp [hvw]
            _ = ∑ v : Fin n, (((n : ℝ) - 2) * (y v) ^ 2 + y v * ∑ w : Fin n, y w) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                have hsplit : ∑ w : Fin n, (if v = w then ((n : ℝ) - 1) * (y v) ^ 2 else y v * y w) =
                    ∑ w : Fin n, ((if v = w then ((n : ℝ) - 2) * (y v) ^ 2 else 0) + y v * y w) :=
                  Finset.sum_congr rfl fun w _ => by
                    by_cases h : v = w
                    · subst h; simp; ring
                    · simp [h]
                rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
                simp only [Finset.mem_univ, ↓reduceIte]
            _ = ((n : ℝ) - 2) * ∑ v : Fin n, (y v) ^ 2 := by
                simp_rw [hsum_y, mul_zero, add_zero, ← Finset.mul_sum]
        -- Combine into the EXACT sum of squares!
        have hsos : ((n : ℝ) - 2) * (∑ e ∈ P, (x e) ^ 2) + S ^ 2 - ∑ v : Fin n, (s v) ^ 2 =
            ((n : ℝ) - 2) * (∑ e ∈ P, (x e - (∑ v ∈ e.1, y v) / ((n : ℝ) - 2)) ^ 2) +
              (((n : ℝ) - 4) / (n : ℝ)) * S ^ 2 := by
          have hexp_sos : ((n : ℝ) - 2) * ∑ e ∈ P, (x e - (∑ v ∈ e.1, y v) / ((n : ℝ) - 2)) ^ 2 =
              ((n : ℝ) - 2) * (∑ e ∈ P, (x e) ^ 2) - 2 * (∑ e ∈ P, x e * (∑ v ∈ e.1, y v)) +
                (1 / ((n : ℝ) - 2)) * ∑ e ∈ P, (∑ v ∈ e.1, y v) ^ 2 := by
            have hpt : ∀ e ∈ P, ((n : ℝ) - 2) * (x e - (∑ v ∈ e.1, y v) / ((n : ℝ) - 2)) ^ 2 =
                ((n : ℝ) - 2) * (x e) ^ 2 - 2 * (x e * (∑ v ∈ e.1, y v)) +
                  (1 / ((n : ℝ) - 2)) * (∑ v ∈ e.1, y v) ^ 2 := fun e _ => by
              field_simp [ne_of_gt hn2_pos]; ring
            rw [Finset.mul_sum, Finset.sum_congr rfl hpt]
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hexp_sos, hcross, hquad_y, hsum_s_sq]
          field_simp [ne_of_gt hn2_pos, ne_of_gt hn_pos]
          ring
        rw [hquad_expand, hsos]
        have h1 : 0 ≤ ((n : ℝ) - 2) * ∑ e ∈ P, (x e - (∑ v ∈ e.1, y v) / ((n : ℝ) - 2)) ^ 2 :=
          mul_nonneg (le_of_lt hn2_pos) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h2 : 0 ≤ (((n : ℝ) - 4) / (n : ℝ)) * S ^ 2 := by
          have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hn_pos)) (sq_nonneg _)
        linarith
    · -- Trace `X.trace = 1`.
      calc X.trace = ∑ C : CyclePacking.CycleSet D, X C C := rfl
        _ = ∑ C ∈ P, (1 / M) := by
              have h1 : ∑ C : CyclePacking.CycleSet D, X C C = ∑ C ∈ P, X C C := by
                symm; refine Finset.sum_subset (Finset.subset_univ P) fun C _ hC => by simp [X, hC]
              rw [h1]
              exact Finset.sum_congr rfl fun C hC => by simp [X, hC]
        _ = (P.card : ℝ) * (1 / M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by rw [hM_eq]; field_simp [ne_of_gt hM_pos]
    · -- Zero on edges of `cycleConflictGraph D`.
      intro C₁ C₂ ⟨hne, hndisj⟩
      simp only [X, Matrix.of_apply, hne, hndisj, ↓reduceIte]
      split_ifs <;> rfl
    · -- Entrywise nonnegative.
      intro C₁ C₂
      simp only [X, Matrix.of_apply]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hM_pos)
      · exact div_nonneg zero_le_one (le_of_lt (mul_pos hn3_pos hM_pos))
      · exact le_rfl
      · exact le_rfl
  -- Total entry sum `∑ C₁, ∑ C₂, X C₁ C₂ = n / 2`.
  have hX_sum : ∑ C₁ : CyclePacking.CycleSet D, ∑ C₂ : CyclePacking.CycleSet D, X C₁ C₂ = (n : ℝ) / 2 := by
    have hrow : ∀ C₁ ∈ P, ∑ C₂ : CyclePacking.CycleSet D, X C₁ C₂ = ((n : ℝ) / 2) / M := fun C₁ hC₁ => by
      have h1 : ∑ C₂ : CyclePacking.CycleSet D, X C₁ C₂ = ∑ C₂ ∈ P, X C₁ C₂ := by
        symm; refine Finset.sum_subset (Finset.subset_univ P) fun C₂ _ hC₂ => by simp [X, hC₂]
      rw [h1]
      have hsplit : ∑ C₂ ∈ P, X C₁ C₂ =
          X C₁ C₁ + ∑ C₂ ∈ P.filter (fun C => Disjoint C₁.1 C.1), (1 / (((n : ℝ) - 3) * M)) := by
        rw [← Finset.add_sum_erase _ _ hC₁]
        congr 1
        have hsub : P.filter (fun C => Disjoint C₁.1 C.1) ⊆ P.erase C₁ := fun C hC => by
          rcases Finset.mem_filter.mp hC with ⟨hCP, hD⟩
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hCP⟩
          subst heq
          have hne : C.1.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hCP).2]; omega)
          obtain ⟨x, hx⟩ := hne
          exact Finset.disjoint_left.mp hD hx hx
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun C hC => ?_
          rcases Finset.mem_filter.mp hC with ⟨hCP, hD⟩
          have hne : C₁ ≠ C := fun heq => by
            subst heq
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hC₁).2]; omega)
            exact Finset.disjoint_left.mp hD hx hx
          simp [X, hC₁, hCP, hne, hD]
        · intro C hCer hnot
          have hCP := (Finset.mem_erase.mp hCer).2
          have hne : C₁ ≠ C := (Finset.mem_erase.mp hCer).1.symm
          have hnd : ¬ Disjoint C₁.1 C.1 := fun hD => hnot (Finset.mem_filter.mpr ⟨hCP, hD⟩)
          simp [X, hC₁, hCP, hne, hnd]
      have hdisj_cnt : (P.filter fun C => Disjoint C₁.1 C.1).card = Nat.choose (n - 2) 2 := by
        have hcompl_card : (Finset.univ \ C₁.1 : Finset (Fin n)).card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            (Finset.mem_filter.mp hC₁).2]
        rw [← hcompl_card, ← Finset.card_powersetCard 2 (Finset.univ \ C₁.1)]
        refine Finset.card_bij (fun C _ => C.1) ?_ ?_ ?_
        · intro C hC
          rcases Finset.mem_filter.mp hC with ⟨hCP, hD⟩
          refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hx1 => Finset.disjoint_left.mp hD hx1 hx⟩, (Finset.mem_filter.mp hCP).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro S hS
          rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hSc⟩
          have hD : Disjoint C₁.1 S := Finset.disjoint_right.mpr fun x hxS => (Finset.mem_sdiff.mp (hsub hxS)).2
          exact ⟨⟨S, hpair_mem S hSc⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc⟩, hD⟩, rfl⟩
      have hdisj_real : ((P.filter fun C => Disjoint C₁.1 C.1).card : ℝ) =
          ((n : ℝ) - 2) * ((n : ℝ) - 3) / 2 := by
        rw [hdisj_cnt, Nat.choose_two_right]
        have h2dvd : 2 ∣ (n - 2) * (n - 2 - 1) := by
          rcases Nat.even_or_odd (n - 2) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
          · rw [hk]; exact ⟨(2 * k + 1) * k, by simp; ring⟩
        rw [Nat.cast_div h2dvd (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
        have h2 : 2 ≤ n := by omega
        have h3 : 1 ≤ n - 2 := by omega
        push_cast [Nat.cast_sub h3, Nat.cast_sub h2]
        ring
      rw [hsplit, Finset.sum_const, nsmul_eq_mul, hdisj_real]
      have hXdiag : X C₁ C₁ = 1 / M := by simp [X, hC₁]
      rw [hXdiag]
      field_simp [ne_of_gt hn3_pos, ne_of_gt hM_pos]
      ring
    calc ∑ C₁ : CyclePacking.CycleSet D, ∑ C₂ : CyclePacking.CycleSet D, X C₁ C₂
        = ∑ C₁ ∈ P, ∑ C₂ : CyclePacking.CycleSet D, X C₁ C₂ := by
            symm; refine Finset.sum_subset (Finset.subset_univ P) fun C₁ _ hC₁ => ?_
            exact Finset.sum_eq_zero fun C₂ _ => by simp [X, hC₁]
      _ = ∑ _C₁ ∈ P, (((n : ℝ) / 2) / M) := Finset.sum_congr rfl hrow
      _ = (P.card : ℝ) * (((n : ℝ) / 2) / M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) / 2 := by rw [hM_eq]; field_simp [ne_of_gt hM_pos]
  have hϑ'_ge : (n : ℝ) / 2 ≤ LovaszTheta.schrijverTheta (cycleConflictGraph D) :=
    le_csSup (LovaszTheta.schrijverTheta_bddAbove _) ⟨X, hX_feas, hX_sum.symm⟩
  -- Collapse the entire sandwich `(n / 2) ≤ ϑ' ≤ ϑ ≤ ν* = τ* ≤ (n / 2)`!
  have hϑ'_eq : LovaszTheta.schrijverTheta (cycleConflictGraph D) = (n : ℝ) / 2 := by linarith
  have hϑ_eq : LovaszTheta.lovaszTheta (cycleConflictGraph D) = (n : ℝ) / 2 := by linarith
  have hnu_eq : CyclePacking.nuCycStar D = (n : ℝ) / 2 := by linarith
  have htau_eq : CyclePacking.tauFvsStar D = (n : ℝ) / 2 := by linarith
  exact ⟨hvcyc, hnu_eq, hfvs, htau_eq, hϑ_eq, hϑ'_eq⟩

/-- **Astra #131 `B3` Sharpness on Routed `K_{2k-1}^↔` (`k ≥ 3`):**
For EVERY `k ≥ 3` and ANY positive routing-length vector `L : Fin (2 * k - 1) → ℕ` (`∀ v, 1 ≤ L v`),
`R := routedLift (completeBidir (2 * k - 1)) (2 * k - 2) L` is strongly connected,
`(2 * k - 2)`-out-regular, and satisfies ALL SIX exact invariant values:
`p = k - 1`, `h = 2 * k - 2`, and `p* = h* = ϑ = ϑ' = (2 * k - 1) / 2`. -/
theorem routed_completeBidir_six_invariants {k : ℕ} (hk : 3 ≤ k)
    (L : Fin (2 * k - 1) → ℕ) (hL : ∀ v, 1 ≤ L v) :
    let R := routedLift (completeBidir (2 * k - 1)) (2 * k - 2) L
    R.IsStronglyConnected ∧
    (∀ x, outDeg R x = 2 * k - 2) ∧
    vcycNum R = k - 1 ∧
    CyclePacking.nuCycStar R = ((2 * k - 1 : ℕ) : ℝ) / 2 ∧
    fvsNum R = 2 * k - 2 ∧
    CyclePacking.tauFvsStar R = ((2 * k - 1 : ℕ) : ℝ) / 2 ∧
    LovaszTheta.lovaszTheta (cycleConflictGraph R) = ((2 * k - 1 : ℕ) : ℝ) / 2 ∧
    LovaszTheta.schrijverTheta (cycleConflictGraph R) = ((2 * k - 1 : ℕ) : ℝ) / 2 := by
  dsimp only
  have hn4 : 4 ≤ 2 * k - 1 := by omega
  have hd1 : 1 ≤ 2 * k - 2 := by omega
  have hregD : ∀ v : Fin (2 * k - 1), outDeg (completeBidir (2 * k - 1)) v = 2 * k - 2 := fun v => by
    rw [completeBidir_outDeg]; omega
  have hsc := isStronglyConnected_routedLift (completeBidir (2 * k - 1)) hd1 L hL
    (fun v => by rw [hregD v]; omega) (completeBidir_isStronglyConnected (2 * k - 1))
  have hreg := outRegular_routedLift (completeBidir (2 * k - 1)) L hL hregD
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := routedLift_six_invariants (completeBidir (2 * k - 1)) hd1 L hL
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := completeBidir_six_invariants hn4
  refine ⟨hsc, hreg, ?_, h2.trans b2, ?_, h4.trans b4, h5.trans b5, h6.trans b6⟩
  · rw [h1, b1]; omega
  · rw [h3, b3]; omega

/-- Length vector achieving EXACT prescribed directed girth `g ≥ 3` on `routedLift (completeBidir n)`:
`L_g(0) = ⌊g / 2⌋`, `L_g(v) = ⌈g / 2⌉` for `v ≠ 0`. -/
def exactGirthLengths (n g : ℕ) : Fin n → ℕ :=
  fun v => if v.val = 0 then g / 2 else (g + 1) / 2

/-- **Astra #131 `B3` Exact Prescribed Girth `g ≥ 3` Oriented Sharpness Family:**
For EVERY `k ≥ 3` and EVERY prescribed directed girth `g ≥ 3`,
`R := routedLift (completeBidir (2 * k - 1)) (2 * k - 2) (exactGirthLengths (2 * k - 1) g)`
is strongly connected, strictly oriented, `(2 * k - 2)`-out-regular, has EXACT directed girth `g`,
and realizes `p = k - 1`, `h = 2 * k - 2`, `p* = h* = ϑ = ϑ' = (2 * k - 1) / 2`. -/
theorem routed_completeBidir_exact_girth_sharpness {k g : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g) :
    let R := routedLift (completeBidir (2 * k - 1)) (2 * k - 2) (exactGirthLengths (2 * k - 1) g)
    R.IsStronglyConnected ∧
    IsOriented R ∧
    (∀ x, outDeg R x = 2 * k - 2) ∧
    directedGirth R = g ∧
    vcycNum R = k - 1 ∧
    CyclePacking.nuCycStar R = ((2 * k - 1 : ℕ) : ℝ) / 2 ∧
    fvsNum R = 2 * k - 2 ∧
    CyclePacking.tauFvsStar R = ((2 * k - 1 : ℕ) : ℝ) / 2 ∧
    LovaszTheta.lovaszTheta (cycleConflictGraph R) = ((2 * k - 1 : ℕ) : ℝ) / 2 ∧
    LovaszTheta.schrijverTheta (cycleConflictGraph R) = ((2 * k - 1 : ℕ) : ℝ) / 2 := by
  dsimp only
  let n := 2 * k - 1
  let L := exactGirthLengths n g
  have hL : ∀ v : Fin n, 1 ≤ L v := fun v => by
    dsimp only [L, exactGirthLengths]; split_ifs <;> omega
  have hL_one : ∀ u v : Fin n, u ≠ v → 2 ≤ L u ∨ 2 ≤ L v := fun u v huv => by
    dsimp only [L, exactGirthLengths]
    by_cases hu : u.val = 0
    · have hv : v.val ≠ 0 := fun hv => huv (Fin.ext (hu.trans hv.symm))
      right; simp only [hv, ↓reduceIte]; omega
    · left; simp only [hu, ↓reduceIte]; omega
  have hori : IsOriented (routedLift (completeBidir n) (2 * k - 2) L) :=
    isOriented_routedLift (completeBidir n) (2 * k - 2) L hL hL_one
  have hgirth : directedGirth (routedLift (completeBidir n) (2 * k - 2) L) = g := by
    let pick : ∀ v : Fin n, Fin (L v - 1) → Fin (2 * k - 2) := fun _ _ => ⟨0, by omega⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have h01 : v0 ≠ v1 := by intro h; dsimp only [v0, v1] at h; simp only [Fin.mk.injEq] at h; omega
    have hc0 : BT.IsDirCycle (completeBidir n) [v0, v1] := isDirCycle_digon h01 h01.symm
    obtain ⟨hlift_cyc, _, hlift_len⟩ := liftCycleWith_spec hL pick hc0
    have hle : directedGirth (routedLift (completeBidir n) (2 * k - 2) L) ≤ g := by
      have h1 := directedGirth_le_of_isDirCycle hlift_cyc
      have hsum : ∑ v ∈ ([v0, v1] : List (Fin n)).toFinset, L v = g := by
        have hset : ([v0, v1] : List (Fin n)).toFinset = {v0, v1} := by simp
        rw [hset, Finset.sum_pair h01]
        dsimp only [L, exactGirthLengths, v0, v1]
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
        omega
      omega
    obtain ⟨c, hc, hclen⟩ := exists_isDirCycle_length_eq_directedGirth ⟨_, hlift_cyc⟩
    obtain ⟨hproj, _, hlen_sum⟩ := routedLift_projRoots_spec hL hc
    have hcard2 : 2 ≤ (projRoots c).toFinset.card := by
      rw [List.toFinset_card_of_nodup hproj.choose_spec.1]
      exact dicycle_length_ge_two hproj
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (projRoots c).toFinset.card)
    have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ (projRoots c).toFinset := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hu; exact hv
    have hsum_ge : L u + L v ≤ ∑ w ∈ (projRoots c).toFinset, L w := by
      rw [← Finset.sum_pair huv]
      exact Finset.sum_le_sum_of_subset hpair_sub
    have huv_ge : g ≤ L u + L v := by
      dsimp only [L, exactGirthLengths]
      by_cases hu0 : u.val = 0
      · have hv0 : v.val ≠ 0 := fun hv0 => huv (Fin.ext (hu0.trans hv0.symm))
        simp only [hu0, hv0, ↓reduceIte]; omega
      · by_cases hv0 : v.val = 0
        · simp only [hu0, hv0, ↓reduceIte]; omega
        · simp only [hu0, hv0, ↓reduceIte]; omega
    omega
  obtain ⟨hsc, hreg, h1, h2, h3, h4, h5, h6⟩ := routed_completeBidir_six_invariants hk L hL
  exact ⟨hsc, hori, hreg, hgirth, h1, h2, h3, h4, h5, h6⟩

/-- Helper: transporting a routed constant-even lift of `completeBidir (2 * k - 1)` to `Fin N`
refutes `ForcesKCyclesHighGirthBipartiteOriented k g d` for every `d ≤ 2 * k - 2` (`k ≥ 3`). -/
theorem not_forcesKCyclesHighGirthBipartiteOriented_of_le_two_k_sub_two {k g d : ℕ}
    (hk : 3 ≤ k) (hd : d ≤ 2 * k - 2) :
    ¬ ForcesKCyclesHighGirthBipartiteOriented k g d := by
  intro hF
  let ℓ : ℕ := 2 * max 1 g
  have hℓ2 : 2 ≤ ℓ := by dsimp only [ℓ]; omega
  have hℓ_even : Even ℓ := ⟨max 1 g, by dsimp only [ℓ]; ring⟩
  let D := completeBidir (2 * k - 1)
  let R := routedLift D (2 * k - 2) (fun _ => ℓ)
  obtain ⟨hsc, hreg, hp, _, _, _, _, _⟩ :=
    routed_completeBidir_six_invariants hk (fun _ => ℓ) (fun _ => by omega)
  have hori : IsOriented R :=
    isOriented_routedLift D (2 * k - 2) (fun _ => ℓ) (fun _ => by omega) (fun _ _ _ => Or.inl hℓ2)
  have hbip := isBipartite_routedLift_const_even D (2 * k - 2) ℓ hℓ2 hℓ_even
  have hgirth : ∀ c : List (RoutedVert (Fin (2 * k - 1)) (2 * k - 2) (fun _ => ℓ)),
      BT.IsDirCycle R c → g ≤ c.length := fun c hc => by
    obtain ⟨hproj, _, hlen⟩ := routedLift_projRoots_spec (fun _ => by omega) hc
    have h2 := dicycle_length_ge_two hproj
    have hsum : ∑ _v ∈ (projRoots c).toFinset, ℓ = ℓ * (projRoots c).length := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup hproj.choose_spec.1, smul_eq_mul, mul_comm]
    rw [hlen, hsum]
    have : ℓ * 2 ≤ ℓ * (projRoots c).length := Nat.mul_le_mul_left ℓ h2
    dsimp only [ℓ] at this ⊢; omega
  have hnoR : ¬ HasKDisjointDirCycles R k := by
    rw [hasKDisjointDirCycles_iff_le_vcycNum, hp]; omega
  -- Transport `R` to `Fin N`.
  let N := Fintype.card (RoutedVert (Fin (2 * k - 1)) (2 * k - 2) (fun _ => ℓ))
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨RoutedVert.root ⟨0, by omega⟩⟩
  let e : Fin N ≃ RoutedVert (Fin (2 * k - 1)) (2 * k - 2) (fun _ => ℓ) := (Fintype.equivFin _).symm
  let Rfin := R.comap e
  have hRfin_sc : Rfin.IsStronglyConnected := fun a b => by
    have hmap : ∀ x y, R.Reaches x y → Rfin.Reaches (e.symm x) (e.symm y) := fun x y h => by
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head p q hpq _ ih =>
        exact Relation.ReflTransGen.head (by simpa [Rfin, Digraph.comap] using hpq) ih
    simpa using hmap (e a) (e b) (hsc (e a) (e b))
  have hRfin_ori : IsOriented Rfin := fun a b h1 h2 => hori (e a) (e b) h1 h2
  have hRfin_bip : ∃ col : Fin N → Bool, ∀ a b, Rfin.adj a b → col a ≠ col b := by
    obtain ⟨col, hcol⟩ := hbip
    exact ⟨col ∘ e, fun a b hab => hcol (e a) (e b) hab⟩
  have hRfin_girth : ∀ c : List (Fin N), BT.IsDirCycle Rfin c → g ≤ c.length := fun c hc => by
    have hwalk_m : ∀ l : List (Fin N), IsDirWalk Rfin l → IsDirWalk R (l.map e) := by
      intro l; induction l with
      | nil => intro _; trivial
      | cons a t ih => cases t with | nil => intro _; trivial | cons b r => intro hw; exact ⟨hw.1, ih hw.2⟩
    rcases hc with ⟨hne, hnd, hw, hcl⟩
    have hcR : BT.IsDirCycle R (c.map e) :=
      ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h), hnd.map e.injective, hwalk_m c hw,
       by rw [List.getLast_map, List.head_map]; exact hcl⟩
    simpa using hgirth (c.map e) hcR
  have hRfin_deg : ∀ a : Fin N, d ≤ outDeg Rfin a := fun a => by
    have heq : outDeg Rfin a = outDeg R (e a) := by
      refine Finset.card_bij (fun b _ => e b)
        (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun x hx => ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [Rfin, Digraph.comap] using (Finset.mem_filter.mp hx).2⟩, e.apply_symm_apply x⟩)
    rw [heq, hreg (e a)]; omega
  exact hnoR (hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h)
    (hF N hNpos Rfin hRfin_sc hRfin_ori hRfin_bip hRfin_girth hRfin_deg))

/-- **Exact Oriented High-Girth Threshold at `k = 3` (`B3`):**
For EVERY directed girth floor `g`, the exact least forcing out-degree for `3` disjoint directed
cycles over strongly connected bipartite orientations of directed girth `≥ g` is `5`
(and equals the unrestricted threshold `minForcingOutDeg 3 = 5`). -/
theorem oriented_k3_threshold_exact_five (g : ℕ) :
    ForcesKCyclesHighGirthBipartiteOriented 3 g 5 ∧
    ¬ ForcesKCyclesHighGirthBipartiteOriented 3 g 4 ∧
    minForcingOutDegHighGirth 3 g = 5 ∧
    minForcingOutDeg 3 = 5 := by
  have h5 : ForcesKCyclesHighGirthBipartiteOriented 3 g 5 := fun n hn D _ _ _ _ hdeg => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact bermond_thomassen_k3 D hdeg
  have hnot4 : ¬ ForcesKCyclesHighGirthBipartiteOriented 3 g 4 :=
    not_forcesKCyclesHighGirthBipartiteOriented_of_le_two_k_sub_two (k := 3) (by omega) le_rfl
  have hmin5 : minForcingOutDegHighGirth 3 g = 5 := by
    unfold minForcingOutDegHighGirth
    refine le_antisymm (Nat.sInf_le h5) ?_
    refine le_csInf ⟨5, h5⟩ ?_
    intro d hd
    by_contra hlt
    exact not_forcesKCyclesHighGirthBipartiteOriented_of_le_two_k_sub_two (k := 3) (by omega) (by omega) hd
  have hmin_all : minForcingOutDeg 3 = 5 := by
    rw [← minForcingOutDeg_highGirth_eq (by omega) g, hmin5]
  exact ⟨h5, hnot4, hmin5, hmin_all⟩

/-- **Exact Oriented High-Girth Lower Bound at `k = 4` (`B3`):**
For EVERY directed girth floor `g`:
1. Out-degree `d ≤ 6` NEVER forces `4` disjoint directed cycles, even over strongly connected
   bipartite orientations of directed girth `≥ g` (witnessed by routed `K₇^↔`);
2. Every forcing out-degree for `4` disjoint cycles satisfies `7 ≤ d`;
3. Bermond–Thomassen at `k = 4` (`d = 7`) holds over all digraphs iff it holds over strongly
   connected bipartite orientations of directed girth `≥ g`. -/
theorem oriented_k4_threshold_ge_seven (g : ℕ) :
    (∀ d ≤ 6, ¬ ForcesKCyclesHighGirthBipartiteOriented 4 g d) ∧
    (∀ d, ForcesKCyclesHighGirthBipartiteOriented 4 g d → 7 ≤ d) ∧
    (ForcesKCyclesHighGirthBipartiteOriented 4 g 7 ↔ ForcesKCycles 4 7) := by
  refine ⟨fun d hd => not_forcesKCyclesHighGirthBipartiteOriented_of_le_two_k_sub_two (k := 4) (by omega) hd,
    fun d hF => by
      by_contra hlt
      exact not_forcesKCyclesHighGirthBipartiteOriented_of_le_two_k_sub_two (k := 4) (by omega) (by omega) hF,
    highGirth_bipartite_oriented_forces_iff (by omega) g 7⟩

/-- Bridge between `CyclePacking.IsDirectedCycle` and `BT.IsDirCycle`. -/
private lemma isDirectedCycle_iff_isDirCycle {W : Type*} (D : Digraph W) (c : List W) :
    CyclePacking.IsDirectedCycle D c ↔ BT.IsDirCycle D c := by
  have hwalk : ∀ l : List W, CyclePacking.IsWalk D l ↔ IsDirWalk D l := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => cases t with | nil => rfl | cons b r => exact and_congr Iff.rfl ih
  constructor
  · rintro ⟨hne, hnd, hw, hcl⟩; exact ⟨hne, hnd, (hwalk c).mp hw, hcl⟩
  · rintro ⟨hne, hnd, hw, hcl⟩; exact ⟨hne, hnd, (hwalk c).mpr hw, hcl⟩

/-- **Astra #131 `B3` Binary Optimal-Price Uniqueness & Zero Price-Variance Theorem:**
For EVERY `n ≥ 3` and ANY routing-length vector `L : Fin n → ℕ` (`∀ v, 1 ≤ L v`), on
`R := routedLift (completeBidir n) (n - 1) L`, define the binary root indicator
`zRoot x := if depthOf x = 0 then (1 : ℝ) else 0`:
1. `zRoot` is a `[0, 1]`-valued feasible threshold-2 cycle price (`CyclePacking.IsFeasibleCyclePrice R zRoot`)
   with total mass `∑ x, zRoot x = n`;
2. Every feasible threshold-2 cycle price `z` satisfies `(n : ℝ) ≤ ∑ x, z x`;
3. **Strict Uniqueness:** Every optimal feasible threshold-2 cycle price (`∑ x, z x ≤ n`) equals
   `zRoot` identically (`z = zRoot`), hence is purely `{0, 1}`-valued with ZERO price variance
   `∑ x, z x * (1 - z x) = 0`, and causes BOTH the stopping sum `Z` and diagonal correction term of
   `VariablePriceBalls.variable_price_variance_one_fifth` to vanish identically! -/
theorem routed_completeBidir_unique_binary_optimal_price {n : ℕ} (hn : 3 ≤ n)
    (L : Fin n → ℕ) (hL : ∀ v, 1 ≤ L v) :
    let R := routedLift (completeBidir n) (n - 1) L
    let zRoot : RoutedVert (Fin n) (n - 1) L → ℝ := fun x => if depthOf x = 0 then 1 else 0
    CyclePacking.IsFeasibleCyclePrice R zRoot ∧
    (∀ x, 0 ≤ zRoot x ∧ zRoot x ≤ 1) ∧
    (∑ x, zRoot x = (n : ℝ)) ∧
    (∀ z : RoutedVert (Fin n) (n - 1) L → ℝ, CyclePacking.IsFeasibleCyclePrice R z →
      (n : ℝ) ≤ ∑ x, z x) ∧
    (∀ z : RoutedVert (Fin n) (n - 1) L → ℝ, CyclePacking.IsFeasibleCyclePrice R z →
      ∑ x, z x ≤ (n : ℝ) →
      z = zRoot ∧
      (∀ x, z x = 0 ∨ z x = 1) ∧
      (∑ x, z x * (1 - z x) = 0) ∧
      (∑ x, (z x - z x * (1 - z x) / 5) = (n : ℝ)) ∧
      (∑ x, (z x - z x * (1 - z x) / 5) * ((1 - z x) * (1 + z x / 2)) = 0) ∧
      (∑ x, (z x - z x * (1 - z x) / 5) ^ 2 * ((1 - z x) * (1 + z x / 2)) = 0)) := by
  dsimp only
  let D := completeBidir n
  let R := routedLift D (n - 1) L
  let zRoot : RoutedVert (Fin n) (n - 1) L → ℝ := fun x => if depthOf x = 0 then 1 else 0
  have hd_pos : 0 < n - 1 := by omega
  have hfeas_root : CyclePacking.IsFeasibleCyclePrice R zRoot := by
    refine ⟨fun x => by dsimp only [zRoot]; split_ifs <;> norm_num, fun c hc => ?_⟩
    have hcBT : BT.IsDirCycle R c := (isDirectedCycle_iff_isDirCycle R c).mp hc
    obtain ⟨hproj, _, _⟩ := routedLift_projRoots_spec hL hcBT
    have hlen2 : 2 ≤ (projRoots c).length := dicycle_length_ge_two hproj
    have hnd : c.Nodup := hcBT.choose_spec.1
    rw [← List.sum_toFinset zRoot hnd]
    have hsub : (projRoots c).toFinset.image (RoutedVert.root (V := Fin n) (d := n - 1) (L := L)) ⊆ c.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact List.mem_toFinset.mpr (mem_projRoots_iff.mp (List.mem_toFinset.mp hv))
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := zRoot) hsub fun x _ _ => by dsimp only [zRoot]; split_ifs <;> norm_num
    have hinj : Function.Injective (RoutedVert.root (V := Fin n) (d := n - 1) (L := L)) := fun a b h => by cases h; rfl
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hle
    have hval : ∑ v ∈ (projRoots c).toFinset, zRoot (.root v) = ((projRoots c).length : ℝ) := by
      have : ∀ v ∈ (projRoots c).toFinset, zRoot (.root v) = 1 := fun _ _ => rfl
      rw [Finset.sum_congr rfl this, Finset.sum_const, List.toFinset_card_of_nodup hproj.choose_spec.1,
        nsmul_eq_mul, mul_one]
    have h2R : (2 : ℝ) ≤ ((projRoots c).length : ℝ) := by exact_mod_cast hlen2
    linarith
  have hbnds_root : ∀ x, 0 ≤ zRoot x ∧ zRoot x ≤ 1 := fun x => by
    dsimp only [zRoot]; split_ifs <;> constructor <;> norm_num
  have hsum_root : ∑ x : RoutedVert (Fin n) (n - 1) L, zRoot x = (n : ℝ) := by
    rw [← Equiv.sum_comp (routedVertEquiv (Fin n) (n - 1) L).symm, Fintype.sum_sum_type]
    have hL0 : ∑ p : (Σ v : Fin n, Fin (L v - 1) × Fin (n - 1)),
        zRoot ((routedVertEquiv (Fin n) (n - 1) L).symm (Sum.inr p)) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [zRoot, routedVertEquiv, depthOf]
    rw [hL0, add_zero]
    have hR1 : ∀ v : Fin n, zRoot ((routedVertEquiv (Fin n) (n - 1) L).symm (Sum.inl v)) = 1 := fun _ => rfl
    simp [hR1]
  -- Core decomposition for ANY feasible price `z`:
  have hcore : ∀ z : RoutedVert (Fin n) (n - 1) L → ℝ, CyclePacking.IsFeasibleCyclePrice R z →
      (n : ℝ) ≤ ∑ x, z x ∧ (∑ x, z x ≤ (n : ℝ) → z = zRoot) := by
    intro z hz
    -- For each `(v, ℓ)`, choose an argmin `pick v ℓ : Fin (n - 1)` of `z (.layer v ℓ i)`.
    have hmin_ex : ∀ (v : Fin n) (ℓ : Fin (L v - 1)),
        ∃ i₀ : Fin (n - 1), ∀ i : Fin (n - 1), z (.layer v ℓ i₀) ≤ z (.layer v ℓ i) := fun v ℓ => by
      have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (n - 1) => z (.layer v ℓ i)) hne
      exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
    choose pick hpick using hmin_ex
    let m : ∀ v : Fin n, Fin (L v - 1) → ℝ := fun v ℓ => z (.layer v ℓ (pick v ℓ))
    let w : Fin n → ℝ := fun v => z (.root v) + ∑ ℓ : Fin (L v - 1), m v ℓ
    have hblock_sum : ∀ v : Fin n, ((routedBlock (n - 1) L pick v).map z).sum = w v := fun v => by
      simp only [routedBlock, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, w, m]
      congr 1
    -- Every distinct pair `u ≠ v` yields a lifted digon of total `z`-price `w u + w v ≥ 2`!
    have hpair_ge2 : ∀ u v : Fin n, u ≠ v → (2 : ℝ) ≤ w u + w v := fun u v huv => by
      have hc0 : BT.IsDirCycle D [u, v] := isDirCycle_digon huv huv.symm
      obtain ⟨hlift_cyc, _, _⟩ := liftCycleWith_spec hL pick hc0
      have hge2 := hz.2 (liftCycleWith (n - 1) L pick [u, v])
        ((isDirectedCycle_iff_isDirCycle R _).mpr hlift_cyc)
      have hsum_uv : ((liftCycleWith (n - 1) L pick [u, v]).map z).sum = w u + w v := by
        simp only [liftCycleWith, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, List.sum_append, hblock_sum]
      linarith
    -- Sum `2 ≤ w u + w v` over all ordered pairs `u ≠ v` to obtain `n ≤ ∑ u, w u`.
    have hpair_sum : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (w u + w v - 2) =
        2 * ((n - 1 : ℕ) : ℝ) * (∑ u : Fin n, w u - (n : ℝ)) := by
      have h1 : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u, (w u + w v - 2) =
          ((n - 1 : ℕ) : ℝ) * w u + ((∑ v : Fin n, w v) - w u) - 2 * ((n - 1 : ℕ) : ℝ) := fun u => by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, nsmul_eq_mul, Finset.sum_erase_eq_sub (Finset.mem_univ u)]
        ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast]; ring
    have hpair_nn : 0 ≤ ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (w u + w v - 2) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v hv => by
        have := hpair_ge2 u v (Finset.mem_erase.mp hv).1.symm; linarith
    have hw_ge_n : (n : ℝ) ≤ ∑ u : Fin n, w u := by
      have hpos : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
        linarith
      rw [hpair_sum] at hpair_nn
      have := nonneg_of_mul_nonneg_right hpair_nn hpos
      linarith
    -- Excess `∑ z - ∑ w = ∑ v, ∑ ℓ, (∑ i, (z - m) + (n - 2) * m) ≥ 0`!
    have hexcess_eq : (∑ x : RoutedVert (Fin n) (n - 1) L, z x) - (∑ u : Fin n, w u) =
        ∑ v : Fin n, ∑ ℓ : Fin (L v - 1),
          ((∑ i : Fin (n - 1), (z (.layer v ℓ i) - m v ℓ)) + ((n - 2 : ℕ) : ℝ) * m v ℓ) := by
      have hsplit_z : ∑ x : RoutedVert (Fin n) (n - 1) L, z x =
          (∑ v : Fin n, z (.root v)) +
          ∑ v : Fin n, ∑ ℓ : Fin (L v - 1), ∑ i : Fin (n - 1), z (.layer v ℓ i) := by
        rw [← Equiv.sum_comp (routedVertEquiv (Fin n) (n - 1) L).symm, Fintype.sum_sum_type,
          Fintype.sum_sigma]
        congr 1
        refine Finset.sum_congr rfl fun v _ => Fintype.sum_prod_type _
      rw [hsplit_z]
      have hw_split : ∑ u : Fin n, w u = (∑ v : Fin n, z (.root v)) +
          ∑ v : Fin n, ∑ ℓ : Fin (L v - 1), m v ℓ := by
        simp only [w, Finset.sum_add_distrib]
      rw [hw_split]
      have hcancel : ((∑ v : Fin n, z (.root v)) +
            ∑ v : Fin n, ∑ ℓ : Fin (L v - 1), ∑ i : Fin (n - 1), z (.layer v ℓ i)) -
          ((∑ v : Fin n, z (.root v)) + ∑ v : Fin n, ∑ ℓ : Fin (L v - 1), m v ℓ) =
          ∑ v : Fin n, ∑ ℓ : Fin (L v - 1), ((∑ i : Fin (n - 1), z (.layer v ℓ i)) - m v ℓ) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => (Finset.sum_sub_distrib _ _).symm
      rw [hcancel]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n - 1 = n - 2 + 1)
      rw [hcast]; ring
    have hexcess_term_nn : ∀ (v : Fin n) (ℓ : Fin (L v - 1)),
        0 ≤ (∑ i : Fin (n - 1), (z (.layer v ℓ i) - m v ℓ)) + ((n - 2 : ℕ) : ℝ) * m v ℓ := fun v ℓ => by
      have h1 : 0 ≤ ∑ i : Fin (n - 1), (z (.layer v ℓ i) - m v ℓ) :=
        Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hpick v ℓ i)
      have h2 : 0 ≤ ((n - 2 : ℕ) : ℝ) * m v ℓ :=
        mul_nonneg (Nat.cast_nonneg _) (hz.1 _)
      linarith
    have hexcess_nn : 0 ≤ (∑ x : RoutedVert (Fin n) (n - 1) L, z x) - (∑ u : Fin n, w u) := by
      rw [hexcess_eq]
      exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun ℓ _ => hexcess_term_nn v ℓ
    refine ⟨by linarith, fun hopt => ?_⟩
    -- Equality forces EVERY layer price `z (.layer v ℓ i) = 0` and EVERY root price `z (.root v) = 1`!
    have hexcess_zero : ∑ v : Fin n, ∑ ℓ : Fin (L v - 1),
        ((∑ i : Fin (n - 1), (z (.layer v ℓ i) - m v ℓ)) + ((n - 2 : ℕ) : ℝ) * m v ℓ) = 0 := by
      linarith [hexcess_eq]
    have hlayer0 : ∀ (v : Fin n) (ℓ : Fin (L v - 1)) (i : Fin (n - 1)), z (.layer v ℓ i) = 0 := by
      intro v ℓ i
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ =>
        Finset.sum_nonneg fun ℓ' _ => hexcess_term_nn v' ℓ')).mp hexcess_zero v (Finset.mem_univ v)
      have hℓ0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ℓ' _ => hexcess_term_nn v ℓ')).mp hv0 ℓ (Finset.mem_univ ℓ)
      have h1 : 0 ≤ ∑ j : Fin (n - 1), (z (.layer v ℓ j) - m v ℓ) :=
        Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hpick v ℓ j)
      have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : 0 ≤ ((n - 2 : ℕ) : ℝ) * m v ℓ := mul_nonneg (le_of_lt hn2_pos) (hz.1 _)
      have hm0 : m v ℓ = 0 := by
        have hmul0 : ((n - 2 : ℕ) : ℝ) * m v ℓ = 0 := by linarith
        exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hn2_pos)
      have hdiff0 : ∑ j : Fin (n - 1), (z (.layer v ℓ j) - m v ℓ) = 0 := by linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hpick v ℓ j))).mp
        hdiff0 i (Finset.mem_univ i)
      linarith
    have hw_eq_root : ∀ v : Fin n, w v = z (.root v) := fun v => by
      simp only [w, m, hlayer0, Finset.sum_const_zero, add_zero]
    have hpair_zero : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (w u + w v - 2) = 0 := by
      have hw_eq_n : ∑ u : Fin n, w u = (n : ℝ) := by linarith
      rw [hpair_sum, hw_eq_n]; ring
    have hpair_eq2 : ∀ u v : Fin n, u ≠ v → w u + w v = 2 := fun u v huv => by
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ =>
        Finset.sum_nonneg fun v' hv' => by have := hpair_ge2 u' v' (Finset.mem_erase.mp hv').1.symm; linarith)).mp
        hpair_zero u (Finset.mem_univ u)
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun v' hv' => by
        have := hpair_ge2 u v' (Finset.mem_erase.mp hv').1.symm; linarith)).mp
        hu0 v (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
      linarith
    have hroot1 : ∀ u : Fin n, z (.root u) = 1 := fun u => by
      have hc2 : 2 ≤ (Finset.univ.erase u : Finset (Fin n)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase u).card)
      have h1 := hpair_eq2 u v₁ (Finset.mem_erase.mp hv₁).1.symm
      have h2 := hpair_eq2 u v₂ (Finset.mem_erase.mp hv₂).1.symm
      have h3 := hpair_eq2 v₁ v₂ hv12
      have hwu : w u = 1 := by linarith
      rwa [hw_eq_root u] at hwu
    funext x
    cases x with
    | root v => exact hroot1 v
    | layer v ℓ i => exact hlayer0 v ℓ i
  refine ⟨hfeas_root, hbnds_root, hsum_root, fun z hz => (hcore z hz).1, fun z hz hopt => ?_⟩
  have hzeq : z = zRoot := (hcore z hz).2 hopt
  subst hzeq
  refine ⟨rfl, fun x => by dsimp only [zRoot]; split_ifs <;> simp, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_eq_zero fun x _ => by dsimp only [zRoot]; split_ifs <;> ring
  · have hpt : ∀ x : RoutedVert (Fin n) (n - 1) L,
        zRoot x - zRoot x * (1 - zRoot x) / 5 = zRoot x := fun x => by
      dsimp only [zRoot]; split_ifs <;> ring
    simp_rw [hpt]; exact hsum_root
  · exact Finset.sum_eq_zero fun x _ => by dsimp only [zRoot]; split_ifs <;> ring
  · exact Finset.sum_eq_zero fun x _ => by dsimp only [zRoot]; split_ifs <;> ring

end HighGirthRoutingAndSharpness

end DATG.Targets.BT.AllKSevenAndHighGirth
