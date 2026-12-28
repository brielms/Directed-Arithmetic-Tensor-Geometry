/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.GaloisResidual
import DATG.Core.DPCG

/-!
# DATG.Targets.SNC — Self-Contained Weighted & Unweighted Seymour's Second Neighborhood Theorem

Target specialization (`q = 2`) of the general `DATG.Core.GaloisResidual` engine
(zero transitive-tournament blowup, zero generic-rank linear algebra, zero external SNC imports):

- `weighted_seymour_second_neighborhood_theorem` (`w : V → ℕ`)
- `real_weighted_seymour_second_neighborhood_theorem` (`w : V → ℝ`, `0 ≤ w`)
- `seymour_second_neighborhood_theorem` (unweighted SNC on `DATG.Core.Coverage.Digraph`)
- `weighted_seymour_of_dpcg_simpleDigraph` and `seymour_of_dpcg_simpleDigraph`
  (`DATG.Core.DPCG.SimpleDigraph`)
-/

open Finset
open scoped BigOperators Classical

namespace DATG.Targets.SNC

open DATG.Core.Coverage
open DATG.Core.GaloisResidual

/-! ## Section 5: Weighted & Unweighted Seymour's Second Neighborhood Theorem + DPCG & `ES-QK` Bridges -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **MAIN THEOREM (Integer Vertex-Weighted Seymour's Second Neighborhood Theorem):**
Every finite nonempty oriented graph `G` and every vertex weight `w : V → ℕ` admits a vertex `v`
such that `w(N_G^{++}(v)) ≥ w(N_G^+(v))`. Zero blowup, zero generic rank, 100% self-contained. -/
theorem weighted_seymour_second_neighborhood_theorem [Nonempty V] {G : Digraph V}
    (hG : IsOriented G) (w : V → ℕ) :
    ∃ v : V, ∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y := by
  by_contra hcontra
  push Not at hcontra
  have hbad : WeightedQCounterexample G 2 w := fun v => by
    rw [qOutShell_two_eq_secondOutN, show 2 - 1 = 1 from rfl, one_mul]
    exact hcontra v
  obtain ⟨n, hn, G', w', hG'q, hind, hcontract⟩ :=
    allQ_weighted_shell_contraction (le_refl 2) ((qFree_two_iff_isOriented G).2 hG) hbad
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hXne, hXprop, hexp⟩ :=
    exists_weighted_expanding_subset_of_posIndeg ((qFree_two_iff_isOriented G').1 hG'q) hind w'
  have hlt := hcontract X hXne hXprop
  rw [reachBall_two_eq_closedOut_closedOut, show 2 - 1 = 1 from rfl, one_mul] at hlt
  change weightedExpansion G' w' (closedOut G' X) < weightedExpansion G' w' X at hlt
  omega

/-- **MAIN THEOREM (Nonnegative Real Vertex-Weighted Seymour's Second Neighborhood Theorem):**
For every finite nonempty oriented graph `G` and every nonnegative real weight `w : V → ℝ`,
there exists a vertex `v : V` such that `w(N_G^{++}(v)) ≥ w(N_G^+(v))`. -/
theorem real_weighted_seymour_second_neighborhood_theorem [Nonempty V] {G : Digraph V}
    (hG : IsOriented G) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, ∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y := by
  by_contra hcontra
  push Not at hcontra
  -- Choose `K : ℕ` large enough that `(K : ℝ) * (w(N^+(v)) - w(N^{++}(v))) > |V|` for every `v`
  have hpos_gap : ∀ v : V, 0 < (∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y :=
    fun v => sub_pos.2 (hcontra v)
  obtain ⟨v₀, _, hv₀_min⟩ := Finset.univ.exists_min_image
    (fun v => (∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y) Finset.univ_nonempty
  set δ : ℝ := (∑ y ∈ G.outN {v₀}, w y) - ∑ y ∈ secondOutN G v₀, w y
  have hδ_pos : 0 < δ := hpos_gap v₀
  obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
  let wK : V → ℕ := fun u => Nat.floor ((K : ℝ) * w u)
  obtain ⟨v, hv⟩ := weighted_seymour_second_neighborhood_theorem hG wK
  have hcast : (∑ y ∈ G.outN {v}, (wK y : ℝ)) ≤ ∑ y ∈ secondOutN G v, (wK y : ℝ) := by
    exact_mod_cast hv
  have hupper : ∑ y ∈ secondOutN G v, (wK y : ℝ) ≤ (K : ℝ) * ∑ y ∈ secondOutN G v, w y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hw y))
  have hlower : (K : ℝ) * (∑ y ∈ G.outN {v}, w y) - (Fintype.card V : ℝ) ≤
      ∑ y ∈ G.outN {v}, (wK y : ℝ) := by
    have h1 : ∀ y : V, (K : ℝ) * w y - 1 ≤ (wK y : ℝ) := fun y =>
      le_of_lt (sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _))
    have h2 : ∑ y ∈ G.outN {v}, ((K : ℝ) * w y - 1) ≤ ∑ y ∈ G.outN {v}, (wK y : ℝ) :=
      Finset.sum_le_sum fun y _ => h1 y
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have hcard : ((G.outN {v}).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ (G.outN {v})
    linarith
  have hδ_le : δ ≤ (∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y :=
    hv₀_min v (Finset.mem_univ v)
  have hKδ : (Fintype.card V : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hK
  have hK_gap : (Fintype.card V : ℝ) <
      (K : ℝ) * ((∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y) :=
    lt_of_lt_of_le hKδ (mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg K))
  linarith

/-- **MAIN THEOREM (Seymour's Second Neighborhood Theorem):**
Every finite nonempty oriented graph `G : DATG.Core.Coverage.Digraph V` contains a vertex `v`
with `|N_G^{++}(v)| ≥ |N_G^+(v)|`. -/
theorem seymour_second_neighborhood_theorem [Nonempty V] {G : Digraph V} (hG : IsOriented G) :
    ∃ v : V, (G.outN {v}).card ≤ (secondOutN G v).card := by
  simpa using weighted_seymour_second_neighborhood_theorem hG (fun _ => 1)

/-! ### Bridge to `DATG.Core.DPCG.SimpleDigraph` -/

/-- Canonical conversion from `DATG.Core.DPCG.SimpleDigraph` to `DATG.Core.Coverage.Digraph`. -/
def ofSimpleDigraph (D : DATG.Core.DPCG.SimpleDigraph V) : Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- **DPCG Weighted SNC Bridge:** Vertex-weighted Seymour's Second Neighborhood Theorem directly on
`DATG.Core.DPCG.SimpleDigraph`. -/
theorem weighted_seymour_of_dpcg_simpleDigraph [Nonempty V]
    (D : DATG.Core.DPCG.SimpleDigraph V)
    (hor : ∀ u v : V, D.adj u v → ¬ D.adj v u) (w : V → ℕ) :
    ∃ v : V,
      ∑ y ∈ (Finset.univ.filter fun y => D.adj v y), w y ≤
      ∑ y ∈ (Finset.univ.filter fun y => y ≠ v ∧ ¬ D.adj v y ∧ ∃ u : V, D.adj v u ∧ D.adj u y),
        w y := by
  obtain ⟨v, hv⟩ := weighted_seymour_second_neighborhood_theorem (G := ofSimpleDigraph D) hor w
  refine ⟨v, ?_⟩
  have h1 : (ofSimpleDigraph D).outN {v} = Finset.univ.filter fun y => D.adj v y := by
    ext y; simp [ofSimpleDigraph, Digraph.mem_outN]
  have h2 : secondOutN (ofSimpleDigraph D) v =
      Finset.univ.filter fun y => y ≠ v ∧ ¬ D.adj v y ∧ ∃ u : V, D.adj v u ∧ D.adj u y := by
    ext y; simp [ofSimpleDigraph, mem_secondOutN]
  rwa [h1, h2] at hv

/-- **DPCG SNC Bridge:** Unweighted Seymour's Second Neighborhood Theorem directly on
`DATG.Core.DPCG.SimpleDigraph`. -/
theorem seymour_of_dpcg_simpleDigraph [Nonempty V]
    (D : DATG.Core.DPCG.SimpleDigraph V)
    (hor : ∀ u v : V, D.adj u v → ¬ D.adj v u) :
    ∃ v : V,
      (Finset.univ.filter fun y => D.adj v y).card ≤
      (Finset.univ.filter fun y => y ≠ v ∧ ¬ D.adj v y ∧ ∃ u : V, D.adj v u ∧ D.adj u y).card := by
  simpa using weighted_seymour_of_dpcg_simpleDigraph D hor (fun _ => 1)

end MainTheorems

/-- Target pillar readiness sentinel for `DATG.Targets.SNC`. -/
theorem snc_pillar_ready : True := trivial

end DATG.Targets.SNC
