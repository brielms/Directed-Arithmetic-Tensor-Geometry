/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.GaloisResidual
import DATG.Core.DPCG

/-!
# DATG.Targets.SNC — Weighted & Unweighted Seymour's Second Neighborhood Theorem, Galois-Residual `4–5–6` Threshold, and Finite Witnesses

Target specialization (`q = 2`) and Galois-residual obstruction catalog built on the general
`DATG.Core.GaloisResidual` engine (zero transitive-tournament blowup, zero generic-rank linear
algebra, zero native evaluation):

- **Section 1 (Delegated Core SNC Theorems & Bridges):**
  - `weighted_seymour_second_neighborhood_theorem` (`w : V → ℕ`, delegating to `GaloisResidual.exists_weighted_secondOutN_ge_outN`)
  - `real_weighted_seymour_second_neighborhood_theorem` (`w : V → ℝ`, `0 ≤ w`, delegating to `GaloisResidual.exists_real_weighted_secondOutN_ge_outN`)
  - `seymour_second_neighborhood_theorem` (unweighted SNC on `DATG.Core.Coverage.Digraph`)
  - `weighted_seymour_of_dpcg_simpleDigraph` and `seymour_of_dpcg_simpleDigraph`
  - Core delegations: `snc_weighted_boundary_submodular`, `snc_real_weighted_boundary_submodular`,
    `snc_strict_contraction_implies_strongly_connected`, `snc_strict_nat_contraction_implies_strongly_connected`
- **Section 2 (Exact `4–5–6` Connectivity Threshold — Universal Small-Order Survival):**
  - `isMaximalExt3_iff`: exact `C_4`-antipodal characterization of maximal `QFree · 3` extensions
  - `isTournament_of_maximalExt3_card_le_three` & `ext3_maximal_weighted_residual_le_of_card_le_three`:
    for every finite digraph on `|V| ≤ 3` (all `n ∈ {0, 1, 2, 3}`), every maximal `H ∈ Ext_3(G)` is
    a tournament and obeys `Φ_w(G \ H) ≤ Φ_w(H)` for every weight `w : V → ℕ`
  - `ext3_maximal_residual_le_of_weaklyConnected_card_four`: survival for all weakly connected
    order-`4` digraphs
  - `ext3_globalPhi1Minimizer_residual_le_of_card_le_four`: survival for all unrestricted global
    `Φ_1`-minimizers through order `4`
- **Section 3 (Pure-Kernel Finite Witnesses, Zero Native Evaluation):**
  - `order4_maximalExt3_counterexample`: `(G_4, H_4)` (`G_4 = {0→1, 1→2}`, `H_4 = C_4`, `Φ_1(H_4) = 2 < 3 = Φ_1(G_4 \ H_4)`)
  - `order5_weaklyConnected_maximalExt3_counterexample`: weakly connected non-strong `(G_5, H_5)` (`Φ_1(H_5) = 2 < 3 = Φ_1(G_5 \ H_5)`)
  - `order6_stronglyConnected_globalMin_counterexample`: strongly connected maximal and global
    `Φ_1`-minimizer `(G_6, H_6)` (`Φ_1(H_6) = 8 < 9 = Φ_1(G_6 \ H_6)`)
  - `c7Plus05_absorbing_set_correction`: on `C_7 + (0 → 5)`, `{2, 5}` is a quasi-kernel (`∈ QK_2`),
    `{0, 3}` is NOT (`4` misses it in `≤ 2` steps), and `q_2(C_7 + 05) = 2 < 3 = q_2((C_7 \ (C_7 + 05))^+)`.
-/

open Finset
open scoped BigOperators Classical

namespace DATG.Targets.SNC

open DATG.Core.Coverage
open DATG.Core.GaloisResidual

/-! ## Section 1: Weighted & Unweighted Seymour's Second Neighborhood Theorem + Core Delegations -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **MAIN THEOREM (Integer Vertex-Weighted Seymour's Second Neighborhood Theorem):**
Every finite nonempty oriented graph `G` and every vertex weight `w : V → ℕ` admits a vertex `v`
such that `w(N_G^{++}(v)) ≥ w(N_G^+(v))`. Delegates directly to `DATG.Core.GaloisResidual`. -/
theorem weighted_seymour_second_neighborhood_theorem [Nonempty V] {G : Digraph V}
    (hG : IsOriented G) (w : V → ℕ) :
    ∃ v : V, ∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y :=
  exists_weighted_secondOutN_ge_outN hG w

/-- **MAIN THEOREM (Nonnegative Real Vertex-Weighted Seymour's Second Neighborhood Theorem):**
For every finite nonempty oriented graph `G` and every nonnegative real weight `w : V → ℝ`,
there exists a vertex `v : V` such that `w(N_G^{++}(v)) ≥ w(N_G^+(v))`. Delegates directly to
`DATG.Core.GaloisResidual`. -/
theorem real_weighted_seymour_second_neighborhood_theorem [Nonempty V] {G : Digraph V}
    (hG : IsOriented G) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, ∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y :=
  exists_real_weighted_secondOutN_ge_outN hG hw

/-- **MAIN THEOREM (Seymour's Second Neighborhood Theorem):**
Every finite nonempty oriented graph `G : DATG.Core.Coverage.Digraph V` contains a vertex `v`
with `|N_G^{++}(v)| ≥ |N_G^+(v)|`. -/
theorem seymour_second_neighborhood_theorem [Nonempty V] {G : Digraph V} (hG : IsOriented G) :
    ∃ v : V, (G.outN {v}).card ≤ (secondOutN G v).card := by
  simpa using weighted_seymour_second_neighborhood_theorem hG (fun _ => 1)

/-- Target delegation to `GaloisResidual.weightedExpansion_submodular`. -/
theorem snc_weighted_boundary_submodular (G : Digraph V) (w : V → ℕ) (X Y : Finset V) :
    weightedExpansion G w (X ∩ Y) + weightedExpansion G w (X ∪ Y) ≤
      weightedExpansion G w X + weightedExpansion G w Y :=
  weightedExpansion_submodular G w X Y

/-- Target delegation to `GaloisResidual.realWeightedExpansion_submodular`. -/
theorem snc_real_weighted_boundary_submodular (G : Digraph V) {w : V → ℝ} (hw : ∀ y : V, 0 ≤ w y)
    (X Y : Finset V) :
    realWeightedExpansion G w (X ∩ Y) + realWeightedExpansion G w (X ∪ Y) ≤
      realWeightedExpansion G w X + realWeightedExpansion G w Y :=
  realWeightedExpansion_submodular G hw X Y

/-- Target delegation to `GaloisResidual.strict_contraction_implies_strongly_connected`. -/
theorem snc_strict_contraction_implies_strongly_connected {G : Digraph V} {q : ℕ}
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (hcontract : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∑ y ∈ reachBall G q S \ closedOut G S, w y <
        ((q - 1 : ℕ) : ℝ) * realWeightedExpansion G w S) :
    G.IsStronglyConnected :=
  strict_contraction_implies_strongly_connected hw hcontract

/-- Target delegation to `GaloisResidual.strict_nat_contraction_implies_strongly_connected`. -/
theorem snc_strict_nat_contraction_implies_strongly_connected {G : Digraph V} {q : ℕ}
    {w : V → ℕ}
    (hcontract : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∑ y ∈ reachBall G q S \ closedOut G S, w y < (q - 1) * weightedExpansion G w S) :
    G.IsStronglyConnected :=
  strict_nat_contraction_implies_strongly_connected hcontract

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

/-! ## Section 2: Exact `4–5–6` Connectivity Threshold — Universal Small-Order Survival -/

section ConnectivityThreshold

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `H` is an inclusion-maximal `QFree(q)` extension of `G` (`H ∈ Ext_q^{\max}(G)`). -/
def IsMaximalExtQ (G H : Digraph V) (q : ℕ) : Prop :=
  Subdigraph G H ∧ QFree H q ∧ ∀ H' : Digraph V, Subdigraph H H' → QFree H' q → H' = H

/-- Weak connectivity of the underlying undirected graph of `G`. -/
def IsWeaklyConnected (G : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun x y => G.adj x y ∨ G.adj y x) u v

/-- `H` minimizes the unit-weight boundary potential `Φ_1(H) = totalExpansion G (closedOutPt H)`
globally across all `QFree(q)` extensions `H' ∈ Ext_q(G)`. -/
def IsGlobalPhi1Minimizer (G H : Digraph V) (q : ℕ) : Prop :=
  Subdigraph G H ∧ QFree H q ∧
    ∀ H' : Digraph V, Subdigraph G H' → QFree H' q →
      totalExpansion G (closedOutPt H) ≤ totalExpansion G (closedOutPt H')

/-- Insert a single non-loop arc `(a, b)` into `H`. -/
def addArc (H : Digraph V) (a b : V) (hab : a ≠ b) : Digraph V where
  adj x y := H.adj x y ∨ (x = a ∧ y = b)
  loopless x hx := by
    rcases hx with h | ⟨rfl, h⟩
    · exact H.loopless x h
    · exact hab h

omit [Fintype V] [DecidableEq V] in
/-- `QFree H 3` holds iff `H` is oriented and contains no directed `3`-cycle. -/
theorem qFree_three_iff (H : Digraph V) :
    QFree H 3 ↔ IsOriented H ∧ ∀ x y z : V, H.adj x y → H.adj y z → ¬ H.adj z x := by
  constructor
  · intro hq
    refine ⟨isOriented_of_qFree (by omega) hq, fun x y z hxy hyz hzx => ?_⟩
    exact hq 3 (by omega) (le_refl 3) ⟨x, ⟨y, hxy, ⟨z, hyz, ⟨x, hzx, rfl⟩⟩⟩⟩
  · rintro ⟨hor, hno3⟩ m hm1 hm3 ⟨v, hcyc⟩
    have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm with rfl | rfl | rfl
    · rcases hcyc with ⟨w, hvw, hwv⟩
      exact H.loopless v (hwv ▸ hvw)
    · rcases hcyc with ⟨w, hvw, ⟨z, hwz, hzv⟩⟩
      exact hor v w hvw (hzv ▸ hwz)
    · rcases hcyc with ⟨y, hvy, ⟨z, hyz, ⟨w, hzw, hwv⟩⟩⟩
      exact hno3 v y z hvy hyz (hwv ▸ hzw)

omit [Fintype V] [DecidableEq V] in
/-- Adding an arc `u → v` to a `QFree H 3` digraph between a non-adjacent pair preserves `QFree · 3`
if and only if `H` has no reverse `2`-path `v → w → u`. -/
theorem addArc_qFree_three_iff {H : Digraph V} (hH : QFree H 3) {u v : V} (huv : u ≠ v)
    (hn2 : ¬ H.adj v u) :
    QFree (addArc H u v huv) 3 ↔ ¬ ∃ w : V, H.adj v w ∧ H.adj w u := by
  have ⟨hor, hno3⟩ := (qFree_three_iff H).mp hH
  rw [qFree_three_iff]
  constructor
  · rintro ⟨_, h3⟩ ⟨w, hvw, hwu⟩
    exact h3 u v w (Or.inr ⟨rfl, rfl⟩) (Or.inl hvw) (Or.inl hwu)
  · intro hno2
    refine ⟨?_, ?_⟩
    · intro x y hxy hyx
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · rcases hyx with hyx | ⟨rfl, rfl⟩
        · exact hor x y hxy hyx
        · exact hn2 hxy
      · rcases hyx with hyx | ⟨h1, _⟩
        · exact hn2 hyx
        · exact huv h1.symm
    · intro x y z hxy hyz hzx
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · rcases hyz with hyz | ⟨rfl, rfl⟩
        · rcases hzx with hzx | ⟨rfl, rfl⟩
          · exact hno3 x y z hxy hyz hzx
          · exact hno2 ⟨y, hxy, hyz⟩
        · rcases hzx with hzx | ⟨h1, _⟩
          · exact hno2 ⟨x, hzx, hxy⟩
          · exact huv h1.symm
      · rcases hyz with hyz | ⟨h1, _⟩
        · rcases hzx with hzx | ⟨_, h2⟩
          · exact hno2 ⟨z, hyz, hzx⟩
          · exact huv h2
        · exact huv h1.symm

omit [DecidableEq V] in
/-- **Exact Characterization of Maximal `Ext_3` Digraphs:**
`H ∈ Ext_3^{\max}(G)` iff `G ⊆ H`, `H` is `QFree(3)`, and every missing unordered pair `{u, v}`
is doubly blocked by reverse `2`-paths `u → w₂ → v` and `v → w₁ → u` (i.e. antipodal in a `C_4`). -/
theorem isMaximalExt3_iff {G H : Digraph V} :
    IsMaximalExtQ G H 3 ↔
      Subdigraph G H ∧ QFree H 3 ∧
        ∀ u v : V, u ≠ v → ¬ H.adj u v → ¬ H.adj v u →
          (∃ w : V, H.adj v w ∧ H.adj w u) ∧ (∃ w : V, H.adj u w ∧ H.adj w v) := by
  constructor
  · rintro ⟨hsub, hq, hmax⟩
    refine ⟨hsub, hq, fun u v huv hnuv hnvu => ⟨?_, ?_⟩⟩
    · by_contra hno
      have hq' := (addArc_qFree_three_iff hq huv hnvu).mpr hno
      have hsub' : Subdigraph H (addArc H u v huv) := fun _ _ h => Or.inl h
      have heq := hmax (addArc H u v huv) hsub' hq'
      have hadj : (addArc H u v huv).adj u v := Or.inr ⟨rfl, rfl⟩
      rw [heq] at hadj
      exact hnuv hadj
    · by_contra hno
      have hq' := (addArc_qFree_three_iff hq huv.symm hnuv).mpr hno
      have hsub' : Subdigraph H (addArc H v u huv.symm) := fun _ _ h => Or.inl h
      have heq := hmax (addArc H v u huv.symm) hsub' hq'
      have hadj : (addArc H v u huv.symm).adj v u := Or.inr ⟨rfl, rfl⟩
      rw [heq] at hadj
      exact hnvu hadj
  · rintro ⟨hsub, hq, hblock⟩
    refine ⟨hsub, hq, fun H' hHH' hH'q => ?_⟩
    apply Digraph.ext
    intro u v
    constructor
    · intro huv'
      by_contra hnuv
      have huv : u ≠ v := fun heq => H'.loopless u (heq ▸ huv')
      have hor' : IsOriented H' := isOriented_of_qFree (by omega) hH'q
      have hnvu : ¬ H.adj v u := fun hvu => hor' u v huv' (hHH' v u hvu)
      obtain ⟨⟨w, hvw, hwu⟩, _⟩ := hblock u v huv hnuv hnvu
      exact ((qFree_three_iff H').mp hH'q).2 u v w huv' (hHH' v w hvw) (hHH' w u hwu)
    · exact hHH' u v

/-- **Order `≤ 3` Rigidity:** Every maximal `QFree(3)` extension on `|V| ≤ 3` vertices is a
tournament (a missing pair requires two distinct `2`-path midpoints, forcing `|V| ≥ 4`). -/
theorem isTournament_of_maximalExt3_card_le_three {G H : Digraph V}
    (hcard : Fintype.card V ≤ 3) (hmax : IsMaximalExtQ G H 3) :
    IsTournament H := by
  obtain ⟨_, hq, hblock⟩ := isMaximalExt3_iff.mp hmax
  have hor : IsOriented H := isOriented_of_qFree (by omega) hq
  refine ⟨hor, fun u v huv => ?_⟩
  by_contra hmiss
  push Not at hmiss
  obtain ⟨⟨w₁, hvw₁, hw₁u⟩, ⟨w₂, huw₂, hw₂v⟩⟩ := hblock u v huv hmiss.1 hmiss.2
  have hw₁u_ne : w₁ ≠ u := fun h => H.loopless u (h ▸ hw₁u)
  have hw₁v_ne : w₁ ≠ v := fun h => H.loopless v (h ▸ hvw₁)
  have hw₂u_ne : w₂ ≠ u := fun h => H.loopless u (h ▸ huw₂)
  have hw₂v_ne : w₂ ≠ v := fun h => H.loopless v (h ▸ hw₂v)
  have hw₁w₂_ne : w₁ ≠ w₂ := fun h => hor u w₁ (h ▸ huw₂) hw₁u
  have h4 : ({u, v, w₁, w₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hw₁w₂_ne]
    · simp [hw₁v_ne.symm, hw₂v_ne.symm]
    · simp [huv, hw₁u_ne.symm, hw₂u_ne.symm]
  have hle : ({u, v, w₁, w₂} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- **Universal Order `≤ 3` Survival (Weighted):** For EVERY finite vertex type `V` with
`Fintype.card V ≤ 3`, EVERY digraph `G` on `V`, EVERY maximal `H ∈ Ext_3(G)`, and EVERY vertex
weight `w : V → ℕ`, the Galois-residual contraction inequality `Φ_w(G \ H) ≤ Φ_w(H)` holds. -/
theorem ext3_maximal_weighted_residual_le_of_card_le_three {G H : Digraph V}
    (hcard : Fintype.card V ≤ 3) (hmax : IsMaximalExtQ G H 3) (w : V → ℕ) :
    weightedTotalExpansion G w (galoisResidualSet G H) ≤
      weightedTotalExpansion G w (closedOutPt H) :=
  weighted_residual_le_of_tournament w hmax.1
    (isTournament_of_maximalExt3_card_le_three hcard hmax)

/-- **Universal Order `≤ 3` Survival (Unweighted):** Every maximal `H ∈ Ext_3(G)` on `|V| ≤ 3`
vertices obeys `Φ_1(G \ H) ≤ Φ_1(H)`. -/
theorem ext3_maximal_residual_le_of_card_le_three {G H : Digraph V}
    (hcard : Fintype.card V ≤ 3) (hmax : IsMaximalExtQ G H 3) :
    totalExpansion G (galoisResidualSet G H) ≤ totalExpansion G (closedOutPt H) :=
  residual_le_of_tournament hmax.1 (isTournament_of_maximalExt3_card_le_three hcard hmax)

/-- Explicit `Fin n` corollary (`n ≤ 3`, covering all `n ∈ {0, 1, 2, 3}`). -/
theorem ext3_maximal_residual_le_fin_le_three {n : ℕ} (hn : n ≤ 3)
    {G H : Digraph (Fin n)} (hmax : IsMaximalExtQ G H 3) :
    totalExpansion G (galoisResidualSet G H) ≤ totalExpansion G (closedOutPt H) :=
  ext3_maximal_residual_le_of_card_le_three (by simpa using hn) hmax

/-! ### Pullback Along a Vertex Equivalence and Order-`4` Weakly Connected & Global-Min Survival -/

/-- Pullback of a digraph along a vertex bijection `e : W ≃ V`. -/
def pullbackDigraph {W : Type*} (e : W ≃ V) (G : Digraph V) : Digraph W where
  adj x y := G.adj (e x) (e y)
  loopless x h := G.loopless (e x) h

omit [Fintype V] [DecidableEq V] in
private lemma pullback_isWeaklyConnected {W : Type*} (e : W ≃ V) {G : Digraph V}
    (h : IsWeaklyConnected G) : IsWeaklyConnected (pullbackDigraph e G) := by
  have hlift : ∀ a b : V, Relation.ReflTransGen (fun x y => G.adj x y ∨ G.adj y x) a b →
      Relation.ReflTransGen (fun x y => (pullbackDigraph e G).adj x y ∨
        (pullbackDigraph e G).adj y x) (e.symm a) (e.symm b) := by
    intro a b hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      refine ih.tail ?_
      simpa [pullbackDigraph] using hstep
  intro u v
  simpa using hlift (e u) (e v) (h (e u) (e v))

private lemma pullback_closedOutPt {W : Type*} [Fintype W] [DecidableEq W]
    (e : W ≃ V) (H : Digraph V) (x : W) :
    closedOutPt (pullbackDigraph e H) x = (closedOutPt H (e x)).preimage e e.injective.injOn := by
  ext y; simp [mem_closedOutPt, pullbackDigraph, e.injective.eq_iff]

private lemma pullback_galoisResidualSet {W : Type*} [Fintype W] [DecidableEq W]
    (e : W ≃ V) (G H : Digraph V) (x : W) :
    galoisResidualSet (pullbackDigraph e G) (pullbackDigraph e H) x =
      (galoisResidualSet G H (e x)).preimage e e.injective.injOn := by
  ext y
  simp only [mem_galoisResidualSet, Finset.mem_preimage, mem_closedOutPt, pullbackDigraph]
  constructor
  · intro h u hu
    have h' := h (e.symm u) (by
      rcases hu with rfl | huv
      · exact Or.inl (e.symm_apply_apply x)
      · exact Or.inr (by simpa using huv))
    rcases h' with rfl | hux
    · exact Or.inl (e.apply_symm_apply u)
    · exact Or.inr (by simpa using hux)
  · intro h u hu
    have h' := h (e u) (by
      rcases hu with rfl | huv
      · exact Or.inl rfl
      · exact Or.inr huv)
    simpa [e.injective.eq_iff] using h'

private lemma pullback_expansion {W : Type*} [Fintype W] [DecidableEq W]
    (e : W ≃ V) (G : Digraph V) (X : Finset V) :
    expansion (pullbackDigraph e G) (X.preimage e e.injective.injOn) = expansion G X := by
  unfold expansion
  refine Finset.card_bij (fun y _ => e y) (fun y hy => ?_) (fun _ _ _ _ h => e.injective h)
    (fun z hz => ?_)
  · rcases mem_outBoundary.mp hy with ⟨hyX, x, hxX, hxy⟩
    exact mem_outBoundary.mpr ⟨by simpa using hyX, e x, by simpa using hxX, hxy⟩
  · rcases mem_outBoundary.mp hz with ⟨hzX, a, haX, haz⟩
    refine ⟨e.symm z, mem_outBoundary.mpr ⟨by simpa using hzX, e.symm a, by simpa using haX,
      by simpa [pullbackDigraph] using haz⟩, e.apply_symm_apply z⟩

private lemma pullback_totalExpansion {W : Type*} [Fintype W] [DecidableEq W]
    (e : W ≃ V) (G : Digraph V) (F : V → Finset V) :
    totalExpansion (pullbackDigraph e G) (fun x => (F (e x)).preimage e e.injective.injOn) =
      totalExpansion G F := by
  unfold totalExpansion
  calc ∑ x : W, expansion (pullbackDigraph e G) ((F (e x)).preimage e e.injective.injOn)
      = ∑ x : W, expansion G (F (e x)) :=
        Finset.sum_congr rfl fun x _ => pullback_expansion e G (F (e x))
    _ = ∑ v : V, expansion G (F v) := Equiv.sum_comp e fun v => expansion G (F v)

private def c4AdjB (u v : Fin 4) : Bool :=
  (u.val + 1) % 4 == v.val

private def c4SubB (mask : Fin 4 → Bool) (u v : Fin 4) : Bool :=
  mask u && c4AdjB u v

private def weakStep4 (g : Fin 4 → Fin 4 → Bool) (u v : Fin 4) : Bool :=
  (u == v) || g u v || g v u

private def weakConn4B (g : Fin 4 → Fin 4 → Bool) : Bool :=
  let r1 := fun u v => weakStep4 g u v
  let r2 := fun u v => (List.finRange 4).any fun w => r1 u w && r1 w v
  let r4 := fun u v => (List.finRange 4).any fun w => r2 u w && r2 w v
  (List.finRange 4).all fun u => (List.finRange 4).all fun v => r4 u v

private def closedOutPtB (n : ℕ) (hB : Fin n → Fin n → Bool) (v y : Fin n) : Bool :=
  (y == v) || hB v y

private def galoisResB (n : ℕ) (gB hB : Fin n → Fin n → Bool) (v x : Fin n) : Bool :=
  (List.finRange n).all fun u => !((u == v) || gB u v) || closedOutPtB n hB u x

private def outBndB (n : ℕ) (gB : Fin n → Fin n → Bool) (S : Fin n → Bool) (y : Fin n) : Bool :=
  !(S y) && (List.finRange n).any fun x => S x && gB x y

private def totalExpB (n : ℕ) (gB : Fin n → Fin n → Bool) (F : Fin n → Fin n → Bool) : ℕ :=
  ((List.finRange n).map fun v =>
    ((List.finRange n).filter fun y => outBndB n gB (F v) y).length).sum

private lemma totalExpB_eq_totalExpansion {n : ℕ} (G : Digraph (Fin n))
    (gB : Fin n → Fin n → Bool) (hg : ∀ u v : Fin n, G.adj u v ↔ gB u v = true)
    (F : Fin n → Fin n → Bool) :
    totalExpB n gB F = totalExpansion G (fun v => Finset.univ.filter fun y => F v y = true) := by
  have hfinRange_nodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hsum_map : ∀ f : Fin n → ℕ, ((List.finRange n).map f).sum = ∑ v : Fin n, f v := by
    intro f
    have hto : (List.finRange n).toFinset = Finset.univ := by ext x; simp
    rw [← hto, List.sum_toFinset f hfinRange_nodup]
  unfold totalExpB totalExpansion
  rw [hsum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hlen : ((List.finRange n).filter fun y => outBndB n gB (F v) y).length =
      (Finset.univ.filter fun y : Fin n => outBndB n gB (F v) y = true).card := by
    rw [← List.toFinset_card_of_nodup (hfinRange_nodup.filter _)]
    congr 1
    ext y
    simp
  rw [hlen]
  unfold expansion
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_outBoundary, outBndB,
    Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_finRange, true_and,
    Bool.eq_false_iff, hg]

private lemma closedOutPt_eq_filter_bool {n : ℕ} (H : Digraph (Fin n))
    (hB : Fin n → Fin n → Bool) (hh : ∀ u v : Fin n, H.adj u v ↔ hB u v = true) (v : Fin n) :
    closedOutPt H v = Finset.univ.filter fun y => closedOutPtB n hB v y = true := by
  ext y
  simp only [mem_closedOutPt, closedOutPtB, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, beq_iff_eq, hh]

private lemma galoisResidualSet_eq_filter_bool {n : ℕ} (G H : Digraph (Fin n))
    (gB hB : Fin n → Fin n → Bool)
    (hg : ∀ u v : Fin n, G.adj u v ↔ gB u v = true)
    (hh : ∀ u v : Fin n, H.adj u v ↔ hB u v = true) (v : Fin n) :
    galoisResidualSet G H v = Finset.univ.filter fun x => galoisResB n gB hB v x = true := by
  ext x
  simp only [mem_galoisResidualSet, Finset.mem_filter, Finset.mem_univ, true_and, galoisResB,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, mem_closedOutPt, closedOutPtB, beq_iff_eq, hg, hh]
  constructor
  · intro h u
    by_cases hu : u = v ∨ gB u v = true
    · exact Or.inr (by
        rcases h u hu with rfl | hux
        · exact Or.inl rfl
        · exact Or.inr hux)
    · exact Or.inl fun hbad => hu (by simpa [Bool.or_eq_true, beq_iff_eq] using hbad)
  · intro h u hu
    rcases h u with hfalse | hgood
    · exfalso; apply hfalse
      rcases hu with rfl | hg1
      · simp
      · simp [hg1]
    · rcases hgood with rfl | hux
      · exact Or.inl rfl
      · exact Or.inr hux

private lemma c4_weak_subgraphs_survive_b :
    (List.finRange 16).all (fun m =>
      let mask : Fin 4 → Bool := fun i => (m.val / (2 ^ i.val)) % 2 == 1
      let g := c4SubB mask
      !(weakConn4B g) ||
        decide (totalExpB 4 g (galoisResB 4 g c4AdjB) ≤
          totalExpB 4 g (closedOutPtB 4 c4AdjB))) = true := by
  decide

private lemma weakConn4B_of_isWeaklyConnected (G : Digraph (Fin 4))
    (gB : Fin 4 → Fin 4 → Bool) (hg : ∀ u v : Fin 4, G.adj u v ↔ gB u v = true)
    (hw : IsWeaklyConnected G) : weakConn4B gB = true := by
  -- Every pair of vertices in a weakly connected 4-vertex graph is connected in ≤ 4 steps.
  let step : Fin 4 → Fin 4 → Prop := fun x y => x = y ∨ G.adj x y ∨ G.adj y x
  have hstep_b : ∀ x y : Fin 4, step x y ↔ weakStep4 gB x y = true := fun x y => by
    simp [step, weakStep4, hg, Bool.or_eq_true, beq_iff_eq, or_assoc]
  have hreach4 : ∀ u v : Fin 4, ∃ a b c : Fin 4,
      step u a ∧ step a b ∧ step b c ∧ step c v := by
    intro u v
    -- Any shortest undirected path on 4 vertices visits ≤ 4 distinct vertices, hence ≤ 3 edges.
    have hpath : ∀ k : ℕ, ∀ x y : Fin 4,
        (∃ f : Fin (k + 1) → Fin 4, f 0 = x ∧ f ⟨k, Nat.lt_succ_self k⟩ = y ∧
          ∀ i : Fin k, step (f i.castSucc) (f i.succ)) →
        ∃ a b c : Fin 4, step x a ∧ step a b ∧ step b c ∧ step c y := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro x y ⟨f, hf0, hfk, hst⟩
        by_cases hk : k ≤ 4
        · let hpad : ℕ → Fin 4 := fun i =>
            if h : i ≤ k then f ⟨i, Nat.lt_succ_of_le h⟩ else y
          have h0 : hpad 0 = x := by simp [hpad, hf0]
          have h4 : hpad 4 = y := by
            by_cases h4k : 4 ≤ k
            · have hk4 : k = 4 := by omega
              subst hk4
              simp only [hpad, le_rfl, ↓reduceDIte]
              exact hfk
            · simp [hpad, h4k]
          have hnext : ∀ i : ℕ, step (hpad i) (hpad (i + 1)) := fun i => by
            dsimp only [hpad]
            by_cases hi1 : i + 1 ≤ k
            · have hi : i ≤ k := by omega
              simp only [hi, hi1, ↓reduceDIte]
              exact hst ⟨i, by omega⟩
            · by_cases hi : i ≤ k
              · have hik : i = k := by omega
                subst hik
                simp only [le_rfl, hi1, ↓reduceDIte, hfk]
                exact Or.inl rfl
              · simp only [hi, hi1, ↓reduceDIte]
                exact Or.inl rfl
          refine ⟨hpad 1, hpad 2, hpad 3, ?_, hnext 1, hnext 2, ?_⟩
          · rw [← h0]; exact hnext 0
          · rw [← h4]; exact hnext 3
        · -- `k ≥ 5 > 4 = |Fin 4|`: pigeonhole gives `i < j` with `f i = f j`, shortcutting the walk!
          have hcard : Fintype.card (Fin 4) < Fintype.card (Fin (k + 1)) := by simp; omega
          obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
          have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij_ne)
          obtain ⟨p, q, hpq, hfpq⟩ : ∃ p q : Fin (k + 1), p.val < q.val ∧ f p = f q :=
            hlt_or.elim (fun h => ⟨i, j, h, hfij⟩) (fun h => ⟨j, i, h, hfij.symm⟩)
          let k' := k - (q.val - p.val)
          have hk'_lt : k' < k := by omega
          let g : Fin (k' + 1) → Fin 4 := fun t =>
            if ht : t.val ≤ p.val then f ⟨t.val, by omega⟩
            else f ⟨t.val + (q.val - p.val), by omega⟩
          refine ih k' hk'_lt x y ⟨g, ?_, ?_, ?_⟩
          · simp [g, hf0]
          · dsimp only [g]
            by_cases hkp : k' ≤ p.val
            · have hqk : q.val = k := by omega
              have hpk' : k' = p.val := by omega
              have h1 : (⟨k', by omega⟩ : Fin (k + 1)) = p := Fin.ext hpk'
              have h2 : q = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hqk
              simp only [hkp, ↓reduceDIte, h1, hfpq, h2, hfk]
            · simp only [hkp, ↓reduceDIte]
              have hsum : k' + (q.val - p.val) = k := by omega
              convert hfk using 2
              exact Fin.ext hsum
          · intro t
            dsimp only [g]
            by_cases ht1 : t.val + 1 ≤ p.val
            · have ht0 : t.val ≤ p.val := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, ht0, ht1, ↓reduceDIte]
              exact hst ⟨t.val, by omega⟩
            · by_cases ht0 : t.val ≤ p.val
              · have htp : t.val = p.val := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, ht0, ht1, ↓reduceDIte]
                have hfp : f ⟨t.val, by omega⟩ = f q := by
                  rw [← hfpq]; congr 1; exact Fin.ext htp
                rw [hfp]
                have hq_lt : q.val < k := by omega
                have hstep_q := hst ⟨q.val, hq_lt⟩
                have hq_cast : (⟨q.val, hq_lt⟩ : Fin k).castSucc = q := Fin.ext rfl
                have hq_succ : (⟨q.val, hq_lt⟩ : Fin k).succ = ⟨t.val + 1 + (q.val - p.val), by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_succ]; omega)
                rwa [hq_cast, hq_succ] at hstep_q
              · simp only [Fin.val_castSucc, Fin.val_succ, ht0, ht1, ↓reduceDIte]
                have hidx_lt : t.val + (q.val - p.val) < k := by omega
                have hstep_i := hst ⟨t.val + (q.val - p.val), hidx_lt⟩
                have hi_cast : (⟨t.val + (q.val - p.val), hidx_lt⟩ : Fin k).castSucc =
                    ⟨t.val + (q.val - p.val), by omega⟩ := Fin.ext rfl
                have hi_succ : (⟨t.val + (q.val - p.val), hidx_lt⟩ : Fin k).succ =
                    ⟨t.val + 1 + (q.val - p.val), by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_succ]; omega)
                rwa [hi_cast, hi_succ] at hstep_i
    -- Convert `ReflTransGen` into a finite walk `f : Fin (k + 1) → Fin 4`.
    have hwalk : ∀ a b : Fin 4,
        Relation.ReflTransGen (fun x y => G.adj x y ∨ G.adj y x) a b →
        ∃ k : ℕ, ∃ f : Fin (k + 1) → Fin 4, f 0 = a ∧ f ⟨k, Nat.lt_succ_self k⟩ = b ∧
          ∀ i : Fin k, step (f i.castSucc) (f i.succ) := by
      intro a b hr
      induction hr with
      | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i => i.elim0⟩
      | @tail b c _ hbc ih =>
        obtain ⟨k, f, hf0, hfk, hst⟩ := ih
        refine ⟨k + 1, fun i => if h : i.val ≤ k then f ⟨i.val, Nat.lt_succ_of_le h⟩ else c,
          by simp [hf0], by simp, fun i => ?_⟩
        by_cases hi : i.val < k
        · have hi1 : i.val + 1 ≤ k := by omega
          have hi0 : i.val ≤ k := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
          exact hst ⟨i.val, hi⟩
        · have hik : i.val = k := by omega
          have hi0 : i.val ≤ k := by omega
          have hi1 : ¬ i.val + 1 ≤ k := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
          have hfeq : f ⟨i.val, Nat.lt_succ_of_le hi0⟩ = b := by
            rw [← hfk]; congr 1; exact Fin.ext hik
          rw [hfeq]
          exact Or.inr hbc
    obtain ⟨k, f, hf0, hfk, hst⟩ := hwalk u v (hw u v)
    exact hpath k u v ⟨f, hf0, hfk, hst⟩
  simp only [weakConn4B, List.all_eq_true, List.mem_finRange, true_implies, List.any_eq_true,
    true_and, Bool.and_eq_true]
  intro u v
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hreach4 u v
  exact ⟨b, ⟨a, (hstep_b u a).mp h1, (hstep_b a b).mp h2⟩,
    ⟨c, (hstep_b b c).mp h3, (hstep_b c v).mp h4⟩⟩

/-- **Universal Order-`4` Weakly Connected Survival:**
If `|V| = 4`, `G` is weakly connected, and `H ∈ Ext_3^{\max}(G)`, then
`Φ_1(G \ H) ≤ Φ_1(H)`. (Combined with `(G_4, H_4)` and `(G_5, H_5)`, this proves the exact
order-`5` threshold for weakly connected maximal extensions.) -/
theorem ext3_maximal_residual_le_of_weaklyConnected_card_four {G H : Digraph V}
    (hcard : Fintype.card V = 4) (hweak : IsWeaklyConnected G) (hmax : IsMaximalExtQ G H 3) :
    totalExpansion G (galoisResidualSet G H) ≤ totalExpansion G (closedOutPt H) := by
  by_cases hT : IsTournament H
  · exact residual_le_of_tournament hmax.1 hT
  · obtain ⟨hGH, hHq, hblock⟩ := isMaximalExt3_iff.mp hmax
    have hHor : IsOriented H := isOriented_of_qFree (by omega) hHq
    have hno3 := ((qFree_three_iff H).mp hHq).2
    -- `H` is not a tournament, so some non-adjacent pair `u ≠ v` forces a unique `C_4`: `u → w₂ → v → w₁ → u`!
    have hmiss : ∃ u v : V, u ≠ v ∧ ¬ H.adj u v ∧ ¬ H.adj v u := by
      by_contra hall
      push Not at hall
      refine hT ⟨hHor, fun u v huv => ?_⟩
      by_contra hnone
      push Not at hnone
      exact hnone.2 (hall u v huv hnone.1)
    obtain ⟨u, v, huv, hnuv, hnvu⟩ := hmiss
    obtain ⟨⟨w₁, hvw₁, hw₁u⟩, ⟨w₂, huw₂, hw₂v⟩⟩ := hblock u v huv hnuv hnvu
    have hw₁u_ne : w₁ ≠ u := fun h => H.loopless u (h ▸ hw₁u)
    have hw₁v_ne : w₁ ≠ v := fun h => H.loopless v (h ▸ hvw₁)
    have hw₂u_ne : w₂ ≠ u := fun h => H.loopless u (h ▸ huw₂)
    have hw₂v_ne : w₂ ≠ v := fun h => H.loopless v (h ▸ hw₂v)
    have hw₁w₂_ne : w₁ ≠ w₂ := fun h => hHor u w₁ (h ▸ huw₂) hw₁u
    -- Build explicit bijection `e : Fin 4 ≃ V` sending `0 ↦ u, 1 ↦ w₂, 2 ↦ v, 3 ↦ w₁`.
    let f : Fin 4 → V := fun i => match i.val with | 0 => u | 1 => w₂ | 2 => v | _ => w₁
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [f] at hij ⊢ <;>
        first | exact (huv hij).elim | exact (huv hij.symm).elim |
          exact (hw₁u_ne hij).elim | exact (hw₁u_ne hij.symm).elim |
          exact (hw₁v_ne hij).elim | exact (hw₁v_ne hij.symm).elim |
          exact (hw₂u_ne hij).elim | exact (hw₂u_ne hij.symm).elim |
          exact (hw₂v_ne hij).elim | exact (hw₂v_ne hij.symm).elim |
          exact (hw₁w₂_ne hij).elim | exact (hw₁w₂_ne hij.symm).elim
    let e : Fin 4 ≃ V := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩)
    let G' := pullbackDigraph e G
    let H' := pullbackDigraph e H
    have hH'_adj : ∀ a b : Fin 4, H'.adj a b ↔ c4AdjB a b = true := by
      intro a b
      have hnw12 : ¬ H.adj w₁ w₂ := fun h => hno3 w₁ w₂ v h hw₂v hvw₁
      have hnw21 : ¬ H.adj w₂ w₁ := fun h => hno3 w₂ w₁ u h hw₁u huw₂
      fin_cases a <;> fin_cases b <;>
        simp [H', pullbackDigraph, e, f, c4AdjB] <;>
        first
          | exact H.loopless _
          | exact huw₂ | exact hw₂v | exact hvw₁ | exact hw₁u
          | exact hnuv | exact hnvu | exact hnw12 | exact hnw21
          | exact hHor _ _ huw₂ | exact hHor _ _ hw₂v | exact hHor _ _ hvw₁ | exact hHor _ _ hw₁u
    -- Express `G'` as `c4SubB mask` for a 4-bit mask `m : Fin 16`.
    let mask : Fin 4 → Bool := fun i => decide (G'.adj i ⟨(i.val + 1) % 4, by omega⟩)
    have hG'_adj : ∀ a b : Fin 4, G'.adj a b ↔ c4SubB mask a b = true := by
      intro a b
      constructor
      · intro hab
        have hc4 : c4AdjB a b = true := (hH'_adj a b).mp (hGH (e a) (e b) hab)
        have hbeq : b = ⟨(a.val + 1) % 4, by omega⟩ := Fin.ext (by
          simp only [c4AdjB, beq_iff_eq] at hc4; exact hc4.symm)
        subst hbeq
        simp [c4SubB, mask, hab, hc4]
      · intro h
        simp only [c4SubB, Bool.and_eq_true, c4AdjB, beq_iff_eq, mask, decide_eq_true_eq] at h
        have hbeq : b = ⟨(a.val + 1) % 4, by omega⟩ := Fin.ext h.2.symm
        exact hbeq ▸ h.1
    let mVal : ℕ := (if mask 0 then 1 else 0) + 2 * (if mask 1 then 1 else 0) +
      4 * (if mask 2 then 1 else 0) + 8 * (if mask 3 then 1 else 0)
    have hm_lt : mVal < 16 := by dsimp only [mVal]; split_ifs <;> omega
    have hbit4 : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 4),
        ((((if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
           4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0)) / 2 ^ i.val) % 2 == 1) =
        match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
      intro b0 b1 b2 b3 i
      fin_cases i <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have hmask_eq : ∀ i : Fin 4, ((mVal / 2 ^ i.val) % 2 == 1) = mask i := by
      intro i
      dsimp only [mVal]
      rw [hbit4 (mask 0) (mask 1) (mask 2) (mask 3) i]
      fin_cases i <;> rfl
    have hweak' : weakConn4B (c4SubB mask) = true :=
      weakConn4B_of_isWeaklyConnected G' (c4SubB mask) hG'_adj (pullback_isWeaklyConnected e hweak)
    have hcheck := List.all_eq_true.mp c4_weak_subgraphs_survive_b ⟨mVal, hm_lt⟩
      (List.mem_finRange _)
    have hmask_fun : (fun i : Fin 4 => (mVal / 2 ^ i.val) % 2 == 1) = mask :=
      funext hmask_eq
    simp only [hmask_fun, hweak', Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcheck
    -- Bridge back from `totalExpB` to `totalExpansion G`.
    have hR_eq : totalExpansion G (galoisResidualSet G H) =
        totalExpB 4 (c4SubB mask) (galoisResB 4 (c4SubB mask) c4AdjB) := by
      rw [← pullback_totalExpansion e G (galoisResidualSet G H)]
      have hfn : (fun x => (galoisResidualSet G H (e x)).preimage e e.injective.injOn) =
          (fun x => Finset.univ.filter fun y => galoisResB 4 (c4SubB mask) c4AdjB x y = true) := by
        funext x
        rw [← pullback_galoisResidualSet e G H x]
        exact galoisResidualSet_eq_filter_bool G' H' (c4SubB mask) c4AdjB hG'_adj hH'_adj x
      rw [hfn, ← totalExpB_eq_totalExpansion G' (c4SubB mask) hG'_adj]
    have hH_eq : totalExpansion G (closedOutPt H) =
        totalExpB 4 (c4SubB mask) (closedOutPtB 4 c4AdjB) := by
      rw [← pullback_totalExpansion e G (closedOutPt H)]
      have hfn : (fun x => (closedOutPt H (e x)).preimage e e.injective.injOn) =
          (fun x => Finset.univ.filter fun y => closedOutPtB 4 c4AdjB x y = true) := by
        funext x
        rw [← pullback_closedOutPt e H x]
        exact closedOutPt_eq_filter_bool H' c4AdjB hH'_adj x
      rw [hfn, ← totalExpB_eq_totalExpansion G' (c4SubB mask) hG'_adj]
    rw [hR_eq, hH_eq]
    exact hcheck

/-- If `Φ_1(H) = 0`, then every `closedOutPt H u` is `G`-out-closed, hence every intersection
`galoisResidualSet G H v` is `G`-out-closed, so `Φ_1(G \ H) = 0`. -/
theorem totalExpansion_galoisResidual_eq_zero_of_eq_zero {G H : Digraph V}
    (h0 : totalExpansion G (closedOutPt H) = 0) :
    totalExpansion G (galoisResidualSet G H) = 0 := by
  have hall0 : ∀ u : V, expansion G (closedOutPt H u) = 0 := fun u =>
    Finset.sum_eq_zero_iff.mp h0 u (Finset.mem_univ u)
  apply Finset.sum_eq_zero
  intro v _
  unfold expansion
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rcases mem_outBoundary.mp hy with ⟨hyNotR, x, hxR, hxy⟩
  apply hyNotR
  rw [mem_galoisResidualSet] at hxR ⊢
  intro u hu
  have hxHu : x ∈ closedOutPt H u := hxR u hu
  by_contra hyNotHu
  have hyBnd : y ∈ outBoundary G (closedOutPt H u) :=
    mem_outBoundary.mpr ⟨hyNotHu, x, hxHu, hxy⟩
  have hpos : 0 < expansion G (closedOutPt H u) := Finset.card_pos.mpr ⟨y, hyBnd⟩
  have h0u := hall0 u
  omega

/-- Every acyclic finite digraph `G` admits a transitive tournament extension `T ⊇ G` that is
`QFree(3)` and satisfies `Φ_1(T) = 0`. -/
theorem exists_transitive_zero_expansion_of_acyclic {G : Digraph V}
    (hacyc : IsAcyclicOn G Finset.univ) :
    ∃ T : Digraph V, Subdigraph G T ∧ QFree T 3 ∧ totalExpansion G (closedOutPt T) = 0 := by
  -- Induction on `n = |V|` peeling a sink at each step to construct a topological index `rank : V → ℕ`
  -- with `G.adj u v → rank u < rank v` (strictly increasing along arcs, injective).
  have hex_rank : ∀ S : Finset V, IsAcyclicOn G S →
      ∃ f : V → ℕ, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u ≠ f v) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.adj u v → f u < f v) := by
    intro S
    induction hcard : S.card generalizing S with
    | zero =>
      intro _
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      exact ⟨fun _ => 0, by simp, by simp⟩
    | succ m ih =>
      intro hS_acyc
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s, hsS, hs_sink⟩ := exists_sink_of_acyclicOn hSne hS_acyc
      have hsub_acyc : IsAcyclicOn G (S.erase s) :=
        isAcyclicOn_subset (Finset.erase_subset s S) hS_acyc
      have hcard_er : (S.erase s).card = m := by rw [Finset.card_erase_of_mem hsS, hcard]; simp
      obtain ⟨f, hfinj, hfmono⟩ := ih (S.erase s) hcard_er hsub_acyc
      let M : ℕ := (S.erase s).sup f + 1
      let g : V → ℕ := fun v => if v = s then M else f v
      have hf_lt_M : ∀ v ∈ S.erase s, f v < M := fun v hv =>
        Nat.lt_succ_of_le (Finset.le_sup (f := f) hv)
      refine ⟨g, ?_, ?_⟩
      · intro u hu v hv huv
        by_cases hus : u = s
        · subst hus
          have hvs : v ≠ u := huv.symm
          have hv' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨hvs, hv⟩
          have hlt := hf_lt_M v hv'
          simp only [g, ↓reduceIte, hvs]; omega
        · by_cases hvs : v = s
          · subst hvs
            have hu' : u ∈ S.erase v := Finset.mem_erase.mpr ⟨hus, hu⟩
            have hlt := hf_lt_M u hu'
            simp only [g, ↓reduceIte, hus]; omega
          · simp only [g, hus, hvs, ↓reduceIte]
            exact hfinj u (Finset.mem_erase.mpr ⟨hus, hu⟩) v (Finset.mem_erase.mpr ⟨hvs, hv⟩) huv
      · intro u hu v hv huv
        by_cases hus : u = s
        · subst hus
          exact (hs_sink v hv huv).elim
        · by_cases hvs : v = s
          · subst hvs
            have hu' : u ∈ S.erase v := Finset.mem_erase.mpr ⟨hus, hu⟩
            simp only [g, hus, ↓reduceIte]
            exact hf_lt_M u hu'
          · simp only [g, hus, hvs, ↓reduceIte]
            exact hfmono u (Finset.mem_erase.mpr ⟨hus, hu⟩) v (Finset.mem_erase.mpr ⟨hvs, hv⟩) huv
  obtain ⟨f, hfinj, hfmono⟩ := hex_rank Finset.univ hacyc
  let T : Digraph V :=
    { adj := fun u v => f u < f v
      loopless := fun _ h => lt_irrefl _ h }
  refine ⟨T, fun u v huv => hfmono u (Finset.mem_univ _) v (Finset.mem_univ _) huv, ?_, ?_⟩
  · rw [qFree_three_iff]
    refine ⟨fun u v h1 h2 => lt_asymm h1 h2, fun x y z h1 h2 h3 => ?_⟩
    exact lt_irrefl (f x) (h1.trans (h2.trans h3))
  · apply Finset.sum_eq_zero
    intro v _
    unfold expansion
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rcases mem_outBoundary.mp hy with ⟨hyNotT, x, hxT, hxy⟩
    apply hyNotT
    have hfx_lt : f x < f y := hfmono x (Finset.mem_univ _) y (Finset.mem_univ _) hxy
    rcases mem_closedOutPt.mp hxT with rfl | hvx
    · exact mem_closedOutPt.mpr (Or.inr hfx_lt)
    · exact mem_closedOutPt.mpr (Or.inr (lt_trans hvx hfx_lt))

/-- **Universal Order `≤ 4` Global `Φ_1`-Minimizer Survival:**
For EVERY finite vertex type `V` with `|V| ≤ 4` (with NO connectivity assumption), EVERY
global `Φ_1`-minimizer `H ∈ Ext_3(G)` obeys `Φ_1(G \ H) ≤ Φ_1(H)`. -/
theorem ext3_globalPhi1Minimizer_residual_le_of_card_le_four {G H : Digraph V}
    (hcard : Fintype.card V ≤ 4) (hmin : IsGlobalPhi1Minimizer G H 3) :
    totalExpansion G (galoisResidualSet G H) ≤ totalExpansion G (closedOutPt H) := by
  by_cases hacyc : IsAcyclicOn G Finset.univ
  · obtain ⟨T, hGT, hTq, hT0⟩ := exists_transitive_zero_expansion_of_acyclic hacyc
    have hH0 : totalExpansion G (closedOutPt H) = 0 :=
      Nat.eq_zero_of_le_zero (hT0 ▸ hmin.2.2 T hGT hTq)
    rw [totalExpansion_galoisResidual_eq_zero_of_eq_zero hH0]
    exact Nat.zero_le _
  · -- `G` is `QFree(3)` and cyclic on `≤ 4` vertices, so `G` contains a directed `4`-cycle `C_4`,
    -- hence `|V| = 4`, `G` is weakly connected, and `G = H = C_4` is maximal!
    have hGq : QFree G 3 := qFree_mono hmin.1 hmin.2.1
    have hGor : IsOriented G := isOriented_of_qFree (by omega) hGq
    have hGno3 := ((qFree_three_iff G).mp hGq).2
    -- Extract a minimum-length directed cycle in `G`.
    have hex_cyc : ∃ k : ℕ, 1 ≤ k ∧ ∃ v : V, ReachIn G k v v := by
      unfold IsAcyclicOn at hacyc
      push Not at hacyc
      obtain ⟨v, _, k, hk, hreach⟩ := hacyc
      have hrec : ∀ m : ℕ, ∀ a b : V, ReachInOn G Finset.univ m a b → ReachIn G m a b := by
        intro m
        induction m with
        | zero => intro a b h; exact h.2
        | succ m ih =>
          intro a b ⟨_, w, haw, hwb⟩
          exact ⟨w, haw, ih w b hwb⟩
      exact ⟨k, hk, v, hrec k v v hreach⟩
    let k0 := Nat.find hex_cyc
    have hk0_spec : 1 ≤ k0 ∧ ∃ v : V, ReachIn G k0 v v := Nat.find_spec hex_cyc
    have hk0_min : ∀ m : ℕ, m < k0 → ¬ (1 ≤ m ∧ ∃ v : V, ReachIn G m v v) :=
      fun m hm => Nat.find_min hex_cyc hm
    have hk0_ge4 : 4 ≤ k0 := by
      by_contra hlt
      push Not at hlt
      exact hGq k0 hk0_spec.1 (by omega) hk0_spec.2
    -- Convert `ReachIn G k0 v₀ v₀` into a closed walk `f : Fin (k0 + 1) → V`; minimality forces
    -- all `k0` vertices `f 0, ..., f (k0 - 1)` to be pairwise distinct, so `k0 ≤ |V| ≤ 4`, hence `k0 = 4`!
    obtain ⟨v₀, hcyc0⟩ := hk0_spec.2
    have hwalk_fn : ∀ m : ℕ, ∀ a b : V, ReachIn G m a b →
        ∃ f : ℕ → V, f 0 = a ∧ f m = b ∧ ∀ i < m, G.adj (f i) (f (i + 1)) := by
      intro m
      induction m with
      | zero => intro a b h; exact ⟨fun _ => a, rfl, h, fun _ hi => by omega⟩
      | succ m ih =>
        intro a b ⟨w, haw, hwb⟩
        obtain ⟨g, hg0, hgm, hst⟩ := ih w b hwb
        refine ⟨fun i => if i = 0 then a else g (i - 1), by simp, by simp [hgm], fun i hi => ?_⟩
        cases i with
        | zero => simpa [hg0] using haw
        | succ i' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          exact hst i' (by omega)
    obtain ⟨f, hf0, hfk0, hfst⟩ := hwalk_fn k0 v₀ v₀ hcyc0
    have hreach_seg : ∀ i j : ℕ, i ≤ j → j ≤ k0 → ReachIn G (j - i) (f i) (f j) := by
      intro i j hij hjk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Nat.add_sub_cancel_left]
      induction d with
      | zero => exact rfl
      | succ d ih =>
        have h1 : ReachIn G d (f i) (f (i + d)) := ih (by omega) (by omega)
        have h2 : ReachIn G 1 (f (i + d)) (f (i + d + 1)) := ⟨f (i + d + 1), hfst (i + d) (by omega), rfl⟩
        exact reachIn_trans h1 h2
    have hfinj : ∀ i j : Fin k0, f i.val = f j.val → i = j := by
      intro i j hij
      by_contra hne
      have hlt_or := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
      obtain ⟨p, q, hpq, hfpq⟩ : ∃ p q : Fin k0, p.val < q.val ∧ f p.val = f q.val :=
        hlt_or.elim (fun h => ⟨i, j, h, hij⟩) (fun h => ⟨j, i, h, hij.symm⟩)
      have hshort := hreach_seg p.val q.val (le_of_lt hpq) (le_of_lt q.isLt)
      rw [hfpq] at hshort
      exact hk0_min (q.val - p.val) (by omega) ⟨by omega, f q.val, hshort⟩
    have hk0_le_card : k0 ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_injective (fun i : Fin k0 => f i.val) hfinj
    have hk0_eq4 : k0 = 4 := by omega
    have hcard4 : Fintype.card V = 4 := by omega
    have hweakG : IsWeaklyConnected G := by
      have hsurj : Function.Surjective (fun i : Fin k0 => f i.val) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj, by simp [hk0_eq4, hcard4]⟩ |>.2
      have hreach_all : ∀ i j : ℕ, i ≤ j → j ≤ k0 →
          Relation.ReflTransGen (fun x y => G.adj x y ∨ G.adj y x) (f i) (f j) := by
        intro i j hij hjk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
        induction d with
        | zero => exact Relation.ReflTransGen.refl
        | succ d ih =>
          exact (ih (by omega) (by omega)).tail (Or.inl (hfst (i + d) (by omega)))
      intro u v
      obtain ⟨iu, rfl⟩ := hsurj u
      obtain ⟨iv, rfl⟩ := hsurj v
      by_cases hle : iu.val ≤ iv.val
      · exact hreach_all iu.val iv.val hle (le_of_lt iv.isLt)
      · have h1 := hreach_all iu.val k0 (le_of_lt iu.isLt) le_rfl
        have h2 := hreach_all 0 iv.val (Nat.zero_le _) (le_of_lt iv.isLt)
        rw [hfk0, ← hf0] at h1
        exact h1.trans h2
    -- Moreover, `H` contains the 4-cycle `f 0 → f 1 → f 2 → f 3 → f 0`, so `H` is maximal in `Ext_3`!
    have hHmax : IsMaximalExtQ G H 3 := by
      rw [isMaximalExt3_iff]
      refine ⟨hmin.1, hmin.2.1, fun u v huv hnuv hnvu => ?_⟩
      have hsurj : Function.Surjective (fun i : Fin k0 => f i.val) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj, by simp [hk0_eq4, hcard4]⟩ |>.2
      obtain ⟨iu, rfl⟩ := hsurj u
      obtain ⟨iv, rfl⟩ := hsurj v
      have h01 : H.adj (f 0) (f 1) := hmin.1 _ _ (hfst 0 (by omega))
      have h12 : H.adj (f 1) (f 2) := hmin.1 _ _ (hfst 1 (by omega))
      have h23 : H.adj (f 2) (f 3) := hmin.1 _ _ (hfst 2 (by omega))
      have h30 : H.adj (f 3) (f 0) := by
        have := hfst 3 (by omega); rw [show (3 + 1 : ℕ) = k0 by omega, hfk0, ← hf0] at this
        exact hmin.1 _ _ this
      have hiu4 : iu.val = 0 ∨ iu.val = 1 ∨ iu.val = 2 ∨ iu.val = 3 := by omega
      have hiv4 : iv.val = 0 ∨ iv.val = 1 ∨ iv.val = 2 ∨ iv.val = 3 := by omega
      dsimp only at huv hnuv hnvu ⊢
      rcases hiu4 with hi | hi | hi | hi <;> rcases hiv4 with hj | hj | hj | hj
      all_goals
        rw [hi, hj] at huv hnuv hnvu ⊢
      all_goals
        first
          | exact (huv rfl).elim
          | exact (hnuv h01).elim | exact (hnuv h12).elim | exact (hnuv h23).elim | exact (hnuv h30).elim
          | exact (hnvu h01).elim | exact (hnvu h12).elim | exact (hnvu h23).elim | exact (hnvu h30).elim
          | exact ⟨⟨f 3, h23, h30⟩, ⟨f 1, h01, h12⟩⟩
          | exact ⟨⟨f 1, h01, h12⟩, ⟨f 3, h23, h30⟩⟩
          | exact ⟨⟨f 0, h30, h01⟩, ⟨f 2, h12, h23⟩⟩
          | exact ⟨⟨f 2, h12, h23⟩, ⟨f 0, h30, h01⟩⟩
    exact ext3_maximal_residual_le_of_weaklyConnected_card_four hcard4 hweakG hHmax

end ConnectivityThreshold

/-! ## Section 3: Pure-Kernel Finite Witnesses (`G_4/H_4`, `G_5/H_5`, `G_6/H_6`, `C_7 + 05`) -/

section FiniteWitnesses

private def mkFinDigraph (n : ℕ) (adjB : Fin n → Fin n → Bool)
    (hloop : ∀ v : Fin n, adjB v v = false) : Digraph (Fin n) where
  adj u v := adjB u v = true
  loopless v h := by rw [hloop v] at h; exact Bool.noConfusion h

private def qFree3B (n : ℕ) (adjB : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun x =>
    !(adjB x x) &&
    (List.finRange n).all fun y =>
      !(adjB x y && adjB y x) &&
      (List.finRange n).all fun z =>
        !(adjB x y && adjB y z && adjB z x)

private def isMaxExt3B (n : ℕ) (gB hB : Fin n → Fin n → Bool) : Bool :=
  ((List.finRange n).all fun u => (List.finRange n).all fun v => !(gB u v) || hB u v) &&
  qFree3B n hB &&
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      (u == v) || hB u v || hB v u ||
        (((List.finRange n).any fun w => hB v w && hB w u) &&
         ((List.finRange n).any fun w => hB u w && hB w v))

private lemma qFree_three_of_bool {n : ℕ} {adjB : Fin n → Fin n → Bool}
    {hloop : ∀ v : Fin n, adjB v v = false} (hb : qFree3B n adjB = true) :
    QFree (mkFinDigraph n adjB hloop) 3 := by
  rw [qFree_three_iff]
  simp only [qFree3B, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff] at hb
  refine ⟨fun u v huv hvu => ?_, fun x y z hxy hyz hzx => ?_⟩
  · exact ((hb u).2 v).1 (by simp [mkFinDigraph] at huv hvu; simp [huv, hvu])
  · exact ((hb x).2 y).2 z (by simp [mkFinDigraph] at hxy hyz hzx; simp [hxy, hyz, hzx])

private lemma isMaximalExt3_of_bool {n : ℕ} {gB hB : Fin n → Fin n → Bool}
    {hgloop : ∀ v : Fin n, gB v v = false} {hhloop : ∀ v : Fin n, hB v v = false}
    (hb : isMaxExt3B n gB hB = true) :
    IsMaximalExtQ (mkFinDigraph n gB hgloop) (mkFinDigraph n hB hhloop) 3 := by
  rw [isMaximalExt3_iff]
  simp only [isMaxExt3B, Bool.and_eq_true] at hb
  obtain ⟨⟨hsubB, hqB⟩, hblockB⟩ := hb
  refine ⟨fun u v huv => ?_, qFree_three_of_bool hqB, fun u v huv hnuv hnvu => ?_⟩
  · have h := (List.all_eq_true.mp (List.all_eq_true.mp hsubB u (List.mem_finRange _))
      v (List.mem_finRange _))
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    exact h.resolve_left (by
      have hg : gB u v = true := huv
      simp [hg])
  · have h := (List.all_eq_true.mp (List.all_eq_true.mp hblockB u (List.mem_finRange _))
      v (List.mem_finRange _))
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.any_eq_true,
      List.mem_finRange, true_and] at h
    rcases h with ((rfl | h1) | h2) | ⟨⟨w₁, h1, h2⟩, ⟨w₂, h3, h4⟩⟩
    · exact (huv rfl).elim
    · exact (hnuv h1).elim
    · exact (hnvu h2).elim
    · exact ⟨⟨w₁, h1, h2⟩, ⟨w₂, h3, h4⟩⟩

private lemma totalExpansion_mkFinDigraph {n : ℕ} {gB hB : Fin n → Fin n → Bool}
    {hgloop : ∀ v : Fin n, gB v v = false} {hhloop : ∀ v : Fin n, hB v v = false} :
    totalExpansion (mkFinDigraph n gB hgloop) (closedOutPt (mkFinDigraph n hB hhloop)) =
      totalExpB n gB (closedOutPtB n hB) ∧
    totalExpansion (mkFinDigraph n gB hgloop)
        (galoisResidualSet (mkFinDigraph n gB hgloop) (mkFinDigraph n hB hhloop)) =
      totalExpB n gB (galoisResB n gB hB) := by
  let G := mkFinDigraph n gB hgloop
  let H := mkFinDigraph n hB hhloop
  constructor
  · rw [totalExpB_eq_totalExpansion G gB (fun _ _ => Iff.rfl) (closedOutPtB n hB)]
    congr 1; funext v
    exact closedOutPt_eq_filter_bool H hB (fun _ _ => Iff.rfl) v
  · rw [totalExpB_eq_totalExpansion G gB (fun _ _ => Iff.rfl) (galoisResB n gB hB)]
    congr 1; funext v
    exact galoisResidualSet_eq_filter_bool G H gB hB (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) v

/-! ### Witness 1 (Order `4`, Unrestricted): `G_4 = {0→1, 1→2}`, `H_4 = C_4` -/

private def g4B (u v : Fin 4) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)

private def h4B (u v : Fin 4) : Bool :=
  (u.val + 1) % 4 == v.val

/-- Order-`4` unrestricted witness digraph `G_4 = {0→1, 1→2}` on `Fin 4` (vertex `3` isolated). -/
def G4 : Digraph (Fin 4) := mkFinDigraph 4 g4B (by decide)

/-- Order-`4` maximal `Ext_3` extension `H_4 = C_4 = {0→1, 1→2, 2→3, 3→0}` on `Fin 4`. -/
def H4 : Digraph (Fin 4) := mkFinDigraph 4 h4B (by decide)

/-- **Order-`4` Unrestricted Maximal-Extension Counterexample:**
`G_4 = {0→1, 1→2}` and `H_4 = C_4` satisfy `QFree G_4 3`, `¬ IsWeaklyConnected G_4`,
`H_4 ∈ Ext_3^{\max}(G_4)`, and `Φ_1(H_4) = 2 < 3 = Φ_1(G_4 \ H_4)`. -/
theorem order4_maximalExt3_counterexample :
    QFree G4 3 ∧ ¬ IsWeaklyConnected G4 ∧ IsMaximalExtQ G4 H4 3 ∧
      totalExpansion G4 (closedOutPt H4) = 2 ∧
      totalExpansion G4 (galoisResidualSet G4 H4) = 3 ∧
      totalExpansion G4 (closedOutPt H4) < totalExpansion G4 (galoisResidualSet G4 H4) := by
  have hq : QFree G4 3 := qFree_three_of_bool (by decide)
  have hmax : IsMaximalExtQ G4 H4 3 := isMaximalExt3_of_bool (by decide)
  have ⟨hH, hR⟩ := totalExpansion_mkFinDigraph (gB := g4B) (hB := h4B)
    (hgloop := by decide) (hhloop := by decide)
  have hH2 : totalExpansion G4 (closedOutPt H4) = 2 := hH.trans (by decide)
  have hR3 : totalExpansion G4 (galoisResidualSet G4 H4) = 3 := hR.trans (by decide)
  have hnotWeak : ¬ IsWeaklyConnected G4 := by
    intro hw
    have hreach := hw 0 3
    have hinv : ∀ u v : Fin 4,
        Relation.ReflTransGen (fun x y => G4.adj x y ∨ G4.adj y x) u v →
        u ≠ 3 → v ≠ 3 := by
      intro u v hr
      induction hr with
      | refl => exact id
      | @tail b c _ hstep ih =>
        intro hu h3
        subst h3
        have hb3 : b ≠ 3 := ih hu
        have : ¬ (G4.adj b 3 ∨ G4.adj 3 b) := by
          fin_cases b <;> simp [G4, mkFinDigraph, g4B]
        exact this hstep
    exact hinv 0 3 hreach (by decide) rfl
  exact ⟨hq, hnotWeak, hmax, hH2, hR3, by omega⟩

/-! ### Witness 2 (Order `5`, Weakly Connected, Non-Strong): `(G_5, H_5)` -/

private def g5B (u v : Fin 5) : Bool :=
  (u.val == 0 && v.val == 3) || (u.val == 0 && v.val == 4) ||
  (u.val == 1 && v.val == 0) || (u.val == 1 && v.val == 4) ||
  (u.val == 2 && v.val == 4) || (u.val == 3 && v.val == 4)

private def h5B (u v : Fin 5) : Bool :=
  g5B u v || (u.val == 2 && v.val == 1) || (u.val == 3 && v.val == 2)

/-- Order-`5` weakly connected non-strong witness `G_5` (`{(0,3),(0,4),(1,0),(1,4),(2,4),(3,4)}`). -/
def G5 : Digraph (Fin 5) := mkFinDigraph 5 g5B (by decide)

/-- Order-`5` maximal `Ext_3` extension `H_5 = G_5 ∪ {(2,1),(3,2)}`. -/
def H5 : Digraph (Fin 5) := mkFinDigraph 5 h5B (by decide)

/-- **Order-`5` Weakly Connected Maximal-Extension Counterexample:**
`G_5` is weakly connected and non-strong (`4` is a sink), `QFree G_5 3`, `H_5 ∈ Ext_3^{\max}(G_5)`,
and `Φ_1(H_5) = 2 < 3 = Φ_1(G_5 \ H_5)`. -/
theorem order5_weaklyConnected_maximalExt3_counterexample :
    QFree G5 3 ∧ IsWeaklyConnected G5 ∧ ¬ G5.IsStronglyConnected ∧ IsMaximalExtQ G5 H5 3 ∧
      totalExpansion G5 (closedOutPt H5) = 2 ∧
      totalExpansion G5 (galoisResidualSet G5 H5) = 3 ∧
      totalExpansion G5 (closedOutPt H5) < totalExpansion G5 (galoisResidualSet G5 H5) := by
  have hq : QFree G5 3 := qFree_three_of_bool (by decide)
  have hmax : IsMaximalExtQ G5 H5 3 := isMaximalExt3_of_bool (by decide)
  have ⟨hH, hR⟩ := totalExpansion_mkFinDigraph (gB := g5B) (hB := h5B)
    (hgloop := by decide) (hhloop := by decide)
  have hH2 : totalExpansion G5 (closedOutPt H5) = 2 := hH.trans (by decide)
  have hR3 : totalExpansion G5 (galoisResidualSet G5 H5) = 3 := hR.trans (by decide)
  have hweak : IsWeaklyConnected G5 := by
    have hto4 : ∀ u : Fin 5,
        Relation.ReflTransGen (fun x y => G5.adj x y ∨ G5.adj y x) u 4 := by
      intro u
      fin_cases u
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.single (Or.inl rfl)
      · exact Relation.ReflTransGen.refl
    have hfrom4 : ∀ v : Fin 5,
        Relation.ReflTransGen (fun x y => G5.adj x y ∨ G5.adj y x) 4 v := by
      intro v
      fin_cases v
      · exact Relation.ReflTransGen.single (Or.inr rfl)
      · exact Relation.ReflTransGen.single (Or.inr rfl)
      · exact Relation.ReflTransGen.single (Or.inr rfl)
      · exact Relation.ReflTransGen.single (Or.inr rfl)
      · exact Relation.ReflTransGen.refl
    intro u v
    exact (hto4 u).trans (hfrom4 v)
  have hnotSC : ¬ G5.IsStronglyConnected := by
    intro hsc
    rcases Relation.ReflTransGen.cases_head (hsc 4 0) with h40eq | ⟨b, hab, _⟩
    · exact (by decide : (4 : Fin 5) ≠ 0) h40eq
    · have hno : ∀ b : Fin 5, ¬ G5.adj 4 b := by
        intro b; fin_cases b <;> simp [G5, mkFinDigraph, g5B]
      exact hno b hab
  exact ⟨hq, hweak, hnotSC, hmax, hH2, hR3, by omega⟩

/-! ### Witness 3 (Order `6`, Strongly Connected, Maximal & Global `Φ_1`-Minimizer): `(G_6, H_6)` -/

private def g6B (u v : Fin 6) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 5) ||
  (u.val == 2 && v.val == 0) || (u.val == 2 && v.val == 3) ||
  (u.val == 3 && v.val == 1) || (u.val == 4 && v.val == 2) ||
  (u.val == 5 && v.val == 2) || (u.val == 5 && v.val == 4)

private def h6B (u v : Fin 6) : Bool :=
  g6B u v || (u.val == 0 && v.val == 3) || (u.val == 4 && v.val == 0) || (u.val == 4 && v.val == 3)

/-- Order-`6` strongly connected witness `G_6` (`8` arcs). -/
def G6 : Digraph (Fin 6) := mkFinDigraph 6 g6B (by decide)

/-- Order-`6` maximal and global `Φ_1`-minimizing extension `H_6 = G_6 ∪ {(0,3),(4,0),(4,3)}`. -/
def H6 : Digraph (Fin 6) := mkFinDigraph 6 h6B (by decide)

/-- Parametrization of all candidate extensions in `Ext_3(G_6)`:
all `3` pairs `{0,5},{1,2},{3,5}` are doubly blocked by `G_6`; pairs `{0,4},{1,4},{3,4}` each have
one reverse `2`-path in `G_6` leaving `1` binary choice; pair `{0,3}` has `3` choices (`0`: absent,
`1`: `0→3`, `2`: `3→0`), giving `24` total candidates covering all `15` extensions in `Ext_3(G_6)`. -/
private def g6CandB (c03 : Fin 3) (b04 b14 b34 : Bool) (u v : Fin 6) : Bool :=
  g6B u v ||
  (c03.val == 1 && u.val == 0 && v.val == 3) ||
  (c03.val == 2 && u.val == 3 && v.val == 0) ||
  (b04 && u.val == 4 && v.val == 0) ||
  (b14 && u.val == 1 && v.val == 4) ||
  (b34 && u.val == 4 && v.val == 3)

private lemma g6_all_candidates_ge_eight_b :
    (List.finRange 3).all (fun c03 =>
      [false, true].all fun b04 =>
        [false, true].all fun b14 =>
          [false, true].all fun b34 =>
            let h := g6CandB c03 b04 b14 b34
            !(qFree3B 6 h) || decide (8 ≤ totalExpB 6 g6B (closedOutPtB 6 h))) = true := by
  decide

/-- **Order-`6` Strongly Connected Maximal & Global `Φ_1`-Minimizer Counterexample:**
`G_6` is strongly connected and `QFree(3)`, `H_6` is both inclusion-maximal in `Ext_3(G_6)` and a
global `Φ_1`-minimizer over all extensions in `Ext_3(G_6)`, yet `Φ_1(H_6) = 8 < 9 = Φ_1(G_6 \ H_6)`. -/
theorem order6_stronglyConnected_globalMin_counterexample :
    QFree G6 3 ∧ G6.IsStronglyConnected ∧ IsMaximalExtQ G6 H6 3 ∧
      IsGlobalPhi1Minimizer G6 H6 3 ∧
      totalExpansion G6 (closedOutPt H6) = 8 ∧
      totalExpansion G6 (galoisResidualSet G6 H6) = 9 ∧
      totalExpansion G6 (closedOutPt H6) < totalExpansion G6 (galoisResidualSet G6 H6) := by
  have hq : QFree G6 3 := qFree_three_of_bool (by decide)
  have hmax : IsMaximalExtQ G6 H6 3 := isMaximalExt3_of_bool (by decide)
  have ⟨hH, hR⟩ := totalExpansion_mkFinDigraph (gB := g6B) (hB := h6B)
    (hgloop := by decide) (hhloop := by decide)
  have hH8 : totalExpansion G6 (closedOutPt H6) = 8 := hH.trans (by decide)
  have hR9 : totalExpansion G6 (galoisResidualSet G6 H6) = 9 := hR.trans (by decide)
  -- Strong connectivity of `G_6` via the directed Hamiltonian/closed walk `0→1→5→4→2→3→1→5→2→0`
  have hsc : G6.IsStronglyConnected := by
    have h01 : G6.adj 0 1 := rfl
    have h15 : G6.adj 1 5 := rfl
    have h54 : G6.adj 5 4 := rfl
    have h42 : G6.adj 4 2 := rfl
    have h23 : G6.adj 2 3 := rfl
    have h31 : G6.adj 3 1 := rfl
    have h20 : G6.adj 2 0 := rfl
    have h52 : G6.adj 5 2 := rfl
    have hto0 : ∀ u : Fin 6, G6.Reaches u 0 := by
      intro u
      fin_cases u
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head h15 (Relation.ReflTransGen.head h52
          (Relation.ReflTransGen.single h20))
      · exact Relation.ReflTransGen.single h20
      · exact Relation.ReflTransGen.head h31 (Relation.ReflTransGen.head h15
          (Relation.ReflTransGen.head h52 (Relation.ReflTransGen.single h20)))
      · exact Relation.ReflTransGen.head h42 (Relation.ReflTransGen.single h20)
      · exact Relation.ReflTransGen.head h52 (Relation.ReflTransGen.single h20)
    have hfrom0 : ∀ v : Fin 6, G6.Reaches 0 v := by
      intro v
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01
      · exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.head h15
          (Relation.ReflTransGen.single h52))
      · exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.head h15
          (Relation.ReflTransGen.head h52 (Relation.ReflTransGen.single h23)))
      · exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.head h15
          (Relation.ReflTransGen.single h54))
      · exact Relation.ReflTransGen.head h01 (Relation.ReflTransGen.single h15)
    intro u v
    exact (hto0 u).trans (hfrom0 v)
  -- Global `Φ_1`-minimality over ALL `H' ∈ Ext_3(G_6)`
  have hmin : IsGlobalPhi1Minimizer G6 H6 3 := by
    refine ⟨hmax.1, hmax.2.1, fun H' hG6H' hH'q => ?_⟩
    rw [hH8]
    have ⟨hH'or, hH'no3⟩ := (qFree_three_iff H').mp hH'q
    have ha01 : H'.adj 0 1 := hG6H' 0 1 rfl
    have ha15 : H'.adj 1 5 := hG6H' 1 5 rfl
    have ha20 : H'.adj 2 0 := hG6H' 2 0 rfl
    have ha23 : H'.adj 2 3 := hG6H' 2 3 rfl
    have ha31 : H'.adj 3 1 := hG6H' 3 1 rfl
    have ha42 : H'.adj 4 2 := hG6H' 4 2 rfl
    have ha52 : H'.adj 5 2 := hG6H' 5 2 rfl
    have ha54 : H'.adj 5 4 := hG6H' 5 4 rfl
    -- Every forbidden pair in `G_6` is ruled out by `hH'or` or `hH'no3`
    have hn05 : ¬ H'.adj 0 5 := fun h => hH'no3 0 5 2 h ha52 ha20
    have hn50 : ¬ H'.adj 5 0 := fun h => hH'no3 5 0 1 h ha01 ha15
    have hn12 : ¬ H'.adj 1 2 := fun h => hH'no3 1 2 0 h ha20 ha01
    have hn21 : ¬ H'.adj 2 1 := fun h => hH'no3 2 1 5 h ha15 ha52
    have hn35 : ¬ H'.adj 3 5 := fun h => hH'no3 3 5 2 h ha52 ha23
    have hn53 : ¬ H'.adj 5 3 := fun h => hH'no3 5 3 1 h ha31 ha15
    have hn04 : ¬ H'.adj 0 4 := fun h => hH'no3 0 4 2 h ha42 ha20
    have hn41 : ¬ H'.adj 4 1 := fun h => hH'no3 4 1 5 h ha15 ha54
    have hn34 : ¬ H'.adj 3 4 := fun h => hH'no3 3 4 2 h ha42 ha23
    let c03 : Fin 3 := if H'.adj 0 3 then 1 else if H'.adj 3 0 then 2 else 0
    let b04 : Bool := decide (H'.adj 4 0)
    let b14 : Bool := decide (H'.adj 1 4)
    let b34 : Bool := decide (H'.adj 4 3)
    have hH'_iff : ∀ u v : Fin 6, H'.adj u v ↔ g6CandB c03 b04 b14 b34 u v = true := by
      intro u v
      fin_cases u <;> fin_cases v
      all_goals
        simp only [g6CandB, g6B, c03, b04, b14, b34]
      all_goals
        try (exact ⟨fun h => (H'.loopless _ h).elim, by simp⟩)
      all_goals
        try (exact ⟨fun _ => by simp, fun _ => by assumption⟩)
      all_goals
        try (exact ⟨fun h => (hH'or _ _ (by assumption) h).elim, by simp⟩)
      all_goals
        try (exact ⟨fun h => (by assumption : ¬ H'.adj _ _) h |>.elim, by simp⟩)
      -- Remaining 5 cases: `(0,3), (3,0), (1,4), (4,0), (4,3)`
      · by_cases h03 : H'.adj 0 3 <;> by_cases h30 : H'.adj 3 0 <;> simp [h03, h30]
      · by_cases h14 : H'.adj 1 4 <;> simp [h14]
      · by_cases h03 : H'.adj 0 3
        · exact ⟨fun h30 => (hH'or 0 3 h03 h30).elim, by simp [h03]⟩
        · by_cases h30 : H'.adj 3 0 <;> simp [h03, h30]
      · by_cases h40 : H'.adj 4 0 <;> simp [h40]
      · by_cases h43 : H'.adj 4 3 <;> simp [h43]
    have hq_cand : qFree3B 6 (g6CandB c03 b04 b14 b34) = true := by
      simp only [qFree3B, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff]
      intro x
      refine ⟨fun h => H'.loopless x ((hH'_iff x x).mpr h), fun y => ⟨?_, fun z => ?_⟩⟩
      · intro h
        simp only [Bool.and_eq_true] at h
        exact hH'or x y ((hH'_iff x y).mpr h.1) ((hH'_iff y x).mpr h.2)
      · intro h
        simp only [Bool.and_eq_true] at h
        exact hH'no3 x y z ((hH'_iff x y).mpr h.1.1) ((hH'_iff y z).mpr h.1.2)
          ((hH'_iff z x).mpr h.2)
    have hge8 : 8 ≤ totalExpB 6 g6B (closedOutPtB 6 (g6CandB c03 b04 b14 b34)) := by
      have h1 := List.all_eq_true.mp g6_all_candidates_ge_eight_b c03 (List.mem_finRange _)
      have h2 := List.all_eq_true.mp h1 b04 (by cases b04 <;> simp)
      have h3 := List.all_eq_true.mp h2 b14 (by cases b14 <;> simp)
      have h4 := List.all_eq_true.mp h3 b34 (by cases b34 <;> simp)
      simp only [hq_cand, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h4
      exact h4
    have hEq : totalExpansion G6 (closedOutPt H') =
        totalExpB 6 g6B (closedOutPtB 6 (g6CandB c03 b04 b14 b34)) := by
      rw [totalExpB_eq_totalExpansion G6 g6B (fun _ _ => Iff.rfl)]
      congr 1; funext v
      exact closedOutPt_eq_filter_bool H' (g6CandB c03 b04 b14 b34) hH'_iff v
    rw [hEq]
    exact hge8
  exact ⟨hq, hsc, hmax, hmin, hH8, hR9, by omega⟩

/-! ### Witness 4 (Order `7`): Absorbing-Set Correction on `C_7 + (0 → 5)` & `q_2` Non-Monotonicity -/

private def c7B (u v : Fin 7) : Bool :=
  (u.val + 1) % 7 == v.val

private def c7Plus05B (u v : Fin 7) : Bool :=
  c7B u v || (u.val == 0 && v.val == 5)

/-- The directed `7`-cycle `C_7` on `Fin 7`. -/
def C7 : Digraph (Fin 7) := mkFinDigraph 7 c7B (by decide)

/-- The oriented chorded `7`-cycle `C_7 + (0 → 5)` on `Fin 7`. -/
def C7Plus05 : Digraph (Fin 7) := mkFinDigraph 7 c7Plus05B (by decide)

/-- **Order-`7` Absorbing-Set Correction & `q_2` Non-Monotonicity (`C_7 + 05`):**
On `C_7 + (0 → 5)`:
1. `C_7 + (0 → 5)` is an oriented superdigraph of `C_7`;
2. `{2, 5}` **is** a valid `2`-absorbing quasi-kernel (`C7Plus05.IsQuasiKernel {2, 5}`);
3. `{0, 3}` is **NOT** a quasi-kernel (`4` cannot reach `{0, 3}` in `≤ 2` steps);
4. `C7Plus05.q2 = 2`, while `(galoisResidualExpand C7 C7Plus05).q2 = 3`, proving strict
   increase of `q_2` under the Galois-residual map `H ↦ (C_7 \ H)^+`. -/
theorem c7Plus05_absorbing_set_correction :
    IsOriented C7Plus05 ∧ Subdigraph C7 C7Plus05 ∧
      C7Plus05.IsQuasiKernel ({2, 5} : Finset (Fin 7)) ∧
      ¬ C7Plus05.IsQuasiKernel ({0, 3} : Finset (Fin 7)) ∧
      C7Plus05.q2 = 2 ∧
      (galoisResidualExpand C7 C7Plus05).q2 = 3 := by
  have hor : IsOriented C7Plus05 := by
    intro u v huv hvu
    have hb : ((List.finRange 7).all fun x =>
        (List.finRange 7).all fun y => !(c7Plus05B x y && c7Plus05B y x)) = true := by decide
    have h := List.all_eq_true.mp (List.all_eq_true.mp hb u (List.mem_finRange _))
      v (List.mem_finRange _)
    simp only [Bool.not_eq_true', Bool.eq_false_iff] at h
    exact h (by simp [C7Plus05, mkFinDigraph] at huv hvu; simp [huv, hvu])
  have hsub : Subdigraph C7 C7Plus05 := fun u v huv => by
    change c7B u v = true at huv
    simp only [C7Plus05, mkFinDigraph, c7Plus05B, Bool.or_eq_true]
    exact Or.inl huv
  -- 1. `{2, 5}` IS a quasi-kernel of `C_7 + (0 → 5)`
  have hqk25 : C7Plus05.IsQuasiKernel ({2, 5} : Finset (Fin 7)) := by
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact fun h => Bool.noConfusion h
    · rw [Finset.eq_univ_iff_forall]
      intro v
      rw [C7Plus05.mem_closedIn]
      fin_cases v
      · -- `0 → 5`
        exact Or.inl (C7Plus05.mem_closedIn.mpr (Or.inr ⟨5, by simp, rfl⟩))
      · -- `1 → 2`
        exact Or.inl (C7Plus05.mem_closedIn.mpr (Or.inr ⟨2, by simp, rfl⟩))
      · -- `2 ∈ {2, 5}`
        exact Or.inl (C7Plus05.mem_closedIn.mpr (Or.inl (by simp)))
      · -- `3 → 4 → 5`
        exact Or.inr ⟨4, C7Plus05.mem_closedIn.mpr (Or.inr ⟨5, by simp, rfl⟩), rfl⟩
      · -- `4 → 5`
        exact Or.inl (C7Plus05.mem_closedIn.mpr (Or.inr ⟨5, by simp, rfl⟩))
      · -- `5 ∈ {2, 5}`
        exact Or.inl (C7Plus05.mem_closedIn.mpr (Or.inl (by simp)))
      · -- `6 → 0 → 5`
        exact Or.inr ⟨0, C7Plus05.mem_closedIn.mpr (Or.inr ⟨5, by simp, rfl⟩), rfl⟩
  -- 2. `{0, 3}` is NOT a quasi-kernel (`4` misses `{0, 3}` in `≤ 2` steps)
  have hnot03 : ¬ C7Plus05.IsQuasiKernel ({0, 3} : Finset (Fin 7)) := by
    intro hqk
    have h4 : (4 : Fin 7) ∈ C7Plus05.closedIn (C7Plus05.closedIn ({0, 3} : Finset (Fin 7))) := by
      rw [hqk.2]; exact Finset.mem_univ _
    rcases C7Plus05.mem_closedIn.mp h4 with h1 | ⟨w, hw, h4w⟩
    · rcases C7Plus05.mem_closedIn.mp h1 with h0 | ⟨x, hx, h4x⟩
      · simp at h0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Bool.noConfusion h4x
    · have hw5 : w = 5 := by
        fin_cases w <;> first | rfl | exact Bool.noConfusion h4w
      subst hw5
      rcases C7Plus05.mem_closedIn.mp hw with h0 | ⟨x, hx, h5x⟩
      · simp at h0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Bool.noConfusion h5x
  -- 3. `C7Plus05.q2 = 2` (upper bound from `{2, 5}`; no singleton is a QK)
  have hq2_H : C7Plus05.q2 = 2 := by
    have hle : C7Plus05.q2 ≤ 2 :=
      (C7Plus05.q2_le_of_isQuasiKernel hqk25).trans
        (le_trans (Finset.card_insert_le _ _) (by simp))
    obtain ⟨Q, hQ_qk, hQ_card⟩ := C7Plus05.exists_isQuasiKernel_card_eq_q2
    have hge : 2 ≤ Q.card := by
      by_contra hlt
      push Not at hlt
      have hne : Q.Nonempty := C7Plus05.nonempty_of_isQuasiKernel hQ_qk
      have hc1 : Q.card = 1 := by
        have hpos : 0 < Q.card := Finset.card_pos.mpr hne
        omega
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hc1
      have hnot_king : ∀ k : Fin 7, ∃ v : Fin 7,
          v ≠ k ∧ ¬ C7Plus05.adj v k ∧ ∀ w : Fin 7, C7Plus05.adj v w → ¬ C7Plus05.adj w k := by
        have hb : ((List.finRange 7).all fun k =>
            (List.finRange 7).any fun v =>
              (v != k) && !(c7Plus05B v k) &&
              (List.finRange 7).all fun w => !(c7Plus05B v w && c7Plus05B w k)) = true := by decide
        intro k
        obtain ⟨v, _, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb k (List.mem_finRange _))
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.all_eq_true,
          List.mem_finRange, true_implies, Bool.eq_false_iff] at hv
        refine ⟨v, hv.1.1, hv.1.2, fun w hvw hwk =>
          hv.2 w (by simp [C7Plus05, mkFinDigraph] at hvw hwk; simp [hvw, hwk])⟩
      obtain ⟨v, hvk, hnv, hnw⟩ := hnot_king k
      have hv_in : v ∈ C7Plus05.closedIn (C7Plus05.closedIn {k}) := by
        rw [hQ_qk.2]; exact Finset.mem_univ _
      rcases C7Plus05.mem_closedIn.mp hv_in with h1 | ⟨w, hw, hvw⟩
      · rcases C7Plus05.mem_closedIn.mp h1 with h0 | ⟨x, hx, hvx⟩
        · exact hvk (Finset.mem_singleton.mp h0)
        · exact hnv ((Finset.mem_singleton.mp hx) ▸ hvx)
      · rcases C7Plus05.mem_closedIn.mp hw with h0 | ⟨x, hx, hwx⟩
        · exact hnv ((Finset.mem_singleton.mp h0) ▸ hvw)
        · exact hnw w hvw ((Finset.mem_singleton.mp hx) ▸ hwx)
    omega
  -- 4. `galoisResidualExpand C7 C7Plus05 = C7`, and `C7.q2 = 3`!
  have hRp_eq : galoisResidualExpand C7 C7Plus05 = C7 := by
    have hR_sing : ∀ v : Fin 7, galoisResidualSet C7 C7Plus05 v = {v} := by
      have hb : ((List.finRange 7).all fun v =>
          (List.finRange 7).all fun x => galoisResB 7 c7B c7Plus05B v x == (x == v)) = true := by
        decide
      intro v
      rw [galoisResidualSet_eq_filter_bool C7 C7Plus05 c7B c7Plus05B
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) v]
      ext x
      have hx := List.all_eq_true.mp (List.all_eq_true.mp hb v (List.mem_finRange _))
        x (List.mem_finRange _)
      simp only [beq_iff_eq] at hx
      simp [hx]
    apply Digraph.ext
    intro u v
    simp only [galoisResidualExpand, expandK, expandKSet, reachBall_one_eq_closedOut, hR_sing,
      mem_closedOut, Finset.mem_singleton]
    constructor
    · rintro ⟨huv, rfl | ⟨x, rfl, huv'⟩⟩
      · exact (huv rfl).elim
      · exact huv'
    · intro huv
      exact ⟨fun h => C7.loopless u (h ▸ huv), Or.inr ⟨u, rfl, huv⟩⟩
  have hq2_Rp : (galoisResidualExpand C7 C7Plus05).q2 = 3 := by
    rw [hRp_eq]
    have hqk024 : C7.IsQuasiKernel ({0, 2, 4} : Finset (Fin 7)) := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          exact fun h => Bool.noConfusion h
      · rw [Finset.eq_univ_iff_forall]
        intro v
        rw [C7.mem_closedIn]
        fin_cases v
        · exact Or.inl (C7.mem_closedIn.mpr (Or.inl (by simp)))
        · exact Or.inl (C7.mem_closedIn.mpr (Or.inr ⟨2, by simp, rfl⟩))
        · exact Or.inl (C7.mem_closedIn.mpr (Or.inl (by simp)))
        · exact Or.inl (C7.mem_closedIn.mpr (Or.inr ⟨4, by simp, rfl⟩))
        · exact Or.inl (C7.mem_closedIn.mpr (Or.inl (by simp)))
        · exact Or.inr ⟨6, C7.mem_closedIn.mpr (Or.inr ⟨0, by simp, rfl⟩), rfl⟩
        · exact Or.inl (C7.mem_closedIn.mpr (Or.inr ⟨0, by simp, rfl⟩))
    have hle : C7.q2 ≤ 3 :=
      (C7.q2_le_of_isQuasiKernel hqk024).trans
        (le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1))
    obtain ⟨Q, hQ_qk, hQ_card⟩ := C7.exists_isQuasiKernel_card_eq_q2
    -- Every `x : Fin 7` absorbs at most 3 vertices in `≤ 2` steps in `C_7`, so `7 ≤ 3 * Q.card`.
    have hcov_card : ∀ x : Fin 7, (C7.closedIn (C7.closedIn {x})).card ≤ 3 := by
      intro x
      have hsub3 : C7.closedIn (C7.closedIn {x}) ⊆
          {x, ⟨(x.val + 6) % 7, by omega⟩, ⟨(x.val + 5) % 7, by omega⟩} := by
        intro v hv
        rcases C7.mem_closedIn.mp hv with h1 | ⟨w, hw, hvw⟩
        · rcases C7.mem_closedIn.mp h1 with h0 | ⟨y, hy, hvy⟩
          · rw [Finset.mem_singleton.mp h0]; simp
          · rw [Finset.mem_singleton.mp hy] at hvy
            have h1' : (v.val + 1) % 7 = x.val := beq_iff_eq.mp hvy
            have hveq : v = ⟨(x.val + 6) % 7, by omega⟩ := Fin.ext (by change v.val = (x.val + 6) % 7; omega)
            rw [hveq]; simp
        · rcases C7.mem_closedIn.mp hw with h0 | ⟨y, hy, hwy⟩
          · rw [Finset.mem_singleton.mp h0] at hvw
            have h1' : (v.val + 1) % 7 = x.val := beq_iff_eq.mp hvw
            have hveq : v = ⟨(x.val + 6) % 7, by omega⟩ := Fin.ext (by change v.val = (x.val + 6) % 7; omega)
            rw [hveq]; simp
          · rw [Finset.mem_singleton.mp hy] at hwy
            have h1' : (v.val + 1) % 7 = w.val := beq_iff_eq.mp hvw
            have h2' : (w.val + 1) % 7 = x.val := beq_iff_eq.mp hwy
            have hveq : v = ⟨(x.val + 5) % 7, by omega⟩ := Fin.ext (by change v.val = (x.val + 5) % 7; omega)
            rw [hveq]; simp
      calc (C7.closedIn (C7.closedIn {x})).card
          ≤ ({x, ⟨(x.val + 6) % 7, by omega⟩, ⟨(x.val + 5) % 7, by omega⟩} : Finset (Fin 7)).card :=
            Finset.card_le_card hsub3
        _ ≤ 3 := by
            calc _ ≤ ({⟨(x.val + 6) % 7, by omega⟩, ⟨(x.val + 5) % 7, by omega⟩} : Finset (Fin 7)).card + 1 :=
                  Finset.card_insert_le _ _
              _ ≤ (({⟨(x.val + 5) % 7, by omega⟩} : Finset (Fin 7)).card + 1) + 1 :=
                  Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp
    have hbiu : C7.closedIn (C7.closedIn Q) ⊆ Q.biUnion fun x => C7.closedIn (C7.closedIn {x}) := by
      intro v hv
      rcases C7.mem_closedIn.mp hv with h1 | ⟨w, hw, hvw⟩
      · rcases C7.mem_closedIn.mp h1 with h0 | ⟨x, hx, hvx⟩
        · exact Finset.mem_biUnion.mpr ⟨v, h0, C7.mem_closedIn.mpr
            (Or.inl (C7.mem_closedIn.mpr (Or.inl (Finset.mem_singleton_self v))))⟩
        · exact Finset.mem_biUnion.mpr ⟨x, hx, C7.mem_closedIn.mpr
            (Or.inl (C7.mem_closedIn.mpr (Or.inr ⟨x, Finset.mem_singleton_self x, hvx⟩)))⟩
      · rcases C7.mem_closedIn.mp hw with h0 | ⟨x, hx, hwx⟩
        · exact Finset.mem_biUnion.mpr ⟨w, h0, C7.mem_closedIn.mpr
            (Or.inl (C7.mem_closedIn.mpr (Or.inr ⟨w, Finset.mem_singleton_self w, hvw⟩)))⟩
        · exact Finset.mem_biUnion.mpr ⟨x, hx, C7.mem_closedIn.mpr
            (Or.inr ⟨w, C7.mem_closedIn.mpr (Or.inr ⟨x, Finset.mem_singleton_self x, hwx⟩), hvw⟩)⟩
    have h7 : 7 ≤ 3 * Q.card := by
      calc 7 = (Finset.univ : Finset (Fin 7)).card := by simp
        _ = (C7.closedIn (C7.closedIn Q)).card := by rw [hQ_qk.2]
        _ ≤ (Q.biUnion fun x => C7.closedIn (C7.closedIn {x})).card := Finset.card_le_card hbiu
        _ ≤ ∑ x ∈ Q, (C7.closedIn (C7.closedIn {x})).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Q, 3 := Finset.sum_le_sum fun x _ => hcov_card x
        _ = 3 * Q.card := by simp [mul_comm]
    omega
  exact ⟨hor, hsub, hqk25, hnot03, hq2_H, hq2_Rp⟩

end FiniteWitnesses

/-- Target pillar readiness sentinel for `DATG.Targets.SNC`. -/
theorem snc_pillar_ready : True := trivial

end DATG.Targets.SNC
