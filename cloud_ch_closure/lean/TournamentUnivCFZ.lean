/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Tournament Universal Coupled CFZ: All-Order Closures, BCCT Bridge, `F_good/F_bad` Reduction,
Sharp Fisher Refutations, and Complete Blowup Equivalence & Obstruction Matrix

This completely standalone, pure-Mathlib module formalizes all six main theorems and exact
certificates from `W4-M1A-TOURN`:

1. **Theorem 1 (FLAGSHIP #1) — Unweighted `δ^+(T) ≤ 4` Single-Vertex `T1_only` Closure & ALL
   `n ≤ 10` Unweighted Tournaments:**
   - `TournamentUnivCFZ.minOutDeg_arcCount_lowerBound`: arc-counting lower bound
     `|X| + 1 ≤ 2 * |N^+(X) ∩ N^-(v₀)|` at any minimum-outdegree vertex `v₀`.
   - `TournamentUnivCFZ.minOutDeg_le_four_exists_t1_matching` and
     `TournamentUnivCFZ.minOutDeg_le_four_singleVertex_T1_univCFZ`: every finite unweighted
     tournament of arbitrary order `n` with `δ^+(T) ≤ 4` admits a single vertex `u` (`p = e_u`,
     pure Type-1 Hall matching) certifying full `UniversalCoupledCFZ T.rel 1`.
   - `TournamentUnivCFZ.all_unweighted_tournaments_card_le_ten_univCFZ`: unconditional closure of
     all finite unweighted tournaments of order `|V| ≤ 10`.

2. **Theorem 2 (FLAGSHIP #2) — All-Order Real-Weighted Sink-Arc Cycle & Locally Out-Sink /
   Locally Transitive Tournament Closure:**
   - `TournamentUnivCFZ.sinkArcCycle_weighted_univCFZ`: any global sink or directed cycle `C` in
     `D_sink(T) = {(u, v) ∈ E(T) : N^+(u) ∩ N^+(v) = ∅}` yields a weight-independent pure-Type-2
     `HallFlowCert` certifying full real-weighted `UniversalCoupledCFZ T.rel w` for all `w ≥ 0`.
   - `TournamentUnivCFZ.locallyTransitive_implies_locallyOutSink` and
     `TournamentUnivCFZ.locallyOutSink_and_locallyTransitive_weighted_univCFZ`: unconditional
     real-weighted closure of all locally out-sink and all locally transitive tournaments of every
     order `n`.

3. **Theorem 3 — All-Order Real-Weighted `T`-Transitively-Closed `m = 1` Closure & BCCT Identity:**
   - `TournamentUnivCFZ.tTransClosed_secondOut_subset_covKB`,
     `TournamentUnivCFZ.cfzRow_eq_univCFZRow_indicator`, and
     `TournamentUnivCFZ.tTransClosed_cfzRow_le_zero`: for any reflexive `B ⊆ T` with
     `B² ∩ T ⊆ B`, `(B²)°(u) \ B°(u) ⊆ K_B(u)` at every vertex `u`, so any `B`-SNC vertex gives
     `cfzRow T B w u ≤ 0`.
   - `TournamentUnivCFZ.pairEnergy_tournament_eq_sum_covK2`,
     `TournamentUnivCFZ.pairEnergy_transpose_tournament_eq_sum_covK1`, and
     `TournamentUnivCFZ.pairEnergy_leftResidual_le_sum_covK2`: exact identities
     `Φ_B(w, T) = ∑ v, w v * w(K₂(v))` and `Φ_{Bᵀ}(w, Tᵀ) = ∑ v, w v * w(K₁(v))`, plus the
     left-Galois residual upper bound `Φ_B(w, B \ T) ≤ ∑ v, w v * w(K₂(v))`.

4. **Theorem 4 — `F_good / F_bad` Girth-`≥ 5` Reduction, Regular-Tournament Product-Block AM-GM
   Super-Expansion, & Unweighted `T11_reg` 5-Cycle Closure:**
   - `TournamentUnivCFZ.fBad_girth_ge_five`: `F_bad` has no directed `C₃` or `C₄`, and
     `(N₁(F_bad) ∪ N₂(F_bad)) ∩ F_goodᵀ = ∅`.
   - `TournamentUnivCFZ.regular_tournament_fBad_degree_bounds` and
     `TournamentUnivCFZ.regular_tournament_productBlock_amgm`: on any `k`-regular tournament,
     `2 * |N₁(F_bad)| ≥ |F_bad| + |V^+(F_bad)|`, `2 * |N₂(F_bad)| ≥ |F_bad| + |V^-(F_bad)|`, and
     every complete block `A × B` satisfies `2 * |Y| ≥ |A| + |B|` and
     `(|A| + |B|) * |Y| ≥ 2 * |A × B|`.
   - `TournamentUnivCFZ.t11Reg_unweighted_uniform_eulerFactT2_univCFZ` and
     `TournamentUnivCFZ.t11Reg_unweighted_uniform_T1_and_T2_fail`: in-kernel certification of the
     uniform `p = 1/11` single 5-cycle `Euler-factT2` certificate on unweighted `T11_reg`, together
     with the exact `+1/11` failures of both `unif T1_only` and `unif T2_only`.

5. **Theorem 5 — Complete Exact Unweighted Fisher Refutations:**
   - `TournamentUnivCFZ.t3_and_t4SC_refute_fisherSrc`: in-kernel refutation of `q_src` on `T₃`
     (`+2`) and strongly connected `T₄` (`+1/3`).
   - `TournamentUnivCFZ.t9Obs_refutes_fisherSink`: in-kernel refutation of `q_sink` on the
     9-vertex unweighted tournament `T₉ = obs6[1⁵, T₄]` (`+1/9`).

6. **Theorem 6 — Complete Blowup Equivalence & Obstruction Matrix (`A[I_m]`, `A[T_m]`, `A[K_m]`):**
   - `TournamentUnivCFZ.indepBlowup_row_eq_and_preserves`: exact row identity and preservation of
     `IsOriented` and `IsAsymDomZ` under `A[I_m]`.
   - `TournamentUnivCFZ.transBlowup_liftZeroZ_row_eq`: exact row identity under `A[T_m]` with
     `liftZeroZ` for ALL reflexive relations `A` (including non-edges and digons).
   - `TournamentUnivCFZ.transBlowup_liftOneZ_exact_shift`: exact shift
     `row(i, r) = row_base(i) + (m_i - 1 - r)` under `A[T_m]` with `liftOneZ`, preservation of
     `min_row ≤ 0 ↔ min_base ≤ 0` at fiber sinks `r = m_i - 1`, and explicit obstructions on
     `C₄[T_{[2,1,1,1]}]` and `K₂[T_{[2,1]}]`.
   - `TournamentUnivCFZ.digonCliqueBlowup_asymDom_row_eq`,
     `TournamentUnivCFZ.digonCliqueBlowup_asymDom_unweighted_iff_realWeighted`, and
     `TournamentUnivCFZ.indepBlowup_oriented_and_asymDom_unweighted_iff_realWeighted`: exact
     unweighted `↔` real-weighted equivalences for `A_asym`-Dominated, Semicomplete, and Oriented
     digraphs via `A[K_m]` and `A[I_m]`.
-/

namespace TournamentUnivCFZ

open Finset
open scoped BigOperators

/-! ## Section 0: Core Definitions, Hall-Flow Sufficiency, and Euler-factT2 Reduction -/

section CoreInfrastructure

/-- A reflexive binary relation on a vertex type `V`. -/
structure ReflRel (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v : V, rel v v

/-- The transpose (converse) of a reflexive relation. -/
def ReflRel.transpose {V : Type*} (A : ReflRel V) : ReflRel V where
  rel u v := A.rel v u
  refl v := A.refl v

/-- A reflexive relation `T` is a tournament if every pair of distinct vertices has exactly one
directed arc between them. -/
def IsTournament {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → (T.rel u v ↔ ¬ T.rel v u)

/-- A reflexive relation `A` is oriented (antisymmetric) if no two distinct vertices have a
digon. -/
def IsOriented {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → A.rel u v → ¬ A.rel v u

/-- A reflexive relation `A` is semicomplete if every pair of distinct vertices has at least one
directed arc between them. -/
def IsSemiComplete {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → A.rel u v ∨ A.rel v u

open Classical in
/-- Strict out-neighborhood `{j | j ≠ i ∧ R i j}` of `i` under relation `R`. -/
noncomputable def strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ R i j)

open Classical in
/-- Strict in-neighborhood `{j | j ≠ i ∧ R j i}` of `i` under relation `R`. -/
noncomputable def strictIn {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ R j i)

/-- A `k`-regular tournament: a reflexive tournament in which every vertex has strict out-degree
exactly `k`. -/
def IsRegularTournament {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (k : ℕ) : Prop :=
  IsTournament T ∧ ∀ v : V, (strictOut T.rel v).card = k

open Classical in
/-- Compatible out-neighbors of `i`: `{j | j ≠ i ∧ ¬ A j i}`. -/
noncomputable def compatEdges {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A j i)

open Classical in
/-- Set of non-arcs `{(i, k) | ¬ A i k}` of a relation `A`. -/
noncomputable def nonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => ¬ A p.1 p.2)

open Classical in
/-- Two-sided covering edge neighborhood `Γ^A_{i, k}` of a non-arc `(i, k)`. -/
noncomputable def univGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k)))

open Classical in
/-- Pure Type-1 covering edge neighborhood `Γ¹_{i, k}` (edges `(i, b)` with `b → k`). -/
noncomputable def univGammaType1 {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ e.1 = i ∧ A e.2 k)

open Classical in
/-- Pure Type-2 covering edge neighborhood `Γ²_{i, k}` (edges `(a, k)` with `i → a`). -/
noncomputable def univGammaType2 {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ A i e.1 ∧ e.2 = k)

open Classical in
/-- Universal Coupled CFZ fractional row payoff at vertex `i`. -/
noncomputable def univCFZRow {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)

open Classical in
/-- Type-1-only universal CFZ row payoff at vertex `i`. -/
noncomputable def univCFZRowType1 {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGammaType1 A i k).Nonempty then (univGammaType1 A i k).sup' h z else 0)

open Classical in
/-- Type-2-only universal CFZ row payoff at vertex `i`. -/
noncomputable def univCFZRowType2 {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGammaType2 A i k).Nonempty then (univGammaType2 A i k).sup' h z else 0)

/-- The Universal Coupled CFZ property for `(A, w)`: every `z ∈ [0, 1]^{V×V}` has a vertex with
nonpositive universal CFZ row payoff. -/
def UniversalCoupledCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) → ∃ i : V, univCFZRow A w z i ≤ 0

/-- A bipartite Hall-flow certificate `f` for `(A, w, p)` on the covering graph `Γ^A`. -/
structure HallFlowCert {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) where
  /-- Nonnegative flow from supply non-arc `(i, k)` to demand compatible edge `(a, b)`. -/
  f : (V × V) → (V × V) → ℝ
  /-- Every flow value is nonnegative. -/
  f_nonneg : ∀ ik e : V × V, 0 ≤ f ik e
  /-- Supply bound at every non-arc `(i, k)`. -/
  supply_le : ∀ i k : V, ¬ A.rel i k →
    ∑ e ∈ univGamma A.rel i k, f (i, k) e ≤ p i * w k
  /-- Demand satisfaction at every compatible edge `(a, b)`. -/
  demand_ge : ∀ a b : V, a ≠ b → ¬ A.rel b a →
    p a * w b ≤
      ∑ ik ∈ (nonArcs A.rel).filter (fun ik => (a, b) ∈ univGamma A.rel ik.1 ik.2),
        f ik (a, b)

open Classical in
/-- An `Euler-factT2` certificate on a tournament `T`: a nonnegative Eulerian circulation `h`
supported on strict forward arcs of `T` (driving rank-1 Type-2 flow) together with nonnegative
Type-1 flow `f1`. -/
structure EulerFactT2Cert {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) where
  /-- Nonnegative Type-2 circulation on strict forward arcs of `T`. -/
  h : V → V → ℝ
  /-- Nonnegative Type-1 flow `f1 i k b` from non-arc `(i, k)` to forward arc `(i, b)`. -/
  f1 : V → V → V → ℝ
  /-- Nonnegativity of `h`. -/
  h_nonneg : ∀ u a : V, 0 ≤ h u a
  /-- Support of `h` lies on strict forward arcs of `T`. -/
  h_supp : ∀ u a : V, h u a ≠ 0 → u ≠ a ∧ T.rel u a
  /-- Circulation (Eulerian flow conservation) at every vertex. -/
  h_euler : ∀ i : V, ∑ a : V, h i a = ∑ u : V, h u i
  /-- Nonnegativity of `f1`. -/
  f1_nonneg : ∀ i k b : V, 0 ≤ f1 i k b
  /-- Support of `f1` lies on valid Type-1 triples `(i, k, b)` (`k → i → b → k`). -/
  f1_supp : ∀ i k b : V, f1 i k b ≠ 0 → ¬ T.rel i k ∧ b ≠ i ∧ T.rel i b ∧ T.rel b k
  /-- Supply bound at every non-arc `(i, k)`. -/
  supply_le : ∀ i k : V, ¬ T.rel i k →
    (∑ b : V, f1 i k b) + (∑ a : V, if a ≠ k ∧ T.rel a k then h i a * w k else 0) ≤ p i * w k
  /-- Demand bound at every strict forward arc `(a, b)`. -/
  demand_ge : ∀ a b : V, a ≠ b → ¬ T.rel b a →
    p a * w b ≤ (∑ k : V, f1 a k b) + (∑ i : V, if ¬ T.rel i b then h i a * w b else 0)

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  simpa only [Finset.card_eq_sum_ones] using Finset.sum_filter_add_sum_filter_not s p (fun _ => 1)

private lemma sum_eq_sum_univ_ite {α β : Type*} [Fintype α] [AddCommMonoid β]
    (s : Finset α) (f : α → β) [DecidablePred (· ∈ s)] :
    ∑ x ∈ s, f x = ∑ x : α, if x ∈ s then f x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

private lemma nonneg_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} (hz : ∀ e, 0 ≤ z e) :
    0 ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  by_cases hne : s.Nonempty
  · rw [dite_eq_left hne]
    obtain ⟨e, he⟩ := hne
    exact le_trans (hz e) (Finset.le_sup' z he)
  · rw [dite_eq_right hne]

private lemma le_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} {e : α} (he : e ∈ s) :
    z e ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  have hne : s.Nonempty := ⟨e, he⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' z he

private lemma sup'_indicator_eq {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (if h : s.Nonempty then s.sup' h (fun e => if P e then (1 : ℝ) else 0) else 0) =
      if ∃ e ∈ s, P e then (1 : ℝ) else 0 := by
  by_cases hex : ∃ e ∈ s, P e
  · obtain ⟨e₀, he₀, hPe₀⟩ := hex
    have hne : s.Nonempty := ⟨e₀, he₀⟩
    rw [dite_eq_left hne, ite_eq_left ⟨e₀, he₀, hPe₀⟩]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ (fun e _ => ?_)
      split_ifs <;> norm_num
    · calc
        (1 : ℝ) = if P e₀ then 1 else 0 := (ite_eq_left hPe₀).symm
        _ ≤ s.sup' hne (fun e => if P e then (1 : ℝ) else 0) :=
          Finset.le_sup' (fun e => if P e then (1 : ℝ) else 0) he₀
  · rw [ite_eq_right hex]
    by_cases hne : s.Nonempty
    · rw [dite_eq_left hne]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ (fun e he => ?_)
        have hnP : ¬ P e := fun hP => hex ⟨e, he, hP⟩
        simp [hnP]
      · obtain ⟨e₀, he₀⟩ := hne
        have h0 : (0 : ℝ) ≤ if P e₀ then 1 else 0 := by split_ifs <;> norm_num
        exact le_trans h0 (Finset.le_sup' (fun e => if P e then (1 : ℝ) else 0) he₀)
    · rw [dite_eq_right hne]

/-- **Algebraic Sufficiency (`hallFlowCert_implies_weighted_sum_le_zero`):**
for any `HallFlowCert A w p` and any `z ≥ 0`, the `p`-weighted sum of `univCFZRow` is `≤ 0`. -/
theorem hallFlowCert_implies_weighted_sum_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) (cert : HallFlowCert A w p)
    {z : V × V → ℝ} (hz : ∀ e : V × V, 0 ≤ z e) :
    ∑ i : V, p i * univCFZRow A.rel w z i ≤ 0 := by
  classical
  let M : V → V → ℝ := fun i k =>
    if h : (univGamma A.rel i k).Nonempty then (univGamma A.rel i k).sup' h z else 0
  let E : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun e => e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1)
  have h_pos :
      ∑ i : V, p i * (∑ j ∈ compatEdges A.rel i, w j * z (i, j)) =
        ∑ e ∈ E, (p e.1 * w e.2) * z e := by
    calc
      ∑ i : V, p i * (∑ j ∈ compatEdges A.rel i, w j * z (i, j))
          = ∑ i : V, ∑ j : V,
              if j ≠ i ∧ ¬ A.rel j i then (p i * w j) * z (i, j) else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, compatEdges, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> ring
      _ = ∑ e ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            if e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1 then (p e.1 * w e.2) * z e else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases hji : j ≠ i
        · have hij : i ≠ j := hji.symm
          simp [hji, hij]
        · have hij : ¬ i ≠ j := fun h => hji h.symm
          simp [hji, hij]
      _ = ∑ e ∈ E, (p e.1 * w e.2) * z e := by
        rw [Finset.sum_filter]
  have h_neg :
      ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k) =
        ∑ ik ∈ nonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    calc
      ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k)
          = ∑ i : V, ∑ k : V, if ¬ A.rel i k then (p i * w k) * M i k else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs <;> ring
      _ = ∑ ik ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            if ¬ A.rel ik.1 ik.2 then (p ik.1 * w ik.2) * M ik.1 ik.2 else 0 := by
        rw [Finset.sum_product]
      _ = ∑ ik ∈ nonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
        rw [nonArcs, Finset.sum_filter]
  have h_dem :
      ∑ e ∈ E, (p e.1 * w e.2) * z e ≤
        ∑ ik ∈ nonArcs A.rel, ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e := by
    calc
      ∑ e ∈ E, (p e.1 * w e.2) * z e
          ≤ ∑ e ∈ E,
              (∑ ik ∈ (nonArcs A.rel).filter (fun ik => e ∈ univGamma A.rel ik.1 ik.2),
                cert.f ik e) * z e := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have he' := (Finset.mem_filter.mp he).2
        exact mul_le_mul_of_nonneg_right (cert.demand_ge e.1 e.2 he'.1 he'.2) (hz e)
      _ = ∑ e ∈ E, ∑ ik ∈ nonArcs A.rel,
            if e ∈ univGamma A.rel ik.1 ik.2 then cert.f ik e * z e else 0 := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ ik ∈ nonArcs A.rel, ∑ e ∈ E,
            if e ∈ univGamma A.rel ik.1 ik.2 then cert.f ik e * z e else 0 := Finset.sum_comm
      _ = ∑ ik ∈ nonArcs A.rel, ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e := by
        refine Finset.sum_congr rfl (fun ik _ => ?_)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter, E, univGamma, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
  have h_sup :
      ∑ ik ∈ nonArcs A.rel, ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e ≤
        ∑ ik ∈ nonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    refine Finset.sum_le_sum (fun ik hik => ?_)
    have hnik : ¬ A.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
    calc
      ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e
          ≤ ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * M ik.1 ik.2 := by
        refine Finset.sum_le_sum (fun e he => ?_)
        exact mul_le_mul_of_nonneg_left (le_dite_sup' he) (cert.f_nonneg ik e)
      _ = (∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e) * M ik.1 ik.2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (p ik.1 * w ik.2) * M ik.1 ik.2 :=
        mul_le_mul_of_nonneg_right (cert.supply_le ik.1 ik.2 hnik) (nonneg_dite_sup' hz)
  have h_expand :
      ∑ i : V, p i * univCFZRow A.rel w z i =
        (∑ i : V, p i * (∑ j ∈ compatEdges A.rel i, w j * z (i, j))) -
          ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k) := by
    simp only [univCFZRow, M, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Hall-Flow Sufficiency (`hallFlowCert_implies_universalCoupledCFZ`):**
any `HallFlowCert A w p` with `p ≥ 0` and `∑ i, p i > 0` certifies `UniversalCoupledCFZ A.rel w`. -/
theorem hallFlowCert_implies_universalCoupledCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ)
    (hp : ∀ i : V, 0 ≤ p i) (hp_pos : 0 < ∑ i : V, p i)
    (cert : HallFlowCert A w p) :
    UniversalCoupledCFZ A.rel w := by
  intro z hz
  have hsum : ∑ i : V, p i * univCFZRow A.rel w z i ≤ 0 :=
    hallFlowCert_implies_weighted_sum_le_zero A w p cert (fun e => (hz e).1)
  by_contra h
  push Not at h
  have hpos_ex : ∃ i₀ : V, 0 < p i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : V, p i = 0 :=
      Finset.sum_eq_zero (fun i _ => le_antisymm (hall i) (hp i))
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos_ex
  have hterm : 0 < p i₀ * univCFZRow A.rel w z i₀ := mul_pos hi₀ (h i₀)
  have hle : p i₀ * univCFZRow A.rel w z i₀ ≤ ∑ i : V, p i * univCFZRow A.rel w z i :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hp i) (h i).le) (Finset.mem_univ i₀)
  linarith

/-- **Expansion of `EulerFactT2Cert` to `HallFlowCert`:**
any `EulerFactT2Cert T w p` on a tournament `T` with `w ≥ 0` expands explicitly to a full
bipartite `HallFlowCert T w p`. -/
noncomputable def eulerFactT2Cert_to_hallFlowCert {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w p : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (cert : EulerFactT2Cert T w p) :
    HallFlowCert T w p := by
  classical
  refine
    { f := fun ik e =>
        (if e.1 = ik.1 then cert.f1 ik.1 ik.2 e.2 else 0) +
          (if e.2 = ik.2 ∧ ¬ T.rel ik.1 ik.2 ∧ e.1 ≠ e.2 ∧ T.rel e.1 e.2 then
            cert.h ik.1 e.1 * w ik.2 else 0)
      f_nonneg := fun ik e => by
        refine add_nonneg ?_ ?_
        · split_ifs
          · exact cert.f1_nonneg _ _ _
          · exact le_rfl
        · split_ifs
          · exact mul_nonneg (cert.h_nonneg _ _) (hw _)
          · exact le_rfl
      supply_le := fun i k hnik => ?_
      demand_ge := fun a b hab hnba => ?_ }
  · rw [Finset.sum_add_distrib]
    have h1 :
        ∑ e ∈ univGamma T.rel i k, (if e.1 = i then cert.f1 i k e.2 else 0) =
          ∑ b : V, cert.f1 i k b := by
      rw [univGamma, Finset.sum_filter, Finset.sum_product]
      calc
        ∑ a : V, ∑ b : V,
            (if a ≠ b ∧ ¬ T.rel b a ∧ ((T.rel i a ∧ b = k) ∨ (a = i ∧ T.rel b k)) then
              if a = i then cert.f1 i k b else 0
            else 0)
            = ∑ a : V, if a = i then
                ∑ b : V,
                  if a ≠ b ∧ ¬ T.rel b a ∧ ((T.rel i a ∧ b = k) ∨ (a = i ∧ T.rel b k)) then
                    cert.f1 i k b
                  else 0
              else 0 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          by_cases ha : a = i
          · simp [ha]
          · simp [ha]
        _ = ∑ b : V,
              if i ≠ b ∧ ¬ T.rel b i ∧ ((T.rel i i ∧ b = k) ∨ (i = i ∧ T.rel b k)) then
                cert.f1 i k b
              else 0 := by simp
        _ = ∑ b : V, cert.f1 i k b := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hfz : cert.f1 i k b = 0
          · simp [hfz]
          · obtain ⟨_, hbi, hib, hbk⟩ := cert.f1_supp i k b hfz
            have hnbi : ¬ T.rel b i := (hT i b hbi.symm).mp hib
            have hcond : i ≠ b ∧ ¬ T.rel b i ∧ ((T.rel i i ∧ b = k) ∨ (i = i ∧ T.rel b k)) :=
              ⟨hbi.symm, hnbi, Or.inr ⟨rfl, hbk⟩⟩
            rw [ite_eq_left hcond]
    have h2 :
        ∑ e ∈ univGamma T.rel i k,
            (if e.2 = k ∧ ¬ T.rel i k ∧ e.1 ≠ e.2 ∧ T.rel e.1 e.2 then
              cert.h i e.1 * w k
            else 0) =
          ∑ a : V, if a ≠ k ∧ T.rel a k then cert.h i a * w k else 0 := by
      rw [univGamma, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hrow :
          ∑ b : V,
              (if a ≠ b ∧ ¬ T.rel b a ∧ ((T.rel i a ∧ b = k) ∨ (a = i ∧ T.rel b k)) then
                if b = k ∧ ¬ T.rel i k ∧ a ≠ b ∧ T.rel a b then cert.h i a * w k else 0
              else 0) =
            if a ≠ k ∧ ¬ T.rel k a ∧ ((T.rel i a ∧ k = k) ∨ (a = i ∧ T.rel k k)) then
              if ¬ T.rel i k ∧ a ≠ k ∧ T.rel a k then cert.h i a * w k else 0
            else 0 := by
        calc
          ∑ b : V,
              (if a ≠ b ∧ ¬ T.rel b a ∧ ((T.rel i a ∧ b = k) ∨ (a = i ∧ T.rel b k)) then
                if b = k ∧ ¬ T.rel i k ∧ a ≠ b ∧ T.rel a b then cert.h i a * w k else 0
              else 0)
              = ∑ b : V, if b = k then
                  if a ≠ b ∧ ¬ T.rel b a ∧ ((T.rel i a ∧ b = k) ∨ (a = i ∧ T.rel b k)) then
                    if ¬ T.rel i k ∧ a ≠ b ∧ T.rel a b then cert.h i a * w k else 0
                  else 0
                else 0 := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            by_cases hb : b = k <;> simp [hb]
          _ = _ := by simp
      rw [hrow]
      by_cases hcond : a ≠ k ∧ T.rel a k
      · rw [ite_eq_left hcond]
        by_cases hhz : cert.h i a = 0
        · simp [hhz]
        · obtain ⟨_, hia⟩ := cert.h_supp i a hhz
          have hnka : ¬ T.rel k a := (hT a k hcond.1).mp hcond.2
          simp [hcond.1, hcond.2, hnka, hia, hnik]
      · rw [ite_eq_right hcond]
        have hnot : ¬ (¬ T.rel i k ∧ a ≠ k ∧ T.rel a k) := fun h => hcond ⟨h.2.1, h.2.2⟩
        simp [hnot]
    rw [h1, h2]
    exact cert.supply_le i k hnik
  · rw [Finset.sum_add_distrib]
    have habT : T.rel a b := (hT a b hab).mpr hnba
    have h1 :
        ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2),
            (if a = ik.1 then cert.f1 ik.1 ik.2 b else 0) =
          ∑ k : V, cert.f1 a k b := by
      rw [nonArcs, Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
      calc
        ∑ i : V, ∑ k : V,
            (if ¬ T.rel i k ∧ (a, b) ∈ univGamma T.rel i k then
              if a = i then cert.f1 i k b else 0
            else 0)
            = ∑ i : V, if i = a then
                ∑ k : V,
                  if ¬ T.rel i k ∧ (a, b) ∈ univGamma T.rel i k then cert.f1 i k b else 0
              else 0 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hi : i = a
          · subst hi; simp
          · have hne : a ≠ i := Ne.symm hi
            simp [hi, hne]
        _ = ∑ k : V, if ¬ T.rel a k ∧ (a, b) ∈ univGamma T.rel a k then cert.f1 a k b else 0 := by
          simp
        _ = ∑ k : V, cert.f1 a k b := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hfz : cert.f1 a k b = 0
          · simp [hfz]
          · obtain ⟨hnak, _, _, hbk⟩ := cert.f1_supp a k b hfz
            have hmem : (a, b) ∈ univGamma T.rel a k := by
              simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and]
              exact ⟨hab, hnba, Or.inr hbk⟩
            simp [hnak, hmem]
    have h2 :
        ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2),
            (if b = ik.2 ∧ ¬ T.rel ik.1 ik.2 ∧ a ≠ b ∧ T.rel a b then
              cert.h ik.1 a * w ik.2
            else 0) =
          ∑ i : V, if ¬ T.rel i b then cert.h i a * w b else 0 := by
      rw [nonArcs, Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hrow :
          ∑ k : V,
              (if ¬ T.rel i k ∧ (a, b) ∈ univGamma T.rel i k then
                if b = k ∧ ¬ T.rel i k ∧ a ≠ b ∧ T.rel a b then cert.h i a * w k else 0
              else 0) =
            if ¬ T.rel i b ∧ (a, b) ∈ univGamma T.rel i b then
              if ¬ T.rel i b ∧ a ≠ b ∧ T.rel a b then cert.h i a * w b else 0
            else 0 := by
        calc
          ∑ k : V,
              (if ¬ T.rel i k ∧ (a, b) ∈ univGamma T.rel i k then
                if b = k ∧ ¬ T.rel i k ∧ a ≠ b ∧ T.rel a b then cert.h i a * w k else 0
              else 0)
              = ∑ k : V, if k = b then
                  if ¬ T.rel i k ∧ (a, b) ∈ univGamma T.rel i k then
                    if ¬ T.rel i k ∧ a ≠ b ∧ T.rel a b then cert.h i a * w k else 0
                  else 0
                else 0 := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            by_cases hk : k = b
            · subst hk; simp
            · have hne : b ≠ k := Ne.symm hk
              simp [hk, hne]
          _ = _ := by simp
      rw [hrow]
      by_cases hnib : ¬ T.rel i b
      · rw [ite_eq_left hnib]
        by_cases hhz : cert.h i a = 0
        · simp [hhz]
        · obtain ⟨_, hia⟩ := cert.h_supp i a hhz
          have hmem : (a, b) ∈ univGamma T.rel i b := by
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hab, hnba, Or.inl ⟨hia, trivial⟩⟩
          simp [hnib, hmem, hab, habT]
      · simp [hnib]
    rw [h1, h2]
    exact cert.demand_ge a b hab hnba

/-! ### Decidable Unit-Weight Binary-Indicator Evaluator on `Fin n` -/

/-- Decidable `O(n)` check for whether the indicator predicate `P` hits `univGamma adj i k`. -/
def boolGammaHit {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Fin n × Fin n → Bool)
    (i k : Fin n) : Bool :=
  decide ((∃ a : Fin n, a ≠ k ∧ adj k a ≠ true ∧ adj i a = true ∧ P (a, k) = true) ∨
    (∃ b : Fin n, i ≠ b ∧ adj b i ≠ true ∧ adj b k = true ∧ P (i, b) = true))

/-- Decidable `O(n)` check for whether `P` hits Type-1 `univGammaType1 adj i k`. -/
def boolGammaType1Hit {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Fin n × Fin n → Bool)
    (i k : Fin n) : Bool :=
  decide (∃ b : Fin n, i ≠ b ∧ adj b i ≠ true ∧ adj b k = true ∧ P (i, b) = true)

/-- Decidable `O(n)` check for whether `P` hits Type-2 `univGammaType2 adj i k`. -/
def boolGammaType2Hit {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Fin n × Fin n → Bool)
    (i k : Fin n) : Bool :=
  decide (∃ a : Fin n, a ≠ k ∧ adj k a ≠ true ∧ adj i a = true ∧ P (a, k) = true)

/-- Exact integer formula for `univCFZRow` with unit weights and `0/1` indicator `P`. -/
def boolUnitRow {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Fin n × Fin n → Bool)
    (i : Fin n) : ℤ :=
  ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true)).card : ℤ) -
    ((Finset.univ.filter (fun k : Fin n => adj i k ≠ true ∧ boolGammaHit adj P i k = true)).card :
      ℤ)

/-- Exact integer formula for `univCFZRowType1` with unit weights and `0/1` indicator `P`. -/
def boolUnitRowType1 {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Fin n × Fin n → Bool)
    (i : Fin n) : ℤ :=
  ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true)).card : ℤ) -
    ((Finset.univ.filter (fun k : Fin n =>
      adj i k ≠ true ∧ boolGammaType1Hit adj P i k = true)).card : ℤ)

/-- Exact integer formula for `univCFZRowType2` with unit weights and `0/1` indicator `P`. -/
def boolUnitRowType2 {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Fin n × Fin n → Bool)
    (i : Fin n) : ℤ :=
  ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true)).card : ℤ) -
    ((Finset.univ.filter (fun k : Fin n =>
      adj i k ≠ true ∧ boolGammaType2Hit adj P i k = true)).card : ℤ)

private lemma univGamma_hit_iff_bool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n × Fin n → Bool) (i k : Fin n) :
    (∃ e ∈ univGamma (fun u v => adj u v = true) i k, P e = true) ↔
      boolGammaHit adj P i k = true := by
  simp only [boolGammaHit, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, hP⟩
    simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
    rcases he.2.2 with ⟨hia, rfl⟩ | ⟨rfl, hbk⟩
    · exact Or.inl ⟨a, he.1, he.2.1, hia, hP⟩
    · exact Or.inr ⟨b, he.1, he.2.1, hbk, hP⟩
  · rintro (⟨a, hak, hnka, hia, hP⟩ | ⟨b, hib, hnbi, hbk, hP⟩)
    · refine ⟨(a, k), ?_, hP⟩
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hak, hnka, Or.inl ⟨hia, trivial⟩⟩
    · refine ⟨(i, b), ?_, hP⟩
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hib, hnbi, Or.inr hbk⟩

private lemma univGammaType1_hit_iff_bool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n × Fin n → Bool) (i k : Fin n) :
    (∃ e ∈ univGammaType1 (fun u v => adj u v = true) i k, P e = true) ↔
      boolGammaType1Hit adj P i k = true := by
  simp only [boolGammaType1Hit, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, hP⟩
    simp only [univGammaType1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at he
    rcases he with ⟨hab, hnba, rfl, hbk⟩
    exact ⟨b, hab, hnba, hbk, hP⟩
  · rintro ⟨b, hib, hnbi, hbk, hP⟩
    refine ⟨(i, b), ?_, hP⟩
    simp only [univGammaType1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hib, hnbi, hbk⟩

private lemma univGammaType2_hit_iff_bool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n × Fin n → Bool) (i k : Fin n) :
    (∃ e ∈ univGammaType2 (fun u v => adj u v = true) i k, P e = true) ↔
      boolGammaType2Hit adj P i k = true := by
  simp only [boolGammaType2Hit, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, hP⟩
    simp only [univGammaType2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at he
    rcases he with ⟨hab, hnba, hia, rfl⟩
    exact ⟨a, hab, hnba, hia, hP⟩
  · rintro ⟨a, hak, hnka, hia, hP⟩
    refine ⟨(a, k), ?_, hP⟩
    simp only [univGammaType2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hak, hnka, hia, trivial⟩

private lemma univCFZRow_unit_indicator_eq_int {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n × Fin n → Bool) (i : Fin n) :
    univCFZRow (fun u v => adj u v = true) (fun _ => (1 : ℝ))
      (fun e => if P e = true then (1 : ℝ) else 0) i = (boolUnitRow adj P i : ℝ) := by
  classical
  simp only [univCFZRow, boolUnitRow, one_mul, Int.cast_sub, Int.cast_natCast]
  congr 1
  · rw [compatEdges, Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true)).card :
          ℝ) =
          ∑ j : Fin n, if j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h1 : j ≠ i ∧ adj j i ≠ true <;> by_cases h2 : P (i, j) = true <;> simp [h1, h2]
  · rw [Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter (fun k : Fin n =>
          adj i k ≠ true ∧ boolGammaHit adj P i k = true)).card : ℝ) =
          ∑ k : Fin n, if adj i k ≠ true ∧ boolGammaHit adj P i k = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [sup'_indicator_eq, univGamma_hit_iff_bool]
    by_cases h1 : adj i k ≠ true <;> by_cases h2 : boolGammaHit adj P i k = true <;> simp [h1, h2]

private lemma univCFZRowType1_unit_indicator_eq_int {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n × Fin n → Bool) (i : Fin n) :
    univCFZRowType1 (fun u v => adj u v = true) (fun _ => (1 : ℝ))
      (fun e => if P e = true then (1 : ℝ) else 0) i = (boolUnitRowType1 adj P i : ℝ) := by
  classical
  simp only [univCFZRowType1, boolUnitRowType1, one_mul, Int.cast_sub, Int.cast_natCast]
  congr 1
  · rw [compatEdges, Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true)).card :
          ℝ) =
          ∑ j : Fin n, if j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h1 : j ≠ i ∧ adj j i ≠ true <;> by_cases h2 : P (i, j) = true <;> simp [h1, h2]
  · rw [Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter (fun k : Fin n =>
          adj i k ≠ true ∧ boolGammaType1Hit adj P i k = true)).card : ℝ) =
          ∑ k : Fin n,
            if adj i k ≠ true ∧ boolGammaType1Hit adj P i k = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [sup'_indicator_eq, univGammaType1_hit_iff_bool]
    by_cases h1 : adj i k ≠ true <;> by_cases h2 : boolGammaType1Hit adj P i k = true <;>
      simp [h1, h2]

private lemma univCFZRowType2_unit_indicator_eq_int {n : ℕ} (adj : Fin n → Fin n → Bool)
    (P : Fin n × Fin n → Bool) (i : Fin n) :
    univCFZRowType2 (fun u v => adj u v = true) (fun _ => (1 : ℝ))
      (fun e => if P e = true then (1 : ℝ) else 0) i = (boolUnitRowType2 adj P i : ℝ) := by
  classical
  simp only [univCFZRowType2, boolUnitRowType2, one_mul, Int.cast_sub, Int.cast_natCast]
  congr 1
  · rw [compatEdges, Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter (fun j : Fin n => j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true)).card :
          ℝ) =
          ∑ j : Fin n, if j ≠ i ∧ adj j i ≠ true ∧ P (i, j) = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h1 : j ≠ i ∧ adj j i ≠ true <;> by_cases h2 : P (i, j) = true <;> simp [h1, h2]
  · rw [Finset.sum_filter]
    have hcard :
        ((Finset.univ.filter (fun k : Fin n =>
          adj i k ≠ true ∧ boolGammaType2Hit adj P i k = true)).card : ℝ) =
          ∑ k : Fin n,
            if adj i k ≠ true ∧ boolGammaType2Hit adj P i k = true then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [sup'_indicator_eq, univGammaType2_hit_iff_bool]
    by_cases h1 : adj i k ≠ true <;> by_cases h2 : boolGammaType2Hit adj P i k = true <;>
      simp [h1, h2]

end CoreInfrastructure

/-! ## Section 1: Theorem 1 (FLAGSHIP #1) — Unweighted `δ^+(T) ≤ 4` Single-Vertex Closure & All
`n ≤ 10` Tournaments -/

section Theorem1MinOutDegLeFour

/-- Internal arc count inside a subset `X` of a tournament `T`:
`2 * ∑ x ∈ X, |N^+(x) ∩ X| = |X| * (|X| - 1)`. -/
private lemma two_mul_sum_out_in_subset {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (X : Finset V) :
    2 * (∑ x ∈ X, (strictOut T.rel x ∩ X).card) = X.card * (X.card - 1) := by
  classical
  let A : Finset (V × V) := (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ T.rel p.1 p.2)
  let B : Finset (V × V) := (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ T.rel p.2 p.1)
  have hsum : ∑ x ∈ X, (strictOut T.rel x ∩ X).card = A.card := by
    rw [Finset.card_eq_sum_ones]
    dsimp only [A]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.card_eq_sum_ones]
    have heq :
        ∑ y ∈ X, (if x ≠ y ∧ T.rel x y then (1 : ℕ) else 0) =
          ∑ y ∈ X.filter (fun y => x ≠ y ∧ T.rel x y), 1 := by
      rw [Finset.sum_filter]
    rw [heq]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [Finset.mem_inter, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hyx, hxy⟩, hyX⟩
      exact ⟨hyX, hyx.symm, hxy⟩
    · rintro ⟨hyX, hxy, hTxy⟩
      exact ⟨⟨hxy.symm, hTxy⟩, hyX⟩
  have hB_eq : B = A.image Prod.swap := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, huv, hvu⟩
      exact ⟨v, u, ⟨⟨hv, hu⟩, huv.symm, hvu⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab, hTab⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hab.symm, hTab⟩
  have hB_card : B.card = A.card := by
    rw [hB_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hA := (Finset.mem_filter.mp hpA).2
    have hB := (Finset.mem_filter.mp hpB).2
    exact ((hT p.1 p.2 hA.1).mp hA.2) hB.2
  have hunion : A ∪ B = (X ×ˢ X).filter (fun p => p.1 ≠ p.2) := by
    ext ⟨u, v⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨huv, hne, _⟩ | ⟨huv, hne, _⟩) <;> exact ⟨huv, hne⟩
    · rintro ⟨huv, hne⟩
      by_cases hTu : T.rel u v
      · exact Or.inl ⟨huv, hne, hTu⟩
      · exact Or.inr ⟨huv, hne, (hT v u hne.symm).mpr hTu⟩
  have hoff : ((X ×ˢ X).filter (fun p => p.1 ≠ p.2)).card = X.card * (X.card - 1) := by
    have hdiag : ((X ×ˢ X).filter (fun p => p.1 = p.2)).card = X.card := by
      have heq : (X ×ˢ X).filter (fun p => p.1 = p.2) = X.image (fun x => (x, x)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, _⟩, rfl⟩; exact ⟨u, hu, rfl, rfl⟩
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have htot := card_filter_add_card_filter_not
      (s := X ×ˢ X) (p := fun p : V × V => p.1 = p.2)
    rw [Finset.card_product, hdiag] at htot
    have hsub : X.card * (X.card - 1) + X.card = X.card * X.card := by
      cases hc : X.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.add_comm]
    have hfilt : (X ×ˢ X).filter (fun p : V × V => ¬ p.1 = p.2) =
        (X ×ˢ X).filter (fun p : V × V => p.1 ≠ p.2) := rfl
    rw [hfilt] at htot
    omega
  rw [hsum]
  have hcu : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  rw [hunion, hoff, hB_card] at hcu
  omega

/-- Forward neighborhood of a subset `X ⊆ N^+(u)` inside `N^-(u)`:
`Y(u, X) = {y ∈ N^-(u) | ∃ x ∈ X, x → y}`. -/
noncomputable def fwdInNbhd {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (u : V) (X : Finset V) : Finset V :=
  open Classical in (strictIn T.rel u).filter (fun y => ∃ x ∈ X, T.rel x y)

private lemma strictOut_subset_partition {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (v₀ : V) {X : Finset V}
    (hX : X ⊆ strictOut T.rel v₀) {x : V} (hx : x ∈ X) :
    strictOut T.rel x ⊆
      (strictOut T.rel x ∩ X) ∪ (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)) ∪
        (strictOut T.rel x ∩ fwdInNbhd T v₀ X) := by
  classical
  intro w hw
  have hwx : w ≠ x ∧ T.rel x w := by
    simpa only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and] using hw
  have hxv₀ : x ≠ v₀ ∧ T.rel v₀ x := by
    simpa only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and] using hX hx
  have hw_ne_v₀ : w ≠ v₀ := by
    intro hEq
    rw [hEq] at hwx
    exact ((hT v₀ x hxv₀.1.symm).mp hxv₀.2) hwx.2
  by_cases hwX : w ∈ X
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwX⟩))
  · by_cases hwOut : w ∈ strictOut T.rel v₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwOut, hwX⟩⟩))
    · have hwIn : w ∈ strictIn T.rel v₀ := by
        have hnv₀w : ¬ T.rel v₀ w := fun h =>
          hwOut (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ne_v₀, h⟩)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ w, hw_ne_v₀, (hT w v₀ hw_ne_v₀).mpr hnv₀w⟩
      have hwY : w ∈ fwdInNbhd T v₀ X :=
        Finset.mem_filter.mpr ⟨hwIn, ⟨x, hx, hwx.2⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwY⟩)

private lemma strictOut_card_eq_three_parts {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (v₀ : V) {X : Finset V}
    (hX : X ⊆ strictOut T.rel v₀) {x : V} (hx : x ∈ X) :
    (strictOut T.rel x).card =
      (strictOut T.rel x ∩ X).card +
      (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card +
      (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card := by
  classical
  have hsub := strictOut_subset_partition hT v₀ hX hx
  have hsup :
      (strictOut T.rel x ∩ X) ∪ (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)) ∪
        (strictOut T.rel x ∩ fwdInNbhd T v₀ X) ⊆ strictOut T.rel x := by
    refine Finset.union_subset (Finset.union_subset Finset.inter_subset_left
      Finset.inter_subset_left) Finset.inter_subset_left
  have heq : strictOut T.rel x =
      (strictOut T.rel x ∩ X) ∪ (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)) ∪
        (strictOut T.rel x ∩ fwdInNbhd T v₀ X) := Finset.Subset.antisymm hsub hsup
  have hd1 : Disjoint (strictOut T.rel x ∩ X) (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw2).2).2 (Finset.mem_inter.mp hw1).2
  have hd2 : Disjoint ((strictOut T.rel x ∩ X) ∪ (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)))
      (strictOut T.rel x ∩ fwdInNbhd T v₀ X) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwIn : w ∈ strictIn T.rel v₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).1
    have hwOut : w ∈ strictOut T.rel v₀ := by
      rcases Finset.mem_union.mp hw1 with h | h
      · exact hX (Finset.mem_inter.mp h).2
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
    have h1 := (Finset.mem_filter.mp hwOut).2
    have h2 := (Finset.mem_filter.mp hwIn).2
    exact ((hT v₀ w h1.1.symm).mp h1.2) h2.2
  conv_lhs => rw [heq]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-- **Lemma 1.1 (`minOutDeg_arcCount_lowerBound`):**
At any minimum-outdegree vertex `v₀` of a finite tournament `T`, every nonempty subset
`X ⊆ N^+(v₀)` satisfies `|X| + 1 ≤ 2 * |N^+(X) ∩ N^-(v₀)|` (i.e. `r ≥ ⌈(m + 1) / 2⌉`). -/
theorem minOutDeg_arcCount_lowerBound {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T.rel v₀).card ≤ (strictOut T.rel v).card)
    {X : Finset V} (hX : X ⊆ strictOut T.rel v₀) (hXne : X.Nonempty) :
    X.card + 1 ≤ 2 * (fwdInNbhd T v₀ X).card := by
  classical
  set δ := (strictOut T.rel v₀).card
  set m := X.card
  set r := (fwdInNbhd T v₀ X).card
  have hm_pos : 0 < m := Finset.card_pos.mpr hXne
  have hm_le : m ≤ δ := Finset.card_le_card hX
  have hsum_ge : m * δ ≤ ∑ x ∈ X, (strictOut T.rel x).card := by
    calc
      m * δ = ∑ _x ∈ X, δ := by simp [m]
      _ ≤ ∑ x ∈ X, (strictOut T.rel x).card := Finset.sum_le_sum (fun x _ => hmin x)
  have hsum_split :
      ∑ x ∈ X, (strictOut T.rel x).card =
        (∑ x ∈ X, (strictOut T.rel x ∩ X).card) +
        (∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card) +
        (∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => strictOut_card_eq_three_parts hT v₀ hX hx)
  have hrest_le :
      ∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card ≤ m * (δ - m) := by
    calc
      ∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card
          ≤ ∑ _x ∈ X, (strictOut T.rel v₀ \ X).card :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * (δ - m) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hX]
  have hY_le : ∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card ≤ m * r := by
    calc
      ∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card
          ≤ ∑ _x ∈ X, r :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * r := by simp [m]
  have hint : 2 * ∑ x ∈ X, (strictOut T.rel x ∩ X).card = m * (m - 1) :=
    two_mul_sum_out_in_subset hT X
  have h2 : 2 * (m * δ) ≤ m * (m - 1) + 2 * (m * (δ - m)) + 2 * (m * r) := by
    omega
  have hmd : m * δ = m * m + m * (δ - m) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm_le]
  have hcancel : m * (m + 1) ≤ m * (2 * r) := by
    have hm1 : 2 * (m * m) = m * (m - 1) + m * (m + 1) := by
      cases m with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    nlinarith
  exact Nat.le_of_mul_le_mul_left hcancel hm_pos

/-- Exact equality characterization of Lemma 1.1: when `2 * |Y| = |X| + 1`, every `x ∈ X` attains
minimum out-degree `δ`, beats all of `N^+(v₀) \ X`, beats all of `Y`, and has internal out-degree
`(m - 1) / 2` in `X`. -/
private lemma minOutDeg_arcCount_eq_characterization {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T.rel v₀).card ≤ (strictOut T.rel v).card)
    {X : Finset V} (hX : X ⊆ strictOut T.rel v₀) (hXne : X.Nonempty)
    (heq : 2 * (fwdInNbhd T v₀ X).card = X.card + 1) :
    (∀ x ∈ X, (strictOut T.rel x).card = (strictOut T.rel v₀).card) ∧
    (∀ x ∈ X, ∀ d ∈ strictOut T.rel v₀ \ X, T.rel x d) ∧
    (∀ x ∈ X, ∀ y ∈ fwdInNbhd T v₀ X, T.rel x y) ∧
    (∀ x ∈ X, (strictOut T.rel x ∩ X).card + (strictOut T.rel v₀).card =
      (strictOut T.rel v₀).card + (X.card - (fwdInNbhd T v₀ X).card)) := by
  classical
  set δ := (strictOut T.rel v₀).card
  set m := X.card
  set r := (fwdInNbhd T v₀ X).card
  have hm_le : m ≤ δ := Finset.card_le_card hX
  have hm_pos : 0 < m := Finset.card_pos.mpr hXne
  have hsum_ge : m * δ ≤ ∑ x ∈ X, (strictOut T.rel x).card := by
    calc
      m * δ = ∑ _x ∈ X, δ := by simp [m]
      _ ≤ ∑ x ∈ X, (strictOut T.rel x).card := Finset.sum_le_sum (fun x _ => hmin x)
  have hsum_split :
      ∑ x ∈ X, (strictOut T.rel x).card =
        (∑ x ∈ X, (strictOut T.rel x ∩ X).card) +
        (∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card) +
        (∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx => strictOut_card_eq_three_parts hT v₀ hX hx)
  have hrest_le :
      ∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card ≤ m * (δ - m) := by
    calc
      ∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card
          ≤ ∑ _x ∈ X, (strictOut T.rel v₀ \ X).card :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * (δ - m) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hX]
  have hY_le : ∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card ≤ m * r := by
    calc
      ∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card
          ≤ ∑ _x ∈ X, r :=
        Finset.sum_le_sum (fun x _ => Finset.card_le_card Finset.inter_subset_right)
      _ = m * r := by simp [m]
  have hint : 2 * ∑ x ∈ X, (strictOut T.rel x ∩ X).card = m * (m - 1) :=
    two_mul_sum_out_in_subset hT X
  have hmd : m * δ = m * m + m * (δ - m) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm_le]
  have hmr : m * (m - 1) + 2 * (m * r) = 2 * (m * m) := by
    have : 2 * (m * r) = m * (2 * r) := by ring
    rw [this, heq]
    cases m with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hdeg_sum_eq : ∑ x ∈ X, (strictOut T.rel x).card = ∑ _x ∈ X, δ := by
    rw [Finset.sum_const, smul_eq_mul]
    change ∑ x ∈ X, (strictOut T.rel x).card = m * δ
    omega
  have hrest_eq :
      ∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card =
        ∑ _x ∈ X, (strictOut T.rel v₀ \ X).card := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hX]
    change ∑ x ∈ X, (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card = m * (δ - m)
    omega
  have hY_eq :
      ∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card =
        ∑ _x ∈ X, (fwdInNbhd T v₀ X).card := by
    rw [Finset.sum_const, smul_eq_mul]
    change ∑ x ∈ X, (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card = m * r
    omega
  have hdeg_all : ∀ x ∈ X, (strictOut T.rel x).card = δ := by
    intro x hx
    exact ((Finset.sum_eq_sum_iff_of_le (fun y _ => hmin y)).mp hdeg_sum_eq.symm x hx).symm
  have hrest_card_all : ∀ x ∈ X,
      (strictOut T.rel x ∩ (strictOut T.rel v₀ \ X)).card = (strictOut T.rel v₀ \ X).card := by
    intro x hx
    exact (Finset.sum_eq_sum_iff_of_le
      (fun y _ => Finset.card_le_card Finset.inter_subset_right)).mp hrest_eq x hx
  have hY_card_all : ∀ x ∈ X,
      (strictOut T.rel x ∩ fwdInNbhd T v₀ X).card = (fwdInNbhd T v₀ X).card := by
    intro x hx
    exact (Finset.sum_eq_sum_iff_of_le
      (fun y _ => Finset.card_le_card Finset.inter_subset_right)).mp hY_eq x hx
  refine ⟨hdeg_all, ?_, ?_, ?_⟩
  · intro x hx d hd
    have hsub := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (hrest_card_all x hx).ge
    have hd' : d ∈ strictOut T.rel x ∩ (strictOut T.rel v₀ \ X) := hsub.symm ▸ hd
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hd').1).2.2
  · intro x hx y hy
    have hsub := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (hY_card_all x hx).ge
    have hy' : y ∈ strictOut T.rel x ∩ fwdInNbhd T v₀ X := hsub.symm ▸ hy
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy').1).2.2
  · intro x hx
    have hpart := strictOut_card_eq_three_parts hT v₀ hX hx
    rw [hdeg_all x hx, hrest_card_all x hx, hY_card_all x hx,
      Finset.card_sdiff_of_subset hX] at hpart
    omega

/-- Hall-condition predicate at vertex `u`: every subset `X ⊆ N^+(u)` satisfies
`|X| ≤ |N^+(X) ∩ N^-(u)|`. -/
private def HallAt {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) (u : V) : Prop :=
  ∀ X : Finset V, X ⊆ strictOut T.rel u → X.card ≤ (fwdInNbhd T u X).card

/-- No 3-subset `X' ⊆ N^+(a)` can violate Hall at a minimum-outdegree vertex `a` whenever
`N^+(a)` has a source vertex `b`. -/
private lemma no_size3_hall_fail_of_source {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {a b : V}
    (hmin : ∀ v : V, (strictOut T.rel a).card ≤ (strictOut T.rel v).card)
    (hb : b ∈ strictOut T.rel a)
    (hsrc : ∀ w ∈ strictOut T.rel a, w ≠ b → T.rel b w)
    {X' : Finset V} (hX' : X' ⊆ strictOut T.rel a) (hcard3 : X'.card = 3) :
    3 ≤ (fwdInNbhd T a X').card := by
  classical
  by_contra hlt
  push Not at hlt
  have hX'ne : X'.Nonempty := Finset.card_pos.mp (by omega)
  have hlb := minOutDeg_arcCount_lowerBound hT hmin hX' hX'ne
  have heq2 : 2 * (fwdInNbhd T a X').card = X'.card + 1 := by omega
  obtain ⟨_, hbeats_rest, _, hint_deg⟩ :=
    minOutDeg_arcCount_eq_characterization hT hmin hX' hX'ne heq2
  by_cases hbX' : b ∈ X'
  · have hdegb := hint_deg b hbX'
    have hsub_b : X'.erase b ⊆ strictOut T.rel b ∩ X' := by
      intro w hw
      obtain ⟨hwb, hwX'⟩ := Finset.mem_erase.mp hw
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwb, hsrc w (hX' hwX') hwb⟩, hwX'⟩
    have hge2 : 2 ≤ (strictOut T.rel b ∩ X').card := by
      have hc := Finset.card_le_card hsub_b
      rw [Finset.card_erase_of_mem hbX', hcard3] at hc
      exact hc
    omega
  · have hb_rest : b ∈ strictOut T.rel a \ X' := Finset.mem_sdiff.mpr ⟨hb, hbX'⟩
    obtain ⟨x, hx⟩ := hX'ne
    have hxb_ne : x ≠ b := fun h => hbX' (h ▸ hx)
    have hxb : T.rel x b := hbeats_rest x hx b hb_rest
    have hbx : T.rel b x := hsrc x (hX' hx) hxb_ne
    exact ((hT b x hxb_ne.symm).mp hbx) hxb

/-- Mode-1 switch: if `d^+(v₀) = δ ∈ {3, 4}` and some `X ⊆ N^+(v₀)` has `|X| = 3`, `|Y| = 2`,
then any `a ∈ X` satisfies `HallAt T a`. -/
private lemma hallAt_of_mode1 {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T.rel v₀).card ≤ (strictOut T.rel v).card)
    (hd_le : (strictOut T.rel v₀).card ≤ 4)
    {X : Finset V} (hX : X ⊆ strictOut T.rel v₀)
    (hX3 : X.card = 3) (hY2 : (fwdInNbhd T v₀ X).card = 2) :
    ∃ a : V, HallAt T a := by
  classical
  set δ := (strictOut T.rel v₀).card
  set Y := fwdInNbhd T v₀ X
  set Z := strictIn T.rel v₀ \ Y
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  have hδ_ge : 3 ≤ δ := by
    have := Finset.card_le_card hX
    omega
  have heq : 2 * Y.card = X.card + 1 := by omega
  obtain ⟨hdegX, hX_rest, hX_Y, hintX⟩ :=
    minOutDeg_arcCount_eq_characterization hT hmin hX hXne heq
  -- Pick any `a ∈ X`; since `d_X^+(a) = 1`, `a` has a unique out-neighbor `b ∈ X` and third
  -- vertex `c ∈ X` with `b → c → a`.
  obtain ⟨a, haX⟩ := hXne
  have ha_deg : (strictOut T.rel a).card = δ := hdegX a haX
  have hmin_a : ∀ v : V, (strictOut T.rel a).card ≤ (strictOut T.rel v).card := by
    intro v; rw [ha_deg]; exact hmin v
  have ha_int : (strictOut T.rel a ∩ X).card = 1 := by
    have h := hintX a haX; rw [hX3, hY2] at h; omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp ha_int
  have hb_mem : b ∈ strictOut T.rel a ∩ X := hb_eq.symm ▸ Finset.mem_singleton_self b
  have hbX : b ∈ X := (Finset.mem_inter.mp hb_mem).2
  have hab : b ≠ a ∧ T.rel a b := (Finset.mem_filter.mp (Finset.mem_inter.mp hb_mem).1).2
  have hb_int : (strictOut T.rel b ∩ X).card = 1 := by
    have h := hintX b hbX; rw [hX3, hY2] at h; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hb_int
  have hc_mem : c ∈ strictOut T.rel b ∩ X := hc_eq.symm ▸ Finset.mem_singleton_self c
  have hcX : c ∈ X := (Finset.mem_inter.mp hc_mem).2
  have hbc : c ≠ b ∧ T.rel b c := (Finset.mem_filter.mp (Finset.mem_inter.mp hc_mem).1).2
  have hca_ne : c ≠ a := by
    intro hEq; rw [hEq] at hbc
    exact ((hT a b hab.1.symm).mp hab.2) hbc.2
  have hca : T.rel c a := by
    by_contra hnca
    have hac : T.rel a c := (hT a c hca_ne.symm).mpr hnca
    have hc_in : c ∈ strictOut T.rel a ∩ X :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hca_ne, hac⟩, hcX⟩
    rw [hb_eq, Finset.mem_singleton] at hc_in
    exact hbc.1 hc_in
  -- Identify `N^+(a) = {b} ∪ (N^+(v₀) \ X) ∪ Y`.
  have ha_out_eq : strictOut T.rel a = {b} ∪ (strictOut T.rel v₀ \ X) ∪ Y := by
    ext w
    constructor
    · intro hw
      have hsub := strictOut_subset_partition hT v₀ hX haX hw
      rcases Finset.mem_union.mp hsub with h1 | hY
      · rcases Finset.mem_union.mp h1 with hInX | hRest
        · rw [hb_eq] at hInX
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hInX)
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_inter.mp hRest).2)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp hY).2
    · intro hw
      rcases Finset.mem_union.mp hw with h1 | hwY
      · rcases Finset.mem_union.mp h1 with hwb | hwR
        · rw [Finset.mem_singleton.mp hwb]
          exact (Finset.mem_inter.mp hb_mem).1
        · have hwa : w ≠ a := fun h => (Finset.mem_sdiff.mp hwR).2 (h ▸ haX)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwa, hX_rest a haX w hwR⟩
      · have hwa : w ≠ a := by
          intro hEq; subst hEq
          have hwIn := (Finset.mem_filter.mp hwY).1
          have hwOut := hX haX
          exact ((hT v₀ w (Finset.mem_filter.mp hwOut).2.1.symm).mp
            (Finset.mem_filter.mp hwOut).2.2) (Finset.mem_filter.mp hwIn).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwa, hX_Y a haX w hwY⟩
  -- `b` is a source of `N^+(a)`!
  have hb_src : ∀ w ∈ strictOut T.rel a, w ≠ b → T.rel b w := by
    intro w hw hwb
    rw [ha_out_eq] at hw
    rcases Finset.mem_union.mp hw with h1 | hwY
    · rcases Finset.mem_union.mp h1 with hEq | hwR
      · exact False.elim (hwb (Finset.mem_singleton.mp hEq))
      · exact hX_rest b hbX w hwR
    · exact hX_Y b hbX w hwY
  -- Inside `Y` (`|Y| = 2`), pick the sink `y₂` beaten by the other vertex `y₁ ∈ Y`.
  obtain ⟨y₁, y₂, hy₁₂, hY_eq⟩ := Finset.card_eq_two.mp hY2
  have hsinkY : ∃ y ∈ Y, ∃ y' ∈ Y, y' ≠ y ∧ T.rel y' y := by
    have hy₁Y : y₁ ∈ Y := hY_eq.symm ▸ Finset.mem_insert_self y₁ {y₂}
    have hy₂Y : y₂ ∈ Y :=
      hY_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
    by_cases h12 : T.rel y₁ y₂
    · exact ⟨y₂, hy₂Y, y₁, hy₁Y, hy₁₂, h12⟩
    · exact ⟨y₁, hy₁Y, y₂, hy₂Y, hy₁₂.symm, (hT y₂ y₁ hy₁₂.symm).mpr h12⟩
  obtain ⟨y₂, hy₂Y, y₁, hy₁Y, hy₁₂, hy₁y₂⟩ := hsinkY
  -- Every out-neighbor of `y₂` lies in `{v₀} ∪ (N^+(v₀) \ X) ∪ (N^+(y₂) ∩ Z)`.
  have hy₂_out_sub :
      strictOut T.rel y₂ ⊆ {v₀} ∪ (strictOut T.rel v₀ \ X) ∪ (strictOut T.rel y₂ ∩ Z) := by
    intro w hw
    have hwy₂ := (Finset.mem_filter.mp hw).2
    by_cases hwv₀ : w = v₀
    · subst hwv₀
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · by_cases hwOut : w ∈ strictOut T.rel v₀
      · have hwNotX : w ∉ X := fun hwX =>
          ((hT w y₂ hwy₂.1).mp (hX_Y w hwX y₂ hy₂Y)) hwy₂.2
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwOut, hwNotX⟩))
      · have hwIn : w ∈ strictIn T.rel v₀ := by
          have hnv₀w : ¬ T.rel v₀ w := fun h =>
            hwOut (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, h⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, (hT w v₀ hwv₀).mpr hnv₀w⟩
        have hwNotY : w ∉ Y := by
          intro hwY
          have hw_or : w = y₁ ∨ w = y₂ := by
            have hsub2 : ({y₁, y₂} : Finset V) ⊆ Y := by
              intro u hu
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hy₁Y
              · rw [Finset.mem_singleton.mp hu']; exact hy₂Y
            have hcard2 : ({y₁, y₂} : Finset V).card = 2 := Finset.card_pair hy₁₂
            have hEqY : ({y₁, y₂} : Finset V) = Y :=
              Finset.eq_of_subset_of_card_le hsub2 (by omega)
            rw [← hEqY] at hwY
            simpa using hwY
          rcases hw_or with hEq | hEq
          · rw [hEq] at hwy₂
            exact ((hT y₁ y₂ hy₁₂).mp hy₁y₂) hwy₂.2
          · exact hwy₂.1 hEq
        exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwIn, hwNotY⟩⟩)
  have hy₂Z_ge2 : 2 ≤ (strictOut T.rel y₂ ∩ Z).card := by
    have hcard_le := Finset.card_le_card hy₂_out_sub
    have hu1 := Finset.card_union_le ({v₀} ∪ (strictOut T.rel v₀ \ X)) (strictOut T.rel y₂ ∩ Z)
    have hu2 := Finset.card_union_le ({v₀} : Finset V) (strictOut T.rel v₀ \ X)
    have hrest : (strictOut T.rel v₀ \ X).card = δ - 3 := by
      rw [Finset.card_sdiff_of_subset hX, hX3]
    have hmin_y₂ : δ ≤ (strictOut T.rel y₂).card := hmin y₂
    simp only [Finset.card_singleton] at hu2
    omega
  -- Verify `HallAt T a`!
  refine ⟨a, fun X' hX' => ?_⟩
  by_cases hX'ne : X'.Nonempty
  · have hle_δ : X'.card ≤ δ := by rw [← ha_deg]; exact Finset.card_le_card hX'
    have hlb := minOutDeg_arcCount_lowerBound hT hmin_a hX' hX'ne
    by_cases hlt3 : X'.card ≤ 2
    · omega
    · by_cases hEq3 : X'.card = 3 ∧ δ = 4
      · rw [hEq3.1]
        have hb_out_a : b ∈ strictOut T.rel a := (Finset.mem_inter.mp hb_mem).1
        exact no_size3_hall_fail_of_source hT hmin_a hb_out_a hb_src hX' hEq3.1
      · -- Here `X'.card = δ`, so `X' = strictOut T.rel a`!
        have hX'_eq : X' = strictOut T.rel a :=
          Finset.eq_of_subset_of_card_le hX' (by omega)
        rw [hX'_eq, ha_deg]
        -- Show `{c, v₀} ∪ (N^+(y₂) ∩ Z) ⊆ fwdInNbhd T a (strictOut T.rel a)` and has card ≥ 4 ≥ δ.
        have hc_in : c ∈ fwdInNbhd T a (strictOut T.rel a) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hca_ne, hca⟩,
            ⟨b, (Finset.mem_inter.mp hb_mem).1, hbc.2⟩⟩
        have hav₀ : a ≠ v₀ ∧ T.rel v₀ a := (Finset.mem_filter.mp (hX haX)).2
        have hy₂_out_a : y₂ ∈ strictOut T.rel a := by
          rw [ha_out_eq]; exact Finset.mem_union_right _ hy₂Y
        have hv₀_in : v₀ ∈ fwdInNbhd T a (strictOut T.rel a) := by
          have hy₂v₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₂Y).1).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hav₀.1.symm, hav₀.2⟩,
              ⟨y₂, hy₂_out_a, hy₂v₀.2⟩⟩
        have hZ_sub : strictOut T.rel y₂ ∩ Z ⊆ fwdInNbhd T a (strictOut T.rel a) := by
          intro z hz
          have hz_out := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
          have hzZ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).2
          have hz_ne_a : z ≠ a := by
            intro hEq; subst hEq
            exact ((hT v₀ z hav₀.1.symm).mp hav₀.2) (Finset.mem_filter.mp hzZ.1).2.2
          have hnaz : ¬ T.rel a z := fun haz =>
            hzZ.2 (Finset.mem_filter.mpr ⟨hzZ.1, ⟨a, haX, haz⟩⟩)
          have hza : T.rel z a := (hT z a hz_ne_a).mpr hnaz
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_ne_a, hza⟩, ⟨y₂, hy₂_out_a, hz_out.2⟩⟩
        have hcv₀ : c ≠ v₀ := (Finset.mem_filter.mp (hX hcX)).2.1
        have hdisj : Disjoint ({c, v₀} : Finset V) (strictOut T.rel y₂ ∩ Z) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have huIn := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).1
          have huIn' := (Finset.mem_filter.mp huIn).2
          rcases Finset.mem_insert.mp hu1 with rfl | hu1'
          · have hcOut := (Finset.mem_filter.mp (hX hcX)).2
            exact ((hT v₀ u hcOut.1.symm).mp hcOut.2) huIn'.2
          · rw [Finset.mem_singleton.mp hu1'] at huIn'
            exact huIn'.1 rfl
        have hsub_all : ({c, v₀} : Finset V) ∪ (strictOut T.rel y₂ ∩ Z) ⊆
            fwdInNbhd T a (strictOut T.rel a) := by
          refine Finset.union_subset ?_ hZ_sub
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hc_in
          · rw [Finset.mem_singleton.mp hu']; exact hv₀_in
        have hcard_all := Finset.card_le_card hsub_all
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hcv₀] at hcard_all
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX'ne]
    simp

/-- Mode-2 switch: if `d^+(v₀) = 4`, `X = N^+(v₀)`, and `|Y| = 3`, then there exist `x₁, x₂ ∈ X`
with `d_X^+(x₁) = d_X^+(x₂) = 1` and `x₁ → x₂`, and `HallAt T x₁` holds. -/
private lemma hallAt_of_mode2 {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {v₀ : V}
    (hmin : ∀ v : V, (strictOut T.rel v₀).card ≤ (strictOut T.rel v).card)
    (hd4 : (strictOut T.rel v₀).card = 4)
    (hY3 : (fwdInNbhd T v₀ (strictOut T.rel v₀)).card = 3) :
    ∃ u : V, HallAt T u := by
  classical
  set X := strictOut T.rel v₀
  set Y := fwdInNbhd T v₀ X
  set Z := strictIn T.rel v₀ \ Y
  have hXsub : X ⊆ strictOut T.rel v₀ := Finset.Subset.refl _
  -- Step 1: Every `x ∈ X` has `d^+(x) = d_X^+(x) + |N^+(x) ∩ Y|` and hence `d_X^+(x) ≥ 1`.
  have hpartX : ∀ x ∈ X, (strictOut T.rel x).card =
      (strictOut T.rel x ∩ X).card + (strictOut T.rel x ∩ Y).card := by
    intro x hx
    have h := strictOut_card_eq_three_parts hT v₀ hXsub hx
    rw [show strictOut T.rel v₀ \ X = ∅ from Finset.sdiff_self X] at h
    simp only [Finset.inter_empty, Finset.card_empty, add_zero] at h
    exact h
  have hdX_ge1 : ∀ x ∈ X, 1 ≤ (strictOut T.rel x ∩ X).card := by
    intro x hx
    have hp := hpartX x hx
    have h4 : 4 ≤ (strictOut T.rel x).card := by rw [← hd4]; exact hmin x
    have hle3 : (strictOut T.rel x ∩ Y).card ≤ 3 := by
      rw [← hY3]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  -- Step 2: `∑ x ∈ X, d_X^+(x) = 6`, so `e(X, Y) ≥ 10` and `e(Y, X) ≤ 2`.
  have hsum_dX : ∑ x ∈ X, (strictOut T.rel x ∩ X).card = 6 := by
    have h2 := two_mul_sum_out_in_subset hT X
    rw [hd4] at h2
    omega
  have heXY_ge10 : 10 ≤ ∑ x ∈ X, (strictOut T.rel x ∩ Y).card := by
    have hsum_ge16 : 16 ≤ ∑ x ∈ X, (strictOut T.rel x).card := by
      calc
        16 = ∑ _x ∈ X, 4 := by simp [hd4]
        _ ≤ ∑ x ∈ X, (strictOut T.rel x).card :=
          Finset.sum_le_sum (fun x _ => by rw [← hd4]; exact hmin x)
    have hsum_eq : ∑ x ∈ X, (strictOut T.rel x).card =
        (∑ x ∈ X, (strictOut T.rel x ∩ X).card) + ∑ x ∈ X, (strictOut T.rel x ∩ Y).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x hx => hpartX x hx)
    omega
  -- Double counting `e(X, Y) + e(Y, X) = 12`.
  have hXY_tot :
      (∑ x ∈ X, (strictOut T.rel x ∩ Y).card) + (∑ y ∈ Y, (strictOut T.rel y ∩ X).card) = 12 := by
    have hdisjXY : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro u huX huY
      have h1 := (Finset.mem_filter.mp huX).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp huY).1).2
      exact ((hT v₀ u h1.1.symm).mp h1.2) h2.2
    have h1 : ∑ x ∈ X, (strictOut T.rel x ∩ Y).card =
        ((X ×ˢ Y).filter (fun p => T.rel p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y
      simp only [Finset.mem_inter, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hxy⟩, hyY⟩; exact ⟨hyY, hxy⟩
      · rintro ⟨hyY, hxy⟩
        have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hdisjXY hx (h ▸ hyY)
        exact ⟨⟨hyx, hxy⟩, hyY⟩
    have h2 : ∑ y ∈ Y, (strictOut T.rel y ∩ X).card =
        ((X ×ˢ Y).filter (fun p => ¬ T.rel p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_inter, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hxy, hyx⟩, hxX⟩
        exact ⟨hxX, (hT y x hxy.symm).mp hyx⟩
      · rintro ⟨hxX, hnxy⟩
        have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisjXY hxX (h ▸ hy)
        exact ⟨⟨hxy, (hT y x hxy.symm).mpr hnxy⟩, hxX⟩
    rw [h1, h2, card_filter_add_card_filter_not, Finset.card_product, hd4, hY3]
  -- Step 3: Summing `d^+(y)` over `Y` gives `e(Y, Z) ≥ 4`, hence `|N^+(Y) ∩ Z| ≥ 2`.
  have hY_part : ∀ y ∈ Y, (strictOut T.rel y).card ≤
      (strictOut T.rel y ∩ Y).card + 1 + (strictOut T.rel y ∩ X).card +
        (strictOut T.rel y ∩ Z).card := by
    intro y hy
    have hsub : strictOut T.rel y ⊆
        (strictOut T.rel y ∩ Y) ∪ {v₀} ∪ (strictOut T.rel y ∩ X) ∪ (strictOut T.rel y ∩ Z) := by
      intro w hw
      have hwy := (Finset.mem_filter.mp hw).2
      by_cases hwv₀ : w = v₀
      · subst hwv₀
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      · by_cases hwX : w ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwX⟩))
        · have hwIn : w ∈ strictIn T.rel v₀ := by
            have hnv₀w : ¬ T.rel v₀ w := fun h =>
              hwX (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, h⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv₀, (hT w v₀ hwv₀).mpr hnv₀w⟩
          by_cases hwY : w ∈ Y
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwY⟩)))
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hw, Finset.mem_sdiff.mpr ⟨hwIn, hwY⟩⟩)
    calc
      (strictOut T.rel y).card
          ≤ ((strictOut T.rel y ∩ Y) ∪ {v₀} ∪ (strictOut T.rel y ∩ X) ∪
              (strictOut T.rel y ∩ Z)).card := Finset.card_le_card hsub
      _ ≤ ((strictOut T.rel y ∩ Y) ∪ {v₀} ∪ (strictOut T.rel y ∩ X)).card +
            (strictOut T.rel y ∩ Z).card := Finset.card_union_le _ _
      _ ≤ ((strictOut T.rel y ∩ Y) ∪ {v₀}).card + (strictOut T.rel y ∩ X).card +
            (strictOut T.rel y ∩ Z).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (strictOut T.rel y ∩ Y).card + 1 + (strictOut T.rel y ∩ X).card +
            (strictOut T.rel y ∩ Z).card := by
        have h1 := Finset.card_union_le (strictOut T.rel y ∩ Y) {v₀}
        simp only [Finset.card_singleton] at h1
        omega
  have hsum_YZ_ge4 : 4 ≤ ∑ y ∈ Y, (strictOut T.rel y ∩ Z).card := by
    have hsumY_ge12 : 12 ≤ ∑ y ∈ Y, (strictOut T.rel y).card := by
      calc
        12 = ∑ _y ∈ Y, 4 := by simp [hY3]
        _ ≤ ∑ y ∈ Y, (strictOut T.rel y).card :=
          Finset.sum_le_sum (fun y _ => by rw [← hd4]; exact hmin y)
    have hsum_dY : ∑ y ∈ Y, (strictOut T.rel y ∩ Y).card = 3 := by
      have h2 := two_mul_sum_out_in_subset hT Y
      rw [hY3] at h2
      omega
    have hle := Finset.sum_le_sum hY_part
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hY3] at hle
    omega
  set YZ := Z.filter (fun z => ∃ y ∈ Y, T.rel y z)
  have hYZ_ge2 : 2 ≤ YZ.card := by
    have hle_YZ : ∑ y ∈ Y, (strictOut T.rel y ∩ Z).card ≤ 3 * YZ.card := by
      calc
        ∑ y ∈ Y, (strictOut T.rel y ∩ Z).card
            ≤ ∑ _y ∈ Y, YZ.card := by
          refine Finset.sum_le_sum (fun y hy => Finset.card_le_card (fun z hz => ?_))
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_inter.mp hz).2,
              ⟨y, hy, (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2.2⟩⟩
        _ = 3 * YZ.card := by simp [hY3]
    omega
  -- Step 4: Since `|X| = 4`, `d_X^+(x) ≥ 1`, and `∑ d_X^+ = 6`, at least 2 vertices in `X`
  -- have `d_X^+(x) = 1`.
  set X1 := X.filter (fun x => (strictOut T.rel x ∩ X).card = 1)
  have hX1_ge2 : 2 ≤ X1.card := by
    by_contra hlt2
    push Not at hlt2
    have hsum_ge7 : 7 ≤ ∑ x ∈ X, (strictOut T.rel x ∩ X).card := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not X
        (fun x => (strictOut T.rel x ∩ X).card = 1)
        (fun x => (strictOut T.rel x ∩ X).card)).symm
      have hge2_rest : ∀ x ∈ X.filter (fun x => ¬ (strictOut T.rel x ∩ X).card = 1),
          2 ≤ (strictOut T.rel x ∩ X).card := by
        intro x hx
        have hxX := (Finset.mem_filter.mp hx).1
        have hne1 := (Finset.mem_filter.mp hx).2
        have hge1 := hdX_ge1 x hxX
        omega
      have h1 : ∑ x ∈ X1, (strictOut T.rel x ∩ X).card = X1.card := by
        calc
          ∑ x ∈ X1, (strictOut T.rel x ∩ X).card = ∑ _x ∈ X1, 1 :=
            Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
          _ = X1.card := by simp
      have h2 : 2 * (X.filter (fun x => ¬ (strictOut T.rel x ∩ X).card = 1)).card ≤
          ∑ x ∈ X.filter (fun x => ¬ (strictOut T.rel x ∩ X).card = 1),
            (strictOut T.rel x ∩ X).card := by
        calc
          2 * (X.filter (fun x => ¬ (strictOut T.rel x ∩ X).card = 1)).card
              = ∑ _x ∈ X.filter (fun x => ¬ (strictOut T.rel x ∩ X).card = 1), 2 := by
            simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum hge2_rest
      have htot := card_filter_add_card_filter_not
        (s := X) (p := fun x => (strictOut T.rel x ∩ X).card = 1)
      rw [hd4] at htot
      change X1.card + (X.filter (fun x => ¬ (strictOut T.rel x ∩ X).card = 1)).card = 4 at htot
      rw [hsplit]
      change 7 ≤ (∑ x ∈ X1, (strictOut T.rel x ∩ X).card) +
        ∑ x ∈ X.filter (fun x => ¬ (strictOut T.rel x ∩ X).card = 1),
          (strictOut T.rel x ∩ X).card
      rw [h1]
      omega
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < X1.card)
  -- Orient `{u₁, u₂}` so `x₁ → x₂` with both in `X1`.
  have hpair : ∃ x₁ ∈ X1, ∃ x₂ ∈ X1, x₁ ≠ x₂ ∧ T.rel x₁ x₂ := by
    by_cases h12 : T.rel u₁ u₂
    · exact ⟨u₁, hu₁, u₂, hu₂, hu₁₂, h12⟩
    · exact ⟨u₂, hu₂, u₁, hu₁, hu₁₂.symm, (hT u₂ u₁ hu₁₂.symm).mpr h12⟩
  obtain ⟨x₁, hx₁X1, x₂, hx₂X1, hx₁₂, hx₁x₂⟩ := hpair
  have hx₁X : x₁ ∈ X := (Finset.mem_filter.mp hx₁X1).1
  have hx₂X : x₂ ∈ X := (Finset.mem_filter.mp hx₂X1).1
  have hdX₁ : (strictOut T.rel x₁ ∩ X).card = 1 := (Finset.mem_filter.mp hx₁X1).2
  have hdX₂ : (strictOut T.rel x₂ ∩ X).card = 1 := (Finset.mem_filter.mp hx₂X1).2
  -- Both `x₁` and `x₂` have `d^+ = 4` and beat all of `Y`.
  have hdeg₁ : (strictOut T.rel x₁).card = 4 := by
    have hp := hpartX x₁ hx₁X
    have h4 : 4 ≤ (strictOut T.rel x₁).card := by rw [← hd4]; exact hmin x₁
    have hle3 : (strictOut T.rel x₁ ∩ Y).card ≤ 3 := by
      rw [← hY3]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hx₁_Y_card : (strictOut T.rel x₁ ∩ Y).card = Y.card := by
    have hp := hpartX x₁ hx₁X; omega
  have hx₁_Y : ∀ y ∈ Y, T.rel x₁ y := by
    intro y hy
    have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hx₁_Y_card.ge
    have hy' : y ∈ strictOut T.rel x₁ ∩ Y := hEq.symm ▸ hy
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy').1).2.2
  have hx₂_Y_card : (strictOut T.rel x₂ ∩ Y).card = Y.card := by
    have hp := hpartX x₂ hx₂X
    have h4 : 4 ≤ (strictOut T.rel x₂).card := by rw [← hd4]; exact hmin x₂
    have hle3 : (strictOut T.rel x₂ ∩ Y).card ≤ 3 := by
      rw [← hY3]; exact Finset.card_le_card Finset.inter_subset_right
    omega
  have hx₂_Y : ∀ y ∈ Y, T.rel x₂ y := by
    intro y hy
    have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hx₂_Y_card.ge
    have hy' : y ∈ strictOut T.rel x₂ ∩ Y := hEq.symm ▸ hy
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy').1).2.2
  -- Identify `N^+(x₁) ∩ X = {x₂}` and `N^+(x₁) = {x₂} ∪ Y`, so `x₂` is a source of `N^+(x₁)`!
  have hx₂_in_x₁X : x₂ ∈ strictOut T.rel x₁ ∩ X :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hx₁₂.symm, hx₁x₂⟩, hx₂X⟩
  have hx₁X_eq : strictOut T.rel x₁ ∩ X = {x₂} := by
    have hsub : ({x₂} : Finset V) ⊆ strictOut T.rel x₁ ∩ X :=
      Finset.singleton_subset_iff.mpr hx₂_in_x₁X
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hdX₁])).symm
  have hx₁_out_eq : strictOut T.rel x₁ = {x₂} ∪ Y := by
    ext w
    constructor
    · intro hw
      have hsub := strictOut_subset_partition hT v₀ hXsub hx₁X hw
      rw [show strictOut T.rel v₀ \ X = ∅ from Finset.sdiff_self X] at hsub
      simp only [Finset.inter_empty, Finset.union_empty] at hsub
      rcases Finset.mem_union.mp hsub with h1 | h2
      · rw [hx₁X_eq] at h1; exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2
    · intro hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · rw [Finset.mem_singleton.mp h1]; exact (Finset.mem_inter.mp hx₂_in_x₁X).1
      · have hwx₁ : w ≠ x₁ := by
          intro hEq; subst hEq
          have h1 := (Finset.mem_filter.mp hx₁X).2
          have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          exact ((hT v₀ w h1.1.symm).mp h1.2) h2'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwx₁, hx₁_Y w h2⟩
  have hx₂_src : ∀ w ∈ strictOut T.rel x₁, w ≠ x₂ → T.rel x₂ w := by
    intro w hw hwx₂
    rw [hx₁_out_eq] at hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact False.elim (hwx₂ (Finset.mem_singleton.mp h1))
    · exact hx₂_Y w h2
  -- Pick the unique out-neighbor `x₃ ∈ N^+(x₂) ∩ X`; since `x₃ ∉ {x₁, x₂}`, `x₃ ∈ N^-(x₁)`!
  obtain ⟨x₃, hx₃_eq⟩ := Finset.card_eq_one.mp hdX₂
  have hx₃_mem : x₃ ∈ strictOut T.rel x₂ ∩ X := hx₃_eq.symm ▸ Finset.mem_singleton_self x₃
  have hx₃X : x₃ ∈ X := (Finset.mem_inter.mp hx₃_mem).2
  have hx₂x₃ : x₃ ≠ x₂ ∧ T.rel x₂ x₃ := (Finset.mem_filter.mp (Finset.mem_inter.mp hx₃_mem).1).2
  have hx₃_ne_x₁ : x₃ ≠ x₁ := by
    intro hEq; rw [hEq] at hx₂x₃
    exact ((hT x₁ x₂ hx₁₂).mp hx₁x₂) hx₂x₃.2
  have hx₃x₁ : T.rel x₃ x₁ := by
    by_contra hnx₃x₁
    have hx₁x₃ : T.rel x₁ x₃ := (hT x₁ x₃ hx₃_ne_x₁.symm).mpr hnx₃x₁
    have hmem : x₃ ∈ strictOut T.rel x₁ ∩ X :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₃, hx₃_ne_x₁, hx₁x₃⟩, hx₃X⟩
    rw [hx₁X_eq, Finset.mem_singleton] at hmem
    exact hx₂x₃.1 hmem
  -- Check `HallAt T x₁`!
  have hmin_x₁ : ∀ v : V, (strictOut T.rel x₁).card ≤ (strictOut T.rel v).card := by
    intro v; rw [hdeg₁, ← hd4]; exact hmin v
  refine ⟨x₁, fun X' hX' => ?_⟩
  by_cases hX'ne : X'.Nonempty
  · have hle4 : X'.card ≤ 4 := by rw [← hdeg₁]; exact Finset.card_le_card hX'
    have hlb := minOutDeg_arcCount_lowerBound hT hmin_x₁ hX' hX'ne
    by_cases hlt3 : X'.card ≤ 2
    · omega
    · by_cases hEq3 : X'.card = 3
      · rw [hEq3]
        exact no_size3_hall_fail_of_source hT hmin_x₁
          (Finset.mem_inter.mp hx₂_in_x₁X).1 hx₂_src hX' hEq3
      · have hX'_eq : X' = strictOut T.rel x₁ :=
          Finset.eq_of_subset_of_card_le hX' (by omega)
        rw [hX'_eq, hdeg₁]
        have hx₃_in : x₃ ∈ fwdInNbhd T x₁ (strictOut T.rel x₁) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x₃, hx₃_ne_x₁, hx₃x₁⟩,
              ⟨x₂, (Finset.mem_inter.mp hx₂_in_x₁X).1, hx₂x₃.2⟩⟩
        obtain ⟨y₀, hy₀Y⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
        have hy₀_out : y₀ ∈ strictOut T.rel x₁ := by
          rw [hx₁_out_eq]; exact Finset.mem_union_right _ hy₀Y
        have hx₁v₀ := (Finset.mem_filter.mp hx₁X).2
        have hv₀_in : v₀ ∈ fwdInNbhd T x₁ (strictOut T.rel x₁) := by
          have hy₀v₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₀Y).1).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hx₁v₀.1.symm, hx₁v₀.2⟩,
              ⟨y₀, hy₀_out, hy₀v₀.2⟩⟩
        have hYZ_sub : YZ ⊆ fwdInNbhd T x₁ (strictOut T.rel x₁) := by
          intro z hz
          obtain ⟨hzZ, y, hyY, hyz⟩ := Finset.mem_filter.mp hz
          have hzZ' := Finset.mem_sdiff.mp hzZ
          have hzx₁_ne : z ≠ x₁ := by
            intro hEq; subst hEq
            exact ((hT v₀ z hx₁v₀.1.symm).mp hx₁v₀.2) (Finset.mem_filter.mp hzZ'.1).2.2
          have hnx₁z : ¬ T.rel x₁ z := fun h =>
            hzZ'.2 (Finset.mem_filter.mpr ⟨hzZ'.1, ⟨x₁, hx₁X, h⟩⟩)
          have hzx₁ : T.rel z x₁ := (hT z x₁ hzx₁_ne).mpr hnx₁z
          have hy_out : y ∈ strictOut T.rel x₁ := by
            rw [hx₁_out_eq]; exact Finset.mem_union_right _ hyY
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx₁_ne, hzx₁⟩, ⟨y, hy_out, hyz⟩⟩
        have hx₃v₀ : x₃ ≠ v₀ := (Finset.mem_filter.mp hx₃X).2.1
        have hdisj : Disjoint ({x₃, v₀} : Finset V) YZ := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have huIn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).1
          have huIn' := (Finset.mem_filter.mp huIn).2
          rcases Finset.mem_insert.mp hu1 with rfl | hu1'
          · have hx₃Out := (Finset.mem_filter.mp hx₃X).2
            exact ((hT v₀ u hx₃Out.1.symm).mp hx₃Out.2) huIn'.2
          · rw [Finset.mem_singleton.mp hu1'] at huIn'
            exact huIn'.1 rfl
        have hsub_all : ({x₃, v₀} : Finset V) ∪ YZ ⊆ fwdInNbhd T x₁ (strictOut T.rel x₁) := by
          refine Finset.union_subset ?_ hYZ_sub
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hx₃_in
          · rw [Finset.mem_singleton.mp hu']; exact hv₀_in
        have hcard_all := Finset.card_le_card hsub_all
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hx₃v₀] at hcard_all
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX'ne]
    simp

/-- **Theorem 1A (`minOutDeg_le_four_exists_t1_matching`):**
Every finite tournament `T` with `∃ v₀, |N^+(v₀)| ≤ 4` has a vertex `u` admitting an injective
forward matching `φ : N^+(u) ↪ N^-(u)` along arcs of `T`. -/
theorem minOutDeg_le_four_exists_t1_matching {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} (hT : IsTournament T)
    (hδ : ∃ v₀ : V, (strictOut T.rel v₀).card ≤ 4) :
    ∃ u : V, ∃ φ : {b : V // b ∈ strictOut T.rel u} → V,
      Function.Injective φ ∧
      ∀ b : {b : V // b ∈ strictOut T.rel u}, φ b ∈ strictIn T.rel u ∧ T.rel b.1 (φ b) := by
  classical
  -- First obtain a vertex `u` satisfying `HallAt T u`.
  have hHall_ex : ∃ u : V, HallAt T u := by
    obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun v => (strictOut T.rel v).card) Finset.univ_nonempty
    have hmin : ∀ v : V, (strictOut T.rel v₀).card ≤ (strictOut T.rel v).card :=
      fun v => hv₀_min v (Finset.mem_univ v)
    obtain ⟨v₁, hv₁⟩ := hδ
    have hd_le : (strictOut T.rel v₀).card ≤ 4 := le_trans (hmin v₁) hv₁
    by_cases hH : HallAt T v₀
    · exact ⟨v₀, hH⟩
    · simp only [HallAt] at hH
      push Not at hH
      obtain ⟨X, hX, hlt⟩ := hH
      have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
      have hlb := minOutDeg_arcCount_lowerBound hT hmin hX hXne
      have hXle : X.card ≤ (strictOut T.rel v₀).card := Finset.card_le_card hX
      by_cases hX3 : X.card = 3
      · have hY2 : (fwdInNbhd T v₀ X).card = 2 := by omega
        exact hallAt_of_mode1 hT hmin hd_le hX hX3 hY2
      · have hX4 : X.card = 4 := by omega
        have hd4 : (strictOut T.rel v₀).card = 4 := by omega
        have hXeq : X = strictOut T.rel v₀ := Finset.eq_of_subset_of_card_le hX (by omega)
        have hY3 : (fwdInNbhd T v₀ (strictOut T.rel v₀)).card = 3 := by rw [← hXeq]; omega
        exact hallAt_of_mode2 hT hmin hd4 hY3
  obtain ⟨u, hu⟩ := hHall_ex
  let t : {b : V // b ∈ strictOut T.rel u} → Finset V :=
    fun b => (strictIn T.rel u).filter (fun k => T.rel b.1 k)
  have hhall : ∀ s : Finset {b : V // b ∈ strictOut T.rel u}, s.card ≤ (s.biUnion t).card := by
    intro s
    let X : Finset V := s.image Subtype.val
    have hXsub : X ⊆ strictOut T.rel u := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      exact b.2
    have hXcard : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hbi : s.biUnion t = fwdInNbhd T u X := by
      ext k
      simp only [Finset.mem_biUnion, t, fwdInNbhd, Finset.mem_filter, X, Finset.mem_image]
      constructor
      · rintro ⟨b, hbs, hkIn, hbk⟩
        exact ⟨hkIn, b.1, ⟨b, hbs, rfl⟩, hbk⟩
      · rintro ⟨hkIn, x, ⟨b, hbs, rfl⟩, hbk⟩
        exact ⟨b, hbs, hkIn, hbk⟩
    rw [← hXcard, hbi]
    exact hu X hXsub
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨u, φ, hφ_inj, fun b => ?_⟩
  have hb := Finset.mem_filter.mp (hφ_mem b)
  exact ⟨hb.1, hb.2⟩

/-- **Theorem 1 (FLAGSHIP #1 — `minOutDeg_le_four_singleVertex_T1_univCFZ`):**
Every finite unweighted tournament `T` of ANY order `n` with `∃ v₀, |N^+(v₀)| ≤ 4` admits a single
vertex `u` (`p = e_u`, pure Type-1 Hall matching!) certifying full `UniversalCoupledCFZ T.rel 1`. -/
theorem minOutDeg_le_four_singleVertex_T1_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T)
    (hδ : ∃ v₀ : V, (strictOut T.rel v₀).card ≤ 4) :
    (∃ u : V, Nonempty (HallFlowCert T (fun _ => (1 : ℝ)) (fun v => if v = u then 1 else 0))) ∧
      UniversalCoupledCFZ T.rel (fun _ => (1 : ℝ)) := by
  classical
  obtain ⟨u, φ, hφ_inj, hφ_mem⟩ := minOutDeg_le_four_exists_t1_matching hT hδ
  let p : V → ℝ := fun v => if v = u then 1 else 0
  let f : (V × V) → (V × V) → ℝ := fun ik e =>
    if h : ik.1 = u ∧ e.1 = u ∧ e.2 ∈ strictOut T.rel u then
      if ik.2 = φ ⟨e.2, h.2.2⟩ then 1 else 0
    else 0
  have hcert : HallFlowCert T (fun _ => (1 : ℝ)) p :=
    { f := f
      f_nonneg := fun ik e => by
        dsimp only [f]
        split_ifs <;> norm_num
      supply_le := fun i k _ => by
        by_cases hi : i = u
        · subst hi
          simp only [p, ↓reduceIte, mul_one]
          by_cases hex : ∃ b : {b : V // b ∈ strictOut T.rel i}, φ b = k
          · obtain ⟨b₀, hb₀⟩ := hex
            have hle :
                ∑ e ∈ univGamma T.rel i k, f (i, k) e ≤
                  ∑ e ∈ univGamma T.rel i k, if e = (i, b₀.1) then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum (fun e _ => ?_)
              dsimp only [f]
              split_ifs with h1 h2 h3
              · exact le_rfl
              · exfalso
                apply h3
                have heq : (⟨e.2, h1.2.2⟩ : {b : V // b ∈ strictOut T.rel i}) = b₀ :=
                  hφ_inj (h2.symm.trans hb₀.symm)
                exact Prod.ext h1.2.1 (congrArg Subtype.val heq)
              · norm_num
              · norm_num
              · norm_num
              · norm_num
            refine le_trans hle ?_
            rw [Finset.sum_ite_eq']
            split_ifs <;> norm_num
          · have hzero : ∑ e ∈ univGamma T.rel i k, f (i, k) e = 0 := by
              refine Finset.sum_eq_zero (fun e _ => ?_)
              dsimp only [f]
              split_ifs with h1 h2
              · exact False.elim (hex ⟨⟨e.2, h1.2.2⟩, h2.symm⟩)
              · rfl
              · rfl
            rw [hzero]
            norm_num
        · simp only [p, hi, ↓reduceIte, zero_mul]
          have hzero : ∑ e ∈ univGamma T.rel i k, f (i, k) e = 0 := by
            refine Finset.sum_eq_zero (fun e _ => ?_)
            dsimp only [f]
            rw [dite_eq_right (fun h => hi h.1)]
          rw [hzero]
      demand_ge := fun a b hab hnba => by
        by_cases ha : a = u
        · subst ha
          simp only [p, ↓reduceIte, mul_one]
          have hb_out : b ∈ strictOut T.rel a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm, (hT a b hab).mpr hnba⟩
          let k : V := φ ⟨b, hb_out⟩
          have hk_prop := hφ_mem ⟨b, hb_out⟩
          have hk_in := (Finset.mem_filter.mp hk_prop.1).2
          have hnak : ¬ T.rel a k := (hT k a hk_in.1).mp hk_in.2
          have hmem : (a, k) ∈
              (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2) := by
            simp only [nonArcs, univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and]
            exact ⟨hnak, hab, hnba, Or.inr hk_prop.2⟩
          have hval : f (a, k) (a, b) = 1 := by
            dsimp only [f, k]
            rw [dite_eq_left ⟨rfl, rfl, hb_out⟩, ite_eq_left rfl]
          calc
            (1 : ℝ) = f (a, k) (a, b) := hval.symm
            _ ≤ _ := Finset.single_le_sum (f := fun ik => f ik (a, b))
                (fun ik _ => by dsimp only [f]; split_ifs <;> norm_num) hmem
        · simp only [p, ha, ↓reduceIte, zero_mul]
          exact Finset.sum_nonneg (fun ik _ => by dsimp only [f]; split_ifs <;> norm_num) }
  refine ⟨⟨u, ⟨hcert⟩⟩, ?_⟩
  refine hallFlowCert_implies_universalCoupledCFZ T (fun _ => 1) p
    (fun v => by dsimp only [p]; split_ifs <;> norm_num) ?_ hcert
  have hsum : ∑ i : V, p i = 1 := by
    simp [p]
  linarith

/-- **Corollary 1.2 (`all_unweighted_tournaments_card_le_ten_univCFZ`):**
EVERY finite unweighted tournament on `|V| ≤ 10` vertices satisfies `UniversalCoupledCFZ T.rel 1`
unconditionally (via a single-vertex pure Type-1 Hall matching!). -/
theorem all_unweighted_tournaments_card_le_ten_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T) (hcard : Fintype.card V ≤ 10) :
    UniversalCoupledCFZ T.rel (fun _ => (1 : ℝ)) := by
  have hδ : ∃ v₀ : V, (strictOut T.rel v₀).card ≤ 4 := by
    by_contra hall
    push Not at hall
    have hsum := two_mul_sum_out_in_subset hT (Finset.univ : Finset V)
    have hge5 : ∑ v : V, (strictOut T.rel v ∩ Finset.univ).card ≥ 5 * Fintype.card V := by
      calc
        5 * Fintype.card V = ∑ _v : V, 5 := by simp [Nat.mul_comm]
        _ ≤ ∑ v : V, (strictOut T.rel v ∩ Finset.univ).card := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          rw [Finset.inter_univ]
          exact hall v
    rw [Finset.card_univ] at hsum
    have hn_pos : 0 < Fintype.card V := Fintype.card_pos
    cases hn : Fintype.card V with
    | zero => omega
    | succ k =>
      rw [hn] at hsum hge5 hcard
      simp only [Nat.add_sub_cancel] at hsum
      nlinarith
  exact (minOutDeg_le_four_singleVertex_T1_univCFZ hT hδ).2

end Theorem1MinOutDegLeFour

/-! ## Section 2: Theorem 2 (FLAGSHIP #2) — All-Order Real-Weighted Sink-Arc Cycle & Locally
Out-Sink / Locally Transitive Tournament Closure -/

section Theorem2SinkArcCycle

/-- A directed arc `(u, v)` of `T` is a **sink arc** (`(u, v) ∈ D_sink(T)`) iff `u → v` and
`N^+(u) ∩ N^+(v) = ∅` (equivalently `v` is a sink of `T[N^+(u)]`). -/
def IsSinkArc {V : Type*} (T : ReflRel V) (u v : V) : Prop :=
  u ≠ v ∧ T.rel u v ∧ ∀ x : V, x ≠ u → x ≠ v → T.rel u x → ¬ T.rel v x

/-- A tournament is **locally out-sink** if every nonempty strict out-neighborhood `T[N^+(u)]`
contains a sink. -/
def IsLocallyOutSink {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) : Prop :=
  ∀ u : V, (strictOut T.rel u).Nonempty → ∃ v ∈ strictOut T.rel u, IsSinkArc T u v

/-- A tournament is **locally transitive** if every strict out-neighborhood `T[N^+(u)]` is
transitive. -/
def IsLocallyTransitive {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) : Prop :=
  ∀ u a b c : V, a ∈ strictOut T.rel u → b ∈ strictOut T.rel u → c ∈ strictOut T.rel u →
    T.rel a b → T.rel b c → T.rel a c

/-- Cyclic successor on `Fin L` for `0 < L`. -/
private def cycNext {L : ℕ} (hL : 0 < L) (r : Fin L) : Fin L :=
  ⟨(r.val + 1) % L, Nat.mod_lt _ hL⟩

/-- Cyclic predecessor on `Fin L` for `0 < L`. -/
private def cycPrev {L : ℕ} (hL : 0 < L) (r : Fin L) : Fin L :=
  ⟨(r.val + L - 1) % L, Nat.mod_lt _ hL⟩

private lemma cycNext_cycPrev {L : ℕ} (hL : 0 < L) (r : Fin L) :
    cycNext hL (cycPrev hL r) = r := by
  ext
  dsimp only [cycNext, cycPrev]
  have hr : r.val < L := r.isLt
  by_cases h0 : r.val = 0
  · rw [h0, zero_add]
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (r.val + L - 1) % L = r.val - 1 := by
      have hsplit : r.val + L - 1 = (r.val - 1) + L := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : r.val - 1 + 1 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]

/-- **Theorem 2 (FLAGSHIP #2 — `sinkArcCycle_weighted_univCFZ`):**
If a finite tournament `T` has EITHER a global sink `s` (`strictOut T.rel s = ∅`) OR a directed
cycle `C = (v_0 → v_1 → ⋯ → v_{L-1} → v_0)` in `D_sink(T)`, then there exists a
**weight-independent** probability distribution `p ≥ 0` (`∑ p = 1`) such that for EVERY nonnegative
real weight vector
`w : V → ℝ_{\ge 0}`, `(T, w, p)` admits an explicit pure-Type-2 `HallFlowCert` and hence
satisfies full real-weighted `UniversalCoupledCFZ T.rel w`. -/
theorem sinkArcCycle_weighted_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T)
    (hSinkOrCyc :
      (∃ s : V, strictOut T.rel s = ∅) ∨
      (∃ L : ℕ, ∃ hL : 0 < L, ∃ cyc : Fin L → V, Function.Injective cyc ∧
        ∀ r : Fin L, IsSinkArc T (cyc r) (cyc (cycNext hL r)))) :
    ∃ p : V → ℝ, (∀ v : V, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        Nonempty (HallFlowCert T w p) ∧ UniversalCoupledCFZ T.rel w := by
  classical
  rcases hSinkOrCyc with ⟨s, hs⟩ | ⟨L, hL, cyc, hcyc_inj, hcyc_arc⟩
  · -- Case 1: Global sink `s`: `p = e_s`, zero flow!
    let p : V → ℝ := fun v => if v = s then 1 else 0
    refine ⟨p, fun v => by dsimp only [p]; split_ifs <;> norm_num, by simp [p], fun w hw => ?_⟩
    have hcert : HallFlowCert T w p :=
      { f := fun _ _ => 0
        f_nonneg := fun _ _ => le_rfl
        supply_le := fun i k _ => by
          rw [Finset.sum_const_zero]
          exact mul_nonneg (by dsimp only [p]; split_ifs <;> norm_num) (hw k)
        demand_ge := fun a b hab hnba => by
          by_cases ha : a = s
          · subst ha
            have hb_mem : b ∈ strictOut T.rel a :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm, (hT a b hab).mpr hnba⟩
            rw [hs] at hb_mem
            exact False.elim (Finset.notMem_empty b hb_mem)
          · simp [p, ha] }
    exact ⟨⟨hcert⟩, hallFlowCert_implies_universalCoupledCFZ T w p
      (fun v => by dsimp only [p]; split_ifs <;> norm_num) (by simp [p]) hcert⟩
  · -- Case 2: Directed sink-arc cycle `cyc : Fin L → V`, `p = (1/L) · 1_C`, pure Type-2 cycle flow!
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    let p : V → ℝ := fun v => if ∃ r : Fin L, cyc r = v then (1 : ℝ) / (L : ℝ) else 0
    have hp_nn : ∀ v : V, 0 ≤ p v := fun v => by
      dsimp only [p]; split_ifs <;> positivity
    have hp_sum : ∑ v : V, p v = 1 := by
      have hfilt : (Finset.univ.filter (fun v : V => ∃ r : Fin L, cyc r = v)) =
          Finset.univ.image cyc := by
        ext v; simp
      calc
        ∑ v : V, p v
            = ∑ _v ∈ Finset.univ.filter (fun v : V => ∃ r : Fin L, cyc r = v),
                ((1 : ℝ) / (L : ℝ)) := by
          simp only [p, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        _ = ((Finset.univ.image cyc).card : ℝ) * ((1 : ℝ) / (L : ℝ)) := by
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        _ = (L : ℝ) * ((1 : ℝ) / (L : ℝ)) := by
          rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
        _ = 1 := mul_one_div_cancel hL_pos.ne'
    refine ⟨p, hp_nn, hp_sum, fun w hw => ?_⟩
    let f : (V × V) → (V × V) → ℝ := fun ik e =>
      if ∃ r : Fin L, ik.1 = cyc r ∧ e.1 = cyc (cycNext hL r) ∧ ik.2 = e.2 ∧
          e.2 ≠ e.1 ∧ T.rel e.1 e.2 then
        ((1 : ℝ) / (L : ℝ)) * w e.2
      else 0
    have hf_nn : ∀ ik e : V × V, 0 ≤ f ik e := fun ik e => by
      dsimp only [f]
      split_ifs
      · exact mul_nonneg (by positivity) (hw e.2)
      · exact le_rfl
    have hcert : HallFlowCert T w p :=
      { f := f
        f_nonneg := hf_nn
        supply_le := fun i k _ => by
          by_cases hi : ∃ r : Fin L, cyc r = i
          · obtain ⟨r₀, hr₀⟩ := hi
            have hpi : p i = (1 : ℝ) / (L : ℝ) := by
              dsimp only [p]; rw [ite_eq_left ⟨r₀, hr₀⟩]
            rw [hpi]
            have hle :
                ∑ e ∈ univGamma T.rel i k, f (i, k) e ≤
                  ∑ e ∈ univGamma T.rel i k,
                    if e = (cyc (cycNext hL r₀), k) then ((1 : ℝ) / (L : ℝ)) * w k else 0 := by
              refine Finset.sum_le_sum (fun e _ => ?_)
              dsimp only [f]
              split_ifs with h1 h2
              · subst h2; exact le_rfl
              · exfalso
                apply h2
                obtain ⟨r, hr1, hr2, hr3, _, _⟩ := h1
                have hrr : r = r₀ := hcyc_inj (hr1.symm.trans hr₀.symm)
                subst hrr
                exact Prod.ext hr2 hr3.symm
              · exact mul_nonneg (by positivity) (hw k)
              · exact le_rfl
            refine le_trans hle ?_
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (by positivity) (hw k)
          · have hpi : p i = 0 := by dsimp only [p]; rw [ite_eq_right hi]
            rw [hpi, zero_mul]
            have hzero : ∑ e ∈ univGamma T.rel i k, f (i, k) e = 0 := by
              refine Finset.sum_eq_zero (fun e _ => ?_)
              dsimp only [f]
              rw [ite_eq_right]
              rintro ⟨r, hr1, _⟩
              exact hi ⟨r, hr1.symm⟩
            rw [hzero]
        demand_ge := fun a b hab hnba => by
          by_cases ha : ∃ r : Fin L, cyc r = a
          · obtain ⟨r₁, hr₁⟩ := ha
            have hpa : p a = (1 : ℝ) / (L : ℝ) := by
              dsimp only [p]; rw [ite_eq_left ⟨r₁, hr₁⟩]
            rw [hpa]
            let r₀ : Fin L := cycPrev hL r₁
            have hnext : cyc (cycNext hL r₀) = a := by
              rw [cycNext_cycPrev, hr₁]
            have hsink := hcyc_arc r₀
            rw [hnext] at hsink
            have habT : T.rel a b := (hT a b hab).mpr hnba
            have hbu_ne : b ≠ cyc r₀ := by
              intro hEq; subst hEq
              exact ((hT (cyc r₀) a hsink.1).mp hsink.2.1) habT
            have hnot_ub : ¬ T.rel (cyc r₀) b := fun hub =>
              hsink.2.2 b hbu_ne hab.symm hub habT
            have hmem : (cyc r₀, b) ∈
                (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2) := by
              simp only [nonArcs, univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and]
              exact ⟨hnot_ub, hab, hnba, Or.inl ⟨hsink.2.1, trivial⟩⟩
            have hval : f (cyc r₀, b) (a, b) = ((1 : ℝ) / (L : ℝ)) * w b := by
              dsimp only [f]
              rw [ite_eq_left ⟨r₀, rfl, hnext.symm, rfl, hab.symm, habT⟩]
            calc
              ((1 : ℝ) / (L : ℝ)) * w b = f (cyc r₀, b) (a, b) := hval.symm
              _ ≤ _ := Finset.single_le_sum (f := fun ik => f ik (a, b))
                  (fun ik _ => hf_nn ik (a, b)) hmem
          · have hpa : p a = 0 := by dsimp only [p]; rw [ite_eq_right ha]
            rw [hpa, zero_mul]
            exact Finset.sum_nonneg (fun ik _ => hf_nn ik (a, b)) }
    exact ⟨⟨hcert⟩, hallFlowCert_implies_universalCoupledCFZ T w p hp_nn (by linarith) hcert⟩

/-- Every locally transitive tournament is locally out-sink. -/
theorem locallyTransitive_implies_locallyOutSink {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (hLT : IsLocallyTransitive T) :
    IsLocallyOutSink T := by
  classical
  intro u hne
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image (strictOut T.rel u)
    (fun w => (strictOut T.rel w ∩ strictOut T.rel u).card) hne
  refine ⟨v, hv_mem, ?_⟩
  have hvu := (Finset.mem_filter.mp hv_mem).2
  refine ⟨hvu.1.symm, hvu.2, fun x hxu hxv hux hvx => ?_⟩
  have hx_mem : x ∈ strictOut T.rel u := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, hux⟩
  have hsub : strictOut T.rel x ∩ strictOut T.rel u ⊆
      (strictOut T.rel v ∩ strictOut T.rel u).erase x := by
    intro y hy
    obtain ⟨hyx, hyu⟩ := Finset.mem_inter.mp hy
    have hyx' := (Finset.mem_filter.mp hyx).2
    have hvy : T.rel v y := hLT u v x y hv_mem hx_mem hyu hvx hyx'.2
    have hyv_ne : y ≠ v := by
      intro hEq; rw [hEq] at hyx'
      exact ((hT v x hxv.symm).mp hvx) hyx'.2
    exact Finset.mem_erase.mpr
      ⟨hyx'.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyv_ne, hvy⟩, hyu⟩⟩
  have hx_in : x ∈ strictOut T.rel v ∩ strictOut T.rel u :=
    Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, hvx⟩, hx_mem⟩
  have hlt : (strictOut T.rel x ∩ strictOut T.rel u).card <
      (strictOut T.rel v ∩ strictOut T.rel u).card := by
    calc
      (strictOut T.rel x ∩ strictOut T.rel u).card
          ≤ ((strictOut T.rel v ∩ strictOut T.rel u).erase x).card := Finset.card_le_card hsub
      _ < (strictOut T.rel v ∩ strictOut T.rel u).card := Finset.card_erase_lt_of_mem hx_in
  have hle := hv_min x hx_mem
  omega

/-- **Corollary 2.1 (`locallyOutSink_and_locallyTransitive_weighted_univCFZ`):**
ALL locally out-sink tournaments and ALL locally transitive (round/local) tournaments of EVERY
order `n` satisfy full real-weighted `UniversalCoupledCFZ T.rel w` for ALL `w ≥ 0` (with a
weight-independent `p`!). -/
theorem locallyOutSink_and_locallyTransitive_weighted_univCFZ {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {T : ReflRel V} (hT : IsTournament T)
    (hLoc : IsLocallyOutSink T ∨ IsLocallyTransitive T) :
    ∃ p : V → ℝ, (∀ v : V, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        Nonempty (HallFlowCert T w p) ∧ UniversalCoupledCFZ T.rel w := by
  classical
  have hLOS : IsLocallyOutSink T :=
    hLoc.elim id (locallyTransitive_implies_locallyOutSink hT)
  refine sinkArcCycle_weighted_univCFZ hT ?_
  by_cases hsink : ∃ s : V, strictOut T.rel s = ∅
  · exact Or.inl hsink
  · right
    push Not at hsink
    have hstep : ∀ u : V, ∃ v : V, IsSinkArc T u v := fun u => by
      obtain ⟨v, _, hv⟩ := hLOS u (hsink u)
      exact ⟨v, hv⟩
    let nextV : V → V := fun u => Classical.choose (hstep u)
    have hnextV : ∀ u : V, IsSinkArc T u (nextV u) := fun u => Classical.choose_spec (hstep u)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    -- Pigeonhole on `n + 1` iterates gives a repeat `nextV^[s + d] v₀ = nextV^[s] v₀` with `d ≥ 1`.
    have hex_period : ∃ d : ℕ, 0 < d ∧ ∃ s : ℕ, nextV^[s + d] v₀ = nextV^[s] v₀ := by
      have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) => nextV^[k.val] v₀)
          hcard
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · refine ⟨j.val - i.val, by omega, i.val, ?_⟩
        rw [Nat.add_sub_cancel' hlt.le]
        exact heq.symm
      · refine ⟨i.val - j.val, by omega, j.val, ?_⟩
        rw [Nat.add_sub_cancel' hgt.le]
        exact heq
    let L : ℕ := Nat.find hex_period
    have hL_spec : 0 < L ∧ ∃ s : ℕ, nextV^[s + L] v₀ = nextV^[s] v₀ := Nat.find_spec hex_period
    obtain ⟨hL_pos, s, hs_eq⟩ := hL_spec
    let cyc : Fin L → V := fun r => nextV^[s + r.val] v₀
    have hcyc_inj : Function.Injective cyc := by
      intro r₁ r₂ hr
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hltL : r₂.val - r₁.val < L := by omega
        have hbad : 0 < r₂.val - r₁.val ∧ ∃ s', nextV^[s' + (r₂.val - r₁.val)] v₀ = nextV^[s'] v₀ :=
          ⟨by omega, s + r₁.val, by
            have hadd : s + r₁.val + (r₂.val - r₁.val) = s + r₂.val := by omega
            rw [hadd]; exact hr.symm⟩
        exact Nat.find_min hex_period hltL hbad
      · have hltL : r₁.val - r₂.val < L := by omega
        have hbad : 0 < r₁.val - r₂.val ∧ ∃ s', nextV^[s' + (r₁.val - r₂.val)] v₀ = nextV^[s'] v₀ :=
          ⟨by omega, s + r₂.val, by
            have hadd : s + r₂.val + (r₁.val - r₂.val) = s + r₁.val := by omega
            rw [hadd]; exact hr⟩
        exact Nat.find_min hex_period hltL hbad
    refine ⟨L, hL_pos, cyc, hcyc_inj, fun r => ?_⟩
    have hstep_r : IsSinkArc T (nextV^[s + r.val] v₀) (nextV^[s + r.val + 1] v₀) := by
      rw [Function.iterate_succ_apply']
      exact hnextV (nextV^[s + r.val] v₀)
    by_cases hlast : r.val + 1 < L
    · have hnext_val : (cycNext hL_pos r).val = r.val + 1 := Nat.mod_eq_of_lt hlast
      dsimp only [cyc]
      rw [hnext_val, ← Nat.add_assoc]
      exact hstep_r
    · have hEqL : r.val + 1 = L := by omega
      have hnext_val : (cycNext hL_pos r).val = 0 := by
        dsimp only [cycNext]; rw [hEqL, Nat.mod_self]
      have hidx : s + L = s + r.val + 1 := by omega
      dsimp only [cyc]
      rw [hnext_val, add_zero, ← hs_eq, hidx]
      exact hstep_r

end Theorem2SinkArcCycle

/-! ## Section 3: Theorem 3 — All-Order Real-Weighted `T`-Transitively-Closed `m = 1` Closure &
Exact `WeightedBCCT` Identity -/

section Theorem3TTransClosedAndBCCT

/-- Reflexive subrelation `B ⊆ T`. -/
def IsSubRel {V : Type*} (B T : ReflRel V) : Prop :=
  ∀ u v : V, B.rel u v → T.rel u v

/-- `B` is transitively closed inside `T` (`B² ∩ T ⊆ B`). -/
def IsTTransClosed {V : Type*} (B T : ReflRel V) : Prop :=
  ∀ u x v : V, B.rel u x → B.rel x v → T.rel u v → B.rel u v

open Classical in
/-- Strict second out-neighborhood `(B²)°(u) \ B°(u)` of `u` in `B`. -/
noncomputable def secondOut {V : Type*} [Fintype V] [DecidableEq V]
    (B : ReflRel V) (u : V) : Finset V :=
  Finset.univ.filter (fun k => k ≠ u ∧ ¬ B.rel u k ∧ ∃ x : V, B.rel u x ∧ B.rel x k)

open Classical in
/-- Type-1 covered in-neighborhood `K₁(v) = {k ∈ N_T^-(v) | ∃ x, v →_B x →_T k}`. -/
noncomputable def covK1 {V : Type*} [Fintype V] [DecidableEq V]
    (T B : ReflRel V) (v : V) : Finset V :=
  Finset.univ.filter (fun k => k ≠ v ∧ T.rel k v ∧ ∃ x : V, B.rel v x ∧ T.rel x k)

open Classical in
/-- Type-2 covered in-neighborhood `K₂(v) = {k ∈ N_T^-(v) | ∃ x, v →_T x →_B k}`. -/
noncomputable def covK2 {V : Type*} [Fintype V] [DecidableEq V]
    (T B : ReflRel V) (v : V) : Finset V :=
  Finset.univ.filter (fun k => k ≠ v ∧ T.rel k v ∧ ∃ x : V, T.rel v x ∧ B.rel x k)

open Classical in
/-- Total two-sided covered in-neighborhood `K_B(v) = K₁(v) ∪ K₂(v)`. -/
noncomputable def covKB {V : Type*} [Fintype V] [DecidableEq V]
    (T B : ReflRel V) (v : V) : Finset V :=
  covK1 T B v ∪ covK2 T B v

/-- Two-sided `m = 1` CFZ row payoff `cfzRow(T, B, w, u) = w(B°(u)) - w(K_B(u))`. -/
noncomputable def cfzRow {V : Type*} [Fintype V] [DecidableEq V]
    (T B : ReflRel V) (w : V → ℝ) (u : V) : ℝ :=
  (∑ j ∈ strictOut B.rel u, w j) - ∑ k ∈ covKB T B u, w k

/-- **Theorem 3.1 (`tTransClosed_secondOut_subset_covKB`):**
Whenever `B ⊆ T` is transitively closed inside a tournament `T` (`B² ∩ T ⊆ B`), every vertex `u`
satisfies `(B²)°(u) \ B°(u) ⊆ K_B(u)` (in fact `⊆ K₁(u) ∩ K₂(u)`). -/
theorem tTransClosed_secondOut_subset_covKB {V : Type*} [Fintype V] [DecidableEq V]
    {T B : ReflRel V} (hT : IsTournament T) (hBT : IsSubRel B T) (hTC : IsTTransClosed B T)
    (u : V) :
    secondOut B u ⊆ covKB T B u := by
  classical
  intro k hk
  obtain ⟨hku, hnBuk, x, hBux, hBxk⟩ := (Finset.mem_filter.mp hk).2
  have hnTuk : ¬ T.rel u k := fun hTuk => hnBuk (hTC u x k hBux hBxk hTuk)
  have hTku : T.rel k u := (hT k u hku).mpr hnTuk
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ k, hku, hTku, ⟨x, hBux, hBT x k hBxk⟩⟩)

open Classical in
/-- Exact identification of `cfzRow T B w u` with `univCFZRow T.rel w (1_{B°}) u` for any
reflexive `B ⊆ T` on a tournament `T`. -/
theorem cfzRow_eq_univCFZRow_indicator {V : Type*} [Fintype V] [DecidableEq V]
    {T B : ReflRel V} (hT : IsTournament T) (hBT : IsSubRel B T) (w : V → ℝ) (u : V) :
    cfzRow T B w u =
      univCFZRow T.rel w (fun e => if e.1 ≠ e.2 ∧ B.rel e.1 e.2 then (1 : ℝ) else 0) u := by
  classical
  simp only [cfzRow, univCFZRow]
  congr 1
  · rw [strictOut, compatEdges, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hju : j ≠ u
    · by_cases hBuj : B.rel u j
      · have hTuj : T.rel u j := hBT u j hBuj
        have hnTju : ¬ T.rel j u := (hT u j hju.symm).mp hTuj
        simp [hju, hju.symm, hBuj, hnTju]
      · simp [hBuj]
    · simp [hju]
  · rw [Finset.sum_filter, sum_eq_sum_univ_ite]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sup'_indicator_eq]
    by_cases hTuk : T.rel u k
    · have hk_not : k ∉ covKB T B u := by
        intro hk
        rcases Finset.mem_union.mp hk with h1 | h2
        · have h := (Finset.mem_filter.mp h1).2
          exact ((hT k u h.1).mp h.2.1) hTuk
        · have h := (Finset.mem_filter.mp h2).2
          exact ((hT k u h.1).mp h.2.1) hTuk
      simp [hTuk, hk_not]
    · have hku : k ≠ u := fun h => hTuk (h ▸ T.refl u)
      have hTku : T.rel k u := (hT k u hku).mpr hTuk
      have hiff :
          (∃ e ∈ univGamma T.rel u k, e.1 ≠ e.2 ∧ B.rel e.1 e.2) ↔ k ∈ covKB T B u := by
        constructor
        · rintro ⟨⟨a, b⟩, he, _, hBab⟩
          have he' := (Finset.mem_filter.mp he).2
          rcases he'.2.2 with ⟨hTua, rfl⟩ | ⟨rfl, hTbk⟩
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hku, hTku, ⟨a, hTua, hBab⟩⟩)
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hku, hTku, ⟨b, hBab, hTbk⟩⟩)
        · intro hk
          rcases Finset.mem_union.mp hk with h1 | h2
          · obtain ⟨_, _, x, hBux, hTxk⟩ := (Finset.mem_filter.mp h1).2
            have hux : u ≠ x := fun h => hTuk (h ▸ hTxk)
            have hnTxu : ¬ T.rel x u := (hT u x hux).mp (hBT u x hBux)
            refine ⟨(u, x), ?_, hux, hBux⟩
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hux, hnTxu, Or.inr hTxk⟩
          · obtain ⟨_, _, x, hTux, hBxk⟩ := (Finset.mem_filter.mp h2).2
            have hxk : x ≠ k := fun h => hTuk (h ▸ hTux)
            have hnTkx : ¬ T.rel k x := (hT x k hxk).mp (hBT x k hBxk)
            refine ⟨(x, k), ?_, hxk, hBxk⟩
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            exact ⟨hxk, hnTkx, Or.inl ⟨hTux, trivial⟩⟩
      by_cases hk : k ∈ covKB T B u
      · simp [hTuk, hk, hiff.mpr hk]
      · simp [hTuk, hk, mt hiff.mp hk]

/-- **Theorem 3B (`tTransClosed_cfzRow_le_zero`):**
For any tournament `T`, nonnegative weights `w ≥ 0`, and `T`-transitively-closed reflexive `B ⊆ T`
(`B² ∩ T ⊆ B`), any `B`-SNC vertex `u` (`w(B°(u)) ≤ w((B²)°(u) \ B°(u))`) immediately satisfies
`cfzRow T B w u ≤ 0` (and hence `univCFZRow T.rel w (1_{B°}) u ≤ 0`). -/
theorem tTransClosed_cfzRow_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T B : ReflRel V} (hT : IsTournament T) (hBT : IsSubRel B T) (hTC : IsTTransClosed B T)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {u : V}
    (hsnc : ∑ j ∈ strictOut B.rel u, w j ≤ ∑ k ∈ secondOut B u, w k) :
    cfzRow T B w u ≤ 0 := by
  have hsub := tTransClosed_secondOut_subset_covKB hT hBT hTC u
  have hle : ∑ k ∈ secondOut B u, w k ≤ ∑ k ∈ covKB T B u, w k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
  simp only [cfzRow]
  linarith

/-! ### Exact `WeightedBCCT` Pair-Energy Identities & Tournament Left-Residual Inequality -/

open Classical in
/-- Closed out-row `v H = {y | H v y}` of vertex `v` in `H`. -/
noncomputable def rowSet {V : Type*} [Fintype V] (H : ReflRel V) (v : V) : Finset V :=
  Finset.univ.filter (fun y => H.rel v y)

open Classical in
/-- Out-image `X B = {y | ∃ x ∈ X, B x y}` of a subset `X` under `B`. -/
noncomputable def setOut {V : Type*} [Fintype V] (B : ReflRel V) (X : Finset V) : Finset V :=
  Finset.univ.filter (fun y => ∃ x ∈ X, B.rel x y)

/-- `WeightedBCCT` pair energy `Φ_B(w, H) = ∑_v w_v · w((v H) B \ v H)`. -/
noncomputable def pairEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (B H : ReflRel V) (w : V → ℝ) : ℝ :=
  ∑ v : V, w v * ∑ y ∈ setOut B (rowSet H v) \ rowSet H v, w y

/-- Left-Galois residual `B \ H`: `(B \ H)(v, y) ↔ v = y ∨ ∀ u, B u v → H u y`. -/
def leftResidual {V : Type*} (B H : ReflRel V) : ReflRel V where
  rel v y := v = y ∨ ∀ u : V, B.rel u v → H.rel u y
  refl _ := Or.inl rfl

/-- **Theorem 3A (Part 1 — `pairEnergy_tournament_eq_sum_covK2`):**
For every finite tournament `T`, every reflexive `B ⊆ T`, and every `w : V → ℝ`,
`Φ_B(w, T) = ∑ v, w v * w(K₂(v))` identically. -/
theorem pairEnergy_tournament_eq_sum_covK2 {V : Type*} [Fintype V] [DecidableEq V]
    {T B : ReflRel V} (hT : IsTournament T) (w : V → ℝ) :
    pairEnergy B T w = ∑ v : V, w v * ∑ k ∈ covK2 T B v, w k := by
  classical
  refine Finset.sum_congr rfl (fun v _ => ?_)
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [Finset.mem_sdiff, setOut, rowSet, covK2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hTvx, hBxy⟩, hnTvy⟩
    have hyv : y ≠ v := fun h => hnTvy (h ▸ T.refl v)
    exact ⟨hyv, (hT y v hyv).mpr hnTvy, ⟨x, hTvx, hBxy⟩⟩
  · rintro ⟨hyv, hTyv, ⟨x, hTvx, hBxy⟩⟩
    exact ⟨⟨x, hTvx, hBxy⟩, (hT y v hyv).mp hTyv⟩

/-- **Theorem 3A (Part 2 — `pairEnergy_transpose_tournament_eq_sum_covK1`):**
For every finite tournament `T`, every reflexive `B`, and every `w : V → ℝ`,
`Φ_{Bᵀ}(w, Tᵀ) = ∑ v, w v * w(K₁(v))` identically. -/
theorem pairEnergy_transpose_tournament_eq_sum_covK1 {V : Type*} [Fintype V] [DecidableEq V]
    {T B : ReflRel V} (hT : IsTournament T) (w : V → ℝ) :
    pairEnergy B.transpose T.transpose w = ∑ v : V, w v * ∑ k ∈ covK1 T B v, w k := by
  classical
  calc
    pairEnergy B.transpose T.transpose w
        = ∑ v : V, ∑ k : V,
            if k ∈ setOut B.transpose (rowSet T.transpose v) \ rowSet T.transpose v then
              w v * w k
            else 0 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum, sum_eq_sum_univ_ite]
    _ = ∑ k : V, ∑ v : V,
          if k ∈ setOut B.transpose (rowSet T.transpose v) \ rowSet T.transpose v then
            w v * w k
          else 0 := Finset.sum_comm
    _ = ∑ k : V, ∑ v : V, if v ∈ covK1 T B k then w k * w v else 0 := by
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun v _ => ?_))
      have hiff :
          k ∈ setOut B.transpose (rowSet T.transpose v) \ rowSet T.transpose v ↔
            v ∈ covK1 T B k := by
        simp only [Finset.mem_sdiff, setOut, rowSet, covK1, Finset.mem_filter, Finset.mem_univ,
          true_and]
        simp only [ReflRel.transpose]
        constructor
        · rintro ⟨⟨x, hTxv, hBkx⟩, hnTkv⟩
          have hvk : v ≠ k := fun h => hnTkv (h ▸ T.refl k)
          exact ⟨hvk, (hT v k hvk).mpr hnTkv, ⟨x, hBkx, hTxv⟩⟩
        · rintro ⟨hvk, hTvk, ⟨x, hBkx, hTxv⟩⟩
          exact ⟨⟨x, hTxv, hBkx⟩, (hT v k hvk).mp hTvk⟩
      by_cases h : v ∈ covK1 T B k
      · simp [h, hiff.mpr h, mul_comm]
      · simp [h, mt hiff.mp h]
    _ = ∑ v : V, w v * ∑ k ∈ covK1 T B v, w k := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      symm
      rw [Finset.mul_sum, sum_eq_sum_univ_ite]

/-- **Theorem 3A (Part 3 — `pairEnergy_leftResidual_le_sum_covK2`):**
For every finite tournament `T`, reflexive `B ⊆ T`, and nonnegative weights `w ≥ 0`, the
left-Galois residual satisfies `Φ_B(w, B \ T) ≤ Φ_B(w, T) = ∑ v, w v * w(K₂(v))`. -/
theorem pairEnergy_leftResidual_le_sum_covK2 {V : Type*} [Fintype V] [DecidableEq V]
    {T B : ReflRel V} (hT : IsTournament T) (hBT : IsSubRel B T)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    pairEnergy B (leftResidual B T) w ≤ ∑ v : V, w v * ∑ k ∈ covK2 T B v, w k := by
  classical
  rw [← pairEnergy_tournament_eq_sum_covK2 hT w]
  let R := leftResidual B T
  let BR : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.2 ∈ setOut B (rowSet R p.1) \ rowSet R p.1)
  let BT : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.2 ∈ setOut B (rowSet T p.1) \ rowSet T p.1)
  have heq_energy : ∀ H : ReflRel V,
      pairEnergy B H w =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p => p.2 ∈ setOut B (rowSet H p.1) \ rowSet H p.1), w p.1 * w p.2 := by
    intro H
    rw [Finset.sum_filter, Finset.sum_product, pairEnergy]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum, sum_eq_sum_univ_ite]
  rw [heq_energy R, heq_energy T]
  -- Check `R ⊆ T` and orientedness of `RB`.
  have hR_sub_T : ∀ v y : V, R.rel v y → T.rel v y := by
    intro v y h
    rcases h with rfl | hall
    · exact T.refl v
    · exact hall v (B.refl v)
  have hRB_oriented : ∀ v y : V, v ≠ y →
      (∃ z₁ : V, R.rel v z₁ ∧ B.rel z₁ y) → ¬ (∃ z₂ : V, R.rel y z₂ ∧ B.rel z₂ v) := by
    rintro v y hvy ⟨z₁, hRvz₁, hBz₁y⟩ ⟨z₂, hRyz₂, hBz₂v⟩
    have hT_z₂z₁ : T.rel z₂ z₁ := by
      rcases hRvz₁ with rfl | hall
      · exact hBT z₂ v hBz₂v
      · exact hall z₂ hBz₂v
    have hT_z₁z₂ : T.rel z₁ z₂ := by
      rcases hRyz₂ with rfl | hall
      · exact hBT z₁ y hBz₁y
      · exact hall z₁ hBz₁y
    have hz_eq : z₁ = z₂ := by
      by_contra hne
      exact ((hT z₁ z₂ hne).mp hT_z₁z₂) hT_z₂z₁
    subst hz_eq
    have hTvz₁ : T.rel v z₁ := hR_sub_T v z₁ hRvz₁
    have hTz₁v : T.rel z₁ v := hBT z₁ v hBz₂v
    have hTyz₁ : T.rel y z₁ := hR_sub_T y z₁ hRyz₂
    have hTz₁y : T.rel z₁ y := hBT z₁ y hBz₁y
    have hvz₁ : v = z₁ := by
      by_contra hne; exact ((hT v z₁ hne).mp hTvz₁) hTz₁v
    have hyz₁ : y = z₁ := by
      by_contra hne; exact ((hT y z₁ hne).mp hTyz₁) hTz₁y
    exact hvy (hvz₁.trans hyz₁.symm)
  let f : V × V → V × V := fun p => if T.rel p.2 p.1 then p else (p.2, p.1)
  have hf_mem : ∀ p ∈ BR, f p ∈ BT := by
    rintro ⟨v, y⟩ hp
    have hmem := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2
    have hvy_ne : v ≠ y := fun h => hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inl h⟩)
    obtain ⟨z, hzR, hBzy⟩ := (Finset.mem_filter.mp hmem.1).2
    have hRvz : R.rel v z := (Finset.mem_filter.mp hzR).2
    by_cases hyv : T.rel y v
    · simp only [f, hyv, ↓reduceIte, BT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_sdiff, setOut, rowSet]
      exact ⟨⟨z, hR_sub_T v z hRvz, hBzy⟩, (hT y v hvy_ne.symm).mp hyv⟩
    · simp only [f, hyv, ↓reduceIte, BT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_sdiff, setOut, rowSet]
      have hnotAll : ¬ ∀ u : V, B.rel u v → T.rel u y := fun hall =>
        hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inr hall⟩)
      push Not at hnotAll
      obtain ⟨u, hBuv, hnTuy⟩ := hnotAll
      have huy : u ≠ y := fun h => hnTuy (h ▸ T.refl u)
      have hTyu : T.rel y u := (hT y u huy.symm).mpr hnTuy
      exact ⟨⟨u, hTyu, hBuv⟩, not_false⟩
  have hf_inj : Set.InjOn f BR := by
    rintro ⟨v₁, y₁⟩ hp₁ ⟨v₂, y₂⟩ hp₂ hEq
    have h1 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₁).2
    have h2 := Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₂).2
    have hne₁ : v₁ ≠ y₁ := fun h => h1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, Or.inl h⟩)
    obtain ⟨z₁, hz₁, hBz₁⟩ := (Finset.mem_filter.mp h1.1).2
    obtain ⟨z₂, hz₂, hBz₂⟩ := (Finset.mem_filter.mp h2.1).2
    have hR₁ : R.rel v₁ z₁ := (Finset.mem_filter.mp hz₁).2
    have hR₂ : R.rel v₂ z₂ := (Finset.mem_filter.mp hz₂).2
    by_cases ht1 : T.rel y₁ v₁ <;> by_cases ht2 : T.rel y₂ v₂
    · simpa [f, ht1, ht2] using hEq
    · simp only [f, ht1, ht2, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact False.elim (hRB_oriented v₁ y₁ hne₁ ⟨z₁, hR₁, hBz₁⟩ ⟨z₂, hR₂, hBz₂⟩)
    · simp only [f, ht1, ht2, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact False.elim (hRB_oriented v₁ y₁ hne₁ ⟨z₁, hR₁, hBz₁⟩ ⟨z₂, hR₂, hBz₂⟩)
    · simp only [f, ht1, ht2, ↓reduceIte, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rfl
  calc
    ∑ p ∈ BR, w p.1 * w p.2
        = ∑ p ∈ BR, w (f p).1 * w (f p).2 := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      dsimp only [f]; split_ifs <;> ring
    _ = ∑ q ∈ BR.image f, w q.1 * w q.2 :=
      (Finset.sum_image (f := fun q : V × V => w q.1 * w q.2) hf_inj).symm
    _ ≤ ∑ q ∈ BT, w q.1 * w q.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact hf_mem p hp) (fun q _ _ => mul_nonneg (hw q.1) (hw q.2))

end Theorem3TTransClosedAndBCCT

/-! ## Section 4: Theorem 4 — `F_good / F_bad` Girth-`≥ 5`, Regular Product-Block AM-GM, &
Unweighted `T11_reg` 5-Cycle Closure -/

section Theorem4FBadRegularAndT11

open Classical in
/-- Type-1 backward neighborhood `N₁(F) = {(a, c) ∈ E(T)ᵀ | ∃ b, (a, b) ∈ F ∧ b → c}`. -/
noncomputable def nbhd1 {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p =>
    p.1 ≠ p.2 ∧ T.rel p.2 p.1 ∧ ∃ b : V, (p.1, b) ∈ F ∧ T.rel b p.2)

open Classical in
/-- Type-2 backward neighborhood `N₂(F) = {(c, b) ∈ E(T)ᵀ | ∃ a, (a, b) ∈ F ∧ c → a}`. -/
noncomputable def nbhd2 {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p =>
    p.1 ≠ p.2 ∧ T.rel p.2 p.1 ∧ ∃ a : V, (a, p.2) ∈ F ∧ T.rel p.1 a)

open Classical in
/-- Bad arcs `F_bad = {(a, b) ∈ F | (b, a) ∉ N₁(F) ∪ N₂(F)}`. -/
noncomputable def fBad {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  F.filter (fun e => (e.2, e.1) ∉ nbhd1 T F ∪ nbhd2 T F)

open Classical in
/-- Good arcs `F_good = {(a, b) ∈ F | (b, a) ∈ N₁(F) ∪ N₂(F)}`. -/
noncomputable def fGood {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (F : Finset (V × V)) : Finset (V × V) :=
  F.filter (fun e => (e.2, e.1) ∈ nbhd1 T F ∪ nbhd2 T F)

/-- **Theorem 4A (`fBad_girth_ge_five`):**
For any tournament `T` and any set `F ⊆ E(T)` of strict forward arcs:
1. `F_bad` contains NO directed 3-cycle;
2. `F_bad` contains NO directed 4-cycle;
3. `(N₁(F_bad) ∪ N₂(F_bad)) ∩ F_goodᵀ = ∅`;
4. `|F_good| + |N₁(F_bad) ∪ N₂(F_bad)| ≤ |N₁(F) ∪ N₂(F)|`. -/
theorem fBad_girth_ge_five {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {F : Finset (V × V)}
    (hF : ∀ e ∈ F, e.1 ≠ e.2 ∧ T.rel e.1 e.2) :
    (∀ v₀ v₁ v₂ : V, (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F → (v₂, v₀) ∉ fBad T F) ∧
    (∀ v₀ v₁ v₂ v₃ : V, (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F →
      (v₂, v₃) ∈ fBad T F → (v₃, v₀) ∉ fBad T F) ∧
    Disjoint (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F)) ((fGood T F).image Prod.swap) ∧
    (fGood T F).card + (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F)).card ≤
      (nbhd1 T F ∪ nbhd2 T F).card := by
  classical
  have hno3 : ∀ v₀ v₁ v₂ : V,
      (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F → (v₂, v₀) ∉ fBad T F := by
    intro v₀ v₁ v₂ h01 h12 h20
    have h01' := Finset.mem_filter.mp h01
    have h12F := (Finset.mem_filter.mp h12).1
    have h20F := (Finset.mem_filter.mp h20).1
    have h01T := hF (v₀, v₁) h01'.1
    have h20T := hF (v₂, v₀) h20F
    have hmem : (v₁, v₀) ∈ nbhd1 T F := by
      simp only [nbhd1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨h01T.1.symm, h01T.2, ⟨v₂, h12F, h20T.2⟩⟩
    exact h01'.2 (Finset.mem_union_left _ hmem)
  have hno4 : ∀ v₀ v₁ v₂ v₃ : V,
      (v₀, v₁) ∈ fBad T F → (v₁, v₂) ∈ fBad T F →
      (v₂, v₃) ∈ fBad T F → (v₃, v₀) ∉ fBad T F := by
    intro v₀ v₁ v₂ v₃ h01 h12 h23 h30
    have h01' := Finset.mem_filter.mp h01
    have h12F := (Finset.mem_filter.mp h12).1
    have h23' := Finset.mem_filter.mp h23
    have h30F := (Finset.mem_filter.mp h30).1
    have h01T := hF (v₀, v₁) h01'.1
    have h12T := hF (v₁, v₂) h12F
    have h23T := hF (v₂, v₃) h23'.1
    have hv₁₃ : v₁ ≠ v₃ := by
      intro hEq; subst hEq
      exact ((hT v₁ v₂ h12T.1).mp h12T.2) h23T.2
    by_cases h13 : T.rel v₁ v₃
    · have hmem : (v₁, v₀) ∈ nbhd2 T F := by
        simp only [nbhd2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨h01T.1.symm, h01T.2, ⟨v₃, h30F, h13⟩⟩
      exact h01'.2 (Finset.mem_union_right _ hmem)
    · have h31 : T.rel v₃ v₁ := (hT v₃ v₁ hv₁₃.symm).mpr h13
      have hmem : (v₃, v₂) ∈ nbhd2 T F := by
        simp only [nbhd2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨h23T.1.symm, h23T.2, ⟨v₁, h12F, h31⟩⟩
      exact h23'.2 (Finset.mem_union_right _ hmem)
  have hdisj : Disjoint (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F))
      ((fGood T F).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, c⟩ hN hG
    obtain ⟨⟨u, v⟩, huvG, huv_eq⟩ := Finset.mem_image.mp hG
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at huv_eq
    have hcaF : (c, a) ∈ F := by
      rw [← huv_eq.2, ← huv_eq.1]
      exact (Finset.mem_filter.mp huvG).1
    rcases Finset.mem_union.mp hN with hN1 | hN2
    · obtain ⟨_, _, b, hab_bad, hbc⟩ := (Finset.mem_filter.mp hN1).2
      have hab' := Finset.mem_filter.mp hab_bad
      have habT := hF (a, b) hab'.1
      have hmem : (b, a) ∈ nbhd2 T F := by
        simp only [nbhd2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨habT.1.symm, habT.2, ⟨c, hcaF, hbc⟩⟩
      exact hab'.2 (Finset.mem_union_right _ hmem)
    · obtain ⟨_, _, x, hxc_bad, hax⟩ := (Finset.mem_filter.mp hN2).2
      have hxc' := Finset.mem_filter.mp hxc_bad
      have hxcT := hF (x, c) hxc'.1
      have hmem : (c, x) ∈ nbhd1 T F := by
        simp only [nbhd1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hxcT.1.symm, hxcT.2, ⟨a, hcaF, hax⟩⟩
      exact hxc'.2 (Finset.mem_union_left _ hmem)
  have hsub_bad : nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F) ⊆ nbhd1 T F ∪ nbhd2 T F := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨hne, hrev, b, hb, hbc⟩ := (Finset.mem_filter.mp h1).2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hne, hrev, ⟨b, (Finset.mem_filter.mp hb).1, hbc⟩⟩)
    · obtain ⟨hne, hrev, a, ha, hca⟩ := (Finset.mem_filter.mp h2).2
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hne, hrev, ⟨a, (Finset.mem_filter.mp ha).1, hca⟩⟩)
  have hsub_good : (fGood T F).image Prod.swap ⊆ nbhd1 T F ∪ nbhd2 T F := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp he).2
  have hcard_le :
      (fGood T F).card + (nbhd1 T (fBad T F) ∪ nbhd2 T (fBad T F)).card ≤
        (nbhd1 T F ∪ nbhd2 T F).card := by
    have hcard_img : ((fGood T F).image Prod.swap).card = (fGood T F).card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hu := Finset.card_le_card (Finset.union_subset hsub_bad hsub_good)
    rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hu
    omega
  exact ⟨hno3, hno4, hdisj, hcard_le⟩

private lemma regularTournament_transpose {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) :
    IsRegularTournament T.transpose k := by
  classical
  have hT_tr : IsTournament T.transpose := fun u v huv => by
    simp only [ReflRel.transpose]
    exact hreg.1 v u huv.symm
  have hsum := two_mul_sum_out_in_subset hreg.1 (Finset.univ : Finset V)
  have hlhs : ∑ v : V, (strictOut T.rel v ∩ Finset.univ).card = Fintype.card V * k := by
    calc
      ∑ v : V, (strictOut T.rel v ∩ Finset.univ).card = ∑ _v : V, k := by
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.inter_univ]
        exact hreg.2 v
      _ = Fintype.card V * k := by simp
  rw [hlhs, Finset.card_univ] at hsum
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have h2k : 2 * k = Fintype.card V - 1 := by
    have hmul : Fintype.card V * (2 * k) = Fintype.card V * (Fintype.card V - 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hn_pos hmul
  refine ⟨hT_tr, fun v => ?_⟩
  have hdisj : Disjoint (strictOut T.rel v) (strictOut T.transpose.rel v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (Finset.mem_filter.mp hw1).2
    have h2 := (Finset.mem_filter.mp hw2).2
    exact ((hreg.1 v w h1.1.symm).mp h1.2) h2.2
  have hunion : strictOut T.rel v ∪ strictOut T.transpose.rel v = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_union, strictOut, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true]
    simp only [ReflRel.transpose]
    constructor
    · rintro (⟨hwv, _⟩ | ⟨hwv, _⟩) <;> exact hwv
    · intro hwv
      by_cases hvw : T.rel v w
      · exact Or.inl ⟨hwv, hvw⟩
      · exact Or.inr ⟨hwv, (hreg.1 w v hwv).mpr hvw⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hreg.2 v] at hcard
  omega

/-- **Theorem 4B (`regular_tournament_fBad_degree_bounds`):**
On any `k`-regular tournament `T` and any set `F ⊆ E(T)` of strict forward arcs,
`F.card + (F.image Prod.fst).card ≤ 2 * (nbhd1 T F).card` and
`F.card + (F.image Prod.snd).card ≤ 2 * (nbhd2 T F).card`. -/
theorem regular_tournament_fBad_degree_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) {F : Finset (V × V)}
    (hF : ∀ e ∈ F, e.1 ≠ e.2 ∧ T.rel e.1 e.2) :
    F.card + (F.image Prod.fst).card ≤ 2 * (nbhd1 T F).card ∧
    F.card + (F.image Prod.snd).card ≤ 2 * (nbhd2 T F).card := by
  classical
  have hbound1 :
      ∀ {T' : ReflRel V}, IsRegularTournament T' k →
        ∀ {G : Finset (V × V)}, (∀ e ∈ G, e.1 ≠ e.2 ∧ T'.rel e.1 e.2) →
          G.card + (G.image Prod.fst).card ≤ 2 * (nbhd1 T' G).card := by
    intro T' hreg' G hG
    have hGcard : G.card = ∑ a ∈ G.image Prod.fst, (G.filter (fun e => e.1 = a)).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise (s := G) (t := G.image Prod.fst)
        (f := Prod.fst) (fun e he => Finset.mem_image_of_mem Prod.fst he)
      exact hpart
    have hN1card :
        ∑ a ∈ G.image Prod.fst, ((nbhd1 T' G).filter (fun p => p.1 = a)).card ≤
          (nbhd1 T' G).card := by
      calc
        ∑ a ∈ G.image Prod.fst, ((nbhd1 T' G).filter (fun p => p.1 = a)).card
            ≤ ∑ a ∈ (nbhd1 T' G).image Prod.fst ∪ G.image Prod.fst,
                ((nbhd1 T' G).filter (fun p => p.1 = a)).card :=
          Finset.sum_le_sum_of_subset Finset.subset_union_right
        _ = (nbhd1 T' G).card := by
          symm
          exact Finset.card_eq_sum_card_fiberwise (s := nbhd1 T' G)
            (t := (nbhd1 T' G).image Prod.fst ∪ G.image Prod.fst) (f := Prod.fst)
            (fun p hp => Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
    have hper : ∀ a ∈ G.image Prod.fst,
        (G.filter (fun e => e.1 = a)).card + 1 ≤
          2 * ((nbhd1 T' G).filter (fun p => p.1 = a)).card := by
      intro a ha
      let X : Finset V := (G.filter (fun e => e.1 = a)).image Prod.snd
      have hX_card : X.card = (G.filter (fun e => e.1 = a)).card := by
        refine Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ h => ?_)
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        exact Prod.ext (h1.trans h2.symm) h
      have hX_sub : X ⊆ strictOut T'.rel a := by
        intro b hb
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨huvG, rfl⟩ := Finset.mem_filter.mp huv
        have hTuv := hG (u, v) huvG
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hTuv.1.symm, hTuv.2⟩
      have hX_ne : X.Nonempty := by
        obtain ⟨e, heG, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨e.2, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heG, rfl⟩, rfl⟩⟩
      have hmin : ∀ v : V, (strictOut T'.rel a).card ≤ (strictOut T'.rel v).card := by
        intro v; rw [hreg'.2 a, hreg'.2 v]
      have hlb := minOutDeg_arcCount_lowerBound hreg'.1 hmin hX_sub hX_ne
      have hY_le : (fwdInNbhd T' a X).card ≤ ((nbhd1 T' G).filter (fun p => p.1 = a)).card := by
        have hsub : (fwdInNbhd T' a X).image (fun c => (a, c)) ⊆
            (nbhd1 T' G).filter (fun p => p.1 = a) := by
          intro p hp
          obtain ⟨c, hcY, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨hcIn, b, hbX, hTbc⟩ := Finset.mem_filter.mp hcY
          have hcIn' := (Finset.mem_filter.mp hcIn).2
          obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hbX
          obtain ⟨huvG, rfl⟩ := Finset.mem_filter.mp huv
          simp only [nbhd1, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨hcIn'.1.symm, hcIn'.2, ⟨v, huvG, hTbc⟩⟩, trivial⟩
        calc
          (fwdInNbhd T' a X).card = ((fwdInNbhd T' a X).image (fun c => (a, c))).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
          _ ≤ ((nbhd1 T' G).filter (fun p => p.1 = a)).card := Finset.card_le_card hsub
      rw [hX_card] at hlb
      omega
    have hsum_per := Finset.sum_le_sum hper
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hGcard,
      ← Finset.mul_sum] at hsum_per
    omega
  refine ⟨hbound1 hreg hF, ?_⟩
  have hreg_tr := regularTournament_transpose hreg
  have hF_tr : ∀ e ∈ F.image Prod.swap, e.1 ≠ e.2 ∧ T.transpose.rel e.1 e.2 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpT := hF p hp
    exact ⟨hpT.1.symm, hpT.2⟩
  have h2 := hbound1 hreg_tr hF_tr
  have hcard_F : (F.image Prod.swap).card = F.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hfst_eq : (F.image Prod.swap).image Prod.fst = F.image Prod.snd := by
    ext v; simp
  have hN2_eq : nbhd2 T F = (nbhd1 T.transpose (F.image Prod.swap)).image Prod.swap := by
    ext ⟨c, b⟩
    simp only [nbhd2, nbhd1, ReflRel.transpose, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hcb, hTbc, a, hab, hTca⟩
      exact ⟨b, c, ⟨hcb.symm, hTbc, a, ⟨a, b, hab, rfl, rfl⟩, hTca⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨hxy, hTyx, a, ⟨u, v, huv, rfl, rfl⟩, hTya⟩, rfl, rfl⟩
      exact ⟨hxy.symm, hTyx, u, huv, hTya⟩
  rw [hcard_F, hfst_eq] at h2
  rw [hN2_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  exact h2

open Classical in
/-- **Theorem 4C (`regular_tournament_productBlock_amgm`):**
On any `k`-regular tournament `T`, for every complete arc-block `A × B ⊆ E(T)` with `A, B`
nonempty, letting `Y := {y ∉ A ∪ B | ∃ b ∈ B, ∃ a ∈ A, b → y ∧ y → a}`:
1. `|A| + |B| ≤ 2 * |Y|`, and
2. `2 * (A ×ˢ B).card ≤ (A.card + B.card) * Y.card` (exact AM-GM super-expansion!). -/
theorem regular_tournament_productBlock_amgm {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k)
    {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ T.rel a b) :
    let Y : Finset V :=
      (Finset.univ \ (A ∪ B)).filter (fun y => ∃ b ∈ B, ∃ a ∈ A, T.rel b y ∧ T.rel y a)
    A.card + B.card ≤ 2 * Y.card ∧
      2 * (A ×ˢ B).card ≤ (A.card + B.card) * Y.card := by
  classical
  intro Y
  set R := Finset.univ \ (A ∪ B)
  set Z₁ := (R \ Y).filter (fun z => ∃ b ∈ B, T.rel b z)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (hAB x hxA x hxB).1 rfl
  -- Every `z ∈ Z₁` is beaten by EVERY `a ∈ A`.
  have hA_to_Z₁ : ∀ a ∈ A, ∀ z ∈ Z₁, a ≠ z ∧ T.rel a z := by
    intro a ha z hz
    obtain ⟨hzRY, b, hbB, hbz⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzR, hzNotY⟩ := Finset.mem_sdiff.mp hzRY
    have hza : a ≠ z := fun h =>
      (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_left _ (h ▸ ha))
    refine ⟨hza, ?_⟩
    by_contra hnaz
    have hzaT : T.rel z a := (hreg.1 z a hza.symm).mpr hnaz
    exact hzNotY (Finset.mem_filter.mpr ⟨hzR, b, hbB, a, ha, hbz, hzaT⟩)
  -- Out-degrees of `B`: `strictOut T.rel b ⊆ (strictOut T.rel b ∩ B) ∪ Y ∪ Z₁`.
  have hB_out : ∀ b ∈ B, (strictOut T.rel b).card ≤
      (strictOut T.rel b ∩ B).card + Y.card + Z₁.card := by
    intro b hb
    have hsub : strictOut T.rel b ⊆ (strictOut T.rel b ∩ B) ∪ Y ∪ Z₁ := by
      intro w hw
      have hwb := (Finset.mem_filter.mp hw).2
      by_cases hwB : w ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwB⟩))
      · have hwNotA : w ∉ A := fun hwA =>
          ((hreg.1 w b (hAB w hwA b hb).1).mp (hAB w hwA b hb).2) hwb.2
        have hwR : w ∈ R := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ w, by simp [hwNotA, hwB]⟩
        by_cases hwY : w ∈ Y
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hwY)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwR, hwY⟩, ⟨b, hb, hwb.2⟩⟩)
    calc
      (strictOut T.rel b).card
          ≤ ((strictOut T.rel b ∩ B) ∪ Y ∪ Z₁).card := Finset.card_le_card hsub
      _ ≤ ((strictOut T.rel b ∩ B) ∪ Y).card + Z₁.card := Finset.card_union_le _ _
      _ ≤ (strictOut T.rel b ∩ B).card + Y.card + Z₁.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hB_ineq : 2 * k + 1 ≤ B.card + 2 * Y.card + 2 * Z₁.card := by
    have hsum := Finset.sum_le_sum hB_out
    have hlhs : ∑ b ∈ B, (strictOut T.rel b).card = B.card * k := by
      calc
        ∑ b ∈ B, (strictOut T.rel b).card = ∑ _b ∈ B, k :=
          Finset.sum_congr rfl (fun b _ => hreg.2 b)
        _ = B.card * k := by simp
    rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul] at hsum
    have hint := two_mul_sum_out_in_subset hreg.1 B
    have hm2_pos : 0 < B.card := Finset.card_pos.mpr hB
    have hmul : B.card * (2 * k + 1) ≤ B.card * (B.card + 2 * Y.card + 2 * Z₁.card) := by
      cases hc : B.card with
      | zero => omega
      | succ t =>
        rw [hc] at hint hsum
        simp only [Nat.add_sub_cancel] at hint
        nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hm2_pos
  -- Out-degrees of `A`: `(strictOut T.rel a ∩ A) ∪ B ∪ Z₁ ⊆ strictOut T.rel a` (disjoint!).
  have hA_out : ∀ a ∈ A,
      (strictOut T.rel a ∩ A).card + B.card + Z₁.card ≤ (strictOut T.rel a).card := by
    intro a ha
    have hsub : (strictOut T.rel a ∩ A) ∪ B ∪ Z₁ ⊆ strictOut T.rel a := by
      refine Finset.union_subset (Finset.union_subset Finset.inter_subset_left ?_) ?_
      · intro b hb
        have h := hAB a ha b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, h.1.symm, h.2⟩
      · intro z hz
        have h := hA_to_Z₁ a ha z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.1.symm, h.2⟩
    have hd1 : Disjoint (strictOut T.rel a ∩ A) B :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right hdisjAB
    have hd2 : Disjoint ((strictOut T.rel a ∩ A) ∪ B) Z₁ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hwR := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).1
      have hwNotAB := (Finset.mem_sdiff.mp hwR).2
      rcases Finset.mem_union.mp hw1 with h | h
      · exact hwNotAB (Finset.mem_union_left _ (Finset.mem_inter.mp h).2)
      · exact hwNotAB (Finset.mem_union_right _ h)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hcard
    exact hcard
  have hA_ineq : A.card + 2 * B.card + 2 * Z₁.card ≤ 2 * k + 1 := by
    have hsum := Finset.sum_le_sum hA_out
    have hrhs : ∑ a ∈ A, (strictOut T.rel a).card = A.card * k := by
      calc
        ∑ a ∈ A, (strictOut T.rel a).card = ∑ _a ∈ A, k :=
          Finset.sum_congr rfl (fun a _ => hreg.2 a)
        _ = A.card * k := by simp
    rw [hrhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul] at hsum
    have hint := two_mul_sum_out_in_subset hreg.1 A
    have hm1_pos : 0 < A.card := Finset.card_pos.mpr hA
    have hmul : A.card * (A.card + 2 * B.card + 2 * Z₁.card) ≤ A.card * (2 * k + 1) := by
      cases hc : A.card with
      | zero => omega
      | succ t =>
        rw [hc] at hint hsum
        simp only [Nat.add_sub_cancel] at hint
        nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hm1_pos
  have hY_lb : A.card + B.card ≤ 2 * Y.card := by omega
  refine ⟨hY_lb, ?_⟩
  rw [Finset.card_product]
  have hsq : 4 * (A.card * B.card) ≤ (A.card + B.card) * (A.card + B.card) := by
    have hZ : (0 : ℤ) ≤ ((A.card : ℤ) - (B.card : ℤ)) ^ 2 := sq_nonneg _
    have hZ' : (4 : ℤ) * ((A.card : ℤ) * (B.card : ℤ)) ≤
        ((A.card : ℤ) + (B.card : ℤ)) * ((A.card : ℤ) + (B.card : ℤ)) := by linarith
    exact_mod_cast hZ'
  have hmul : (A.card + B.card) * (A.card + B.card) ≤ (A.card + B.card) * (2 * Y.card) :=
    Nat.mul_le_mul_left _ hY_lb
  have hassoc : (A.card + B.card) * (2 * Y.card) = 2 * ((A.card + B.card) * Y.card) := by ring
  omega

/-! ### Unweighted `T11_reg`: Uniform Single 5-Cycle `Euler-factT2` Closure vs. `T1`/`T2` `+1/11` -/

/-- Decidable adjacency matrix of the explicit 5-regular 11-vertex tournament `T11_reg`. -/
def t11RegAdj : Fin 11 → Fin 11 → Bool
  | 0, j => ![true, false, false, false, true, true, true, true, true, false, false] j
  | 1, j => ![true, true, true, false, true, true, true, false, false, false, false] j
  | 2, j => ![true, false, true, true, true, true, true, false, false, false, false] j
  | 3, j => ![true, true, false, true, true, true, true, false, false, false, false] j
  | 4, j => ![false, false, false, false, true, true, false, true, true, true, true] j
  | 5, j => ![false, false, false, false, false, true, true, true, true, true, true] j
  | 6, j => ![false, false, false, false, true, false, true, true, true, true, true] j
  | 7, j => ![false, true, true, true, false, false, false, true, true, true, false] j
  | 8, j => ![false, true, true, true, false, false, false, false, true, true, true] j
  | 9, j => ![true, true, true, true, false, false, false, false, false, true, true] j
  | 10, j => ![true, true, true, true, false, false, false, true, false, false, true] j

/-- The explicit 5-regular 11-vertex reflexive tournament `T11_reg`. -/
def t11Reg : ReflRel (Fin 11) where
  rel i j := t11RegAdj i j = true
  refl i := by fin_cases i <;> decide

/-- Numerator (`× 22`) of the single directed 5-cycle circulation `h = (1/22)·1_{(0→7→2→6→10→0)}`
on `T11_reg`. -/
def t11H22 : Fin 11 → Fin 11 → ℕ
  | 0, 7 => 1
  | 7, 2 => 1
  | 2, 6 => 1
  | 6, 10 => 1
  | 10, 0 => 1
  | _, _ => 0

/-- Numerator (`× 22`) of the exact Type-1 flow `f1(i, k, b)` on `T11_reg` (56 nonzero entries). -/
def t11F1_22 : Fin 11 → Fin 11 → Fin 11 → ℕ
  | 0, 1, 7 => 1 | 0, 2, 7 => 1 | 0, 3, 8 => 1 | 0, 9, 4 => 1 | 0, 10, 5 => 1 | 0, 10, 6 => 1
  | 1, 3, 2 => 2 | 1, 7, 0 => 2 | 1, 8, 4 => 2 | 1, 9, 5 => 2 | 1, 10, 6 => 2
  | 2, 1, 3 => 2 | 2, 7, 0 => 1 | 2, 8, 4 => 1 | 2, 9, 5 => 1 | 2, 10, 6 => 1
  | 3, 2, 1 => 2 | 3, 7, 0 => 2 | 3, 8, 4 => 2 | 3, 9, 5 => 2 | 3, 10, 6 => 2
  | 4, 0, 9 => 2 | 4, 1, 7 => 2 | 4, 2, 8 => 2 | 4, 3, 10 => 2 | 4, 6, 5 => 2
  | 5, 0, 9 => 2 | 5, 1, 7 => 2 | 5, 2, 8 => 2 | 5, 3, 10 => 2 | 5, 4, 6 => 2
  | 6, 0, 9 => 1 | 6, 1, 7 => 1 | 6, 2, 8 => 1 | 6, 3, 10 => 1 | 6, 5, 4 => 2
  | 7, 0, 9 => 1 | 7, 4, 2 => 1 | 7, 5, 3 => 1 | 7, 6, 1 => 1 | 7, 10, 8 => 2
  | 8, 0, 9 => 2 | 8, 4, 2 => 2 | 8, 5, 3 => 2 | 8, 6, 1 => 2 | 8, 7, 10 => 2
  | 9, 4, 3 => 2 | 9, 5, 1 => 2 | 9, 6, 2 => 2 | 9, 7, 10 => 2 | 9, 8, 0 => 2
  | 10, 4, 3 => 1 | 10, 5, 1 => 1 | 10, 6, 2 => 1 | 10, 8, 0 => 1 | 10, 9, 7 => 2
  | _, _, _ => 0

private lemma t11Reg_isRegular : IsRegularTournament t11Reg 5 := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    change t11RegAdj u v = true ↔ ¬ t11RegAdj v u = true
    revert u v huv
    decide
  · intro v
    have hset : strictOut t11Reg.rel v =
        Finset.univ.filter (fun j : Fin 11 => j ≠ v ∧ t11RegAdj v j = true) := by
      ext j; simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hset]; clear hset; revert v; decide

private lemma t11H22_supp : ∀ u a : Fin 11, t11H22 u a ≠ 0 → u ≠ a ∧ t11RegAdj u a = true := by
  decide

private lemma t11H22_euler : ∀ i : Fin 11,
    ∑ a : Fin 11, t11H22 i a = ∑ u : Fin 11, t11H22 u i := by
  decide

private lemma t11F1_22_supp : ∀ i k b : Fin 11, t11F1_22 i k b ≠ 0 →
    t11RegAdj i k ≠ true ∧ b ≠ i ∧ t11RegAdj i b = true ∧ t11RegAdj b k = true := by
  decide

private lemma t11_supply22 : ∀ i k : Fin 11, t11RegAdj i k ≠ true →
    (∑ b : Fin 11, t11F1_22 i k b) +
      (∑ a : Fin 11, if a ≠ k ∧ t11RegAdj a k = true then t11H22 i a else 0) ≤ 2 := by
  decide

private lemma t11_demand22 : ∀ a b : Fin 11, a ≠ b → t11RegAdj b a ≠ true →
    2 ≤ (∑ k : Fin 11, t11F1_22 a k b) +
      (∑ i : Fin 11, if t11RegAdj i b ≠ true then t11H22 i a else 0) := by
  decide

/-- **Theorem 4D (`t11Reg_unweighted_uniform_eulerFactT2_univCFZ`):**
On the unweighted 5-regular 11-vertex tournament `T11_reg`, uniform `p = 1/11` with the single
directed 5-cycle circulation `h = (1/22)·1_{(0→7→2→6→10→0)}` forms an exact `EulerFactT2Cert`,
hence a `HallFlowCert`, certifying full `UniversalCoupledCFZ t11Reg.rel 1`. -/
theorem t11Reg_unweighted_uniform_eulerFactT2_univCFZ :
    IsRegularTournament t11Reg 5 ∧
    Nonempty (EulerFactT2Cert t11Reg (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / 11)) ∧
    Nonempty (HallFlowCert t11Reg (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / 11)) ∧
    UniversalCoupledCFZ t11Reg.rel (fun _ => (1 : ℝ)) := by
  classical
  let ec : EulerFactT2Cert t11Reg (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / 11) :=
    { h := fun u a => (t11H22 u a : ℝ) / 22
      f1 := fun i k b => (t11F1_22 i k b : ℝ) / 22
      h_nonneg := fun u a => by positivity
      h_supp := fun u a hne => by
        have hnz : t11H22 u a ≠ 0 := fun h => hne (by simp [h])
        exact t11H22_supp u a hnz
      h_euler := fun i => by
        have heq : ((∑ a : Fin 11, t11H22 i a : ℕ) : ℝ) = ((∑ u : Fin 11, t11H22 u i : ℕ) : ℝ) :=
          congrArg Nat.cast (t11H22_euler i)
        simp only [Nat.cast_sum] at heq
        rw [← Finset.sum_div, ← Finset.sum_div, heq]
      f1_nonneg := fun i k b => by positivity
      f1_supp := fun i k b hne => by
        have hnz : t11F1_22 i k b ≠ 0 := fun h => hne (by simp [h])
        exact t11F1_22_supp i k b hnz
      supply_le := fun i k hnik => by
        have hnat : ((∑ b : Fin 11, t11F1_22 i k b) +
            (∑ a : Fin 11, if a ≠ k ∧ t11RegAdj a k = true then t11H22 i a else 0) : ℕ) ≤ 2 :=
          t11_supply22 i k hnik
        have hreal : (((∑ b : Fin 11, t11F1_22 i k b) +
            (∑ a : Fin 11, if a ≠ k ∧ t11RegAdj a k = true then t11H22 i a else 0) : ℕ) : ℝ) ≤
              (2 : ℝ) := by exact_mod_cast hnat
        have hrewrite :
            (∑ b : Fin 11, (t11F1_22 i k b : ℝ) / 22) +
              (∑ a : Fin 11, if a ≠ k ∧ t11Reg.rel a k then
                (t11H22 i a : ℝ) / 22 * 1 else 0) =
              (((∑ b : Fin 11, t11F1_22 i k b) +
                (∑ a : Fin 11, if a ≠ k ∧ t11RegAdj a k = true then t11H22 i a else 0) : ℕ) : ℝ) /
                22 := by
          push_cast
          rw [add_div, Finset.sum_div, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl (fun a _ => ?_)
          by_cases h : a ≠ k ∧ t11RegAdj a k = true <;> simp [t11Reg, h]
        rw [hrewrite]
        linarith
      demand_ge := fun a b hab hnba => by
        have hnat : 2 ≤ (∑ k : Fin 11, t11F1_22 a k b) +
            (∑ i : Fin 11, if t11RegAdj i b ≠ true then t11H22 i a else 0) :=
          t11_demand22 a b hab hnba
        have hreal : (2 : ℝ) ≤ (((∑ k : Fin 11, t11F1_22 a k b) +
            (∑ i : Fin 11, if t11RegAdj i b ≠ true then t11H22 i a else 0) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hrewrite :
            (∑ k : Fin 11, (t11F1_22 a k b : ℝ) / 22) +
              (∑ i : Fin 11, if ¬ t11Reg.rel i b then (t11H22 i a : ℝ) / 22 * 1 else 0) =
              (((∑ k : Fin 11, t11F1_22 a k b) +
                (∑ i : Fin 11, if t11RegAdj i b ≠ true then t11H22 i a else 0) : ℕ) : ℝ) / 22 := by
          push_cast
          rw [add_div, Finset.sum_div, Finset.sum_div]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases h : t11RegAdj i b = true <;> simp [t11Reg, h]
        rw [hrewrite]
        linarith }
  have hfc := eulerFactT2Cert_to_hallFlowCert t11Reg_isRegular.1 (fun _ => zero_le_one) ec
  have hU : UniversalCoupledCFZ t11Reg.rel (fun _ => 1) :=
    hallFlowCert_implies_universalCoupledCFZ t11Reg (fun _ => 1) (fun _ => (1 : ℝ) / 11)
      (fun _ => by positivity) (by simp) hfc
  exact ⟨t11Reg_isRegular, ⟨ec⟩, ⟨hfc⟩, hU⟩

/-- Binary indicator `1_{0 → {4, 5, 6}}` refuting `unif T1_only` on unweighted `T11_reg`. -/
def t11UnifT1Pred (e : Fin 11 × Fin 11) : Bool :=
  e.1 == 0 && (e.2 == 4 || e.2 == 5 || e.2 == 6)

/-- Binary indicator `1_{{1, 2, 3} → 0}` refuting `unif T2_only` on unweighted `T11_reg`. -/
def t11UnifT2Pred (e : Fin 11 × Fin 11) : Bool :=
  (e.1 == 1 || e.1 == 2 || e.1 == 3) && e.2 == 0

private lemma t11_unifT1_rows_int :
    ∑ i : Fin 11, boolUnitRowType1 t11RegAdj t11UnifT1Pred i = 1 := by
  decide

private lemma t11_unifT2_rows_int :
    ∑ i : Fin 11, boolUnitRowType2 t11RegAdj t11UnifT2Pred i = 1 := by
  decide

/-- **Theorem 4E (`t11Reg_unweighted_uniform_T1_and_T2_fail`):**
On unweighted `T11_reg`, BOTH pure Type-1 uniform averaging (`unif T1_only`) and pure Type-2
uniform averaging (`unif T2_only`) fail by exact `+1/11 > 0`! -/
theorem t11Reg_unweighted_uniform_T1_and_T2_fail :
    (∑ i : Fin 11, ((1 : ℝ) / 11) *
      univCFZRowType1 t11Reg.rel (fun _ => 1)
        (fun e => if t11UnifT1Pred e = true then 1 else 0) i = 1 / 11) ∧
    (∑ i : Fin 11, ((1 : ℝ) / 11) *
      univCFZRowType2 t11Reg.rel (fun _ => 1)
        (fun e => if t11UnifT2Pred e = true then 1 else 0) i = 1 / 11) := by
  constructor
  · rw [← Finset.mul_sum]
    have hsum : ∑ i : Fin 11, univCFZRowType1 t11Reg.rel (fun _ => 1)
        (fun e => if t11UnifT1Pred e = true then 1 else 0) i = (1 : ℝ) := by
      have h1 : ∀ i : Fin 11, univCFZRowType1 t11Reg.rel (fun _ => 1)
          (fun e => if t11UnifT1Pred e = true then 1 else 0) i =
          (boolUnitRowType1 t11RegAdj t11UnifT1Pred i : ℝ) :=
        fun i => univCFZRowType1_unit_indicator_eq_int t11RegAdj t11UnifT1Pred i
      rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Int.cast_sum, t11_unifT1_rows_int]
      norm_num
    rw [hsum, mul_one]
  · rw [← Finset.mul_sum]
    have hsum : ∑ i : Fin 11, univCFZRowType2 t11Reg.rel (fun _ => 1)
        (fun e => if t11UnifT2Pred e = true then 1 else 0) i = (1 : ℝ) := by
      have h1 : ∀ i : Fin 11, univCFZRowType2 t11Reg.rel (fun _ => 1)
          (fun e => if t11UnifT2Pred e = true then 1 else 0) i =
          (boolUnitRowType2 t11RegAdj t11UnifT2Pred i : ℝ) :=
        fun i => univCFZRowType2_unit_indicator_eq_int t11RegAdj t11UnifT2Pred i
      rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Int.cast_sum, t11_unifT2_rows_int]
      norm_num
    rw [hsum, mul_one]

end Theorem4FBadRegularAndT11

/-! ## Section 5: Theorem 5 — Complete Exact Unweighted Fisher Refutations (`q_src` at `n = 3, 4`
and `q_sink` at `n = 9`) -/

section Theorem5FisherRefutations

/-- Fisher–Ryan source equilibrium `q_src`: `p ≥ 0`, `∑ p = 1`, and `pᵀ (A - Aᵀ) ≥ 0`
(at every vertex `j`, incoming mass `∑_{i → j} p_i` dominates outgoing mass `∑_{j → i} p_i`). -/
def IsFisherSrc {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) (p : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ p i) ∧ (∑ i : V, p i = 1) ∧
    ∀ j : V, ∑ i ∈ strictOut T.rel j, p i ≤ ∑ i ∈ strictIn T.rel j, p i

/-- Fisher sink equilibrium `q_sink`: `p ≥ 0`, `∑ p = 1`, and `(A - Aᵀ) p ≥ 0`
(at every vertex `i`, outgoing mass `∑_{i → j} p_j` dominates incoming mass `∑_{j → i} p_j`). -/
def IsFisherSink {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) (p : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ p i) ∧ (∑ i : V, p i = 1) ∧
    ∀ i : V, ∑ j ∈ strictIn T.rel i, p j ≤ ∑ j ∈ strictOut T.rel i, p j

/-- Adjacency matrix of the transitive 3-tournament `T₃`. -/
def t3TransAdj : Fin 3 → Fin 3 → Bool
  | 0, j => ![true, true, true] j
  | 1, j => ![false, true, true] j
  | 2, j => ![false, false, true] j

/-- The reflexive transitive 3-tournament `T₃`. -/
def t3Trans : ReflRel (Fin 3) where
  rel i j := t3TransAdj i j = true
  refl i := by fin_cases i <;> decide

/-- Fisher source equilibrium `q₃ = ![1, 0, 0]` on `T₃`. -/
def q3Src : Fin 3 → ℝ := ![1, 0, 0]

/-- Binary witness `z₃ = 1_{(0,1), (0,2)}` refuting `q3Src` on `T₃`. -/
def z3Pred (e : Fin 3 × Fin 3) : Bool :=
  e.1 == 0 && (e.2 == 1 || e.2 == 2)

/-- Adjacency matrix of the unique strongly connected 4-tournament `T₄`. -/
def t4SCAdj : Fin 4 → Fin 4 → Bool
  | 0, j => ![true, true, true, false] j
  | 1, j => ![false, true, true, false] j
  | 2, j => ![false, false, true, true] j
  | 3, j => ![true, true, false, true] j

/-- The reflexive strongly connected 4-tournament `T₄`. -/
def t4SC : ReflRel (Fin 4) where
  rel i j := t4SCAdj i j = true
  refl i := by fin_cases i <;> decide

/-- Fisher source equilibrium `q₄ = ![1/3, 0, 1/3, 1/3]` on strongly connected `T₄`. -/
noncomputable def q4Src : Fin 4 → ℝ := ![1 / 3, 0, 1 / 3, 1 / 3]

/-- Binary witness `z₄ = 1_{(0, 1)}` refuting `q4Src` on `T₄`. -/
def z4Pred (e : Fin 4 × Fin 4) : Bool :=
  e.1 == 0 && e.2 == 1

private lemma t3Trans_isTourn : IsTournament t3Trans := by
  intro u v huv; change t3TransAdj u v = true ↔ ¬ t3TransAdj v u = true
  revert u v huv; decide

private lemma t4SC_isTourn : IsTournament t4SC := by
  intro u v huv; change t4SCAdj u v = true ↔ ¬ t4SCAdj v u = true
  revert u v huv; decide

private lemma t3_rows_eq :
    ∀ i : Fin 3, boolUnitRow t3TransAdj z3Pred i = (![2, 0, 0] : Fin 3 → ℤ) i := by
  decide

private lemma t4_rows_eq :
    ∀ i : Fin 4, boolUnitRow t4SCAdj z4Pred i = (![1, 0, 0, 0] : Fin 4 → ℤ) i := by
  decide

/-- **Theorem 5A (`t3_and_t4SC_refute_fisherSrc`):**
Exact in-kernel refutation of Fisher–Ryan `q_src` (`pᵀ(A - Aᵀ) ≥ 0`) on BOTH:
1. `T₃` (`n = 3`, exact payoff `+2 > 0`, `¬ Nonempty (HallFlowCert t3Trans 1 q3Src)`), and
2. Strongly connected `T₄` (`n = 4`, exact payoff `+1/3 > 0`,
   `¬ Nonempty (HallFlowCert t4SC 1 q4Src)`). -/
theorem t3_and_t4SC_refute_fisherSrc :
    IsTournament t3Trans ∧ IsFisherSrc t3Trans q3Src ∧
    (∑ i : Fin 3, q3Src i *
      univCFZRow t3Trans.rel (fun _ => 1)
        (fun e => if z3Pred e = true then 1 else 0) i = 2) ∧
    ¬ Nonempty (HallFlowCert t3Trans (fun _ => 1) q3Src) ∧
    IsTournament t4SC ∧ IsFisherSrc t4SC q4Src ∧
    (∑ i : Fin 4, q4Src i *
      univCFZRow t4SC.rel (fun _ => 1)
        (fun e => if z4Pred e = true then 1 else 0) i = 1 / 3) ∧
    ¬ Nonempty (HallFlowCert t4SC (fun _ => 1) q4Src) := by
  classical
  have hq3_fish : IsFisherSrc t3Trans q3Src := by
    refine ⟨fun i => by fin_cases i <;> simp [q3Src], ?_, fun j => ?_⟩
    · simp [Fin.sum_univ_succ, q3Src]
    · rw [strictOut, strictIn, Finset.sum_filter, Finset.sum_filter]
      fin_cases j <;> simp [Fin.sum_univ_succ, q3Src, t3Trans, t3TransAdj]
  have hq3_pay :
      ∑ i : Fin 3, q3Src i *
        univCFZRow t3Trans.rel (fun _ => 1)
          (fun e => if z3Pred e = true then 1 else 0) i = 2 := by
    have hr : ∀ i : Fin 3, univCFZRow t3Trans.rel (fun _ => 1)
        (fun e => if z3Pred e = true then 1 else 0) i =
        ((![2, 0, 0] : Fin 3 → ℤ) i : ℝ) := fun i => by
      change univCFZRow (fun u v => t3TransAdj u v = true) (fun _ => 1)
        (fun e => if z3Pred e = true then 1 else 0) i = _
      rw [univCFZRow_unit_indicator_eq_int, t3_rows_eq i]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hr i])]
    simp [Fin.sum_univ_succ, q3Src]
  have hq3_no : ¬ Nonempty (HallFlowCert t3Trans (fun _ => 1) q3Src) := by
    rintro ⟨cert⟩
    have hle := hallFlowCert_implies_weighted_sum_le_zero t3Trans (fun _ => 1) q3Src cert
      (z := fun e => if z3Pred e = true then 1 else 0)
      (fun e => by split_ifs <;> norm_num)
    linarith
  have hq4_fish : IsFisherSrc t4SC q4Src := by
    refine ⟨fun i => by fin_cases i <;> simp [q4Src], ?_, fun j => ?_⟩
    · simp [Fin.sum_univ_succ, q4Src]; norm_num
    · rw [strictOut, strictIn, Finset.sum_filter, Finset.sum_filter]
      fin_cases j <;> simp [Fin.sum_univ_succ, q4Src, t4SC, t4SCAdj]
  have hq4_pay :
      ∑ i : Fin 4, q4Src i *
        univCFZRow t4SC.rel (fun _ => 1)
          (fun e => if z4Pred e = true then 1 else 0) i = 1 / 3 := by
    have hr : ∀ i : Fin 4, univCFZRow t4SC.rel (fun _ => 1)
        (fun e => if z4Pred e = true then 1 else 0) i =
        ((![1, 0, 0, 0] : Fin 4 → ℤ) i : ℝ) := fun i => by
      change univCFZRow (fun u v => t4SCAdj u v = true) (fun _ => 1)
        (fun e => if z4Pred e = true then 1 else 0) i = _
      rw [univCFZRow_unit_indicator_eq_int, t4_rows_eq i]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hr i])]
    simp [Fin.sum_univ_succ, q4Src]
  have hq4_no : ¬ Nonempty (HallFlowCert t4SC (fun _ => 1) q4Src) := by
    rintro ⟨cert⟩
    have hle := hallFlowCert_implies_weighted_sum_le_zero t4SC (fun _ => 1) q4Src cert
      (z := fun e => if z4Pred e = true then 1 else 0)
      (fun e => by split_ifs <;> norm_num)
    linarith
  exact ⟨t3Trans_isTourn, hq3_fish, hq3_pay, hq3_no, t4SC_isTourn, hq4_fish, hq4_pay, hq4_no⟩

/-- Adjacency matrix of the 9-vertex unweighted tournament `T₉ = obs6[1⁵, T₄]`. -/
def t9ObsAdj : Fin 9 → Fin 9 → Bool
  | 0, j => ![true, false, false, false, true, true, true, true, true] j
  | 1, j => ![true, true, false, true, false, false, false, false, false] j
  | 2, j => ![true, true, true, false, false, false, false, false, false] j
  | 3, j => ![true, false, true, true, false, true, true, true, true] j
  | 4, j => ![false, true, true, true, true, false, false, false, false] j
  | 5, j => ![false, true, true, false, true, true, true, true, true] j
  | 6, j => ![false, true, true, false, true, false, true, true, true] j
  | 7, j => ![false, true, true, false, true, false, false, true, true] j
  | 8, j => ![false, true, true, false, true, false, false, false, true] j

/-- The reflexive 9-vertex tournament `T₉ = obs6[1⁵, T₄]`. -/
def t9Obs : ReflRel (Fin 9) where
  rel i j := t9ObsAdj i j = true
  refl i := by fin_cases i <;> decide

/-- Fisher sink equilibrium `q₉ = ![1/3, 1/9, 1/9, 1/9, 1/3, 0, 0, 0, 0]` on `T₉`. -/
noncomputable def q9Sink : Fin 9 → ℝ := ![1 / 3, 1 / 9, 1 / 9, 1 / 9, 1 / 3, 0, 0, 0, 0]

/-- Numerator (`× 9`) of `q9Sink`, used for instant integer verification of `(A - Aᵀ) q₉ ≥ 0`. -/
def q9SinkNum : Fin 9 → ℕ := ![3, 1, 1, 1, 3, 0, 0, 0, 0]

/-- Binary witness `z₉` on 9 arcs of `T₉` refuting `q9Sink` with exact payoff `+1/9`. -/
def z9Pred (e : Fin 9 × Fin 9) : Bool :=
  (e.1 == 0 && (e.2 == 5 || e.2 == 6 || e.2 == 7 || e.2 == 8)) ||
  ((e.1 == 1 || e.1 == 2 || e.1 == 3) && e.2 == 0) ||
  (e.1 == 4 && (e.2 == 1 || e.2 == 2))

private lemma t9Obs_isTourn : IsTournament t9Obs := by
  intro u v huv; change t9ObsAdj u v = true ↔ ¬ t9ObsAdj v u = true
  revert u v huv; decide

private lemma q9Sink_bal_nat : ∀ i : Fin 9,
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j ≠ i ∧ t9ObsAdj j i = true), q9SinkNum j ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j ≠ i ∧ t9ObsAdj i j = true), q9SinkNum j := by
  decide

private lemma t9_rows_eq :
    ∀ i : Fin 9,
      boolUnitRow t9ObsAdj z9Pred i = (![2, -4, -4, 0, 1, -1, -1, -1, -1] : Fin 9 → ℤ) i := by
  decide

/-- **Theorem 5B (`t9Obs_refutes_fisherSink`):**
Exact in-kernel refutation of Fisher sink equilibrium `q_sink` (`(A - Aᵀ) p ≥ 0`) on the
unweighted 9-vertex tournament `T₉ = obs6[1⁵, T₄]`:
1. `IsTournament t9Obs`,
2. `IsFisherSink t9Obs q9Sink`,
3. `∑ i : Fin 9, q9Sink i * univCFZRow t9Obs.rel 1 z₉ i = 1 / 9` (`> 0`),
4. `¬ Nonempty (HallFlowCert t9Obs 1 q9Sink)`. -/
theorem t9Obs_refutes_fisherSink :
    IsTournament t9Obs ∧ IsFisherSink t9Obs q9Sink ∧
    (∑ i : Fin 9, q9Sink i *
      univCFZRow t9Obs.rel (fun _ => 1)
        (fun e => if z9Pred e = true then 1 else 0) i = 1 / 9) ∧
    ¬ Nonempty (HallFlowCert t9Obs (fun _ => 1) q9Sink) := by
  classical
  have hq9_eq : ∀ j : Fin 9, q9Sink j = (q9SinkNum j : ℝ) / 9 := by
    intro j; fin_cases j <;> simp [q9Sink, q9SinkNum] <;> norm_num
  have hq9_fish : IsFisherSink t9Obs q9Sink := by
    refine ⟨fun i => by rw [hq9_eq]; positivity, ?_, fun i => ?_⟩
    · simp [Fin.sum_univ_succ, q9Sink]; norm_num
    · have hnat := q9Sink_bal_nat i
      have hreal :
          ((∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j ≠ i ∧ t9ObsAdj j i = true),
              q9SinkNum j : ℕ) : ℝ) ≤
            ((∑ j ∈ Finset.univ.filter (fun j : Fin 9 => j ≠ i ∧ t9ObsAdj i j = true),
              q9SinkNum j : ℕ) : ℝ) := by exact_mod_cast hnat
      have hsub1 : strictIn t9Obs.rel i =
          Finset.univ.filter (fun j : Fin 9 => j ≠ i ∧ t9ObsAdj j i = true) := by
        ext j; simp only [strictIn, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      have hsub2 : strictOut t9Obs.rel i =
          Finset.univ.filter (fun j : Fin 9 => j ≠ i ∧ t9ObsAdj i j = true) := by
        ext j; simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hsub1, hsub2]
      simp only [hq9_eq, ← Finset.sum_div]
      simp only [Nat.cast_sum] at hreal
      linarith
  have hq9_pay :
      ∑ i : Fin 9, q9Sink i *
        univCFZRow t9Obs.rel (fun _ => 1)
          (fun e => if z9Pred e = true then 1 else 0) i = 1 / 9 := by
    have hr : ∀ i : Fin 9, univCFZRow t9Obs.rel (fun _ => 1)
        (fun e => if z9Pred e = true then 1 else 0) i =
        ((![2, -4, -4, 0, 1, -1, -1, -1, -1] : Fin 9 → ℤ) i : ℝ) := fun i => by
      change univCFZRow (fun u v => t9ObsAdj u v = true) (fun _ => 1)
        (fun e => if z9Pred e = true then 1 else 0) i = _
      rw [univCFZRow_unit_indicator_eq_int, t9_rows_eq i]
    rw [Finset.sum_congr rfl (fun i _ => by rw [hr i])]
    simp [Fin.sum_univ_succ, q9Sink]
    norm_num
  have hq9_no : ¬ Nonempty (HallFlowCert t9Obs (fun _ => 1) q9Sink) := by
    rintro ⟨cert⟩
    have hle := hallFlowCert_implies_weighted_sum_le_zero t9Obs (fun _ => 1) q9Sink cert
      (z := fun e => if z9Pred e = true then 1 else 0)
      (fun e => by split_ifs <;> norm_num)
    linarith
  exact ⟨t9Obs_isTourn, hq9_fish, hq9_pay, hq9_no⟩

end Theorem5FisherRefutations

/-! ## Section 6: Theorem 6 — Complete Blowup Equivalence & Obstruction Matrix
(`A[I_m]`, `A[T_m]`, `A[K_m]`) -/

section Theorem6BlowupMatrix

/-- `A_asym`-dominance condition on `z`: `z(u, v) = 1` on every strict asymmetric arc of `A`. -/
def IsAsymDomZ {V : Type*} (A : ReflRel V) (z : V × V → ℝ) : Prop :=
  ∀ u v : V, A.rel u v → ¬ A.rel v u → z (u, v) = 1

/-- `A_asym`-Dominated Universal Coupled CFZ property for `(A, w)`. -/
def AsymDomUnivCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) → IsAsymDomZ A z →
    ∃ i : V, univCFZRow A.rel w z i ≤ 0

/-- Independent-set blowup `A[I_m]`: intra-fiber relation is equality (`r = s`). -/
def indepBlowupRel {V : Type*} (A : ReflRel V) (m : V → ℕ) :
    ReflRel (Σ i : V, Fin (m i)) where
  rel u v := (u.1 = v.1 ∧ u.2.val = v.2.val) ∨ (u.1 ≠ v.1 ∧ A.rel u.1 v.1)
  refl _ := Or.inl ⟨rfl, rfl⟩

/-- Transitive-tournament blowup `A[T_m]`: intra-fiber relation is linear order (`r ≤ s`). -/
def transBlowupRel {V : Type*} (A : ReflRel V) (m : V → ℕ) :
    ReflRel (Σ i : V, Fin (m i)) where
  rel u v := (u.1 = v.1 ∧ u.2.val ≤ v.2.val) ∨ (u.1 ≠ v.1 ∧ A.rel u.1 v.1)
  refl _ := Or.inl ⟨rfl, le_rfl⟩

/-- Digon-clique blowup `A[K_m]`: intra-fiber relation is total (`True`). -/
def cliqueBlowupRel {V : Type*} (A : ReflRel V) (m : V → ℕ) :
    ReflRel (Σ i : V, Fin (m i)) where
  rel u v := u.1 = v.1 ∨ (u.1 ≠ v.1 ∧ A.rel u.1 v.1)
  refl _ := Or.inl rfl

/-- Zero-intra-fiber lift `liftZeroZ z`: `0` inside fibers and `z(i, j)` across distinct fibers. -/
def liftZeroZ {V : Type*} [DecidableEq V] {m : V → ℕ} (z : V × V → ℝ) :
    (Σ i : V, Fin (m i)) × (Σ i : V, Fin (m i)) → ℝ :=
  fun e => if e.1.1 = e.2.1 then 0 else z (e.1.1, e.2.1)

/-- One-intra-fiber lift `liftOneZ z`: `1` inside fibers and `z(i, j)` across distinct fibers. -/
def liftOneZ {V : Type*} [DecidableEq V] {m : V → ℕ} (z : V × V → ℝ) :
    (Σ i : V, Fin (m i)) × (Σ i : V, Fin (m i)) → ℝ :=
  fun e => if e.1.1 = e.2.1 then 1 else z (e.1.1, e.2.1)

private lemma sigma_eq_iff_val {V : Type*} {m : V → ℕ} {u v : Σ i : V, Fin (m i)} :
    u = v ↔ u.1 = v.1 ∧ u.2.val = v.2.val := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, hval⟩; congr 1; exact Fin.ext hval

/-- **Theorem 6A (`indepBlowup_row_eq_and_preserves`):**
For EVERY reflexive relation `A` (including digons and non-edges), positive multiplicities `m > 0`,
and nonnegative `z`:
1. `indepBlowupRel A m` preserves `IsOriented`;
2. `liftZeroZ z` preserves `IsAsymDomZ`;
3. `univCFZRow (indepBlowupRel A m).rel 1 (liftZeroZ z) x = univCFZRow A.rel m z x.1` for every
   vertex `x`! -/
theorem indepBlowup_row_eq_and_preserves {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (m : V → ℕ) (hm : ∀ i : V, 0 < m i)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e) :
    (IsOriented A → IsOriented (indepBlowupRel A m)) ∧
    (IsAsymDomZ A z → IsAsymDomZ (indepBlowupRel A m) (liftZeroZ (m := m) z)) ∧
    ∀ x : Σ i : V, Fin (m i),
      univCFZRow (indepBlowupRel A m).rel (fun _ => (1 : ℝ)) (liftZeroZ (m := m) z) x =
        univCFZRow A.rel (fun i => (m i : ℝ)) z x.1 := by
  classical
  let A' := indepBlowupRel A m
  let z' := liftZeroZ (m := m) z
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro hOri u v huv hA'uv hA'vu
    rcases hA'uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact huv (sigma_eq_iff_val.mpr ⟨h1, h2⟩)
    · rcases hA'vu with ⟨h3, _⟩ | ⟨_, h4⟩
      · exact h1 h3.symm
      · exact hOri u.1 v.1 h1 h2 h4
  · intro hDom u v hA'uv hnA'vu
    rcases hA'uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (hnA'vu (Or.inl ⟨h1.symm, h2.symm⟩))
    · have hnvu : ¬ A.rel v.1 u.1 := fun h => hnA'vu (Or.inr ⟨h1.symm, h⟩)
      simp only [liftZeroZ, h1, ↓reduceIte]
      exact hDom u.1 v.1 h2 hnvu
  · have hfirst :
        ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y) =
          ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
      calc
        ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)
            = ∑ y : Σ j : V, Fin (m j),
                if y ≠ x ∧ ¬ A'.rel y x then z' (x, y) else 0 := by
          simp only [compatEdges, one_mul, Finset.sum_filter]
        _ = ∑ j : V, ∑ b : Fin (m j),
              if (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨j, b⟩ x then z' (x, ⟨j, b⟩) else 0 :=
          Fintype.sum_sigma _
        _ = ∑ j : V,
              if j ≠ x.1 ∧ ¬ A.rel j x.1 then (m j : ℝ) * z (x.1, j) else 0 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j = x.1
          · subst hj; simp [z', liftZeroZ]
          · have hne : ∀ b : Fin (m j), (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x :=
              fun b h => hj (congrArg Sigma.fst h)
            have hrel : ∀ b : Fin (m j), A'.rel ⟨j, b⟩ x ↔ A.rel j x.1 := fun b => by
              simp [A', indepBlowupRel, hj]
            have hzx : ∀ b : Fin (m j), z' (x, ⟨j, b⟩) = z (x.1, j) := fun b => by
              simp [z', liftZeroZ, Ne.symm hj]
            by_cases hAj : A.rel j x.1
            · simp [hj, hAj, hne, hrel]
            · simp [hj, hAj, hne, hrel, hzx, Finset.sum_const, Fintype.card_fin]
        _ = ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
          rw [compatEdges, Finset.sum_filter]
    have hintra :
        ∀ y : Σ j : V, Fin (m j), y.1 = x.1 → ¬ A'.rel x y →
          (if h : (univGamma A'.rel x y).Nonempty then
            (univGamma A'.rel x y).sup' h z' else 0) = 0 := by
      intro y hyx _
      have hzero : ∀ e ∈ univGamma A'.rel x y, z' e = 0 := by
        rintro ⟨a, b⟩ he
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he
        suffices h : a.1 = b.1 by simp [z', liftZeroZ, h]
        by_contra hab
        rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
        · have hax : a.1 ≠ x.1 := by rw [← hyx]; exact hab
          have hAxa : A.rel x.1 a.1 := by
            rcases hxa with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact False.elim (hax h1.symm)
            · exact h2
          exact he.2.1 (Or.inr ⟨by rw [hyx]; exact hax.symm, by rw [hyx]; exact hAxa⟩)
        · have hby_ne : b.1 ≠ y.1 := by rw [hyx]; exact Ne.symm hab
          have hAby : A.rel b.1 y.1 := by
            rcases hby with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact False.elim (hby_ne h1)
            · exact h2
          exact he.2.1 (Or.inr ⟨Ne.symm hab, by rw [← hyx]; exact hAby⟩)
      by_cases hne : (univGamma A'.rel x y).Nonempty
      · rw [dite_eq_left hne]
        refine le_antisymm (Finset.sup'_le hne _ (fun e he => (hzero e he).le)) ?_
        obtain ⟨e, he⟩ := hne
        rw [← hzero e he]
        exact Finset.le_sup' z' he
      · rw [dite_eq_right hne]
    have hinter :
        ∀ y : Σ j : V, Fin (m j), y.1 ≠ x.1 → ¬ A'.rel x y →
          (if h : (univGamma A'.rel x y).Nonempty then
            (univGamma A'.rel x y).sup' h z' else 0) =
          (if h : (univGamma A.rel x.1 y.1).Nonempty then
            (univGamma A.rel x.1 y.1).sup' h z else 0) := by
      intro y hyx _
      refine le_antisymm ?_ ?_
      · by_cases hne : (univGamma A'.rel x y).Nonempty
        · rw [dite_eq_left hne]
          refine Finset.sup'_le hne _ (fun e he => ?_)
          by_cases heq : e.1.1 = e.2.1
          · simp only [z', liftZeroZ, heq, ↓reduceIte]
            exact nonneg_dite_sup' hz
          · have hproj : (e.1.1, e.2.1) ∈ univGamma A.rel x.1 y.1 := by
              simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and] at he ⊢
              refine ⟨heq, fun hrev => he.2.1 (Or.inr ⟨Ne.symm heq, hrev⟩), ?_⟩
              rcases he.2.2 with ⟨hxa, hby⟩ | ⟨hax, hby⟩
              · left
                refine ⟨?_, congrArg Sigma.fst hby⟩
                rcases hxa with ⟨h1, _⟩ | ⟨_, h2⟩
                · rw [h1]; exact A.refl _
                · exact h2
              · right
                refine ⟨congrArg Sigma.fst hax, ?_⟩
                rcases hby with ⟨h1, _⟩ | ⟨_, h2⟩
                · rw [h1]; exact A.refl _
                · exact h2
            simp only [z', liftZeroZ, heq, ↓reduceIte]
            exact le_dite_sup' hproj
        · rw [dite_eq_right hne]
          exact nonneg_dite_sup' hz
      · by_cases hne : (univGamma A.rel x.1 y.1).Nonempty
        · rw [dite_eq_left hne]
          refine Finset.sup'_le hne _ (fun e he => ?_)
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at he
          rcases e with ⟨a, b⟩
          dsimp only at he
          rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
          · by_cases hax : a = x.1
            · subst hax
              have hmem : (x, y) ∈ univGamma A'.rel x y := by
                simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  true_and]
                refine ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, trivial⟩⟩
                rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                · exact hyx h1
                · exact he.2.1 h2
              have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftZeroZ, Ne.symm hyx]
              rw [← hval]
              exact le_dite_sup' hmem
            · let a' : Σ j : V, Fin (m j) := ⟨a, ⟨0, hm a⟩⟩
              have hmem : (a', y) ∈ univGamma A'.rel x y := by
                simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  true_and]
                refine ⟨fun h => he.1 (congrArg Sigma.fst h), ?_,
                  Or.inl ⟨Or.inr ⟨Ne.symm hax, hxa⟩, trivial⟩⟩
                rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                · exact he.1 h1.symm
                · exact he.2.1 h2
              have hval : z' (a', y) = z (a, y.1) := by simp [z', liftZeroZ, a', he.1]
              rw [← hval]
              exact le_dite_sup' hmem
          · by_cases hby_eq : b = y.1
            · subst hby_eq
              have hmem : (x, y) ∈ univGamma A'.rel x y := by
                simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  true_and]
                refine ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, trivial⟩⟩
                rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                · exact hyx h1
                · exact he.2.1 h2
              have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftZeroZ, Ne.symm hyx]
              rw [← hval]
              exact le_dite_sup' hmem
            · let b' : Σ j : V, Fin (m j) := ⟨b, ⟨0, hm b⟩⟩
              have hmem : (x, b') ∈ univGamma A'.rel x y := by
                simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  true_and]
                refine ⟨fun h => he.1 (congrArg Sigma.fst h), ?_,
                  Or.inr (Or.inr ⟨hby_eq, hby⟩)⟩
                rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                · exact he.1 h1.symm
                · exact he.2.1 h2
              have hval : z' (x, b') = z (x.1, b) := by simp [z', liftZeroZ, b', he.1]
              rw [← hval]
              exact le_dite_sup' hmem
        · rw [dite_eq_right hne]
          exact nonneg_dite_sup' (fun e => by
            simp only [z', liftZeroZ]; split_ifs <;> [exact le_rfl; exact hz _])
    have hsecond :
        ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
            (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
              (univGamma A'.rel x y).sup' h z' else 0) =
          ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
            (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
              (univGamma A.rel x.1 k).sup' h z else 0) := by
      calc
        ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
            (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
              (univGamma A'.rel x y).sup' h z' else 0)
            = ∑ y : Σ k : V, Fin (m k),
                if ¬ A'.rel x y then
                  if h : (univGamma A'.rel x y).Nonempty then
                    (univGamma A'.rel x y).sup' h z' else 0
                else 0 := by simp only [one_mul, Finset.sum_filter]
        _ = ∑ k : V, ∑ v : Fin (m k),
              if ¬ A'.rel x ⟨k, v⟩ then
                if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                  (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
              else 0 := Fintype.sum_sigma _
        _ = ∑ k : V,
              if ¬ A.rel x.1 k then
                (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                  (univGamma A.rel x.1 k).sup' h z else 0)
              else 0 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hkx : k = x.1
          · subst hkx
            simp only [A.refl, not_true_eq_false, ↓reduceIte]
            refine Finset.sum_eq_zero (fun v _ => ?_)
            by_cases hrel : ¬ A'.rel x ⟨x.1, v⟩
            · rw [ite_eq_left hrel, hintra ⟨x.1, v⟩ rfl hrel]
            · rw [ite_eq_right hrel]
          · have hrel_iff : ∀ v : Fin (m k), A'.rel x ⟨k, v⟩ ↔ A.rel x.1 k := fun v => by
              simp [A', indepBlowupRel, Ne.symm hkx]
            by_cases hAk : A.rel x.1 k
            · simp [hAk, hrel_iff]
            · simp only [hAk, not_false_eq_true, ↓reduceIte]
              calc
                ∑ v : Fin (m k),
                    (if ¬ A'.rel x ⟨k, v⟩ then
                      if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                        (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
                    else 0)
                    = ∑ _v : Fin (m k),
                        (if h : (univGamma A.rel x.1 k).Nonempty then
                          (univGamma A.rel x.1 k).sup' h z else 0) := by
                  refine Finset.sum_congr rfl (fun v _ => ?_)
                  have hn : ¬ A'.rel x ⟨k, v⟩ := fun h => hAk ((hrel_iff v).mp h)
                  rw [ite_eq_left hn, hinter ⟨k, v⟩ hkx hn]
                _ = (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                      (univGamma A.rel x.1 k).sup' h z else 0) := by
                  simp [Finset.sum_const, Fintype.card_fin]
        _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
              (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                (univGamma A.rel x.1 k).sup' h z else 0) := by
          rw [Finset.sum_filter]
    simp only [univCFZRow]
    rw [hfirst, hsecond]

open Classical in
/-- Helper: under `transBlowupRel A m`, every intra-fiber non-arc `(x, y)` has `univGamma = ∅`,
and every inter-fiber non-arc `(x, y)` has `univGamma` whose elements all cross fibers and have
the exact same `z`-values as `univGamma A.rel x.1 y.1` for ANY `z'` agreeing with `z` across
fibers! -/
private lemma transBlowup_gamma_second_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (m : V → ℕ) (hm : ∀ i : V, 0 < m i)
    (z : V × V → ℝ) (z' : (Σ i : V, Fin (m i)) × (Σ i : V, Fin (m i)) → ℝ)
    (hz'_inter : ∀ u v : Σ i : V, Fin (m i), u.1 ≠ v.1 → z' (u, v) = z (u.1, v.1))
    (x : Σ i : V, Fin (m i)) :
    ∑ y ∈ Finset.univ.filter (fun y => ¬ (transBlowupRel A m).rel x y),
        (1 : ℝ) * (if h : (univGamma (transBlowupRel A m).rel x y).Nonempty then
          (univGamma (transBlowupRel A m).rel x y).sup' h z' else 0) =
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
        (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
          (univGamma A.rel x.1 k).sup' h z else 0) := by
  classical
  let A' := transBlowupRel A m
  -- Every intra-fiber non-arc `(x, y)` (`y.1 = x.1 ∧ ¬ A'.rel x y`) has EMPTY `univGamma`!
  have hintra_empty :
      ∀ y : Σ j : V, Fin (m j), y.1 = x.1 → ¬ A'.rel x y → univGamma A'.rel x y = ∅ := by
    intro y hyx hnxy
    have hlt : y.2.val < x.2.val := by
      have hle : ¬ x.2.val ≤ y.2.val := fun h => hnxy (Or.inl ⟨hyx.symm, h⟩)
      omega
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ he
    simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
    by_cases hab : a.1 = b.1
    · rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
      · have hle_xa : x.2.val ≤ a.2.val := by
          rcases hxa with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact False.elim (h1 (hyx.symm.trans hab.symm))
        exact he.2.1 (Or.inl ⟨hab.symm, by omega⟩)
      · have hle_by : b.2.val ≤ y.2.val := by
          rcases hby with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact False.elim (h1 (hab.symm.trans hyx.symm))
        exact he.2.1 (Or.inl ⟨hab.symm, by omega⟩)
    · rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
      · have hax : a.1 ≠ x.1 := by rw [← hyx]; exact hab
        have hAxa : A.rel x.1 a.1 := by
          rcases hxa with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact False.elim (hax h1.symm)
          · exact h2
        exact he.2.1 (Or.inr ⟨by rw [hyx]; exact hax.symm, by rw [hyx]; exact hAxa⟩)
      · have hby_ne : b.1 ≠ y.1 := by rw [hyx]; exact Ne.symm hab
        have hAby : A.rel b.1 y.1 := by
          rcases hby with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact False.elim (hby_ne h1)
          · exact h2
        exact he.2.1 (Or.inr ⟨Ne.symm hab, by rw [← hyx]; exact hAby⟩)
  -- Every inter-fiber non-arc `(x, y)` (`y.1 ≠ x.1 ∧ ¬ A'.rel x y`) has EVERY `e ∈ univGamma`
  -- crossing fibers (`e.1.1 ≠ e.2.1`), so `sup'` matches identically!
  have hinter :
      ∀ y : Σ j : V, Fin (m j), y.1 ≠ x.1 → ¬ A'.rel x y →
        (if h : (univGamma A'.rel x y).Nonempty then
          (univGamma A'.rel x y).sup' h z' else 0) =
        (if h : (univGamma A.rel x.1 y.1).Nonempty then
          (univGamma A.rel x.1 y.1).sup' h z else 0) := by
    intro y hyx hnxy
    have hnAxy : ¬ A.rel x.1 y.1 := fun h => hnxy (Or.inr ⟨hyx.symm, h⟩)
    have hproj_mem : ∀ e ∈ univGamma A'.rel x y,
        e.1.1 ≠ e.2.1 ∧ (e.1.1, e.2.1) ∈ univGamma A.rel x.1 y.1 := by
      rintro ⟨a, b⟩ he
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
      have hab : a.1 ≠ b.1 := by
        intro hEq
        rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
        · rcases hxa with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hyx (hEq.symm.trans h1.symm)
          · exact hnAxy (hEq ▸ h2)
        · rcases hby with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hyx (h1.symm.trans hEq.symm)
          · exact hnAxy (hEq.symm ▸ h2)
      refine ⟨hab, ?_⟩
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨hab, fun hrev => he.2.1 (Or.inr ⟨hab.symm, hrev⟩), ?_⟩
      rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
      · left
        refine ⟨?_, rfl⟩
        rcases hxa with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [h1]; exact A.refl _
        · exact h2
      · right
        refine ⟨rfl, ?_⟩
        rcases hby with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [h1]; exact A.refl _
        · exact h2
    have hlift_mem : ∀ e ∈ univGamma A.rel x.1 y.1,
        ∃ e' ∈ univGamma A'.rel x y, e'.1.1 = e.1 ∧ e'.2.1 = e.2 := by
      rintro ⟨a, b⟩ he
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
      rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
      · by_cases hax : a = x.1
        · subst hax
          refine ⟨(x, y), ?_, rfl, rfl⟩
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, trivial⟩⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hyx h1
          · exact he.2.1 h2
        · let a' : Σ j : V, Fin (m j) := ⟨a, ⟨0, hm a⟩⟩
          refine ⟨(a', y), ?_, rfl, rfl⟩
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨fun h => he.1 (congrArg Sigma.fst h), ?_,
            Or.inl ⟨Or.inr ⟨Ne.symm hax, hxa⟩, trivial⟩⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact he.1 h1.symm
          · exact he.2.1 h2
      · by_cases hby_eq : b = y.1
        · subst hby_eq
          refine ⟨(x, y), ?_, rfl, rfl⟩
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, trivial⟩⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hyx h1
          · exact he.2.1 h2
        · let b' : Σ j : V, Fin (m j) := ⟨b, ⟨0, hm b⟩⟩
          refine ⟨(x, b'), ?_, rfl, rfl⟩
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨fun h => he.1 (congrArg Sigma.fst h), ?_,
            Or.inr (Or.inr ⟨hby_eq, hby⟩)⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact he.1 h1.symm
          · exact he.2.1 h2
    by_cases hne : (univGamma A.rel x.1 y.1).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨e₀', he₀', _, _⟩ := hlift_mem e₀ he₀
      have hne' : (univGamma A'.rel x y).Nonempty := ⟨e₀', he₀'⟩
      rw [dite_eq_left hne', dite_eq_left ⟨e₀, he₀⟩]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne' _ (fun e he => ?_)
        have hp := hproj_mem e he
        rw [hz'_inter e.1 e.2 hp.1]
        exact Finset.le_sup' z hp.2
      · refine Finset.sup'_le ⟨e₀, he₀⟩ _ (fun e he => ?_)
        obtain ⟨e', he', h1, h2⟩ := hlift_mem e he
        have hp := hproj_mem e' he'
        have hval : z' e' = z e := by
          rw [hz'_inter e'.1 e'.2 hp.1, h1, h2]
        rw [← hval]
        exact Finset.le_sup' z' he'
    · have hne' : ¬ (univGamma A'.rel x y).Nonempty := by
        rintro ⟨e, he⟩
        exact hne ⟨(e.1.1, e.2.1), (hproj_mem e he).2⟩
      rw [dite_eq_right hne', dite_eq_right hne]
  calc
    ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
        (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
          (univGamma A'.rel x y).sup' h z' else 0)
        = ∑ y : Σ k : V, Fin (m k),
            if ¬ A'.rel x y then
              if h : (univGamma A'.rel x y).Nonempty then
                (univGamma A'.rel x y).sup' h z' else 0
            else 0 := by simp only [one_mul, Finset.sum_filter]
    _ = ∑ k : V, ∑ v : Fin (m k),
          if ¬ A'.rel x ⟨k, v⟩ then
            if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
              (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
          else 0 := Fintype.sum_sigma _
    _ = ∑ k : V,
          if ¬ A.rel x.1 k then
            (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
              (univGamma A.rel x.1 k).sup' h z else 0)
          else 0 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hkx : k = x.1
      · subst hkx
        simp only [A.refl, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        by_cases hrel : ¬ A'.rel x ⟨x.1, v⟩
        · rw [ite_eq_left hrel, hintra_empty ⟨x.1, v⟩ rfl hrel]
          simp
        · rw [ite_eq_right hrel]
      · have hrel_iff : ∀ v : Fin (m k), A'.rel x ⟨k, v⟩ ↔ A.rel x.1 k := fun v => by
          simp [A', transBlowupRel, Ne.symm hkx]
        by_cases hAk : A.rel x.1 k
        · simp [hAk, hrel_iff]
        · simp only [hAk, not_false_eq_true, ↓reduceIte]
          calc
            ∑ v : Fin (m k),
                (if ¬ A'.rel x ⟨k, v⟩ then
                  if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                    (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
                else 0)
                = ∑ _v : Fin (m k),
                    (if h : (univGamma A.rel x.1 k).Nonempty then
                      (univGamma A.rel x.1 k).sup' h z else 0) := by
              refine Finset.sum_congr rfl (fun v _ => ?_)
              have hn : ¬ A'.rel x ⟨k, v⟩ := fun h => hAk ((hrel_iff v).mp h)
              rw [ite_eq_left hn, hinter ⟨k, v⟩ hkx hn]
            _ = (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                  (univGamma A.rel x.1 k).sup' h z else 0) := by
              simp [Finset.sum_const, Fintype.card_fin]
    _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
          (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
            (univGamma A.rel x.1 k).sup' h z else 0) := by
      rw [Finset.sum_filter]

/-- **Theorem 6B (`transBlowup_liftZeroZ_row_eq`):**
For EVERY reflexive relation `A` (arbitrary non-edges `F` AND digons allowed!), every `m > 0`,
and every `z : V × V → ℝ`, `transBlowupRel A m` with `liftZeroZ z` satisfies the EXACT row
equality `univCFZRow (transBlowupRel A m).rel 1 (liftZeroZ z) x = univCFZRow A.rel m z x.1`. -/
theorem transBlowup_liftZeroZ_row_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (m : V → ℕ) (hm : ∀ i : V, 0 < m i)
    (z : V × V → ℝ) (x : Σ i : V, Fin (m i)) :
    univCFZRow (transBlowupRel A m).rel (fun _ => (1 : ℝ)) (liftZeroZ (m := m) z) x =
      univCFZRow A.rel (fun i => (m i : ℝ)) z x.1 := by
  classical
  let A' := transBlowupRel A m
  let z' := liftZeroZ (m := m) z
  have hfirst :
      ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y) =
        ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
    calc
      ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)
          = ∑ y : Σ j : V, Fin (m j),
              if y ≠ x ∧ ¬ A'.rel y x then z' (x, y) else 0 := by
        simp only [compatEdges, one_mul, Finset.sum_filter]
      _ = ∑ j : V, ∑ b : Fin (m j),
            if (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨j, b⟩ x then z' (x, ⟨j, b⟩) else 0 :=
        Fintype.sum_sigma _
      _ = ∑ j : V,
            if j ≠ x.1 ∧ ¬ A.rel j x.1 then (m j : ℝ) * z (x.1, j) else 0 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : j = x.1
        · subst hj; simp [z', liftZeroZ]
        · have hne : ∀ b : Fin (m j), (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x :=
            fun b h => hj (congrArg Sigma.fst h)
          have hrel : ∀ b : Fin (m j), A'.rel ⟨j, b⟩ x ↔ A.rel j x.1 := fun b => by
            simp [A', transBlowupRel, hj]
          have hzx : ∀ b : Fin (m j), z' (x, ⟨j, b⟩) = z (x.1, j) := fun b => by
            simp [z', liftZeroZ, Ne.symm hj]
          by_cases hAj : A.rel j x.1
          · simp [hj, hAj, hne, hrel]
          · simp [hj, hAj, hne, hrel, hzx, Finset.sum_const, Fintype.card_fin]
      _ = ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
        rw [compatEdges, Finset.sum_filter]
  have hsecond := transBlowup_gamma_second_sum_eq A m hm z z'
    (fun u v huv => by simp [z', liftZeroZ, huv]) x
  simp only [univCFZRow]
  rw [hfirst, hsecond]

/-- Directed 4-cycle `C₄` adjacency (with non-edges) used for the `A[T_m]` `liftOneZ` obstruction
witness. -/
def c4Adj : Fin 4 → Fin 4 → Bool
  | 0, j => ![true, true, false, false] j
  | 1, j => ![false, true, true, false] j
  | 2, j => ![false, false, true, true] j
  | 3, j => ![true, false, false, true] j

/-- Reflexive directed 4-cycle `C₄`. -/
def c4Rel : ReflRel (Fin 4) where
  rel i j := c4Adj i j = true
  refl i := by fin_cases i <;> decide

/-- Reflexive 2-vertex digon `K₂`. -/
def k2Digon : ReflRel (Fin 2) where
  rel _ _ := True
  refl _ := trivial

/-- **Theorem 6C (`transBlowup_liftOneZ_exact_shift`):**
For EVERY reflexive relation `A`, every `m > 0`, and every `z : V × V → ℝ`:
1. `liftOneZ z` preserves `IsAsymDomZ`;
2. Exact shift identity:
   `univCFZRow (transBlowupRel A m).rel 1 (liftOneZ z) x`
   `= univCFZRow A.rel m z x.1 + (m x.1 - 1 - x.2.val)`;
3. Fiber-sink preservation: `min_row == min_base` (equality holds at every fiber sink
   `r = m i - 1`, and `(∃ x, row' x ≤ 0) ↔ (∃ i, row i ≤ 0)`);
4. Explicit obstruction witnesses:
   - On `C₄` with `m = ![2, 1, 1, 1]`, `A[T_m]` with `liftOneZ` shifts vertex `(0, 0)` strictly
     by `+1` (`row_T(0, 0) = 1 ≠ 0 = row_I(0, 0)`), breaking `A_asym`-Dominated row equality;
   - On digon `K₂` with `m = ![2, 1]`, `K₂[T_m]` creates a directed 3-cycle! -/
theorem transBlowup_liftOneZ_exact_shift {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (m : V → ℕ) (hm : ∀ i : V, 0 < m i) (z : V × V → ℝ) :
    (IsAsymDomZ A z → IsAsymDomZ (transBlowupRel A m) (liftOneZ (m := m) z)) ∧
    (∀ x : Σ i : V, Fin (m i),
      univCFZRow (transBlowupRel A m).rel (fun _ => (1 : ℝ)) (liftOneZ (m := m) z) x =
        univCFZRow A.rel (fun i => (m i : ℝ)) z x.1 + ((m x.1 - 1 - x.2.val : ℕ) : ℝ)) ∧
    ((∃ x : Σ i : V, Fin (m i),
        univCFZRow (transBlowupRel A m).rel (fun _ => (1 : ℝ)) (liftOneZ (m := m) z) x ≤ 0) ↔
      (∃ i : V, univCFZRow A.rel (fun j => (m j : ℝ)) z i ≤ 0)) ∧
    (∃ a b c : Σ i : Fin 2, Fin ((![2, 1] : Fin 2 → ℕ) i),
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      (transBlowupRel k2Digon ![2, 1]).rel a b ∧
      (transBlowupRel k2Digon ![2, 1]).rel b c ∧
      (transBlowupRel k2Digon ![2, 1]).rel c a) := by
  classical
  let A' := transBlowupRel A m
  let z' := liftOneZ (m := m) z
  have hDom : IsAsymDomZ A z → IsAsymDomZ A' z' := by
    intro hD u v hA'uv hnA'vu
    by_cases h1 : u.1 = v.1
    · simp [z', liftOneZ, h1]
    · simp only [z', liftOneZ, h1, ↓reduceIte]
      have hAuv : A.rel u.1 v.1 := by
        rcases hA'uv with ⟨h, _⟩ | ⟨_, h⟩
        · exact False.elim (h1 h)
        · exact h
      have hnAvu : ¬ A.rel v.1 u.1 := fun h => hnA'vu (Or.inr ⟨Ne.symm h1, h⟩)
      exact hD u.1 v.1 hAuv hnAvu
  have hshift : ∀ x : Σ i : V, Fin (m i),
      univCFZRow A'.rel (fun _ => (1 : ℝ)) z' x =
        univCFZRow A.rel (fun i => (m i : ℝ)) z x.1 + ((m x.1 - 1 - x.2.val : ℕ) : ℝ) := by
    intro x
    have hfirst :
        ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y) =
          (∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j)) +
            ((m x.1 - 1 - x.2.val : ℕ) : ℝ) := by
      have hintra_cnt :
          (Finset.univ.filter (fun b : Fin (m x.1) => x.2.val < b.val)).card =
            m x.1 - 1 - x.2.val := by
        have hbij :
            (Finset.univ.filter (fun b : Fin (m x.1) => x.2.val < b.val)).image Fin.val =
              Finset.Ioo x.2.val (m x.1) := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
          constructor
          · rintro ⟨b, hb, rfl⟩; exact ⟨hb, b.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioo]
        omega
      calc
        ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)
            = ∑ y : Σ j : V, Fin (m j),
                if y ≠ x ∧ ¬ A'.rel y x then z' (x, y) else 0 := by
          simp only [compatEdges, one_mul, Finset.sum_filter]
        _ = ∑ j : V, ∑ b : Fin (m j),
              if (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨j, b⟩ x then z' (x, ⟨j, b⟩) else 0 :=
          Fintype.sum_sigma _
        _ = ∑ j : V,
              ((if j ≠ x.1 ∧ ¬ A.rel j x.1 then (m j : ℝ) * z (x.1, j) else 0) +
                (if j = x.1 then ((m x.1 - 1 - x.2.val : ℕ) : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j = x.1
          · subst hj
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
            have hcond : ∀ b : Fin (m x.1),
                (((⟨x.1, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨x.1, b⟩ x) ↔ x.2.val < b.val) := by
              intro b
              simp only [A', transBlowupRel, ne_eq, not_true_eq_false, false_and, or_false,
                true_and, sigma_eq_iff_val]
              omega
            calc
              ∑ b : Fin (m x.1),
                  (if (⟨x.1, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨x.1, b⟩ x then
                    z' (x, ⟨x.1, b⟩)
                  else 0)
                  = ∑ b : Fin (m x.1), if x.2.val < b.val then (1 : ℝ) else 0 := by
                refine Finset.sum_congr rfl (fun b _ => ?_)
                by_cases hb : x.2.val < b.val
                · rw [ite_eq_left ((hcond b).mpr hb), ite_eq_left hb]; simp [z', liftOneZ]
                · rw [ite_eq_right (fun h => hb ((hcond b).mp h)), ite_eq_right hb]
              _ = ((Finset.univ.filter (fun b : Fin (m x.1) => x.2.val < b.val)).card : ℝ) := by
                simp [Finset.sum_boole]
              _ = ((m x.1 - 1 - x.2.val : ℕ) : ℝ) := by rw [hintra_cnt]
          · simp only [hj, ↓reduceIte, add_zero]
            have hne : ∀ b : Fin (m j), (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x :=
              fun b h => hj (congrArg Sigma.fst h)
            have hrel : ∀ b : Fin (m j), A'.rel ⟨j, b⟩ x ↔ A.rel j x.1 := fun b => by
              simp [A', transBlowupRel, hj]
            have hzx : ∀ b : Fin (m j), z' (x, ⟨j, b⟩) = z (x.1, j) := fun b => by
              simp [z', liftOneZ, Ne.symm hj]
            by_cases hAj : A.rel j x.1
            · simp [hj, hAj, hne, hrel]
            · simp [hj, hAj, hne, hrel, hzx, Finset.sum_const, Fintype.card_fin]
        _ = (∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j)) +
              ((m x.1 - 1 - x.2.val : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, compatEdges, Finset.sum_filter]
          simp
    have hsecond := transBlowup_gamma_second_sum_eq A m hm z z'
      (fun u v huv => by simp [z', liftOneZ, huv]) x
    simp only [univCFZRow]
    rw [hfirst, hsecond]
    ring
  have hmin_iff :
      (∃ x : Σ i : V, Fin (m i), univCFZRow A'.rel (fun _ => (1 : ℝ)) z' x ≤ 0) ↔
        ∃ i : V, univCFZRow A.rel (fun j => (m j : ℝ)) z i ≤ 0 := by
    constructor
    · rintro ⟨x, hx⟩
      rw [hshift x] at hx
      exact ⟨x.1, by linarith [Nat.cast_nonneg (α := ℝ) (m x.1 - 1 - x.2.val)]⟩
    · rintro ⟨i, hi⟩
      let sink : Σ j : V, Fin (m j) := ⟨i, ⟨m i - 1, by have := hm i; omega⟩⟩
      refine ⟨sink, ?_⟩
      rw [hshift sink]
      have hzero : m i - 1 - (m i - 1) = 0 := Nat.sub_self _
      change univCFZRow A.rel (fun j => (m j : ℝ)) z i + ((m i - 1 - (m i - 1) : ℕ) : ℝ) ≤ 0
      rw [hzero]
      simpa using hi
  have hc3 :
      ∃ a b c : Σ i : Fin 2, Fin ((![2, 1] : Fin 2 → ℕ) i),
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        (transBlowupRel k2Digon ![2, 1]).rel a b ∧
        (transBlowupRel k2Digon ![2, 1]).rel b c ∧
        (transBlowupRel k2Digon ![2, 1]).rel c a := by
    refine ⟨⟨0, ⟨0, by decide⟩⟩, ⟨0, ⟨1, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg (fun u => u.2.val) h; norm_num at this
    · intro h; have := congrArg Sigma.fst h; norm_num at this
    · intro h; have := congrArg Sigma.fst h; norm_num at this
    · exact Or.inl ⟨rfl, by decide⟩
    · exact Or.inr ⟨by decide, trivial⟩
    · exact Or.inr ⟨by decide, trivial⟩
  exact ⟨hDom, hshift, hmin_iff, hc3⟩

/-- Explicit `C₄[T_{[2,1,1,1]}]` vs. `C₄[I_{[2,1,1,1]}]` row-equality separation under
`A_asym`-Dominated `z = 1_{E_asym}`: vertex `(0, 0)` has `row_T = 1` vs `row_I = row_base = 0`! -/
theorem c4_transBlowup_liftOneZ_obstruction :
    let m : Fin 4 → ℕ := ![2, 1, 1, 1]
    let z : Fin 4 × Fin 4 → ℝ := fun e =>
      if c4Adj e.1 e.2 = true ∧ c4Adj e.2 e.1 ≠ true then 1 else 0
    let x₀ : Σ i : Fin 4, Fin (m i) := ⟨0, ⟨0, by decide⟩⟩
    univCFZRow c4Rel.rel (fun i => (m i : ℝ)) z 0 = 0 ∧
    univCFZRow (indepBlowupRel c4Rel m).rel (fun _ => (1 : ℝ)) (liftZeroZ (m := m) z) x₀ = 0 ∧
    univCFZRow (transBlowupRel c4Rel m).rel (fun _ => (1 : ℝ)) (liftOneZ (m := m) z) x₀ = 1 := by
  classical
  intro m z x₀
  have hm : ∀ i : Fin 4, 0 < m i := fun i => by fin_cases i <;> decide
  have hz_nn : ∀ e : Fin 4 × Fin 4, 0 ≤ z e := fun e => by
    dsimp only [z]; split_ifs <;> norm_num
  have hbase : univCFZRow c4Rel.rel (fun i => (m i : ℝ)) z 0 = 0 := by
    have hpos : ∑ j ∈ compatEdges c4Rel.rel 0, (m j : ℝ) * z (0, j) = 1 := by
      rw [compatEdges, Finset.sum_filter]
      simp [Fin.sum_univ_succ, c4Rel, c4Adj, m, z]
    have hneg :
        ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => ¬ c4Rel.rel 0 k),
            (m k : ℝ) * (if h : (univGamma c4Rel.rel 0 k).Nonempty then
              (univGamma c4Rel.rel 0 k).sup' h z else 0) = 1 := by
      rw [Finset.sum_filter]
      have hsup : ∀ k : Fin 4,
          (if h : (univGamma c4Rel.rel 0 k).Nonempty then
            (univGamma c4Rel.rel 0 k).sup' h z else 0) =
            if boolGammaHit c4Adj (fun e => c4Adj e.1 e.2 && !c4Adj e.2 e.1) 0 k = true then
              (1 : ℝ)
            else 0 := by
        intro k
        have hz_eq : z = (fun e : Fin 4 × Fin 4 =>
            if (c4Adj e.1 e.2 && !c4Adj e.2 e.1) = true then (1 : ℝ) else 0) := by
          funext e; dsimp only [z]; cases c4Adj e.1 e.2 <;> cases c4Adj e.2 e.1 <;> simp
        change (if h : (univGamma (fun u v => c4Adj u v = true) 0 k).Nonempty then
          (univGamma (fun u v => c4Adj u v = true) 0 k).sup' h z else 0) = _
        rw [hz_eq]
        simp only [sup'_indicator_eq, univGamma_hit_iff_bool]
      have hhit : ∀ k : Fin 4,
          boolGammaHit c4Adj (fun e => c4Adj e.1 e.2 && !c4Adj e.2 e.1) 0 k =
            (![false, true, true, false] : Fin 4 → Bool) k := by
        decide
      have hrew :
          (∑ k : Fin 4,
            if ¬ c4Rel.rel 0 k then
              (m k : ℝ) * (if h : (univGamma c4Rel.rel 0 k).Nonempty then
                (univGamma c4Rel.rel 0 k).sup' h z else 0)
            else 0) =
          ∑ k : Fin 4,
            if ¬ c4Rel.rel 0 k then
              (m k : ℝ) * (if (![false, true, true, false] : Fin 4 → Bool) k = true then
                (1 : ℝ) else 0)
            else 0 :=
        Finset.sum_congr rfl (fun k _ => by rw [hsup k, hhit k])
      rw [hrew]
      simp [Fin.sum_univ_succ, c4Rel, c4Adj, m]
    simp only [univCFZRow]
    rw [hpos, hneg]
    norm_num
  have hI := (indepBlowup_row_eq_and_preserves c4Rel m hm z hz_nn).2.2 x₀
  have hT := (transBlowup_liftOneZ_exact_shift c4Rel m hm z).2.1 x₀
  refine ⟨hbase, ?_, ?_⟩
  · rw [hI]; exact hbase
  · rw [hT, hbase]
    change (0 : ℝ) + ((2 - 1 - 0 : ℕ) : ℝ) = 1
    norm_num

/-- **Theorem 6D (`digonCliqueBlowup_asymDom_row_eq`):**
For EVERY reflexive relation `A`, positive multiplicities `m > 0`, and EVERY `z : V × V → ℝ`:
1. `cliqueBlowupRel A m` preserves `IsSemiComplete`;
2. `liftZeroZ z` preserves `IsAsymDomZ`;
3. Exact row identity:
   `univCFZRow (cliqueBlowupRel A m).rel 1 (liftZeroZ z) x = univCFZRow A.rel m z x.1`! -/
theorem digonCliqueBlowup_asymDom_row_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (m : V → ℕ) (hm : ∀ i : V, 0 < m i) (z : V × V → ℝ) :
    (IsSemiComplete A → IsSemiComplete (cliqueBlowupRel A m)) ∧
    (IsAsymDomZ A z → IsAsymDomZ (cliqueBlowupRel A m) (liftZeroZ (m := m) z)) ∧
    ∀ x : Σ i : V, Fin (m i),
      univCFZRow (cliqueBlowupRel A m).rel (fun _ => (1 : ℝ)) (liftZeroZ (m := m) z) x =
        univCFZRow A.rel (fun i => (m i : ℝ)) z x.1 := by
  classical
  let A' := cliqueBlowupRel A m
  let z' := liftZeroZ (m := m) z
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro hSC u v _
    by_cases h1 : u.1 = v.1
    · exact Or.inl (Or.inl h1)
    · rcases hSC u.1 v.1 h1 with h | h
      · exact Or.inl (Or.inr ⟨h1, h⟩)
      · exact Or.inr (Or.inr ⟨Ne.symm h1, h⟩)
  · intro hDom u v hA'uv hnA'vu
    rcases hA'uv with h1 | ⟨h1, h2⟩
    · exact False.elim (hnA'vu (Or.inl h1.symm))
    · have hnvu : ¬ A.rel v.1 u.1 := fun h => hnA'vu (Or.inr ⟨h1.symm, h⟩)
      simp only [liftZeroZ, h1, ↓reduceIte]
      exact hDom u.1 v.1 h2 hnvu
  · have hfirst :
        ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y) =
          ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
      calc
        ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)
            = ∑ y : Σ j : V, Fin (m j),
                if y ≠ x ∧ ¬ A'.rel y x then z' (x, y) else 0 := by
          simp only [compatEdges, one_mul, Finset.sum_filter]
        _ = ∑ j : V, ∑ b : Fin (m j),
              if (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨j, b⟩ x then z' (x, ⟨j, b⟩) else 0 :=
          Fintype.sum_sigma _
        _ = ∑ j : V,
              if j ≠ x.1 ∧ ¬ A.rel j x.1 then (m j : ℝ) * z (x.1, j) else 0 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j = x.1
          · subst hj; simp [A', cliqueBlowupRel]
          · have hne : ∀ b : Fin (m j), (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x :=
              fun b h => hj (congrArg Sigma.fst h)
            have hrel : ∀ b : Fin (m j), A'.rel ⟨j, b⟩ x ↔ A.rel j x.1 := fun b => by
              simp [A', cliqueBlowupRel, hj]
            have hzx : ∀ b : Fin (m j), z' (x, ⟨j, b⟩) = z (x.1, j) := fun b => by
              simp [z', liftZeroZ, Ne.symm hj]
            by_cases hAj : A.rel j x.1
            · simp [hj, hAj, hne, hrel]
            · simp [hj, hAj, hne, hrel, hzx, Finset.sum_const, Fintype.card_fin]
        _ = ∑ j ∈ compatEdges A.rel x.1, (m j : ℝ) * z (x.1, j) := by
          rw [compatEdges, Finset.sum_filter]
    have hinter :
        ∀ y : Σ j : V, Fin (m j), y.1 ≠ x.1 → ¬ A'.rel x y →
          (if h : (univGamma A'.rel x y).Nonempty then
            (univGamma A'.rel x y).sup' h z' else 0) =
          (if h : (univGamma A.rel x.1 y.1).Nonempty then
            (univGamma A.rel x.1 y.1).sup' h z else 0) := by
      intro y hyx _
      have hproj_mem : ∀ e ∈ univGamma A'.rel x y,
          e.1.1 ≠ e.2.1 ∧ (e.1.1, e.2.1) ∈ univGamma A.rel x.1 y.1 := by
        rintro ⟨a, b⟩ he
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he
        have hab : a.1 ≠ b.1 := fun hEq => he.2.1 (Or.inl hEq.symm)
        refine ⟨hab, ?_⟩
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hab, fun hrev => he.2.1 (Or.inr ⟨hab.symm, hrev⟩), ?_⟩
        rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
        · left
          refine ⟨?_, rfl⟩
          rcases hxa with h1 | ⟨_, h2⟩
          · rw [h1]; exact A.refl _
          · exact h2
        · right
          refine ⟨rfl, ?_⟩
          rcases hby with h1 | ⟨_, h2⟩
          · rw [h1]; exact A.refl _
          · exact h2
      have hlift_mem : ∀ e ∈ univGamma A.rel x.1 y.1,
          ∃ e' ∈ univGamma A'.rel x y, e'.1.1 = e.1 ∧ e'.2.1 = e.2 := by
        rintro ⟨a, b⟩ he
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he
        rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
        · by_cases hax : a = x.1
          · subst hax
            refine ⟨(x, y), ?_, rfl, rfl⟩
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            refine ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, trivial⟩⟩
            rintro (h1 | ⟨_, h2⟩)
            · exact hyx h1
            · exact he.2.1 h2
          · let a' : Σ j : V, Fin (m j) := ⟨a, ⟨0, hm a⟩⟩
            refine ⟨(a', y), ?_, rfl, rfl⟩
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            refine ⟨fun h => he.1 (congrArg Sigma.fst h), ?_,
              Or.inl ⟨Or.inr ⟨Ne.symm hax, hxa⟩, trivial⟩⟩
            rintro (h1 | ⟨_, h2⟩)
            · exact he.1 h1.symm
            · exact he.2.1 h2
        · by_cases hby_eq : b = y.1
          · subst hby_eq
            refine ⟨(x, y), ?_, rfl, rfl⟩
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            refine ⟨fun h => hyx (congrArg Sigma.fst h).symm, ?_, Or.inl ⟨A'.refl x, trivial⟩⟩
            rintro (h1 | ⟨_, h2⟩)
            · exact hyx h1
            · exact he.2.1 h2
          · let b' : Σ j : V, Fin (m j) := ⟨b, ⟨0, hm b⟩⟩
            refine ⟨(x, b'), ?_, rfl, rfl⟩
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            refine ⟨fun h => he.1 (congrArg Sigma.fst h), ?_,
              Or.inr (Or.inr ⟨hby_eq, hby⟩)⟩
            rintro (h1 | ⟨_, h2⟩)
            · exact he.1 h1.symm
            · exact he.2.1 h2
      by_cases hne : (univGamma A.rel x.1 y.1).Nonempty
      · obtain ⟨e₀, he₀⟩ := hne
        obtain ⟨e₀', he₀', _, _⟩ := hlift_mem e₀ he₀
        have hne' : (univGamma A'.rel x y).Nonempty := ⟨e₀', he₀'⟩
        rw [dite_eq_left hne', dite_eq_left ⟨e₀, he₀⟩]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hne' _ (fun e he => ?_)
          have hp := hproj_mem e he
          simp only [z', liftZeroZ, hp.1, ↓reduceIte]
          exact Finset.le_sup' z hp.2
        · refine Finset.sup'_le ⟨e₀, he₀⟩ _ (fun e he => ?_)
          obtain ⟨e', he', h1, h2⟩ := hlift_mem e he
          have hp := hproj_mem e' he'
          have hval : z' e' = z e := by
            change (if e'.1.1 = e'.2.1 then 0 else z (e'.1.1, e'.2.1)) = z e
            rw [ite_eq_right hp.1, h1, h2]
          rw [← hval]
          exact Finset.le_sup' z' he'
      · have hne' : ¬ (univGamma A'.rel x y).Nonempty := by
          rintro ⟨e, he⟩
          exact hne ⟨(e.1.1, e.2.1), (hproj_mem e he).2⟩
        rw [dite_eq_right hne', dite_eq_right hne]
    have hsecond :
        ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
            (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
              (univGamma A'.rel x y).sup' h z' else 0) =
          ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
            (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
              (univGamma A.rel x.1 k).sup' h z else 0) := by
      calc
        ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
            (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
              (univGamma A'.rel x y).sup' h z' else 0)
            = ∑ y : Σ k : V, Fin (m k),
                if ¬ A'.rel x y then
                  if h : (univGamma A'.rel x y).Nonempty then
                    (univGamma A'.rel x y).sup' h z' else 0
                else 0 := by simp only [one_mul, Finset.sum_filter]
        _ = ∑ k : V, ∑ v : Fin (m k),
              if ¬ A'.rel x ⟨k, v⟩ then
                if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                  (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
              else 0 := Fintype.sum_sigma _
        _ = ∑ k : V,
              if ¬ A.rel x.1 k then
                (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                  (univGamma A.rel x.1 k).sup' h z else 0)
              else 0 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hkx : k = x.1
          · subst hkx
            simp [A', cliqueBlowupRel, A.refl]
          · have hrel_iff : ∀ v : Fin (m k), A'.rel x ⟨k, v⟩ ↔ A.rel x.1 k := fun v => by
              simp [A', cliqueBlowupRel, Ne.symm hkx]
            by_cases hAk : A.rel x.1 k
            · simp [hAk, hrel_iff]
            · simp only [hAk, not_false_eq_true, ↓reduceIte]
              calc
                ∑ v : Fin (m k),
                    (if ¬ A'.rel x ⟨k, v⟩ then
                      if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                        (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
                    else 0)
                    = ∑ _v : Fin (m k),
                        (if h : (univGamma A.rel x.1 k).Nonempty then
                          (univGamma A.rel x.1 k).sup' h z else 0) := by
                  refine Finset.sum_congr rfl (fun v _ => ?_)
                  have hn : ¬ A'.rel x ⟨k, v⟩ := fun h => hAk ((hrel_iff v).mp h)
                  rw [ite_eq_left hn, hinter ⟨k, v⟩ hkx hn]
                _ = (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                      (univGamma A.rel x.1 k).sup' h z else 0) := by
                  simp [Finset.sum_const, Fintype.card_fin]
        _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel x.1 k),
              (m k : ℝ) * (if h : (univGamma A.rel x.1 k).Nonempty then
                (univGamma A.rel x.1 k).sup' h z else 0) := by
          rw [Finset.sum_filter]
    simp only [univCFZRow]
    rw [hfirst, hsecond]

/-! ### Weight Lipschitz Continuity, Relabelling Invariance, and Unweighted ↔ Real-Weighted
Equivalences -/

private lemma univCFZRow_lipschitz_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w₁ w₂ : V → ℝ) {z : V × V → ℝ}
    (hz : ∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) (i : V) :
    |univCFZRow A w₁ z i - univCFZRow A w₂ z i| ≤ 2 * ∑ j : V, |w₁ j - w₂ j| := by
  classical
  let M : V → ℝ := fun k =>
    if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0
  have hM_bound : ∀ k : V, |M k| ≤ 1 := by
    intro k
    dsimp only [M]
    by_cases hne : (univGamma A i k).Nonempty
    · rw [dite_eq_left hne]
      have hnn : 0 ≤ (univGamma A i k).sup' hne z := by
        obtain ⟨e, he⟩ := hne; exact le_trans (hz e).1 (Finset.le_sup' z he)
      have hle1 : (univGamma A i k).sup' hne z ≤ 1 :=
        Finset.sup'_le hne _ (fun e _ => (hz e).2)
      rw [abs_of_nonneg hnn]; exact hle1
    · rw [dite_eq_right hne, abs_zero]; exact zero_le_one
  have h1 :
      |∑ j ∈ compatEdges A i, w₁ j * z (i, j) - ∑ j ∈ compatEdges A i, w₂ j * z (i, j)| ≤
        ∑ j : V, |w₁ j - w₂ j| := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ j ∈ compatEdges A i, (w₁ j * z (i, j) - w₂ j * z (i, j))|
          ≤ ∑ j ∈ compatEdges A i, |w₁ j * z (i, j) - w₂ j * z (i, j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ compatEdges A i, |w₁ j - w₂ j| := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg (hz (i, j)).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hz (i, j)).2
      _ ≤ ∑ j : V, |w₁ j - w₂ j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  have h2 :
      |∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₁ k * M k -
          ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₂ k * M k| ≤
        ∑ j : V, |w₁ j - w₂ j| := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), (w₁ k * M k - w₂ k * M k)|
          ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), |w₁ k * M k - w₂ k * M k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), |w₁ k - w₂ k| := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hM_bound k)
      _ ≤ ∑ j : V, |w₁ j - w₂ j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  have hdiff :
      univCFZRow A w₁ z i - univCFZRow A w₂ z i =
        ((∑ j ∈ compatEdges A i, w₁ j * z (i, j)) - ∑ j ∈ compatEdges A i, w₂ j * z (i, j)) -
          ((∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₁ k * M k) -
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₂ k * M k) := by
    simp only [univCFZRow, M]; ring
  rw [hdiff]
  calc
    |((∑ j ∈ compatEdges A i, w₁ j * z (i, j)) - ∑ j ∈ compatEdges A i, w₂ j * z (i, j)) -
        ((∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₁ k * M k) -
          ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₂ k * M k)|
        ≤ |∑ j ∈ compatEdges A i, w₁ j * z (i, j) - ∑ j ∈ compatEdges A i, w₂ j * z (i, j)| +
            |∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₁ k * M k -
              ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k), w₂ k * M k| := abs_sub _ _
    _ ≤ 2 * ∑ j : V, |w₁ j - w₂ j| := by linarith

private lemma univCFZRow_scale_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (c : ℝ) (i : V) :
    univCFZRow A (fun j => c * w j) z i = c * univCFZRow A w z i := by
  classical
  simp only [univCFZRow, mul_assoc, ← Finset.mul_sum, mul_sub]

/-- Pullback of a reflexive relation along an equivalence `e : W ≃ V`. -/
private def comapReflRel {V W : Type*} (e : W ≃ V) (A : ReflRel V) : ReflRel W where
  rel u v := A.rel (e u) (e v)
  refl u := A.refl (e u)

private lemma univCFZRow_comap_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (A : ReflRel V)
    (w : V → ℝ) (z : V × V → ℝ) (i : W) :
    univCFZRow (comapReflRel e A).rel (fun u => w (e u)) (fun p => z (e p.1, e p.2)) i =
      univCFZRow A.rel w z (e i) := by
  classical
  simp only [univCFZRow]
  congr 1
  · rw [compatEdges, compatEdges, Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ (fun j => ?_)
    by_cases hji : j ≠ i <;> by_cases hA : A.rel (e j) (e i) <;>
      simp [comapReflRel, e.injective.ne_iff, hji, hA]
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ (fun k => ?_)
    have hsup :
        (if h : (univGamma (comapReflRel e A).rel i k).Nonempty then
          (univGamma (comapReflRel e A).rel i k).sup' h (fun p => z (e p.1, e p.2))
        else 0) =
        (if h : (univGamma A.rel (e i) (e k)).Nonempty then
          (univGamma A.rel (e i) (e k)).sup' h z
        else 0) := by
      let φ : W × W ≃ V × V := Equiv.prodCongr e e
      have himg : (univGamma (comapReflRel e A).rel i k).map φ.toEmbedding =
          univGamma A.rel (e i) (e k) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_map, univGamma, φ, Equiv.toEmbedding_apply, Equiv.prodCongr_apply,
          Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        simp only [comapReflRel]
        constructor
        · rintro ⟨⟨u, v⟩, ⟨huv, hnvu, hcases⟩, hEq⟩
          simp only [Prod.map_apply, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          refine ⟨e.injective.ne huv, hnvu, ?_⟩
          rcases hcases with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨h1, rfl⟩
          · exact Or.inr ⟨rfl, h2⟩
        · rintro ⟨hab, hnba, hcases⟩
          refine ⟨(e.symm a, e.symm b), ?_, by simp⟩
          simp only [Equiv.apply_symm_apply]
          refine ⟨fun h => hab (by simpa using congrArg e h), hnba, ?_⟩
          rcases hcases with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨h1, by simp⟩
          · exact Or.inr ⟨by simp, h2⟩
      by_cases hne : (univGamma (comapReflRel e A).rel i k).Nonempty
      · have hne' : (univGamma A.rel (e i) (e k)).Nonempty := by
          rw [← himg]; exact hne.map
        rw [dite_eq_left hne, dite_eq_left hne']
        simp only [← himg, Finset.sup'_map]
        rfl
      · have hne' : ¬ (univGamma A.rel (e i) (e k)).Nonempty := by
          rw [← himg]; simpa using hne
        rw [dite_eq_right hne, dite_eq_right hne']
    by_cases hA : A.rel (e i) (e k)
    · have hA' : (comapReflRel e A).rel i k := hA
      rw [ite_eq_right (not_not.mpr hA'), ite_eq_right (not_not.mpr hA)]
    · have hA' : ¬ (comapReflRel e A).rel i k := hA
      rw [ite_eq_left hA', ite_eq_left hA, hsup]

/-- **Theorem 6E (`digonCliqueBlowup_asymDom_unweighted_iff_realWeighted`):**
Exact unweighted `↔` real-weighted equivalence for `A_asym`-Dominated Universal Coupled CFZ on
semicomplete reflexive digraphs (`IsSemiComplete`) via the digon-clique blowup `A[K_m]`:
unweighted `AsymDomUnivCFZ` on all finite semicomplete digraphs `Fin N` holds IF AND ONLY IF
real-weighted `AsymDomUnivCFZ` holds for ALL finite nonempty semicomplete digraphs and ALL
nonnegative real weight vectors `w ≥ 0`! -/
theorem digonCliqueBlowup_asymDom_unweighted_iff_realWeighted :
    (∀ (N : ℕ), 0 < N → ∀ (A : ReflRel (Fin N)),
        IsSemiComplete A → AsymDomUnivCFZ A (fun _ => (1 : ℝ))) ↔
      (∀ (N : ℕ), 0 < N → ∀ (A : ReflRel (Fin N)) (w : Fin N → ℝ),
        IsSemiComplete A → (∀ v : Fin N, 0 ≤ w v) → AsymDomUnivCFZ A w) := by
  classical
  constructor
  · intro hunw N hN A w hSC hw z hz hDom
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    by_contra hcontra
    push Not at hcontra
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin N => univCFZRow A.rel w z i) Finset.univ_nonempty
    set δ : ℝ := univCFZRow A.rel w z i₀
    have hδ_pos : 0 < δ := hcontra i₀
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (N : ℝ) / δ)
    let M : ℕ := M₀ + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_gt : 2 * (N : ℝ) / δ < (M : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ M₀)
    let m : Fin N → ℕ := fun i => ⌊(M : ℝ) * w i⌋₊ + 1
    have hm_pos : ∀ i : Fin N, 0 < m i := fun i => Nat.succ_pos _
    let w' : Fin N → ℝ := fun i => (m i : ℝ) / (M : ℝ)
    -- Transfer `cliqueBlowupRel A m` to `Fin K`.
    let K : ℕ := Fintype.card (Σ i : Fin N, Fin (m i))
    have hK_pos : 0 < K := by
      have : Nonempty (Σ i : Fin N, Fin (m i)) := ⟨⟨⟨0, hN⟩, ⟨0, hm_pos ⟨0, hN⟩⟩⟩⟩
      exact Fintype.card_pos
    let e : Fin K ≃ Σ i : Fin N, Fin (m i) := (Fintype.equivFin (Σ i : Fin N, Fin (m i))).symm
    let AK := comapReflRel e (cliqueBlowupRel A m)
    have hAK_SC : IsSemiComplete AK := by
      intro u v huv
      exact (digonCliqueBlowup_asymDom_row_eq A m hm_pos z).1 hSC (e u) (e v) (e.injective.ne huv)
    let zK : Fin K × Fin K → ℝ := fun p => liftZeroZ (m := m) z (e p.1, e p.2)
    have hzK_Icc : ∀ p : Fin K × Fin K, 0 ≤ zK p ∧ zK p ≤ 1 := fun p => by
      dsimp only [zK, liftZeroZ]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hz _
    have hzK_Dom : IsAsymDomZ AK zK := fun u v huv hnvu =>
      (digonCliqueBlowup_asymDom_row_eq A m hm_pos z).2.1 hDom (e u) (e v) huv hnvu
    obtain ⟨u, hu⟩ := hunw K hK_pos AK hAK_SC zK hzK_Icc hzK_Dom
    rw [univCFZRow_comap_equiv e (cliqueBlowupRel A m) (fun _ => (1 : ℝ)) (liftZeroZ (m := m) z) u]
      at hu
    rw [(digonCliqueBlowup_asymDom_row_eq A m hm_pos z).2.2 (e u)] at hu
    let i : Fin N := (e u).1
    have hw'_row : univCFZRow A.rel w' z i ≤ 0 := by
      have hsc : univCFZRow A.rel w' z i =
          (1 / (M : ℝ)) * univCFZRow A.rel (fun j => (m j : ℝ)) z i := by
        have heq : w' = fun j => (1 / (M : ℝ)) * (m j : ℝ) := by
          funext j; simp only [w', one_div_mul_eq_div]
        rw [heq, univCFZRow_scale_weight]
      rw [hsc]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
    have hdiff_sum : ∑ j : Fin N, |w j - w' j| ≤ (N : ℝ) / (M : ℝ) := by
      calc
        ∑ j : Fin N, |w j - w' j| ≤ ∑ _j : Fin N, (1 : ℝ) / (M : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hfl : (⌊(M : ℝ) * w j⌋₊ : ℝ) ≤ (M : ℝ) * w j :=
            Nat.floor_le (mul_nonneg hM_pos.le (hw j))
          have hlt : (M : ℝ) * w j < (⌊(M : ℝ) * w j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hm_cast : (m j : ℝ) = (⌊(M : ℝ) * w j⌋₊ : ℝ) + 1 := by
            dsimp only [m]; push_cast; rfl
          have hle1 : w' j - w j ≤ 1 / (M : ℝ) := by
            dsimp only [w']; rw [hm_cast, sub_le_iff_le_add, div_le_iff₀ hM_pos]
            have : (1 / (M : ℝ) + w j) * (M : ℝ) = 1 + (M : ℝ) * w j := by
              field_simp [hM_pos.ne']
            linarith
          have hge0 : 0 ≤ w' j - w j := by
            dsimp only [w']; rw [hm_cast, sub_nonneg, le_div_iff₀ hM_pos]
            linarith
          rw [abs_sub_comm, abs_of_nonneg hge0]
          exact hle1
        _ = (N : ℝ) / (M : ℝ) := by simp [div_eq_mul_inv]
    have hlip := univCFZRow_lipschitz_weight A.rel w w' hz i
    have h2N : 2 * ((N : ℝ) / (M : ℝ)) < δ := by
      rw [div_lt_iff₀ hδ_pos] at hM_gt
      have hmul : 2 * ((N : ℝ) / (M : ℝ)) * (M : ℝ) = 2 * (N : ℝ) := by
        field_simp [hM_pos.ne']
      nlinarith
    have hgap : δ ≤ univCFZRow A.rel w z i := hi₀_min i (Finset.mem_univ i)
    have hupper := (abs_le.mp hlip).2
    linarith
  · intro hreal N hN A hSC
    exact hreal N hN A (fun _ => 1) hSC (fun _ => zero_le_one)

/-- **Theorem 6F (`indepBlowup_oriented_and_asymDom_unweighted_iff_realWeighted`):**
Exact unweighted `↔` real-weighted equivalence via the independent-set blowup `A[I_m]` for BOTH:
1. Oriented `UniversalCoupledCFZ`, and
2. Oriented `A_asym`-Dominated `AsymDomUnivCFZ`! -/
theorem indepBlowup_oriented_and_asymDom_unweighted_iff_realWeighted :
    ((∀ (N : ℕ), 0 < N → ∀ (A : ReflRel (Fin N)),
        IsOriented A → UniversalCoupledCFZ A.rel (fun _ => (1 : ℝ))) ↔
      (∀ (N : ℕ), 0 < N → ∀ (A : ReflRel (Fin N)) (w : Fin N → ℝ),
        IsOriented A → (∀ v : Fin N, 0 ≤ w v) → UniversalCoupledCFZ A.rel w)) ∧
    ((∀ (N : ℕ), 0 < N → ∀ (A : ReflRel (Fin N)),
        IsOriented A → AsymDomUnivCFZ A (fun _ => (1 : ℝ))) ↔
      (∀ (N : ℕ), 0 < N → ∀ (A : ReflRel (Fin N)) (w : Fin N → ℝ),
        IsOriented A → (∀ v : Fin N, 0 ≤ w v) → AsymDomUnivCFZ A w)) := by
  classical
  -- Shared approximation helper using `indepBlowupRel A m`.
  have hstep :
      ∀ (N : ℕ), 0 < N → ∀ (A : ReflRel (Fin N)) (w : Fin N → ℝ) (z : Fin N × Fin N → ℝ),
        IsOriented A → (∀ v : Fin N, 0 ≤ w v) → (∀ e, 0 ≤ z e ∧ z e ≤ 1) →
        (∀ (K : ℕ), 0 < K → ∀ (AK : ReflRel (Fin K)) (zK : Fin K × Fin K → ℝ),
          IsOriented AK → (∀ p, 0 ≤ zK p ∧ zK p ≤ 1) →
          (IsAsymDomZ A z → IsAsymDomZ AK zK) →
          ∃ u : Fin K, univCFZRow AK.rel (fun _ => (1 : ℝ)) zK u ≤ 0) →
        ∃ i : Fin N, univCFZRow A.rel w z i ≤ 0 := by
    intro N hN A w z hOri hw hz hgen
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    by_contra hcontra
    push Not at hcontra
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin N => univCFZRow A.rel w z i) Finset.univ_nonempty
    set δ : ℝ := univCFZRow A.rel w z i₀
    have hδ_pos : 0 < δ := hcontra i₀
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * (N : ℝ) / δ)
    let M : ℕ := M₀ + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hM_gt : 2 * (N : ℝ) / δ < (M : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ M₀)
    let m : Fin N → ℕ := fun i => ⌊(M : ℝ) * w i⌋₊ + 1
    have hm_pos : ∀ i : Fin N, 0 < m i := fun i => Nat.succ_pos _
    let w' : Fin N → ℝ := fun i => (m i : ℝ) / (M : ℝ)
    let K : ℕ := Fintype.card (Σ i : Fin N, Fin (m i))
    have hK_pos : 0 < K := by
      have : Nonempty (Σ i : Fin N, Fin (m i)) := ⟨⟨⟨0, hN⟩, ⟨0, hm_pos ⟨0, hN⟩⟩⟩⟩
      exact Fintype.card_pos
    let e : Fin K ≃ Σ i : Fin N, Fin (m i) := (Fintype.equivFin (Σ i : Fin N, Fin (m i))).symm
    let AK := comapReflRel e (indepBlowupRel A m)
    have hpres := indepBlowup_row_eq_and_preserves A m hm_pos z (fun p => (hz p).1)
    have hAK_Ori : IsOriented AK := fun u v huv h1 h2 =>
      hpres.1 hOri (e u) (e v) (e.injective.ne huv) h1 h2
    let zK : Fin K × Fin K → ℝ := fun p => liftZeroZ (m := m) z (e p.1, e p.2)
    have hzK_Icc : ∀ p : Fin K × Fin K, 0 ≤ zK p ∧ zK p ≤ 1 := fun p => by
      dsimp only [zK, liftZeroZ]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hz _
    have hzK_Dom : IsAsymDomZ A z → IsAsymDomZ AK zK := fun hDom u v huv hnvu =>
      hpres.2.1 hDom (e u) (e v) huv hnvu
    obtain ⟨u, hu⟩ := hgen K hK_pos AK zK hAK_Ori hzK_Icc hzK_Dom
    rw [univCFZRow_comap_equiv e (indepBlowupRel A m) (fun _ => (1 : ℝ)) (liftZeroZ (m := m) z) u]
      at hu
    rw [hpres.2.2 (e u)] at hu
    let i : Fin N := (e u).1
    have hw'_row : univCFZRow A.rel w' z i ≤ 0 := by
      have hsc : univCFZRow A.rel w' z i =
          (1 / (M : ℝ)) * univCFZRow A.rel (fun j => (m j : ℝ)) z i := by
        have heq : w' = fun j => (1 / (M : ℝ)) * (m j : ℝ) := by
          funext j; simp only [w', one_div_mul_eq_div]
        rw [heq, univCFZRow_scale_weight]
      rw [hsc]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
    have hdiff_sum : ∑ j : Fin N, |w j - w' j| ≤ (N : ℝ) / (M : ℝ) := by
      calc
        ∑ j : Fin N, |w j - w' j| ≤ ∑ _j : Fin N, (1 : ℝ) / (M : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hfl : (⌊(M : ℝ) * w j⌋₊ : ℝ) ≤ (M : ℝ) * w j :=
            Nat.floor_le (mul_nonneg hM_pos.le (hw j))
          have hlt : (M : ℝ) * w j < (⌊(M : ℝ) * w j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hm_cast : (m j : ℝ) = (⌊(M : ℝ) * w j⌋₊ : ℝ) + 1 := by
            dsimp only [m]; push_cast; rfl
          have hle1 : w' j - w j ≤ 1 / (M : ℝ) := by
            dsimp only [w']; rw [hm_cast, sub_le_iff_le_add, div_le_iff₀ hM_pos]
            have : (1 / (M : ℝ) + w j) * (M : ℝ) = 1 + (M : ℝ) * w j := by
              field_simp [hM_pos.ne']
            linarith
          have hge0 : 0 ≤ w' j - w j := by
            dsimp only [w']; rw [hm_cast, sub_nonneg, le_div_iff₀ hM_pos]
            linarith
          rw [abs_sub_comm, abs_of_nonneg hge0]
          exact hle1
        _ = (N : ℝ) / (M : ℝ) := by simp [div_eq_mul_inv]
    have hlip := univCFZRow_lipschitz_weight A.rel w w' hz i
    have h2N : 2 * ((N : ℝ) / (M : ℝ)) < δ := by
      rw [div_lt_iff₀ hδ_pos] at hM_gt
      have hmul : 2 * ((N : ℝ) / (M : ℝ)) * (M : ℝ) = 2 * (N : ℝ) := by
        field_simp [hM_pos.ne']
      nlinarith
    have hgap : δ ≤ univCFZRow A.rel w z i := hi₀_min i (Finset.mem_univ i)
    have hupper := (abs_le.mp hlip).2
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hunw N hN A w hOri hw z hz
    exact hstep N hN A w z hOri hw hz
      (fun K hK AK zK hAK_Ori hzK _ => hunw K hK AK hAK_Ori zK hzK)
  · intro hreal N hN A hOri
    exact hreal N hN A (fun _ => 1) hOri (fun _ => zero_le_one)
  · intro hunw N hN A w hOri hw z hz hDom
    exact hstep N hN A w z hOri hw hz
      (fun K hK AK zK hAK_Ori hzK hImp => hunw K hK AK hAK_Ori zK hzK (hImp hDom))
  · intro hreal N hN A hOri
    exact hreal N hN A (fun _ => 1) hOri (fun _ => zero_le_one)

end Theorem6BlowupMatrix

end TournamentUnivCFZ

/-! ## Section 7: Complete Axiom Audit -/

section AxiomChecks

/--
info: 'TournamentUnivCFZ.hallFlowCert_implies_weighted_sum_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.hallFlowCert_implies_weighted_sum_le_zero

/--
info: 'TournamentUnivCFZ.hallFlowCert_implies_universalCoupledCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.hallFlowCert_implies_universalCoupledCFZ

/--
info: 'TournamentUnivCFZ.eulerFactT2Cert_to_hallFlowCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.eulerFactT2Cert_to_hallFlowCert

/--
info: 'TournamentUnivCFZ.minOutDeg_arcCount_lowerBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.minOutDeg_arcCount_lowerBound

/--
info: 'TournamentUnivCFZ.minOutDeg_le_four_exists_t1_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.minOutDeg_le_four_exists_t1_matching

/--
info: 'TournamentUnivCFZ.minOutDeg_le_four_singleVertex_T1_univCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.minOutDeg_le_four_singleVertex_T1_univCFZ

/--
info: 'TournamentUnivCFZ.all_unweighted_tournaments_card_le_ten_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.all_unweighted_tournaments_card_le_ten_univCFZ

/--
info: 'TournamentUnivCFZ.sinkArcCycle_weighted_univCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.sinkArcCycle_weighted_univCFZ

/--
info: 'TournamentUnivCFZ.locallyTransitive_implies_locallyOutSink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.locallyTransitive_implies_locallyOutSink

/--
info: 'TournamentUnivCFZ.locallyOutSink_and_locallyTransitive_weighted_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.locallyOutSink_and_locallyTransitive_weighted_univCFZ

/--
info: 'TournamentUnivCFZ.tTransClosed_secondOut_subset_covKB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.tTransClosed_secondOut_subset_covKB

/--
info: 'TournamentUnivCFZ.cfzRow_eq_univCFZRow_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.cfzRow_eq_univCFZRow_indicator

/--
info: 'TournamentUnivCFZ.tTransClosed_cfzRow_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.tTransClosed_cfzRow_le_zero

/--
info: 'TournamentUnivCFZ.pairEnergy_tournament_eq_sum_covK2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.pairEnergy_tournament_eq_sum_covK2

/--
info: 'TournamentUnivCFZ.pairEnergy_transpose_tournament_eq_sum_covK1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.pairEnergy_transpose_tournament_eq_sum_covK1

/--
info: 'TournamentUnivCFZ.pairEnergy_leftResidual_le_sum_covK2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.pairEnergy_leftResidual_le_sum_covK2

/--
info: 'TournamentUnivCFZ.fBad_girth_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.fBad_girth_ge_five

/--
info: 'TournamentUnivCFZ.regular_tournament_fBad_degree_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.regular_tournament_fBad_degree_bounds

/--
info: 'TournamentUnivCFZ.regular_tournament_productBlock_amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.regular_tournament_productBlock_amgm

/--
info: 'TournamentUnivCFZ.t11Reg_unweighted_uniform_eulerFactT2_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.t11Reg_unweighted_uniform_eulerFactT2_univCFZ

/--
info: 'TournamentUnivCFZ.t11Reg_unweighted_uniform_T1_and_T2_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.t11Reg_unweighted_uniform_T1_and_T2_fail

/--
info: 'TournamentUnivCFZ.t3_and_t4SC_refute_fisherSrc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.t3_and_t4SC_refute_fisherSrc

/--
info: 'TournamentUnivCFZ.t9Obs_refutes_fisherSink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.t9Obs_refutes_fisherSink

/--
info: 'TournamentUnivCFZ.indepBlowup_row_eq_and_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.indepBlowup_row_eq_and_preserves

/--
info: 'TournamentUnivCFZ.transBlowup_liftZeroZ_row_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.transBlowup_liftZeroZ_row_eq

/--
info: 'TournamentUnivCFZ.transBlowup_liftOneZ_exact_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.transBlowup_liftOneZ_exact_shift

/--
info: 'TournamentUnivCFZ.c4_transBlowup_liftOneZ_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.c4_transBlowup_liftOneZ_obstruction

/--
info: 'TournamentUnivCFZ.digonCliqueBlowup_asymDom_row_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.digonCliqueBlowup_asymDom_row_eq

/--
info: 'TournamentUnivCFZ.digonCliqueBlowup_asymDom_unweighted_iff_realWeighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.digonCliqueBlowup_asymDom_unweighted_iff_realWeighted

/--
info: 'TournamentUnivCFZ.indepBlowup_oriented_and_asymDom_unweighted_iff_realWeighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TournamentUnivCFZ.indepBlowup_oriented_and_asymDom_unweighted_iff_realWeighted

end AxiomChecks
