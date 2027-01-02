/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic

/-!
# Universal Coupled CFZ: All-`q` Reduction, Structural Reductions, Vertex-Transitive Closure,
Regular-Tournament Threshold, and Atomic Digon Separation

This completely self-contained, pure-Mathlib module formalizes the core structural theory of
Universal Coupled CFZ (`UniversalCoupledCFZ`) across five sections:

1. **Core Definitions, Exact Hall-Flow Duality, Theorem 0 (All-`q` Master Reduction), and
   Tournament Transitive Blowup:**
   - `UniversalCoupledCFZ.univCFZRow_homog`: positive 1-homogeneity of `univCFZRow` in `z`.
   - `UniversalCoupledCFZ.hallFlowCert_implies_weighted_sum_le_zero` and
     `UniversalCoupledCFZ.hallFlowCert_implies_universalCoupledCFZ`: 3-line algebraic sufficiency
     of bipartite Hall-flow certificates (`HallFlowCert`).
   - `UniversalCoupledCFZ.hallFlowCert_transpose_duality`: exact transpose-weight duality
     `Nonempty (HallFlowCert A w p) ↔ Nonempty (HallFlowCert A.transpose p w)`.
   - `UniversalCoupledCFZ.univCFZRow_nested_chain_eq` and
     `UniversalCoupledCFZ.universalCoupledCFZ_implies_weighted_SNCq_and_CHq`: exact nested-chain
     identity on `A^1 ⊆ ⋯ ⊆ A^{q-1}` implying real-weighted `SNC_q(α)`, real-weighted `SNC_q`,
     real-weighted `CH(q)`, and unweighted `CH(q)` for all `q ≥ 2`.
   - `UniversalCoupledCFZ.tournament_transitive_blowup_univCFZ_eq` and
     `UniversalCoupledCFZ.unweighted_tournaments_iff_realWeighted`: unweighted vs. real-weighted
     equivalence for tournaments via transitive blowup.

2. **Theorem 2 (`A_asym`-Out-Closed Reduction & Positive Families) and Theorem 3 (Lexicographic
   Substitution / Prime Reduction):**
   - `UniversalCoupledCFZ.univCFZRow_le_induced_of_asymOutClosed`: row dominance for any
     nonempty `A_asym`-out-closed subset `S`, immediately closing asymmetric sinks, symmetric
     reflexive relations, acyclic-asymmetric relations, and all finite preorders.
   - `UniversalCoupledCFZ.hallFlowCert_lexProduct` and
     `UniversalCoupledCFZ.universalCoupledCFZ_of_lexProduct`: product Hall-flow lifting across
     arbitrary lexicographic substitutions `A[H_i]`.

3. **Theorem 4 (FLAGSHIP — Non-Abelian Kemperman, ALL Finite Cayley, and ALL Finite
   Vertex-Transitive Reflexive Digraphs):**
   - `UniversalCoupledCFZ.nonabelian_kemperman`: self-contained Finset proof of Kemperman's
     theorem `|A| + |B| ≤ |A * B| + 1` in any group when `A ∩ B⁻¹ = {1}`.
   - `UniversalCoupledCFZ.cayley_exists_shift_bijection` and
     `UniversalCoupledCFZ.cayley_hallFlowCert_uniform`: universal shift bijection and uniform
     Hall-flow certificate for every finite Cayley reflexive digraph.
   - `UniversalCoupledCFZ.vertexTransitive_fiber_univCFZRow_eq`,
     `UniversalCoupledCFZ.vertexTransitive_universalCoupledCFZ`, and
     `UniversalCoupledCFZ.vertexTransitive_weighted_SNCq_and_CHq`: exact `G/H` fiber scaling
     yielding unconditional real-weighted `UniversalCoupledCFZ`, `SNC_q`, and `CH(q)` for all
     `q ≥ 2` on all finite vertex-transitive reflexive digraphs.

4. **Theorem 6 (Exact Regular-Tournament Uniform-`p` Threshold: `n ≤ 9` YES vs. `n = 11` NO):**
   - `UniversalCoupledCFZ.regularTournament_uniform_hallFlow_of_card_le_nine`: exact two-bound
     arc-counting proof certifying uniform `p = 1/n` on all regular tournaments with `n ≤ 9`.
   - `UniversalCoupledCFZ.t11_reg_uniform_p_fails`: explicit 5-regular 11-vertex tournament
     `t11Reg` refuting uniform `p = 1/11` with exact row sum `1 > 0` at `w = ![7, 1, ..., 1]`.

5. **Atomic Minimal Digon Refutation (`CE5`, `n = 5`, 2 Digons):**
   - `UniversalCoupledCFZ.ce5_refutes_arbitrary_reflexive_universalCoupledCFZ`: explicit 5-vertex
     reflexive digraph with two digons and strictly positive weights `![4, 5, 6, 7, 9]` whose
     every row payoff is `≥ 1/2 > 0`, refuting `UniversalCoupledCFZ` on arbitrary reflexive
     relations with digons.
-/

namespace UniversalCoupledCFZ

open Finset
open scoped BigOperators Pointwise

/-! ## Section 1: Core Definitions, Hall-Flow Duality, Theorem 0, and Tournament Blowup -/

section CoreAndTheorem0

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

/-- Compatibility of a reflexive relation `B` with `A`: `B` is reflexive and `A ∩ Bᵀ ⊆ Δ`. -/
def IsCompat {V : Type*} (A B : V → V → Prop) : Prop :=
  (∀ v : V, B v v) ∧ ∀ u v : V, A u v → B v u → u = v

/-- The `k`-th relational power `A^k` of a binary relation `A`. -/
def relPow {V : Type*} (A : V → V → Prop) : ℕ → V → V → Prop
  | 0 => Eq
  | k + 1 => fun u v => ∃ x : V, relPow A k u x ∧ A x v

open Classical in
/-- Strict out-neighborhood `{j | j ≠ i ∧ R i j}` of `i` under relation `R`. -/
noncomputable def strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ R i j)

open Classical in
/-- Exact distance-`k` shell `N_k(i) = A^k(i) \ A^{k-1}(i)` (with `N_0(i) = {i}`). -/
noncomputable def shell {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (k : ℕ) (i : V) : Finset V :=
  match k with
  | 0 => {i}
  | m + 1 => Finset.univ.filter (fun u => relPow A (m + 1) i u ∧ ¬ relPow A m i u)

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
/-- Universal Coupled CFZ fractional row payoff at vertex `i`. -/
noncomputable def univCFZRow {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)

set_option linter.dupNamespace false in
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

private lemma sup'_mul_const {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (z : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.sup' hs (fun e => c * z e) = c * s.sup' hs z := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hs _ (fun e he => ?_)
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' z he) hc
  · obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_mem_eq_sup' hs z
    rw [hmax]
    exact Finset.le_sup' (fun e => c * z e) he₀

/-- **Positive 1-Homogeneity (`univCFZRow_homog`):** scaling `z` by any `c ≥ 0` scales
`univCFZRow` by `c`. -/
theorem univCFZRow_homog {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V)
    {c : ℝ} (hc : 0 ≤ c) :
    univCFZRow A w (fun e => c * z e) i = c * univCFZRow A w z i := by
  classical
  simp only [univCFZRow]
  have h1 :
      ∑ j ∈ compatEdges A i, w j * (c * z (i, j)) =
        c * ∑ j ∈ compatEdges A i, w j * z (i, j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have h2 :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w k * (if h : (univGamma A i k).Nonempty then
            (univGamma A i k).sup' h (fun e => c * z e) else 0) =
        c * ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w k * (if h : (univGamma A i k).Nonempty then
            (univGamma A i k).sup' h z else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hne : (univGamma A i k).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne, sup'_mul_const hne z hc]
      ring
    · rw [dite_eq_right hne, dite_eq_right hne]
      ring
  rw [h1, h2]
  ring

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

/-- **Hall-Flow Sufficiency for `UniversalCoupledCFZ`:** any `HallFlowCert A w p` with
`p ≥ 0` and `∑ i, p i > 0` certifies `UniversalCoupledCFZ A.rel w`. -/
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

private lemma mem_univGamma_transpose_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i k : V) (e : V × V) :
    e ∈ univGamma A.transpose.rel k i ↔ e.swap ∈ univGamma A.rel i k := by
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  simp only [ReflRel.transpose, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩
  · rintro ⟨hne, hna, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne.symm, hna, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨hne.symm, hna, Or.inl ⟨h2, h1⟩⟩

private def hallFlowCertTransposeMap {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) (cert : HallFlowCert A w p) :
    HallFlowCert A.transpose p w where
  f ik e := cert.f ik.swap e.swap
  f_nonneg ik e := cert.f_nonneg ik.swap e.swap
  supply_le k i hnik := by
    classical
    have hsum :
        ∑ e ∈ univGamma A.transpose.rel k i, cert.f (k, i).swap e.swap =
          ∑ e ∈ univGamma A.rel i k, cert.f (i, k) e := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro e
        exact mem_univGamma_transpose_iff A i k e
      · intro e _
        rfl
    rw [hsum, mul_comm]
    exact cert.supply_le i k hnik
  demand_ge b a hba hnab := by
    classical
    have hsum :
        ∑ ik ∈ (nonArcs A.transpose.rel).filter
            (fun ik => (b, a) ∈ univGamma A.transpose.rel ik.1 ik.2),
          cert.f ik.swap (b, a).swap =
        ∑ ik ∈ (nonArcs A.rel).filter
            (fun ik => (a, b) ∈ univGamma A.rel ik.1 ik.2),
          cert.f ik (a, b) := by
      refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
      · intro ik
        simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ, true_and,
          Equiv.prodComm_apply]
        simp only [ReflRel.transpose, Prod.fst_swap, Prod.snd_swap]
        constructor
        · rintro ⟨hna, hgam⟩
          exact ⟨hna, (mem_univGamma_transpose_iff A ik.2 ik.1 (b, a)).mp hgam⟩
        · rintro ⟨hna, hgam⟩
          exact ⟨hna, (mem_univGamma_transpose_iff A ik.2 ik.1 (b, a)).mpr hgam⟩
      · intro ik _
        rfl
    rw [hsum, mul_comm]
    exact cert.demand_ge a b hba.symm hnab

/-- **Exact Transpose-Weight Duality (`hallFlowCert_transpose_duality`):** for every finite
reflexive relation `A` and every weight pair `(w, p)`, a Hall-flow certificate exists for
`(A, w, p)` if and only if one exists for `(A.transpose, p, w)`. -/
theorem hallFlowCert_transpose_duality {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) :
    Nonempty (HallFlowCert A w p) ↔ Nonempty (HallFlowCert A.transpose p w) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨hallFlowCertTransposeMap A w p c⟩
  · rintro ⟨c⟩
    exact ⟨hallFlowCertTransposeMap A.transpose p w c⟩

/-! ### Theorem 0: Exact All-`q` Master Reduction (`SNC_q(α)`, `SNC_q`, and `CH(q)`) -/

private lemma relPow_refl {V : Type*} (A : ReflRel V) : ∀ k : ℕ, ∀ u : V, relPow A.rel k u u
  | 0, _ => rfl
  | k + 1, u => ⟨u, relPow_refl A k u, A.refl u⟩

private lemma relPow_one_iff {V : Type*} (A : V → V → Prop) (u v : V) :
    relPow A 1 u v ↔ A u v := by
  constructor
  · rintro ⟨x, rfl, h⟩
    exact h
  · intro h
    exact ⟨u, rfl, h⟩

private lemma relPow_mono {V : Type*} (A : ReflRel V) {k m : ℕ} (hkm : k ≤ m) {u v : V}
    (h : relPow A.rel k u v) : relPow A.rel m u v := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact ⟨v, ih, A.refl v⟩

private lemma relPow_add {V : Type*} (A : V → V → Prop) (a : ℕ) :
    ∀ b : ℕ, ∀ u v : V,
      relPow A (a + b) u v ↔ ∃ x : V, relPow A a u x ∧ relPow A b x v
  | 0, u, v => by
    simp only [Nat.add_zero, relPow]
    exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨x, hx, hxv⟩ => hxv ▸ hx⟩
  | b + 1, u, v => by
    change (∃ y : V, relPow A (a + b) u y ∧ A y v) ↔
      ∃ x : V, relPow A a u x ∧ ∃ y : V, relPow A b x y ∧ A y v
    constructor
    · rintro ⟨y, hy, hyv⟩
      obtain ⟨x, hux, hxy⟩ := (relPow_add A a b u y).mp hy
      exact ⟨x, hux, y, hxy, hyv⟩
    · rintro ⟨x, hux, y, hxy, hyv⟩
      exact ⟨y, (relPow_add A a b u y).mpr ⟨x, hux, hxy⟩, hyv⟩

private lemma relPow_succ_left {V : Type*} (A : V → V → Prop) (k : ℕ) (u v : V) :
    relPow A (k + 1) u v ↔ ∃ x : V, A u x ∧ relPow A k x v := by
  have h := relPow_add A 1 k u v
  rw [Nat.add_comm] at h
  rw [h]
  simp only [relPow_one_iff]

/-- The nested-chain fractional vector `z^(α)(u, v) = ∑_{r : Fin (q - 1)} α_r 1_{A^{r+1}}(u, v)`
used in Theorem 0. -/
noncomputable def nestedChainZ {V : Type*} (A : V → V → Prop) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (e : V × V) : ℝ :=
  open Classical in
  ∑ r : Fin (q - 1), α r * (if relPow A (r.1 + 1) e.1 e.2 then (1 : ℝ) else 0)

private lemma nestedChainZ_mem_Icc {V : Type*} (A : V → V → Prop) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) (e : V × V) :
    0 ≤ nestedChainZ A q α e ∧ nestedChainZ A q α e ≤ 1 := by
  classical
  simp only [nestedChainZ]
  constructor
  · refine Finset.sum_nonneg (fun r _ => mul_nonneg (hα_nonneg r) ?_)
    split_ifs <;> norm_num
  · calc
      ∑ r : Fin (q - 1), α r * (if relPow A (r.1 + 1) e.1 e.2 then (1 : ℝ) else 0)
          ≤ ∑ r : Fin (q - 1), α r := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        split_ifs
        · simp
        · simp [hα_nonneg r]
      _ = 1 := hα_sum

private lemma shell_one_eq_strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) :
    shell A 1 i = strictOut A i := by
  ext u
  simp only [shell, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [relPow_one_iff]
  simp only [relPow]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩

/-- **Theorem 0 (Exact Nested-Chain Equality, `univCFZRow_nested_chain_eq`):**
For every `q ≥ 2`, every reflexive relation `A` of directed girth `> q`
(`IsCompat A.rel (relPow A.rel (q - 1))`), every weight vector `w : V → ℝ`, and every simplex
vector `α : Fin (q - 1) → ℝ` (`α ≥ 0, ∑ α = 1`), evaluating `univCFZRow` at `nestedChainZ` gives
exact equality with `w(N_1(i)) - ∑_{r : Fin (q - 1)} α_r w(N_{r+2}(i))`. -/
theorem univCFZRow_nested_chain_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (α : Fin (q - 1) → ℝ)
    (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) (i : V) :
    univCFZRow A.rel w (nestedChainZ A.rel q α) i =
      (∑ j ∈ shell A.rel 1 i, w j) -
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
  classical
  -- Step 1: Rewrite the first sum over `compatEdges A.rel i`.
  have hfirst :
      ∑ j ∈ compatEdges A.rel i, w j * nestedChainZ A.rel q α (i, j) =
        ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j := by
    calc
      ∑ j ∈ compatEdges A.rel i, w j * nestedChainZ A.rel q α (i, j)
          = ∑ j ∈ compatEdges A.rel i,
              ∑ r : Fin (q - 1),
                α r * (if relPow A.rel (r.1 + 1) i j then w j else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [nestedChainZ, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        split_ifs <;> ring
      _ = ∑ r : Fin (q - 1),
            ∑ j ∈ compatEdges A.rel i,
              α r * (if relPow A.rel (r.1 + 1) i j then w j else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.mul_sum]
        congr 1
        simp only [compatEdges, strictOut, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hji : j ≠ i
        · by_cases hr : relPow A.rel (r.1 + 1) i j
          · have hq1 : relPow A.rel (q - 1) i j :=
              relPow_mono A (by omega) hr
            have hnAji : ¬ A.rel j i := fun hAji => hji (hgirth.2 j i hAji hq1)
            simp [hji, hr, hnAji]
          · simp [hji, hr]
        · simp [hji]
  -- Step 2: Evaluate the exact `sup'` over `univGamma A.rel i k` for every `k` with `¬ A.rel i k`.
  have hsup :
      ∀ k : V, ¬ A.rel i k →
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) =
        ∑ r : Fin (q - 1), α r * (if relPow A.rel (r.1 + 2) i k then (1 : ℝ) else 0) := by
    intro k hnik
    let rhs : ℝ :=
      ∑ r : Fin (q - 1), α r * (if relPow A.rel (r.1 + 2) i k then (1 : ℝ) else 0)
    have hrhs_nonneg : 0 ≤ rhs := by
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (hα_nonneg r) ?_)
      split_ifs <;> norm_num
    have hle :
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) ≤ rhs := by
      by_cases hne : (univGamma A.rel i k).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun e he => ?_)
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he
        refine Finset.sum_le_sum (fun r _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg r)
        by_cases hr : relPow A.rel (r.1 + 1) e.1 e.2
        · have hr2 : relPow A.rel (r.1 + 2) i k := by
            rcases he.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
            · exact (relPow_succ_left A.rel (r.1 + 1) i e.2).mpr ⟨e.1, hAie, hr⟩
            · exact ⟨e.2, hr, hAek⟩
          simp [hr, hr2]
        · split_ifs <;> norm_num
      · rw [dite_eq_right hne]
        exact hrhs_nonneg
    have hge :
        rhs ≤ if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0 := by
      by_cases hq_reach : relPow A.rel q i k
      · have hex : ∃ m : ℕ, relPow A.rel m i k := ⟨q, hq_reach⟩
        let m : ℕ := Nat.find hex
        have hm_reach : relPow A.rel m i k := Nat.find_spec hex
        have hm_le_q : m ≤ q := Nat.find_min' hex hq_reach
        have hm_ne_0 : m ≠ 0 := by
          intro h0
          rw [h0] at hm_reach
          exact hnik (hm_reach ▸ A.refl i)
        have hm_ne_1 : m ≠ 1 := by
          intro h1
          rw [h1, relPow_one_iff] at hm_reach
          exact hnik hm_reach
        have hm_ge_2 : 2 ≤ m := by omega
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq] at hm_reach
        obtain ⟨v, hiv, hvk⟩ := hm_reach
        have hiv_ne : i ≠ v := by
          rintro rfl
          exact hnik hvk
        have hnAvi : ¬ A.rel v i := by
          intro hAvi
          have hvq : relPow A.rel (q - 1) i v := relPow_mono A (by omega) hiv
          exact hiv_ne.symm (hgirth.2 v i hAvi hvq)
        have he_mem : (i, v) ∈ univGamma A.rel i k := by
          simp [univGamma, hiv_ne, hnAvi, hvk]
        have hrhs_le_iv : rhs ≤ nestedChainZ A.rel q α (i, v) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg r)
          by_cases hr2 : relPow A.rel (r.1 + 2) i k
          · have hm_le_r2 : m ≤ r.1 + 2 := Nat.find_min' hex hr2
            have hr1 : relPow A.rel (r.1 + 1) i v := relPow_mono A (by omega) hiv
            simp [hr2, hr1]
          · split_ifs <;> norm_num
        exact le_trans hrhs_le_iv (le_dite_sup' he_mem)
      · have hrhs_zero : rhs = 0 := by
          refine Finset.sum_eq_zero (fun r _ => ?_)
          have hnr : ¬ relPow A.rel (r.1 + 2) i k :=
            fun h => hq_reach (relPow_mono A (by omega) h)
          simp [hnr]
        rw [hrhs_zero]
        exact nonneg_dite_sup' (fun e => (nestedChainZ_mem_Icc A.rel q α hα_nonneg hα_sum e).1)
    exact le_antisymm hle hge
  -- Step 3: Rewrite the second sum using `hsup` and simplify each `r`-term via shell decomposition.
  have hsecond :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) =
        ∑ r : Fin (q - 1),
          α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
            w k := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0)
          = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              ∑ r : Fin (q - 1),
                α r * (if relPow A.rel (r.1 + 2) i k then w k else 0) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [hsup k (Finset.mem_filter.mp hk).2, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        split_ifs <;> ring
      _ = ∑ r : Fin (q - 1),
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              α r * (if relPow A.rel (r.1 + 2) i k then w k else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1),
            α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
              w k := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  -- Step 4: Shell cancellation for every `r : Fin (q - 1)`.
  have hdiff :
      ∀ r : Fin (q - 1),
        (∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j) -
          (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k), w k) =
        (∑ j ∈ shell A.rel 1 i, w j) - (∑ k ∈ shell A.rel (r.1 + 2) i, w k) := by
    intro r
    have hdec1 :
        ∑ u ∈ strictOut (relPow A.rel (r.1 + 2)) i, w u =
          (∑ j ∈ shell A.rel 1 i, w j) +
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
              w k := by
      rw [shell_one_eq_strictOut]
      simp only [strictOut, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hAu : A.rel i u
      · have hreach : relPow A.rel (r.1 + 2) i u :=
          relPow_mono A (by omega) ((relPow_one_iff A.rel i u).mpr hAu)
        by_cases hui : u ≠ i <;> simp [hAu, hreach, hui]
      · have hui : u ≠ i := fun h => hAu (h ▸ A.refl i)
        by_cases hreach : relPow A.rel (r.1 + 2) i u <;> simp [hAu, hreach, hui]
    have hdec2 :
        ∑ u ∈ strictOut (relPow A.rel (r.1 + 2)) i, w u =
          (∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j) +
            ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
      simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h1 : relPow A.rel (r.1 + 1) i u
      · have h2 : relPow A.rel (r.1 + 2) i u := relPow_mono A (by omega) h1
        by_cases hui : u ≠ i <;> simp [h1, h2, hui]
      · have hui : u ≠ i := fun h => h1 (h ▸ relPow_refl A (r.1 + 1) i)
        by_cases h2 : relPow A.rel (r.1 + 2) i u <;> simp [h1, h2, hui]
    linarith
  simp only [univCFZRow]
  rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
  calc
    ∑ r : Fin (q - 1),
        (α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j -
          α r * ∑ k ∈ Finset.univ.filter
            (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k), w k)
        = ∑ r : Fin (q - 1),
            α r * ((∑ j ∈ shell A.rel 1 i, w j) - ∑ k ∈ shell A.rel (r.1 + 2) i, w k) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← mul_sub, hdiff r]
    _ = (∑ r : Fin (q - 1), α r) * (∑ j ∈ shell A.rel 1 i, w j) -
          ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = (∑ j ∈ shell A.rel 1 i, w j) -
          ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
      rw [hα_sum, one_mul]

private lemma sum_shells_eq_strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (i : V) :
    ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ shell A.rel 1 i, w j) +
        (∑ r : Fin (m - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k) =
      ∑ u ∈ strictOut (relPow A.rel m) i, w u
  | 0, h => by omega
  | 1, _ => by
    have h0 : ∑ r : Fin (1 - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k = 0 :=
      Finset.sum_eq_zero (fun r _ => Fin.elim0 r)
    rw [h0, add_zero, shell_one_eq_strictOut]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and, relPow_one_iff]
  | m + 2, _ => by
    classical
    have ih := sum_shells_eq_strictOut A w i (m + 1) (by omega)
    have hsplit :
        ∑ r : Fin (m + 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k =
          (∑ r : Fin m, ∑ k ∈ shell A.rel (r.1 + 2) i, w k) +
            ∑ k ∈ shell A.rel (m + 2) i, w k := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hstep :
        ∑ u ∈ strictOut (relPow A.rel (m + 2)) i, w u =
          (∑ u ∈ strictOut (relPow A.rel (m + 1)) i, w u) +
            ∑ k ∈ shell A.rel (m + 2) i, w k := by
      simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h1 : relPow A.rel (m + 1) i u
      · have h2 : relPow A.rel (m + 2) i u := relPow_mono A (by omega) h1
        by_cases hui : u ≠ i <;> simp [h1, h2, hui]
      · have hui : u ≠ i := fun h => h1 (h ▸ relPow_refl A (m + 1) i)
        by_cases h2 : relPow A.rel (m + 2) i u <;> simp [h1, h2, hui]
    have hsub1 : m + 2 - 1 = m + 1 := rfl
    have hsub2 : m + 1 - 1 = m := rfl
    rw [hsub1, hsplit]
    rw [hsub2] at ih
    linarith

/-- **Theorem 0 Master Implication (`universalCoupledCFZ_implies_weighted_SNCq_and_CHq`):**
For EVERY `q ≥ 2`, EVERY reflexive `A` of girth `> q` (`IsCompat A.rel (relPow A.rel (q - 1))`),
and EVERY nonnegative weight `w ≥ 0`, `UniversalCoupledCFZ A.rel w` implies:
1. Real-weighted `SNC_q`: `∃ i, ((q - 1 : ℕ) : ℝ) * w(N_1(i)) ≤ ∑_{j=2}^q w(N_j(i))`;
2. Real-weighted `CH(q)`: `∃ i, (q : ℝ) * w(N_1(i)) ≤ (∑ u, w u) - w i` (at the SAME vertex `i`). -/
theorem universalCoupledCFZ_implies_weighted_SNCq_and_CHq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hU : UniversalCoupledCFZ A.rel w) :
    ∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤
          ∑ r : Fin (q - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤ (∑ u : V, w u) - w i) := by
  classical
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hqm1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := hqm1_pos.ne'
  let α : Fin (q - 1) → ℝ := fun _ => (1 : ℝ) / ((q - 1 : ℕ) : ℝ)
  have hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r := fun _ => by positivity
  have hα_sum : ∑ r : Fin (q - 1), α r = 1 := by
    simp [α, Fintype.card_fin, hqm1_ne]
  obtain ⟨i, hi⟩ := hU (nestedChainZ A.rel q α) (nestedChainZ_mem_Icc A.rel q α hα_nonneg hα_sum)
  rw [univCFZRow_nested_chain_eq A hq hgirth w α hα_nonneg hα_sum i] at hi
  have hsum_eq :
      ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k =
        (1 / ((q - 1 : ℕ) : ℝ)) * ∑ r : Fin (q - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
    rw [Finset.mul_sum]
  rw [hsum_eq] at hi
  have hSNC :
      ((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤
        ∑ r : Fin (q - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
    have hmul := mul_le_mul_of_nonneg_left hi hqm1_pos.le
    field_simp [hqm1_ne] at hmul
    linarith
  have hq_cast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
    have : q = (q - 1) + 1 := by omega
    exact_mod_cast this
  have hshells := sum_shells_eq_strictOut A w i q (by omega)
  have hsub : strictOut (relPow A.rel q) i ⊆ Finset.univ.erase i := by
    intro u hu
    simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_erase.mpr ⟨hu.1, Finset.mem_univ u⟩
  have hle_erase :
      ∑ u ∈ strictOut (relPow A.rel q) i, w u ≤ ∑ u ∈ Finset.univ.erase i, w u :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hw u)
  have herase : ∑ u ∈ Finset.univ.erase i, w u = (∑ u : V, w u) - w i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  refine ⟨i, hSNC, ?_⟩
  rw [hq_cast]
  linarith

/-- **Unweighted `CH(q)` Corollary (`universalCoupledCFZ_implies_unweighted_CHq`):**
for every `q ≥ 2` and every reflexive `A` of girth `> q`, `UniversalCoupledCFZ A.rel (fun _ => 1)`
implies `∃ i : V, q * (strictOut A.rel i).card ≤ Fintype.card V - 1`. -/
theorem universalCoupledCFZ_implies_unweighted_CHq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (hU : UniversalCoupledCFZ A.rel (fun _ => (1 : ℝ))) :
    ∃ i : V, q * (strictOut A.rel i).card ≤ Fintype.card V - 1 := by
  obtain ⟨i, _, hCH⟩ :=
    universalCoupledCFZ_implies_weighted_SNCq_and_CHq A hq hgirth (fun _ => 1)
      (fun _ => zero_le_one) hU
  rw [shell_one_eq_strictOut] at hCH
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hCH
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hnat : ((q * (strictOut A.rel i).card : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hcard_pos, Nat.cast_one]
    exact hCH
  exact ⟨i, by exact_mod_cast hnat⟩

/-! ### Theorem 1D: Tournament Transitive Blowup (Unweighted ↔ Real-Weighted) -/

/-- A reflexive relation `T` is a tournament if every pair of distinct vertices has exactly one
directed arc between them. -/
def IsTournament {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → (T.rel u v ↔ ¬ T.rel v u)

/-- Transitive-tournament blowup replacing each vertex `i : V` by a reflexive transitive
tournament of size `m i`. -/
def transBlowupRel {V : Type*} (T : ReflRel V) (m : V → ℕ) :
    ReflRel (Σ i : V, Fin (m i)) where
  rel u v := (u.1 = v.1 ∧ u.2.val ≤ v.2.val) ∨ (u.1 ≠ v.1 ∧ T.rel u.1 v.1)
  refl _ := Or.inl ⟨rfl, le_rfl⟩

/-- Blowup preserves tournamentness. -/
theorem transBlowupRel_isTournament {V : Type*} {T : ReflRel V} (hT : IsTournament T)
    (m : V → ℕ) : IsTournament (transBlowupRel T m) := by
  intro u v huv
  by_cases h1 : u.1 = v.1
  · have h2 : u.2.val ≠ v.2.val := by
      intro hval
      apply huv
      rcases u with ⟨i, a⟩
      rcases v with ⟨j, b⟩
      dsimp only at h1 hval
      subst h1
      congr 1
      exact Fin.ext hval
    simp only [transBlowupRel, h1, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    omega
  · have h1' : v.1 ≠ u.1 := Ne.symm h1
    simp only [transBlowupRel, h1, h1', ne_eq, not_false_eq_true, false_and, false_or, true_and]
    exact hT u.1 v.1 h1

/-- Lifted fractional vector `z'` on the transitive blowup: `0` inside fibers and `z(i, j)`
between distinct fibers. -/
def liftTournamentZ {V : Type*} [DecidableEq V] {m : V → ℕ} (z : V × V → ℝ) :
    (Σ i : V, Fin (m i)) × (Σ i : V, Fin (m i)) → ℝ :=
  fun e => if e.1.1 = e.2.1 then 0 else z (e.1.1, e.2.1)

/-- **Tournament Transitive Blowup Identity (`tournament_transitive_blowup_univCFZ_eq`):**
Replacing each vertex `i` of a tournament `T` by a transitive tournament of size `m i > 0`
preserves tournamentness and satisfies the exact `univCFZRow` identity with weights `m i`. -/
theorem tournament_transitive_blowup_univCFZ_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (hT : IsTournament T) (m : V → ℕ) (hm : ∀ i : V, 0 < m i)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e) (x : Σ i : V, Fin (m i)) :
    IsTournament (transBlowupRel T m) ∧
      univCFZRow (transBlowupRel T m).rel (fun _ => (1 : ℝ)) (liftTournamentZ z) x =
        univCFZRow T.rel (fun i => (m i : ℝ)) z x.1 := by
  classical
  refine ⟨transBlowupRel_isTournament hT m, ?_⟩
  let A' := transBlowupRel T m
  let z' := liftTournamentZ (m := m) z
  -- Step 1: First sum over `compatEdges A'.rel x`.
  have hfirst :
      ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y) =
        ∑ j ∈ compatEdges T.rel x.1, (m j : ℝ) * z (x.1, j) := by
    calc
      ∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)
          = ∑ y : Σ j : V, Fin (m j),
              if y ≠ x ∧ ¬ A'.rel y x then z' (x, y) else 0 := by
        simp only [compatEdges, one_mul, Finset.sum_filter]
      _ = ∑ j : V, ∑ b : Fin (m j),
            if (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x ∧ ¬ A'.rel ⟨j, b⟩ x then
              z' (x, ⟨j, b⟩)
            else 0 := Fintype.sum_sigma _
      _ = ∑ j : V,
            if j ≠ x.1 ∧ ¬ T.rel j x.1 then (m j : ℝ) * z (x.1, j) else 0 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hj : j = x.1
        · subst hj
          simp [z', liftTournamentZ]
        · have hne : ∀ b : Fin (m j), (⟨j, b⟩ : Σ k, Fin (m k)) ≠ x :=
            fun b h => hj (congrArg Sigma.fst h)
          have hrel : ∀ b : Fin (m j), A'.rel ⟨j, b⟩ x ↔ T.rel j x.1 := by
            intro b
            simp [A', transBlowupRel, hj]
          have hzx : ∀ b : Fin (m j), z' (x, ⟨j, b⟩) = z (x.1, j) := by
            intro b
            simp [z', liftTournamentZ, Ne.symm hj]
          by_cases hTj : T.rel j x.1
          · simp [hj, hTj, hne, hrel]
          · simp [hj, hTj, hne, hrel, hzx, Finset.sum_const, Fintype.card_fin]
      _ = ∑ j ∈ compatEdges T.rel x.1, (m j : ℝ) * z (x.1, j) := by
        rw [compatEdges, Finset.sum_filter]
  -- Step 2: Every intra-fiber non-arc `(x, y)` (`y.1 = x.1`) has `sup' = 0`.
  have hintra :
      ∀ y : Σ j : V, Fin (m j), y.1 = x.1 → ¬ A'.rel x y →
        (if h : (univGamma A'.rel x y).Nonempty then (univGamma A'.rel x y).sup' h z' else 0) =
          0 := by
    intro y hyx _
    have hzero : ∀ e ∈ univGamma A'.rel x y, z' e = 0 := by
      rintro ⟨a, b⟩ he
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at he
      suffices h : a.1 = b.1 by simp [z', liftTournamentZ, h]
      by_contra hab
      rcases he.2.2 with ⟨hxa, rfl⟩ | ⟨rfl, hby⟩
      · have hax : a.1 ≠ x.1 := by rw [← hyx]; exact hab
        have hTxa : T.rel x.1 a.1 := by
          rcases hxa with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact False.elim (hax h1.symm)
          · exact h2
        apply he.2.1
        exact Or.inr ⟨by rw [hyx]; exact hax.symm, by rw [hyx]; exact hTxa⟩
      · have hby_ne : b.1 ≠ y.1 := by rw [hyx]; exact Ne.symm hab
        have hTby : T.rel b.1 y.1 := by
          rcases hby with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact False.elim (hby_ne h1)
          · exact h2
        apply he.2.1
        exact Or.inr ⟨Ne.symm hab, by rw [← hyx]; exact hTby⟩
    by_cases hne : (univGamma A'.rel x y).Nonempty
    · rw [dite_eq_left hne]
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hne _ (fun e he => (hzero e he).le)
      · obtain ⟨e, he⟩ := hne
        rw [← hzero e he]
        exact Finset.le_sup' z' he
    · rw [dite_eq_right hne]
  -- Step 3: Every inter-fiber non-arc `(x, y)` (`y.1 ≠ x.1`) has the exact same `sup'`.
  have hinter :
      ∀ y : Σ j : V, Fin (m j), y.1 ≠ x.1 → ¬ A'.rel x y →
        (if h : (univGamma A'.rel x y).Nonempty then (univGamma A'.rel x y).sup' h z' else 0) =
          (if h : (univGamma T.rel x.1 y.1).Nonempty then
            (univGamma T.rel x.1 y.1).sup' h z else 0) := by
    intro y hyx _
    refine le_antisymm ?_ ?_
    · by_cases hne : (univGamma A'.rel x y).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun e he => ?_)
        by_cases heq : e.1.1 = e.2.1
        · simp only [z', liftTournamentZ, heq, ↓reduceIte]
          exact nonneg_dite_sup' hz
        · have hproj : (e.1.1, e.2.1) ∈ univGamma T.rel x.1 y.1 := by
            simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and] at he ⊢
            refine ⟨heq, fun hrev => he.2.1 (Or.inr ⟨Ne.symm heq, hrev⟩), ?_⟩
            rcases he.2.2 with ⟨hxa, hby⟩ | ⟨hax, hby⟩
            · left
              refine ⟨?_, congrArg Sigma.fst hby⟩
              rcases hxa with ⟨h1, _⟩ | ⟨_, h2⟩
              · rw [h1]; exact T.refl _
              · exact h2
            · right
              refine ⟨congrArg Sigma.fst hax, ?_⟩
              rcases hby with ⟨h1, _⟩ | ⟨_, h2⟩
              · rw [h1]; exact T.refl _
              · exact h2
          simp only [z', liftTournamentZ, heq, ↓reduceIte]
          exact le_dite_sup' hproj
      · rw [dite_eq_right hne]
        exact nonneg_dite_sup' hz
    · by_cases hne : (univGamma T.rel x.1 y.1).Nonempty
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
            have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftTournamentZ, Ne.symm hyx]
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
            have hval : z' (a', y) = z (a, y.1) := by simp [z', liftTournamentZ, a', he.1]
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
            have hval : z' (x, y) = z (x.1, y.1) := by simp [z', liftTournamentZ, Ne.symm hyx]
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
            have hval : z' (x, b') = z (x.1, b) := by simp [z', liftTournamentZ, b', he.1]
            rw [← hval]
            exact le_dite_sup' hmem
      · rw [dite_eq_right hne]
        exact nonneg_dite_sup' (fun e => by
          simp only [z', liftTournamentZ]
          split_ifs
          · exact le_rfl
          · exact hz _)
  -- Step 4: Second sum over `¬ A'.rel x y`.
  have hsecond :
      ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
          (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
            (univGamma A'.rel x y).sup' h z' else 0) =
        ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel x.1 k),
          (m k : ℝ) * (if h : (univGamma T.rel x.1 k).Nonempty then
            (univGamma T.rel x.1 k).sup' h z else 0) := by
    calc
      ∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
          (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
            (univGamma A'.rel x y).sup' h z' else 0)
          = ∑ y : Σ k : V, Fin (m k),
              if ¬ A'.rel x y then
                if h : (univGamma A'.rel x y).Nonempty then
                  (univGamma A'.rel x y).sup' h z' else 0
              else 0 := by
        simp only [one_mul, Finset.sum_filter]
      _ = ∑ k : V, ∑ v : Fin (m k),
            if ¬ A'.rel x ⟨k, v⟩ then
              if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
            else 0 := Fintype.sum_sigma _
      _ = ∑ k : V,
            if ¬ T.rel x.1 k then
              (m k : ℝ) * (if h : (univGamma T.rel x.1 k).Nonempty then
                (univGamma T.rel x.1 k).sup' h z else 0)
            else 0 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hkx : k = x.1
        · subst hkx
          simp only [T.refl, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero (fun v _ => ?_)
          by_cases hrel : ¬ A'.rel x ⟨x.1, v⟩
          · rw [ite_eq_left hrel, hintra ⟨x.1, v⟩ rfl hrel]
          · rw [ite_eq_right hrel]
        · have hrel_iff : ∀ v : Fin (m k), A'.rel x ⟨k, v⟩ ↔ T.rel x.1 k := by
            intro v
            simp [A', transBlowupRel, Ne.symm hkx]
          by_cases hTk : T.rel x.1 k
          · simp [hTk, hrel_iff]
          · simp only [hTk, not_false_eq_true, ↓reduceIte]
            calc
              (∑ v : Fin (m k),
                  if ¬ A'.rel x ⟨k, v⟩ then
                    if h : (univGamma A'.rel x ⟨k, v⟩).Nonempty then
                      (univGamma A'.rel x ⟨k, v⟩).sup' h z' else 0
                  else 0)
                  = ∑ _v : Fin (m k),
                      (if h : (univGamma T.rel x.1 k).Nonempty then
                        (univGamma T.rel x.1 k).sup' h z else 0) := by
                refine Finset.sum_congr rfl (fun v _ => ?_)
                have hn : ¬ A'.rel x ⟨k, v⟩ := by rwa [hrel_iff v]
                rw [ite_eq_left hn, hinter ⟨k, v⟩ hkx hn]
              _ = (m k : ℝ) * (if h : (univGamma T.rel x.1 k).Nonempty then
                    (univGamma T.rel x.1 k).sup' h z else 0) := by
                simp [Finset.sum_const, Fintype.card_fin]
      _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel x.1 k),
            (m k : ℝ) * (if h : (univGamma T.rel x.1 k).Nonempty then
              (univGamma T.rel x.1 k).sup' h z else 0) := by
        rw [Finset.sum_filter]
  simp only [univCFZRow]
  change (∑ y ∈ compatEdges A'.rel x, (1 : ℝ) * z' (x, y)) -
      (∑ y ∈ Finset.univ.filter (fun y => ¬ A'.rel x y),
        (1 : ℝ) * (if h : (univGamma A'.rel x y).Nonempty then
          (univGamma A'.rel x y).sup' h z' else 0)) = _
  rw [hfirst, hsecond]

private lemma univCFZRow_scale_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) (c : ℝ) :
    univCFZRow A (fun v => c * w v) z i = c * univCFZRow A w z i := by
  classical
  simp only [univCFZRow, mul_sub, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => by ring)

private lemma univCFZRow_lipschitz_weight {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w₁ w₂ : V → ℝ) {z : V × V → ℝ}
    (hz : ∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) (i : V) {ε : ℝ}
    (hdiff : ∀ v : V, |w₁ v - w₂ v| ≤ ε) :
    univCFZRow A w₁ z i - univCFZRow A w₂ z i ≤ 2 * (Fintype.card V : ℝ) * ε := by
  classical
  have hM_le : ∀ k : V,
      0 ≤ (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0) ∧
        (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0) ≤ 1 := by
    intro k
    refine ⟨nonneg_dite_sup' (fun e => (hz e).1), ?_⟩
    by_cases hne : (univGamma A i k).Nonempty
    · rw [dite_eq_left hne]
      exact Finset.sup'_le hne _ (fun e _ => (hz e).2)
    · rw [dite_eq_right hne]
      exact zero_le_one
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hdiff i)
  have h1 :
      (∑ j ∈ compatEdges A i, w₁ j * z (i, j)) -
        (∑ j ∈ compatEdges A i, w₂ j * z (i, j)) ≤ (Fintype.card V : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ j ∈ compatEdges A i, (w₁ j * z (i, j) - w₂ j * z (i, j))
          ≤ ∑ _j ∈ compatEdges A i, ε := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hsub : w₁ j * z (i, j) - w₂ j * z (i, j) = (w₁ j - w₂ j) * z (i, j) := by ring
        rw [hsub]
        calc
          (w₁ j - w₂ j) * z (i, j) ≤ |w₁ j - w₂ j| * z (i, j) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hz (i, j)).1
          _ ≤ ε * 1 := mul_le_mul (hdiff j) (hz (i, j)).2 (hz (i, j)).1 hε
          _ = ε := mul_one ε
      _ = ((compatEdges A i).card : ℝ) * ε := by simp [Finset.sum_const]
      _ ≤ (Fintype.card V : ℝ) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε
        exact_mod_cast Finset.card_le_univ (compatEdges A i)
  have h2 :
      (∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w₂ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)) -
        (∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          w₁ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)) ≤
        (Fintype.card V : ℝ) * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
          (w₂ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0) -
            w₁ k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0))
          ≤ ∑ _k ∈ Finset.univ.filter (fun k => ¬ A i k), ε := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        set M := if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0
        have hsub : w₂ k * M - w₁ k * M = (w₂ k - w₁ k) * M := by ring
        rw [hsub]
        have habs : w₂ k - w₁ k ≤ |w₁ k - w₂ k| := by
          rw [abs_sub_comm]; exact le_abs_self _
        calc
          (w₂ k - w₁ k) * M ≤ |w₁ k - w₂ k| * M :=
            mul_le_mul_of_nonneg_right habs (hM_le k).1
          _ ≤ ε * 1 := mul_le_mul (hdiff k) (hM_le k).2 (hM_le k).1 hε
          _ = ε := mul_one ε
      _ = ((Finset.univ.filter (fun k => ¬ A i k)).card : ℝ) * ε := by simp [Finset.sum_const]
      _ ≤ (Fintype.card V : ℝ) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε
        exact_mod_cast Finset.card_le_univ _
  simp only [univCFZRow]
  linarith

/-- **Unweighted ↔ Real-Weighted Tournament Equivalence
(`unweighted_tournaments_iff_realWeighted`):**
`UniversalCoupledCFZ` holds for all unweighted finite tournaments if and only if it holds for
all nonnegative real-weighted finite tournaments. -/
theorem unweighted_tournaments_iff_realWeighted :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (T : ReflRel V),
      IsTournament T → UniversalCoupledCFZ T.rel (fun _ => (1 : ℝ))) ↔
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (T : ReflRel V) (w : V → ℝ),
      IsTournament T → (∀ v : V, 0 ≤ w v) → UniversalCoupledCFZ T.rel w) := by
  constructor
  · intro hunw V _ _ _ T w hT hw z hz
    by_contra hpos
    push Not at hpos
    obtain ⟨i₀, _, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun i : V => univCFZRow T.rel w z i)
        Finset.univ_nonempty
    set δ : ℝ := univCFZRow T.rel w z i₀
    have hδ_pos : 0 < δ := hpos i₀
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
    let ε : ℝ := δ / (4 * (Fintype.card V : ℝ))
    have hε_pos : 0 < ε := by positivity
    have hrat_ex : ∀ v : V, ∃ q : ℚ, w v < (q : ℝ) ∧ (q : ℝ) < w v + ε :=
      fun v => exists_rat_btwn (by linarith : w v < w v + ε)
    choose q hq_gt hq_lt using hrat_ex
    have hq_pos : ∀ v : V, (0 : ℚ) < q v := by
      intro v
      have : (0 : ℝ) < (q v : ℝ) := lt_of_le_of_lt (hw v) (hq_gt v)
      exact_mod_cast this
    let D : ℕ := ∏ v : V, (q v).den
    have hD_pos : 0 < D := Finset.prod_pos (fun v _ => (q v).pos)
    let m : V → ℕ := fun v => (q v).num.toNat * (D / (q v).den)
    have hm_pos : ∀ v : V, 0 < m v := by
      intro v
      have hnum_pos : 0 < (q v).num := Rat.num_pos.mpr (hq_pos v)
      have htoNat_pos : 0 < (q v).num.toNat := by omega
      have hdvd : (q v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
      have hdiv_pos : 0 < D / (q v).den := Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (q v).pos
      exact Nat.mul_pos htoNat_pos hdiv_pos
    have hm_eq : ∀ v : V, (m v : ℝ) = (D : ℝ) * (q v : ℝ) := by
      intro v
      have hnum_nonneg : 0 ≤ (q v).num := le_of_lt (Rat.num_pos.mpr (hq_pos v))
      have hdvd : (q v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
      have hD_eq : ((D / (q v).den : ℕ) : ℝ) * ((q v).den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((q v).den : ℝ) ≠ 0 := by exact_mod_cast (q v).pos.ne'
      have hrat_cast : (q v : ℝ) = ((q v).num : ℝ) / ((q v).den : ℝ) := Rat.cast_def (q v)
      have hnum_cast : (((q v).num.toNat : ℕ) : ℝ) = ((q v).num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
      rw [Nat.cast_mul, hnum_cast, hrat_cast]
      field_simp [hden_ne]
      rw [mul_assoc, hD_eq]
    have : Nonempty (Σ i : V, Fin (m i)) := ⟨⟨Classical.arbitrary V, ⟨0, hm_pos _⟩⟩⟩
    have hT' : IsTournament (transBlowupRel T m) := transBlowupRel_isTournament hT m
    have hz' : ∀ e, 0 ≤ liftTournamentZ (m := m) z e ∧ liftTournamentZ (m := m) z e ≤ 1 := by
      intro e
      simp only [liftTournamentZ]
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hz _
    obtain ⟨x, hx⟩ :=
      hunw (Σ i : V, Fin (m i)) (transBlowupRel T m) hT' (liftTournamentZ (m := m) z) hz'
    have heq := (tournament_transitive_blowup_univCFZ_eq T hT m hm_pos z (fun e => (hz e).1) x).2
    rw [heq] at hx
    have hscale :
        univCFZRow T.rel (fun v => (m v : ℝ)) z x.1 =
          (D : ℝ) * univCFZRow T.rel (fun v => (q v : ℝ)) z x.1 := by
      have hfun : (fun v : V => (m v : ℝ)) = (fun v : V => (D : ℝ) * (q v : ℝ)) := funext hm_eq
      rw [hfun, univCFZRow_scale_weight]
    rw [hscale] at hx
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hq_row_le : univCFZRow T.rel (fun v => (q v : ℝ)) z x.1 ≤ 0 :=
      nonpos_of_mul_nonpos_right hx hD_pos_r
    have hdiff : ∀ v : V, |w v - (q v : ℝ)| ≤ ε := by
      intro v
      rw [abs_le]
      constructor <;> linarith [hq_gt v, hq_lt v]
    have hlip := univCFZRow_lipschitz_weight T.rel w (fun v => (q v : ℝ)) hz x.1 hdiff
    have hbound : 2 * (Fintype.card V : ℝ) * ε = δ / 2 := by
      simp only [ε]
      field_simp [hcard_pos.ne']
      ring
    have hx_ge : δ ≤ univCFZRow T.rel w z x.1 := hmin x.1 (Finset.mem_univ x.1)
    linarith
  · intro hreal V _ _ _ T hT
    exact hreal V T (fun _ => 1) hT (fun _ => zero_le_one)

end CoreAndTheorem0

/-! ## Section 2: Theorem 2 (`A_asym`-Out-Closed Reduction) & Theorem 3 (Lexicographic Product) -/

section ReductionsAndLexProduct

/-- Induced subrelation of `A` on a vertex subset `S`. -/
def restrictRel {V : Type*} (A : ReflRel V) (S : Finset V) : ReflRel {x : V // x ∈ S} where
  rel u v := A.rel u.1 v.1
  refl u := A.refl u.1

/-- Strict asymmetric part `A_asym(u, v) ↔ A(u, v) ∧ ¬ A(v, u)` of a relation `A`. -/
def asymRel {V : Type*} (A : V → V → Prop) (u v : V) : Prop :=
  A u v ∧ ¬ A v u

/-- **Theorem 2 (`univCFZRow_le_induced_of_asymOutClosed`):**
If `S : Finset V` has no asymmetric arc leaving `S` (`∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u`),
then for every `i ∈ S`, every `w ≥ 0`, and every `z ≥ 0`, the row payoff in `A` is bounded above
by the induced row payoff in `restrictRel A S`. -/
theorem univCFZRow_le_induced_of_asymOutClosed {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (z : V × V → ℝ) (hz : ∀ e : V × V, 0 ≤ z e)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    {i : V} (hi : i ∈ S) :
    univCFZRow A.rel w z i ≤
      univCFZRow (restrictRel A S).rel (fun x : S => w x.1)
        (fun e : S × S => z (e.1.1, e.2.1)) ⟨i, hi⟩ := by
  classical
  let AS := restrictRel A S
  let wS : S → ℝ := fun x => w x.1
  let zS : S × S → ℝ := fun e => z (e.1.1, e.2.1)
  let MA : V → ℝ := fun k =>
    if h : (univGamma A.rel i k).Nonempty then (univGamma A.rel i k).sup' h z else 0
  let MS : S → ℝ := fun k =>
    if h : (univGamma AS.rel ⟨i, hi⟩ k).Nonempty then
      (univGamma AS.rel ⟨i, hi⟩ k).sup' h zS else 0
  -- Split `compatEdges A.rel i` into `∈ S` and `∉ S`.
  have hpos_split :
      ∑ j ∈ compatEdges A.rel i, w j * z (i, j) =
        (∑ j ∈ (compatEdges A.rel i).filter (· ∈ S), w j * z (i, j)) +
          ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * z (i, j) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hpos_in :
      ∑ j ∈ (compatEdges A.rel i).filter (· ∈ S), w j * z (i, j) =
        ∑ j ∈ compatEdges AS.rel ⟨i, hi⟩, wS j * zS (⟨i, hi⟩, j) := by
    refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hcomp, hjS⟩ := Finset.mem_filter.mp hj
      obtain ⟨hji, hnAji⟩ := (Finset.mem_filter.mp hcomp).2
      simp only [compatEdges, AS, restrictRel, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hji (congrArg Subtype.val h), hnAji⟩
    · intro j₁ _ j₂ _ h
      exact congrArg Subtype.val h
    · intro j hj
      obtain ⟨hji, hnAji⟩ := (Finset.mem_filter.mp hj).2
      refine ⟨j.1, ?_, rfl⟩
      simp only [compatEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨fun h => hji (Subtype.ext h), hnAji⟩, j.2⟩
    · intro j _
      rfl
  -- Split non-arcs `¬ A.rel i k` into `∈ S` and `∉ S`.
  have hneg_split :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * MA k =
        (∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∈ S), w k * MA k) +
          ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k := by
    rw [Finset.sum_filter_add_sum_filter_not]
  -- Outside `S`, every compatible neighbor `j ∉ S` is a symmetric non-edge, covered by `(i, j)`.
  have hout_le :
      ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * z (i, j) ≤
        ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k := by
    have hsub :
        (compatEdges A.rel i).filter (· ∉ S) ⊆
          (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S) := by
      intro j hj
      obtain ⟨hcomp, hjS⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hnAji⟩ := (Finset.mem_filter.mp hcomp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hAij => hnAji (hclosed i hi j hjS hAij), hjS⟩
    calc
      ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * z (i, j)
          ≤ ∑ j ∈ (compatEdges A.rel i).filter (· ∉ S), w j * MA j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        obtain ⟨hcomp, _⟩ := Finset.mem_filter.mp hj
        obtain ⟨hji, hnAji⟩ := (Finset.mem_filter.mp hcomp).2
        have hmem : (i, j) ∈ univGamma A.rel i j := by
          simp [univGamma, hji.symm, hnAji, A.refl i]
        exact mul_le_mul_of_nonneg_left (le_dite_sup' hmem) (hw j)
      _ ≤ ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∉ S), w k * MA k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => mul_nonneg (hw k) (nonneg_dite_sup' hz))
  -- Inside `S`, `univGamma AS` embeds into `univGamma A`, so `MS k ≤ MA k.1`.
  have hin_le :
      ∑ k ∈ Finset.univ.filter (fun k : S => ¬ AS.rel ⟨i, hi⟩ k), wS k * MS k ≤
        ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∈ S), w k * MA k := by
    have hbij :
        ∑ k ∈ (Finset.univ.filter (fun k => ¬ A.rel i k)).filter (· ∈ S), w k * MA k =
          ∑ k ∈ Finset.univ.filter (fun k : S => ¬ AS.rel ⟨i, hi⟩ k), wS k * MA k.1 := by
      refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨hnA, _⟩ := Finset.mem_filter.mp hk
        simp only [AS, restrictRel, Finset.mem_filter, Finset.mem_univ, true_and] at hnA ⊢
        exact hnA
      · intro k₁ _ k₂ _ h
        exact congrArg Subtype.val h
      · intro k hk
        simp only [AS, restrictRel, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨k.1, by simp [hk, k.2], rfl⟩
      · intro k _
        rfl
    rw [hbij]
    refine Finset.sum_le_sum (fun k _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hw k.1)
    by_cases hne : (univGamma AS.rel ⟨i, hi⟩ k).Nonempty
    · simp only [MS, dite_eq_left hne]
      refine Finset.sup'_le hne _ (fun e he => ?_)
      have heA : (e.1.1, e.2.1) ∈ univGamma A.rel i k.1 := by
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at he ⊢
        simp only [AS, restrictRel] at he
        refine ⟨fun h => he.1 (Subtype.ext h), he.2.1, ?_⟩
        rcases he.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
      exact le_dite_sup' heA
    · simp only [MS, dite_eq_right hne]
      exact nonneg_dite_sup' hz
  simp only [univCFZRow]
  change (∑ j ∈ compatEdges A.rel i, w j * z (i, j)) -
      (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * MA k) ≤
    (∑ j ∈ compatEdges AS.rel ⟨i, hi⟩, wS j * zS (⟨i, hi⟩, j)) -
      (∑ k ∈ Finset.univ.filter (fun k : S => ¬ AS.rel ⟨i, hi⟩ k), wS k * MS k)
  linarith

/-- If a nonempty `A_asym`-out-closed subset `S` satisfies `UniversalCoupledCFZ`, then so does
`A`. -/
theorem universalCoupledCFZ_of_asymOutClosed {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (S : Finset V) (hclosed : ∀ u ∈ S, ∀ v ∉ S, A.rel u v → A.rel v u)
    (hUS : UniversalCoupledCFZ (restrictRel A S).rel (fun x : S => w x.1)) :
    UniversalCoupledCFZ A.rel w := by
  intro z hz
  obtain ⟨⟨i, hi⟩, hrow⟩ :=
    hUS (fun e : S × S => z (e.1.1, e.2.1)) (fun e => hz (e.1.1, e.2.1))
  exact ⟨i, le_trans (univCFZRow_le_induced_of_asymOutClosed A w hw z (fun e => (hz e).1)
    S hclosed hi) hrow⟩

/-- **Corollary 2.1 (Asymmetric-Sink Closure, `universalCoupledCFZ_of_asymSink`):**
If there exists `i : V` with no strict asymmetric outgoing arc (`∀ j, A.rel i j → A.rel j i`),
then `UniversalCoupledCFZ A.rel w` holds for every `w ≥ 0`. -/
theorem universalCoupledCFZ_of_asymSink {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hsink : ∃ i : V, ∀ j : V, A.rel i j → A.rel j i) :
    UniversalCoupledCFZ A.rel w := by
  classical
  obtain ⟨i, hi⟩ := hsink
  refine universalCoupledCFZ_of_asymOutClosed A w hw {i} ?_ ?_
  · intro u hu v _ huv
    rw [Finset.mem_singleton.mp hu] at huv ⊢
    exact hi v huv
  · intro z hz
    refine ⟨⟨i, Finset.mem_singleton_self i⟩, ?_⟩
    have hcomp_empty :
        compatEdges (restrictRel A {i}).rel ⟨i, Finset.mem_singleton_self i⟩ = ∅ := by
      ext ⟨x, hx⟩
      simp only [compatEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hne
      exfalso
      exact hne (Subtype.ext (Finset.mem_singleton.mp hx))
    simp only [univCFZRow, hcomp_empty, Finset.sum_empty, zero_sub, neg_nonpos]
    refine Finset.sum_nonneg (fun k _ => mul_nonneg (hw k.1) (nonneg_dite_sup' (fun e => (hz e).1)))

/-- **Symmetric Closure (`universalCoupledCFZ_of_symmetric`):**
Every finite nonempty symmetric reflexive relation satisfies `UniversalCoupledCFZ` for all
`w ≥ 0`. -/
theorem universalCoupledCFZ_of_symmetric {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hsym : ∀ u v : V, A.rel u v → A.rel v u) :
    UniversalCoupledCFZ A.rel w :=
  universalCoupledCFZ_of_asymSink A w hw ⟨Classical.arbitrary V, fun j h => hsym _ j h⟩

/-- **Acyclic-Asymmetric Closure (`universalCoupledCFZ_of_acyclic_asym`):**
Every finite nonempty reflexive relation whose strict asymmetric part `asymRel A.rel` is acyclic
satisfies `UniversalCoupledCFZ` for all `w ≥ 0`. -/
theorem universalCoupledCFZ_of_acyclic_asym {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (hacyc : ∀ v : V, ¬ Relation.TransGen (asymRel A.rel) v v) :
    UniversalCoupledCFZ A.rel w := by
  classical
  let lt : V → V → Prop := Relation.TransGen (asymRel A.rel)
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun u : V => (Finset.univ.filter (fun v => lt v u)).card)
      Finset.univ_nonempty
  refine universalCoupledCFZ_of_asymSink A w hw ⟨i, ?_⟩
  intro j hij
  by_contra hnji
  have hlt_ij : lt i j := Relation.TransGen.single ⟨hij, hnji⟩
  have hssub :
      Finset.univ.filter (fun v => lt v i) ⊂ Finset.univ.filter (fun v => lt v j) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact Relation.TransGen.trans hv hlt_ij
    · intro heq
      have hi_mem : i ∈ Finset.univ.filter (fun v => lt v j) := by
        simp [hlt_ij]
      rw [← heq] at hi_mem
      exact hacyc i (Finset.mem_filter.mp hi_mem).2
  have hcard_lt :
      (Finset.univ.filter (fun v => lt v i)).card <
        (Finset.univ.filter (fun v => lt v j)).card :=
    Finset.card_lt_card hssub
  have hcard_le := hmax j (Finset.mem_univ j)
  omega

/-- **Preorder Closure (`universalCoupledCFZ_of_preorder`):**
Every finite nonempty preorder (reflexive and transitive relation) satisfies `UniversalCoupledCFZ`
for all `w ≥ 0`. -/
theorem universalCoupledCFZ_of_preorder {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    (htrans : ∀ u v x : V, A.rel u v → A.rel v x → A.rel u x) :
    UniversalCoupledCFZ A.rel w := by
  refine universalCoupledCFZ_of_acyclic_asym A w hw ?_
  have htrans_asym : ∀ u v : V, Relation.TransGen (asymRel A.rel) u v → asymRel A.rel u v := by
    intro u v h
    induction h with
    | single h1 => exact h1
    | tail _ hbc ih =>
      exact ⟨htrans _ _ _ ih.1 hbc.1, fun hca => ih.2 (htrans _ _ _ hbc.1 hca)⟩
  intro v hvv
  have h := htrans_asym v v hvv
  exact h.2 h.1

/-! ### Theorem 3: Lexicographic Substitution / Prime (Module-Free) Reduction -/

/-- Lexicographic substitution `A[H_i]` of reflexive relations `H i` into a base reflexive relation
`A`. -/
def lexRel {I : Type*} {F : I → Type*}
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) : ReflRel (Σ i : I, F i) where
  rel u v := (∃ h : u.1 = v.1, (H v.1).rel (h ▸ u.2) v.2) ∨ (u.1 ≠ v.1 ∧ A.rel u.1 v.1)
  refl u := Or.inl ⟨rfl, (H u.1).refl u.2⟩

private lemma lexRel_same {I : Type*} {F : I → Type*}
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (x y : F i) :
    (lexRel A H).rel ⟨i, x⟩ ⟨i, y⟩ ↔ (H i).rel x y := by
  simp [lexRel]

private lemma lexRel_ne {I : Type*} {F : I → Type*}
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i j : I} (hij : i ≠ j)
    (x : F i) (y : F j) :
    (lexRel A H).rel ⟨i, x⟩ ⟨j, y⟩ ↔ A.rel i j := by
  simp [lexRel, hij]

private lemma sum_le_sum_of_support_subset {α : Type*}
    {s t : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hsub : ∀ x ∈ s, f x ≠ 0 → x ∈ t) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  classical
  calc
    ∑ x ∈ s, f x = ∑ x ∈ s.filter (fun x => f x ≠ 0), f x := (Finset.sum_filter_ne_zero s).symm
    _ ≤ ∑ x ∈ t, f x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => hsub x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
        (fun x _ _ => hf x)

private lemma univGamma_lexRel_same_implies_same {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) (i : I) (u v : F i)
    {e : (Σ j : I, F j) × (Σ j : I, F j)}
    (he : e ∈ univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩) :
    e.1.1 = i ∧ e.2.1 = i := by
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
  rcases he.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb : e.2.1 = i := congrArg Sigma.fst h2
    refine ⟨?_, hb⟩
    by_contra hai
    have hAia : A.rel i e.1.1 := by
      rcases h1 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact False.elim (hai heq.symm)
      · exact hA
    apply he.2.1
    rw [h2]
    exact Or.inr ⟨Ne.symm hai, hAia⟩
  · have ha : e.1.1 = i := congrArg Sigma.fst h1
    refine ⟨ha, ?_⟩
    by_contra hbi
    have hAbi : A.rel e.2.1 i := by
      rcases h2 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact False.elim (hbi heq)
      · exact hA
    apply he.2.1
    rw [h1]
    exact Or.inr ⟨hbi, hAbi⟩

private lemma univGamma_lexRel_ne_implies_ne {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i)) {i k : I} (hik : i ≠ k)
    (u : F i) (v : F k) (hnAik : ¬ A.rel i k)
    {e : (Σ j : I, F j) × (Σ j : I, F j)}
    (he : e ∈ univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩) :
    e.1.1 ≠ e.2.1 ∧ (e.1.1, e.2.1) ∈ univGamma A.rel i k := by
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he ⊢
  have hab : e.1.1 ≠ e.2.1 := by
    intro hsame
    rcases he.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hb : e.2.1 = k := congrArg Sigma.fst h2
      have ha : e.1.1 = k := hsame.trans hb
      rcases h1 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact hik (heq.trans ha)
      · exact hnAik (ha ▸ hA)
    · have ha : e.1.1 = i := congrArg Sigma.fst h1
      have hb : e.2.1 = i := hsame.symm.trans ha
      rcases h2 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact hik (hb.symm.trans heq)
      · exact hnAik (hb ▸ hA)
  refine ⟨hab, hab, ?_, ?_⟩
  · intro hba
    exact he.2.1 (Or.inr ⟨Ne.symm hab, hba⟩)
  · rcases he.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, congrArg Sigma.fst h2⟩
      rcases h1 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact heq ▸ A.refl i
      · exact hA
    · right
      refine ⟨congrArg Sigma.fst h1, ?_⟩
      rcases h2 with ⟨heq, _⟩ | ⟨_, hA⟩
      · exact heq ▸ A.refl e.2.1
      · exact hA

/-- **Theorem 3 (`hallFlowCert_lexProduct`):**
Given a quotient Hall-flow certificate `cA : HallFlowCert A W pA` (with fiber sums
`W i = ∑ x : F i, w ⟨i, x⟩`) and fiber certificates `cH i : HallFlowCert (H i) (w_i) (pH i)` with
`pH i ∈ Δ(F i)`, construct the explicit product Hall-flow certificate on `lexRel A H` with
product distribution `P ⟨i, x⟩ = pA i * pH i x`. -/
noncomputable def hallFlowCert_lexProduct {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i))
    (w : (Σ i : I, F i) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (pA : I → ℝ) (hpA : ∀ i : I, 0 ≤ pA i)
    (pH : ∀ i : I, F i → ℝ) (hpH : ∀ i x, 0 ≤ pH i x)
    (hpH_sum : ∀ i : I, ∑ x : F i, pH i x = 1)
    (cA : HallFlowCert A (fun i => ∑ x : F i, w ⟨i, x⟩) pA)
    (cH : ∀ i : I, HallFlowCert (H i) (fun x => w ⟨i, x⟩) (pH i)) :
    HallFlowCert (lexRel A H) w (fun u => pA u.1 * pH u.1 u.2) := by
  classical
  let W : I → ℝ := fun i => ∑ x : F i, w ⟨i, x⟩
  let wNorm : ∀ i : I, F i → ℝ := fun i x => if W i = 0 then 0 else w ⟨i, x⟩ / W i
  have hW_nonneg : ∀ i : I, 0 ≤ W i := fun i => Finset.sum_nonneg (fun x _ => hw ⟨i, x⟩)
  have hwNorm_nonneg : ∀ i x, 0 ≤ wNorm i x := by
    intro i x
    simp only [wNorm]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hw ⟨i, x⟩) (hW_nonneg i)
  have hwNorm_mul_W : ∀ i x, wNorm i x * W i = w ⟨i, x⟩ := by
    intro i x
    simp only [wNorm]
    split_ifs with h0
    · rw [zero_mul]
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw ⟨i, y⟩)).mp h0 x
        (Finset.mem_univ x)).symm
    · exact div_mul_cancel₀ _ h0
  have hwNorm_sum : ∀ i : I, ∑ x : F i, wNorm i x = if W i = 0 then 0 else 1 := by
    intro i
    simp only [wNorm]
    split_ifs with h0
    · simp
    · rw [← Finset.sum_div]
      exact div_self h0
  have hwNorm_sum_le : ∀ i : I, ∑ x : F i, wNorm i x ≤ 1 := by
    intro i
    rw [hwNorm_sum i]
    split_ifs <;> norm_num
  -- Explicit lifted flow `Flex` on `(Σ i, F i) × (Σ i, F i)`.
  let Flex : ((Σ i, F i) × (Σ i, F i)) → ((Σ i, F i) × (Σ i, F i)) → ℝ :=
    fun ik e =>
      if h1 : ik.1.1 = ik.2.1 then
        if h2 : e.1.1 = ik.1.1 then
          if h3 : e.2.1 = ik.1.1 then
            pA ik.1.1 * (cH ik.1.1).f (ik.1.2, h1.symm ▸ ik.2.2) (h2 ▸ e.1.2, h3 ▸ e.2.2)
          else 0
        else 0
      else if e.1.1 = ik.1.1 ∧ e.2.1 = ik.2.1 then
        if e.1 = ik.1 ∧ e.2 = ik.2 then
          cA.f (ik.1.1, ik.2.1) (ik.1.1, ik.2.1) * pH ik.1.1 ik.1.2 * wNorm ik.2.1 ik.2.2
        else 0
      else if e.1.1 = ik.1.1 ∧ e.2.1 ≠ ik.2.1 then
        if e.1 = ik.1 then
          cA.f (ik.1.1, ik.2.1) (ik.1.1, e.2.1) * pH ik.1.1 ik.1.2 *
            wNorm e.2.1 e.2.2 * wNorm ik.2.1 ik.2.2
        else 0
      else if e.1.1 ≠ ik.1.1 ∧ e.2.1 = ik.2.1 then
        if e.2 = ik.2 then
          cA.f (ik.1.1, ik.2.1) (e.1.1, ik.2.1) * pH ik.1.1 ik.1.2 *
            pH e.1.1 e.1.2 * wNorm ik.2.1 ik.2.2
        else 0
      else 0
  have hFlex_nonneg : ∀ ik e, 0 ≤ Flex ik e := by
    intro ik e
    simp only [Flex]
    split_ifs
    · exact mul_nonneg (hpA _) ((cH _).f_nonneg _ _)
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH _ _)) (hwNorm_nonneg _ _)
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH _ _))
        (hwNorm_nonneg _ _)) (hwNorm_nonneg _ _)
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH _ _))
        (hpH _ _)) (hwNorm_nonneg _ _)
    · exact le_rfl
    · exact le_rfl
  refine
    { f := Flex
      f_nonneg := hFlex_nonneg
      supply_le := fun ⟨i, u⟩ ⟨k, v⟩ hnik => ?_
      demand_ge := fun ⟨a, x⟩ ⟨b, y⟩ hab hnba => ?_ }
  · -- Supply verification at `(⟨i, u⟩, ⟨k, v⟩)`.
    by_cases hik : i = k
    · rcases hik with rfl
      have hnH : ¬ (H i).rel u v := by rwa [lexRel_same] at hnik
      have hsum :
          ∑ e ∈ univGamma (lexRel A H).rel ⟨i, u⟩ ⟨i, v⟩, Flex (⟨i, u⟩, ⟨i, v⟩) e =
            pA i * ∑ e' ∈ univGamma (H i).rel u v, (cH i).f (u, v) e' := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e he =>
          have h := univGamma_lexRel_same_implies_same A H i u v he
          (h.1 ▸ e.1.2, h.2 ▸ e.2.2)) ?_ ?_ ?_ ?_
        · intro ⟨⟨a, x⟩, ⟨b, y⟩⟩ he
          have h := univGamma_lexRel_same_implies_same A H i u v he
          dsimp only at h
          rcases h with ⟨ha, hb⟩
          subst a b
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at he ⊢
          refine ⟨fun h => he.1 (by rw [h]), (lexRel_same A H i y x).not.mp he.2.1, ?_⟩
          rcases he.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            refine ⟨(lexRel_same A H i u x).mp h1, ?_⟩
            exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
          · right
            refine ⟨eq_of_heq (Sigma.mk.inj_iff.mp h1).2, (lexRel_same A H i y v).mp h2⟩
        · intro ⟨⟨a₁, x₁⟩, ⟨b₁, y₁⟩⟩ he₁ ⟨⟨a₂, x₂⟩, ⟨b₂, y₂⟩⟩ he₂ hEq
          have h₁ := univGamma_lexRel_same_implies_same A H i u v he₁
          have h₂ := univGamma_lexRel_same_implies_same A H i u v he₂
          dsimp only at h₁ h₂
          rcases h₁ with ⟨ha₁, hb₁⟩
          rcases h₂ with ⟨ha₂, hb₂⟩
          subst a₁ b₁ a₂ b₂
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          rfl
        · intro ⟨x, y⟩ hxy
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] at hxy
          refine ⟨(⟨i, x⟩, ⟨i, y⟩), ?_, rfl⟩
          simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨fun h => hxy.1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
            (lexRel_same A H i y x).not.mpr hxy.2.1, ?_⟩
          rcases hxy.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨(lexRel_same A H i u x).mpr h1, rfl⟩
          · exact Or.inr ⟨rfl, (lexRel_same A H i y v).mpr h2⟩
        · intro ⟨⟨a, x⟩, ⟨b, y⟩⟩ he
          have h := univGamma_lexRel_same_implies_same A H i u v he
          dsimp only at h
          rcases h with ⟨ha, hb⟩
          subst a b
          simp [Flex]
      rw [hsum]
      calc
        pA i * ∑ e' ∈ univGamma (H i).rel u v, (cH i).f (u, v) e'
            ≤ pA i * (pH i u * w ⟨i, v⟩) :=
          mul_le_mul_of_nonneg_left ((cH i).supply_le u v hnH) (hpA i)
        _ = (pA i * pH i u) * w ⟨i, v⟩ := by ring
    · -- Inter-fiber supply: `i ≠ k`, `¬ A.rel i k`.
      have hnAik : ¬ A.rel i k := by rwa [lexRel_ne A H hik] at hnik
      have hgroup :
          ∑ e ∈ univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩, Flex (⟨i, u⟩, ⟨k, v⟩) e =
            ∑ ab ∈ univGamma A.rel i k,
              ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                (fun e => (e.1.1, e.2.1) = ab), Flex (⟨i, u⟩, ⟨k, v⟩) e :=
        (Finset.sum_fiberwise_of_maps_to
          (fun e he => (univGamma_lexRel_ne_implies_ne A H hik u v hnAik he).2) _).symm
      rw [hgroup]
      have hfiber_le :
          ∀ ab ∈ univGamma A.rel i k,
            ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                (fun e => (e.1.1, e.2.1) = ab), Flex (⟨i, u⟩, ⟨k, v⟩) e ≤
              cA.f (i, k) ab * pH i u * wNorm k v := by
        rintro ⟨a, b⟩ hab
        have hbase := (Finset.mem_filter.mp hab).2
        by_cases ha : a = i
        · subst a
          by_cases hb : b = k
          · subst b
            -- Type 0: at most `(⟨i, u⟩, ⟨k, v⟩)`.
            have hle :
                ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (i, k)), Flex (⟨i, u⟩, ⟨k, v⟩) e ≤
                  ∑ e ∈ ({(⟨i, u⟩, ⟨k, v⟩)} : Finset ((Σ j, F j) × (Σ j, F j))),
                    Flex (⟨i, u⟩, ⟨k, v⟩) e := by
              refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e) (fun e hmem hne => ?_)
              have hproj := (Finset.mem_filter.mp hmem).2
              simp only [Prod.mk.injEq] at hproj
              simp only [Flex, hik, hproj.1, hproj.2, ↓reduceDIte, and_self, ↓reduceIte] at hne
              split_ifs at hne with h2
              · exact Finset.mem_singleton.mpr (Prod.ext h2.1 h2.2)
              · exact False.elim (hne rfl)
            refine le_trans hle ?_
            simp [Flex, hik]
          · -- Type 1: `a = i, b ≠ k`. Sum over `y : F b`.
            have hle :
                ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (i, b)), Flex (⟨i, u⟩, ⟨k, v⟩) e ≤
                  ∑ y : F b,
                    cA.f (i, k) (i, b) * pH i u * wNorm b y * wNorm k v := by
              calc
                ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                    (fun e => (e.1.1, e.2.1) = (i, b)), Flex (⟨i, u⟩, ⟨k, v⟩) e
                    ≤ ∑ e ∈ Finset.univ.image
                        (fun y : F b => ((⟨i, u⟩ : Σ j, F j), (⟨b, y⟩ : Σ j, F j))),
                      Flex (⟨i, u⟩, ⟨k, v⟩) e := by
                  refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e)
                    (fun ⟨⟨a', x'⟩, ⟨b', y'⟩⟩ hmem hne => ?_)
                  have hproj := (Finset.mem_filter.mp hmem).2
                  simp only [Prod.mk.injEq] at hproj
                  rcases hproj with ⟨ha', hb'⟩
                  subst a' b'
                  simp only [Flex, hik, hb, ne_eq, not_false_eq_true, and_false, and_true,
                    ↓reduceDIte, ↓reduceIte] at hne
                  split_ifs at hne with h1
                  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
                    exact ⟨y', by rw [h1]⟩
                  · exact False.elim (hne rfl)
                _ = ∑ y : F b, Flex (⟨i, u⟩, ⟨k, v⟩) (⟨i, u⟩, ⟨b, y⟩) := by
                  rw [Finset.sum_image]
                  intro y₁ _ y₂ _ h
                  have h2 := congrArg Prod.snd h
                  exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
                _ = ∑ y : F b, cA.f (i, k) (i, b) * pH i u * wNorm b y * wNorm k v := by
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  simp [Flex, hik, hb]
            refine le_trans hle ?_
            have hfac :
                ∑ y : F b, cA.f (i, k) (i, b) * pH i u * wNorm b y * wNorm k v =
                  (cA.f (i, k) (i, b) * pH i u * wNorm k v) * ∑ y : F b, wNorm b y := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => by ring)
            rw [hfac]
            have hnn : 0 ≤ cA.f (i, k) (i, b) * pH i u * wNorm k v :=
              mul_nonneg (mul_nonneg (cA.f_nonneg _ _) (hpH i u)) (hwNorm_nonneg k v)
            simpa using mul_le_mul_of_nonneg_left (hwNorm_sum_le b) hnn
        · -- Type 2: `a ≠ i`, hence `b = k`. Sum over `x : F a`.
          have hb : b = k := by
            rcases hbase.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · exact False.elim (ha h1)
          subst b
          have hle :
              ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                  (fun e => (e.1.1, e.2.1) = (a, k)), Flex (⟨i, u⟩, ⟨k, v⟩) e ≤
                ∑ x : F a,
                  cA.f (i, k) (a, k) * pH i u * pH a x * wNorm k v := by
            calc
              ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
                  (fun e => (e.1.1, e.2.1) = (a, k)), Flex (⟨i, u⟩, ⟨k, v⟩) e
                  ≤ ∑ e ∈ Finset.univ.image
                      (fun x : F a => ((⟨a, x⟩ : Σ j, F j), (⟨k, v⟩ : Σ j, F j))),
                    Flex (⟨i, u⟩, ⟨k, v⟩) e := by
                refine sum_le_sum_of_support_subset (fun e => hFlex_nonneg _ e)
                  (fun ⟨⟨a', x'⟩, ⟨b', y'⟩⟩ hmem hne => ?_)
                have hproj := (Finset.mem_filter.mp hmem).2
                simp only [Prod.mk.injEq] at hproj
                rcases hproj with ⟨ha', hb'⟩
                subst a' b'
                simp only [Flex, hik, ha, ne_eq, not_false_eq_true, false_and, and_true,
                  ↓reduceDIte, ↓reduceIte] at hne
                split_ifs at hne with h1
                · simp only [Finset.mem_image, Finset.mem_univ, true_and]
                  exact ⟨x', by rw [h1]⟩
                · exact False.elim (hne rfl)
              _ = ∑ x : F a, Flex (⟨i, u⟩, ⟨k, v⟩) (⟨a, x⟩, ⟨k, v⟩) := by
                rw [Finset.sum_image]
                intro x₁ _ x₂ _ h
                have h1 := congrArg Prod.fst h
                exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
              _ = ∑ x : F a, cA.f (i, k) (a, k) * pH i u * pH a x * wNorm k v := by
                refine Finset.sum_congr rfl (fun x _ => ?_)
                simp [Flex, hik, ha]
          refine le_trans hle ?_
          have hfac :
              ∑ x : F a, cA.f (i, k) (a, k) * pH i u * pH a x * wNorm k v =
                (cA.f (i, k) (a, k) * pH i u * wNorm k v) * ∑ x : F a, pH a x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => by ring)
          rw [hfac, hpH_sum a, mul_one]
      calc
        ∑ ab ∈ univGamma A.rel i k,
            ∑ e ∈ (univGamma (lexRel A H).rel ⟨i, u⟩ ⟨k, v⟩).filter
              (fun e => (e.1.1, e.2.1) = ab), Flex (⟨i, u⟩, ⟨k, v⟩) e
            ≤ ∑ ab ∈ univGamma A.rel i k, cA.f (i, k) ab * pH i u * wNorm k v :=
          Finset.sum_le_sum hfiber_le
        _ = (∑ ab ∈ univGamma A.rel i k, cA.f (i, k) ab) * (pH i u * wNorm k v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun ab _ => by ring)
        _ ≤ (pA i * W k) * (pH i u * wNorm k v) :=
          mul_le_mul_of_nonneg_right (cA.supply_le i k hnAik)
            (mul_nonneg (hpH i u) (hwNorm_nonneg k v))
        _ = (pA i * pH i u) * (wNorm k v * W k) := by ring
        _ = (pA i * pH i u) * w ⟨k, v⟩ := by rw [hwNorm_mul_W k v]
  · -- Demand verification at `(⟨a, x⟩, ⟨b, y⟩)`.
    by_cases hab_i : a = b
    · rcases hab_i with rfl
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hnH : ¬ (H a).rel y x := by rwa [lexRel_same] at hnba
      have hsub :
          ∑ ik' ∈ (nonArcs (H a).rel).filter (fun ik' => (x, y) ∈ univGamma (H a).rel ik'.1 ik'.2),
              pA a * (cH a).f ik' (x, y) ≤
            ∑ ik ∈ (nonArcs (lexRel A H).rel).filter
                (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ univGamma (lexRel A H).rel ik.1 ik.2),
              Flex ik (⟨a, x⟩, ⟨a, y⟩) := by
        let emb : F a × F a → (Σ j, F j) × (Σ j, F j) := fun p => (⟨a, p.1⟩, ⟨a, p.2⟩)
        have hinj : Function.Injective emb := by
          intro p₁ p₂ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
            (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
        have himg_sub :
            ((nonArcs (H a).rel).filter
                (fun ik' => (x, y) ∈ univGamma (H a).rel ik'.1 ik'.2)).image emb ⊆
              (nonArcs (lexRel A H).rel).filter
                (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ univGamma (lexRel A H).rel ik.1 ik.2) := by
          intro ik hik
          simp only [Finset.mem_image] at hik
          obtain ⟨⟨u, v⟩, huv, rfl⟩ := hik
          simp only [Finset.mem_filter, nonArcs, univGamma, Finset.mem_product, Finset.mem_univ,
            true_and, emb] at huv ⊢
          refine ⟨(lexRel_same A H a u v).not.mpr huv.1, hab, hnba, ?_⟩
          rcases huv.2.2.2 with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
          · exact Or.inl ⟨(lexRel_same A H a u x).mpr h1, rfl⟩
          · exact Or.inr ⟨rfl, (lexRel_same A H a y v).mpr h2⟩
        calc
          ∑ ik' ∈ (nonArcs (H a).rel).filter (fun ik' => (x, y) ∈ univGamma (H a).rel ik'.1 ik'.2),
              pA a * (cH a).f ik' (x, y)
              = ∑ ik ∈ ((nonArcs (H a).rel).filter
                    (fun ik' => (x, y) ∈ univGamma (H a).rel ik'.1 ik'.2)).image emb,
                  Flex ik (⟨a, x⟩, ⟨a, y⟩) := by
            rw [Finset.sum_image (fun p₁ _ p₂ _ h => hinj h)]
            refine Finset.sum_congr rfl (fun ⟨u, v⟩ _ => ?_)
            simp [emb, Flex]
          _ ≤ ∑ ik ∈ (nonArcs (lexRel A H).rel).filter
                (fun ik => (⟨a, x⟩, ⟨a, y⟩) ∈ univGamma (lexRel A H).rel ik.1 ik.2),
                Flex ik (⟨a, x⟩, ⟨a, y⟩) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun ik _ _ => hFlex_nonneg ik _)
      calc
        (pA a * pH a x) * w ⟨a, y⟩ = pA a * (pH a x * w ⟨a, y⟩) := by ring
        _ ≤ pA a * ∑ ik' ∈ (nonArcs (H a).rel).filter
              (fun ik' => (x, y) ∈ univGamma (H a).rel ik'.1 ik'.2), (cH a).f ik' (x, y) :=
          mul_le_mul_of_nonneg_left ((cH a).demand_ge x y hxy hnH) (hpA a)
        _ = ∑ ik' ∈ (nonArcs (H a).rel).filter
              (fun ik' => (x, y) ∈ univGamma (H a).rel ik'.1 ik'.2),
            pA a * (cH a).f ik' (x, y) := Finset.mul_sum _ _ _
        _ ≤ _ := hsub
    · -- Inter-fiber demand: `a ≠ b`, `¬ A.rel b a`.
      have hnAba : ¬ A.rel b a := by rwa [lexRel_ne A H (Ne.symm hab_i)] at hnba
      let S_ik := (nonArcs (lexRel A H).rel).filter
        (fun ik => (⟨a, x⟩, ⟨b, y⟩) ∈ univGamma (lexRel A H).rel ik.1 ik.2)
      let B_ik := (nonArcs A.rel).filter (fun ik => (a, b) ∈ univGamma A.rel ik.1 ik.2)
      have hmaps : ∀ ik ∈ S_ik, (ik.1.1, ik.2.1) ∈ B_ik := by
        intro ⟨⟨i, u⟩, ⟨k, v⟩⟩ hik
        simp only [S_ik, B_ik, Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ,
          true_and] at hik ⊢
        obtain ⟨hnik, hgam⟩ := hik
        have hik_ne : i ≠ k := by
          rintro rfl
          have h := univGamma_lexRel_same_implies_same A H i u v hgam
          exact hab_i (h.1.trans h.2.symm)
        have hnAik : ¬ A.rel i k := (lexRel_ne A H hik_ne u v).not.mp hnik
        exact ⟨hnAik, (univGamma_lexRel_ne_implies_ne A H hik_ne u v hnAik hgam).2⟩
      have hgroup :
          ∑ ik ∈ S_ik, Flex ik (⟨a, x⟩, ⟨b, y⟩) =
            ∑ pq ∈ B_ik, ∑ ik ∈ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = pq),
              Flex ik (⟨a, x⟩, ⟨b, y⟩) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      have hfiber_ge :
          ∀ pq ∈ B_ik,
            cA.f pq (a, b) * pH a x * wNorm b y ≤
              ∑ ik ∈ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = pq),
                Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
        rintro ⟨i, k⟩ hpq
        simp only [B_ik, Finset.mem_filter, nonArcs, univGamma, Finset.mem_product,
          Finset.mem_univ, true_and] at hpq
        obtain ⟨hnAik, _, _, hcases⟩ := hpq
        have hik_ne : i ≠ k := fun h => hnAik (h ▸ A.refl i)
        by_cases hia : i = a
        · subst i
          by_cases hkb : k = b
          · subst k
            -- Type 0: `(⟨a, x⟩, ⟨b, y⟩)` is in the fiber.
            have hmem : (⟨a, x⟩, ⟨b, y⟩) ∈ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = (a, b)) := by
              simp only [S_ik, Finset.mem_filter, nonArcs, univGamma, Finset.mem_product,
                Finset.mem_univ, true_and]
              exact ⟨⟨(lexRel_ne A H hab_i x y).not.mpr hnAik, hab, hnba,
                Or.inl ⟨(lexRel A H).refl _, trivial⟩⟩, trivial⟩
            have hval : Flex (⟨a, x⟩, ⟨b, y⟩) (⟨a, x⟩, ⟨b, y⟩) =
                cA.f (a, b) (a, b) * pH a x * wNorm b y := by
              simp [Flex, hab_i]
            rw [← hval]
            exact Finset.single_le_sum (fun ik _ => hFlex_nonneg ik _) hmem
          · -- Type 1: `i = a, k ≠ b`, so `A.rel b k`.
            have hAbk : A.rel b k := by
              rcases hcases with ⟨_, hbk⟩ | ⟨_, h2⟩
              · exact False.elim (hkb hbk.symm)
              · exact h2
            let emb : F k → (Σ j, F j) × (Σ j, F j) := fun v => (⟨a, x⟩, ⟨k, v⟩)
            have hinj : Function.Injective emb := by
              intro v₁ v₂ h
              exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2
            have himg_sub :
                Finset.univ.image emb ⊆ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = (a, k)) := by
              intro ik hik
              simp only [Finset.mem_image, Finset.mem_univ, true_and] at hik
              obtain ⟨v, rfl⟩ := hik
              simp only [S_ik, Finset.mem_filter, nonArcs, univGamma, Finset.mem_product,
                Finset.mem_univ, true_and, emb]
              exact ⟨⟨(lexRel_ne A H hik_ne x v).not.mpr hnAik, hab, hnba,
                Or.inr ((lexRel_ne A H (Ne.symm hkb) y v).mpr hAbk)⟩, trivial⟩
            have hsum_emb :
                ∑ ik ∈ Finset.univ.image emb, Flex ik (⟨a, x⟩, ⟨b, y⟩) =
                  (cA.f (a, k) (a, b) * pH a x * wNorm b y) * ∑ v : F k, wNorm k v := by
              rw [Finset.sum_image (fun v₁ _ v₂ _ h => hinj h), Finset.mul_sum]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              simp [emb, Flex, hik_ne, Ne.symm hkb]
            have hmul_eq :
                (cA.f (a, k) (a, b) * pH a x * wNorm b y) * ∑ v : F k, wNorm k v =
                  cA.f (a, k) (a, b) * pH a x * wNorm b y := by
              rw [hwNorm_sum k]
              split_ifs with hWk
              · have hf0 : cA.f (a, k) (a, b) = 0 := by
                  have hgam : (a, b) ∈ univGamma A.rel a k := by
                    simp [univGamma, hab_i, hnAba, hAbk]
                  have hle1 : cA.f (a, k) (a, b) ≤ ∑ e ∈ univGamma A.rel a k, cA.f (a, k) e :=
                    Finset.single_le_sum (fun e _ => cA.f_nonneg (a, k) e) hgam
                  have hle2 : ∑ e ∈ univGamma A.rel a k, cA.f (a, k) e ≤ pA a * W k :=
                    cA.supply_le a k hnAik
                  rw [hWk, mul_zero] at hle2
                  exact le_antisymm (le_trans hle1 hle2) (cA.f_nonneg (a, k) (a, b))
                simp [hf0]
              · ring
            calc
              cA.f (a, k) (a, b) * pH a x * wNorm b y
                  = ∑ ik ∈ Finset.univ.image emb, Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
                rw [hsum_emb, hmul_eq]
              _ ≤ ∑ ik ∈ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = (a, k)),
                    Flex ik (⟨a, x⟩, ⟨b, y⟩) :=
                Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun ik _ _ => hFlex_nonneg ik _)
        · -- Type 2: `i ≠ a`, hence `k = b` and `A.rel i a`.
          have hkb : k = b := by
            rcases hcases with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2.symm
            · exact False.elim (hia h1.symm)
          subst k
          have hAia : A.rel i a := by
            rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h1
            · exact False.elim (hia h1.symm)
          let emb : F i → (Σ j, F j) × (Σ j, F j) := fun u => (⟨i, u⟩, ⟨b, y⟩)
          have hinj : Function.Injective emb := by
            intro u₁ u₂ h
            exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst h)).2
          have himg_sub :
              Finset.univ.image emb ⊆ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = (i, b)) := by
            intro ik hik
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hik
            obtain ⟨u, rfl⟩ := hik
            simp only [S_ik, Finset.mem_filter, nonArcs, univGamma, Finset.mem_product,
              Finset.mem_univ, true_and, emb]
            exact ⟨⟨(lexRel_ne A H hik_ne u y).not.mpr hnAik, hab, hnba,
              Or.inl ⟨(lexRel_ne A H hia u x).mpr hAia, trivial⟩⟩, trivial⟩
          have hsum_emb :
              ∑ ik ∈ Finset.univ.image emb, Flex ik (⟨a, x⟩, ⟨b, y⟩) =
                (cA.f (i, b) (a, b) * pH a x * wNorm b y) * ∑ u : F i, pH i u := by
            rw [Finset.sum_image (fun u₁ _ u₂ _ h => hinj h), Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            simp [emb, Flex, hik_ne, Ne.symm hia]
            ring
          calc
            cA.f (i, b) (a, b) * pH a x * wNorm b y
                = ∑ ik ∈ Finset.univ.image emb, Flex ik (⟨a, x⟩, ⟨b, y⟩) := by
              rw [hsum_emb, hpH_sum i, mul_one]
            _ ≤ ∑ ik ∈ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = (i, b)),
                  Flex ik (⟨a, x⟩, ⟨b, y⟩) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun ik _ _ => hFlex_nonneg ik _)
      rw [hgroup]
      calc
        (pA a * pH a x) * w ⟨b, y⟩ = (pA a * W b) * (pH a x * wNorm b y) := by
          rw [← hwNorm_mul_W b y]; ring
        _ ≤ (∑ pq ∈ B_ik, cA.f pq (a, b)) * (pH a x * wNorm b y) :=
          mul_le_mul_of_nonneg_right (cA.demand_ge a b hab_i hnAba)
            (mul_nonneg (hpH a x) (hwNorm_nonneg b y))
        _ = ∑ pq ∈ B_ik, cA.f pq (a, b) * pH a x * wNorm b y := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun pq _ => by ring)
        _ ≤ ∑ pq ∈ B_ik, ∑ ik ∈ S_ik.filter (fun ik => (ik.1.1, ik.2.1) = pq),
              Flex ik (⟨a, x⟩, ⟨b, y⟩) := Finset.sum_le_sum hfiber_ge

/-- Corollary of Theorem 3: `UniversalCoupledCFZ` is closed under lexicographic substitutions
whenever base and fiber Hall-flow certificates exist. -/
theorem universalCoupledCFZ_of_lexProduct {I : Type*} {F : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (A : ReflRel I) (H : ∀ i : I, ReflRel (F i))
    (w : (Σ i : I, F i) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (pA : I → ℝ) (hpA : ∀ i : I, 0 ≤ pA i) (hpA_pos : 0 < ∑ i : I, pA i)
    (pH : ∀ i : I, F i → ℝ) (hpH : ∀ i x, 0 ≤ pH i x)
    (hpH_sum : ∀ i : I, ∑ x : F i, pH i x = 1)
    (cA : HallFlowCert A (fun i => ∑ x : F i, w ⟨i, x⟩) pA)
    (cH : ∀ i : I, HallFlowCert (H i) (fun x => w ⟨i, x⟩) (pH i)) :
    UniversalCoupledCFZ (lexRel A H).rel w := by
  refine hallFlowCert_implies_universalCoupledCFZ (lexRel A H) w
    (fun u => pA u.1 * pH u.1 u.2) (fun u => mul_nonneg (hpA u.1) (hpH u.1 u.2)) ?_
    (hallFlowCert_lexProduct A H w hw pA hpA pH hpH hpH_sum cA cH)
  rw [Fintype.sum_sigma]
  have hsum : ∑ i : I, ∑ x : F i, pA i * pH i x = ∑ i : I, pA i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, hpH_sum i, mul_one]
  rwa [hsum]

end ReductionsAndLexProduct

/-! ## Section 3: Theorem 4 (FLAGSHIP — Non-Abelian Kemperman, Cayley, & Vertex-Transitive) -/

section KempermanAndVertexTransitive

/-- **Non-Abelian Kemperman Theorem (`nonabelian_kemperman`):**
In ANY group `G` (Abelian or non-Abelian), if finite subsets `A, B : Finset G` contain `1` and
satisfy `A ∩ B⁻¹ = {1}` (`∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1`), then
`A.card + B.card ≤ (A * B).card + 1`. -/
theorem nonabelian_kemperman {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  classical
  let C : Finset G := A * B
  let valid : Finset G × Finset G → Prop := fun P =>
    (1 : G) ∈ P.1 ∧ (1 : G) ∈ P.2 ∧
      (∀ e ∈ P.1, ∀ f ∈ P.2, e * f = 1 → e = 1) ∧ P.1 * P.2 ⊆ C
  let ℱ : Finset (Finset G × Finset G) := (C.powerset ×ˢ C.powerset).filter valid
  have hsub_of_mul : ∀ E F : Finset G, (1 : G) ∈ E → (1 : G) ∈ F → E * F ⊆ C →
      E ⊆ C ∧ F ⊆ C := by
    intro E F h1E h1F hmul
    constructor
    · intro e he
      have : e = e * 1 := (mul_one e).symm
      rw [this]
      exact hmul (Finset.mul_mem_mul he h1F)
    · intro f hf
      have : f = 1 * f := (one_mul f).symm
      rw [this]
      exact hmul (Finset.mul_mem_mul h1E hf)
  have hmem_F : ∀ E F : Finset G, valid (E, F) → (E, F) ∈ ℱ := by
    intro E F hval
    have hsub := hsub_of_mul E F hval.1 hval.2.1 hval.2.2.2
    simp only [ℱ, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hsub.1, hsub.2⟩, hval⟩
  have hAB_mem : (A, B) ∈ ℱ := hmem_F A B ⟨h1A, h1B, huniq, Finset.Subset.refl _⟩
  let score : Finset G × Finset G → ℕ := fun P => (P.1.card + P.2.card) * (C.card + 1) + P.1.card
  obtain ⟨⟨E, F⟩, hEF_mem, hEF_max⟩ := Finset.exists_max_image ℱ score ⟨(A, B), hAB_mem⟩
  have hEF_val : valid (E, F) := (Finset.mem_filter.mp hEF_mem).2
  obtain ⟨h1E, h1F, hEF_uniq, hEF_mul⟩ := hEF_val
  have hEF_sub : E ⊆ C ∧ F ⊆ C := hsub_of_mul E F h1E h1F hEF_mul
  have hE_le : E.card ≤ C.card := Finset.card_le_card hEF_sub.1
  have hAB_le_EF : A.card + B.card ≤ E.card + F.card := by
    have hsc := hEF_max (A, B) hAB_mem
    simp only [score] at hsc
    by_contra hlt
    have hge : E.card + F.card + 1 ≤ A.card + B.card := by omega
    have hmul_le : (E.card + F.card + 1) * (C.card + 1) ≤ (A.card + B.card) * (C.card + 1) :=
      Nat.mul_le_mul_right (C.card + 1) hge
    nlinarith
  by_cases hcap : ∀ d ∈ E ∩ F, d = 1
  · have hinter_eq : E ∩ F = {1} := by
      ext d
      simp only [Finset.mem_singleton]
      exact ⟨fun hd => hcap d hd, fun hd => hd ▸ Finset.mem_inter.mpr ⟨h1E, h1F⟩⟩
    have hunion_sub : E ∪ F ⊆ C := Finset.union_subset hEF_sub.1 hEF_sub.2
    have hcard_union : (E ∪ F).card ≤ C.card := Finset.card_le_card hunion_sub
    have hsum := Finset.card_union_add_card_inter E F
    rw [hinter_eq, Finset.card_singleton] at hsum
    dsimp only [C] at hcard_union
    omega
  · push Not at hcap
    obtain ⟨d, hd_inter, hd_ne⟩ := hcap
    obtain ⟨hdE, hdF⟩ := Finset.mem_inter.mp hd_inter
    let Ed : Finset G := E.image (· * d)
    let Ed' : Finset G := E.image (· * d⁻¹)
    let dF : Finset G := F.image (d * ·)
    let d'F : Finset G := F.image (d⁻¹ * ·)
    let E₁ : Finset G := E ∪ Ed
    let F₁ : Finset G := F ∩ d'F
    let E₂ : Finset G := E ∩ Ed'
    let F₂ : Finset G := F ∪ dF
    have h1_mem : (E₁, F₁) ∈ ℱ := by
      refine hmem_F E₁ F₁ ⟨Finset.mem_union_left _ h1E, ?_, ?_, ?_⟩
      · exact Finset.mem_inter.mpr ⟨h1F, Finset.mem_image.mpr ⟨d, hdF, inv_mul_cancel d⟩⟩
      · intro x hx y hy hxy
        obtain ⟨hyF, hy_dF⟩ := Finset.mem_inter.mp hy
        obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hy_dF
        rcases Finset.mem_union.mp hx with hxE | hxEd
        · exact hEF_uniq x hxE (d⁻¹ * f) hyF hxy
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd
          have hef : e * f = 1 := by
            have : (e * d) * (d⁻¹ * f) = e * f := by group
            rwa [this] at hxy
          have he1 : e = 1 := hEF_uniq e heE f hfF hef
          subst he1
          rw [one_mul] at hxy
          exact False.elim (hd_ne (hEF_uniq d hdE (d⁻¹ * f) hyF hxy))
      · rw [Finset.mul_subset_iff]
        intro x hx y hy
        obtain ⟨hyF, hy_dF⟩ := Finset.mem_inter.mp hy
        obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hy_dF
        rcases Finset.mem_union.mp hx with hxE | hxEd
        · exact hEF_mul (Finset.mul_mem_mul hxE hyF)
        · obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd
          have : (e * d) * (d⁻¹ * f) = e * f := by group
          rw [this]
          exact hEF_mul (Finset.mul_mem_mul heE hfF)
    have h2_mem : (E₂, F₂) ∈ ℱ := by
      refine hmem_F E₂ F₂ ⟨?_, Finset.mem_union_left _ h1F, ?_, ?_⟩
      · exact Finset.mem_inter.mpr ⟨h1E, Finset.mem_image.mpr ⟨d, hdE, mul_inv_cancel d⟩⟩
      · intro x hx y hy hxy
        obtain ⟨hxE, hxEd'⟩ := Finset.mem_inter.mp hx
        obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd'
        rcases Finset.mem_union.mp hy with hyF | hydF
        · exact hEF_uniq (e * d⁻¹) hxE y hyF hxy
        · obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hydF
          have hef : e * f = 1 := by
            have : (e * d⁻¹) * (d * f) = e * f := by group
            rwa [this] at hxy
          have he1 : e = 1 := hEF_uniq e heE f hfF hef
          subst he1
          rw [one_mul] at hef
          subst hef
          rw [one_mul, mul_one] at hxy
          have hdinv1 : d⁻¹ = 1 := hEF_uniq d⁻¹ (by simpa using hxE) d hdF hxy
          exact False.elim (hd_ne (inv_eq_one.mp hdinv1))
      · rw [Finset.mul_subset_iff]
        intro x hx y hy
        obtain ⟨hxE, hxEd'⟩ := Finset.mem_inter.mp hx
        obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp hxEd'
        rcases Finset.mem_union.mp hy with hyF | hydF
        · exact hEF_mul (Finset.mul_mem_mul hxE hyF)
        · obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.mp hydF
          have : (e * d⁻¹) * (d * f) = e * f := by group
          rw [this]
          exact hEF_mul (Finset.mul_mem_mul heE hfF)
    -- Cardinality identities via right/left translation bijections.
    have hEd_card : Ed.card = E.card := Finset.card_image_of_injective E (mul_left_injective d)
    have hEd'_card : Ed'.card = E.card := Finset.card_image_of_injective E (mul_left_injective d⁻¹)
    have hdF_card : dF.card = F.card := Finset.card_image_of_injective F (mul_right_injective d)
    have hinter_E : (E ∩ Ed).image (· * d⁻¹) = E₂ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, Ed, E₂, Ed']
      constructor
      · rintro ⟨x, ⟨hxE, e, heE, rfl⟩, rfl⟩
        exact ⟨by simpa using heE, e * d, hxE, by group⟩
      · rintro ⟨hyE, e, heE, rfl⟩
        exact ⟨e, ⟨heE, e * d⁻¹, hyE, by group⟩, rfl⟩
    have hE2_card : E₂.card = (E ∩ Ed).card := by
      rw [← hinter_E, Finset.card_image_of_injective _ (mul_left_injective d⁻¹)]
    have hE_sum : E₁.card + E₂.card = 2 * E.card := by
      rw [hE2_card]
      have := Finset.card_union_add_card_inter E Ed
      rw [hEd_card] at this
      dsimp only [E₁]
      omega
    have hinter_F : (F ∩ dF).image (d⁻¹ * ·) = F₁ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, dF, F₁, d'F]
      constructor
      · rintro ⟨x, ⟨hxF, f, hfF, rfl⟩, rfl⟩
        exact ⟨by simpa using hfF, d * f, hxF, by group⟩
      · rintro ⟨hyF, f, hfF, rfl⟩
        exact ⟨f, ⟨hfF, d⁻¹ * f, hyF, by group⟩, rfl⟩
    have hF1_card : F₁.card = (F ∩ dF).card := by
      rw [← hinter_F, Finset.card_image_of_injective _ (mul_right_injective d⁻¹)]
    have hF_sum : F₂.card + F₁.card = 2 * F.card := by
      rw [hF1_card]
      have := Finset.card_union_add_card_inter F dF
      rw [hdF_card] at this
      dsimp only [F₂]
      omega
    have hE_lt : E.card < E₁.card := by
      have hle : E.card ≤ E₁.card := Finset.card_le_card Finset.subset_union_left
      by_contra hnot
      have heq1 : E₁.card = E.card := by omega
      have heq2 : E₂.card = Ed'.card := by omega
      have hE2_eq : E₂ = Ed' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right heq2.ge
      have hdinv_mem : d⁻¹ ∈ E := by
        have : d⁻¹ ∈ Ed' := Finset.mem_image.mpr ⟨1, h1E, one_mul d⁻¹⟩
        rw [← hE2_eq] at this
        exact (Finset.mem_inter.mp this).1
      have hdinv1 : d⁻¹ = 1 := hEF_uniq d⁻¹ hdinv_mem d hdF (inv_mul_cancel d)
      exact hd_ne (inv_eq_one.mp hdinv1)
    have hsc1 := hEF_max (E₁, F₁) h1_mem
    have hsc2 := hEF_max (E₂, F₂) h2_mem
    simp only [score] at hsc1 hsc2
    have h1_lt : E₁.card + F₁.card < E.card + F.card := by
      by_contra hge
      have hge' : E.card + F.card ≤ E₁.card + F₁.card := by omega
      have hmul_le : (E.card + F.card) * (C.card + 1) ≤ (E₁.card + F₁.card) * (C.card + 1) :=
        Nat.mul_le_mul_right (C.card + 1) hge'
      omega
    have h2_gt : E.card + F.card + 1 ≤ E₂.card + F₂.card := by omega
    have hmul_le2 : (E.card + F.card + 1) * (C.card + 1) ≤ (E₂.card + F₂.card) * (C.card + 1) :=
      Nat.mul_le_mul_right (C.card + 1) h2_gt
    nlinarith

/-- The reflexive Cayley digraph `Cay(G, S)` (`u → v ↔ u⁻¹ * v ∈ S`) for `1 ∈ S`. -/
def cayleyRel (G : Type*) [Group G] (S : Finset G) (h1S : (1 : G) ∈ S) : ReflRel G where
  rel u v := u⁻¹ * v ∈ S
  refl u := by simpa using h1S

/-- **Universal Cayley Shift Bijection (`cayley_exists_shift_bijection`):**
For every finite group `G` and every `S : Finset G` with `1 ∈ S`, there exists a bijection
`φ : {x : G // x ∉ S⁻¹} ≃ {y : G // y ∉ S}` such that `(φ x).1 * x.1⁻¹ ∈ S` for all `x`. -/
theorem cayley_exists_shift_bijection {G : Type*} [Group G] [Finite G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) :
    ∃ φ : {x : G // x ∉ S⁻¹} ≃ {y : G // y ∉ S}, ∀ x : {x : G // x ∉ S⁻¹},
      (φ x).1 * x.1⁻¹ ∈ S := by
  let : Fintype G := Fintype.ofFinite G
  let t : {x : G // x ∉ S⁻¹} → Finset G := fun x => (S.image (· * x.1)) \ S
  have hhall : ∀ s : Finset {x : G // x ∉ S⁻¹}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let X : Finset G := s.image Subtype.val
      have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have h1_not_X : (1 : G) ∉ X := by
        intro h1X
        obtain ⟨x, _, hx1⟩ := Finset.mem_image.mp h1X
        apply x.2
        rw [hx1]
        exact Finset.mem_inv.mpr ⟨1, h1S, inv_one⟩
      let B : Finset G := insert 1 X
      have hB_card : B.card = s.card + 1 := by
        rw [Finset.card_insert_of_notMem h1_not_X, hX_card]
      have huniq : ∀ a ∈ S, ∀ b ∈ B, a * b = 1 → a = 1 := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp hb with rfl | hbX
        · simpa using hab
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hbX
          exfalso
          apply x.2
          have hxinv : a⁻¹ = x.1 := (eq_inv_of_mul_eq_one_right hab).symm
          exact Finset.mem_inv.mpr ⟨a, ha, hxinv⟩
      have hkemp : S.card + B.card ≤ (S * B).card + 1 :=
        nonabelian_kemperman S B h1S (Finset.mem_insert_self 1 X) huniq
      have hsub : S * B ⊆ S ∪ s.biUnion t := by
        rw [Finset.mul_subset_iff]
        intro a ha b hb
        rcases Finset.mem_insert.mp hb with rfl | hbX
        · exact Finset.mem_union_left _ (by simpa using ha)
        · by_cases habS : a * b ∈ S
          · exact Finset.mem_union_left _ habS
          · obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.mp hbX
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hxs, ?_⟩)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, habS⟩
      have hcard_le : (S * B).card ≤ S.card + (s.biUnion t).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le S (s.biUnion t))
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  let g : {x : G // x ∉ S⁻¹} → {y : G // y ∉ S} :=
    fun x => ⟨f x, (Finset.mem_sdiff.mp (hf_mem x)).2⟩
  have hg_inj : Function.Injective g := by
    intro x₁ x₂ h
    exact hf_inj (congrArg Subtype.val h)
  have hcard_eq : Fintype.card {x : G // x ∉ S⁻¹} = Fintype.card {y : G // y ∉ S} := by
    rw [Fintype.card_subtype_compl (fun x : G => x ∈ S⁻¹),
      Fintype.card_subtype_compl (fun y : G => y ∈ S),
      Fintype.card_coe, Fintype.card_coe, Finset.card_inv]
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq⟩
  refine ⟨Equiv.ofBijective g hg_bij, fun x => ?_⟩
  have hmem_img : f x ∈ S.image (· * x.1) := (Finset.mem_sdiff.mp (hf_mem x)).1
  obtain ⟨a, haS, haeq⟩ := Finset.mem_image.mp hmem_img
  have hcalc : (Equiv.ofBijective g hg_bij x).1 * x.1⁻¹ = a := by
    change f x * x.1⁻¹ = a
    rw [← haeq]
    group
  rw [hcalc]
  exact haS

/-- **Uniform Hall-Flow Certificate for ALL Finite Cayley Digraphs
(`cayley_hallFlowCert_uniform`):**
For every finite group `G`, every `S : Finset G` with `1 ∈ S`, and every `w ≥ 0`,
`cayleyRel G S h1S` admits a uniform Hall-flow certificate with `p = (1 / |G|) • 1`. -/
theorem cayley_hallFlowCert_uniform {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) (w : G → ℝ) (hw : ∀ g : G, 0 ≤ w g) :
    Nonempty (HallFlowCert (cayleyRel G S h1S) w (fun _ => (1 : ℝ) / (Fintype.card G : ℝ))) := by
  classical
  obtain ⟨φ, hφ⟩ := cayley_exists_shift_bijection S h1S
  let n : ℝ := (Fintype.card G : ℝ)
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let f : (G × G) → (G × G) → ℝ := fun ik e =>
    if e.2 = ik.2 ∧ ∃ hx : e.1⁻¹ * e.2 ∉ S⁻¹, ik.1⁻¹ * ik.2 = (φ ⟨e.1⁻¹ * e.2, hx⟩).1 then
      w ik.2 / n
    else 0
  have hf_nonneg : ∀ ik e, 0 ≤ f ik e := by
    intro ik e
    simp only [f]
    split_ifs
    · exact div_nonneg (hw ik.2) hn_nonneg
    · exact le_rfl
  refine ⟨⟨f, hf_nonneg, ?_, ?_⟩⟩
  · -- Supply bound at `(i, k)` with `¬ (cayleyRel G S h1S).rel i k` (i.e., `i⁻¹ * k ∉ S`).
    intro i k hnik
    have hy : i⁻¹ * k ∉ S := hnik
    let x₀ : {x : G // x ∉ S⁻¹} := φ.symm ⟨i⁻¹ * k, hy⟩
    let a₀ : G := k * x₀.1⁻¹
    have hle :
        ∑ e ∈ univGamma (cayleyRel G S h1S).rel i k, f (i, k) e ≤
          ∑ e ∈ ({(a₀, k)} : Finset (G × G)), f (i, k) e := by
      refine sum_le_sum_of_support_subset (fun e => hf_nonneg (i, k) e) (fun ⟨a, b⟩ _ hne => ?_)
      simp only [f] at hne
      split_ifs at hne with hcond
      · rcases hcond with ⟨rfl, hx, heq⟩
        have hsub_eq : (⟨i⁻¹ * b, hy⟩ : {y : G // y ∉ S}) = φ ⟨a⁻¹ * b, hx⟩ :=
          Subtype.ext heq
        have hx_eq : (⟨a⁻¹ * b, hx⟩ : {x : G // x ∉ S⁻¹}) = x₀ := by
          simp only [x₀, hsub_eq, Equiv.symm_apply_apply]
        have ha_eq : a = a₀ := by
          have hv : a⁻¹ * b = x₀.1 := congrArg Subtype.val hx_eq
          calc
            a = b * (a⁻¹ * b)⁻¹ := by group
            _ = b * x₀.1⁻¹ := by rw [hv]
        exact Finset.mem_singleton.mpr (Prod.ext ha_eq rfl)
      · exact False.elim (hne rfl)
    refine le_trans hle ?_
    simp only [Finset.sum_singleton, f]
    split_ifs
    · have : (1 : ℝ) / n * w k = w k / n := by ring
      linarith
    · exact mul_nonneg (div_nonneg zero_le_one hn_nonneg) (hw k)
  · -- Demand satisfaction at `(a, b)` with `a ≠ b` and `¬ (cayleyRel G S h1S).rel b a`.
    intro a b hab hnba
    have hx : a⁻¹ * b ∉ S⁻¹ := by
      intro hmem
      obtain ⟨s, hs, hs_inv⟩ := Finset.mem_inv.mp hmem
      have hba : b⁻¹ * a = s := by
        calc
          b⁻¹ * a = (a⁻¹ * b)⁻¹ := by group
          _ = s⁻¹⁻¹ := by rw [← hs_inv]
          _ = s := inv_inv s
      exact hnba (show b⁻¹ * a ∈ S by rw [hba]; exact hs)
    let y : {y : G // y ∉ S} := φ ⟨a⁻¹ * b, hx⟩
    let i₀ : G := b * y.1⁻¹
    have hi₀_non : ¬ (cayleyRel G S h1S).rel i₀ b := by
      change i₀⁻¹ * b ∉ S
      have : i₀⁻¹ * b = y.1 := by simp only [i₀]; group
      rw [this]
      exact y.2
    have hgam : (a, b) ∈ univGamma (cayleyRel G S h1S).rel i₀ b := by
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨hab, hnba, Or.inl ⟨?_, trivial⟩⟩
      change i₀⁻¹ * a ∈ S
      have : i₀⁻¹ * a = y.1 * (a⁻¹ * b)⁻¹ := by simp only [i₀]; group
      rw [this]
      exact hφ ⟨a⁻¹ * b, hx⟩
    have hmem :
        (i₀, b) ∈ (nonArcs (cayleyRel G S h1S).rel).filter
          (fun ik => (a, b) ∈ univGamma (cayleyRel G S h1S).rel ik.1 ik.2) := by
      simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hi₀_non, hgam⟩
    have hval : f (i₀, b) (a, b) = (1 : ℝ) / n * w b := by
      have hcond : b = b ∧ ∃ hx' : a⁻¹ * b ∉ S⁻¹, i₀⁻¹ * b = (φ ⟨a⁻¹ * b, hx'⟩).1 :=
        ⟨rfl, hx, by simp only [i₀, y]; group⟩
      simp only [f, ite_eq_left hcond]
      ring
    rw [← hval]
    exact Finset.single_le_sum (fun ik _ => hf_nonneg ik (a, b)) hmem

/-- **Cayley Uniform Row Sum Bound (`cayley_sum_univCFZRow_le_zero`):**
For every finite group `G`, every `1 ∈ S`, every `w ≥ 0`, and every `z ≥ 0`,
`∑ i : G, univCFZRow (cayleyRel G S h1S).rel w z i ≤ 0`. -/
theorem cayley_sum_univCFZRow_le_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) (w : G → ℝ) (hw : ∀ g : G, 0 ≤ w g)
    {z : G × G → ℝ} (hz : ∀ e : G × G, 0 ≤ z e) :
    ∑ i : G, univCFZRow (cayleyRel G S h1S).rel w z i ≤ 0 := by
  obtain ⟨cert⟩ := cayley_hallFlowCert_uniform S h1S w hw
  have hsum := hallFlowCert_implies_weighted_sum_le_zero (cayleyRel G S h1S) w
    (fun _ => (1 : ℝ) / (Fintype.card G : ℝ)) cert hz
  rw [← Finset.mul_sum] at hsum
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  have hinv_pos : (0 : ℝ) < (1 : ℝ) / (Fintype.card G : ℝ) := div_pos zero_lt_one hn_pos
  exact nonpos_of_mul_nonpos_right hsum hinv_pos

/-- **All Finite Cayley Digraphs Satisfy `UniversalCoupledCFZ` (`cayley_universalCoupledCFZ`):**
Unconditional closure for every finite group `G`, every `1 ∈ S`, and every `w ≥ 0`. -/
theorem cayley_universalCoupledCFZ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h1S : (1 : G) ∈ S) (w : G → ℝ) (hw : ∀ g : G, 0 ≤ w g) :
    UniversalCoupledCFZ (cayleyRel G S h1S).rel w := by
  obtain ⟨cert⟩ := cayley_hallFlowCert_uniform S h1S w hw
  have hn_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : G)⟩
  refine hallFlowCert_implies_universalCoupledCFZ (cayleyRel G S h1S) w
    (fun _ => (1 : ℝ) / (Fintype.card G : ℝ)) (fun _ => by positivity) ?_ cert
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_one_div_cancel hn_pos.ne']
  exact zero_lt_one

/-- **Theorem 4B Fiber Scaling (`vertexTransitive_fiber_univCFZRow_eq`):**
For any finite group `G` acting transitively by automorphisms on a finite reflexive digraph
`(V, A)` with basepoint `v₀ : V`, lifting `(A, w, z)` along `g ↦ g • v₀` to the Cayley digraph
`cayleyRel G S` (`S = {g | A.rel v₀ (g • v₀)}`) scales every row payoff by `|Stab(v₀)|`. -/
theorem vertexTransitive_fiber_univCFZRow_eq
    {G V : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    (v₀ : V) (w : V → ℝ) (z : V × V → ℝ) (g : G) :
    let S : Finset G := open Classical in Finset.univ.filter (fun h : G => A.rel v₀ (h • v₀))
    have h1S : (1 : G) ∈ S := by
      classical
      simp [S, A.refl v₀]
    let Stab : Finset G := Finset.univ.filter (fun h : G => h • v₀ = v₀)
    univCFZRow (cayleyRel G S h1S).rel (fun h => w (h • v₀))
        (fun e => z (e.1 • v₀, e.2 • v₀)) g =
      (Stab.card : ℝ) * univCFZRow A.rel w z (g • v₀) := by
  classical
  intro S h1S Stab
  have hrel_cay : ∀ g₁ g₂ : G, (cayleyRel G S h1S).rel g₁ g₂ ↔ A.rel (g₁ • v₀) (g₂ • v₀) := by
    intro g₁ g₂
    simp only [cayleyRel, S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hinv g₁ v₀ ((g₁⁻¹ * g₂) • v₀), ← mul_smul, mul_inv_cancel_left]
  have hfib_card : ∀ j : V, (Finset.univ.filter (fun h : G => h • v₀ = j)).card = Stab.card := by
    intro j
    obtain ⟨g_j, hgj⟩ := MulAction.exists_smul_eq G v₀ j
    have himg : Finset.univ.filter (fun h : G => h • v₀ = j) = Stab.image (g_j * ·) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Stab]
      constructor
      · intro hh
        refine ⟨g_j⁻¹ * h, ?_, mul_inv_cancel_left g_j h⟩
        rw [mul_smul, hh, ← hgj, inv_smul_smul]
      · rintro ⟨s, hs, rfl⟩
        rw [mul_smul, hs, hgj]
    rw [himg, Finset.card_image_of_injective _ (mul_right_injective g_j)]
  have hsum_fib : ∀ (F : V → ℝ), ∑ h : G, F (h • v₀) = (Stab.card : ℝ) * ∑ j : V, F j := by
    intro F
    calc
      ∑ h : G, F (h • v₀)
          = ∑ j : V, ∑ h ∈ Finset.univ.filter (fun h : G => h • v₀ = j), F (h • v₀) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = ∑ j : V, (Stab.card : ℝ) * F j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hconst :
            ∑ h ∈ Finset.univ.filter (fun h : G => h • v₀ = j), F (h • v₀) =
              ∑ _h ∈ Finset.univ.filter (fun h : G => h • v₀ = j), F j :=
          Finset.sum_congr rfl (fun h hh => by rw [(Finset.mem_filter.mp hh).2])
        rw [hconst, Finset.sum_const, hfib_card j, nsmul_eq_mul]
      _ = (Stab.card : ℝ) * ∑ j : V, F j := (Finset.mul_sum _ _ _).symm
  -- Step 1: First sum over `compatEdges`.
  have hfirst :
      ∑ h ∈ compatEdges (cayleyRel G S h1S).rel g, w (h • v₀) * z (g • v₀, h • v₀) =
        (Stab.card : ℝ) * ∑ j ∈ compatEdges A.rel (g • v₀), w j * z (g • v₀, j) := by
    calc
      ∑ h ∈ compatEdges (cayleyRel G S h1S).rel g, w (h • v₀) * z (g • v₀, h • v₀)
          = ∑ h : G, if h • v₀ ≠ g • v₀ ∧ ¬ A.rel (h • v₀) (g • v₀) then
              w (h • v₀) * z (g • v₀, h • v₀) else 0 := by
        rw [compatEdges, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun h _ => ?_)
        have hiff : (h ≠ g ∧ ¬ (cayleyRel G S h1S).rel h g) ↔
            (h • v₀ ≠ g • v₀ ∧ ¬ A.rel (h • v₀) (g • v₀)) := by
          rw [hrel_cay h g]
          constructor
          · rintro ⟨_, hn⟩
            exact ⟨fun heq => hn (heq ▸ A.refl _), hn⟩
          · rintro ⟨hne, hn⟩
            exact ⟨fun heq => hne (heq ▸ rfl), hn⟩
        simp [hiff]
      _ = (Stab.card : ℝ) * ∑ j : V, if j ≠ g • v₀ ∧ ¬ A.rel j (g • v₀) then
            w j * z (g • v₀, j) else 0 :=
        hsum_fib (fun j => if j ≠ g • v₀ ∧ ¬ A.rel j (g • v₀) then w j * z (g • v₀, j) else 0)
      _ = (Stab.card : ℝ) * ∑ j ∈ compatEdges A.rel (g • v₀), w j * z (g • v₀, j) := by
        rw [compatEdges, Finset.sum_filter]
  -- Step 2: Surjectivity of projection on `univGamma`.
  have hgam_img :
      ∀ g' : G,
        (univGamma (cayleyRel G S h1S).rel g g').image (fun e => (e.1 • v₀, e.2 • v₀)) =
          univGamma A.rel (g • v₀) (g' • v₀) := by
    intro g'
    ext ⟨a, b⟩
    simp only [Finset.mem_image, univGamma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨g₁, g₂⟩, ⟨_, hna, hcases⟩, hproj⟩
      simp only [Prod.mk.injEq] at hproj
      rcases hproj with ⟨rfl, rfl⟩
      have hna' : ¬ A.rel (g₂ • v₀) (g₁ • v₀) := (hrel_cay g₂ g₁).not.mp hna
      refine ⟨fun heq => hna' (heq ▸ A.refl _), hna', ?_⟩
      rcases hcases with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
      · exact Or.inl ⟨(hrel_cay g g₁).mp h1, rfl⟩
      · exact Or.inr ⟨rfl, (hrel_cay g₂ g').mp h2⟩
    · rintro ⟨hab, hnba, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
      · obtain ⟨g₁, rfl⟩ := MulAction.exists_smul_eq G v₀ a
        refine ⟨(g₁, g'), ⟨fun heq => hab (by dsimp only at heq; rw [heq]),
          (hrel_cay g' g₁).not.mpr hnba, Or.inl ⟨(hrel_cay g g₁).mpr h1, rfl⟩⟩, rfl⟩
      · obtain ⟨g₂, rfl⟩ := MulAction.exists_smul_eq G v₀ b
        refine ⟨(g, g₂), ⟨fun heq => hab (by dsimp only at heq; rw [heq]),
          (hrel_cay g₂ g).not.mpr hnba, Or.inr ⟨rfl, (hrel_cay g₂ g').mpr h2⟩⟩, rfl⟩
  -- Step 3: Second sum over non-arcs.
  have hsecond :
      ∑ g' ∈ Finset.univ.filter (fun g' => ¬ (cayleyRel G S h1S).rel g g'),
          w (g' • v₀) *
            (if h : (univGamma (cayleyRel G S h1S).rel g g').Nonempty then
              (univGamma (cayleyRel G S h1S).rel g g').sup' h
                (fun e => z (e.1 • v₀, e.2 • v₀)) else 0) =
        (Stab.card : ℝ) *
          ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel (g • v₀) k),
            w k * (if h : (univGamma A.rel (g • v₀) k).Nonempty then
              (univGamma A.rel (g • v₀) k).sup' h z else 0) := by
    have hsup_eq :
        ∀ g' : G,
          (if h : (univGamma (cayleyRel G S h1S).rel g g').Nonempty then
            (univGamma (cayleyRel G S h1S).rel g g').sup' h
              (fun e => z (e.1 • v₀, e.2 • v₀)) else 0) =
          (if h : (univGamma A.rel (g • v₀) (g' • v₀)).Nonempty then
            (univGamma A.rel (g • v₀) (g' • v₀)).sup' h z else 0) := by
      intro g'
      have hne_iff :
          (univGamma (cayleyRel G S h1S).rel g g').Nonempty ↔
            (univGamma A.rel (g • v₀) (g' • v₀)).Nonempty := by
        rw [← hgam_img g', Finset.image_nonempty]
      by_cases hne : (univGamma (cayleyRel G S h1S).rel g g').Nonempty
      · have hne' : (univGamma A.rel (g • v₀) (g' • v₀)).Nonempty := hne_iff.mp hne
        rw [dite_eq_left hne, dite_eq_left hne']
        have himg_sup :
            ((univGamma (cayleyRel G S h1S).rel g g').image
              (fun e => (e.1 • v₀, e.2 • v₀))).sup' (hne.image _) z =
              (univGamma (cayleyRel G S h1S).rel g g').sup' hne
                (fun e => z (e.1 • v₀, e.2 • v₀)) := by
          rw [Finset.sup'_image]
          rfl
        rw [← himg_sup]
        congr 1
        exact hgam_img g'
      · have hne' : ¬ (univGamma A.rel (g • v₀) (g' • v₀)).Nonempty := mt hne_iff.mpr hne
        rw [dite_eq_right hne, dite_eq_right hne']
    calc
      ∑ g' ∈ Finset.univ.filter (fun g' => ¬ (cayleyRel G S h1S).rel g g'),
          w (g' • v₀) *
            (if h : (univGamma (cayleyRel G S h1S).rel g g').Nonempty then
              (univGamma (cayleyRel G S h1S).rel g g').sup' h
                (fun e => z (e.1 • v₀, e.2 • v₀)) else 0)
          = ∑ g' : G, if ¬ A.rel (g • v₀) (g' • v₀) then
              w (g' • v₀) *
                (if h : (univGamma A.rel (g • v₀) (g' • v₀)).Nonempty then
                  (univGamma A.rel (g • v₀) (g' • v₀)).sup' h z else 0) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun g' _ => ?_)
        rw [hrel_cay g g', hsup_eq g']
      _ = (Stab.card : ℝ) * ∑ k : V, if ¬ A.rel (g • v₀) k then
            w k * (if h : (univGamma A.rel (g • v₀) k).Nonempty then
              (univGamma A.rel (g • v₀) k).sup' h z else 0) else 0 :=
        hsum_fib (fun k => if ¬ A.rel (g • v₀) k then
          w k * (if h : (univGamma A.rel (g • v₀) k).Nonempty then
            (univGamma A.rel (g • v₀) k).sup' h z else 0) else 0)
      _ = (Stab.card : ℝ) *
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel (g • v₀) k),
              w k * (if h : (univGamma A.rel (g • v₀) k).Nonempty then
                (univGamma A.rel (g • v₀) k).sup' h z else 0) := by
        rw [Finset.sum_filter]
  simp only [univCFZRow]
  rw [hfirst, hsecond]
  ring

/-- **Uniform Row Sum Bound for ALL Finite Vertex-Transitive Reflexive Digraphs
(`vertexTransitive_sum_univCFZRow_le_zero`):**
For every finite group `G` acting transitively by automorphisms on `(V, A)`, every `w ≥ 0`,
and every `z ≥ 0`, `∑ i : V, univCFZRow A.rel w z i ≤ 0`. -/
theorem vertexTransitive_sum_univCFZRow_le_zero
    {G V : Type*} [Group G] [Finite G] [Fintype V] [DecidableEq V] [Nonempty V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v)
    {z : V × V → ℝ} (hz : ∀ e : V × V, 0 ≤ z e) :
    ∑ i : V, univCFZRow A.rel w z i ≤ 0 := by
  let : Fintype G := Fintype.ofFinite G
  classical
  let v₀ : V := Classical.arbitrary V
  let S : Finset G := Finset.univ.filter (fun h : G => A.rel v₀ (h • v₀))
  have h1S : (1 : G) ∈ S := by simp [S, A.refl v₀]
  let Stab : Finset G := Finset.univ.filter (fun h : G => h • v₀ = v₀)
  have hStab_pos : (0 : ℝ) < (Stab.card : ℝ) := by
    have h1 : (1 : G) ∈ Stab := by simp [Stab]
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩
  have hfib_card : ∀ j : V, (Finset.univ.filter (fun h : G => h • v₀ = j)).card = Stab.card := by
    intro j
    obtain ⟨g_j, hgj⟩ := MulAction.exists_smul_eq G v₀ j
    have himg : Finset.univ.filter (fun h : G => h • v₀ = j) = Stab.image (g_j * ·) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Stab]
      constructor
      · intro hh
        refine ⟨g_j⁻¹ * h, ?_, mul_inv_cancel_left g_j h⟩
        rw [mul_smul, hh, ← hgj, inv_smul_smul]
      · rintro ⟨s, hs, rfl⟩
        rw [mul_smul, hs, hgj]
    rw [himg, Finset.card_image_of_injective _ (mul_right_injective g_j)]
  have hcay_le :
      ∑ g : G, univCFZRow (cayleyRel G S h1S).rel (fun h => w (h • v₀))
          (fun e => z (e.1 • v₀, e.2 • v₀)) g ≤ 0 :=
    cayley_sum_univCFZRow_le_zero S h1S (fun h => w (h • v₀)) (fun h => hw (h • v₀))
      (fun e => hz (e.1 • v₀, e.2 • v₀))
  have hscale :
      ∑ g : G, univCFZRow (cayleyRel G S h1S).rel (fun h => w (h • v₀))
          (fun e => z (e.1 • v₀, e.2 • v₀)) g =
        ((Stab.card : ℝ) * (Stab.card : ℝ)) * ∑ i : V, univCFZRow A.rel w z i := by
    calc
      ∑ g : G, univCFZRow (cayleyRel G S h1S).rel (fun h => w (h • v₀))
          (fun e => z (e.1 • v₀, e.2 • v₀)) g
          = ∑ g : G, (Stab.card : ℝ) * univCFZRow A.rel w z (g • v₀) := by
        refine Finset.sum_congr rfl (fun g _ => ?_)
        exact vertexTransitive_fiber_univCFZRow_eq A hinv v₀ w z g
      _ = (Stab.card : ℝ) * ∑ g : G, univCFZRow A.rel w z (g • v₀) := (Finset.mul_sum _ _ _).symm
      _ = (Stab.card : ℝ) *
            ∑ i : V, ∑ g ∈ Finset.univ.filter (fun g : G => g • v₀ = i),
              univCFZRow A.rel w z (g • v₀) := by
        congr 1
        exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      _ = (Stab.card : ℝ) * ∑ i : V, (Stab.card : ℝ) * univCFZRow A.rel w z i := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hconst :
            ∑ g ∈ Finset.univ.filter (fun g : G => g • v₀ = i), univCFZRow A.rel w z (g • v₀) =
              ∑ _g ∈ Finset.univ.filter (fun g : G => g • v₀ = i), univCFZRow A.rel w z i :=
          Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2])
        rw [hconst, Finset.sum_const, hfib_card i, nsmul_eq_mul]
      _ = ((Stab.card : ℝ) * (Stab.card : ℝ)) * ∑ i : V, univCFZRow A.rel w z i := by
        rw [← Finset.mul_sum, mul_assoc]
  rw [hscale] at hcay_le
  exact nonpos_of_mul_nonpos_right hcay_le (mul_pos hStab_pos hStab_pos)

/-- **Theorem 4B (FLAGSHIP — `vertexTransitive_universalCoupledCFZ`):**
Every finite nonempty vertex-transitive reflexive digraph (under a transitive automorphism group
action `MulAction G V`) satisfies `UniversalCoupledCFZ A.rel w` for EVERY `w ≥ 0`. -/
theorem vertexTransitive_universalCoupledCFZ
    {G V : Type*} [Group G] [Finite G] [Fintype V] [DecidableEq V] [Nonempty V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    UniversalCoupledCFZ A.rel w := by
  intro z hz
  have hsum := vertexTransitive_sum_univCFZRow_le_zero A hinv w hw (fun e => (hz e).1)
  by_contra hall
  push Not at hall
  have hpos : 0 < ∑ i : V, univCFZRow A.rel w z i :=
    Finset.sum_pos (fun i _ => hall i) Finset.univ_nonempty
  linarith

/-- Automorphism subgroup of a reflexive relation `A` inside `Equiv.Perm V`. -/
def autSubgroup {V : Type*} (A : ReflRel V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ u v : V, A.rel (σ u) (σ v) ↔ A.rel u v}
  one_mem' _ _ := Iff.rfl
  mul_mem' hσ hτ u v := (hσ _ _).trans (hτ u v)
  inv_mem' {σ} hσ u v := by
    have := hσ (σ⁻¹ u) (σ⁻¹ v)
    simpa using this.symm

/-- **RelIso Formulation (`vertexTransitive_relIso_universalCoupledCFZ`):**
Every finite nonempty reflexive digraph whose automorphism group `RelIso A.rel A.rel` acts
transitively on `V` satisfies `UniversalCoupledCFZ A.rel w` for every `w ≥ 0`. -/
theorem vertexTransitive_relIso_universalCoupledCFZ
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : ReflRel V) (htrans : ∀ u v : V, ∃ σ : RelIso A.rel A.rel, σ u = v)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    UniversalCoupledCFZ A.rel w := by
  let G := autSubgroup A
  have : MulAction.IsPretransitive G V :=
    ⟨fun u v => by
      obtain ⟨σ, hσ⟩ := htrans u v
      refine ⟨⟨σ.toEquiv, fun x y => σ.map_rel_iff⟩, hσ⟩⟩
  exact vertexTransitive_universalCoupledCFZ (G := G) A (fun g u v => g.2 u v) w hw

/-- **HEADLINE COROLLARY (`vertexTransitive_weighted_SNCq_and_CHq`):**
Unconditional Real-Weighted `SNC_q` and Real-Weighted `CH(q)` for ALL `q ≥ 2` on ALL finite
vertex-transitive reflexive digraphs of directed girth `> q` and ALL nonnegative weights `w ≥ 0`. -/
theorem vertexTransitive_weighted_SNCq_and_CHq
    {G V : Type*} [Group G] [Finite G] [Fintype V] [DecidableEq V] [Nonempty V]
    [MulAction G V] [MulAction.IsPretransitive G V]
    (A : ReflRel V) (hinv : ∀ (g : G) (u v : V), A.rel (g • u) (g • v) ↔ A.rel u v)
    {q : ℕ} (hq : 2 ≤ q) (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ i : V,
      (((q - 1 : ℕ) : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤
          ∑ r : Fin (q - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k) ∧
      ((q : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) ≤ (∑ u : V, w u) - w i) :=
  universalCoupledCFZ_implies_weighted_SNCq_and_CHq A hq hgirth w hw
    (vertexTransitive_universalCoupledCFZ A hinv w hw)

end KempermanAndVertexTransitive

/-! ## Section 4: Theorem 6 (Regular-Tournament Uniform-`p` Threshold: `n ≤ 9` vs. `T11_reg`) -/

section RegularTournamentThreshold

open Classical in
/-- Strict in-neighborhood `{u | u ≠ i ∧ R u i}` of `i` under relation `R`. -/
noncomputable def strictIn {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun u => u ≠ i ∧ R u i)

/-- A `k`-regular tournament: every pair of distinct vertices has a unique directed arc, and
every vertex has exact strict out-degree `k`. -/
def IsRegularTournament {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (k : ℕ) : Prop :=
  IsTournament T ∧ ∀ v : V, (strictOut T.rel v).card = k

private lemma tournament_twice_sum_out_in_subset {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (hT : IsTournament T) (S : Finset V) :
    2 * (∑ x ∈ S, (S ∩ strictOut T.rel x).card) = S.card * (S.card - 1) := by
  classical
  let P : Finset (V × V) := (S ×ˢ S).filter (fun e => e.1 ≠ e.2)
  let P₁ : Finset (V × V) := P.filter (fun e => T.rel e.1 e.2)
  let P₂ : Finset (V × V) := P.filter (fun e => ¬ T.rel e.1 e.2)
  have hP_card : P.card + S.card = S.card * S.card := by
    let D : Finset (V × V) := S.image (fun x => (x, x))
    have hD_card : D.card = S.card :=
      Finset.card_image_of_injective S (fun _ _ h => congrArg Prod.fst h)
    have hdisj : Disjoint P D := by
      rw [Finset.disjoint_left]
      intro e heP heD
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp heD
      exact (Finset.mem_filter.mp heP).2 rfl
    have hunion : P ∪ D = S ×ˢ S := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, P, D, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro (⟨h, _⟩ | ⟨x, hx, heq⟩)
        · exact h
        · simp only [Prod.mk.injEq] at heq
          exact ⟨heq.1 ▸ hx, heq.2 ▸ hx⟩
      · rintro ⟨ha, hb⟩
        by_cases hab : a = b
        · exact Or.inr ⟨a, ha, Prod.ext rfl hab⟩
        · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, hD_card] at h
    omega
  have hP_eq : P.card = S.card * (S.card - 1) := by
    cases hS : S.card with
    | zero =>
      rw [hS] at hP_card
      omega
    | succ m =>
      rw [hS] at hP_card
      have : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
      simp only [Nat.add_sub_cancel]
      omega
  have hP12 : P₁.card + P₂.card = P.card := by
    have hd : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : P₁ ∪ P₂ = P := by
      ext e
      simp only [Finset.mem_union, P₁, P₂, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hswap : P₁.image Prod.swap = P₂ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, P₁, P₂, P, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨⟨hx, hy⟩, hxy⟩, hTxy⟩, hsw⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      exact ⟨⟨⟨hy, hx⟩, Ne.symm hxy⟩, fun h => (hT x y hxy).mp hTxy h⟩
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hnTab⟩
      refine ⟨(b, a), ⟨⟨⟨hb, ha⟩, Ne.symm hab⟩, ?_⟩, rfl⟩
      exact (hT b a (Ne.symm hab)).mpr hnTab
  have hP2_eq : P₂.card = P₁.card := by
    rw [← hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hP1_sum : P₁.card = ∑ x ∈ S, (S ∩ strictOut T.rel x).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := P₁) (t := S)
      (fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1)
    rw [hfib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have himg : P₁.filter (fun e => e.1 = x) = (S ∩ strictOut T.rel x).image (fun y => (x, y)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, P₁, P, Finset.mem_product, Finset.mem_image, Finset.mem_inter,
        strictOut, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨⟨_, hb⟩, hab⟩, hTab⟩, rfl⟩
        exact ⟨b, ⟨hb, Ne.symm hab, hTab⟩, rfl⟩
      · rintro ⟨y, ⟨hyS, hyx, hTxy⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨hx, hyS⟩, Ne.symm hyx⟩, hTxy⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  omega

private lemma tournament_twice_sum_in_subset {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (hT : IsTournament T) (S : Finset V) :
    2 * (∑ z ∈ S, (S ∩ strictIn T.rel z).card) = S.card * (S.card - 1) := by
  have hT' : IsTournament T.transpose := fun u v huv => by
    simp only [ReflRel.transpose]
    exact hT v u (Ne.symm huv)
  have h := tournament_twice_sum_out_in_subset T.transpose hT' S
  have hsum_eq :
      ∑ z ∈ S, (S ∩ strictIn T.rel z).card =
        ∑ z ∈ S, (S ∩ strictOut T.transpose.rel z).card :=
    Finset.sum_congr rfl (fun _ _ => rfl)
  rw [hsum_eq]
  exact h

private lemma regularTournament_card_and_inDeg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) :
    Fintype.card V = 2 * k + 1 ∧ ∀ v : V, (strictIn T.rel v).card = k := by
  classical
  have hsum := tournament_twice_sum_out_in_subset T hreg.1 Finset.univ
  have hsimp : ∑ x : V, (Finset.univ ∩ strictOut T.rel x).card = Fintype.card V * k := by
    simp only [Finset.univ_inter, hreg.2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsimp, Finset.card_univ] at hsum
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  have hcard_eq : Fintype.card V = 2 * k + 1 := by
    have hmul : Fintype.card V * (2 * k) = Fintype.card V * (Fintype.card V - 1) := by linarith
    have hcancel : 2 * k = Fintype.card V - 1 := Nat.eq_of_mul_eq_mul_left hcard_pos hmul
    omega
  refine ⟨hcard_eq, fun v => ?_⟩
  have hdisj : Disjoint (strictOut T.rel v) (strictIn T.rel v) := by
    rw [Finset.disjoint_left]
    intro u hout hin
    simp only [strictOut, strictIn, Finset.mem_filter, Finset.mem_univ, true_and] at hout hin
    exact (hreg.1 v u (Ne.symm hout.1)).mp hout.2 hin.2
  have hunion : strictOut T.rel v ∪ strictIn T.rel v = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_union, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
    · intro hne
      by_cases h : T.rel v u
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr ⟨hne, (hreg.1 u v hne).mpr h⟩
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hreg.2 v] at hcard_u
  omega

/-- **Theorem 6A Two Arc-Counting Bounds (`regularTournament_hall_two_bounds`):**
In any `k`-regular tournament `T`, for any vertex `b : V` and subset `X ⊆ strictIn T.rel b` of
size `m = X.card`, letting `Y = (strictOut T.rel b).filter (fun y => ∃ x ∈ X, T.rel y x)` of
size `r = Y.card`:
1. If `1 ≤ m`, then `m + 1 ≤ 2 * r`;
2. If `r < k`, then `2 * m + 1 ≤ k + r`. -/
theorem regularTournament_hall_two_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k) (b : V)
    (X : Finset V) (hX : X ⊆ strictIn T.rel b) :
    let Y : Finset V :=
      open Classical in (strictOut T.rel b).filter (fun y => ∃ x ∈ X, T.rel y x)
    (1 ≤ X.card → X.card + 1 ≤ 2 * Y.card) ∧
    (Y.card < k → 2 * X.card + 1 ≤ k + Y.card) := by
  classical
  intro Y
  have ⟨_, hinDeg⟩ := regularTournament_card_and_inDeg hreg
  let Z : Finset V := strictOut T.rel b \ Y
  have hY_sub : Y ⊆ strictOut T.rel b := Finset.filter_subset _ _
  have hY_le_k : Y.card ≤ k := by
    rw [← hreg.2 b]
    exact Finset.card_le_card hY_sub
  have hZ_card : Z.card = k - Y.card := by
    rw [Finset.card_sdiff_of_subset hY_sub, hreg.2 b]
  have hX_beats_Z : ∀ x ∈ X, ∀ z ∈ Z, z ≠ x ∧ T.rel x z := by
    intro x hx z hz
    have hxb := (Finset.mem_filter.mp (hX hx)).2
    have hz_out := (Finset.mem_sdiff.mp hz).1
    have hz_notY := (Finset.mem_sdiff.mp hz).2
    have hzb := (Finset.mem_filter.mp hz_out).2
    have hzx : z ≠ x := by
      rintro rfl
      exact (hreg.1 b z (Ne.symm hzb.1)).mp hzb.2 hxb.2
    have hnTzx : ¬ T.rel z x := fun h =>
      hz_notY (Finset.mem_filter.mpr ⟨hz_out, ⟨x, hx, h⟩⟩)
    exact ⟨hzx, (hreg.1 x z (Ne.symm hzx)).mpr hnTzx⟩
  have hdisj_XZ : Disjoint X Z := by
    rw [Finset.disjoint_left]
    intro x hx hz
    exact (hX_beats_Z x hx x hz).1 rfl
  have hb_not_X : b ∉ X := fun hb => (Finset.mem_filter.mp (hX hb)).2.1 rfl
  have hb_not_Z : b ∉ Z := fun hb =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2.1 rfl
  constructor
  · -- Bound 1: count out-degrees of `x ∈ X`.
    intro hm
    have hdeg_x : ∀ x ∈ X, (X ∩ strictOut T.rel x).card + 1 + Z.card ≤ k := by
      intro x hx
      have hxb := (Finset.mem_filter.mp (hX hx)).2
      have hsub1 : (X ∩ strictOut T.rel x) ∪ ({b} ∪ Z) ⊆ strictOut T.rel x := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · exact (Finset.mem_inter.mp hu1).2
        · rcases Finset.mem_union.mp hu2 with hub | huZ
          · rw [Finset.mem_singleton.mp hub]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, Ne.symm hxb.1, hxb.2⟩
          · obtain ⟨hux, hTxu⟩ := hX_beats_Z x hx u huZ
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux, hTxu⟩
      have hd1 : Disjoint ({b} : Finset V) Z := Finset.disjoint_singleton_left.mpr hb_not_Z
      have hd2 : Disjoint (X ∩ strictOut T.rel x) ({b} ∪ Z) := by
        rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_singleton_right.mpr (fun h => hb_not_X (Finset.mem_inter.mp h).1),
          Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj_XZ⟩
      have hcard := Finset.card_le_card hsub1
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, hreg.2 x] at hcard
      omega
    have hsum := Finset.sum_le_sum hdeg_x
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hint := tournament_twice_sum_out_in_subset T hreg.1 X
    have h2 : X.card * (X.card - 1) + 2 * (X.card * 1) + 2 * (X.card * (k - Y.card)) ≤
        2 * (X.card * k) := by
      rw [← hZ_card]
      omega
    have hkr : X.card * (k - Y.card) + X.card * Y.card = X.card * k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hY_le_k]
    have hmul : X.card * (X.card + 1) ≤ X.card * (2 * Y.card) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : X.card ≠ 0)
      rw [ht] at h2 hkr ⊢
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h2 hkr ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  · -- Bound 2: count in-degrees of `z ∈ Z`.
    intro hrk
    have hZ_pos : 1 ≤ Z.card := by omega
    have hdeg_z : ∀ z ∈ Z, (Z ∩ strictIn T.rel z).card + 1 + X.card ≤ k := by
      intro z hz
      have hzb := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
      have hsub1 : (Z ∩ strictIn T.rel z) ∪ ({b} ∪ X) ⊆ strictIn T.rel z := by
        intro u hu
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · exact (Finset.mem_inter.mp hu1).2
        · rcases Finset.mem_union.mp hu2 with hub | huX
          · rw [Finset.mem_singleton.mp hub]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, Ne.symm hzb.1, hzb.2⟩
          · obtain ⟨hzu, hTuz⟩ := hX_beats_Z u huX z hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, Ne.symm hzu, hTuz⟩
      have hd1 : Disjoint ({b} : Finset V) X := Finset.disjoint_singleton_left.mpr hb_not_X
      have hd2 : Disjoint (Z ∩ strictIn T.rel z) ({b} ∪ X) := by
        rw [Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_singleton_right.mpr (fun h => hb_not_Z (Finset.mem_inter.mp h).1),
          Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj_XZ.symm⟩
      have hcard := Finset.card_le_card hsub1
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton, hinDeg z] at hcard
      omega
    have hsum := Finset.sum_le_sum hdeg_z
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hint := tournament_twice_sum_in_subset T hreg.1 Z
    have h2 : Z.card * (Z.card - 1) + 2 * (Z.card * 1) + 2 * (Z.card * X.card) ≤
        2 * (Z.card * k) := by omega
    have hmul : Z.card * (Z.card + 1 + 2 * X.card) ≤ Z.card * (2 * k) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Z.card ≠ 0)
      rw [ht] at h2 ⊢
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h2 ⊢
      nlinarith
    have hlin : Z.card + 1 + 2 * X.card ≤ 2 * k :=
      Nat.le_of_mul_le_mul_left hmul (by omega)
    omega

/-- **Theorem 6A (`regularTournament_uniform_hallFlow_of_card_le_nine`):**
Every regular tournament on `V` with `Fintype.card V ≤ 9` (i.e., `n ∈ {1, 3, 5, 7, 9}`) admits a
uniform Hall-flow certificate with `p = (1 / |V|) • 1` for EVERY `w ≥ 0`. -/
theorem regularTournament_uniform_hallFlow_of_card_le_nine
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k)
    (hcard : Fintype.card V ≤ 9) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    Nonempty (HallFlowCert T w (fun _ => (1 : ℝ) / (Fintype.card V : ℝ))) := by
  classical
  have ⟨hcard_eq, hinDeg⟩ := regularTournament_card_and_inDeg hreg
  have hk_le_4 : k ≤ 4 := by omega
  -- For each `b : V`, build an injection `ψ b : strictIn T.rel b → V` into `strictOut T.rel b`.
  have hmatch : ∀ b : V, ∃ ψ : {a : V // a ∈ strictIn T.rel b} → V,
      Function.Injective ψ ∧ ∀ a, ψ a ∈ strictOut T.rel b ∧ T.rel (ψ a) a.1 := by
    intro b
    let t : {a : V // a ∈ strictIn T.rel b} → Finset V :=
      fun a => (strictOut T.rel b).filter (fun y => T.rel y a.1)
    have hhall : ∀ s : Finset {a : V // a ∈ strictIn T.rel b}, s.card ≤ (s.biUnion t).card := by
      intro s
      let X : Finset V := s.image Subtype.val
      have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hX_sub : X ⊆ strictIn T.rel b := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact a.2
      have hbiUnion_eq :
          s.biUnion t = (strictOut T.rel b).filter (fun y => ∃ x ∈ X, T.rel y x) := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_filter, t, X, Finset.mem_image]
        constructor
        · rintro ⟨a, has, hy, hya⟩
          exact ⟨hy, a.1, ⟨a, has, rfl⟩, hya⟩
        · rintro ⟨hy, x, ⟨a, has, rfl⟩, hya⟩
          exact ⟨a, has, hy, hya⟩
      rw [hbiUnion_eq, ← hX_card]
      obtain ⟨hb1, hb2⟩ := regularTournament_hall_two_bounds hreg b X hX_sub
      set Y := (strictOut T.rel b).filter (fun y => ∃ x ∈ X, T.rel y x)
      by_cases hm0 : X.card = 0
      · omega
      · by_cases hrk : Y.card < k
        · have h1 := hb1 (by omega)
          have h2 := hb2 hrk
          omega
        · have hX_le_k : X.card ≤ k := by
            rw [← hinDeg b]
            exact Finset.card_le_card hX_sub
          omega
    obtain ⟨ψ, hψ_inj, hψ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
    refine ⟨ψ, hψ_inj, fun a => ?_⟩
    have hm := Finset.mem_filter.mp (hψ_mem a)
    exact ⟨hm.1, hm.2⟩
  choose ψ hψ_inj hψ_prop using hmatch
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_nonneg : 0 ≤ n := Nat.cast_nonneg _
  let f : (V × V) → (V × V) → ℝ := fun ik e =>
    if e.2 = ik.2 ∧ ∃ ha : e.1 ∈ strictIn T.rel e.2, ik.1 = ψ e.2 ⟨e.1, ha⟩ then
      w ik.2 / n
    else 0
  have hf_nonneg : ∀ ik e, 0 ≤ f ik e := by
    intro ik e
    simp only [f]
    split_ifs
    · exact div_nonneg (hw ik.2) hn_nonneg
    · exact le_rfl
  refine ⟨⟨f, hf_nonneg, ?_, ?_⟩⟩
  · -- Supply bound at `(i, k)` with `¬ T.rel i k`.
    intro i k _
    by_cases hex : ∃ a : {a : V // a ∈ strictIn T.rel k}, ψ k a = i
    · obtain ⟨a₀, ha₀⟩ := hex
      have hle :
          ∑ e ∈ univGamma T.rel i k, f (i, k) e ≤
            ∑ e ∈ ({(a₀.1, k)} : Finset (V × V)), f (i, k) e := by
        refine sum_le_sum_of_support_subset (fun e => hf_nonneg (i, k) e)
          (fun ⟨a, b⟩ _ hne => ?_)
        simp only [f] at hne
        split_ifs at hne with hcond
        · rcases hcond with ⟨rfl, ha, heq⟩
          have ha_eq : (⟨a, ha⟩ : {x : V // x ∈ strictIn T.rel b}) = a₀ :=
            hψ_inj b (heq.symm.trans ha₀.symm)
          exact Finset.mem_singleton.mpr (Prod.ext (congrArg Subtype.val ha_eq) rfl)
        · exact False.elim (hne rfl)
      refine le_trans hle ?_
      simp only [Finset.sum_singleton, f]
      split_ifs
      · have : (1 : ℝ) / n * w k = w k / n := by ring
        linarith
      · exact mul_nonneg (div_nonneg zero_le_one hn_nonneg) (hw k)
    · have hzero : ∀ e ∈ univGamma T.rel i k, f (i, k) e = 0 := by
        rintro ⟨a, b⟩ _
        simp only [f]
        split_ifs with hcond
        · rcases hcond with ⟨rfl, ha, heq⟩
          exact False.elim (hex ⟨⟨a, ha⟩, heq.symm⟩)
        · rfl
      rw [Finset.sum_eq_zero hzero]
      exact mul_nonneg (div_nonneg zero_le_one hn_nonneg) (hw k)
  · -- Demand satisfaction at `(a, b)` with `a ≠ b` and `¬ T.rel b a`.
    intro a b hab hnba
    have ha_in : a ∈ strictIn T.rel b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, (hreg.1 a b hab).mpr hnba⟩
    let i₀ : V := ψ b ⟨a, ha_in⟩
    have hi₀_out : i₀ ∈ strictOut T.rel b := (hψ_prop b ⟨a, ha_in⟩).1
    have hi₀_a : T.rel i₀ a := (hψ_prop b ⟨a, ha_in⟩).2
    have hi₀_non : ¬ T.rel i₀ b := by
      have hbi := (Finset.mem_filter.mp hi₀_out).2
      exact (hreg.1 b i₀ (Ne.symm hbi.1)).mp hbi.2
    have hgam : (a, b) ∈ univGamma T.rel i₀ b := by
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hab, hnba, Or.inl ⟨hi₀_a, trivial⟩⟩
    have hmem :
        (i₀, b) ∈ (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2) := by
      simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hi₀_non, hgam⟩
    have hval : f (i₀, b) (a, b) = (1 : ℝ) / n * w b := by
      have hcond : b = b ∧ ∃ ha : a ∈ strictIn T.rel b, i₀ = ψ b ⟨a, ha⟩ := ⟨rfl, ha_in, rfl⟩
      simp only [f, ite_eq_left hcond]
      ring
    rw [← hval]
    exact Finset.single_le_sum (fun ik _ => hf_nonneg ik (a, b)) hmem

/-- Corollary: Every regular tournament of order `≤ 9` satisfies `UniversalCoupledCFZ` for all
`w ≥ 0`. -/
theorem regularTournament_universalCoupledCFZ_of_card_le_nine
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hreg : IsRegularTournament T k)
    (hcard : Fintype.card V ≤ 9) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    UniversalCoupledCFZ T.rel w := by
  obtain ⟨cert⟩ := regularTournament_uniform_hallFlow_of_card_le_nine hreg hcard w hw
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  refine hallFlowCert_implies_universalCoupledCFZ T w
    (fun _ => (1 : ℝ) / (Fintype.card V : ℝ)) (fun _ => by positivity) ?_ cert
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_one_div_cancel hn_pos.ne']
  exact zero_lt_one

/-! ### Explicit Sharp `n = 11` Counterexample `T11_reg` Refuting Uniform `p = 1/11` -/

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

/-- Weight vector `w = ![7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]` refuting uniform `p = 1/11` on
`t11Reg`. -/
def t11Weight : Fin 11 → ℝ := ![7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Compatible binary relation `B = Δ ∪ {(1, 0), (2, 0), (3, 0)}` on `t11Reg`. -/
def t11WitB (a b : Fin 11) : Prop :=
  a = b ∨ ((a = 1 ∨ a = 2 ∨ a = 3) ∧ b = 0)

/-- Binary fractional witness `z_B` supported on `{(1, 0), (2, 0), (3, 0)}`. -/
def t11WitZ (e : Fin 11 × Fin 11) : ℝ :=
  if (e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 3) ∧ e.2 = 0 then 1 else 0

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

/-- `t11Reg` is a 5-regular tournament on `Fin 11`. -/
theorem t11Reg_isRegularTournament : IsRegularTournament t11Reg 5 := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    change t11RegAdj u v = true ↔ ¬ t11RegAdj v u = true
    revert u v huv
    decide
  · intro v
    have hset : strictOut t11Reg.rel v =
        Finset.univ.filter (fun j : Fin 11 => j ≠ v ∧ t11RegAdj v j = true) := by
      ext j
      simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hset]
    clear hset
    revert v
    decide

/-- `t11WitB` is compatible with `t11Reg`. -/
theorem t11WitB_isCompat : IsCompat t11Reg.rel t11WitB := by
  refine ⟨fun v => Or.inl rfl, ?_⟩
  intro u v huv hBvu
  change t11RegAdj u v = true at huv
  simp only [t11WitB] at hBvu
  revert u v huv hBvu
  decide

private lemma t11_gamma_hit_iff (i k : Fin 11) :
    (∃ e ∈ univGamma t11Reg.rel i k, (e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 3) ∧ e.2 = 0) ↔
      (((t11RegAdj i 1 || t11RegAdj i 2 || t11RegAdj i 3) && (k == 0)) ||
        ((i == 1 || i == 2 || i == 3) && t11RegAdj 0 k)) = true := by
  have hL :
      (∃ e ∈ univGamma t11Reg.rel i k, (e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 3) ∧ e.2 = 0) ↔
        ∃ a : Fin 11, (a = 1 ∨ a = 2 ∨ a = 3) ∧
          a ≠ 0 ∧ t11RegAdj 0 a ≠ true ∧
          ((t11RegAdj i a = true ∧ (0 : Fin 11) = k) ∨ (a = i ∧ t11RegAdj 0 k = true)) := by
    constructor
    · rintro ⟨⟨a, b⟩, he, hP⟩
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
      rcases hP with ⟨ha, rfl⟩
      exact ⟨a, ha, he.1, he.2.1, he.2.2⟩
    · rintro ⟨a, ha, ha0, hn0a, hcases⟩
      refine ⟨(a, 0), ?_, ⟨ha, rfl⟩⟩
      simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨ha0, hn0a, hcases⟩
  rw [hL]
  clear hL
  revert i k
  decide

/-- **Theorem 6B (`t11_reg_uniform_p_fails`):**
The explicit 5-regular 11-vertex tournament `t11Reg` with `w = ![7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]`
and binary compatible witness `t11WitZ` satisfies:
1. `IsRegularTournament t11Reg 5`,
2. `IsCompat t11Reg.rel t11WitB`,
3. `∑ i : Fin 11, univCFZRow t11Reg.rel t11Weight t11WitZ i = 1`,
4. `¬ Nonempty (HallFlowCert t11Reg t11Weight (fun _ => (1 : ℝ) / 11))` (refuting uniform
   `p = 1/11` at exact minimal regular-tournament order `n = 11`). -/
theorem t11_reg_uniform_p_fails :
    IsRegularTournament t11Reg 5 ∧
    IsCompat t11Reg.rel t11WitB ∧
    (∑ i : Fin 11, univCFZRow t11Reg.rel t11Weight t11WitZ i = 1) ∧
    ¬ Nonempty (HallFlowCert t11Reg t11Weight (fun _ => (1 : ℝ) / 11)) := by
  have hrow :
      ∀ i : Fin 11,
        univCFZRow t11Reg.rel t11Weight t11WitZ i =
          (![0, 5, 5, 5, 0, 0, 0, -7, -7, 0, 0] : Fin 11 → ℝ) i := by
    classical
    intro i
    have hcomp :
        ∑ j ∈ compatEdges t11Reg.rel i, t11Weight j * t11WitZ (i, j) =
          ∑ j : Fin 11,
            if j ≠ i ∧ t11RegAdj j i ≠ true then
              t11Weight j * (if (i = 1 ∨ i = 2 ∨ i = 3) ∧ j = 0 then (1 : ℝ) else 0)
            else 0 := by
      rw [compatEdges, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : j ≠ i ∧ t11RegAdj j i ≠ true
      · simp only [t11Reg, h, t11WitZ]
      · simp only [t11Reg, h, ↓reduceIte]
    have hneg :
        ∑ k ∈ Finset.univ.filter (fun k => ¬ t11Reg.rel i k),
            t11Weight k * (if h : (univGamma t11Reg.rel i k).Nonempty then
              (univGamma t11Reg.rel i k).sup' h t11WitZ else 0) =
          ∑ k : Fin 11,
            if t11RegAdj i k ≠ true then
              t11Weight k *
                (if (((t11RegAdj i 1 || t11RegAdj i 2 || t11RegAdj i 3) && (k == 0)) ||
                  ((i == 1 || i == 2 || i == 3) && t11RegAdj 0 k)) = true then (1 : ℝ) else 0)
            else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hsup :
          (if h : (univGamma t11Reg.rel i k).Nonempty then
            (univGamma t11Reg.rel i k).sup' h t11WitZ else 0) =
          (if (((t11RegAdj i 1 || t11RegAdj i 2 || t11RegAdj i 3) && (k == 0)) ||
            ((i == 1 || i == 2 || i == 3) && t11RegAdj 0 k)) = true then (1 : ℝ) else 0) := by
        rw [show t11WitZ = (fun e : Fin 11 × Fin 11 =>
          if (e.1 = 1 ∨ e.1 = 2 ∨ e.1 = 3) ∧ e.2 = 0 then (1 : ℝ) else 0) from rfl]
        rw [sup'_indicator_eq]
        simp only [t11_gamma_hit_iff i k]
      rw [hsup]
      by_cases h : t11RegAdj i k ≠ true
      · simp only [t11Reg, h]
      · simp only [t11Reg, h, ↓reduceIte]
    simp only [univCFZRow]
    rw [hcomp, hneg]
    fin_cases i <;> simp [Fin.sum_univ_succ, t11Weight, t11RegAdj] <;> norm_num
  have hsum : ∑ i : Fin 11, univCFZRow t11Reg.rel t11Weight t11WitZ i = 1 := by
    have heq : ∑ i : Fin 11, univCFZRow t11Reg.rel t11Weight t11WitZ i =
        ∑ i : Fin 11, (![0, 5, 5, 5, 0, 0, 0, -7, -7, 0, 0] : Fin 11 → ℝ) i :=
      Finset.sum_congr rfl (fun i _ => hrow i)
    rw [heq]
    simp [Fin.sum_univ_succ]
    norm_num
  refine ⟨t11Reg_isRegularTournament, t11WitB_isCompat, hsum, ?_⟩
  rintro ⟨cert⟩
  have hle := hallFlowCert_implies_weighted_sum_le_zero t11Reg t11Weight
    (fun _ => (1 : ℝ) / 11) cert (z := t11WitZ)
    (fun e => by dsimp only [t11WitZ]; split_ifs <;> norm_num)
  rw [← Finset.mul_sum, hsum] at hle
  norm_num at hle

end RegularTournamentThreshold

/-! ## Section 5: Atomic Minimal Digon Counterexample `CE5` (`n = 5`, 2 Digons) -/

section AtomicDigonRefutation

/-- Adjacency matrix of `CE5`: directed 5-cycle `0 → 2 → 4 → 3 → 1 → 0` plus 2 digons
`1 ↔ 2` and `2 ↔ 3`. -/
def ce5Adj : Fin 5 → Fin 5 → Bool
  | 0, j => ![true, false, true, false, false] j
  | 1, j => ![true, true, true, false, false] j
  | 2, j => ![false, true, true, true, true] j
  | 3, j => ![false, true, true, true, false] j
  | 4, j => ![false, false, false, true, true] j

/-- The 5-vertex reflexive relation `ce5A` with 2 digons (`1 ↔ 2`, `2 ↔ 3`). -/
def ce5A : ReflRel (Fin 5) where
  rel i j := ce5Adj i j = true
  refl i := by fin_cases i <;> decide

/-- Strictly positive vertex weights `ce5W = ![4, 5, 6, 7, 9]` on `ce5A`. -/
def ce5W : Fin 5 → ℝ := ![4, 5, 6, 7, 9]

/-- Level-1 support `B₂° = {(1,0), (3,0), (3,1), (4,0), (4,1), (4,3)}` where `ce5Z = 1`. -/
def ce5B2 (e : Fin 5 × Fin 5) : Bool :=
  (e.1 == 1 && e.2 == 0) ||
  (e.1 == 3 && (e.2 == 0 || e.2 == 1)) ||
  (e.1 == 4 && (e.2 == 0 || e.2 == 1 || e.2 == 3))

/-- Level-`1/2` support `B₁° \ B₂° = {(0,2), (0,3), (0,4), (1,4), (2,4)}` where `ce5Z = 1/2`. -/
def ce5B1Half (e : Fin 5 × Fin 5) : Bool :=
  (e.1 == 0 && (e.2 == 2 || e.2 == 3 || e.2 == 4)) ||
  (e.1 == 1 && e.2 == 4) ||
  (e.1 == 2 && e.2 == 4)

/-- 2-step nested-chain fractional witness `ce5Z : Fin 5 × Fin 5 → {0, 1/2, 1}` on `ce5A`. -/
noncomputable def ce5Z (e : Fin 5 × Fin 5) : ℝ :=
  if ce5B2 e = true then 1 else if ce5B1Half e = true then 1 / 2 else 0

private lemma sup'_two_level_eq {α : Type*} (s : Finset α) (P₂ P₁ : α → Bool) :
    (if h : s.Nonempty then
      s.sup' h (fun e => if P₂ e = true then (1 : ℝ) else if P₁ e = true then 1 / 2 else 0)
    else 0) =
      if ∃ e ∈ s, P₂ e = true then (1 : ℝ)
      else if ∃ e ∈ s, P₁ e = true then 1 / 2
      else 0 := by
  let g : α → ℝ := fun e => if P₂ e = true then 1 else if P₁ e = true then 1 / 2 else 0
  have hg_le1 : ∀ e, g e ≤ 1 := fun e => by simp only [g]; split_ifs <;> norm_num
  have hg_nn : ∀ e, 0 ≤ g e := fun e => by simp only [g]; split_ifs <;> norm_num
  change (if h : s.Nonempty then s.sup' h g else 0) = _
  by_cases h2 : ∃ e ∈ s, P₂ e = true
  · obtain ⟨e₀, he₀, hP₂⟩ := h2
    have hne : s.Nonempty := ⟨e₀, he₀⟩
    rw [dite_eq_left hne, ite_eq_left ⟨e₀, he₀, hP₂⟩]
    refine le_antisymm (Finset.sup'_le hne _ (fun e _ => hg_le1 e)) ?_
    calc
      (1 : ℝ) = g e₀ := by simp [g, hP₂]
      _ ≤ s.sup' hne g := Finset.le_sup' g he₀
  · rw [ite_eq_right h2]
    by_cases h1 : ∃ e ∈ s, P₁ e = true
    · obtain ⟨e₀, he₀, hP₁⟩ := h1
      have hne : s.Nonempty := ⟨e₀, he₀⟩
      rw [dite_eq_left hne, ite_eq_left ⟨e₀, he₀, hP₁⟩]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ (fun e he => ?_)
        have hn2 : P₂ e ≠ true := fun hp => h2 ⟨e, he, hp⟩
        by_cases h1e : P₁ e = true
        · simp [g, hn2, h1e]
        · dsimp only [g]
          rw [ite_eq_right hn2, ite_eq_right h1e]
          norm_num
      · have hn2 : P₂ e₀ ≠ true := fun hp => h2 ⟨e₀, he₀, hp⟩
        calc
          (1 / 2 : ℝ) = g e₀ := by simp [g, hn2, hP₁]
          _ ≤ s.sup' hne g := Finset.le_sup' g he₀
    · rw [ite_eq_right h1]
      by_cases hne : s.Nonempty
      · rw [dite_eq_left hne]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hne _ (fun e he => ?_)
          have hn2 : P₂ e ≠ true := fun hp => h2 ⟨e, he, hp⟩
          have hn1 : P₁ e ≠ true := fun hp => h1 ⟨e, he, hp⟩
          simp [g, hn2, hn1]
        · obtain ⟨e₀, he₀⟩ := hne
          exact le_trans (hg_nn e₀) (Finset.le_sup' g he₀)
      · rw [dite_eq_right hne]

private def ce5GammaHit (P : Fin 5 × Fin 5 → Bool) (i k : Fin 5) : Bool :=
  decide (∃ a : Fin 5, ∃ b : Fin 5,
    a ≠ b ∧ ce5Adj b a ≠ true ∧
      ((ce5Adj i a = true ∧ b = k) ∨ (a = i ∧ ce5Adj b k = true)) ∧ P (a, b) = true)

private def ce5Hit2 : Fin 5 → Fin 5 → Bool
  | 0, j => ![false, false, false, false, false] j
  | 1, j => ![true, false, true, false, false] j
  | 2, j => ![true, true, false, true, false] j
  | 3, j => ![true, true, true, false, false] j
  | 4, j => ![true, true, true, true, false] j

private def ce5Hit1 : Fin 5 → Fin 5 → Bool
  | 0, j => ![false, true, true, true, true] j
  | 1, j => ![false, false, true, true, true] j
  | 2, j => ![false, false, false, true, true] j
  | 3, j => ![false, false, false, false, true] j
  | 4, j => ![false, false, false, false, false] j

private lemma ce5GammaHit_B2_eq (i k : Fin 5) : ce5GammaHit ce5B2 i k = ce5Hit2 i k := by
  revert i k
  decide

private lemma ce5GammaHit_B1_eq (i k : Fin 5) : ce5GammaHit ce5B1Half i k = ce5Hit1 i k := by
  revert i k
  decide

private lemma ce5_gamma_hit_iff (P : Fin 5 × Fin 5 → Bool) (i k : Fin 5) :
    (∃ e ∈ univGamma ce5A.rel i k, P e = true) ↔ ce5GammaHit P i k = true := by
  simp only [ce5GammaHit, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, hP⟩
    simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
    exact ⟨a, b, he.1, he.2.1, he.2.2, hP⟩
  · rintro ⟨a, b, hab, hnba, hcases, hP⟩
    refine ⟨(a, b), ?_, hP⟩
    simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨hab, hnba, hcases⟩

/-- `ce5Z` takes values in `[0, 1]` and is supported strictly on compatible edges of `ce5A`. -/
theorem ce5Z_mem_Icc_and_compat :
    (∀ e : Fin 5 × Fin 5, 0 ≤ ce5Z e ∧ ce5Z e ≤ 1) ∧
    (∀ e : Fin 5 × Fin 5, ce5Z e ≠ 0 → e.1 ≠ e.2 ∧ ¬ ce5A.rel e.2 e.1) := by
  constructor
  · intro e
    simp only [ce5Z]
    split_ifs <;> norm_num
  · intro e hne
    have hsupp : ce5B2 e = true ∨ ce5B1Half e = true := by
      by_contra h
      push Not at h
      exact hne (by simp [ce5Z, h.1, h.2])
    have hcompat :
        ∀ x : Fin 5 × Fin 5, (ce5B2 x = true ∨ ce5B1Half x = true) →
          x.1 ≠ x.2 ∧ ce5Adj x.2 x.1 ≠ true := by
      decide
    exact hcompat e hsupp

/-- Exact row evaluation on `CE5`: `univCFZRow ce5A.rel ce5W ce5Z i = ![1/2, 1/2, 1/2, 1/2, 1] i`
(so every row payoff is `≥ 1/2 > 0`). -/
theorem ce5_rows_ge_half :
    ∀ i : Fin 5,
      univCFZRow ce5A.rel ce5W ce5Z i = (![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1] : Fin 5 → ℝ) i ∧
      (1 / 2 : ℝ) ≤ univCFZRow ce5A.rel ce5W ce5Z i := by
  classical
  intro i
  have hval :
      univCFZRow ce5A.rel ce5W ce5Z i = (![1 / 2, 1 / 2, 1 / 2, 1 / 2, 1] : Fin 5 → ℝ) i := by
    have hcomp :
        ∑ j ∈ compatEdges ce5A.rel i, ce5W j * ce5Z (i, j) =
          ∑ j : Fin 5, if j ≠ i ∧ ce5Adj j i ≠ true then ce5W j * ce5Z (i, j) else 0 := by
      rw [compatEdges, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : j ≠ i ∧ ce5Adj j i ≠ true
      · simp only [ce5A, h]
      · simp only [ce5A, h, ↓reduceIte]
    have hneg :
        ∑ k ∈ Finset.univ.filter (fun k => ¬ ce5A.rel i k),
            ce5W k * (if h : (univGamma ce5A.rel i k).Nonempty then
              (univGamma ce5A.rel i k).sup' h ce5Z else 0) =
          ∑ k : Fin 5,
            if ce5Adj i k ≠ true then
              ce5W k *
                (if ce5Hit2 i k = true then (1 : ℝ)
                else if ce5Hit1 i k = true then 1 / 2
                else 0)
            else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hsup :
          (if h : (univGamma ce5A.rel i k).Nonempty then
            (univGamma ce5A.rel i k).sup' h ce5Z else 0) =
          (if ce5Hit2 i k = true then (1 : ℝ)
          else if ce5Hit1 i k = true then 1 / 2
          else 0) := by
        rw [show ce5Z = (fun e =>
          if ce5B2 e = true then (1 : ℝ) else if ce5B1Half e = true then 1 / 2 else 0) from rfl]
        rw [sup'_two_level_eq]
        simp only [ce5_gamma_hit_iff, ce5GammaHit_B2_eq, ce5GammaHit_B1_eq]
      rw [hsup]
      by_cases h : ce5Adj i k ≠ true
      · simp only [ce5A, h]
      · simp only [ce5A, h, ↓reduceIte]
    simp only [univCFZRow]
    rw [hcomp, hneg]
    fin_cases i <;>
      simp [Fin.sum_univ_succ, ce5W, ce5Z, ce5Adj, ce5B2, ce5B1Half, ce5Hit2, ce5Hit1] <;>
      norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  fin_cases i <;> norm_num

/-- **Atomic Minimal Digon Counterexample (`ce5_refutes_arbitrary_reflexive_universalCoupledCFZ`):**
On the 5-vertex reflexive relation `ce5A` (directed 5-cycle plus 2 digons `1 ↔ 2, 2 ↔ 3`) with
strictly positive weights `ce5W = ![4, 5, 6, 7, 9]`, `UniversalCoupledCFZ ce5A.rel ce5W` is
**FALSE** (all 5 rows have payoff `≥ 1/2 > 0` at `ce5Z`). -/
theorem ce5_refutes_arbitrary_reflexive_universalCoupledCFZ :
    ¬ UniversalCoupledCFZ ce5A.rel ce5W := by
  intro hU
  obtain ⟨i, hi⟩ := hU ce5Z ce5Z_mem_Icc_and_compat.1
  have hge := (ce5_rows_ge_half i).2
  linarith

end AtomicDigonRefutation

end UniversalCoupledCFZ

/-! ## Section 6: Complete Axiom Audit -/

section AxiomChecks

/--
info: 'UniversalCoupledCFZ.univCFZRow_homog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.univCFZRow_homog

/--
info: 'UniversalCoupledCFZ.hallFlowCert_implies_weighted_sum_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.hallFlowCert_implies_weighted_sum_le_zero

/--
info: 'UniversalCoupledCFZ.hallFlowCert_implies_universalCoupledCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.hallFlowCert_implies_universalCoupledCFZ

/--
info: 'UniversalCoupledCFZ.hallFlowCert_transpose_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.hallFlowCert_transpose_duality

/--
info: 'UniversalCoupledCFZ.univCFZRow_nested_chain_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.univCFZRow_nested_chain_eq

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_implies_weighted_SNCq_and_CHq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_implies_weighted_SNCq_and_CHq

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_implies_unweighted_CHq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_implies_unweighted_CHq

/--
info: 'UniversalCoupledCFZ.transBlowupRel_isTournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.transBlowupRel_isTournament

/--
info: 'UniversalCoupledCFZ.tournament_transitive_blowup_univCFZ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.tournament_transitive_blowup_univCFZ_eq

/--
info: 'UniversalCoupledCFZ.unweighted_tournaments_iff_realWeighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.unweighted_tournaments_iff_realWeighted

/--
info: 'UniversalCoupledCFZ.univCFZRow_le_induced_of_asymOutClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.univCFZRow_le_induced_of_asymOutClosed

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_of_asymOutClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_of_asymOutClosed

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_of_asymSink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_of_asymSink

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_of_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_of_symmetric

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_of_acyclic_asym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_of_acyclic_asym

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_of_preorder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_of_preorder

/--
info: 'UniversalCoupledCFZ.hallFlowCert_lexProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.hallFlowCert_lexProduct

/--
info: 'UniversalCoupledCFZ.universalCoupledCFZ_of_lexProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.universalCoupledCFZ_of_lexProduct

/--
info: 'UniversalCoupledCFZ.nonabelian_kemperman' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.nonabelian_kemperman

/--
info: 'UniversalCoupledCFZ.cayley_exists_shift_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.cayley_exists_shift_bijection

/--
info: 'UniversalCoupledCFZ.cayley_hallFlowCert_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.cayley_hallFlowCert_uniform

/--
info: 'UniversalCoupledCFZ.cayley_sum_univCFZRow_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.cayley_sum_univCFZRow_le_zero

/--
info: 'UniversalCoupledCFZ.cayley_universalCoupledCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.cayley_universalCoupledCFZ

/--
info: 'UniversalCoupledCFZ.vertexTransitive_fiber_univCFZRow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.vertexTransitive_fiber_univCFZRow_eq

/--
info: 'UniversalCoupledCFZ.vertexTransitive_sum_univCFZRow_le_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.vertexTransitive_sum_univCFZRow_le_zero

/--
info: 'UniversalCoupledCFZ.vertexTransitive_universalCoupledCFZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.vertexTransitive_universalCoupledCFZ

/--
info: 'UniversalCoupledCFZ.vertexTransitive_relIso_universalCoupledCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.vertexTransitive_relIso_universalCoupledCFZ

/--
info: 'UniversalCoupledCFZ.vertexTransitive_weighted_SNCq_and_CHq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.vertexTransitive_weighted_SNCq_and_CHq

/--
info: 'UniversalCoupledCFZ.regularTournament_hall_two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.regularTournament_hall_two_bounds

/--
info: 'UniversalCoupledCFZ.regularTournament_uniform_hallFlow_of_card_le_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.regularTournament_uniform_hallFlow_of_card_le_nine

/--
info: 'UniversalCoupledCFZ.regularTournament_universalCoupledCFZ_of_card_le_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.regularTournament_universalCoupledCFZ_of_card_le_nine

/--
info: 'UniversalCoupledCFZ.t11Reg_isRegularTournament' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.t11Reg_isRegularTournament

/--
info: 'UniversalCoupledCFZ.t11WitB_isCompat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.t11WitB_isCompat

/--
info: 'UniversalCoupledCFZ.t11_reg_uniform_p_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.t11_reg_uniform_p_fails

/--
info: 'UniversalCoupledCFZ.ce5Z_mem_Icc_and_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.ce5Z_mem_Icc_and_compat

/--
info: 'UniversalCoupledCFZ.ce5_rows_ge_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.ce5_rows_ge_half

/--
info: 'UniversalCoupledCFZ.ce5_refutes_arbitrary_reflexive_universalCoupledCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UniversalCoupledCFZ.ce5_refutes_arbitrary_reflexive_universalCoupledCFZ

end AxiomChecks
