/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Relation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# DATG Core v7 — Compound Strike S3 (`TournamentEulerFactT2Closure`)

Standalone, pure-Mathlib Lean 4.35.0 formalization of all headline theorems and sharp structural
refutations of Compound Strike `S3` (`S3-CH-EULERFACTT2`):

- **Section 0:** Self-contained tournament definitions, `UniversalCoupledCFZ`, `HallFlowCert`,
  `EulerFactT2Cert`, `eulerFactT2Cert_to_hallFlowCert`, `hallFlowCert_to_univCFZ`,
  `eulerFactT2Cert_to_univCFZ`, unweighted matching bridges, real-weighted bipartite Gale–Hall and
  exact vertex decoupling (`eulerFactT2_vertex_decoupling`), `D_sink`-cycle `Euler-factT2`
  closure (`sinkArcCycle_weighted_eulerFactT2`), and lexicographic module-substitution closure
  (`eulerFactT2_lexProduct_closure`).
- **Section 1 (Thm 1A–1B):** Subgroup-kernel non-abelian Kemperman product-set theorem
  (`subgroupKernel_kemperman`) and unconditional all-order closure of ALL finite vertex-transitive
  tournaments (`vertexTransitive_tourn_allVertex_T1_matching`,
  `vertexTransitive_tourn_allVertex_and_uniform_univCFZ`).
- **Section 2 (Thm 2A–2B):** Local `c_3`-domination (`local_c3_domination_T1_matching`) and
  unconditional all-order closure of ALL doubly regular (skew-Hadamard) tournaments
  (`doublyRegular_c3Count_eq`, `doublyRegular_tourn_allVertex_and_uniform_univCFZ`).
- **Section 3 (Thm 3A–3C):** Balanced `(A - A^T) w = 0` exact cut-balance identity
  (`balanced_exact_cut_identity`), unconditional `1/5` heavy-vertex closure
  (`balanced_heavyVertex_T1_univCFZ`), asymptotic sharpness family `B_{4t+3}`, and regular
  `c_3 · h` Eulerian divergence conservation (`regular_eulerFactT2_c3_divergence_conservation`).
- **Section 4 (Thm 4A–4C):** 3-line weighted sink-free violation law
  (`weighted_minOutWeight_sinkFree_violation`), complete closure of ALL real-weighted `|V| ≤ 5`
  tournaments (`all_realWeighted_card_le_five_T1_univCFZ`), exact algebraic all-`ℝ^6_≥0` closure
  of `obs6^op` (`obs6op_all_realWeights_eulerFactT2`), and complete closure of ALL real-weighted
  `|V| ≤ 6` tournaments (`all_realWeighted_card_le_six_eulerFactT2_univCFZ`).
- **Section 5 (Thm 5A & Refutations #1–#2):** Exact quotient projection
  (`eulerFactT2_quotient_projection`), Gallai prime `|V(Q)| ≥ 7` threshold reduction
  (`gallai_prime_ge_seven_reduction`), exact fixed-`p` separation on 19-vertex 9-regular
  `T19_reg` (`t19Reg_uniform_eulerFactT2_false_but_hallFlow_true`), and exact single-cycle
  refutation on `obs6^op` at `w = [4, 17, 25, 16, 27, 21]`
  (`obs6op_w110_singleCycle_eulerFactT2_false_but_superConcentrated_true`).
-/

namespace DATG.Core.TournamentEulerFactT2Closure

open Finset
open scoped BigOperators Pointwise

/-! ## Section 0: Core Tournament, `UniversalCoupledCFZ`, `HallFlowCert`, & `EulerFactT2Cert` -/

section CoreInfrastructure

/-- A reflexive binary relation on a vertex type `V`. -/
structure ReflRel (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v : V, rel v v

/-- A reflexive relation `T` is a tournament if every pair of distinct vertices has exactly one
directed arc between them. -/
def IsTournament {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → (T.rel u v ↔ ¬ T.rel v u)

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

/-- A `k`-regular tournament: a tournament in which every vertex has strict out-degree `k`. -/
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
/-- Universal Coupled CFZ fractional row payoff at vertex `i`. -/
noncomputable def univCFZRow {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)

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

/-- Transport of a reflexive relation along an equivalence `e : V₁ ≃ V₂`. -/
def ReflRel.comap {V₁ V₂ : Type*} (T : ReflRel V₂) (e : V₁ ≃ V₂) : ReflRel V₁ where
  rel u v := T.rel (e u) (e v)
  refl v := T.refl (e v)

private lemma isTournament_comap {V₁ V₂ : Type*} {T : ReflRel V₂}
    (hT : IsTournament T) (e : V₁ ≃ V₂) : IsTournament (T.comap e) := fun u v huv =>
  hT (e u) (e v) (fun h => huv (e.injective h))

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

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.hallFlowCert_implies_weighted_sum_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_implies_weighted_sum_le_zero

/-- **Hall-Flow Sufficiency (`hallFlowCert_to_univCFZ`):**
any `HallFlowCert A w p` with `p ≥ 0` and `∑ i, p i > 0` certifies `UniversalCoupledCFZ A.rel w`. -/
theorem hallFlowCert_to_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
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

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.hallFlowCert_to_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_to_univCFZ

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
          by_cases ha : a = i <;> simp [ha]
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

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.eulerFactT2Cert_to_hallFlowCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2Cert_to_hallFlowCert

/-- **`Euler-factT2` to `UniversalCoupledCFZ` Bridge:**
any `EulerFactT2Cert T w p` on a tournament `T` with `w ≥ 0`, `p ≥ 0`, `∑ i, p i > 0`
certifies full `UniversalCoupledCFZ T.rel w`. -/
theorem eulerFactT2Cert_to_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w p : V → ℝ}
    (hw : ∀ v : V, 0 ≤ w v) (hp : ∀ v : V, 0 ≤ p v) (hp_pos : 0 < ∑ v : V, p v)
    (cert : EulerFactT2Cert T w p) :
    UniversalCoupledCFZ T.rel w :=
  hallFlowCert_to_univCFZ T w p hp hp_pos (eulerFactT2Cert_to_hallFlowCert hT hw cert)

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.eulerFactT2Cert_to_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2Cert_to_univCFZ

/-- **Single-Vertex Unweighted Matching to `T1_only` `EulerFactT2Cert`:**
an injective matching `f : N^+(v) → N^-(v)` along forward arcs `b → f b` yields a pure Type-1
(`h = 0`) `EulerFactT2Cert` at `p = e_v`. -/
theorem t1_matching_to_eulerFactT2Cert {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (v : V)
    (f : strictOut T.rel v → strictIn T.rel v)
    (hf_inj : Function.Injective f) (hf_rel : ∀ b, T.rel b.1 (f b).1) :
    Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun x => if x = v then 1 else 0)) := by
  classical
  let f1 : V → V → V → ℝ := fun i k b =>
    if hi : i = v then
      if hb : b ∈ strictOut T.rel v then
        if (f ⟨b, hb⟩).1 = k then 1 else 0
      else 0
    else 0
  refine ⟨⟨fun _ _ => 0, f1, fun _ _ => le_rfl, fun _ _ h => (h rfl).elim,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro i k b
    dsimp only [f1]
    split_ifs <;> norm_num
  · intro i k b hne
    dsimp only [f1] at hne
    split_ifs at hne with hi hb hk
    · subst hi; subst hk
      have hb' := (Finset.mem_filter.mp hb).2
      have hk' := (Finset.mem_filter.mp (f ⟨b, hb⟩).2).2
      have hnvf : ¬ T.rel i (f ⟨b, hb⟩).1 := (hT (f ⟨b, hb⟩).1 i hk'.1).mp hk'.2
      exact ⟨hnvf, hb'.1, hb'.2, hf_rel ⟨b, hb⟩⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · intro i k _
    simp only [ite_self, Finset.sum_const_zero, add_zero, mul_one]
    by_cases hi : i = v
    · subst hi
      simp only [↓reduceIte]
      by_cases hex : ∃ b : strictOut T.rel i, (f b).1 = k
      · obtain ⟨b₀, hb₀⟩ := hex
        have hsum : (∑ b : V, f1 i k b) = 1 := by
          rw [Finset.sum_eq_single b₀.1]
          · simp [f1, b₀.2, hb₀]
          · intro b _ hne
            dsimp only [f1]
            split_ifs with h1 hb hfk
            · have hEq : f ⟨b, hb⟩ = f b₀ := Subtype.ext (hfk.trans hb₀.symm)
              exact (hne (congrArg Subtype.val (hf_inj hEq))).elim
            · rfl
            · rfl
            · rfl
          · intro h; exact (h (Finset.mem_univ b₀.1)).elim
        rw [hsum]
      · push Not at hex
        have hsum : (∑ b : V, f1 i k b) = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          dsimp only [f1]
          split_ifs with h1 hb hfk
          · exact (hex ⟨b, hb⟩ hfk).elim
          · rfl
          · rfl
          · rfl
        rw [hsum]; norm_num
    · have hsum : (∑ b : V, f1 i k b) = 0 := Finset.sum_eq_zero fun b _ => by simp [f1, hi]
      simp [hi, hsum]
  · intro a b hab hnba
    simp only [ite_self, Finset.sum_const_zero, add_zero, mul_one]
    by_cases ha : a = v
    · subst ha
      simp only [↓reduceIte]
      have hb : b ∈ strictOut T.rel a :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm, (hT a b hab).mpr hnba⟩
      have hle : f1 a (f ⟨b, hb⟩).1 b ≤ ∑ k : V, f1 a k b :=
        Finset.single_le_sum (f := fun k => f1 a k b)
          (fun k _ => by dsimp only [f1]; split_ifs <;> norm_num)
          (Finset.mem_univ (f ⟨b, hb⟩).1)
      have hval : f1 a (f ⟨b, hb⟩).1 b = 1 := by simp [f1, hb]
      linarith
    · simp only [ha, ↓reduceIte]
      exact Finset.sum_nonneg fun k _ => by simp [f1, ha]

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.t1_matching_to_eulerFactT2Cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms t1_matching_to_eulerFactT2Cert

/-- **All-Vertex Unweighted Matching to Uniform `T1_only` `EulerFactT2Cert`:**
if every vertex `v ∈ V` admits an injective matching `N^+(v) → N^-(v)`, then uniform
`p = (1 / |V|) · 1` admits a pure Type-1 (`h = 0`) `EulerFactT2Cert`. -/
theorem allVertex_t1_matching_to_uniform_eulerFactT2Cert {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T)
    (hAll : ∀ v : V, ∃ f : strictOut T.rel v → strictIn T.rel v,
      Function.Injective f ∧ ∀ b, T.rel b.1 (f b).1) :
    Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / Fintype.card V)) := by
  classical
  choose fm hfm_inj hfm_rel using hAll
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_nn : (0 : ℝ) ≤ 1 / (Fintype.card V : ℝ) := by positivity
  let f1 : V → V → V → ℝ := fun i k b =>
    if hb : b ∈ strictOut T.rel i then
      if (fm i ⟨b, hb⟩).1 = k then (1 : ℝ) / Fintype.card V else 0
    else 0
  refine ⟨⟨fun _ _ => 0, f1, fun _ _ => le_rfl, fun _ _ h => (h rfl).elim,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro i k b
    dsimp only [f1]
    split_ifs <;> positivity
  · intro i k b hne
    dsimp only [f1] at hne
    split_ifs at hne with hb hk
    · subst hk
      have hb' := (Finset.mem_filter.mp hb).2
      have hk' := (Finset.mem_filter.mp (fm i ⟨b, hb⟩).2).2
      have hnvf : ¬ T.rel i (fm i ⟨b, hb⟩).1 := (hT (fm i ⟨b, hb⟩).1 i hk'.1).mp hk'.2
      exact ⟨hnvf, hb'.1, hb'.2, hfm_rel i ⟨b, hb⟩⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · intro i k _
    simp only [ite_self, Finset.sum_const_zero, add_zero, mul_one]
    by_cases hex : ∃ b : strictOut T.rel i, (fm i b).1 = k
    · obtain ⟨b₀, hb₀⟩ := hex
      have hsum : (∑ b : V, f1 i k b) = (1 : ℝ) / Fintype.card V := by
        rw [Finset.sum_eq_single b₀.1]
        · simp [f1, b₀.2, hb₀]
        · intro b _ hne
          dsimp only [f1]
          split_ifs with hb hfk
          · have hEq : fm i ⟨b, hb⟩ = fm i b₀ := Subtype.ext (hfk.trans hb₀.symm)
            exact (hne (congrArg Subtype.val (hfm_inj i hEq))).elim
          · rfl
          · rfl
        · intro h; exact (h (Finset.mem_univ b₀.1)).elim
      rw [hsum]
    · push Not at hex
      have hsum : (∑ b : V, f1 i k b) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        dsimp only [f1]
        split_ifs with hb hfk
        · exact (hex ⟨b, hb⟩ hfk).elim
        · rfl
        · rfl
      rw [hsum]; exact hc_nn
  · intro a b hab hnba
    simp only [ite_self, Finset.sum_const_zero, add_zero, mul_one]
    have hb : b ∈ strictOut T.rel a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm, (hT a b hab).mpr hnba⟩
    have hle : f1 a (fm a ⟨b, hb⟩).1 b ≤ ∑ k : V, f1 a k b :=
      Finset.single_le_sum (f := fun k => f1 a k b)
        (fun k _ => by dsimp only [f1]; split_ifs <;> positivity)
        (Finset.mem_univ (fm a ⟨b, hb⟩).1)
    have hval : f1 a (fm a ⟨b, hb⟩).1 b = (1 : ℝ) / Fintype.card V := by simp [f1, hb]
    linarith

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.allVertex_t1_matching_to_uniform_eulerFactT2Cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allVertex_t1_matching_to_uniform_eulerFactT2Cert

open Classical in
/-- Self-contained real-weighted bipartite Gale–Hall theorem proved purely via compactness of the
feasible flow box and shortest-chain flow augmentation. -/
private lemma weighted_bipartite_gale_hall {S D : Type*}
    [Fintype S] [Fintype D]
    (E : S → D → Prop) (sup : S → ℝ) (dem : D → ℝ)
    (hsup : ∀ s, 0 ≤ sup s) (hdem : ∀ d, 0 ≤ dem d)
    (hhall : ∀ B : Finset D,
      (∑ d ∈ B, dem d) ≤ ∑ s ∈ Finset.univ.filter (fun s => ∃ d ∈ B, E s d), sup s) :
    ∃ g : S → D → ℝ,
      (∀ s d, 0 ≤ g s d) ∧
      (∀ s d, g s d ≠ 0 → E s d) ∧
      (∀ s, ∑ d : D, g s d ≤ sup s) ∧
      (∀ d, dem d ≤ ∑ s : S, g s d) := by
  let K : Set (S × D → ℝ) := { g |
    (∀ p : S × D, 0 ≤ g p) ∧
    (∀ p : S × D, ¬ E p.1 p.2 → g p = 0) ∧
    (∀ s : S, ∑ d : D, g (s, d) ≤ sup s) ∧
    (∀ d : D, ∑ s : S, g (s, d) ≤ dem d) }
  have h0K : (0 : S × D → ℝ) ∈ K :=
    ⟨fun _ => le_rfl, fun _ _ => rfl,
      fun s => by simpa using hsup s, fun d => by simpa using hdem d⟩
  have hK_sub : K ⊆ Set.pi Set.univ fun p : S × D => Set.Icc (0 : ℝ) (sup p.1) := by
    intro g hg p _
    refine ⟨hg.1 p, ?_⟩
    calc g p = g (p.1, p.2) := rfl
      _ ≤ ∑ d : D, g (p.1, d) :=
          Finset.single_le_sum (fun d _ => hg.1 (p.1, d)) (Finset.mem_univ p.2)
      _ ≤ sup p.1 := hg.2.2.1 p.1
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { g : S × D → ℝ | ∀ p : S × D, 0 ≤ g p } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun p : S × D => isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed { g : S × D → ℝ | ∀ p : S × D, ¬ E p.1 p.2 → g p = 0 } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun p : S × D => isClosed_iInter fun (_ : ¬ E p.1 p.2) =>
          isClosed_eq (continuous_apply p) continuous_const
    have h3 : IsClosed { g : S × D → ℝ | ∀ s : S, ∑ d : D, g (s, d) ≤ sup s } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun s : S => isClosed_le
          (continuous_finsetSum Finset.univ fun d _ => continuous_apply (s, d)) continuous_const
    have h4 : IsClosed { g : S × D → ℝ | ∀ d : D, ∑ s : S, g (s, d) ≤ dem d } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun d : D => isClosed_le
          (continuous_finsetSum Finset.univ fun s _ => continuous_apply (s, d)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let obj : (S × D → ℝ) → ℝ := fun g => ∑ p : S × D, g p
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun p _ => continuous_apply p
  obtain ⟨g, hgK, hgMax⟩ := hK_compact.exists_isMaxOn ⟨0, h0K⟩ hobj_cont.continuousOn
  have hsat : ∀ d : D, dem d ≤ ∑ s : S, g (s, d) := by
    intro d₀
    by_contra hlt
    push Not at hlt
    let AltChain : ∀ (n : ℕ), (Fin (n + 1) → D) → (Fin (n + 1) → S) → Prop :=
      fun n d s =>
        d 0 = d₀ ∧
        (∀ i : Fin n, E (s i.castSucc) (d i.castSucc) ∧ 0 < g (s i.castSucc, d i.succ)) ∧
        E (s (Fin.last n)) (d (Fin.last n)) ∧
        ∑ v : D, g (s (Fin.last n), v) < sup (s (Fin.last n))
    have hno_aug : ¬ ∃ n d s, AltChain n d s := by
      intro hex
      have hspec := Nat.find_spec hex
      have hmin : ∀ m < Nat.find hex, ¬ ∃ d' s', AltChain m d' s' :=
        fun m hm => Nat.find_min hex hm
      generalize Nat.find hex = n₀ at hspec hmin
      obtain ⟨d, s, hd0, hstep, hElast, hunsat⟩ := hspec
      have hs_inj : Function.Injective s := by
        have hlt_ne : ∀ i j : Fin (n₀ + 1), i.1 < j.1 → s i ≠ s j := by
          intro i j hij hEq
          by_cases hj : j.1 = n₀
          · have hj_last : j = Fin.last n₀ := Fin.ext hj
            let d' : Fin (i.1 + 1) → D := fun k => d ⟨k.1, by omega⟩
            let s' : Fin (i.1 + 1) → S := fun k => s ⟨k.1, by omega⟩
            refine hmin i.1 (by omega) ⟨d', s', ?_, ?_, ?_, ?_⟩
            · exact hd0
            · intro k
              exact hstep ⟨k.1, by omega⟩
            · have hi_eq : (⟨i.1, by omega⟩ : Fin (n₀ + 1)) = i := Fin.ext rfl
              change E (s ⟨i.1, by omega⟩) (d ⟨i.1, by omega⟩)
              rw [hi_eq]
              exact (hstep ⟨i.1, by omega⟩).1
            · have hi_eq : (⟨i.1, by omega⟩ : Fin (n₀ + 1)) = i := Fin.ext rfl
              change ∑ v : D, g (s ⟨i.1, by omega⟩, v) < sup (s ⟨i.1, by omega⟩)
              rw [hi_eq, hEq, hj_last]
              exact hunsat
          · have hj_lt : j.1 < n₀ := by have := j.2; omega
            set δ : ℕ := j.1 - i.1
            set m : ℕ := n₀ - δ
            have hm_lt : m < n₀ := by omega
            let idx : Fin (m + 1) → Fin (n₀ + 1) := fun k =>
              ⟨if k.1 ≤ i.1 then k.1 else k.1 + δ, by have := k.2; split_ifs <;> omega⟩
            let d' : Fin (m + 1) → D := fun k => d (idx k)
            let s' : Fin (m + 1) → S := fun k => s (idx k)
            refine hmin m hm_lt ⟨d', s', ?_, ?_, ?_, ?_⟩
            · have h0 : idx 0 = 0 := Fin.ext (by simp [idx])
              dsimp only [d']; rw [h0]; exact hd0
            · intro k
              have hk : k.1 < m := k.2
              by_cases hki : k.1 < i.1
              · have h1 : idx k.castSucc = (⟨k.1, by omega⟩ : Fin n₀).castSucc :=
                  Fin.ext (by dsimp only [idx, Fin.val_castSucc]; split_ifs <;> omega)
                have h2 : idx k.succ = (⟨k.1, by omega⟩ : Fin n₀).succ :=
                  Fin.ext (by dsimp only [idx, Fin.val_succ]; split_ifs <;> omega)
                dsimp only [d', s']; rw [h1, h2]
                exact hstep ⟨k.1, by omega⟩
              · by_cases hkeq : k.1 = i.1
                · have h1 : idx k.castSucc = (⟨i.1, by omega⟩ : Fin n₀).castSucc :=
                    Fin.ext (by dsimp only [idx, Fin.val_castSucc]; split_ifs <;> omega)
                  have h1i : (⟨i.1, by omega⟩ : Fin n₀).castSucc = i := Fin.ext rfl
                  have h2 : idx k.succ = (⟨j.1, by omega⟩ : Fin n₀).succ :=
                    Fin.ext (by dsimp only [idx, Fin.val_succ]; split_ifs <;> omega)
                  have hjc : (⟨j.1, by omega⟩ : Fin n₀).castSucc = j := Fin.ext rfl
                  have hE_i : E (s (⟨i.1, by omega⟩ : Fin n₀).castSucc)
                      (d (⟨i.1, by omega⟩ : Fin n₀).castSucc) := (hstep ⟨i.1, by omega⟩).1
                  have hg_j : 0 < g (s (⟨j.1, by omega⟩ : Fin n₀).castSucc,
                      d (⟨j.1, by omega⟩ : Fin n₀).succ) := (hstep ⟨j.1, by omega⟩).2
                  rw [hjc, ← hEq, ← h1i] at hg_j
                  dsimp only [d', s']; rw [h1, h2]
                  exact ⟨hE_i, hg_j⟩
                · have h1 : idx k.castSucc = (⟨k.1 + δ, by omega⟩ : Fin n₀).castSucc :=
                    Fin.ext (by dsimp only [idx, Fin.val_castSucc]; split_ifs <;> omega)
                  have h2 : idx k.succ = (⟨k.1 + δ, by omega⟩ : Fin n₀).succ :=
                    Fin.ext (by dsimp only [idx, Fin.val_succ]; split_ifs <;> omega)
                  dsimp only [d', s']; rw [h1, h2]
                  exact hstep ⟨k.1 + δ, by omega⟩
            · have hlast : idx (Fin.last m) = Fin.last n₀ :=
                Fin.ext (by dsimp only [idx, Fin.val_last]; split_ifs <;> omega)
              dsimp only [d', s']; rw [hlast]; exact hElast
            · have hlast : idx (Fin.last m) = Fin.last n₀ :=
                Fin.ext (by dsimp only [idx, Fin.val_last]; split_ifs <;> omega)
              dsimp only [s']; rw [hlast]; exact hunsat
        intro i j hEq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h1 | h2
        · exact hlt_ne i j h1 hEq
        · exact hlt_ne j i h2 hEq.symm
      let minPos : ℝ :=
        if h : 0 < n₀ then
          (Finset.univ : Finset (Fin n₀)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
            fun i => g (s i.castSucc, d i.succ)
        else 1
      have hminPos_pos : 0 < minPos := by
        dsimp only [minPos]
        split_ifs with h
        · exact (Finset.lt_inf'_iff _).mpr fun i _ => (hstep i).2
        · norm_num
      have hminPos_le : ∀ i : Fin n₀, minPos ≤ g (s i.castSucc, d i.succ) := by
        intro i
        have hpos : 0 < n₀ := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
        simp only [minPos, hpos, ↓reduceDIte]
        exact Finset.inf'_le (fun j : Fin n₀ => g (s j.castSucc, d j.succ)) (Finset.mem_univ i)
      let ε : ℝ := min (dem d₀ - ∑ u : S, g (u, d₀))
        (min (sup (s (Fin.last n₀)) - ∑ v : D, g (s (Fin.last n₀), v)) minPos)
      have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) hminPos_pos)
      have hε_dem : ε ≤ dem d₀ - ∑ u : S, g (u, d₀) := min_le_left _ _
      have hε_sup : ε ≤ sup (s (Fin.last n₀)) - ∑ v : D, g (s (Fin.last n₀), v) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_step : ∀ i : Fin n₀, ε ≤ g (s i.castSucc, d i.succ) := fun i =>
        le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (hminPos_le i)
      let g' : S × D → ℝ := fun p =>
        g p + (∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0) -
          (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0)
      have hg'K : g' ∈ K := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p
          dsimp only [g']
          have hadd_nn : 0 ≤ ∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0 :=
            Finset.sum_nonneg fun i _ => by
              by_cases hc : p = (s i, d i)
              · simp only [hc, ↓reduceIte]; exact le_of_lt hε_pos
              · simp only [hc, ↓reduceIte]; exact le_rfl
          by_cases hex_sub : ∃ i₀ : Fin n₀, p = (s i₀.castSucc, d i₀.succ)
          · rcases hex_sub with ⟨i₀, hp_eq⟩
            have hsub_eq : (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) = ε := by
              rw [Finset.sum_eq_single i₀]
              · simp [hp_eq]
              · intro i _ hne
                have hne_p : p ≠ (s i.castSucc, d i.succ) := by
                  intro h
                  have hs_eq : s i₀.castSucc = s i.castSucc :=
                    congrArg Prod.fst (hp_eq.symm.trans h)
                  have hi_eq := hs_inj hs_eq
                  exact hne (Fin.ext (congrArg Fin.val hi_eq).symm)
                simp [hne_p]
              · intro h; exact (h (Finset.mem_univ i₀)).elim
            rw [hp_eq] at hadd_nn
            rw [hsub_eq, hp_eq]
            linarith [hε_step i₀, hadd_nn]
          · push Not at hex_sub
            have hsub_zero : (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) = 0 :=
              Finset.sum_eq_zero fun i _ => by simp [hex_sub i]
            rw [hsub_zero, sub_zero]
            linarith [hgK.1 p]
        · intro p hnE
          dsimp only [g']
          have h1 : g p = 0 := hgK.2.1 p hnE
          have h2 : (∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : p ≠ (s i, d i) := by
              intro h
              apply hnE
              rw [h]
              by_cases hi : i.1 < n₀
              · exact (hstep ⟨i.1, hi⟩).1
              · have hil : i = Fin.last n₀ :=
                  Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
                rw [hil]; exact hElast
            simp [hne]
          have h3 : (∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : p ≠ (s i.castSucc, d i.succ) := by
              intro h
              have hpos := (hstep i).2
              rw [← h, h1] at hpos
              exact lt_irrefl 0 hpos
            simp [hne]
          rw [h1, h2, h3]; ring
        · intro u
          have hsum_u : ∑ v : D, g' (u, v) =
              (∑ v : D, g (u, v)) + if u = s (Fin.last n₀) then ε else 0 := by
            dsimp only [g']
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hA : (∑ v : D, ∑ i : Fin (n₀ + 1), if (u, v) = (s i, d i) then ε else 0) =
                ∑ i : Fin (n₀ + 1), if u = s i then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (d i)]
              · simp
              · intro v _ hv; simp [hv]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hB : (∑ v : D, ∑ i : Fin n₀, if (u, v) = (s i.castSucc, d i.succ) then ε else 0) =
                ∑ i : Fin n₀, if u = s i.castSucc then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (d i.succ)]
              · simp
              · intro v _ hv; simp [hv]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hA, hB, Fin.sum_univ_castSucc]
            ring
          rw [hsum_u]
          by_cases hu : u = s (Fin.last n₀)
          · simp only [hu, ↓reduceIte]; linarith
          · simp only [hu, ↓reduceIte, add_zero]; exact hgK.2.2.1 u
        · intro v
          have hsum_v : ∑ u : S, g' (u, v) =
              (∑ u : S, g (u, v)) + if v = d₀ then ε else 0 := by
            dsimp only [g']
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hA : (∑ u : S, ∑ i : Fin (n₀ + 1), if (u, v) = (s i, d i) then ε else 0) =
                ∑ i : Fin (n₀ + 1), if v = d i then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (s i)]
              · simp
              · intro u _ hu; simp [hu]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hB : (∑ u : S, ∑ i : Fin n₀, if (u, v) = (s i.castSucc, d i.succ) then ε else 0) =
                ∑ i : Fin n₀, if v = d i.succ then ε else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (s i.castSucc)]
              · simp
              · intro u _ hu; simp [hu]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hA, hB, Fin.sum_univ_succ, hd0]
            ring
          rw [hsum_v]
          by_cases hv : v = d₀
          · simp only [hv, ↓reduceIte]; linarith
          · simp only [hv, ↓reduceIte, add_zero]; exact hgK.2.2.2 v
      have hobj_gt : obj g < obj g' := by
        have hEq : obj g' = obj g + ε := by
          dsimp only [obj, g']
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have h1 : (∑ p : S × D, ∑ i : Fin (n₀ + 1), if p = (s i, d i) then ε else 0) =
              ((n₀ + 1 : ℕ) : ℝ) * ε := by
            rw [Finset.sum_comm]
            have hpt : ∀ i : Fin (n₀ + 1),
                (∑ p : S × D, if p = (s i, d i) then ε else 0) = ε := fun i => by
              rw [Finset.sum_eq_single (s i, d i)]
              · simp
              · intro p _ hp; simp [hp]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp [hpt]
          have h2 : (∑ p : S × D, ∑ i : Fin n₀, if p = (s i.castSucc, d i.succ) then ε else 0) =
              (n₀ : ℝ) * ε := by
            rw [Finset.sum_comm]
            have hpt : ∀ i : Fin n₀,
                (∑ p : S × D, if p = (s i.castSucc, d i.succ) then ε else 0) = ε := fun i => by
              rw [Finset.sum_eq_single (s i.castSucc, d i.succ)]
              · simp
              · intro p _ hp; simp [hp]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp [hpt]
          rw [h1, h2]
          push_cast
          ring
        linarith
      exact not_le_of_gt hobj_gt (hgMax hg'K)
    let ReachD : D → Prop := fun v =>
      ∃ (n : ℕ) (d : Fin (n + 1) → D) (s : Fin n → S),
        d 0 = d₀ ∧ d (Fin.last n) = v ∧
        ∀ i : Fin n, E (s i) (d i.castSucc) ∧ 0 < g (s i, d i.succ)
    let B : Finset D := Finset.univ.filter ReachD
    let A : Finset S := Finset.univ.filter fun u => ∃ v ∈ B, E u v
    have hd0_B : d₀ ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ d₀, 0, fun _ => d₀, Fin.elim0, rfl, rfl, ?_⟩
      intro i; exact Fin.elim0 i
    have hA_sat : ∀ u ∈ A, ∑ v : D, g (u, v) = sup u := by
      intro u hu
      have hle := hgK.2.2.1 u
      by_contra hne
      have hlt_u : ∑ v : D, g (u, v) < sup u := lt_of_le_of_ne hle hne
      rcases (Finset.mem_filter.mp hu).2 with ⟨v, hvB, hEuv⟩
      rcases (Finset.mem_filter.mp hvB).2 with ⟨n, d, s, hd0, hdn, hsteps⟩
      let s' : Fin (n + 1) → S := Fin.snoc s u
      refine hno_aug ⟨n, d, s', hd0, ?_, ?_, ?_⟩
      · intro i
        simpa [s', Fin.snoc_castSucc] using hsteps i
      · simpa [s', Fin.snoc_last, hdn] using hEuv
      · simpa [s', Fin.snoc_last] using hlt_u
    have hA_into_B : ∀ u ∈ A, ∀ v : D, v ∉ B → g (u, v) = 0 := by
      intro u hu v hvnot
      have hge := hgK.1 (u, v)
      by_contra hne
      have hpos : 0 < g (u, v) := lt_of_le_of_ne hge (Ne.symm hne)
      rcases (Finset.mem_filter.mp hu).2 with ⟨v', hv'B, hEuv'⟩
      rcases (Finset.mem_filter.mp hv'B).2 with ⟨n, d, s, hd0, hdn, hsteps⟩
      apply hvnot
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, n + 1, Fin.snoc d v, Fin.snoc s u, ?_, ?_, ?_⟩
      · simpa [Fin.snoc_castSucc] using hd0
      · simp [Fin.snoc_last]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hdn]
          exact ⟨hEuv', hpos⟩
        · simp only [Fin.snoc_castSucc, Fin.succ_castSucc]
          exact hsteps j
    have hsum_A : ∑ u ∈ A, sup u = ∑ u ∈ A, ∑ v ∈ B, g (u, v) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [← hA_sat u hu]
      symm
      exact Finset.sum_subset (Finset.subset_univ B) fun v _ hvnot => hA_into_B u hu v hvnot
    have hsum_le : ∑ u ∈ A, ∑ v ∈ B, g (u, v) ≤ ∑ v ∈ B, ∑ u : S, g (u, v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun v _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun u _ _ => hgK.1 (u, v)
    have hsum_lt : ∑ v ∈ B, ∑ u : S, g (u, v) < ∑ v ∈ B, dem v :=
      Finset.sum_lt_sum (fun v _ => hgK.2.2.2 v) ⟨d₀, hd0_B, hlt⟩
    linarith [hhall B]
  exact ⟨fun s d => g (s, d), fun s d => hgK.1 (s, d),
    fun s d hne => by by_contra hnE; exact hne (hgK.2.1 (s, d) hnE),
    hgK.2.2.1, hsat⟩

open Classical in
/-- Local 3-cycle supply at `(v, k)` (`k ∈ N^-(v)`) in the vertex-decoupled `Euler-factT2` game. -/
noncomputable def localSupply {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) (h : V → V → ℝ) (v k : V) : ℝ :=
  w k * ((p v - ∑ a : V, h v a) + ∑ a : V, if a ≠ v ∧ T.rel v a ∧ T.rel k a then h v a else 0)

open Classical in
/-- Local 3-cycle demand at `(v, b)` (`b ∈ N^+(v)`) in the vertex-decoupled `Euler-factT2` game. -/
noncomputable def localDemand {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) (h : V → V → ℝ) (v b : V) : ℝ :=
  w b * ((p v - ∑ a : V, h v a) + ∑ i : V, if i ≠ v ∧ T.rel i v ∧ T.rel i b then h i v else 0)

open Classical in
/-- Local Gale–Hall condition on the 3-cycle bipartite graph `H_v` at vertex `v`. -/
def LocalThreeCycleHall {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w p : V → ℝ) (h : V → V → ℝ) (v : V) : Prop :=
  (∀ k : V, ¬ T.rel v k → 0 ≤ localSupply T w p h v k) ∧
  ∀ B : Finset V, (∀ b ∈ B, b ≠ v ∧ T.rel v b) →
    (∑ b ∈ B, localDemand T w p h v b) ≤
      ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B, T.rel b k),
        localSupply T w p h v k

open Classical in
private lemma localSupply_eq_residual {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (w p : V → ℝ) {h : V → V → ℝ}
    (h_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a)
    {v k : V} (hnvk : ¬ T.rel v k) :
    localSupply T w p h v k =
      p v * w k - ∑ a : V, if a ≠ k ∧ T.rel a k then h v a * w k else 0 := by
  have hsplit : (∑ a : V, h v a) =
      (∑ a : V, if a ≠ k ∧ T.rel a k then h v a else 0) +
      (∑ a : V, if a ≠ v ∧ T.rel v a ∧ T.rel k a then h v a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h0 : h v a = 0
    · simp [h0]
    · obtain ⟨hva, hTva⟩ := h_supp v a h0
      have hak : a ≠ k := fun h => hnvk (h ▸ hTva)
      have htor := hT a k hak
      by_cases hTak : T.rel a k
      · have hnTka : ¬ T.rel k a := htor.mp hTak
        simp [hak, hTak, hnTka]
      · have hTka : T.rel k a := by by_contra hn; exact hTak (htor.mpr hn)
        simp [hva.symm, hTva, hTak, hTka]
  have hmul : (∑ a : V, if a ≠ k ∧ T.rel a k then h v a * w k else 0) =
      w k * (∑ a : V, if a ≠ k ∧ T.rel a k then h v a else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  dsimp only [localSupply]
  rw [hmul, hsplit]
  ring

open Classical in
private lemma localDemand_eq_residual {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (w p : V → ℝ) {h : V → V → ℝ}
    (h_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a)
    (h_euler : ∀ i, ∑ a : V, h i a = ∑ u : V, h u i)
    (v b : V) :
    localDemand T w p h v b =
      p v * w b - ∑ i : V, if ¬ T.rel i b then h i v * w b else 0 := by
  have hsplit : (∑ i : V, h i v) =
      (∑ i : V, if ¬ T.rel i b then h i v else 0) +
      (∑ i : V, if i ≠ v ∧ T.rel i v ∧ T.rel i b then h i v else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : h i v = 0
    · simp [h0]
    · obtain ⟨hiv, hTiv⟩ := h_supp i v h0
      by_cases hTib : T.rel i b
      · simp [hiv, hTiv, hTib]
      · simp [hTib]
  have hmul : (∑ i : V, if ¬ T.rel i b then h i v * w b else 0) =
      w b * (∑ i : V, if ¬ T.rel i b then h i v else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  dsimp only [localDemand]
  rw [h_euler v, hmul, hsplit]
  ring

open Classical in
/-- **Exact Vertex Decoupling of `Euler-factT2`:**
`(p, h)` completes to an `EulerFactT2Cert T w p` if and only if every vertex `v` satisfies the
decoupled local 3-cycle bipartite Gale–Hall condition `LocalThreeCycleHall T w p h v`. -/
theorem eulerFactT2_vertex_decoupling {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (w p : V → ℝ) (h : V → V → ℝ)
    (h_nonneg : ∀ u a, 0 ≤ h u a)
    (h_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a)
    (h_euler : ∀ i, ∑ a : V, h i a = ∑ u : V, h u i) :
    ((∃ cert : EulerFactT2Cert T w p, cert.h = h) ↔
      ∀ v : V, LocalThreeCycleHall T w p h v) ∧
    (∀ v : V, p v = 0 → ∑ a : V, h v a = 0 → LocalThreeCycleHall T w p h v) := by
  constructor
  · constructor
    · rintro ⟨cert, rfl⟩ v
      refine ⟨fun k hnvk => ?_, fun B hB => ?_⟩
      · rw [localSupply_eq_residual hT w p h_supp hnvk]
        have hsup := cert.supply_le v k hnvk
        have hf1_nn : 0 ≤ ∑ b : V, cert.f1 v k b :=
          Finset.sum_nonneg fun b _ => cert.f1_nonneg v k b
        linarith
      · let NB : Finset V := Finset.univ.filter fun k => ¬ T.rel v k ∧ ∃ b ∈ B, T.rel b k
        calc ∑ b ∈ B, localDemand T w p cert.h v b
            = ∑ b ∈ B, (p v * w b - ∑ i : V, if ¬ T.rel i b then cert.h i v * w b else 0) :=
              Finset.sum_congr rfl fun b _ =>
                localDemand_eq_residual w p h_supp h_euler v b
          _ ≤ ∑ b ∈ B, ∑ k : V, cert.f1 v k b := by
              refine Finset.sum_le_sum fun b hb => ?_
              have hvb : v ≠ b := (hB b hb).1.symm
              have hnbv : ¬ T.rel b v := (hT v b hvb).mp (hB b hb).2
              linarith [cert.demand_ge v b hvb hnbv]
          _ = ∑ b ∈ B, ∑ k ∈ NB, cert.f1 v k b := by
              refine Finset.sum_congr rfl fun b hb => ?_
              symm
              refine Finset.sum_subset (Finset.subset_univ NB) fun k _ hkNB => ?_
              by_contra hne
              have hsp := cert.f1_supp v k b hne
              exact hkNB (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsp.1, b, hb, hsp.2.2.2⟩)
          _ = ∑ k ∈ NB, ∑ b ∈ B, cert.f1 v k b := Finset.sum_comm
          _ ≤ ∑ k ∈ NB, ∑ b : V, cert.f1 v k b :=
              Finset.sum_le_sum fun k _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
                  fun b _ _ => cert.f1_nonneg v k b
          _ ≤ ∑ k ∈ NB, localSupply T w p cert.h v k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hnvk : ¬ T.rel v k := (Finset.mem_filter.mp hk).2.1
              rw [localSupply_eq_residual hT w p h_supp hnvk]
              linarith [cert.supply_le v k hnvk]
    · intro hhall
      have hex_local : ∀ v : V, ∃ g : V → V → ℝ,
          (∀ k b, 0 ≤ g k b) ∧
          (∀ k b, g k b ≠ 0 → ¬ T.rel v k ∧ b ≠ v ∧ T.rel v b ∧ T.rel b k) ∧
          (∀ k, ¬ T.rel v k → ∑ b : V, g k b ≤ localSupply T w p h v k) ∧
          (∀ b, b ≠ v → T.rel v b → localDemand T w p h v b ≤ ∑ k : V, g k b) := by
        intro v
        let E_v : V → V → Prop := fun k b => ¬ T.rel v k ∧ b ≠ v ∧ T.rel v b ∧ T.rel b k
        let sup_v : V → ℝ := fun k => if ¬ T.rel v k then localSupply T w p h v k else 0
        let dem_v : V → ℝ := fun b =>
          if b ≠ v ∧ T.rel v b then max (localDemand T w p h v b) 0 else 0
        have hsup_nn : ∀ k, 0 ≤ sup_v k := fun k => by
          dsimp only [sup_v]
          by_cases hk : ¬ T.rel v k
          · rw [ite_eq_left hk]; exact (hhall v).1 k hk
          · rw [ite_eq_right hk]
        have hdem_nn : ∀ b, 0 ≤ dem_v b := fun b => by
          dsimp only [dem_v]
          by_cases hb : b ≠ v ∧ T.rel v b
          · rw [ite_eq_left hb]; exact le_max_right _ _
          · rw [ite_eq_right hb]
        have hhall_v : ∀ B : Finset V,
            (∑ b ∈ B, dem_v b) ≤ ∑ k ∈ Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b), sup_v k := by
          intro B
          let B' : Finset V := B.filter fun b => b ≠ v ∧ T.rel v b ∧ 0 ≤ localDemand T w p h v b
          have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
          have hdem_eq : ∑ b ∈ B, dem_v b = ∑ b ∈ B', localDemand T w p h v b := by
            have h1 : ∑ b ∈ B, dem_v b = ∑ b ∈ B', dem_v b := by
              symm
              refine Finset.sum_subset hB'_sub fun b hb hbnot => ?_
              dsimp only [dem_v]
              by_cases h1 : b ≠ v ∧ T.rel v b
              · have hneg : ¬ (0 ≤ localDemand T w p h v b) := fun hpos =>
                  hbnot (Finset.mem_filter.mpr ⟨hb, h1.1, h1.2, hpos⟩)
                rw [ite_eq_left h1, max_eq_right (le_of_not_ge hneg)]
              · rw [ite_eq_right h1]
            rw [h1]
            refine Finset.sum_congr rfl fun b hb => ?_
            rcases (Finset.mem_filter.mp hb).2 with ⟨h1, h2, h3⟩
            simp [dem_v, h1, h2, max_eq_left h3]
          have hnbh_sub : Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B', T.rel b k) ⊆
              Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b) := by
            intro k hk
            rcases (Finset.mem_filter.mp hk).2 with ⟨hnvk, b, hb', hTbk⟩
            rcases Finset.mem_filter.mp hb' with ⟨hbB, hbv, hTvb, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, b, hbB, hnvk, hbv, hTvb, hTbk⟩
          rw [hdem_eq]
          calc ∑ b ∈ B', localDemand T w p h v b
              ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B', T.rel b k),
                  localSupply T w p h v k :=
                (hhall v).2 B' fun b hb => ⟨(Finset.mem_filter.mp hb).2.1,
                  (Finset.mem_filter.mp hb).2.2.1⟩
            _ = ∑ k ∈ Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B', T.rel b k), sup_v k :=
                Finset.sum_congr rfl fun k hk => by
                  simp [sup_v, (Finset.mem_filter.mp hk).2.1]
            _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b), sup_v k :=
                Finset.sum_le_sum_of_subset_of_nonneg hnbh_sub fun k _ _ => hsup_nn k
        obtain ⟨g, hg_nn, hg_supp, hg_sup, hg_dem⟩ :=
          weighted_bipartite_gale_hall E_v sup_v dem_v hsup_nn hdem_nn fun B => by
            refine le_trans (hhall_v B) (le_of_eq ?_)
            refine Finset.sum_congr ?_ fun _ _ => rfl
            exact Finset.ext fun k => by simp
        refine ⟨g, hg_nn, hg_supp, ?_, ?_⟩
        · intro k hnvk
          simpa [sup_v, hnvk] using hg_sup k
        · intro b hbv hTvb
          have h1 := hg_dem b
          dsimp only [dem_v] at h1
          rw [ite_eq_left ⟨hbv, hTvb⟩] at h1
          exact le_trans (le_max_left _ _) h1
      choose f1 hf1_nn hf1_supp hf1_sup hf1_dem using hex_local
      refine ⟨⟨h, f1, h_nonneg, h_supp, h_euler, hf1_nn, hf1_supp, ?_, ?_⟩, rfl⟩
      · intro i k hnik
        have hle := hf1_sup i k hnik
        rw [localSupply_eq_residual hT w p h_supp hnik] at hle
        linarith
      · intro a b hab hnba
        have hTab : T.rel a b := (hT a b hab).mpr hnba
        have hle := hf1_dem a b hab.symm hTab
        rw [localDemand_eq_residual w p h_supp h_euler a b] at hle
        linarith
  · intro v hp0 hh0
    have hha0 : ∀ a : V, h v a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => h_nonneg v u).mp hh0 a (Finset.mem_univ a)
    have hhu0 : ∀ u : V, h u v = 0 := fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h_nonneg a v).mp (by rw [← h_euler v, hh0]) u
        (Finset.mem_univ u)
    have hsup0 : ∀ k, localSupply T w p h v k = 0 := fun k => by
      simp [localSupply, hp0, hha0]
    have hdem0 : ∀ b, localDemand T w p h v b = 0 := fun b => by
      simp [localDemand, hp0, hh0, hhu0]
    exact ⟨fun k _ => by rw [hsup0 k], fun B _ => by simp [hdem0, hsup0]⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.eulerFactT2_vertex_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2_vertex_decoupling

open Classical in
/-- Single-vertex weighted Hall condition at `v₀` yields a pure Type-1 `EulerFactT2Cert`. -/
private lemma weighted_t1_hall_to_eulerFactT2Cert {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v₀ : V)
    (hHall : ∀ X : Finset V, X ⊆ strictOut T.rel v₀ →
      ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k), w k) :
    Nonempty (EulerFactT2Cert T w (fun x => if x = v₀ then 1 else 0)) := by
  let p : V → ℝ := fun x => if x = v₀ then 1 else 0
  have hdec := eulerFactT2_vertex_decoupling hT w p (fun _ _ => 0)
    (fun _ _ => le_rfl) (fun _ _ h => (h rfl).elim) (fun _ => rfl)
  obtain ⟨cert, _⟩ := hdec.1.mpr (fun v => by
    by_cases hv : v = v₀
    · subst hv
      refine ⟨fun k _ => ?_, fun B hB => ?_⟩
      · simp [localSupply, p, hw k]
      · have hBsub : B ⊆ strictOut T.rel v := fun b hb =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, (hB b hb).1, (hB b hb).2⟩
        have hfilt : Finset.univ.filter (fun k => ¬ T.rel v k ∧ ∃ b ∈ B, T.rel b k) =
            (strictIn T.rel v).filter (fun k => ∃ b ∈ B, T.rel b k) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, strictIn]
          constructor
          · rintro ⟨hnvk, b, hb, hbk⟩
            have hkv : k ≠ v := fun h => hnvk (h ▸ T.refl v)
            exact ⟨⟨hkv, (hT k v hkv).mpr hnvk⟩, b, hb, hbk⟩
          · rintro ⟨⟨hkv, hTkv⟩, b, hb, hbk⟩
            exact ⟨(hT k v hkv).mp hTkv, b, hb, hbk⟩
        rw [hfilt]
        simpa [localDemand, localSupply, p] using hHall B hBsub
    · exact hdec.2 v (by simp [p, hv]) (by simp))
  exact ⟨cert⟩

/-- Cyclic successor `i + 1 (mod L)` on `Fin L`. -/
def finNext {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩

/-- Cyclic predecessor `(i + L - 1) (mod L)` on `Fin L`. -/
def finPrev {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩

private lemma finNext_finPrev {L : ℕ} (i : Fin L) : finNext (finPrev i) = i := by
  ext
  have hi : i.1 < L := i.2
  simp only [finNext, finPrev]
  by_cases h0 : i.1 = 0
  · rw [h0, Nat.zero_add]
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (i.1 + L - 1) % L = i.1 - 1 := by
      have : i.1 + L - 1 = (i.1 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma finPrev_finNext {L : ℕ} (i : Fin L) : finPrev (finNext i) = i := by
  ext
  have hi : i.1 < L := i.2
  simp only [finNext, finPrev]
  by_cases hlast : i.1 + 1 = L
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.1 + 1 + L - 1 = i.1 + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma finNext_injective {L : ℕ} : Function.Injective (@finNext L) :=
  Function.LeftInverse.injective finPrev_finNext

/-- **`D_sink` Directed Cycle Closure (`sinkArcCycle_weighted_eulerFactT2`):**
any simple directed cycle `cyc : Fin L ↪ V` (`2 ≤ L`) whose arcs `(u, v)` satisfy
`N^+(u) ∩ N^+(v) = ∅` gives a weight-independent pure-Type-2 (`f1 = 0`) `EulerFactT2Cert` for
every real weight `w ≥ 0`. -/
theorem sinkArcCycle_weighted_eulerFactT2 {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {L : ℕ} (hL : 2 ≤ L) (cyc : Fin L ↪ V)
    (harc : ∀ i : Fin L, T.rel (cyc i) (cyc (finNext i)))
    (hdsink : ∀ i : Fin L, ∀ x : V,
      x ≠ cyc i → x ≠ cyc (finNext i) → T.rel (cyc i) x → ¬ T.rel (cyc (finNext i)) x) :
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p) := by
  classical
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : V → ℝ := fun v => if ∃ i : Fin L, cyc i = v then (1 : ℝ) / L else 0
  let h : V → V → ℝ := fun u v =>
    if ∃ i : Fin L, cyc i = u ∧ cyc (finNext i) = v then (1 : ℝ) / L else 0
  have hp_nn : ∀ v, 0 ≤ p v := fun v => by dsimp only [p]; split_ifs <;> positivity
  have hp_sum : ∑ v : V, p v = 1 := by
    have h1 : ∑ v : V, p v = ∑ v ∈ Finset.univ.image cyc, ((1 : ℝ) / L) := by
      rw [Finset.sum_image (fun _ _ _ _ h => cyc.injective h)]
      have h2 : ∑ v : V, p v = ∑ v ∈ Finset.univ.filter (fun v => ∃ i : Fin L, cyc i = v),
          ((1 : ℝ) / L) := by
        rw [Finset.sum_filter]
      rw [h2]
      have hset : Finset.univ.filter (fun v => ∃ i : Fin L, cyc i = v) = Finset.univ.image cyc := by
        ext v; simp
      rw [hset, Finset.sum_image (fun _ _ _ _ h => cyc.injective h)]
    rw [h1, Finset.sum_const, Finset.card_image_of_injective _ cyc.injective, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hh_nn : ∀ u a, 0 ≤ h u a := fun u a => by dsimp only [h]; split_ifs <;> positivity
  have hh_supp : ∀ u a, h u a ≠ 0 → u ≠ a ∧ T.rel u a := by
    intro u a hne
    dsimp only [h] at hne
    split_ifs at hne with hex
    · rcases hex with ⟨i, rfl, rfl⟩
      have hne_i : i ≠ finNext i := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [finNext] at hval
        have hi : i.1 < L := i.2
        by_cases hlast : i.1 + 1 = L
        · rw [hlast, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      exact ⟨fun hEq => hne_i (cyc.injective hEq), harc i⟩
    · exact (hne rfl).elim
  have hh_out : ∀ v : V, ∑ a : V, h v a = p v := by
    intro v
    by_cases hex : ∃ i : Fin L, cyc i = v
    · rcases hex with ⟨i, rfl⟩
      have hsum : ∑ a : V, h (cyc i) a = (1 : ℝ) / L := by
        rw [Finset.sum_eq_single (cyc (finNext i))]
        · simp only [h]; rw [ite_eq_left ⟨i, rfl, rfl⟩]
        · intro a _ hne
          dsimp only [h]
          split_ifs with h2
          · rcases h2 with ⟨j, hj, hja⟩
            have hij : j = i := cyc.injective hj
            subst hij; exact (hne hja.symm).elim
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]; simp only [p]; rw [ite_eq_left ⟨i, rfl⟩]
    · have hsum : ∑ a : V, h v a = 0 := Finset.sum_eq_zero fun a _ => by
        dsimp only [h]
        split_ifs with h2
        · rcases h2 with ⟨i, hi, _⟩; exact (hex ⟨i, hi⟩).elim
        · rfl
      rw [hsum]; simp [p, hex]
  have hh_in : ∀ v : V, ∑ u : V, h u v = p v := by
    intro v
    by_cases hex : ∃ i : Fin L, cyc i = v
    · rcases hex with ⟨i, rfl⟩
      have hsum : ∑ u : V, h u (cyc i) = (1 : ℝ) / L := by
        rw [Finset.sum_eq_single (cyc (finPrev i))]
        · simp only [h]; rw [ite_eq_left ⟨finPrev i, rfl, by rw [finNext_finPrev]⟩]
        · intro u _ hne
          dsimp only [h]
          split_ifs with h2
          · rcases h2 with ⟨j, hju, hji⟩
            have hj : finNext j = i := cyc.injective hji
            have hj' : j = finPrev i := by rw [← hj, finPrev_finNext]
            subst hj'; exact (hne hju.symm).elim
          · rfl
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]; simp only [p]; rw [ite_eq_left ⟨i, rfl⟩]
    · have hsum : ∑ u : V, h u v = 0 := Finset.sum_eq_zero fun u _ => by
        dsimp only [h]
        split_ifs with h2
        · rcases h2 with ⟨i, _, hi⟩; exact (hex ⟨finNext i, hi⟩).elim
        · rfl
      rw [hsum]; simp [p, hex]
  refine ⟨p, hp_nn, hp_sum, ⟨⟨h, fun _ _ _ => 0, hh_nn, hh_supp,
    fun i => by rw [hh_out i, hh_in i], fun _ _ _ => le_rfl, fun _ _ _ h0 => (h0 rfl).elim,
    ?_, ?_⟩⟩⟩
  · intro i k _
    simp only [Finset.sum_const_zero, zero_add]
    calc (∑ a : V, if a ≠ k ∧ T.rel a k then h i a * w k else 0)
        ≤ ∑ a : V, h i a * w k := Finset.sum_le_sum fun a _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hh_nn i a) (hw k)
      _ = (∑ a : V, h i a) * w k := (Finset.sum_mul _ _ _).symm
      _ = p i * w k := by rw [hh_out i]
  · intro a b hab hnba
    simp only [Finset.sum_const_zero, zero_add]
    have hTab : T.rel a b := (hT a b hab).mpr hnba
    by_cases hex : ∃ i : Fin L, cyc i = a
    · rcases hex with ⟨i, rfl⟩
      have hpa : p (cyc i) = (1 : ℝ) / L := by simp only [p]; rw [ite_eq_left ⟨i, rfl⟩]
      let u := cyc (finPrev i)
      have hu_arc : T.rel u (cyc i) := by simpa [u, finNext_finPrev] using harc (finPrev i)
      have hnu : ¬ T.rel u b := by
        by_cases hbu : b = u
        · subst hbu
          exact ((hT u (cyc i) hab.symm).mp hu_arc hTab).elim
        · intro hub
          have hds := hdsink (finPrev i) b hbu
          rw [finNext_finPrev] at hds
          exact hds hab.symm hub hTab
      have hle : (if ¬ T.rel u b then h u (cyc i) * w b else 0) ≤
          ∑ j : V, if ¬ T.rel j b then h j (cyc i) * w b else 0 :=
        Finset.single_le_sum (f := fun j => if ¬ T.rel j b then h j (cyc i) * w b else 0)
          (fun j _ => by
            by_cases hjb : ¬ T.rel j b
            · rw [ite_eq_left hjb]; exact mul_nonneg (hh_nn j (cyc i)) (hw b)
            · rw [ite_eq_right hjb])
          (Finset.mem_univ u)
      have hval : h u (cyc i) = (1 : ℝ) / L := by
        simp only [h]; rw [ite_eq_left ⟨finPrev i, rfl, by rw [finNext_finPrev]⟩]
      rw [ite_eq_left hnu, hval] at hle
      rw [hpa]; exact hle
    · have hpa : p a = 0 := by simp [p, hex]
      rw [hpa, zero_mul]
      exact Finset.sum_nonneg fun j _ => by
        by_cases hjb : ¬ T.rel j b
        · rw [ite_eq_left hjb]; exact mul_nonneg (hh_nn j a) (hw b)
        · rw [ite_eq_right hjb]

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.sinkArcCycle_weighted_eulerFactT2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinkArcCycle_weighted_eulerFactT2

/-- Transport an `EulerFactT2Cert` along a relation equivalence `e : V₁ ≃ V₂`. -/
private lemma eulerFactT2Cert_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {T₁ : ReflRel V₁} {T₂ : ReflRel V₂} (e : V₁ ≃ V₂)
    (he : ∀ u v : V₁, T₁.rel u v ↔ T₂.rel (e u) (e v))
    {w₁ p₁ : V₁ → ℝ} {w₂ p₂ : V₂ → ℝ}
    (hw : ∀ u : V₁, w₁ u = w₂ (e u)) (hp : ∀ u : V₁, p₁ u = p₂ (e u))
    (cert : EulerFactT2Cert T₂ w₂ p₂) :
    Nonempty (EulerFactT2Cert T₁ w₁ p₁) := by
  classical
  refine ⟨⟨fun u a => cert.h (e u) (e a), fun i k b => cert.f1 (e i) (e k) (e b),
    fun u a => cert.h_nonneg (e u) (e a), ?_, ?_,
    fun i k b => cert.f1_nonneg (e i) (e k) (e b), ?_, ?_, ?_⟩⟩
  · intro u a hne
    obtain ⟨h1, h2⟩ := cert.h_supp (e u) (e a) hne
    exact ⟨fun hEq => h1 (congrArg e hEq), (he u a).mpr h2⟩
  · intro i
    have h1 := Equiv.sum_comp e (fun a => cert.h (e i) a)
    have h2 := Equiv.sum_comp e (fun u => cert.h u (e i))
    rw [h1, h2, cert.h_euler (e i)]
  · intro i k b hne
    obtain ⟨h1, h2, h3, h4⟩ := cert.f1_supp (e i) (e k) (e b) hne
    exact ⟨fun h => h1 ((he i k).mp h), fun hEq => h2 (congrArg e hEq),
      (he i b).mpr h3, (he b k).mpr h4⟩
  · intro i k hnik
    have hnik' : ¬ T₂.rel (e i) (e k) := fun h => hnik ((he i k).mpr h)
    have h1 : (∑ b : V₁, cert.f1 (e i) (e k) (e b)) = ∑ b : V₂, cert.f1 (e i) (e k) b :=
      Equiv.sum_comp e (fun b => cert.f1 (e i) (e k) b)
    have h2 : (∑ a : V₁, if a ≠ k ∧ T₁.rel a k then cert.h (e i) (e a) * w₁ k else 0) =
        ∑ a : V₂, if a ≠ e k ∧ T₂.rel a (e k) then cert.h (e i) a * w₂ (e k) else 0 := by
      rw [← Equiv.sum_comp e (fun a => if a ≠ e k ∧ T₂.rel a (e k) then
        cert.h (e i) a * w₂ (e k) else 0)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hne_iff : (a ≠ k) ↔ (e a ≠ e k) := not_congr e.injective.eq_iff.symm
      rw [hw k]
      by_cases hcond : a ≠ k ∧ T₁.rel a k
      · have hcond' : e a ≠ e k ∧ T₂.rel (e a) (e k) :=
          ⟨hne_iff.mp hcond.1, (he a k).mp hcond.2⟩
        rw [ite_eq_left hcond, ite_eq_left hcond']
      · have hcond' : ¬ (e a ≠ e k ∧ T₂.rel (e a) (e k)) := fun hc =>
          hcond ⟨hne_iff.mpr hc.1, (he a k).mpr hc.2⟩
        rw [ite_eq_right hcond, ite_eq_right hcond']
    rw [h1, h2, hp i, hw k]
    exact cert.supply_le (e i) (e k) hnik'
  · intro a b hab hnba
    have hab' : e a ≠ e b := fun h => hab (e.injective h)
    have hnba' : ¬ T₂.rel (e b) (e a) := fun h => hnba ((he b a).mpr h)
    have h1 : (∑ k : V₁, cert.f1 (e a) (e k) (e b)) = ∑ k : V₂, cert.f1 (e a) k (e b) :=
      Equiv.sum_comp e (fun k => cert.f1 (e a) k (e b))
    have h2 : (∑ i : V₁, if ¬ T₁.rel i b then cert.h (e i) (e a) * w₁ b else 0) =
        ∑ i : V₂, if ¬ T₂.rel i (e b) then cert.h i (e a) * w₂ (e b) else 0 := by
      rw [← Equiv.sum_comp e (fun i => if ¬ T₂.rel i (e b) then cert.h i (e a) * w₂ (e b) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw b]
      by_cases hc : ¬ T₁.rel i b
      · have hc' : ¬ T₂.rel (e i) (e b) := fun h => hc ((he i b).mpr h)
        rw [ite_eq_left hc, ite_eq_left hc']
      · have hc' : ¬ ¬ T₂.rel (e i) (e b) := fun h => hc (fun h' => h ((he i b).mp h'))
        rw [ite_eq_right hc, ite_eq_right hc']
    rw [h1, h2, hp a, hw b]
    exact cert.demand_ge (e a) (e b) hab' hnba'

/-- Lexicographic / module substitution `Q[M_j]` of reflexive relations. -/
def lexTournament {Q : Type*} [DecidableEq Q] {M : Q → Type*}
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j)) : ReflRel (Σ j, M j) where
  rel x y :=
    match x, y with
    | ⟨j₁, x₁⟩, ⟨j₂, x₂⟩ =>
      if h : j₁ = j₂ then (TM j₂).rel (h ▸ x₁) x₂ else TQ.rel j₁ j₂
  refl x := by
    cases x with
    | mk j x => simp [(TM j).refl x]

/-- **Unconditional Lexicographic Closure (`eulerFactT2_lexProduct_closure`):**
for any lexicographic substitution `T = Q[M_j]` of tournaments with arbitrary weights `w ≥ 0`,
an `EulerFactT2Cert` on `(Q, W)` and each active module `M_j` lifts unconditionally to `(T, w)`. -/
theorem eulerFactT2_lexProduct_closure
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)] [∀ j, Nonempty (M j)]
    (TQ : ReflRel Q) (hTQ : IsTournament TQ) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (pQ : Q → ℝ) (hpQ : ∀ j, 0 ≤ pQ j) (hsumQ : ∑ j : Q, pQ j = 1)
    (cQ : EulerFactT2Cert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (cM : ∀ j : Q, 0 < pQ j → ∃ pj : M j → ℝ,
      (∀ x, 0 ≤ pj x) ∧ (∑ x : M j, pj x = 1) ∧
      Nonempty (EulerFactT2Cert (TM j) (fun x => w ⟨j, x⟩) pj)) :
    ∃ p : (Σ j, M j) → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x : Σ j, M j, p x = 1) ∧
      Nonempty (EulerFactT2Cert (lexTournament TQ TM) w p) := by
  classical
  let W : Q → ℝ := fun j => ∑ x : M j, w ⟨j, x⟩
  have hW_nn : ∀ j : Q, 0 ≤ W j := fun j => Finset.sum_nonneg fun x _ => hw ⟨j, x⟩
  have hW_zero : ∀ j : Q, W j = 0 → ∀ x : M j, w ⟨j, x⟩ = 0 := fun j h0 x =>
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hw ⟨j, y⟩).mp h0 x (Finset.mem_univ x)
  have hex_mod : ∀ j : Q, ∃ pj : M j → ℝ,
      (∀ x, 0 ≤ pj x) ∧ (∑ x : M j, pj x = 1) ∧
      (0 < pQ j → Nonempty (EulerFactT2Cert (TM j) (fun x => w ⟨j, x⟩) pj)) := by
    intro j
    by_cases hpos : 0 < pQ j
    · obtain ⟨pj, hpj_nn, hpj_sum, hcert⟩ := cM j hpos
      exact ⟨pj, hpj_nn, hpj_sum, fun _ => hcert⟩
    · obtain ⟨x₀⟩ := (inferInstance : Nonempty (M j))
      refine ⟨fun x => if x = x₀ then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num,
        by simp, fun h => (hpos h).elim⟩
  choose pm hpm_nn hpm_sum hpm_cert using hex_mod
  let hm : ∀ j : Q, M j → M j → ℝ := fun j x y =>
    if h : 0 < pQ j then (Classical.choice (hpm_cert j h)).h x y else 0
  let f1m : ∀ j : Q, M j → M j → M j → ℝ := fun j x k b =>
    if h : 0 < pQ j then (Classical.choice (hpm_cert j h)).f1 x k b else 0
  let p : (Σ j, M j) → ℝ := fun x => pQ x.1 * pm x.1 x.2
  let h : (Σ j, M j) → (Σ j, M j) → ℝ := fun x y =>
    if eq : x.1 = y.1 then pQ x.1 * hm x.1 x.2 (eq.symm ▸ y.2)
    else pm x.1 x.2 * cQ.h x.1 y.1 * pm y.1 y.2
  let f1 : (Σ j, M j) → (Σ j, M j) → (Σ j, M j) → ℝ := fun x k b =>
    if eq1 : x.1 = k.1 then
      if eq2 : x.1 = b.1 then pQ x.1 * f1m x.1 x.2 (eq1.symm ▸ k.2) (eq2.symm ▸ b.2)
      else 0
    else if k.1 = b.1 ∨ x.1 = b.1 then 0
    else if W k.1 = 0 ∨ W b.1 = 0 then 0
    else pm x.1 x.2 * (w k / W k.1) * (w b / W b.1) * cQ.f1 x.1 k.1 b.1
  have hp_nn : ∀ x, 0 ≤ p x := fun x => mul_nonneg (hpQ x.1) (hpm_nn x.1 x.2)
  have hp_sum : ∑ x : Σ j, M j, p x = 1 := by
    rw [Fintype.sum_sigma]
    calc ∑ j : Q, ∑ x : M j, pQ j * pm j x
        = ∑ j : Q, pQ j * ∑ x : M j, pm j x :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Q, pQ j := by simp [hpm_sum]
      _ = 1 := hsumQ
  have hhm_nn : ∀ j x y, 0 ≤ hm j x y := fun j x y => by
    dsimp only [hm]; split_ifs with hp
    · exact (Classical.choice (hpm_cert j hp)).h_nonneg x y
    · exact le_rfl
  have hf1m_nn : ∀ j x k b, 0 ≤ f1m j x k b := fun j x k b => by
    dsimp only [f1m]; split_ifs with hp
    · exact (Classical.choice (hpm_cert j hp)).f1_nonneg x k b
    · exact le_rfl
  have h_nn : ∀ x y, 0 ≤ h x y := by
    rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
    dsimp only [h]
    split_ifs with heq
    · exact mul_nonneg (hpQ j₁) (hhm_nn j₁ x₁ _)
    · exact mul_nonneg (mul_nonneg (hpm_nn j₁ x₁) (cQ.h_nonneg j₁ j₂)) (hpm_nn j₂ x₂)
  have hite_nn : ∀ (P : Prop) [Decidable P] (u v z : Σ j, M j),
      0 ≤ (if P then h u v * w z else 0) := fun P _ u v z => by
    by_cases hP : P
    · simp only [hP, ↓reduceIte]; exact mul_nonneg (h_nn u v) (hw z)
    · simp only [hP, ↓reduceIte]; exact le_rfl
  have h_supp : ∀ x y, h x y ≠ 0 → x ≠ y ∧ (lexTournament TQ TM).rel x y := by
    rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ hne
    dsimp only [h] at hne
    by_cases heq : j₁ = j₂
    · subst heq
      simp only [↓reduceDIte] at hne
      have hppos : 0 < pQ j₁ := lt_of_le_of_ne (hpQ j₁) (fun h0 => hne (by simp [← h0]))
      have hm_ne : (Classical.choice (hpm_cert j₁ hppos)).h x₁ x₂ ≠ 0 := by
        intro h0; apply hne; simp [hm, hppos, h0]
      obtain ⟨hxne, hrel⟩ := (Classical.choice (hpm_cert j₁ hppos)).h_supp x₁ x₂ hm_ne
      exact ⟨fun hEq => hxne (by cases hEq; rfl), by simpa [lexTournament] using hrel⟩
    · simp only [heq, ↓reduceDIte] at hne
      have hcQ_ne : cQ.h j₁ j₂ ≠ 0 := fun h0 => hne (by simp [h0])
      obtain ⟨_, hrel⟩ := cQ.h_supp j₁ j₂ hcQ_ne
      exact ⟨fun hEq => heq (congrArg Sigma.fst hEq), by simp [lexTournament, heq, hrel]⟩
  have h_euler : ∀ x, ∑ y : Σ j, M j, h x y = ∑ u : Σ j, M j, h u x := by
    rintro ⟨j, x⟩
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    have hsplit_out : (∑ j' : Q, ∑ y : M j', h ⟨j, x⟩ ⟨j', y⟩) =
        pQ j * (∑ y : M j, hm j x y) + pm j x * ∑ j' : Q, cQ.h j j' := by
      have hterm : ∀ j' : Q, (∑ y : M j', h ⟨j, x⟩ ⟨j', y⟩) =
          (if j' = j then pQ j * ∑ y : M j, hm j x y else 0) + pm j x * cQ.h j j' := by
        intro j'
        by_cases heq : j' = j
        · subst heq
          have hc0 : cQ.h j' j' = 0 := by
            by_contra hne; exact (cQ.h_supp j' j' hne).1 rfl
          simp only [↓reduceIte, hc0, mul_zero, add_zero]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by simp [h]
        · have hne : j ≠ j' := Ne.symm heq
          simp only [heq, ↓reduceIte, zero_add]
          calc ∑ y : M j', h ⟨j, x⟩ ⟨j', y⟩
              = ∑ y : M j', (pm j x * cQ.h j j') * pm j' y :=
                Finset.sum_congr rfl fun y _ => by simp [h, hne]
            _ = pm j x * cQ.h j j' * ∑ y : M j', pm j' y := (Finset.mul_sum _ _ _).symm
            _ = pm j x * cQ.h j j' := by rw [hpm_sum j', mul_one]
      rw [Finset.sum_congr rfl fun j' _ => hterm j', Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hsplit_in : (∑ j' : Q, ∑ u : M j', h ⟨j', u⟩ ⟨j, x⟩) =
        pQ j * (∑ u : M j, hm j u x) + pm j x * ∑ j' : Q, cQ.h j' j := by
      have hterm : ∀ j' : Q, (∑ u : M j', h ⟨j', u⟩ ⟨j, x⟩) =
          (if j' = j then pQ j * ∑ u : M j, hm j u x else 0) + pm j x * cQ.h j' j := by
        intro j'
        by_cases heq : j' = j
        · subst heq
          have hc0 : cQ.h j' j' = 0 := by
            by_contra hne; exact (cQ.h_supp j' j' hne).1 rfl
          simp only [↓reduceIte, hc0, mul_zero, add_zero]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by simp [h]
        · simp only [heq, ↓reduceIte, zero_add]
          calc ∑ u : M j', h ⟨j', u⟩ ⟨j, x⟩
              = ∑ u : M j', (pm j x * cQ.h j' j) * pm j' u :=
                Finset.sum_congr rfl fun u _ => by simp [h, heq]; ring
            _ = pm j x * cQ.h j' j * ∑ u : M j', pm j' u := (Finset.mul_sum _ _ _).symm
            _ = pm j x * cQ.h j' j := by rw [hpm_sum j', mul_one]
      rw [Finset.sum_congr rfl fun j' _ => hterm j', Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.mul_sum]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsplit_out, hsplit_in, cQ.h_euler j]
    congr 1
    by_cases hppos : 0 < pQ j
    · simp only [hm, hppos, ↓reduceDIte, (Classical.choice (hpm_cert j hppos)).h_euler x]
    · have hp0 : pQ j = 0 := le_antisymm (le_of_not_gt hppos) (hpQ j)
      simp [hp0]
  have hf1_nn : ∀ x k b, 0 ≤ f1 x k b := by
    rintro ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩
    dsimp only [f1]
    split_ifs with e1 e2 _ _
    · exact mul_nonneg (hpQ j) (hf1m_nn j x _ _)
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hpm_nn j x)
        (div_nonneg (hw ⟨j'', k⟩) (hW_nn j'')))
        (div_nonneg (hw ⟨j', b⟩) (hW_nn j'))) (cQ.f1_nonneg j j'' j')
  have hf1_supp : ∀ x k b, f1 x k b ≠ 0 →
      ¬ (lexTournament TQ TM).rel x k ∧ b ≠ x ∧
      (lexTournament TQ TM).rel x b ∧ (lexTournament TQ TM).rel b k := by
    rintro ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩ hne
    dsimp only [f1] at hne
    by_cases e1 : j = j''
    · subst e1
      by_cases e2 : j = j'
      · subst e2
        simp only [↓reduceDIte] at hne
        have hppos : 0 < pQ j := lt_of_le_of_ne (hpQ j) (fun h0 => hne (by simp [← h0]))
        have hm_ne : (Classical.choice (hpm_cert j hppos)).f1 x k b ≠ 0 := fun h0 =>
          hne (by simp [f1m, hppos, h0])
        obtain ⟨h1, h2, h3, h4⟩ := (Classical.choice (hpm_cert j hppos)).f1_supp x k b hm_ne
        exact ⟨by simpa [lexTournament] using h1, fun hEq => h2 (by cases hEq; rfl),
          by simpa [lexTournament] using h3, by simpa [lexTournament] using h4⟩
      · simp [e2] at hne
    · simp only [e1, ↓reduceDIte] at hne
      by_cases hkb : j'' = j' ∨ j = j'
      · simp [hkb] at hne
      · push Not at hkb
        by_cases hW0 : W j'' = 0 ∨ W j' = 0
        · simp [hkb.1, hkb.2, hW0] at hne
        · simp only [hkb.1, hkb.2, or_self, ↓reduceIte, hW0] at hne
          have hQ_ne : cQ.f1 j j'' j' ≠ 0 := fun h0 => hne (by simp [h0])
          obtain ⟨h1, h2, h3, h4⟩ := cQ.f1_supp j j'' j' hQ_ne
          exact ⟨by simp [lexTournament, e1, h1],
            fun hEq => hkb.2 (congrArg Sigma.fst hEq).symm,
            by simp [lexTournament, hkb.2, h3],
            by simp [lexTournament, Ne.symm hkb.1, h4]⟩
  have hsup_le : ∀ x k, ¬ (lexTournament TQ TM).rel x k →
      (∑ b : Σ j, M j, f1 x k b) +
        (∑ a : Σ j, M j, if a ≠ k ∧ (lexTournament TQ TM).rel a k then h x a * w k else 0) ≤
      p x * w k := by
    rintro ⟨j, x⟩ ⟨j'', k⟩ hnxk
    by_cases ej : j = j''
    · subst ej
      have hnxk_m : ¬ (TM j).rel x k := by simpa [lexTournament] using hnxk
      have hf1_eq : (∑ b : Σ j', M j', f1 ⟨j, x⟩ ⟨j, k⟩ b) =
          pQ j * ∑ b : M j, f1m j x k b := by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun b _ => by simp [f1]
        · intro j' _ hj'; refine Finset.sum_eq_zero fun b _ => by simp [f1, Ne.symm hj']
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hh_eq : (∑ a : Σ j', M j',
          if a ≠ ⟨j, k⟩ ∧ (lexTournament TQ TM).rel a ⟨j, k⟩ then h ⟨j, x⟩ a * w ⟨j, k⟩ else 0) =
          pQ j * ∑ a : M j, if a ≠ k ∧ (TM j).rel a k then hm j x a * w ⟨j, k⟩ else 0 := by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun a _ => by
            simp only [lexTournament, ↓reduceDIte, ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and, h]
            split_ifs <;> ring
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases hcond : (⟨j', a⟩ : Σ q, M q) ≠ ⟨j, k⟩ ∧
              (lexTournament TQ TM).rel ⟨j', a⟩ ⟨j, k⟩
          · rw [ite_eq_left hcond]
            have hT_j'j : TQ.rel j' j := by simpa [lexTournament, hj'] using hcond.2
            have hnT_jj' : ¬ TQ.rel j j' := (hTQ j' j hj').mp hT_j'j
            have hcQ0 : cQ.h j j' = 0 := by
              by_contra hne; exact hnT_jj' (cQ.h_supp j j' hne).2
            simp [h, Ne.symm hj', hcQ0]
          · rw [ite_eq_right hcond]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hf1_eq, hh_eq]
      by_cases hppos : 0 < pQ j
      · have hcm := (Classical.choice (hpm_cert j hppos)).supply_le x k hnxk_m
        have hmul := mul_le_mul_of_nonneg_left hcm (le_of_lt hppos)
        simp only [hm, f1m, hppos, ↓reduceDIte]
        dsimp only [p]
        linarith
      · have hp0 : pQ j = 0 := le_antisymm (le_of_not_gt hppos) (hpQ j)
        simp [p, hp0]
    · have hnxk_Q : ¬ TQ.rel j j'' := by simpa [lexTournament, ej] using hnxk
      by_cases hWj'' : W j'' = 0
      · have hwk0 : w ⟨j'', k⟩ = 0 := hW_zero j'' hWj'' k
        have hf1_0 : (∑ b : Σ j', M j', f1 ⟨j, x⟩ ⟨j'', k⟩ b) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [f1, ej, hWj'']
        simp [hf1_0, hwk0]
      · have hf1_le : (∑ b : Σ j', M j', f1 ⟨j, x⟩ ⟨j'', k⟩ b) ≤
            pm j x * (w ⟨j'', k⟩ / W j'') * ∑ j' : Q, cQ.f1 j j'' j' := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_le_sum fun j' _ => ?_
          by_cases hbad : j'' = j' ∨ j = j' ∨ W j' = 0
          · have hzero : (∑ b : M j', f1 ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              dsimp only [f1]
              rcases hbad with h1 | h2 | h3
              · simp only [ej, ↓reduceDIte]; simp only [h1, true_or, ↓reduceIte]
              · simp only [ej, ↓reduceDIte]; simp only [h2, or_true, ↓reduceIte]
              · simp [ej, h3]
            rw [hzero]
            exact mul_nonneg (mul_nonneg (hpm_nn j x) (div_nonneg (hw ⟨j'', k⟩) (hW_nn j'')))
              (cQ.f1_nonneg j j'' j')
          · push Not at hbad
            refine le_of_eq ?_
            calc ∑ b : M j', f1 ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩
                = ∑ b : M j', (pm j x * (w ⟨j'', k⟩ / W j'') * cQ.f1 j j'' j' / W j') *
                    w ⟨j', b⟩ :=
                  Finset.sum_congr rfl fun b _ => by
                    simp only [f1, ej, hbad.1, hbad.2.1, hWj'', hbad.2.2, or_self, ↓reduceDIte,
                      ↓reduceIte]
                    ring
              _ = pm j x * (w ⟨j'', k⟩ / W j'') * cQ.f1 j j'' j' / W j' * W j' :=
                  (Finset.mul_sum _ _ _).symm
              _ = pm j x * (w ⟨j'', k⟩ / W j'') * cQ.f1 j j'' j' :=
                  div_mul_cancel₀ _ hbad.2.2
        have hh_eq : (∑ a : Σ j', M j',
            if a ≠ ⟨j'', k⟩ ∧ (lexTournament TQ TM).rel a ⟨j'', k⟩ then
              h ⟨j, x⟩ a * w ⟨j'', k⟩ else 0) =
            pm j x * (w ⟨j'', k⟩ / W j'') *
              (∑ j' : Q, if j' ≠ j'' ∧ TQ.rel j' j'' then cQ.h j j' * W j'' else 0) := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          by_cases h1 : j' = j
          · subst h1
            simp only [lexTournament, ej, ↓reduceDIte, hnxk_Q, and_false, ↓reduceIte,
              Finset.sum_const_zero, mul_zero]
          · by_cases h2 : j' = j''
            · subst h2
              have hcond : ¬ TQ.rel j j' := hnxk_Q
              have hc0 : cQ.h j j' = 0 := by
                by_contra hne; exact hcond (cQ.h_supp j j' hne).2
              simp [h, ej, hc0]
            · simp only [lexTournament, h2, ↓reduceDIte, ne_eq, Sigma.mk.injEq, false_and,
                not_false_eq_true, true_and, h, Ne.symm h1]
              by_cases hT : TQ.rel j' j''
              · simp only [hT, ↓reduceIte]
                calc ∑ a : M j', pm j x * cQ.h j j' * pm j' a * w ⟨j'', k⟩
                    = (pm j x * cQ.h j j' * w ⟨j'', k⟩) * ∑ a : M j', pm j' a := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
                  _ = pm j x * cQ.h j j' * w ⟨j'', k⟩ := by rw [hpm_sum j', mul_one]
                  _ = pm j x * (w ⟨j'', k⟩ / W j'') * (cQ.h j j' * W j'') := by
                      field_simp [hWj'']
              · simp [hT]
        have hQsup := cQ.supply_le j j'' hnxk_Q
        have hfac_nn : 0 ≤ pm j x * (w ⟨j'', k⟩ / W j'') :=
          mul_nonneg (hpm_nn j x) (div_nonneg (hw ⟨j'', k⟩) (hW_nn j''))
        have hmul := mul_le_mul_of_nonneg_left hQsup hfac_nn
        have hrhs : pm j x * (w ⟨j'', k⟩ / W j'') * (pQ j * W j'') = p ⟨j, x⟩ * w ⟨j'', k⟩ := by
          dsimp only [p]; field_simp [hWj'']
        rw [hh_eq]
        linarith
  have hdem_ge : ∀ a b, a ≠ b → ¬ (lexTournament TQ TM).rel b a →
      p a * w b ≤ (∑ k : Σ j, M j, f1 a k b) +
        (∑ i : Σ j, M j, if ¬ (lexTournament TQ TM).rel i b then h i a * w b else 0) := by
    rintro ⟨j, x⟩ ⟨j', b⟩ hab hnba
    by_cases ej : j = j'
    · subst ej
      have hab_m : x ≠ b := fun hEq => hab (by rw [hEq])
      have hnba_m : ¬ (TM j).rel b x := by simpa [lexTournament] using hnba
      have hf1_eq : (∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j, b⟩) =
          pQ j * ∑ k : M j, f1m j x k b := by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => by simp [f1]
        · intro j'' _ hj''; refine Finset.sum_eq_zero fun k _ => by simp [f1, Ne.symm hj'']
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hh_ge : pQ j * (∑ i : M j, if ¬ (TM j).rel i b then hm j i x * w ⟨j, b⟩ else 0) ≤
          ∑ i : Σ j'', M j'',
            if ¬ (lexTournament TQ TM).rel i ⟨j, b⟩ then h i ⟨j, x⟩ * w ⟨j, b⟩ else 0 := by
        rw [Fintype.sum_sigma]
        have hsing := Finset.single_le_sum
          (f := fun j'' : Q => ∑ i : M j'',
            if ¬ (lexTournament TQ TM).rel ⟨j'', i⟩ ⟨j, b⟩ then
              h ⟨j'', i⟩ ⟨j, x⟩ * w ⟨j, b⟩ else 0)
          (fun j'' _ => Finset.sum_nonneg fun i _ => hite_nn _ _ _ _)
          (Finset.mem_univ j)
        refine le_trans ?_ hsing
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
        simp only [lexTournament, ↓reduceDIte, h]
        split_ifs <;> ring
      by_cases hppos : 0 < pQ j
      · have hcm := (Classical.choice (hpm_cert j hppos)).demand_ge x b hab_m hnba_m
        have hmul := mul_le_mul_of_nonneg_left hcm (le_of_lt hppos)
        simp only [hm, f1m, hppos, ↓reduceDIte] at hf1_eq hh_ge
        dsimp only [p]
        linarith
      · have hp0 : pQ j = 0 := le_antisymm (le_of_not_gt hppos) (hpQ j)
        have hnn1 : 0 ≤ ∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j, b⟩ :=
          Finset.sum_nonneg fun k _ => hf1_nn _ _ _
        have hnn2 : 0 ≤ ∑ i : Σ j'', M j'',
            if ¬ (lexTournament TQ TM).rel i ⟨j, b⟩ then h i ⟨j, x⟩ * w ⟨j, b⟩ else 0 :=
          Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
        simp only [p, hp0, zero_mul]
        linarith
    · have hnba_Q : ¬ TQ.rel j' j := by simpa [lexTournament, Ne.symm ej] using hnba
      by_cases hWj' : W j' = 0
      · have hwb0 : w ⟨j', b⟩ = 0 := hW_zero j' hWj' b
        have hnn1 : 0 ≤ ∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j', b⟩ :=
          Finset.sum_nonneg fun k _ => hf1_nn _ _ _
        have hnn2 : 0 ≤ ∑ i : Σ j'', M j'',
            if ¬ (lexTournament TQ TM).rel i ⟨j', b⟩ then h i ⟨j, x⟩ * w ⟨j', b⟩ else 0 :=
          Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
        rw [hwb0] at hnn2
        rw [hwb0, mul_zero]
        linarith
      · have hf1_eq : (∑ k : Σ j'', M j'', f1 ⟨j, x⟩ k ⟨j', b⟩) =
            pm j x * (w ⟨j', b⟩ / W j') * ∑ j'' : Q, cQ.f1 j j'' j' := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j'' _ => ?_
          by_cases h1 : j = j''
          · subst h1
            have hc0 : cQ.f1 j j j' = 0 := by
              by_contra hne; exact (cQ.f1_supp j j j' hne).1 (TQ.refl j)
            simp [f1, ej, hc0]
          · by_cases h2 : j'' = j'
            · subst h2
              have hc0 : cQ.f1 j j'' j'' = 0 := by
                by_contra hne
                have hsp := cQ.f1_supp j j'' j'' hne
                exact hsp.1 hsp.2.2.1
              simp [f1, h1, hc0]
            · by_cases hWj'' : W j'' = 0
              · have hc0 : cQ.f1 j j'' j' = 0 := by
                  by_cases hT : TQ.rel j j''
                  · by_contra hne; exact (cQ.f1_supp j j'' j' hne).1 hT
                  · have hsup := cQ.supply_le j j'' hT
                    have hWj''_sum : (∑ y : M j'', w ⟨j'', y⟩) = 0 := hWj''
                    simp only [hWj''_sum, mul_zero, ite_self, Finset.sum_const_zero,
                      add_zero] at hsup
                    have hle := Finset.single_le_sum (fun b' _ => cQ.f1_nonneg j j'' b')
                      (Finset.mem_univ j')
                    have hge := cQ.f1_nonneg j j'' j'
                    linarith
                simp [f1, h1, h2, hWj'', hc0]
              · calc ∑ k : M j'', f1 ⟨j, x⟩ ⟨j'', k⟩ ⟨j', b⟩
                    = ∑ k : M j'', (pm j x * (w ⟨j', b⟩ / W j') * cQ.f1 j j'' j' / W j'') *
                        w ⟨j'', k⟩ :=
                      Finset.sum_congr rfl fun k _ => by
                        simp only [f1, h1, h2, ej, hWj'', hWj', or_self, ↓reduceDIte, ↓reduceIte]
                        ring
                  _ = pm j x * (w ⟨j', b⟩ / W j') * cQ.f1 j j'' j' / W j'' * W j'' :=
                      (Finset.mul_sum _ _ _).symm
                  _ = pm j x * (w ⟨j', b⟩ / W j') * cQ.f1 j j'' j' :=
                      div_mul_cancel₀ _ hWj''
        have hh_ge : pm j x * (w ⟨j', b⟩ / W j') *
            (∑ j'' : Q, if ¬ TQ.rel j'' j' then cQ.h j'' j * W j' else 0) ≤
            ∑ i : Σ j'', M j'',
              if ¬ (lexTournament TQ TM).rel i ⟨j', b⟩ then h i ⟨j, x⟩ * w ⟨j', b⟩ else 0 := by
          rw [Fintype.sum_sigma, Finset.mul_sum]
          refine Finset.sum_le_sum fun j'' _ => ?_
          by_cases h1 : j'' = j
          · subst h1
            have hc0 : cQ.h j'' j'' = 0 := by
              by_contra hne; exact (cQ.h_supp j'' j'' hne).1 rfl
            simp only [hc0, zero_mul, ite_self, mul_zero]
            exact Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
          · by_cases h2 : j'' = j'
            · subst h2
              have hc0 : cQ.h j'' j = 0 := by
                by_contra hne; exact hnba_Q (cQ.h_supp j'' j hne).2
              simp only [hc0, zero_mul, ite_self, mul_zero]
              exact Finset.sum_nonneg fun i _ => hite_nn _ _ _ _
            · simp only [lexTournament, h2, ↓reduceDIte, h, h1]
              by_cases hT : ¬ TQ.rel j'' j'
              · rw [ite_eq_left hT]
                refine le_of_eq ?_
                calc pm j x * (w ⟨j', b⟩ / W j') * (cQ.h j'' j * W j')
                    = pm j x * cQ.h j'' j * w ⟨j', b⟩ := by field_simp [hWj']
                  _ = (pm j x * cQ.h j'' j * w ⟨j', b⟩) * ∑ i : M j'', pm j'' i := by
                      rw [hpm_sum j'', mul_one]
                  _ = ∑ i : M j'', pm j'' i * cQ.h j'' j * pm j x * w ⟨j', b⟩ := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                  _ = ∑ i : M j'', if ¬ TQ.rel j'' j' then
                        pm j'' i * cQ.h j'' j * pm j x * w ⟨j', b⟩ else 0 :=
                      Finset.sum_congr rfl fun i _ => (ite_eq_left hT).symm
              · simp only [ite_eq_right hT, mul_zero, Finset.sum_const_zero, le_rfl]
        have hQdem := cQ.demand_ge j j' ej hnba_Q
        have hfac_nn : 0 ≤ pm j x * (w ⟨j', b⟩ / W j') :=
          mul_nonneg (hpm_nn j x) (div_nonneg (hw ⟨j', b⟩) (hW_nn j'))
        have hmul := mul_le_mul_of_nonneg_left hQdem hfac_nn
        have hlhs : pm j x * (w ⟨j', b⟩ / W j') * (pQ j * W j') = p ⟨j, x⟩ * w ⟨j', b⟩ := by
          dsimp only [p]; field_simp [hWj']
        rw [hf1_eq]
        linarith
  exact ⟨p, hp_nn, hp_sum, ⟨⟨h, f1, h_nn, h_supp, h_euler, hf1_nn, hf1_supp, hsup_le, hdem_ge⟩⟩⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.eulerFactT2_lexProduct_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2_lexProduct_closure

end CoreInfrastructure

/-! ## Section 1: Subgroup-Kernel Non-Abelian Kemperman & ALL Vertex-Transitive Tournaments -/

section Theorem1KempermanAndVertexTransitive

/-- **Theorem 1A (`subgroupKernel_kemperman` — Subgroup-Kernel Non-Abelian Kemperman Theorem):**
in ANY group `G` (not necessarily abelian or finite) with finite subgroup `H ≤ G` (given as
`Hf : Finset G`), any finite subsets `A, B ⊆ G` containing `Hf` with `Hf · A = A`, `B · Hf = B`,
and kernel `A ∩ B⁻¹ = Hf` satisfy `|A| + |B| ≤ |A · B| + |Hf|`. -/
theorem subgroupKernel_kemperman {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) (Hf : Finset G) (hHf : ∀ g, g ∈ Hf ↔ g ∈ H)
    (A B : Finset G)
    (hHA : Hf ⊆ A) (hHB : Hf ⊆ B)
    (hLeft : ∀ h ∈ Hf, ∀ a ∈ A, h * a ∈ A)
    (hRight : ∀ b ∈ B, ∀ h ∈ Hf, b * h ∈ B)
    (hKer : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a ∈ Hf) :
    A.card + B.card ≤ (A * B).card + Hf.card := by
  have h1Hf : (1 : G) ∈ Hf := (hHf 1).mpr H.one_mem
  have hinvHf : ∀ g : G, g ∈ Hf → g⁻¹ ∈ Hf := fun g hg =>
    (hHf g⁻¹).mpr (H.inv_mem ((hHf g).mp hg))
  have hwf : WellFounded (Prod.Lex (· < · : ℕ → ℕ → Prop) (· < · : ℕ → ℕ → Prop)) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  suffices hmain : ∀ m : ℕ × ℕ, ∀ A B : Finset G,
      (2 * (A * B).card - (A.card + B.card), B.card) = m →
      Hf ⊆ A → Hf ⊆ B →
      (∀ h ∈ Hf, ∀ a ∈ A, h * a ∈ A) →
      (∀ b ∈ B, ∀ h ∈ Hf, b * h ∈ B) →
      (∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a ∈ Hf) →
      A.card + B.card ≤ (A * B).card + Hf.card by
    exact hmain _ A B rfl hHA hHB hLeft hRight hKer
  intro m
  refine hwf.induction
    (C := fun m => ∀ A B : Finset G,
      (2 * (A * B).card - (A.card + B.card), B.card) = m →
      Hf ⊆ A → Hf ⊆ B →
      (∀ h ∈ Hf, ∀ a ∈ A, h * a ∈ A) →
      (∀ b ∈ B, ∀ h ∈ Hf, b * h ∈ B) →
      (∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a ∈ Hf) →
      A.card + B.card ≤ (A * B).card + Hf.card) m ?_
  intro m ih A B hm hHA hHB hLeft hRight hKer
  have h1A : (1 : G) ∈ A := hHA h1Hf
  have h1B : (1 : G) ∈ B := hHB h1Hf
  have hA_sub : A ⊆ A * B := fun a ha => Finset.mem_mul.mpr ⟨a, ha, 1, h1B, mul_one a⟩
  have hB_sub : B ⊆ A * B := fun b hb => Finset.mem_mul.mpr ⟨1, h1A, b, hb, one_mul b⟩
  have hA_le : A.card ≤ (A * B).card := Finset.card_le_card hA_sub
  have hB_le : B.card ≤ (A * B).card := Finset.card_le_card hB_sub
  by_cases hdiff : ((A ∩ B) \ Hf).Nonempty
  · obtain ⟨x, hx⟩ := hdiff
    have hxAB : x ∈ A ∩ B := (Finset.mem_sdiff.mp hx).1
    have hxA : x ∈ A := (Finset.mem_inter.mp hxAB).1
    have hxB : x ∈ B := (Finset.mem_inter.mp hxAB).2
    have hxnot : x ∉ Hf := (Finset.mem_sdiff.mp hx).2
    let Ax : Finset G := A.image (· * x)
    let Axi : Finset G := A.image (· * x⁻¹)
    let xB : Finset G := B.image (x * ·)
    let xiB : Finset G := B.image (x⁻¹ * ·)
    have hAx_card : Ax.card = A.card := Finset.card_image_of_injective A (mul_left_injective x)
    have hAxi_card : Axi.card = A.card := Finset.card_image_of_injective A (mul_left_injective x⁻¹)
    have hxB_card : xB.card = B.card := Finset.card_image_of_injective B (mul_right_injective x)
    have hxiB_card : xiB.card = B.card := Finset.card_image_of_injective B (mul_right_injective x⁻¹)
    have hAinter_eq : (A ∩ Ax).card = (A ∩ Axi).card := by
      refine Finset.card_bij (fun y _ => y * x⁻¹) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyA, hyAx⟩
        rcases Finset.mem_image.mp hyAx with ⟨a, haA, hax⟩
        refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨y, hyA, rfl⟩⟩
        have : y * x⁻¹ = a := by rw [← hax, mul_inv_cancel_right]
        rw [this]; exact haA
      · intro y₁ _ y₂ _ hEq; exact mul_left_injective x⁻¹ hEq
      · intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzA, hzAxi⟩
        rcases Finset.mem_image.mp hzAxi with ⟨a, haA, hax⟩
        refine ⟨a, Finset.mem_inter.mpr ⟨haA, Finset.mem_image.mpr ⟨z, hzA, ?_⟩⟩, hax⟩
        rw [← hax, inv_mul_cancel_right]
    have hBinter_eq : (B ∩ xB).card = (B ∩ xiB).card := by
      refine Finset.card_bij (fun y _ => x⁻¹ * y) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyB, hyxB⟩
        rcases Finset.mem_image.mp hyxB with ⟨b, hbB, hxb⟩
        refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨y, hyB, rfl⟩⟩
        have : x⁻¹ * y = b := by rw [← hxb, inv_mul_cancel_left]
        rw [this]; exact hbB
      · intro y₁ _ y₂ _ hEq; exact mul_right_injective x⁻¹ hEq
      · intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzB, hzxiB⟩
        rcases Finset.mem_image.mp hzxiB with ⟨b, hbB, hxb⟩
        refine ⟨b, Finset.mem_inter.mpr ⟨hbB, Finset.mem_image.mpr ⟨z, hzB, ?_⟩⟩, hxb⟩
        rw [← hxb, mul_inv_cancel_left]
    have hAu : (A ∪ Ax).card + (A ∩ Ax).card = A.card + Ax.card :=
      Finset.card_union_add_card_inter A Ax
    have hBu : (B ∪ xB).card + (B ∩ xB).card = B.card + xB.card :=
      Finset.card_union_add_card_inter B xB
    let p : ℕ := (A ∪ Ax).card - A.card
    let q : ℕ := (B ∪ xB).card - B.card
    have hAleAu : A.card ≤ (A ∪ Ax).card := Finset.card_le_card Finset.subset_union_left
    have hBleBu : B.card ≤ (B ∪ xB).card := Finset.card_le_card Finset.subset_union_left
    have hp_pos : 1 ≤ p := by
      by_contra hp0
      have hcard_eq : (A ∩ Axi).card = Axi.card := by omega
      have hAxi_sub : Axi ⊆ A := by
        have hEq : A ∩ Axi = Axi :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hcard_eq.symm)
        rw [← hEq]; exact Finset.inter_subset_left
      have hxiA : x⁻¹ ∈ A := hAxi_sub (Finset.mem_image.mpr ⟨1, h1A, one_mul x⁻¹⟩)
      have hxiHf : x⁻¹ ∈ Hf := hKer x⁻¹ hxiA x hxB (inv_mul_cancel x)
      have hxHf : x ∈ Hf := by simpa using hinvHf x⁻¹ hxiHf
      exact hxnot hxHf
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have hcard_eq : (B ∩ xiB).card = xiB.card := by omega
      have hxiB_sub : xiB ⊆ B := by
        have hEq : B ∩ xiB = xiB :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hcard_eq.symm)
        rw [← hEq]; exact Finset.inter_subset_left
      have hxiB : x⁻¹ ∈ B := hxiB_sub (Finset.mem_image.mpr ⟨1, h1B, mul_one x⁻¹⟩)
      exact hxnot (hKer x hxA x⁻¹ hxiB (mul_inv_cancel x))
    by_cases hpq : q ≤ p
    · let A₁ : Finset G := A ∪ Ax
      let B₁ : Finset G := B ∩ xiB
      have hAB1_sub : A₁ * B₁ ⊆ A * B := by
        intro z hz
        rcases Finset.mem_mul.mp hz with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
        rcases Finset.mem_inter.mp hb₁ with ⟨hb₁B, hb₁xi⟩
        rcases Finset.mem_union.mp ha₁ with haA | haAx
        · exact Finset.mem_mul.mpr ⟨a₁, haA, b₁, hb₁B, rfl⟩
        · rcases Finset.mem_image.mp haAx with ⟨a, haA, rfl⟩
          rcases Finset.mem_image.mp hb₁xi with ⟨b, hbB, rfl⟩
          refine Finset.mem_mul.mpr ⟨a, haA, b, hbB, ?_⟩
          simp [mul_assoc]
      have hHA₁ : Hf ⊆ A₁ := hHA.trans Finset.subset_union_left
      have hHB₁ : Hf ⊆ B₁ := fun h hh => Finset.mem_inter.mpr ⟨hHB hh,
        Finset.mem_image.mpr ⟨x * h, hRight x hxB h hh, inv_mul_cancel_left x h⟩⟩
      have hLeft₁ : ∀ h ∈ Hf, ∀ a₁ ∈ A₁, h * a₁ ∈ A₁ := by
        intro h hh a₁ ha₁
        rcases Finset.mem_union.mp ha₁ with haA | haAx
        · exact Finset.mem_union.mpr (Or.inl (hLeft h hh a₁ haA))
        · rcases Finset.mem_image.mp haAx with ⟨a, haA, rfl⟩
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨h * a, hLeft h hh a haA, ?_⟩))
          rw [mul_assoc]
      have hRight₁ : ∀ b₁ ∈ B₁, ∀ h ∈ Hf, b₁ * h ∈ B₁ := by
        intro b₁ hb₁ h hh
        rcases Finset.mem_inter.mp hb₁ with ⟨hb₁B, hb₁xi⟩
        rcases Finset.mem_image.mp hb₁xi with ⟨b, hbB, rfl⟩
        refine Finset.mem_inter.mpr ⟨hRight (x⁻¹ * b) hb₁B h hh,
          Finset.mem_image.mpr ⟨b * h, hRight b hbB h hh, ?_⟩⟩
        rw [mul_assoc]
      have hKer₁ : ∀ a₁ ∈ A₁, ∀ b₁ ∈ B₁, a₁ * b₁ = 1 → a₁ ∈ Hf := by
        intro a₁ ha₁ b₁ hb₁ hab1
        rcases Finset.mem_inter.mp hb₁ with ⟨hb₁B, hb₁xi⟩
        rcases Finset.mem_union.mp ha₁ with haA | haAx
        · exact hKer a₁ haA b₁ hb₁B hab1
        · rcases Finset.mem_image.mp haAx with ⟨a, haA, rfl⟩
          rcases Finset.mem_image.mp hb₁xi with ⟨b, hbB, hb1eq⟩
          have hab : a * b = 1 := by
            have h1 : (a * x) * (x⁻¹ * b) = 1 := by rwa [hb1eq]
            simpa [mul_assoc] using h1
          have haHf : a ∈ Hf := hKer a haA b hbB hab
          have hb1aB : b₁ * a ∈ B := hRight b₁ hb₁B a haHf
          have hb1a_eq : b₁ * a = x⁻¹ := by
            have h1 : a * (x * b₁) = 1 := by simpa [mul_assoc] using hab1
            have h2 : x * b₁ = a⁻¹ := eq_inv_of_mul_eq_one_right h1
            have h3 : x * (b₁ * a) = 1 := by rw [← mul_assoc, h2, inv_mul_cancel]
            exact eq_inv_of_mul_eq_one_right h3
          rw [hb1a_eq] at hb1aB
          exact (hxnot (hKer x hxA x⁻¹ hb1aB (mul_inv_cancel x))).elim
      have hAB1_le : (A₁ * B₁).card ≤ (A * B).card := Finset.card_le_card hAB1_sub
      have hA1_le : A₁.card ≤ (A₁ * B₁).card :=
        Finset.card_le_card fun a ha => Finset.mem_mul.mpr ⟨a, ha, 1, hHB₁ h1Hf, mul_one a⟩
      have hB1_le : B₁.card ≤ (A₁ * B₁).card :=
        Finset.card_le_card fun b hb => Finset.mem_mul.mpr ⟨1, hHA₁ h1Hf, b, hb, one_mul b⟩
      have hA1_card : A₁.card = A.card + p := by dsimp only [A₁, p]; omega
      have hB1_card : B₁.card + q = B.card := by dsimp only [B₁, q]; omega
      have hlt : Prod.Lex (· < ·) (· < ·)
          (2 * (A₁ * B₁).card - (A₁.card + B₁.card), B₁.card) m := by
        rw [← hm]
        by_cases hlt1 : 2 * (A₁ * B₁).card - (A₁.card + B₁.card) <
            2 * (A * B).card - (A.card + B.card)
        · exact Prod.Lex.left _ _ hlt1
        · have heq1 : 2 * (A₁ * B₁).card - (A₁.card + B₁.card) =
              2 * (A * B).card - (A.card + B.card) := by omega
          rw [heq1]
          exact Prod.Lex.right _ (by omega)
      have hrec := ih _ hlt A₁ B₁ rfl hHA₁ hHB₁ hLeft₁ hRight₁ hKer₁
      omega
    · let A₂ : Finset G := A ∩ Axi
      let B₂ : Finset G := B ∪ xB
      have hAB2_sub : A₂ * B₂ ⊆ A * B := by
        intro z hz
        rcases Finset.mem_mul.mp hz with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        rcases Finset.mem_inter.mp ha₂ with ⟨ha₂A, ha₂xi⟩
        rcases Finset.mem_union.mp hb₂ with hbB | hbxB
        · exact Finset.mem_mul.mpr ⟨a₂, ha₂A, b₂, hbB, rfl⟩
        · rcases Finset.mem_image.mp ha₂xi with ⟨a, haA, rfl⟩
          rcases Finset.mem_image.mp hbxB with ⟨b, hbB, rfl⟩
          refine Finset.mem_mul.mpr ⟨a, haA, b, hbB, ?_⟩
          simp [mul_assoc]
      have hHA₂ : Hf ⊆ A₂ := fun h hh => Finset.mem_inter.mpr ⟨hHA hh,
        Finset.mem_image.mpr ⟨h * x, hLeft h hh x hxA, mul_inv_cancel_right h x⟩⟩
      have hHB₂ : Hf ⊆ B₂ := hHB.trans Finset.subset_union_left
      have hLeft₂ : ∀ h ∈ Hf, ∀ a₂ ∈ A₂, h * a₂ ∈ A₂ := by
        intro h hh a₂ ha₂
        rcases Finset.mem_inter.mp ha₂ with ⟨ha₂A, ha₂xi⟩
        rcases Finset.mem_image.mp ha₂xi with ⟨a, haA, rfl⟩
        refine Finset.mem_inter.mpr ⟨hLeft h hh (a * x⁻¹) ha₂A,
          Finset.mem_image.mpr ⟨h * a, hLeft h hh a haA, ?_⟩⟩
        rw [mul_assoc]
      have hRight₂ : ∀ b₂ ∈ B₂, ∀ h ∈ Hf, b₂ * h ∈ B₂ := by
        intro b₂ hb₂ h hh
        rcases Finset.mem_union.mp hb₂ with hbB | hbxB
        · exact Finset.mem_union.mpr (Or.inl (hRight b₂ hbB h hh))
        · rcases Finset.mem_image.mp hbxB with ⟨b, hbB, rfl⟩
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨b * h, hRight b hbB h hh, ?_⟩))
          rw [mul_assoc]
      have hKer₂ : ∀ a₂ ∈ A₂, ∀ b₂ ∈ B₂, a₂ * b₂ = 1 → a₂ ∈ Hf := by
        intro a₂ ha₂ b₂ hb₂ hab1
        rcases Finset.mem_inter.mp ha₂ with ⟨ha₂A, ha₂xi⟩
        rcases Finset.mem_union.mp hb₂ with hbB | hbxB
        · exact hKer a₂ ha₂A b₂ hbB hab1
        · rcases Finset.mem_image.mp ha₂xi with ⟨a, haA, ha2eq⟩
          rcases Finset.mem_image.mp hbxB with ⟨b, hbB, rfl⟩
          have hab : a * b = 1 := by
            have h1 : (a * x⁻¹) * (x * b) = 1 := by rwa [ha2eq]
            simpa [mul_assoc] using h1
          have haHf : a ∈ Hf := hKer a haA b hbB hab
          have hainv_a2 : a⁻¹ * a₂ ∈ A := hLeft a⁻¹ (hinvHf a haHf) a₂ ha₂A
          have hxiA : x⁻¹ ∈ A := by
            have : a⁻¹ * a₂ = x⁻¹ := by rw [← ha2eq, inv_mul_cancel_left]
            rwa [this] at hainv_a2
          have hxiHf : x⁻¹ ∈ Hf := hKer x⁻¹ hxiA x hxB (inv_mul_cancel x)
          exact (hxnot (by simpa using hinvHf x⁻¹ hxiHf)).elim
      have hAB2_le : (A₂ * B₂).card ≤ (A * B).card := Finset.card_le_card hAB2_sub
      have hA2_le : A₂.card ≤ (A₂ * B₂).card :=
        Finset.card_le_card fun a ha => Finset.mem_mul.mpr ⟨a, ha, 1, hHB₂ h1Hf, mul_one a⟩
      have hB2_le : B₂.card ≤ (A₂ * B₂).card :=
        Finset.card_le_card fun b hb => Finset.mem_mul.mpr ⟨1, hHA₂ h1Hf, b, hb, one_mul b⟩
      have hA2_card : A₂.card + p = A.card := by dsimp only [A₂, p]; omega
      have hB2_card : B₂.card = B.card + q := by dsimp only [B₂, q]; omega
      have hlt : Prod.Lex (· < ·) (· < ·)
          (2 * (A₂ * B₂).card - (A₂.card + B₂.card), B₂.card) m := by
        rw [← hm]
        exact Prod.Lex.left _ _ (by omega)
      have hrec := ih _ hlt A₂ B₂ rfl hHA₂ hHB₂ hLeft₂ hRight₂ hKer₂
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hdiff
    have hAB_eq : A ∩ B = Hf := by
      refine Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hdiff) ?_
      exact Finset.subset_inter hHA hHB
    have hunion_sub : A ∪ B ⊆ A * B := Finset.union_subset hA_sub hB_sub
    have h1 := Finset.card_union_add_card_inter A B
    have h2 : (A ∪ B).card ≤ (A * B).card := Finset.card_le_card hunion_sub
    rw [hAB_eq] at h1
    omega

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.subgroupKernel_kemperman' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subgroupKernel_kemperman

/-- A reflexive relation `T` is vertex-transitive if its automorphism group acts transitively
on `V`. -/
def IsVertexTransitive {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y, T.rel (σ x) (σ y) ↔ T.rel x y

/-- Automorphism subgroup `Aut(T) ≤ Equiv.Perm V`. -/
private def autSubgroup {V : Type*} (T : ReflRel V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ x y, T.rel (σ x) (σ y) ↔ T.rel x y}
  mul_mem' {σ τ} hσ hτ x y := (hσ (τ x) (τ y)).trans (hτ x y)
  one_mem' _ _ := Iff.rfl
  inv_mem' {σ} hσ x y := by
    have h := hσ (σ⁻¹ x) (σ⁻¹ y)
    simpa using h.symm

/-- Stabilizer subgroup `Stab_{Aut(T)}(v) ≤ Aut(T)`. -/
private def stabSubgroup {V : Type*} (T : ReflRel V) (v : V) : Subgroup (autSubgroup T) where
  carrier := {g : autSubgroup T | g.1 v = v}
  mul_mem' {g₁ g₂} h₁ h₂ := by change g₁.1 (g₂.1 v) = v; rw [h₂, h₁]
  one_mem' := rfl
  inv_mem' {g} hg := by
    change g.1⁻¹ v = v
    exact g.1.injective (by simpa using hg.symm)

/-- **Theorem 1B (`vertexTransitive_tourn_allVertex_T1_matching`):**
at EVERY vertex `v` of EVERY finite vertex-transitive tournament `T` (all odd orders, abelian
Cayley, non-abelian Cayley, and non-Cayley), the local 3-cycle bipartite graph `H_v` admits a
perfect matching `N^+(v) → N^-(v)`. -/
theorem vertexTransitive_tourn_allVertex_T1_matching {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (hVT : IsVertexTransitive T) (v : V) :
    ∃ f : strictOut T.rel v → strictIn T.rel v,
      Function.Injective f ∧ ∀ b, T.rel b.1 (f b).1 := by
  classical
  let G := autSubgroup T
  let H : Subgroup G := stabSubgroup T v
  let Hf : Finset G := Finset.univ.filter (fun g : G => g ∈ H)
  have hHf : ∀ g : G, g ∈ Hf ↔ g ∈ H := fun g => by simp [Hf]
  have hHf_pos : 1 ≤ Hf.card := Finset.card_pos.mpr ⟨1, (hHf 1).mpr H.one_mem⟩
  let lift : Finset V → Finset G := fun U => Finset.univ.filter (fun g : G => g.1 v ∈ U)
  have hfiber_card : ∀ u : V, (Finset.univ.filter (fun g : G => g.1 v = u)).card = Hf.card := by
    intro u
    obtain ⟨σ, hσv, hσaut⟩ := hVT v u
    let g₀ : G := ⟨σ, hσaut⟩
    refine (Finset.card_bij (fun h _ => g₀ * h) ?_ ?_ ?_).symm
    · intro h hh
      have hhv : h.1 v = v := (hHf h).mp hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change g₀.1 (h.1 v) = u
      rw [hhv]; exact hσv
    · intro h₁ _ h₂ _ hEq; exact mul_left_cancel hEq
    · intro g hg
      have hgv : g.1 v = u := (Finset.mem_filter.mp hg).2
      refine ⟨g₀⁻¹ * g, (hHf _).mpr ?_, mul_inv_cancel_left g₀ g⟩
      change g₀.1⁻¹ (g.1 v) = v
      rw [hgv]; exact g₀.1.injective (by simpa using hσv.symm)
  have hlift_card : ∀ U : Finset V, (lift U).card = U.card * Hf.card := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [lift]
    | @insert u U huU ih =>
      have hsplit : lift (insert u U) =
          Finset.univ.filter (fun g : G => g.1 v = u) ∪ lift U := by
        ext g; simp [lift]
      have hdisj : Disjoint (Finset.univ.filter (fun g : G => g.1 v = u)) (lift U) := by
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        have h1 : g.1 v = u := (Finset.mem_filter.mp hg1).2
        have h2 : g.1 v ∈ U := (Finset.mem_filter.mp hg2).2
        exact huU (h1 ▸ h2)
      rw [hsplit, Finset.card_union_of_disjoint hdisj, hfiber_card u, ih,
        Finset.card_insert_of_notMem huU]
      ring
  let S : Finset G := lift (strictOut T.rel v)
  have hS_mem : ∀ g : G, g ∈ S ↔ g.1 v ≠ v ∧ T.rel v (g.1 v) := fun g => by
    simp [S, lift, strictOut]
  have hS_inv : ∀ g : G, g⁻¹ ∈ S ↔ g.1 v ∈ strictIn T.rel v := by
    intro g
    rw [hS_mem g⁻¹]
    have hrel : T.rel v (g⁻¹.1 v) ↔ T.rel (g.1 v) v := by
      have h := g.2 (g⁻¹.1 v) v
      have h1 : g.1 (g⁻¹.1 v) = v := by
        change (g * g⁻¹).1 v = v; simp
      rw [h1] at h
      have h2 := g.2 v (g⁻¹.1 v)
      rw [h1] at h2
      exact h2.symm
    have hne : g⁻¹.1 v ≠ v ↔ g.1 v ≠ v := by
      constructor
      · intro h hEq
        apply h
        exact g.1.injective (by
          have h1 : g.1 (g⁻¹.1 v) = v := by change (g * g⁻¹).1 v = v; simp
          rw [h1, hEq])
      · intro h hEq
        apply h
        have h1 : g.1 (g⁻¹.1 v) = v := by change (g * g⁻¹).1 v = v; simp
        rw [hEq] at h1; exact h1
    simp only [strictIn, Finset.mem_filter, Finset.mem_univ, true_and, hrel, hne]
  have hS_card_eq : (strictOut T.rel v).card = (strictIn T.rel v).card := by
    have hbij : S.card = (lift (strictIn T.rel v)).card := by
      refine Finset.card_bij (fun g _ => g⁻¹) ?_ ?_ ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (hS_inv g⁻¹).mp (by simpa using hg)
      · intro g₁ _ g₂ _ hEq; exact inv_injective hEq
      · intro g hg
        refine ⟨g⁻¹, (hS_inv g).mpr (Finset.mem_filter.mp hg).2, inv_inv g⟩
    rw [hlift_card, hlift_card] at hbij
    exact Nat.eq_of_mul_eq_mul_right hHf_pos hbij
  have hS_disj_Hf : Disjoint S Hf := by
    rw [Finset.disjoint_left]
    intro g hgS hgH
    exact ((hS_mem g).mp hgS).1 ((hHf g).mp hgH)
  have hhall : ∀ X : Finset V, X ⊆ strictOut T.rel v →
      X.card ≤ ((strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k)).card := by
    intro X hX
    let Y : Finset V := (strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k)
    let Z : Finset V := strictIn T.rel v \ Y
    have hZ_sub : Z ⊆ strictIn T.rel v := Finset.sdiff_subset
    have hYZ_card : Y.card + Z.card = (strictIn T.rel v).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun k => ∃ b ∈ X, T.rel b k) (strictIn T.rel v))
      change Z.card + Y.card = (strictIn T.rel v).card at h1
      omega
    let lZinv : Finset G := (lift Z).image Inv.inv
    let lX : Finset G := lift X
    let A : Finset G := lZinv ∪ Hf
    let B : Finset G := lX ∪ Hf
    have hlZinv_sub : lZinv ⊆ S := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨z, hz, rfl⟩
      exact (hS_inv z).mpr (hZ_sub (Finset.mem_filter.mp hz).2)
    have hlX_sub : lX ⊆ S := fun g hg =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX (Finset.mem_filter.mp hg).2⟩
    have hA_card : A.card = Z.card * Hf.card + Hf.card := by
      have hdisj : Disjoint lZinv Hf := Disjoint.mono_left hlZinv_sub hS_disj_Hf
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ inv_injective,
        hlift_card Z]
    have hB_card : B.card = X.card * Hf.card + Hf.card := by
      have hdisj : Disjoint lX Hf := Disjoint.mono_left hlX_sub hS_disj_Hf
      rw [Finset.card_union_of_disjoint hdisj, hlift_card X]
    have hLeftA : ∀ h ∈ Hf, ∀ a ∈ A, h * a ∈ A := by
      intro h hh a ha
      rcases Finset.mem_union.mp ha with haZ | haH
      · rcases Finset.mem_image.mp haZ with ⟨z, hz, rfl⟩
        refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨z * h⁻¹, ?_, by
          rw [mul_inv_rev, inv_inv]⟩))
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hhi : h⁻¹.1 v = v := H.inv_mem ((hHf h).mp hh)
        change z.1 (h⁻¹.1 v) ∈ Z
        rw [hhi]; exact (Finset.mem_filter.mp hz).2
      · exact Finset.mem_union.mpr
          (Or.inr ((hHf _).mpr (H.mul_mem ((hHf h).mp hh) ((hHf a).mp haH))))
    have hRightB : ∀ b ∈ B, ∀ h ∈ Hf, b * h ∈ B := by
      intro b hb h hh
      have hhv : h.1 v = v := (hHf h).mp hh
      rcases Finset.mem_union.mp hb with hbX | hbH
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        change b.1 (h.1 v) ∈ X
        rw [hhv]; exact (Finset.mem_filter.mp hbX).2
      · exact Finset.mem_union.mpr (Or.inr
          ((hHf _).mpr (H.mul_mem ((hHf b).mp hbH) ((hHf h).mp hh))))
    have hKerAB : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a ∈ Hf := by
      intro a ha b hb hab1
      rcases Finset.mem_union.mp ha with haZ | haH
      · rcases Finset.mem_union.mp hb with hbX | hbH
        · have haS : a ∈ S := hlZinv_sub haZ
          have hbS : b ∈ S := hlX_sub hbX
          have ha_eq : a = b⁻¹ := eq_inv_of_mul_eq_one_left hab1
          rw [ha_eq] at haS
          have hb_in : b.1 v ∈ strictIn T.rel v := (hS_inv b).mp haS
          have hb_out : b.1 v ∈ strictOut T.rel v := (Finset.mem_filter.mp hbS).2
          have h1 := (Finset.mem_filter.mp hb_out).2
          have h2 := (Finset.mem_filter.mp hb_in).2
          exact ((hT v (b.1 v) h1.1.symm).mp h1.2 h2.2).elim
        · have hbH' : b ∈ H := (hHf b).mp hbH
          have ha_eq : a = b⁻¹ := eq_inv_of_mul_eq_one_left hab1
          rw [ha_eq]; exact (hHf b⁻¹).mpr (H.inv_mem hbH')
      · exact haH
    have hAB_sub : A * B ⊆ S ∪ Hf := by
      intro g hg
      rcases Finset.mem_mul.mp hg with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_union.mp ha with haZ | haH
      · rcases Finset.mem_union.mp hb with hbX | hbH
        · rcases Finset.mem_image.mp haZ with ⟨z, hz, rfl⟩
          have hzZ : z.1 v ∈ Z := (Finset.mem_filter.mp hz).2
          have hxX : b.1 v ∈ X := (Finset.mem_filter.mp hbX).2
          have hzIn : z.1 v ∈ strictIn T.rel v := hZ_sub hzZ
          have hxOut : b.1 v ∈ strictOut T.rel v := hX hxX
          have hznotY : z.1 v ∉ Y := (Finset.mem_sdiff.mp hzZ).2
          have hne_zx : z.1 v ≠ b.1 v := by
            intro hEq
            have h1 := (Finset.mem_filter.mp hxOut).2
            have h2 := (Finset.mem_filter.mp hzIn).2
            rw [hEq] at h2
            exact (hT v (b.1 v) h1.1.symm).mp h1.2 h2.2
          have hnbz : ¬ T.rel (b.1 v) (z.1 v) := fun hrel =>
            hznotY (Finset.mem_filter.mpr ⟨hzIn, b.1 v, hxX, hrel⟩)
          have hzb : T.rel (z.1 v) (b.1 v) := (hT (z.1 v) (b.1 v) hne_zx).mpr hnbz
          refine Finset.mem_union.mpr (Or.inl ((hS_mem (z⁻¹ * b)).mpr ⟨?_, ?_⟩))
          · intro hEq
            apply hne_zx
            have h1 : z.1 ((z⁻¹ * b).1 v) = z.1 v := congrArg z.1 hEq
            have h2 : z.1 ((z⁻¹ * b).1 v) = b.1 v := by
              change (z * (z⁻¹ * b)).1 v = b.1 v; simp
            exact h1.symm.trans h2
          · have h2 : z.1 ((z⁻¹ * b).1 v) = b.1 v := by
              change (z * (z⁻¹ * b)).1 v = b.1 v; simp
            exact (z.2 v ((z⁻¹ * b).1 v)).mp (by rwa [h2])
        · have hhv : b.1 v = v := (hHf b).mp hbH
          have haS : a ∈ S := hlZinv_sub haZ
          refine Finset.mem_union.mpr (Or.inl ((hS_mem (a * b)).mpr ?_))
          change (a.1 (b.1 v)) ≠ v ∧ T.rel v (a.1 (b.1 v))
          rw [hhv]; exact (hS_mem a).mp haS
      · rcases Finset.mem_union.mp hb with hbX | hbH
        · have hhv : a.1 v = v := (hHf a).mp haH
          have hbS : b ∈ S := hlX_sub hbX
          refine Finset.mem_union.mpr (Or.inl ((hS_mem (a * b)).mpr ?_))
          obtain ⟨hbne, hbrel⟩ := (hS_mem b).mp hbS
          constructor
          · intro hEq
            apply hbne
            exact a.1.injective (by change a.1 (b.1 v) = a.1 v; rw [hhv]; exact hEq)
          · have hrel := (a.2 v (b.1 v)).mpr hbrel
            rwa [hhv] at hrel
        · exact Finset.mem_union.mpr (Or.inr
            ((hHf _).mpr (H.mul_mem ((hHf a).mp haH) ((hHf b).mp hbH))))
    have hkemp := subgroupKernel_kemperman H Hf hHf A B Finset.subset_union_right
      Finset.subset_union_right hLeftA hRightB hKerAB
    have hAB_card : (A * B).card ≤ (strictOut T.rel v).card * Hf.card + Hf.card := by
      calc (A * B).card ≤ (S ∪ Hf).card := Finset.card_le_card hAB_sub
        _ = S.card + Hf.card := Finset.card_union_of_disjoint hS_disj_Hf
        _ = (strictOut T.rel v).card * Hf.card + Hf.card := by rw [hlift_card]
    have hmul_le : (Z.card + X.card) * Hf.card ≤ (strictIn T.rel v).card * Hf.card := by
      rw [hA_card, hB_card] at hkemp
      rw [hS_card_eq] at hAB_card
      have : (Z.card + X.card) * Hf.card + 2 * Hf.card ≤
          (strictIn T.rel v).card * Hf.card + 2 * Hf.card := by
        calc (Z.card + X.card) * Hf.card + 2 * Hf.card
            = (Z.card * Hf.card + Hf.card) + (X.card * Hf.card + Hf.card) := by ring
          _ ≤ (A * B).card + Hf.card := hkemp
          _ ≤ (strictIn T.rel v).card * Hf.card + 2 * Hf.card := by omega
      omega
    have hZX : Z.card + X.card ≤ (strictIn T.rel v).card :=
      Nat.le_of_mul_le_mul_right hmul_le hHf_pos
    change X.card ≤ Y.card
    omega
  let t : strictOut T.rel v → Finset (strictIn T.rel v) := fun b =>
    Finset.univ.filter (fun k : strictIn T.rel v => T.rel b.1 k.1)
  have hhall' : ∀ s : Finset (strictOut T.rel v), s.card ≤ (s.biUnion t).card := by
    intro s
    let X : Finset V := s.image Subtype.val
    have hX_sub : X ⊆ strictOut T.rel v := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact b.2
    have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hbi_card : (s.biUnion t).card =
        ((strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k)).card := by
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_biUnion.mp hk with ⟨b, hbs, hkb⟩
        exact Finset.mem_filter.mpr ⟨k.2, b.1, Finset.mem_image_of_mem _ hbs,
          (Finset.mem_filter.mp hkb).2⟩
      · intro k₁ _ k₂ _ hEq; exact Subtype.ext hEq
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkIn, b, hbX, hbk⟩
        rcases Finset.mem_image.mp hbX with ⟨b', hb's, rfl⟩
        exact ⟨⟨k, hkIn⟩, Finset.mem_biUnion.mpr ⟨b', hb's,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk⟩⟩, rfl⟩
    rw [← hX_card, hbi_card]
    exact hhall X hX_sub
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall'
  exact ⟨f, hf_inj, fun b => (Finset.mem_filter.mp (hf_mem b)).2⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.vertexTransitive_tourn_allVertex_T1_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexTransitive_tourn_allVertex_T1_matching

/-- **Theorem 1B Corollary (`vertexTransitive_tourn_allVertex_and_uniform_univCFZ`):**
every finite vertex-transitive tournament closes via pure `T1_only` at EVERY single vertex
`p = e_v`, at uniform `p = (1 / |V|) · 1`, and satisfies `UniversalCoupledCFZ T 1`. -/
theorem vertexTransitive_tourn_allVertex_and_uniform_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T) (hVT : IsVertexTransitive T) :
    (∀ v : V, Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun x => if x = v then 1 else 0))) ∧
    Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / Fintype.card V)) ∧
    UniversalCoupledCFZ T.rel (fun _ => (1 : ℝ)) := by
  have hall := vertexTransitive_tourn_allVertex_T1_matching hT hVT
  have hsingle : ∀ v : V,
      Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun x => if x = v then 1 else 0)) := by
    intro v
    obtain ⟨f, h1, h2⟩ := hall v
    exact t1_matching_to_eulerFactT2Cert hT v f h1 h2
  have hunif := allVertex_t1_matching_to_uniform_eulerFactT2Cert hT hall
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hcfz : UniversalCoupledCFZ T.rel (fun _ => (1 : ℝ)) :=
    eulerFactT2Cert_to_univCFZ hT (fun _ => zero_le_one)
      (fun x => by split_ifs <;> norm_num) (by simp) (Classical.choice (hsingle v₀))
  exact ⟨hsingle, hunif, hcfz⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.vertexTransitive_tourn_allVertex_and_uniform_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexTransitive_tourn_allVertex_and_uniform_univCFZ

end Theorem1KempermanAndVertexTransitive

/-! ## Section 2: Local `c_3`-Domination & ALL Doubly Regular (Skew-Hadamard) Tournaments -/

section Theorem2DoublyRegular

open Classical in
/-- Number of directed 3-cycles containing the forward arc `u → v`:
`c_3(u, v) = |N^+(v) ∩ N^-(u)|`. -/
noncomputable def c3Count {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) (u v : V) : ℕ :=
  ((strictOut T.rel v) ∩ (strictIn T.rel u)).card

/-- A doubly regular (skew-Hadamard) tournament of parameter `t ≥ 1` (`|V| = 4t - 1`):
`(2t - 1)`-regular with every pair of distinct vertices sharing exactly `t - 1` common
out-neighbors. -/
def IsDoublyRegularTournament {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (t : ℕ) : Prop :=
  IsRegularTournament T (2 * t - 1) ∧ 1 ≤ t ∧
  ∀ u v : V, u ≠ v → ((strictOut T.rel u) ∩ (strictOut T.rel v)).card = t - 1

/-- **Theorem 2A (`local_c3_domination_T1_matching`):**
if `min_{b ∈ N^+(v)} c_3(v, b) ≥ d ≥ max_{k ∈ N^-(v)} c_3(k, v)` with `d ≥ 1`, then the local
3-cycle bipartite graph `H_v` admits an injective matching `N^+(v) → N^-(v)`. -/
theorem local_c3_domination_T1_matching {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (v : V) (d : ℕ) (hd : 1 ≤ d)
    (hout : ∀ b ∈ strictOut T.rel v, d ≤ c3Count T v b)
    (hin : ∀ k ∈ strictIn T.rel v, c3Count T k v ≤ d) :
    ∃ f : strictOut T.rel v → strictIn T.rel v,
      Function.Injective f ∧ ∀ b, T.rel b.1 (f b).1 := by
  classical
  have hhall : ∀ X : Finset V, X ⊆ strictOut T.rel v →
      X.card ≤ ((strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k)).card := by
    intro X hX
    let Y : Finset V := (strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k)
    let E : Finset (V × V) := (X ×ˢ Y).filter (fun e => T.rel e.1 e.2)
    have hE_left : E.card = ∑ b ∈ X, c3Count T v b := by
      have h1 : E.card = ∑ b ∈ X, (Y.filter (fun k => T.rel b k)).card := by
        rw [Finset.card_eq_sum_ones]
        dsimp only [E]
        rw [Finset.sum_filter (p := fun e : V × V => T.rel e.1 e.2), Finset.sum_product]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun k => T.rel b k)]
      rw [h1]
      refine Finset.sum_congr rfl fun b hb => ?_
      congr 1
      ext k
      simp only [Y, Finset.mem_filter, Finset.mem_inter, strictOut, strictIn, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨⟨hkv, hTkv⟩, _⟩, hTbk⟩
        have hkb : k ≠ b := by
          rintro rfl
          have hb' := (Finset.mem_filter.mp (hX hb)).2
          exact (hT v k hb'.1.symm).mp hb'.2 hTkv
        exact ⟨⟨hkb, hTbk⟩, hkv, hTkv⟩
      · rintro ⟨⟨_, hTbk⟩, hkv, hTkv⟩
        exact ⟨⟨⟨hkv, hTkv⟩, b, hb, hTbk⟩, hTbk⟩
    have hE_right : E.card ≤ ∑ k ∈ Y, c3Count T k v := by
      have h1 : E.card = ∑ k ∈ Y, (X.filter (fun b => T.rel b k)).card := by
        rw [Finset.card_eq_sum_ones]
        dsimp only [E]
        rw [Finset.sum_filter (p := fun e : V × V => T.rel e.1 e.2), Finset.sum_product,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter (p := fun b => T.rel b k)]
      rw [h1]
      refine Finset.sum_le_sum fun k hk => ?_
      refine Finset.card_le_card fun b hb => ?_
      rcases Finset.mem_filter.mp hb with ⟨hbX, hTbk⟩
      have hkIn : k ∈ strictIn T.rel v := (Finset.mem_filter.mp hk).1
      have hbk : b ≠ k := by
        rintro rfl
        have hb' := (Finset.mem_filter.mp (hX hbX)).2
        have hk' := (Finset.mem_filter.mp hkIn).2
        exact (hT v b hb'.1.symm).mp hb'.2 hk'.2
      exact Finset.mem_inter.mpr ⟨hX hbX,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbk, hTbk⟩⟩
    have hlo : d * X.card ≤ E.card := by
      rw [hE_left]
      calc d * X.card = ∑ _b ∈ X, d := by simp [Nat.mul_comm]
        _ ≤ ∑ b ∈ X, c3Count T v b := Finset.sum_le_sum fun b hb => hout b (hX hb)
    have hhi : E.card ≤ d * Y.card := by
      calc E.card ≤ ∑ k ∈ Y, c3Count T k v := hE_right
        _ ≤ ∑ _k ∈ Y, d := Finset.sum_le_sum fun k hk => hin k (Finset.mem_filter.mp hk).1
        _ = d * Y.card := by simp [Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_left (le_trans hlo hhi) hd
  let t : strictOut T.rel v → Finset (strictIn T.rel v) := fun b =>
    Finset.univ.filter (fun k : strictIn T.rel v => T.rel b.1 k.1)
  have hhall' : ∀ s : Finset (strictOut T.rel v), s.card ≤ (s.biUnion t).card := by
    intro s
    let X : Finset V := s.image Subtype.val
    have hX_sub : X ⊆ strictOut T.rel v := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact b.2
    have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hbi_card : (s.biUnion t).card =
        ((strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k)).card := by
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_biUnion.mp hk with ⟨b, hbs, hkb⟩
        exact Finset.mem_filter.mpr ⟨k.2, b.1, Finset.mem_image_of_mem _ hbs,
          (Finset.mem_filter.mp hkb).2⟩
      · intro k₁ _ k₂ _ hEq; exact Subtype.ext hEq
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkIn, b, hbX, hbk⟩
        rcases Finset.mem_image.mp hbX with ⟨b', hb's, rfl⟩
        exact ⟨⟨k, hkIn⟩, Finset.mem_biUnion.mpr ⟨b', hb's,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk⟩⟩, rfl⟩
    rw [← hX_card, hbi_card]
    exact hhall X hX_sub
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall'
  exact ⟨f, hf_inj, fun b => (Finset.mem_filter.mp (hf_mem b)).2⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.local_c3_domination_T1_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms local_c3_domination_T1_matching

/-- In any doubly regular tournament of parameter `t ≥ 1`, every forward arc `u → v` lies in
identically `c_3(u, v) = t` directed 3-cycles. -/
theorem doublyRegular_c3Count_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {t : ℕ} (hDR : IsDoublyRegularTournament T t)
    {u v : V} (huv : u ≠ v) (hrel : T.rel u v) :
    c3Count T u v = t := by
  classical
  rcases hDR with ⟨⟨hT, hreg⟩, ht, hco⟩
  have hdisj : Disjoint (strictOut T.rel u ∩ strictOut T.rel v)
      (strictOut T.rel v ∩ strictIn T.rel u) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
    exact (hT u x h1.1.symm).mp h1.2 h2.2
  have hunion : (strictOut T.rel u ∩ strictOut T.rel v) ∪
      (strictOut T.rel v ∩ strictIn T.rel u) = strictOut T.rel v := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, strictOut, strictIn, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hx⟩ | ⟨hx, _⟩) <;> exact hx
    · rintro ⟨hxv, hTvx⟩
      have hxu : x ≠ u := by
        rintro rfl
        exact (hT x v huv).mp hrel hTvx
      by_cases hTux : T.rel u x
      · exact Or.inl ⟨⟨hxu, hTux⟩, hxv, hTvx⟩
      · exact Or.inr ⟨⟨hxv, hTvx⟩, hxu, (hT x u hxu).mpr hTux⟩
  have hcard : (strictOut T.rel u ∩ strictOut T.rel v).card + c3Count T u v =
      (strictOut T.rel v).card := by
    dsimp only [c3Count]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hco u v huv, hreg v] at hcard
  omega

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.doublyRegular_c3Count_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doublyRegular_c3Count_eq

/-- **Theorem 2B (`doublyRegular_tourn_allVertex_and_uniform_univCFZ`):**
every doubly regular (skew-Hadamard) tournament of ANY order `n = 4t - 1` (zero symmetry assumed!)
closes via pure `T1_only` at EVERY single vertex `p = e_v`, at uniform `p = (1 / |V|) · 1`, and
satisfies `UniversalCoupledCFZ T 1`. -/
theorem doublyRegular_tourn_allVertex_and_uniform_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} {t : ℕ} (hDR : IsDoublyRegularTournament T t) :
    (∀ v : V, Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun x => if x = v then 1 else 0))) ∧
    Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / Fintype.card V)) ∧
    UniversalCoupledCFZ T.rel (fun _ => (1 : ℝ)) := by
  classical
  have hT : IsTournament T := hDR.1.1
  have ht : 1 ≤ t := hDR.2.1
  have hall : ∀ v : V, ∃ f : strictOut T.rel v → strictIn T.rel v,
      Function.Injective f ∧ ∀ b, T.rel b.1 (f b).1 := fun v =>
    local_c3_domination_T1_matching hT v t ht
      (fun b hb => by
        have hb' := (Finset.mem_filter.mp hb).2
        rw [doublyRegular_c3Count_eq hDR hb'.1.symm hb'.2])
      (fun k hk => by
        have hk' := (Finset.mem_filter.mp hk).2
        rw [doublyRegular_c3Count_eq hDR hk'.1 hk'.2])
  have hsingle : ∀ v : V,
      Nonempty (EulerFactT2Cert T (fun _ => (1 : ℝ)) (fun x => if x = v then 1 else 0)) := by
    intro v
    obtain ⟨f, h1, h2⟩ := hall v
    exact t1_matching_to_eulerFactT2Cert hT v f h1 h2
  have hunif := allVertex_t1_matching_to_uniform_eulerFactT2Cert hT hall
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hcfz : UniversalCoupledCFZ T.rel (fun _ => (1 : ℝ)) :=
    eulerFactT2Cert_to_univCFZ hT (fun _ => zero_le_one)
      (fun x => by split_ifs <;> norm_num) (by simp) (Classical.choice (hsingle v₀))
  exact ⟨hsingle, hunif, hcfz⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.doublyRegular_tourn_allVertex_and_uniform_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doublyRegular_tourn_allVertex_and_uniform_univCFZ

end Theorem2DoublyRegular

/-! ## Section 3: Balanced Cut-Balance, Sharp `1/5` Closure, & Regular `c_3 · h` Rigidity -/

section Theorem3BalancedAndC3Rigidity

/-- A strictly positive weighted tournament `(T, w)` is balanced (Fisher equilibrium) if
`(A_T - A_T^T) w = 0`, i.e., `w(N^+(v)) = w(N^-(v))` at every vertex `v`. -/
def IsBalancedWeighted {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w : V → ℝ) : Prop :=
  (∀ v, 0 < w v) ∧ ∀ v, ∑ j ∈ strictOut T.rel v, w j = ∑ k ∈ strictIn T.rel v, w k

open Classical in
/-- **Theorem 3A(1) (`balanced_exact_cut_identity`):**
every balanced weighted tournament `(T, w)` satisfies the exact cut-balance identity
`2 * e_w(S, V \ S) = w(S) * w(V \ S)` for EVERY subset `S ⊆ V`. -/
theorem balanced_exact_cut_identity {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    (S : Finset V) :
    2 * ∑ u ∈ S, ∑ x ∈ Finset.univ \ S, (if T.rel u x then w u * w x else 0) =
      (∑ u ∈ S, w u) * (∑ x ∈ Finset.univ \ S, w x) := by
  let M : V → V → ℝ := fun u x => if u = x then 0 else if T.rel u x then 1 else -1
  have hM_skew : ∀ u x : V, M x u = -M u x := by
    intro u x
    dsimp only [M]
    by_cases hux : u = x
    · subst hux; simp
    · have hxu : x ≠ u := Ne.symm hux
      simp only [hux, hxu, ↓reduceIte]
      by_cases hrel : T.rel u x
      · have hnr : ¬ T.rel x u := (hT u x hux).mp hrel
        simp [hrel, hnr]
      · have hrev : T.rel x u := (hT x u hxu).mpr hrel
        simp [hrel, hrev]
  have hrow0 : ∀ u : V, ∑ x : V, M u x * w x = 0 := by
    intro u
    have h1 : (∑ x : V, M u x * w x) =
        (∑ j ∈ strictOut T.rel u, w j) - ∑ k ∈ strictIn T.rel u, w k := by
      have hout : (∑ j ∈ strictOut T.rel u, w j) =
          ∑ x : V, if x ≠ u ∧ T.rel u x then w x else 0 := by
        rw [strictOut, Finset.sum_filter]
      have hin : (∑ k ∈ strictIn T.rel u, w k) =
          ∑ x : V, if x ≠ u ∧ T.rel x u then w x else 0 := by
        rw [strictIn, Finset.sum_filter]
      rw [hout, hin, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [M]
      by_cases hux : u = x
      · subst hux; simp
      · have hxu : x ≠ u := Ne.symm hux
        by_cases hrel : T.rel u x
        · have hnr : ¬ T.rel x u := (hT u x hux).mp hrel
          simp [hux, hxu, hrel, hnr]
        · have hrev : T.rel x u := (hT x u hxu).mpr hrel
          simp [hux, hxu, hrel, hrev]
    rw [h1, hBal.2 u, sub_self]
  have hdiag0 : ∑ u ∈ S, ∑ x ∈ S, w u * M u x * w x = 0 := by
    have hneg : ∑ u ∈ S, ∑ x ∈ S, w u * M u x * w x =
        -(∑ u ∈ S, ∑ x ∈ S, w u * M u x * w x) := by
      calc ∑ u ∈ S, ∑ x ∈ S, w u * M u x * w x
          = ∑ x ∈ S, ∑ u ∈ S, w u * M u x * w x := Finset.sum_comm
        _ = ∑ x ∈ S, ∑ u ∈ S, -(w x * M x u * w u) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
            rw [hM_skew u x]; ring
        _ = -(∑ x ∈ S, ∑ u ∈ S, w x * M x u * w u) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  have htot0 : ∑ u ∈ S, ∑ x : V, w u * M u x * w x = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    have : (∑ x : V, w u * M u x * w x) = w u * ∑ x : V, M u x * w x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hrow0 u, mul_zero]
  have hsplit : ∑ u ∈ S, ∑ x : V, w u * M u x * w x =
      (∑ u ∈ S, ∑ x ∈ S, w u * M u x * w x) +
      ∑ u ∈ S, ∑ x ∈ Finset.univ \ S, w u * M u x * w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_union (Finset.disjoint_sdiff (s := S) (t := Finset.univ)),
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hcross0 : ∑ u ∈ S, ∑ x ∈ Finset.univ \ S, w u * M u x * w x = 0 := by linarith
  have hcross_eq : ∑ u ∈ S, ∑ x ∈ Finset.univ \ S, w u * M u x * w x =
      2 * (∑ u ∈ S, ∑ x ∈ Finset.univ \ S, if T.rel u x then w u * w x else 0) -
      (∑ u ∈ S, w u) * (∑ x ∈ Finset.univ \ S, w x) := by
    have hprod : (∑ u ∈ S, w u) * (∑ x ∈ Finset.univ \ S, w x) =
        ∑ u ∈ S, ∑ x ∈ Finset.univ \ S, w u * w x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    rw [hprod, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hux : u ≠ x := fun hEq => (Finset.mem_sdiff.mp hx).2 (hEq ▸ hu)
    dsimp only [M]
    simp only [hux, ↓reduceIte]
    split_ifs <;> ring
  linarith

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.balanced_exact_cut_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_exact_cut_identity

open Classical in
/-- **Theorem 3A(2) (`balanced_heavyVertex_T1_univCFZ` — `1/5` Heavy-Vertex Closure):**
in ANY balanced weighted tournament `(T, w)` (`(A_T - A_T^T) w = 0`, `w > 0`), every vertex `v₀`
with `∑ u, w u ≤ 5 * w v₀` unconditionally wins single-vertex `T1_only` (`p = e_{v₀}`) and
certifies full real-weighted `UniversalCoupledCFZ T.rel w`. -/
theorem balanced_heavyVertex_T1_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    (v₀ : V) (hheavy : ∑ u : V, w u ≤ 5 * w v₀) :
    Nonempty (EulerFactT2Cert T w (fun x => if x = v₀ then 1 else 0)) ∧
    UniversalCoupledCFZ T.rel w := by
  have hw_nn : ∀ v, 0 ≤ w v := fun v => le_of_lt (hBal.1 v)
  let W : ℝ := ∑ u : V, w u
  have hpart_v0 :
      (∑ j ∈ strictOut T.rel v₀, w j) + (∑ k ∈ strictIn T.rel v₀, w k) + w v₀ = W := by
    have hdisj1 : Disjoint (strictOut T.rel v₀) (strictIn T.rel v₀) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact (hT v₀ x h1.1.symm).mp h1.2 h2.2
    have hunion : strictOut T.rel v₀ ∪ strictIn T.rel v₀ = Finset.univ.erase v₀ := by
      ext x
      simp only [Finset.mem_union, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hrel : T.rel v₀ x
        · exact Or.inl ⟨hx, hrel⟩
        · exact Or.inr ⟨hx, (hT x v₀ hx).mpr hrel⟩
    rw [← Finset.sum_union hdisj1, hunion, add_comm]
    exact Finset.add_sum_erase Finset.univ w (Finset.mem_univ v₀)
  have hhall : ∀ X : Finset V, X ⊆ strictOut T.rel v₀ →
      ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k), w k := by
    intro X hX
    let Y : Finset V := (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k)
    by_contra hlt
    push Not at hlt
    have hwX_pos : 0 < ∑ b ∈ X, w b := by
      have hY_nn : 0 ≤ ∑ k ∈ Y, w k := Finset.sum_nonneg fun k _ => hw_nn k
      linarith
    let A : Finset V := strictIn T.rel v₀ \ Y
    have hYA : (∑ k ∈ Y, w k) + (∑ a ∈ A, w a) = ∑ k ∈ strictIn T.rel v₀, w k := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.filter_subset _ (strictIn T.rel v₀))
    have hA_pos : 0 < ∑ a ∈ A, w a := by
      by_contra hA0
      push Not at hA0
      have hAnn : 0 ≤ ∑ a ∈ A, w a := Finset.sum_nonneg fun a _ => hw_nn a
      have hAeq : ∑ a ∈ A, w a = 0 := le_antisymm hA0 hAnn
      have hX_le_out : ∑ b ∈ X, w b ≤ ∑ j ∈ strictOut T.rel v₀, w j :=
        Finset.sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => hw_nn _
      linarith [hBal.2 v₀]
    have hIneq1 : W < 2 * (∑ a ∈ A, w a) + 2 * (∑ b ∈ X, w b) + w v₀ := by
      linarith [hBal.2 v₀, hpart_v0, hYA, hlt]
    let C : Finset V := Finset.univ \ (A ∪ X ∪ {v₀})
    have hdisj_AX : Disjoint A X := by
      rw [Finset.disjoint_left]
      intro u huA huX
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huA).1).2
      have h2 := (Finset.mem_filter.mp (hX huX)).2
      exact (hT v₀ u h2.1.symm).mp h2.2 h1.2
    have hv0_not_AX : v₀ ∉ A ∪ X := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hA | hXm
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hA).1).2.1 rfl
      · exact (Finset.mem_filter.mp (hX hXm)).2.1 rfl
    have hwC : ∑ c ∈ C, w c = W - (∑ a ∈ A, w a) - (∑ b ∈ X, w b) - w v₀ := by
      have h1 : (∑ c ∈ C, w c) + ∑ z ∈ A ∪ X ∪ {v₀}, w z = W :=
        Finset.sum_sdiff (Finset.subset_univ _)
      have hdisj_v0 : Disjoint (A ∪ X) {v₀} := Finset.disjoint_singleton_right.mpr hv0_not_AX
      rw [Finset.sum_union hdisj_v0, Finset.sum_union hdisj_AX, Finset.sum_singleton] at h1
      linarith
    -- Cut identity on S = X
    have hcutX := balanced_exact_cut_identity hT hBal X
    have hXw_comp : ∑ x ∈ Finset.univ \ X, w x = W - ∑ b ∈ X, w b := by
      have h := Finset.sum_sdiff (f := w) (Finset.subset_univ X)
      linarith
    have hcutX_le : ∑ u ∈ X, ∑ x ∈ Finset.univ \ X, (if T.rel u x then w u * w x else 0) ≤
        (∑ b ∈ X, w b) * (∑ c ∈ C, w c) := by
      have hprod : (∑ b ∈ X, w b) * (∑ c ∈ C, w c) = ∑ u ∈ X, ∑ c ∈ C, w u * w c := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      rw [hprod]
      refine Finset.sum_le_sum fun u hu => ?_
      have hC_sub : C ⊆ Finset.univ \ X := by
        intro c hc
        have hnot := (Finset.mem_sdiff.mp hc).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hcX => hnot ?_⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hcX)))
      calc ∑ x ∈ Finset.univ \ X, (if T.rel u x then w u * w x else 0)
          = ∑ x ∈ C, (if T.rel u x then w u * w x else 0) := by
            symm
            refine Finset.sum_subset hC_sub fun x hx hxnotC => ?_
            have hx_in : x ∈ A ∪ X ∪ {v₀} := by
              by_contra hnot
              exact hxnotC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
            have hxnotX : x ∉ X := (Finset.mem_sdiff.mp hx).2
            have hnux : ¬ T.rel u x := by
              rcases Finset.mem_union.mp hx_in with hAX | hv0
              · rcases Finset.mem_union.mp hAX with hxA | hxX
                · intro hrel
                  exact (Finset.mem_sdiff.mp hxA).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxA).1, u, hu, hrel⟩)
                · exact (hxnotX hxX).elim
              · rw [Finset.mem_singleton.mp hv0]
                have hu' := (Finset.mem_filter.mp (hX hu)).2
                exact (hT v₀ u hu'.1.symm).mp hu'.2
            simp [hnux]
        _ ≤ ∑ c ∈ C, w u * w c := Finset.sum_le_sum fun c _ => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hw_nn u) (hw_nn c)
    have hIneq2 : 2 * (∑ a ∈ A, w a) + (∑ b ∈ X, w b) + 2 * w v₀ ≤ W := by
      have hmul : (∑ b ∈ X, w b) * (W - ∑ b ∈ X, w b) ≤
          2 * ((∑ b ∈ X, w b) * (∑ c ∈ C, w c)) := by
        rw [← hXw_comp, ← hcutX]; linarith
      nlinarith
    -- Cut identity on S = A
    have hcutA := balanced_exact_cut_identity hT hBal A
    have hAw_comp : ∑ x ∈ Finset.univ \ A, w x = W - ∑ a ∈ A, w a := by
      have h := Finset.sum_sdiff (f := w) (Finset.subset_univ A)
      linarith
    have hcutA_ge : (∑ a ∈ A, w a) * ((∑ b ∈ X, w b) + w v₀) ≤
        ∑ a ∈ A, ∑ x ∈ Finset.univ \ A, (if T.rel a x then w a * w x else 0) := by
      have hXv0_sub : X ∪ {v₀} ⊆ Finset.univ \ A := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzA => ?_⟩
        rcases Finset.mem_union.mp hz with hzX | hzv0
        · exact Finset.disjoint_left.mp hdisj_AX hzA hzX
        · rw [Finset.mem_singleton.mp hzv0] at hzA
          exact hv0_not_AX (Finset.mem_union.mpr (Or.inl hzA))
      have hdisj_Xv0 : Disjoint X {v₀} := Finset.disjoint_singleton_right.mpr
        (fun h => hv0_not_AX (Finset.mem_union.mpr (Or.inr h)))
      have hprod : (∑ a ∈ A, w a) * ((∑ b ∈ X, w b) + w v₀) =
          ∑ a ∈ A, ∑ x ∈ X ∪ {v₀}, w a * w x := by
        rw [← Finset.sum_singleton w v₀, ← Finset.sum_union hdisj_Xv0, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [hprod]
      refine Finset.sum_le_sum fun a ha => ?_
      calc ∑ x ∈ X ∪ {v₀}, w a * w x
          = ∑ x ∈ X ∪ {v₀}, (if T.rel a x then w a * w x else 0) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hax : T.rel a x := by
              rcases Finset.mem_union.mp hx with hxX | hxv0
              · have hne : a ≠ x := fun hEq => Finset.disjoint_left.mp hdisj_AX ha (hEq ▸ hxX)
                have hnx : ¬ T.rel x a := fun hrel =>
                  (Finset.mem_sdiff.mp ha).2
                    (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, x, hxX, hrel⟩)
                exact (hT a x hne).mpr hnx
              · rw [Finset.mem_singleton.mp hxv0]
                exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2.2
            simp [hax]
        _ ≤ ∑ x ∈ Finset.univ \ A, (if T.rel a x then w a * w x else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hXv0_sub fun x _ _ => by
              split_ifs
              · exact mul_nonneg (hw_nn a) (hw_nn x)
              · exact le_rfl
    have hIneq3 : (∑ a ∈ A, w a) + 2 * (∑ b ∈ X, w b) + 2 * w v₀ ≤ W := by
      have hmul : 2 * ((∑ a ∈ A, w a) * ((∑ b ∈ X, w b) + w v₀)) ≤
          (∑ a ∈ A, w a) * (W - ∑ a ∈ A, w a) := by
        rw [← hAw_comp, ← hcutA]; linarith
      nlinarith
    linarith
  have hcert := weighted_t1_hall_to_eulerFactT2Cert hT hw_nn v₀ hhall
  exact ⟨hcert, eulerFactT2Cert_to_univCFZ hT hw_nn
    (fun x => by split_ifs <;> norm_num) (by simp) (Classical.choice hcert)⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.balanced_heavyVertex_T1_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_heavyVertex_T1_univCFZ

open Classical in
/-- **Theorem 3C (`regular_eulerFactT2_c3_divergence_conservation`):**
on ANY `k`-regular unweighted tournament `T`, for ANY `EulerFactT2Cert T 1 p`, the weighted
circulation `c_3 · h` is itself strictly Eulerian at every vertex `v ∈ V`. -/
theorem regular_eulerFactT2_c3_divergence_conservation {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) {p : V → ℝ}
    (cert : EulerFactT2Cert T (fun _ => (1 : ℝ)) p) :
    ∀ v : V,
      ∑ i ∈ strictIn T.rel v, (c3Count T i v : ℝ) * cert.h i v =
      ∑ a ∈ strictOut T.rel v, (c3Count T v a : ℝ) * cert.h v a := by
  rcases hReg with ⟨hT, hdeg⟩
  have hin_card : ∀ v : V, (strictIn T.rel v).card = k := by
    intro v
    have hsum_out : ∑ u : V, (strictOut T.rel u).card = Fintype.card V * k := by
      simp [hdeg]
    have hsum_in : ∑ u : V, (strictIn T.rel u).card = ∑ u : V, (strictOut T.rel u).card := by
      have h1 : ∀ u : V, (strictIn T.rel u).card =
          ∑ x : V, if u ≠ x ∧ T.rel x u then 1 else 0 := fun u => by
        rw [strictIn, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by
          by_cases h : x = u
          · subst h; simp
          · have h' : u ≠ x := Ne.symm h
            simp [h, h']
      have h2 : ∀ u : V, (strictOut T.rel u).card =
          ∑ x : V, if x ≠ u ∧ T.rel u x then 1 else 0 := fun u => by
        rw [strictOut, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    have hpair : ∀ u : V, (strictOut T.rel u).card + (strictIn T.rel u).card + 1 =
        Fintype.card V := by
      intro u
      have hdisj : Disjoint (strictOut T.rel u) (strictIn T.rel u) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        exact (hT u x h1.1.symm).mp h1.2 h2.2
      have hunion : strictOut T.rel u ∪ strictIn T.rel u = Finset.univ.erase u := by
        ext x
        simp only [Finset.mem_union, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, and_true]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases hrel : T.rel u x
          · exact Or.inl ⟨hx, hrel⟩
          · exact Or.inr ⟨hx, (hT x u hx).mpr hrel⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    have htot : (∑ u : V, (strictOut T.rel u).card) + (∑ u : V, (strictIn T.rel u).card) +
        Fintype.card V = Fintype.card V * Fintype.card V := by
      have h := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun u _ => hpair u
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one] at h
      exact h
    rw [hsum_in, hsum_out] at htot
    have hv_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hcard_eq : Fintype.card V = 2 * k + 1 := by
      have : Fintype.card V * (2 * k + 1) = Fintype.card V * Fintype.card V := by linarith
      exact (Nat.mul_left_cancel hv_pos this).symm
    have hp := hpair v
    rw [hdeg v, hcard_eq] at hp
    omega
  have hle_v : ∀ v : V,
      ∑ a ∈ strictOut T.rel v, (c3Count T v a : ℝ) * cert.h v a ≤
      ∑ i ∈ strictIn T.rel v, (c3Count T i v : ℝ) * cert.h i v := by
    intro v
    have hsup_sum :
        (∑ k ∈ strictIn T.rel v, ∑ b : V, cert.f1 v k b) +
        (∑ a ∈ strictOut T.rel v, (c3Count T v a : ℝ) * cert.h v a) ≤ (k : ℝ) * p v := by
      have h1 : (∑ k ∈ strictIn T.rel v, ∑ b : V, cert.f1 v k b) +
          (∑ k ∈ strictIn T.rel v, ∑ a : V,
            if a ≠ k ∧ T.rel a k then cert.h v a * 1 else 0) ≤
          ∑ _k ∈ strictIn T.rel v, p v * 1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := (Finset.mem_filter.mp hk).2
        exact cert.supply_le v k ((hT k v hk'.1).mp hk'.2)
      have h2 : (∑ k ∈ strictIn T.rel v, ∑ a : V, if a ≠ k ∧ T.rel a k then cert.h v a * 1 else 0) =
          ∑ a ∈ strictOut T.rel v, (c3Count T v a : ℝ) * cert.h v a := by
        rw [Finset.sum_comm]
        have hsub : (∑ a : V, ∑ k ∈ strictIn T.rel v,
            if a ≠ k ∧ T.rel a k then cert.h v a * 1 else 0) =
            ∑ a ∈ strictOut T.rel v, ∑ k ∈ strictIn T.rel v,
              if a ≠ k ∧ T.rel a k then cert.h v a * 1 else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
          refine Finset.sum_eq_zero fun k _ => ?_
          have hh0 : cert.h v a = 0 := by
            by_contra hne
            obtain ⟨hva, hTva⟩ := cert.h_supp v a hne
            exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hva.symm, hTva⟩)
          simp [hh0]
        rw [hsub]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext k
        simp only [Finset.mem_filter, Finset.mem_inter, strictOut, strictIn, Finset.mem_univ,
          true_and]
        tauto
      rw [h2, Finset.sum_const, hin_card v, nsmul_eq_mul] at h1
      linarith
    have hdem_sum :
        (k : ℝ) * p v ≤
        (∑ b ∈ strictOut T.rel v, ∑ k : V, cert.f1 v k b) +
        (∑ i ∈ strictIn T.rel v, (c3Count T i v : ℝ) * cert.h i v) := by
      have h1 : (∑ _b ∈ strictOut T.rel v, p v * 1) ≤
          (∑ b ∈ strictOut T.rel v, ∑ k : V, cert.f1 v k b) +
          (∑ b ∈ strictOut T.rel v, ∑ i : V, if ¬ T.rel i b then cert.h i v * 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b hb => ?_
        have hb' := (Finset.mem_filter.mp hb).2
        exact cert.demand_ge v b hb'.1.symm ((hT v b hb'.1.symm).mp hb'.2)
      have h2 : (∑ b ∈ strictOut T.rel v, ∑ i : V, if ¬ T.rel i b then cert.h i v * 1 else 0) =
          ∑ i ∈ strictIn T.rel v, (c3Count T i v : ℝ) * cert.h i v := by
        rw [Finset.sum_comm]
        have hsub : (∑ i : V, ∑ b ∈ strictOut T.rel v,
            if ¬ T.rel i b then cert.h i v * 1 else 0) =
            ∑ i ∈ strictIn T.rel v, ∑ b ∈ strictOut T.rel v,
              if ¬ T.rel i b then cert.h i v * 1 else 0 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          refine Finset.sum_eq_zero fun b _ => ?_
          have hh0 : cert.h i v = 0 := by
            by_contra hne
            obtain ⟨hiv, hTiv⟩ := cert.h_supp i v hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiv, hTiv⟩)
          simp [hh0]
        rw [hsub]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext b
        simp only [Finset.mem_filter, Finset.mem_inter, strictOut, strictIn, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨⟨hbv, hTvb⟩, hnTib⟩
          have hbi : b ≠ i := fun hEq => hnTib (hEq ▸ T.refl i)
          exact ⟨⟨hbv, hTvb⟩, hbi, (hT b i hbi).mpr hnTib⟩
        · rintro ⟨⟨hbv, hTvb⟩, hbi, hTbi⟩
          exact ⟨⟨hbv, hTvb⟩, (hT b i hbi).mp hTbi⟩
      rw [h2, Finset.sum_const, hdeg v, nsmul_eq_mul] at h1
      linarith
    have hf1_eq : (∑ k ∈ strictIn T.rel v, ∑ b : V, cert.f1 v k b) =
        ∑ b ∈ strictOut T.rel v, ∑ k : V, cert.f1 v k b := by
      have hL : (∑ k ∈ strictIn T.rel v, ∑ b : V, cert.f1 v k b) =
          ∑ k : V, ∑ b : V, cert.f1 v k b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        refine Finset.sum_eq_zero fun b _ => ?_
        by_contra hne
        obtain ⟨hnvk, _, _, _⟩ := cert.f1_supp v k b hne
        have hkv : k ≠ v := fun hEq => hnvk (hEq ▸ T.refl v)
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkv, (hT k v hkv).mpr hnvk⟩)
      have hR : (∑ b ∈ strictOut T.rel v, ∑ k : V, cert.f1 v k b) =
          ∑ b : V, ∑ k : V, cert.f1 v k b := by
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        refine Finset.sum_eq_zero fun k _ => ?_
        by_contra hne
        obtain ⟨_, hbv, hTvb, _⟩ := cert.f1_supp v k b hne
        exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbv, hTvb⟩)
      rw [hL, hR, Finset.sum_comm]
    linarith
  have hsum_eq :
      (∑ v : V, ∑ a ∈ strictOut T.rel v, (c3Count T v a : ℝ) * cert.h v a) =
      ∑ v : V, ∑ i ∈ strictIn T.rel v, (c3Count T i v : ℝ) * cert.h i v := by
    have h1 : (∑ v : V, ∑ a ∈ strictOut T.rel v, (c3Count T v a : ℝ) * cert.h v a) =
        ∑ v : V, ∑ a : V, (c3Count T v a : ℝ) * cert.h v a := by
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hh0 : cert.h v a = 0 := by
        by_contra hne
        obtain ⟨hva, hTva⟩ := cert.h_supp v a hne
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hva.symm, hTva⟩)
      simp [hh0]
    have h2 : (∑ v : V, ∑ i ∈ strictIn T.rel v, (c3Count T i v : ℝ) * cert.h i v) =
        ∑ v : V, ∑ i : V, (c3Count T i v : ℝ) * cert.h i v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hh0 : cert.h i v = 0 := by
        by_contra hne
        obtain ⟨hiv, hTiv⟩ := cert.h_supp i v hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiv, hTiv⟩)
      simp [hh0]
    rw [h1, h2, Finset.sum_comm]
  intro v
  exact ((Finset.sum_eq_sum_iff_of_le (fun u _ => hle_v u)).mp hsum_eq v (Finset.mem_univ v)).symm

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.regular_eulerFactT2_c3_divergence_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regular_eulerFactT2_c3_divergence_conservation

end Theorem3BalancedAndC3Rigidity

/-! ## Section 4 (Thm 4A–4C): Weighted Sink-Free Violation Law & ALL `|V| ≤ 6` Tournaments -/

section Theorem4WeightedNLeSix

open Classical in
/-- Positive scalar rescaling of an `EulerFactT2Cert`. -/
private noncomputable def eulerFactT2Cert_scale {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {w p : V → ℝ} (cert : EulerFactT2Cert T w p) {c : ℝ} (hc : 0 < c) :
    EulerFactT2Cert T w (fun v => c * p v) where
  h u a := c * cert.h u a
  f1 i k b := c * cert.f1 i k b
  h_nonneg u a := mul_nonneg (le_of_lt hc) (cert.h_nonneg u a)
  h_supp u a hne := cert.h_supp u a (fun h0 => hne (by simp [h0]))
  h_euler i := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, cert.h_euler i]
  f1_nonneg i k b := mul_nonneg (le_of_lt hc) (cert.f1_nonneg i k b)
  f1_supp i k b hne := cert.f1_supp i k b (fun h0 => hne (by simp [h0]))
  supply_le i k hnik := by
    have h1 : (∑ b : V, c * cert.f1 i k b) = c * ∑ b : V, cert.f1 i k b :=
      (Finset.mul_sum _ _ _).symm
    have h2 : (∑ a : V, if a ≠ k ∧ T.rel a k then c * cert.h i a * w k else 0) =
        c * ∑ a : V, if a ≠ k ∧ T.rel a k then cert.h i a * w k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [h1, h2, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cert.supply_le i k hnik) (le_of_lt hc)
  demand_ge a b hab hnba := by
    have h1 : (∑ k : V, c * cert.f1 a k b) = c * ∑ k : V, cert.f1 a k b :=
      (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i : V, if ¬ T.rel i b then c * cert.h i a * w b else 0) =
        c * ∑ i : V, if ¬ T.rel i b then cert.h i a * w b else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [h1, h2, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cert.demand_ge a b hab hnba) (le_of_lt hc)

open Classical in
/-- **Theorem 4A (`weighted_minOutWeight_sinkFree_violation` — Weighted Sink-Free Violation Law):**
at any minimum-out-weight vertex `v₀` of a real-weighted tournament `(T, w)` (`w ≥ 0`), every
weighted-Hall-violating subset `X ⊆ N^+(v₀)` is sink-free (every `x ∈ X` beats some `y ∈ X`),
and consequently satisfies `3 ≤ X.card` and contains a directed 3-cycle. -/
theorem weighted_minOutWeight_sinkFree_violation {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (v₀ : V) (hmin : ∀ u : V, ∑ j ∈ strictOut T.rel v₀, w j ≤ ∑ j ∈ strictOut T.rel u, w j)
    (X : Finset V) (hX : X ⊆ strictOut T.rel v₀)
    (hviol : ∑ k ∈ (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k), w k <
      ∑ b ∈ X, w b) :
    (∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ T.rel x y) ∧ 3 ≤ X.card := by
  let Y : Finset V := (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k)
  have hsinkFree : ∀ x ∈ X, ∃ y ∈ X, y ≠ x ∧ T.rel x y := by
    intro x hx
    by_contra hno
    push Not at hno
    have hx_out : x ≠ v₀ ∧ T.rel v₀ x := (Finset.mem_filter.mp (hX hx)).2
    have hsub : strictOut T.rel x ⊆ (strictOut T.rel v₀ \ X) ∪ Y := by
      intro z hz
      have hz' : z ≠ x ∧ T.rel x z := (Finset.mem_filter.mp hz).2
      have hzv0 : z ≠ v₀ := by
        intro hEq
        rw [hEq] at hz'
        exact (hT v₀ x hx_out.1.symm).mp hx_out.2 hz'.2
      by_cases hv0z : T.rel v₀ z
      · refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv0, hv0z⟩, ?_⟩))
        intro hzX
        exact hno z hzX hz'.1 hz'.2
      · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzv0, (hT z v₀ hzv0).mpr hv0z⟩,
            x, hx, hz'.2⟩))
    have hdisj : Disjoint (strictOut T.rel v₀ \ X) Y := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).2
      exact (hT v₀ z h1.1.symm).mp h1.2 h2.2
    have hle1 : ∑ z ∈ strictOut T.rel x, w z ≤
        (∑ b ∈ strictOut T.rel v₀ \ X, w b) + ∑ k ∈ Y, w k := by
      calc ∑ z ∈ strictOut T.rel x, w z
          ≤ ∑ z ∈ (strictOut T.rel v₀ \ X) ∪ Y, w z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hw z
        _ = (∑ b ∈ strictOut T.rel v₀ \ X, w b) + ∑ k ∈ Y, w k :=
            Finset.sum_union hdisj
    have hsplit : (∑ b ∈ strictOut T.rel v₀ \ X, w b) + ∑ b ∈ X, w b =
        ∑ b ∈ strictOut T.rel v₀, w b :=
      Finset.sum_sdiff hX
    have hmin_x := hmin x
    linarith
  refine ⟨hsinkFree, ?_⟩
  have hXne : X.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hYnn : 0 ≤ ∑ k ∈ (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k), w k :=
      Finset.sum_nonneg fun k _ => hw k
    rw [hemp] at hYnn hviol
    simp only [Finset.sum_empty] at hviol
    linarith
  obtain ⟨x, hx⟩ := hXne
  obtain ⟨y, hy, hyx, hxy⟩ := hsinkFree x hx
  obtain ⟨z, hz, hzy, hyz⟩ := hsinkFree y hy
  have hzx : z ≠ x := by
    intro hEq
    rw [hEq] at hyz
    exact (hT x y hyx.symm).mp hxy hyz
  have hsub3 : ({x, y, z} : Finset V) ⊆ X := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard3 : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hzy.symm]
    · simp [hyx.symm, hzx.symm]
  calc 3 = ({x, y, z} : Finset V).card := hcard3.symm
    _ ≤ X.card := Finset.card_le_card hsub3

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.weighted_minOutWeight_sinkFree_violation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weighted_minOutWeight_sinkFree_violation

open Classical in
/-- Single-out-neighbor `T1_only` sufficient criterion (1 in-neighbor). -/
private lemma t1_of_out_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (x y z : V) (hout : strictOut T.rel x = {y}) (hzin : z ∈ strictIn T.rel x)
    (hyz : T.rel y z) (hle : w y ≤ w z) :
    ∃ v : V, Nonempty (EulerFactT2Cert T w (fun t => if t = v then 1 else 0)) := by
  refine ⟨x, weighted_t1_hall_to_eulerFactT2Cert hT hw x fun X hX => ?_⟩
  rw [hout, Finset.subset_singleton_iff] at hX
  rcases hX with rfl | rfl
  · simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k _ => hw k
  · rw [Finset.sum_singleton]
    exact le_trans hle (Finset.single_le_sum (f := w) (fun k _ => hw k)
      (Finset.mem_filter.mpr ⟨hzin, y, Finset.mem_singleton_self y, hyz⟩))

open Classical in
/-- Single-out-neighbor `T1_only` sufficient criterion (2 in-neighbors). -/
private lemma t1_of_out_singleton2 {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (x y z₁ z₂ : V) (hne : z₁ ≠ z₂) (hout : strictOut T.rel x = {y})
    (hz1 : z₁ ∈ strictIn T.rel x) (hz2 : z₂ ∈ strictIn T.rel x)
    (hy1 : T.rel y z₁) (hy2 : T.rel y z₂) (hle : w y ≤ w z₁ + w z₂) :
    ∃ v : V, Nonempty (EulerFactT2Cert T w (fun t => if t = v then 1 else 0)) := by
  refine ⟨x, weighted_t1_hall_to_eulerFactT2Cert hT hw x fun X hX => ?_⟩
  rw [hout, Finset.subset_singleton_iff] at hX
  rcases hX with rfl | rfl
  · simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k _ => hw k
  · rw [Finset.sum_singleton]
    have hsub : ({z₁, z₂} : Finset V) ⊆
        (strictIn T.rel x).filter (fun k => ∃ b ∈ ({y} : Finset V), T.rel b k) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hz1, y, Finset.mem_singleton_self y, hy1⟩
      · exact Finset.mem_filter.mpr ⟨hz2, y, Finset.mem_singleton_self y, hy2⟩
    calc w y ≤ w z₁ + w z₂ := hle
      _ = ∑ k ∈ ({z₁, z₂} : Finset V), w k := (Finset.sum_pair hne).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k

open Classical in
/-- Two-out-neighbor `T1_only` sufficient criterion (disjoint matching). -/
private lemma t1_of_out_pair_match {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (x y₁ y₂ z₁ z₂ : V) (hyne : y₁ ≠ y₂) (hzne : z₁ ≠ z₂)
    (hout : strictOut T.rel x = {y₁, y₂})
    (hz1 : z₁ ∈ strictIn T.rel x) (hz2 : z₂ ∈ strictIn T.rel x)
    (h1 : T.rel y₁ z₁) (h2 : T.rel y₂ z₂) (hle1 : w y₁ ≤ w z₁) (hle2 : w y₂ ≤ w z₂) :
    ∃ v : V, Nonempty (EulerFactT2Cert T w (fun t => if t = v then 1 else 0)) := by
  refine ⟨x, weighted_t1_hall_to_eulerFactT2Cert hT hw x fun X hX => ?_⟩
  rw [hout] at hX
  by_cases h1m : y₁ ∈ X <;> by_cases h2m : y₂ ∈ X
  · have hXeq : X = {y₁, y₂} := Finset.Subset.antisymm hX fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    subst hXeq
    have hsub : ({z₁, z₂} : Finset V) ⊆
        (strictIn T.rel x).filter (fun k => ∃ b ∈ ({y₁, y₂} : Finset V), T.rel b k) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hz1, y₁, by simp, h1⟩
      · exact Finset.mem_filter.mpr ⟨hz2, y₂, by simp, h2⟩
    calc ∑ t ∈ ({y₁, y₂} : Finset V), w t = w y₁ + w y₂ := Finset.sum_pair hyne
      _ ≤ w z₁ + w z₂ := by linarith
      _ = ∑ k ∈ ({z₁, z₂} : Finset V), w k := (Finset.sum_pair hzne).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
  · have hXeq : X = {y₁} := Finset.Subset.antisymm
      (fun t ht => by
        have h := hX ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · rfl
        · exact (h2m ht).elim)
      (Finset.singleton_subset_iff.mpr h1m)
    subst hXeq; rw [Finset.sum_singleton]
    exact le_trans hle1 (Finset.single_le_sum (f := w) (fun k _ => hw k)
      (Finset.mem_filter.mpr ⟨hz1, y₁, Finset.mem_singleton_self y₁, h1⟩))
  · have hXeq : X = {y₂} := Finset.Subset.antisymm
      (fun t ht => by
        have h := hX ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · exact (h1m ht).elim
        · rfl)
      (Finset.singleton_subset_iff.mpr h2m)
    subst hXeq; rw [Finset.sum_singleton]
    exact le_trans hle2 (Finset.single_le_sum (f := w) (fun k _ => hw k)
      (Finset.mem_filter.mpr ⟨hz2, y₂, Finset.mem_singleton_self y₂, h2⟩))
  · have hXeq : X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
      have h := hX ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> contradiction
    subst hXeq; simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k _ => hw k

open Classical in
/-- Two-out-neighbor `T1_only` criterion (`y₁ → z₁`, `y₂ → {z₁, z₂}`). -/
private lemma t1_of_out_pair_tri {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (x y₁ y₂ z₁ z₂ : V) (hyne : y₁ ≠ y₂) (hzne : z₁ ≠ z₂)
    (hout : strictOut T.rel x = {y₁, y₂})
    (hz1 : z₁ ∈ strictIn T.rel x) (hz2 : z₂ ∈ strictIn T.rel x)
    (h11 : T.rel y₁ z₁) (h21 : T.rel y₂ z₁) (h22 : T.rel y₂ z₂)
    (hle1 : w y₁ ≤ w z₁) (hle12 : w y₁ + w y₂ ≤ w z₁ + w z₂) :
    ∃ v : V, Nonempty (EulerFactT2Cert T w (fun t => if t = v then 1 else 0)) := by
  refine ⟨x, weighted_t1_hall_to_eulerFactT2Cert hT hw x fun X hX => ?_⟩
  rw [hout] at hX
  by_cases h1m : y₁ ∈ X <;> by_cases h2m : y₂ ∈ X
  · have hXeq : X = {y₁, y₂} := Finset.Subset.antisymm hX fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    subst hXeq
    have hsub : ({z₁, z₂} : Finset V) ⊆
        (strictIn T.rel x).filter (fun k => ∃ b ∈ ({y₁, y₂} : Finset V), T.rel b k) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hz1, y₁, by simp, h11⟩
      · exact Finset.mem_filter.mpr ⟨hz2, y₂, by simp, h22⟩
    calc ∑ t ∈ ({y₁, y₂} : Finset V), w t = w y₁ + w y₂ := Finset.sum_pair hyne
      _ ≤ w z₁ + w z₂ := hle12
      _ = ∑ k ∈ ({z₁, z₂} : Finset V), w k := (Finset.sum_pair hzne).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
  · have hXeq : X = {y₁} := Finset.Subset.antisymm
      (fun t ht => by
        have h := hX ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · rfl
        · exact (h2m ht).elim)
      (Finset.singleton_subset_iff.mpr h1m)
    subst hXeq; rw [Finset.sum_singleton]
    exact le_trans hle1 (Finset.single_le_sum (f := w) (fun k _ => hw k)
      (Finset.mem_filter.mpr ⟨hz1, y₁, Finset.mem_singleton_self y₁, h11⟩))
  · have hXeq : X = {y₂} := Finset.Subset.antisymm
      (fun t ht => by
        have h := hX ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · exact (h1m ht).elim
        · rfl)
      (Finset.singleton_subset_iff.mpr h2m)
    subst hXeq; rw [Finset.sum_singleton]
    have hsub : ({z₁, z₂} : Finset V) ⊆
        (strictIn T.rel x).filter (fun k => ∃ b ∈ ({y₂} : Finset V), T.rel b k) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hz1, y₂, by simp, h21⟩
      · exact Finset.mem_filter.mpr ⟨hz2, y₂, by simp, h22⟩
    have hle2 : w y₂ ≤ w z₁ + w z₂ := by linarith [hw y₁]
    calc w y₂ ≤ w z₁ + w z₂ := hle2
      _ = ∑ k ∈ ({z₁, z₂} : Finset V), w k := (Finset.sum_pair hzne).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
  · have hXeq : X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
      have h := hX ht; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> contradiction
    subst hXeq; simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k _ => hw k

open Classical in
/-- Helper to characterize `strictOut T.rel x = {y}` on a 5-element set. -/
private lemma strictOut_eq_singleton_five {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (x y z₁ z₂ z₃ : V)
    (hall : ∀ t : V, t = x ∨ t = y ∨ t = z₁ ∨ t = z₂ ∨ t = z₃)
    (hxy : x ≠ y) (hxz1 : x ≠ z₁) (hxz2 : x ≠ z₂) (hxz3 : x ≠ z₃)
    (hry : T.rel x y) (hz1 : T.rel z₁ x) (hz2 : T.rel z₂ x) (hz3 : T.rel z₃ x) :
    strictOut T.rel x = {y} := by
  ext t
  simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨htx, hxt⟩
    rcases hall t with h | h | h | h | h
    · exact (htx h).elim
    · exact h
    · rw [h] at hxt; exact ((hT z₁ x hxz1.symm).mp hz1 hxt).elim
    · rw [h] at hxt; exact ((hT z₂ x hxz2.symm).mp hz2 hxt).elim
    · rw [h] at hxt; exact ((hT z₃ x hxz3.symm).mp hz3 hxt).elim
  · rintro rfl; exact ⟨hxy.symm, hry⟩

open Classical in
/-- Helper to characterize `strictOut T.rel x = {y₁, y₂}` on a 5-element set. -/
private lemma strictOut_eq_pair_five {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (x y₁ y₂ z₁ z₂ : V)
    (hall : ∀ t : V, t = x ∨ t = y₁ ∨ t = y₂ ∨ t = z₁ ∨ t = z₂)
    (hxy1 : x ≠ y₁) (hxy2 : x ≠ y₂) (hxz1 : x ≠ z₁) (hxz2 : x ≠ z₂)
    (hry1 : T.rel x y₁) (hry2 : T.rel x y₂) (hz1 : T.rel z₁ x) (hz2 : T.rel z₂ x) :
    strictOut T.rel x = {y₁, y₂} := by
  ext t
  simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨htx, hxt⟩
    rcases hall t with h | h | h | h | h
    · exact (htx h).elim
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at hxt; exact ((hT z₁ x hxz1.symm).mp hz1 hxt).elim
    · rw [h] at hxt; exact ((hT z₂ x hxz2.symm).mp hz2 hxt).elim
  · rintro (rfl | rfl)
    · exact ⟨hxy1.symm, hry1⟩
    · exact ⟨hxy2.symm, hry2⟩

open Classical in
/-- Subcase `k = 1` of 5-vertex `v₀ → C_3 → u → v₀` (`x₁ → u`, `u → x₂`, `u → x₃`). -/
private lemma card_five_c3_k1 {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (v₀ x₁ x₂ x₃ u : V)
    (hall : ∀ t : V, t = v₀ ∨ t = x₁ ∨ t = x₂ ∨ t = x₃ ∨ t = u)
    (hv1 : v₀ ≠ x₁) (hv2 : v₀ ≠ x₂) (hv3 : v₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h1u : x₁ ≠ u) (h23 : x₂ ≠ x₃) (h2u : x₂ ≠ u) (h3u : x₃ ≠ u)
    (h01 : T.rel v₀ x₁) (h02 : T.rel v₀ x₂) (h03 : T.rel v₀ x₃) (huv0 : T.rel u v₀)
    (hr12 : T.rel x₁ x₂) (hr23 : T.rel x₂ x₃) (hr31 : T.rel x₃ x₁)
    (h1ru : T.rel x₁ u) (hu2 : T.rel u x₂) (hu3 : T.rel u x₃) :
    ∃ v : V, Nonempty (EulerFactT2Cert T w (fun t => if t = v then 1 else 0)) := by
  have hout1 : strictOut T.rel x₁ = {x₂, u} :=
    strictOut_eq_pair_five hT x₁ x₂ u v₀ x₃
      (fun t => by rcases hall t with h | h | h | h | h <;> tauto)
      h12 h1u hv1.symm h13 hr12 h1ru h01 hr31
  have hout2 : strictOut T.rel x₂ = {x₃} :=
    strictOut_eq_singleton_five hT x₂ x₃ v₀ x₁ u
      (fun t => by rcases hall t with h | h | h | h | h <;> tauto)
      h23 hv2.symm h12.symm h2u hr23 h02 hr12 hu2
  have hout3 : strictOut T.rel x₃ = {x₁} :=
    strictOut_eq_singleton_five hT x₃ x₁ v₀ x₂ u
      (fun t => by rcases hall t with h | h | h | h | h <;> tauto)
      h13.symm hv3.symm h23.symm h3u hr31 h03 hr23 hu3
  by_cases hA : w x₃ ≤ w x₁
  · exact t1_of_out_singleton hT hw x₂ x₃ x₁ hout2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, hr12⟩) hr31 hA
  · by_cases hB : w x₁ ≤ w x₂ + w u
    · exact t1_of_out_singleton2 hT hw x₃ x₁ x₂ u h2u hout3
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23, hr23⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3u.symm, hu3⟩) hr12 h1ru hB
    · exact t1_of_out_pair_tri hT hw x₁ x₂ u x₃ v₀ h2u hv3.symm hout1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13.symm, hr31⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, h01⟩) hr23 hu3 huv0
        (by linarith [hw u]) (by linarith [hw v₀])

open Classical in
/-- Subcase `k = 2` of 5-vertex `v₀ → C_3 → u → v₀` (`x₁ → u`, `x₂ → u`, `u → x₃`). -/
private lemma card_five_c3_k2 {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (v₀ x₁ x₂ x₃ u : V)
    (hall : ∀ t : V, t = v₀ ∨ t = x₁ ∨ t = x₂ ∨ t = x₃ ∨ t = u)
    (hv1 : v₀ ≠ x₁) (hv2 : v₀ ≠ x₂) (hv3 : v₀ ≠ x₃) (hvu : v₀ ≠ u)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h1u : x₁ ≠ u) (h23 : x₂ ≠ x₃) (h2u : x₂ ≠ u) (h3u : x₃ ≠ u)
    (h01 : T.rel v₀ x₁) (h02 : T.rel v₀ x₂) (h03 : T.rel v₀ x₃) (huv0 : T.rel u v₀)
    (hr12 : T.rel x₁ x₂) (hr23 : T.rel x₂ x₃) (hr31 : T.rel x₃ x₁)
    (h1ru : T.rel x₁ u) (h2ru : T.rel x₂ u) (hu3 : T.rel u x₃) :
    ∃ v : V, Nonempty (EulerFactT2Cert T w (fun t => if t = v then 1 else 0)) := by
  have hout1 : strictOut T.rel x₁ = {x₂, u} :=
    strictOut_eq_pair_five hT x₁ x₂ u v₀ x₃
      (fun t => by rcases hall t with h | h | h | h | h <;> tauto)
      h12 h1u hv1.symm h13 hr12 h1ru h01 hr31
  have hout2 : strictOut T.rel x₂ = {x₃, u} :=
    strictOut_eq_pair_five hT x₂ x₃ u v₀ x₁
      (fun t => by rcases hall t with h | h | h | h | h <;> tauto)
      h23 h2u hv2.symm h12.symm hr23 h2ru h02 hr12
  have hout3 : strictOut T.rel x₃ = {x₁} :=
    strictOut_eq_singleton_five hT x₃ x₁ v₀ x₂ u
      (fun t => by rcases hall t with h | h | h | h | h <;> tauto)
      h13.symm hv3.symm h23.symm h3u hr31 h03 hr23 hu3
  have houtu : strictOut T.rel u = {x₃, v₀} :=
    strictOut_eq_pair_five hT u x₃ v₀ x₁ x₂
      (fun t => by rcases hall t with h | h | h | h | h <;> tauto)
      h3u.symm hvu.symm h1u.symm h2u.symm hu3 huv0 h1ru h2ru
  by_cases h3ok : w x₁ ≤ w x₂ + w u
  · exact t1_of_out_singleton2 hT hw x₃ x₁ x₂ u h2u hout3
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23, hr23⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3u.symm, hu3⟩) hr12 h1ru h3ok
  · by_cases huok : w x₃ ≤ w x₁ ∧ w x₃ + w v₀ ≤ w x₁ + w x₂
    · exact t1_of_out_pair_tri hT hw u x₃ v₀ x₁ x₂ hv3.symm h12 houtu
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1u, h1ru⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2u, h2ru⟩) hr31 h01 h02 huok.1 huok.2
    · by_cases h1ok : w x₂ ≤ w x₃ ∧ w x₂ + w u ≤ w x₃ + w v₀
      · exact t1_of_out_pair_tri hT hw x₁ x₂ u x₃ v₀ h2u hv3.symm hout1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13.symm, hr31⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, h01⟩) hr23 hu3 huv0 h1ok.1 h1ok.2
      · have h2ok : w x₃ ≤ w x₁ ∧ w u ≤ w v₀ := by
          push Not at h3ok huok h1ok
          by_cases h31 : w x₃ ≤ w x₁
          · have hsum := huok h31
            have h23_gt : w x₃ < w x₂ := by
              by_contra hle; push Not at hle
              have := h1ok hle
              linarith [hw x₂]
            exact ⟨h31, by linarith [hw x₂]⟩
          · push Not at h31
            have h23_le : w x₂ ≤ w x₃ := by linarith [hw u]
            have := h1ok h23_le
            linarith [hw v₀]
        exact t1_of_out_pair_match hT hw x₂ x₃ u x₁ v₀ h3u hv1.symm hout2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, hr12⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, h02⟩) hr31 huv0 h2ok.1 h2ok.2

open Classical in
/-- Helper for 5-vertex tournaments of the form `v₀ → C_3(a,b,c)`, `u → v₀`: some vertex
always satisfies the weighted single-vertex Hall condition (`T1_only`). -/
private lemma card_five_c3_t1_exists {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (v₀ a b c u : V)
    (hv_all : ∀ x : V, x = v₀ ∨ x = a ∨ x = b ∨ x = c ∨ x = u)
    (hva : v₀ ≠ a) (hvb : v₀ ≠ b) (hvc : v₀ ≠ c) (hvu : v₀ ≠ u)
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hbc : b ≠ c) (hbu : b ≠ u) (hcu : c ≠ u)
    (hv0a : T.rel v₀ a) (hv0b : T.rel v₀ b) (hv0c : T.rel v₀ c) (huv0 : T.rel u v₀)
    (hTab : T.rel a b) (hTbc : T.rel b c) (hTca : T.rel c a) :
    ∃ v : V, Nonempty (EulerFactT2Cert T w (fun x => if x = v then 1 else 0)) := by
  by_cases ha : T.rel a u <;> by_cases hb : T.rel b u <;> by_cases hc : T.rel c u
  · -- k = 3: `{a, b, c} → u`
    by_cases hv0_ok : w a + w b + w c ≤ w u
    · refine ⟨v₀, weighted_t1_hall_to_eulerFactT2Cert hT hw v₀ fun X hX => ?_⟩
      by_cases hXne : X.Nonempty
      · obtain ⟨x, hx⟩ := hXne
        have hxu : T.rel x u := by
          have hx' := (Finset.mem_filter.mp (hX hx)).2
          rcases hv_all x with h | h | h | h | h
          · exact (hx'.1 h).elim
          · rwa [h]
          · rwa [h]
          · rwa [h]
          · rw [h] at hx'; exact ((hT u v₀ hvu.symm).mp huv0 hx'.2).elim
        have hsubX : X ⊆ {a, b, c} := fun t ht => by
          have ht' := (Finset.mem_filter.mp (hX ht)).2
          rcases hv_all t with h | h | h | h | h
          · exact (ht'.1 h).elim
          · simp [h]
          · simp [h]
          · simp [h]
          · rw [h] at ht'; exact ((hT u v₀ hvu.symm).mp huv0 ht'.2).elim
        have hsumX : ∑ t ∈ X, w t ≤ w a + w b + w c := by
          calc ∑ t ∈ X, w t ≤ ∑ t ∈ ({a, b, c} : Finset V), w t :=
                Finset.sum_le_sum_of_subset_of_nonneg hsubX fun t _ _ => hw t
            _ = w a + w b + w c := by
                rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
        have hu_mem : u ∈ (strictIn T.rel v₀).filter (fun k => ∃ t ∈ X, T.rel t k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu.symm, huv0⟩,
            x, hx, hxu⟩
        exact le_trans (le_trans hsumX hv0_ok)
          (Finset.single_le_sum (f := w) (fun k _ => hw k) hu_mem)
      · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
        simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k _ => hw k
    · by_cases hu_ok : w v₀ ≤ w a + w b + w c
      · refine ⟨u, weighted_t1_hall_to_eulerFactT2Cert hT hw u fun X hX => ?_⟩
        have houtu : strictOut T.rel u = {v₀} :=
          strictOut_eq_singleton_five hT u v₀ a b c
            (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
            hvu.symm hau.symm hbu.symm hcu.symm huv0 ha hb hc
        rw [houtu, Finset.subset_singleton_iff] at hX
        rcases hX with rfl | rfl
        · simp only [Finset.sum_empty]; exact Finset.sum_nonneg fun k _ => hw k
        · rw [Finset.sum_singleton]
          have hsub : ({a, b, c} : Finset V) ⊆
              (strictIn T.rel u).filter (fun k => ∃ t ∈ ({v₀} : Finset V), T.rel t k) := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hau, ha⟩,
                v₀, by simp, hv0a⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu, hb⟩,
                v₀, by simp, hv0b⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu, hc⟩,
                v₀, by simp, hv0c⟩
          calc w v₀ ≤ w a + w b + w c := hu_ok
            _ = ∑ k ∈ ({a, b, c} : Finset V), w k := by
                rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw k
      · have huv_le : w u ≤ w v₀ := by linarith
        have houta : strictOut T.rel a = {b, u} :=
          strictOut_eq_pair_five hT a b u v₀ c
            (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
            hab hau hva.symm hac hTab ha hv0a hTca
        have houtb : strictOut T.rel b = {c, u} :=
          strictOut_eq_pair_five hT b c u v₀ a
            (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
            hbc hbu hvb.symm hab.symm hTbc hb hv0b hTab
        have houtc : strictOut T.rel c = {a, u} :=
          strictOut_eq_pair_five hT c a u v₀ b
            (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
            hac.symm hcu hvc.symm hbc.symm hTca hc hv0c hTbc
        by_cases h1 : w b ≤ w c
        · exact t1_of_out_pair_match hT hw a b u c v₀ hbu hvc.symm houta
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm, hTca⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, hv0a⟩) hTbc huv0 h1 huv_le
        · by_cases h2 : w c ≤ w a
          · exact t1_of_out_pair_match hT hw b c u a v₀ hcu hva.symm houtb
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hTab⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb, hv0b⟩) hTca huv0 h2 huv_le
          · exact t1_of_out_pair_match hT hw c a u b v₀ hau hvb.symm houtc
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hTbc⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, hv0c⟩) hTab huv0 (by linarith) huv_le
  · exact card_five_c3_k2 hT hw v₀ a b c u hv_all hva hvb hvc hvu hab hac hau hbc hbu hcu
      hv0a hv0b hv0c huv0 hTab hTbc hTca ha hb ((hT u c hcu.symm).mpr hc)
  · exact card_five_c3_k2 hT hw v₀ c a b u
      (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
      hvc hva hvb hvu hac.symm hbc.symm hcu hab hau hbu hv0c hv0a hv0b huv0 hTca hTab hTbc
      hc ha ((hT u b hbu.symm).mpr hb)
  · exact card_five_c3_k1 hT hw v₀ a b c u hv_all hva hvb hvc hab hac hau hbc hbu hcu
      hv0a hv0b hv0c huv0 hTab hTbc hTca ha ((hT u b hbu.symm).mpr hb) ((hT u c hcu.symm).mpr hc)
  · exact card_five_c3_k2 hT hw v₀ b c a u
      (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
      hvb hvc hva hvu hbc hab.symm hbu hac.symm hcu hau hv0b hv0c hv0a huv0 hTbc hTca hTab
      hb hc ((hT u a hau.symm).mpr ha)
  · exact card_five_c3_k1 hT hw v₀ b c a u
      (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
      hvb hvc hva hbc hab.symm hbu hac.symm hcu hau hv0b hv0c hv0a huv0 hTbc hTca hTab
      hb ((hT u c hcu.symm).mpr hc) ((hT u a hau.symm).mpr ha)
  · exact card_five_c3_k1 hT hw v₀ c a b u
      (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
      hvc hva hvb hac.symm hbc.symm hcu hab hau hbu hv0c hv0a hv0b huv0 hTca hTab hTbc
      hc ((hT u a hau.symm).mpr ha) ((hT u b hbu.symm).mpr hb)
  · have hua := (hT u a hau.symm).mpr ha
    have hub := (hT u b hbu.symm).mpr hb
    have huc := (hT u c hcu.symm).mpr hc
    have houta : strictOut T.rel a = {b} :=
      strictOut_eq_singleton_five hT a b v₀ c u
        (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
        hab hva.symm hac hau hTab hv0a hTca hua
    have houtb : strictOut T.rel b = {c} :=
      strictOut_eq_singleton_five hT b c v₀ a u
        (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
        hbc hvb.symm hab.symm hbu hTbc hv0b hTab hub
    have houtc : strictOut T.rel c = {a} :=
      strictOut_eq_singleton_five hT c a v₀ b u
        (fun t => by rcases hv_all t with h | h | h | h | h <;> tauto)
        hac.symm hvc.symm hbc.symm hcu hTca hv0c hTbc huc
    by_cases h1 : w b ≤ w c
    · exact t1_of_out_singleton hT hw a b c houta
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.symm, hTca⟩) hTbc h1
    · by_cases h2 : w c ≤ w a
      · exact t1_of_out_singleton hT hw b c a houtb
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hTab⟩) hTca h2
      · exact t1_of_out_singleton hT hw c a b houtc
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hTbc⟩) hTab (by linarith)

open Classical in
/-- **Theorem 4B (`all_realWeighted_card_le_five_T1_univCFZ`):**
EVERY tournament on `|V| ≤ 5` vertices with arbitrary nonnegative real weights `w ≥ 0` admits a
single-vertex pure Type-1 `EulerFactT2Cert` (`p = e_{v₀}`, `h = 0`) and satisfies
`UniversalCoupledCFZ T.rel w`. -/
theorem all_realWeighted_card_le_five_T1_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T) (hcard : Fintype.card V ≤ 5)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∃ v₀ : V, Nonempty (EulerFactT2Cert T w (fun x => if x = v₀ then 1 else 0))) ∧
    UniversalCoupledCFZ T.rel w := by
  have hex : ∃ v₀ : V, Nonempty (EulerFactT2Cert T w (fun x => if x = v₀ then 1 else 0)) := by
    obtain ⟨v₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset V)
      (fun u => ∑ j ∈ strictOut T.rel u, w j) Finset.univ_nonempty
    by_cases hHall : ∀ X : Finset V, X ⊆ strictOut T.rel v₀ →
        ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k), w k
    · exact ⟨v₀, weighted_t1_hall_to_eulerFactT2Cert hT hw v₀ hHall⟩
    · push Not at hHall
      obtain ⟨X, hX, hviol⟩ := hHall
      obtain ⟨hsinkFree, hX3⟩ :=
        weighted_minOutWeight_sinkFree_violation hT hw v₀ (fun u => hmin u (Finset.mem_univ u))
          X hX hviol
      have hdisj_oi : Disjoint (strictOut T.rel v₀) (strictIn T.rel v₀) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        exact (hT v₀ x h1'.1.symm).mp h1'.2 h2'.2
      have hpart : strictOut T.rel v₀ ∪ strictIn T.rel v₀ = Finset.univ.erase v₀ := by
        ext x
        simp only [Finset.mem_union, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, and_true]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases hrel : T.rel v₀ x
          · exact Or.inl ⟨hx, hrel⟩
          · exact Or.inr ⟨hx, (hT x v₀ hx).mpr hrel⟩
      have hcard_sum :
          (strictOut T.rel v₀).card + (strictIn T.rel v₀).card + 1 = Fintype.card V := by
        have h1 := Finset.card_union_of_disjoint hdisj_oi
        rw [hpart, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at h1
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
        omega
      by_cases hin0 : (strictIn T.rel v₀).card = 0
      · have hin_emp : strictIn T.rel v₀ = ∅ := Finset.card_eq_zero.mp hin0
        have hsumX_pos : 0 < ∑ b ∈ X, w b := by
          have hY0 : ∑ k ∈ (strictIn T.rel v₀).filter (fun k => ∃ b ∈ X, T.rel b k), w k = 0 := by
            simp [hin_emp]
          linarith
        have hex_pos : ∃ x ∈ X, 0 < w x := by
          by_contra hno; push Not at hno
          have h0 : ∑ b ∈ X, w b = 0 := Finset.sum_eq_zero fun b hb => le_antisymm (hno b hb) (hw b)
          linarith
        obtain ⟨x, hxX, hwx⟩ := hex_pos
        have hx_out : x ∈ strictOut T.rel v₀ := hX hxX
        have hsub_x : strictOut T.rel x ⊆ (strictOut T.rel v₀).erase x := by
          intro z hz
          have hz' := (Finset.mem_filter.mp hz).2
          have hzv0 : z ≠ v₀ := by
            intro hEq
            rw [hEq] at hz'
            have hx' := (Finset.mem_filter.mp hx_out).2
            exact (hT v₀ x hx'.1.symm).mp hx'.2 hz'.2
          refine Finset.mem_erase.mpr ⟨hz'.1, ?_⟩
          have hz_mem : z ∈ strictOut T.rel v₀ ∪ strictIn T.rel v₀ := by
            rw [hpart]; exact Finset.mem_erase.mpr ⟨hzv0, Finset.mem_univ z⟩
          simpa [hin_emp] using hz_mem
        have hlt_x : ∑ z ∈ strictOut T.rel x, w z < ∑ j ∈ strictOut T.rel v₀, w j := by
          calc ∑ z ∈ strictOut T.rel x, w z
              ≤ ∑ z ∈ (strictOut T.rel v₀).erase x, w z :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_x fun z _ _ => hw z
            _ = (∑ j ∈ strictOut T.rel v₀, w j) - w x :=
                Finset.sum_erase_eq_sub hx_out
            _ < ∑ j ∈ strictOut T.rel v₀, w j := by linarith
        linarith [hmin x (Finset.mem_univ x)]
      · have hX_le_out : X.card ≤ (strictOut T.rel v₀).card := Finset.card_le_card hX
        have hX_eq3 : X.card = 3 := by omega
        have hin_eq1 : (strictIn T.rel v₀).card = 1 := by omega
        have hout_eq3 : (strictOut T.rel v₀).card = 3 := by omega
        have hX_eq_out : X = strictOut T.rel v₀ :=
          Finset.eq_of_subset_of_card_le hX (by omega)
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hin_eq1
        have hu_in : u ∈ strictIn T.rel v₀ := by rw [hu_eq]; exact Finset.mem_singleton_self u
        have hu' : u ≠ v₀ ∧ T.rel u v₀ := (Finset.mem_filter.mp hu_in).2
        have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hXne
        obtain ⟨b, hb, hba, hTab⟩ := hsinkFree a ha
        obtain ⟨c, hc, hcb, hTbc⟩ := hsinkFree b hb
        have hca : c ≠ a := fun hEq => by
          rw [hEq] at hTbc; exact (hT a b hba.symm).mp hTab hTbc
        have hsub3 : ({a, b, c} : Finset V) ⊆ X := fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption
        have hcard3 : ({a, b, c} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hcb.symm]
          · simp [hba.symm, hca.symm]
        have hX_eq3set : ({a, b, c} : Finset V) = X :=
          Finset.eq_of_subset_of_card_le hsub3 (by omega)
        have hTca : T.rel c a := by
          obtain ⟨y, hyX, hyc, hTcy⟩ := hsinkFree c hc
          rw [← hX_eq3set] at hyX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyX
          rcases hyX with hya | hyb | hyc'
          · rwa [hya] at hTcy
          · rw [hyb] at hTcy; exact ((hT b c hcb.symm).mp hTbc hTcy).elim
          · exact (hyc hyc').elim
        have ha_out : a ≠ v₀ ∧ T.rel v₀ a := (Finset.mem_filter.mp (hX ha)).2
        have hb_out : b ≠ v₀ ∧ T.rel v₀ b := (Finset.mem_filter.mp (hX hb)).2
        have hc_out : c ≠ v₀ ∧ T.rel v₀ c := (Finset.mem_filter.mp (hX hc)).2
        have hau : a ≠ u := fun h => by
          rw [h] at ha; exact Finset.disjoint_left.mp hdisj_oi (hX ha) hu_in
        have hbu : b ≠ u := fun h => by
          rw [h] at hb; exact Finset.disjoint_left.mp hdisj_oi (hX hb) hu_in
        have hcu : c ≠ u := fun h => by
          rw [h] at hc; exact Finset.disjoint_left.mp hdisj_oi (hX hc) hu_in
        have hall : ∀ x : V, x = v₀ ∨ x = a ∨ x = b ∨ x = c ∨ x = u := by
          intro x
          by_cases hx0 : x = v₀
          · exact Or.inl hx0
          · have hmem : x ∈ strictOut T.rel v₀ ∪ strictIn T.rel v₀ := by
              rw [hpart]; exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
            rw [← hX_eq_out, ← hX_eq3set, hu_eq] at hmem
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
            tauto
        exact card_five_c3_t1_exists hT hw v₀ a b c u hall ha_out.1.symm hb_out.1.symm
          hc_out.1.symm hu'.1.symm hba.symm hca.symm hau hcb.symm hbu hcu ha_out.2 hb_out.2 hc_out.2
          hu'.2 hTab hTbc hTca
  refine ⟨hex, ?_⟩
  obtain ⟨v₀, ⟨cert⟩⟩ := hex
  exact eulerFactT2Cert_to_univCFZ hT hw
    (fun x => by split_ifs <;> norm_num) (by simp) cert

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.all_realWeighted_card_le_five_T1_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms all_realWeighted_card_le_five_T1_univCFZ

/-- Literal-numeral case split on `Fin 6` (avoids `⟨k, _⟩` constructor wrappers in `simp`). -/
private lemma fin6_forall {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

/-- Adjacency predicate of the unique 6-vertex prime non-`T1_only` obstruction `obs6^op`
(`REM#3`). -/
def obs6opAdj : Fin 6 → Fin 6 → Bool
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 => true
  | 1, 1 | 1, 2 | 1, 5 => true
  | 2, 2 | 2, 3 | 2, 4 => true
  | 3, 1 | 3, 3 | 3, 4 => true
  | 4, 0 | 4, 1 | 4, 4 | 4, 5 => true
  | 5, 0 | 5, 2 | 5, 3 | 5, 5 => true
  | _, _ => false

/-- The 6-vertex prime tournament `obs6^op` as a `ReflRel (Fin 6)`. -/
def obs6opRel : ReflRel (Fin 6) where
  rel u v := obs6opAdj u v = true
  refl := fin6_forall rfl rfl rfl rfl rfl rfl

/-- `obs6opRel` is a tournament on `Fin 6`. -/
lemma obs6op_isTournament : IsTournament obs6opRel := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro huv; simp [obs6opRel, obs6opAdj] at huv ⊢)

open Classical in
/-- Helper: finite-set weighted Hall failure on a 6-vertex Boolean tournament implies
a violating subset of the explicit `strictOut` list. -/
private lemma fin6_t1_fail_extract {adj : Fin 6 → Fin 6 → Bool} {T : ReflRel (Fin 6)}
    (hrel : ∀ u v, T.rel u v ↔ adj u v = true) {w : Fin 6 → ℝ} (v : Fin 6)
    (hfail : ¬ (∀ X : Finset (Fin 6), X ⊆ strictOut T.rel v →
      ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k), w k)) :
    ∃ X : Finset (Fin 6),
      (∀ x ∈ X, x ≠ v ∧ adj v x = true) ∧
      (∑ k ∈ Finset.univ.filter (fun k => k ≠ v ∧ adj k v = true ∧ ∃ b ∈ X, adj b k = true),
        w k) < ∑ b ∈ X, w b := by
  push Not at hfail
  obtain ⟨X, hX, hlt⟩ := hfail
  refine ⟨X, fun x hx => ?_, ?_⟩
  · have h := (Finset.mem_filter.mp (hX hx)).2
    exact ⟨h.1, (hrel v x).mp h.2⟩
  · convert hlt using 2
    ext k
    simp only [Finset.mem_filter, strictIn, Finset.mem_univ, true_and, hrel]
    tauto

open Classical in
/-- Helper: a subset `X` of a `Finset (Fin 6)` with `∑ Y < ∑ X` must be nonempty. -/
private lemma fin6_viol_nonempty {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i)
    {X Y : Finset (Fin 6)} (hlt : ∑ k ∈ Y, w k < ∑ b ∈ X, w b) : X.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hYnn : 0 ≤ ∑ k ∈ Y, w k := Finset.sum_nonneg fun k _ => hw k
  rw [hemp, Finset.sum_empty] at hlt
  linarith

/-- Helper: show `X ⊆ S` on `Fin 6` from a Boolean adjacency membership bound. -/
private lemma fin6_subset_of_adj {adj : Fin 6 → Fin 6 → Bool} {v : Fin 6}
    {X S : Finset (Fin 6)} (hX : ∀ x ∈ X, x ≠ v ∧ adj v x = true)
    (hS : ∀ x : Fin 6, x ≠ v → adj v x = true → x ∈ S) : X ⊆ S :=
  fun x hx => hS x (hX x hx).1 (hX x hx).2

open Classical in
/-- Private helper: if all 6 vertices of `obs6opRel` fail single-vertex weighted Hall,
then `w` lies strictly inside the unimodular simplicial cone `U` with positive coordinates
`a, b, c, d, e, f > 0`. -/
private lemma obs6op_all_t1_fail_cone {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hfail : ∀ v : Fin 6, ¬ (∀ X : Finset (Fin 6), X ⊆ strictOut obs6opRel.rel v →
      ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn obs6opRel.rel v).filter
        (fun k => ∃ b ∈ X, obs6opRel.rel b k), w k)) :
    0 < w 4 - w 0 - w 5 ∧
    0 < w 0 + w 1 + w 5 - w 2 - w 3 ∧
    0 < w 2 + w 3 - w 4 ∧
    0 < w 5 - w 0 - w 3 ∧
    0 < w 3 + w 4 - w 0 - w 1 - w 5 ∧
    0 < w 0 + w 2 + w 3 - w 1 - w 4 := by
  have hcut := fun v => fin6_t1_fail_extract (adj := obs6opAdj) (fun _ _ => Iff.rfl) v (hfail v)
  have hsum_le : ∀ (X S : Finset (Fin 6)), X ⊆ S → ∑ b ∈ X, w b ≤ ∑ b ∈ S, w b :=
    fun X S h => Finset.sum_le_sum_of_subset_of_nonneg h fun b _ _ => hw b
  have hv0 : w 1 > w 5 ∨ w 2 + w 3 > w 4 := by
    obtain ⟨X, hX, hlt⟩ := hcut 0
    have hsub : X ⊆ ({1, 2, 3} : Finset (Fin 6)) :=
      fin6_subset_of_adj hX <| fin6_forall (fun h _ => (h rfl).elim)
        (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
        (fun _ h => by simp [obs6opAdj] at h) (fun _ h => by simp [obs6opAdj] at h)
    let Y := Finset.univ.filter (fun k : Fin 6 =>
      k ≠ 0 ∧ obs6opAdj k 0 = true ∧ ∃ b ∈ X, obs6opAdj b k = true)
    by_cases h1 : (1 : Fin 6) ∈ X
    · by_cases h23 : (2 : Fin 6) ∈ X ∨ (3 : Fin 6) ∈ X
      · have hYsub : ({4, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · rcases h23 with h2 | h3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle := hsum_le X {1, 2, 3} hsub
        have hYge := hsum_le {4, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        by_cases h15 : w 1 > w 5
        · exact Or.inl h15
        · exact Or.inr (by linarith)
      · push Not at h23
        have hXsub : X ⊆ ({1} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · rfl
          · exact (h23.1 hx).elim
          · exact (h23.2 hx).elim
        have h5Y : (5 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 1 := by simpa using hsum_le X {1} hXsub
        have hYge : w 5 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h5Y
        exact Or.inl (by linarith)
    · have hXsub : X ⊆ ({2, 3} : Finset (Fin 6)) := fun x hx => by
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl | rfl
        · exact (h1 hx).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      by_cases h23 : (2 : Fin 6) ∈ X ∨ (3 : Fin 6) ∈ X
      · have h4Y : (4 : Fin 6) ∈ Y := by
          rcases h23 with h2 | h3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        have hXle := hsum_le X {2, 3} hXsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hXle
        have hYge : w 4 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h4Y
        exact Or.inr (by linarith)
      · push Not at h23
        obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hXsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (h23.1 hx).elim
        · exact (h23.2 hx).elim
  have hv1 : w 2 > w 3 + w 4 ∨ w 5 > w 0 + w 3 ∨ w 2 + w 5 > w 0 + w 3 + w 4 := by
    obtain ⟨X, hX, hlt⟩ := hcut 1
    have hsub : X ⊆ ({2, 5} : Finset (Fin 6)) :=
      fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [obs6opAdj] at h)
        (fun h _ => (h rfl).elim) (fun _ _ => by simp)
        (fun _ h => by simp [obs6opAdj] at h) (fun _ h => by simp [obs6opAdj] at h)
        (fun _ _ => by simp)
    let Y := Finset.univ.filter (fun k : Fin 6 =>
      k ≠ 1 ∧ obs6opAdj k 1 = true ∧ ∃ b ∈ X, obs6opAdj b k = true)
    by_cases h2 : (2 : Fin 6) ∈ X <;> by_cases h5 : (5 : Fin 6) ∈ X
    · have hYsub : ({0, 3, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
      have hXle := hsum_le X {2, 5} hsub
      have hYge := hsum_le {0, 3, 4} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
      exact Or.inr (Or.inr (by linarith))
    · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · rfl
        · exact (h5 hx).elim
      have hYsub : ({3, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
      have hXle := hsum_le X {2} hXsub
      have hYge := hsum_le {3, 4} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
        Fin.reduceEq, not_false_eq_true] at hXle hYge
      exact Or.inl (by linarith)
    · have hXsub : X ⊆ ({5} : Finset (Fin 6)) := fun x hx => by
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · exact (h2 hx).elim
        · rfl
      have hYsub : ({0, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
      have hXle := hsum_le X {5} hXsub
      have hYge := hsum_le {0, 3} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
        Fin.reduceEq, not_false_eq_true] at hXle hYge
      exact Or.inr (Or.inl (by linarith))
    · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
      have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact (h2 hx).elim
      · exact (h5 hx).elim
  have hv2 : w 3 > w 1 ∨ w 3 + w 4 > w 0 + w 1 + w 5 := by
    obtain ⟨X, hX, hlt⟩ := hcut 2
    have hsub : X ⊆ ({3, 4} : Finset (Fin 6)) :=
      fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [obs6opAdj] at h)
        (fun _ h => by simp [obs6opAdj] at h) (fun h _ => (h rfl).elim)
        (fun _ _ => by simp) (fun _ _ => by simp) (fun _ h => by simp [obs6opAdj] at h)
    let Y := Finset.univ.filter (fun k : Fin 6 =>
      k ≠ 2 ∧ obs6opAdj k 2 = true ∧ ∃ b ∈ X, obs6opAdj b k = true)
    by_cases h4 : (4 : Fin 6) ∈ X
    · have hYsub : ({0, 1, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
      have hXle := hsum_le X {3, 4} hsub
      have hYge := hsum_le {0, 1, 5} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
      exact Or.inr (by linarith)
    · by_cases h3 : (3 : Fin 6) ∈ X
      · have hXsub : X ⊆ ({3} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · rfl
          · exact (h4 hx).elim
        have h1Y : (1 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 3 := by simpa using hsum_le X {3} hXsub
        have hYge : w 1 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h1Y
        exact Or.inl (by linarith)
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (h3 hx).elim
        · exact (h4 hx).elim
  have hv3 : w 1 > w 2 + w 5 ∨ w 4 > w 0 + w 5 ∨ w 1 + w 4 > w 0 + w 2 + w 5 := by
    obtain ⟨X, hX, hlt⟩ := hcut 3
    have hsub : X ⊆ ({1, 4} : Finset (Fin 6)) :=
      fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [obs6opAdj] at h)
        (fun _ _ => by simp) (fun _ h => by simp [obs6opAdj] at h)
        (fun h _ => (h rfl).elim) (fun _ _ => by simp) (fun _ h => by simp [obs6opAdj] at h)
    let Y := Finset.univ.filter (fun k : Fin 6 =>
      k ≠ 3 ∧ obs6opAdj k 3 = true ∧ ∃ b ∈ X, obs6opAdj b k = true)
    by_cases h1 : (1 : Fin 6) ∈ X <;> by_cases h4 : (4 : Fin 6) ∈ X
    · have hYsub : ({0, 2, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
      have hXle := hsum_le X {1, 4} hsub
      have hYge := hsum_le {0, 2, 5} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
      exact Or.inr (Or.inr (by linarith))
    · have hXsub : X ⊆ ({1} : Finset (Fin 6)) := fun x hx => by
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · rfl
        · exact (h4 hx).elim
      have hYsub : ({2, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
      have hXle := hsum_le X {1} hXsub
      have hYge := hsum_le {2, 5} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
        Fin.reduceEq, not_false_eq_true] at hXle hYge
      exact Or.inl (by linarith)
    · have hXsub : X ⊆ ({4} : Finset (Fin 6)) := fun x hx => by
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · exact (h1 hx).elim
        · rfl
      have hYsub : ({0, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
      have hXle := hsum_le X {4} hXsub
      have hYge := hsum_le {0, 5} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
        Fin.reduceEq, not_false_eq_true] at hXle hYge
      exact Or.inr (Or.inl (by linarith))
    · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
      have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact (h1 hx).elim
      · exact (h4 hx).elim
  have hv4 : w 1 > w 2 ∨ w 0 + w 1 + w 5 > w 2 + w 3 := by
    obtain ⟨X, hX, hlt⟩ := hcut 4
    have hsub : X ⊆ ({0, 1, 5} : Finset (Fin 6)) :=
      fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp) (fun _ _ => by simp)
        (fun _ h => by simp [obs6opAdj] at h) (fun _ h => by simp [obs6opAdj] at h)
        (fun h _ => (h rfl).elim) (fun _ _ => by simp)
    let Y := Finset.univ.filter (fun k : Fin 6 =>
      k ≠ 4 ∧ obs6opAdj k 4 = true ∧ ∃ b ∈ X, obs6opAdj b k = true)
    by_cases h05 : (0 : Fin 6) ∈ X ∨ (5 : Fin 6) ∈ X
    · have hYsub : ({2, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases h05 with h0m | h5m
        · rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0m, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0m, rfl⟩
        · rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5m, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5m, rfl⟩
      have hXle := hsum_le X {0, 1, 5} hsub
      have hYge := hsum_le {2, 3} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
      exact Or.inr (by linarith)
    · push Not at h05
      by_cases h1 : (1 : Fin 6) ∈ X
      · have hXsub : X ⊆ ({1} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · exact (h05.1 hx).elim
          · rfl
          · exact (h05.2 hx).elim
        have h2Y : (2 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 1 := by simpa using hsum_le X {1} hXsub
        have hYge : w 2 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h2Y
        exact Or.inl (by linarith)
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact (h05.1 hx).elim
        · exact (h1 hx).elim
        · exact (h05.2 hx).elim
  have hv5 : w 0 > w 1 ∨ w 2 > w 4 ∨ w 0 + w 2 + w 3 > w 1 + w 4 := by
    obtain ⟨X, hX, hlt⟩ := hcut 5
    have hsub : X ⊆ ({0, 2, 3} : Finset (Fin 6)) :=
      fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp)
        (fun _ h => by simp [obs6opAdj] at h) (fun _ _ => by simp)
        (fun _ _ => by simp) (fun _ h => by simp [obs6opAdj] at h)
        (fun h _ => (h rfl).elim)
    let Y := Finset.univ.filter (fun k : Fin 6 =>
      k ≠ 5 ∧ obs6opAdj k 5 = true ∧ ∃ b ∈ X, obs6opAdj b k = true)
    by_cases h3 : (3 : Fin 6) ∈ X
    · have hYsub : ({1, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
      have hXle := hsum_le X {0, 2, 3} hsub
      have hYge := hsum_le {1, 4} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
      exact Or.inr (Or.inr (by linarith))
    · by_cases h0 : (0 : Fin 6) ∈ X <;> by_cases h2 : (2 : Fin 6) ∈ X
      · have hYsub : ({1, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle := hsum_le X {0, 2, 3} hsub
        have hYge := hsum_le {1, 4} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (Or.inr (by linarith))
      · have hXsub : X ⊆ ({0} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · rfl
          · exact (h2 hx).elim
          · exact (h3 hx).elim
        have h1Y : (1 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 0 := by simpa using hsum_le X {0} hXsub
        have hYge : w 1 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h1Y
        exact Or.inl (by linarith)
      · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · exact (h0 hx).elim
          · rfl
          · exact (h3 hx).elim
        have h4Y : (4 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
        have hYge : w 4 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h4Y
        exact Or.inr (Or.inl (by linarith))
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl
        · exact (h0 hx).elim
        · exact (h2 hx).elim
        · exact (h3 hx).elim
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
  have hw3 := hw 3; have hw4 := hw 4; have hw5 := hw 5
  have hnot_1_gt_25 : ¬ (w 1 > w 2 + w 5) := by
    intro h125
    rcases hv1 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 <;> rcases hv5 with h5 | h5 | h5 <;>
      linarith
  have ha : 0 < w 4 - w 0 - w 5 := by
    rcases hv3 with h3 | h3 | h3
    · exact (hnot_1_gt_25 h3).elim
    · linarith
    · by_cases h12 : w 1 ≤ w 2
      · linarith
      · rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 | h1 <;>
          rcases hv2 with h2 | h2 <;> rcases hv5 with h5 | h5 | h5 <;> linarith
  have he : 0 < w 3 + w 4 - w 0 - w 1 - w 5 := by
    rcases hv2 with h2 | h2 <;> linarith
  have hb : 0 < w 0 + w 1 + w 5 - w 2 - w 3 := by
    rcases hv4 with h4 | h4
    · rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 | h1 <;>
        rcases hv5 with h5 | h5 | h5 <;> linarith
    · linarith
  have h42 : w 2 < w 4 := by linarith
  have hd : 0 < w 5 - w 0 - w 3 := by
    rcases hv1 with h1 | h1 | h1 <;> linarith
  have hc : 0 < w 2 + w 3 - w 4 := by
    rcases hv0 with h0 | h0
    · rcases hv5 with h5 | h5 | h5 <;> linarith
    · linarith
  have hf : 0 < w 0 + w 2 + w 3 - w 1 - w 4 := by
    rcases hv5 with h5 | h5 | h5 <;> linarith
  exact ⟨ha, hb, hc, hd, he, hf⟩

/-- Raw distribution `p` for Branch A of `obs6^op`. -/
private def obs6opBrAP (r3 : ℝ) (i : Fin 6) : ℝ :=
  if i = 3 then 1 + r3 else if i = 5 then 0 else 1

/-- Circulation `h` for Branch A of `obs6^op`. -/
private def obs6opBrAH (u v : Fin 6) : ℝ :=
  if u = 0 then (if v = 3 then 1 else 0)
  else if u = 1 then (if v = 2 then 1 else 0)
  else if u = 2 then (if v = 4 then 1 else 0)
  else if u = 3 then (if v = 1 then 1 else 0)
  else if u = 4 then (if v = 0 then 1 else 0)
  else 0

/-- Local 3-cycle flow `f1` for Branch A of `obs6^op`. -/
private def obs6opBrAF1 (w : Fin 6 → ℝ) (r3 : ℝ) (i k b : Fin 6) : ℝ :=
  if i = 0 then (if k = 5 then (if b = 1 then w 1 else 0) else 0)
  else if i = 3 then
    if k = 0 then (if b = 4 then (1 + r3) * w 0 else 0)
    else if k = 5 then (if b = 4 then r3 * w 5 else 0)
    else if k = 2 then (if b = 1 then (1 + r3) * w 1 else 0)
    else 0
  else 0

/-- Raw distribution `p` for Branch B of `obs6^op`. -/
private def obs6opBrBP (u eps r1 r3 r5 : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then 1
  else if i = 1 then u + 2 - eps + r1
  else if i = 3 then u + 1 - eps + r3
  else if i = 5 then u + 1 - eps + r5
  else u + 1

/-- Circulation `h` for Branch B of `obs6^op` (super-concentrated at `0`). -/
private def obs6opBrBH (u eps : ℝ) (a b : Fin 6) : ℝ :=
  if a = 0 then (if b = 1 then 1 else if b = 3 then 1 else 0)
  else if a = 1 then (if b = 2 then u + 1 else if b = 5 then 1 - eps else 0)
  else if a = 2 then (if b = 4 then u + 1 else 0)
  else if a = 3 then (if b = 1 then u + 1 - eps else 0)
  else if a = 4 then (if b = 0 then 1 else if b = 5 then u else 0)
  else (if b = 0 then 1 else if b = 3 then u - eps else 0)

/-- Local 3-cycle flow `f1` for Branch B of `obs6^op`. -/
private def obs6opBrBF1 (w : Fin 6 → ℝ) (u eps r1 r3 r5 : ℝ) (i k b : Fin 6) : ℝ :=
  if i = 1 then
    if k = 0 then (if b = 5 then w 5 * r1 else 0)
    else if k = 3 then (if b = 2 then w 3 * r1 else 0)
    else if k = 4 then (if b = 2 then w 4 * (1 - eps + r1) else 0)
    else 0
  else if i = 3 then
    if k = 0 then (if b = 4 then w 0 * (u + 1 - eps + r3) else 0)
    else if k = 5 then (if b = 4 then w 5 * r3 else 0)
    else if k = 2 then (if b = 1 then w 1 * (1 + r3) else 0)
    else 0
  else if i = 5 then
    if k = 1 then (if b = 0 then w 0 * (u + r5) else 0)
    else if k = 4 then
      (if b = 2 then w 2 * (1 - eps + r5) else if b = 3 then w 3 * r5 else 0)
    else 0
  else 0

open Classical in
/-- Precomputed expansion of `∑ a, if a ≠ k ∧ obs6opRel.rel a k then f a else 0`. -/
private lemma obs6op_sum_in_f (f : Fin 6 → ℝ) : ∀ k : Fin 6,
    (∑ a : Fin 6, if a ≠ k ∧ obs6opRel.rel a k then f a else 0) =
      if k = 0 then f 4 + f 5
      else if k = 1 then f 0 + f 3 + f 4
      else if k = 2 then f 0 + f 1 + f 5
      else if k = 3 then f 0 + f 2 + f 5
      else if k = 4 then f 2 + f 3
      else f 1 + f 4 := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.sum_univ_six, obs6opRel, obs6opAdj, Fin.reduceEq, ne_eq,
      not_false_eq_true, not_true_eq_false, true_and, false_and, Bool.false_eq_true, ↓reduceIte,
      zero_add, add_zero]

open Classical in
/-- Precomputed expansion of `∑ i, if ¬ obs6opRel.rel i b then f i else 0`. -/
private lemma obs6op_sum_not_rel_f (f : Fin 6 → ℝ) : ∀ b : Fin 6,
    (∑ i : Fin 6, if ¬ obs6opRel.rel i b then f i else 0) =
      if b = 0 then f 1 + f 2 + f 3
      else if b = 1 then f 2 + f 5
      else if b = 2 then f 3 + f 4
      else if b = 3 then f 1 + f 4
      else if b = 4 then f 0 + f 1 + f 5
      else f 0 + f 2 + f 3 := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.sum_univ_six, obs6opRel, obs6opAdj, Fin.reduceEq,
      not_false_eq_true, not_true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]

/-- Precomputed `b`-sum of Branch A's `obs6opBrAF1`. -/
private lemma obs6opBrAF1_sum_b (w : Fin 6 → ℝ) (r3 : ℝ) : ∀ i k : Fin 6,
    (∑ b : Fin 6, obs6opBrAF1 w r3 i k b) =
      if i = 0 then (if k = 5 then w 1 else 0)
      else if i = 3 then
        if k = 0 then (1 + r3) * w 0
        else if k = 5 then r3 * w 5
        else if k = 2 then (1 + r3) * w 1
        else 0
      else 0 := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.sum_univ_six, obs6opBrAF1, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]

/-- Precomputed `k`-sum of Branch A's `obs6opBrAF1`. -/
private lemma obs6opBrAF1_sum_k (w : Fin 6 → ℝ) (r3 : ℝ) : ∀ a b : Fin 6,
    (∑ k : Fin 6, obs6opBrAF1 w r3 a k b) =
      if a = 0 then (if b = 1 then w 1 else 0)
      else if a = 3 then
        if b = 4 then (1 + r3) * w 0 + r3 * w 5
        else if b = 1 then (1 + r3) * w 1
        else 0
      else 0 := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.sum_univ_six, obs6opBrAF1, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]

/-- Precomputed `b`-sum of Branch B's `obs6opBrBF1`. -/
private lemma obs6opBrBF1_sum_b (w : Fin 6 → ℝ) (u eps r1 r3 r5 : ℝ) : ∀ i k : Fin 6,
    (∑ b : Fin 6, obs6opBrBF1 w u eps r1 r3 r5 i k b) =
      if i = 1 then
        if k = 0 then w 5 * r1
        else if k = 3 then w 3 * r1
        else if k = 4 then w 4 * (1 - eps + r1)
        else 0
      else if i = 3 then
        if k = 0 then w 0 * (u + 1 - eps + r3)
        else if k = 5 then w 5 * r3
        else if k = 2 then w 1 * (1 + r3)
        else 0
      else if i = 5 then
        if k = 1 then w 0 * (u + r5)
        else if k = 4 then w 2 * (1 - eps + r5) + w 3 * r5
        else 0
      else 0 := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.sum_univ_six, obs6opBrBF1, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]

/-- Precomputed `k`-sum of Branch B's `obs6opBrBF1`. -/
private lemma obs6opBrBF1_sum_k (w : Fin 6 → ℝ) (u eps r1 r3 r5 : ℝ) : ∀ a b : Fin 6,
    (∑ k : Fin 6, obs6opBrBF1 w u eps r1 r3 r5 a k b) =
      if a = 1 then
        if b = 5 then w 5 * r1
        else if b = 2 then w 3 * r1 + w 4 * (1 - eps + r1)
        else 0
      else if a = 3 then
        if b = 4 then w 0 * (u + 1 - eps + r3) + w 5 * r3
        else if b = 1 then w 1 * (1 + r3)
        else 0
      else if a = 5 then
        if b = 0 then w 0 * (u + r5)
        else if b = 2 then w 2 * (1 - eps + r5)
        else if b = 3 then w 3 * r5
        else 0
      else 0 := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.sum_univ_six, obs6opBrBF1, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]

open Classical in
/-- Pure-variable builder for the Branch A `EulerFactT2Cert` on `obs6^op`. -/
private noncomputable def obs6op_branchA_build {w : Fin 6 → ℝ} {r3 : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hr3 : 0 ≤ r3) (h15 : w 1 ≤ w 5)
    (hr3_eq : r3 * (w 4 - w 0 - w 5) = w 0) (h32 : (1 + r3) * w 1 ≤ r3 * w 2) :
    EulerFactT2Cert obs6opRel w (obs6opBrAP r3) where
  h := obs6opBrAH
  f1 := obs6opBrAF1 w r3
  h_nonneg := fun u v => by dsimp only [obs6opBrAH]; split_ifs <;> norm_num
  h_supp := fun u v hne => by
    dsimp only [obs6opBrAH] at hne
    split_ifs at hne with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    all_goals first
      | exact (hne rfl).elim
      | (subst_vars; exact ⟨by simp only [ne_eq, Fin.reduceEq, not_false_eq_true], rfl⟩)
  h_euler := by
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [Fin.sum_univ_six, obs6opBrAH, Fin.reduceEq, ↓reduceIte]; try norm_num)
  f1_nonneg := fun i k b' => by
    dsimp only [obs6opBrAF1]
    split_ifs
    · exact hw 1
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg (by linarith) (hw 0)
    · exact le_rfl
    · exact mul_nonneg hr3 (hw 5)
    · exact le_rfl
    · exact mul_nonneg (by linarith) (hw 1)
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  f1_supp := fun i k b' hne => by
    dsimp only [obs6opBrAF1] at hne
    split_ifs at hne
    all_goals first
      | exact (hne rfl).elim
      | (subst_vars; exact ⟨by simp only [obs6opRel, obs6opAdj, Bool.false_eq_true,
          not_false_eq_true], by simp only [ne_eq, Fin.reduceEq, not_false_eq_true], rfl, rfl⟩)
  supply_le := by
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hw3 := hw 3; have hw4 := hw 4; have hw5 := hw 5
    intro i k hnik
    rw [obs6opBrAF1_sum_b, obs6op_sum_in_f (fun a => obs6opBrAH i a * w k) k]
    revert hnik; revert k; revert i
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro hnik
    all_goals first
      | exact (hnik rfl).elim
      | (simp only [obs6opBrAH, obs6opBrAP, Fin.reduceEq, ↓reduceIte]; linarith)
  demand_ge := by
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hw3 := hw 3; have hw4 := hw 4; have hw5 := hw 5
    intro a b hab hnba
    rw [obs6opBrAF1_sum_k, obs6op_sum_not_rel_f (fun i => obs6opBrAH i a * w b) b]
    revert hnba; revert hab; revert b; revert a
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro hab hnba
    all_goals first
      | exact (hab rfl).elim
      | exact (hnba rfl).elim
      | (simp only [obs6opBrAH, obs6opBrAP, Fin.reduceEq, ↓reduceIte]; linarith)

open Classical in
/-- Pure-variable builder for the super-concentrated Branch B `EulerFactT2Cert` on `obs6^op`. -/
private noncomputable def obs6op_branchB_build {w : Fin 6 → ℝ} {u eps r1 r3 r5 : ℝ}
    (hw : ∀ i, 0 ≤ w i) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (hu_ge : eps ≤ u)
    (hr1 : 0 ≤ r1) (hr3 : 0 ≤ r3) (hr5 : 0 ≤ r5)
    (hv1_sup0 : w 5 * r1 ≤ w 0 * (u + 1 + r1))
    (hv1_dem2 : w 2 * (1 + r1) ≤ w 3 * r1 + w 4 * (1 - eps + r1))
    (hv3_sup2 : w 1 * (1 + r3) ≤ w 2 * r3)
    (hr3_eq : r3 * (w 4 - w 0 - w 5) = w 0 * (u + 1 - eps))
    (hr5_eq : r5 * (w 1 - w 0) = u * w 0)
    (hv5_sup4 : w 2 * (1 - eps + r5) + w 3 * r5 = w 4 * (1 + r5)) :
    EulerFactT2Cert obs6opRel w (obs6opBrBP u eps r1 r3 r5) where
  h := obs6opBrBH u eps
  f1 := obs6opBrBF1 w u eps r1 r3 r5
  h_nonneg := fun a b => by dsimp only [obs6opBrBH]; split_ifs <;> linarith
  h_supp := fun a b hne => by
    dsimp only [obs6opBrBH] at hne
    split_ifs at hne with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    all_goals first
      | exact (hne rfl).elim
      | (subst_vars; exact ⟨by simp only [ne_eq, Fin.reduceEq, not_false_eq_true], rfl⟩)
      | (have ha5 : a = 5 := by
            revert h0 h3 h6 h8 h10; revert a
            refine fin6_forall (fun h _ _ _ _ => (h rfl).elim) (fun _ h _ _ _ => (h rfl).elim)
              (fun _ _ h _ _ => (h rfl).elim) (fun _ _ _ h _ => (h rfl).elim)
              (fun _ _ _ _ h => (h rfl).elim) (fun _ _ _ _ _ => rfl)
         subst ha5; subst_vars
         exact ⟨by simp only [ne_eq, Fin.reduceEq, not_false_eq_true], rfl⟩)
  h_euler := by
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [Fin.sum_univ_six, obs6opBrBH, Fin.reduceEq, ↓reduceIte]; ring)
  f1_nonneg := fun i k b' => by
    dsimp only [obs6opBrBF1]
    split_ifs
    all_goals first
      | exact le_rfl
      | exact mul_nonneg (hw _) hr1
      | exact mul_nonneg (hw _) hr3
      | exact mul_nonneg (hw _) hr5
      | exact mul_nonneg (hw _) (by linarith)
  f1_supp := fun i k b' hne => by
    dsimp only [obs6opBrBF1] at hne
    split_ifs at hne
    all_goals first
      | exact (hne rfl).elim
      | (subst_vars; exact ⟨by simp only [obs6opRel, obs6opAdj, Bool.false_eq_true,
          not_false_eq_true], by simp only [ne_eq, Fin.reduceEq, not_false_eq_true], rfl, rfl⟩)
  supply_le := by
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hw3 := hw 3; have hw4 := hw 4; have hw5 := hw 5
    intro i k hnik
    rw [obs6opBrBF1_sum_b, obs6op_sum_in_f (fun a => obs6opBrBH u eps i a * w k) k]
    revert hnik; revert k; revert i
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro hnik
    all_goals first
      | exact (hnik rfl).elim
      | (simp only [obs6opBrBH, obs6opBrBP, Fin.reduceEq, ↓reduceIte]; linarith)
  demand_ge := by
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hw3 := hw 3; have hw4 := hw 4; have hw5 := hw 5
    intro a b hab hnba
    rw [obs6opBrBF1_sum_k, obs6op_sum_not_rel_f (fun i => obs6opBrBH u eps i a * w b) b]
    revert hnba; revert hab; revert b; revert a
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro hab hnba
    all_goals first
      | exact (hab rfl).elim
      | exact (hnba rfl).elim
      | (simp only [obs6opBrBH, obs6opBrBP, Fin.reduceEq, ↓reduceIte]; linarith)

/-- Algebraic helper proving the polynomial inequality `P4 ≥ 0` needed for `hv1_sup0`
in Branch B of `obs6^op`. -/
private lemma obs6op_branchB_p4_nonneg {w : Fin 6 → ℝ}
    {a b c d e f g D342 D21 D10 D50 D42 S3_num C3_num : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 ≤ g)
    (hw0 : w 0 = a + b + f) (hw2 : w 2 = 3 * a + 2 * b + c + d + 2 * f)
    (hc_eq : c = a + b + 2 * f + g)
    (hD342 : D342 = a + 3 * b + 2 * e + 2 * f + g)
    (hD21 : D21 = 2 * a + b + d + 2 * f)
    (hD10 : D10 = a + b + f + g)
    (hD50 : D50 = a + 2 * b + d + e + 2 * f + g)
    (hD42 : D42 = w 4 - w 2) (hD42_pos : 0 < D42)
    (hS3_ge_wg : w 2 * g ≤ S3_num) (hC3_le : C3_num ≤ a * g * (a + g))
    (hC3_le_denom : C3_num ≤ D21 * S3_num) (hC3_pos : 0 < C3_num) :
    0 ≤ C3_num * (w 2 * D10 * D342 - w 4 * D50 * c) +
      D21 * S3_num * (D42 * D10 * D342 + D42 * D50 * c + w 0 * c * D342) := by
  have hw0_pos : 0 < w 0 := by linarith
  have hw2_pos : 0 < w 2 := by linarith
  have hD342_pos : 0 < D342 := by linarith
  have hD21_pos : 0 < D21 := by linarith
  have hD10_pos : 0 < D10 := by linarith
  have hD50_pos : 0 < D50 := by linarith
  have hS3_pos : 0 < S3_num := by
    have : 0 ≤ w 2 * g := mul_nonneg (le_of_lt hw2_pos) hg
    have : 0 < D21 * S3_num := lt_of_lt_of_le hC3_pos hC3_le_denom
    exact pos_of_mul_pos_right this (le_of_lt hD21_pos)
  have hK1_id : w 2 * D10 * D342 - w 4 * D50 * c =
      -D42 * D50 * c - w 2 * (D50 * c - D10 * D342) := by rw [hD42]; ring
  have hdiff5 : D50 * c - D10 * D342 = (d + f) * c - (b + e) * (a + b + g) := by
    rw [hD50, hD10, hD342, hc_eq]; ring
  have hdiff5_le : D50 * c - D10 * D342 ≤ (d + f) * c := by
    have hnn : 0 ≤ (b + e) * (a + b + g) := by positivity
    linarith
  have hbound : C3_num * (w 2 * (D50 * c - D10 * D342)) ≤
      D21 * S3_num * (w 0 * c * D342) := by
    have h1 : C3_num * (w 2 * (D50 * c - D10 * D342)) ≤
        C3_num * (w 2 * ((d + f) * c)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdiff5_le (le_of_lt hw2_pos)) (le_of_lt hC3_pos)
    have h2 : C3_num * (w 2 * ((d + f) * c)) ≤
        (a * g * (a + g)) * (w 2 * ((d + f) * c)) :=
      mul_le_mul_of_nonneg_right hC3_le (by positivity)
    have h3 : (a * g * (a + g)) * (w 2 * ((d + f) * c)) =
        (a * (a + g) * (d + f)) * (w 2 * g) * c := by ring
    have hprod_le : a * (a + g) * (d + f) ≤ w 0 * D342 * D21 := by
      have h12 : a * (a + g) ≤ w 0 * D342 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (le_of_lt hw0_pos)
      exact mul_le_mul h12 (by linarith) (by positivity) (by positivity)
    have h4 : (a * (a + g) * (d + f)) * (w 2 * g) * c ≤
        (w 0 * D342 * D21) * S3_num * c :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hprod_le hS3_ge_wg (by positivity) (by positivity)) (le_of_lt hc)
    have h5 : (w 0 * D342 * D21) * S3_num * c = D21 * S3_num * (w 0 * c * D342) := by ring
    linarith
  have htermA : 0 ≤ (D21 * S3_num - C3_num) * (D42 * D50 * c) :=
    mul_nonneg (by linarith) (by positivity)
  have htermB : 0 ≤ D21 * S3_num * (D42 * D10 * D342) := by positivity
  have hsum_id : C3_num * (w 2 * D10 * D342 - w 4 * D50 * c) +
      D21 * S3_num * (D42 * D10 * D342 + D42 * D50 * c + w 0 * c * D342) =
      (D21 * S3_num - C3_num) * (D42 * D50 * c) +
      D21 * S3_num * (D42 * D10 * D342) +
      (D21 * S3_num * (w 0 * c * D342) - C3_num * (w 2 * (D50 * c - D10 * D342))) := by
    rw [hK1_id]; ring
  rw [hsum_id]; linarith

open Classical in
/-- Helper building the super-concentrated Branch B `EulerFactT2Cert` on `obs6^op` when
`2 * w 0 ≤ w 1` and `(w 0 .. w 5)` lies in the open cone `U`. -/
private lemma obs6op_branchB_cert {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 < w 4 - w 0 - w 5) (hb : 0 < w 0 + w 1 + w 5 - w 2 - w 3)
    (hc : 0 < w 2 + w 3 - w 4) (hd : 0 < w 5 - w 0 - w 3)
    (he : 0 < w 3 + w 4 - w 0 - w 1 - w 5) (hf : 0 < w 0 + w 2 + w 3 - w 1 - w 4)
    (hbrB : 2 * w 0 ≤ w 1) :
    ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      ∃ cert : EulerFactT2Cert obs6opRel w p,
        0 < p 0 ∧ ∑ a : Fin 6, cert.h 0 a = 2 * p 0 := by
  let a : ℝ := w 4 - w 0 - w 5
  let b : ℝ := w 0 + w 1 + w 5 - w 2 - w 3
  let c : ℝ := w 2 + w 3 - w 4
  let d : ℝ := w 5 - w 0 - w 3
  let e : ℝ := w 3 + w 4 - w 0 - w 1 - w 5
  let f : ℝ := w 0 + w 2 + w 3 - w 1 - w 4
  have hw0_eq : w 0 = a + b + f := by dsimp only [a, b, f]; ring
  have hw1_eq : w 1 = a + b + c := by dsimp only [a, b, c]; ring
  have hw2_eq : w 2 = 3 * a + 2 * b + c + d + 2 * f := by dsimp only [a, b, c, d, f]; ring
  have hw3_eq : w 3 = b + c + e := by dsimp only [b, c, e]; ring
  have hw4_eq : w 4 = 3 * a + 3 * b + c + d + e + 2 * f := by dsimp only [a, b, c, d, e, f]; ring
  have hw5_eq : w 5 = a + 2 * b + c + d + e + f := by dsimp only [a, b, c, d, e, f]; ring
  have hw0_pos : 0 < w 0 := by linarith
  have hw2_pos : 0 < w 2 := by linarith
  have ha_pos : 0 < a := ha
  have hc_pos : 0 < c := hc
  let g : ℝ := w 1 - 2 * w 0
  have hg_nn : 0 ≤ g := by dsimp only [g]; linarith
  have hc_eq : c = a + b + 2 * f + g := by dsimp only [g]; linarith
  let D342 : ℝ := w 3 + w 4 - w 2
  let D21 : ℝ := w 2 - w 1
  let D10 : ℝ := w 1 - w 0
  let D50 : ℝ := w 5 - w 0
  let D42 : ℝ := w 4 - w 2
  have hD342_eq : D342 = a + 3 * b + 2 * e + 2 * f + g := by
    dsimp only [D342]; rw [hw2_eq, hw3_eq, hw4_eq, hc_eq]; ring
  have hD21_eq : D21 = 2 * a + b + d + 2 * f := by
    dsimp only [D21]; rw [hw1_eq, hw2_eq]; ring
  have hD10_eq : D10 = a + b + f + g := by
    dsimp only [D10]; rw [hw0_eq, hw1_eq, hc_eq]; ring
  have hD50_eq : D50 = a + 2 * b + d + e + 2 * f + g := by
    dsimp only [D50]; rw [hw0_eq, hw5_eq, hc_eq]; ring
  have hD42_eq : D42 = b + e := by
    dsimp only [D42]; rw [hw2_eq, hw4_eq]; ring
  have hD342_pos : 0 < D342 := by linarith
  have hD21_pos : 0 < D21 := by linarith
  have hD10_pos : 0 < D10 := by linarith
  have hD50_pos : 0 < D50 := by linarith
  have hD42_pos : 0 < D42 := by linarith
  let S3_num : ℝ := w 2 * D10 - w 0 * c
  let C3_num : ℝ := w 1 * a * c - w 0 * D21 * c - D42 * D10 * D21
  have hS3_id : S3_num - w 2 * g =
      3 * a ^ 2 + 5 * a * b + a * d + 5 * a * f + 2 * b ^ 2 + b * d + 4 * b * f +
      d * f + 2 * f ^ 2 := by
    dsimp only [S3_num]; rw [hw0_eq, hw2_eq, hD10_eq, hc_eq]; ring
  have hS3_ge_wg : w 2 * g ≤ S3_num := by
    have hpos : 0 < S3_num - w 2 * g := by rw [hS3_id]; positivity
    linarith
  have hS3_pos : 0 < S3_num := by
    have hpos : 0 < S3_num - w 2 * g := by rw [hS3_id]; positivity
    have hwg : 0 ≤ w 2 * g := mul_nonneg (le_of_lt hw2_pos) hg_nn
    linarith
  have hC3_le : C3_num ≤ a * g * (a + g) := by
    have h1 : w 1 * a - w 0 * D21 = a * g - w 0 * (b + d + 2 * f) := by
      rw [hw0_eq, hw1_eq, hD21_eq, hc_eq]; ring
    have h2 : a * g * (a + g) - C3_num =
        (w 0 * (b + d + 2 * f) * c - a * g * (b + 2 * f)) + D42 * D10 * D21 := by
      dsimp only [C3_num]
      have : w 1 * a * c - w 0 * D21 * c = (w 1 * a - w 0 * D21) * c := by ring
      rw [this, h1, hc_eq]; ring
    have hterm1 : a * g * (b + 2 * f) ≤ w 0 * (b + d + 2 * f) * c := by
      have hle1 : a * (b + 2 * f) ≤ w 0 * (b + d + 2 * f) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (le_of_lt hw0_pos)
      have hle2 : g ≤ c := by linarith
      have hnn2 : 0 ≤ w 0 * (b + d + 2 * f) := by positivity
      calc a * g * (b + 2 * f) = a * (b + 2 * f) * g := by ring
        _ ≤ w 0 * (b + d + 2 * f) * g := mul_le_mul_of_nonneg_right hle1 hg_nn
        _ ≤ w 0 * (b + d + 2 * f) * c := mul_le_mul_of_nonneg_left hle2 hnn2
    have hterm2 : 0 ≤ D42 * D10 * D21 := by positivity
    linarith
  have hC3_le_denom : C3_num ≤ D21 * S3_num := by
    have ha_le : a ≤ D21 := by linarith
    have hag_le : a + g ≤ w 2 := by rw [hw2_eq, hc_eq]; linarith
    have hstep : a * g * (a + g) ≤ D21 * S3_num := by
      calc a * g * (a + g) = a * ((a + g) * g) := by ring
        _ ≤ D21 * ((a + g) * g) := mul_le_mul_of_nonneg_right ha_le (by positivity)
        _ ≤ D21 * (w 2 * g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hag_le hg_nn) (le_of_lt hD21_pos)
        _ ≤ D21 * S3_num := mul_le_mul_of_nonneg_left hS3_ge_wg (le_of_lt hD21_pos)
    exact le_trans hC3_le hstep
  let eps : ℝ := max 0 (C3_num / (D21 * S3_num))
  have heps_nn : 0 ≤ eps := le_max_left _ _
  have heps_le1 : eps ≤ 1 :=
    max_le (by norm_num) ((div_le_one (mul_pos hD21_pos hS3_pos)).mpr hC3_le_denom)
  have hC3_le_eps : C3_num ≤ eps * (D21 * S3_num) :=
    (div_le_iff₀ (mul_pos hD21_pos hS3_pos)).mp (le_max_right _ _)
  let u : ℝ := ((w 4 - (1 - eps) * w 2) * D10) / (w 0 * c)
  have hu_mul : u * (w 0 * c) = (w 4 - (1 - eps) * w 2) * D10 :=
    div_mul_cancel₀ _ (ne_of_gt (mul_pos hw0_pos hc_pos))
  have heps_le_u : eps ≤ u := by
    have hdiff : (u - eps) * (w 0 * c) = D42 * D10 + eps * S3_num := by
      calc (u - eps) * (w 0 * c) = u * (w 0 * c) - eps * (w 0 * c) := by ring
        _ = (w 4 - (1 - eps) * w 2) * D10 - eps * (w 0 * c) := by rw [hu_mul]
        _ = D42 * D10 + eps * S3_num := by dsimp only [D42, S3_num]; ring
    have hnn : 0 ≤ (u - eps) * (w 0 * c) := by rw [hdiff]; positivity
    have hge := nonneg_of_mul_nonneg_left hnn (mul_pos hw0_pos hc_pos)
    linarith
  have hu_nn : 0 ≤ u := le_trans heps_nn heps_le_u
  let r1 : ℝ := max 0 ((w 2 - (1 - eps) * w 4) / D342)
  let r3 : ℝ := (u + 1 - eps) * w 0 / a
  let r5 : ℝ := u * w 0 / D10
  have hr1_nn : 0 ≤ r1 := le_max_left _ _
  have hr3_nn : 0 ≤ r3 := div_nonneg (mul_nonneg (by linarith) (le_of_lt hw0_pos)) (le_of_lt ha_pos)
  have hr5_nn : 0 ≤ r5 := div_nonneg (mul_nonneg hu_nn (le_of_lt hw0_pos)) (le_of_lt hD10_pos)
  have hr3_mul : r3 * a = (u + 1 - eps) * w 0 := div_mul_cancel₀ _ (ne_of_gt ha_pos)
  have hr5_mul : r5 * D10 = u * w 0 := div_mul_cancel₀ _ (ne_of_gt hD10_pos)
  have hv1_sup0 : w 5 * r1 ≤ w 0 * (u + 1 + r1) := by
    by_cases ht1_pos : w 2 - (1 - eps) * w 4 ≤ 0
    · have hr1_0 : r1 = 0 := max_eq_left
        (div_nonpos_of_nonpos_of_nonneg ht1_pos (le_of_lt hD342_pos))
      rw [hr1_0, mul_zero, add_zero]
      exact mul_nonneg (le_of_lt hw0_pos) (by linarith)
    · push Not at ht1_pos
      have hr1_eq : r1 = (w 2 - (1 - eps) * w 4) / D342 :=
        max_eq_right (le_of_lt (div_pos ht1_pos hD342_pos))
      let K1 : ℝ := w 2 * D10 * D342 - w 4 * D50 * c
      let K0 : ℝ := D42 * D10 * D342 + D42 * D50 * c + w 0 * c * D342
      have hK0_pos : 0 < K0 := by dsimp only [K0]; positivity
      have hEK_nn : 0 ≤ eps * K1 + K0 := by
        by_cases hC3_pos : C3_num ≤ 0
        · have heps0 : eps = 0 := max_eq_left
            (div_nonpos_of_nonpos_of_nonneg hC3_pos (le_of_lt (mul_pos hD21_pos hS3_pos)))
          rw [heps0, zero_mul, zero_add]; exact le_of_lt hK0_pos
        · push Not at hC3_pos
          have heps_eq : eps = C3_num / (D21 * S3_num) :=
            max_eq_right (le_of_lt (div_pos hC3_pos (mul_pos hD21_pos hS3_pos)))
          have hP4_nn : 0 ≤ C3_num * K1 + D21 * S3_num * K0 :=
            obs6op_branchB_p4_nonneg ha_pos hb hc_pos hd he hf hg_nn hw0_eq hw2_eq hc_eq
              hD342_eq hD21_eq hD10_eq hD50_eq rfl hD42_pos hS3_ge_wg hC3_le hC3_le_denom hC3_pos
          have hmul : (eps * K1 + K0) * (D21 * S3_num) = C3_num * K1 + D21 * S3_num * K0 := by
            have hne := ne_of_gt (mul_pos hD21_pos hS3_pos)
            rw [heps_eq, add_mul, mul_comm (C3_num / (D21 * S3_num)) K1, mul_assoc,
              div_mul_cancel₀ _ hne]
            ring
          have hprod_nn : 0 ≤ (eps * K1 + K0) * (D21 * S3_num) := by linarith
          exact nonneg_of_mul_nonneg_left hprod_nn (mul_pos hD21_pos hS3_pos)
      have hrel : (w 0 * (u + 1 + r1) - w 5 * r1) * (c * D342) = eps * K1 + K0 := by
        have hr1_mul : r1 * D342 = w 2 - (1 - eps) * w 4 := by
          rw [hr1_eq]; exact div_mul_cancel₀ _ (ne_of_gt hD342_pos)
        calc (w 0 * (u + 1 + r1) - w 5 * r1) * (c * D342)
            = (u * (w 0 * c)) * D342 + w 0 * c * D342 - D50 * (r1 * D342) * c := by
              dsimp only [D50]; ring
          _ = (w 4 - (1 - eps) * w 2) * D10 * D342 + w 0 * c * D342 -
                D50 * (w 2 - (1 - eps) * w 4) * c := by rw [hu_mul, hr1_mul]
          _ = eps * K1 + K0 := by dsimp only [K1, K0, D42]; ring
      have hprod_nn : 0 ≤ (w 0 * (u + 1 + r1) - w 5 * r1) * (c * D342) := by linarith
      have hge := nonneg_of_mul_nonneg_left hprod_nn (mul_pos hc_pos hD342_pos)
      linarith
  have hv1_dem2 : w 2 * (1 + r1) ≤ w 3 * r1 + w 4 * (1 - eps + r1) := by
    have h2 : w 2 - (1 - eps) * w 4 ≤ r1 * D342 := (div_le_iff₀ hD342_pos).mp (le_max_right _ _)
    dsimp only [D342] at h2; linarith
  have hv3_sup2 : w 1 * (1 + r3) ≤ w 2 * r3 := by
    have hmul : w 1 * a * c ≤ D21 * ((u + 1 - eps) * w 0 * c) := by
      have hEq : (u + 1 - eps) * w 0 * c = D42 * D10 + w 0 * c + eps * S3_num := by
        calc (u + 1 - eps) * w 0 * c = u * (w 0 * c) + (1 - eps) * w 0 * c := by ring
          _ = (w 4 - (1 - eps) * w 2) * D10 + (1 - eps) * w 0 * c := by rw [hu_mul]
          _ = D42 * D10 + w 0 * c + eps * S3_num := by dsimp only [D42, S3_num]; ring
      rw [hEq]; dsimp only [C3_num] at hC3_le_eps; linarith
    have hmul2 : w 1 * (a * c) ≤ (D21 * r3) * (a * c) := by
      calc w 1 * (a * c) = w 1 * a * c := by ring
        _ ≤ D21 * ((u + 1 - eps) * w 0 * c) := hmul
        _ = D21 * ((r3 * a) * c) := by rw [hr3_mul]
        _ = (D21 * r3) * (a * c) := by ring
    have hle := le_of_mul_le_mul_right hmul2 (mul_pos ha_pos hc_pos)
    dsimp only [D21] at hle; linarith
  have hv5_sup4 : w 2 * (1 - eps + r5) + w 3 * r5 = w 4 * (1 + r5) := by
    have hmul : (w 2 * (1 - eps + r5) + w 3 * r5 - w 4 * (1 + r5)) * D10 = 0 := by
      calc (w 2 * (1 - eps + r5) + w 3 * r5 - w 4 * (1 + r5)) * D10
          = (r5 * D10) * c - (w 4 - (1 - eps) * w 2) * D10 := by dsimp only [c]; ring
        _ = u * (w 0 * c) - (w 4 - (1 - eps) * w 2) * D10 := by rw [hr5_mul]; ring
        _ = 0 := by rw [hu_mul]; ring
    have h0 : w 2 * (1 - eps + r5) + w 3 * r5 - w 4 * (1 + r5) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hD10_pos)
    linarith
  let hcertRaw : EulerFactT2Cert obs6opRel w (obs6opBrBP u eps r1 r3 r5) :=
    obs6op_branchB_build hw heps_nn heps_le1 heps_le_u hr1_nn hr3_nn hr5_nn
      hv1_sup0 hv1_dem2 hv3_sup2 (by dsimp only [a] at hr3_mul; linarith) hr5_mul hv5_sup4
  let S : ℝ := ∑ i : Fin 6, obs6opBrBP u eps r1 r3 r5 i
  have hS_pos : 0 < S := by
    dsimp only [S]; simp [Fin.sum_univ_six, obs6opBrBP]; linarith
  refine ⟨fun i => S⁻¹ * obs6opBrBP u eps r1 r3 r5 i,
    fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) ?_,
    ?_, eulerFactT2Cert_scale hcertRaw (inv_pos.mpr hS_pos), ?_, ?_⟩
  · dsimp only [obs6opBrBP]; split_ifs <;> linarith
  · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hS_pos)
  · simp [obs6opBrBP, inv_pos.mpr hS_pos]
  · simp [eulerFactT2Cert_scale, hcertRaw, obs6op_branchB_build, Fin.sum_univ_six,
      obs6opBrBH, obs6opBrBP]
    ring

open Classical in
/-- **Theorem 4C(1) (`obs6op_all_realWeights_eulerFactT2` — Complete Algebraic `ℝ^6_≥0` Closure
of `obs6^op`):** for EVERY nonnegative real weight vector `w : Fin 6 → ℝ`, `obs6^op` admits an
exact `EulerFactT2Cert` (via single-vertex `T1_only`, Branch A's 5-cycle `(0,3,1,2,4)` when
`w 1 ≤ 2 * w 0`, or Branch B's super-concentrated 4-cycle circulation with `h^+(0) = 2 * p 0`
when `2 * w 0 ≤ w 1`) and satisfies `UniversalCoupledCFZ obs6opRel.rel w`. -/
theorem obs6op_all_realWeights_eulerFactT2 {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      Nonempty (EulerFactT2Cert obs6opRel w p)) ∧
    UniversalCoupledCFZ obs6opRel.rel w := by
  have hex : ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      Nonempty (EulerFactT2Cert obs6opRel w p) := by
    by_cases ht1 : ∃ v : Fin 6, ∀ X : Finset (Fin 6), X ⊆ strictOut obs6opRel.rel v →
        ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn obs6opRel.rel v).filter
          (fun k => ∃ b ∈ X, obs6opRel.rel b k), w k
    · obtain ⟨v, hHall⟩ := ht1
      refine ⟨fun x => if x = v then 1 else 0,
        fun x => by dsimp only; split_ifs <;> norm_num, by simp,
        weighted_t1_hall_to_eulerFactT2Cert obs6op_isTournament hw v fun X hX => ?_⟩
      convert hHall X hX
    · have hfail : ∀ v : Fin 6, ¬ (∀ X : Finset (Fin 6), X ⊆ strictOut obs6opRel.rel v →
          ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn obs6opRel.rel v).filter
            (fun k => ∃ b ∈ X, obs6opRel.rel b k), w k) := fun v hH => ht1 ⟨v, hH⟩
      obtain ⟨ha, hb, hc, hd, he, hf⟩ := obs6op_all_t1_fail_cone hw hfail
      by_cases hbrA : w 1 ≤ 2 * w 0
      · let a : ℝ := w 4 - w 0 - w 5
        let b : ℝ := w 0 + w 1 + w 5 - w 2 - w 3
        let c : ℝ := w 2 + w 3 - w 4
        let d : ℝ := w 5 - w 0 - w 3
        let e : ℝ := w 3 + w 4 - w 0 - w 1 - w 5
        let f : ℝ := w 0 + w 2 + w 3 - w 1 - w 4
        have hw0_eq : w 0 = a + b + f := by dsimp only [a, b, f]; ring
        have hw1_eq : w 1 = a + b + c := by dsimp only [a, b, c]; ring
        have hw2_eq : w 2 = 3 * a + 2 * b + c + d + 2 * f := by dsimp only [a, b, c, d, f]; ring
        have hw4_eq : w 4 = 3 * a + 3 * b + c + d + e + 2 * f := by
          dsimp only [a, b, c, d, e, f]; ring
        have hw5_eq : w 5 = a + 2 * b + c + d + e + f := by dsimp only [a, b, c, d, e, f]; ring
        have hw0_pos : 0 < w 0 := by linarith
        have hw15 : w 1 ≤ w 5 := by linarith
        have ha_pos : 0 < a := ha
        let r3 : ℝ := w 0 / a
        have hr3_pos : 0 < r3 := div_pos hw0_pos ha_pos
        have hr3_eq : r3 * a = w 0 := div_mul_cancel₀ (w 0) (ne_of_gt ha_pos)
        have hQA : 0 ≤ w 0 * w 2 - w 1 * (w 4 - w 5) := by
          have hid : w 0 * w 2 - w 1 * (w 4 - w 5) =
              a * (2 * w 0 - w 1) + w 0 * (b + d + 2 * f) := by
            rw [hw0_eq, hw1_eq, hw2_eq, hw4_eq, hw5_eq]; ring
          have h1 : 0 ≤ a * (2 * w 0 - w 1) := mul_nonneg (le_of_lt ha_pos) (by linarith)
          have h2 : 0 ≤ w 0 * (b + d + 2 * f) := by positivity
          linarith
        have h32_le : (1 + r3) * w 1 ≤ r3 * w 2 := by
          have h1 : (1 + r3) * w 1 * a ≤ r3 * w 2 * a := by
            have hL : (1 + r3) * w 1 * a = w 1 * (w 4 - w 5) := by
              calc (1 + r3) * w 1 * a = w 1 * (a + r3 * a) := by ring
                _ = w 1 * (a + w 0) := by rw [hr3_eq]
                _ = w 1 * (w 4 - w 5) := by dsimp only [a]; ring
            have hR : r3 * w 2 * a = w 0 * w 2 := by
              calc r3 * w 2 * a = (r3 * a) * w 2 := by ring
                _ = w 0 * w 2 := by rw [hr3_eq]
            linarith
          exact le_of_mul_le_mul_right h1 ha_pos
        have hcertRaw : EulerFactT2Cert obs6opRel w (obs6opBrAP r3) :=
          obs6op_branchA_build hw (le_of_lt hr3_pos) hw15 hr3_eq h32_le
        let S : ℝ := ∑ i : Fin 6, obs6opBrAP r3 i
        have hS_pos : 0 < S := by
          dsimp only [S]; simp [Fin.sum_univ_six, obs6opBrAP]; linarith
        refine ⟨fun i => S⁻¹ * obs6opBrAP r3 i,
          fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) ?_,
          ?_, ⟨eulerFactT2Cert_scale hcertRaw (inv_pos.mpr hS_pos)⟩⟩
        · dsimp only [obs6opBrAP]; split_ifs <;> linarith
        · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hS_pos)
      · obtain ⟨p, hp_nn, hp_sum, cert, _, _⟩ :=
          obs6op_branchB_cert hw ha hb hc hd he hf (by linarith)
        exact ⟨p, hp_nn, hp_sum, ⟨cert⟩⟩
  refine ⟨hex, ?_⟩
  obtain ⟨p, hp_nn, hp_sum, ⟨cert⟩⟩ := hex
  exact eulerFactT2Cert_to_univCFZ obs6op_isTournament hw hp_nn (by linarith) cert

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.obs6op_all_realWeights_eulerFactT2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obs6op_all_realWeights_eulerFactT2

/-- Adjacency predicate of prime non-`D_sink` 6-tournament `REM#0`. -/
private def rem0Adj : Fin 6 → Fin 6 → Bool
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 1 | 1, 2 | 1, 4 => true
  | 2, 2 | 2, 3 => true
  | 3, 0 | 3, 1 | 3, 3 | 3, 4 => true
  | 4, 0 | 4, 2 | 4, 4 | 4, 5 => true
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 5 => true
  | _, _ => false

/-- The 6-vertex prime tournament `REM#0` as a `ReflRel (Fin 6)`. -/
private def rem0Rel : ReflRel (Fin 6) where
  rel u v := rem0Adj u v = true
  refl := fin6_forall rfl rfl rfl rfl rfl rfl

private lemma rem0_isTournament : IsTournament rem0Rel := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro huv; simp [rem0Rel, rem0Adj] at huv ⊢)

open Classical in
/-- `REM#0` satisfies single-vertex `T1_only` for ALL nonnegative real weights `w : Fin 6 → ℝ`. -/
private lemma rem0_all_realWeights_t1 {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      Nonempty (EulerFactT2Cert rem0Rel w p) := by
  by_cases ht1 : ∃ v : Fin 6, ∀ X : Finset (Fin 6), X ⊆ strictOut rem0Rel.rel v →
      ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn rem0Rel.rel v).filter
        (fun k => ∃ b ∈ X, rem0Rel.rel b k), w k
  · obtain ⟨v, hHall⟩ := ht1
    refine ⟨fun x => if x = v then 1 else 0,
      fun x => by dsimp only; split_ifs <;> norm_num, by simp,
      weighted_t1_hall_to_eulerFactT2Cert rem0_isTournament hw v fun X hX => ?_⟩
    convert hHall X hX
  · exfalso
    have hfail : ∀ v : Fin 6, ¬ (∀ X : Finset (Fin 6), X ⊆ strictOut rem0Rel.rel v →
        ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn rem0Rel.rel v).filter
          (fun k => ∃ b ∈ X, rem0Rel.rel b k), w k) := fun v hH => ht1 ⟨v, hH⟩
    have hcut := fun v => fin6_t1_fail_extract (adj := rem0Adj) (fun _ _ => Iff.rfl) v (hfail v)
    have hsum_le : ∀ (X S : Finset (Fin 6)), X ⊆ S → ∑ b ∈ X, w b ≤ ∑ b ∈ S, w b :=
      fun X S h => Finset.sum_le_sum_of_subset_of_nonneg h fun b _ _ => hw b
    have hv0 : w 1 > w 4 ∨ w 2 > w 3 := by
      obtain ⟨X, hX, hlt⟩ := hcut 0
      have hsub : X ⊆ ({1, 2} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ h => by simp [rem0Adj] at h) (fun _ h => by simp [rem0Adj] at h)
          (fun _ h => by simp [rem0Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 0 ∧ rem0Adj k 0 = true ∧ ∃ b ∈ X, rem0Adj b k = true)
      by_cases h1 : (1 : Fin 6) ∈ X <;> by_cases h2 : (2 : Fin 6) ∈ X
      · have hYsub : ({3, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle := hsum_le X {1, 2} hsub
        have hYge := hsum_le {3, 4} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hXle hYge
        by_cases h14 : w 1 > w 4
        · exact Or.inl h14
        · exact Or.inr (by linarith)
      · have hXsub : X ⊆ ({1} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · rfl
          · exact (h2 hx).elim
        have h4Y : (4 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 1 := by simpa using hsum_le X {1} hXsub
        have hYge : w 4 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h4Y
        exact Or.inl (by linarith)
      · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact (h1 hx).elim
          · rfl
        have h3Y : (3 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
        have hYge : w 3 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h3Y
        exact Or.inr (by linarith)
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (h1 hx).elim
        · exact (h2 hx).elim
    have hv1 : w 2 > w 3 ∨ w 4 > w 0 + w 5 := by
      obtain ⟨X, hX, hlt⟩ := hcut 1
      have hsub : X ⊆ ({2, 4} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [rem0Adj] at h)
          (fun h _ => (h rfl).elim) (fun _ _ => by simp)
          (fun _ h => by simp [rem0Adj] at h) (fun _ _ => by simp)
          (fun _ h => by simp [rem0Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 1 ∧ rem0Adj k 1 = true ∧ ∃ b ∈ X, rem0Adj b k = true)
      by_cases h2 : (2 : Fin 6) ∈ X <;> by_cases h4 : (4 : Fin 6) ∈ X
      · have hYsub : ({0, 3, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        have hXle := hsum_le X {2, 4} hsub
        have hYge := hsum_le {0, 3, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        by_cases h23 : w 2 > w 3
        · exact Or.inl h23
        · exact Or.inr (by linarith)
      · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · rfl
          · exact (h4 hx).elim
        have h3Y : (3 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
        have hYge : w 3 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h3Y
        exact Or.inl (by linarith)
      · have hXsub : X ⊆ ({4} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact (h2 hx).elim
          · rfl
        have hYsub : ({0, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 4 := by simpa using hsum_le X {4} hXsub
        have hYge := hsum_le {0, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hYge
        exact Or.inr (by linarith)
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (h2 hx).elim
        · exact (h4 hx).elim
    have hv2 : w 3 > w 0 + w 1 + w 4 := by
      obtain ⟨X, hX, hlt⟩ := hcut 2
      have hsub : X ⊆ ({3} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [rem0Adj] at h)
          (fun _ h => by simp [rem0Adj] at h) (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ h => by simp [rem0Adj] at h)
          (fun _ h => by simp [rem0Adj] at h)
      obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
      have h3 : (3 : Fin 6) ∈ X := by
        have := Finset.mem_singleton.mp (hsub hx); rwa [← this]
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 2 ∧ rem0Adj k 2 = true ∧ ∃ b ∈ X, rem0Adj b k = true)
      have hYsub : ({0, 1, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
      have hXle : ∑ b ∈ X, w b ≤ w 3 := by simpa using hsum_le X {3} hsub
      have hYge := hsum_le {0, 1, 4} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hYge
      linarith
    have hv3 : w 0 + w 1 > w 2 ∨ w 0 + w 1 + w 4 > w 2 + w 5 := by
      obtain ⟨X, hX, hlt⟩ := hcut 3
      have hsub : X ⊆ ({0, 1, 4} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ h => by simp [rem0Adj] at h) (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ h => by simp [rem0Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 3 ∧ rem0Adj k 3 = true ∧ ∃ b ∈ X, rem0Adj b k = true)
      by_cases h4 : (4 : Fin 6) ∈ X
      · have hYsub : ({2, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        have hXle := hsum_le X {0, 1, 4} hsub
        have hYge := hsum_le {2, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (by linarith)
      · have hXsub : X ⊆ ({0, 1} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (h4 hx).elim
        obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h2Y : (2 : Fin 6) ∈ Y := by
          have h := hXsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, hx, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, hx, rfl⟩
        have hXle := hsum_le X {0, 1} hXsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hXle
        have hYge : w 2 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h2Y
        exact Or.inl (by linarith)
    have hv4 : w 0 > w 1 ∨ w 2 > w 3 ∨ w 0 + w 2 + w 5 > w 1 + w 3 := by
      obtain ⟨X, hX, hlt⟩ := hcut 4
      have hsub : X ⊆ ({0, 2, 5} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp)
          (fun _ h => by simp [rem0Adj] at h) (fun _ _ => by simp)
          (fun _ h => by simp [rem0Adj] at h) (fun h _ => (h rfl).elim) (fun _ _ => by simp)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 4 ∧ rem0Adj k 4 = true ∧ ∃ b ∈ X, rem0Adj b k = true)
      by_cases h5 : (5 : Fin 6) ∈ X
      · have hYsub : ({1, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
        have hXle := hsum_le X {0, 2, 5} hsub
        have hYge := hsum_le {1, 3} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (Or.inr (by linarith))
      · by_cases h0 : (0 : Fin 6) ∈ X <;> by_cases h2 : (2 : Fin 6) ∈ X
        · have hYsub : ({1, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          have hXle := hsum_le X {0, 2, 5} hsub
          have hYge := hsum_le {1, 3} Y hYsub
          simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
          exact Or.inr (Or.inr (by linarith))
        · have hXsub : X ⊆ ({0} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · rfl
            · exact (h2 hx).elim
            · exact (h5 hx).elim
          have h1Y : (1 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 0 := by simpa using hsum_le X {0} hXsub
          have hYge : w 1 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h1Y
          exact Or.inl (by linarith)
        · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · exact (h0 hx).elim
            · rfl
            · exact (h5 hx).elim
          have h3Y : (3 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
          have hYge : w 3 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h3Y
          exact Or.inr (Or.inl (by linarith))
        · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact (h0 hx).elim
          · exact (h2 hx).elim
          · exact (h5 hx).elim
    have hw4 := hw 4; have hw5 := hw 5
    have h23 : w 2 ≤ w 3 := by
      by_contra hgt; rcases hv3 with h3 | h3 <;> linarith
    have h14 : w 1 > w 4 := hv0.resolve_right (by linarith)
    have h405 : w 4 > w 0 + w 5 := hv1.resolve_left (by linarith)
    rcases hv4 with h4 | h4 | h4 <;> linarith

/-- Adjacency predicate of prime non-`D_sink` 6-tournament `REM#1`. -/
private def rem1Adj : Fin 6 → Fin 6 → Bool
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 1 | 1, 2 | 1, 4 | 1, 5 => true
  | 2, 2 | 2, 3 => true
  | 3, 0 | 3, 1 | 3, 3 | 3, 4 => true
  | 4, 0 | 4, 2 | 4, 4 | 4, 5 => true
  | 5, 0 | 5, 2 | 5, 3 | 5, 5 => true
  | _, _ => false

/-- The 6-vertex prime tournament `REM#1` as a `ReflRel (Fin 6)`. -/
private def rem1Rel : ReflRel (Fin 6) where
  rel u v := rem1Adj u v = true
  refl := fin6_forall rfl rfl rfl rfl rfl rfl

private lemma rem1_isTournament : IsTournament rem1Rel := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro huv; simp [rem1Rel, rem1Adj] at huv ⊢)

open Classical in
/-- `REM#1` satisfies single-vertex `T1_only` for ALL nonnegative real weights `w : Fin 6 → ℝ`. -/
private lemma rem1_all_realWeights_t1 {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      Nonempty (EulerFactT2Cert rem1Rel w p) := by
  by_cases ht1 : ∃ v : Fin 6, ∀ X : Finset (Fin 6), X ⊆ strictOut rem1Rel.rel v →
      ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn rem1Rel.rel v).filter
        (fun k => ∃ b ∈ X, rem1Rel.rel b k), w k
  · obtain ⟨v, hHall⟩ := ht1
    refine ⟨fun x => if x = v then 1 else 0,
      fun x => by dsimp only; split_ifs <;> norm_num, by simp,
      weighted_t1_hall_to_eulerFactT2Cert rem1_isTournament hw v fun X hX => ?_⟩
    convert hHall X hX
  · exfalso
    have hfail : ∀ v : Fin 6, ¬ (∀ X : Finset (Fin 6), X ⊆ strictOut rem1Rel.rel v →
        ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn rem1Rel.rel v).filter
          (fun k => ∃ b ∈ X, rem1Rel.rel b k), w k) := fun v hH => ht1 ⟨v, hH⟩
    have hcut := fun v => fin6_t1_fail_extract (adj := rem1Adj) (fun _ _ => Iff.rfl) v (hfail v)
    have hsum_le : ∀ (X S : Finset (Fin 6)), X ⊆ S → ∑ b ∈ X, w b ≤ ∑ b ∈ S, w b :=
      fun X S h => Finset.sum_le_sum_of_subset_of_nonneg h fun b _ _ => hw b
    have hv0 : w 1 > w 4 + w 5 ∨ w 2 > w 3 := by
      obtain ⟨X, hX, hlt⟩ := hcut 0
      have hsub : X ⊆ ({1, 2} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ h => by simp [rem1Adj] at h) (fun _ h => by simp [rem1Adj] at h)
          (fun _ h => by simp [rem1Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 0 ∧ rem1Adj k 0 = true ∧ ∃ b ∈ X, rem1Adj b k = true)
      by_cases h1 : (1 : Fin 6) ∈ X <;> by_cases h2 : (2 : Fin 6) ∈ X
      · have hYsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle := hsum_le X {1, 2} hsub
        have hYge := hsum_le {3, 4, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        by_cases h145 : w 1 > w 4 + w 5
        · exact Or.inl h145
        · exact Or.inr (by linarith)
      · have hXsub : X ⊆ ({1} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · rfl
          · exact (h2 hx).elim
        have hYsub : ({4, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 1 := by simpa using hsum_le X {1} hXsub
        have hYge := hsum_le {4, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hYge
        exact Or.inl (by linarith)
      · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact (h1 hx).elim
          · rfl
        have h3Y : (3 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
        have hYge : w 3 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h3Y
        exact Or.inr (by linarith)
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (h1 hx).elim
        · exact (h2 hx).elim
    have hv1 : w 2 > w 3 ∨ w 4 > w 0 ∨ w 2 + w 4 + w 5 > w 0 + w 3 := by
      obtain ⟨X, hX, hlt⟩ := hcut 1
      have hsub : X ⊆ ({2, 4, 5} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [rem1Adj] at h)
          (fun h _ => (h rfl).elim) (fun _ _ => by simp)
          (fun _ h => by simp [rem1Adj] at h) (fun _ _ => by simp) (fun _ _ => by simp)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 1 ∧ rem1Adj k 1 = true ∧ ∃ b ∈ X, rem1Adj b k = true)
      by_cases h5 : (5 : Fin 6) ∈ X
      · have hYsub : ({0, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
        have hXle := hsum_le X {2, 4, 5} hsub
        have hYge := hsum_le {0, 3} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (Or.inr (by linarith))
      · by_cases h2 : (2 : Fin 6) ∈ X <;> by_cases h4 : (4 : Fin 6) ∈ X
        · have hYsub : ({0, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          have hXle := hsum_le X {2, 4, 5} hsub
          have hYge := hsum_le {0, 3} Y hYsub
          simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
          exact Or.inr (Or.inr (by linarith))
        · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · rfl
            · exact (h4 hx).elim
            · exact (h5 hx).elim
          have h3Y : (3 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
          have hYge : w 3 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h3Y
          exact Or.inl (by linarith)
        · have hXsub : X ⊆ ({4} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · exact (h2 hx).elim
            · rfl
            · exact (h5 hx).elim
          have h0Y : (0 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 4 := by simpa using hsum_le X {4} hXsub
          have hYge : w 0 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h0Y
          exact Or.inr (Or.inl (by linarith))
        · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact (h2 hx).elim
          · exact (h4 hx).elim
          · exact (h5 hx).elim
    have hv2 : w 3 > w 0 + w 1 + w 4 := by
      obtain ⟨X, hX, hlt⟩ := hcut 2
      have hsub : X ⊆ ({3} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [rem1Adj] at h)
          (fun _ h => by simp [rem1Adj] at h) (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ h => by simp [rem1Adj] at h)
          (fun _ h => by simp [rem1Adj] at h)
      obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
      have h3 : (3 : Fin 6) ∈ X := by
        have := Finset.mem_singleton.mp (hsub hx); rwa [← this]
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 2 ∧ rem1Adj k 2 = true ∧ ∃ b ∈ X, rem1Adj b k = true)
      have hYsub : ({0, 1, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
      have hXle : ∑ b ∈ X, w b ≤ w 3 := by simpa using hsum_le X {3} hsub
      have hYge := hsum_le {0, 1, 4} Y hYsub
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
        Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hYge
      linarith
    have hv3 : w 0 > w 2 ∨ w 0 + w 1 + w 4 > w 2 + w 5 := by
      obtain ⟨X, hX, hlt⟩ := hcut 3
      have hsub : X ⊆ ({0, 1, 4} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ h => by simp [rem1Adj] at h) (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ h => by simp [rem1Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 3 ∧ rem1Adj k 3 = true ∧ ∃ b ∈ X, rem1Adj b k = true)
      by_cases h14 : (1 : Fin 6) ∈ X ∨ (4 : Fin 6) ∈ X
      · have hYsub : ({2, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases h14 with h1 | h4
          · rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
          · rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        have hXle := hsum_le X {0, 1, 4} hsub
        have hYge := hsum_le {2, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (by linarith)
      · push Not at h14
        have hXsub : X ⊆ ({0} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · rfl
          · exact (h14.1 hx).elim
          · exact (h14.2 hx).elim
        obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h0 : (0 : Fin 6) ∈ X := by
          have := Finset.mem_singleton.mp (hXsub hx); rwa [← this]
        have h2Y : (2 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 0 := by simpa using hsum_le X {0} hXsub
        have hYge : w 2 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h2Y
        exact Or.inl (by linarith)
    have hv4 : w 0 > w 1 ∨ w 2 + w 5 > w 3 := by
      obtain ⟨X, hX, hlt⟩ := hcut 4
      have hsub : X ⊆ ({0, 2, 5} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp)
          (fun _ h => by simp [rem1Adj] at h) (fun _ _ => by simp)
          (fun _ h => by simp [rem1Adj] at h) (fun h _ => (h rfl).elim) (fun _ _ => by simp)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 4 ∧ rem1Adj k 4 = true ∧ ∃ b ∈ X, rem1Adj b k = true)
      by_cases h0 : (0 : Fin 6) ∈ X
      · by_cases h25 : (2 : Fin 6) ∈ X ∨ (5 : Fin 6) ∈ X
        · have hYsub : ({1, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
            · rcases h25 with h2 | h5
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
          have hXle := hsum_le X {0, 2, 5} hsub
          have hYge := hsum_le {1, 3} Y hYsub
          simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
          by_cases h01 : w 0 > w 1
          · exact Or.inl h01
          · exact Or.inr (by linarith)
        · push Not at h25
          have hXsub : X ⊆ ({0} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · rfl
            · exact (h25.1 hx).elim
            · exact (h25.2 hx).elim
          have h1Y : (1 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 0 := by simpa using hsum_le X {0} hXsub
          have hYge : w 1 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h1Y
          exact Or.inl (by linarith)
      · have hXsub : X ⊆ ({2, 5} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · exact (h0 hx).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h3Y : (3 : Fin 6) ∈ Y := by
          have h := hXsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, hx, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, hx, rfl⟩
        have hXle := hsum_le X {2, 5} hXsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hXle
        have hYge : w 3 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h3Y
        exact Or.inr (by linarith)
    have hw1 := hw 1; have hw4 := hw 4; have hw5 := hw 5
    have h23 : w 2 ≤ w 3 := by
      by_contra hgt; rcases hv3 with h3 | h3 <;> linarith
    have h145 : w 1 > w 4 + w 5 := hv0.resolve_right (by linarith)
    have h01 : w 0 ≤ w 1 := by
      by_contra hgt; rcases hv1 with h1 | h1 | h1 <;> linarith
    have h253 : w 2 + w 5 > w 3 := hv4.resolve_left (by linarith)
    rcases hv3 with h3 | h3 <;> linarith

/-- Adjacency predicate of prime non-`D_sink` 6-tournament `REM#2` (`obs6`). -/
private def rem2Adj : Fin 6 → Fin 6 → Bool
  | 0, 0 | 0, 1 | 0, 2 => true
  | 1, 1 | 1, 2 | 1, 5 => true
  | 2, 2 | 2, 3 | 2, 4 => true
  | 3, 0 | 3, 1 | 3, 3 | 3, 4 => true
  | 4, 0 | 4, 1 | 4, 4 | 4, 5 => true
  | 5, 0 | 5, 2 | 5, 3 | 5, 5 => true
  | _, _ => false

/-- The 6-vertex prime tournament `REM#2` (`obs6`) as a `ReflRel (Fin 6)`. -/
private def rem2Rel : ReflRel (Fin 6) where
  rel u v := rem2Adj u v = true
  refl := fin6_forall rfl rfl rfl rfl rfl rfl

private lemma rem2_isTournament : IsTournament rem2Rel := by
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (intro huv; simp [rem2Rel, rem2Adj] at huv ⊢)

open Classical in
/-- `REM#2` (`obs6`) satisfies single-vertex `T1_only` for ALL nonnegative real weights
`w : Fin 6 → ℝ`. -/
private lemma rem2_all_realWeights_t1 {w : Fin 6 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      Nonempty (EulerFactT2Cert rem2Rel w p) := by
  by_cases ht1 : ∃ v : Fin 6, ∀ X : Finset (Fin 6), X ⊆ strictOut rem2Rel.rel v →
      ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn rem2Rel.rel v).filter
        (fun k => ∃ b ∈ X, rem2Rel.rel b k), w k
  · obtain ⟨v, hHall⟩ := ht1
    refine ⟨fun x => if x = v then 1 else 0,
      fun x => by dsimp only; split_ifs <;> norm_num, by simp,
      weighted_t1_hall_to_eulerFactT2Cert rem2_isTournament hw v fun X hX => ?_⟩
    convert hHall X hX
  · exfalso
    have hfail : ∀ v : Fin 6, ¬ (∀ X : Finset (Fin 6), X ⊆ strictOut rem2Rel.rel v →
        ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn rem2Rel.rel v).filter
          (fun k => ∃ b ∈ X, rem2Rel.rel b k), w k) := fun v hH => ht1 ⟨v, hH⟩
    have hcut := fun v => fin6_t1_fail_extract (adj := rem2Adj) (fun _ _ => Iff.rfl) v (hfail v)
    have hsum_le : ∀ (X S : Finset (Fin 6)), X ⊆ S → ∑ b ∈ X, w b ≤ ∑ b ∈ S, w b :=
      fun X S h => Finset.sum_le_sum_of_subset_of_nonneg h fun b _ _ => hw b
    have hv0 : w 1 > w 5 ∨ w 2 > w 3 + w 4 := by
      obtain ⟨X, hX, hlt⟩ := hcut 0
      have hsub : X ⊆ ({1, 2} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ h => by simp [rem2Adj] at h) (fun _ h => by simp [rem2Adj] at h)
          (fun _ h => by simp [rem2Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 0 ∧ rem2Adj k 0 = true ∧ ∃ b ∈ X, rem2Adj b k = true)
      by_cases h1 : (1 : Fin 6) ∈ X <;> by_cases h2 : (2 : Fin 6) ∈ X
      · have hYsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle := hsum_le X {1, 2} hsub
        have hYge := hsum_le {3, 4, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        by_cases h15 : w 1 > w 5
        · exact Or.inl h15
        · exact Or.inr (by linarith)
      · have hXsub : X ⊆ ({1} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · rfl
          · exact (h2 hx).elim
        have h5Y : (5 : Fin 6) ∈ Y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 1 := by simpa using hsum_le X {1} hXsub
        have hYge : w 5 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h5Y
        exact Or.inl (by linarith)
      · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact (h1 hx).elim
          · rfl
        have hYsub : ({3, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
        have hYge := hsum_le {3, 4} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hYge
        exact Or.inr (by linarith)
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (h1 hx).elim
        · exact (h2 hx).elim
    have hv1 : w 2 > w 3 + w 4 ∨ w 5 > w 0 + w 3 ∨ w 2 + w 5 > w 0 + w 3 + w 4 := by
      obtain ⟨X, hX, hlt⟩ := hcut 1
      have hsub : X ⊆ ({2, 5} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [rem2Adj] at h)
          (fun h _ => (h rfl).elim) (fun _ _ => by simp)
          (fun _ h => by simp [rem2Adj] at h) (fun _ h => by simp [rem2Adj] at h)
          (fun _ _ => by simp)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 1 ∧ rem2Adj k 1 = true ∧ ∃ b ∈ X, rem2Adj b k = true)
      by_cases h2 : (2 : Fin 6) ∈ X <;> by_cases h5 : (5 : Fin 6) ∈ X
      · have hYsub : ({0, 3, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle := hsum_le X {2, 5} hsub
        have hYge := hsum_le {0, 3, 4} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (Or.inr (by linarith))
      · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · rfl
          · exact (h5 hx).elim
        have hYsub : ({3, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
        have hYge := hsum_le {3, 4} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hYge
        exact Or.inl (by linarith)
      · have hXsub : X ⊆ ({5} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact (h2 hx).elim
          · rfl
        have hYsub : ({0, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
        have hXle : ∑ b ∈ X, w b ≤ w 5 := by simpa using hsum_le X {5} hXsub
        have hYge := hsum_le {0, 3} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hYge
        exact Or.inr (Or.inl (by linarith))
      · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact (h2 hx).elim
        · exact (h5 hx).elim
    have hv2 : w 3 > w 0 + w 1 ∨ w 3 + w 4 > w 0 + w 1 + w 5 := by
      obtain ⟨X, hX, hlt⟩ := hcut 2
      have hsub : X ⊆ ({3, 4} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ h => by simp [rem2Adj] at h)
          (fun _ h => by simp [rem2Adj] at h) (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ _ => by simp) (fun _ h => by simp [rem2Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 2 ∧ rem2Adj k 2 = true ∧ ∃ b ∈ X, rem2Adj b k = true)
      by_cases h4 : (4 : Fin 6) ∈ X
      · have hYsub : ({0, 1, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
        have hXle := hsum_le X {3, 4} hsub
        have hYge := hsum_le {0, 1, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (by linarith)
      · by_cases h3 : (3 : Fin 6) ∈ X
        · have hXsub : X ⊆ ({3} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl
            · rfl
            · exact (h4 hx).elim
          have hYsub : ({0, 1} : Finset (Fin 6)) ⊆ Y := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 3 := by simpa using hsum_le X {3} hXsub
          have hYge := hsum_le {0, 1} Y hYsub
          simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
            Fin.reduceEq, not_false_eq_true] at hYge
          exact Or.inl (by linarith)
        · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact (h3 hx).elim
          · exact (h4 hx).elim
    have hv3 : w 0 > w 2 ∨ w 4 > w 5 ∨ w 0 + w 1 + w 4 > w 2 + w 5 := by
      obtain ⟨X, hX, hlt⟩ := hcut 3
      have hsub : X ⊆ ({0, 1, 4} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ h => by simp [rem2Adj] at h) (fun h _ => (h rfl).elim)
          (fun _ _ => by simp) (fun _ h => by simp [rem2Adj] at h)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 3 ∧ rem2Adj k 3 = true ∧ ∃ b ∈ X, rem2Adj b k = true)
      by_cases h1 : (1 : Fin 6) ∈ X
      · have hYsub : ({2, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, h1, rfl⟩
        have hXle := hsum_le X {0, 1, 4} hsub
        have hYge := hsum_le {2, 5} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (Or.inr (by linarith))
      · by_cases h0 : (0 : Fin 6) ∈ X <;> by_cases h4 : (4 : Fin 6) ∈ X
        · have hYsub : ({2, 5} : Finset (Fin 6)) ⊆ Y := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          have hXle := hsum_le X {0, 1, 4} hsub
          have hYge := hsum_le {2, 5} Y hYsub
          simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
          exact Or.inr (Or.inr (by linarith))
        · have hXsub : X ⊆ ({0} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · rfl
            · exact (h1 hx).elim
            · exact (h4 hx).elim
          have h2Y : (2 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 0 := by simpa using hsum_le X {0} hXsub
          have hYge : w 2 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h2Y
          exact Or.inl (by linarith)
        · have hXsub : X ⊆ ({4} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · exact (h0 hx).elim
            · exact (h1 hx).elim
            · rfl
          have h5Y : (5 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 4, h4, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 4 := by simpa using hsum_le X {4} hXsub
          have hYge : w 5 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h5Y
          exact Or.inr (Or.inl (by linarith))
        · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact (h0 hx).elim
          · exact (h1 hx).elim
          · exact (h4 hx).elim
    have hv4 : w 0 + w 1 > w 2 ∨ w 0 + w 1 + w 5 > w 2 + w 3 := by
      obtain ⟨X, hX, hlt⟩ := hcut 4
      have hsub : X ⊆ ({0, 1, 5} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ h => by simp [rem2Adj] at h) (fun _ h => by simp [rem2Adj] at h)
          (fun h _ => (h rfl).elim) (fun _ _ => by simp)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 4 ∧ rem2Adj k 4 = true ∧ ∃ b ∈ X, rem2Adj b k = true)
      by_cases h5 : (5 : Fin 6) ∈ X
      · have hYsub : ({2, 3} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 5, h5, rfl⟩
        have hXle := hsum_le X {0, 1, 5} hsub
        have hYge := hsum_le {2, 3} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (by linarith)
      · have hXsub : X ⊆ ({0, 1} : Finset (Fin 6)) := fun x hx => by
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (h5 hx).elim
        obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
        have h2Y : (2 : Fin 6) ∈ Y := by
          have h := hXsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, hx, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 1, hx, rfl⟩
        have hXle := hsum_le X {0, 1} hXsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true] at hXle
        have hYge : w 2 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h2Y
        exact Or.inl (by linarith)
    have hv5 : w 0 > w 1 ∨ w 2 > w 4 ∨ w 0 + w 2 + w 3 > w 1 + w 4 := by
      obtain ⟨X, hX, hlt⟩ := hcut 5
      have hsub : X ⊆ ({0, 2, 3} : Finset (Fin 6)) :=
        fin6_subset_of_adj hX <| fin6_forall (fun _ _ => by simp)
          (fun _ h => by simp [rem2Adj] at h) (fun _ _ => by simp)
          (fun _ _ => by simp) (fun _ h => by simp [rem2Adj] at h) (fun h _ => (h rfl).elim)
      let Y := Finset.univ.filter (fun k : Fin 6 =>
        k ≠ 5 ∧ rem2Adj k 5 = true ∧ ∃ b ∈ X, rem2Adj b k = true)
      by_cases h3 : (3 : Fin 6) ∈ X
      · have hYsub : ({1, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 3, h3, rfl⟩
        have hXle := hsum_le X {0, 2, 3} hsub
        have hYge := hsum_le {1, 4} Y hYsub
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
        exact Or.inr (Or.inr (by linarith))
      · by_cases h0 : (0 : Fin 6) ∈ X <;> by_cases h2 : (2 : Fin 6) ∈ X
        · have hYsub : ({1, 4} : Finset (Fin 6)) ⊆ Y := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          have hXle := hsum_le X {0, 2, 3} hsub
          have hYge := hsum_le {1, 4} Y hYsub
          simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
            Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true] at hXle hYge
          exact Or.inr (Or.inr (by linarith))
        · have hXsub : X ⊆ ({0} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · rfl
            · exact (h2 hx).elim
            · exact (h3 hx).elim
          have h1Y : (1 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 0, h0, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 0 := by simpa using hsum_le X {0} hXsub
          have hYge : w 1 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h1Y
          exact Or.inl (by linarith)
        · have hXsub : X ⊆ ({2} : Finset (Fin 6)) := fun x hx => by
            have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl
            · exact (h0 hx).elim
            · rfl
            · exact (h3 hx).elim
          have h4Y : (4 : Fin 6) ∈ Y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, rfl, 2, h2, rfl⟩
          have hXle : ∑ b ∈ X, w b ≤ w 2 := by simpa using hsum_le X {2} hXsub
          have hYge : w 4 ≤ ∑ k ∈ Y, w k := Finset.single_le_sum (f := w) (fun k _ => hw k) h4Y
          exact Or.inr (Or.inl (by linarith))
        · obtain ⟨x, hx⟩ := fin6_viol_nonempty hw hlt
          have h := hsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · exact (h0 hx).elim
          · exact (h2 hx).elim
          · exact (h3 hx).elim
    have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
    have hw3 := hw 3; have hw4 := hw 4; have hw5 := hw 5
    by_cases h234 : w 2 > w 3 + w 4
    · rcases hv4 with h4 | h4 <;> rcases hv2 with h2 | h2 <;>
        rcases hv3 with h3 | h3 | h3 <;> linarith
    · have h15 : w 1 > w 5 := hv0.resolve_right h234
      rcases hv1 with h1 | h1 | h1
      · exact (h234 h1).elim
      · rcases hv2 with h2 | h2
        · linarith
        · rcases hv4 with h4 | h4 <;> rcases hv5 with h5 | h5 | h5 <;> linarith
      · rcases hv4 with h4 | h4 <;> rcases hv2 with h2 | h2
        · rcases hv3 with h3 | h3 | h3 <;> linarith
        · linarith
        · rcases hv3 with h3 | h3 | h3 <;> linarith
        · rcases hv5 with h5 | h5 | h5 <;> linarith

/-- A vertex subset `M` is a *module* (autonomous set / clan) of `T` if every external vertex `z`
relates uniformly to all vertices of `M`. -/
def IsModule {V : Type*} (T : ReflRel V) (M : Finset V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z : V, z ∉ M →
    (T.rel x z ↔ T.rel y z) ∧ (T.rel z x ↔ T.rel z y)

/-- A proper nontrivial module has `2 ≤ |M| < |V|`. -/
def IsProperNontrivialModule {V : Type*} [Fintype V] (T : ReflRel V) (M : Finset V) : Prop :=
  2 ≤ M.card ∧ M.card < Fintype.card V ∧ IsModule T M

/-- A *prime* tournament has no proper nontrivial module. -/
def IsPrimeTournament {V : Type*} [Fintype V] (T : ReflRel V) : Prop :=
  IsTournament T ∧ ∀ M : Finset V, ¬ IsProperNontrivialModule T M

/-- A relation `T` is *strongly connected* if every vertex reaches every other vertex along a
directed path of strict forward arcs. -/
def IsStronglyConnected {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun x y => x ≠ y ∧ T.rel x y) u v

open Classical in
/-- Every prime tournament on `|V| ≥ 3` vertices is strongly connected. -/
theorem primeTournament_isStronglyConnected {V : Type*} [Fintype V]
    {T : ReflRel V} (hP : IsPrimeTournament T) (hcard : 3 ≤ Fintype.card V) :
    IsStronglyConnected T := by
  classical
  by_contra hnot
  unfold IsStronglyConnected at hnot
  push Not at hnot
  obtain ⟨u₀, v₀, hno⟩ := hnot
  let R : V → V → Prop := fun x y => x ≠ y ∧ T.rel x y
  let S : Finset V := Finset.univ.filter (fun x => Relation.ReflTransGen R u₀ x)
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, Relation.ReflTransGen.refl⟩
  have hv₀ : v₀ ∉ S := fun h => hno (Finset.mem_filter.mp h).2
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hS_lt : S.card < Fintype.card V := by
    have hlt : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq =>
      hv₀ (hEq ▸ Finset.mem_univ v₀)
    simpa [Finset.card_univ] using Finset.card_lt_card hlt
  have hno_out : ∀ x ∈ S, ∀ y, y ∉ S → ¬ T.rel x y := by
    intro x hx y hy hxy
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    have hr : Relation.ReflTransGen R u₀ y :=
      Relation.ReflTransGen.tail (Finset.mem_filter.mp hx).2 ⟨hne, hxy⟩
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hr⟩)
  have hback : ∀ x ∈ S, ∀ y, y ∉ S → T.rel y x := fun x hx y hy =>
    (hP.1 y x (fun h => hy (h ▸ hx))).mpr (hno_out x hx y hy)
  by_cases hS2 : 2 ≤ S.card
  · refine hP.2 S ⟨hS2, hS_lt, fun x hx y hy z hz => ?_⟩
    exact ⟨⟨fun h => (hno_out x hx z hz h).elim, fun h => (hno_out y hy z hz h).elim⟩,
      ⟨fun _ => hback y hy z hz, fun _ => hback x hx z hz⟩⟩
  · let Sc : Finset V := Finset.univ \ S
    have hSc_card : Sc.card = Fintype.card V - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    refine hP.2 Sc ⟨by omega, by omega, fun x hx y hy z hz => ?_⟩
    have hx' : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hy' : y ∉ S := (Finset.mem_sdiff.mp hy).2
    have hz' : z ∈ S := by
      by_contra hns; exact hz (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hns⟩)
    exact ⟨⟨fun _ => hback z hz' y hy', fun _ => hback z hz' x hx'⟩,
      ⟨fun h => (hno_out z hz' x hx' h).elim, fun h => (hno_out z hz' y hy' h).elim⟩⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.primeTournament_isStronglyConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms primeTournament_isStronglyConnected

open Classical in
/-- Helper: a non-strongly-connected tournament admits a sink module `S` (`1 ≤ |S| < |V|`), so an
`EulerFactT2Cert` on the induced sub-tournament on `S` lifts unconditionally to `(T, w)`. -/
private lemma nonSC_tournament_sink_module_cert {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (hnot : ¬ IsStronglyConnected T)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hIH : ∀ (S : Finset V), S.Nonempty → S.card < Fintype.card V →
      ∃ p : {x : V // x ∈ S} → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
        Nonempty (EulerFactT2Cert
          ⟨fun a b => T.rel a.1 b.1, fun a => T.refl a.1⟩ (fun x => w x.1) p)) :
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p) := by
  unfold IsStronglyConnected at hnot
  push Not at hnot
  obtain ⟨u₀, v₀, hno⟩ := hnot
  let R : V → V → Prop := fun x y => x ≠ y ∧ T.rel x y
  let S : Finset V := Finset.univ.filter (fun x => Relation.ReflTransGen R u₀ x)
  have hu₀ : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, Relation.ReflTransGen.refl⟩
  have hv₀ : v₀ ∉ S := fun h => hno (Finset.mem_filter.mp h).2
  have hS_lt : S.card < Fintype.card V := by
    have hlt : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq =>
      hv₀ (hEq ▸ Finset.mem_univ v₀)
    simpa [Finset.card_univ] using Finset.card_lt_card hlt
  have hno_out : ∀ x ∈ S, ∀ y, y ∉ S → ¬ T.rel x y := fun x hx y hy hxy =>
    hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      Relation.ReflTransGen.tail (Finset.mem_filter.mp hx).2 ⟨fun h => hy (h ▸ hx), hxy⟩⟩)
  have hback : ∀ x ∈ S, ∀ y, y ∉ S → T.rel y x := fun x hx y hy =>
    (hT y x (fun h => hy (h ▸ hx))).mpr (hno_out x hx y hy)
  let M : Bool → Type _ := fun b => match b with
    | true => {x : V // x ∈ S}
    | false => {x : V // x ∉ S}
  have : ∀ b : Bool, Fintype (M b) := fun b => by cases b <;> dsimp only [M] <;> infer_instance
  have : ∀ b : Bool, DecidableEq (M b) := fun b => by cases b <;> dsimp only [M] <;> infer_instance
  have : ∀ b : Bool, Nonempty (M b) := fun b => by
    cases b
    · exact ⟨⟨v₀, hv₀⟩⟩
    · exact ⟨⟨u₀, hu₀⟩⟩
  let TQ : ReflRel Bool := ⟨fun a b => a = false ∨ b = true, fun a => by cases a <;> simp⟩
  have hTQ : IsTournament TQ := by
    intro a b hab; cases a <;> cases b <;> simp [TQ] at hab ⊢
  let TM : ∀ b : Bool, ReflRel (M b) := fun b => match b with
    | true => ⟨fun x y => T.rel x.1 y.1, fun x => T.refl x.1⟩
    | false => ⟨fun x y => T.rel x.1 y.1, fun x => T.refl x.1⟩
  let e : (Σ b : Bool, M b) ≃ V :=
    { toFun := fun s => match s with
        | ⟨true, x⟩ => x.1
        | ⟨false, x⟩ => x.1
      invFun := fun x => if h : x ∈ S then ⟨true, ⟨x, h⟩⟩ else ⟨false, ⟨x, h⟩⟩
      left_inv := fun s => by
        rcases s with ⟨b, x⟩
        cases b
        · simp [x.2]
        · simp [x.2]
      right_inv := fun x => by by_cases hx : x ∈ S <;> simp [hx] }
  have he : ∀ a b : Σ b : Bool, M b, (lexTournament TQ TM).rel a b ↔ T.rel (e a) (e b) := by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    cases b₁ <;> cases b₂
    · simp [lexTournament, TM, e]
    · simp only [lexTournament, TQ, e, Bool.false_eq_true, ↓reduceDIte, true_or, true_iff]
      exact hback x₂.1 x₂.2 x₁.1 x₁.2
    · simp only [lexTournament, TQ, e, Bool.true_eq_false, Bool.false_eq_true, ↓reduceDIte,
        or_self, false_iff]
      exact hno_out x₁.1 x₁.2 x₂.1 x₂.2
    · simp [lexTournament, TM, e]
  let wS : (Σ b : Bool, M b) → ℝ := fun s => w (e s)
  let W : Bool → ℝ := fun b => ∑ x : M b, wS ⟨b, x⟩
  let pQ : Bool → ℝ := fun b => if b then 1 else 0
  have hW_nn : ∀ b : Bool, 0 ≤ W b := fun b => Finset.sum_nonneg fun x _ => hw (e ⟨b, x⟩)
  let cQ : EulerFactT2Cert TQ W pQ :=
    ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ => le_rfl, fun _ _ h => (h rfl).elim,
     fun _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ h => (h rfl).elim,
     fun i k _ => by
       simp only [Finset.sum_const_zero, zero_mul, ite_self, add_zero]
       exact mul_nonneg (by dsimp only [pQ]; split_ifs <;> norm_num) (hW_nn k),
     fun a b hab hnba => by
       cases a <;> cases b
       · exact (hab rfl).elim
       · simp [pQ]
       · exact (hnba (Or.inl rfl)).elim
       · exact (hab rfl).elim⟩
  obtain ⟨pS, hpS_nn, hpS_sum, ⟨certS⟩⟩ := eulerFactT2_lexProduct_closure TQ hTQ TM wS
    (fun s => hw (e s)) pQ (fun b => by dsimp only [pQ]; split_ifs <;> norm_num)
    (by simp [pQ]) cQ (fun b hb => by
      cases b
      · simp [pQ] at hb
      · convert hIH S ⟨u₀, hu₀⟩ hS_lt)
  refine ⟨fun v => pS (e.symm v), fun v => hpS_nn _, ?_,
    eulerFactT2Cert_of_equiv e.symm (fun u v => by simpa using (he (e.symm u) (e.symm v)).symm)
      (fun u => by simp [wS]) (fun _ => rfl) certS⟩
  rw [Equiv.sum_comp e.symm pS, hpS_sum]

open Classical in
/-- Helper: given any proper nontrivial module `M` (`2 ≤ |M| < |V|`) of a tournament `T`,
contracting `M` to a single vertex produces a quotient `Q` with `|Q| < |V|` and fibers `< |V|`,
lifting `EulerFactT2Cert`s from the smaller pieces unconditionally to `(T, w)`. -/
private lemma nonPrime_module_cert.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {M : Finset V}
    (hMod : IsProperNontrivialModule T M) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hIH_Q : ∀ (Q : Type u) [Fintype Q] [DecidableEq Q] [Nonempty Q] (TQ : ReflRel Q),
      IsTournament TQ → Fintype.card Q < Fintype.card V → ∀ wQ : Q → ℝ, (∀ q, 0 ≤ wQ q) →
        ∃ pQ : Q → ℝ, (∀ q, 0 ≤ pQ q) ∧ (∑ q, pQ q = 1) ∧ Nonempty (EulerFactT2Cert TQ wQ pQ))
    (hIH_M : ∃ pM : {x : V // x ∈ M} → ℝ, (∀ x, 0 ≤ pM x) ∧ (∑ x, pM x = 1) ∧
      Nonempty (EulerFactT2Cert ⟨fun a b => T.rel a.1 b.1, fun a => T.refl a.1⟩
        (fun x => w x.1) pM)) :
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p) := by
  obtain ⟨hM2, hMlt, hMmod⟩ := hMod
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  let Q : Type u := Option {x : V // x ∉ M}
  let F : Q → Type u := fun q => match q with
    | none => {x : V // x ∈ M}
    | some _ => PUnit.{u + 1}
  let : ∀ q : Q, Fintype (F q) := fun q => match q with
    | none => inferInstance
    | some _ => inferInstance
  let : ∀ q : Q, DecidableEq (F q) := fun q => match q with
    | none => inferInstance
    | some _ => inferInstance
  have : ∀ q : Q, Nonempty (F q) := fun q => by
    cases q
    · exact ⟨⟨m₀, hm₀⟩⟩
    · exact ⟨PUnit.unit⟩
  let TQ : ReflRel Q :=
    { rel := fun q₁ q₂ => match q₁, q₂ with
        | none, none => True
        | none, some y => T.rel m₀ y.1
        | some x, none => T.rel x.1 m₀
        | some x, some y => T.rel x.1 y.1
      refl := fun q => by cases q <;> simp [T.refl] }
  have hTQ : IsTournament TQ := by
    intro q₁ q₂ hne
    cases q₁ with
    | none =>
      cases q₂ with
      | none => exact (hne rfl).elim
      | some y => exact hT m₀ y.1 (fun h => y.2 (h ▸ hm₀))
    | some x =>
      cases q₂ with
      | none => exact hT x.1 m₀ (fun h => x.2 (h ▸ hm₀))
      | some y => exact hT x.1 y.1 (fun h => hne (by congr 1; exact Subtype.ext h))
  let TM : ∀ q : Q, ReflRel (F q) := fun q => match q with
    | none => ⟨fun a b => T.rel a.1 b.1, fun a => T.refl a.1⟩
    | some _ => ⟨fun _ _ => True, fun _ => trivial⟩
  let e : (Σ q : Q, F q) ≃ V :=
    { toFun := fun s => match s with
        | ⟨none, x⟩ => x.1
        | ⟨some x, PUnit.unit⟩ => x.1
      invFun := fun x => if h : x ∈ M then ⟨none, ⟨x, h⟩⟩ else ⟨some ⟨x, h⟩, PUnit.unit⟩
      left_inv := fun s => by
        rcases s with ⟨q, x⟩
        cases q with
        | none => simp [x.2]
        | some y => cases x; simp [y.2]
      right_inv := fun x => by by_cases hx : x ∈ M <;> simp [hx] }
  have he : ∀ a b : Σ q : Q, F q, (lexTournament TQ TM).rel a b ↔ T.rel (e a) (e b) := by
    rintro ⟨q₁, x₁⟩ ⟨q₂, x₂⟩
    cases q₁ with
    | none =>
      cases q₂ with
      | none => simp [lexTournament, TM, e]
      | some y =>
        cases x₂
        simp only [lexTournament, TQ, e, reduceCtorEq, ↓reduceDIte]
        exact (hMmod m₀ hm₀ x₁.1 x₁.2 y.1 y.2).1
    | some x =>
      cases q₂ with
      | none =>
        cases x₁
        simp only [lexTournament, TQ, e, reduceCtorEq, ↓reduceDIte]
        exact (hMmod m₀ hm₀ x₂.1 x₂.2 x.1 x.2).2
      | some y =>
        cases x₁; cases x₂
        by_cases hxy : some x = some y
        · cases hxy; simp [lexTournament, TM, e, T.refl]
        · simp [lexTournament, TQ, e, hxy]
  have hQcard : Fintype.card Q < Fintype.card V := by
    have hcomp : Fintype.card {x : V // x ∉ M} = (Finset.univ \ M).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp
    have hsdiff : (Finset.univ \ M).card = Fintype.card V - M.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]
    rw [Fintype.card_option, hcomp, hsdiff]; omega
  let wS : (Σ q : Q, F q) → ℝ := fun s => w (e s)
  let W : Q → ℝ := fun q => ∑ x : F q, wS ⟨q, x⟩
  obtain ⟨pQ, hpQ_nn, hpQ_sum, ⟨cQ⟩⟩ := hIH_Q Q TQ hTQ hQcard W
    (fun q => Finset.sum_nonneg fun x _ => hw (e ⟨q, x⟩))
  obtain ⟨pS, hpS_nn, hpS_sum, ⟨certS⟩⟩ := eulerFactT2_lexProduct_closure TQ hTQ TM wS
    (fun s => hw (e s)) pQ hpQ_nn hpQ_sum cQ (fun q _ => by
      cases q with
      | none => convert hIH_M
      | some y =>
        refine ⟨fun _ => 1, fun _ => by norm_num, by simp,
          ⟨⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ => le_rfl, fun _ _ h => (h rfl).elim,
            fun _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ h => (h rfl).elim,
            fun i k hnik => (hnik trivial).elim, fun a b hab _ => (hab rfl).elim⟩⟩⟩)
  refine ⟨fun v => pS (e.symm v), fun v => hpS_nn _, ?_,
    eulerFactT2Cert_of_equiv e.symm (fun u v => by simpa using (he (e.symm u) (e.symm v)).symm)
      (fun u => by simp [wS]) (fun _ => rfl) certS⟩
  rw [Equiv.sum_comp e.symm pS, hpS_sum]

/-- Modular rotation injectivity on `Fin L`. -/
private lemma fin_rot_inj {L : ℕ} (a : ℕ) {k₁ k₂ : Fin L}
    (h : (a + k₁.1) % L = (a + k₂.1) % L) : k₁ = k₂ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; exact k₁.elim0)
  let r := a % L
  have hr : r < L := Nat.mod_lt a hL
  have hk1 : k₁.1 < L := k₁.2
  have hk2 : k₂.1 < L := k₂.2
  have heq : (r + k₁.1) % L = (r + k₂.1) % L := by
    have h1 : (a + k₁.1) % L = (r + k₁.1) % L := by
      simp only [r, Nat.mod_add_mod]
    have h2 : (a + k₂.1) % L = (r + k₂.1) % L := by
      simp only [r, Nat.mod_add_mod]
    rw [← h1, ← h2]; exact h
  by_cases h1 : r + k₁.1 < L <;> by_cases h2 : r + k₂.1 < L
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    exact Fin.ext (by omega)

/-- In any strongly connected relation, every nonempty proper `S` has an outgoing strict arc. -/
private lemma sc_cut_arc {V : Type*} [Fintype V] [DecidableEq V] {T : ReflRel V}
    (hSC : IsStronglyConnected T) {S : Finset V} (hSne : S.Nonempty)
    (hScne : (Finset.univ \ S).Nonempty) :
    ∃ u ∈ S, ∃ v, v ∉ S ∧ u ≠ v ∧ T.rel u v := by
  obtain ⟨a, ha⟩ := hSne
  obtain ⟨b, hb⟩ := hScne
  have hb' : b ∉ S := (Finset.mem_sdiff.mp hb).2
  have hpath := hSC a b
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hb' ha).elim
  | @head x y hxy _ ih =>
    by_cases hy : y ∈ S
    · exact ih hy
    · exact ⟨x, ha, y, hy, hxy.1, hxy.2⟩

open Classical in
/-- Every strongly connected tournament on `|V| ≥ 3` vertices contains a directed 3-cycle. -/
private lemma sc_card_ge_three_has_c3 {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) (hSC : IsStronglyConnected T)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ cyc : Fin 3 ↪ V, ∀ i : Fin 3, T.rel (cyc i) (cyc (finNext i)) := by
  classical
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hne_c : (Finset.univ \ ({v₀} : Finset V)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]
    omega
  obtain ⟨u, hu, w, hw, huw, hTuw⟩ := sc_cut_arc hSC hne_c
    (by simp : (Finset.univ \ (Finset.univ \ ({v₀} : Finset V))).Nonempty)
  have hw0 : w = v₀ := by
    by_contra hne; exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hne]⟩)
  subst w
  have hu_ne : u ≠ v₀ := by
    intro h; exact (Finset.mem_sdiff.mp hu).2 (by simp [h])
  let S : Finset V := insert v₀ (strictOut T.rel v₀)
  have hu_notS : u ∉ S := by
    intro hmem; simp only [S, Finset.mem_insert, strictOut, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with rfl | ⟨_, h0u⟩
    · exact hu_ne rfl
    · exact (hT u v₀ hu_ne).mp hTuw h0u
  obtain ⟨a, haS, k, hkS, hak, hTak⟩ := sc_cut_arc hSC ⟨v₀, Finset.mem_insert_self _ _⟩
    ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notS⟩⟩
  have ha_ne : a ≠ v₀ := by
    rintro rfl
    exact hkS (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, hak.symm, hTak⟩))
  have ha_out : T.rel v₀ a := by
    simp only [Finset.mem_insert, strictOut, Finset.mem_filter, Finset.mem_univ, true_and] at haS
    exact (haS.resolve_left ha_ne).2
  have hk_ne : k ≠ v₀ := fun h => hkS (h ▸ Finset.mem_insert_self _ _)
  have hk_in : T.rel k v₀ := by
    refine (hT k v₀ hk_ne).mpr fun h0k => hkS ?_
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne, h0k⟩)
  let f : Fin 3 → V := fun i => if i = 0 then v₀ else if i = 1 then a else k
  have hf_inj : Function.Injective f := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
    | 0, _, 1, _ => exact (ha_ne heq.symm).elim
    | 0, _, 2, _ => exact (hk_ne heq.symm).elim
    | 1, _, 0, _ => exact (ha_ne heq).elim
    | 1, _, 2, _ => exact (hak heq).elim
    | 2, _, 0, _ => exact (hk_ne heq).elim
    | 2, _, 1, _ => exact (hak heq.symm).elim
  refine ⟨⟨f, hf_inj⟩, fun ⟨i, hi⟩ => ?_⟩
  match i, hi with
  | 0, _ => simpa [f, finNext] using ha_out
  | 1, _ => simpa [f, finNext] using hTak
  | 2, _ => simpa [f, finNext] using hk_in

open Classical in
/-- Camion cycle-extension step: any non-Hamiltonian directed cycle of length `L ≥ 3` in a
strongly connected tournament extends to a strictly longer directed cycle. -/
private lemma sc_tourn_extend_cycle {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) (hSC : IsStronglyConnected T)
    {L : ℕ} (hL3 : 3 ≤ L) (hLlt : L < Fintype.card V)
    (cyc : Fin L ↪ V) (harc : ∀ i : Fin L, T.rel (cyc i) (cyc (finNext i))) :
    ∃ L' : ℕ, L < L' ∧ L' ≤ Fintype.card V ∧
      ∃ cyc' : Fin L' ↪ V, ∀ i : Fin L', T.rel (cyc' i) (cyc' (finNext i)) := by
  classical
  have hLpos : 0 < L := by omega
  let C : Finset V := Finset.univ.image cyc
  have hCcard : C.card = L := by
    rw [Finset.card_image_of_injective _ cyc.injective, Finset.card_univ, Fintype.card_fin]
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hCcne : (Finset.univ \ C).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
    omega
  by_cases hcase1 : ∃ x : V, x ∉ C ∧ (∃ i : Fin L, T.rel (cyc i) x) ∧
      (∃ j : Fin L, T.rel x (cyc j))
  · obtain ⟨x, hxC, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hcase1
    have hx_ne : ∀ k : Fin L, x ≠ cyc k := fun k h =>
      hxC (Finset.mem_image.mpr ⟨k, by simp, h.symm⟩)
    have hex_i : ∃ i : Fin L, T.rel (cyc i) x ∧ T.rel x (cyc (finNext i)) := by
      by_contra hno
      push Not at hno
      have hstep : ∀ i : Fin L, T.rel (cyc i) x → T.rel (cyc (finNext i)) x := fun i hi =>
        (hT (cyc (finNext i)) x (hx_ne (finNext i)).symm).mpr (hno i hi)
      have hall_n : ∀ n : ℕ, T.rel (cyc ⟨(i₀.1 + n) % L, Nat.mod_lt _ hLpos⟩) x := by
        intro n
        induction n with
        | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hi₀
        | succ n ih =>
          have hnxt := hstep ⟨(i₀.1 + n) % L, Nat.mod_lt _ hLpos⟩ ih
          have hidx : finNext (⟨(i₀.1 + n) % L, Nat.mod_lt _ hLpos⟩ : Fin L) =
              ⟨(i₀.1 + (n + 1)) % L, Nat.mod_lt _ hLpos⟩ := by
            ext; simp only [finNext]; rw [← Nat.add_assoc, Nat.mod_add_mod]
          rwa [hidx] at hnxt
      have hreach := hall_n (j₀.1 + L - i₀.1)
      have hmod : (i₀.1 + (j₀.1 + L - i₀.1)) % L = j₀.1 := by
        have h1 : i₀.1 + (j₀.1 + L - i₀.1) = j₀.1 + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
      have hjEq : (⟨(i₀.1 + (j₀.1 + L - i₀.1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = j₀ :=
        Fin.ext hmod
      rw [hjEq] at hreach
      exact (hT x (cyc j₀) (hx_ne j₀)).mp hj₀ hreach
    obtain ⟨i, hix, hxn⟩ := hex_i
    let rcyc : Fin L → V := fun k => cyc ⟨(i.1 + 1 + k.1) % L, Nat.mod_lt _ hLpos⟩
    have hrcyc_inj : Function.Injective rcyc := fun k₁ k₂ h =>
      fin_rot_inj (i.1 + 1) (congrArg (Fin.val : Fin L → ℕ) (cyc.injective h))
    have hrcyc_mem : ∀ k : Fin L, rcyc k ∈ C := fun k =>
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    let f : Fin (L + 1) → V := fun k => if hk : k.1 < L then rcyc ⟨k.1, hk⟩ else x
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2
      · have hEq : (⟨k₁.1, h1⟩ : Fin L) = ⟨k₂.1, h2⟩ := hrcyc_inj heq
        exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hEq)
      · exact (hxC (heq ▸ hrcyc_mem ⟨k₁.1, h1⟩)).elim
      · exact (hxC (heq.symm ▸ hrcyc_mem ⟨k₂.1, h2⟩)).elim
      · exact Fin.ext (by omega)
    refine ⟨L + 1, by omega, by omega, ⟨f, hf_inj⟩, fun k => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    by_cases hk1 : k.1 + 1 < L
    · have hkL : k.1 < L := by omega
      have hnxt : (finNext k).1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : f k = rcyc ⟨k.1, hkL⟩ := by simp [f, hkL]
      have h2 : f (finNext k) = rcyc ⟨k.1 + 1, hk1⟩ := by simp [f, hnxt, hk1]
      rw [h1, h2]
      have hidx : finNext (⟨(i.1 + 1 + k.1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) =
          ⟨(i.1 + 1 + (k.1 + 1)) % L, Nat.mod_lt _ hLpos⟩ := by
        ext; simp only [finNext]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa [rcyc, hidx] using harc ⟨(i.1 + 1 + k.1) % L, Nat.mod_lt _ hLpos⟩
    · by_cases hkL : k.1 < L
      · have hnxt : (finNext k).1 = L := by
          simp only [finNext]; rw [show k.1 + 1 = L by omega, Nat.mod_eq_of_lt (by omega)]
        have h1 : f k = cyc i := by
          simp only [f, hkL, ↓reduceDIte, rcyc]
          congr 1; apply Fin.ext; dsimp only
          rw [show i.1 + 1 + k.1 = i.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have h2 : f (finNext k) = x := by simp [f, hnxt]
        rw [h1, h2]; exact hix
      · have hnxt : (finNext k).1 = 0 := by
          simp only [finNext]; rw [show k.1 + 1 = L + 1 by omega, Nat.mod_self]
        have h1 : f k = x := by simp [f, hkL]
        have h2 : f (finNext k) = cyc (finNext i) := by
          dsimp only [f]; rw [dite_eq_left (by omega)]
          dsimp only [rcyc]; congr 1; apply Fin.ext; dsimp only
          rw [hnxt, add_zero]; rfl
        rw [h1, h2]; exact hxn
  · push Not at hcase1
    have hsplit : ∀ x : V, x ∉ C →
        (∀ i : Fin L, T.rel (cyc i) x) ∨ (∀ i : Fin L, T.rel x (cyc i)) := by
      intro x hxC
      have hx_ne : ∀ k : Fin L, x ≠ cyc k := fun k h =>
        hxC (Finset.mem_image.mpr ⟨k, by simp, h.symm⟩)
      by_cases h0 : T.rel (cyc ⟨0, hLpos⟩) x
      · left; intro j
        exact (hT (cyc j) x (hx_ne j).symm).mpr (hcase1 x hxC ⟨⟨0, hLpos⟩, h0⟩ j)
      · right; intro j
        have hx0 : T.rel x (cyc ⟨0, hLpos⟩) := (hT x (cyc ⟨0, hLpos⟩) (hx_ne ⟨0, hLpos⟩)).mpr h0
        by_contra hnj
        exact hcase1 x hxC ⟨j, (hT (cyc j) x (hx_ne j).symm).mpr hnj⟩ ⟨0, hLpos⟩ hx0
    let Rin : Finset V := Finset.univ.filter (fun x => x ∉ C ∧ ∀ i : Fin L, T.rel (cyc i) x)
    let Rout : Finset V := Finset.univ.filter (fun x => x ∉ C ∧ ∀ i : Fin L, T.rel x (cyc i))
    have hRout_ne : Rout.Nonempty := by
      obtain ⟨y, hy, v, hv, hyv, hTyv⟩ := sc_cut_arc hSC hCcne
        (by
          obtain ⟨c, hc⟩ := hCne
          exact ⟨c, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ c, fun h => (Finset.mem_sdiff.mp h).2 hc⟩⟩)
      have hyC : y ∉ C := (Finset.mem_sdiff.mp hy).2
      have hvC : v ∈ C := by
        by_contra hnv; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnv⟩)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC
      rcases hsplit y hyC with hin | hout
      · exact ((hT y (cyc j) hyv).mp hTyv (hin j)).elim
      · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyC, hout⟩⟩
    have hCRin_ne : (C ∪ Rin).Nonempty := hCne.mono Finset.subset_union_left
    have hCRin_cne : (Finset.univ \ (C ∪ Rin)).Nonempty := by
      obtain ⟨y, hy⟩ := hRout_ne
      obtain ⟨hyC, hyAll⟩ := (Finset.mem_filter.mp hy).2
      refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hmem => ?_⟩⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hyC h1
      · have h0 := (Finset.mem_filter.mp h2).2.2 ⟨0, hLpos⟩
        have hne : y ≠ cyc ⟨0, hLpos⟩ := fun h => hyC (Finset.mem_image.mpr ⟨_, by simp, h.symm⟩)
        exact (hT y (cyc ⟨0, hLpos⟩) hne).mp (hyAll ⟨0, hLpos⟩) h0
    obtain ⟨a, haCR, b, hbCR, hab, hTab⟩ := sc_cut_arc hSC hCRin_ne hCRin_cne
    have hbC : b ∉ C := fun h => hbCR (Finset.mem_union_left _ h)
    have hb_out : ∀ i : Fin L, T.rel b (cyc i) := by
      rcases hsplit b hbC with hin | hout
      · exact (hbCR (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbC, hin⟩))).elim
      · exact hout
    have ha_notC : a ∉ C := by
      intro haC
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haC
      exact (hT (cyc i) b hab).mp hTab (hb_out i)
    have ha_in : ∀ i : Fin L, T.rel (cyc i) a :=
      (Finset.mem_filter.mp ((Finset.mem_union.mp haCR).resolve_left ha_notC)).2.2
    have hL2 : L + 2 ≤ Fintype.card V := by
      have hab_sub : ({a, b} : Finset V) ⊆ Finset.univ \ C := fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with hta | htb
        · rw [hta]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_notC⟩
        · rw [htb]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbC⟩
      have hcard2 : 2 ≤ (Finset.univ \ C).card := by
        calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
          _ ≤ (Finset.univ \ C).card := Finset.card_le_card hab_sub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, hCcard] at hcard2
      omega
    let f : Fin (L + 2) → V := fun k =>
      if hk : k.1 < L then cyc ⟨k.1, hk⟩ else if k.1 = L then a else b
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      dsimp only [f] at heq
      split_ifs at heq with h1 h2 h2 h3 h2 h3 h3
      · have hEq : (⟨k₁.1, h1⟩ : Fin L) = ⟨k₂.1, h2⟩ := cyc.injective heq
        exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hEq)
      · exact (ha_notC (heq ▸ Finset.mem_image.mpr ⟨_, by simp, rfl⟩)).elim
      · exact (hbC (heq ▸ Finset.mem_image.mpr ⟨_, by simp, rfl⟩)).elim
      · exact (ha_notC (heq.symm ▸ Finset.mem_image.mpr ⟨_, by simp, rfl⟩)).elim
      · exact Fin.ext (by omega)
      · exact (hab heq).elim
      · exact (hbC (heq.symm ▸ Finset.mem_image.mpr ⟨_, by simp, rfl⟩)).elim
      · exact (hab heq.symm).elim
      · exact Fin.ext (by omega)
    refine ⟨L + 2, by omega, hL2, ⟨f, hf_inj⟩, fun k => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    by_cases hk1 : k.1 + 1 < L
    · have hkL : k.1 < L := by omega
      have hnxt : (finNext k).1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : f k = cyc ⟨k.1, hkL⟩ := by simp [f, hkL]
      have h2 : f (finNext k) = cyc ⟨k.1 + 1, hk1⟩ := by simp [f, hnxt, hk1]
      rw [h1, h2]
      have hidx : finNext (⟨k.1, hkL⟩ : Fin L) = ⟨k.1 + 1, hk1⟩ := by
        ext; simp only [finNext]; exact Nat.mod_eq_of_lt hk1
      simpa [hidx] using harc ⟨k.1, hkL⟩
    · by_cases hkL : k.1 < L
      · have hnxt : (finNext k).1 = L := by
          simp only [finNext]; rw [show k.1 + 1 = L by omega, Nat.mod_eq_of_lt (by omega)]
        have h1 : f k = cyc ⟨k.1, hkL⟩ := by simp [f, hkL]
        have h2 : f (finNext k) = a := by simp [f, hnxt]
        rw [h1, h2]; exact ha_in ⟨k.1, hkL⟩
      · by_cases hkeq : k.1 = L
        · have hnxt : (finNext k).1 = L + 1 := by
            simp only [finNext]; rw [show k.1 + 1 = L + 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have h1 : f k = a := by simp [f, hkeq]
          have h2 : f (finNext k) = b := by simp [f, hnxt]
          rw [h1, h2]; exact hTab
        · have hnxt : (finNext k).1 = 0 := by
            simp only [finNext]; rw [show k.1 + 1 = L + 2 by omega, Nat.mod_self]
          have h1 : f k = b := by simp [f, hkL, hkeq]
          have h2 : f (finNext k) = cyc ⟨0, hLpos⟩ := by simp [f, hnxt, hLpos]
          rw [h1, h2]; exact hb_out ⟨0, hLpos⟩

/-- **Camion's Theorem (`stronglyConnected_tourn_has_hamCycle`):** every strongly connected finite
tournament on `|V| ≥ 3` vertices admits a directed Hamiltonian cycle `e : Fin |V| ≃ V`. -/
theorem stronglyConnected_tourn_has_hamCycle {V : Type*} [Fintype V]
    {T : ReflRel V} (hT : IsTournament T) (hSC : IsStronglyConnected T)
    (hcard : 3 ≤ Fintype.card V) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V), T.rel (e i) (e (finNext i)) := by
  classical
  have haux : ∀ d : ℕ, ∀ L : ℕ, 3 ≤ L → L ≤ Fintype.card V → Fintype.card V - L = d →
      (∃ cyc : Fin L ↪ V, ∀ i : Fin L, T.rel (cyc i) (cyc (finNext i))) →
      ∃ cyc : Fin (Fintype.card V) ↪ V,
        ∀ i : Fin (Fintype.card V), T.rel (cyc i) (cyc (finNext i)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro L hL3 hLle hd ⟨cyc, harc⟩
      by_cases hEq : L = Fintype.card V
      · subst hEq; exact ⟨cyc, harc⟩
      · obtain ⟨L', hLL', hL'le, cyc', harc'⟩ :=
          sc_tourn_extend_cycle hT hSC hL3 (by omega) cyc harc
        exact ih (Fintype.card V - L') (by omega) L' (by omega) hL'le rfl ⟨cyc', harc'⟩
  obtain ⟨cyc0, harc0⟩ := sc_card_ge_three_has_c3 hT hSC hcard
  obtain ⟨cyc, harc⟩ := haux (Fintype.card V - 3) 3 (le_rfl) hcard rfl ⟨cyc0, harc0⟩
  have hbij : Function.Bijective cyc :=
    (Fintype.bijective_iff_injective_and_card cyc).mpr
      ⟨cyc.injective, by rw [Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective cyc hbij, harc⟩

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.stronglyConnected_tourn_has_hamCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyConnected_tourn_has_hamCycle

/-- Bit index in `{0..8}` of each non-Hamiltonian chord `(u, v)` (`u < v`) on `Fin 6`. -/
private def chordBit6 (u v : ℕ) : ℕ :=
  if u = 0 then v - 2
  else if u = 1 then v
  else if u = 2 then v + 2
  else 8

/-- Boolean adjacency matrix of the 6-vertex tournament with Hamiltonian cycle `0→1→2→3→4→5→0`
and chord orientation mask `m : Fin 512`. -/
private def maskAdj6 (m : Fin 512) (u v : Fin 6) : Bool :=
  if u.1 = v.1 then true
  else if u.1 < v.1 then
    if v.1 = u.1 + 1 then true
    else if u.1 = 0 ∧ v.1 = 5 then false
    else Nat.testBit m.1 (chordBit6 u.1 v.1)
  else
    if u.1 = v.1 + 1 then false
    else if v.1 = 0 ∧ u.1 = 5 then true
    else !Nat.testBit m.1 (chordBit6 v.1 u.1)

/-- Reflexive relation on `Fin 6` corresponding to chord mask `m : Fin 512`. -/
private def maskRel6 (m : Fin 512) : ReflRel (Fin 6) where
  rel u v := maskAdj6 m u v = true
  refl u := by simp [maskAdj6]

private lemma maskRel6_isTournament (m : Fin 512) : IsTournament (maskRel6 m) := by
  intro u v huv
  have hne : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
  by_cases hlt : u.1 < v.1
  · have hng : ¬ v.1 < u.1 := by omega
    simp only [maskRel6, maskAdj6, hne, hne.symm, hlt, hng, ↓reduceIte]
    split_ifs <;> simp
  · have hgt : v.1 < u.1 := by omega
    simp only [maskRel6, maskAdj6, hne, hne.symm, hlt, hgt, ↓reduceIte]
    split_ifs <;> simp

/-- Encode the 9 chord orientations of a Boolean adjacency predicate on `Fin 6` into `Fin 512`. -/
private def maskOf6 (adj : Fin 6 → Fin 6 → Bool) : Fin 512 :=
  let bit (c : Bool) (k : ℕ) : ℕ := if c then 1 <<< k else 0
  ⟨(bit (adj 0 2) 0 ||| bit (adj 0 3) 1 ||| bit (adj 0 4) 2 |||
    bit (adj 1 3) 3 ||| bit (adj 1 4) 4 ||| bit (adj 1 5) 5 |||
    bit (adj 2 4) 6 ||| bit (adj 2 5) 7 ||| bit (adj 3 5) 8) % 512,
   Nat.mod_lt _ (by decide)⟩

private lemma maskOf6_testBit (adj : Fin 6 → Fin 6 → Bool) :
    Nat.testBit (maskOf6 adj).1 0 = adj 0 2 ∧
    Nat.testBit (maskOf6 adj).1 1 = adj 0 3 ∧
    Nat.testBit (maskOf6 adj).1 2 = adj 0 4 ∧
    Nat.testBit (maskOf6 adj).1 3 = adj 1 3 ∧
    Nat.testBit (maskOf6 adj).1 4 = adj 1 4 ∧
    Nat.testBit (maskOf6 adj).1 5 = adj 1 5 ∧
    Nat.testBit (maskOf6 adj).1 6 = adj 2 4 ∧
    Nat.testBit (maskOf6 adj).1 7 = adj 2 5 ∧
    Nat.testBit (maskOf6 adj).1 8 = adj 3 5 := by
  have haux : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool),
      let bit (c : Bool) (k : ℕ) : ℕ := if c then 1 <<< k else 0
      let n := (bit b0 0 ||| bit b1 1 ||| bit b2 2 ||| bit b3 3 ||| bit b4 4 |||
        bit b5 5 ||| bit b6 6 ||| bit b7 7 ||| bit b8 8) % 512
      Nat.testBit n 0 = b0 ∧ Nat.testBit n 1 = b1 ∧ Nat.testBit n 2 = b2 ∧
      Nat.testBit n 3 = b3 ∧ Nat.testBit n 4 = b4 ∧ Nat.testBit n 5 = b5 ∧
      Nat.testBit n 6 = b6 ∧ Nat.testBit n 7 = b7 ∧ Nat.testBit n 8 = b8 := by
    decide
  exact haux _ _ _ _ _ _ _ _ _

/-- Recover any Hamiltonian 6-vertex tournament's adjacency matrix from `maskOf6`. -/
private lemma maskAdj6_maskOf6 {adj : Fin 6 → Fin 6 → Bool}
    (hrefl : ∀ u, adj u u = true)
    (htourn : ∀ u v : Fin 6, u ≠ v → adj v u = !adj u v)
    (hham : ∀ i : Fin 6, adj i (finNext i) = true) :
    ∀ u v : Fin 6, maskAdj6 (maskOf6 adj) u v = adj u v := by
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := maskOf6_testBit adj
  have h01 : adj 0 1 = true := hham 0
  have h12 : adj 1 2 = true := hham 1
  have h23 : adj 2 3 = true := hham 2
  have h34 : adj 3 4 = true := hham 3
  have h45 : adj 4 5 = true := hham 4
  have h50 : adj 5 0 = true := hham 5
  have h05 : adj 0 5 = false := by rw [htourn 5 0 (by decide), h50]; rfl
  have h10 : adj 1 0 = false := by rw [htourn 0 1 (by decide), h01]; rfl
  have h21 : adj 2 1 = false := by rw [htourn 1 2 (by decide), h12]; rfl
  have h32 : adj 3 2 = false := by rw [htourn 2 3 (by decide), h23]; rfl
  have h43 : adj 4 3 = false := by rw [htourn 3 4 (by decide), h34]; rfl
  have h54 : adj 5 4 = false := by rw [htourn 4 5 (by decide), h45]; rfl
  refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [maskAdj6, chordBit6]
    first
      | (simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hrefl,
          h01, h12, h23, h34, h45, h50, h05, h10, h21, h32, h43, h54]; done)
      | (rw [htourn _ _ (by decide)]
         simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8])

/-- Cyclic shift `u ↦ u + k` on `Fin 6`. -/
private def rot6 (k u : Fin 6) : Fin 6 :=
  ⟨(u.1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩

/-- Chord mask obtained by cyclically shifting vertices of `maskAdj6 m` by `k : Fin 6`. -/
private def rotMask6 (m : Fin 512) (k : Fin 6) : Fin 512 :=
  maskOf6 (fun u v => maskAdj6 m (rot6 k u) (rot6 k v))

/-- Predicate asserting `m : Fin 512` is minimal among its 6 cyclic rotations. -/
private def isCycMin6 (m : Fin 512) : Bool :=
  decide (∀ k : Fin 6, m.1 ≤ (rotMask6 m k).1)

/-- The 4 canonical prime non-`D_sink` 6-tournaments (`REM#0`, `REM#1`, `REM#2`, `obs6^op`). -/
private def remAdj : Fin 4 → Fin 6 → Fin 6 → Bool
  | 0 => rem0Adj
  | 1 => rem1Adj
  | 2 => rem2Adj
  | 3 => obs6opAdj

/-- Structural certificate type classifying all 88 cyclic-minimal SC 6-tournaments. -/
private inductive Cert6 where
  | cyc3 (a b c : Fin 6) : Cert6
  | cyc5 (a b c d e : Fin 6) : Cert6
  | mod (bmask : ℕ) : Cert6
  | iso (r : Fin 4) (p0 p1 p2 p3 p4 p5 : Fin 6) : Cert6

/-- Lookup permutation induced by the 6 image values in `Cert6.iso`. -/
private def perm6Of (p0 p1 p2 p3 p4 p5 : Fin 6) : Fin 6 → Fin 6
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5

/-- Exact 88-entry classification table for all cyclic-minimal `m : Fin 512`. -/
private def certTable6 (m : Fin 512) : Option Cert6 :=
  match m.1 with
  | 0 => some (.cyc3 0 1 2)
  | 1 => some (.mod 3)
  | 2 => some (.cyc3 1 2 3)
  | 3 => some (.mod 33)
  | 4 => some (.mod 9)
  | 5 => some (.cyc3 1 2 3)
  | 6 => some (.mod 9)
  | 8 => some (.cyc3 0 1 3)
  | 9 => some (.mod 6)
  | 10 => some (.mod 7)
  | 11 => some (.mod 3)
  | 12 => some (.cyc5 0 1 3 4 2)
  | 13 => some (.mod 6)
  | 14 => some (.cyc3 2 3 4)
  | 16 => some (.cyc3 0 1 2)
  | 17 => some (.iso 0 0 1 2 3 4 5)
  | 18 => some (.cyc5 0 1 2 3 4)
  | 19 => some (.mod 33)
  | 20 => some (.mod 9)
  | 21 => some (.mod 3)
  | 22 => some (.mod 9)
  | 24 => some (.iso 0 2 3 0 1 4 5)
  | 25 => some (.cyc3 0 2 3)
  | 26 => some (.cyc3 0 3 4)
  | 27 => some (.mod 33)
  | 28 => some (.cyc3 0 4 2)
  | 29 => some (.cyc3 2 3 4)
  | 30 => some (.cyc3 2 3 4)
  | 36 => some (.mod 9)
  | 37 => some (.mod 18)
  | 40 => some (.mod 36)
  | 41 => some (.cyc3 0 2 3)
  | 42 => some (.mod 36)
  | 43 => some (.mod 35)
  | 44 => some (.mod 36)
  | 45 => some (.cyc3 2 3 4)
  | 48 => some (.mod 36)
  | 49 => some (.iso 1 0 1 2 3 4 5)
  | 50 => some (.mod 36)
  | 51 => some (.cyc3 2 3 4)
  | 52 => some (.mod 9)
  | 56 => some (.mod 36)
  | 57 => some (.cyc3 0 2 3)
  | 58 => some (.mod 36)
  | 59 => some (.cyc3 2 3 4)
  | 65 => some (.mod 3)
  | 66 => some (.iso 0 0 2 3 1 4 5)
  | 67 => some (.mod 33)
  | 69 => some (.cyc3 1 2 4)
  | 72 => some (.mod 12)
  | 73 => some (.cyc5 0 2 4 1 3)
  | 74 => some (.cyc3 1 3 4)
  | 75 => some (.mod 3)
  | 76 => some (.mod 12)
  | 77 => some (.cyc3 1 3 4)
  | 81 => some (.cyc3 0 2 4)
  | 82 => some (.cyc3 0 1 4)
  | 83 => some (.mod 14)
  | 85 => some (.mod 3)
  | 88 => some (.mod 12)
  | 89 => some (.mod 6)
  | 90 => some (.cyc3 0 3 4)
  | 91 => some (.mod 6)
  | 92 => some (.mod 12)
  | 93 => some (.mod 6)
  | 97 => some (.iso 2 0 1 2 3 4 5)
  | 98 => some (.iso 2 0 2 4 1 5 3)
  | 99 => some (.iso 3 0 1 2 3 4 5)
  | 101 => some (.iso 3 0 3 1 5 2 4)
  | 104 => some (.mod 12)
  | 105 => some (.iso 3 1 5 2 3 4 0)
  | 106 => some (.iso 1 0 1 5 2 3 4)
  | 107 => some (.mod 12)
  | 108 => some (.mod 12)
  | 109 => some (.iso 2 5 3 0 1 2 4)
  | 113 => some (.cyc3 0 2 4)
  | 147 => some (.iso 3 0 3 1 2 4 5)
  | 153 => some (.cyc3 0 2 3)
  | 155 => some (.iso 1 4 5 0 2 3 1)
  | 195 => some (.iso 1 5 2 3 0 1 4)
  | 201 => some (.iso 3 2 3 4 1 5 0)
  | 203 => some (.mod 3)
  | 211 => some (.iso 2 4 1 5 0 2 3)
  | 217 => some (.iso 2 2 3 4 0 1 5)
  | 219 => some (.cyc3 0 3 4)
  | 227 => some (.cyc3 1 5 3)
  | 329 => some (.mod 33)
  | 345 => some (.mod 6)
  | _ => none

/-- Decidable check that `(u, v)` is a `D_sink` arc of `maskAdj6 m`. -/
private def checkDSinkArc6 (m : Fin 512) (u v : Fin 6) : Bool :=
  decide (u ≠ v ∧ maskAdj6 m u v = true ∧
    ∀ x : Fin 6, x ≠ u → x ≠ v → maskAdj6 m u x = true → maskAdj6 m v x = false)

/-- Decidable verifier for a `Cert6` entry on chord mask `m : Fin 512`. -/
private def checkCert6 (m : Fin 512) : Bool :=
  match certTable6 m with
  | none => false
  | some (.cyc3 a b c) =>
      decide (a ≠ b ∧ a ≠ c ∧ b ≠ c) &&
      checkDSinkArc6 m a b && checkDSinkArc6 m b c && checkDSinkArc6 m c a
  | some (.cyc5 a b c d e) =>
      decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
        c ≠ d ∧ c ≠ e ∧ d ≠ e) &&
      checkDSinkArc6 m a b && checkDSinkArc6 m b c && checkDSinkArc6 m c d &&
      checkDSinkArc6 m d e && checkDSinkArc6 m e a
  | some (.mod bmask) =>
      let M := Finset.univ.filter (fun x : Fin 6 => Nat.testBit bmask x.1 = true)
      decide (2 ≤ M.card ∧ M.card < 6 ∧
        ∀ x y z : Fin 6, Nat.testBit bmask x.1 = true → Nat.testBit bmask y.1 = true →
          Nat.testBit bmask z.1 = false → maskAdj6 m x z = maskAdj6 m y z)
  | some (.iso r p0 p1 p2 p3 p4 p5) =>
      let p := perm6Of p0 p1 p2 p3 p4 p5
      decide ((∀ u v : Fin 6, p u = p v → u = v) ∧
        ∀ u v : Fin 6, maskAdj6 m u v = remAdj r (p u) (p v))

/-- Grid-factored (`16 × 32`) kernel-decided verification of all 88 cyclic-minimal strongly
connected 6-tournaments across `Fin 512` (keeps kernel recursion depth ≤ 48). -/
private lemma checkCert6_grid :
    ∀ (hi : Fin 16) (lo : Fin 32),
      let m : Fin 512 := ⟨hi.1 * 32 + lo.1, by omega⟩
      isCycMin6 m = true → checkCert6 m = true := by
  decide

private lemma checkCert6_all (m : Fin 512) (h : isCycMin6 m = true) :
    checkCert6 m = true := by
  have hgrid := checkCert6_grid ⟨m.1 / 32, by omega⟩ ⟨m.1 % 32, Nat.mod_lt _ (by decide)⟩
  have hm : (⟨(m.1 / 32) * 32 + m.1 % 32, by omega⟩ : Fin 512) = m := by
    ext; dsimp only; omega
  rw [hm] at hgrid
  exact hgrid h

open Classical in
/-- Soundness: every cyclic-minimal strongly connected 6-tournament `maskRel6 m` admits an exact
`EulerFactT2Cert` for ALL nonnegative real weights `w : Fin 6 → ℝ`. -/
private lemma maskRel6_cycMin_eulerFactT2 (m : Fin 512) (hmin : isCycMin6 m = true)
    {w : Fin 6 → ℝ} (hw : ∀ i : Fin 6, 0 ≤ w i) :
    ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      Nonempty (EulerFactT2Cert (maskRel6 m) w p) := by
  have hchk := checkCert6_all m hmin
  unfold checkCert6 at hchk
  cases htab : certTable6 m with
  | none => rw [htab] at hchk; exact Bool.noConfusion hchk
  | some c =>
    rw [htab] at hchk
    cases c with
    | cyc3 a b c =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨hdst, hab⟩, hbc⟩, hca⟩ := hchk
      obtain ⟨h_ab, h_ac, h_bc⟩ := of_decide_eq_true hdst
      obtain ⟨_, harc1, hds1⟩ := of_decide_eq_true hab
      obtain ⟨_, harc2, hds2⟩ := of_decide_eq_true hbc
      obtain ⟨_, harc3, hds3⟩ := of_decide_eq_true hca
      let f : Fin 3 → Fin 6 := fun i => match i.1 with | 0 => a | 1 => b | _ => c
      have hfinj : Function.Injective f := by
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        match i, hi, j, hj with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => rfl
        | 0, _, 1, _ => exact (h_ab heq).elim
        | 0, _, 2, _ => exact (h_ac heq).elim
        | 1, _, 0, _ => exact (h_ab heq.symm).elim
        | 1, _, 2, _ => exact (h_bc heq).elim
        | 2, _, 0, _ => exact (h_ac heq.symm).elim
        | 2, _, 1, _ => exact (h_bc heq.symm).elim
      refine sinkArcCycle_weighted_eulerFactT2 (maskRel6_isTournament m) hw (L := 3) (by omega)
        ⟨f, hfinj⟩ (fun ⟨i, hi⟩ => ?_) (fun ⟨i, hi⟩ x hx1 hx2 hux hvx => ?_)
      · match i, hi with
        | 0, _ => exact harc1
        | 1, _ => exact harc2
        | 2, _ => simpa [f, finNext, maskRel6] using harc3
      · dsimp only [Function.Embedding.coeFn_mk, maskRel6] at hx1 hx2 hux hvx
        match i, hi with
        | 0, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds1 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
        | 1, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds2 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
        | 2, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds3 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
    | cyc5 a b c d e =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨⟨⟨hdst, hab⟩, hbc⟩, hcd⟩, hde⟩, hea⟩ := hchk
      obtain ⟨h_ab, h_ac, h_ad, h_ae, h_bc, h_bd, h_be, h_cd, h_ce, h_de⟩ := of_decide_eq_true hdst
      obtain ⟨_, harc1, hds1⟩ := of_decide_eq_true hab
      obtain ⟨_, harc2, hds2⟩ := of_decide_eq_true hbc
      obtain ⟨_, harc3, hds3⟩ := of_decide_eq_true hcd
      obtain ⟨_, harc4, hds4⟩ := of_decide_eq_true hde
      obtain ⟨_, harc5, hds5⟩ := of_decide_eq_true hea
      let f : Fin 5 → Fin 6 := fun i =>
        match i.1 with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
      have hfinj : Function.Injective f := by
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        match i, hi, j, hj with
        | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
        | 0, _, 1, _ => exact (h_ab heq).elim
        | 0, _, 2, _ => exact (h_ac heq).elim
        | 0, _, 3, _ => exact (h_ad heq).elim
        | 0, _, 4, _ => exact (h_ae heq).elim
        | 1, _, 0, _ => exact (h_ab heq.symm).elim
        | 1, _, 2, _ => exact (h_bc heq).elim
        | 1, _, 3, _ => exact (h_bd heq).elim
        | 1, _, 4, _ => exact (h_be heq).elim
        | 2, _, 0, _ => exact (h_ac heq.symm).elim
        | 2, _, 1, _ => exact (h_bc heq.symm).elim
        | 2, _, 3, _ => exact (h_cd heq).elim
        | 2, _, 4, _ => exact (h_ce heq).elim
        | 3, _, 0, _ => exact (h_ad heq.symm).elim
        | 3, _, 1, _ => exact (h_bd heq.symm).elim
        | 3, _, 2, _ => exact (h_cd heq.symm).elim
        | 3, _, 4, _ => exact (h_de heq).elim
        | 4, _, 0, _ => exact (h_ae heq.symm).elim
        | 4, _, 1, _ => exact (h_be heq.symm).elim
        | 4, _, 2, _ => exact (h_ce heq.symm).elim
        | 4, _, 3, _ => exact (h_de heq.symm).elim
      refine sinkArcCycle_weighted_eulerFactT2 (maskRel6_isTournament m) hw (L := 5) (by omega)
        ⟨f, hfinj⟩ (fun ⟨i, hi⟩ => ?_) (fun ⟨i, hi⟩ x hx1 hx2 hux hvx => ?_)
      · match i, hi with
        | 0, _ => exact harc1
        | 1, _ => exact harc2
        | 2, _ => exact harc3
        | 3, _ => exact harc4
        | 4, _ => simpa [f, finNext, maskRel6] using harc5
      · dsimp only [Function.Embedding.coeFn_mk, maskRel6] at hx1 hx2 hux hvx
        match i, hi with
        | 0, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds1 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
        | 1, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds2 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
        | 2, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds3 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
        | 3, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds4 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
        | 4, _ =>
          simp only [f, finNext] at hx1 hx2 hux hvx
          have := hds5 x hx1 hx2 hux; rw [this] at hvx; exact Bool.noConfusion hvx
    | mod bmask =>
      dsimp only at hchk
      obtain ⟨hM2, hMlt, hmodB⟩ := of_decide_eq_true hchk
      let M : Finset (Fin 6) := Finset.univ.filter (fun x : Fin 6 => Nat.testBit bmask x.1 = true)
      have hMcard_eq : M.card =
          (Finset.univ.filter (fun x : Fin 6 => Nat.testBit bmask x.1 = true)).card := by
        congr 1
      have hM2' : 2 ≤ M.card := by convert hM2
      have hMlt' : M.card < 6 := by convert hMlt
      have hMprop : IsProperNontrivialModule (maskRel6 m) M := by
        refine ⟨hM2', by simpa using hMlt', fun x hx y hy z hz => ?_⟩
        have hxb : Nat.testBit bmask x.1 = true := (Finset.mem_filter.mp hx).2
        have hyb : Nat.testBit bmask y.1 = true := (Finset.mem_filter.mp hy).2
        have hzb : Nat.testBit bmask z.1 = false := by
          cases hb : Nat.testBit bmask z.1
          · rfl
          · exact (hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hb⟩)).elim
        have heq := hmodB x y z hxb hyb hzb
        have hxz : x ≠ z := fun h => hz (h ▸ hx)
        have hyz : y ≠ z := fun h => hz (h ▸ hy)
        have hT := maskRel6_isTournament m
        exact ⟨by simp only [maskRel6, heq],
          by rw [hT z x hxz.symm, hT z y hyz.symm]; simp only [maskRel6, heq]⟩
      refine nonPrime_module_cert (maskRel6_isTournament m) hMprop hw
        (fun Q _ _ _ TQ hTQ hQlt wQ hwQ => ?_) ?_
      · obtain ⟨⟨u, ⟨cu⟩⟩, _⟩ := all_realWeighted_card_le_five_T1_univCFZ hTQ
          (by rw [Fintype.card_fin] at hQlt; omega) hwQ
        exact ⟨fun x => if x = u then 1 else 0,
          fun x => by dsimp only; split_ifs <;> norm_num, by simp, ⟨cu⟩⟩
      · have : Nonempty {x : Fin 6 // x ∈ M} := by
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < M.card); exact ⟨⟨x, hx⟩⟩
        have hMcard : Fintype.card {x : Fin 6 // x ∈ M} ≤ 5 := by
          rw [Fintype.card_coe]; omega
        have hTM : IsTournament
            (⟨fun a b : {x : Fin 6 // x ∈ M} => (maskRel6 m).rel a.1 b.1,
              fun a => (maskRel6 m).refl a.1⟩ : ReflRel {x : Fin 6 // x ∈ M}) :=
          fun a b hab => maskRel6_isTournament m a.1 b.1 (fun h => hab (Subtype.ext h))
        obtain ⟨⟨u, ⟨cu⟩⟩, _⟩ := all_realWeighted_card_le_five_T1_univCFZ hTM hMcard
          (fun x => hw x.1)
        exact ⟨fun x => if x = u then 1 else 0,
          fun x => by dsimp only; split_ifs <;> norm_num, by simp, ⟨cu⟩⟩
    | iso r p0 p1 p2 p3 p4 p5 =>
      dsimp only at hchk
      obtain ⟨hpinj, hpiso⟩ := of_decide_eq_true hchk
      let p : Fin 6 → Fin 6 := perm6Of p0 p1 p2 p3 p4 p5
      have hp_bij : Function.Bijective p :=
        (Fintype.bijective_iff_injective_and_card p).mpr ⟨fun _ _ h => hpinj _ _ h, rfl⟩
      let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective p hp_bij
      let w' : Fin 6 → ℝ := fun y => w (e.symm y)
      have hw' : ∀ y, 0 ≤ w' y := fun y => hw (e.symm y)
      have hrem : ∀ (T' : ReflRel (Fin 6)), (∀ u v, (maskRel6 m).rel u v ↔ T'.rel (e u) (e v)) →
          (∃ p' : Fin 6 → ℝ, (∀ i, 0 ≤ p' i) ∧ (∑ i : Fin 6, p' i = 1) ∧
            Nonempty (EulerFactT2Cert T' w' p')) →
          ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
            Nonempty (EulerFactT2Cert (maskRel6 m) w p) := by
        intro T' he ⟨p', hp'_nn, hp'_sum, ⟨c'⟩⟩
        refine ⟨fun u => p' (e u), fun u => hp'_nn (e u),
          by rw [Equiv.sum_comp e p', hp'_sum],
          eulerFactT2Cert_of_equiv e he (fun u => by simp [w']) (fun _ => rfl) c'⟩
      fin_cases r
      · exact hrem rem0Rel (fun u v => by
          simp only [maskRel6, rem0Rel, e, Equiv.ofBijective_apply, p, hpiso u v, remAdj])
          (rem0_all_realWeights_t1 hw')
      · exact hrem rem1Rel (fun u v => by
          simp only [maskRel6, rem1Rel, e, Equiv.ofBijective_apply, p, hpiso u v, remAdj])
          (rem1_all_realWeights_t1 hw')
      · exact hrem rem2Rel (fun u v => by
          simp only [maskRel6, rem2Rel, e, Equiv.ofBijective_apply, p, hpiso u v, remAdj])
          (rem2_all_realWeights_t1 hw')
      · exact hrem obs6opRel (fun u v => by
          simp only [maskRel6, obs6opRel, e, Equiv.ofBijective_apply, p, hpiso u v, remAdj])
          (obs6op_all_realWeights_eulerFactT2 hw').1

open Classical in
/-- Every Hamiltonian 6-vertex tournament `maskRel6 m` admits an exact `EulerFactT2Cert` for all
nonnegative real weights `w : Fin 6 → ℝ` (by cyclic rotation to a minimal representative). -/
private lemma maskRel6_all_eulerFactT2 (m : Fin 512) {w : Fin 6 → ℝ} (hw : ∀ i : Fin 6, 0 ≤ w i) :
    ∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      Nonempty (EulerFactT2Cert (maskRel6 m) w p) := by
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6))
    (fun k => (rotMask6 m k).1) ⟨0, Finset.mem_univ 0⟩
  let m' : Fin 512 := rotMask6 m k₀
  have hrot_add : ∀ a b u : Fin 6, rot6 a (rot6 b u) = rot6 ⟨(a.1 + b.1) % 6,
      Nat.mod_lt _ (by decide)⟩ u := by
    intro a b u; ext; simp only [rot6]; omega
  have hrot_adj : ∀ k u v : Fin 6,
      maskAdj6 (rotMask6 m k) u v = maskAdj6 m (rot6 k u) (rot6 k v) := by
    intro k
    refine maskAdj6_maskOf6 (fun u => by simp [maskAdj6])
      (fun u v huv => ?_) (fun i => ?_)
    · have hne : rot6 k u ≠ rot6 k v := fun h => huv (fin_rot_inj k.1 (by
        have := congrArg Fin.val h
        simp only [rot6] at this
        rw [Nat.add_comm k.1, Nat.add_comm k.1]
        exact this))
      have hT := maskRel6_isTournament m (rot6 k u) (rot6 k v) hne
      cases h1 : maskAdj6 m (rot6 k u) (rot6 k v) <;>
        cases h2 : maskAdj6 m (rot6 k v) (rot6 k u) <;>
        simp [maskRel6, h1, h2] at hT ⊢
    · have hstep : rot6 k (finNext i) = finNext (rot6 k i) := by
        ext; simp only [rot6, finNext]; omega
      rw [hstep]
      have h1 : ∀ x : Fin 6, maskAdj6 m x (finNext x) = true := by
        refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [maskAdj6, finNext]
      exact h1 (rot6 k i)
  have hm'_min : isCycMin6 m' = true := by
    unfold isCycMin6
    rw [decide_eq_true_iff]
    intro k
    have heq : rotMask6 m' k = rotMask6 m ⟨(k₀.1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩ := by
      unfold rotMask6
      congr 1; ext u v
      rw [hrot_adj k₀ (rot6 k u) (rot6 k v), hrot_add, hrot_add]
    rw [heq]
    exact hk₀_min _ (Finset.mem_univ _)
  let e : Fin 6 ≃ Fin 6 :=
    { toFun := rot6 k₀
      invFun := rot6 ⟨(6 - k₀.1) % 6, Nat.mod_lt _ (by decide)⟩
      left_inv := fun u => by
        have hk : k₀.1 < 6 := k₀.2; have hu : u.1 < 6 := u.2
        ext; simp only [rot6]; omega
      right_inv := fun u => by
        have hk : k₀.1 < 6 := k₀.2; have hu : u.1 < 6 := u.2
        ext; simp only [rot6]; omega }
  obtain ⟨p', hp'_nn, hp'_sum, ⟨c'⟩⟩ := maskRel6_cycMin_eulerFactT2 m' hm'_min
    (w := fun u => w (e u)) (fun u => hw (e u))
  refine ⟨fun v => p' (e.symm v), fun v => hp'_nn _,
    by rw [Equiv.sum_comp e.symm p', hp'_sum],
    eulerFactT2Cert_of_equiv e.symm (fun u v => ?_) (fun u => by simp) (fun _ => rfl) c'⟩
  simp only [maskRel6]
  rw [hrot_adj k₀ (e.symm u) (e.symm v)]
  have h1 : rot6 k₀ (e.symm u) = u := e.apply_symm_apply u
  have h2 : rot6 k₀ (e.symm v) = v := e.apply_symm_apply v
  rw [h1, h2]

open Classical in
/-- **Theorem 4C (`all_realWeighted_card_le_six_eulerFactT2_univCFZ` — Complete All-Real-Weights
Closure of ALL `|V| ≤ 6` Tournaments):** EVERY finite tournament on `|V| ≤ 6` vertices (all 76
isomorphism classes) with EVERY nonnegative real weight vector `w : V → ℝ` admits an exact
`EulerFactT2Cert T w p` and satisfies full real-weighted `UniversalCoupledCFZ T.rel w`. -/
theorem all_realWeighted_card_le_six_eulerFactT2_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} (hT : IsTournament T) (hcard : Fintype.card V ≤ 6)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p)) ∧
    UniversalCoupledCFZ T.rel w := by
  have hex : ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p) := by
    by_cases h5 : Fintype.card V ≤ 5
    · obtain ⟨⟨u, ⟨cu⟩⟩, _⟩ := all_realWeighted_card_le_five_T1_univCFZ hT h5 hw
      exact ⟨fun x => if x = u then 1 else 0,
        fun x => by dsimp only; split_ifs <;> norm_num, by simp, ⟨cu⟩⟩
    · have h6 : Fintype.card V = 6 := by omega
      by_cases hSC : IsStronglyConnected T
      · obtain ⟨e0, he0⟩ := stronglyConnected_tourn_has_hamCycle hT hSC (by omega)
        let e : Fin 6 ≃ V := (finCongr h6.symm).trans e0
        have he_arc : ∀ i : Fin 6, T.rel (e i) (e (finNext i)) := by
          intro i
          have hnxt : e (finNext i) = e0 (finNext (finCongr h6.symm i)) := by
            simp only [e, Equiv.trans_apply]; congr 1
            ext; simp only [finNext, finCongr_apply, Fin.val_cast]; rw [h6]
          rw [hnxt]; exact he0 (finCongr h6.symm i)
        let adj : Fin 6 → Fin 6 → Bool := fun u v => decide (T.rel (e u) (e v))
        let m : Fin 512 := maskOf6 adj
        have hm_iso : ∀ u v : Fin 6, (maskRel6 m).rel u v ↔ T.rel (e u) (e v) := by
          intro u v
          have hEq := maskAdj6_maskOf6 (adj := adj)
            (fun x => decide_eq_true (T.refl (e x)))
            (fun x y hxy => by
              have hxy' : e x ≠ e y := fun h => hxy (e.injective h)
              by_cases h : T.rel (e x) (e y)
              · simp [adj, h, (hT (e x) (e y) hxy').mp h]
              · simp [adj, h, (hT (e y) (e x) hxy'.symm).mpr h])
            (fun i => decide_eq_true (he_arc i)) u v
          simp only [maskRel6, m, hEq, adj, decide_eq_true_eq]
        obtain ⟨p', hp'_nn, hp'_sum, ⟨c'⟩⟩ := maskRel6_all_eulerFactT2 m
          (w := fun u => w (e u)) (fun u => hw (e u))
        refine ⟨fun v => p' (e.symm v), fun v => hp'_nn _,
          by rw [Equiv.sum_comp e.symm p', hp'_sum],
          eulerFactT2Cert_of_equiv e.symm
            (fun u v => by simpa using (hm_iso (e.symm u) (e.symm v)).symm)
            (fun u => by simp) (fun _ => rfl) c'⟩
      · refine nonSC_tournament_sink_module_cert hT hSC hw fun S hSne hSlt => ?_
        have : Nonempty {x : V // x ∈ S} := by obtain ⟨x, hx⟩ := hSne; exact ⟨⟨x, hx⟩⟩
        have hScard : Fintype.card {x : V // x ∈ S} ≤ 5 := by rw [Fintype.card_coe]; omega
        have hTS : IsTournament
            (⟨fun a b : {x : V // x ∈ S} => T.rel a.1 b.1,
              fun a => T.refl a.1⟩ : ReflRel {x : V // x ∈ S}) :=
          fun a b hab => hT a.1 b.1 (fun h => hab (Subtype.ext h))
        obtain ⟨⟨u, ⟨cu⟩⟩, _⟩ := all_realWeighted_card_le_five_T1_univCFZ hTS hScard
          (fun x => hw x.1)
        exact ⟨fun x => if x = u then 1 else 0,
          fun x => by dsimp only; split_ifs <;> norm_num, by simp, ⟨cu⟩⟩
  refine ⟨hex, ?_⟩
  obtain ⟨p, hp_nn, hp_sum, ⟨cert⟩⟩ := hex
  exact eulerFactT2Cert_to_univCFZ hT hw hp_nn (by linarith) cert

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.all_realWeighted_card_le_six_eulerFactT2_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms all_realWeighted_card_le_six_eulerFactT2_univCFZ

end Theorem4WeightedNLeSix

/-! ## Section 5 (Thm 5A & Refutations #1–#2): Quotient Projection & Exact Separations -/

section Theorem5QuotientReductionAndSeparations

/-! ### Part 5A: Quotient Projection, `|V(Q)| ≥ 7` Reduction, & Equivariance -/

open Classical in
/-- **Quotient Projection (`eulerFactT2_quotient_projection`):** for any quotient tournament `TQ`
and nonnegative weights `w ≥ 0`, fiber summation projects any
`EulerFactT2Cert (lexTournament TQ TM) w p` to an `EulerFactT2Cert TQ W pQ` on the quotient,
where `W j = ∑ x : M j, w ⟨j, x⟩` and `pQ j = ∑ x : M j, p ⟨j, x⟩`. -/
theorem eulerFactT2_quotient_projection
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (hTQ : IsTournament TQ) (TM : ∀ j, ReflRel (M j))
    (w p : (Σ j, M j) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (cert : EulerFactT2Cert (lexTournament TQ TM) w p) :
    Nonempty (EulerFactT2Cert TQ
      (fun j => ∑ x : M j, w ⟨j, x⟩) (fun j => ∑ x : M j, p ⟨j, x⟩)) := by
  let W : Q → ℝ := fun j => ∑ x : M j, w ⟨j, x⟩
  let pQ : Q → ℝ := fun j => ∑ x : M j, p ⟨j, x⟩
  let H : Q → Q → ℝ := fun u a =>
    if u = a then 0 else ∑ x : M u, ∑ y : M a, cert.h ⟨u, x⟩ ⟨a, y⟩
  let F1 : Q → Q → Q → ℝ := fun i k b =>
    if i = k ∨ i = b ∨ k = b then 0
    else ∑ xi : M i, ∑ xk : M k, ∑ xb : M b, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ ⟨b, xb⟩
  refine ⟨⟨H, F1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u a
    dsimp only [H]
    by_cases hua : u = a
    · simp [hua]
    · simp only [hua, ↓reduceIte]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => cert.h_nonneg _ _
  · intro u a hua
    dsimp only [H] at hua
    by_cases h : u = a
    · simp [h] at hua
    · simp only [h, ↓reduceIte] at hua
      refine ⟨h, ?_⟩
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hua
      obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have hrel := (cert.h_supp ⟨u, x⟩ ⟨a, y⟩ hy).2
      simpa [lexTournament, h] using hrel
  · intro i
    have hlhs : ∑ a : Q, H i a =
        (∑ x : M i, ∑ a : Q, ∑ y : M a, cert.h ⟨i, x⟩ ⟨a, y⟩) -
        ∑ x : M i, ∑ y : M i, cert.h ⟨i, x⟩ ⟨i, y⟩ := by
      have h1 : ∑ a : Q, H i a = (∑ a : Q, ∑ x : M i, ∑ y : M a, cert.h ⟨i, x⟩ ⟨a, y⟩) -
          ∑ x : M i, ∑ y : M i, cert.h ⟨i, x⟩ ⟨i, y⟩ := by
        have hsplit : ∑ a : Q, H i a =
            ∑ a : Q, ((∑ x : M i, ∑ y : M a, cert.h ⟨i, x⟩ ⟨a, y⟩) -
              if a = i then ∑ x : M i, ∑ y : M i, cert.h ⟨i, x⟩ ⟨i, y⟩ else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [H]
          by_cases hia : a = i
          · subst hia; simp
          · simp [hia, Ne.symm hia]
        rw [hsplit, Finset.sum_sub_distrib]
        have hdiag : (∑ a : Q, if a = i then ∑ x : M i, ∑ y : M i, cert.h ⟨i, x⟩ ⟨i, y⟩ else 0) =
            ∑ x : M i, ∑ y : M i, cert.h ⟨i, x⟩ ⟨i, y⟩ := by
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_univ]
        rw [hdiag]
      rw [h1]
      congr 1
      exact Finset.sum_comm
    have hrhs : ∑ u : Q, H u i =
        (∑ y : M i, ∑ u : Q, ∑ x : M u, cert.h ⟨u, x⟩ ⟨i, y⟩) -
        ∑ x : M i, ∑ y : M i, cert.h ⟨i, x⟩ ⟨i, y⟩ := by
      have hsplit : ∑ u : Q, H u i =
          ∑ u : Q, ((∑ x : M u, ∑ y : M i, cert.h ⟨u, x⟩ ⟨i, y⟩) -
            if u = i then ∑ x : M i, ∑ y : M i, cert.h ⟨i, x⟩ ⟨i, y⟩ else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [H]
        by_cases hui : u = i
        · subst hui; simp
        · simp [hui]
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      congr 1
      calc ∑ u : Q, ∑ x : M u, ∑ y : M i, cert.h ⟨u, x⟩ ⟨i, y⟩
          = ∑ u : Q, ∑ y : M i, ∑ x : M u, cert.h ⟨u, x⟩ ⟨i, y⟩ :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ y : M i, ∑ u : Q, ∑ x : M u, cert.h ⟨u, x⟩ ⟨i, y⟩ := Finset.sum_comm
    rw [hlhs, hrhs]
    congr 1
    calc ∑ x : M i, ∑ a : Q, ∑ y : M a, cert.h ⟨i, x⟩ ⟨a, y⟩
        = ∑ x : M i, ∑ b : Σ j, M j, cert.h ⟨i, x⟩ b :=
          Finset.sum_congr rfl fun x _ => (Fintype.sum_sigma (fun b => cert.h ⟨i, x⟩ b)).symm
      _ = ∑ x : M i, ∑ b : Σ j, M j, cert.h b ⟨i, x⟩ :=
          Finset.sum_congr rfl fun x _ => cert.h_euler ⟨i, x⟩
      _ = ∑ y : M i, ∑ u : Q, ∑ x : M u, cert.h ⟨u, x⟩ ⟨i, y⟩ :=
          Finset.sum_congr rfl fun y _ => Fintype.sum_sigma (fun b => cert.h b ⟨i, y⟩)
  · intro i k b
    dsimp only [F1]
    by_cases h : i = k ∨ i = b ∨ k = b
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact Finset.sum_nonneg fun xi _ => Finset.sum_nonneg fun xk _ =>
        Finset.sum_nonneg fun xb _ => cert.f1_nonneg _ _ _
  · intro i k b hf1
    dsimp only [F1] at hf1
    by_cases h : i = k ∨ i = b ∨ k = b
    · simp [h] at hf1
    · simp only [h, ↓reduceIte] at hf1
      push Not at h
      obtain ⟨hik, hib, hkb⟩ := h
      obtain ⟨xi, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf1
      obtain ⟨xk, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      obtain ⟨xb, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      obtain ⟨hnrel, _, hrel1, hrel2⟩ := cert.f1_supp ⟨i, xi⟩ ⟨k, xk⟩ ⟨b, xb⟩ h3
      have h1' : ¬ TQ.rel i k := by simpa [lexTournament, hik] using hnrel
      have h2' : TQ.rel i b := by simpa [lexTournament, hib] using hrel1
      have h3' : TQ.rel b k := by simpa [lexTournament, hkb.symm] using hrel2
      exact ⟨h1', hib.symm, h2', h3'⟩
  · intro i k hnik
    have hik : i ≠ k := fun h => hnik (h ▸ TQ.refl i)
    have hsup_pair : ∀ (xi : M i) (xk : M k),
        (∑ b : Σ j, M j, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ b) +
          (∑ a : Σ j, M j,
            if a ≠ ⟨k, xk⟩ ∧ (lexTournament TQ TM).rel a ⟨k, xk⟩
            then cert.h ⟨i, xi⟩ a * w ⟨k, xk⟩ else 0) ≤
        p ⟨i, xi⟩ * w ⟨k, xk⟩ := by
      intro xi xk
      have hrel : ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ := by
        simpa [lexTournament, hik] using hnik
      exact cert.supply_le ⟨i, xi⟩ ⟨k, xk⟩ hrel
    have hsum_all := Finset.sum_le_sum fun xi (_ : xi ∈ Finset.univ) =>
      Finset.sum_le_sum fun xk (_ : xk ∈ Finset.univ) => hsup_pair xi xk
    have hrhs : ∑ xi : M i, ∑ xk : M k, p ⟨i, xi⟩ * w ⟨k, xk⟩ = pQ i * W k := by
      calc ∑ xi : M i, ∑ xk : M k, p ⟨i, xi⟩ * w ⟨k, xk⟩
          = ∑ xi : M i, p ⟨i, xi⟩ * W k :=
            Finset.sum_congr rfl fun xi _ => (Finset.mul_sum _ _ _).symm
        _ = pQ i * W k := (Finset.sum_mul _ _ _).symm
    have hf1_eq : ∑ b : Q, F1 i k b ≤
        ∑ xi : M i, ∑ xk : M k, ∑ b : Σ j, M j, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ b := by
      have hinner : ∑ b : Q, F1 i k b =
          ∑ xi : M i, ∑ xk : M k, ∑ b : Q,
            (if i = k ∨ i = b ∨ k = b then 0
             else ∑ xb : M b, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ ⟨b, xb⟩) := by
        calc ∑ b : Q, F1 i k b
            = ∑ b : Q, ∑ xi : M i, ∑ xk : M k,
                (if i = k ∨ i = b ∨ k = b then 0
                 else ∑ xb : M b, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ ⟨b, xb⟩) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases h : i = k ∨ i = b ∨ k = b
              · simp [F1, h]
              · simp [F1, h]
          _ = ∑ xi : M i, ∑ xk : M k, ∑ b : Q,
                (if i = k ∨ i = b ∨ k = b then 0
                 else ∑ xb : M b, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ ⟨b, xb⟩) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun xi _ => Finset.sum_comm
      rw [hinner]
      refine Finset.sum_le_sum fun xi _ => Finset.sum_le_sum fun xk _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases h : i = k ∨ i = b ∨ k = b
      · simp only [eq_true h, ↓reduceIte]
        exact Finset.sum_nonneg fun xb _ => cert.f1_nonneg _ _ _
      · simp only [eq_false h, ↓reduceIte, le_rfl]
    have hh_eq : (∑ a : Q, if a ≠ k ∧ TQ.rel a k then H i a * W k else 0) ≤
        ∑ xi : M i, ∑ xk : M k, ∑ a : Σ j, M j,
          if a ≠ ⟨k, xk⟩ ∧ (lexTournament TQ TM).rel a ⟨k, xk⟩
          then cert.h ⟨i, xi⟩ a * w ⟨k, xk⟩ else 0 := by
      have hswap : (∑ a : Q, if a ≠ k ∧ TQ.rel a k then H i a * W k else 0) =
          ∑ xi : M i, ∑ xk : M k, ∑ a : Q,
            if a ≠ k ∧ TQ.rel a k ∧ i ≠ a
            then ∑ xa : M a, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨k, xk⟩ else 0 := by
        calc (∑ a : Q, if a ≠ k ∧ TQ.rel a k then H i a * W k else 0)
            = ∑ a : Q, ∑ xi : M i, ∑ xk : M k,
                (if a ≠ k ∧ TQ.rel a k ∧ i ≠ a
                 then ∑ xa : M a, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨k, xk⟩ else 0) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases hak : a ≠ k ∧ TQ.rel a k
              · by_cases hia : i = a
                · simp [H, hak, hia]
                · simp only [H, hak, hia, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
                  calc (∑ xi : M i, ∑ xa : M a, cert.h ⟨i, xi⟩ ⟨a, xa⟩) * (∑ xk : M k, w ⟨k, xk⟩)
                      = ∑ xi : M i, (∑ xa : M a, cert.h ⟨i, xi⟩ ⟨a, xa⟩) * W k :=
                        Finset.sum_mul _ _ _
                    _ = ∑ xi : M i, ∑ xk : M k,
                          (∑ xa : M a, cert.h ⟨i, xi⟩ ⟨a, xa⟩) * w ⟨k, xk⟩ := by
                        refine Finset.sum_congr rfl fun xi _ => Finset.mul_sum _ _ _
                    _ = ∑ xi : M i, ∑ xk : M k, ∑ xa : M a,
                          cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨k, xk⟩ := by
                        refine Finset.sum_congr rfl fun xi _ =>
                          Finset.sum_congr rfl fun xk _ => Finset.sum_mul _ _ _
              · have hnot : ¬ (a ≠ k ∧ TQ.rel a k ∧ i ≠ a) := fun h => hak ⟨h.1, h.2.1⟩
                simp [hak, hnot]
          _ = ∑ xi : M i, ∑ xk : M k, ∑ a : Q,
                (if a ≠ k ∧ TQ.rel a k ∧ i ≠ a
                 then ∑ xa : M a, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨k, xk⟩ else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun xi _ => Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun xi _ => Finset.sum_le_sum fun xk _ => ?_
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hc : a ≠ k ∧ TQ.rel a k ∧ i ≠ a
      · have ⟨hak, hrel_ak, _⟩ := hc
        simp only [eq_true hc, ↓reduceIte]
        refine Finset.sum_le_sum fun xa _ => ?_
        have hne : (⟨a, xa⟩ : Σ j, M j) ≠ ⟨k, xk⟩ := fun h => hak (congrArg Sigma.fst h)
        have hrel : (lexTournament TQ TM).rel ⟨a, xa⟩ ⟨k, xk⟩ := by
          simpa [lexTournament, hak] using hrel_ak
        have hcond : (⟨a, xa⟩ : Σ j, M j) ≠ ⟨k, xk⟩ ∧
            (lexTournament TQ TM).rel ⟨a, xa⟩ ⟨k, xk⟩ := ⟨hne, hrel⟩
        simp only [eq_true hcond, ↓reduceIte, le_rfl]
      · simp only [eq_false hc, ↓reduceIte]
        exact Finset.sum_nonneg fun xa _ => by
          by_cases hcond : (⟨a, xa⟩ : Σ j, M j) ≠ ⟨k, xk⟩ ∧
              (lexTournament TQ TM).rel ⟨a, xa⟩ ⟨k, xk⟩
          · simp only [eq_true hcond, ↓reduceIte]
            exact mul_nonneg (cert.h_nonneg _ _) (hw ⟨k, xk⟩)
          · simp only [eq_false hcond, ↓reduceIte, le_rfl]
    calc (∑ b : Q, F1 i k b) + (∑ a : Q, if a ≠ k ∧ TQ.rel a k then H i a * W k else 0)
        ≤ (∑ xi : M i, ∑ xk : M k, ∑ b : Σ j, M j, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ b) +
          (∑ xi : M i, ∑ xk : M k, ∑ a : Σ j, M j,
            if a ≠ ⟨k, xk⟩ ∧ (lexTournament TQ TM).rel a ⟨k, xk⟩
            then cert.h ⟨i, xi⟩ a * w ⟨k, xk⟩ else 0) := add_le_add hf1_eq hh_eq
      _ = ∑ xi : M i, ∑ xk : M k,
            ((∑ b : Σ j, M j, cert.f1 ⟨i, xi⟩ ⟨k, xk⟩ b) +
              (∑ a : Σ j, M j,
                if a ≠ ⟨k, xk⟩ ∧ (lexTournament TQ TM).rel a ⟨k, xk⟩
                then cert.h ⟨i, xi⟩ a * w ⟨k, xk⟩ else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun xi _ => (Finset.sum_add_distrib).symm
      _ ≤ ∑ xi : M i, ∑ xk : M k, p ⟨i, xi⟩ * w ⟨k, xk⟩ := hsum_all
      _ = pQ i * W k := hrhs
  · intro a b hab hnba
    have hab_rel : TQ.rel a b := (hTQ a b hab).mpr hnba
    have hdem_pair : ∀ (xa : M a) (xb : M b),
        p ⟨a, xa⟩ * w ⟨b, xb⟩ ≤
        (∑ k : Σ j, M j, cert.f1 ⟨a, xa⟩ k ⟨b, xb⟩) +
          (∑ i : Σ j, M j,
            if ¬ (lexTournament TQ TM).rel i ⟨b, xb⟩
            then cert.h i ⟨a, xa⟩ * w ⟨b, xb⟩ else 0) := by
      intro xa xb
      have hne : (⟨a, xa⟩ : Σ j, M j) ≠ ⟨b, xb⟩ := fun h => hab (congrArg Sigma.fst h)
      have hnrel : ¬ (lexTournament TQ TM).rel ⟨b, xb⟩ ⟨a, xa⟩ := by
        simpa [lexTournament, hab.symm] using hnba
      exact cert.demand_ge ⟨a, xa⟩ ⟨b, xb⟩ hne hnrel
    have hsum_all := Finset.sum_le_sum fun xa (_ : xa ∈ Finset.univ) =>
      Finset.sum_le_sum fun xb (_ : xb ∈ Finset.univ) => hdem_pair xa xb
    have hlhs : ∑ xa : M a, ∑ xb : M b, p ⟨a, xa⟩ * w ⟨b, xb⟩ = pQ a * W b := by
      calc ∑ xa : M a, ∑ xb : M b, p ⟨a, xa⟩ * w ⟨b, xb⟩
          = ∑ xa : M a, p ⟨a, xa⟩ * W b :=
            Finset.sum_congr rfl fun xa _ => (Finset.mul_sum _ _ _).symm
        _ = pQ a * W b := (Finset.sum_mul _ _ _).symm
    have hf1_eq : ∑ xa : M a, ∑ xb : M b, ∑ k : Σ j, M j, cert.f1 ⟨a, xa⟩ k ⟨b, xb⟩ =
        ∑ k : Q, F1 a k b := by
      have h1 : ∑ xa : M a, ∑ xb : M b, ∑ k : Σ j, M j, cert.f1 ⟨a, xa⟩ k ⟨b, xb⟩ =
          ∑ xa : M a, ∑ xb : M b, ∑ k : Q,
            (if a = k ∨ a = b ∨ k = b then 0
             else ∑ xk : M k, cert.f1 ⟨a, xa⟩ ⟨k, xk⟩ ⟨b, xb⟩) := by
        refine Finset.sum_congr rfl fun xa _ => Finset.sum_congr rfl fun xb _ => ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : a = k ∨ a = b ∨ k = b
        · simp only [hk, ↓reduceIte]
          rcases hk with rfl | h_ab | rfl
          · refine Finset.sum_eq_zero fun xk _ => ?_
            by_contra hnz
            obtain ⟨_, _, _, hba'⟩ := cert.f1_supp _ _ _ hnz
            exact hnba (by simpa [lexTournament, hab.symm] using hba')
          · exact (hab h_ab).elim
          · refine Finset.sum_eq_zero fun xk _ => ?_
            by_contra hnz
            obtain ⟨hnab', _, _, _⟩ := cert.f1_supp _ _ _ hnz
            exact hnab' (by simpa [lexTournament, hab] using hab_rel)
        · simp [hk]
      rw [h1]
      calc ∑ xa : M a, ∑ xb : M b, ∑ k : Q,
              (if a = k ∨ a = b ∨ k = b then 0
               else ∑ xk : M k, cert.f1 ⟨a, xa⟩ ⟨k, xk⟩ ⟨b, xb⟩)
          = ∑ xa : M a, ∑ k : Q, ∑ xb : M b,
              (if a = k ∨ a = b ∨ k = b then 0
               else ∑ xk : M k, cert.f1 ⟨a, xa⟩ ⟨k, xk⟩ ⟨b, xb⟩) :=
            Finset.sum_congr rfl fun xa _ => Finset.sum_comm
        _ = ∑ k : Q, ∑ xa : M a, ∑ xb : M b,
              (if a = k ∨ a = b ∨ k = b then 0
               else ∑ xk : M k, cert.f1 ⟨a, xa⟩ ⟨k, xk⟩ ⟨b, xb⟩) := Finset.sum_comm
        _ = ∑ k : Q, F1 a k b := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : a = k ∨ a = b ∨ k = b
            · simp [F1, hk]
            · simp only [F1, hk, ↓reduceIte]
              refine Finset.sum_congr rfl fun xa _ => Finset.sum_comm
    have hh_eq : (∑ xa : M a, ∑ xb : M b, ∑ i : Σ j, M j,
          if ¬ (lexTournament TQ TM).rel i ⟨b, xb⟩
          then cert.h i ⟨a, xa⟩ * w ⟨b, xb⟩ else 0) =
        ∑ i : Q, if ¬ TQ.rel i b then H i a * W b else 0 := by
      have h1 : (∑ xa : M a, ∑ xb : M b, ∑ i : Σ j, M j,
            if ¬ (lexTournament TQ TM).rel i ⟨b, xb⟩
            then cert.h i ⟨a, xa⟩ * w ⟨b, xb⟩ else 0) =
          ∑ xa : M a, ∑ xb : M b, ∑ i : Q,
            (if ¬ TQ.rel i b ∧ i ≠ a
             then ∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨b, xb⟩ else 0) := by
        refine Finset.sum_congr rfl fun xa _ => Finset.sum_congr rfl fun xb _ => ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hia : i = a
        · subst hia
          have hfalse : ¬ (¬ TQ.rel i b ∧ i ≠ i) := fun h => h.2 rfl
          simp only [eq_false hfalse, ↓reduceIte]
          refine Finset.sum_eq_zero fun xi _ => ?_
          have hrel_ib : (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨b, xb⟩ := by
            simpa [lexTournament, hab] using hab_rel
          simp [hrel_ib]
        · by_cases hib : i = b
          · subst hib
            have hfalse : ¬ (¬ TQ.rel i i ∧ i ≠ a) := fun h => h.1 (TQ.refl i)
            simp only [eq_false hfalse, ↓reduceIte]
            refine Finset.sum_eq_zero fun xi _ => ?_
            by_cases hrel : ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨i, xb⟩
            · simp only [eq_true hrel, ↓reduceIte]
              have hz : cert.h ⟨i, xi⟩ ⟨a, xa⟩ = 0 := by
                by_contra hnz
                have hrel' := (cert.h_supp ⟨i, xi⟩ ⟨a, xa⟩ hnz).2
                exact hnba (by simpa [lexTournament, hab.symm] using hrel')
              simp [hz]
            · simp only [eq_false hrel, ↓reduceIte]
          · simp only [hia, ne_eq, not_false_eq_true, and_true]
            by_cases hnrel : ¬ TQ.rel i b
            · simp only [eq_true hnrel, ↓reduceIte]
              refine Finset.sum_congr rfl fun xi _ => ?_
              have hrel' : ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨b, xb⟩ := by
                simpa [lexTournament, hib] using hnrel
              simp only [eq_true hrel', ↓reduceIte]
            · simp only [eq_false hnrel, ↓reduceIte]
              refine Finset.sum_eq_zero fun xi _ => ?_
              have hrel' : (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨b, xb⟩ := by
                simpa [lexTournament, hib] using not_not.mp hnrel
              have hnrel' : ¬ ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨b, xb⟩ := not_not.mpr hrel'
              simp only [eq_false hnrel', ↓reduceIte]
      rw [h1]
      calc (∑ xa : M a, ∑ xb : M b, ∑ i : Q,
              if ¬ TQ.rel i b ∧ i ≠ a
              then ∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨b, xb⟩ else 0)
          = ∑ xa : M a, ∑ i : Q, ∑ xb : M b,
              (if ¬ TQ.rel i b ∧ i ≠ a
               then ∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨b, xb⟩ else 0) :=
            Finset.sum_congr rfl fun xa _ => Finset.sum_comm
        _ = ∑ i : Q, ∑ xa : M a, ∑ xb : M b,
              (if ¬ TQ.rel i b ∧ i ≠ a
               then ∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨b, xb⟩ else 0) := Finset.sum_comm
        _ = ∑ i : Q, if ¬ TQ.rel i b then H i a * W b else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hnib : ¬ TQ.rel i b
            · by_cases hia : i = a
              · subst hia; simp [H, hnib]
              · simp only [hnib, hia, ne_eq, not_false_eq_true, and_self, ↓reduceIte, H]
                calc ∑ xa : M a, ∑ xb : M b, ∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩ * w ⟨b, xb⟩
                    = ∑ xa : M a, ∑ xb : M b,
                        (∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩) * w ⟨b, xb⟩ := by
                      refine Finset.sum_congr rfl fun xa _ => Finset.sum_congr rfl fun xb _ =>
                        (Finset.sum_mul _ _ _).symm
                  _ = ∑ xa : M a, (∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩) * W b := by
                      refine Finset.sum_congr rfl fun xa _ => (Finset.mul_sum _ _ _).symm
                  _ = (∑ xa : M a, ∑ xi : M i, cert.h ⟨i, xi⟩ ⟨a, xa⟩) * W b :=
                      (Finset.sum_mul _ _ _).symm
                  _ = (∑ xi : M i, ∑ xa : M a, cert.h ⟨i, xi⟩ ⟨a, xa⟩) * W b := by
                      congr 1; exact Finset.sum_comm
            · simp [hnib]
    calc pQ a * W b
        = ∑ xa : M a, ∑ xb : M b, p ⟨a, xa⟩ * w ⟨b, xb⟩ := hlhs.symm
      _ ≤ ∑ xa : M a, ∑ xb : M b,
            ((∑ k : Σ j, M j, cert.f1 ⟨a, xa⟩ k ⟨b, xb⟩) +
              (∑ i : Σ j, M j,
                if ¬ (lexTournament TQ TM).rel i ⟨b, xb⟩
                then cert.h i ⟨a, xa⟩ * w ⟨b, xb⟩ else 0)) := hsum_all
      _ = ∑ xa : M a, ((∑ xb : M b, ∑ k : Σ j, M j, cert.f1 ⟨a, xa⟩ k ⟨b, xb⟩) +
            (∑ xb : M b, ∑ i : Σ j, M j,
              if ¬ (lexTournament TQ TM).rel i ⟨b, xb⟩
              then cert.h i ⟨a, xa⟩ * w ⟨b, xb⟩ else 0)) :=
          Finset.sum_congr rfl fun xa _ => Finset.sum_add_distrib
      _ = (∑ xa : M a, ∑ xb : M b, ∑ k : Σ j, M j, cert.f1 ⟨a, xa⟩ k ⟨b, xb⟩) +
          (∑ xa : M a, ∑ xb : M b, ∑ i : Σ j, M j,
            if ¬ (lexTournament TQ TM).rel i ⟨b, xb⟩
            then cert.h i ⟨a, xa⟩ * w ⟨b, xb⟩ else 0) :=
          Finset.sum_add_distrib
      _ = (∑ k : Q, F1 a k b) + (∑ i : Q, if ¬ TQ.rel i b then H i a * W b else 0) := by
          rw [hf1_eq, hh_eq]

open Classical in
/-- Restricting a tournament with nonnegative weights to its strictly positive support
`S = {v | 0 < w v}` preserves `EulerFactT2Cert`. -/
private lemma eulerFactT2Cert_restrict_pos_weights {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (S : Finset V) (hS : S = Finset.univ.filter (fun v => 0 < w v))
    (pS : {x : V // x ∈ S} → ℝ) (hpS_nn : ∀ x, 0 ≤ pS x) (hpS_sum : ∑ x, pS x = 1)
    (cert : EulerFactT2Cert
      (⟨fun a b : {x : V // x ∈ S} => T.rel a.1 b.1, fun a => T.refl a.1⟩)
      (fun x => w x.1) pS) :
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p) := by
  have hw0 : ∀ v, v ∉ S → w v = 0 := by
    intro v hv
    rw [hS, Finset.mem_filter] at hv
    push Not at hv
    exact le_antisymm (hv (Finset.mem_univ v)) (hw v)
  let p : V → ℝ := fun v => if h : v ∈ S then pS ⟨v, h⟩ else 0
  let h : V → V → ℝ := fun u a =>
    if hu : u ∈ S then if ha : a ∈ S then cert.h ⟨u, hu⟩ ⟨a, ha⟩ else 0 else 0
  let f1 : V → V → V → ℝ := fun i k b =>
    if hi : i ∈ S then
      if hk : k ∈ S then
        if hb : b ∈ S then cert.f1 ⟨i, hi⟩ ⟨k, hk⟩ ⟨b, hb⟩ else 0
      else 0
    else 0
  have hp_nn : ∀ v, 0 ≤ p v := fun v => by
    dsimp only [p]; by_cases hv : v ∈ S <;> simp [hv, hpS_nn]
  have hsum_restrict : ∀ g : V → ℝ, (∀ x, x ∉ S → g x = 0) →
      ∑ x : V, g x = ∑ x : S, g x.1 := by
    intro g hg
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ S) g]
    have hz : ∑ x ∈ Finset.univ.filter (fun x => x ∉ S), g x = 0 :=
      Finset.sum_eq_zero fun x hx => hg x (Finset.mem_filter.mp hx).2
    have hflt : Finset.univ.filter (fun x => x ∈ S) = S := by ext x; simp
    rw [hz, add_zero, hflt, ← Finset.sum_coe_sort S g]
  have hp_sum : ∑ v : V, p v = 1 := by
    rw [hsum_restrict p (fun v hv => by simp [p, hv]), ← hpS_sum]
    exact Finset.sum_congr rfl fun v _ => by simp [p, v.2]
  have hsum_h_sub : ∀ u : {x : V // x ∈ S}, ∑ a : V, h u.1 a = ∑ a : S, cert.h u a := fun u => by
    rw [hsum_restrict (fun a => h u.1 a) (fun a ha => by simp [h, ha])]
    exact Finset.sum_congr rfl fun a _ => by simp [h, u.2, a.2]
  have hsum_h_in_sub : ∀ a : {x : V // x ∈ S}, ∑ u : V, h u a.1 = ∑ u : S, cert.h u a := fun a => by
    rw [hsum_restrict (fun u => h u a.1) (fun u hu => by simp [h, hu])]
    exact Finset.sum_congr rfl fun u _ => by simp [h, u.2, a.2]
  refine ⟨p, hp_nn, hp_sum, ⟨⟨h, f1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro u a; dsimp only [h]
    by_cases hu : u ∈ S <;> by_cases ha : a ∈ S <;> simp [hu, ha, cert.h_nonneg]
  · intro u a hua; dsimp only [h] at hua
    by_cases hu : u ∈ S
    · by_cases ha : a ∈ S
      · simp only [hu, ha, ↓reduceDIte] at hua
        obtain ⟨hne, hrel⟩ := cert.h_supp ⟨u, hu⟩ ⟨a, ha⟩ hua
        exact ⟨fun h => hne (Subtype.ext h), hrel⟩
      · simp [hu, ha] at hua
    · simp [hu] at hua
  · intro i
    by_cases hi : i ∈ S
    · rw [hsum_h_sub ⟨i, hi⟩, hsum_h_in_sub ⟨i, hi⟩]
      exact cert.h_euler ⟨i, hi⟩
    · have hl : ∑ a : V, h i a = 0 := Finset.sum_eq_zero fun a _ => by simp [h, hi]
      have hr : ∑ u : V, h u i = 0 := Finset.sum_eq_zero fun u _ => by simp [h, hi]
      rw [hl, hr]
  · intro i k b; dsimp only [f1]
    by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;> by_cases hb : b ∈ S <;>
      simp [hi, hk, hb, cert.f1_nonneg]
  · intro i k b hf1; dsimp only [f1] at hf1
    by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;> by_cases hb : b ∈ S
    · simp only [hi, hk, hb, ↓reduceDIte] at hf1
      obtain ⟨h1, h2, h3, h4⟩ := cert.f1_supp ⟨i, hi⟩ ⟨k, hk⟩ ⟨b, hb⟩ hf1
      exact ⟨h1, fun h => h2 (Subtype.ext h), h3, h4⟩
    all_goals simp [hi, hk, hb] at hf1
  · intro i k hnik
    by_cases hi : i ∈ S
    · by_cases hk : k ∈ S
      · have hf1_eq : ∑ b : V, f1 i k b = ∑ b : S, cert.f1 ⟨i, hi⟩ ⟨k, hk⟩ b := by
          rw [hsum_restrict (f1 i k) (fun b hb => by simp [f1, hb])]
          exact Finset.sum_congr rfl fun b _ => by simp [f1, hi, hk, b.2]
        have hh_eq : (∑ a : V, if a ≠ k ∧ T.rel a k then h i a * w k else 0) =
            ∑ a : S, if a ≠ ⟨k, hk⟩ ∧ T.rel a.1 k then cert.h ⟨i, hi⟩ a * w k else 0 := by
          rw [hsum_restrict (fun a => if a ≠ k ∧ T.rel a k then h i a * w k else 0)
            (fun a ha => by simp [h, ha])]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hiff : (a.1 ≠ k ∧ T.rel a.1 k) ↔ (a ≠ ⟨k, hk⟩ ∧ T.rel a.1 k) := by
            simp [Subtype.ext_iff]
          by_cases hc : a.1 ≠ k ∧ T.rel a.1 k
          · have hc' := hiff.mp hc
            simp [hc, hc', h, hi, a.2]
          · have hc' : ¬ (a ≠ ⟨k, hk⟩ ∧ T.rel a.1 k) := fun hx => hc (hiff.mpr hx)
            simp [hc, hc']
        rw [hf1_eq, hh_eq]
        simpa [p, hi] using cert.supply_le ⟨i, hi⟩ ⟨k, hk⟩ hnik
      · have hwk : w k = 0 := hw0 k hk
        have hf1z : ∑ b : V, f1 i k b = 0 := Finset.sum_eq_zero fun b _ => by simp [f1, hk]
        simp [hf1z, hwk]
    · have hpi : p i = 0 := by simp [p, hi]
      have hf1z : ∑ b : V, f1 i k b = 0 := Finset.sum_eq_zero fun b _ => by simp [f1, hi]
      have hhz : ∑ a : V, (if a ≠ k ∧ T.rel a k then h i a * w k else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [h, hi]
      rw [hf1z, hhz, hpi, zero_mul, add_zero]
  · intro a b hab hnba
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have hf1_eq : ∑ k : V, f1 a k b = ∑ k : S, cert.f1 ⟨a, ha⟩ k ⟨b, hb⟩ := by
          rw [hsum_restrict (fun k => f1 a k b) (fun k hk => by simp [f1, hk])]
          exact Finset.sum_congr rfl fun k _ => by simp [f1, ha, k.2, hb]
        have hh_eq : (∑ i : V, if ¬ T.rel i b then h i a * w b else 0) =
            ∑ i : S, if ¬ T.rel i.1 b then cert.h i ⟨a, ha⟩ * w b else 0 := by
          rw [hsum_restrict (fun i => if ¬ T.rel i b then h i a * w b else 0)
            (fun i hi => by simp [h, hi])]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hc : ¬ T.rel i.1 b <;> simp [hc, h, i.2, ha]
        rw [hf1_eq, hh_eq]
        simpa [p, ha] using
          cert.demand_ge ⟨a, ha⟩ ⟨b, hb⟩ (fun hx => hab (congrArg Subtype.val hx)) hnba
      · have hwb : w b = 0 := hw0 b hb
        rw [hwb, mul_zero]
        refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (Finset.sum_nonneg fun i _ => ?_)
        · dsimp only [f1]; by_cases ha' : a ∈ S <;> by_cases hk : k ∈ S <;> by_cases hb' : b ∈ S <;>
            simp [ha', hk, hb', cert.f1_nonneg]
        · by_cases hc : ¬ T.rel i b <;> simp [hc]
    · have hpa : p a = 0 := by simp [p, ha]
      rw [hpa, zero_mul]
      refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (Finset.sum_nonneg fun i _ => ?_)
      · dsimp only [f1]; by_cases ha' : a ∈ S <;> by_cases hk : k ∈ S <;> by_cases hb' : b ∈ S <;>
          simp [ha', hk, hb', cert.f1_nonneg]
      · by_cases hc : ¬ T.rel i b
        · simp only [hc]
          refine mul_nonneg ?_ (hw b)
          dsimp only [h]; by_cases hi : i ∈ S <;> by_cases ha' : a ∈ S <;>
            simp [hi, ha', cert.h_nonneg]
        · simp [hc]

open Classical in
/-- **Gallai Prime `|V| ≥ 7` Reduction (`gallai_prime_ge_seven_reduction`):**
if every prime strongly connected tournament `Q` with `|V(Q)| ≥ 7` and strictly positive
weights `wQ > 0` admits an `EulerFactT2Cert Q wQ pQ`, then EVERY finite real-weighted
tournament `(T, w)` (`w ≥ 0`) admits an `EulerFactT2Cert T w p` and satisfies
`UniversalCoupledCFZ T.rel w`. -/
theorem gallai_prime_ge_seven_reduction
    (hPrime7 : ∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (TQ : ReflRel Q), IsTournament TQ → IsPrimeTournament TQ → IsStronglyConnected TQ →
      7 ≤ Fintype.card Q → ∀ wQ : Q → ℝ, (∀ q, 0 < wQ q) →
      ∃ pQ : Q → ℝ, (∀ q, 0 ≤ pQ q) ∧ (∑ q, pQ q = 1) ∧ Nonempty (EulerFactT2Cert TQ wQ pQ)) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (T : ReflRel V), IsTournament T → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      (∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p)) ∧
      UniversalCoupledCFZ T.rel w := by
  have hMain : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (T : ReflRel V), IsTournament T → Fintype.card V ≤ n →
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ hNE T hT hcard w hw
      by_cases hle6 : Fintype.card V ≤ 6
      · exact (all_realWeighted_card_le_six_eulerFactT2_univCFZ hT hle6 hw).1
      · have h7 : 7 ≤ Fintype.card V := by omega
        let S : Finset V := Finset.univ.filter (fun v => 0 < w v)
        by_cases hSne : S.Nonempty
        · by_cases hS_lt : S.card < Fintype.card V
          · have : Nonempty {x : V // x ∈ S} := by obtain ⟨x, hx⟩ := hSne; exact ⟨⟨x, hx⟩⟩
            have hScard_le : Fintype.card {x : V // x ∈ S} ≤ Fintype.card V - 1 := by
              rw [Fintype.card_coe]; omega
            have hTS : IsTournament
                (⟨fun a b : {x : V // x ∈ S} => T.rel a.1 b.1,
                  fun a => T.refl a.1⟩ : ReflRel {x : V // x ∈ S}) :=
              fun a b hab => hT a.1 b.1 (fun h => hab (Subtype.ext h))
            obtain ⟨pS, hpS_nn, hpS_sum, ⟨cS⟩⟩ :=
              ih (Fintype.card V - 1) (by omega) {x : V // x ∈ S} _ hTS hScard_le
                (fun x => w x.1) (fun x => hw x.1)
            exact eulerFactT2Cert_restrict_pos_weights hw S rfl pS hpS_nn hpS_sum cS
          · have hw_pos : ∀ v : V, 0 < w v := by
              intro v
              have hSeq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x => by
                by_contra hx
                have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq =>
                  hx (hEq ▸ Finset.mem_univ x)
                have hlt : S.card < Fintype.card V := by
                  simpa [Finset.card_univ] using Finset.card_lt_card hss
                exact hS_lt hlt
              exact (Finset.mem_filter.mp (hSeq.symm ▸ Finset.mem_univ v : v ∈ S)).2
            by_cases hSC : IsStronglyConnected T
            · by_cases hPrime : IsPrimeTournament T
              · exact hPrime7 V T hT hPrime hSC h7 w hw_pos
              · unfold IsPrimeTournament at hPrime
                push Not at hPrime
                obtain ⟨M, hMod⟩ := hPrime hT
                have hMne : M.Nonempty := by
                  obtain ⟨hM2, _, _⟩ := hMod
                  exact Finset.card_pos.mp (by omega)
                have : Nonempty {x : V // x ∈ M} := by obtain ⟨x, hx⟩ := hMne; exact ⟨⟨x, hx⟩⟩
                have hMcard_le : Fintype.card {x : V // x ∈ M} ≤ Fintype.card V - 1 := by
                  obtain ⟨_, hMlt, _⟩ := hMod
                  rw [Fintype.card_coe]; omega
                have hTM : IsTournament
                    (⟨fun a b : {x : V // x ∈ M} => T.rel a.1 b.1,
                      fun a => T.refl a.1⟩ : ReflRel {x : V // x ∈ M}) :=
                  fun a b hab => hT a.1 b.1 (fun h => hab (Subtype.ext h))
                refine nonPrime_module_cert hT hMod hw ?_ ?_
                · intro Q _ _ _ TQ hTQ hQlt wQ hwQ
                  have hQle : Fintype.card Q ≤ Fintype.card V - 1 := by omega
                  exact ih (Fintype.card V - 1) (by omega) Q TQ hTQ hQle wQ hwQ
                · exact ih (Fintype.card V - 1) (by omega) {x : V // x ∈ M} _ hTM hMcard_le
                    (fun x => w x.1) (fun x => hw x.1)
            · refine nonSC_tournament_sink_module_cert hT hSC hw fun S' hS'ne hS'lt => ?_
              have : Nonempty {x : V // x ∈ S'} := by obtain ⟨x, hx⟩ := hS'ne; exact ⟨⟨x, hx⟩⟩
              have hS'card_le : Fintype.card {x : V // x ∈ S'} ≤ Fintype.card V - 1 := by
                rw [Fintype.card_coe]; omega
              have hTS' : IsTournament
                  (⟨fun a b : {x : V // x ∈ S'} => T.rel a.1 b.1,
                    fun a => T.refl a.1⟩ : ReflRel {x : V // x ∈ S'}) :=
                fun a b hab => hT a.1 b.1 (fun h => hab (Subtype.ext h))
              exact ih (Fintype.card V - 1) (by omega) {x : V // x ∈ S'} _ hTS' hS'card_le
                (fun x => w x.1) (fun x => hw x.1)
        · have hwz : ∀ v : V, w v = 0 := by
            intro v
            have hv : v ∉ S := fun h => hSne ⟨v, h⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
            exact le_antisymm hv (hw v)
          obtain ⟨v₀⟩ := hNE
          let p : V → ℝ := fun v => if v = v₀ then 1 else 0
          refine ⟨p, fun v => by dsimp only [p]; split_ifs <;> norm_num, by simp [p], ⟨?_⟩⟩
          exact ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ => le_rfl, fun _ _ h => (h rfl).elim,
            fun _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ h => (h rfl).elim,
            fun i k _ => by simp [hwz k],
            fun a b _ _ => by simp [hwz b]⟩
  intro V _ _ _ T hT w hw
  have hex := hMain (Fintype.card V) V T hT le_rfl w hw
  refine ⟨hex, ?_⟩
  obtain ⟨p, hp_nn, hp_sum, ⟨cert⟩⟩ := hex
  exact eulerFactT2Cert_to_univCFZ hT hw hp_nn (by linarith) cert

open Classical in
/-- **Exact Equivalence (`realWeighted_eulerFactT2_iff_prime_card_ge_seven`):**
universal all-real-weighted `EulerFactT2Cert` across all finite tournaments holds if and only if
it holds on all prime strongly connected tournaments with `|V(Q)| ≥ 7` and strictly positive
weights `wQ > 0`. -/
theorem realWeighted_eulerFactT2_iff_prime_card_ge_seven :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (T : ReflRel V), IsTournament T → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧ Nonempty (EulerFactT2Cert T w p)) ↔
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (TQ : ReflRel Q), IsTournament TQ → IsPrimeTournament TQ → IsStronglyConnected TQ →
      7 ≤ Fintype.card Q → ∀ wQ : Q → ℝ, (∀ q, 0 < wQ q) →
      ∃ pQ : Q → ℝ, (∀ q, 0 ≤ pQ q) ∧ (∑ q, pQ q = 1) ∧ Nonempty (EulerFactT2Cert TQ wQ pQ)) := by
  constructor
  · intro hAll Q _ _ _ TQ hTQ _ _ _ wQ hwQ
    exact hAll Q TQ hTQ wQ (fun q => le_of_lt (hwQ q))
  · intro hPrime7 V _ _ _ T hT w hw
    exact (gallai_prime_ge_seven_reduction hPrime7 V T hT w hw).1

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.eulerFactT2_quotient_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulerFactT2_quotient_projection

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.gallai_prime_ge_seven_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gallai_prime_ge_seven_reduction

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.realWeighted_eulerFactT2_iff_prime_card_ge_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realWeighted_eulerFactT2_iff_prime_card_ge_seven

/-! ### Part 5B: Unconditional Lex `HallFlowCert` Closure & 19-Vertex `T19_reg` Separation -/

private lemma sigma_same_ne {Q : Type*} {M : Q → Type*} {j : Q} {x y : M j} :
    ((⟨j, x⟩ : Σ q, M q) ≠ ⟨j, y⟩) ↔ x ≠ y :=
  ⟨fun h hxy => h (congrArg (Sigma.mk j) hxy),
   fun h hxy => h (eq_of_heq (Sigma.mk.inj hxy).2)⟩

private lemma sigma_same_eq {Q : Type*} {M : Q → Type*} {j : Q} {x y : M j} :
    ((⟨j, x⟩ : Σ q, M q) = ⟨j, y⟩) ↔ x = y :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => congrArg (Sigma.mk j) h⟩

private lemma lexRel_same {Q : Type*} [DecidableEq Q] {M : Q → Type*}
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)} {j : Q} (x y : M j) :
    (lexTournament TQ TM).rel ⟨j, x⟩ ⟨j, y⟩ ↔ (TM j).rel x y := by
  simp [lexTournament]

private lemma lexRel_ne {Q : Type*} [DecidableEq Q] {M : Q → Type*}
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)} {j₁ j₂ : Q} (h : j₁ ≠ j₂)
    (x : M j₁) (y : M j₂) :
    (lexTournament TQ TM).rel ⟨j₁, x⟩ ⟨j₂, y⟩ ↔ TQ.rel j₁ j₂ := by
  simp [lexTournament, h]

open Classical in
/-- Transporting a `HallFlowCert` backwards along an equivalence `e : V₁ ≃ V₂`. -/
theorem hallFlowCert_of_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {T₁ : ReflRel V₁} {T₂ : ReflRel V₂} (e : V₁ ≃ V₂)
    (he : ∀ u v : V₁, T₁.rel u v ↔ T₂.rel (e u) (e v))
    {w₁ p₁ : V₁ → ℝ} {w₂ p₂ : V₂ → ℝ}
    (hw : ∀ u : V₁, w₁ u = w₂ (e u)) (hp : ∀ u : V₁, p₁ u = p₂ (e u))
    (cert : HallFlowCert T₂ w₂ p₂) :
    Nonempty (HallFlowCert T₁ w₁ p₁) := by
  let f₁ : (V₁ × V₁) → (V₁ × V₁) → ℝ := fun ik ab =>
    cert.f (e ik.1, e ik.2) (e ab.1, e ab.2)
  have hGamma : ∀ i k a b : V₁,
      ((a, b) ∈ univGamma T₁.rel i k) ↔ ((e a, e b) ∈ univGamma T₂.rel (e i) (e k)) := by
    intro i k a b
    simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hab, hnba, hcase⟩
      refine ⟨fun h => hab (e.injective h), fun h => hnba ((he b a).mpr h), ?_⟩
      rcases hcase with ⟨hia, rfl⟩ | ⟨rfl, hbk⟩
      · exact Or.inl ⟨(he i a).mp hia, rfl⟩
      · exact Or.inr ⟨rfl, (he b k).mp hbk⟩
    · rintro ⟨hab, hnba, hcase⟩
      refine ⟨fun h => hab (congrArg e h), fun h => hnba ((he b a).mp h), ?_⟩
      rcases hcase with ⟨hia, hbk⟩ | ⟨hia, hbk⟩
      · exact Or.inl ⟨(he i a).mpr hia, e.injective hbk⟩
      · exact Or.inr ⟨e.injective hia, (he b k).mpr hbk⟩
  refine ⟨⟨f₁, fun ik ab => cert.f_nonneg _ _, ?_, ?_⟩⟩
  · intro i k hnik
    have hnik' : ¬ T₂.rel (e i) (e k) := fun h => hnik ((he i k).mpr h)
    have hsum_eq : ∑ ab ∈ univGamma T₁.rel i k, f₁ (i, k) ab =
        ∑ ab' ∈ univGamma T₂.rel (e i) (e k), cert.f (e i, e k) ab' :=
      Finset.sum_bij (fun ab _ => (e ab.1, e ab.2))
        (fun ab hab => (hGamma i k ab.1 ab.2).mp hab)
        (fun ab₁ _ ab₂ _ h => by
          cases ab₁; cases ab₂; simp only [Prod.mk.injEq] at h
          exact Prod.ext (e.injective h.1) (e.injective h.2))
        (fun ab' hab' => ⟨(e.symm ab'.1, e.symm ab'.2),
          (hGamma i k _ _).mpr (by simpa using hab'), by simp⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hw k, hp i]
    exact cert.supply_le (e i) (e k) hnik'
  · intro a b hab hnba
    have hab' : e a ≠ e b := fun h => hab (e.injective h)
    have hnba' : ¬ T₂.rel (e b) (e a) := fun h => hnba ((he b a).mpr h)
    have hsum_eq :
        ∑ ik ∈ (nonArcs T₁.rel).filter (fun ik => (a, b) ∈ univGamma T₁.rel ik.1 ik.2),
          f₁ ik (a, b) =
        ∑ ik' ∈ (nonArcs T₂.rel).filter (fun ik' => (e a, e b) ∈ univGamma T₂.rel ik'.1 ik'.2),
          cert.f ik' (e a, e b) := by
      refine Finset.sum_bij (fun ik _ => (e ik.1, e ik.2))
        (fun ik hik => by
          simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ,
            true_and] at hik ⊢
          exact ⟨fun h => hik.1 ((he ik.1 ik.2).mpr h), (hGamma ik.1 ik.2 a b).mp hik.2⟩)
        (fun ik₁ _ ik₂ _ h => by
          cases ik₁; cases ik₂; simp only [Prod.mk.injEq] at h
          exact Prod.ext (e.injective h.1) (e.injective h.2))
        (fun ik' hik' => by
          simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ,
            true_and] at hik'
          refine ⟨(e.symm ik'.1, e.symm ik'.2), ?_, by simp⟩
          simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨fun h => hik'.1 (by simpa using (he _ _).mp h),
            (hGamma _ _ a b).mpr (by simpa using hik'.2)⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, hw b, hp a]
    exact cert.demand_ge (e a) (e b) hab' hnba'

open Classical in
private noncomputable def lexHallModFlow
    {Q : Type*} {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TM : ∀ j, ReflRel (M j)) (w : (Σ j, M j) → ℝ)
    (pQ : Q → ℝ) (pm : ∀ j : Q, M j → ℝ)
    (hpm_cert : ∀ j : Q, 0 < pQ j → Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pm j)))
    (j : Q) (ik ab : M j × M j) : ℝ :=
  if h : 0 < pQ j then (Classical.choice (hpm_cert j h)).f ik ab else 0

open Classical in
private lemma lexHallModFlow_nonneg
    {Q : Type*} {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TM : ∀ j, ReflRel (M j)) (w : (Σ j, M j) → ℝ)
    (pQ : Q → ℝ) (pm : ∀ j : Q, M j → ℝ)
    (hpm_cert : ∀ j : Q, 0 < pQ j → Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pm j)))
    (j : Q) (ik ab : M j × M j) : 0 ≤ lexHallModFlow TM w pQ pm hpm_cert j ik ab := by
  dsimp only [lexHallModFlow]; split_ifs with h
  · exact (Classical.choice (hpm_cert j h)).f_nonneg ik ab
  · exact le_rfl

private def lexW {Q : Type*} {M : Q → Type*} [∀ j, Fintype (M j)]
    (w : (Σ j, M j) → ℝ) (j : Q) : ℝ :=
  ∑ x : M j, w ⟨j, x⟩

open Classical in
private noncomputable def lexHallFlow
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (pQ : Q → ℝ)
    (cQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (pm : ∀ j : Q, M j → ℝ)
    (hpm_cert : ∀ j : Q, 0 < pQ j → Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pm j))) :
    ((Σ j, M j) × (Σ j, M j)) → ((Σ j, M j) × (Σ j, M j)) → ℝ
  | (⟨i, xi⟩, ⟨k, xk⟩), (⟨a, xa⟩, ⟨b, xb⟩) =>
    if eqik : i = k then
      if eqia : i = a then
        if eqib : i = b then
          pQ i * lexHallModFlow TM w pQ pm hpm_cert i (xi, eqik ▸ xk) (eqia ▸ xa, eqib ▸ xb)
        else 0
      else 0
    else if lexW w k = 0 ∨ lexW w b = 0 then 0
    else if eqia : i = a then
      if (eqia ▸ xi) = xa then
        (w ⟨k, xk⟩ / lexW w k) * pm a xa * (w ⟨b, xb⟩ / lexW w b) * cQ.f (i, k) (a, b)
      else 0
    else if eqkb : k = b then
      if (eqkb ▸ xk) = xb then
        pm i xi * (w ⟨k, xk⟩ / lexW w k) * pm a xa * cQ.f (i, k) (a, b)
      else 0
    else 0

open Classical in
private lemma lexHallFlow_nonneg
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (pQ : Q → ℝ) (hpQ : ∀ j, 0 ≤ pQ j)
    (cQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (pm : ∀ j : Q, M j → ℝ) (hpm_nn : ∀ j x, 0 ≤ pm j x)
    (hpm_cert : ∀ j : Q, 0 < pQ j → Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pm j)))
    (ik ab : (Σ j, M j) × (Σ j, M j)) :
    0 ≤ lexHallFlow TQ TM w pQ cQ pm hpm_cert ik ab := by
  have hW_nn : ∀ j : Q, 0 ≤ ∑ x : M j, w ⟨j, x⟩ := fun j =>
    Finset.sum_nonneg fun x _ => hw ⟨j, x⟩
  rcases ik with ⟨⟨i, xi⟩, ⟨k, xk⟩⟩
  rcases ab with ⟨⟨a, xa⟩, ⟨b, xb⟩⟩
  dsimp only [lexHallFlow]
  split_ifs <;> first
    | exact le_rfl
    | exact mul_nonneg (hpQ i) (lexHallModFlow_nonneg TM w pQ pm hpm_cert i _ _)
    | exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hw _) (hW_nn _)) (hpm_nn _ _))
        (div_nonneg (hw _) (hW_nn _))) (cQ.f_nonneg _ _)
    | exact mul_nonneg (mul_nonneg (mul_nonneg (hpm_nn _ _) (div_nonneg (hw _) (hW_nn _)))
        (hpm_nn _ _)) (cQ.f_nonneg _ _)

open Classical in
private lemma lexGamma_same_iff
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    {j : Q} (xi xk xa xb : M j) :
    ((⟨j, xa⟩, ⟨j, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨j, xi⟩ ⟨j, xk⟩) ↔
    ((xa, xb) ∈ univGamma (TM j).rel xi xk) := by
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  rw [sigma_same_ne, lexRel_same, lexRel_same, lexRel_same, sigma_same_eq, sigma_same_eq]

open Classical in
private lemma lexGamma_diff_iff
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (hTQ : IsTournament TQ) (TM : ∀ j, ReflRel (M j))
    {i k : Q} (hik : i ≠ k) (hnik : ¬ TQ.rel i k) (xi : M i) (xk : M k)
    {a b : Q} (xa : M a) (xb : M b) :
    ((⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩) ↔
    ((a = i ∧ b ≠ k ∧ ∃ h : a = i, xa = (h.symm ▸ xi) ∧ (a, b) ∈ univGamma TQ.rel i k) ∨
     (b = k ∧ a ≠ i ∧ ∃ h : b = k, xb = (h.symm ▸ xk) ∧ (a, b) ∈ univGamma TQ.rel i k)) := by
  have hki : TQ.rel k i := (hTQ k i hik.symm).mpr hnik
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hab, hnba, ⟨hia, hbk⟩ | ⟨hia, hbk⟩⟩
    · have hbk1 : b = k := congrArg Sigma.fst hbk
      subst hbk1
      have hxb : xb = xk := sigma_same_eq.mp hbk
      subst hxb
      have hai : a ≠ i := by
        intro ha; subst ha
        exact hnba ((lexRel_ne hik.symm xb xa).mpr hki)
      have hab_q : a ≠ b := by
        intro h; subst h
        exact hnik ((lexRel_ne hik xi xa).mp hia)
      refine Or.inr ⟨rfl, hai, rfl, rfl, ?_⟩
      exact ⟨hab_q, fun h => hnba ((lexRel_ne hab_q.symm xb xa).mpr h),
        Or.inl ⟨(lexRel_ne hai.symm xi xa).mp hia, rfl⟩⟩
    · have hia1 : a = i := congrArg Sigma.fst hia
      subst hia1
      have hxa : xa = xi := sigma_same_eq.mp hia
      subst hxa
      have hbk_ne : b ≠ k := by
        intro hb; subst hb
        exact hnba ((lexRel_ne hik.symm xb xa).mpr hki)
      have hab_q : a ≠ b := by
        intro h; subst h
        exact hnik ((lexRel_ne hik xb xk).mp hbk)
      refine Or.inl ⟨rfl, hbk_ne, rfl, rfl, ?_⟩
      exact ⟨hab_q, fun h => hnba ((lexRel_ne hab_q.symm xb xa).mpr h),
        Or.inr ⟨rfl, (lexRel_ne hbk_ne xb xk).mp hbk⟩⟩
  · rintro (⟨rfl, hbk_ne, _, rfl, hne, hnba, hcase⟩ | ⟨rfl, hai, _, rfl, hne, hnba, hcase⟩)
    · refine ⟨fun h => hne (congrArg Sigma.fst h),
        fun h => hnba ((lexRel_ne hne.symm xb xa).mp h), ?_⟩
      rcases hcase with ⟨_, rfl⟩ | ⟨_, hbk⟩
      · exact (hbk_ne rfl).elim
      · exact Or.inr ⟨rfl, (lexRel_ne hbk_ne xb xk).mpr hbk⟩
    · refine ⟨fun h => hne (congrArg Sigma.fst h),
        fun h => hnba ((lexRel_ne hne.symm xb xa).mp h), ?_⟩
      rcases hcase with ⟨hia, _⟩ | ⟨rfl, _⟩
      · exact Or.inl ⟨(lexRel_ne hai.symm xi xa).mpr hia, rfl⟩
      · exact (hai rfl).elim

open Classical in
private lemma lexHallFlow_supply_le
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (hTQ : IsTournament TQ) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (pQ : Q → ℝ) (hpQ : ∀ j, 0 ≤ pQ j)
    (cQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (pm : ∀ j : Q, M j → ℝ) (hpm_nn : ∀ j x, 0 ≤ pm j x) (hpm_sum : ∀ j, ∑ x : M j, pm j x = 1)
    (hpm_cert : ∀ j : Q, 0 < pQ j → Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pm j))) :
    ∀ i k : Σ j, M j, ¬ (lexTournament TQ TM).rel i k →
      ∑ ab ∈ univGamma (lexTournament TQ TM).rel i k,
        lexHallFlow TQ TM w pQ cQ pm hpm_cert (i, k) ab ≤
        (pQ i.1 * pm i.1 i.2) * w k := by
  let W : Q → ℝ := lexW w
  have hW_nn : ∀ j : Q, 0 ≤ W j := fun j => Finset.sum_nonneg fun x _ => hw ⟨j, x⟩
  have hW_zero : ∀ j : Q, W j = 0 → ∀ x : M j, w ⟨j, x⟩ = 0 := fun j h0 x =>
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hw ⟨j, y⟩).mp h0 x (Finset.mem_univ x)
  let fm := lexHallModFlow TM w pQ pm hpm_cert
  let p : (Σ j, M j) → ℝ := fun x => pQ x.1 * pm x.1 x.2
  let f := lexHallFlow TQ TM w pQ cQ pm hpm_cert
  have hp_nn : ∀ x, 0 ≤ p x := fun x => mul_nonneg (hpQ x.1) (hpm_nn x.1 x.2)
  have hsum_ite_S : ∀ (s : Finset (Sigma M × Sigma M)) (g : (Sigma M × Sigma M) → ℝ),
      ∑ x ∈ s, g x = ∑ x : Sigma M × Sigma M, if x ∈ s then g x else 0 := fun s g => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_ite_Q : ∀ (s : Finset (Q × Q)) (g : (Q × Q) → ℝ),
      ∑ x ∈ s, g x = ∑ x : Q × Q, if x ∈ s then g x else 0 := fun s g => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_ite_M : ∀ (j : Q) (s : Finset (M j × M j)) (g : (M j × M j) → ℝ),
      ∑ x ∈ s, g x = ∑ x : M j × M j, if x ∈ s then g x else 0 := fun j s g => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hGamma_iff_same := @lexGamma_same_iff _ _ _ _ _ _ TQ TM
  have hGamma_diff_mem := @lexGamma_diff_iff _ _ _ _ _ _ TQ hTQ TM
  · rintro ⟨i, xi⟩ ⟨k, xk⟩ hnik
    rw [hsum_ite_S, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sigma]
    by_cases eqik : i = k
    · subst eqik
      have hnik' : ¬ (TM i).rel xi xk := by simpa [lexRel_same] using hnik
      have hzero_a : ∀ ja : Q, ja ≠ i →
          ∑ xa : M ja, ∑ jb : Q, ∑ xb : M jb,
            (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨i, xk⟩
             then f (⟨i, xi⟩, ⟨i, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) = 0 := by
        intro ja hja
        refine Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun jb _ =>
          Finset.sum_eq_zero fun xb _ => ?_
        split_ifs with hmem
        · dsimp only [f, lexHallFlow]; simp [hja.symm]
        · rfl
      have hrew : (∑ ja : Q, ∑ xa : M ja, ∑ jb : Q, ∑ xb : M jb,
            if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨i, xk⟩
            then f (⟨i, xi⟩, ⟨i, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) =
          pQ i * ∑ ab ∈ univGamma (TM i).rel xi xk, fm i (xi, xk) ab := by
        rw [Finset.sum_eq_single i (fun ja _ hja => hzero_a ja hja) (fun h => (h
          (Finset.mem_univ i)).elim)]
        have hinner : ∀ xa : M i,
            (∑ jb : Q, ∑ xb : M jb,
              if (⟨i, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨i, xk⟩
              then f (⟨i, xi⟩, ⟨i, xk⟩) (⟨i, xa⟩, ⟨jb, xb⟩) else 0) =
            ∑ xb : M i, if (xa, xb) ∈ univGamma (TM i).rel xi xk then pQ i * fm i (xi, xk) (xa, xb)
              else 0 := by
          intro xa
          rw [Finset.sum_eq_single i
            (fun jb _ hjb => Finset.sum_eq_zero fun xb _ => by
              split_ifs <;> simp [f, lexHallFlow, hjb.symm])
            (fun h => (h (Finset.mem_univ i)).elim)]
          refine Finset.sum_congr rfl fun xb _ => ?_
          by_cases hmem : (xa, xb) ∈ univGamma (TM i).rel xi xk
          · have hmem' := (hGamma_iff_same xi xk xa xb).mpr hmem
            simp [hmem, hmem', f, lexHallFlow, fm]
          · have hmem' : (⟨i, xa⟩, ⟨i, xb⟩) ∉
                univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨i, xk⟩ :=
              fun h => hmem ((hGamma_iff_same xi xk xa xb).mp h)
            simp [hmem, hmem']
        rw [Finset.sum_congr rfl fun xa _ => hinner xa, hsum_ite_M i,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xa _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xb _ => by split_ifs <;> ring
      rw [hrew]
      by_cases hpos : 0 < pQ i
      · have hsup := (Classical.choice (hpm_cert i hpos)).supply_le xi xk hnik'
        have hf_eq : ∑ ab ∈ univGamma (TM i).rel xi xk, fm i (xi, xk) ab =
            ∑ ab ∈ univGamma (TM i).rel xi xk, (Classical.choice (hpm_cert i hpos)).f (xi, xk) ab :=
              by
          refine Finset.sum_congr rfl fun ab _ => by simp [fm, lexHallModFlow, hpos]
        rw [hf_eq]
        calc pQ i * ∑ ab ∈ univGamma (TM i).rel xi xk,
                (Classical.choice (hpm_cert i hpos)).f (xi, xk) ab
            ≤ pQ i * (pm i xi * w ⟨i, xk⟩) := mul_le_mul_of_nonneg_left hsup (le_of_lt hpos)
          _ = p ⟨i, xi⟩ * w ⟨i, xk⟩ := by dsimp only [p]; ring
      · have hfz : ∑ ab ∈ univGamma (TM i).rel xi xk, fm i (xi, xk) ab = 0 :=
          Finset.sum_eq_zero fun ab _ => by simp [fm, lexHallModFlow, hpos]
        rw [hfz, mul_zero]
        exact mul_nonneg (hp_nn ⟨i, xi⟩) (hw ⟨i, xk⟩)
    · have hnik' : ¬ TQ.rel i k := by simpa [lexRel_ne eqik] using hnik
      by_cases hWk0 : W k = 0
      · have hwk0 : w ⟨k, xk⟩ = 0 := hW_zero k hWk0 xk
        have hzero : (∑ ja : Q, ∑ xa : M ja, ∑ jb : Q, ∑ xb : M jb,
            if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
            then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) = 0 :=
          Finset.sum_eq_zero fun ja _ => Finset.sum_eq_zero fun xa _ =>
            Finset.sum_eq_zero fun jb _ => Finset.sum_eq_zero fun xb _ => by
              split_ifs <;> simp [f, lexHallFlow, eqik, show lexW w k = 0 from hWk0]
        rw [hzero, hwk0, mul_zero]
      · have hWk_pos : 0 < W k := lt_of_le_of_ne (hW_nn k) (Ne.symm hWk0)
        let term : Q → Q → ℝ := fun ja jb =>
          ∑ xa : M ja, ∑ xb : M jb,
            if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
            then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0
        have hsum_swap : (∑ ja : Q, ∑ xa : M ja, ∑ jb : Q, ∑ xb : M jb,
              if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
              then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) =
            ∑ ja : Q, ∑ jb : Q, term ja jb := by
          refine Finset.sum_congr rfl fun ja _ => ?_
          exact Finset.sum_comm
        rw [hsum_swap]
        have hterm_eq : ∀ ja jb : Q, term ja jb ≤
            if (ja, jb) ∈ univGamma TQ.rel i k then
              pm i xi * (w ⟨k, xk⟩ / W k) * cQ.f (i, k) (ja, jb)
            else 0 := by
          intro ja jb
          dsimp only [term]
          by_cases hmemQ : (ja, jb) ∈ univGamma TQ.rel i k
          · simp only [hmemQ, ↓reduceIte]
            by_cases hja : ja = i
            · subst hja
              by_cases hjb : jb = k
              · subst hjb
                have hno : ∀ (xa : M ja) (xb : M jb),
                    ¬ ((⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ja, xi⟩ ⟨jb,
                      xk⟩) := by
                  intro xa xb hmem
                  rw [hGamma_diff_mem eqik hnik' xi xk xa xb] at hmem
                  rcases hmem with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ <;> exact hne rfl
                have hz : (∑ xa : M ja, ∑ xb : M jb,
                    if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ja, xi⟩ ⟨jb, xk⟩
                    then f (⟨ja, xi⟩, ⟨jb, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) = 0 :=
                  Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xb _ => by simp [hno xa xb]
                rw [hz]
                exact mul_nonneg (mul_nonneg (hpm_nn _ _) (div_nonneg (hw _) (hW_nn _)))
                  (cQ.f_nonneg _ _)
              · by_cases hWb0 : W jb = 0
                · have hz : (∑ xa : M ja, ∑ xb : M jb,
                      if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ja, xi⟩ ⟨k, xk⟩
                      then f (⟨ja, xi⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) = 0 :=
                    Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xb _ => by
                      split_ifs <;> simp [f, lexHallFlow, eqik, show lexW w jb = 0 from hWb0]
                  rw [hz]
                  exact mul_nonneg (mul_nonneg (hpm_nn _ _) (div_nonneg (hw _) (hW_nn _)))
                    (cQ.f_nonneg _ _)
                · have hsum_xa : ∀ xa : M ja,
                      (∑ xb : M jb,
                        if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ja, xi⟩ ⟨k,
                          xk⟩
                        then f (⟨ja, xi⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) =
                      if xa = xi then pm ja xi * (w ⟨k, xk⟩ / W k) * cQ.f (ja, k) (ja, jb) else 0 :=
                        by
                    intro xa
                    by_cases hxa : xa = xi
                    · subst hxa
                      simp only [↓reduceIte]
                      have hmem_all : ∀ xb : M jb,
                          (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ja, xa⟩ ⟨k,
                            xk⟩ := by
                        intro xb
                        rw [hGamma_diff_mem eqik hnik' xa xk xa xb]
                        exact Or.inl ⟨rfl, hjb, rfl, rfl, hmemQ⟩
                      have h1 : (∑ xb : M jb,
                            if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ja,
                              xa⟩ ⟨k, xk⟩
                            then f (⟨ja, xa⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) =
                          ∑ xb : M jb, (w ⟨k, xk⟩ / W k) * pm ja xa * (w ⟨jb, xb⟩ / W jb) *
                              cQ.f (ja, k) (ja, jb) := by
                        refine Finset.sum_congr rfl fun xb _ => ?_
                        simp only [hmem_all xb, ↓reduceIte, f, lexHallFlow, eqik,
                          show lexW w k ≠ 0 from hWk0, show lexW w jb ≠ 0 from hWb0,
                          or_self, ↓reduceDIte, W]
                      rw [h1]
                      calc ∑ xb : M jb, (w ⟨k, xk⟩ / W k) * pm ja xa * (w ⟨jb, xb⟩ / W jb) *
                            cQ.f (ja, k) (ja, jb)
                          = (pm ja xa * (w ⟨k, xk⟩ / W k) * cQ.f (ja, k) (ja, jb) / W jb) *
                            ∑ xb : M jb, w ⟨jb, xb⟩ := by
                            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xb _ => ?_; ring
                        _ = pm ja xa * (w ⟨k, xk⟩ / W k) * cQ.f (ja, k) (ja, jb) := by
                            change (_ / W jb) * W jb = _; field_simp [hWb0]
                    · simp only [hxa, ↓reduceIte]
                      refine Finset.sum_eq_zero fun xb _ => ?_
                      have hnot : ¬ ((⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ja,
                        xi⟩ ⟨k, xk⟩) := by
                        rw [hGamma_diff_mem eqik hnik' xi xk xa xb]
                        rintro (⟨_, _, h, hx, _⟩ | ⟨_, hne, _⟩)
                        · exact hxa (by simpa using hx)
                        · exact hne rfl
                      simp [hnot]
                  rw [Finset.sum_congr rfl fun xa _ => hsum_xa xa, Finset.sum_ite_eq']
                  simp [Finset.mem_univ]
            · by_cases hjb : jb = k
              · subst hjb
                have hsum_xa : (∑ xa : M ja, ∑ xb : M jb,
                      if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨jb, xk⟩
                      then f (⟨i, xi⟩, ⟨jb, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) =
                    pm i xi * (w ⟨jb, xk⟩ / W jb) * cQ.f (i, jb) (ja, jb) := by
                  have hinner : ∀ xa : M ja,
                      (∑ xb : M jb,
                        if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨jb,
                          xk⟩
                        then f (⟨i, xi⟩, ⟨jb, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) =
                      pm i xi * (w ⟨jb, xk⟩ / W jb) * pm ja xa * cQ.f (i, jb) (ja, jb) := by
                    intro xa
                    have hxb_eq : ∀ xb : M jb,
                        (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨jb,
                          xk⟩
                         then f (⟨i, xi⟩, ⟨jb, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) =
                        if xb = xk then pm i xi * (w ⟨jb, xk⟩ / W jb) * pm ja xa * cQ.f (i, jb) (ja,
                          jb) else 0 := by
                      intro xb
                      by_cases hxb : xb = xk
                      · subst hxb
                        have hmem : (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i,
                          xi⟩ ⟨jb, xb⟩ := by
                          rw [hGamma_diff_mem eqik hnik' xi xb xa xb]
                          exact Or.inr ⟨rfl, hja, rfl, rfl, hmemQ⟩
                        have hne_ij : ¬ i = ja := fun h => hja h.symm
                        simp only [hmem, ↓reduceIte, f, lexHallFlow, eqik,
                          show lexW w jb ≠ 0 from hWk0, or_self, hne_ij, ↓reduceDIte, W]
                      · have hnot : ¬ ((⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma
                        (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨jb, xk⟩) := by
                          rw [hGamma_diff_mem eqik hnik' xi xk xa xb]
                          rintro (⟨hne, _⟩ | ⟨_, _, _, hx, _⟩)
                          · exact hja hne
                          · exact hxb (by simpa using hx)
                        simp [hnot, hxb]
                    rw [Finset.sum_congr rfl fun xb _ => hxb_eq xb, Finset.sum_ite_eq']
                    simp [Finset.mem_univ]
                  rw [Finset.sum_congr rfl fun xa _ => hinner xa]
                  calc ∑ xa : M ja, pm i xi * (w ⟨jb, xk⟩ / W jb) * pm ja xa * cQ.f (i, jb) (ja, jb)
                      = pm i xi * (w ⟨jb, xk⟩ / W jb) * cQ.f (i, jb) (ja, jb) * ∑ xa : M ja,
                        pm ja xa := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xa _ => ?_; ring
                    _ = pm i xi * (w ⟨jb, xk⟩ / W jb) * cQ.f (i, jb) (ja, jb) := by
                        rw [hpm_sum ja, mul_one]
                rw [hsum_xa]
              · have hz : (∑ xa : M ja, ∑ xb : M jb,
                    if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
                    then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) = 0 :=
                  Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xb _ => by
                    have hnot : ¬ ((⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i,
                      xi⟩ ⟨k, xk⟩) := by
                      rw [hGamma_diff_mem eqik hnik' xi xk xa xb]
                      rintro (⟨hne, _⟩ | ⟨hne, _⟩)
                      · exact hja hne
                      · exact hjb hne
                    simp [hnot]
                rw [hz]
                exact mul_nonneg (mul_nonneg (hpm_nn _ _) (div_nonneg (hw _) (hW_nn _)))
                  (cQ.f_nonneg _ _)
          · simp only [hmemQ, ↓reduceIte]
            have hz : (∑ xa : M ja, ∑ xb : M jb,
                if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
                then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) = 0 :=
              Finset.sum_eq_zero fun xa _ => Finset.sum_eq_zero fun xb _ => by
                by_cases hmem : (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i,
                  xi⟩ ⟨k, xk⟩
                · rw [hGamma_diff_mem eqik hnik' xi xk xa xb] at hmem
                  rcases hmem with ⟨_, _, _, _, hQ⟩ | ⟨_, _, _, _, hQ⟩ <;> exact (hmemQ hQ).elim
                · simp [hmem]
            rw [hz]
        have htot : ∑ ja : Q, ∑ jb : Q, term ja jb ≤
            pm i xi * (w ⟨k, xk⟩ / W k) * ∑ ab ∈ univGamma TQ.rel i k, cQ.f (i, k) ab := by
          calc ∑ ja : Q, ∑ jb : Q, term ja jb
              ≤ ∑ ja : Q, ∑ jb : Q,
                  (if (ja, jb) ∈ univGamma TQ.rel i k
                   then pm i xi * (w ⟨k, xk⟩ / W k) * cQ.f (i, k) (ja, jb) else 0) :=
                Finset.sum_le_sum fun ja _ => Finset.sum_le_sum fun jb _ => hterm_eq ja jb
            _ = pm i xi * (w ⟨k, xk⟩ / W k) * ∑ ab ∈ univGamma TQ.rel i k, cQ.f (i, k) ab := by
                symm
                rw [hsum_ite_Q, Fintype.sum_prod_type, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ja _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun jb _ => by split_ifs <;> ring
        have hsupQ := cQ.supply_le i k hnik'
        calc ∑ ja : Q, ∑ jb : Q, term ja jb
            ≤ pm i xi * (w ⟨k, xk⟩ / W k) * ∑ ab ∈ univGamma TQ.rel i k, cQ.f (i, k) ab := htot
          _ ≤ pm i xi * (w ⟨k, xk⟩ / W k) * (pQ i * W k) :=
              mul_le_mul_of_nonneg_left hsupQ (mul_nonneg (hpm_nn _ _) (div_nonneg (hw _)
                (hW_nn _)))
          _ = p ⟨i, xi⟩ * w ⟨k, xk⟩ := by
              dsimp only [p]; field_simp [hWk0]
open Classical in
private lemma lexHallFlow_demand_ge
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (hTQ : IsTournament TQ) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (pQ : Q → ℝ) (hpQ : ∀ j, 0 ≤ pQ j)
    (cQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (pm : ∀ j : Q, M j → ℝ) (hpm_nn : ∀ j x, 0 ≤ pm j x) (hpm_sum : ∀ j, ∑ x : M j, pm j x = 1)
    (hpm_cert : ∀ j : Q, 0 < pQ j → Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pm j))) :
    ∀ a b : Σ j, M j, a ≠ b → ¬ (lexTournament TQ TM).rel b a →
      (pQ a.1 * pm a.1 a.2) * w b ≤
        ∑ ik ∈ (nonArcs (lexTournament TQ TM).rel).filter
          (fun ik => (a, b) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2),
          lexHallFlow TQ TM w pQ cQ pm hpm_cert ik (a, b) := by
  let W : Q → ℝ := lexW w
  have hW_nn : ∀ j : Q, 0 ≤ W j := fun j => Finset.sum_nonneg fun x _ => hw ⟨j, x⟩
  have hW_zero : ∀ j : Q, W j = 0 → ∀ x : M j, w ⟨j, x⟩ = 0 := fun j h0 x =>
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hw ⟨j, y⟩).mp h0 x (Finset.mem_univ x)
  let fm := lexHallModFlow TM w pQ pm hpm_cert
  let p : (Σ j, M j) → ℝ := fun x => pQ x.1 * pm x.1 x.2
  let f := lexHallFlow TQ TM w pQ cQ pm hpm_cert
  have hf_nn : ∀ ik ab, 0 ≤ f ik ab :=
    lexHallFlow_nonneg TQ TM w hw pQ hpQ cQ pm hpm_nn hpm_cert
  have hsum_ite_S : ∀ (s : Finset (Sigma M × Sigma M)) (g : (Sigma M × Sigma M) → ℝ),
      ∑ x ∈ s, g x = ∑ x : Sigma M × Sigma M, if x ∈ s then g x else 0 := fun s g => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_ite_Q : ∀ (s : Finset (Q × Q)) (g : (Q × Q) → ℝ),
      ∑ x ∈ s, g x = ∑ x : Q × Q, if x ∈ s then g x else 0 := fun s g => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_ite_M : ∀ (j : Q) (s : Finset (M j × M j)) (g : (M j × M j) → ℝ),
      ∑ x ∈ s, g x = ∑ x : M j × M j, if x ∈ s then g x else 0 := fun j s g => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hGamma_iff_same := @lexGamma_same_iff _ _ _ _ _ _ TQ TM
  have hGamma_diff_mem := @lexGamma_diff_iff _ _ _ _ _ _ TQ hTQ TM
  · rintro ⟨a, xa⟩ ⟨b, xb⟩ hab hnba
    rw [hsum_ite_S, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sigma]
    have hfilt : ∀ (i : Sigma M) (k : Sigma M),
        ((i, k) ∈ (nonArcs (lexTournament TQ TM).rel).filter
          (fun ik => (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2)) ↔
        (¬ (lexTournament TQ TM).rel i k ∧
          (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel i k) := by
      intro i k
      simp [nonArcs]
    have hrew_sum : (∑ i : Q, ∑ xi : M i, ∑ k : Q, ∑ xk : M k,
          if (⟨⟨i, xi⟩, ⟨k, xk⟩⟩ : Sigma M × Sigma M) ∈ (nonArcs (lexTournament TQ TM).rel).filter
              (fun ik => (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2)
          then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨b, xb⟩) else 0) =
        ∑ i : Q, ∑ xi : M i, ∑ k : Q, ∑ xk : M k,
          if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
              (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
          then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨b, xb⟩) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun xi _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun xk _ => ?_
      by_cases h1 : (⟨⟨i, xi⟩, ⟨k, xk⟩⟩ : Sigma M × Sigma M) ∈ (nonArcs
        (lexTournament TQ TM).rel).filter
          (fun ik => (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2)
      · have h2 := (hfilt ⟨i, xi⟩ ⟨k, xk⟩).mp h1
        simp [h1, h2]
      · have h2 : ¬ (¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
            (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩) :=
          fun h => h1 ((hfilt ⟨i, xi⟩ ⟨k, xk⟩).mpr h)
        simp [h1, h2]
    rw [hrew_sum]
    by_cases eqab : a = b
    · subst eqab
      have hab' : xa ≠ xb := fun h => hab (congrArg (Sigma.mk a) h)
      have hnba' : ¬ (TM a).rel xb xa := by simpa [lexRel_same] using hnba
      by_cases hpa : 0 < pQ a
      · have hterm_ge : pQ a * ∑ ik ∈ (nonArcs (TM a).rel).filter (fun ik => (xa, xb) ∈ univGamma
        (TM a).rel ik.1 ik.2),
              fm a ik (xa, xb) ≤
            ∑ i : Q, ∑ xi : M i, ∑ k : Q, ∑ xk : M k,
              if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
                  (⟨a, xa⟩, ⟨a, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
              then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨a, xb⟩) else 0 := by
          let g : ∀ i : Q, M i → ∀ k : Q, M k → ℝ := fun i xi k xk =>
            if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
                (⟨a, xa⟩, ⟨a, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
            then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨a, xb⟩) else 0
          have hsub1 : ∀ i k : Q, ∀ (xi : M i) (xk : M k), 0 ≤ g i xi k xk :=
            fun i k xi xk => by
              dsimp only [g]
              split_ifs
              · exact hf_nn (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨a, xb⟩)
              · exact le_rfl
          have hle_i : (∑ xi : M a, ∑ k : Q, ∑ xk : M k, g a xi k xk) ≤
              ∑ i : Q, ∑ xi : M i, ∑ k : Q, ∑ xk : M k, g i xi k xk :=
            Finset.single_le_sum
              (f := fun i => ∑ xi : M i, ∑ k : Q, ∑ xk : M k, g i xi k xk)
              (fun i _ => Finset.sum_nonneg fun xi _ =>
                Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun xk _ => hsub1 i k xi xk)
              (Finset.mem_univ a)
          have hle_k : (∑ xi : M a, ∑ xk : M a, g a xi a xk) ≤
              ∑ xi : M a, ∑ k : Q, ∑ xk : M k, g a xi k xk :=
            Finset.sum_le_sum fun xi _ =>
              Finset.single_le_sum
                (f := fun k => ∑ xk : M k, g a xi k xk)
                (fun k _ => Finset.sum_nonneg fun xk _ => hsub1 a k xi xk)
                (Finset.mem_univ a)
          have heq_a : (∑ xi : M a, ∑ xk : M a, g a xi a xk) =
            pQ a * ∑ ik ∈ (nonArcs (TM a).rel).filter (fun ik => (xa, xb) ∈ univGamma
              (TM a).rel ik.1 ik.2),
              fm a ik (xa, xb) := by
            dsimp only [g]
            rw [hsum_ite_M a, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun xi _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun xk _ => ?_
            have hcond_iff : (¬ (lexTournament TQ TM).rel ⟨a, xi⟩ ⟨a, xk⟩ ∧
                (⟨a, xa⟩, ⟨a, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨a, xi⟩ ⟨a, xk⟩) ↔
                ((xi, xk) ∈ (nonArcs (TM a).rel).filter (fun ik => (xa, xb) ∈ univGamma
                  (TM a).rel ik.1 ik.2)) := by
              simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ, true_and]
              rw [lexRel_same, hGamma_iff_same]
            by_cases hc : (xi, xk) ∈ (nonArcs (TM a).rel).filter (fun ik => (xa, xb) ∈ univGamma
              (TM a).rel ik.1 ik.2)
            · have hc' := hcond_iff.mpr hc
              simp [hc, hc', f, lexHallFlow, fm]
            · have hc' : ¬ (¬ (lexTournament TQ TM).rel ⟨a, xi⟩ ⟨a, xk⟩ ∧
                  (⟨a, xa⟩, ⟨a, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨a, xi⟩ ⟨a, xk⟩) :=
                fun h => hc (hcond_iff.mp h)
              simp [hc, hc']
          exact le_trans (le_trans heq_a.symm.le hle_k) hle_i
        have hdem := (Classical.choice (hpm_cert a hpa)).demand_ge xa xb hab' hnba'
        have hfm_eq : ∑ ik ∈ (nonArcs (TM a).rel).filter (fun ik => (xa, xb) ∈ univGamma
          (TM a).rel ik.1 ik.2),
              fm a ik (xa, xb) =
            ∑ ik ∈ (nonArcs (TM a).rel).filter (fun ik => (xa, xb) ∈ univGamma
              (TM a).rel ik.1 ik.2),
              (Classical.choice (hpm_cert a hpa)).f ik (xa, xb) :=
          Finset.sum_congr rfl fun ik _ => by simp [fm, lexHallModFlow, hpa]
        rw [hfm_eq] at hterm_ge
        calc p ⟨a, xa⟩ * w ⟨a, xb⟩
            = pQ a * (pm a xa * w ⟨a, xb⟩) := by dsimp only [p]; ring
          _ ≤ pQ a * ∑ ik ∈ (nonArcs (TM a).rel).filter (fun ik => (xa, xb) ∈ univGamma
            (TM a).rel ik.1 ik.2),
                (Classical.choice (hpm_cert a hpa)).f ik (xa, xb) := mul_le_mul_of_nonneg_left hdem
                  (le_of_lt hpa)
          _ ≤ _ := hterm_ge
      · have hpaz : pQ a = 0 := le_antisymm (not_lt.mp hpa) (hpQ a)
        rw [hpaz, zero_mul, zero_mul]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun xi _ =>
          Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun xk _ => by
            split_ifs
            · exact hf_nn (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨a, xb⟩)
            · exact le_rfl
    · have hnba' : ¬ TQ.rel b a := by simpa [lexRel_ne (Ne.symm eqab)] using hnba
      have hab_rel : TQ.rel a b := (hTQ a b eqab).mpr hnba'
      by_cases hWb0 : W b = 0
      · have hwb0 : w ⟨b, xb⟩ = 0 := hW_zero b hWb0 xb
        rw [hwb0, mul_zero]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun xi _ =>
          Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun xk _ => by
            split_ifs
            · exact hf_nn (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨b, xb⟩)
            · exact le_rfl
      · let dterm : Q → Q → ℝ := fun i k =>
          ∑ xi : M i, ∑ xk : M k,
            if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
                (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
            then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨b, xb⟩) else 0
        have hsum_swap : (∑ i : Q, ∑ xi : M i, ∑ k : Q, ∑ xk : M k,
              if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
                  (⟨a, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
              then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨b, xb⟩) else 0) =
            ∑ i : Q, ∑ k : Q, dterm i k := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [hsum_swap]
        have hdterm_ge : ∀ i k : Q,
            (if (i, k) ∈ (nonArcs TQ.rel).filter (fun ik => (a, b) ∈ univGamma TQ.rel ik.1 ik.2)
             then pm a xa * (w ⟨b, xb⟩ / W b) * cQ.f (i, k) (a, b) else 0) ≤ dterm i k := by
          intro i k
          by_cases hikQ : (i, k) ∈ (nonArcs TQ.rel).filter (fun ik => (a, b) ∈
            univGamma TQ.rel ik.1 ik.2)
          · simp only [hikQ, ↓reduceIte]
            simp only [Finset.mem_filter, nonArcs, Finset.mem_product, Finset.mem_univ,
              true_and] at hikQ
            obtain ⟨hnik, hmemQ⟩ := hikQ
            have hik : i ≠ k := fun h => hnik (h ▸ TQ.refl i)
            have hnot_both : ¬ (i = a ∧ k = b) := by
              rintro ⟨rfl, rfl⟩; exact hnik hab_rel
            have hk_cases : (i = a ∧ k ≠ b) ∨ (k = b ∧ i ≠ a) := by
              have hmemQ' := (Finset.mem_filter.mp hmemQ).2.2.2
              rcases hmemQ' with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact Or.inr ⟨rfl, fun h => hnot_both ⟨h, rfl⟩⟩
              · exact Or.inl ⟨rfl, fun h => hnot_both ⟨rfl, h⟩⟩
            rcases hk_cases with ⟨rfl, hkb⟩ | ⟨rfl, hia⟩
            · by_cases hWk0 : W k = 0
              · have hcz : cQ.f (i, k) (i, b) = 0 := by
                  have hsupQ := cQ.supply_le i k hnik
                  have hWk0' : (∑ x : M k, w ⟨k, x⟩) = 0 := hWk0
                  rw [hWk0', mul_zero] at hsupQ
                  have hle := Finset.single_le_sum (fun ab _ => cQ.f_nonneg (i, k) ab) hmemQ
                  exact le_antisymm (le_trans hle hsupQ) (cQ.f_nonneg _ _)
                rw [hcz, mul_zero]
                exact Finset.sum_nonneg fun xi _ => Finset.sum_nonneg fun xk _ => by
                  split_ifs
                  · exact hf_nn (⟨i, xi⟩, ⟨k, xk⟩) (⟨i, xa⟩, ⟨b, xb⟩)
                  · exact le_rfl
              · have hsingle : (∑ xk : M k,
                    if ¬ (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k, xk⟩ ∧
                        (⟨i, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k, xk⟩
                    then f (⟨i, xa⟩, ⟨k, xk⟩) (⟨i, xa⟩, ⟨b, xb⟩) else 0) ≤ dterm i k :=
                  Finset.single_le_sum
                    (f := fun xi => ∑ xk : M k,
                      if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
                          (⟨i, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
                      then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨i, xa⟩, ⟨b, xb⟩) else 0)
                    (fun xi _ => Finset.sum_nonneg fun xk _ => by
                      split_ifs
                      · exact hf_nn (⟨i, xi⟩, ⟨k, xk⟩) (⟨i, xa⟩, ⟨b, xb⟩)
                      · exact le_rfl)
                    (Finset.mem_univ xa)
                have heq : (∑ xk : M k,
                      if ¬ (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k, xk⟩ ∧
                          (⟨i, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k, xk⟩
                      then f (⟨i, xa⟩, ⟨k, xk⟩) (⟨i, xa⟩, ⟨b, xb⟩) else 0) =
                    pm i xa * (w ⟨b, xb⟩ / W b) * cQ.f (i, k) (i, b) := by
                  have hterm : ∀ xk : M k,
                      (if ¬ (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k, xk⟩ ∧
                          (⟨i, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k, xk⟩
                       then f (⟨i, xa⟩, ⟨k, xk⟩) (⟨i, xa⟩, ⟨b, xb⟩) else 0) =
                      (w ⟨k, xk⟩ / W k) * pm i xa * (w ⟨b, xb⟩ / W b) * cQ.f (i, k) (i, b) := by
                    intro xk
                    have hnrel : ¬ (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k, xk⟩ := by
                      simpa [lexRel_ne hik] using hnik
                    have hmem : (⟨i, xa⟩, ⟨b, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xa⟩ ⟨k,
                      xk⟩ := by
                      rw [hGamma_diff_mem hik hnik xa xk xa xb]
                      exact Or.inl ⟨rfl, hkb.symm, rfl, rfl, hmemQ⟩
                    simp only [hnrel, hmem, not_false_eq_true, and_true, ↓reduceIte, f,
                      lexHallFlow, hik, show lexW w k ≠ 0 from hWk0, show lexW w b ≠ 0 from hWb0,
                      or_self, ↓reduceDIte, W]
                  rw [Finset.sum_congr rfl fun xk _ => hterm xk]
                  calc ∑ xk : M k, (w ⟨k, xk⟩ / W k) * pm i xa * (w ⟨b, xb⟩ / W b) * cQ.f (i, k) (i,
                    b)
                      = (pm i xa * (w ⟨b, xb⟩ / W b) * cQ.f (i, k) (i, b) / W k) * ∑ xk : M k, w ⟨k,
                        xk⟩ := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xk _ => ?_; ring
                    _ = pm i xa * (w ⟨b, xb⟩ / W b) * cQ.f (i, k) (i, b) := by
                        change (_ / W k) * W k = _; field_simp [hWk0]
                exact heq.symm.trans_le hsingle
            · have hsingle : (∑ xi : M i,
                  if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xb⟩ ∧
                      (⟨a, xa⟩, ⟨k, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xb⟩
                  then f (⟨i, xi⟩, ⟨k, xb⟩) (⟨a, xa⟩, ⟨k, xb⟩) else 0) ≤ dterm i k :=
                Finset.sum_le_sum fun xi _ =>
                  Finset.single_le_sum
                    (f := fun xk =>
                      if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩ ∧
                          (⟨a, xa⟩, ⟨k, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xk⟩
                      then f (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨k, xb⟩) else 0)
                    (fun xk _ => by
                      split_ifs
                      · exact hf_nn (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨k, xb⟩)
                      · exact le_rfl)
                    (Finset.mem_univ xb)
              have heq : (∑ xi : M i,
                    if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xb⟩ ∧
                        (⟨a, xa⟩, ⟨k, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xb⟩
                    then f (⟨i, xi⟩, ⟨k, xb⟩) (⟨a, xa⟩, ⟨k, xb⟩) else 0) =
                  pm a xa * (w ⟨k, xb⟩ / W k) * cQ.f (i, k) (a, k) := by
                have hterm : ∀ xi : M i,
                    (if ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xb⟩ ∧
                        (⟨a, xa⟩, ⟨k, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xb⟩
                     then f (⟨i, xi⟩, ⟨k, xb⟩) (⟨a, xa⟩, ⟨k, xb⟩) else 0) =
                    pm i xi * (w ⟨k, xb⟩ / W k) * pm a xa * cQ.f (i, k) (a, k) := by
                  intro xi
                  have hnrel : ¬ (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k, xb⟩ := by
                    simpa [lexRel_ne hik] using hnik
                  have hmem : (⟨a, xa⟩, ⟨k, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨i, xi⟩ ⟨k,
                    xb⟩ := by
                    rw [hGamma_diff_mem hik hnik xi xb xa xb]
                    exact Or.inr ⟨rfl, hia.symm, rfl, rfl, hmemQ⟩
                  simp only [hnrel, hmem, not_false_eq_true, and_true, ↓reduceIte, f, lexHallFlow,
                    hik, show lexW w k ≠ 0 from hWb0, or_self, hia, ↓reduceDIte, W]
                rw [Finset.sum_congr rfl fun xi _ => hterm xi]
                calc ∑ xi : M i, pm i xi * (w ⟨k, xb⟩ / W k) * pm a xa * cQ.f (i, k) (a, k)
                    = pm a xa * (w ⟨k, xb⟩ / W k) * cQ.f (i, k) (a, k) * ∑ xi : M i, pm i xi := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xi _ => ?_; ring
                  _ = pm a xa * (w ⟨k, xb⟩ / W k) * cQ.f (i, k) (a, k) := by
                      rw [hpm_sum i, mul_one]
              exact heq.symm.trans_le hsingle
          · simp only [hikQ, ↓reduceIte]
            exact Finset.sum_nonneg fun xi _ => Finset.sum_nonneg fun xk _ => by
              split_ifs
              · exact hf_nn (⟨i, xi⟩, ⟨k, xk⟩) (⟨a, xa⟩, ⟨b, xb⟩)
              · exact le_rfl
        have htot : pm a xa * (w ⟨b, xb⟩ / W b) *
              ∑ ik ∈ (nonArcs TQ.rel).filter (fun ik => (a, b) ∈ univGamma TQ.rel ik.1 ik.2),
                cQ.f ik (a, b) ≤ ∑ i : Q, ∑ k : Q, dterm i k := by
          calc pm a xa * (w ⟨b, xb⟩ / W b) *
                ∑ ik ∈ (nonArcs TQ.rel).filter (fun ik => (a, b) ∈ univGamma TQ.rel ik.1 ik.2),
                  cQ.f ik (a, b)
              = ∑ i : Q, ∑ k : Q,
                  (if (i, k) ∈ (nonArcs TQ.rel).filter (fun ik => (a, b) ∈
                    univGamma TQ.rel ik.1 ik.2)
                   then pm a xa * (w ⟨b, xb⟩ / W b) * cQ.f (i, k) (a, b) else 0) := by
                rw [hsum_ite_Q, Fintype.sum_prod_type, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            _ ≤ ∑ i : Q, ∑ k : Q, dterm i k :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hdterm_ge i k
        have hdemQ := cQ.demand_ge a b eqab hnba'
        calc p ⟨a, xa⟩ * w ⟨b, xb⟩
            = pm a xa * (w ⟨b, xb⟩ / W b) * (pQ a * W b) := by
              dsimp only [p]; field_simp [hWb0]
          _ ≤ pm a xa * (w ⟨b, xb⟩ / W b) *
                ∑ ik ∈ (nonArcs TQ.rel).filter (fun ik => (a, b) ∈ univGamma TQ.rel ik.1 ik.2),
                  cQ.f ik (a, b) :=
              mul_le_mul_of_nonneg_left hdemQ (mul_nonneg (hpm_nn _ _) (div_nonneg (hw _)
                (hW_nn _)))
          _ ≤ ∑ i : Q, ∑ k : Q, dterm i k := htot

open Classical in
/-- Unconditional lexicographic closure of `HallFlowCert` with explicit fiber distributions `pm`:
a quotient `HallFlowCert` on `(Q, W, pQ)` plus module `HallFlowCert`s on active fibers (`0 < pQ j`)
lift to `(Q[M_j], w, fun x => pQ x.1 * pm x.1 x.2)`. -/
theorem hallFlowCert_lexProduct_closure
    {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (hTQ : IsTournament TQ) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (pQ : Q → ℝ) (hpQ : ∀ j, 0 ≤ pQ j)
    (cQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (pm : ∀ j : Q, M j → ℝ) (hpm_nn : ∀ j x, 0 ≤ pm j x)
    (hpm_sum : ∀ j, ∑ x : M j, pm j x = 1)
    (hpm_cert : ∀ j : Q, 0 < pQ j →
      Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pm j))) :
    Nonempty (HallFlowCert (lexTournament TQ TM) w (fun x => pQ x.1 * pm x.1 x.2)) :=
  ⟨⟨lexHallFlow TQ TM w pQ cQ pm hpm_cert,
    lexHallFlow_nonneg TQ TM w hw pQ hpQ cQ pm hpm_nn hpm_cert,
    lexHallFlow_supply_le TQ hTQ TM w hw pQ hpQ cQ pm hpm_nn hpm_sum hpm_cert,
    lexHallFlow_demand_ge TQ hTQ TM w hw pQ hpQ cQ pm hpm_nn hpm_sum hpm_cert⟩⟩

-- === Part 5B: Q_9 & T19_reg exact Farkas refutation and HallFlowCert ===

private def q9Adj : Fin 9 → Fin 9 → Bool
  | 0, 0 | 0, 3 | 0, 4 | 0, 5 | 0, 6 | 0, 7 | 0, 8 => true
  | 1, 0 | 1, 1 | 1, 3 | 1, 7 | 1, 8 => true
  | 2, 0 | 2, 1 | 2, 2 | 2, 5 => true
  | 3, 2 | 3, 3 | 3, 4 | 3, 6 | 3, 8 => true
  | 4, 1 | 4, 2 | 4, 4 | 4, 7 => true
  | 5, 1 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7 => true
  | 6, 1 | 6, 2 | 6, 4 | 6, 6 => true
  | 7, 2 | 7, 3 | 7, 6 | 7, 7 => true
  | 8, 2 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 => true
  | _, _ => false

private def q9Rel : ReflRel (Fin 9) where
  rel u v := q9Adj u v = true
  refl u := by fin_cases u <;> rfl

private lemma q9_isTournament : IsTournament q9Rel := by
  intro u v huv
  have hdec : ∀ a b : Fin 9, a ≠ b → (q9Adj a b = true ↔ q9Adj b a = false) := by decide
  simpa [q9Rel, Bool.not_eq_true] using hdec u v huv

private def w9Nat : Fin 9 → ℕ := ![3, 3, 5, 3, 1, 1, 1, 1, 1]

private def w9Vec : Fin 9 → ℝ := fun j => (w9Nat j : ℝ)

private def q9Deq : Fin 9 → ℤ := ![0, 0, 0, 0, 0, 0, -15, 0, 0]

private def q9Dsup (i k : Fin 9) : ℤ :=
  if i == k || q9Adj i k then 0
  else if i != 6 then 12
  else if k == 0 then 16
  else if k == 5 then 15
  else if k == 7 then 63
  else 0

private def q9Ddem (a b : Fin 9) : ℤ :=
  if a == b || !q9Adj a b then 0
  else if a != 6 then 12
  else if b == 2 then 15
  else if b == 4 then 63
  else 0

private def q9FarkasCheck : Bool :=
  (List.finRange 9).all (fun i => (List.finRange 9).all (fun k =>
    0 ≤ q9Dsup i k && 0 ≤ q9Ddem i k)) &&
  (List.finRange 9).all (fun u => (List.finRange 9).all (fun a =>
    if u == a || !q9Adj u a then true
    else
      let colH := q9Deq u - q9Deq a +
        (List.finRange 9).foldl (fun acc k =>
          if k != u && k != a && !q9Adj u k && q9Adj a k
          then acc + (w9Nat k : ℤ) * q9Dsup u k else acc) 0 -
        (List.finRange 9).foldl (fun acc b =>
          if b != u && b != a && q9Adj a b && !q9Adj u b
          then acc + (w9Nat b : ℤ) * q9Ddem a b else acc) 0
      0 ≤ colH)) &&
  (List.finRange 9).all (fun i => (List.finRange 9).all (fun b =>
    if i == b || !q9Adj i b then true
    else (List.finRange 9).all (fun k =>
      if k != i && k != b && q9Adj b k && !q9Adj i k
      then q9Ddem i b ≤ q9Dsup i k else true))) &&
  (((List.finRange 9).foldl (fun acc i => acc +
      (w9Nat i : ℤ) * (List.finRange 9).foldl (fun acc2 k =>
        acc2 + q9Dsup i k * (w9Nat k : ℤ)) 0) 0 -
    (List.finRange 9).foldl (fun acc a => acc +
      (w9Nat a : ℤ) * (List.finRange 9).foldl (fun acc2 b =>
        acc2 + q9Ddem a b * (w9Nat b : ℤ)) 0) 0) == -12)

private lemma q9_farkas_bool : q9FarkasCheck = true := by decide

open Classical in
private lemma q9_farkas_refutes_eulerFactT2 :
    ¬ Nonempty (EulerFactT2Cert q9Rel w9Vec (fun j => w9Vec j / 19)) := by
  rintro ⟨cert⟩
  have hchk := q9_farkas_bool
  rw [q9FarkasCheck, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hnn_chk, hcolH_chk⟩, hcolF1_chk⟩, hrhs_eq⟩
  have hd_nn : ∀ i k : Fin 9, (0 : ℝ) ≤ (q9Dsup i k : ℝ) ∧ (0 : ℝ) ≤ (q9Ddem i k : ℝ) := by
    intro i k
    have h := List.all_eq_true.mp (List.all_eq_true.mp hnn_chk i (List.mem_finRange i)) k
      (List.mem_finRange k)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact ⟨Int.cast_nonneg h.1, Int.cast_nonneg h.2⟩
  have heq_zero : ∑ i : Fin 9, (q9Deq i : ℝ) * (∑ a : Fin 9, cert.h i a - ∑ u : Fin 9, cert.h u i) =
    0 :=
    Finset.sum_eq_zero fun i _ => by rw [cert.h_euler i, sub_self, mul_zero]
  have hsup_sum : ∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) *
      ((∑ b : Fin 9, cert.f1 i k b) +
       (∑ a : Fin 9, if a ≠ k ∧ q9Rel.rel a k then cert.h i a * w9Vec k else 0)) ≤
      ∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) * ((w9Vec i / 19) * w9Vec k) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hnik : ¬ q9Rel.rel i k
    · exact mul_le_mul_of_nonneg_left (cert.supply_le i k hnik) (hd_nn i k).1
    · have hrel : q9Adj i k = true := not_not.mp hnik
      have hz : q9Dsup i k = 0 := by simp [q9Dsup, hrel]
      simp [hz]
  have hdem_sum : ∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) * ((w9Vec a / 19) * w9Vec b) ≤
      ∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) *
        ((∑ k : Fin 9, cert.f1 a k b) +
         (∑ i : Fin 9, if ¬ q9Rel.rel i b then cert.h i a * w9Vec b else 0)) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases hab : a ≠ b ∧ ¬ q9Rel.rel b a
    · exact mul_le_mul_of_nonneg_left (cert.demand_ge a b hab.1 hab.2) (hd_nn a b).2
    · have hz : q9Ddem a b = 0 := by
        by_cases heq : a = b
        · simp [q9Ddem, heq]
        · have hba : q9Rel.rel b a := by by_contra hn; exact hab ⟨heq, hn⟩
          have hnba : ¬ q9Rel.rel a b := (q9_isTournament b a (Ne.symm heq)).mp hba
          have hfalse_adj : q9Adj a b = false := Bool.eq_false_iff.mpr hnba
          simp [q9Ddem, hfalse_adj]
      simp [hz]
  have hH_comb : 0 ≤ ∑ u : Fin 9, ∑ a : Fin 9,
      ((q9Deq u : ℝ) - (q9Deq a : ℝ) +
        (∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
          then (q9Dsup u k : ℝ) * w9Vec k else 0) -
        (∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
          then (q9Ddem a b : ℝ) * w9Vec b else 0)) * cert.h u a := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun a _ => ?_
    by_cases h0 : cert.h u a = 0
    · simp [h0]
    · obtain ⟨hne, hrel⟩ := cert.h_supp u a h0
      have hchk_ua := List.all_eq_true.mp
        (List.all_eq_true.mp hcolH_chk u (List.mem_finRange u)) a (List.mem_finRange a)
      have hcond : (u == a || !q9Adj u a) = false := by
        have h1 : (u == a) = false := beq_false_of_ne hne
        have h2 : q9Adj u a = true := hrel
        simp [h1, h2]
      dsimp only at hchk_ua
      rw [hcond, ite_eq_right_of_eq_false _ _ Bool.false_eq_true, decide_eq_true_eq] at hchk_ua
      have hcast : (0 : ℝ) ≤ ((q9Deq u - q9Deq a +
          (List.finRange 9).foldl (fun acc k =>
            if k != u && k != a && !q9Adj u k && q9Adj a k
            then acc + (w9Nat k : ℤ) * q9Dsup u k else acc) 0 -
          (List.finRange 9).foldl (fun acc b =>
            if b != u && b != a && q9Adj a b && !q9Adj u b
            then acc + (w9Nat b : ℤ) * q9Ddem a b else acc) 0 : ℤ) : ℝ) :=
        Int.cast_nonneg hchk_ua
      have hfold_eq : ∀ (P : Fin 9 → Prop) [DecidablePred P] (pb : Fin 9 → Bool)
          (hP : ∀ x : Fin 9, pb x = true ↔ P x) (g : Fin 9 → ℝ) (gi : Fin 9 → ℤ)
          (hg : ∀ x : Fin 9, (gi x : ℝ) = g x),
          (((List.finRange 9).foldl (fun acc x => if pb x then acc + gi x else acc) 0 : ℤ) : ℝ) =
            ∑ x : Fin 9, if P x then g x else 0 := by
        intro P _ pb hP g gi hg
        have hgen : ∀ (l : List (Fin 9)) (acc : ℤ),
            ((l.foldl (fun a x => if pb x then a + gi x else a) acc : ℤ) : ℝ) =
            (acc : ℝ) + (l.map fun x => if P x then g x else 0).sum := by
          intro l
          induction l with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih]
            by_cases hx : P x
            · have hxb : pb x = true := (hP x).mpr hx
              simp [hxb, hx, hg x]; ring
            · have hxb : pb x = false := Bool.eq_false_iff.mpr fun h => hx ((hP x).mp h)
              simp [hxb, hx]
        have hlist : (∑ x : Fin 9, if P x then g x else 0) =
            ((List.finRange 9).map fun x => if P x then g x else 0).sum := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
          simp [List.finRange_succ, add_assoc]
        rw [hlist]
        simpa using hgen (List.finRange 9) 0
      have hfold_sup : (((List.finRange 9).foldl (fun acc k =>
            if k != u && k != a && !q9Adj u k && q9Adj a k
            then acc + (w9Nat k : ℤ) * q9Dsup u k else acc) 0 : ℤ) : ℝ) =
          ∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
            then (q9Dsup u k : ℝ) * w9Vec k else 0 :=
        hfold_eq (fun k => k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k)
          (fun k => k != u && k != a && !q9Adj u k && q9Adj a k)
          (fun k => by
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', q9Rel, and_assoc]
            constructor
            · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, by simp [h3], h4⟩
            · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, Bool.eq_false_iff.mpr h3, h4⟩)
          (fun k => (q9Dsup u k : ℝ) * w9Vec k) (fun k => (w9Nat k : ℤ) * q9Dsup u k)
          (fun k => by simp [w9Vec, mul_comm])
      have hfold_dem : (((List.finRange 9).foldl (fun acc b =>
            if b != u && b != a && q9Adj a b && !q9Adj u b
            then acc + (w9Nat b : ℤ) * q9Ddem a b else acc) 0 : ℤ) : ℝ) =
          ∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
            then (q9Ddem a b : ℝ) * w9Vec b else 0 :=
        hfold_eq (fun b => b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b)
          (fun b => b != u && b != a && q9Adj a b && !q9Adj u b)
          (fun b => by
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', q9Rel, and_assoc]
            constructor
            · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by simp [h4]⟩
            · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, Bool.eq_false_iff.mpr h4⟩)
          (fun b => (q9Ddem a b : ℝ) * w9Vec b) (fun b => (w9Nat b : ℤ) * q9Ddem a b)
          (fun b => by simp [w9Vec, mul_comm])
      have hcoeff : 0 ≤ (q9Deq u : ℝ) - (q9Deq a : ℝ) +
          (∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
            then (q9Dsup u k : ℝ) * w9Vec k else 0) -
          (∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
            then (q9Ddem a b : ℝ) * w9Vec b else 0) := by
        rw [← hfold_sup, ← hfold_dem]
        simpa only [Int.cast_sub, Int.cast_add] using hcast
      exact mul_nonneg hcoeff (cert.h_nonneg u a)
  have hF1_comb : 0 ≤ ∑ i : Fin 9, ∑ b : Fin 9, ∑ k : Fin 9,
      ((q9Dsup i k : ℝ) - (q9Ddem i b : ℝ)) * cert.f1 i k b := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun k _ => ?_
    by_cases h0 : cert.f1 i k b = 0
    · simp [h0]
    · obtain ⟨hnik, hbi, hib, hbk⟩ := cert.f1_supp i k b h0
      have hki : k ≠ i := fun h => hnik (h ▸ q9Rel.refl i)
      have hkb : k ≠ b := fun h => by subst h; exact hnik hib
      have hchk_ib := List.all_eq_true.mp
        (List.all_eq_true.mp hcolF1_chk i (List.mem_finRange i)) b (List.mem_finRange b)
      have hcond1 : (i == b || !q9Adj i b) = false := by
        have h1 : (i == b) = false := beq_false_of_ne hbi.symm
        have h2 : q9Adj i b = true := hib
        simp [h1, h2]
      rw [hcond1, ite_eq_right_of_eq_false _ _ Bool.false_eq_true, List.all_eq_true] at hchk_ib
      have hchk_ibk := hchk_ib k (List.mem_finRange k)
      have hcond2 : (k != i && k != b && q9Adj b k && !q9Adj i k) = true := by
        have h1 : q9Adj b k = true := hbk
        have h2 : q9Adj i k = false := Bool.eq_false_iff.mpr hnik
        simp [hki, hkb, h1, h2]
      rw [hcond2, ite_eq_left_of_eq_true _ _ (eq_true rfl), decide_eq_true_eq] at hchk_ibk
      have hle : (q9Ddem i b : ℝ) ≤ (q9Dsup i k : ℝ) := Int.cast_le.mpr hchk_ibk
      exact mul_nonneg (sub_nonneg.mpr hle) (cert.f1_nonneg i k b)
  have hlhs_decomp :
      (∑ i : Fin 9, (q9Deq i : ℝ) * (∑ a : Fin 9, cert.h i a - ∑ u : Fin 9, cert.h u i)) +
      (∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) *
        ((∑ b : Fin 9, cert.f1 i k b) +
         (∑ a : Fin 9, if a ≠ k ∧ q9Rel.rel a k then cert.h i a * w9Vec k else 0))) -
      (∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) *
        ((∑ k : Fin 9, cert.f1 a k b) +
         (∑ i : Fin 9, if ¬ q9Rel.rel i b then cert.h i a * w9Vec b else 0))) =
      (∑ u : Fin 9, ∑ a : Fin 9,
        ((q9Deq u : ℝ) - (q9Deq a : ℝ) +
          (∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
            then (q9Dsup u k : ℝ) * w9Vec k else 0) -
          (∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
            then (q9Ddem a b : ℝ) * w9Vec b else 0)) * cert.h u a) +
      (∑ i : Fin 9, ∑ b : Fin 9, ∑ k : Fin 9,
        ((q9Dsup i k : ℝ) - (q9Ddem i b : ℝ)) * cert.f1 i k b) := by
    have h_part1 : (∑ i : Fin 9, (q9Deq i : ℝ) * (∑ a : Fin 9, cert.h i a - ∑ u : Fin 9,
      cert.h u i)) =
        ∑ u : Fin 9, ∑ a : Fin 9, ((q9Deq u : ℝ) - (q9Deq a : ℝ)) * cert.h u a := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i u => (q9Deq i : ℝ) *
        cert.h u i)]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h_sup_h : (∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) *
          (∑ a : Fin 9, if a ≠ k ∧ q9Rel.rel a k then cert.h i a * w9Vec k else 0)) =
        ∑ u : Fin 9, ∑ a : Fin 9,
          (∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
            then (q9Dsup u k : ℝ) * w9Vec k else 0) * cert.h u a := by
      have hterm : ∀ u a : Fin 9,
          (∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
            then (q9Dsup u k : ℝ) * w9Vec k else 0) * cert.h u a =
          ∑ k : Fin 9,
            (q9Dsup u k : ℝ) * (if a ≠ k ∧ q9Rel.rel a k then cert.h u a * w9Vec k else 0) := by
        intro u a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hc : a ≠ k ∧ q9Rel.rel a k
        · by_cases hq : q9Dsup u k = 0
          · simp [hc, hq]
          · have huk : ¬ (u == k || q9Adj u k) = true := by
              intro ht; exact hq (by simp [q9Dsup, ht])
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at huk
            have hku : k ≠ u := Ne.symm huk.1
            have hnuk : ¬ q9Rel.rel u k := huk.2
            simp [hku, hc.1.symm, hnuk, hc.2, hc]; ring
        · have hc' : ¬ (k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k) :=
            fun h => hc ⟨h.2.1.symm, h.2.2.2⟩
          simp [hc, hc']
      calc (∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) *
            (∑ a : Fin 9, if a ≠ k ∧ q9Rel.rel a k then cert.h i a * w9Vec k else 0))
          = ∑ u : Fin 9, ∑ k : Fin 9, ∑ a : Fin 9, (q9Dsup u k : ℝ) *
              (if a ≠ k ∧ q9Rel.rel a k then cert.h u a * w9Vec k else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        _ = ∑ u : Fin 9, ∑ a : Fin 9, ∑ k : Fin 9, (q9Dsup u k : ℝ) *
              (if a ≠ k ∧ q9Rel.rel a k then cert.h u a * w9Vec k else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = _ := by simp_rw [hterm]
    have h_dem_h : (∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) *
          (∑ i : Fin 9, if ¬ q9Rel.rel i b then cert.h i a * w9Vec b else 0)) =
        ∑ u : Fin 9, ∑ a : Fin 9,
          (∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
            then (q9Ddem a b : ℝ) * w9Vec b else 0) * cert.h u a := by
      have hterm : ∀ u a : Fin 9,
          (∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
            then (q9Ddem a b : ℝ) * w9Vec b else 0) * cert.h u a =
          ∑ b : Fin 9,
            (q9Ddem a b : ℝ) * (if ¬ q9Rel.rel u b then cert.h u a * w9Vec b else 0) := by
        intro u a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hnub : ¬ q9Rel.rel u b
        · have hbu : b ≠ u := fun h => hnub (h ▸ q9Rel.refl u)
          by_cases hq : q9Ddem a b = 0
          · simp [hnub, hq]
          · have hab : ¬ (a == b || !q9Adj a b) = true := by
              intro ht; exact hq (by simp [q9Ddem, ht])
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hab
            have hba : b ≠ a := Ne.symm hab.1
            have hrab : q9Rel.rel a b := Bool.eq_true_of_not_eq_false hab.2
            simp [hbu, hba, hrab, hnub]; ring
        · simp [hnub]
      simp_rw [hterm]
      calc (∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) *
              (∑ i : Fin 9, if ¬ q9Rel.rel i b then cert.h i a * w9Vec b else 0))
          = ∑ a : Fin 9, ∑ b : Fin 9, ∑ i : Fin 9, (q9Ddem a b : ℝ) *
              (if ¬ q9Rel.rel i b then cert.h i a * w9Vec b else 0) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
        _ = ∑ a : Fin 9, ∑ i : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) *
              (if ¬ q9Rel.rel i b then cert.h i a * w9Vec b else 0) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ u : Fin 9, ∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) *
              (if ¬ q9Rel.rel u b then cert.h u a * w9Vec b else 0) := Finset.sum_comm
    have h_f1 : (∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) * ∑ b : Fin 9, cert.f1 i k b) -
          (∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) * ∑ k : Fin 9, cert.f1 a k b) =
        ∑ i : Fin 9, ∑ b : Fin 9, ∑ k : Fin 9,
          ((q9Dsup i k : ℝ) - (q9Ddem i b : ℝ)) * cert.f1 i k b := by
      have hs1 : (∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) * ∑ b : Fin 9, cert.f1 i k b) =
          ∑ i : Fin 9, ∑ b : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) * cert.f1 i k b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      have hs2 : (∑ i : Fin 9, ∑ b : Fin 9, (q9Ddem i b : ℝ) * ∑ k : Fin 9, cert.f1 i k b) =
          ∑ i : Fin 9, ∑ b : Fin 9, ∑ k : Fin 9, (q9Ddem i b : ℝ) * cert.f1 i k b := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      rw [hs1, hs2]
      simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h_part1, h_sup_h, h_dem_h]
    have hsum_h : (∑ u : Fin 9, ∑ a : Fin 9, ((q9Deq u : ℝ) - (q9Deq a : ℝ)) * cert.h u a) +
          (∑ u : Fin 9, ∑ a : Fin 9,
            (∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
              then (q9Dsup u k : ℝ) * w9Vec k else 0) * cert.h u a) -
          (∑ u : Fin 9, ∑ a : Fin 9,
            (∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
              then (q9Ddem a b : ℝ) * w9Vec b else 0) * cert.h u a) =
        ∑ u : Fin 9, ∑ a : Fin 9,
          ((q9Deq u : ℝ) - (q9Deq a : ℝ) +
            (∑ k : Fin 9, if k ≠ u ∧ k ≠ a ∧ ¬ q9Rel.rel u k ∧ q9Rel.rel a k
              then (q9Dsup u k : ℝ) * w9Vec k else 0) -
            (∑ b : Fin 9, if b ≠ u ∧ b ≠ a ∧ q9Rel.rel a b ∧ ¬ q9Rel.rel u b
              then (q9Ddem a b : ℝ) * w9Vec b else 0)) * cert.h u a := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_mul, ← sub_mul]
    linarith [h_f1, hsum_h]
  have hrhs_val :
      (∑ i : Fin 9, ∑ k : Fin 9, (q9Dsup i k : ℝ) * ((w9Vec i / 19) * w9Vec k)) -
      (∑ a : Fin 9, ∑ b : Fin 9, (q9Ddem a b : ℝ) * ((w9Vec a / 19) * w9Vec b)) =
      (-12 : ℝ) / 19 := by
    have hfold2 : ∀ (d : Fin 9 → Fin 9 → ℤ),
        (((List.finRange 9).foldl (fun acc i => acc +
          (w9Nat i : ℤ) * (List.finRange 9).foldl (fun acc2 k =>
            acc2 + d i k * (w9Nat k : ℤ)) 0) 0 : ℤ) : ℝ) =
        ∑ i : Fin 9, ∑ k : Fin 9, (d i k : ℝ) * (w9Vec i * w9Vec k) := by
      intro d
      have hinner : ∀ i : Fin 9,
          (((List.finRange 9).foldl (fun acc2 k => acc2 + d i k * (w9Nat k : ℤ)) 0 : ℤ) : ℝ) =
          ∑ k : Fin 9, (d i k : ℝ) * w9Vec k := by
        intro i
        have hgen : ∀ (l : List (Fin 9)) (acc : ℤ),
            ((l.foldl (fun acc2 k => acc2 + d i k * (w9Nat k : ℤ)) acc : ℤ) : ℝ) =
            (acc : ℝ) + (l.map fun k => (d i k : ℝ) * w9Vec k).sum := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
            simp [w9Vec]; ring
        have hlist : (∑ k : Fin 9, (d i k : ℝ) * w9Vec k) =
            ((List.finRange 9).map fun k => (d i k : ℝ) * w9Vec k).sum := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [List.finRange_succ, add_assoc]
        rw [hlist]; simpa using hgen (List.finRange 9) 0
      have houter : ∀ (l : List (Fin 9)) (acc : ℤ),
          ((l.foldl (fun acc1 i => acc1 +
            (w9Nat i : ℤ) * (List.finRange 9).foldl (fun acc2 k =>
              acc2 + d i k * (w9Nat k : ℤ)) 0) acc : ℤ) : ℝ) =
          (acc : ℝ) + (l.map fun i => ∑ k : Fin 9, (d i k : ℝ) * (w9Vec i * w9Vec k)).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, hinner x]
          have hx : (w9Nat x : ℝ) * ∑ k : Fin 9, (d x k : ℝ) * w9Vec k =
              ∑ k : Fin 9, (d x k : ℝ) * (w9Vec x * w9Vec k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [w9Vec]; ring
          rw [hx]; ring
      have hlist : (∑ i : Fin 9, ∑ k : Fin 9, (d i k : ℝ) * (w9Vec i * w9Vec k)) =
          ((List.finRange 9).map fun i => ∑ k : Fin 9, (d i k : ℝ) * (w9Vec i * w9Vec k)).sum := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [List.finRange_succ, add_assoc]
      rw [hlist]; simpa using houter (List.finRange 9) 0
    have hrhs_cast :
        (((List.finRange 9).foldl (fun acc i => acc +
            (w9Nat i : ℤ) * (List.finRange 9).foldl (fun acc2 k =>
              acc2 + q9Dsup i k * (w9Nat k : ℤ)) 0) 0 -
          (List.finRange 9).foldl (fun acc a => acc +
            (w9Nat a : ℤ) * (List.finRange 9).foldl (fun acc2 b =>
              acc2 + q9Ddem a b * (w9Nat b : ℤ)) 0) 0 : ℤ) : ℝ) = -12 := by
      exact_mod_cast (beq_iff_eq.mp hrhs_eq)
    rw [Int.cast_sub, hfold2 q9Dsup, hfold2 q9Ddem] at hrhs_cast
    have hdiv : ∀ (d : Fin 9 → Fin 9 → ℤ),
        (∑ i : Fin 9, ∑ k : Fin 9, (d i k : ℝ) * ((w9Vec i / 19) * w9Vec k)) =
        (∑ i : Fin 9, ∑ k : Fin 9, (d i k : ℝ) * (w9Vec i * w9Vec k)) / 19 := by
      intro d
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiv q9Dsup, hdiv q9Ddem, ← sub_div, hrhs_cast]
  linarith

private def q9FlowList : List (Fin 9 × Fin 9 × Fin 9 × Fin 9 × ℕ) :=
  [(0,1,0,4,3),(0,1,0,5,3),(0,1,0,6,3),(0,2,0,3,8),(0,2,0,7,3),(0,2,0,8,3),(0,2,6,2,1),
   (1,2,1,3,9),(1,2,1,7,3),(1,2,1,8,1),(1,2,3,2,1),(1,2,8,2,1),(1,4,1,0,3),(1,5,1,0,3),(1,6,1,0,3),
   (2,3,0,3,1),(2,3,2,0,11),(2,3,2,1,2),(2,3,5,3,1),(2,4,2,0,1),(2,4,2,5,3),(2,4,5,4,1),
   (2,6,2,0,3),(2,6,2,5,1),(2,6,5,6,1),(2,7,2,1,4),(2,7,5,7,1),(2,8,2,1,5),
   (3,0,3,2,9),(3,1,2,1,3),(3,1,3,2,3),(3,1,3,6,3),(3,5,3,2,2),(3,5,3,8,1),(3,7,3,4,3),
   (4,0,4,1,3),(4,3,4,7,1),(4,3,7,3,2),(4,5,4,2,1),(4,6,7,6,1),(4,8,1,8,1),
   (5,0,5,1,3),(5,2,4,2,4),(5,2,5,3,1),(5,8,3,8,1),
   (6,0,6,2,3),(6,3,6,1,3),(6,5,6,2,1),(6,7,6,4,1),(6,8,1,8,1),
   (7,0,7,2,3),(7,1,2,1,1),(7,1,7,2,2),(7,4,7,3,1),(7,5,2,5,1),(7,8,3,8,1),
   (8,0,8,2,3),(8,1,8,2,1),(8,1,8,4,1),(8,1,8,6,1),(8,3,5,3,1),(8,3,8,5,1),(8,3,8,7,1)]

private def q9FlowNum (i k a b : Fin 9) : ℕ :=
  q9FlowList.foldl (fun acc e =>
    if e.1 == i && e.2.1 == k && e.2.2.1 == a && e.2.2.2.1 == b then acc + e.2.2.2.2 else acc) 0

private def q9FlowCheck : Bool :=
  (List.finRange 9).all (fun i => (List.finRange 9).all (fun k =>
    if q9Adj i k then true
    else
      ((List.finRange 9).foldl (fun acc a => acc + (List.finRange 9).foldl (fun acc2 b =>
        if a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
        then acc2 + q9FlowNum i k a b else acc2) 0) 0) ≤ w9Nat i * w9Nat k)) &&
  (List.finRange 9).all (fun a => (List.finRange 9).all (fun b =>
    if a == b || q9Adj b a then true
    else
      w9Nat a * w9Nat b ≤
        (List.finRange 9).foldl (fun acc i => acc + (List.finRange 9).foldl (fun acc2 k =>
          if !q9Adj i k && a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
          then acc2 + q9FlowNum i k a b else acc2) 0) 0))

private lemma q9_flow_bool : q9FlowCheck = true := by decide

open Classical in
private noncomputable def q9_hallFlowCert : HallFlowCert q9Rel w9Vec (fun j => w9Vec j / 19) := by
  refine ⟨fun ik ab => (q9FlowNum ik.1 ik.2 ab.1 ab.2 : ℝ) / 19,
    fun _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_, ?_⟩
  · intro i k hnik
    have hchk := q9_flow_bool
    rw [q9FlowCheck, Bool.and_eq_true] at hchk
    have hsup := List.all_eq_true.mp
      (List.all_eq_true.mp hchk.1 i (List.mem_finRange i)) k (List.mem_finRange k)
    have hadj : q9Adj i k = false := Bool.eq_false_iff.mpr hnik
    rw [hadj, ite_eq_right_of_eq_false _ _ Bool.false_eq_true, decide_eq_true_eq] at hsup
    have hsum_eq : ∑ ab ∈ univGamma q9Rel.rel i k, (q9FlowNum i k ab.1 ab.2 : ℝ) / 19 =
        (((List.finRange 9).foldl (fun acc a => acc + (List.finRange 9).foldl (fun acc2 b =>
          if a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
          then acc2 + q9FlowNum i k a b else acc2) 0) 0 : ℕ) : ℝ) / 19 := by
      have hite : ∑ ab ∈ univGamma q9Rel.rel i k, (q9FlowNum i k ab.1 ab.2 : ℝ) / 19 =
          ∑ a : Fin 9, ∑ b : Fin 9,
            if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0 := by
        rw [univGamma, Finset.sum_filter, Finset.sum_product]
      rw [hite]
      have hfold_in : ∀ a : Fin 9,
          (((List.finRange 9).foldl (fun acc2 b =>
            if a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
            then acc2 + q9FlowNum i k a b else acc2) 0 : ℕ) : ℝ) / 19 =
          ∑ b : Fin 9,
            if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0 := by
        intro a
        have hgen : ∀ (l : List (Fin 9)) (acc : ℕ),
            ((l.foldl (fun acc2 b =>
              if a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
              then acc2 + q9FlowNum i k a b else acc2) acc : ℕ) : ℝ) / 19 =
            (acc : ℝ) / 19 + (l.map fun b =>
              if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
              then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
            by_cases hx : a ≠ x ∧ ¬ q9Rel.rel x a ∧ ((q9Rel.rel i a ∧ x = k) ∨ (a = i ∧
              q9Rel.rel x k))
            · have hxb : (a != x && !q9Adj x a && ((q9Adj i a && x == k) || (a == i &&
              q9Adj x k))) = true := by
                rcases hx with ⟨h1, h2, ⟨h3, rfl⟩ | ⟨rfl, h4⟩⟩
                · simp [bne_iff_ne.mpr h1, Bool.eq_false_iff.mpr h2, show q9Adj i a = true from h3]
                · simp [bne_iff_ne.mpr h1, Bool.eq_false_iff.mpr h2, show q9Adj x k = true from h4]
              simp only [hxb, ↓reduceIte, Nat.cast_add, add_div, eq_true hx]; ring
            · have hxb : (a != x && !q9Adj x a && ((q9Adj i a && x == k) || (a == i &&
              q9Adj x k))) = false := by
                by_contra ht
                have ht' := Bool.eq_true_of_not_eq_false ht
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
                  beq_iff_eq] at ht'
                exact hx ⟨ht'.1.1, by simp [q9Rel, ht'.1.2], by
                  rcases ht'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩⟩
              simp only [hxb, Bool.false_eq_true, ↓reduceIte, eq_false hx, zero_add]
        have hlist : (∑ b : Fin 9,
              if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
              then (q9FlowNum i k a b : ℝ) / 19 else 0) =
            ((List.finRange 9).map fun b =>
              if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
              then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [List.finRange_succ, add_assoc]
        rw [hlist]; simpa using hgen (List.finRange 9) 0
      have hfold_out : ∀ (l : List (Fin 9)) (acc : ℕ),
          ((l.foldl (fun acc1 a => acc1 + (List.finRange 9).foldl (fun acc2 b =>
            if a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
            then acc2 + q9FlowNum i k a b else acc2) 0) acc : ℕ) : ℝ) / 19 =
          (acc : ℝ) / 19 + (l.map fun a => ∑ b : Fin 9,
            if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
          rw [Nat.cast_add, add_div, hfold_in x]; ring
      have hlist : (∑ a : Fin 9, ∑ b : Fin 9,
            if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0) =
          ((List.finRange 9).map fun a => ∑ b : Fin 9,
            if a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧ q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [List.finRange_succ, add_assoc]
      rw [hlist]; simpa using (hfold_out (List.finRange 9) 0).symm
    rw [hsum_eq]
    have hsupR : (((List.finRange 9).foldl (fun acc a => acc + (List.finRange 9).foldl
      (fun acc2 b =>
          if a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
          then acc2 + q9FlowNum i k a b else acc2) 0) 0 : ℕ) : ℝ) ≤ w9Vec i * w9Vec k := by
      dsimp only [w9Vec]; exact_mod_cast hsup
    linarith
  · intro a b hab hnba
    have hchk := q9_flow_bool
    rw [q9FlowCheck, Bool.and_eq_true] at hchk
    have hdem := List.all_eq_true.mp
      (List.all_eq_true.mp hchk.2 a (List.mem_finRange a)) b (List.mem_finRange b)
    have h12 : (a == b || q9Adj b a) = false := by
      simp [beq_false_of_ne hab, Bool.eq_false_iff.mpr hnba]
    rw [ite_eq_right_of_eq_false _ _ (by simp [h12]), decide_eq_true_eq] at hdem
    have hsum_eq : ∑ ik ∈ (nonArcs q9Rel.rel).filter (fun ik => (a, b) ∈
      univGamma q9Rel.rel ik.1 ik.2),
          (q9FlowNum ik.1 ik.2 a b : ℝ) / 19 =
        (((List.finRange 9).foldl (fun acc i => acc + (List.finRange 9).foldl (fun acc2 k =>
          if !q9Adj i k && a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
          then acc2 + q9FlowNum i k a b else acc2) 0) 0 : ℕ) : ℝ) / 19 := by
      have hite : ∑ ik ∈ (nonArcs q9Rel.rel).filter (fun ik => (a, b) ∈
        univGamma q9Rel.rel ik.1 ik.2),
            (q9FlowNum ik.1 ik.2 a b : ℝ) / 19 =
          ∑ i : Fin 9, ∑ k : Fin 9,
            if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
              q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0 := by
        rw [Finset.sum_filter, nonArcs, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        by_cases hnik : ¬ q9Rel.rel i k
        · simp [hnik]
        · simp [hnik]
      rw [hite]
      have hfold_in : ∀ i : Fin 9,
          (((List.finRange 9).foldl (fun acc2 k =>
            if !q9Adj i k && a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i &&
              q9Adj b k))
            then acc2 + q9FlowNum i k a b else acc2) 0 : ℕ) : ℝ) / 19 =
          ∑ k : Fin 9,
            if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
              q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0 := by
        intro i
        have hgen : ∀ (l : List (Fin 9)) (acc : ℕ),
            ((l.foldl (fun acc2 k =>
              if !q9Adj i k && a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i &&
                q9Adj b k))
              then acc2 + q9FlowNum i k a b else acc2) acc : ℕ) : ℝ) / 19 =
            (acc : ℝ) / 19 + (l.map fun k =>
              if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
                q9Rel.rel b k))
              then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons x xs ih =>
            intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
            by_cases hx : ¬ q9Rel.rel i x ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧
                ((q9Rel.rel i a ∧ b = x) ∨ (a = i ∧ q9Rel.rel b x))
            · have hxb : (!q9Adj i x && a != b && !q9Adj b a &&
                  ((q9Adj i a && b == x) || (a == i && q9Adj b x))) = true := by
                rcases hx with ⟨h0, h1', h2', ⟨h3, rfl⟩ | ⟨rfl, h4⟩⟩
                · simp [Bool.eq_false_iff.mpr h0, bne_iff_ne.mpr h1', Bool.eq_false_iff.mpr h2',
                    show q9Adj i a = true from h3]
                · simp [Bool.eq_false_iff.mpr h0, bne_iff_ne.mpr h1', Bool.eq_false_iff.mpr h2',
                    show q9Adj b x = true from h4]
              simp only [hxb, ↓reduceIte, Nat.cast_add, add_div, eq_true hx]; ring
            · have hxb : (!q9Adj i x && a != b && !q9Adj b a &&
                  ((q9Adj i a && b == x) || (a == i && q9Adj b x))) = false := by
                by_contra ht
                have ht' := Bool.eq_true_of_not_eq_false ht
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
                  beq_iff_eq] at ht'
                exact hx ⟨by simp [q9Rel, ht'.1.1.1], ht'.1.1.2, by simp [q9Rel, ht'.1.2], by
                  rcases ht'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact Or.inl ⟨h3, h4⟩
                  · exact Or.inr ⟨h3, h4⟩⟩
              simp only [hxb, Bool.false_eq_true, ↓reduceIte, eq_false hx, zero_add]
        have hlist : (∑ k : Fin 9,
              if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
                q9Rel.rel b k))
              then (q9FlowNum i k a b : ℝ) / 19 else 0) =
            ((List.finRange 9).map fun k =>
              if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
                q9Rel.rel b k))
              then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [List.finRange_succ, add_assoc]
        rw [hlist]; simpa using hgen (List.finRange 9) 0
      have hfold_out : ∀ (l : List (Fin 9)) (acc : ℕ),
          ((l.foldl (fun acc1 i => acc1 + (List.finRange 9).foldl (fun acc2 k =>
            if !q9Adj i k && a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i &&
              q9Adj b k))
            then acc2 + q9FlowNum i k a b else acc2) 0) acc : ℕ) : ℝ) / 19 =
          (acc : ℝ) / 19 + (l.map fun i => ∑ k : Fin 9,
            if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
              q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
          rw [Nat.cast_add, add_div, hfold_in x]; ring
      have hlist : (∑ i : Fin 9, ∑ k : Fin 9,
            if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
              q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0) =
          ((List.finRange 9).map fun i => ∑ k : Fin 9,
            if ¬ q9Rel.rel i k ∧ a ≠ b ∧ ¬ q9Rel.rel b a ∧ ((q9Rel.rel i a ∧ b = k) ∨ (a = i ∧
              q9Rel.rel b k))
            then (q9FlowNum i k a b : ℝ) / 19 else 0).sum := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_eight]; simp [List.finRange_succ, add_assoc]
      rw [hlist]; simpa using (hfold_out (List.finRange 9) 0).symm
    rw [hsum_eq]
    have hdemR : w9Vec a * w9Vec b ≤
        (((List.finRange 9).foldl (fun acc i => acc + (List.finRange 9).foldl (fun acc2 k =>
          if !q9Adj i k && a != b && !q9Adj b a && ((q9Adj i a && b == k) || (a == i && q9Adj b k))
          then acc2 + q9FlowNum i k a b else acc2) 0) 0 : ℕ) : ℝ) := by
      dsimp only [w9Vec]; exact_mod_cast hdem
    linarith

private abbrev q9ModSize (j : Fin 9) : ℕ :=
  if j = 0 ∨ j = 1 ∨ j = 3 then 3 else if j = 2 then 5 else 1

private def q9ModAdj (j : Fin 9) (x y : Fin (q9ModSize j)) : Bool :=
  let m := q9ModSize j
  decide ((y.1 + m - x.1) % m ≤ (m - 1) / 2)

private def q9ModRel (j : Fin 9) : ReflRel (Fin (q9ModSize j)) where
  rel x y := q9ModAdj j x y = true
  refl x := by
    dsimp only [q9ModAdj]
    rw [Nat.add_sub_cancel_left, Nat.mod_self]
    simp

private def e19toPair (v : Fin 19) : Σ j : Fin 9, Fin (q9ModSize j) :=
  if hv3 : v.1 < 3 then ⟨0, ⟨v.1, hv3⟩⟩
  else if hv6 : v.1 < 6 then ⟨1, ⟨v.1 - 3, by simp [q9ModSize]; omega⟩⟩
  else if hv11 : v.1 < 11 then ⟨2, ⟨v.1 - 6, by simp [q9ModSize]; omega⟩⟩
  else if hv14 : v.1 < 14 then ⟨3, ⟨v.1 - 11, by simp [q9ModSize]; omega⟩⟩
  else if v.1 = 14 then ⟨4, ⟨0, by decide⟩⟩
  else if v.1 = 15 then ⟨5, ⟨0, by decide⟩⟩
  else if v.1 = 16 then ⟨6, ⟨0, by decide⟩⟩
  else if v.1 = 17 then ⟨7, ⟨0, by decide⟩⟩
  else ⟨8, ⟨0, by decide⟩⟩

private def pairToE19 : (Σ j : Fin 9, Fin (q9ModSize j)) → Fin 19
  | ⟨0, x⟩ => ⟨x.1, by have h : x.1 < 3 := x.2; omega⟩
  | ⟨1, x⟩ => ⟨3 + x.1, by have h : x.1 < 3 := x.2; omega⟩
  | ⟨2, x⟩ => ⟨6 + x.1, by have h : x.1 < 5 := x.2; omega⟩
  | ⟨3, x⟩ => ⟨11 + x.1, by have h : x.1 < 3 := x.2; omega⟩
  | ⟨4, _⟩ => ⟨14, by decide⟩
  | ⟨5, _⟩ => ⟨15, by decide⟩
  | ⟨6, _⟩ => ⟨16, by decide⟩
  | ⟨7, _⟩ => ⟨17, by decide⟩
  | ⟨8, _⟩ => ⟨18, by decide⟩

private def e19 : Fin 19 ≃ (Σ j : Fin 9, Fin (q9ModSize j)) where
  toFun := e19toPair
  invFun := pairToE19
  left_inv v := by fin_cases v <;> rfl
  right_inv := by
    rintro ⟨j, x⟩
    fin_cases j <;> fin_cases x <;> rfl

/-- Adjacency predicate of `T19_reg = Q_9[T_3, T_3, T_5^reg, T_3, 1^5]`. -/
def t19RegAdj (u v : Fin 19) : Bool :=
  let su := e19 u
  let sv := e19 v
  if h : su.1 = sv.1 then q9ModAdj sv.1 (h ▸ su.2) sv.2 else q9Adj su.1 sv.1

/-- The 19-vertex 9-regular tournament `T19_reg` as a `ReflRel (Fin 19)`. -/
def t19RegRel : ReflRel (Fin 19) where
  rel u v := t19RegAdj u v = true
  refl u := by
    dsimp only [t19RegAdj]
    rw [dite_eq_left rfl]
    exact (q9ModRel (e19 u).1).refl _

open Classical in
theorem t19Reg_isRegular : IsRegularTournament t19RegRel 9 := by
  refine ⟨fun u v huv => ?_, fun v => ?_⟩
  · have hdec : ∀ a b : Fin 19,
        a ≠ b → (t19RegAdj a b = true ↔ t19RegAdj b a = false) := by decide
    simpa [t19RegRel, Bool.not_eq_true] using hdec u v huv
  · have hcard : ∀ u : Fin 19,
        ((Finset.univ : Finset (Fin 19)).filter
          (fun j => j != u && t19RegAdj u j)).card = 9 := by decide
    rw [← hcard v]
    congr 1
    ext j
    rw [strictOut, Finset.mem_filter, Finset.mem_filter]
    simp [t19RegRel]

private lemma t19RegRel_iff_lex (u v : Fin 19) :
    t19RegRel.rel u v ↔ (lexTournament q9Rel q9ModRel).rel (e19 u) (e19 v) := by
  dsimp only [t19RegRel, t19RegAdj, lexTournament]
  by_cases h : (e19 u).1 = (e19 v).1
  · rw [dite_eq_left h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, dite_eq_right h]; rfl

private lemma q9ModRel_isTournament (j : Fin 9) : IsTournament (q9ModRel j) := by
  fin_cases j
  · dsimp [IsTournament, q9ModRel, q9ModAdj, q9ModSize]; decide
  · dsimp [IsTournament, q9ModRel, q9ModAdj, q9ModSize]; decide
  · dsimp [IsTournament, q9ModRel, q9ModAdj, q9ModSize]; decide
  · dsimp [IsTournament, q9ModRel, q9ModAdj, q9ModSize]; decide
  all_goals exact fun x y hxy => by fin_cases x; fin_cases y; exact (hxy rfl).elim

open Classical in
private lemma t3_uniform_hallFlow (m : ℕ) (hm : m = 3)
    (T : ReflRel (Fin m)) (hT : IsTournament T)
    (hrel : ∀ x y : Fin m, T.rel x y ↔ (y.1 + 3 - x.1) % 3 ≤ 1) :
    Nonempty (HallFlowCert T (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / m)) := by
  subst hm
  refine ⟨eulerFactT2Cert_to_hallFlowCert hT (fun _ => zero_le_one)
    ⟨fun x y => if y.1 = (x.1 + 1) % 3 then (1 : ℝ) / 3 else 0, fun _ _ _ => 0,
     fun _ _ => by split_ifs <;> norm_num,
     fun x y h => by
       split_ifs at h with heq
       · refine ⟨fun hxy => ?_, (hrel x y).mpr ?_⟩
         · subst hxy; fin_cases x <;> simp at heq
         · fin_cases x <;> fin_cases y <;> simp at heq <;> decide
       · exact (h rfl).elim,
     fun i => by fin_cases i <;> simp [Fin.sum_univ_three],
     fun _ _ _ => le_rfl, fun _ _ _ h => (h rfl).elim,
     fun i k hnik => by
       have hnik' : ¬ (k.1 + 3 - i.1) % 3 ≤ 1 := fun hx => hnik ((hrel i k).mpr hx)
       fin_cases i <;> fin_cases k <;>
         (try exact (hnik' (by decide)).elim) <;>
         simp only [Fin.sum_univ_three, hrel] <;> norm_num,
     fun a b hab hnba => by
       have hnba' : ¬ (a.1 + 3 - b.1) % 3 ≤ 1 := fun hx => hnba ((hrel b a).mpr hx)
       fin_cases a <;> fin_cases b <;>
         (try exact (hab rfl).elim) <;>
         (try exact (hnba' (by decide)).elim) <;>
         simp only [Fin.sum_univ_three, hrel] <;> norm_num⟩⟩

open Classical in
private lemma t5_uniform_hallFlow (m : ℕ) (hm : m = 5)
    (T : ReflRel (Fin m)) (hT : IsTournament T)
    (hrel : ∀ x y : Fin m, T.rel x y ↔ (y.1 + 5 - x.1) % 5 ≤ 2) :
    Nonempty (HallFlowCert T (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / m)) := by
  subst hm
  refine ⟨eulerFactT2Cert_to_hallFlowCert hT (fun _ => zero_le_one)
    ⟨fun x y => if y.1 = (x.1 + 2) % 5 then (1 : ℝ) / 5 else 0, fun _ _ _ => 0,
     fun _ _ => by split_ifs <;> norm_num,
     fun x y h => by
       split_ifs at h with heq
       · refine ⟨fun hxy => ?_, (hrel x y).mpr ?_⟩
         · subst hxy; fin_cases x <;> simp at heq
         · fin_cases x <;> fin_cases y <;> simp at heq <;> decide
       · exact (h rfl).elim,
     fun i => by fin_cases i <;> simp [Fin.sum_univ_five],
     fun _ _ _ => le_rfl, fun _ _ _ h => (h rfl).elim,
     fun i k hnik => by
       have hnik' : ¬ (k.1 + 5 - i.1) % 5 ≤ 2 := fun hx => hnik ((hrel i k).mpr hx)
       fin_cases i <;> fin_cases k <;>
         (try exact (hnik' (by decide)).elim) <;>
         simp only [Fin.sum_univ_five, hrel] <;> norm_num,
     fun a b hab hnba => by
       have hnba' : ¬ (a.1 + 5 - b.1) % 5 ≤ 2 := fun hx => hnba ((hrel b a).mpr hx)
       fin_cases a <;> fin_cases b <;>
         (try exact (hab rfl).elim) <;>
         (try exact (hnba' (by decide)).elim) <;>
         simp only [Fin.sum_univ_five, hrel] <;> norm_num⟩⟩

private lemma q9ModRel_uniform_hallFlow (j : Fin 9) :
    Nonempty (HallFlowCert (q9ModRel j) (fun _ => (1 : ℝ))
      (fun _ => (1 : ℝ) / (q9ModSize j : ℝ))) := by
  have hT := q9ModRel_isTournament j
  fin_cases j
  · exact t3_uniform_hallFlow (q9ModSize 0) rfl (q9ModRel 0) hT
      (fun _ _ => by simp [q9ModRel, q9ModAdj, q9ModSize])
  · exact t3_uniform_hallFlow (q9ModSize 1) rfl (q9ModRel 1) hT
      (fun _ _ => by simp [q9ModRel, q9ModAdj, q9ModSize])
  · exact t5_uniform_hallFlow (q9ModSize 2) rfl (q9ModRel 2) hT
      (fun _ _ => by simp [q9ModRel, q9ModAdj, q9ModSize])
  · exact t3_uniform_hallFlow (q9ModSize 3) rfl (q9ModRel 3) hT
      (fun _ _ => by simp [q9ModRel, q9ModAdj, q9ModSize])
  all_goals
    exact ⟨⟨fun _ _ => 0, fun _ _ => le_rfl,
      fun i k hnik => (hnik (by fin_cases i; fin_cases k; rfl)).elim,
      fun a b hab _ => (hab (by fin_cases a; fin_cases b; rfl)).elim⟩⟩

theorem t19Reg_uniform_eulerFactT2_false_but_hallFlow_true :
    ¬ Nonempty (EulerFactT2Cert t19RegRel (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / 19)) ∧
      Nonempty (HallFlowCert t19RegRel (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / 19)) := by
  have hw_eq : ∀ j : Fin 9, (∑ _x : Fin (q9ModSize j), (1 : ℝ)) = w9Vec j := fun j => by
    fin_cases j <;> simp [w9Vec, w9Nat]
  have hp_eq : ∀ j : Fin 9, (∑ _x : Fin (q9ModSize j), (1 : ℝ) / 19) = w9Vec j / 19 := fun j => by
    fin_cases j <;> simp [w9Vec, w9Nat] <;> norm_num
  constructor
  · rintro ⟨cert⟩
    obtain ⟨certLex⟩ := eulerFactT2Cert_of_equiv e19.symm
      (fun u v => by simpa using (t19RegRel_iff_lex (e19.symm u) (e19.symm v)).symm)
      (fun _ => rfl) (fun _ => rfl) cert
    obtain ⟨certQ⟩ := eulerFactT2_quotient_projection q9Rel q9_isTournament q9ModRel
      (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / 19) (fun _ => zero_le_one) certLex
    have hcertQ9 : Nonempty (EulerFactT2Cert q9Rel w9Vec (fun j => w9Vec j / 19)) := by
      refine ⟨⟨certQ.h, certQ.f1, certQ.h_nonneg, certQ.h_supp, certQ.h_euler,
        certQ.f1_nonneg, certQ.f1_supp, ?_, ?_⟩⟩
      · intro i k hnik
        have h := certQ.supply_le i k hnik
        rw [hw_eq k, hp_eq i] at h
        exact h
      · intro a b hab hnba
        have h := certQ.demand_ge a b hab hnba
        rw [hw_eq b, hp_eq a] at h
        exact h
    exact q9_farkas_refutes_eulerFactT2 hcertQ9
  · let pm : ∀ j : Fin 9, Fin (q9ModSize j) → ℝ := fun j _ => (1 : ℝ) / (q9ModSize j : ℝ)
    have hpm_nn : ∀ j x, 0 ≤ pm j x := fun j _ =>
      div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hpm_sum : ∀ j : Fin 9, ∑ x : Fin (q9ModSize j), pm j x = 1 := fun j => by
      fin_cases j <;> simp [pm]
    have hq9_W : HallFlowCert q9Rel (fun j => ∑ _x : Fin (q9ModSize j), (1 : ℝ))
        (fun j => w9Vec j / 19) := by
      refine ⟨q9_hallFlowCert.f, q9_hallFlowCert.f_nonneg, ?_, ?_⟩
      · intro i k hnik
        have h := q9_hallFlowCert.supply_le i k hnik
        rw [hw_eq k]
        exact h
      · intro a b hab hnba
        have h := q9_hallFlowCert.demand_ge a b hab hnba
        rw [hw_eq b]
        exact h
    obtain ⟨cLex⟩ := hallFlowCert_lexProduct_closure q9Rel q9_isTournament q9ModRel
      (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (fun j => w9Vec j / 19)
      (fun j => div_nonneg (Nat.cast_nonneg _) (by norm_num))
      hq9_W pm hpm_nn hpm_sum (fun j _ => q9ModRel_uniform_hallFlow j)
    refine hallFlowCert_of_equiv e19 t19RegRel_iff_lex (fun _ => rfl) (fun u => ?_) cLex
    dsimp only [pm]
    have hsz : w9Vec (e19 u).1 = (q9ModSize (e19 u).1 : ℝ) := by
      rcases e19 u with ⟨j, _⟩
      fin_cases j <;> rfl
    have hne0 : (q9ModSize (e19 u).1 : ℝ) ≠ 0 := by
      rcases e19 u with ⟨j, _⟩
      fin_cases j <;> norm_num
    rw [hsz]
    field_simp [hne0]

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.hallFlowCert_of_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_of_equiv

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.hallFlowCert_lexProduct_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_lexProduct_closure

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.t19RegAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms t19RegAdj

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.t19RegRel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms t19RegRel

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.t19Reg_isRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms t19Reg_isRegular

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.t19Reg_uniform_eulerFactT2_false_but_hallFlow_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms t19Reg_uniform_eulerFactT2_false_but_hallFlow_true

/-! ### Part 5C: `obs6^op` Single-Cycle Failure vs Branch B at `w = [4,17,25,16,27,21]` -/

/-- The 110-sum weight vector `[4, 17, 25, 16, 27, 21]` on `obs6^op`. -/
def w110Vec : Fin 6 → ℝ := ![4, 17, 25, 16, 27, 21]

private def w110Nat : Fin 6 → ℕ := ![4, 17, 25, 16, 27, 21]

private lemma w110Vec_eq (i : Fin 6) : w110Vec i = (w110Nat i : ℝ) := by
  fin_cases i <;> rfl

private def w110Bit (m : ℕ) (b : Fin 6) : Bool := (m / (2 ^ b.1)) % 2 == 1

private def w110B (v : Fin 6) (m : ℕ) (b : Fin 6) : Bool :=
  decide (b ≠ v) && obs6opAdj v b && w110Bit m b

private def w110NB (v : Fin 6) (m : ℕ) (k : Fin 6) : Bool :=
  !obs6opAdj v k && (List.finRange 6).any (fun b => w110B v m b && obs6opAdj b k)

private def w110SumNat (f : Fin 6 → Bool) : ℕ :=
  (List.finRange 6).foldl (fun acc i => if f i then acc + w110Nat i else acc) 0

private lemma w110SumNat_eq_sum (f : Fin 6 → Bool) :
    (w110SumNat f : ℝ) = ∑ i : Fin 6, if f i = true then w110Vec i else 0 := by
  have hfold : ∀ (l : List (Fin 6)) (a : ℕ),
      ((l.foldl (fun acc i => if f i then acc + w110Nat i else acc) a : ℕ) : ℝ) =
        (a : ℝ) + (l.map fun i => if f i = true then w110Vec i else 0).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases hx : f x = true
      · simp only [hx, ↓reduceIte, Nat.cast_add, w110Vec_eq]; ring
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, zero_add]
  have hlist : (∑ i : Fin 6, if f i = true then w110Vec i else 0) =
      ((List.finRange 6).map fun i => if f i = true then w110Vec i else 0).sum := by
    rw [Fin.sum_univ_six]
    simp [List.finRange_succ, add_assoc]
  rw [hlist]
  simpa [w110SumNat] using hfold (List.finRange 6) 0

private def w110DInt (v : Fin 6) (m : ℕ) : ℤ :=
  (w110SumNat (w110B v m) : ℤ) - (w110SumNat (w110NB v m) : ℤ)

private def w110CInt (vm v vp : Fin 6) (m : ℕ) : ℤ :=
  (w110SumNat (fun b => w110B v m b && !obs6opAdj vm b) : ℤ) -
    (w110SumNat (fun k => w110NB v m k && !obs6opAdj k vp) : ℤ)

private lemma w110DInt_eq (v : Fin 6) (m : ℕ) :
    (w110DInt v m : ℝ) =
      (∑ b : Fin 6, if w110B v m b = true then w110Vec b else 0) -
        (∑ k : Fin 6, if w110NB v m k = true then w110Vec k else 0) := by
  simp only [w110DInt, Int.cast_sub, Int.cast_natCast, w110SumNat_eq_sum]

private lemma w110CInt_eq (vm v vp : Fin 6) (m : ℕ) :
    (w110CInt vm v vp m : ℝ) =
      (∑ b : Fin 6, if (w110B v m b && !obs6opAdj vm b) = true then w110Vec b else 0) -
        (∑ k : Fin 6, if (w110NB v m k && !obs6opAdj k vp) = true then w110Vec k else 0) := by
  simp only [w110CInt, Int.cast_sub, Int.cast_natCast, w110SumNat_eq_sum]

private def w110FailMask : Fin 6 → ℕ := ![12, 32, 24, 16, 35, 13]

private lemma w110_failMask_ok :
    ∀ v : Fin 6, 0 < w110DInt v (w110FailMask v) := by
  decide

private lemma w110_every_arc_threeCycle :
    ∀ v vp : Fin 6, v ≠ vp → obs6opAdj v vp = true →
      ∃ k : Fin 6, k ≠ v ∧ k ≠ vp ∧ obs6opAdj vp k = true ∧ obs6opAdj k v = true := by
  decide

private def w110Wit1 : Fin 6 → Fin 6 → Fin 6 → ℕ :=
  ![![![0, 0, 0, 0, 0, 0], ![0, 0, 32, 0, 0, 0], ![0, 0, 0, 24, 24, 0],
      ![0, 16, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 13, 13, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 16, 0, 0, 16, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![35, 35, 0, 0, 0, 35], ![0, 0, 0, 0, 0, 0]],
    ![![0, 12, 0, 0, 0, 0], ![0, 0, 32, 0, 0, 32], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 13, 0, 0]],
    ![![0, 12, 12, 12, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 24, 24, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]]

private def w110Wit2 : Fin 6 → Fin 6 → Fin 6 → ℕ :=
  ![![![0, 0, 0, 0, 0, 0], ![0, 0, 36, 0, 0, 0], ![0, 0, 0, 8, 0, 0],
      ![0, 18, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 8, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]]

private def w110GoodRank : Fin 6 → Fin 6 → ℕ :=
  ![![0, 0, 5, 5, 0, 0],
    ![0, 0, 2, 0, 0, 2],
    ![0, 0, 0, 3, 3, 0],
    ![0, 1, 0, 0, 6, 0],
    ![4, 4, 0, 0, 0, 4],
    ![5, 0, 5, 0, 0, 0]]

private def w110BadTripleBool (vm v vp : Fin 6) : Bool :=
  let m1 := w110Wit1 vm v vp
  let m2 := w110Wit2 vm v vp
  let c1 := w110CInt vm v vp m1
  let c2 := w110CInt vm v vp m2
  let d1 := w110DInt v m1
  let d2 := w110DInt v m2
  if decide (0 < m1) && decide (c1 ≤ 0) && decide (0 < d1) then true
  else decide (0 < m1) && decide (0 < m2) && decide (0 < c1) && decide (c2 < 0) &&
    decide (0 < d1 * (-c2) + d2 * c1)

private lemma w110_triple_bad_or_rank :
    ∀ vm v vp : Fin 6,
      vm ≠ v → obs6opAdj vm v = true → v ≠ vp → obs6opAdj v vp = true →
      w110BadTripleBool vm v vp = true ∨ w110GoodRank vm v < w110GoodRank v vp := by
  decide

private lemma w110B_spec (v : Fin 6) (m : ℕ) (b : Fin 6) :
    w110B v m b = true → b ≠ v ∧ obs6opRel.rel v b := by
  intro h
  simp only [w110B, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

open Classical in
private lemma w110NB_iff (v : Fin 6) (m : ℕ) (k : Fin 6) :
    w110NB v m k = true ↔
      ¬ obs6opRel.rel v k ∧ ∃ b ∈ Finset.univ.filter (fun b => w110B v m b = true),
        obs6opRel.rel b k := by
  simp only [w110NB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_finRange,
    true_and, Finset.mem_filter, Finset.mem_univ, obs6opRel]
  constructor
  · rintro ⟨h1, b, hb1, hb2⟩
    exact ⟨by simp [h1], b, hb1, hb2⟩
  · rintro ⟨h1, b, hb1, hb2⟩
    have h1' : obs6opAdj v k = false := Bool.eq_false_iff.mpr h1
    exact ⟨h1', b, hb1, hb2⟩

open Classical in
private lemma obs6op_w110_hall_hzero (v : Fin 6) (p : Fin 6 → ℝ) (h : Fin 6 → Fin 6 → ℝ)
    (hz : ∀ u a, h u a = 0) (hhall : LocalThreeCycleHall obs6opRel w110Vec p h v) :
    p v ≤ 0 := by
  have hd_pos : (0 : ℝ) < (w110DInt v (w110FailMask v) : ℝ) :=
    Int.cast_pos.mpr (w110_failMask_ok v)
  let m := w110FailMask v
  let B : Finset (Fin 6) := Finset.univ.filter (fun b => w110B v m b = true)
  have hB_sub : ∀ b ∈ B, b ≠ v ∧ obs6opRel.rel v b := fun b hb =>
    w110B_spec v m b (Finset.mem_filter.mp hb).2
  have hineq := hhall.2 B hB_sub
  have hdem : ∑ b ∈ B, localDemand obs6opRel w110Vec p h v b =
      p v * ∑ b : Fin 6, if w110B v m b = true then w110Vec b else 0 := by
    have h1 : ∑ b ∈ B, localDemand obs6opRel w110Vec p h v b =
        ∑ b : Fin 6, if w110B v m b = true then p v * w110Vec b else 0 := by
      simp only [B, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : w110B v m b = true
      · simp [hb, localDemand, hz, mul_comm]
      · simp [hb]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : w110B v m b = true <;> simp [hb]
  have hsup : ∑ k ∈ Finset.univ.filter (fun k => ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k),
        localSupply obs6opRel w110Vec p h v k =
      p v * ∑ k : Fin 6, if w110NB v m k = true then w110Vec k else 0 := by
    rw [Finset.sum_filter]
    have h1 : (∑ k : Fin 6,
          if ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k
          then localSupply obs6opRel w110Vec p h v k else 0) =
        ∑ k : Fin 6, if w110NB v m k = true then p v * w110Vec k else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : w110NB v m k = true
      · have hk' : ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k := (w110NB_iff v m k).mp hk
        simp [hk, hk', localSupply, hz, mul_comm]
      · have hk' : ¬ (¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k) :=
          fun hc => hk ((w110NB_iff v m k).mpr hc)
        simp [hk, hk']
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : w110NB v m k = true <;> simp [hk]
  have hineq2 : p v * (∑ b : Fin 6, if w110B v m b = true then w110Vec b else 0) ≤
      p v * (∑ k : Fin 6, if w110NB v m k = true then w110Vec k else 0) := by
    calc p v * (∑ b : Fin 6, if w110B v m b = true then w110Vec b else 0)
        = ∑ b ∈ B, localDemand obs6opRel w110Vec p h v b := hdem.symm
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k),
            localSupply obs6opRel w110Vec p h v k := by convert hineq
      _ = p v * (∑ k : Fin 6, if w110NB v m k = true then w110Vec k else 0) := hsup
  have hmul : p v * (w110DInt v m : ℝ) ≤ 0 := by
    rw [w110DInt_eq v m]
    linarith
  exact nonpos_of_mul_nonpos_left hmul hd_pos

open Classical in
private lemma obs6op_w110_mask_ineq (vm v vp : Fin 6) (p : Fin 6 → ℝ) (h : Fin 6 → Fin 6 → ℝ)
    {α : ℝ} (hvmv : vm ≠ v) (hvm_rel : obs6opRel.rel vm v)
    (hvvp : v ≠ vp) (hvp_rel : obs6opRel.rel v vp)
    (hout_sum : ∑ a : Fin 6, h v a = α)
    (hout_eq : ∀ a : Fin 6, h v a = if a = vp then α else 0)
    (hin_eq : ∀ i : Fin 6, h i v = if i = vm then α else 0)
    (hhall : LocalThreeCycleHall obs6opRel w110Vec p h v) (m : ℕ) :
    p v * (w110DInt v m : ℝ) ≤ α * (w110CInt vm v vp m : ℝ) := by
  let B : Finset (Fin 6) := Finset.univ.filter (fun b => w110B v m b = true)
  have hB_sub : ∀ b ∈ B, b ≠ v ∧ obs6opRel.rel v b := fun b hb =>
    w110B_spec v m b (Finset.mem_filter.mp hb).2
  have hineq := hhall.2 B hB_sub
  have hdem_pt : ∀ b : Fin 6, b ∈ B →
      localDemand obs6opRel w110Vec p h v b =
        p v * w110Vec b - α * (if obs6opAdj vm b = false then w110Vec b else 0) := by
    intro b hb
    have hbv : b ≠ v := (hB_sub b hb).1
    have hsum_i :
        (∑ i : Fin 6, if i ≠ v ∧ obs6opRel.rel i v ∧ obs6opRel.rel i b then h i v else 0) =
        if obs6opAdj vm b = true then α else 0 := by
      have hsub : ∀ i : Fin 6,
          (if i ≠ v ∧ obs6opRel.rel i v ∧ obs6opRel.rel i b then h i v else 0) =
          if i = vm then (if obs6opAdj vm b = true then α else 0) else 0 := by
        intro i
        by_cases him : i = vm
        · subst him
          by_cases hmb : obs6opAdj i b = true
          · have hrel_ib : obs6opRel.rel i b := hmb
            simp [hvmv, hvm_rel, hrel_ib, hmb, hin_eq]
          · have hnrel_ib : ¬ obs6opRel.rel i b := by simp [obs6opRel, hmb]
            simp [hnrel_ib, hmb]
        · simp [hin_eq i, him]
      rw [Finset.sum_congr rfl fun i _ => hsub i, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    dsimp only [localDemand]
    rw [hout_sum, hsum_i]
    by_cases hmb : obs6opAdj vm b = true
    · simp [hmb]; ring
    · have hmbf : obs6opAdj vm b = false := Bool.eq_false_iff.mpr hmb
      simp [hmbf]; ring
  have hsup_pt : ∀ k : Fin 6, ¬ obs6opRel.rel v k →
      localSupply obs6opRel w110Vec p h v k =
        p v * w110Vec k - α * (if obs6opAdj k vp = false then w110Vec k else 0) := by
    intro k hnv_k
    have hkv : k ≠ v := fun h => hnv_k (h ▸ obs6opRel.refl v)
    have hsum_a :
        (∑ a : Fin 6, if a ≠ v ∧ obs6opRel.rel v a ∧ obs6opRel.rel k a then h v a else 0) =
        if obs6opAdj k vp = true then α else 0 := by
      have hsub : ∀ a : Fin 6,
          (if a ≠ v ∧ obs6opRel.rel v a ∧ obs6opRel.rel k a then h v a else 0) =
          if a = vp then (if obs6opAdj k vp = true then α else 0) else 0 := by
        intro a
        by_cases havp : a = vp
        · subst havp
          by_cases hkvp : obs6opAdj k a = true
          · have hrel_ka : obs6opRel.rel k a := hkvp
            simp [hvvp.symm, hvp_rel, hrel_ka, hkvp, hout_eq]
          · have hnrel_ka : ¬ obs6opRel.rel k a := by simp [obs6opRel, hkvp]
            simp [hnrel_ka, hkvp]
        · simp [hout_eq a, havp]
      rw [Finset.sum_congr rfl fun a _ => hsub a, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    dsimp only [localSupply]
    rw [hout_sum, hsum_a]
    by_cases hkvp : obs6opAdj k vp = true
    · simp [hkvp]; ring
    · have hkvpf : obs6opAdj k vp = false := Bool.eq_false_iff.mpr hkvp
      simp [hkvpf]; ring
  have hdem_sum : ∑ b ∈ B, localDemand obs6opRel w110Vec p h v b =
      (p v * ∑ b : Fin 6, if w110B v m b = true then w110Vec b else 0) -
        α * ∑ b : Fin 6, if (w110B v m b && !obs6opAdj vm b) = true then w110Vec b else 0 := by
    rw [Finset.sum_congr rfl hdem_pt, Finset.sum_sub_distrib]
    congr 1
    · simp only [B, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : w110B v m b = true <;> simp [hb]
    · simp only [B, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : w110B v m b = true <;> by_cases hmb : obs6opAdj vm b = true <;> simp [hb, hmb]
  have hsup_sum :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k),
        localSupply obs6opRel w110Vec p h v k =
      (p v * ∑ k : Fin 6, if w110NB v m k = true then w110Vec k else 0) -
        α * ∑ k : Fin 6, if (w110NB v m k && !obs6opAdj k vp) = true then w110Vec k else 0 := by
    have hcongr := Finset.sum_congr rfl
      fun k (hk : k ∈ Finset.univ.filter
          (fun k => ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k)) =>
        hsup_pt k (Finset.mem_filter.mp hk).2.1
    rw [hcongr, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : w110NB v m k = true
      · have hk' : ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k := by
          simpa [B] using (w110NB_iff v m k).mp hk
        simp only [eq_true hk, eq_true hk', ↓reduceIte]
      · have hk' : ¬ (¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k) := by
          intro hc; exact hk ((w110NB_iff v m k).mpr (by simpa [B] using hc))
        simp only [eq_false hk, eq_false hk', ↓reduceIte, mul_zero]
    · rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : w110NB v m k = true
      · have hk' : ¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k := by
          simpa [B] using (w110NB_iff v m k).mp hk
        by_cases hkvp : obs6opAdj k vp = true
        · simp only [eq_true hk', hkvp, Bool.true_eq_false, Bool.not_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
        · have hkvpF : obs6opAdj k vp = false := Bool.eq_false_iff.mpr hkvp
          simp only [eq_true hk, eq_true hk', hkvpF, Bool.not_false, Bool.and_true,
            ↓reduceIte]
      · have hk' : ¬ (¬ obs6opRel.rel v k ∧ ∃ b ∈ B, obs6opRel.rel b k) := by
          intro hc; exact hk ((w110NB_iff v m k).mpr (by simpa [B] using hc))
        have hkF : w110NB v m k = false := Bool.eq_false_iff.mpr hk
        simp only [eq_false hk', hkF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero]
  have hineq2 :
      (p v * ∑ b : Fin 6, if w110B v m b = true then w110Vec b else 0) -
        α * (∑ b : Fin 6, if (w110B v m b && !obs6opAdj vm b) = true then w110Vec b else 0) ≤
      (p v * ∑ k : Fin 6, if w110NB v m k = true then w110Vec k else 0) -
        α * (∑ k : Fin 6, if (w110NB v m k && !obs6opAdj k vp) = true then w110Vec k else 0) :=
    hdem_sum ▸ (hsup_sum ▸ (by convert hineq))
  rw [w110DInt_eq v m, w110CInt_eq vm v vp m]
  linarith

open Classical in
private lemma obs6op_w110_no_singleCycle (L : ℕ) (cyc : Fin L ↪ Fin 6) (p : Fin 6 → ℝ)
    (_hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 6, p i = 1)
    (cert : EulerFactT2Cert obs6opRel w110Vec p)
    (hsupp_cyc : ∀ u v : Fin 6, cert.h u v ≠ 0 → ∃ t : Fin L, u = cyc t ∧ v = cyc (finNext t)) :
    False := by
  have hhall_all : ∀ v : Fin 6, LocalThreeCycleHall obs6opRel w110Vec p cert.h v :=
    (eulerFactT2_vertex_decoupling obs6op_isTournament w110Vec p cert.h
      cert.h_nonneg cert.h_supp cert.h_euler).1.mp ⟨cert, rfl⟩
  by_cases hhz : ∀ u a : Fin 6, cert.h u a = 0
  · have hpz : ∀ v : Fin 6, p v ≤ 0 := fun v => obs6op_w110_hall_hzero v p cert.h hhz (hhall_all v)
    have hsum0 : ∑ v : Fin 6, p v ≤ 0 := Finset.sum_nonpos fun v _ => hpz v
    linarith
  · push Not at hhz
    obtain ⟨u₀, a₀, hu₀a₀⟩ := hhz
    obtain ⟨t₀, rfl, rfl⟩ := hsupp_cyc u₀ a₀ hu₀a₀
    have hLpos : 0 < L := t₀.isLt.trans_le' (Nat.zero_le _)
    have hL2 : 2 ≤ L := by
      by_contra hlt
      have hL1 : L = 1 := by omega
      subst hL1
      have hne := (cert.h_supp (cyc t₀) (cyc (finNext t₀)) hu₀a₀).1
      have hnxt : finNext t₀ = t₀ := Subsingleton.elim _ _
      exact hne (congrArg cyc hnxt.symm)
    have hnext_prev : ∀ t : Fin L, finNext (finPrev t) = t := finNext_finPrev
    have hprev_next : ∀ t : Fin L, finPrev (finNext t) = t := finPrev_finNext
    have hout_eq : ∀ t : Fin L, ∀ a : Fin 6,
        cert.h (cyc t) a = if a = cyc (finNext t) then cert.h (cyc t) (cyc (finNext t)) else 0 := by
      intro t a
      by_cases ha : a = cyc (finNext t)
      · simp [ha]
      · simp only [ha, ↓reduceIte]
        by_contra hnz
        obtain ⟨t', ht1, ht2⟩ := hsupp_cyc (cyc t) a hnz
        have htt' : t = t' := cyc.injective ht1
        subst htt'
        exact ha ht2
    have hin_eq : ∀ t : Fin L, ∀ i : Fin 6,
        cert.h i (cyc t) = if i = cyc (finPrev t) then cert.h (cyc (finPrev t)) (cyc t) else 0 := by
      intro t i
      by_cases hi : i = cyc (finPrev t)
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        by_contra hnz
        obtain ⟨t', ht1, ht2⟩ := hsupp_cyc i (cyc t) hnz
        have ht_eq : finNext t' = t := cyc.injective ht2.symm
        have ht'_eq : t' = finPrev t := by rw [← ht_eq, hprev_next]
        subst ht'_eq
        exact hi ht1
    have hout_sum : ∀ t : Fin L, ∑ a : Fin 6, cert.h (cyc t) a = cert.h (cyc t) (cyc (finNext t)) :=
      fun t => by
        rw [Finset.sum_congr rfl fun a _ => hout_eq t a, Finset.sum_ite_eq']
        simp [Finset.mem_univ]
    have hin_sum : ∀ t : Fin L, ∑ i : Fin 6, cert.h i (cyc t) = cert.h (cyc (finPrev t)) (cyc t) :=
      fun t => by
        rw [Finset.sum_congr rfl fun i _ => hin_eq t i, Finset.sum_ite_eq']
        simp [Finset.mem_univ]
    have hstep_eq : ∀ t : Fin L,
        cert.h (cyc t) (cyc (finNext t)) =
          cert.h (cyc (finNext t)) (cyc (finNext (finNext t))) := by
      intro t
      calc cert.h (cyc t) (cyc (finNext t))
          = cert.h (cyc (finPrev (finNext t))) (cyc (finNext t)) := by rw [hprev_next]
        _ = ∑ i : Fin 6, cert.h i (cyc (finNext t)) := (hin_sum (finNext t)).symm
        _ = ∑ a : Fin 6, cert.h (cyc (finNext t)) a := (cert.h_euler (cyc (finNext t))).symm
        _ = cert.h (cyc (finNext t)) (cyc (finNext (finNext t))) := hout_sum (finNext t)
    let α : ℝ := cert.h (cyc t₀) (cyc (finNext t₀))
    have hα_pos : 0 < α := lt_of_le_of_ne (cert.h_nonneg _ _) (Ne.symm hu₀a₀)
    have hstep_n : ∀ n : ℕ,
        cert.h (cyc ⟨(t₀.1 + n) % L, Nat.mod_lt _ hLpos⟩)
               (cyc (finNext ⟨(t₀.1 + n) % L, Nat.mod_lt _ hLpos⟩)) = α := by
      intro n
      induction n with
      | zero =>
        have hidx : (⟨(t₀.1 + 0) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = t₀ :=
          Fin.ext (by simpa using Nat.mod_eq_of_lt t₀.isLt)
        rw [hidx]
      | succ n ih =>
        let idx : Fin L := ⟨(t₀.1 + n) % L, Nat.mod_lt _ hLpos⟩
        have hn1 : (⟨(t₀.1 + (n + 1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = finNext idx := by
          ext; simp [idx, finNext, Nat.add_assoc]
        rw [hn1, ← hstep_eq idx]
        exact ih
    have hα_all : ∀ t : Fin L, cert.h (cyc t) (cyc (finNext t)) = α := by
      intro t
      let d := (t.1 + L - t₀.1) % L
      have ht_idx : (⟨(t₀.1 + d) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = t := by
        ext
        have ht0 := t₀.isLt
        have ht := t.isLt
        simp only [d]
        rw [Nat.add_mod_mod]
        by_cases hle : t₀.1 ≤ t.1
        · have hsub : t₀.1 + (t.1 + L - t₀.1) = t.1 + L := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        · have hsub : t₀.1 + (t.1 + L - t₀.1) = t.1 + L := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      have hd := hstep_n d
      rw [ht_idx] at hd
      exact hd
    have hp_pos : ∀ t : Fin L, 0 < p (cyc t) := by
      intro t
      have hsup_all : obs6opRel.rel (cyc t) (cyc (finNext t)) :=
        (cert.h_supp (cyc t) (cyc (finNext t)) (by rw [hα_all t]; exact ne_of_gt hα_pos)).2
      have hne_all : cyc t ≠ cyc (finNext t) :=
        (cert.h_supp (cyc t) (cyc (finNext t)) (by rw [hα_all t]; exact ne_of_gt hα_pos)).1
      obtain ⟨k, hk_ne_v, hk_ne_vp, hvpk, hkv⟩ :=
        w110_every_arc_threeCycle (cyc t) (cyc (finNext t)) hne_all hsup_all
      have hvk_false : obs6opAdj (cyc t) k = false := by
        have hrel_kv : obs6opRel.rel k (cyc t) := hkv
        have hnrel_vk : ¬ obs6opRel.rel (cyc t) k :=
          (obs6op_isTournament k (cyc t) hk_ne_v).mp hrel_kv
        exact Bool.eq_false_iff.mpr hnrel_vk
      have hsup := cert.supply_le (cyc t) k (by simp [obs6opRel, hvk_false])
      have hf1_nn : 0 ≤ ∑ b : Fin 6, cert.f1 (cyc t) k b :=
        Finset.sum_nonneg fun b _ => cert.f1_nonneg _ _ _
      have ha_eq : (∑ a : Fin 6,
            if a ≠ k ∧ obs6opRel.rel a k then cert.h (cyc t) a * w110Vec k else 0) =
          α * w110Vec k := by
        have hsub : ∀ a : Fin 6,
            (if a ≠ k ∧ obs6opRel.rel a k then cert.h (cyc t) a * w110Vec k else 0) =
            if a = cyc (finNext t) then α * w110Vec k else 0 := by
          intro a
          by_cases ha : a = cyc (finNext t)
          · subst ha
            have hrel_ak : obs6opRel.rel (cyc (finNext t)) k := hvpk
            simp [hk_ne_vp.symm, hrel_ak, hα_all t]
          · simp [ha, hout_eq t a]
        rw [Finset.sum_congr rfl fun a _ => hsub a, Finset.sum_ite_eq']
        simp [Finset.mem_univ]
      rw [ha_eq] at hsup
      have hw_pos : 0 < w110Vec k := by fin_cases k <;> norm_num [w110Vec]
      have hpw : α * w110Vec k ≤ p (cyc t) * w110Vec k := by linarith
      have hpα : α ≤ p (cyc t) := le_of_mul_le_mul_right hpw hw_pos
      linarith
    have hgood : ∀ t : Fin L, w110GoodRank (cyc (finPrev t)) (cyc t) <
        w110GoodRank (cyc t) (cyc (finNext t)) := by
      intro t
      let vm := cyc (finPrev t)
      let v := cyc t
      let vp := cyc (finNext t)
      have hα_prev : cert.h vm v = α := by
        have h1 := hα_all (finPrev t)
        rw [hnext_prev] at h1
        exact h1
      have hne_prev : vm ≠ v :=
        (cert.h_supp vm v (by rw [hα_prev]; exact ne_of_gt hα_pos)).1
      have hrel_prev : obs6opRel.rel vm v :=
        (cert.h_supp vm v (by rw [hα_prev]; exact ne_of_gt hα_pos)).2
      have hne_next : v ≠ vp :=
        (cert.h_supp v vp (by rw [hα_all t]; exact ne_of_gt hα_pos)).1
      have hrel_next : obs6opRel.rel v vp :=
        (cert.h_supp v vp (by rw [hα_all t]; exact ne_of_gt hα_pos)).2
      rcases w110_triple_bad_or_rank vm v vp hne_prev hrel_prev hne_next hrel_next with hbad | hrank
      · exfalso
        have hout_eq_v : ∀ a : Fin 6, cert.h v a = if a = vp then α else 0 := fun a => by
          rw [hout_eq t a]; by_cases ha : a = vp <;> simp [ha, vp, hα_all t]
        have hin_eq_v : ∀ i : Fin 6, cert.h i v = if i = vm then α else 0 := fun i => by
          rw [hin_eq t i]
          by_cases hi : i = vm
          · simp only [hi, vm, ↓reduceIte]; exact hα_prev
          · simp [hi, vm]
        have hout_sum_v : ∑ a : Fin 6, cert.h v a = α := by
          rw [hout_sum t, hα_all t]
        have hmask := fun m => obs6op_w110_mask_ineq vm v vp p cert.h hne_prev hrel_prev
          hne_next hrel_next hout_sum_v hout_eq_v hin_eq_v (hhall_all v) m
        let m1 := w110Wit1 vm v vp
        let m2 := w110Wit2 vm v vp
        have h1 := hmask m1
        have h2 := hmask m2
        by_cases hcond1 : (decide (0 < m1) && decide (w110CInt vm v vp m1 ≤ 0) &&
            decide (0 < w110DInt v m1)) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
          have hc1 : (w110CInt vm v vp m1 : ℝ) ≤ 0 := Int.cast_nonpos.mpr hcond1.1.2
          have hd1 : (0 : ℝ) < (w110DInt v m1 : ℝ) := Int.cast_pos.mpr hcond1.2
          have hpv : 0 < p v := hp_pos t
          nlinarith
        · have hcond1f : (decide (0 < m1) && decide (w110CInt vm v vp m1 ≤ 0) &&
              decide (0 < w110DInt v m1)) = false := Bool.eq_false_iff.mpr hcond1
          have hcond2 : (decide (0 < m1) && decide (0 < m2) &&
              decide (0 < w110CInt vm v vp m1) && decide (w110CInt vm v vp m2 < 0) &&
              decide (0 < w110DInt v m1 * (-w110CInt vm v vp m2) +
                w110DInt v m2 * w110CInt vm v vp m1)) = true := by
            simpa [w110BadTripleBool, m1, m2, hcond1f] using hbad
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
          have hc1_pos : (0 : ℝ) < (w110CInt vm v vp m1 : ℝ) := Int.cast_pos.mpr hcond2.1.1.2
          have hc2_neg : (w110CInt vm v vp m2 : ℝ) < 0 := by exact_mod_cast hcond2.1.2
          have hcross : (0 : ℝ) <
              (w110DInt v m1 : ℝ) * (-(w110CInt vm v vp m2 : ℝ)) +
              (w110DInt v m2 : ℝ) * (w110CInt vm v vp m1 : ℝ) := by
            exact_mod_cast hcond2.2
          have hmul1 : p v * ((w110DInt v m1 : ℝ) * (-(w110CInt vm v vp m2 : ℝ))) ≤
              α * ((w110CInt vm v vp m1 : ℝ) * (-(w110CInt vm v vp m2 : ℝ))) := by
            have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ -(w110CInt vm v vp m2 : ℝ))
            linarith
          have hmul2 : p v * ((w110DInt v m2 : ℝ) * (w110CInt vm v vp m1 : ℝ)) ≤
              α * ((w110CInt vm v vp m2 : ℝ) * (w110CInt vm v vp m1 : ℝ)) := by
            have := mul_le_mul_of_nonneg_right h2 (le_of_lt hc1_pos)
            linarith
          have hsum_le : p v * ((w110DInt v m1 : ℝ) * (-(w110CInt vm v vp m2 : ℝ)) +
              (w110DInt v m2 : ℝ) * (w110CInt vm v vp m1 : ℝ)) ≤ 0 := by linarith
          have hpv : 0 < p v := hp_pos t
          nlinarith
      · exact hrank
    have hmono : ∀ n : ℕ,
        w110GoodRank (cyc (finPrev t₀)) (cyc t₀) + n ≤
          w110GoodRank (cyc (finPrev ⟨(t₀.1 + n) % L, Nat.mod_lt _ hLpos⟩))
                       (cyc ⟨(t₀.1 + n) % L, Nat.mod_lt _ hLpos⟩) := by
      intro n
      induction n with
      | zero =>
        have hidx : (⟨(t₀.1 + 0) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = t₀ :=
          Fin.ext (by simpa using Nat.mod_eq_of_lt t₀.isLt)
        rw [hidx]; simp
      | succ n ih =>
        let idx : Fin L := ⟨(t₀.1 + n) % L, Nat.mod_lt _ hLpos⟩
        have hn1 : (⟨(t₀.1 + (n + 1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = finNext idx := by
          ext; simp [idx, finNext, Nat.add_assoc]
        rw [hn1, hprev_next]
        have hstep := hgood idx
        dsimp only [idx] at hstep ⊢
        omega
    have hcontr := hmono L
    have hidxL : (⟨(t₀.1 + L) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = t₀ :=
      Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt t₀.isLt])
    rw [hidxL] at hcontr
    omega

theorem obs6op_w110_singleCycle_eulerFactT2_false_but_superConcentrated_true :
    (∀ (L : ℕ) (cyc : Fin L ↪ Fin 6) (p : Fin 6 → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i : Fin 6, p i = 1) →
      ¬ ∃ cert : EulerFactT2Cert obs6opRel w110Vec p,
          ∀ u v : Fin 6, cert.h u v ≠ 0 → ∃ t : Fin L, u = cyc t ∧ v = cyc (finNext t)) ∧
    (∃ p : Fin 6 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 6, p i = 1) ∧
      ∃ cert : EulerFactT2Cert obs6opRel w110Vec p,
        0 < p 0 ∧ ∑ a : Fin 6, cert.h 0 a = 2 * p 0) := by
  refine ⟨fun L cyc p hp_nn hp_sum ⟨cert, hsupp⟩ =>
    obs6op_w110_no_singleCycle L cyc p hp_nn hp_sum cert hsupp, ?_⟩
  refine obs6op_branchB_cert (fun i => by fin_cases i <;> norm_num [w110Vec]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [w110Vec]

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.w110Vec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms w110Vec

/--
info: 'DATG.Core.TournamentEulerFactT2Closure.obs6op_w110_singleCycle_eulerFactT2_false_but_superConcentrated_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obs6op_w110_singleCycle_eulerFactT2_false_but_superConcentrated_true

end Theorem5QuotientReductionAndSeparations

end DATG.Core.TournamentEulerFactT2Closure
