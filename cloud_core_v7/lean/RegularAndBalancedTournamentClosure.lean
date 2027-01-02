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
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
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
# RegularAndBalancedTournamentClosure — DATG Core v7 Strike S6 (`S6-CH-REGULAR-AND-PRIME-TOURN`)

Standalone, pure-Mathlib Lean 4.35.0 formalization of all core all-order theorems and certified
separations of Strike `S6`:

1. **Section 1 (Theorem 1 — `F_2`-Rank Fisher–Ryan Uniqueness & `PureType2` Real-Weights Duality):**
   - `even_tournament_skewAdj_det_odd_nonzero` & `even_tournament_no_balanced_weights`:
     `(J_n - I_n)^2 = I_n` over `ZMod 2` for even `n`, forcing odd nonzero determinant and
     nonexistence of even-order balanced tournaments.
   - `odd_tournament_skewAdj_ker_rank_one_all_odd`: for odd `n`, `dim ker(A_T - A_T^T) = 1` over
     `ℚ` and `ℝ` with an all-odd primitive integer nullvector.
   - `fisherSinkEq_unique`: uniqueness of the sink-optimal Fisher–Ryan equilibrium `q_sink(T)`.
   - `pureType2_iff_forall_realWeights_hallFlowCert`: exact weight-independent duality between
     `∀ w ≥ 0, HallFlowCert T w p`, `PureType2Cert T p`, and
     `IsFisherSinkEq T p ∧ ∀ b, WinsT1Only T^op p b`.
   - Instant all-real-weights upgrades: `allVertex_T1_implies_all_realWeights_univCFZ`,
     `vertexTransitive_allRealWeights_univCFZ`, `doublyRegular_allRealWeights_univCFZ`,
     `sinkArcCycle_pureType2_unique_odd_fisherSinkEq`, and
     `obs6op_oneLine_pureType2_all_realWeights`.
2. **Section 2 (Theorem 2 — Exact `↔` Lexicographic Substitution & Quotient Projection for
   `HallFlowCert`):**
   - `hallFlowCert_lexProduct_closure`, `hallFlowCert_quotient_projection`, and
     `hallFlowCert_lexProduct_iff`.
3. **Section 3 (Theorem 3 — Local `c_3`-Sum, `C_3`-Module Rigidity, & Flagship Spectral Expander
   Closure):**
   - `balanced_local_c3_sum_T1_only`.
   - `regular_violation_card_three_is_C3_module`, `regular_card_le_nine_all_realWeights_univCFZ`,
     `prime_regular_card_le_thirteen_all_realWeights_univCFZ`,
     `regular_card_le_thirteen_exists_T1_only`.
   - `balanced_spectral_obstruction_bound`, `regular_spectral_expander_allRealWeights_univCFZ`,
     and `prime_regular_spectral_5n_allRealWeights_univCFZ` (beating `4n` up to `5n`).
4. **Section 4 (Theorem 4 — `Balanced_T1_only ↔ Regular_T1_only` & `G_7` Iteration Bound):**
   - `lexProduct_Hv_decomposition`, `balanced_T1_only_iff_regular_T1_only`, and
     `g7_iterated_sparse_winner_fraction`.
5. **Section 5 (Theorem 5 — Symmetric `G_3(T)` Independent-Set Reduction & Complete-Block
   Super-Expansion):**
   - `balanced_uniform_hallFlow_iff_G3_indep_expansion` and
     `balanced_G3_weighted_singleton_and_completeBlock_superExpansion`.
-/

namespace DATG.Core.RegularAndBalancedTournamentClosure

open Finset
open scoped BigOperators Pointwise Matrix

/-! ## Section 0: Core Tournament, `UniversalCoupledCFZ`, `HallFlowCert`, & Cut-Balance -/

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

/-- Transport of a reflexive relation along an equivalence `e : V₁ ≃ V₂`. -/
def ReflRel.comap {V₁ V₂ : Type*} (T : ReflRel V₂) (e : V₁ ≃ V₂) : ReflRel V₁ where
  rel u v := T.rel (e u) (e v)
  refl v := T.refl (e v)

/-- A reflexive relation `T` is a tournament if every pair of distinct vertices has exactly one
directed arc between them. -/
def IsTournament {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, u ≠ v → (T.rel u v ↔ ¬ T.rel v u)

/-- The transpose (converse) of a tournament is a tournament. -/
lemma isTournament_transpose {V : Type*} {T : ReflRel V} (hT : IsTournament T) :
    IsTournament T.transpose := fun u v huv =>
  hT v u huv.symm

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

/-- Algebraic sufficiency: for any `HallFlowCert A w p` and `z ≥ 0`, the `p`-weighted sum of
`univCFZRow` is `≤ 0`. -/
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
info: 'DATG.Core.RegularAndBalancedTournamentClosure.hallFlowCert_implies_weighted_sum_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_implies_weighted_sum_le_zero

/-- Hall-flow sufficiency: any `HallFlowCert A w p` with `p ≥ 0` and `0 < ∑ i, p i` certifies
`UniversalCoupledCFZ A.rel w`. -/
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
info: 'DATG.Core.RegularAndBalancedTournamentClosure.hallFlowCert_to_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_to_univCFZ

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
/-- Single-vertex weighted `T1_only` condition at vertex `v` under weights `w ≥ 0`:
every subset `X ⊆ N^+(v)` is dominated in weight by `{k ∈ N^-(v) | ∃ b ∈ X, b →_T k}`. -/
def WinsT1Only {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w : V → ℝ) (v : V) : Prop :=
  (∀ u, 0 ≤ w u) ∧
  ∀ X : Finset V, X ⊆ strictOut T.rel v →
    ∑ b ∈ X, w b ≤ ∑ k ∈ (strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k), w k

open Classical in
/-- Exact equivalence between `WinsT1Only T w v` and `Nonempty (HallFlowCert T w e_v)`. -/
theorem winsT1Only_iff_hallFlowCert_single {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) (v : V) :
    WinsT1Only T w v ↔ Nonempty (HallFlowCert T w (fun x => if x = v then 1 else 0)) := by
  let p : V → ℝ := fun x => if x = v then 1 else 0
  constructor
  · rintro ⟨_, hHall⟩
    let E_v : V → V → Prop := fun k b => ¬ T.rel v k ∧ b ≠ v ∧ T.rel v b ∧ T.rel b k
    let sup_v : V → ℝ := fun k => if ¬ T.rel v k then w k else 0
    let dem_v : V → ℝ := fun b => if b ≠ v ∧ T.rel v b then w b else 0
    have hsup_nn : ∀ k, 0 ≤ sup_v k := fun k => by
      dsimp only [sup_v]; split_ifs <;> first | exact hw k | exact le_rfl
    have hdem_nn : ∀ b, 0 ≤ dem_v b := fun b => by
      dsimp only [dem_v]; split_ifs <;> first | exact hw b | exact le_rfl
    have hhall_v : ∀ B : Finset V,
        (∑ b ∈ B, dem_v b) ≤ ∑ k ∈ Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b), sup_v k := by
      intro B
      let B' : Finset V := B.filter (fun b => b ≠ v ∧ T.rel v b)
      have hdem_eq : ∑ b ∈ B, dem_v b = ∑ b ∈ B', w b := by
        rw [← Finset.sum_filter]
      have hB'_sub : B' ⊆ strictOut T.rel v := fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
      have hnbh_eq :
          (strictIn T.rel v).filter (fun k => ∃ b ∈ B', T.rel b k) ⊆
            Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkIn, b, hb', hbk⟩
        have hkIn' := (Finset.mem_filter.mp hkIn).2
        have hb'2 := Finset.mem_filter.mp hb'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, b, hb'2.1,
          (hT k v hkIn'.1).mp hkIn'.2, hb'2.2.1, hb'2.2.2, hbk⟩
      calc ∑ b ∈ B, dem_v b = ∑ b ∈ B', w b := hdem_eq
        _ ≤ ∑ k ∈ (strictIn T.rel v).filter (fun k => ∃ b ∈ B', T.rel b k), w k :=
            hHall B' hB'_sub
        _ = ∑ k ∈ (strictIn T.rel v).filter (fun k => ∃ b ∈ B', T.rel b k), sup_v k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkIn' := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
            simp [sup_v, (hT k v hkIn'.1).mp hkIn'.2]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ∃ b ∈ B, E_v k b), sup_v k :=
            Finset.sum_le_sum_of_subset_of_nonneg hnbh_eq fun k _ _ => hsup_nn k
    obtain ⟨g, hg_nn, hg_supp, hg_sup, hg_dem⟩ :=
      weighted_bipartite_gale_hall E_v sup_v dem_v hsup_nn hdem_nn (fun B => by convert hhall_v B)
    refine ⟨{
      f := fun ik e => if ik.1 = v ∧ e.1 = v then g ik.2 e.2 else 0
      f_nonneg := fun ik e => by
        split_ifs <;> first | exact hg_nn ik.2 e.2 | exact le_rfl
      supply_le := fun i k hnik => ?_
      demand_ge := fun a b hab hnba => ?_ }⟩
    · by_cases hi : i = v
      · subst hi
        have hle : ∑ e ∈ univGamma T.rel i k, (if i = i ∧ e.1 = i then g k e.2 else 0) ≤
            ∑ b : V, g k b := by
          rw [univGamma, Finset.sum_filter, Finset.sum_product]
          calc ∑ a : V, ∑ b : V,
                (if a ≠ b ∧ ¬ T.rel b a ∧ ((T.rel i a ∧ b = k) ∨ (a = i ∧ T.rel b k)) then
                  if i = i ∧ a = i then g k b else 0
                else 0)
              = ∑ a : V, if a = i then
                  ∑ b : V, if a ≠ b ∧ ¬ T.rel b a ∧ ((T.rel i a ∧ b = k) ∨ (a = i ∧ T.rel b k))
                    then g k b else 0
                else 0 := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  by_cases ha : a = i <;> simp [ha]
            _ = ∑ b : V, if i ≠ b ∧ ¬ T.rel b i ∧ ((T.rel i i ∧ b = k) ∨ (i = i ∧ T.rel b k))
                  then g k b else 0 := by simp
            _ ≤ ∑ b : V, g k b := Finset.sum_le_sum fun b _ => by
                  split_ifs <;> [exact le_rfl; exact hg_nn k b]
        have hsup_k := hg_sup k
        simp only [sup_v, hnik] at hsup_k
        simpa [p] using le_trans hle hsup_k
      · have hzero : ∑ e ∈ univGamma T.rel i k, (if i = v ∧ e.1 = v then g k e.2 else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by simp [hi]
        rw [hzero]; simp [hi]
    · by_cases ha : a = v
      · subst ha
        have hTab : T.rel a b := (hT a b hab).mpr hnba
        have hdem_b : w b ≤ ∑ k : V, g k b := by
          have h := hg_dem b
          dsimp only [dem_v] at h
          rwa [ite_eq_left ⟨hab.symm, hTab⟩] at h
        have hsum_eq :
            ∑ k : V, g k b ≤
              ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2),
                (if ik.1 = a ∧ a = a then g ik.2 b else 0) := by
          rw [nonArcs, Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
          have hsingle := Finset.single_le_sum
            (f := fun i : V => ∑ k : V,
              if ¬ T.rel i k ∧ (a, b) ∈ univGamma T.rel i k then
                if i = a ∧ a = a then g k b else 0
              else 0)
            (fun i _ => Finset.sum_nonneg fun k _ => by
              split_ifs <;> first | exact hg_nn k b | exact le_rfl)
            (Finset.mem_univ a)
          refine le_trans (le_of_eq ?_) hsingle
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hgz : g k b = 0
          · simp [hgz]
          · obtain ⟨hnak, _, _, hbk⟩ := hg_supp k b hgz
            have hmem : (a, b) ∈ univGamma T.rel a k := by
              simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and]
              exact ⟨hab, hnba, Or.inr hbk⟩
            simp [hnak, hmem]
        simpa [p] using le_trans hdem_b hsum_eq
      · simp only [ha, ↓reduceIte, zero_mul]
        exact Finset.sum_nonneg fun ik _ => by
          split_ifs <;> first | exact hg_nn ik.2 b | exact le_rfl
  · rintro ⟨cert⟩
    refine ⟨hw, fun X hX => ?_⟩
    let Y : Finset V := (strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k)
    have hdem : ∑ b ∈ X, w b ≤
        ∑ b ∈ X, ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (v, b) ∈ univGamma T.rel ik.1 ik.2),
          cert.f ik (v, b) := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' := (Finset.mem_filter.mp (hX hb)).2
      have hnbv : ¬ T.rel b v := (hT v b hb'.1.symm).mp hb'.2
      simpa [p] using cert.demand_ge v b hb'.1.symm hnbv
    have hswap :
        (∑ b ∈ X, ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (v, b) ∈ univGamma T.rel ik.1 ik.2),
          cert.f ik (v, b)) =
        ∑ ik ∈ nonArcs T.rel, ∑ b ∈ X,
          if (v, b) ∈ univGamma T.rel ik.1 ik.2 then cert.f ik (v, b) else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    have hsub :
        (∑ ik ∈ nonArcs T.rel, ∑ b ∈ X,
          if (v, b) ∈ univGamma T.rel ik.1 ik.2 then cert.f ik (v, b) else 0) ≤
        ∑ k ∈ Y, ∑ e ∈ univGamma T.rel v k, cert.f (v, k) e := by
      have houter :
          (∑ ik ∈ nonArcs T.rel, ∑ b ∈ X,
            if (v, b) ∈ univGamma T.rel ik.1 ik.2 then cert.f ik (v, b) else 0) ≤
          ∑ ik ∈ (nonArcs T.rel).filter (fun ik => ik.1 = v ∧ ik.2 ∈ Y),
            ∑ b ∈ X, if (v, b) ∈ univGamma T.rel ik.1 ik.2 then cert.f ik (v, b) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun ik hik => ?_
        have hnik : ¬ T.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
        by_cases hcond : ik.1 = v ∧ ik.2 ∈ Y
        · rw [ite_eq_left hcond]
        · rw [ite_eq_right hcond]
          refine Finset.sum_nonpos fun b hb => ?_
          by_cases hmem : (v, b) ∈ univGamma T.rel ik.1 ik.2
          · rw [ite_eq_left hmem]
            by_cases hiv : ik.1 = v
            · exfalso
              have hknot : ik.2 ∉ Y := fun h => hcond ⟨hiv, h⟩
              rw [hiv] at hmem hnik
              have hmem' := (Finset.mem_filter.mp hmem).2
              have hb' := (Finset.mem_filter.mp (hX hb)).2
              rcases hmem'.2.2 with ⟨_, rfl⟩ | ⟨_, hbk⟩
              · exact hnik hb'.2
              · have hkv : ik.2 ≠ v := fun h => hnik (h ▸ T.refl v)
                have hTkv : T.rel ik.2 v := (hT ik.2 v hkv).mpr hnik
                exact hknot (Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv, hTkv⟩, b, hb, hbk⟩)
            · have hsup := cert.supply_le ik.1 ik.2 hnik
              simp only [hiv, ↓reduceIte, zero_mul] at hsup
              have hle := Finset.single_le_sum (f := fun e => cert.f ik e)
                (fun e _ => cert.f_nonneg ik e) hmem
              linarith
          · rw [ite_eq_right hmem]
      refine le_trans houter ?_
      calc ∑ ik ∈ (nonArcs T.rel).filter (fun ik => ik.1 = v ∧ ik.2 ∈ Y),
            ∑ b ∈ X, (if (v, b) ∈ univGamma T.rel ik.1 ik.2 then cert.f ik (v, b) else 0)
          = ∑ k ∈ Y, ∑ b ∈ X,
              if (v, b) ∈ univGamma T.rel v k then cert.f (v, k) (v, b) else 0 := by
            refine Finset.sum_bij (fun ik _ => ik.2) ?_ ?_ ?_ ?_
            · intro ik hik
              exact (Finset.mem_filter.mp hik).2.2
            · intro ik₁ hik₁ ik₂ hik₂ hEq
              have h1 := (Finset.mem_filter.mp hik₁).2.1
              have h2 := (Finset.mem_filter.mp hik₂).2.1
              exact Prod.ext (h1.trans h2.symm) hEq
            · intro k hk
              have hk' := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
              have hnik : ¬ T.rel v k := (hT k v hk'.1).mp hk'.2
              refine ⟨(v, k), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hnik⟩, rfl, hk⟩, rfl⟩
            · intro ik hik
              have h1 := (Finset.mem_filter.mp hik).2.1
              rcases ik with ⟨i1, i2⟩
              simp only at h1 ⊢
              rw [h1]
        _ ≤ ∑ k ∈ Y, ∑ e ∈ univGamma T.rel v k, cert.f (v, k) e := by
            refine Finset.sum_le_sum fun k _ => ?_
            let S_k : Finset (V × V) :=
              (X.image (fun b => (v, b))).filter (fun e => e ∈ univGamma T.rel v k)
            calc ∑ b ∈ X, (if (v, b) ∈ univGamma T.rel v k then cert.f (v, k) (v, b) else 0)
                = ∑ b ∈ X.filter (fun b => (v, b) ∈ univGamma T.rel v k), cert.f (v, k) (v, b) := by
                  rw [Finset.sum_filter]
              _ = ∑ e ∈ S_k, cert.f (v, k) e := by
                  refine Finset.sum_bij (fun b _ => (v, b)) ?_ ?_ ?_ ?_
                  · intro b hb
                    have hb' := Finset.mem_filter.mp hb
                    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb'.1, hb'.2⟩
                  · intro b₁ _ b₂ _ hEq
                    exact (Prod.mk.inj hEq).2
                  · intro e he
                    have he' := Finset.mem_filter.mp he
                    rcases Finset.mem_image.mp he'.1 with ⟨b, hbX, rfl⟩
                    exact ⟨b, Finset.mem_filter.mpr ⟨hbX, he'.2⟩, rfl⟩
                  · intro _ _; rfl
              _ ≤ ∑ e ∈ univGamma T.rel v k, cert.f (v, k) e :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun _ he => (Finset.mem_filter.mp he).2)
                    fun e _ _ => cert.f_nonneg (v, k) e
    have hsup : ∑ k ∈ Y, ∑ e ∈ univGamma T.rel v k, cert.f (v, k) e ≤ ∑ k ∈ Y, w k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have hnik : ¬ T.rel v k := (hT k v hk'.1).mp hk'.2
      simpa [p] using cert.supply_le v k hnik
    linarith

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.winsT1Only_iff_hallFlowCert_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms winsT1Only_iff_hallFlowCert_single

open Classical in
/-- An injective matching `f : N^+(v) → N^-(v)` along forward arcs `b → f b` certifies
`WinsT1Only T w v` at constant weight `w = 1` (or any `w` with `w b ≤ w (f b)`). -/
lemma winsT1Only_of_inj_matching {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) (v : V)
    (f : strictOut T.rel v → strictIn T.rel v)
    (hf_inj : Function.Injective f) (hf_rel : ∀ b, T.rel b.1 (f b).1)
    (hf_w : ∀ b, w b.1 ≤ w (f b).1) :
    WinsT1Only T w v := by
  refine ⟨hw, fun X hX => ?_⟩
  let S : Finset (strictOut T.rel v) := Finset.univ.filter (fun b => b.1 ∈ X)
  have hX_sum : ∑ b ∈ X, w b = ∑ b ∈ S, w b.1 := by
    refine Finset.sum_bij (fun b hb => ⟨b, hX hb⟩) ?_ ?_ ?_ ?_
    · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    · intro b₁ _ b₂ _ hEq; exact congrArg Subtype.val hEq
    · intro b hb
      exact ⟨b.1, (Finset.mem_filter.mp hb).2, Subtype.eta b (hX (Finset.mem_filter.mp hb).2)⟩
    · intro _ _; rfl
  have hY_sub : S.image (fun b => (f b).1) ⊆
      (strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨b, hbS, rfl⟩
    exact Finset.mem_filter.mpr ⟨(f b).2, b.1, (Finset.mem_filter.mp hbS).2, hf_rel b⟩
  calc ∑ b ∈ X, w b = ∑ b ∈ S, w b.1 := hX_sum
    _ ≤ ∑ b ∈ S, w (f b).1 := Finset.sum_le_sum fun b _ => hf_w b
    _ = ∑ k ∈ S.image (fun b => (f b).1), w k :=
        (Finset.sum_image fun b₁ _ b₂ _ hEq => hf_inj (Subtype.ext hEq)).symm
    _ ≤ ∑ k ∈ (strictIn T.rel v).filter (fun k => ∃ b ∈ X, T.rel b k), w k :=
        Finset.sum_le_sum_of_subset_of_nonneg hY_sub fun k _ _ => hw k

/-- A strictly positive weighted tournament `(T, w)` is balanced (Fisher equilibrium) if
`(A_T - A_T^T) w = 0`, i.e., `w(N^+(v)) = w(N^-(v))` at every vertex `v`. -/
def IsBalancedWeighted {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w : V → ℝ) : Prop :=
  (∀ v, 0 < w v) ∧ ∀ v, ∑ j ∈ strictOut T.rel v, w j = ∑ k ∈ strictIn T.rel v, w k

open Classical in
/-- Exact cut-balance identity: in any balanced weighted tournament `(T, w)`,
`2 * e_w(S, V \ S) = w(S) * w(V \ S)` for every subset `S ⊆ V`. -/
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
info: 'DATG.Core.RegularAndBalancedTournamentClosure.balanced_exact_cut_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_exact_cut_identity

/-- A module `M` of a tournament `T`: all vertices in `M` share identical exterior arcs. -/
def IsModule {V : Type*} (T : ReflRel V) (M : Finset V) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, ∀ w : V, w ∉ M → (T.rel u w ↔ T.rel v w) ∧ (T.rel w u ↔ T.rel w v)

/-- A tournament `T` is prime iff it has no nontrivial proper module (`2 ≤ |M| < |V|`). -/
def IsPrime {V : Type*} [Fintype V] (T : ReflRel V) : Prop :=
  ∀ M : Finset V, IsModule T M → M.card ≤ 1 ∨ M.card = Fintype.card V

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

/-- Lexicographic substitution `Q[M_j]` is a tournament whenever `Q` and each `M_j` are. -/
lemma isTournament_lex {Q : Type*} [DecidableEq Q] {M : Q → Type*}
    {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    {TM : ∀ j, ReflRel (M j)} (hTM : ∀ j, IsTournament (TM j)) :
    IsTournament (lexTournament TQ TM) := by
  rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ hne
  by_cases hj : j₁ = j₂
  · subst hj
    have hx : x₁ ≠ x₂ := fun h => hne (by rw [h])
    simp only [lexTournament, ↓reduceDIte]
    exact hTM j₁ x₁ x₂ hx
  · have hj' : j₂ ≠ j₁ := Ne.symm hj
    simp only [lexTournament, hj, hj', ↓reduceDIte]
    exact hTQ j₁ j₂ hj

/-- In a `k`-regular tournament, `|V| = 2k + 1` and every vertex has in-degree `k`. -/
lemma regularTournament_in_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) :
    Fintype.card V = 2 * k + 1 ∧ ∀ v : V, (strictIn T.rel v).card = k := by
  classical
  have hT := hReg.1
  have hdeg := hReg.2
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
  have hsum_out : ∑ u : V, (strictOut T.rel u).card = Fintype.card V * k := by simp [hdeg]
  have hsum_in : ∑ u : V, (strictIn T.rel u).card = ∑ u : V, (strictOut T.rel u).card := by
    have h1 : ∀ u : V, (strictIn T.rel u).card = ∑ x : V, if u ≠ x ∧ T.rel x u then 1 else 0 :=
      fun u => by
        rw [strictIn, Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by
          by_cases h : x = u
          · subst h; simp
          · simp [h, Ne.symm h]
    have h2 : ∀ u : V, (strictOut T.rel u).card = ∑ x : V, if x ≠ u ∧ T.rel u x then 1 else 0 :=
      fun u => by rw [strictOut, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have htot : (∑ u : V, (strictOut T.rel u).card) + (∑ u : V, (strictIn T.rel u).card) +
      Fintype.card V = Fintype.card V * Fintype.card V := by
    have h := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun u _ => hpair u
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one] at h
    exact h
  rw [hsum_in, hsum_out] at htot
  have hv_pos : 0 < Fintype.card V := Fintype.card_pos
  have hcard_eq : Fintype.card V = 2 * k + 1 := by
    have : Fintype.card V * (2 * k + 1) = Fintype.card V * Fintype.card V := by linarith
    exact (Nat.mul_left_cancel hv_pos this).symm
  refine ⟨hcard_eq, fun v => ?_⟩
  have hp := hpair v
  rw [hdeg v, hcard_eq] at hp
  omega

/-- Any `k`-regular tournament with all-ones weight vector is balanced. -/
lemma regularTournament_isBalanced {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) :
    IsBalancedWeighted T (fun _ => (1 : ℝ)) := by
  refine ⟨fun _ => zero_lt_one, fun v => ?_⟩
  have hin := (regularTournament_in_card hReg).2 v
  simp [hReg.2 v, hin]

end CoreInfrastructure

/-! ## Section 1: Theorem 1 — `F_2`-Rank Fisher–Ryan Uniqueness & `PureType2` Real-Weights
Duality -/

section Theorem1FisherAndPureType2

open Classical in
/-- Integer skew-adjacency matrix `M_T = A_T - A_T^T` (`+1` for `i → j`, `-1` for `j → i`, `0` on
diagonal). -/
noncomputable def skewMat {V : Type*} [DecidableEq V] (T : ReflRel V) : Matrix V V ℤ :=
  Matrix.of fun i j => if i = j then 0 else if T.rel i j then 1 else -1

/-- Skew-symmetry `(skewMat T)ᵀ = -skewMat T` of a tournament's skew-adjacency matrix. -/
lemma skewMat_transpose {V : Type*} [DecidableEq V] {T : ReflRel V} (hT : IsTournament T) :
    (skewMat T)ᵀ = -skewMat T := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases hrel : T.rel j i
    · have hnr : ¬ T.rel i j := (hT j i hji).mp hrel
      simp [hrel, hnr]
    · have hrev : T.rel i j := (hT i j hij).mpr hrel
      simp [hrel, hrev]

private lemma skewMat_mod2_eq {V : Type*} [DecidableEq V] (T : ReflRel V) :
    (skewMat T).map (Int.castRingHom (ZMod 2)) =
      Matrix.of (fun i j : V => if i = j then (0 : ZMod 2) else 1) := by
  ext i j
  simp only [Matrix.map_apply, skewMat, Matrix.of_apply]
  split_ifs <;> decide

private lemma jMinusI_sq_even {V : Type*} [Fintype V] [DecidableEq V]
    (heven : Even (Fintype.card V)) :
    (Matrix.of (fun i j : V => if i = j then (0 : ZMod 2) else 1)) *
      (Matrix.of (fun i j : V => if i = j then (0 : ZMod 2) else 1)) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hcard0 : (Fintype.card V : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr heven
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum : (∑ k : V, (if i = k then (0 : ZMod 2) else 1) *
        (if k = i then (0 : ZMod 2) else 1)) =
        ∑ k : V, if k = i then (0 : ZMod 2) else 1 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    rw [hsum]
    have hsplit : (∑ k : V, if k = i then (0 : ZMod 2) else 1) =
        (∑ _k : V, (1 : ZMod 2)) - (∑ k : V, if k = i then (1 : ZMod 2) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    simp only [hsplit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard0,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    decide
  · simp only [hij, ↓reduceIte]
    have hsum : (∑ k : V, (if i = k then (0 : ZMod 2) else 1) *
        (if k = j then (0 : ZMod 2) else 1)) =
        (∑ _k : V, (1 : ZMod 2)) -
        ((∑ k : V, if k = i then (1 : ZMod 2) else 0) +
         (∑ k : V, if k = j then (1 : ZMod 2) else 0)) := by
      have hterm : ∀ k : V, (if i = k then (0 : ZMod 2) else 1) *
          (if k = j then (0 : ZMod 2) else 1) =
          (1 : ZMod 2) - ((if k = i then (1 : ZMod 2) else 0) +
            (if k = j then (1 : ZMod 2) else 0)) := fun k => by
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exact (hij (hki.symm.trans hkj)).elim
        · subst hki; simp [hkj]
        · subst hkj; simp [hki, Ne.symm hki]
        · simp [hki, Ne.symm hki, hkj]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard0,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    decide

/-- **Theorem 1A(1) (`even_tournament_skewAdj_det_odd_nonzero`):**
For every finite tournament `T` of even order `n`, `(J_n - I_n)^2 = I_n` over `ZMod 2`, hence
`det(A_T - A_T^T)` is an odd nonzero integer. -/
theorem even_tournament_skewAdj_det_odd_nonzero {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (_hT : IsTournament T) (heven : Even (Fintype.card V)) :
    Odd (skewMat T).det ∧ (skewMat T).det ≠ 0 := by
  let JmI : Matrix V V (ZMod 2) := Matrix.of fun i j => if i = j then 0 else 1
  have hsq : JmI * JmI = 1 := jMinusI_sq_even heven
  have hdet_sq : JmI.det * JmI.det = 1 := by
    rw [← Matrix.det_mul, hsq, Matrix.det_one]
  have hdet_mod : ((skewMat T).det : ZMod 2) = 1 := by
    have hmap0 : ((skewMat T).det : ZMod 2) =
        ((skewMat T).map (Int.castRingHom (ZMod 2))).det :=
      (Int.castRingHom (ZMod 2)).map_det (skewMat T)
    have hmap : ((skewMat T).det : ZMod 2) = JmI.det := by
      erw [skewMat_mod2_eq T] at hmap0
      exact hmap0
    rw [hmap]
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) JmI.det with h0 | h1
    · rw [h0] at hdet_sq; norm_num at hdet_sq
    · exact h1
  have hodd : Odd (skewMat T).det := by
    rw [← Int.not_even_iff_odd]
    intro hev
    have h0 : ((skewMat T).det : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (even_iff_two_dvd.mp hev)
    rw [h0] at hdet_mod
    norm_num at hdet_mod
  have hne : (skewMat T).det ≠ 0 := fun h0 => by
    rw [h0] at hodd
    exact (by decide : ¬ Odd (0 : ℤ)) hodd
  exact ⟨hodd, hne⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.even_tournament_skewAdj_det_odd_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms even_tournament_skewAdj_det_odd_nonzero

private lemma skewMat_mulVec_real_eq_zero_of_balanced {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ}
    (hbal : ∀ v : V, ∑ j ∈ strictOut T.rel v, w j = ∑ k ∈ strictIn T.rel v, w k) :
    ((skewMat T).map (Int.castRingHom ℝ)) *ᵥ w = 0 := by
  classical
  ext v
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
  have hout : ∑ j ∈ strictOut T.rel v, w j = ∑ x : V, if x ≠ v ∧ T.rel v x then w x else 0 := by
    rw [strictOut, Finset.sum_filter]
  have hin : ∑ k ∈ strictIn T.rel v, w k = ∑ x : V, if x ≠ v ∧ T.rel x v then w x else 0 := by
    rw [strictIn, Finset.sum_filter]
  have hsub : (∑ j ∈ strictOut T.rel v, w j) - ∑ k ∈ strictIn T.rel v, w k = 0 := by
    rw [hbal v, sub_self]
  rw [hout, hin, ← Finset.sum_sub_distrib] at hsub
  rw [← hsub]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [skewMat, Matrix.of_apply]
  by_cases hxv : x = v
  · subst hxv; simp
  · have hvx : v ≠ x := Ne.symm hxv
    by_cases hrel : T.rel v x
    · have hnr : ¬ T.rel x v := (hT v x hvx).mp hrel
      simp [hvx, hxv, hrel, hnr]
    · have hrev : T.rel x v := (hT x v hxv).mpr hrel
      simp [hvx, hxv, hrel, hrev]

private lemma skewMat_map_det_ne_zero_of_even {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (heven : Even (Fintype.card V))
    (K : Type*) [Field K] [CharZero K] :
    ((skewMat T).map (Int.castRingHom K)).det ≠ 0 := by
  have hdet_ne := (even_tournament_skewAdj_det_odd_nonzero hT heven).2
  have hmap : ((skewMat T).map (Int.castRingHom K)).det = ((skewMat T).det : K) :=
    ((Int.castRingHom K).map_det (skewMat T)).symm
  rw [hmap]
  exact Int.cast_ne_zero.mpr hdet_ne

/-- **Theorem 1A(1) Corollary (`even_tournament_no_balanced_weights`):**
No nonempty even-order tournament admits a balanced strictly positive weight vector. -/
theorem even_tournament_no_balanced_weights {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} (hT : IsTournament T) (heven : Even (Fintype.card V))
    {w : V → ℝ} (hBal : IsBalancedWeighted T w) : False := by
  have hmul : ((skewMat T).map (Int.castRingHom ℝ)) *ᵥ w = 0 :=
    skewMat_mulVec_real_eq_zero_of_balanced hT hBal.2
  have hdet : ((skewMat T).map (Int.castRingHom ℝ)).det ≠ 0 :=
    skewMat_map_det_ne_zero_of_even hT heven ℝ
  have hker : ¬ ∃ u ≠ (0 : V → ℝ), ((skewMat T).map (Int.castRingHom ℝ)) *ᵥ u = 0 := by
    rw [Matrix.exists_mulVec_eq_zero_iff]
    exact hdet
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hw0 : w ≠ 0 := fun h => by
    have hv := congrFun h v₀
    simp only [Pi.zero_apply] at hv
    linarith [hBal.1 v₀]
  exact hker ⟨w, hw0, hmul⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.even_tournament_no_balanced_weights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms even_tournament_no_balanced_weights

private lemma skewMat_ker_full_support {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (hodd : Odd (Fintype.card V))
    {K : Type*} [Field K] [CharZero K]
    {u : V → K} (hu : ((skewMat T).map (Int.castRingHom K)) *ᵥ u = 0) (hne : u ≠ 0) :
    ∀ v : V, u v ≠ 0 := by
  intro v₀ huv0
  let V' := {v : V // v ≠ v₀}
  let T' : ReflRel V' := { rel a b := T.rel a.1 b.1, refl a := T.refl a.1 }
  have hT' : IsTournament T' := fun a b hab => hT a.1 b.1 (fun h => hab (Subtype.ext h))
  have heven : Even (Fintype.card V') := by
    have h := Fintype.card_subtype_compl (fun v : V => v = v₀)
    have h1 : Fintype.card {v : V // v = v₀} = 1 := Fintype.card_unique
    have h2 : Fintype.card V' = Fintype.card {v : V // ¬ v = v₀} := rfl
    rw [h1] at h
    rcases hodd with ⟨m, hm⟩
    exact ⟨m, by rw [h2, h, hm]; omega⟩
  have hdet' : ((skewMat T').map (Int.castRingHom K)).det ≠ 0 :=
    skewMat_map_det_ne_zero_of_even hT' heven K
  let u' : V' → K := fun a => u a.1
  have hu' : ((skewMat T').map (Int.castRingHom K)) *ᵥ u' = 0 := by
    ext a
    have ha := congrFun hu a.1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Pi.zero_apply] at ha ⊢
    calc ∑ x : V', (skewMat T' a x : K) * u' x
        = ∑ x ∈ Finset.univ.erase v₀, (skewMat T a.1 x : K) * u x := by
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
          · intro x₁ _ x₂ _ hEq; exact Subtype.ext hEq
          · intro x hx; exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
          · intro x _
            simp only [skewMat, Matrix.of_apply, T', u']
            by_cases hax : x = a
            · subst hax; simp
            · have hax1 : a.1 ≠ x.1 := fun h => hax (Subtype.ext h.symm)
              simp [hax1, Ne.symm hax]
      _ = ∑ x : V, (skewMat T a.1 x : K) * u x := by
          rw [← Finset.add_sum_erase Finset.univ (fun x => (skewMat T a.1 x : K) * u x)
            (Finset.mem_univ v₀), huv0, mul_zero, zero_add]
      _ = 0 := ha
  have hu'_zero : u' = 0 := by
    by_contra hu'ne
    have hker : ∃ w ≠ (0 : V' → K), ((skewMat T').map (Int.castRingHom K)) *ᵥ w = 0 :=
      ⟨u', hu'ne, hu'⟩
    rw [Matrix.exists_mulVec_eq_zero_iff] at hker
    exact hdet' hker
  apply hne
  ext x
  by_cases hx : x = v₀
  · subst hx; exact huv0
  · exact congrFun hu'_zero ⟨x, hx⟩

private lemma skewMat_ker_collinear {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (hodd : Odd (Fintype.card V))
    {K : Type*} [Field K] [CharZero K]
    {u w : V → K} (hu : ((skewMat T).map (Int.castRingHom K)) *ᵥ u = 0)
    (hw : ((skewMat T).map (Int.castRingHom K)) *ᵥ w = 0) (hw_ne : w ≠ 0) :
    ∃ c : K, u = c • w := by
  have hpos : 0 < Fintype.card V := by rcases hodd with ⟨m, hm⟩; omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
  have hwv₀ : w v₀ ≠ 0 := skewMat_ker_full_support hT hodd hw hw_ne v₀
  let c : K := u v₀ / w v₀
  refine ⟨c, ?_⟩
  let z : V → K := u - c • w
  have hz : ((skewMat T).map (Int.castRingHom K)) *ᵥ z = 0 := by
    change ((skewMat T).map (Int.castRingHom K)).mulVecLin (u - c • w) = 0
    rw [map_sub, map_smul]
    change (((skewMat T).map (Int.castRingHom K)) *ᵥ u) -
      c • (((skewMat T).map (Int.castRingHom K)) *ᵥ w) = 0
    rw [hu, hw, smul_zero, sub_zero]
  have hzv₀ : z v₀ = 0 := by
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [div_mul_cancel₀ _ hwv₀, sub_self]
  by_contra hne
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
  exact skewMat_ker_full_support hT hodd hz hz_ne v₀ hzv₀

/-- **Theorem 1A(2) (`odd_tournament_skewAdj_ker_rank_one_all_odd`):**
For every odd-order tournament `T`, `dim ker(A_T - A_T^T) = 1` over `ℚ` and `ℝ`, every nonzero
kernel vector has full support, and there exists an all-odd primitive integer nullvector
`w : V → ℤ`. -/
theorem odd_tournament_skewAdj_ker_rank_one_all_odd {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (hodd : Odd (Fintype.card V)) :
    Module.finrank ℚ (LinearMap.ker ((skewMat T).map (Int.castRingHom ℚ)).mulVecLin) = 1 ∧
    Module.finrank ℝ (LinearMap.ker ((skewMat T).map (Int.castRingHom ℝ)).mulVecLin) = 1 ∧
    ∃ w : V → ℤ,
      (skewMat T) *ᵥ w = 0 ∧
      Finset.univ.gcd (fun v => (w v).natAbs) = 1 ∧
      ∀ v : V, Odd (w v) := by
  have hdet_zero : (skewMat T).det = 0 := by
    have htr : (skewMat T).det = (-1 : ℤ) ^ Fintype.card V * (skewMat T).det := by
      calc (skewMat T).det = (skewMat T)ᵀ.det := (Matrix.det_transpose (skewMat T)).symm
        _ = (-skewMat T).det := by rw [skewMat_transpose hT]
        _ = (-1 : ℤ) ^ Fintype.card V * (skewMat T).det := Matrix.det_neg (skewMat T)
    have hneg1 : (-1 : ℤ) ^ Fintype.card V = -1 := Odd.neg_one_pow hodd
    rw [hneg1] at htr
    omega
  obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  let g : ℕ := Finset.univ.gcd (fun v => (w₀ v).natAbs)
  have hg_pos : 0 < g := by
    have hex : ∃ v : V, w₀ v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw₀_ne (funext hall)
    obtain ⟨v, hv⟩ := hex
    have hdvd : g ∣ (w₀ v).natAbs := Finset.gcd_dvd (Finset.mem_univ v)
    have hnat_pos : 0 < (w₀ v).natAbs := Int.natAbs_pos.mpr hv
    exact Nat.pos_of_dvd_of_pos hdvd hnat_pos
  let w : V → ℤ := fun v => w₀ v / (g : ℤ)
  have hw_ker : (skewMat T) *ᵥ w = 0 := by
    have hg_nz : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
    have hmul : (g : ℤ) • w = w₀ := by
      ext v
      have hdvd : (g : ℤ) ∣ w₀ v := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ v))
      simp only [Pi.smul_apply, smul_eq_mul, w]
      exact Int.mul_ediv_cancel' hdvd
    ext i
    have hi := congrFun hw₀_ker i
    rw [← hmul] at hi
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hg_nz
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hw₀_ne
    ext v
    have hdvd : (g : ℤ) ∣ w₀ v := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ v))
    have hv0 : w v = 0 := congrFun h0 v
    dsimp only [w] at hv0
    calc w₀ v = (g : ℤ) * (w₀ v / (g : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
      _ = (g : ℤ) * 0 := by rw [hv0]
      _ = 0 := mul_zero _
  have hw_prim : Finset.univ.gcd (fun v => (w v).natAbs) = 1 := by
    let d := Finset.univ.gcd (fun v => (w v).natAbs)
    have hdg : g * d ∣ g := by
      have hgcd : g * d = Finset.univ.gcd (fun v => g * (w v).natAbs) := by
        rw [Finset.gcd_mul_left]; simp [d]
      have heq : (fun v : V => g * (w v).natAbs) = (fun v : V => (w₀ v).natAbs) := by
        ext v
        have hdvd : (g : ℤ) ∣ w₀ v := Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ v))
        calc g * (w v).natAbs = (g : ℤ).natAbs * (w v).natAbs := by simp
          _ = ((g : ℤ) * w v).natAbs := (Int.natAbs_mul _ _).symm
          _ = (w₀ v).natAbs := by dsimp only [w]; rw [Int.mul_ediv_cancel' hdvd]
      rw [hgcd, heq]
    have hd1 : d ≤ 1 := by
      rcases hdg with ⟨k, hk⟩
      by_contra hgt
      have hd2 : 2 ≤ d := by omega
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk; omega
        · omega
      have hle : g * 2 * 1 ≤ g * d * k :=
        Nat.mul_le_mul (Nat.mul_le_mul_left g hd2) hk1
      omega
    have hd_pos : 0 < d := by
      have hex : ∃ v : V, w v ≠ 0 := by
        by_contra hall; push Not at hall; exact hw_ne (funext hall)
      obtain ⟨v, hv⟩ := hex
      exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ v)) (Int.natAbs_pos.mpr hv)
    omega
  have hw_odd : ∀ v : V, Odd (w v) := by
    let w2 : V → ZMod 2 := fun v => (w v : ZMod 2)
    have hw2_ker : ∀ i : V, ∑ j : V, (if i = j then (0 : ZMod 2) else 1) * w2 j = 0 := by
      intro i
      have hi := congrArg (Int.castRingHom (ZMod 2)) (congrFun hw_ker i)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul] at hi
      calc ∑ j : V, (if i = j then (0 : ZMod 2) else 1) * w2 j
          = ∑ j : V, (Int.castRingHom (ZMod 2)) (skewMat T i j) *
              (Int.castRingHom (ZMod 2)) (w j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hmod := congrFun (congrFun (skewMat_mod2_eq T) i) j
            simp only [Matrix.map_apply, Matrix.of_apply] at hmod
            rw [← hmod]
            rfl
        _ = 0 := hi
    have hw2_const : ∀ i : V, w2 i = ∑ j : V, w2 j := by
      intro i
      have hsum : (∑ j : V, (if i = j then (0 : ZMod 2) else 1) * w2 j) =
          (∑ j : V, w2 j) - w2 i := by
        have hterm : ∀ j : V, (if i = j then (0 : ZMod 2) else 1) * w2 j =
            w2 j - if j = i then w2 j else 0 := fun j => by
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji, Ne.symm hji]
        simp_rw [hterm, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hker_i := hw2_ker i
      rw [hsum] at hker_i
      exact (sub_eq_zero.mp hker_i).symm
    have hs_one : ∑ j : V, w2 j = 1 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (∑ j : V, w2 j) with h0 | h1
      · exfalso
        have hdvd2 : ∀ v : V, 2 ∣ (w v).natAbs := fun v => by
          have hv0 : w2 v = 0 := by rw [hw2_const v, h0]
          have h2dvd : (2 : ℤ) ∣ w v := (ZMod.intCast_zmod_eq_zero_iff_dvd (w v) 2).mp hv0
          exact Int.natCast_dvd.mp (by simpa using h2dvd)
        have h2d : 2 ∣ Finset.univ.gcd (fun v => (w v).natAbs) :=
          Finset.dvd_gcd fun v _ => hdvd2 v
        rw [hw_prim] at h2d
        omega
      · exact h1
    intro v
    have hv1 : w2 v = 1 := by rw [hw2_const v, hs_one]
    rw [← Int.not_even_iff_odd]
    intro hev
    have hv0 : w2 v = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (w v) 2).mpr
      (even_iff_two_dvd.mp hev)
    rw [hv0] at hv1
    norm_num at hv1
  have hfinrank : ∀ (K : Type) [Field K] [CharZero K],
      Module.finrank K (LinearMap.ker ((skewMat T).map (Int.castRingHom K)).mulVecLin) = 1 := by
    intro K _ _
    let wK : V → K := fun v => (w v : K)
    have hwK_ker : ((skewMat T).map (Int.castRingHom K)) *ᵥ wK = 0 := by
      ext i
      have hi := congrArg (Int.castRingHom K) (congrFun hw_ker i)
      simpa [wK, Matrix.mulVec, dotProduct] using hi
    have hwK_ne : wK ≠ 0 := by
      intro h0
      apply hw_ne
      ext v
      have hv := congrFun h0 v
      simp only [Pi.zero_apply, wK, Int.cast_eq_zero] at hv
      exact hv
    have hspan : LinearMap.ker ((skewMat T).map (Int.castRingHom K)).mulVecLin =
        Submodule.span K ({wK} : Set (V → K)) := by
      ext u
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hu
        obtain ⟨c, rfl⟩ := skewMat_ker_collinear hT hodd hu hwK_ker hwK_ne
        exact ⟨c, rfl⟩
      · rintro ⟨c, rfl⟩
        change ((skewMat T).map (Int.castRingHom K)).mulVecLin (c • wK) = 0
        rw [map_smul]
        change c • (((skewMat T).map (Int.castRingHom K)) *ᵥ wK) = 0
        rw [hwK_ker, smul_zero]
    rw [hspan]
    exact finrank_span_singleton hwK_ne
  exact ⟨hfinrank ℚ, hfinrank ℝ, w, hw_ker, hw_prim, hw_odd⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.odd_tournament_skewAdj_ker_rank_one_all_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms odd_tournament_skewAdj_ker_rank_one_all_odd

open Classical in
/-- Sink-optimal Fisher–Ryan equilibrium `q_sink(T)`: `q ≥ 0`, `∑ q = 1`, and
`(A_T - A_T^T) q ≥ 0`. -/
def IsFisherSinkEq {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) (q : V → ℝ) : Prop :=
  (∀ v, 0 ≤ q v) ∧ (∑ v, q v = 1) ∧
  ∀ v, ∑ k ∈ strictIn T.rel v, q k ≤ ∑ b ∈ strictOut T.rel v, q b

open Classical in
private lemma fisherSinkEq_dot_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {q₁ q₂ : V → ℝ}
    (_h1 : IsFisherSinkEq T q₁) (h2 : IsFisherSinkEq T q₂) :
    ∀ v : V, 0 ≤ (((skewMat T).map (Int.castRingHom ℝ)) *ᵥ q₂) v := by
  intro v
  have h1' := h2.2.2 v
  have hdiff : (∑ b ∈ strictOut T.rel v, q₂ b) - ∑ k ∈ strictIn T.rel v, q₂ k =
      (((skewMat T).map (Int.castRingHom ℝ)) *ᵥ q₂) v := by
    rw [strictOut, strictIn, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [skewMat, Matrix.of_apply]
    by_cases hxv : x = v
    · subst hxv; simp
    · have hvx : v ≠ x := Ne.symm hxv
      by_cases hrel : T.rel v x
      · have hnr : ¬ T.rel x v := (hT v x hvx).mp hrel
        simp [hvx, hxv, hrel, hnr]
      · have hrev : T.rel x v := (hT x v hxv).mpr hrel
        simp [hvx, hxv, hrel, hrev]
  linarith

/-- **Theorem 1A(3) (`fisherSinkEq_unique`):**
Every finite tournament `T` admits at most one Fisher–Ryan sink equilibrium `q_sink(T)` satisfying
`(A_T - A_T^T) q ≥ 0`. -/
theorem fisherSinkEq_unique {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {q₁ q₂ : V → ℝ}
    (h1 : IsFisherSinkEq T q₁) (h2 : IsFisherSinkEq T q₂) :
    q₁ = q₂ := by
  classical
  let M : Matrix V V ℝ := (skewMat T).map (Int.castRingHom ℝ)
  have hM_skew : Mᵀ = -M := by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, Int.coe_castRingHom]
    have h := congrFun (congrFun (skewMat_transpose hT) i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact_mod_cast h
  have hskew_pair : ∀ a b : V → ℝ, a ⬝ᵥ (M *ᵥ b) = -(b ⬝ᵥ (M *ᵥ a)) := by
    intro a b
    simp only [dotProduct, Matrix.mulVec]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij := congrFun (congrFun hM_skew i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    rw [hij]
    ring
  have h1_nonneg : ∀ v, 0 ≤ (M *ᵥ q₁) v := fisherSinkEq_dot_nonneg hT h2 h1
  have h2_nonneg : ∀ v, 0 ≤ (M *ᵥ q₂) v := fisherSinkEq_dot_nonneg hT h1 h2
  have hdot12_nn : 0 ≤ q₁ ⬝ᵥ (M *ᵥ q₂) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (h1.1 v) (h2_nonneg v)
  have hdot21_nn : 0 ≤ q₂ ⬝ᵥ (M *ᵥ q₁) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (h2.1 v) (h1_nonneg v)
  have hskew_dot : q₁ ⬝ᵥ (M *ᵥ q₂) = -(q₂ ⬝ᵥ (M *ᵥ q₁)) := hskew_pair q₁ q₂
  have hdot12_0 : q₁ ⬝ᵥ (M *ᵥ q₂) = 0 := by linarith
  have hdot21_0 : q₂ ⬝ᵥ (M *ᵥ q₁) = 0 := by linarith
  have hdot11_0 : q₁ ⬝ᵥ (M *ᵥ q₁) = 0 := by
    have hskew11 : q₁ ⬝ᵥ (M *ᵥ q₁) = -(q₁ ⬝ᵥ (M *ᵥ q₁)) := hskew_pair q₁ q₁
    linarith
  have hdot22_0 : q₂ ⬝ᵥ (M *ᵥ q₂) = 0 := by
    have hskew22 : q₂ ⬝ᵥ (M *ᵥ q₂) = -(q₂ ⬝ᵥ (M *ᵥ q₂)) := hskew_pair q₂ q₂
    linarith
  let S := {v : V // 0 < q₁ v ∨ 0 < q₂ v}
  let TS : ReflRel S := { rel a b := T.rel a.1 b.1, refl a := T.refl a.1 }
  have hTS : IsTournament TS := fun a b hab => hT a.1 b.1 (fun h => hab (Subtype.ext h))
  let q₁S : S → ℝ := fun a => q₁ a.1
  let q₂S : S → ℝ := fun a => q₂ a.1
  have hq_zero_off : ∀ v : V, ¬ (0 < q₁ v ∨ 0 < q₂ v) → q₁ v = 0 ∧ q₂ v = 0 := by
    intro v hv
    push Not at hv
    exact ⟨le_antisymm hv.1 (h1.1 v), le_antisymm hv.2 (h2.1 v)⟩
  have hMS_ker : ∀ q : V → ℝ, (∀ v, ¬ (0 < q₁ v ∨ 0 < q₂ v) → q v = 0) →
      (∀ v, 0 ≤ (M *ᵥ q) v) → (q₁ ⬝ᵥ (M *ᵥ q) = 0) → (q₂ ⬝ᵥ (M *ᵥ q) = 0) →
      ((skewMat TS).map (Int.castRingHom ℝ)) *ᵥ (fun a : S => q a.1) = 0 := by
    intro q hq_off hMq_nn hq1 hq2
    have hq1_zero : ∀ v, 0 < q₁ v → (M *ᵥ q) v = 0 := fun v hv => by
      have hsum0 : ∑ u : V, q₁ u * (M *ᵥ q) u = 0 := hq1
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => mul_nonneg (h1.1 u) (hMq_nn u))).mp hsum0 v (Finset.mem_univ v)
      exact (mul_eq_zero.mp hterm0).resolve_left hv.ne'
    have hq2_zero : ∀ v, 0 < q₂ v → (M *ᵥ q) v = 0 := fun v hv => by
      have hsum0 : ∑ u : V, q₂ u * (M *ᵥ q) u = 0 := hq2
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => mul_nonneg (h2.1 u) (hMq_nn u))).mp hsum0 v (Finset.mem_univ v)
      exact (mul_eq_zero.mp hterm0).resolve_left hv.ne'
    ext a
    have ha0 : (M *ᵥ q) a.1 = 0 := by
      rcases a.2 with h1v | h2v
      · exact hq1_zero a.1 h1v
      · exact hq2_zero a.1 h2v
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Pi.zero_apply] at ha0 ⊢
    calc ∑ x : S, (skewMat TS a x : ℝ) * q x.1
        = ∑ x ∈ Finset.univ.filter (fun v : V => 0 < q₁ v ∨ 0 < q₂ v),
            (skewMat T a.1 x : ℝ) * q x := by
          refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
          · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
          · intro b₁ _ b₂ _ hEq; exact Subtype.ext hEq
          · intro x hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
          · intro b _
            simp only [skewMat, Matrix.of_apply, TS]
            by_cases hab : a = b
            · subst hab; simp
            · have hab1 : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
              simp [hab1, hab]
      _ = ∑ x : V, (skewMat T a.1 x : ℝ) * q x := by
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          have hx' : ¬ (0 < q₁ x ∨ 0 < q₂ x) :=
            fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rw [hq_off x hx', mul_zero]
      _ = 0 := ha0
  have hq1S_ker : ((skewMat TS).map (Int.castRingHom ℝ)) *ᵥ q₁S = 0 :=
    hMS_ker q₁ (fun v hv => (hq_zero_off v hv).1) h1_nonneg hdot11_0 hdot21_0
  have hq2S_ker : ((skewMat TS).map (Int.castRingHom ℝ)) *ᵥ q₂S = 0 :=
    hMS_ker q₂ (fun v hv => (hq_zero_off v hv).2) h2_nonneg hdot12_0 hdot22_0
  have hsum_eq : ∀ q : V → ℝ, (∀ v, ¬ (0 < q₁ v ∨ 0 < q₂ v) → q v = 0) →
      ∑ a : S, q a.1 = ∑ v : V, q v := by
    intro q hq_off
    have hfilt : ∑ v : V, q v =
        ∑ v ∈ Finset.univ.filter (fun v : V => 0 < q₁ v ∨ 0 < q₂ v), q v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
      exact hq_off v fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hfilt]
    refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
    · intro a₁ _ a₂ _ hEq; exact Subtype.ext hEq
    · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hq1S_ne : q₁S ≠ 0 := by
    intro h0
    have hs0 : ∑ a : S, q₁S a = 0 := Finset.sum_eq_zero fun a _ => congrFun h0 a
    have hs1 : ∑ a : S, q₁S a = 1 := by
      rw [hsum_eq q₁ (fun v hv => (hq_zero_off v hv).1), h1.2.1]
    linarith
  have hS_odd : Odd (Fintype.card S) := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have hdet : ((skewMat TS).map (Int.castRingHom ℝ)).det ≠ 0 :=
      skewMat_map_det_ne_zero_of_even hTS hev ℝ
    have hker : ∃ w ≠ (0 : S → ℝ), ((skewMat TS).map (Int.castRingHom ℝ)) *ᵥ w = 0 :=
      ⟨q₁S, hq1S_ne, hq1S_ker⟩
    rw [Matrix.exists_mulVec_eq_zero_iff] at hker
    exact hdet hker
  obtain ⟨c, hc⟩ := skewMat_ker_collinear hTS hS_odd hq2S_ker hq1S_ker hq1S_ne
  have hc1 : c = 1 := by
    have hs1 : ∑ a : S, q₁S a = 1 := by
      rw [hsum_eq q₁ (fun v hv => (hq_zero_off v hv).1), h1.2.1]
    have hs2 : ∑ a : S, q₂S a = 1 := by
      rw [hsum_eq q₂ (fun v hv => (hq_zero_off v hv).2), h2.2.1]
    have hsm : ∑ a : S, q₂S a = c * ∑ a : S, q₁S a := by
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by simp
    rw [hs1, hs2, mul_one] at hsm
    exact hsm.symm
  rw [hc1, one_smul] at hc
  ext v
  by_cases hv : 0 < q₁ v ∨ 0 < q₂ v
  · exact (congrFun hc ⟨v, hv⟩).symm
  · rw [(hq_zero_off v hv).1, (hq_zero_off v hv).2]

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.fisherSinkEq_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fisherSinkEq_unique

open Classical in
/-- Weight-independent `PureType2(T, p)` certificate: `p ∈ Δ(V)` and every vertex `b` admits a
`p`-bounded flow `g_b` from `N^+(b)` to `N^-(b)` along `i →_T a`. -/
def PureType2Cert {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) (p : V → ℝ) : Prop :=
  (∀ v, 0 ≤ p v) ∧ (∑ v, p v = 1) ∧
  ∀ b : V, ∃ g : V → V → ℝ,
    (∀ i a, 0 ≤ g i a) ∧
    (∀ i a, 0 < g i a → i ∈ strictOut T.rel b ∧ a ∈ strictIn T.rel b ∧ T.rel i a) ∧
    (∀ i ∈ strictOut T.rel b, ∑ a ∈ strictIn T.rel b, g i a ≤ p i) ∧
    (∀ a ∈ strictIn T.rel b, p a ≤ ∑ i ∈ strictOut T.rel b, g i a)

/-- Every `PureType2Cert T p` forces `IsFisherSinkEq T p` (`p = q_sink(T)`). -/
theorem pureType2_forces_fisherSinkEq {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (_hT : IsTournament T) {p : V → ℝ} (hPT2 : PureType2Cert T p) :
    IsFisherSinkEq T p := by
  classical
  rcases hPT2 with ⟨hp0, hp1, hb⟩
  refine ⟨hp0, hp1, fun b => ?_⟩
  obtain ⟨g, _, _, hsup, hdem⟩ := hb b
  calc ∑ a ∈ strictIn T.rel b, p a
      ≤ ∑ a ∈ strictIn T.rel b, ∑ i ∈ strictOut T.rel b, g i a :=
        Finset.sum_le_sum fun a ha => hdem a ha
    _ = ∑ i ∈ strictOut T.rel b, ∑ a ∈ strictIn T.rel b, g i a := Finset.sum_comm
    _ ≤ ∑ i ∈ strictOut T.rel b, p i := Finset.sum_le_sum fun i hi => hsup i hi

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.pureType2_forces_fisherSinkEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pureType2_forces_fisherSinkEq

/-- **Theorem 1B (`pureType2_iff_forall_realWeights_hallFlowCert`):**
Exact weight-independent duality for any tournament `T` and fixed `p ∈ Δ(V)`:
`(∀ w ≥ 0, Nonempty (HallFlowCert T w p)) ↔ PureType2Cert T p ↔`
`(IsFisherSinkEq T p ∧ ∀ b, WinsT1Only T.transpose p b)`. -/
theorem pureType2_iff_forall_realWeights_hallFlowCert {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {p : V → ℝ} (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) :
    ((∀ w : V → ℝ, (∀ v, 0 ≤ w v) → Nonempty (HallFlowCert T w p)) ↔ PureType2Cert T p) ∧
    (PureType2Cert T p ↔ (IsFisherSinkEq T p ∧ ∀ b : V, WinsT1Only T.transpose p b)) := by
  classical
  have h12 : (∀ w : V → ℝ, (∀ v, 0 ≤ w v) → Nonempty (HallFlowCert T w p)) →
      PureType2Cert T p := by
    intro hAll
    refine ⟨hp0, hp1, fun b => ?_⟩
    let w_b : V → ℝ := fun x => if x = b then 1 else 0
    have hw_b : ∀ v, 0 ≤ w_b v := fun v => by dsimp only [w_b]; split_ifs <;> norm_num
    obtain ⟨cert⟩ := hAll w_b hw_b
    let g : V → V → ℝ := fun i a =>
      if i ∈ strictOut T.rel b ∧ a ∈ strictIn T.rel b ∧ T.rel i a then cert.f (i, b) (a, b) else 0
    refine ⟨g, fun i a => by dsimp only [g]; split_ifs <;> [exact cert.f_nonneg _ _; exact le_rfl],
      fun i a hpos => by
        dsimp only [g] at hpos
        split_ifs at hpos with hcond
        · exact hcond
        · linarith,
      fun i hi => ?_, fun a ha => ?_⟩
    · have hi' := (Finset.mem_filter.mp hi).2
      have hnbi : ¬ T.rel i b := (hT b i hi'.1.symm).mp hi'.2
      calc ∑ a ∈ strictIn T.rel b, g i a
          ≤ ∑ a ∈ strictIn T.rel b,
              if (a, b) ∈ univGamma T.rel i b then cert.f (i, b) (a, b) else 0 := by
            refine Finset.sum_le_sum fun a ha => ?_
            dsimp only [g]
            by_cases hcond : i ∈ strictOut T.rel b ∧ a ∈ strictIn T.rel b ∧ T.rel i a
            · have ha' := (Finset.mem_filter.mp ha).2
              have hmem : (a, b) ∈ univGamma T.rel i b := by
                simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                  true_and]
                exact ⟨ha'.1, (hT a b ha'.1).mp ha'.2, Or.inl ⟨hcond.2.2, trivial⟩⟩
              rw [ite_eq_left hcond, ite_eq_left hmem]
            · rw [ite_eq_right hcond]
              split_ifs <;> [exact cert.f_nonneg _ _; exact le_rfl]
        _ = ∑ e ∈ (strictIn T.rel b).image (fun a => (a, b)) ∩ univGamma T.rel i b,
              cert.f (i, b) e := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun a _ => (a, b)) ?_ ?_ ?_ ?_
            · intro a ha
              have ha' := Finset.mem_filter.mp ha
              exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ ha'.1, ha'.2⟩
            · intro a₁ _ a₂ _ hEq; exact (Prod.mk.inj hEq).1
            · intro e he
              rcases Finset.mem_inter.mp he with ⟨himg, hgam⟩
              rcases Finset.mem_image.mp himg with ⟨a, ha, rfl⟩
              exact ⟨a, Finset.mem_filter.mpr ⟨ha, hgam⟩, rfl⟩
            · intro _ _; rfl
        _ ≤ ∑ e ∈ univGamma T.rel i b, cert.f (i, b) e :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun e _ _ => cert.f_nonneg (i, b) e
        _ ≤ p i * w_b b := cert.supply_le i b hnbi
        _ = p i := by simp [w_b]
    · have ha' := (Finset.mem_filter.mp ha).2
      have hnba : ¬ T.rel b a := (hT a b ha'.1).mp ha'.2
      have hdem := cert.demand_ge a b ha'.1 hnba
      simp only [w_b, ↓reduceIte, mul_one] at hdem
      refine le_trans hdem ?_
      have hle : ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2),
            cert.f ik (a, b) ≤
          ∑ ik ∈ (nonArcs T.rel).filter (fun ik =>
            ik.2 = b ∧ ik.1 ∈ strictOut T.rel b ∧ T.rel ik.1 a),
            cert.f ik (a, b) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun ik hik => ?_
        have hnik : ¬ T.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
        by_cases hmem : (a, b) ∈ univGamma T.rel ik.1 ik.2
        · rw [ite_eq_left hmem]
          by_cases hkb : ik.2 = b
          · have hmem' := (Finset.mem_filter.mp hmem).2
            rcases hmem'.2.2 with ⟨hi1a, _⟩ | ⟨rfl, hbk⟩
            · have hib : ik.1 ≠ b := fun h => hnik (h ▸ hkb ▸ T.refl b)
              have hTbi : T.rel b ik.1 := by
                have hnib : ¬ T.rel ik.1 b := hkb ▸ hnik
                exact (hT b ik.1 hib.symm).mpr hnib
              have hcond : ik.2 = b ∧ ik.1 ∈ strictOut T.rel b ∧ T.rel ik.1 a :=
                ⟨hkb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib, hTbi⟩, hi1a⟩
              rw [ite_eq_left hcond]
            · exact False.elim (hnik (hkb ▸ ha'.2))
          · have hsup := cert.supply_le ik.1 ik.2 hnik
            simp only [w_b, hkb, ↓reduceIte, mul_zero] at hsup
            have hle_f := Finset.single_le_sum (f := fun e => cert.f ik e)
              (fun e _ => cert.f_nonneg ik e) hmem
            have h0 : cert.f ik (a, b) = 0 := le_antisymm (le_trans hle_f hsup) (cert.f_nonneg _ _)
            rw [h0]
            split_ifs <;> exact le_rfl
        · rw [ite_eq_right hmem]
          split_ifs <;> first | exact cert.f_nonneg _ _ | exact le_rfl
      refine le_trans hle ?_
      calc ∑ ik ∈ (nonArcs T.rel).filter (fun ik =>
            ik.2 = b ∧ ik.1 ∈ strictOut T.rel b ∧ T.rel ik.1 a), cert.f ik (a, b)
          = ∑ i ∈ (strictOut T.rel b).filter (fun i => T.rel i a), cert.f (i, b) (a, b) := by
            refine Finset.sum_bij (fun ik _ => ik.1) ?_ ?_ ?_ ?_
            · intro ik hik
              have h := (Finset.mem_filter.mp hik).2
              exact Finset.mem_filter.mpr ⟨h.2.1, h.2.2⟩
            · intro ik₁ hik₁ ik₂ hik₂ hEq
              have h1 := (Finset.mem_filter.mp hik₁).2.1
              have h2 := (Finset.mem_filter.mp hik₂).2.1
              exact Prod.ext hEq (h1.trans h2.symm)
            · intro i hi
              have hi' := Finset.mem_filter.mp hi
              have hiOut := (Finset.mem_filter.mp hi'.1).2
              have hnib : ¬ T.rel i b := (hT b i hiOut.1.symm).mp hiOut.2
              refine ⟨(i, b), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hnib⟩, rfl, hi'.1, hi'.2⟩, rfl⟩
            · intro ik hik
              have h1 := (Finset.mem_filter.mp hik).2.1
              rcases ik with ⟨i1, i2⟩
              simp only at h1 ⊢
              rw [h1]
        _ = ∑ i ∈ (strictOut T.rel b).filter (fun i => T.rel i a), g i a := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' := Finset.mem_filter.mp hi
            simp [g, hi'.1, ha, hi'.2]
        _ ≤ ∑ i ∈ strictOut T.rel b, g i a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => by
              dsimp only [g]; split_ifs <;> first | exact cert.f_nonneg _ _ | exact le_rfl
  have h21 : PureType2Cert T p → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → Nonempty (HallFlowCert T w p) := by
    rintro ⟨_, _, hb⟩ w hw
    choose g hg_nn hg_supp hg_sup hg_dem using hb
    refine ⟨{
      f := fun ik e => if e.2 = ik.2 ∧ ik.1 ∈ strictOut T.rel ik.2 ∧
          e.1 ∈ strictIn T.rel ik.2 ∧ T.rel ik.1 e.1 then w ik.2 * g ik.2 ik.1 e.1 else 0
      f_nonneg := fun ik e => by
        split_ifs
        · exact mul_nonneg (hw ik.2) (hg_nn ik.2 ik.1 e.1)
        · exact le_rfl
      supply_le := fun i k hnik => ?_
      demand_ge := fun a b hab hnba => ?_ }⟩
    · by_cases hi : i ∈ strictOut T.rel k
      · calc ∑ e ∈ univGamma T.rel i k,
              (if e.2 = k ∧ i ∈ strictOut T.rel k ∧ e.1 ∈ strictIn T.rel k ∧ T.rel i e.1 then
                w k * g k i e.1 else 0)
            ≤ ∑ a ∈ strictIn T.rel k, w k * g k i a := by
              have hsub : (univGamma T.rel i k).filter (fun e =>
                  e.2 = k ∧ i ∈ strictOut T.rel k ∧ e.1 ∈ strictIn T.rel k ∧ T.rel i e.1) ⊆
                  (strictIn T.rel k).image (fun a => (a, k)) := by
                intro e he
                have he' := (Finset.mem_filter.mp he).2
                exact Finset.mem_image.mpr ⟨e.1, he'.2.2.1, Prod.ext rfl he'.1.symm⟩
              calc ∑ e ∈ univGamma T.rel i k,
                    (if e.2 = k ∧ i ∈ strictOut T.rel k ∧ e.1 ∈ strictIn T.rel k ∧ T.rel i e.1
                      then w k * g k i e.1 else 0)
                  = ∑ e ∈ (univGamma T.rel i k).filter (fun e =>
                      e.2 = k ∧ i ∈ strictOut T.rel k ∧ e.1 ∈ strictIn T.rel k ∧ T.rel i e.1),
                      w k * g k i e.1 := by rw [Finset.sum_filter]
                _ ≤ ∑ e ∈ (strictIn T.rel k).image (fun a => (a, k)), w k * g k i e.1 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
                      mul_nonneg (hw k) (hg_nn k i e.1)
                _ = ∑ a ∈ strictIn T.rel k, w k * g k i a :=
                    Finset.sum_image fun a₁ _ a₂ _ hEq => (Prod.mk.inj hEq).1
          _ = w k * ∑ a ∈ strictIn T.rel k, g k i a := (Finset.mul_sum _ _ _).symm
          _ ≤ w k * p i := mul_le_mul_of_nonneg_left (hg_sup k i hi) (hw k)
          _ = p i * w k := mul_comm _ _
      · have hzero : ∑ e ∈ univGamma T.rel i k,
            (if e.2 = k ∧ i ∈ strictOut T.rel k ∧ e.1 ∈ strictIn T.rel k ∧ T.rel i e.1 then
              w k * g k i e.1 else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by simp [hi]
        rw [hzero]
        exact mul_nonneg (hp0 i) (hw k)
    · by_cases ha : a ∈ strictIn T.rel b
      · have hdem_a := hg_dem b a ha
        have hsum_eq :
            w b * ∑ i ∈ strictOut T.rel b, g b i a ≤
              ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2),
                (if b = ik.2 ∧ ik.1 ∈ strictOut T.rel ik.2 ∧
                  a ∈ strictIn T.rel ik.2 ∧ T.rel ik.1 a then w ik.2 * g ik.2 ik.1 a else 0) := by
          rw [Finset.mul_sum]
          calc ∑ i ∈ strictOut T.rel b, w b * g b i a
              = ∑ i ∈ (strictOut T.rel b).filter (fun i => T.rel i a), w b * g b i a := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
                have h0 : g b i a = 0 := by
                  by_contra hne
                  have hpos : 0 < g b i a := lt_of_le_of_ne (hg_nn b i a) (Ne.symm hne)
                  exact hnot (Finset.mem_filter.mpr ⟨hi, (hg_supp b i a hpos).2.2⟩)
                simp [h0]
            _ = ∑ ik ∈ (nonArcs T.rel).filter (fun ik =>
                  ik.2 = b ∧ ik.1 ∈ strictOut T.rel b ∧ T.rel ik.1 a),
                  w b * g b ik.1 a := by
                symm
                refine Finset.sum_bij (fun ik _ => ik.1) ?_ ?_ ?_ ?_
                · intro ik hik
                  have h := (Finset.mem_filter.mp hik).2
                  exact Finset.mem_filter.mpr ⟨h.2.1, h.2.2⟩
                · intro ik₁ hik₁ ik₂ hik₂ hEq
                  have h1 := (Finset.mem_filter.mp hik₁).2.1
                  have h2 := (Finset.mem_filter.mp hik₂).2.1
                  exact Prod.ext hEq (h1.trans h2.symm)
                · intro i hi
                  have hi' := Finset.mem_filter.mp hi
                  have hiOut := (Finset.mem_filter.mp hi'.1).2
                  have hnib : ¬ T.rel i b := (hT b i hiOut.1.symm).mp hiOut.2
                  refine ⟨(i, b), Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hnib⟩, rfl, hi'.1, hi'.2⟩, rfl⟩
                · intro _ _; rfl
            _ ≤ ∑ ik ∈ (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2),
                  (if b = ik.2 ∧ ik.1 ∈ strictOut T.rel ik.2 ∧
                    a ∈ strictIn T.rel ik.2 ∧ T.rel ik.1 a then
                      w ik.2 * g ik.2 ik.1 a else 0) := by
                rw [Finset.sum_filter, Finset.sum_filter]
                refine Finset.sum_le_sum fun ik _ => ?_
                by_cases hcond : ik.2 = b ∧ ik.1 ∈ strictOut T.rel b ∧ T.rel ik.1 a
                · have hcond2 : b = ik.2 ∧ ik.1 ∈ strictOut T.rel ik.2 ∧
                      a ∈ strictIn T.rel ik.2 ∧ T.rel ik.1 a := by
                    rcases hcond with ⟨rfl, h1, h2⟩
                    exact ⟨rfl, h1, ha, h2⟩
                  have hmem : (a, b) ∈ univGamma T.rel ik.1 ik.2 := by
                    simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                      true_and]
                    exact ⟨hab, hnba, Or.inl ⟨hcond.2.2, hcond.1.symm⟩⟩
                  rw [ite_eq_left hcond, ite_eq_left hmem, ite_eq_left hcond2, hcond.1]
                · rw [ite_eq_right hcond]
                  split_ifs <;> first
                    | exact mul_nonneg (hw ik.2) (hg_nn ik.2 ik.1 a)
                    | exact le_rfl
        calc p a * w b = w b * p a := mul_comm _ _
          _ ≤ w b * ∑ i ∈ strictOut T.rel b, g b i a :=
              mul_le_mul_of_nonneg_left hdem_a (hw b)
          _ ≤ _ := hsum_eq
      · have hab_not : False := by
          have ha' : a ≠ b := hab
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', (hT a b ha').mpr hnba⟩)
        exact hab_not.elim
  have h23 : PureType2Cert T p → IsFisherSinkEq T p ∧ ∀ b : V, WinsT1Only T.transpose p b := by
    intro hPT2
    refine ⟨pureType2_forces_fisherSinkEq hT hPT2, fun b => ⟨hp0, fun A hA => ?_⟩⟩
    obtain ⟨_, _, hb⟩ := hPT2
    obtain ⟨g, hg_nn, hg_supp, hg_sup, hg_dem⟩ := hb b
    have hA_sub : A ⊆ strictIn T.rel b := fun a ha => by
      have ha' := (Finset.mem_filter.mp (hA ha)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, ha'.2⟩
    let I : Finset V := (strictOut T.rel b).filter (fun i => ∃ a ∈ A, T.rel i a)
    have hI_eq : (strictIn T.transpose.rel b).filter (fun i => ∃ a ∈ A, T.transpose.rel a i) =
        I := by
      ext i
      have h1 : i ∈ (strictIn T.transpose.rel b).filter (fun i => ∃ a ∈ A, T.transpose.rel a i) ↔
          (i ≠ b ∧ T.rel b i) ∧ ∃ a ∈ A, T.rel i a := by
        rw [Finset.mem_filter]
        dsimp only [strictIn]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, ReflRel.transpose]
      have h2 : i ∈ I ↔ (i ≠ b ∧ T.rel b i) ∧ ∃ a ∈ A, T.rel i a := by
        dsimp only [I]
        rw [Finset.mem_filter]
        dsimp only [strictOut]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
      exact h1.trans h2.symm
    rw [hI_eq]
    calc ∑ a ∈ A, p a ≤ ∑ a ∈ A, ∑ i ∈ strictOut T.rel b, g i a :=
          Finset.sum_le_sum fun a ha => hg_dem a (hA_sub ha)
      _ = ∑ a ∈ A, ∑ i ∈ I, g i a := by
          refine Finset.sum_congr rfl fun a ha => ?_
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
          by_contra hne
          have hpos : 0 < g i a := lt_of_le_of_ne (hg_nn i a) (Ne.symm hne)
          exact hnot (Finset.mem_filter.mpr ⟨hi, a, ha, (hg_supp i a hpos).2.2⟩)
      _ = ∑ i ∈ I, ∑ a ∈ A, g i a := Finset.sum_comm
      _ ≤ ∑ i ∈ I, ∑ a ∈ strictIn T.rel b, g i a :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ =>
            hg_nn _ _
      _ ≤ ∑ i ∈ I, p i := Finset.sum_le_sum fun i hi => hg_sup i (Finset.mem_filter.mp hi).1
  have h32 : (IsFisherSinkEq T p ∧ ∀ b : V, WinsT1Only T.transpose p b) → PureType2Cert T p := by
    rintro ⟨_, hWins⟩
    refine ⟨hp0, hp1, fun b => ?_⟩
    let E_b : V → V → Prop := fun i a => i ∈ strictOut T.rel b ∧ a ∈ strictIn T.rel b ∧ T.rel i a
    let sup_b : V → ℝ := fun i => if i ∈ strictOut T.rel b then p i else 0
    let dem_b : V → ℝ := fun a => if a ∈ strictIn T.rel b then p a else 0
    have hhall_b : ∀ A : Finset V,
        (∑ a ∈ A, dem_b a) ≤ ∑ i ∈ Finset.univ.filter (fun i => ∃ a ∈ A, E_b i a), sup_b i := by
      intro A
      let A' := A.filter (fun a => a ∈ strictIn T.rel b)
      have hA'_sub : A' ⊆ strictOut T.transpose.rel b := fun a ha => by
        have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, ha'.2⟩
      have hdem_eq : ∑ a ∈ A, dem_b a = ∑ a ∈ A', p a := by
        rw [← Finset.sum_filter]
      have hsub : (strictIn T.transpose.rel b).filter (fun i => ∃ a ∈ A', T.transpose.rel a i) ⊆
          Finset.univ.filter (fun i => ∃ a ∈ A, E_b i a) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi1, a, ha', hia⟩
        have hi1' := (Finset.mem_filter.mp hi1).2
        have ha'2 := Finset.mem_filter.mp ha'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha'2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1'.1, hi1'.2⟩, ha'2.2, hia⟩
      calc ∑ a ∈ A, dem_b a = ∑ a ∈ A', p a := hdem_eq
        _ ≤ ∑ i ∈ (strictIn T.transpose.rel b).filter (fun i => ∃ a ∈ A', T.transpose.rel a i),
              p i := (hWins b).2 A' hA'_sub
        _ = ∑ i ∈ (strictIn T.transpose.rel b).filter (fun i => ∃ a ∈ A', T.transpose.rel a i),
              sup_b i := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have hiOut : i ∈ strictOut T.rel b :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1, hi'.2⟩
            simp [sup_b, hiOut]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ∃ a ∈ A, E_b i a), sup_b i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by
              dsimp only [sup_b]; split_ifs <;> [exact hp0 i; exact le_rfl]
    obtain ⟨g, hg_nn, hg_supp, hg_sup, hg_dem⟩ :=
      weighted_bipartite_gale_hall E_b sup_b dem_b
        (fun i => by dsimp only [sup_b]; split_ifs <;> [exact hp0 i; exact le_rfl])
        (fun a => by dsimp only [dem_b]; split_ifs <;> [exact hp0 a; exact le_rfl])
        (fun B => by convert hhall_b B)
    refine ⟨g, hg_nn, fun i a hpos => hg_supp i a hpos.ne',
      fun i hi => le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => hg_nn _ _) (by simpa [sup_b, hi] using hg_sup i),
      fun a ha => ?_⟩
    have hsum_full : ∑ i ∈ strictOut T.rel b, g i a = ∑ i : V, g i a := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      by_contra hne
      exact hi (hg_supp i a hne).1
    rw [hsum_full]
    simpa [dem_b, ha] using hg_dem a
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.pureType2_iff_forall_realWeights_hallFlowCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pureType2_iff_forall_realWeights_hallFlowCert

/-- **Theorem 1C(0) (`allVertex_T1_implies_all_realWeights_univCFZ`):**
In ANY `k`-regular tournament `T`, if EVERY vertex wins unweighted single-vertex `T1_only`,
then `PureType2Cert T (1/n)` and `HallFlowCert T w (1/n)` (hence `UniversalCoupledCFZ T.rel w`)
hold for **100% of ALL real weights `w : V → ℝ` (`w ≥ 0`)**! -/
theorem allVertex_T1_implies_all_realWeights_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k)
    (hAllT1 : ∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v) :
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      Nonempty (HallFlowCert T w (fun _ => (1 : ℝ) / Fintype.card V)) ∧
      UniversalCoupledCFZ T.rel w := by
  classical
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let p : V → ℝ := fun _ => (1 : ℝ) / Fintype.card V
  have hp0 : ∀ v, 0 ≤ p v := fun _ => by dsimp only [p]; positivity
  have hp1 : ∑ v : V, p v = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hin_card := (regularTournament_in_card hReg).2
  have hfish : IsFisherSinkEq T p := by
    refine ⟨hp0, hp1, fun v => ?_⟩
    simp only [p, Finset.sum_const, nsmul_eq_mul, hReg.2 v, hin_card v, le_rfl]
  have hWinsOp : ∀ b : V, WinsT1Only T.transpose p b := by
    intro b
    let t : strictOut T.rel b → Finset (strictIn T.rel b) := fun x =>
      Finset.univ.filter (fun y : strictIn T.rel b => T.rel x.1 y.1)
    have hhall' : ∀ s : Finset (strictOut T.rel b), s.card ≤ (s.biUnion t).card := by
      intro s
      let X : Finset V := s.image Subtype.val
      have hX_sub : X ⊆ strictOut T.rel b := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩; exact x'.2
      have hX_card : X.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hbi_card : (s.biUnion t).card =
          ((strictIn T.rel b).filter (fun y => ∃ x ∈ X, T.rel x y)).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
        · intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨x, hxs, hxy⟩
          exact Finset.mem_filter.mpr ⟨y.2, x.1, Finset.mem_image_of_mem _ hxs,
            (Finset.mem_filter.mp hxy).2⟩
        · intro y₁ _ y₂ _ hEq; exact Subtype.ext hEq
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyIn, x, hxX, hxy⟩
          rcases Finset.mem_image.mp hxX with ⟨x', hx's, rfl⟩
          exact ⟨⟨y, hyIn⟩, Finset.mem_biUnion.mpr ⟨x', hx's,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩, rfl⟩
      have hT1 := (hAllT1 b).2 X hX_sub
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hT1
      have hnat : X.card ≤ ((strictIn T.rel b).filter (fun y => ∃ x ∈ X, T.rel x y)).card := by
        exact_mod_cast hT1
      omega
    obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall'
    have hcard_eq : Fintype.card (strictOut T.rel b) = Fintype.card (strictIn T.rel b) := by
      rw [Fintype.card_coe, Fintype.card_coe, hReg.2 b, hin_card b]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    let e := Equiv.ofBijective f hf_bij
    let fOp : strictOut T.transpose.rel b → strictIn T.transpose.rel b := fun a =>
      let a' : strictIn T.rel b := ⟨a.1, by
        have ha' := (Finset.mem_filter.mp a.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, ha'.2⟩⟩
      ⟨(e.symm a').1, by
        have hx' := (Finset.mem_filter.mp (e.symm a').2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1, hx'.2⟩⟩
    have hmap : ∀ a : strictOut T.transpose.rel b, T.transpose.rel a.1 (fOp a).1 := by
      intro a
      let a' : strictIn T.rel b := ⟨a.1, by
        have ha' := (Finset.mem_filter.mp a.2).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, ha'.2⟩⟩
      have hspec := (Finset.mem_filter.mp (hf_mem (e.symm a'))).2
      change T.rel (e.symm a').1 (e (e.symm a')).1 at hspec
      rw [e.apply_symm_apply] at hspec
      exact hspec
    refine winsT1Only_of_inj_matching hp0 b fOp
      (fun a₁ a₂ hEq => by
        have h1 : e.symm ⟨a₁.1, by
            have ha' := (Finset.mem_filter.mp a₁.2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, ha'.2⟩⟩ =
          e.symm ⟨a₂.1, by
            have ha' := (Finset.mem_filter.mp a₂.2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.1, ha'.2⟩⟩ :=
          Subtype.ext (congrArg Subtype.val hEq)
        exact Subtype.ext (congrArg Subtype.val (e.symm.injective h1)))
      hmap
      (fun _ => le_rfl)
  have hPT2 : PureType2Cert T p :=
    (pureType2_iff_forall_realWeights_hallFlowCert hReg.1 hp0 hp1).2.mpr ⟨hfish, hWinsOp⟩
  refine ⟨hPT2, fun w hw => ?_⟩
  have hcert := (pureType2_iff_forall_realWeights_hallFlowCert hReg.1 hp0 hp1).1.mpr hPT2 w hw
  exact ⟨hcert, hallFlowCert_to_univCFZ T w p hp0 (by linarith) (Classical.choice hcert)⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.allVertex_T1_implies_all_realWeights_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms allVertex_T1_implies_all_realWeights_univCFZ

/-! ### Theorem 1C Applications: Vertex-Transitive, Doubly Regular, `D_sink` Cycles, & `obs6^op` -/

/-- Subgroup-Kernel Non-Abelian Kemperman Theorem: in ANY group `G` with finite subgroup `H ≤ G`,
any finite `A, B ⊆ G` with `H ⊆ A, B`, `H · A = A`, `B · H = B`, and `A ∩ B⁻¹ = H` satisfy
`|A| + |B| ≤ |A · B| + |H|`. -/
private lemma subgroupKernel_kemperman {G : Type*} [Group G] [DecidableEq G]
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

/-- A tournament is vertex-transitive if its automorphism group acts transitively on `V`. -/
def IsVertexTransitive {V : Type*} (T : ReflRel V) : Prop :=
  ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y, T.rel (σ x) (σ y) ↔ T.rel x y

private def autSubgroup {V : Type*} (T : ReflRel V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ x y, T.rel (σ x) (σ y) ↔ T.rel x y}
  mul_mem' {σ τ} hσ hτ x y := (hσ (τ x) (τ y)).trans (hτ x y)
  one_mem' _ _ := Iff.rfl
  inv_mem' {σ} hσ x y := by
    have h := hσ (σ⁻¹ x) (σ⁻¹ y)
    simpa using h.symm

private def stabSubgroup {V : Type*} (T : ReflRel V) (v : V) : Subgroup (autSubgroup T) where
  carrier := {g : autSubgroup T | g.1 v = v}
  mul_mem' {g₁ g₂} h₁ h₂ := by change g₁.1 (g₂.1 v) = v; rw [h₂, h₁]
  one_mem' := rfl
  inv_mem' {g} hg := by
    change g.1⁻¹ v = v
    exact g.1.injective (by simpa using hg.symm)

private lemma vertexTransitive_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hVT : IsVertexTransitive T) (u v : V) :
    (strictOut T.rel u).card = (strictOut T.rel v).card := by
  classical
  obtain ⟨σ, hσu, hσaut⟩ := hVT u v
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hx'.1 (σ.injective (h.trans hσu.symm)),
      by rw [← hσu]; exact (hσaut u x).mpr hx'.2⟩
  · intro x₁ _ x₂ _ hEq; exact σ.injective hEq
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    refine ⟨σ⁻¹ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => hy'.1 (by
        calc y = σ (σ⁻¹ y) := (Equiv.apply_symm_apply σ y).symm
          _ = σ u := by rw [h]
          _ = v := hσu), ?_⟩,
      Equiv.apply_symm_apply σ y⟩
    have hrel := hσaut u (σ⁻¹ y)
    erw [hσu, Equiv.apply_symm_apply σ y] at hrel
    exact hrel.mp hy'.2

/-- **Theorem 1C(1) (`vertexTransitive_allRealWeights_univCFZ`):**
Every finite vertex-transitive tournament `T` satisfies `PureType2Cert T (1/n)`, hence
`HallFlowCert T w (1/n)` and `UniversalCoupledCFZ T.rel w` for **100% of ALL real weights
`w : V → ℝ` (`w ≥ 0`)**! -/
theorem vertexTransitive_allRealWeights_univCFZ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} (hT : IsTournament T) (hVT : IsVertexTransitive T) :
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      Nonempty (HallFlowCert T w (fun _ => (1 : ℝ) / Fintype.card V)) ∧
      UniversalCoupledCFZ T.rel w := by
  classical
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hReg : IsRegularTournament T (strictOut T.rel v₀).card :=
    ⟨hT, fun v => vertexTransitive_deg_eq hVT v v₀⟩
  have hAllT1 : ∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v := by
    intro v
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
          exact huU ((Finset.mem_filter.mp hg1).2 ▸ (Finset.mem_filter.mp hg2).2)
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hfiber_card u, ih,
          Finset.card_insert_of_notMem huU]
        ring
    let S : Finset G := lift (strictOut T.rel v)
    have hS_mem : ∀ g : G, g ∈ S ↔ g.1 v ≠ v ∧ T.rel v (g.1 v) := fun g => by
      simp [S, lift, strictOut]
    have hS_inv : ∀ g : G, g⁻¹ ∈ S ↔ g.1 v ∈ strictIn T.rel v := by
      intro g
      rw [hS_mem g⁻¹]
      have h1 : g.1 (g⁻¹.1 v) = v := by change (g * g⁻¹).1 v = v; simp
      have hrel : T.rel v (g⁻¹.1 v) ↔ T.rel (g.1 v) v := by
        have h2 := g.2 v (g⁻¹.1 v)
        rw [h1] at h2; exact h2.symm
      have hne : g⁻¹.1 v ≠ v ↔ g.1 v ≠ v := by
        constructor
        · intro h hEq; apply h; exact g.1.injective (by rw [h1, hEq])
        · intro h hEq; apply h; rw [hEq] at h1; exact h1
      simp only [strictIn, Finset.mem_filter, Finset.mem_univ, true_and, hrel, hne]
    have hS_card_eq : (strictOut T.rel v).card = (strictIn T.rel v).card := by
      have hbij : S.card = (lift (strictIn T.rel v)).card := by
        refine Finset.card_bij (fun g _ => g⁻¹) ?_ ?_ ?_
        · intro g hg
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact (hS_inv g⁻¹).mp (by simpa using hg)
        · intro g₁ _ g₂ _ hEq; exact inv_injective hEq
        · intro g hg
          exact ⟨g⁻¹, (hS_inv g).mpr (Finset.mem_filter.mp hg).2, inv_inv g⟩
      rw [hlift_card, hlift_card] at hbij
      exact Nat.eq_of_mul_eq_mul_right hHf_pos hbij
    have hS_disj_Hf : Disjoint S Hf := by
      rw [Finset.disjoint_left]
      intro g hgS hgH
      exact ((hS_mem g).mp hgS).1 ((hHf g).mp hgH)
    refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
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
          · intro hEq; apply hbne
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
    have hXY : X.card ≤ Y.card := by omega
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hXY
  exact allVertex_T1_implies_all_realWeights_univCFZ hReg hAllT1

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.vertexTransitive_allRealWeights_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vertexTransitive_allRealWeights_univCFZ

open Classical in
/-- Number of directed 3-cycles containing the forward arc `u → v`:
`c_3(u, v) = |N^+(v) ∩ N^-(u)|`. -/
noncomputable def c3Count {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V) (u v : V) : ℕ :=
  ((strictOut T.rel v) ∩ (strictIn T.rel u)).card

/-- A doubly regular (skew-Hadamard) tournament of parameter `t ≥ 1` (`|V| = 4t - 1`). -/
def IsDoublyRegularTournament {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (t : ℕ) : Prop :=
  IsRegularTournament T (2 * t - 1) ∧ 1 ≤ t ∧
  ∀ u v : V, u ≠ v → ((strictOut T.rel u) ∩ (strictOut T.rel v)).card = t - 1

/-- **Theorem 1C(2) (`doublyRegular_allRealWeights_univCFZ`):**
Every doubly regular (skew-Hadamard) tournament of ANY order `n = 4t - 1` satisfies
`PureType2Cert T (1/n)`, hence `HallFlowCert T w (1/n)` and `UniversalCoupledCFZ T.rel w` for
**100% of ALL real weights `w : V → ℝ` (`w ≥ 0`)**! -/
theorem doublyRegular_allRealWeights_univCFZ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {t : ℕ} (hDR : IsDoublyRegularTournament T t) :
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      Nonempty (HallFlowCert T w (fun _ => (1 : ℝ) / Fintype.card V)) ∧
      UniversalCoupledCFZ T.rel w := by
  classical
  rcases hDR with ⟨hReg, ht, hco⟩
  have hT := hReg.1
  have hc3_eq : ∀ u v : V, u ≠ v → T.rel u v → c3Count T u v = t := by
    intro u v huv hrel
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
        have hxu : x ≠ u := fun h => by rw [h] at hTvx; exact (hT u v huv).mp hrel hTvx
        by_cases hTux : T.rel u x
        · exact Or.inl ⟨⟨hxu, hTux⟩, hxv, hTvx⟩
        · exact Or.inr ⟨⟨hxv, hTvx⟩, hxu, (hT x u hxu).mpr hTux⟩
    have hcard : (strictOut T.rel u ∩ strictOut T.rel v).card + c3Count T u v =
        (strictOut T.rel v).card := by
      dsimp only [c3Count]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hco u v huv, hReg.2 v] at hcard
    omega
  have hAllT1 : ∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v := by
    intro v
    refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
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
      congr 1; ext k
      simp only [Y, Finset.mem_filter, Finset.mem_inter, strictOut, strictIn, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨⟨hkv, hTkv⟩, _⟩, hTbk⟩
        have hkb : k ≠ b := fun h => by
          rw [h] at hTkv
          have hb' := (Finset.mem_filter.mp (hX hb)).2
          exact (hT v b hb'.1.symm).mp hb'.2 hTkv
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
      refine Finset.sum_le_sum fun k hk => Finset.card_le_card fun b hb => ?_
      rcases Finset.mem_filter.mp hb with ⟨hbX, hTbk⟩
      have hkIn := (Finset.mem_filter.mp hk).1
      have hbk : b ≠ k := fun h => by
        rw [h] at hbX
        have hb' := (Finset.mem_filter.mp (hX hbX)).2
        have hk' := (Finset.mem_filter.mp hkIn).2
        exact (hT v k hb'.1.symm).mp hb'.2 hk'.2
      exact Finset.mem_inter.mpr ⟨hX hbX, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbk, hTbk⟩⟩
    have hlo : t * X.card ≤ E.card := by
      rw [hE_left]
      exact le_of_eq (calc t * X.card = ∑ _b ∈ X, t := by simp [Finset.sum_const, Nat.mul_comm]
        _ = ∑ b ∈ X, c3Count T v b := Finset.sum_congr rfl fun b hb => by
            have hb' := (Finset.mem_filter.mp (hX hb)).2
            exact (hc3_eq v b hb'.1.symm hb'.2).symm)
    have hhi : E.card ≤ t * Y.card := by
      calc E.card ≤ ∑ k ∈ Y, c3Count T k v := hE_right
        _ = ∑ _k ∈ Y, t := Finset.sum_congr rfl fun k hk => by
            have hk' := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
            exact hc3_eq k v hk'.1 hk'.2
        _ = t * Y.card := by simp [Finset.sum_const, Nat.mul_comm]
    have hXY : X.card ≤ Y.card := Nat.le_of_mul_le_mul_left (le_trans hlo hhi) ht
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hXY
  exact allVertex_T1_implies_all_realWeights_univCFZ hReg hAllT1

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.doublyRegular_allRealWeights_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doublyRegular_allRealWeights_univCFZ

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

/-- **Theorem 1C(3) (`sinkArcCycle_pureType2_unique_odd_fisherSinkEq`):**
Every directed cycle `C` in `D_sink(T)` gives a `PureType2Cert T ((1/L) χ_C)`, hence equals
the unique `q_sink(T)`, has odd length `L`, and certifies `HallFlowCert T w ((1/L) χ_C)` and
`UniversalCoupledCFZ T.rel w` for ALL `w ≥ 0`. -/
theorem sinkArcCycle_pureType2_unique_odd_fisherSinkEq {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {L : ℕ} (hL : 2 ≤ L) (cyc : Fin L ↪ V)
    (harc : ∀ i : Fin L, T.rel (cyc i) (cyc (finNext i)))
    (hdsink : ∀ i : Fin L, ∀ x : V,
      x ≠ cyc i → x ≠ cyc (finNext i) → T.rel (cyc i) x → ¬ T.rel (cyc (finNext i)) x) :
    let p : V → ℝ := fun v => if ∃ i : Fin L, cyc i = v then (1 : ℝ) / L else 0
    PureType2Cert T p ∧
    IsFisherSinkEq T p ∧
    (∀ q : V → ℝ, IsFisherSinkEq T q → q = p) ∧
    Odd L ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      Nonempty (HallFlowCert T w p) ∧ UniversalCoupledCFZ T.rel w := by
  classical
  intro p
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hp0 : ∀ v, 0 ≤ p v := fun v => by dsimp only [p]; split_ifs <;> positivity
  have hp1 : ∑ v : V, p v = 1 := by
    have hfilt : Finset.univ.filter (fun v : V => ∃ i : Fin L, cyc i = v) =
        Finset.univ.image cyc := by
      ext v; simp
    calc ∑ v : V, p v
        = ∑ _v ∈ Finset.univ.filter (fun v : V => ∃ i : Fin L, cyc i = v),
            ((1 : ℝ) / L) := by
          simp only [p, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      _ = ((Finset.univ.image cyc).card : ℝ) * ((1 : ℝ) / L) := by
          rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      _ = (L : ℝ) * ((1 : ℝ) / L) := by
          rw [Finset.card_image_of_injective _ cyc.injective, Finset.card_univ, Fintype.card_fin]
      _ = 1 := mul_one_div_cancel hLpos.ne'
  have hPT2 : PureType2Cert T p := by
    refine ⟨hp0, hp1, fun b => ?_⟩
    let g : V → V → ℝ := fun i a =>
      if ∃ r : Fin L, a = cyc (finNext r) ∧ i = cyc r ∧ b ≠ cyc r ∧ b ≠ cyc (finNext r) ∧
          T.rel b (cyc r) ∧ T.rel (cyc (finNext r)) b then (1 : ℝ) / L else 0
    refine ⟨g, fun i a => by dsimp only [g]; split_ifs <;> positivity, ?_, ?_, ?_⟩
    · intro i a hpos
      dsimp only [g] at hpos
      split_ifs at hpos with hcond
      · rcases hcond with ⟨r, rfl, rfl, hbr, hbr1, hTbr, hTr1b⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr.symm, hTbr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr1.symm, hTr1b⟩, harc r⟩
      · linarith
    · intro i hi
      by_cases hex : ∃ r : Fin L, cyc r = i
      · rcases hex with ⟨r, rfl⟩
        have hpi : p (cyc r) = (1 : ℝ) / L := by dsimp only [p]; rw [ite_eq_left ⟨r, rfl⟩]
        rw [hpi]
        calc ∑ a ∈ strictIn T.rel b, g (cyc r) a
            ≤ ∑ a ∈ strictIn T.rel b,
                if a = cyc (finNext r) then (1 : ℝ) / L else 0 := by
              refine Finset.sum_le_sum fun a _ => ?_
              dsimp only [g]
              split_ifs with h1 h2
              · exact le_rfl
              · rcases h1 with ⟨r', ha, hr', _⟩
                have heq : r' = r := cyc.injective hr'.symm
                subst heq; exact (h2 ha).elim
              · positivity
              · exact le_rfl
          _ ≤ (1 : ℝ) / L := by
              rw [Finset.sum_ite_eq']
              split_ifs <;> first | positivity | exact le_rfl
      · have hpi : p i = 0 := by dsimp only [p]; rw [ite_eq_right hex]
        rw [hpi]
        exact le_of_eq (Finset.sum_eq_zero fun a _ => by
          dsimp only [g]; split_ifs with h1
          · rcases h1 with ⟨r, _, hri, _⟩; exact (hex ⟨r, hri.symm⟩).elim
          · rfl)
    · intro a ha
      by_cases hex : ∃ r : Fin L, cyc r = a
      · rcases hex with ⟨r₁, rfl⟩
        have hpa : p (cyc r₁) = (1 : ℝ) / L := by dsimp only [p]; rw [ite_eq_left ⟨r₁, rfl⟩]
        rw [hpa]
        let r₀ : Fin L := finPrev r₁
        have hnext : cyc (finNext r₀) = cyc r₁ := by rw [finNext_finPrev]
        have ha' := (Finset.mem_filter.mp ha).2
        have hbr0 : b ≠ cyc r₀ := by
          intro hEq; subst hEq
          have harc0 := harc r₀
          rw [finNext_finPrev] at harc0
          exact (hT (cyc r₀) (cyc r₁) ha'.1.symm).mp harc0 ha'.2
        have hnb_r0 : ¬ T.rel (cyc r₀) b := fun hrel => by
          have hd := hdsink r₀ b hbr0 (by rw [finNext_finPrev]; exact ha'.1.symm) hrel
          rw [finNext_finPrev] at hd
          exact hd ha'.2
        have hTbr0 : T.rel b (cyc r₀) := (hT b (cyc r₀) hbr0).mpr hnb_r0
        have hr0_out : cyc r₀ ∈ strictOut T.rel b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr0.symm, hTbr0⟩
        have hval : g (cyc r₀) (cyc r₁) = (1 : ℝ) / L := by
          dsimp only [g]
          rw [ite_eq_left ⟨r₀, hnext.symm, rfl, hbr0, by rw [finNext_finPrev]; exact ha'.1.symm,
            hTbr0, hnext ▸ ha'.2⟩]
        rw [← hval]
        exact Finset.single_le_sum (f := fun i => g i (cyc r₁))
          (fun i _ => by dsimp only [g]; split_ifs <;> positivity) hr0_out
      · have hpa : p a = 0 := by dsimp only [p]; rw [ite_eq_right hex]
        rw [hpa]
        exact Finset.sum_nonneg fun i _ => by dsimp only [g]; split_ifs <;> positivity
  have hfish := pureType2_forces_fisherSinkEq hT hPT2
  have huniq : ∀ q : V → ℝ, IsFisherSinkEq T q → q = p := fun q hq =>
    fisherSinkEq_unique hT hq hfish
  have hoddL : Odd L := by
    let S := {v : V // ∃ i : Fin L, cyc i = v}
    let TS : ReflRel S := { rel a b := T.rel a.1 b.1, refl a := T.refl a.1 }
    have hTS : IsTournament TS := fun a b hab => hT a.1 b.1 (fun h => hab (Subtype.ext h))
    have hcardS : Fintype.card S = L := by
      have h1 : Fintype.card S =
          (Finset.univ.filter (fun v : V => ∃ i : Fin L, cyc i = v)).card :=
        Fintype.card_subtype _
      have h2 : Finset.univ.filter (fun v : V => ∃ i : Fin L, cyc i = v) =
          Finset.univ.image cyc := by
        ext v; simp
      rw [h1, h2, Finset.card_image_of_injective _ cyc.injective, Finset.card_univ,
        Fintype.card_fin]
    have hle_deg : ∀ a : S, (strictIn TS.rel a).card ≤ (strictOut TS.rel a).card := by
      intro a
      have hf := hfish.2.2 a.1
      have hin_eq :
          ∑ k ∈ strictIn T.rel a.1, p k = ((strictIn TS.rel a).card : ℝ) * ((1 : ℝ) / L) := by
        have hsub : ∑ k ∈ strictIn T.rel a.1, p k =
            ∑ _k ∈ (strictIn T.rel a.1).filter (fun k => ∃ i : Fin L, cyc i = k),
              ((1 : ℝ) / L) := by
          rw [← Finset.sum_filter]
        rw [hsub, Finset.sum_const, nsmul_eq_mul]
        congr 2
        refine Finset.card_bij (fun k _ => ⟨k, by
          have hk' := Finset.mem_filter.mp ‹_›; exact hk'.2⟩) ?_ ?_ ?_
        · intro k hk
          have hk' := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h => hk'.1 (congrArg Subtype.val h), hk'.2⟩
        · intro k₁ _ k₂ _ hEq; exact congrArg Subtype.val hEq
        · intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hb'.1 (Subtype.ext h), hb'.2⟩, b.2⟩, rfl⟩
      have hout_eq :
          ∑ b ∈ strictOut T.rel a.1, p b = ((strictOut TS.rel a).card : ℝ) * ((1 : ℝ) / L) := by
        have hsub : ∑ b ∈ strictOut T.rel a.1, p b =
            ∑ _b ∈ (strictOut T.rel a.1).filter (fun b => ∃ i : Fin L, cyc i = b),
              ((1 : ℝ) / L) := by
          rw [← Finset.sum_filter]
        rw [hsub, Finset.sum_const, nsmul_eq_mul]
        congr 2
        refine Finset.card_bij (fun b _ => ⟨b, by
          have hb' := Finset.mem_filter.mp ‹_›; exact hb'.2⟩) ?_ ?_ ?_
        · intro b hb
          have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h => hb'.1 (congrArg Subtype.val h), hb'.2⟩
        · intro b₁ _ b₂ _ hEq; exact congrArg Subtype.val hEq
        · intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hb'.1 (Subtype.ext h), hb'.2⟩, b.2⟩, rfl⟩
      rw [hin_eq, hout_eq] at hf
      have hdiv := le_of_mul_le_mul_right hf (by positivity : (0 : ℝ) < (1 : ℝ) / L)
      exact_mod_cast hdiv
    have hsum_eq : ∑ a : S, (strictIn TS.rel a).card = ∑ a : S, (strictOut TS.rel a).card := by
      have h1 : ∀ u : S, (strictIn TS.rel u).card = ∑ x : S, if u ≠ x ∧ TS.rel x u then 1 else 0 :=
        fun u => by
          rw [strictIn, Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases h : x = u
            · subst h; simp
            · simp [h, Ne.symm h]
      have h2 : ∀ u : S, (strictOut TS.rel u).card = ∑ x : S, if x ≠ u ∧ TS.rel u x then 1 else 0 :=
        fun u => by rw [strictOut, Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    have heq_deg : ∀ a : S, (strictIn TS.rel a).card = (strictOut TS.rel a).card := fun a =>
      (Finset.sum_eq_sum_iff_of_le (fun u _ => hle_deg u)).mp hsum_eq a (Finset.mem_univ a)
    let a₀ : S := ⟨cyc ⟨0, by omega⟩, ⟨0, by omega⟩, rfl⟩
    have hdisj : Disjoint (strictOut TS.rel a₀) (strictIn TS.rel a₀) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact (hTS a₀ x h1.1.symm).mp h1.2 h2.2
    have hunion : strictOut TS.rel a₀ ∪ strictIn TS.rel a₀ = Finset.univ.erase a₀ := by
      ext x
      simp only [Finset.mem_union, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases hrel : TS.rel a₀ x
        · exact Or.inl ⟨hx, hrel⟩
        · exact Or.inr ⟨hx, (hTS x a₀ hx).mpr hrel⟩
    have hcard_a0 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, hcardS,
      heq_deg a₀] at hcard_a0
    have hL_eq : L = 2 * (strictOut TS.rel a₀).card + 1 := by omega
    rw [hL_eq]
    exact ⟨(strictOut TS.rel a₀).card, rfl⟩
  exact ⟨hPT2, hfish, huniq, hoddL, fun w hw => by
    have hcert := (pureType2_iff_forall_realWeights_hallFlowCert hT hp0 hp1).1.mpr hPT2 w hw
    exact ⟨hcert, hallFlowCert_to_univCFZ T w p hp0 (by linarith) (Classical.choice hcert)⟩⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.sinkArcCycle_pureType2_unique_odd_fisherSinkEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinkArcCycle_pureType2_unique_odd_fisherSinkEq

/-- Adjacency matrix of the 6-vertex prime tournament `obs6^op`. -/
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
  refl u := by fin_cases u <;> rfl

/-- `obs6opRel` is a tournament on `Fin 6`. -/
lemma obs6op_isTournament : IsTournament obs6opRel := by
  intro u v huv
  change obs6opAdj u v = true ↔ ¬ obs6opAdj v u = true
  revert u v huv
  decide

private def obs6opPureT2Match (b i a : Fin 6) : Bool :=
  match b, i, a with
  | 0, 1, 5 | 0, 2, 4 => true
  | 1, 2, 4 | 1, 5, 3 => true
  | 2, 3, 1 | 2, 4, 5 => true
  | 3, 1, 2 | 3, 4, 5 => true
  | 4, 1, 2 | 4, 5, 3 => true
  | 5, 3, 1 | 5, 2, 4 => true
  | _, _, _ => false

private lemma obs6op_match_supp : ∀ b i a : Fin 6, obs6opPureT2Match b i a = true →
    i ≠ b ∧ obs6opAdj b i = true ∧ a ≠ b ∧ obs6opAdj a b = true ∧ obs6opAdj i a = true := by
  decide

private lemma obs6op_match_out_card : ∀ b i : Fin 6,
    (Finset.univ.filter (fun a : Fin 6 =>
      a ≠ b ∧ obs6opAdj a b = true ∧ obs6opPureT2Match b i a = true)).card ≤
      if i = 0 then 0 else 1 := by
  decide

private lemma obs6op_match_in_card : ∀ b a : Fin 6, a ≠ b → obs6opAdj a b = true →
    (if a = 0 then (0 : ℕ) else 1) ≤
      (Finset.univ.filter (fun i : Fin 6 =>
        i ≠ b ∧ obs6opAdj b i = true ∧ obs6opPureT2Match b i a = true)).card := by
  decide

/-- **Theorem 1C(4) (`obs6op_oneLine_pureType2_all_realWeights`):**
One-line all-real-weights closure of `obs6^op` via `q_sink = ![0, 1/5, 1/5, 1/5, 1/5, 1/5]`:
certifies `PureType2Cert`, `HallFlowCert`, and `UniversalCoupledCFZ` for ALL
`w : Fin 6 → ℝ` (`w ≥ 0`)! -/
theorem obs6op_oneLine_pureType2_all_realWeights (w : Fin 6 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    PureType2Cert obs6opRel ![0, (1 : ℝ) / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5] ∧
    Nonempty (HallFlowCert obs6opRel w ![0, (1 : ℝ) / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5]) ∧
    UniversalCoupledCFZ obs6opRel.rel w := by
  classical
  let q : Fin 6 → ℝ := ![0, (1 : ℝ) / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5]
  have hq0 : ∀ v : Fin 6, 0 ≤ q v := fun v => by
    fin_cases v <;> dsimp only [q] <;> norm_num
  have hq1 : ∑ v : Fin 6, q v = 1 := by simp [Fin.sum_univ_six, q]; norm_num
  have hq_eq : ∀ v : Fin 6, q v = ((if v = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) / 5 := fun v => by
    fin_cases v <;> simp [q]
  have hPT2 : PureType2Cert obs6opRel q := by
    refine ⟨hq0, hq1, fun b => ?_⟩
    let g : Fin 6 → Fin 6 → ℝ := fun i a =>
      if obs6opPureT2Match b i a = true then (1 : ℝ) / 5 else 0
    refine ⟨g, fun i a => by dsimp only [g]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · intro i a hpos
      dsimp only [g] at hpos
      split_ifs at hpos with hm
      · obtain ⟨h1, h2, h3, h4, h5⟩ := obs6op_match_supp b i a hm
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3, h4⟩, h5⟩
      · linarith
    · intro i _
      have hcard := obs6op_match_out_card b i
      have hfilt : (strictIn obs6opRel.rel b).filter (fun a => obs6opPureT2Match b i a = true) =
          Finset.univ.filter (fun a : Fin 6 =>
            a ≠ b ∧ obs6opAdj a b = true ∧ obs6opPureT2Match b i a = true) := by
        ext a
        simp only [strictIn, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [obs6opRel]
        tauto
      have hsum : ∑ a ∈ strictIn obs6opRel.rel b, g i a =
          ((Finset.univ.filter (fun a : Fin 6 =>
            a ≠ b ∧ obs6opAdj a b = true ∧ obs6opPureT2Match b i a = true)).card : ℝ) / 5 := by
        rw [← hfilt]
        calc ∑ a ∈ strictIn obs6opRel.rel b, g i a
            = ∑ _a ∈ (strictIn obs6opRel.rel b).filter (fun a => obs6opPureT2Match b i a = true),
                ((1 : ℝ) / 5) := by
              rw [← Finset.sum_filter]
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hsum, hq_eq i]
      have hcard_r : ((Finset.univ.filter (fun a : Fin 6 =>
          a ≠ b ∧ obs6opAdj a b = true ∧ obs6opPureT2Match b i a = true)).card : ℝ) ≤
          ((if i = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      linarith
    · intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      have hcard := obs6op_match_in_card b a ha'.1 ha'.2
      have hfilt : (strictOut obs6opRel.rel b).filter (fun i => obs6opPureT2Match b i a = true) =
          Finset.univ.filter (fun i : Fin 6 =>
            i ≠ b ∧ obs6opAdj b i = true ∧ obs6opPureT2Match b i a = true) := by
        ext i
        simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [obs6opRel]
        tauto
      have hsum : ∑ i ∈ strictOut obs6opRel.rel b, g i a =
          ((Finset.univ.filter (fun i : Fin 6 =>
            i ≠ b ∧ obs6opAdj b i = true ∧ obs6opPureT2Match b i a = true)).card : ℝ) / 5 := by
        rw [← hfilt]
        calc ∑ i ∈ strictOut obs6opRel.rel b, g i a
            = ∑ _i ∈ (strictOut obs6opRel.rel b).filter (fun i => obs6opPureT2Match b i a = true),
                ((1 : ℝ) / 5) := by
              rw [← Finset.sum_filter]
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hsum, hq_eq a]
      have hcard_r : ((if a = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin 6 =>
            i ≠ b ∧ obs6opAdj b i = true ∧ obs6opPureT2Match b i a = true)).card : ℝ) := by
        exact_mod_cast hcard
      linarith
  have hcert := (pureType2_iff_forall_realWeights_hallFlowCert obs6op_isTournament hq0 hq1).1.mpr
    hPT2 w hw
  exact ⟨hPT2, hcert,
    hallFlowCert_to_univCFZ obs6opRel w q hq0 (by linarith) (Classical.choice hcert)⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.obs6op_oneLine_pureType2_all_realWeights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obs6op_oneLine_pureType2_all_realWeights

end Theorem1FisherAndPureType2

/-! ## Section 2: Theorem 2 — Exact `↔` Lexicographic Substitution & Quotient Projection for
`HallFlowCert` -/

section Theorem2LexAndQuotient

open Classical in
private noncomputable def lexFlow {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (_TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (pQ : Q → ℝ) (pM : ∀ j, M j → ℝ)
    (fQ : (Q × Q) → (Q × Q) → ℝ)
    (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    (ik e : (Σ j, M j) × (Σ j, M j)) : ℝ :=
  let W : Q → ℝ := fun j => ∑ x : M j, w ⟨j, x⟩
  if h12 : ik.1.1 = ik.2.1 then
    if ha : e.1.1 = ik.1.1 then
      if hb : e.2.1 = ik.1.1 then
        pQ ik.1.1 * fM ik.1.1 (ik.1.2, h12 ▸ ik.2.2) (ha ▸ e.1.2, hb ▸ e.2.2)
      else 0
    else 0
  else
    if ¬ TQ.rel ik.1.1 ik.2.1 ∧ (e.1.1, e.2.1) ∈ univGamma TQ.rel ik.1.1 ik.2.1 then
      if hb : e.2.1 = ik.2.1 then
        if e.2.2 = hb ▸ ik.2.2 then
          fQ (ik.1.1, ik.2.1) (e.1.1, ik.2.1) * pM ik.1.1 ik.1.2 * pM e.1.1 e.1.2 *
            (w ik.2 * (W ik.2.1)⁻¹)
        else 0
      else if ha : e.1.1 = ik.1.1 then
        if e.1.2 = ha ▸ ik.1.2 then
          fQ (ik.1.1, ik.2.1) (ik.1.1, e.2.1) * pM ik.1.1 ik.1.2 *
            (w e.2 * (W e.2.1)⁻¹) * (w ik.2 * (W ik.2.1)⁻¹)
        else 0
      else 0
    else 0

private lemma lexFlow_nonneg {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x)
    {fQ : (Q × Q) → (Q × Q) → ℝ} (hfQ0 : ∀ a b, 0 ≤ fQ a b)
    {fM : ∀ j, (M j × M j) → (M j × M j) → ℝ} (hfM0 : ∀ j a b, 0 ≤ fM j a b)
    (ik e : (Σ j, M j) × (Σ j, M j)) :
    0 ≤ lexFlow TQ TM w pQ pM fQ fM ik e := by
  classical
  dsimp only [lexFlow]
  split_ifs
  · exact mul_nonneg (hpQ0 _) (hfM0 _ _ _)
  · exact le_rfl
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hfQ0 _ _) (hpM0 _ _)) (hpM0 _ _))
      (mul_nonneg (hw _) (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => hw _)))
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hfQ0 _ _) (hpM0 _ _))
      (mul_nonneg (hw _) (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => hw _))))
      (mul_nonneg (hw _) (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => hw _)))
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

private lemma lexFlow_same {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (pQ : Q → ℝ) (pM : ∀ j, M j → ℝ)
    (fQ : (Q × Q) → (Q × Q) → ℝ) (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    (j : Q) (x₁ x₂ xa xb : M j) :
    lexFlow TQ TM w pQ pM fQ fM (⟨j, x₁⟩, ⟨j, x₂⟩) (⟨j, xa⟩, ⟨j, xb⟩) =
      pQ j * fM j (x₁, x₂) (xa, xb) := by
  simp [lexFlow]

private lemma lexFlow_internal_off {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (pQ : Q → ℝ) (pM : ∀ j, M j → ℝ)
    (fQ : (Q × Q) → (Q × Q) → ℝ) (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    {ik e : (Σ j, M j) × (Σ j, M j)} (h12 : ik.1.1 = ik.2.1)
    (hoff : ¬ (e.1.1 = ik.1.1 ∧ e.2.1 = ik.1.1)) :
    lexFlow TQ TM w pQ pM fQ fM ik e = 0 := by
  dsimp only [lexFlow]
  rw [dite_eq_left h12]
  by_cases ha : e.1.1 = ik.1.1
  · have hb : ¬ e.2.1 = ik.1.1 := fun h => hoff ⟨ha, h⟩
    rw [dite_eq_left ha, dite_eq_right hb]
  · rw [dite_eq_right ha]

private lemma lexFlow_ext_typeA {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (pQ : Q → ℝ) (pM : ∀ j, M j → ℝ)
    (fQ : (Q × Q) → (Q × Q) → ℝ) (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    {j₁ j₂ ja : Q} (h12 : j₁ ≠ j₂) (hn12 : ¬ TQ.rel j₁ j₂)
    (hgam : (ja, j₂) ∈ univGamma TQ.rel j₁ j₂)
    (x₁ : M j₁) (x₂ : M j₂) (xa : M ja) (xb : M j₂) :
    lexFlow TQ TM w pQ pM fQ fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) (⟨ja, xa⟩, ⟨j₂, xb⟩) =
      if xb = x₂ then
        fQ (j₁, j₂) (ja, j₂) * pM j₁ x₁ * pM ja xa *
          (w ⟨j₂, x₂⟩ * (∑ y : M j₂, w ⟨j₂, y⟩)⁻¹)
      else 0 := by
  classical
  simp [lexFlow, h12, hn12, hgam]

private lemma lexFlow_ext_typeB {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    (w : (Σ j, M j) → ℝ) (pQ : Q → ℝ) (pM : ∀ j, M j → ℝ)
    (fQ : (Q × Q) → (Q × Q) → ℝ) (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    {j₁ j₂ jb : Q} (h12 : j₁ ≠ j₂) (hjb : jb ≠ j₂) (hn12 : ¬ TQ.rel j₁ j₂)
    (hgam : (j₁, jb) ∈ univGamma TQ.rel j₁ j₂)
    (x₁ : M j₁) (x₂ : M j₂) (xa : M j₁) (xb : M jb) :
    lexFlow TQ TM w pQ pM fQ fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) (⟨j₁, xa⟩, ⟨jb, xb⟩) =
      if xa = x₁ then
        fQ (j₁, j₂) (j₁, jb) * pM j₁ x₁ *
          (w ⟨jb, xb⟩ * (∑ y : M jb, w ⟨jb, y⟩)⁻¹) *
          (w ⟨j₂, x₂⟩ * (∑ y : M j₂, w ⟨j₂, y⟩)⁻¹)
      else 0 := by
  classical
  simp [lexFlow, h12, hjb, hn12, hgam]

private lemma univGamma_lex_iff_same {Q : Type*} [DecidableEq Q] [Fintype Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    (j : Q) (x₁ x₂ xa xb : M j) :
    (⟨j, xa⟩, ⟨j, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨j, x₁⟩ ⟨j, x₂⟩ ↔
      (xa, xb) ∈ univGamma (TM j).rel x₁ x₂ := by
  classical
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    lexTournament, ↓reduceDIte, ne_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and]

private lemma univGamma_ext_split {Q : Type*} [DecidableEq Q] [Fintype Q]
    {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    {j₁ j₂ ja jb : Q} (hn12 : ¬ TQ.rel j₁ j₂)
    (hgam : (ja, jb) ∈ univGamma TQ.rel j₁ j₂) :
    (jb = j₂ ∧ ja ≠ j₁ ∧ TQ.rel j₁ ja ∧ ¬ TQ.rel jb ja) ∨
    (ja = j₁ ∧ jb ≠ j₂ ∧ TQ.rel jb j₂ ∧ ¬ TQ.rel jb ja) := by
  classical
  have h12 : j₁ ≠ j₂ := fun h => hn12 (h ▸ TQ.refl j₁)
  have h21 : TQ.rel j₂ j₁ := (hTQ j₂ j₁ h12.symm).mpr hn12
  have h' := (Finset.mem_filter.mp hgam).2
  rcases h'.2.2 with ⟨h1a, rfl⟩ | ⟨rfl, hb2⟩
  · have ha1 : ja ≠ j₁ := fun h => h'.2.1 (h ▸ h21)
    exact Or.inl ⟨rfl, ha1, h1a, h'.2.1⟩
  · have hb2' : jb ≠ j₂ := fun h => h'.2.1 (h ▸ h21)
    exact Or.inr ⟨rfl, hb2', hb2, h'.2.1⟩

private lemma lexFlow_supply_le_same {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x)
    {fQ : (Q × Q) → (Q × Q) → ℝ} (hfQ0 : ∀ a b, 0 ≤ fQ a b)
    (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    (hfM_nn : ∀ j ik e, 0 ≤ fM j ik e)
    (hfM_sup : ∀ j x₁ x₂, ¬ (TM j).rel x₁ x₂ → pQ j ≠ 0 →
      ∑ e ∈ univGamma (TM j).rel x₁ x₂, fM j (x₁, x₂) e ≤ pM j x₁ * w ⟨j, x₂⟩)
    (j₁ : Q) (x₁ x₂ : M j₁) (hnik : ¬ (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₁, x₂⟩) :
    ∑ e ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₁, x₂⟩,
        lexFlow TQ TM w pQ pM fQ fM (⟨j₁, x₁⟩, ⟨j₁, x₂⟩) e ≤
      (pQ j₁ * pM j₁ x₁) * w ⟨j₁, x₂⟩ := by
  classical
  have hnM : ¬ (TM j₁).rel x₁ x₂ := by
    simpa [lexTournament] using hnik
  by_cases hpj : pQ j₁ = 0
  · have hzero : ∀ e ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₁, x₂⟩,
        lexFlow TQ TM w pQ pM fQ fM (⟨j₁, x₁⟩, ⟨j₁, x₂⟩) e = 0 := by
      intro e _
      by_cases hoff : e.1.1 = j₁ ∧ e.2.1 = j₁
      · rcases e with ⟨⟨ja, xa⟩, ⟨jb, xb⟩⟩
        simp only at hoff
        rcases hoff with ⟨rfl, rfl⟩
        rw [lexFlow_same, hpj, zero_mul]
      · exact lexFlow_internal_off TQ TM w pQ pM fQ fM rfl hoff
    rw [Finset.sum_eq_zero hzero, hpj, zero_mul, zero_mul]
  · let S_int : Finset ((Σ j, M j) × (Σ j, M j)) :=
      (univGamma (TM j₁).rel x₁ x₂).image (fun e => (⟨j₁, e.1⟩, ⟨j₁, e.2⟩))
    have hsub :
        (univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₁, x₂⟩).filter
          (fun e => e.1.1 = j₁ ∧ e.2.1 = j₁) ⊆ S_int := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨hgam, hja, hjb⟩
      rcases e with ⟨⟨ja, xa⟩, ⟨jb, xb⟩⟩
      simp only at hja hjb
      rcases hja.symm with rfl
      rcases hjb.symm with rfl
      have heM : (xa, xb) ∈ univGamma (TM j₁).rel x₁ x₂ :=
        (univGamma_lex_iff_same TQ TM j₁ x₁ x₂ xa xb).mp hgam
      exact Finset.mem_image.mpr ⟨(xa, xb), heM, rfl⟩
    calc ∑ e ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₁, x₂⟩,
            lexFlow TQ TM w pQ pM fQ fM (⟨j₁, x₁⟩, ⟨j₁, x₂⟩) e
        = ∑ e ∈ (univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₁, x₂⟩).filter
            (fun e => e.1.1 = j₁ ∧ e.2.1 = j₁),
            lexFlow TQ TM w pQ pM fQ fM (⟨j₁, x₁⟩, ⟨j₁, x₂⟩) e := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
          have hoff : ¬ (e.1.1 = j₁ ∧ e.2.1 = j₁) := fun h => he (Finset.mem_filter.mpr ⟨‹_›, h⟩)
          exact lexFlow_internal_off TQ TM w pQ pM fQ fM rfl hoff
      _ ≤ ∑ e ∈ S_int,
            lexFlow TQ TM w pQ pM fQ fM (⟨j₁, x₁⟩, ⟨j₁, x₂⟩) e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
            lexFlow_nonneg TQ TM hw hpQ0 hpM0 hfQ0 hfM_nn _ e
      _ = ∑ eM ∈ univGamma (TM j₁).rel x₁ x₂, pQ j₁ * fM j₁ (x₁, x₂) eM := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun eM _ => ?_
            exact lexFlow_same TQ TM w pQ pM fQ fM j₁ x₁ x₂ eM.1 eM.2
          · intro e₁ _ e₂ _ hEq
            have h1 := (Prod.mk.inj hEq).1
            have h2 := (Prod.mk.inj hEq).2
            exact Prod.ext (eq_of_heq (Sigma.mk.inj h1).2) (eq_of_heq (Sigma.mk.inj h2).2)
      _ = pQ j₁ * ∑ eM ∈ univGamma (TM j₁).rel x₁ x₂, fM j₁ (x₁, x₂) eM := by
          rw [← Finset.mul_sum]
      _ ≤ pQ j₁ * (pM j₁ x₁ * w ⟨j₁, x₂⟩) :=
          mul_le_mul_of_nonneg_left (hfM_sup j₁ x₁ x₂ hnM hpj) (hpQ0 j₁)
      _ = (pQ j₁ * pM j₁ x₁) * w ⟨j₁, x₂⟩ := by ring

private lemma lexFlow_supply_le_diff {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    (TM : ∀ j, ReflRel (M j))
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x) (hpM1 : ∀ j, ∑ x : M j, pM j x = 1)
    (certQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    (hfM_nn : ∀ j ik e, 0 ≤ fM j ik e)
    {j₁ j₂ : Q} (h12 : j₁ ≠ j₂) (x₁ : M j₁) (x₂ : M j₂)
    (hnik : ¬ (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩) :
    ∑ e ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩,
        lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e ≤
      (pQ j₁ * pM j₁ x₁) * w ⟨j₂, x₂⟩ := by
  classical
  let W : Q → ℝ := fun j => ∑ x : M j, w ⟨j, x⟩
  have hW_nn : ∀ j, 0 ≤ W j := fun j => Finset.sum_nonneg fun _ _ => hw _
  have hW_zero : ∀ j, W j = 0 → ∀ x : M j, w ⟨j, x⟩ = 0 := fun j h0 x =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw ⟨j, y⟩)).mp h0 x (Finset.mem_univ x)
  have hnQ : ¬ TQ.rel j₁ j₂ := by simpa [lexTournament, h12] using hnik
  let S_A : Finset ((Σ j, M j) × (Σ j, M j)) :=
    ((univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.2 = j₂)).biUnion fun eQ =>
      Finset.univ.image fun xa : M eQ.1 => (⟨eQ.1, xa⟩, ⟨j₂, x₂⟩)
  let S_B : Finset ((Σ j, M j) × (Σ j, M j)) :=
    ((univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.1 = j₁)).biUnion fun eQ =>
      Finset.univ.image fun xb : M eQ.2 => (⟨j₁, x₁⟩, ⟨eQ.2, xb⟩)
  have hdisjAB : Disjoint S_A S_B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_biUnion.mp heA with ⟨eQA, _, himgA⟩
    rcases Finset.mem_image.mp himgA with ⟨xa, _, rfl⟩
    rcases Finset.mem_biUnion.mp heB with ⟨eQB, heQB, himgB⟩
    rcases Finset.mem_image.mp himgB with ⟨xb, _, hEq⟩
    have h2 : (⟨eQB.2, xb⟩ : Σ j, M j) = ⟨j₂, x₂⟩ := (Prod.mk.inj hEq).2
    have hj2 : eQB.2 = j₂ := congrArg Sigma.fst h2
    have heQB_gam := (Finset.mem_filter.mp heQB).1
    have heQB_1 := (Finset.mem_filter.mp heQB).2
    rcases univGamma_ext_split hTQ hnQ heQB_gam with ⟨_, ha1, _, _⟩ | ⟨_, hb2, _, _⟩
    · exact ha1 heQB_1
    · exact hb2 hj2
  have hsub_ext : univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ ⊆ S_A ∪ S_B := by
    intro e he
    rcases e with ⟨⟨ja, xa⟩, ⟨jb, xb⟩⟩
    have he' := (Finset.mem_filter.mp he).2
    have hjab : ja ≠ jb := fun h => by
      rcases h with rfl
      rcases he'.2.2 with ⟨h1a, hjb⟩ | ⟨hja, h2b⟩
      · have h2 : ja = j₂ := congrArg Sigma.fst hjb
        rcases h2 with rfl
        have h1a' : TQ.rel j₁ ja := by simpa [lexTournament, h12] using h1a
        exact hnQ h1a'
      · have h1 : ja = j₁ := congrArg Sigma.fst hja
        rcases h1 with rfl
        have h2b' : TQ.rel ja j₂ := by simpa [lexTournament, h12] using h2b
        exact hnQ h2b'
    have hnQba : ¬ TQ.rel jb ja := by
      simpa [lexTournament, Ne.symm hjab] using he'.2.1
    rcases he'.2.2 with ⟨h1a, hjb⟩ | ⟨hja, hb2⟩
    · have hjb_q : jb = j₂ := congrArg Sigma.fst hjb
      rcases hjb_q with rfl
      have hxb_eq : xb = x₂ := eq_of_heq (Sigma.mk.inj hjb).2
      rcases hxb_eq with rfl
      have ha1 : ja ≠ j₁ := fun h => by
        rcases h with rfl
        exact hnQba ((hTQ jb ja (Ne.symm h12)).mpr hnQ)
      have hT1a : TQ.rel j₁ ja := by simpa [lexTournament, ha1.symm] using h1a
      have hgamQ : (ja, jb) ∈ univGamma TQ.rel j₁ jb := by
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hjab, hnQba, Or.inl ⟨hT1a, trivial⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨(ja, jb), Finset.mem_filter.mpr ⟨hgamQ, rfl⟩,
          Finset.mem_image.mpr ⟨xa, Finset.mem_univ _, rfl⟩⟩)
    · have hja_q : ja = j₁ := congrArg Sigma.fst hja
      rcases hja_q with rfl
      have hxa_eq : xa = x₁ := eq_of_heq (Sigma.mk.inj hja).2
      rcases hxa_eq with rfl
      have hb2_ne : jb ≠ j₂ := fun h => by
        rcases h with rfl
        exact hnQba ((hTQ jb ja (Ne.symm h12)).mpr hnQ)
      have hTb2 : TQ.rel jb j₂ := by simpa [lexTournament, hb2_ne] using hb2
      have hgamQ : (ja, jb) ∈ univGamma TQ.rel ja j₂ := by
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hjab, hnQba, Or.inr hTb2⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(ja, jb), Finset.mem_filter.mpr ⟨hgamQ, rfl⟩,
          Finset.mem_image.mpr ⟨xb, Finset.mem_univ _, rfl⟩⟩)
  have h_nn : ∀ e : (Σ j, M j) × (Σ j, M j),
      0 ≤ lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e := fun e =>
    lexFlow_nonneg TQ TM hw hpQ0 hpM0 certQ.f_nonneg hfM_nn _ e
  have hsum_A :
      ∑ e ∈ S_A, lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e =
      (∑ eQ ∈ (univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.2 = j₂),
        certQ.f (j₁, j₂) eQ) * pM j₁ x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := by
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun eQ heQ => ?_
      have heQ' := Finset.mem_filter.mp heQ
      rcases eQ with ⟨ja, jb⟩
      simp only at heQ'
      rcases heQ' with ⟨hgamQ, hjb_eq⟩
      rcases hjb_eq with rfl
      rw [Finset.sum_image]
      · calc ∑ xa : M ja, lexFlow TQ TM w pQ pM certQ.f fM
              (⟨j₁, x₁⟩, ⟨jb, x₂⟩) (⟨ja, xa⟩, ⟨jb, x₂⟩)
            = ∑ xa : M ja, certQ.f (j₁, jb) (ja, jb) * pM j₁ x₁ * pM ja xa *
                (w ⟨jb, x₂⟩ * (W jb)⁻¹) := by
              refine Finset.sum_congr rfl fun xa _ => ?_
              rw [lexFlow_ext_typeA TQ TM w pQ pM certQ.f fM
                h12 hnQ hgamQ x₁ x₂ xa x₂]
              simp [W]
          _ = (certQ.f (j₁, jb) (ja, jb) * pM j₁ x₁ * (w ⟨jb, x₂⟩ * (W jb)⁻¹)) *
                ∑ xa : M ja, pM ja xa := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun xa _ => by ring
          _ = certQ.f (j₁, jb) (ja, jb) * pM j₁ x₁ * (w ⟨jb, x₂⟩ * (W jb)⁻¹) := by
              rw [hpM1 ja, mul_one]
      · intro x _ y _ hEq
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).1).2
    · intro eQ₁ heQ₁ eQ₂ heQ₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨xa₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨xa₂, _, hEq⟩
      have hj1 : eQ₁.1 = eQ₂.1 := (congrArg Sigma.fst (Prod.mk.inj hEq).1).symm
      have hj2 : eQ₁.2 = eQ₂.2 := (Finset.mem_filter.mp heQ₁).2.trans
        (Finset.mem_filter.mp heQ₂).2.symm
      exact hne (Prod.ext hj1 hj2)
  have hsum_B :
      ∑ e ∈ S_B, lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e ≤
      (∑ eQ ∈ (univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.1 = j₁),
        certQ.f (j₁, j₂) eQ) * pM j₁ x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := by
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun eQ heQ => ?_
      have heQ' := Finset.mem_filter.mp heQ
      rcases eQ with ⟨ja, jb⟩
      simp only at heQ'
      rcases heQ' with ⟨hgamQ, hja_eq⟩
      rcases hja_eq with rfl
      have hjb : jb ≠ j₂ := by
        rcases univGamma_ext_split hTQ hnQ hgamQ with ⟨_, ha1, _, _⟩ | ⟨_, hb2, _, _⟩
        · exact False.elim (ha1 rfl)
        · exact hb2
      rw [Finset.sum_image]
      · have hfrac_le : ∑ xb : M jb, w ⟨jb, xb⟩ * (W jb)⁻¹ ≤ 1 := by
          rw [← Finset.sum_mul]
          change W jb * (W jb)⁻¹ ≤ 1
          by_cases h0 : W jb = 0
          · simp [h0]
          · rw [mul_inv_cancel₀ h0]
        calc ∑ xb : M jb, lexFlow TQ TM w pQ pM certQ.f fM
              (⟨ja, x₁⟩, ⟨j₂, x₂⟩) (⟨ja, x₁⟩, ⟨jb, xb⟩)
            = ∑ xb : M jb, certQ.f (ja, j₂) (ja, jb) * pM ja x₁ *
                (w ⟨jb, xb⟩ * (W jb)⁻¹) * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := by
              refine Finset.sum_congr rfl fun xb _ => ?_
              rw [lexFlow_ext_typeB TQ TM w pQ pM certQ.f fM
                h12 hjb hnQ hgamQ x₁ x₂ x₁ xb]
              simp [W]
          _ = (certQ.f (ja, j₂) (ja, jb) * pM ja x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹)) *
                ∑ xb : M jb, w ⟨jb, xb⟩ * (W jb)⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun xb _ => by ring
          _ ≤ (certQ.f (ja, j₂) (ja, jb) * pM ja x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹)) * 1 :=
              mul_le_mul_of_nonneg_left hfrac_le (mul_nonneg
                (mul_nonneg (certQ.f_nonneg _ _) (hpM0 _ _))
                (mul_nonneg (hw _) (inv_nonneg.mpr (hW_nn _))))
          _ = certQ.f (ja, j₂) (ja, jb) * pM ja x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := mul_one _
      · intro x _ y _ hEq
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).2).2
    · intro eQ₁ heQ₁ eQ₂ heQ₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨xb₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨xb₂, _, hEq⟩
      have hj2 : eQ₁.2 = eQ₂.2 := (congrArg Sigma.fst (Prod.mk.inj hEq).2).symm
      have hj1 : eQ₁.1 = eQ₂.1 := (Finset.mem_filter.mp heQ₁).2.trans
        (Finset.mem_filter.mp heQ₂).2.symm
      exact hne (Prod.ext hj1 hj2)
  have hQ_part :
      (∑ eQ ∈ (univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.2 = j₂), certQ.f (j₁, j₂) eQ) +
      (∑ eQ ∈ (univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.1 = j₁), certQ.f (j₁, j₂) eQ) ≤
      ∑ eQ ∈ univGamma TQ.rel j₁ j₂, certQ.f (j₁, j₂) eQ := by
    have hdisjQ : Disjoint ((univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.2 = j₂))
        ((univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.1 = j₁)) := by
      rw [Finset.disjoint_left]
      intro eQ h1 h2
      rcases Finset.mem_filter.mp h1 with ⟨hgamQ, h2eq⟩
      have h1eq := (Finset.mem_filter.mp h2).2
      rcases univGamma_ext_split hTQ hnQ hgamQ with ⟨_, ha1, _, _⟩ | ⟨_, hb2, _, _⟩
      · exact ha1 h1eq
      · exact hb2 h2eq
    rw [← Finset.sum_union hdisjQ]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      fun _ _ _ => certQ.f_nonneg _ _
  calc ∑ e ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩,
          lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e
      ≤ ∑ e ∈ S_A ∪ S_B,
          lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ext fun e _ _ => h_nn e
    _ = (∑ e ∈ S_A, lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e) +
        ∑ e ∈ S_B, lexFlow TQ TM w pQ pM certQ.f fM (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e :=
        Finset.sum_union hdisjAB
    _ ≤ ((∑ eQ ∈ (univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.2 = j₂),
            certQ.f (j₁, j₂) eQ) +
          (∑ eQ ∈ (univGamma TQ.rel j₁ j₂).filter (fun eQ => eQ.1 = j₁),
            certQ.f (j₁, j₂) eQ)) *
          pM j₁ x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := by
        nlinarith [hsum_A, hsum_B]
    _ ≤ (∑ eQ ∈ univGamma TQ.rel j₁ j₂, certQ.f (j₁, j₂) eQ) *
          pM j₁ x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_part (hpM0 j₁ x₁))
          (mul_nonneg (hw _) (inv_nonneg.mpr (hW_nn j₂)))
    _ ≤ (pQ j₁ * W j₂) * pM j₁ x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (certQ.supply_le j₁ j₂ hnQ) (hpM0 j₁ x₁))
          (mul_nonneg (hw _) (inv_nonneg.mpr (hW_nn j₂)))
    _ = (pQ j₁ * pM j₁ x₁) * w ⟨j₂, x₂⟩ := by
        by_cases h0 : W j₂ = 0
        · have hw0 := hW_zero j₂ h0 x₂
          simp [h0, hw0]
        · calc (pQ j₁ * W j₂) * pM j₁ x₁ * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹)
              = (pQ j₁ * pM j₁ x₁) * w ⟨j₂, x₂⟩ * (W j₂ * (W j₂)⁻¹) := by ring
            _ = (pQ j₁ * pM j₁ x₁) * w ⟨j₂, x₂⟩ := by rw [mul_inv_cancel₀ h0, mul_one]

private lemma lexFlow_demand_ge_same {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x)
    {fQ : (Q × Q) → (Q × Q) → ℝ} (hfQ0 : ∀ a b, 0 ≤ fQ a b)
    (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    (hfM_nn : ∀ j ik e, 0 ≤ fM j ik e)
    (hfM_dem : ∀ j xa xb, xa ≠ xb → ¬ (TM j).rel xb xa → pQ j ≠ 0 →
      pM j xa * w ⟨j, xb⟩ ≤
        ∑ ik ∈ (nonArcs (TM j).rel).filter (fun ik => (xa, xb) ∈ univGamma (TM j).rel ik.1 ik.2),
          fM j ik (xa, xb))
    (ja : Q) (xa xb : M ja) (hxab : xa ≠ xb)
    (hnba : ¬ (lexTournament TQ TM).rel ⟨ja, xb⟩ ⟨ja, xa⟩) :
    (pQ ja * pM ja xa) * w ⟨ja, xb⟩ ≤
      ∑ ik ∈ (nonArcs (lexTournament TQ TM).rel).filter
          (fun ik => (⟨ja, xa⟩, ⟨ja, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2),
        lexFlow TQ TM w pQ pM fQ fM ik (⟨ja, xa⟩, ⟨ja, xb⟩) := by
  classical
  have hnM : ¬ (TM ja).rel xb xa := by simpa [lexTournament] using hnba
  have h_nn : ∀ ik : (Σ j, M j) × (Σ j, M j),
      0 ≤ lexFlow TQ TM w pQ pM fQ fM ik (⟨ja, xa⟩, ⟨ja, xb⟩) := fun ik =>
    lexFlow_nonneg TQ TM hw hpQ0 hpM0 hfQ0 hfM_nn ik _
  let S_int : Finset ((Σ j, M j) × (Σ j, M j)) :=
    ((nonArcs (TM ja).rel).filter (fun ikM => (xa, xb) ∈ univGamma (TM ja).rel ikM.1 ikM.2)).image
      fun ikM => (⟨ja, ikM.1⟩, ⟨ja, ikM.2⟩)
  have hsub : S_int ⊆ (nonArcs (lexTournament TQ TM).rel).filter
      (fun ik => (⟨ja, xa⟩, ⟨ja, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2) := by
    intro ik hik
    rcases Finset.mem_image.mp hik with ⟨⟨x₁, x₂⟩, hikM, rfl⟩
    rcases Finset.mem_filter.mp hikM with ⟨hnonM, hgamM⟩
    have hnM12 : ¬ (TM ja).rel x₁ x₂ := (Finset.mem_filter.mp hnonM).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simpa [lexTournament] using hnM12⟩, ?_⟩
    exact (univGamma_lex_iff_same TQ TM ja x₁ x₂ xa xb).mpr hgamM
  by_cases hpj : pQ ja = 0
  · have h0 : (pQ ja * pM ja xa) * w ⟨ja, xb⟩ = 0 := by simp [hpj]
    rw [h0]
    exact Finset.sum_nonneg fun ik _ => h_nn ik
  · calc (pQ ja * pM ja xa) * w ⟨ja, xb⟩
        = pQ ja * (pM ja xa * w ⟨ja, xb⟩) := by ring
      _ ≤ pQ ja * ∑ ikM ∈ (nonArcs (TM ja).rel).filter
            (fun ikM => (xa, xb) ∈ univGamma (TM ja).rel ikM.1 ikM.2),
            fM ja ikM (xa, xb) :=
          mul_le_mul_of_nonneg_left (hfM_dem ja xa xb hxab hnM hpj) (hpQ0 ja)
      _ = ∑ ikM ∈ (nonArcs (TM ja).rel).filter
            (fun ikM => (xa, xb) ∈ univGamma (TM ja).rel ikM.1 ikM.2),
            pQ ja * fM ja ikM (xa, xb) := by rw [Finset.mul_sum]
      _ = ∑ ik ∈ S_int, lexFlow TQ TM w pQ pM fQ fM
            ik (⟨ja, xa⟩, ⟨ja, xb⟩) := by
          symm
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun ikM _ => ?_
            exact lexFlow_same TQ TM w pQ pM fQ fM ja ikM.1 ikM.2 xa xb
          · intro i₁ _ i₂ _ hEq
            have h1 := (Prod.mk.inj hEq).1
            have h2 := (Prod.mk.inj hEq).2
            exact Prod.ext (eq_of_heq (Sigma.mk.inj h1).2) (eq_of_heq (Sigma.mk.inj h2).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ik _ _ => h_nn ik

private lemma lexFlow_demand_ge_diff {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    (TM : ∀ j, ReflRel (M j))
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x) (hpM1 : ∀ j, ∑ x : M j, pM j x = 1)
    (certQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    (hfM_nn : ∀ j ik e, 0 ≤ fM j ik e)
    {ja jb : Q} (hjab : ja ≠ jb) (xa : M ja) (xb : M jb)
    (hnba : ¬ (lexTournament TQ TM).rel ⟨jb, xb⟩ ⟨ja, xa⟩) :
    (pQ ja * pM ja xa) * w ⟨jb, xb⟩ ≤
      ∑ ik ∈ (nonArcs (lexTournament TQ TM).rel).filter
          (fun ik => (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2),
        lexFlow TQ TM w pQ pM certQ.f fM ik (⟨ja, xa⟩, ⟨jb, xb⟩) := by
  classical
  let W : Q → ℝ := fun j => ∑ x : M j, w ⟨j, x⟩
  have hW_nn : ∀ j, 0 ≤ W j := fun j => Finset.sum_nonneg fun _ _ => hw _
  have hW_zero : ∀ j, W j = 0 → ∀ x : M j, w ⟨j, x⟩ = 0 := fun j h0 x =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw ⟨j, y⟩)).mp h0 x (Finset.mem_univ x)
  have h_nn : ∀ ik : (Σ j, M j) × (Σ j, M j),
      0 ≤ lexFlow TQ TM w pQ pM certQ.f fM ik (⟨ja, xa⟩, ⟨jb, xb⟩) := fun ik =>
    lexFlow_nonneg TQ TM hw hpQ0 hpM0 certQ.f_nonneg hfM_nn ik _
  have hnQba : ¬ TQ.rel jb ja := by
    simpa [lexTournament, Ne.symm hjab] using hnba
  let S_A : Finset ((Σ j, M j) × (Σ j, M j)) :=
    ((nonArcs TQ.rel).filter (fun ikQ =>
        (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.2 = jb)).biUnion fun ikQ =>
      Finset.univ.image fun x₁ : M ikQ.1 => (⟨ikQ.1, x₁⟩, ⟨jb, xb⟩)
  let S_B : Finset ((Σ j, M j) × (Σ j, M j)) :=
    ((nonArcs TQ.rel).filter (fun ikQ =>
        (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.1 = ja)).biUnion fun ikQ =>
      Finset.univ.image fun x₂ : M ikQ.2 => (⟨ja, xa⟩, ⟨ikQ.2, x₂⟩)
  have hdisjAB : Disjoint S_A S_B := by
    rw [Finset.disjoint_left]
    intro ik hikA hikB
    rcases Finset.mem_biUnion.mp hikA with ⟨ikQA, hikQA, himgA⟩
    rcases Finset.mem_image.mp himgA with ⟨x₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp hikB with ⟨ikQB, _, himgB⟩
    rcases Finset.mem_image.mp himgB with ⟨x₂, _, hEq⟩
    have h1 : (⟨ja, xa⟩ : Σ j, M j) = ⟨ikQA.1, x₁⟩ := (Prod.mk.inj hEq).1
    have hj1 : ikQA.1 = ja := (congrArg Sigma.fst h1).symm
    have hikQA' := Finset.mem_filter.mp hikQA
    have hnQ12 : ¬ TQ.rel ikQA.1 ikQA.2 := (Finset.mem_filter.mp hikQA'.1).2
    rcases univGamma_ext_split hTQ hnQ12 hikQA'.2.1 with ⟨_, ha1, _, _⟩ | ⟨_, hb2, _, _⟩
    · exact ha1 hj1.symm
    · exact hb2 hikQA'.2.2.symm
  have hab : (⟨ja, xa⟩ : Σ j, M j) ≠ ⟨jb, xb⟩ := fun h => hjab (congrArg Sigma.fst h)
  have hsub_ext : S_A ∪ S_B ⊆ (nonArcs (lexTournament TQ TM).rel).filter
      (fun ik => (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2) := by
    intro ik hik
    rcases Finset.mem_union.mp hik with hikA | hikB
    · rcases Finset.mem_biUnion.mp hikA with ⟨⟨j₁, j₂⟩, hikQ, himg⟩
      rcases Finset.mem_image.mp himg with ⟨x₁, _, rfl⟩
      rcases Finset.mem_filter.mp hikQ with ⟨hnonQ, hgamQ, h2eq⟩
      simp only at h2eq
      rcases h2eq.symm with rfl
      have hnQ12 : ¬ TQ.rel j₁ jb := (Finset.mem_filter.mp hnonQ).2
      have hj1b : j₁ ≠ jb := fun h => hnQ12 (h ▸ TQ.refl jb)
      rcases univGamma_ext_split hTQ hnQ12 hgamQ with ⟨_, ha1, h1a, _⟩ | ⟨_, hb2, _, _⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          by simpa [lexTournament, hj1b] using hnQ12⟩, ?_⟩
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hab, hnba, Or.inl ⟨?_, trivial⟩⟩
        simpa [lexTournament, ha1.symm] using h1a
      · exact False.elim (hb2 rfl)
    · rcases Finset.mem_biUnion.mp hikB with ⟨⟨j₁, j₂⟩, hikQ, himg⟩
      rcases Finset.mem_image.mp himg with ⟨x₂, _, rfl⟩
      rcases Finset.mem_filter.mp hikQ with ⟨hnonQ, hgamQ, h1eq⟩
      simp only at h1eq
      rcases h1eq.symm with rfl
      have hnQ12 : ¬ TQ.rel ja j₂ := (Finset.mem_filter.mp hnonQ).2
      have hja2 : ja ≠ j₂ := fun h => hnQ12 (h ▸ TQ.refl ja)
      rcases univGamma_ext_split hTQ hnQ12 hgamQ with ⟨_, ha1, _, _⟩ | ⟨_, hb2, hb2_rel, _⟩
      · exact False.elim (ha1 rfl)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          by simpa [lexTournament, hja2] using hnQ12⟩, ?_⟩
        simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hab, hnba, Or.inr ?_⟩
        simpa [lexTournament, hb2] using hb2_rel
  have hsum_A :
      ∑ ik ∈ S_A, lexFlow TQ TM w pQ pM certQ.f fM ik (⟨ja, xa⟩, ⟨jb, xb⟩) =
      (∑ ikQ ∈ (nonArcs TQ.rel).filter
          (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.2 = jb),
        certQ.f ikQ (ja, jb)) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹) := by
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ikQ hikQ => ?_
      rcases Finset.mem_filter.mp hikQ with ⟨hnonQ, hgamQ, h2eq⟩
      rcases ikQ with ⟨j₁, j₂⟩
      simp only at h2eq
      rcases h2eq.symm with rfl
      have hnQ1b : ¬ TQ.rel j₁ jb := (Finset.mem_filter.mp hnonQ).2
      have hj1b : j₁ ≠ jb := fun h => hnQ1b (h ▸ TQ.refl jb)
      rw [Finset.sum_image]
      · calc ∑ x₁ : M j₁, lexFlow TQ TM w pQ pM certQ.f fM
              (⟨j₁, x₁⟩, ⟨jb, xb⟩) (⟨ja, xa⟩, ⟨jb, xb⟩)
            = ∑ x₁ : M j₁, certQ.f (j₁, jb) (ja, jb) * pM j₁ x₁ * pM ja xa *
                (w ⟨jb, xb⟩ * (W jb)⁻¹) := by
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [lexFlow_ext_typeA TQ TM w pQ pM certQ.f fM
                hj1b hnQ1b hgamQ x₁ xb xa xb]
              simp [W]
          _ = (certQ.f (j₁, jb) (ja, jb) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹)) *
                ∑ x₁ : M j₁, pM j₁ x₁ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₁ _ => by ring
          _ = certQ.f (j₁, jb) (ja, jb) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹) := by
              rw [hpM1 j₁, mul_one]
      · intro x _ y _ hEq
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).1).2
    · intro ik₁ hik₁ ik₂ hik₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ik he1 he2
      rcases Finset.mem_image.mp he1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨x₂, _, hEq⟩
      have hj1 : ik₁.1 = ik₂.1 := (congrArg Sigma.fst (Prod.mk.inj hEq).1).symm
      have hj2 : ik₁.2 = ik₂.2 := (Finset.mem_filter.mp hik₁).2.2.trans
        (Finset.mem_filter.mp hik₂).2.2.symm
      exact hne (Prod.ext hj1 hj2)
  have hsum_B :
      ∑ ik ∈ S_B, lexFlow TQ TM w pQ pM certQ.f fM ik (⟨ja, xa⟩, ⟨jb, xb⟩) =
      (∑ ikQ ∈ (nonArcs TQ.rel).filter
          (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.1 = ja),
        certQ.f ikQ (ja, jb)) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹) := by
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ikQ hikQ => ?_
      rcases Finset.mem_filter.mp hikQ with ⟨hnonQ, hgamQ, h1eq⟩
      rcases ikQ with ⟨j₁, j₂⟩
      simp only at h1eq
      rcases h1eq.symm with rfl
      have hnQa2 : ¬ TQ.rel ja j₂ := (Finset.mem_filter.mp hnonQ).2
      have hja2 : ja ≠ j₂ := fun h => hnQa2 (h ▸ TQ.refl ja)
      have hjb2 : jb ≠ j₂ := by
        rcases univGamma_ext_split hTQ hnQa2 hgamQ with ⟨_, ha1, _, _⟩ | ⟨_, hb2, _, _⟩
        · exact False.elim (ha1 rfl)
        · exact hb2
      rw [Finset.sum_image]
      · calc ∑ x₂ : M j₂, lexFlow TQ TM w pQ pM certQ.f fM
              (⟨ja, xa⟩, ⟨j₂, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩)
            = ∑ x₂ : M j₂, certQ.f (ja, j₂) (ja, jb) * pM ja xa *
                (w ⟨jb, xb⟩ * (W jb)⁻¹) * (w ⟨j₂, x₂⟩ * (W j₂)⁻¹) := by
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [lexFlow_ext_typeB TQ TM w pQ pM certQ.f fM
                hja2 hjb2 hnQa2 hgamQ xa x₂ xa xb]
              simp [W]
          _ = (certQ.f (ja, j₂) (ja, jb) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹)) *
                (W j₂ * (W j₂)⁻¹) := by
              change _ = _ * ((∑ x₂ : M j₂, w ⟨j₂, x₂⟩) * (W j₂)⁻¹)
              rw [Finset.sum_mul, Finset.mul_sum]
          _ = certQ.f (ja, j₂) (ja, jb) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹) := by
              by_cases h0 : W j₂ = 0
              · have hsup := certQ.supply_le ja j₂ hnQa2
                change _ ≤ pQ ja * W j₂ at hsup
                rw [h0, mul_zero] at hsup
                have hle_f := Finset.single_le_sum (f := fun e => certQ.f (ja, j₂) e)
                  (fun e _ => certQ.f_nonneg _ e) hgamQ
                have hf0 : certQ.f (ja, j₂) (ja, jb) = 0 :=
                  le_antisymm (le_trans hle_f hsup) (certQ.f_nonneg _ _)
                simp [h0, hf0]
              · rw [mul_inv_cancel₀ h0, mul_one]
      · intro x _ y _ hEq
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).2).2
    · intro ik₁ hik₁ ik₂ hik₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ik he1 he2
      rcases Finset.mem_image.mp he1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨x₂, _, hEq⟩
      have hj2 : ik₁.2 = ik₂.2 := (congrArg Sigma.fst (Prod.mk.inj hEq).2).symm
      have hj1 : ik₁.1 = ik₂.1 := (Finset.mem_filter.mp hik₁).2.2.trans
        (Finset.mem_filter.mp hik₂).2.2.symm
      exact hne (Prod.ext hj1 hj2)
  have hQ_part :
      (∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
        certQ.f ikQ (ja, jb)) =
      (∑ ikQ ∈ (nonArcs TQ.rel).filter
          (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.2 = jb),
        certQ.f ikQ (ja, jb)) +
      (∑ ikQ ∈ (nonArcs TQ.rel).filter
          (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.1 = ja),
        certQ.f ikQ (ja, jb)) := by
    have hdisjQ : Disjoint
        ((nonArcs TQ.rel).filter
          (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.2 = jb))
        ((nonArcs TQ.rel).filter
          (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2 ∧ ikQ.1 = ja)) := by
      rw [Finset.disjoint_left]
      intro ikQ h1 h2
      rcases Finset.mem_filter.mp h1 with ⟨hnonQ, hgamQ, h2eq⟩
      have h1eq := (Finset.mem_filter.mp h2).2.2
      have hnQ12 : ¬ TQ.rel ikQ.1 ikQ.2 := (Finset.mem_filter.mp hnonQ).2
      rcases univGamma_ext_split hTQ hnQ12 hgamQ with ⟨_, ha1, _, _⟩ | ⟨_, hb2, _, _⟩
      · exact ha1 h1eq.symm
      · exact hb2 h2eq.symm
    rw [← Finset.sum_union hdisjQ]
    congr 1
    ext ikQ
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hnonQ, hgamQ⟩
      have hnQ12 : ¬ TQ.rel ikQ.1 ikQ.2 := (Finset.mem_filter.mp hnonQ).2
      rcases univGamma_ext_split hTQ hnQ12 hgamQ with ⟨h2eq, _, _, _⟩ | ⟨h1eq, _, _, _⟩
      · exact Or.inl ⟨hnonQ, hgamQ, h2eq.symm⟩
      · exact Or.inr ⟨hnonQ, hgamQ, h1eq.symm⟩
    · rintro (⟨hnonQ, hgamQ, _⟩ | ⟨hnonQ, hgamQ, _⟩) <;> exact ⟨hnonQ, hgamQ⟩
  calc (pQ ja * pM ja xa) * w ⟨jb, xb⟩
      ≤ (pQ ja * W jb) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹) := by
        by_cases h0 : W jb = 0
        · have hw0 := hW_zero jb h0 xb
          simp [h0, hw0]
        · apply le_of_eq
          calc (pQ ja * pM ja xa) * w ⟨jb, xb⟩
              = (pQ ja * pM ja xa) * w ⟨jb, xb⟩ * (W jb * (W jb)⁻¹) := by
                rw [mul_inv_cancel₀ h0, mul_one]
            _ = (pQ ja * W jb) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹) := by ring
    _ ≤ (∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
          certQ.f ikQ (ja, jb)) * pM ja xa * (w ⟨jb, xb⟩ * (W jb)⁻¹) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (certQ.demand_ge ja jb hjab hnQba) (hpM0 ja xa))
          (mul_nonneg (hw _) (inv_nonneg.mpr (hW_nn jb)))
    _ = (∑ ik ∈ S_A, lexFlow TQ TM w pQ pM certQ.f fM ik (⟨ja, xa⟩, ⟨jb, xb⟩)) +
        ∑ ik ∈ S_B, lexFlow TQ TM w pQ pM certQ.f fM ik (⟨ja, xa⟩, ⟨jb, xb⟩) := by
        rw [hQ_part, hsum_A, hsum_B]; ring
    _ = ∑ ik ∈ S_A ∪ S_B, lexFlow TQ TM w pQ pM certQ.f fM
          ik (⟨ja, xa⟩, ⟨jb, xb⟩) := (Finset.sum_union hdisjAB).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_ext fun ik _ _ => h_nn ik

private noncomputable def hallFlowCert_lexProduct_core {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    {TM : ∀ j, ReflRel (M j)}
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x) (hpM1 : ∀ j, ∑ x : M j, pM j x = 1)
    (certQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (fM : ∀ j, (M j × M j) → (M j × M j) → ℝ)
    (hfM_nn : ∀ j ik e, 0 ≤ fM j ik e)
    (hfM_sup : ∀ j x₁ x₂, ¬ (TM j).rel x₁ x₂ → pQ j ≠ 0 →
      ∑ e ∈ univGamma (TM j).rel x₁ x₂, fM j (x₁, x₂) e ≤ pM j x₁ * w ⟨j, x₂⟩)
    (hfM_dem : ∀ j xa xb, xa ≠ xb → ¬ (TM j).rel xb xa → pQ j ≠ 0 →
      pM j xa * w ⟨j, xb⟩ ≤
        ∑ ik ∈ (nonArcs (TM j).rel).filter (fun ik => (xa, xb) ∈ univGamma (TM j).rel ik.1 ik.2),
          fM j ik (xa, xb)) :
    HallFlowCert (lexTournament TQ TM) w (fun x => pQ x.1 * pM x.1 x.2) where
  f := lexFlow TQ TM w pQ pM certQ.f fM
  f_nonneg := lexFlow_nonneg TQ TM hw hpQ0 hpM0 certQ.f_nonneg hfM_nn
  supply_le := by
    rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ hnik
    by_cases h12 : j₁ = j₂
    · rcases h12 with rfl
      exact lexFlow_supply_le_same TQ TM hw hpQ0 hpM0 certQ.f_nonneg fM hfM_nn hfM_sup
        j₁ x₁ x₂ hnik
    · exact lexFlow_supply_le_diff hTQ TM hw hpQ0 hpM0 hpM1 certQ fM hfM_nn h12 x₁ x₂ hnik
  demand_ge := by
    rintro ⟨ja, xa⟩ ⟨jb, xb⟩ hab hnba
    by_cases hjab : ja = jb
    · rcases hjab with rfl
      have hxab : xa ≠ xb := fun h => hab (by rw [h])
      exact lexFlow_demand_ge_same TQ TM hw hpQ0 hpM0 certQ.f_nonneg fM hfM_nn hfM_dem
        ja xa xb hxab hnba
    · exact lexFlow_demand_ge_diff hTQ TM hw hpQ0 hpM0 hpM1 certQ fM hfM_nn hjab xa xb hnba

/-- **Theorem 2A (`hallFlowCert_lexProduct_closure`):**
Bilinear Type-1/Type-2 tensor lift for FULL `HallFlowCert` (with NO `Euler-factT2` restriction):
any `HallFlowCert TQ W pQ` and per-module `HallFlowCert (TM j) w_j (pM j)` lift to a
`HallFlowCert (lexTournament TQ TM) w (pQ ⊗ pM)`. -/
noncomputable def hallFlowCert_lexProduct_closure {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    {TM : ∀ j, ReflRel (M j)}
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x) (hpM1 : ∀ j, ∑ x : M j, pM j x = 1)
    (certQ : HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ)
    (certM : ∀ j, HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pM j)) :
    HallFlowCert (lexTournament TQ TM) w (fun x => pQ x.1 * pM x.1 x.2) :=
  hallFlowCert_lexProduct_core hTQ hw hpQ0 hpM0 hpM1 certQ (fun j => (certM j).f)
    (fun j => (certM j).f_nonneg)
    (fun j x₁ x₂ hn _ => (certM j).supply_le x₁ x₂ hn)
    (fun j xa xb hxab hn _ => (certM j).demand_ge xa xb hxab hn)

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.hallFlowCert_lexProduct_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_lexProduct_closure

/-- **Theorem 2B(1) (`hallFlowCert_quotient_zero_leakage`):**
Zero cross-scale leakage in `lexTournament TQ TM`:
internal non-arcs never cover external compatible edges, and external non-arcs never cover
internal compatible edges. -/
theorem hallFlowCert_quotient_zero_leakage {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    {ik e : (Σ j, M j) × (Σ j, M j)}
    (hnik : ¬ (lexTournament TQ TM).rel ik.1 ik.2)
    (he : e ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2) :
    (ik.1.1 = ik.2.1 → e.1.1 = ik.1.1 ∧ e.2.1 = ik.1.1) ∧
    (e.1.1 = e.2.1 → ik.1.1 = e.1.1 ∧ ik.2.1 = e.1.1) := by
  classical
  have he' := (Finset.mem_filter.mp he).2
  constructor
  · intro h12
    rcases he'.2.2 with ⟨h1a, h2b⟩ | ⟨h1a, h2b⟩
    · have hjb : e.2.1 = ik.1.1 := (congrArg Sigma.fst h2b).trans h12.symm
      by_cases hja : e.1.1 = ik.1.1
      · exact ⟨hja, hjb⟩
      · exfalso
        have hba' : ik.1.1 ≠ e.1.1 := Ne.symm hja
        have hT1a : TQ.rel ik.1.1 e.1.1 := by
          simpa [lexTournament, hba'] using h1a
        have hTba : (lexTournament TQ TM).rel e.2 e.1 := by
          simpa [lexTournament, hba', hjb] using hT1a
        exact he'.2.1 hTba
    · have hja : e.1.1 = ik.1.1 := congrArg Sigma.fst h1a
      by_cases hjb : e.2.1 = ik.1.1
      · exact ⟨hja, hjb⟩
      · exfalso
        have hba' : e.2.1 ≠ ik.2.1 := fun h => hjb (h.trans h12.symm)
        have hTb2 : TQ.rel e.2.1 ik.2.1 := by
          simpa [lexTournament, hba'] using h2b
        have hTba : (lexTournament TQ TM).rel e.2 e.1 := by
          simpa [lexTournament, hba', hja, h12] using hTb2
        exact he'.2.1 hTba
  · intro hab
    by_cases h12 : ik.1.1 = ik.2.1
    · rcases he'.2.2 with ⟨h1a, h2b⟩ | ⟨h1a, h2b⟩
      · have hjb : e.2.1 = ik.1.1 := (congrArg Sigma.fst h2b).trans h12.symm
        exact ⟨(hab.trans hjb).symm, h12.symm.trans (hab.trans hjb).symm⟩
      · have hja : e.1.1 = ik.1.1 := congrArg Sigma.fst h1a
        exact ⟨hja.symm, h12.symm.trans hja.symm⟩
    · exfalso
      have hnQ : ¬ TQ.rel ik.1.1 ik.2.1 := by
        simpa [lexTournament, h12] using hnik
      rcases he'.2.2 with ⟨h1a, h2b⟩ | ⟨h1a, h2b⟩
      · have hjb : e.2.1 = ik.2.1 := congrArg Sigma.fst h2b
        have hja : e.1.1 = ik.2.1 := hab.trans hjb
        have hT1a : TQ.rel ik.1.1 ik.2.1 := by
          simpa [lexTournament, h12, hja] using h1a
        exact hnQ hT1a
      · have hja : e.1.1 = ik.1.1 := congrArg Sigma.fst h1a
        have hjb : e.2.1 = ik.1.1 := hab.symm.trans hja
        have hTb2 : TQ.rel ik.1.1 ik.2.1 := by
          simpa [lexTournament, h12, hjb] using h2b
        exact hnQ hTb2

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.hallFlowCert_quotient_zero_leakage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_quotient_zero_leakage

private lemma univGamma_lex_proj_ext {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    {j₁ j₂ ja jb : Q} {x₁ : M j₁} {x₂ : M j₂} {xa : M ja} {xb : M jb}
    (h12 : j₁ ≠ j₂) (hnQ : ¬ TQ.rel j₁ j₂)
    (he : (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩) :
    (ja, jb) ∈ univGamma TQ.rel j₁ j₂ := by
  classical
  have he' := (Finset.mem_filter.mp he).2
  have hjab : ja ≠ jb := fun h => by
    rcases h with rfl
    rcases he'.2.2 with ⟨h1a, h2b⟩ | ⟨h1a, h2b⟩
    · have h2 : ja = j₂ := congrArg Sigma.fst h2b
      rcases h2 with rfl
      exact hnQ (by simpa [lexTournament, h12] using h1a)
    · have h1 : ja = j₁ := congrArg Sigma.fst h1a
      rcases h1 with rfl
      exact hnQ (by simpa [lexTournament, h12] using h2b)
  have hnQba : ¬ TQ.rel jb ja := by
    simpa [lexTournament, Ne.symm hjab] using he'.2.1
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  refine ⟨hjab, hnQba, ?_⟩
  rcases he'.2.2 with ⟨h1a, h2b⟩ | ⟨h1a, h2b⟩
  · have hjb : jb = j₂ := congrArg Sigma.fst h2b
    refine Or.inl ⟨?_, hjb⟩
    by_cases hja1 : j₁ = ja
    · subst hja1; exact TQ.refl j₁
    · simpa [lexTournament, hja1] using h1a
  · have hja : ja = j₁ := congrArg Sigma.fst h1a
    refine Or.inr ⟨hja, ?_⟩
    by_cases hjb2 : jb = j₂
    · subst hjb2; exact TQ.refl jb
    · simpa [lexTournament, hjb2] using h2b

private lemma sum_sigma_pair_image_eq {Q : Type*} [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (S : Finset (Q × Q)) (T : Finset ((Σ j, M j) × (Σ j, M j)))
    (g : ((Σ j, M j) × (Σ j, M j)) → ℝ)
    (hsub : ∀ e ∈ T, ∃ eQ ∈ S, ∃ xa : M eQ.1, ∃ xb : M eQ.2,
      e = (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩)) :
    (∑ eQ ∈ S, ∑ xa : M eQ.1, ∑ xb : M eQ.2,
      if (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) ∈ T then g (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) else 0) =
    ∑ e ∈ T, g e := by
  let P : Finset (Σ eQ : Q × Q, M eQ.1 × M eQ.2) := S.sigma fun _ => Finset.univ
  let inj : (Σ eQ : Q × Q, M eQ.1 × M eQ.2) → (Σ j, M j) × (Σ j, M j) :=
    fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
  have hinj : ∀ a ∈ P, ∀ b ∈ P, inj a = inj b → a = b := by
    rintro ⟨⟨a1, a2⟩, ⟨xa1, xa2⟩⟩ _ ⟨⟨b1, b2⟩, ⟨xb1, xb2⟩⟩ _ hEq
    have h1 := (Prod.mk.inj hEq).1
    have h2 := (Prod.mk.inj hEq).2
    have h1f : a1 = b1 := congrArg Sigma.fst h1
    have h2f : a2 = b2 := congrArg Sigma.fst h2
    rcases h1f with rfl
    rcases h2f with rfl
    have hx1 : xa1 = xb1 := eq_of_heq (Sigma.mk.inj h1).2
    have hx2 : xa2 = xb2 := eq_of_heq (Sigma.mk.inj h2).2
    rcases hx1 with rfl
    rcases hx2 with rfl
    rfl
  have hsub' : T ⊆ P.image inj := by
    intro e he
    rcases hsub e he with ⟨eQ, heQ, xa, xb, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨eQ, (xa, xb)⟩, Finset.mem_sigma.mpr ⟨heQ, Finset.mem_univ _⟩, rfl⟩
  let hfn : (Σ eQ : Q × Q, M eQ.1 × M eQ.2) → ℝ :=
    fun z => if inj z ∈ T then g (inj z) else 0
  calc ∑ eQ ∈ S, ∑ xa : M eQ.1, ∑ xb : M eQ.2,
        (if (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) ∈ T then g (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) else 0)
      = ∑ eQ ∈ S, ∑ ab ∈ (Finset.univ : Finset (M eQ.1 × M eQ.2)), hfn ⟨eQ, ab⟩ := by
        refine Finset.sum_congr rfl fun eQ _ =>
          (Fintype.sum_prod_type (fun ab : M eQ.1 × M eQ.2 => hfn ⟨eQ, ab⟩)).symm
    _ = ∑ z ∈ P, hfn z := (Finset.sum_sigma S (fun _ => Finset.univ) hfn).symm
    _ = ∑ e ∈ P.image inj, if e ∈ T then g e else 0 :=
        (Finset.sum_image (f := fun e => if e ∈ T then g e else 0) hinj).symm
    _ = ∑ e ∈ P.image inj ∩ T, g e := by rw [Finset.sum_ite_mem, Finset.inter_comm]
    _ = ∑ e ∈ T, g e := by rw [Finset.inter_eq_right.mpr hsub']

private lemma mem_nonArcs_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (p : V × V) : p ∈ nonArcs A ↔ ¬ A p.1 p.2 := by
  classical
  simp [nonArcs]

private noncomputable def quotientProjFlow {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    {w p : (Σ j, M j) → ℝ} (cert : HallFlowCert (lexTournament TQ TM) w p)
    (ikQ eQ : Q × Q) : ℝ :=
  ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2, ∑ xa : M eQ.1, ∑ xb : M eQ.2,
    if (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) ∈
        univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩ then
      cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩)
    else 0

private lemma quotientProjFlow_nonneg {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    (TQ : ReflRel Q) (TM : ∀ j, ReflRel (M j))
    {w p : (Σ j, M j) → ℝ} (cert : HallFlowCert (lexTournament TQ TM) w p)
    (ikQ eQ : Q × Q) : 0 ≤ quotientProjFlow TQ TM cert ikQ eQ := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  split_ifs
  · exact cert.f_nonneg _ _
  · exact le_rfl

private lemma quotient_proj_supply_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    {w p : (Σ j, M j) → ℝ} (cert : HallFlowCert (lexTournament TQ TM) w p)
    {j₁ j₂ : Q} (hnQ : ¬ TQ.rel j₁ j₂) :
    ∑ eQ ∈ univGamma TQ.rel j₁ j₂, quotientProjFlow TQ TM cert (j₁, j₂) eQ ≤
      (∑ x₁ : M j₁, p ⟨j₁, x₁⟩) * ∑ x₂ : M j₂, w ⟨j₂, x₂⟩ := by
  have hj12 : j₁ ≠ j₂ := fun h => hnQ (h ▸ TQ.refl j₁)
  have hnik : ∀ x₁ : M j₁, ∀ x₂ : M j₂,
      ¬ (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ := fun x₁ x₂ => by
    simpa [lexTournament, hj12] using hnQ
  have hrow : ∀ x₁ : M j₁, ∀ x₂ : M j₂,
      ∑ eQ ∈ univGamma TQ.rel j₁ j₂, ∑ xa : M eQ.1, ∑ xb : M eQ.2,
        (if (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) ∈
            univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ then
          cert.f (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩)
        else 0) =
      ∑ e ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩,
        cert.f (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e := by
    intro x₁ x₂
    refine sum_sigma_pair_image_eq (univGamma TQ.rel j₁ j₂)
      (univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩)
      (fun e => cert.f (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e) ?_
    rintro ⟨⟨ja, xa⟩, ⟨jb, xb⟩⟩ he
    exact ⟨(ja, jb), univGamma_lex_proj_ext hj12 hnQ he, xa, xb, rfl⟩
  calc ∑ eQ ∈ univGamma TQ.rel j₁ j₂, quotientProjFlow TQ TM cert (j₁, j₂) eQ
      = ∑ eQ ∈ univGamma TQ.rel j₁ j₂, ∑ x₁ : M j₁, ∑ x₂ : M j₂, ∑ xa : M eQ.1, ∑ xb : M eQ.2,
          (if (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) ∈
              univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ then
            cert.f (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) else 0) := rfl
    _ = ∑ x₁ : M j₁, ∑ x₂ : M j₂, ∑ eQ ∈ univGamma TQ.rel j₁ j₂,
          ∑ xa : M eQ.1, ∑ xb : M eQ.2,
            (if (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) ∈
                univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ then
              cert.f (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) (⟨eQ.1, xa⟩, ⟨eQ.2, xb⟩) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x₁ : M j₁, ∑ x₂ : M j₂,
          ∑ e ∈ univGamma (lexTournament TQ TM).rel ⟨j₁, x₁⟩ ⟨j₂, x₂⟩,
            cert.f (⟨j₁, x₁⟩, ⟨j₂, x₂⟩) e := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => hrow x₁ x₂
    _ ≤ ∑ x₁ : M j₁, ∑ x₂ : M j₂, p ⟨j₁, x₁⟩ * w ⟨j₂, x₂⟩ :=
        Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
          cert.supply_le ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ (hnik x₁ x₂)
    _ = (∑ x₁ : M j₁, p ⟨j₁, x₁⟩) * ∑ x₂ : M j₂, w ⟨j₂, x₂⟩ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => (Finset.mul_sum _ _ _).symm

private lemma quotient_proj_demand_ge {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    {w p : (Σ j, M j) → ℝ} (cert : HallFlowCert (lexTournament TQ TM) w p)
    {ja jb : Q} (hjab : ja ≠ jb) (hnQba : ¬ TQ.rel jb ja) :
    (∑ xa : M ja, p ⟨ja, xa⟩) * (∑ xb : M jb, w ⟨jb, xb⟩) ≤
      ∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
        quotientProjFlow TQ TM cert ikQ (ja, jb) := by
  have hnTba : ∀ xa : M ja, ∀ xb : M jb,
      ¬ (lexTournament TQ TM).rel ⟨jb, xb⟩ ⟨ja, xa⟩ := fun xa xb => by
    simpa [lexTournament, Ne.symm hjab] using hnQba
  have hdem_sum :
      (∑ xa : M ja, p ⟨ja, xa⟩) * ∑ xb : M jb, w ⟨jb, xb⟩ ≤
        ∑ xa : M ja, ∑ xb : M jb,
          ∑ ik ∈ (nonArcs (lexTournament TQ TM).rel).filter
              (fun ik => (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2),
            cert.f ik (⟨ja, xa⟩, ⟨jb, xb⟩) := by
    calc (∑ xa : M ja, p ⟨ja, xa⟩) * ∑ xb : M jb, w ⟨jb, xb⟩
        = ∑ xa : M ja, ∑ xb : M jb, p ⟨ja, xa⟩ * w ⟨jb, xb⟩ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun xa _ => Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun xa _ => Finset.sum_le_sum fun xb _ =>
          cert.demand_ge ⟨ja, xa⟩ ⟨jb, xb⟩ (fun h => hjab (congrArg Sigma.fst h)) (hnTba xa xb)
  refine le_trans hdem_sum ?_
  have h_inner : ∀ xa : M ja, ∀ xb : M jb,
      ∑ ik ∈ (nonArcs (lexTournament TQ TM).rel).filter
          (fun ik => (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2),
        cert.f ik (⟨ja, xa⟩, ⟨jb, xb⟩) =
      ∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
        ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2,
          (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈
              univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩ then
            cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩)
          else 0) := by
    intro xa xb
    let T_ab := (nonArcs (lexTournament TQ TM).rel).filter
      (fun ik => (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2)
    have hrewrite :
        (∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
          ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2,
            (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈
                univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩ then
              cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0)) =
        ∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
          ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2,
            (if (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) ∈ T_ab then
              cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) := by
      refine Finset.sum_congr rfl fun ikQ hikQ => Finset.sum_congr rfl fun x₁ _ =>
        Finset.sum_congr rfl fun x₂ _ => ?_
      have hnQ : ¬ TQ.rel ikQ.1 ikQ.2 :=
        (mem_nonArcs_iff TQ.rel ikQ).mp (Finset.mem_filter.mp hikQ).1
      have hne : ikQ.1 ≠ ikQ.2 := fun h => hnQ (h ▸ TQ.refl ikQ.1)
      have hnik : ¬ (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩ := by
        simpa [lexTournament, hne] using hnQ
      have hmem : (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) ∈ nonArcs (lexTournament TQ TM).rel :=
        (mem_nonArcs_iff (lexTournament TQ TM).rel _).mpr hnik
      have hiff : (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) ∈ T_ab ↔
          (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩ := by
        simp [T_ab, hmem]
      by_cases h : (⟨ja, xa⟩, ⟨jb, xb⟩) ∈
          univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    rw [hrewrite]
    symm
    refine sum_sigma_pair_image_eq
      ((nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2))
      T_ab (fun ik => cert.f ik (⟨ja, xa⟩, ⟨jb, xb⟩)) ?_
    intro ik hik
    rcases Finset.mem_filter.mp hik with ⟨hnonT, hgamT⟩
    have hnik : ¬ (lexTournament TQ TM).rel ik.1 ik.2 :=
      (mem_nonArcs_iff (lexTournament TQ TM).rel ik).mp hnonT
    rcases ik with ⟨⟨j₁, x₁⟩, ⟨j₂, x₂⟩⟩
    have hj12 : j₁ ≠ j₂ := fun h => by
      have hleak := (hallFlowCert_quotient_zero_leakage hnik hgamT).1 h
      exact hjab (hleak.1.trans hleak.2.symm)
    have hnQ12 : ¬ TQ.rel j₁ j₂ := by simpa [lexTournament, hj12] using hnik
    have hgamQ := univGamma_lex_proj_ext hj12 hnQ12 hgamT
    exact ⟨(j₁, j₂), Finset.mem_filter.mpr
      ⟨(mem_nonArcs_iff TQ.rel (j₁, j₂)).mpr hnQ12, hgamQ⟩, x₁, x₂, rfl⟩
  apply le_of_eq
  calc ∑ xa : M ja, ∑ xb : M jb, ∑ ik ∈ (nonArcs (lexTournament TQ TM).rel).filter
          (fun ik => (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2),
          cert.f ik (⟨ja, xa⟩, ⟨jb, xb⟩)
      = ∑ xa : M ja, ∑ xb : M jb, ∑ ikQ ∈ (nonArcs TQ.rel).filter
          (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
          ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2,
            (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩
              then cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) := by
        refine Finset.sum_congr rfl fun xa _ => Finset.sum_congr rfl fun xb _ => h_inner xa xb
    _ = ∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
          ∑ xa : M ja, ∑ xb : M jb, ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2,
            (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩
              then cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) := by
        calc ∑ xa : M ja, ∑ xb : M jb, ∑ ikQ ∈ (nonArcs TQ.rel).filter
                (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
                ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2,
                  (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈
                      univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩
                    then cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0)
            = ∑ xa : M ja, ∑ ikQ ∈ (nonArcs TQ.rel).filter
                (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
                ∑ xb : M jb, ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2,
                  (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈
                      univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩
                    then cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) :=
              Finset.sum_congr rfl fun xa _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ ikQ ∈ (nonArcs TQ.rel).filter (fun ikQ => (ja, jb) ∈ univGamma TQ.rel ikQ.1 ikQ.2),
          ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2, ∑ xa : M ja, ∑ xb : M jb,
            (if (⟨ja, xa⟩, ⟨jb, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ⟨ikQ.1, x₁⟩ ⟨ikQ.2, x₂⟩
              then cert.f (⟨ikQ.1, x₁⟩, ⟨ikQ.2, x₂⟩) (⟨ja, xa⟩, ⟨jb, xb⟩) else 0) := by
        refine Finset.sum_congr rfl fun ikQ _ => ?_
        calc ∑ xa : M ja, ∑ xb : M jb, ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2, _
            = ∑ xa : M ja, ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2, ∑ xb : M jb, _ := by
              refine Finset.sum_congr rfl fun xa _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
          _ = ∑ x₁ : M ikQ.1, ∑ xa : M ja, ∑ x₂ : M ikQ.2, ∑ xb : M jb, _ := Finset.sum_comm
          _ = ∑ x₁ : M ikQ.1, ∑ x₂ : M ikQ.2, ∑ xa : M ja, ∑ xb : M jb, _ := by
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm

private lemma quotient_fiber_supply_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    {w p : (Σ j, M j) → ℝ} (cert : HallFlowCert (lexTournament TQ TM) w p)
    (j : Q) {x₁ x₂ : M j} (hnM : ¬ (TM j).rel x₁ x₂) :
    ∑ eM ∈ univGamma (TM j).rel x₁ x₂,
        cert.f (⟨j, x₁⟩, ⟨j, x₂⟩) (⟨j, eM.1⟩, ⟨j, eM.2⟩) ≤
      p ⟨j, x₁⟩ * w ⟨j, x₂⟩ := by
  have hnT : ¬ (lexTournament TQ TM).rel ⟨j, x₁⟩ ⟨j, x₂⟩ := by
    simpa [lexTournament] using hnM
  let S_lift : Finset ((Σ q, M q) × (Σ q, M q)) :=
    (univGamma (TM j).rel x₁ x₂).image fun eM => (⟨j, eM.1⟩, ⟨j, eM.2⟩)
  have hsub : S_lift ⊆ univGamma (lexTournament TQ TM).rel ⟨j, x₁⟩ ⟨j, x₂⟩ := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨xa, xb⟩, heM, rfl⟩
    exact (univGamma_lex_iff_same TQ TM j x₁ x₂ xa xb).mpr heM
  calc ∑ eM ∈ univGamma (TM j).rel x₁ x₂, cert.f (⟨j, x₁⟩, ⟨j, x₂⟩) (⟨j, eM.1⟩, ⟨j, eM.2⟩)
      = ∑ e ∈ S_lift, cert.f (⟨j, x₁⟩, ⟨j, x₂⟩) e := by
        symm
        rw [Finset.sum_image]
        intro e₁ _ e₂ _ hEq
        exact Prod.ext (eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).1).2)
          (eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).2).2)
    _ ≤ ∑ e ∈ univGamma (lexTournament TQ TM).rel ⟨j, x₁⟩ ⟨j, x₂⟩,
          cert.f (⟨j, x₁⟩, ⟨j, x₂⟩) e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => cert.f_nonneg _ _
    _ ≤ p ⟨j, x₁⟩ * w ⟨j, x₂⟩ := cert.supply_le ⟨j, x₁⟩ ⟨j, x₂⟩ hnT

private lemma quotient_fiber_demand_ge {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    {w p : (Σ j, M j) → ℝ} (cert : HallFlowCert (lexTournament TQ TM) w p)
    (j : Q) {xa xb : M j} (hxab : xa ≠ xb) (hnMba : ¬ (TM j).rel xb xa) :
    p ⟨j, xa⟩ * w ⟨j, xb⟩ ≤
      ∑ ikM ∈ (nonArcs (TM j).rel).filter (fun ikM => (xa, xb) ∈ univGamma (TM j).rel ikM.1 ikM.2),
        cert.f (⟨j, ikM.1⟩, ⟨j, ikM.2⟩) (⟨j, xa⟩, ⟨j, xb⟩) := by
  have hnTba : ¬ (lexTournament TQ TM).rel ⟨j, xb⟩ ⟨j, xa⟩ := by
    simpa [lexTournament] using hnMba
  let S_lift : Finset ((Σ q, M q) × (Σ q, M q)) :=
    ((nonArcs (TM j).rel).filter (fun ikM => (xa, xb) ∈ univGamma (TM j).rel ikM.1 ikM.2)).image
      fun ikM => (⟨j, ikM.1⟩, ⟨j, ikM.2⟩)
  have hsub : (nonArcs (lexTournament TQ TM).rel).filter
      (fun ik => (⟨j, xa⟩, ⟨j, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2) ⊆ S_lift := by
    intro ik hik
    rcases Finset.mem_filter.mp hik with ⟨hnonT, hgamT⟩
    have hnik : ¬ (lexTournament TQ TM).rel ik.1 ik.2 :=
      (mem_nonArcs_iff (lexTournament TQ TM).rel ik).mp hnonT
    have hsame := (hallFlowCert_quotient_zero_leakage hnik hgamT).2 rfl
    rcases ik with ⟨⟨j₁, x₁⟩, ⟨j₂, x₂⟩⟩
    simp only at hsame
    rcases hsame with ⟨hj1, hj2⟩
    rcases hj1.symm with rfl
    rcases hj2.symm with rfl
    have hnM12 : ¬ (TM j).rel x₁ x₂ := by simpa [lexTournament] using hnik
    have hgamM : (xa, xb) ∈ univGamma (TM j).rel x₁ x₂ :=
      (univGamma_lex_iff_same TQ TM j x₁ x₂ xa xb).mp hgamT
    exact Finset.mem_image.mpr ⟨(x₁, x₂),
      Finset.mem_filter.mpr ⟨(mem_nonArcs_iff (TM j).rel (x₁, x₂)).mpr hnM12, hgamM⟩, rfl⟩
  calc p ⟨j, xa⟩ * w ⟨j, xb⟩
      ≤ ∑ ik ∈ (nonArcs (lexTournament TQ TM).rel).filter
            (fun ik => (⟨j, xa⟩, ⟨j, xb⟩) ∈ univGamma (lexTournament TQ TM).rel ik.1 ik.2),
          cert.f ik (⟨j, xa⟩, ⟨j, xb⟩) :=
        cert.demand_ge ⟨j, xa⟩ ⟨j, xb⟩ (fun h => hxab (eq_of_heq (Sigma.mk.inj h).2)) hnTba
    _ ≤ ∑ ik ∈ S_lift, cert.f ik (⟨j, xa⟩, ⟨j, xb⟩) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => cert.f_nonneg _ _
    _ = ∑ ikM ∈ (nonArcs (TM j).rel).filter
            (fun ikM => (xa, xb) ∈ univGamma (TM j).rel ikM.1 ikM.2),
          cert.f (⟨j, ikM.1⟩, ⟨j, ikM.2⟩) (⟨j, xa⟩, ⟨j, xb⟩) := by
        rw [Finset.sum_image]
        intro i₁ _ i₂ _ hEq
        exact Prod.ext (eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).1).2)
          (eq_of_heq (Sigma.mk.inj (Prod.mk.inj hEq).2).2)

/-- **Theorem 2B(2) (`hallFlowCert_quotient_projection`):**
Zero-leakage fiber-sum quotient projection for full `HallFlowCert`: any `HallFlowCert` on
`lexTournament TQ TM` projects to a `HallFlowCert` on the quotient `TQ` (with fiber-summed
weights `W_j` and `pQ_j`) AND a `HallFlowCert` on every module `TM j` (with fiber weights). -/
theorem hallFlowCert_quotient_projection {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    {w p : (Σ j, M j) → ℝ} (cert : HallFlowCert (lexTournament TQ TM) w p) :
    Nonempty (HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) (fun j => ∑ x : M j, p ⟨j, x⟩)) ∧
    ∀ j : Q, Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (fun x => p ⟨j, x⟩)) := by
  refine ⟨⟨{
    f := quotientProjFlow TQ TM cert
    f_nonneg := quotientProjFlow_nonneg TQ TM cert
    supply_le := fun _ _ hnQ => quotient_proj_supply_le cert hnQ
    demand_ge := fun _ _ hjab hnQba => quotient_proj_demand_ge cert hjab hnQba }⟩,
    fun j => ⟨{
      f := fun ikM eM => cert.f (⟨j, ikM.1⟩, ⟨j, ikM.2⟩) (⟨j, eM.1⟩, ⟨j, eM.2⟩)
      f_nonneg := fun _ _ => cert.f_nonneg _ _
      supply_le := fun _ _ hnM => quotient_fiber_supply_le cert j hnM
      demand_ge := fun _ _ hxab hnMba => quotient_fiber_demand_ge cert j hxab hnMba }⟩⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.hallFlowCert_quotient_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_quotient_projection

/-- **Theorem 2C (`hallFlowCert_lexProduct_iff`):**
Exact `↔` characterization of `HallFlowCert` on a lexicographic substitution `Q[M_j]` for a
product distribution `p(j, x) = pQ(j) * pM_j(x)` (`pM_j ∈ Δ(M_j)`). -/
theorem hallFlowCert_lexProduct_iff {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    {TM : ∀ j, ReflRel (M j)}
    {w : (Σ j, M j) → ℝ} (hw : ∀ x, 0 ≤ w x)
    {pQ : Q → ℝ} (hpQ0 : ∀ j, 0 ≤ pQ j)
    {pM : ∀ j, M j → ℝ} (hpM0 : ∀ j x, 0 ≤ pM j x) (hpM1 : ∀ j, ∑ x : M j, pM j x = 1) :
    Nonempty (HallFlowCert (lexTournament TQ TM) w (fun x => pQ x.1 * pM x.1 x.2)) ↔
    (Nonempty (HallFlowCert TQ (fun j => ∑ x : M j, w ⟨j, x⟩) pQ) ∧
     ∀ j : Q, pQ j = 0 ∨ Nonempty (HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pM j))) := by
  classical
  constructor
  · rintro ⟨cert⟩
    obtain ⟨⟨certQ⟩, hcertM⟩ := hallFlowCert_quotient_projection cert
    have hpQ_sum : (fun j : Q => ∑ x : M j, pQ j * pM j x) = pQ := by
      ext j
      rw [← Finset.mul_sum, hpM1 j, mul_one]
    rw [hpQ_sum] at certQ
    refine ⟨⟨certQ⟩, fun j => ?_⟩
    by_cases hpj : pQ j = 0
    · exact Or.inl hpj
    · right
      obtain ⟨certMj⟩ := hcertM j
      have hpj_pos : 0 < pQ j := lt_of_le_of_ne (hpQ0 j) (Ne.symm hpj)
      refine ⟨{
        f := fun ik e => certMj.f ik e / pQ j
        f_nonneg := fun ik e => div_nonneg (certMj.f_nonneg ik e) (hpQ0 j)
        supply_le := fun x₁ x₂ hn => by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ hpj_pos]
          simpa [mul_assoc, mul_comm, mul_left_comm] using certMj.supply_le x₁ x₂ hn
        demand_ge := fun xa xb hxab hn => by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← div_eq_mul_inv, le_div_iff₀ hpj_pos]
          simpa [mul_assoc, mul_comm, mul_left_comm] using certMj.demand_ge xa xb hxab hn }⟩
  · rintro ⟨⟨certQ⟩, hM⟩
    let certM : ∀ j : Q, pQ j ≠ 0 → HallFlowCert (TM j) (fun x => w ⟨j, x⟩) (pM j) :=
      fun j hj => Classical.choice ((hM j).resolve_left hj)
    let fM : ∀ j, (M j × M j) → (M j × M j) → ℝ := fun j =>
      if h : pQ j = 0 then fun _ _ => 0 else (certM j h).f
    have hfM_nn : ∀ j ik e, 0 ≤ fM j ik e := fun j ik e => by
      dsimp only [fM]
      by_cases hj : pQ j = 0
      · rw [dite_eq_left hj]
      · rw [dite_eq_right hj]
        exact (certM j hj).f_nonneg ik e
    have hfM_sup : ∀ j x₁ x₂, ¬ (TM j).rel x₁ x₂ → pQ j ≠ 0 →
        ∑ e ∈ univGamma (TM j).rel x₁ x₂, fM j (x₁, x₂) e ≤ pM j x₁ * w ⟨j, x₂⟩ := by
      intro j x₁ x₂ hn hpj
      dsimp only [fM]
      rw [dite_eq_right hpj]
      exact (certM j hpj).supply_le x₁ x₂ hn
    have hfM_dem : ∀ j xa xb, xa ≠ xb → ¬ (TM j).rel xb xa → pQ j ≠ 0 →
        pM j xa * w ⟨j, xb⟩ ≤
          ∑ ik ∈ (nonArcs (TM j).rel).filter
              (fun ik => (xa, xb) ∈ univGamma (TM j).rel ik.1 ik.2),
            fM j ik (xa, xb) := by
      intro j xa xb hxab hn hpj
      dsimp only [fM]
      rw [dite_eq_right hpj]
      exact (certM j hpj).demand_ge xa xb hxab hn
    exact ⟨hallFlowCert_lexProduct_core hTQ hw hpQ0 hpM0 hpM1 certQ fM hfM_nn hfM_sup hfM_dem⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.hallFlowCert_lexProduct_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hallFlowCert_lexProduct_iff

end Theorem2LexAndQuotient

/-!
## Section 3 — Theorem 3: Local `c_3`-Sum, `C_3`-Module Rigidity, & Flagship `5n > 4n` Spectral
Expander
-/

section Theorem3LocalC3AndSpectral

open Classical in
/-- Weighted `c_3`-count `c_{3,w}(u → v)` of directed 3-cycles `u → v → x → u`. -/
noncomputable def c3Weight {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w : V → ℝ) (u v : V) : ℝ :=
  ∑ x ∈ (strictOut T.rel v) ∩ (strictIn T.rel u), w x

private lemma tournament_three_way_partition {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (v : V) :
    (Disjoint ({v} : Finset V) (strictOut T.rel v)) ∧
    (Disjoint ({v} : Finset V) (strictIn T.rel v)) ∧
    (Disjoint (strictOut T.rel v) (strictIn T.rel v)) ∧
    insert v (strictOut T.rel v ∪ strictIn T.rel v) = (Finset.univ : Finset V) := by
  classical
  have hd1 : Disjoint ({v} : Finset V) (strictOut T.rel v) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_singleton] at h1
    exact (Finset.mem_filter.mp h2).2.1 h1
  have hd2 : Disjoint ({v} : Finset V) (strictIn T.rel v) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_singleton] at h1
    exact (Finset.mem_filter.mp h2).2.1 h1
  have hd3 : Disjoint (strictOut T.rel v) (strictIn T.rel v) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have hx1 := (Finset.mem_filter.mp h1).2
    have hx2 := (Finset.mem_filter.mp h2).2
    exact (hT v x hx1.1.symm).mp hx1.2 hx2.2
  refine ⟨hd1, hd2, hd3, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_union, strictOut, strictIn, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  by_cases hxv : x = v
  · exact Or.inl hxv
  · right
    by_cases hvx : T.rel v x
    · exact Or.inl ⟨hxv, hvx⟩
    · exact Or.inr ⟨hxv, (hT x v hxv).mpr hvx⟩

/-- **Theorem 3A (`balanced_local_c3_sum_T1_only`):**
Local `c_3`-sum criterion: in any balanced weighted tournament `(T, w)`, if every out-neighbor `b`
of `v` and in-neighbor `u` of `v` satisfy `c_{3,w}(v → b) + c_{3,w}(u → v) ≥ (W - w(v))/2`, then
`v` wins weighted `T1_only`. -/
theorem balanced_local_c3_sum_T1_only {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    (v : V)
    (hc3 : ∀ b ∈ strictOut T.rel v, ∀ u ∈ strictIn T.rel v,
      (∑ x : V, w x - w v) / 2 ≤ c3Weight T w v b + c3Weight T w u v) :
    WinsT1Only T w v := by
  classical
  have hw0 : ∀ u : V, 0 ≤ w u := fun u => le_of_lt (hBal.1 u)
  refine ⟨hw0, fun X hX => ?_⟩
  obtain ⟨hd1, hd2, hd3, hpart⟩ := tournament_three_way_partition hT v
  have hsum_part :
      ∑ x : V, w x = w v + (∑ b ∈ strictOut T.rel v, w b) + ∑ u ∈ strictIn T.rel v, w u := by
    have hv_not : v ∉ strictOut T.rel v ∪ strictIn T.rel v := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self v)) h1
      · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self v)) h2
    calc ∑ x : V, w x
        = ∑ x ∈ insert v (strictOut T.rel v ∪ strictIn T.rel v), w x := by rw [hpart]
      _ = w v + ∑ x ∈ strictOut T.rel v ∪ strictIn T.rel v, w x := Finset.sum_insert hv_not
      _ = w v + ((∑ b ∈ strictOut T.rel v, w b) + ∑ u ∈ strictIn T.rel v, w u) := by
          rw [Finset.sum_union hd3]
      _ = w v + (∑ b ∈ strictOut T.rel v, w b) + ∑ u ∈ strictIn T.rel v, w u := by ring
  have hOutEq : ∑ b ∈ strictOut T.rel v, w b = (∑ x : V, w x - w v) / 2 := by
    have hbalv := hBal.2 v
    linarith
  have hInEq : ∑ u ∈ strictIn T.rel v, w u = (∑ x : V, w x - w v) / 2 := by
    linarith [hBal.2 v, hOutEq]
  let Y : Finset V := (strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)
  let Z : Finset V := (strictIn T.rel v) \ Y
  by_cases hX0 : X = ∅
  · subst hX0
    simp only [Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => hw0 _
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
    by_cases hZ0 : Z = ∅
    · have hY_eq : Y = strictIn T.rel v := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        have hsub : Y ⊆ strictIn T.rel v := Finset.filter_subset _ _
        have hcs := Finset.card_sdiff_add_card_eq_card hsub
        have hsdiff : (strictIn T.rel v \ Y).card = 0 := by
          have : strictIn T.rel v \ Y = Z := rfl
          rw [this, hZ0]
          rfl
        rw [hsdiff, zero_add] at hcs
        exact hcs.symm.le
      calc ∑ b ∈ X, w b
          ≤ ∑ b ∈ strictOut T.rel v, w b :=
            Finset.sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => hw0 _
        _ = ∑ u ∈ strictIn T.rel v, w u := hBal.2 v
        _ = ∑ u ∈ Y, w u := by rw [hY_eq]
    · obtain ⟨b, hbX⟩ := hXne
      obtain ⟨u, huZ⟩ := Finset.nonempty_iff_ne_empty.mpr hZ0
      have hbOut : b ∈ strictOut T.rel v := hX hbX
      have huIn : u ∈ strictIn T.rel v := (Finset.mem_sdiff.mp huZ).1
      have huNotY : u ∉ Y := (Finset.mem_sdiff.mp huZ).2
      have hsub1 : (strictOut T.rel b) ∩ (strictIn T.rel v) ⊆ Y := by
        intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyb, hyv⟩
        have hby : T.rel b y := (Finset.mem_filter.mp hyb).2.2
        exact Finset.mem_filter.mpr ⟨hyv, ⟨b, hbX, hby⟩⟩
      have hc3_1 : c3Weight T w v b ≤ ∑ y ∈ Y, w y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => hw0 _
      have hsub2 : (strictOut T.rel v) ∩ (strictIn T.rel u) ⊆ strictOut T.rel v \ X := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxv, hxu⟩
        refine Finset.mem_sdiff.mpr ⟨hxv, fun hxX => ?_⟩
        have hbx : T.rel x u := (Finset.mem_filter.mp hxu).2.2
        exact huNotY (Finset.mem_filter.mpr ⟨huIn, ⟨x, hxX, hbx⟩⟩)
      have hc3_2 : c3Weight T w u v ≤ ∑ x ∈ strictOut T.rel v \ X, w x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => hw0 _
      have hsplit_out :
          ∑ x ∈ strictOut T.rel v \ X, w x + ∑ x ∈ X, w x = ∑ x ∈ strictOut T.rel v, w x :=
        Finset.sum_sdiff hX
      linarith [hc3 b hbOut u huIn, hc3_1, hc3_2, hsplit_out, hOutEq]

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.balanced_local_c3_sum_T1_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_local_c3_sum_T1_only

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcomm : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) * ∑ j ∈ s, f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  have hsq1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsq2 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    calc ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, (f i ^ 2 - 2 * f i * f j + f j ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i ∈ s, ∑ _j ∈ s, f i ^ 2) - (∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j) +
            ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - 2 * (∑ i ∈ s, f i) * ∑ j ∈ s, f j +
            (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
          rw [hsq1, hcomm, hsq2]
      _ = 2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by ring
  linarith

private lemma tournament_internal_out_sum {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (S : Finset V) :
    2 * ∑ a ∈ S, (strictOut T.rel a ∩ S).card = S.card * (S.card - 1) := by
  classical
  have hrow : ∀ a ∈ S, (strictOut T.rel a ∩ S).card =
      ∑ b ∈ S, if a ≠ b ∧ T.rel a b then 1 else 0 := by
    intro a _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_inter, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hrow_in : ∀ a ∈ S, (strictIn T.rel a ∩ S).card =
      ∑ b ∈ S, if a ≠ b ∧ T.rel b a then 1 else 0 := by
    intro a _
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
    ext b
    simp only [Finset.mem_inter, strictIn, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hpair : ∑ a ∈ S, (strictOut T.rel a ∩ S).card + ∑ a ∈ S, (strictIn T.rel a ∩ S).card =
      S.card * (S.card - 1) := by
    calc ∑ a ∈ S, (strictOut T.rel a ∩ S).card + ∑ a ∈ S, (strictIn T.rel a ∩ S).card
        = ∑ a ∈ S, ((∑ b ∈ S, if a ≠ b ∧ T.rel a b then 1 else 0) +
            ∑ b ∈ S, if a ≠ b ∧ T.rel b a then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => by rw [hrow a ha, hrow_in a ha]
      _ = ∑ a ∈ S, ∑ b ∈ S, if a ≠ b then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · simp [hab]
          · by_cases h1 : T.rel a b
            · have h2 : ¬ T.rel b a := (hT a b hab).mp h1
              simp [hab, h1, h2]
            · have h2 : T.rel b a := (hT b a (Ne.symm hab)).mpr h1
              simp [hab, h1, h2]
      _ = ∑ a ∈ S, (S.erase a).card := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
          congr 1
          ext b
          simp [Finset.mem_erase, ne_comm]
          tauto
      _ = ∑ _a ∈ S, (S.card - 1) := Finset.sum_congr rfl fun a ha => Finset.card_erase_of_mem ha
      _ = S.card * (S.card - 1) := by simp
  have heq : ∑ a ∈ S, (strictOut T.rel a ∩ S).card = ∑ a ∈ S, (strictIn T.rel a ∩ S).card := by
    calc ∑ a ∈ S, (strictOut T.rel a ∩ S).card
        = ∑ a ∈ S, ∑ b ∈ S, if a ≠ b ∧ T.rel a b then 1 else 0 :=
          Finset.sum_congr rfl fun a ha => hrow a ha
      _ = ∑ b ∈ S, ∑ a ∈ S, if b ≠ a ∧ T.rel a b then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
            simp [ne_comm]
      _ = ∑ a ∈ S, (strictIn T.rel a ∩ S).card := by
          symm
          exact Finset.sum_congr rfl fun a ha => hrow_in a ha
  omega

private lemma tournament_internal_in_sum {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (S : Finset V) :
    2 * ∑ a ∈ S, (strictIn T.rel a ∩ S).card = S.card * (S.card - 1) := by
  classical
  have h := tournament_internal_out_sum (isTournament_transpose hT) S
  have hcongr : ∑ a ∈ S, (strictOut T.transpose.rel a ∩ S).card =
      ∑ a ∈ S, (strictIn T.rel a ∩ S).card := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show strictOut T.transpose.rel a = strictIn T.rel a from rfl]
  rw [← hcongr]
  exact h

private lemma sum_card_inter_eq_mul_imp_forall {V : Type*}
    (A B : Finset V) (f : V → Finset V) (hf : ∀ a ∈ A, f a ⊆ B)
    (heq : ∑ a ∈ A, (f a).card = A.card * B.card) :
    ∀ a ∈ A, f a = B := by
  intro a ha
  have hle : ∀ x ∈ A, (f x).card ≤ B.card := fun x hx => Finset.card_le_card (hf x hx)
  have hcard : (f a).card = B.card := by
    by_contra hlt
    have hstrict : (f a).card < B.card := lt_of_le_of_ne (hle a ha) hlt
    have hsum_lt : ∑ x ∈ A, (f x).card < ∑ _x ∈ A, B.card :=
      Finset.sum_lt_sum hle ⟨a, ha, hstrict⟩
    simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
    omega
  exact Finset.eq_of_subset_of_card_le (hf a ha) (by omega)

open Classical in
/-- Cut-balance cardinality bounds for any `T1_only` Hall violation in a `k`-regular tournament:
if `X ⊆ strictOut T.rel v` has `|Y| < |X|` (with `Y = N^+_{H_v}(X)` and `Z = strictIn T.rel v \ Y`),
then `3 ≤ |X|`, `3 ≤ |Z|`, `k + 1 ≤ |X| + |Z|`, `2|Z| + |X| ≤ 2k - 1`, and `|Z| + 2|X| ≤ 2k - 1`. -/
theorem regular_violation_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) (v : V)
    {X : Finset V} (hX : X ⊆ strictOut T.rel v)
    (hViol : ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card) :
    let Y := (strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)
    let Z := (strictIn T.rel v) \ Y
    3 ≤ X.card ∧ 3 ≤ Z.card ∧
    k + 1 ≤ X.card + Z.card ∧
    2 * Z.card + X.card ≤ 2 * k - 1 ∧
    Z.card + 2 * X.card ≤ 2 * k - 1 ∧
    Fintype.card V = 2 * k + 1 := by
  classical
  intro Y Z
  have hYX : Y.card < X.card := hViol
  let C := (strictOut T.rel v) \ X
  have hT := hReg.1
  obtain ⟨hd1, hd2, hd3, hpart⟩ := tournament_three_way_partition hT v
  have hneV : Nonempty V := ⟨v⟩
  have hInCard : (strictIn T.rel v).card = k := (regularTournament_in_card hReg).2 v
  have hOutCard : (strictOut T.rel v).card = k := hReg.2 v
  have hCardV : Fintype.card V = 2 * k + 1 := by
    have hv_not : v ∉ strictOut T.rel v ∪ strictIn T.rel v := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self v)) h1
      · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self v)) h2
    have hcard_all : Fintype.card V = (insert v (strictOut T.rel v ∪ strictIn T.rel v)).card := by
      rw [hpart, Finset.card_univ]
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hd3,
      hOutCard, hInCard] at hcard_all
    omega
  have hY_sub : Y ⊆ strictIn T.rel v :=
    Finset.filter_subset (fun u => ∃ b ∈ X, T.rel b u) (strictIn T.rel v)
  have hYZ_card : Y.card + Z.card = k := by
    have hcs := Finset.card_sdiff_add_card_eq_card hY_sub
    change Z.card + Y.card = (strictIn T.rel v).card at hcs
    omega
  have hXC_card : X.card + C.card = k := by
    have hcs := Finset.card_sdiff_add_card_eq_card hX
    change C.card + X.card = (strictOut T.rel v).card at hcs
    omega
  have hX_pos : 0 < X.card := by omega
  have hZ_pos : 0 < Z.card := by
    have hXk : X.card ≤ k := by omega
    omega
  have hXZ_lo : k + 1 ≤ X.card + Z.card := by omega
  have hdXY : Disjoint X Y := Finset.disjoint_of_subset_left hX
    (Finset.disjoint_of_subset_right hY_sub hd3)
  have hdXC : Disjoint X C := disjoint_sdiff_self_right
  have hdYC : Disjoint Y C := Finset.disjoint_of_subset_left hY_sub
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hd3.symm)
  have hZ_sub : Z ⊆ strictIn T.rel v := Finset.sdiff_subset
  have hdZY : Disjoint Z Y := disjoint_sdiff_self_left
  have hdZC : Disjoint Z C := Finset.disjoint_of_subset_left hZ_sub
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hd3.symm)
  have hOut_sub : ∀ b ∈ X, strictOut T.rel b ⊆ X ∪ Y ∪ C := by
    intro b hbX x hx
    have hbv : b ∈ strictOut T.rel v := hX hbX
    have hxb : x ≠ b ∧ T.rel b x := (Finset.mem_filter.mp hx).2
    have hxv_ne : x ≠ v := fun hv => by
      rw [hv] at hxb
      exact (hT v b (Finset.mem_filter.mp hbv).2.1.symm).mp (Finset.mem_filter.mp hbv).2.2 hxb.2
    have hx_notZ : x ∉ Z := fun hxZ => by
      have hxIn := (Finset.mem_sdiff.mp hxZ).1
      have hxNotY := (Finset.mem_sdiff.mp hxZ).2
      exact hxNotY (Finset.mem_filter.mpr ⟨hxIn, ⟨b, hbX, hxb.2⟩⟩)
    by_cases hxOut : x ∈ strictOut T.rel v
    · by_cases hxX : x ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxX)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxOut, hxX⟩)
    · have hxIn : x ∈ strictIn T.rel v := by
        have hx_all : x ∈ insert v (strictOut T.rel v ∪ strictIn T.rel v) := by
          rw [hpart]; exact Finset.mem_univ x
        rcases Finset.mem_insert.mp hx_all with h | h
        · exact False.elim (hxv_ne h)
        · rcases Finset.mem_union.mp h with h1 | h2
          · exact False.elim (hxOut h1)
          · exact h2
      have hxY : x ∈ Y := by
        by_contra hnotY
        exact hx_notZ (Finset.mem_sdiff.mpr ⟨hxIn, hnotY⟩)
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hxY)
  have hOut_sum : ∑ b ∈ X, (strictOut T.rel b).card =
      ∑ b ∈ X, (strictOut T.rel b ∩ X).card + ∑ b ∈ X, (strictOut T.rel b ∩ Y).card +
      ∑ b ∈ X, (strictOut T.rel b ∩ C).card := by
    have hrow : ∀ b ∈ X, (strictOut T.rel b).card =
        (strictOut T.rel b ∩ X).card + (strictOut T.rel b ∩ Y).card +
        (strictOut T.rel b ∩ C).card := by
      intro b hbX
      have heq : strictOut T.rel b =
          (strictOut T.rel b ∩ X) ∪ (strictOut T.rel b ∩ Y) ∪ (strictOut T.rel b ∩ C) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hOut_sub b hbX hx) with hxy | hc
          · rcases Finset.mem_union.mp hxy with hx1 | hy1
            · exact Or.inl (Or.inl ⟨hx, hx1⟩)
            · exact Or.inl (Or.inr ⟨hx, hy1⟩)
          · exact Or.inr ⟨hx, hc⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      conv_lhs => rw [heq]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdXC,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdYC⟩),
        Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdXY)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b hb => hrow b hb
  have hXY_le : ∑ b ∈ X, (strictOut T.rel b ∩ Y).card ≤ X.card * Y.card := by
    calc ∑ b ∈ X, (strictOut T.rel b ∩ Y).card
        ≤ ∑ _b ∈ X, Y.card :=
          Finset.sum_le_sum fun b _ => Finset.card_le_card Finset.inter_subset_right
      _ = X.card * Y.card := by simp
  have hXC_le : ∑ b ∈ X, (strictOut T.rel b ∩ C).card ≤ X.card * C.card := by
    calc ∑ b ∈ X, (strictOut T.rel b ∩ C).card
        ≤ ∑ _b ∈ X, C.card :=
          Finset.sum_le_sum fun b _ => Finset.card_le_card Finset.inter_subset_right
      _ = X.card * C.card := by simp
  have hOut_deg_sum : ∑ b ∈ X, (strictOut T.rel b).card = k * X.card := by
    calc ∑ b ∈ X, (strictOut T.rel b).card
        = ∑ _b ∈ X, k := Finset.sum_congr rfl fun b _ => hReg.2 b
      _ = k * X.card := by simp [mul_comm]
  have hXX_sum := tournament_internal_out_sum hT X
  have h2ZX : 2 * Z.card + X.card ≤ 2 * k - 1 := by
    have hmul : 2 * k * X.card ≤
        X.card * (X.card - 1) + 2 * (X.card * Y.card) + 2 * (X.card * C.card) := by
      linarith
    have hdiv : 2 * k ≤ (X.card - 1) + 2 * Y.card + 2 * C.card := by
      have hmul' : X.card * (2 * k) ≤ X.card * ((X.card - 1) + 2 * Y.card + 2 * C.card) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hmul' hX_pos
    omega
  have hIn_sub : ∀ u ∈ Z, strictIn T.rel u ⊆ Z ∪ Y ∪ C := by
    intro u huZ x hx
    have huIn : u ∈ strictIn T.rel v := (Finset.mem_sdiff.mp huZ).1
    have huNotY : u ∉ Y := (Finset.mem_sdiff.mp huZ).2
    have hxu : x ≠ u ∧ T.rel x u := (Finset.mem_filter.mp hx).2
    have hxv_ne : x ≠ v := fun hv => by
      rw [hv] at hxu
      exact (hT u v (Finset.mem_filter.mp huIn).2.1).mp (Finset.mem_filter.mp huIn).2.2 hxu.2
    have hx_notX : x ∉ X := fun hxX =>
      huNotY (Finset.mem_filter.mpr ⟨huIn, ⟨x, hxX, hxu.2⟩⟩)
    have hx_all : x ∈ insert v (strictOut T.rel v ∪ strictIn T.rel v) := by
      rw [hpart]; exact Finset.mem_univ x
    rcases Finset.mem_insert.mp hx_all with h | h
    · exact False.elim (hxv_ne h)
    · rcases Finset.mem_union.mp h with hxOut | hxIn
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxOut, hx_notX⟩)
      · by_cases hxY : x ∈ Y
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxY)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxIn, hxY⟩))
  have hIn_sum : ∑ u ∈ Z, (strictIn T.rel u).card =
      ∑ u ∈ Z, (strictIn T.rel u ∩ Z).card + ∑ u ∈ Z, (strictIn T.rel u ∩ Y).card +
      ∑ u ∈ Z, (strictIn T.rel u ∩ C).card := by
    have hrow : ∀ u ∈ Z, (strictIn T.rel u).card =
        (strictIn T.rel u ∩ Z).card + (strictIn T.rel u ∩ Y).card +
        (strictIn T.rel u ∩ C).card := by
      intro u huZ
      have heq : strictIn T.rel u =
          (strictIn T.rel u ∩ Z) ∪ (strictIn T.rel u ∩ Y) ∪ (strictIn T.rel u ∩ C) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hIn_sub u huZ hx) with hxy | hc
          · rcases Finset.mem_union.mp hxy with hz1 | hy1
            · exact Or.inl (Or.inl ⟨hx, hz1⟩)
            · exact Or.inl (Or.inr ⟨hx, hy1⟩)
          · exact Or.inr ⟨hx, hc⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      conv_lhs => rw [heq]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdZC,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdYC⟩),
        Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdZY)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u hu => hrow u hu
  have hZY_le : ∑ u ∈ Z, (strictIn T.rel u ∩ Y).card ≤ Z.card * Y.card := by
    calc ∑ u ∈ Z, (strictIn T.rel u ∩ Y).card
        ≤ ∑ _u ∈ Z, Y.card :=
          Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
      _ = Z.card * Y.card := by simp
  have hZC_le : ∑ u ∈ Z, (strictIn T.rel u ∩ C).card ≤ Z.card * C.card := by
    calc ∑ u ∈ Z, (strictIn T.rel u ∩ C).card
        ≤ ∑ _u ∈ Z, C.card :=
          Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
      _ = Z.card * C.card := by simp
  have hIn_deg_sum : ∑ u ∈ Z, (strictIn T.rel u).card = k * Z.card := by
    calc ∑ u ∈ Z, (strictIn T.rel u).card
        = ∑ _u ∈ Z, k := Finset.sum_congr rfl fun u _ => (regularTournament_in_card hReg).2 u
      _ = k * Z.card := by simp [mul_comm]
  have hZZ_sum := tournament_internal_in_sum hT Z
  have hZ2X : Z.card + 2 * X.card ≤ 2 * k - 1 := by
    have hmul : 2 * k * Z.card ≤
        Z.card * (Z.card - 1) + 2 * (Z.card * Y.card) + 2 * (Z.card * C.card) := by
      linarith
    have hdiv : 2 * k ≤ (Z.card - 1) + 2 * Y.card + 2 * C.card := by
      have hmul' : Z.card * (2 * k) ≤ Z.card * ((Z.card - 1) + 2 * Y.card + 2 * C.card) := by
        linarith
      exact Nat.le_of_mul_le_mul_left hmul' hZ_pos
    omega
  refine ⟨by omega, by omega, hXZ_lo, h2ZX, hZ2X, hCardV⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.regular_violation_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regular_violation_bounds

open Classical in
/-- **Theorem 3B (`regular_violation_card_three_is_C3_module`):**
`C_3`-module rigidity: in any `k`-regular tournament, any `T1_only` Hall violation `(X, Z)` with
`|X| = 3` (resp. `|Z| = 3`) forces `X` (resp. `Z`) to be a nontrivial `C_3`-module! -/
theorem regular_violation_card_three_is_C3_module {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) (v : V)
    {X : Finset V} (hX : X ⊆ strictOut T.rel v)
    (hViol : ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card) :
    let Y := (strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)
    let Z := (strictIn T.rel v) \ Y
    (X.card = 3 → IsModule T X ∧ ∀ b ∈ X, (strictOut T.rel b ∩ X).card = 1) ∧
    (Z.card = 3 → IsModule T Z ∧ ∀ u ∈ Z, (strictOut T.rel u ∩ Z).card = 1) := by
  classical
  intro Y Z
  have hYX : Y.card < X.card := hViol
  let C := (strictOut T.rel v) \ X
  have hT := hReg.1
  have hneV : Nonempty V := ⟨v⟩
  obtain ⟨hX3, hZ3, hXZ_lo, h2ZX, hZ2X, _⟩ := regular_violation_bounds hReg v hX hViol
  obtain ⟨hd1, hd2, hd3, hpart⟩ := tournament_three_way_partition hT v
  have hInCard : (strictIn T.rel v).card = k := (regularTournament_in_card hReg).2 v
  have hOutCard : (strictOut T.rel v).card = k := hReg.2 v
  have hY_sub : Y ⊆ strictIn T.rel v :=
    Finset.filter_subset (fun u => ∃ b ∈ X, T.rel b u) (strictIn T.rel v)
  have hYZ_card : Y.card + Z.card = k := by
    have hcs := Finset.card_sdiff_add_card_eq_card hY_sub
    change Z.card + Y.card = (strictIn T.rel v).card at hcs
    omega
  have hXC_card : X.card + C.card = k := by
    have hcs := Finset.card_sdiff_add_card_eq_card hX
    change C.card + X.card = (strictOut T.rel v).card at hcs
    omega
  have hdXY : Disjoint X Y := Finset.disjoint_of_subset_left hX
    (Finset.disjoint_of_subset_right hY_sub hd3)
  have hdXC : Disjoint X C := disjoint_sdiff_self_right
  have hdYC : Disjoint Y C := Finset.disjoint_of_subset_left hY_sub
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hd3.symm)
  have hZ_sub : Z ⊆ strictIn T.rel v := Finset.sdiff_subset
  have hdZY : Disjoint Z Y := disjoint_sdiff_self_left
  have hdZC : Disjoint Z C := Finset.disjoint_of_subset_left hZ_sub
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hd3.symm)
  constructor
  · intro hXeq3
    have hYeq2 : Y.card = 2 := by
      dsimp only [Y, Z] at hXZ_lo hYZ_card hYX ⊢
      omega
    have hZeq : Z.card = k - 2 := by omega
    have hCeq : C.card = k - 3 := by omega
    have hOut_sub : ∀ b ∈ X, strictOut T.rel b ⊆ X ∪ Y ∪ C := by
      intro b hbX x hx
      have hbv : b ∈ strictOut T.rel v := hX hbX
      have hxb : x ≠ b ∧ T.rel b x := (Finset.mem_filter.mp hx).2
      have hxv_ne : x ≠ v := fun hv => by
        rw [hv] at hxb
        exact (hT v b (Finset.mem_filter.mp hbv).2.1.symm).mp (Finset.mem_filter.mp hbv).2.2 hxb.2
      have hx_notZ : x ∉ Z := fun hxZ =>
        (Finset.mem_sdiff.mp hxZ).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxZ).1, ⟨b, hbX, hxb.2⟩⟩)
      have hx_all : x ∈ insert v (strictOut T.rel v ∪ strictIn T.rel v) := by
        rw [hpart]; exact Finset.mem_univ x
      rcases Finset.mem_insert.mp hx_all with h | h
      · exact False.elim (hxv_ne h)
      · rcases Finset.mem_union.mp h with hxOut | hxIn
        · by_cases hxX : x ∈ X
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxX)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxOut, hxX⟩)
        · have hxY : x ∈ Y := by
            by_contra hnotY
            exact hx_notZ (Finset.mem_sdiff.mpr ⟨hxIn, hnotY⟩)
          exact Finset.mem_union_left _ (Finset.mem_union_right _ hxY)
    have hOut_sum : ∑ b ∈ X, (strictOut T.rel b).card =
        ∑ b ∈ X, (strictOut T.rel b ∩ X).card + ∑ b ∈ X, (strictOut T.rel b ∩ Y).card +
        ∑ b ∈ X, (strictOut T.rel b ∩ C).card := by
      have hrow : ∀ b ∈ X, (strictOut T.rel b).card =
          (strictOut T.rel b ∩ X).card + (strictOut T.rel b ∩ Y).card +
          (strictOut T.rel b ∩ C).card := by
        intro b hbX
        have heq : strictOut T.rel b =
            (strictOut T.rel b ∩ X) ∪ (strictOut T.rel b ∩ Y) ∪ (strictOut T.rel b ∩ C) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hx
            rcases Finset.mem_union.mp (hOut_sub b hbX hx) with hxy | hc
            · rcases Finset.mem_union.mp hxy with hx1 | hy1
              · exact Or.inl (Or.inl ⟨hx, hx1⟩)
              · exact Or.inl (Or.inr ⟨hx, hy1⟩)
            · exact Or.inr ⟨hx, hc⟩
          · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        conv_lhs => rw [heq]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdXC,
             Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdYC⟩),
          Finset.card_union_of_disjoint
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdXY)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb => hrow b hb
    have hXY_le : ∑ b ∈ X, (strictOut T.rel b ∩ Y).card ≤ X.card * Y.card := by
      calc ∑ b ∈ X, (strictOut T.rel b ∩ Y).card
          ≤ ∑ _b ∈ X, Y.card :=
            Finset.sum_le_sum fun b _ => Finset.card_le_card Finset.inter_subset_right
        _ = X.card * Y.card := by simp
    have hXC_le : ∑ b ∈ X, (strictOut T.rel b ∩ C).card ≤ X.card * C.card := by
      calc ∑ b ∈ X, (strictOut T.rel b ∩ C).card
          ≤ ∑ _b ∈ X, C.card :=
            Finset.sum_le_sum fun b _ => Finset.card_le_card Finset.inter_subset_right
        _ = X.card * C.card := by simp
    have hOut_deg_sum : ∑ b ∈ X, (strictOut T.rel b).card = k * X.card := by
      calc ∑ b ∈ X, (strictOut T.rel b).card
          = ∑ _b ∈ X, k := Finset.sum_congr rfl fun b _ => hReg.2 b
        _ = k * X.card := by simp [mul_comm]
    have hXX_sum := tournament_internal_out_sum hT X
    have hXX_eq3 : ∑ b ∈ X, (strictOut T.rel b ∩ X).card = 3 := by rw [hXeq3] at hXX_sum; omega
    have hXY_eq : ∑ b ∈ X, (strictOut T.rel b ∩ Y).card = X.card * Y.card := by
      have h1 := hXY_le
      have h2 := hXC_le
      rw [hXeq3] at h1 h2 hOut_deg_sum
      rw [hYeq2] at h1
      rw [hCeq] at h2
      rw [hXeq3, hYeq2]
      omega
    have hXC_eq : ∑ b ∈ X, (strictOut T.rel b ∩ C).card = X.card * C.card := by
      have h1 := hXY_le
      have h2 := hXC_le
      rw [hXeq3] at h1 h2 hOut_deg_sum
      rw [hYeq2] at h1
      rw [hCeq] at h2
      rw [hXeq3, hCeq]
      omega
    have hX_to_Y : ∀ b ∈ X, strictOut T.rel b ∩ Y = Y :=
      sum_card_inter_eq_mul_imp_forall X Y (fun b => strictOut T.rel b ∩ Y)
        (fun _ _ => Finset.inter_subset_right) hXY_eq
    have hX_to_C : ∀ b ∈ X, strictOut T.rel b ∩ C = C :=
      sum_card_inter_eq_mul_imp_forall X C (fun b => strictOut T.rel b ∩ C)
        (fun _ _ => Finset.inter_subset_right) hXC_eq
    have hMod : IsModule T X := by
      intro b₁ hb₁ b₂ hb₂ w hwX
      have hw_all : w ∈ insert v (strictOut T.rel v ∪ strictIn T.rel v) := by
        rw [hpart]; exact Finset.mem_univ w
      have hsame : ∀ b ∈ X, (T.rel b w ↔ w ∈ Y ∪ C) ∧ (T.rel w b ↔ w = v ∨ w ∈ Z) := by
        intro b hbX
        have hbw_ne : b ≠ w := fun h => hwX (h ▸ hbX)
        have hbv : b ∈ strictOut T.rel v := hX hbX
        have hvb_rel : T.rel v b := (Finset.mem_filter.mp hbv).2.2
        have hbv_ne : v ≠ b := (Finset.mem_filter.mp hbv).2.1.symm
        rcases Finset.mem_insert.mp hw_all with rfl | hw'
        · have hv_notYC : w ∉ Y ∪ C := fun h => by
            rcases Finset.mem_union.mp h with hy | hc
            · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self w)) (hY_sub hy)
            · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self w))
                (Finset.sdiff_subset hc)
          have hnbv : ¬ T.rel b w := (hT w b hbv_ne).mp hvb_rel
          exact ⟨⟨fun h => False.elim (hnbv h), fun h => False.elim (hv_notYC h)⟩,
                 ⟨fun _ => Or.inl rfl, fun _ => hvb_rel⟩⟩
        · rcases Finset.mem_union.mp hw' with hwOut | hwIn
          · have hwC : w ∈ C := Finset.mem_sdiff.mpr ⟨hwOut, hwX⟩
            have hbw : T.rel b w := by
              have hmem : w ∈ strictOut T.rel b ∩ C := by rw [hX_to_C b hbX]; exact hwC
              exact (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2.2
            have hnwb : ¬ T.rel w b := (hT b w hbw_ne).mp hbw
            have hw_notvZ : ¬ (w = v ∨ w ∈ Z) := by
              rintro (rfl | hz)
              · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self w)) hwOut
              · exact (Finset.disjoint_left.mp hd3 hwOut) (hZ_sub hz)
            exact ⟨⟨fun _ => Finset.mem_union_right _ hwC, fun _ => hbw⟩,
                   ⟨fun h => False.elim (hnwb h), fun h => False.elim (hw_notvZ h)⟩⟩
          · by_cases hwY : w ∈ Y
            · have hbw : T.rel b w := by
                have hmem : w ∈ strictOut T.rel b ∩ Y := by rw [hX_to_Y b hbX]; exact hwY
                exact (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2.2
              have hnwb : ¬ T.rel w b := (hT b w hbw_ne).mp hbw
              have hw_notvZ : ¬ (w = v ∨ w ∈ Z) := by
                rintro (rfl | hz)
                · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self w)) hwIn
                · exact (Finset.mem_sdiff.mp hz).2 hwY
              exact ⟨⟨fun _ => Finset.mem_union_left _ hwY, fun _ => hbw⟩,
                     ⟨fun h => False.elim (hnwb h), fun h => False.elim (hw_notvZ h)⟩⟩
            · have hwZ : w ∈ Z := Finset.mem_sdiff.mpr ⟨hwIn, hwY⟩
              have hnbw : ¬ T.rel b w := fun h =>
                hwY (Finset.mem_filter.mpr ⟨hwIn, ⟨b, hbX, h⟩⟩)
              have hwb : T.rel w b := (hT w b hbw_ne.symm).mpr hnbw
              have hw_notYC : w ∉ Y ∪ C := fun h => by
                rcases Finset.mem_union.mp h with hy | hc
                · exact hwY hy
                · exact (Finset.disjoint_left.mp hd3 (Finset.sdiff_subset hc)) hwIn
              exact ⟨⟨fun h => False.elim (hnbw h), fun h => False.elim (hw_notYC h)⟩,
                     ⟨fun _ => Or.inr hwZ, fun _ => hwb⟩⟩
      exact ⟨(hsame b₁ hb₁).1.trans (hsame b₂ hb₂).1.symm,
             (hsame b₁ hb₁).2.trans (hsame b₂ hb₂).2.symm⟩
    refine ⟨hMod, fun b hbX => ?_⟩
    have hdegb : (strictOut T.rel b).card =
        (strictOut T.rel b ∩ X).card + (strictOut T.rel b ∩ Y).card +
        (strictOut T.rel b ∩ C).card := by
      have heq : strictOut T.rel b =
          (strictOut T.rel b ∩ X) ∪ (strictOut T.rel b ∩ Y) ∪ (strictOut T.rel b ∩ C) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hOut_sub b hbX hx) with hxy | hc
          · rcases Finset.mem_union.mp hxy with hx1 | hy1
            · exact Or.inl (Or.inl ⟨hx, hx1⟩)
            · exact Or.inl (Or.inr ⟨hx, hy1⟩)
          · exact Or.inr ⟨hx, hc⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      conv_lhs => rw [heq]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdXC,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdYC⟩),
        Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdXY)]
    rw [hReg.2 b, hX_to_Y b hbX, hX_to_C b hbX] at hdegb
    omega
  · intro hZeq3
    have hYeq : Y.card = k - 3 := by
      dsimp only [Y, Z] at hXZ_lo hYZ_card hYX hZeq3 ⊢
      omega
    have hXeq : X.card = k - 2 := by
      dsimp only [Y, Z] at hXZ_lo hYZ_card hYX hZeq3 ⊢
      omega
    have hCeq : C.card = 2 := by omega
    have hIn_sub : ∀ u ∈ Z, strictIn T.rel u ⊆ Z ∪ Y ∪ C := by
      intro u huZ x hx
      have huIn : u ∈ strictIn T.rel v := (Finset.mem_sdiff.mp huZ).1
      have huNotY : u ∉ Y := (Finset.mem_sdiff.mp huZ).2
      have hxu : x ≠ u ∧ T.rel x u := (Finset.mem_filter.mp hx).2
      have hxv_ne : x ≠ v := fun hv => by
        rw [hv] at hxu
        exact (hT u v (Finset.mem_filter.mp huIn).2.1).mp (Finset.mem_filter.mp huIn).2.2 hxu.2
      have hx_notX : x ∉ X := fun hxX =>
        huNotY (Finset.mem_filter.mpr ⟨huIn, ⟨x, hxX, hxu.2⟩⟩)
      have hx_all : x ∈ insert v (strictOut T.rel v ∪ strictIn T.rel v) := by
        rw [hpart]; exact Finset.mem_univ x
      rcases Finset.mem_insert.mp hx_all with h | h
      · exact False.elim (hxv_ne h)
      · rcases Finset.mem_union.mp h with hxOut | hxIn
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxOut, hx_notX⟩)
        · by_cases hxY : x ∈ Y
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxY)
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxIn, hxY⟩))
    have hIn_sum : ∑ u ∈ Z, (strictIn T.rel u).card =
        ∑ u ∈ Z, (strictIn T.rel u ∩ Z).card + ∑ u ∈ Z, (strictIn T.rel u ∩ Y).card +
        ∑ u ∈ Z, (strictIn T.rel u ∩ C).card := by
      have hrow : ∀ u ∈ Z, (strictIn T.rel u).card =
          (strictIn T.rel u ∩ Z).card + (strictIn T.rel u ∩ Y).card +
          (strictIn T.rel u ∩ C).card := by
        intro u huZ
        have heq : strictIn T.rel u =
            (strictIn T.rel u ∩ Z) ∪ (strictIn T.rel u ∩ Y) ∪ (strictIn T.rel u ∩ C) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hx
            rcases Finset.mem_union.mp (hIn_sub u huZ hx) with hxy | hc
            · rcases Finset.mem_union.mp hxy with hz1 | hy1
              · exact Or.inl (Or.inl ⟨hx, hz1⟩)
              · exact Or.inl (Or.inr ⟨hx, hy1⟩)
            · exact Or.inr ⟨hx, hc⟩
          · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
        conv_lhs => rw [heq]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdZC,
             Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdYC⟩),
          Finset.card_union_of_disjoint
            (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdZY)]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => hrow u hu
    have hZY_le : ∑ u ∈ Z, (strictIn T.rel u ∩ Y).card ≤ Z.card * Y.card := by
      calc ∑ u ∈ Z, (strictIn T.rel u ∩ Y).card
          ≤ ∑ _u ∈ Z, Y.card :=
            Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
        _ = Z.card * Y.card := by simp
    have hZC_le : ∑ u ∈ Z, (strictIn T.rel u ∩ C).card ≤ Z.card * C.card := by
      calc ∑ u ∈ Z, (strictIn T.rel u ∩ C).card
          ≤ ∑ _u ∈ Z, C.card :=
            Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_right
        _ = Z.card * C.card := by simp
    have hIn_deg_sum : ∑ u ∈ Z, (strictIn T.rel u).card = k * Z.card := by
      calc ∑ u ∈ Z, (strictIn T.rel u).card
          = ∑ _u ∈ Z, k := Finset.sum_congr rfl fun u _ => (regularTournament_in_card hReg).2 u
        _ = k * Z.card := by simp [mul_comm]
    have hZZ_sum := tournament_internal_in_sum hT Z
    have hZZ_eq3 : ∑ u ∈ Z, (strictIn T.rel u ∩ Z).card = 3 := by rw [hZeq3] at hZZ_sum; omega
    have hZY_eq : ∑ u ∈ Z, (strictIn T.rel u ∩ Y).card = Z.card * Y.card := by
      have h1 := hZY_le
      have h2 := hZC_le
      rw [hZeq3] at h1 h2 hIn_deg_sum
      rw [hYeq] at h1
      rw [hCeq] at h2
      rw [hZeq3, hYeq]
      omega
    have hZC_eq : ∑ u ∈ Z, (strictIn T.rel u ∩ C).card = Z.card * C.card := by
      have h1 := hZY_le
      have h2 := hZC_le
      rw [hZeq3] at h1 h2 hIn_deg_sum
      rw [hYeq] at h1
      rw [hCeq] at h2
      rw [hZeq3, hCeq]
      omega
    have hY_to_Z : ∀ u ∈ Z, strictIn T.rel u ∩ Y = Y :=
      sum_card_inter_eq_mul_imp_forall Z Y (fun u => strictIn T.rel u ∩ Y)
        (fun _ _ => Finset.inter_subset_right) hZY_eq
    have hC_to_Z : ∀ u ∈ Z, strictIn T.rel u ∩ C = C :=
      sum_card_inter_eq_mul_imp_forall Z C (fun u => strictIn T.rel u ∩ C)
        (fun _ _ => Finset.inter_subset_right) hZC_eq
    have hModZ : IsModule T Z := by
      intro u₁ hu₁ u₂ hu₂ w hwZ
      have hw_all : w ∈ insert v (strictOut T.rel v ∪ strictIn T.rel v) := by
        rw [hpart]; exact Finset.mem_univ w
      have hsame : ∀ u ∈ Z, (T.rel u w ↔ w = v ∨ w ∈ X) ∧ (T.rel w u ↔ w ∈ Y ∪ C) := by
        intro u huZ
        have huw_ne : u ≠ w := fun h => hwZ (h ▸ huZ)
        have huv : u ∈ strictIn T.rel v := hZ_sub huZ
        have huv_rel : T.rel u v := (Finset.mem_filter.mp huv).2.2
        have huv_ne : u ≠ v := (Finset.mem_filter.mp huv).2.1
        rcases Finset.mem_insert.mp hw_all with hw_v | hw'
        · have hv_notYC : w ∉ Y ∪ C := fun h => by
            rcases Finset.mem_union.mp h with hy | hc
            · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self v))
                (hw_v ▸ hY_sub hy)
            · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self v))
                (hw_v ▸ (Finset.mem_sdiff.mp hc).1)
          have hnvu : ¬ T.rel w u := by
            rw [hw_v]
            exact (hT u v huv_ne).mp huv_rel
          exact ⟨⟨fun _ => Or.inl hw_v, fun _ => hw_v ▸ huv_rel⟩,
                 ⟨fun h => False.elim (hnvu h), fun h => False.elim (hv_notYC h)⟩⟩
        · rcases Finset.mem_union.mp hw' with hwOut | hwIn
          · by_cases hwX : w ∈ X
            · have hnuw : ¬ T.rel w u := fun h =>
                (Finset.mem_sdiff.mp huZ).2 (Finset.mem_filter.mpr ⟨huv, ⟨w, hwX, h⟩⟩)
              have huw : T.rel u w := (hT u w huw_ne).mpr hnuw
              have hw_notYC : w ∉ Y ∪ C := fun h => by
                rcases Finset.mem_union.mp h with hy | hc
                · exact (Finset.disjoint_left.mp hd3 hwOut) (hY_sub hy)
                · exact (Finset.mem_sdiff.mp hc).2 hwX
              exact ⟨⟨fun _ => Or.inr hwX, fun _ => huw⟩,
                     ⟨fun h => False.elim (hnuw h), fun h => False.elim (hw_notYC h)⟩⟩
            · have hwC : w ∈ C := Finset.mem_sdiff.mpr ⟨hwOut, hwX⟩
              have hwu : T.rel w u := by
                have hmem : w ∈ strictIn T.rel u ∩ C := by rw [hC_to_Z u huZ]; exact hwC
                exact (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2.2
              have hnuw : ¬ T.rel u w := (hT w u huw_ne.symm).mp hwu
              have hw_notvX : ¬ (w = v ∨ w ∈ X) := by
                rintro (rfl | hx)
                · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self w)) hwOut
                · exact hwX hx
              exact ⟨⟨fun h => False.elim (hnuw h), fun h => False.elim (hw_notvX h)⟩,
                     ⟨fun _ => Finset.mem_union_right _ hwC, fun _ => hwu⟩⟩
          · have hwY : w ∈ Y := by
              by_contra hnotY
              exact hwZ (Finset.mem_sdiff.mpr ⟨hwIn, hnotY⟩)
            have hwu : T.rel w u := by
              have hmem : w ∈ strictIn T.rel u ∩ Y := by rw [hY_to_Z u huZ]; exact hwY
              exact (Finset.mem_filter.mp (Finset.mem_inter.mp hmem).1).2.2
            have hnuw : ¬ T.rel u w := (hT w u huw_ne.symm).mp hwu
            have hw_notvX : ¬ (w = v ∨ w ∈ X) := by
              rintro (rfl | hx)
              · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self w)) hwIn
              · exact (Finset.disjoint_left.mp hd3 (hX hx)) hwIn
            exact ⟨⟨fun h => False.elim (hnuw h), fun h => False.elim (hw_notvX h)⟩,
                   ⟨fun _ => Finset.mem_union_left _ hwY, fun _ => hwu⟩⟩
      exact ⟨(hsame u₁ hu₁).1.trans (hsame u₂ hu₂).1.symm,
             (hsame u₁ hu₁).2.trans (hsame u₂ hu₂).2.symm⟩
    refine ⟨hModZ, fun u huZ => ?_⟩
    have hdegu_in : (strictIn T.rel u).card =
        (strictIn T.rel u ∩ Z).card + (strictIn T.rel u ∩ Y).card +
        (strictIn T.rel u ∩ C).card := by
      have heq : strictIn T.rel u =
          (strictIn T.rel u ∩ Z) ∪ (strictIn T.rel u ∩ Y) ∪ (strictIn T.rel u ∩ C) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hIn_sub u huZ hx) with hxy | hc
          · rcases Finset.mem_union.mp hxy with hz1 | hy1
            · exact Or.inl (Or.inl ⟨hx, hz1⟩)
            · exact Or.inl (Or.inr ⟨hx, hy1⟩)
          · exact Or.inr ⟨hx, hc⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      conv_lhs => rw [heq]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdZC,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdYC⟩),
        Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdZY)]
    rw [(regularTournament_in_card hReg).2 u, hY_to_Z u huZ, hC_to_Z u huZ] at hdegu_in
    have hin1 : (strictIn T.rel u ∩ Z).card = 1 := by omega
    have hu_out_Z : ∀ w ∈ Z, w ≠ u → (w ∈ strictOut T.rel u ∩ Z ↔ w ∉ strictIn T.rel u ∩ Z) := by
      intro w hwZ hwu
      simp only [Finset.mem_inter, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h h2; exact (hT u w hwu.symm).mp h.1.2 h2.1.2
      · intro h; refine ⟨⟨hwu, (hT u w hwu.symm).mpr fun hwu_rel => h ⟨⟨hwu, hwu_rel⟩, hwZ⟩⟩, hwZ⟩
    have hsplit_Z : (strictOut T.rel u ∩ Z).card + (strictIn T.rel u ∩ Z).card = Z.card - 1 := by
      have hd_oi : Disjoint (strictOut T.rel u ∩ Z) (strictIn T.rel u ∩ Z) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have h1' := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        exact (hT u w h1'.1.symm).mp h1'.2 h2'.2
      have hunion : (strictOut T.rel u ∩ Z) ∪ (strictIn T.rel u ∩ Z) = Z.erase u := by
        ext w
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, strictOut, strictIn,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨⟨hwu, _⟩, hwZ⟩ | ⟨⟨hwu, _⟩, hwZ⟩) <;> exact ⟨hwu, hwZ⟩
        · rintro ⟨hwu, hwZ⟩
          by_cases huw : T.rel u w
          · exact Or.inl ⟨⟨hwu, huw⟩, hwZ⟩
          · exact Or.inr ⟨⟨hwu, (hT w u hwu).mpr huw⟩, hwZ⟩
      rw [← Finset.card_union_of_disjoint hd_oi, hunion, Finset.card_erase_of_mem huZ]
    omega

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.regular_violation_card_three_is_C3_module' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regular_violation_card_three_is_C3_module

open Classical in
/-- Corollary: Every `T1_only` Hall violation in a prime `k`-regular tournament has
`|X| ≥ 4 ∧ |Z| ≥ 4`. -/
theorem prime_regular_violation_card_ge_four {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) (hPrime : IsPrime T) (v : V)
    {X : Finset V} (hX : X ⊆ strictOut T.rel v)
    (hViol : ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card) :
    4 ≤ X.card ∧ 4 ≤ ((strictIn T.rel v) \
      ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u))).card := by
  classical
  have hneV : Nonempty V := ⟨v⟩
  obtain ⟨hX3, hZ3, _, h2ZX, hZ2X, hCardV⟩ := regular_violation_bounds hReg v hX hViol
  obtain ⟨hModX, hModZ⟩ := regular_violation_card_three_is_C3_module hReg v hX hViol
  let Y := (strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)
  let Z := (strictIn T.rel v) \ Y
  have hXne3 : X.card ≠ 3 := fun h3 => by
    rcases hPrime X (hModX h3).1 with h1 | hfull
    · omega
    · have hXk : X.card ≤ k := by
        simpa [hReg.2 v] using Finset.card_le_card hX
      omega
  have hZne3 : Z.card ≠ 3 := fun h3 => by
    rcases hPrime Z (hModZ h3).1 with h1 | hfull
    · omega
    · have hZk : Z.card ≤ k := by
        have hsub : Z ⊆ strictIn T.rel v := Finset.sdiff_subset
        simpa [(regularTournament_in_card hReg).2 v] using Finset.card_le_card hsub
      omega
  dsimp only [Z, Y] at hZne3 ⊢
  exact ⟨by omega, by omega⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.prime_regular_violation_card_ge_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prime_regular_violation_card_ge_four

/-- Corollary: Every `k`-regular tournament with `|V| ≤ 9` wins unweighted `T1_only` at every
vertex, satisfies `PureType2Cert T (1/n)`, and satisfies `UniversalCoupledCFZ` for 100% of ALL
nonnegative real weights `w : V → ℝ`. -/
theorem regular_card_le_nine_all_realWeights_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k)
    (hn : Fintype.card V ≤ 9) :
    (∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v) ∧
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → UniversalCoupledCFZ T.rel w := by
  classical
  have hAllT1 : ∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v := by
    intro v
    refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    by_contra hlt
    push Not at hlt
    have hViol : ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card := by
      exact_mod_cast hlt
    obtain ⟨hX3, hZ3, _, _, hZ2X, hCardV⟩ := regular_violation_bounds hReg v hX hViol
    omega
  obtain ⟨hpure, hall⟩ := allVertex_T1_implies_all_realWeights_univCFZ hReg hAllT1
  exact ⟨hAllT1, hpure, fun w hw => (hall w hw).2⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.regular_card_le_nine_all_realWeights_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regular_card_le_nine_all_realWeights_univCFZ

/-- Corollary: Every prime `k`-regular tournament with `|V| ≤ 13` wins unweighted `T1_only` at
every vertex, satisfies `PureType2Cert T (1/n)`, and satisfies `UniversalCoupledCFZ` for 100% of
ALL nonnegative real weights `w : V → ℝ`. -/
theorem prime_regular_card_le_thirteen_all_realWeights_univCFZ {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k)
    (hPrime : IsPrime T) (hn : Fintype.card V ≤ 13) :
    (∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v) ∧
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → UniversalCoupledCFZ T.rel w := by
  classical
  have hAllT1 : ∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v := by
    intro v
    refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    by_contra hlt
    push Not at hlt
    have hViol : ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card := by
      exact_mod_cast hlt
    obtain ⟨_, _, _, _, hZ2X, hCardV⟩ := regular_violation_bounds hReg v hX hViol
    obtain ⟨hX4, hZ4⟩ := prime_regular_violation_card_ge_four hReg hPrime v hX hViol
    omega
  obtain ⟨hpure, hall⟩ := allVertex_T1_implies_all_realWeights_univCFZ hReg hAllT1
  exact ⟨hAllT1, hpure, fun w hw => (hall w hw).2⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.prime_regular_card_le_thirteen_all_realWeights_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prime_regular_card_le_thirteen_all_realWeights_univCFZ

private lemma skewMat_row_sum_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) (i : V) :
    ∑ j : V, ((skewMat T i j : ℤ) : ℝ) = 0 := by
  classical
  have hneV : Nonempty V := ⟨i⟩
  obtain ⟨hd1, hd2, hd3, hpart⟩ := tournament_three_way_partition hReg.1 i
  have hi_not : i ∉ strictOut T.rel i ∪ strictIn T.rel i := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self i)) h1
    · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self i)) h2
  have h0 : ((skewMat T i i : ℤ) : ℝ) = 0 := by simp [skewMat]
  have hOut : ∑ j ∈ strictOut T.rel i, ((skewMat T i j : ℤ) : ℝ) = (k : ℝ) := by
    calc ∑ j ∈ strictOut T.rel i, ((skewMat T i j : ℤ) : ℝ)
        = ∑ _j ∈ strictOut T.rel i, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          simp [skewMat, hj'.1.symm, hj'.2]
      _ = (strictOut T.rel i).card := by simp
      _ = (k : ℝ) := by rw [hReg.2 i]
  have hIn : ∑ j ∈ strictIn T.rel i, ((skewMat T i j : ℤ) : ℝ) = -(k : ℝ) := by
    calc ∑ j ∈ strictIn T.rel i, ((skewMat T i j : ℤ) : ℝ)
        = ∑ _j ∈ strictIn T.rel i, (-1 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := (Finset.mem_filter.mp hj).2
          have hnij : ¬ T.rel i j := (hReg.1 j i hj'.1).mp hj'.2
          simp [skewMat, hj'.1.symm, hnij]
      _ = -((strictIn T.rel i).card : ℝ) := by simp
      _ = -(k : ℝ) := by rw [(regularTournament_in_card hReg).2 i]
  calc ∑ j : V, ((skewMat T i j : ℤ) : ℝ)
      = ∑ j ∈ insert i (strictOut T.rel i ∪ strictIn T.rel i), ((skewMat T i j : ℤ) : ℝ) := by
        rw [hpart]
    _ = ((skewMat T i i : ℤ) : ℝ) +
          ((∑ j ∈ strictOut T.rel i, ((skewMat T i j : ℤ) : ℝ)) +
            ∑ j ∈ strictIn T.rel i, ((skewMat T i j : ℤ) : ℝ)) := by
        rw [Finset.sum_insert hi_not, Finset.sum_union hd3]
    _ = 0 := by rw [h0, hOut, hIn]; ring

/-- Elementary Cauchy–Schwarz spectral lower bound for a block structure `(v, A, B)` in a
`k`-regular tournament with `v → A`, `B → v`, `B → A`:
`a * n / (n - a - 1) + n * (a + 1) * b / (n - a - b - 1) ≤ σ2`. -/
theorem balanced_spectral_obstruction_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) (v : V)
    {A B : Finset V} (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hv_to_A : ∀ a ∈ A, T.rel v a)
    (hB_to_v : ∀ b ∈ B, T.rel b v)
    (hB_to_A : ∀ b ∈ B, ∀ a ∈ A, T.rel b a)
    (hRoom : A.card + B.card + 1 < Fintype.card V)
    {σ2 : ℝ}
    (hSpec : ∀ x : V → ℝ,
      (∑ i : V, (∑ j : V, ((skewMat T i j : ℤ) : ℝ) * x j) ^ 2) ≤ σ2 * ∑ i : V, (x i) ^ 2) :
    let n : ℝ := (Fintype.card V : ℝ)
    let a : ℝ := (A.card : ℝ)
    let b : ℝ := (B.card : ℝ)
    a * n / (n - a - 1) + n * (a + 1) * b / (n - a - b - 1) ≤ σ2 := by
  classical
  intro n a b
  let S : Finset V := insert v A
  let R : Finset V := (Finset.univ \ S) \ B
  have hS_card : S.card = A.card + 1 := Finset.card_insert_of_notMem hvA
  have hSB_disj : Disjoint S B := by
    rw [Finset.disjoint_left]
    intro x hxS hxB
    rcases Finset.mem_insert.mp hxS with rfl | hxA
    · exact hvB hxB
    · exact (Finset.disjoint_left.mp hAB hxA) hxB
  have hB_sub : B ⊆ Finset.univ \ S := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hSB_disj hx⟩
  have hR_card : R.card + B.card + S.card = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card hB_sub
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at h2
    change R.card + B.card = (Finset.univ \ S).card at h1
    omega
  have ha_pos : (0 : ℝ) < a := by dsimp only [a]; exact_mod_cast hA_ne.card_pos
  have hb_pos : (0 : ℝ) < b := by dsimp only [b]; exact_mod_cast hB_ne.card_pos
  have hR_pos_nat : 0 < R.card := by omega
  have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos_nat
  have hR_real : (R.card : ℝ) = n - a - b - 1 := by
    have h1 : (R.card : ℝ) + b + (a + 1) = n := by
      have hcast : (R.card : ℝ) + (B.card : ℝ) + (S.card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast hR_card
      have hSc : (S.card : ℝ) = a + 1 := by dsimp only [a]; exact_mod_cast hS_card
      linarith
    linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hna1_pos : (0 : ℝ) < n - a - 1 := by linarith
  have hnab1_pos : (0 : ℝ) < n - a - b - 1 := by linarith
  let x : V → ℝ := fun i => (if i ∈ S then (1 : ℝ) else 0) - (a + 1) / n
  have hx_norm : ∑ i : V, (x i) ^ 2 = (a + 1) * (n - a - 1) / n := by
    have h1 : ∀ i : V, (x i) ^ 2 =
        if i ∈ S then (1 - (a + 1) / n) ^ 2 else ((a + 1) / n) ^ 2 := by
      intro i
      dsimp only [x]
      split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_ite]
    have hf1 : (Finset.univ.filter (fun i : V => i ∈ S)) = S := by
      ext i; simp
    have hf2 : (Finset.univ.filter (fun i : V => i ∉ S)) = Finset.univ \ S := by
      ext i; simp
    rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hs1 : (S.card : ℝ) = a + 1 := by dsimp only [a]; exact_mod_cast hS_card
    have hs2 : ((Finset.univ \ S).card : ℝ) = n - (a + 1) := by
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ] at h2
      have h2' : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = n := by
        dsimp only [n]; exact_mod_cast h2
      linarith
    rw [hs1, hs2]
    field_simp
    ring
  let g : V → ℝ := fun i => ∑ j ∈ S, ((skewMat T i j : ℤ) : ℝ)
  have hMx : ∀ i : V, ∑ j : V, ((skewMat T i j : ℤ) : ℝ) * x j = g i := by
    intro i
    have hx_expand : ∀ j : V, ((skewMat T i j : ℤ) : ℝ) * x j =
        (if j ∈ S then ((skewMat T i j : ℤ) : ℝ) else 0) -
          ((a + 1) / n) * ((skewMat T i j : ℤ) : ℝ) := by
      intro j
      dsimp only [x]
      split_ifs <;> ring
    simp_rw [hx_expand, Finset.sum_sub_distrib, ← Finset.mul_sum, skewMat_row_sum_zero hReg i,
      mul_zero, sub_zero, ← Finset.sum_filter]
    congr 1
    ext j; simp
  have hgv : g v = a := by
    dsimp only [g, S]
    rw [Finset.sum_insert hvA]
    have hv0 : ((skewMat T v v : ℤ) : ℝ) = 0 := by simp [skewMat]
    have hA_sum : ∑ j ∈ A, ((skewMat T v j : ℤ) : ℝ) = a := by
      calc ∑ j ∈ A, ((skewMat T v j : ℤ) : ℝ)
          = ∑ _j ∈ A, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : v ≠ j := fun h => hvA (h ▸ hj)
            simp [skewMat, hne, hv_to_A j hj]
        _ = a := by simp [a]
    rw [hv0, zero_add, hA_sum]
  have hgS_sum : ∑ i ∈ S, g i = 0 := by
    have hneg : ∑ i ∈ S, g i = - ∑ i ∈ S, g i := by
      calc ∑ i ∈ S, g i
          = ∑ i ∈ S, ∑ j ∈ S, ((skewMat T i j : ℤ) : ℝ) := rfl
        _ = ∑ j ∈ S, ∑ i ∈ S, ((skewMat T i j : ℤ) : ℝ) := Finset.sum_comm
        _ = ∑ j ∈ S, ∑ i ∈ S, -((skewMat T j i : ℤ) : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hsk : skewMat T i j = -skewMat T j i := by
              simpa [Matrix.transpose_apply] using
                congrFun (congrFun (skewMat_transpose hReg.1) j) i
            rw [hsk, Int.cast_neg]
        _ = - ∑ j ∈ S, ∑ i ∈ S, ((skewMat T j i : ℤ) : ℝ) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  have hgA_sq : a ≤ ∑ i ∈ A, (g i) ^ 2 := by
    have hgA_sum : ∑ i ∈ A, g i = -a := by
      have h1 : ∑ i ∈ S, g i = g v + ∑ i ∈ A, g i := Finset.sum_insert hvA
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq_real A g
    rw [hgA_sum] at hcs
    have h1 : a * a ≤ a * ∑ i ∈ A, (g i) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left h1 ha_pos
  have hgS_sq : a * (a + 1) ≤ ∑ i ∈ S, (g i) ^ 2 := by
    have h1 : ∑ i ∈ S, (g i) ^ 2 = (g v) ^ 2 + ∑ i ∈ A, (g i) ^ 2 := Finset.sum_insert hvA
    rw [h1, hgv]
    nlinarith
  have hgB_val : ∀ u ∈ B, g u = a + 1 := by
    intro u huB
    dsimp only [g, S]
    rw [Finset.sum_insert hvA]
    have huv_ne : u ≠ v := fun h => hvB (h ▸ huB)
    have huv : ((skewMat T u v : ℤ) : ℝ) = 1 := by simp [skewMat, huv_ne, hB_to_v u huB]
    have hA_sum : ∑ j ∈ A, ((skewMat T u j : ℤ) : ℝ) = a := by
      calc ∑ j ∈ A, ((skewMat T u j : ℤ) : ℝ)
          = ∑ _j ∈ A, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have huj_ne : u ≠ j := fun h => (Finset.disjoint_left.mp hAB hj) (h ▸ huB)
            simp [skewMat, huj_ne, hB_to_A u huB j hj]
        _ = a := by simp [a]
    rw [huv, hA_sum]; ring
  have hgB_sum : ∑ u ∈ B, g u = b * (a + 1) := by
    calc ∑ u ∈ B, g u
        = ∑ _u ∈ B, (a + 1) := Finset.sum_congr rfl fun u hu => hgB_val u hu
      _ = b * (a + 1) := by dsimp only [b]; simp; ring
  have hgB_sq : ∑ u ∈ B, (g u) ^ 2 = b * (a + 1) ^ 2 := by
    calc ∑ u ∈ B, (g u) ^ 2
        = ∑ _u ∈ B, (a + 1) ^ 2 := Finset.sum_congr rfl fun u hu => by rw [hgB_val u hu]
      _ = b * (a + 1) ^ 2 := by dsimp only [b]; simp
  have hpart_all : S ∪ B ∪ R = Finset.univ := by
    ext i
    simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdSR : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro i hiS hiR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiR).1).2 hiS
  have hdBR : Disjoint B R := disjoint_sdiff_self_right
  have htot_sum : ∑ i : V, g i = 0 := by
    calc ∑ i : V, g i
        = ∑ i : V, ∑ j ∈ S, ((skewMat T i j : ℤ) : ℝ) := rfl
      _ = ∑ j ∈ S, ∑ i : V, ((skewMat T i j : ℤ) : ℝ) := Finset.sum_comm
      _ = ∑ j ∈ S, ∑ i : V, -((skewMat T j i : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hsk : skewMat T i j = -skewMat T j i := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun (skewMat_transpose hReg.1) j) i
          rw [hsk, Int.cast_neg]
      _ = ∑ j ∈ S, - ∑ i : V, ((skewMat T j i : ℤ) : ℝ) :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_neg_distrib]
      _ = ∑ j ∈ S, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [skewMat_row_sum_zero hReg j, neg_zero]
      _ = 0 := Finset.sum_const_zero
  have hgR_sum : ∑ i ∈ R, g i = -(b * (a + 1)) := by
    have hsplit : ∑ i : V, g i = (∑ i ∈ S, g i) + (∑ i ∈ B, g i) + ∑ i ∈ R, g i := by
      calc ∑ i : V, g i
          = ∑ i ∈ S ∪ B ∪ R, g i := by rw [hpart_all]
        _ = (∑ i ∈ S ∪ B, g i) + ∑ i ∈ R, g i :=
            Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdSR, hdBR⟩)
        _ = (∑ i ∈ S, g i) + (∑ i ∈ B, g i) + ∑ i ∈ R, g i := by
            rw [Finset.sum_union hSB_disj]
    linarith [htot_sum, hgS_sum, hgB_sum]
  have hgR_sq : (b * (a + 1)) ^ 2 / (n - a - b - 1) ≤ ∑ i ∈ R, (g i) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq_real R g
    rw [hgR_sum, hR_real] at hcs
    rw [div_le_iff₀ hnab1_pos]
    nlinarith
  have hg_all_sq :
      a * (a + 1) + b * (a + 1) ^ 2 + (b * (a + 1)) ^ 2 / (n - a - b - 1) ≤
        ∑ i : V, (g i) ^ 2 := by
    have hsplit : ∑ i : V, (g i) ^ 2 =
        (∑ i ∈ S, (g i) ^ 2) + (∑ i ∈ B, (g i) ^ 2) + ∑ i ∈ R, (g i) ^ 2 := by
      calc ∑ i : V, (g i) ^ 2
          = ∑ i ∈ S ∪ B ∪ R, (g i) ^ 2 := by rw [hpart_all]
        _ = (∑ i ∈ S ∪ B, (g i) ^ 2) + ∑ i ∈ R, (g i) ^ 2 :=
            Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdSR, hdBR⟩)
        _ = (∑ i ∈ S, (g i) ^ 2) + (∑ i ∈ B, (g i) ^ 2) + ∑ i ∈ R, (g i) ^ 2 := by
            rw [Finset.sum_union hSB_disj]
    linarith [hgS_sq, hgB_sq, hgR_sq]
  have hSpec_g : ∑ i : V, (g i) ^ 2 ≤ σ2 * ((a + 1) * (n - a - 1) / n) := by
    have h := hSpec x
    simp_rw [hMx] at h
    rw [hx_norm] at h
    exact h
  have hnorm_pos : 0 < (a + 1) * (n - a - 1) / n :=
    div_pos (mul_pos (by linarith) hna1_pos) hn_pos
  have hfinal :
      (a * n / (n - a - 1) + n * (a + 1) * b / (n - a - b - 1)) *
          ((a + 1) * (n - a - 1) / n) =
        a * (a + 1) + b * (a + 1) ^ 2 + (b * (a + 1)) ^ 2 / (n - a - b - 1) := by
    field_simp
    ring
  have hcomb :
      (a * n / (n - a - 1) + n * (a + 1) * b / (n - a - b - 1)) *
          ((a + 1) * (n - a - 1) / n) ≤
        σ2 * ((a + 1) * (n - a - 1) / n) := by
    linarith [hfinal, hg_all_sq, hSpec_g]
  exact le_of_mul_le_mul_right hcomb hnorm_pos

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.balanced_spectral_obstruction_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_spectral_obstruction_bound

private lemma spectral_min_lower_bound {n k x z x0 : ℕ} {σ2 : ℝ}
    (hk : n = 2 * k + 1) (hx0 : 3 ≤ x0) (_hn_lo : 4 * x0 - 1 ≤ n)
    (hx : x0 ≤ x) (hz : x0 ≤ z)
    (hsum : k + 1 ≤ x + z) (h2x : 2 * x + z ≤ 2 * k - 1) (h2z : x + 2 * z ≤ 2 * k - 1)
    (hfxz : (x : ℝ) * n / ((n : ℝ) - x - 1) +
      (n : ℝ) * ((x : ℝ) + 1) * z / ((n : ℝ) - x - z - 1) ≤ σ2)
    (hfzx : (z : ℝ) * n / ((n : ℝ) - z - 1) +
      (n : ℝ) * ((z : ℝ) + 1) * x / ((n : ℝ) - z - x - 1) ≤ σ2) :
    ((x0 : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 2 * (x0 : ℝ) + 1) / ((n : ℝ) - 3) +
      (x0 : ℝ) * (n : ℝ) / ((n : ℝ) - x0 - 1) ≤ σ2 := by
  have hroom : x + z + 5 ≤ n := by omega
  have h_core : ∀ m M : ℕ, x0 ≤ m → m ≤ M → m + M ≥ k + 1 → m + 2 * M ≤ 2 * k - 1 →
      (m : ℝ) * n / ((n : ℝ) - m - 1) +
        (n : ℝ) * ((m : ℝ) + 1) * M / ((n : ℝ) - m - M - 1) ≤ σ2 →
      ((x0 : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 2 * (x0 : ℝ) + 1) / ((n : ℝ) - 3) +
        (x0 : ℝ) * (n : ℝ) / ((n : ℝ) - x0 - 1) ≤ σ2 := by
    intro m M hm0 hmM hsumM h2M hbound
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn3_pos : (0 : ℝ) < (n : ℝ) - 3 := by
      have : (3 : ℝ) < n := by exact_mod_cast (by omega : 3 < n)
      linarith
    have hnx0_pos : (0 : ℝ) < (n : ℝ) - x0 - 1 := by
      have : (x0 : ℝ) + 1 < n := by exact_mod_cast (by omega : x0 + 1 < n)
      linarith
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - m - 1 := by
      have : (m : ℝ) + 1 < n := by exact_mod_cast (by omega : m + 1 < n)
      linarith
    have hnmM1_pos : (0 : ℝ) < (n : ℝ) - m - M - 1 := by
      have : (m : ℝ) + M + 1 < n := by exact_mod_cast (by omega : m + M + 1 < n)
      linarith
    have hterm1 : (x0 : ℝ) * n / ((n : ℝ) - x0 - 1) ≤ (m : ℝ) * n / ((n : ℝ) - m - 1) := by
      rw [div_le_div_iff₀ hnx0_pos hnm1_pos]
      have hmx0 : (x0 : ℝ) ≤ m := by exact_mod_cast hm0
      have hid : (m : ℝ) * n * ((n : ℝ) - x0 - 1) - x0 * n * ((n : ℝ) - m - 1) =
          (n : ℝ) * (((n : ℝ) - 1) * ((m : ℝ) - x0)) := by ring
      have hrhs : 0 ≤ (n : ℝ) * (((n : ℝ) - 1) * ((m : ℝ) - x0)) :=
        mul_nonneg (le_of_lt hn_pos) (mul_nonneg (by linarith) (by linarith))
      linarith
    have hterm2 :
        ((x0 : ℝ) + 1) * n * ((n : ℝ) - 2 * x0 + 1) / ((n : ℝ) - 3) ≤
          (n : ℝ) * ((m : ℝ) + 1) * M / ((n : ℝ) - m - M - 1) := by
      rw [div_le_div_iff₀ hn3_pos hnmM1_pos]
      have hm_r : (x0 : ℝ) ≤ m := by exact_mod_cast hm0
      have hx0_r : (3 : ℝ) ≤ x0 := by exact_mod_cast hx0
      have hM_r : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have hn_r : (n : ℝ) = 2 * k + 1 := by exact_mod_cast hk
      have hsum_r : (k : ℝ) + 1 ≤ m + M := by exact_mod_cast hsumM
      by_cases h4m : 4 * m ≤ n + 1
      · have hM_lo : ((n : ℝ) + 1) / 2 - m ≤ M := by linarith
        have hden_le : (n : ℝ) - m - M - 1 ≤ ((n : ℝ) - 3) / 2 := by linarith
        have hnum_mid :
            ((x0 : ℝ) + 1) * ((n : ℝ) - 2 * x0 + 1) ≤ 2 * ((m : ℝ) + 1) * M := by
          have hq : 0 ≤ ((m : ℝ) - x0) * (((n : ℝ) + 1) / 2 - x0 - 1 - m) := by
            by_cases heq : m = x0
            · rw [heq]; ring_nf; exact le_rfl
            · have hm1 : x0 + 1 ≤ m := by omega
              have hn_big : 4 * x0 + 3 ≤ n := by omega
              have hn_big_r : 4 * (x0 : ℝ) + 3 ≤ n := by exact_mod_cast hn_big
              have h4m_r : 4 * (m : ℝ) ≤ n + 1 := by exact_mod_cast h4m
              exact mul_nonneg (by linarith) (by linarith)
          have h2M_lo : (n : ℝ) + 1 - 2 * m ≤ 2 * M := by linarith
          nlinarith
        have h1 : ((x0 : ℝ) + 1) * n * ((n : ℝ) - 2 * x0 + 1) * ((n : ℝ) - m - M - 1) ≤
            (n * (2 * ((m : ℝ) + 1) * M)) * (((n : ℝ) - 3) / 2) :=
          mul_le_mul (by nlinarith) hden_le (le_of_lt hnmM1_pos) (by positivity)
        linarith
      · have h4m_gt : n + 2 ≤ 4 * m := by omega
        have h4m_r : (n : ℝ) + 2 ≤ 4 * m := by exact_mod_cast h4m_gt
        have hden_le : (n : ℝ) - m - M - 1 ≤ ((n : ℝ) - 3) / 2 := by linarith
        have hx0_r : (3 : ℝ) ≤ x0 := by exact_mod_cast hx0
        have hquad : 0 ≤ ((n : ℝ) - 4 * x0) ^ 2 + 8 * x0 + 4 := by positivity
        have hnum_mid :
            ((x0 : ℝ) + 1) * ((n : ℝ) - 2 * x0 + 1) ≤ 2 * ((m : ℝ) + 1) * M := by
          have h1 : 16 * ((m : ℝ) + 1) * m ≥ (n + 6) * (n + 2) := by nlinarith
          have h2 : 8 * ((x0 : ℝ) + 1) * ((n : ℝ) - 2 * x0 + 1) ≤ (n + 6) * (n + 2) := by
            linarith
          have h3 : ((m : ℝ) + 1) * m ≤ ((m : ℝ) + 1) * M := by nlinarith
          linarith
        have h1 : ((x0 : ℝ) + 1) * n * ((n : ℝ) - 2 * x0 + 1) * ((n : ℝ) - m - M - 1) ≤
            (n * (2 * ((m : ℝ) + 1) * M)) * (((n : ℝ) - 3) / 2) :=
          mul_le_mul (by nlinarith) hden_le (le_of_lt hnmM1_pos) (by positivity)
        linarith
    linarith [hterm1, hterm2, hbound]
  rcases le_total x z with hle | hle
  · exact h_core x z hx hle hsum h2z hfxz
  · exact h_core z x hz hle (by omega) (by omega) hfzx

open Classical in
private lemma spectral_expander_core {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k) (x0 : ℕ) (hx0 : 3 ≤ x0)
    (hn_lo : 4 * x0 - 1 ≤ Fintype.card V)
    (hNoSmall : ∀ v : V, ∀ X : Finset V, X ⊆ strictOut T.rel v →
      ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card →
      x0 ≤ X.card ∧
        x0 ≤ ((strictIn T.rel v) \
          ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u))).card)
    {σ2 : ℝ}
    (hSpec : ∀ x : V → ℝ,
      (∑ i : V, (∑ j : V, ((skewMat T i j : ℤ) : ℝ) * x j) ^ 2) ≤ σ2 * ∑ i : V, (x i) ^ 2)
    (hGap : σ2 < ((x0 : ℝ) + 1) * (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) - 2 * (x0 : ℝ) + 1) / ((Fintype.card V : ℝ) - 3) +
      (x0 : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - x0 - 1)) :
    (∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v) ∧
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → UniversalCoupledCFZ T.rel w := by
  classical
  have hAllT1 : ∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v := by
    intro v
    refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    by_contra hlt
    push Not at hlt
    have hViol : ((strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card := by
      exact_mod_cast hlt
    let Y := (strictIn T.rel v).filter (fun u => ∃ b ∈ X, T.rel b u)
    let Z := (strictIn T.rel v) \ Y
    obtain ⟨_, _, hXZ_lo, h2ZX, hZ2X, hCardV⟩ := regular_violation_bounds hReg v hX hViol
    obtain ⟨hXx0, hZx0⟩ := hNoSmall v X hX hViol
    have hT := hReg.1
    obtain ⟨hd1, hd2, hd3, _⟩ := tournament_three_way_partition hT v
    have hY_sub : Y ⊆ strictIn T.rel v :=
      Finset.filter_subset (fun u => ∃ b ∈ X, T.rel b u) (strictIn T.rel v)
    have hZ_sub : Z ⊆ strictIn T.rel v := Finset.sdiff_subset
    have hvX : v ∉ X := fun hv =>
      (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self v)) (hX hv)
    have hvZ : v ∉ Z := fun hv =>
      (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self v)) (hZ_sub hv)
    have hXZ_disj : Disjoint X Z :=
      Finset.disjoint_of_subset_left hX (Finset.disjoint_of_subset_right hZ_sub hd3)
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hZ_ne : Z.Nonempty := Finset.card_pos.mp (by dsimp only [Z, Y]; omega)
    have hv_to_X : ∀ b ∈ X, T.rel v b := fun b hb => (Finset.mem_filter.mp (hX hb)).2.2
    have hZ_to_v : ∀ u ∈ Z, T.rel u v := fun u hu => (Finset.mem_filter.mp (hZ_sub hu)).2.2
    have hZ_to_X : ∀ u ∈ Z, ∀ b ∈ X, T.rel u b := by
      intro u hu b hb
      have huIn := (Finset.mem_sdiff.mp hu).1
      have huNotY := (Finset.mem_sdiff.mp hu).2
      have hne : u ≠ b := fun h => (Finset.disjoint_left.mp hXZ_disj hb) (h ▸ hu)
      have hnbu : ¬ T.rel b u := fun h => huNotY (Finset.mem_filter.mpr ⟨huIn, ⟨b, hb, h⟩⟩)
      exact (hT u b hne).mpr hnbu
    have hRoom : X.card + Z.card + 1 < Fintype.card V := by dsimp only [Z, Y]; omega
    have hfxz := balanced_spectral_obstruction_bound hReg v hvX hvZ hXZ_disj hX_ne hZ_ne
      hv_to_X hZ_to_v hZ_to_X hRoom hSpec
    have hReg_op : IsRegularTournament T.transpose k := by
      refine ⟨isTournament_transpose hT, fun u => ?_⟩
      have heq : strictOut T.transpose.rel u = strictIn T.rel u := rfl
      rw [heq]
      exact (regularTournament_in_card hReg).2 u
    have hSpec_op : ∀ y : V → ℝ,
        (∑ i : V, (∑ j : V, ((skewMat T.transpose i j : ℤ) : ℝ) * y j) ^ 2) ≤
          σ2 * ∑ i : V, (y i) ^ 2 := by
      intro y
      have hrow_sq : ∀ i : V,
          (∑ j : V, ((skewMat T.transpose i j : ℤ) : ℝ) * y j) ^ 2 =
            (∑ j : V, ((skewMat T i j : ℤ) : ℝ) * y j) ^ 2 := by
        intro i
        have hneg : ∑ j : V, ((skewMat T.transpose i j : ℤ) : ℝ) * y j =
            - ∑ j : V, ((skewMat T i j : ℤ) : ℝ) * y j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp [skewMat]
          · by_cases hji : T.rel j i
            · have hnij : ¬ T.rel i j := (hT j i (Ne.symm hij)).mp hji
              simp [skewMat, hij, ReflRel.transpose, hji, hnij]
            · have hij_rel : T.rel i j := (hT i j hij).mpr hji
              simp [skewMat, hij, ReflRel.transpose, hji, hij_rel]
        rw [hneg, neg_sq]
      simp_rw [hrow_sq]
      exact hSpec y
    have hfzx := balanced_spectral_obstruction_bound hReg_op v hvZ hvX hXZ_disj.symm hZ_ne hX_ne
      (fun u hu => hZ_to_v u hu) (fun b hb => hv_to_X b hb)
      (fun b hb u hu => hZ_to_X u hu b hb) (by dsimp only [Z, Y]; omega) hSpec_op
    have hmin := spectral_min_lower_bound hCardV hx0 hn_lo hXx0 hZx0 hXZ_lo
      (by dsimp only [Z, Y] at *; omega) (by dsimp only [Z, Y] at *; omega) hfxz hfzx
    linarith [hmin, hGap]
  obtain ⟨hpure, hall⟩ := allVertex_T1_implies_all_realWeights_univCFZ hReg hAllT1
  exact ⟨hAllT1, hpure, fun w hw => (hall w hw).2⟩

/-- **Flagship Theorem 3C(1) (`regular_spectral_expander_allRealWeights_univCFZ`):**
General `k`-regular spectral expander closure (`n ≥ 11`): if `‖(A_T - A_T^T) x‖_2^2 ≤ σ^2 ‖x‖_2^2`
with `σ^2 < 4n(n-5)/(n-3) + 3n/(n-4)`, then EVERY vertex wins unweighted `T1_only`, `PureType2(1/n)`
holds, and `UniversalCoupledCFZ T w` holds for **100% of ALL nonnegative real weights `w ≥ 0`**! -/
theorem regular_spectral_expander_allRealWeights_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k)
    (hn : 11 ≤ Fintype.card V) {σ2 : ℝ}
    (hSpec : ∀ x : V → ℝ,
      (∑ i : V, (∑ j : V, ((skewMat T i j : ℤ) : ℝ) * x j) ^ 2) ≤ σ2 * ∑ i : V, (x i) ^ 2)
    (hGap : σ2 < 4 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 5) /
        ((Fintype.card V : ℝ) - 3) +
      3 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 4)) :
    (∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v) ∧
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → UniversalCoupledCFZ T.rel w := by
  refine spectral_expander_core hReg 3 (le_refl 3) hn (fun v X hX hViol => ?_) hSpec
    (by
      have hGap' : σ2 < ((3 : ℝ) + 1) * (Fintype.card V : ℝ) *
          ((Fintype.card V : ℝ) - 2 * (3 : ℝ) + 1) / ((Fintype.card V : ℝ) - 3) +
          (3 : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (3 : ℝ) - 1) := by
        have h_eq : ((3 : ℝ) + 1) * (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ) - 2 * (3 : ℝ) + 1) / ((Fintype.card V : ℝ) - 3) +
            (3 : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (3 : ℝ) - 1) =
            4 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 5) /
              ((Fintype.card V : ℝ) - 3) +
            3 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 4) := by ring
        linarith
      simpa using hGap')
  obtain ⟨hX3, hZ3, _, _, _, _⟩ := regular_violation_bounds hReg v hX hViol
  exact ⟨hX3, hZ3⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.regular_spectral_expander_allRealWeights_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regular_spectral_expander_allRealWeights_univCFZ

/-- **Flagship Theorem 3C(2) (`prime_regular_spectral_5n_allRealWeights_univCFZ`):**
Super-random `5n > 4n` prime spectral expander closure (`n ≥ 15`): if `T` is prime `k`-regular
and `‖(A_T - A_T^T) x‖_2^2 ≤ σ^2 ‖x‖_2^2` with **`σ^2 < 5n(n-7)/(n-3) + 4n/(n-5)`**
(strictly beating the Wigner/Bai–Yin `4n` edge!), then EVERY vertex wins unweighted `T1_only`,
`PureType2(1/n)` holds, and `UniversalCoupledCFZ T w` holds for **100% of ALL `w ≥ 0`**! -/
theorem prime_regular_spectral_5n_allRealWeights_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k)
    (hPrime : IsPrime T) (hn : 15 ≤ Fintype.card V) {σ2 : ℝ}
    (hSpec : ∀ x : V → ℝ,
      (∑ i : V, (∑ j : V, ((skewMat T i j : ℤ) : ℝ) * x j) ^ 2) ≤ σ2 * ∑ i : V, (x i) ^ 2)
    (hGap : σ2 < 5 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 7) /
        ((Fintype.card V : ℝ) - 3) +
      4 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 5)) :
    (∀ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v) ∧
    PureType2Cert T (fun _ => (1 : ℝ) / Fintype.card V) ∧
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → UniversalCoupledCFZ T.rel w := by
  refine spectral_expander_core hReg 4 (by decide) hn
    (fun v X hX hViol => prime_regular_violation_card_ge_four hReg hPrime v hX hViol) hSpec
    (by
      have hGap' : σ2 < ((4 : ℝ) + 1) * (Fintype.card V : ℝ) *
          ((Fintype.card V : ℝ) - 2 * (4 : ℝ) + 1) / ((Fintype.card V : ℝ) - 3) +
          (4 : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (4 : ℝ) - 1) := by
        have h_eq : ((4 : ℝ) + 1) * (Fintype.card V : ℝ) *
            ((Fintype.card V : ℝ) - 2 * (4 : ℝ) + 1) / ((Fintype.card V : ℝ) - 3) +
            (4 : ℝ) * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - (4 : ℝ) - 1) =
            5 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 7) /
              ((Fintype.card V : ℝ) - 3) +
            4 * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 5) := by ring
        linarith
      simpa using hGap')

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.prime_regular_spectral_5n_allRealWeights_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prime_regular_spectral_5n_allRealWeights_univCFZ

end Theorem3LocalC3AndSpectral

/-! ## Section 4: `Balanced_T1_only ↔ Regular_T1_only` & `G_7` Sparse Winner Iteration -/

section Theorem4EquivAndG7

open Classical in
/-- **Corollary (`regular_card_le_thirteen_exists_T1_only`):**
Every nonempty `k`-regular tournament with `|V| ≤ 13` admits at least one `T1_only` winner (even
when `T` is imprimitive of order `11` or `13`). -/
theorem regular_card_le_thirteen_exists_T1_only {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {T : ReflRel V} {k : ℕ} (hReg : IsRegularTournament T k)
    (hn : Fintype.card V ≤ 13) :
    ∃ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v := by
  classical
  by_contra hnone
  push Not at hnone
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have hFail₀ := hnone v₀
  have hEx₀ : ∃ X₀ ⊆ strictOut T.rel v₀,
      ((strictIn T.rel v₀).filter (fun u => ∃ b ∈ X₀, T.rel b u)).card < X₀.card := by
    by_contra hall
    push Not at hall
    apply hFail₀
    refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hall X hX
  rcases hEx₀ with ⟨X₀, hX₀, hViol₀⟩
  let Y₀ := (strictIn T.rel v₀).filter (fun u => ∃ b ∈ X₀, T.rel b u)
  let Z₀ := (strictIn T.rel v₀) \ Y₀
  obtain ⟨hX₀3, hZ₀3, _, h2ZX₀, _, hCardV⟩ := regular_violation_bounds hReg v₀ hX₀ hViol₀
  have hk6 : k ≤ 6 := by omega
  have hM_exists : ∃ M : Finset V, M.card = 3 ∧ IsModule T M ∧
      ∀ m ∈ M, (strictOut T.rel m ∩ M).card = 1 := by
    have hC3 := regular_violation_card_three_is_C3_module hReg v₀ hX₀ hViol₀
    have h3 : X₀.card = 3 ∨ Z₀.card = 3 := by
      dsimp only [Y₀, Z₀] at hX₀3 hZ₀3 h2ZX₀ ⊢
      omega
    rcases h3 with hXeq3 | hZeq3
    · obtain ⟨hMod, hDeg⟩ := hC3.1 hXeq3
      exact ⟨X₀, hXeq3, hMod, hDeg⟩
    · obtain ⟨hMod, hDeg⟩ := hC3.2 hZeq3
      exact ⟨Z₀, hZeq3, hMod, hDeg⟩
  rcases hM_exists with ⟨M, hMcard, hMod, hMreg⟩
  obtain ⟨m, hmM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hFailm := hnone m
  have hExm : ∃ X ⊆ strictOut T.rel m,
      ((strictIn T.rel m).filter (fun u => ∃ b ∈ X, T.rel b u)).card < X.card := by
    by_contra hall
    push Not at hall
    apply hFailm
    refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hall X hX
  rcases hExm with ⟨X, hX, hViol⟩
  let Y := (strictIn T.rel m).filter (fun u => ∃ b ∈ X, T.rel b u)
  let Z := (strictIn T.rel m) \ Y
  obtain ⟨hX3, hZ3, hXZ_lo, _, _, _⟩ := regular_violation_bounds hReg m hX hViol
  have hT := hReg.1
  obtain ⟨hd1, hd2, hd3, hpart⟩ := tournament_three_way_partition hT m
  have hZ_sub : Z ⊆ strictIn T.rel m := Finset.sdiff_subset
  have hOutM : (strictOut T.rel m ∩ M).card = 1 := hMreg m hmM
  have hInM : (strictIn T.rel m ∩ M).card = 1 := by
    have hMeq : M = insert m ((strictOut T.rel m ∩ M) ∪ (strictIn T.rel m ∩ M)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hxM
        have hx_all : x ∈ insert m (strictOut T.rel m ∪ strictIn T.rel m) := by
          rw [hpart]; exact Finset.mem_univ x
        rcases Finset.mem_insert.mp hx_all with rfl | hxOI
        · exact Or.inl rfl
        · rcases Finset.mem_union.mp hxOI with hxO | hxI
          · exact Or.inr (Or.inl ⟨hxO, hxM⟩)
          · exact Or.inr (Or.inr ⟨hxI, hxM⟩)
      · rintro (rfl | ⟨_, hxM⟩ | ⟨_, hxM⟩)
        · exact hmM
        · exact hxM
        · exact hxM
    have hd_m : m ∉ (strictOut T.rel m ∩ M) ∪ (strictIn T.rel m ∩ M) := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self m))
          (Finset.mem_inter.mp h1).1
      · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self m))
          (Finset.mem_inter.mp h2).1
    have hd_OI : Disjoint (strictOut T.rel m ∩ M) (strictIn T.rel m ∩ M) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hd3
    have hcardM' : M.card =
        1 + ((strictOut T.rel m ∩ M).card + (strictIn T.rel m ∩ M).card) := by
      conv_lhs => rw [hMeq]
      rw [Finset.card_insert_of_notMem hd_m, Finset.card_union_of_disjoint hd_OI]
      omega
    omega
  have hXM_le : (X ∩ M).card ≤ 1 := by
    have hs : X ∩ M ⊆ strictOut T.rel m ∩ M := Finset.inter_subset_inter_right hX
    exact (Finset.card_le_card hs).trans hOutM.le
  have hZM_le : (Z ∩ M).card ≤ 1 := by
    have hs : Z ∩ M ⊆ strictIn T.rel m ∩ M := Finset.inter_subset_inter_right hZ_sub
    exact (Finset.card_le_card hs).trans hInM.le
  have hZX : ∀ u ∈ Z, ∀ b ∈ X, T.rel u b := by
    intro u hu b hb
    have huIn := (Finset.mem_sdiff.mp hu).1
    have huNotY := (Finset.mem_sdiff.mp hu).2
    have hdisj : Disjoint X Z :=
      Finset.disjoint_of_subset_left hX (Finset.disjoint_of_subset_right hZ_sub hd3)
    have hne : u ≠ b := fun h => (Finset.disjoint_left.mp hdisj hb) (h ▸ hu)
    have hnbu : ¬ T.rel b u := fun h => huNotY (Finset.mem_filter.mpr ⟨huIn, ⟨b, hb, h⟩⟩)
    exact (hT u b hne).mpr hnbu
  have hXZM_le : (X ∩ M).card + (Z ∩ M).card ≤ 1 := by
    by_contra hgt
    have hXM1 : (X ∩ M).card = 1 := by omega
    have hZM1 : (Z ∩ M).card = 1 := by omega
    obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (by omega : 0 < (X ∩ M).card)
    obtain ⟨m₂, hm₂⟩ := Finset.card_pos.mp (by omega : 0 < (Z ∩ M).card)
    have hm₁X : m₁ ∈ X := (Finset.mem_inter.mp hm₁).1
    have hm₁M : m₁ ∈ M := (Finset.mem_inter.mp hm₁).2
    have hm₂Z : m₂ ∈ Z := (Finset.mem_inter.mp hm₂).1
    have hm₂M : m₂ ∈ M := (Finset.mem_inter.mp hm₂).2
    have hm₁Out : m₁ ∈ strictOut T.rel m := hX hm₁X
    have hm₂In : m₂ ∈ strictIn T.rel m := hZ_sub hm₂Z
    have hm₁₂_ne : m₁ ≠ m₂ := fun h =>
      (Finset.disjoint_left.mp hd3 hm₁Out) (h ▸ hm₂In)
    have hm₁m_ne : m₁ ≠ m := (Finset.mem_filter.mp hm₁Out).2.1
    have hm₂m_ne : m₂ ≠ m := (Finset.mem_filter.mp hm₂In).2.1
    have hm₂₁ : T.rel m₂ m₁ := hZX m₂ hm₂Z m₁ hm₁X
    have hOutM₁ : (strictOut T.rel m₁ ∩ M).card = 1 := hMreg m₁ hm₁M
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (strictOut T.rel m₁ ∩ M).card)
    have hbOut : b ∈ strictOut T.rel m₁ := (Finset.mem_inter.mp hb).1
    have hbM : b ∈ M := (Finset.mem_inter.mp hb).2
    have hbm₁_ne : b ≠ m₁ := (Finset.mem_filter.mp hbOut).2.1
    have hm₁b : T.rel m₁ b := (Finset.mem_filter.mp hbOut).2.2
    have hbm_ne : b ≠ m := by
      intro hbm
      rw [hbm] at hm₁b
      exact (hT m m₁ hm₁m_ne.symm).mp (Finset.mem_filter.mp hm₁Out).2.2 hm₁b
    have hb_mem_all : b ∈ ({m, m₁, m₂} : Finset V) → b = m₂ := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h1 | h2 | h3
      · exact False.elim (hbm_ne h1)
      · exact False.elim (hbm₁_ne h2)
      · exact h3
    have hM_sub_3 : M ⊆ {m, m₁, m₂} := by
      have hcard3 : ({m, m₁, m₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hm₁₂_ne
        · intro h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · exact hm₁m_ne h.symm
          · exact hm₂m_ne h.symm
      have hsub : ({m, m₁, m₂} : Finset V) ⊆ M := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hmM
        · exact hm₁M
        · exact hm₂M
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm.subset
    have hbm₂ : b = m₂ := hb_mem_all (hM_sub_3 hbM)
    rw [hbm₂] at hm₁b
    exact (hT m₁ m₂ hm₁₂_ne).mp hm₁b hm₂₁
  let X' := X \ M
  let Z' := Z \ M
  have hX'card : X'.card + (X ∩ M).card = X.card := Finset.card_sdiff_add_card_inter X M
  have hZ'card : Z'.card + (Z ∩ M).card = Z.card := Finset.card_sdiff_add_card_inter Z M
  have hZ_ge3 : 3 ≤ Z.card := by convert hZ3
  have hXZ_ge : k + 1 ≤ X.card + Z.card := by convert hXZ_lo
  have hX'_ge2 : 2 ≤ X'.card := by
    dsimp only [X'] at hX'card ⊢
    omega
  have hZ'_ge2 : 2 ≤ Z'.card := by
    dsimp only [Z'] at hZ'card ⊢
    omega
  have hXZ'_ge_k : k ≤ X'.card + Z'.card := by
    dsimp only [X', Z'] at hX'card hZ'card ⊢
    omega
  have hu_bound : ∀ u ∈ Z', 3 + X'.card + (strictOut T.rel u ∩ Z').card ≤ k := by
    intro u huZ'
    have huZ : u ∈ Z := (Finset.mem_sdiff.mp huZ').1
    have huNotM : u ∉ M := (Finset.mem_sdiff.mp huZ').2
    have huIn : u ∈ strictIn T.rel m := hZ_sub huZ
    have hum : T.rel u m := (Finset.mem_filter.mp huIn).2.2
    have hM_sub_out : M ⊆ strictOut T.rel u := by
      intro m' hm'M
      have hum'_ne : m' ≠ u := fun h => huNotM (h ▸ hm'M)
      have hum' : T.rel u m' := ((hMod m hmM m' hm'M u huNotM).2).mp hum
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m', hum'_ne, hum'⟩
    have hX'_sub_out : X' ⊆ strictOut T.rel u := by
      intro b hbX'
      have hbX : b ∈ X := (Finset.mem_sdiff.mp hbX').1
      have hdisj : Disjoint X Z :=
        Finset.disjoint_of_subset_left hX (Finset.disjoint_of_subset_right hZ_sub hd3)
      have hbu_ne : b ≠ u := fun h => (Finset.disjoint_left.mp hdisj hbX) (h ▸ huZ)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbu_ne, hZX u huZ b hbX⟩
    have hdMX' : Disjoint M X' := disjoint_sdiff_self_right
    have hdMZ' : Disjoint M (strictOut T.rel u ∩ Z') :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_sdiff_self_right
    have hdXZ : Disjoint X Z :=
      Finset.disjoint_of_subset_left hX (Finset.disjoint_of_subset_right hZ_sub hd3)
    have hdX'Z' : Disjoint X' (strictOut T.rel u ∩ Z') :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right
          (Finset.inter_subset_right.trans Finset.sdiff_subset) hdXZ)
    have hunion_sub : M ∪ X' ∪ (strictOut T.rel u ∩ Z') ⊆ strictOut T.rel u := by
      intro x hx
      rcases Finset.mem_union.mp hx with hmx | hz
      · rcases Finset.mem_union.mp hmx with hm' | hx'
        · exact hM_sub_out hm'
        · exact hX'_sub_out hx'
      · exact (Finset.mem_inter.mp hz).1
    have hcard_le := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdMZ', hdX'Z'⟩),
      Finset.card_union_of_disjoint hdMX', hReg.2 u, hMcard] at hcard_le
    exact hcard_le
  have hsum_le : ∑ u ∈ Z', (3 + X'.card + (strictOut T.rel u ∩ Z').card) ≤ ∑ _u ∈ Z', k :=
    Finset.sum_le_sum hu_bound
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul]
    at hsum_le
  have hint := tournament_internal_out_sum hT Z'
  have hmul : Z'.card * (2 * (3 + X'.card) + (Z'.card - 1)) ≤ Z'.card * (2 * k) := by
    calc Z'.card * (2 * (3 + X'.card) + (Z'.card - 1))
        = 2 * (Z'.card * (3 + X'.card)) + Z'.card * (Z'.card - 1) := by ring
      _ = 2 * (Z'.card * (3 + X'.card) + ∑ u ∈ Z', (strictOut T.rel u ∩ Z').card) := by
          rw [← hint]; ring
      _ ≤ 2 * (Z'.card * k) := by omega
      _ = Z'.card * (2 * k) := by ring
  have hZ'pos : 0 < Z'.card := by omega
  have hdiv : 2 * (3 + X'.card) + (Z'.card - 1) ≤ 2 * k :=
    Nat.le_of_mul_le_mul_left hmul hZ'pos
  omega

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.regular_card_le_thirteen_exists_T1_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms regular_card_le_thirteen_exists_T1_only

open Classical in
/-- **Theorem 4A(1) (`lexProduct_Hv_decomposition`):**
In any lexicographic product `T = Q[M_j]` of tournaments with vertex weights `w` and block totals
`W(j) = ∑ y : M j, w ⟨j, y⟩`, at every vertex `⟨j, x⟩`:
1. `strictOut T ⟨j, x⟩` and `strictIn T ⟨j, x⟩` split disjointly into internal (`M j`) and
   external (`Q`) blocks;
2. zero edges cross in `H_{(j, x)}(T)` between internal and external blocks;
3. the Hall neighborhood decomposes disjointly as `H_x(M_j) ⊔ H_j(Q)`;
4. `⟨j, x⟩` wins `w`-weighted `T1_only` in `T` iff `x` wins `w|_{M_j}`-`T1_only` in `M_j`
   and `j` wins `W`-weighted `T1_only` in `Q`. -/
theorem lexProduct_Hv_decomposition {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Q → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
    {TQ : ReflRel Q} {TM : ∀ j, ReflRel (M j)}
    (hTQ : IsTournament TQ) (_hTM : ∀ j, IsTournament (TM j))
    (w : (Σ j, M j) → ℝ) (hw : ∀ u, 0 ≤ w u) (j : Q) (x : M j) :
    let T := lexTournament TQ TM
    let W : Q → ℝ := fun q => ∑ y : M q, w ⟨q, y⟩
    (strictOut T.rel ⟨j, x⟩ =
        (strictOut (TM j).rel x).image (Sigma.mk j) ∪
          ((strictOut TQ.rel j).sigma fun _ => Finset.univ) ∧
      Disjoint ((strictOut (TM j).rel x).image (Sigma.mk j))
        ((strictOut TQ.rel j).sigma fun _ => Finset.univ)) ∧
    (strictIn T.rel ⟨j, x⟩ =
        (strictIn (TM j).rel x).image (Sigma.mk j) ∪
          ((strictIn TQ.rel j).sigma fun _ => Finset.univ) ∧
      Disjoint ((strictIn (TM j).rel x).image (Sigma.mk j))
        ((strictIn TQ.rel j).sigma fun _ => Finset.univ)) ∧
    ((∀ b ∈ strictOut (TM j).rel x, ∀ j'' ∈ strictIn TQ.rel j, ∀ z : M j'',
        ¬ T.rel ⟨j, b⟩ ⟨j'', z⟩) ∧
      (∀ j' ∈ strictOut TQ.rel j, ∀ y : M j', ∀ k ∈ strictIn (TM j).rel x,
        ¬ T.rel ⟨j', y⟩ ⟨j, k⟩)) ∧
    (∀ X ⊆ strictOut T.rel ⟨j, x⟩,
      let Xloc := (strictOut (TM j).rel x).filter (fun b => (⟨j, b⟩ : Σ q, M q) ∈ X)
      let Xext := (strictOut TQ.rel j).filter (fun j' => ∃ y : M j', (⟨j', y⟩ : Σ q, M q) ∈ X)
      (strictIn T.rel ⟨j, x⟩).filter (fun u => ∃ b ∈ X, T.rel b u) =
        ((strictIn (TM j).rel x).filter (fun k => ∃ b ∈ Xloc, (TM j).rel b k)).image
            (Sigma.mk j) ∪
          (((strictIn TQ.rel j).filter (fun j'' => ∃ j' ∈ Xext, TQ.rel j' j'')).sigma
            fun _ => Finset.univ)) ∧
    (WinsT1Only T w ⟨j, x⟩ ↔
      WinsT1Only (TM j) (fun y => w ⟨j, y⟩) x ∧ WinsT1Only TQ W j) := by
  classical
  intro T W
  have hOut_eq : strictOut T.rel ⟨j, x⟩ =
      (strictOut (TM j).rel x).image (Sigma.mk j) ∪
        ((strictOut TQ.rel j).sigma fun _ => Finset.univ) := by
    ext ⟨q, y⟩
    simp only [strictOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_sigma, T, lexTournament]
    constructor
    · rintro ⟨hne, hrel⟩
      by_cases hqj : j = q
      · subst hqj
        have hyx : y ≠ x := fun h => hne (by rw [h])
        simp only [↓reduceDIte] at hrel
        exact Or.inl ⟨y, ⟨hyx, hrel⟩, rfl⟩
      · simp only [hqj, ↓reduceDIte] at hrel
        exact Or.inr ⟨⟨Ne.symm hqj, hrel⟩, trivial⟩
    · rintro (⟨b, ⟨hbx, hxb⟩, heq⟩ | ⟨⟨hqj, hjq⟩, _⟩)
      · obtain ⟨rfl, rfl⟩ := heq
        refine ⟨fun h => hbx (eq_of_heq (Sigma.mk.inj h).2), ?_⟩
        simp only [↓reduceDIte]
        exact hxb
      · refine ⟨fun h => hqj (congrArg Sigma.fst h), ?_⟩
        simp only [Ne.symm hqj, ↓reduceDIte]
        exact hjq
  have hOut_disj : Disjoint ((strictOut (TM j).rel x).image (Sigma.mk j))
      ((strictOut TQ.rel j).sigma fun _ => Finset.univ) := by
    rw [Finset.disjoint_left]
    intro ⟨q, y⟩ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨b, _, heq⟩
    have hjq : j = q := congrArg Sigma.fst heq
    have hq_mem : q ∈ strictOut TQ.rel j := (Finset.mem_sigma.mp h2).1
    exact (Finset.mem_filter.mp hq_mem).2.1 hjq.symm
  have hIn_eq : strictIn T.rel ⟨j, x⟩ =
      (strictIn (TM j).rel x).image (Sigma.mk j) ∪
        ((strictIn TQ.rel j).sigma fun _ => Finset.univ) := by
    ext ⟨q, y⟩
    simp only [strictIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_sigma, T, lexTournament]
    constructor
    · rintro ⟨hne, hrel⟩
      by_cases hqj : q = j
      · subst hqj
        have hyx : y ≠ x := fun h => hne (by rw [h])
        simp only [↓reduceDIte] at hrel
        exact Or.inl ⟨y, ⟨hyx, hrel⟩, rfl⟩
      · simp only [hqj, ↓reduceDIte] at hrel
        exact Or.inr ⟨⟨hqj, hrel⟩, trivial⟩
    · rintro (⟨k, ⟨hkx, hkx_rel⟩, heq⟩ | ⟨⟨hqj, hqj_rel⟩, _⟩)
      · obtain ⟨rfl, rfl⟩ := heq
        refine ⟨fun h => hkx (eq_of_heq (Sigma.mk.inj h).2), ?_⟩
        simp only [↓reduceDIte]
        exact hkx_rel
      · refine ⟨fun h => hqj (congrArg Sigma.fst h), ?_⟩
        simp only [hqj, ↓reduceDIte]
        exact hqj_rel
  have hIn_disj : Disjoint ((strictIn (TM j).rel x).image (Sigma.mk j))
      ((strictIn TQ.rel j).sigma fun _ => Finset.univ) := by
    rw [Finset.disjoint_left]
    intro ⟨q, y⟩ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨b, _, heq⟩
    have hjq : j = q := congrArg Sigma.fst heq
    have hq_mem : q ∈ strictIn TQ.rel j := (Finset.mem_sigma.mp h2).1
    exact (Finset.mem_filter.mp hq_mem).2.1 hjq.symm
  have hNoCross1 : ∀ b ∈ strictOut (TM j).rel x, ∀ j'' ∈ strictIn TQ.rel j, ∀ z : M j'',
      ¬ T.rel ⟨j, b⟩ ⟨j'', z⟩ := by
    intro b _ j'' hj'' z hrel
    have hj''ne : j'' ≠ j := (Finset.mem_filter.mp hj'').2.1
    have hj''j : TQ.rel j'' j := (Finset.mem_filter.mp hj'').2.2
    simp only [T, lexTournament, Ne.symm hj''ne, ↓reduceDIte] at hrel
    exact (hTQ j'' j hj''ne).mp hj''j hrel
  have hNoCross2 : ∀ j' ∈ strictOut TQ.rel j, ∀ y : M j', ∀ k ∈ strictIn (TM j).rel x,
      ¬ T.rel ⟨j', y⟩ ⟨j, k⟩ := by
    intro j' hj' y k _ hrel
    have hj'ne : j' ≠ j := (Finset.mem_filter.mp hj').2.1
    have hjj' : TQ.rel j j' := (Finset.mem_filter.mp hj').2.2
    simp only [T, lexTournament, hj'ne, ↓reduceDIte] at hrel
    exact (hTQ j j' hj'ne.symm).mp hjj' hrel
  have hNbhd : ∀ X ⊆ strictOut T.rel ⟨j, x⟩,
      let Xloc := (strictOut (TM j).rel x).filter (fun b => (⟨j, b⟩ : Σ q, M q) ∈ X)
      let Xext := (strictOut TQ.rel j).filter (fun j' => ∃ y : M j', (⟨j', y⟩ : Σ q, M q) ∈ X)
      (strictIn T.rel ⟨j, x⟩).filter (fun u => ∃ b ∈ X, T.rel b u) =
        ((strictIn (TM j).rel x).filter (fun k => ∃ b ∈ Xloc, (TM j).rel b k)).image
            (Sigma.mk j) ∪
          (((strictIn TQ.rel j).filter (fun j'' => ∃ j' ∈ Xext, TQ.rel j' j'')).sigma
            fun _ => Finset.univ) := by
    intro X hX Xloc Xext
    ext ⟨q, y⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hqy_in, ⟨q', y'⟩, hq'y', hrel⟩
      have hqy_split : (⟨q, y⟩ : Σ r, M r) ∈
          (strictIn (TM j).rel x).image (Sigma.mk j) ∪
            ((strictIn TQ.rel j).sigma fun _ => Finset.univ) := by
        rw [← hIn_eq]; exact hqy_in
      have hq'y'_split : (⟨q', y'⟩ : Σ r, M r) ∈
          (strictOut (TM j).rel x).image (Sigma.mk j) ∪
            ((strictOut TQ.rel j).sigma fun _ => Finset.univ) := by
        rw [← hOut_eq]; exact hX hq'y'
      rcases Finset.mem_union.mp hqy_split with hlocIn | hextIn
      · rcases Finset.mem_image.mp hlocIn with ⟨k, hkIn, heqk⟩
        obtain ⟨rfl, rfl⟩ := heqk
        rcases Finset.mem_union.mp hq'y'_split with hlocOut | hextOut
        · rcases Finset.mem_image.mp hlocOut with ⟨b, hbOut, heqb⟩
          obtain ⟨rfl, rfl⟩ := heqb
          simp only [T, lexTournament, ↓reduceDIte] at hrel
          exact Or.inl ⟨k, ⟨hkIn, b, Finset.mem_filter.mpr ⟨hbOut, hq'y'⟩, hrel⟩, rfl⟩
        · have hq'Out : q' ∈ strictOut TQ.rel j := (Finset.mem_sigma.mp hextOut).1
          exact False.elim (hNoCross2 q' hq'Out y' k hkIn hrel)
      · have hqIn : q ∈ strictIn TQ.rel j := (Finset.mem_sigma.mp hextIn).1
        rcases Finset.mem_union.mp hq'y'_split with hlocOut | hextOut
        · rcases Finset.mem_image.mp hlocOut with ⟨b, hbOut, heqb⟩
          obtain ⟨rfl, rfl⟩ := heqb
          exact False.elim (hNoCross1 b hbOut q hqIn y hrel)
        · have hq'Out : q' ∈ strictOut TQ.rel j := (Finset.mem_sigma.mp hextOut).1
          have hqq'_ne : q' ≠ q := fun h => by
            rw [h] at hq'Out
            exact (Finset.disjoint_left.mp
              (tournament_three_way_partition hTQ j).2.2.1 hq'Out) hqIn
          simp only [T, lexTournament, hqq'_ne, ↓reduceDIte] at hrel
          exact Or.inr ⟨hqIn, q', Finset.mem_filter.mpr ⟨hq'Out, y', hq'y'⟩, hrel⟩
    · rintro (⟨k, ⟨hkIn, b, hbLoc, hbk⟩, heqk⟩ | ⟨hqIn, q', hq'Ext, hq'q⟩)
      · obtain ⟨rfl, rfl⟩ := heqk
        have hloc_mem : (⟨j, k⟩ : Σ r, M r) ∈ strictIn T.rel ⟨j, x⟩ := by
          rw [hIn_eq]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hkIn, rfl⟩)
        refine ⟨hloc_mem, ⟨j, b⟩, (Finset.mem_filter.mp hbLoc).2, ?_⟩
        simpa [T, lexTournament] using hbk
      · have hext_mem : (⟨q, y⟩ : Σ r, M r) ∈ strictIn T.rel ⟨j, x⟩ := by
          rw [hIn_eq]
          exact Finset.mem_union_right _ (Finset.mem_sigma.mpr ⟨hqIn, Finset.mem_univ y⟩)
        rcases Finset.mem_filter.mp hq'Ext with ⟨hq'Out, y', hq'y'⟩
        have hqq'_ne : q' ≠ q := fun h => by
          rw [h] at hq'Out
          exact (Finset.disjoint_left.mp
            (tournament_three_way_partition hTQ j).2.2.1 hq'Out) hqIn
        refine ⟨hext_mem, ⟨q', y'⟩, hq'y', ?_⟩
        simpa [T, lexTournament, hqq'_ne] using hq'q
  refine ⟨⟨hOut_eq, hOut_disj⟩, ⟨hIn_eq, hIn_disj⟩, ⟨hNoCross1, hNoCross2⟩, hNbhd, ?_⟩
  constructor
  · rintro ⟨hw, hHall⟩
    have hwLoc : ∀ y : M j, 0 ≤ w ⟨j, y⟩ := fun y => hw ⟨j, y⟩
    have hLoc : WinsT1Only (TM j) (fun y => w ⟨j, y⟩) x := by
      refine ⟨hwLoc, fun Xloc hXloc => ?_⟩
      let X : Finset (Σ q, M q) := Xloc.image (Sigma.mk j)
      have hX : X ⊆ strictOut T.rel ⟨j, x⟩ := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨b, hb, rfl⟩
        rw [hOut_eq]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hXloc hb, rfl⟩)
      have hXloc_eq : (strictOut (TM j).rel x).filter
          (fun b => (⟨j, b⟩ : Σ q, M q) ∈ X) = Xloc := by
        ext b
        simp only [Finset.mem_filter, X, Finset.mem_image]
        constructor
        · rintro ⟨_, b', hb', heq⟩
          obtain rfl := eq_of_heq (Sigma.mk.inj heq).2
          exact hb'
        · intro hb
          exact ⟨hXloc hb, b, hb, rfl⟩
      have hXext_empty : (strictOut TQ.rel j).filter
          (fun j' => ∃ y : M j', (⟨j', y⟩ : Σ q, M q) ∈ X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j' hj' ⟨y, hy⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, heq⟩
        exact (Finset.mem_filter.mp hj').2.1 (congrArg Sigma.fst heq).symm
      have hN := hNbhd X hX
      dsimp only at hN
      rw [hXloc_eq, hXext_empty] at hN
      have hExt_nbhd_empty : ((strictIn TQ.rel j).filter
          (fun j'' => ∃ j' ∈ (∅ : Finset Q), TQ.rel j' j'')).sigma
          (fun q => (Finset.univ : Finset (M q))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨q, y⟩ hqy
        rcases (Finset.mem_filter.mp (Finset.mem_sigma.mp hqy).1).2 with ⟨j', hj', _⟩
        exact Finset.notMem_empty j' hj'
      rw [hExt_nbhd_empty, Finset.union_empty] at hN
      have hsumX : ∑ u ∈ X, w u = ∑ b ∈ Xloc, w ⟨j, b⟩ := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact eq_of_heq (Sigma.mk.inj hab).2
      have hsumY : ∑ u ∈ (strictIn T.rel ⟨j, x⟩).filter (fun u => ∃ b ∈ X, T.rel b u), w u =
          ∑ k ∈ (strictIn (TM j).rel x).filter (fun k => ∃ b ∈ Xloc, (TM j).rel b k),
            w ⟨j, k⟩ := by
        rw [hN, Finset.sum_image]
        intro a _ b _ hab
        exact eq_of_heq (Sigma.mk.inj hab).2
      rw [← hsumX, ← hsumY]
      exact hHall X hX
    have hQ : WinsT1Only TQ W j := by
      refine ⟨fun q => Finset.sum_nonneg fun y _ => hw ⟨q, y⟩, fun Xext hXext => ?_⟩
      let X : Finset (Σ q, M q) := Xext.sigma fun _ => Finset.univ
      have hX : X ⊆ strictOut T.rel ⟨j, x⟩ := by
        intro ⟨q, y⟩ hqy
        rw [hOut_eq]
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨hXext (Finset.mem_sigma.mp hqy).1, Finset.mem_univ y⟩)
      have hXloc_empty : (strictOut (TM j).rel x).filter
          (fun b => (⟨j, b⟩ : Σ q, M q) ∈ X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b _ hbX
        exact (Finset.mem_filter.mp (hXext (Finset.mem_sigma.mp hbX).1)).2.1 rfl
      have hXext_sub : (strictOut TQ.rel j).filter
          (fun j' => ∃ y : M j', (⟨j', y⟩ : Σ q, M q) ∈ X) ⊆ Xext := by
        intro j' hj'
        rcases (Finset.mem_filter.mp hj').2 with ⟨y, hy⟩
        exact (Finset.mem_sigma.mp hy).1
      have hN := hNbhd X hX
      dsimp only at hN
      rw [hXloc_empty] at hN
      have hLoc_nbhd_empty : ((strictIn (TM j).rel x).filter
          (fun k => ∃ b ∈ (∅ : Finset (M j)), (TM j).rel b k)).image (Sigma.mk j) = ∅ := by
        ext ⟨q, y⟩
        simp
      rw [hLoc_nbhd_empty, Finset.empty_union] at hN
      have hsumX : ∑ u ∈ X, w u = ∑ j' ∈ Xext, W j' := by
        rw [Finset.sum_sigma]
      let Xext' := (strictOut TQ.rel j).filter
        (fun j' => ∃ y : M j', (⟨j', y⟩ : Σ q, M q) ∈ X)
      let Yext' := (strictIn TQ.rel j).filter (fun j'' => ∃ j' ∈ Xext', TQ.rel j' j'')
      let Yext := (strictIn TQ.rel j).filter (fun j'' => ∃ j' ∈ Xext, TQ.rel j' j'')
      have hYext_sub : Yext' ⊆ Yext := by
        intro j'' hj''
        rcases Finset.mem_filter.mp hj'' with ⟨hj''in, j', hj', hj'j''⟩
        exact Finset.mem_filter.mpr ⟨hj''in, j', hXext_sub hj', hj'j''⟩
      have hsumY : ∑ u ∈ (strictIn T.rel ⟨j, x⟩).filter (fun u => ∃ b ∈ X, T.rel b u), w u =
          ∑ j'' ∈ Yext', W j'' := by
        rw [hN, Finset.sum_sigma]
      have hY_le : ∑ j'' ∈ Yext', W j'' ≤ ∑ j'' ∈ Yext, W j'' :=
        Finset.sum_le_sum_of_subset_of_nonneg hYext_sub
          fun j'' _ _ => Finset.sum_nonneg fun y _ => hw ⟨j'', y⟩
      calc ∑ b ∈ Xext, W b
          = ∑ u ∈ X, w u := hsumX.symm
        _ ≤ ∑ u ∈ (strictIn T.rel ⟨j, x⟩).filter (fun u => ∃ b ∈ X, T.rel b u), w u :=
            hHall X hX
        _ = ∑ j'' ∈ Yext', W j'' := hsumY
        _ ≤ ∑ j'' ∈ Yext, W j'' := hY_le
    exact ⟨hLoc, hQ⟩
  · rintro ⟨⟨_, hHallLoc⟩, ⟨_, hHallQ⟩⟩
    refine ⟨hw, fun X hX => ?_⟩
    let Xloc := (strictOut (TM j).rel x).filter (fun b => (⟨j, b⟩ : Σ q, M q) ∈ X)
    let Xext := (strictOut TQ.rel j).filter (fun j' => ∃ y : M j', (⟨j', y⟩ : Σ q, M q) ∈ X)
    let Yloc := (strictIn (TM j).rel x).filter (fun k => ∃ b ∈ Xloc, (TM j).rel b k)
    let Yext := (strictIn TQ.rel j).filter (fun j'' => ∃ j' ∈ Xext, TQ.rel j' j'')
    have hXloc_sub : Xloc ⊆ strictOut (TM j).rel x :=
      Finset.filter_subset (fun b => (⟨j, b⟩ : Σ q, M q) ∈ X) (strictOut (TM j).rel x)
    have hXext_sub : Xext ⊆ strictOut TQ.rel j :=
      Finset.filter_subset (fun j' => ∃ y : M j', (⟨j', y⟩ : Σ q, M q) ∈ X) (strictOut TQ.rel j)
    have hX_sub : X ⊆ Xloc.image (Sigma.mk j) ∪ (Xext.sigma fun _ => Finset.univ) := by
      intro ⟨q, y⟩ hqy
      have hqy' : (⟨q, y⟩ : Σ r, M r) ∈
          (strictOut (TM j).rel x).image (Sigma.mk j) ∪
            ((strictOut TQ.rel j).sigma fun _ => Finset.univ) := by
        rw [← hOut_eq]; exact hX hqy
      rcases Finset.mem_union.mp hqy' with hloc | hext
      · rcases Finset.mem_image.mp hloc with ⟨b, hb, heq⟩
        obtain ⟨rfl, rfl⟩ := heq
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hqy⟩, rfl⟩)
      · have hqOut := (Finset.mem_sigma.mp hext).1
        exact Finset.mem_union_right _
          (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hqOut, y, hqy⟩, Finset.mem_univ y⟩)
    have hdX_split : Disjoint (Xloc.image (Sigma.mk j)) (Xext.sigma fun _ => Finset.univ) :=
      Disjoint.mono (Finset.image_subset_image hXloc_sub)
        (Finset.sigma_mono hXext_sub fun _ => Subset.rfl) hOut_disj
    have hsumX_le : ∑ u ∈ X, w u ≤ (∑ b ∈ Xloc, w ⟨j, b⟩) + ∑ j' ∈ Xext, W j' := by
      calc ∑ u ∈ X, w u
          ≤ ∑ u ∈ Xloc.image (Sigma.mk j) ∪ (Xext.sigma fun _ => Finset.univ), w u :=
            Finset.sum_le_sum_of_subset_of_nonneg hX_sub fun u _ _ => hw u
        _ = (∑ u ∈ Xloc.image (Sigma.mk j), w u) + ∑ u ∈ Xext.sigma fun _ => Finset.univ, w u :=
            Finset.sum_union hdX_split
        _ = (∑ b ∈ Xloc, w ⟨j, b⟩) + ∑ j' ∈ Xext, W j' := by
            rw [Finset.sum_image (fun a _ b _ hab => eq_of_heq (Sigma.mk.inj hab).2),
              Finset.sum_sigma]
    have hLoc_le : ∑ b ∈ Xloc, w ⟨j, b⟩ ≤ ∑ k ∈ Yloc, w ⟨j, k⟩ := hHallLoc Xloc hXloc_sub
    have hQ_le : ∑ j' ∈ Xext, W j' ≤ ∑ j'' ∈ Yext, W j'' := hHallQ Xext hXext_sub
    have hYloc_sub : Yloc ⊆ strictIn (TM j).rel x :=
      Finset.filter_subset (fun k => ∃ b ∈ Xloc, (TM j).rel b k) (strictIn (TM j).rel x)
    have hYext_sub : Yext ⊆ strictIn TQ.rel j :=
      Finset.filter_subset (fun j'' => ∃ j' ∈ Xext, TQ.rel j' j'') (strictIn TQ.rel j)
    have hdY_split : Disjoint (Yloc.image (Sigma.mk j)) (Yext.sigma fun _ => Finset.univ) :=
      Disjoint.mono (Finset.image_subset_image hYloc_sub)
        (Finset.sigma_mono hYext_sub fun _ => Subset.rfl) hIn_disj
    have hsumY_eq : ∑ u ∈ (strictIn T.rel ⟨j, x⟩).filter (fun u => ∃ b ∈ X, T.rel b u), w u =
        (∑ k ∈ Yloc, w ⟨j, k⟩) + ∑ j'' ∈ Yext, W j'' := by
      rw [hNbhd X hX, Finset.sum_union hdY_split,
        Finset.sum_image (fun a _ b _ hab => eq_of_heq (Sigma.mk.inj hab).2),
        Finset.sum_sigma]
    linarith

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.lexProduct_Hv_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lexProduct_Hv_decomposition

/-- Universal `Balanced_T1_only` proposition: every nonempty balanced weighted tournament has at
least one `T1_only` winner. -/
def BalancedT1Only : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (T : ReflRel V) (w : V → ℝ),
    IsTournament T → IsBalancedWeighted T w → ∃ v : V, WinsT1Only T w v

/-- Universal `Regular_T1_only` proposition: every nonempty unweighted `k`-regular tournament has
at least one `T1_only` winner. -/
def RegularT1Only : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (T : ReflRel V) (k : ℕ),
    IsRegularTournament T k → ∃ v : V, WinsT1Only T (fun _ => (1 : ℝ)) v

/-- Circulant `(2 * r + 1)`-vertex `r`-regular tournament `C_{2r+1}` on `Fin (2 * r + 1)`. -/
def circulantTourn (r : ℕ) : ReflRel (Fin (2 * r + 1)) where
  rel a b := (b.val + (2 * r + 1) - a.val) % (2 * r + 1) ≤ r
  refl a := by
    have h : a.val + (2 * r + 1) - a.val = 2 * r + 1 := by omega
    rw [h, Nat.mod_self]
    omega

private lemma circulantTourn_d_add {r : ℕ} {a b : Fin (2 * r + 1)} (hab : a ≠ b) :
    (b.val + (2 * r + 1) - a.val) % (2 * r + 1) +
        (a.val + (2 * r + 1) - b.val) % (2 * r + 1) = 2 * r + 1 ∧
      0 < (b.val + (2 * r + 1) - a.val) % (2 * r + 1) := by
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have ha := a.isLt
  have hb := b.isLt
  by_cases hle : a.val ≤ b.val
  · have h1 : b.val + (2 * r + 1) - a.val = (b.val - a.val) + (2 * r + 1) := by omega
    have h2 : a.val + (2 * r + 1) - b.val < 2 * r + 1 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b.val - a.val < 2 * r + 1),
      Nat.mod_eq_of_lt h2]
    omega
  · have h1 : b.val + (2 * r + 1) - a.val < 2 * r + 1 := by omega
    have h2 : a.val + (2 * r + 1) - b.val = (a.val - b.val) + (2 * r + 1) := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt (by omega : a.val - b.val < 2 * r + 1)]
    omega

private lemma circulantTourn_isRegular (r : ℕ) :
    IsRegularTournament (circulantTourn r) r := by
  classical
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have hda := (circulantTourn_d_add hab).1
    simp only [circulantTourn]
    omega
  · let n := 2 * r + 1
    let f : Fin r → Fin n := fun k => ⟨(a.val + k.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have hv : (a.val + k₁.val + 1) % n = (a.val + k₂.val + 1) % n := congrArg Fin.val heq
      have ha := a.isLt
      have hk₁ := k₁.isLt
      have hk₂ := k₂.isLt
      by_cases h1 : a.val + k₁.val + 1 < n <;> by_cases h2 : a.val + k₂.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
        exact Fin.ext (by omega)
      · have h2' : a.val + k₂.val + 1 = (a.val + k₂.val + 1 - n) + n := by omega
        rw [Nat.mod_eq_of_lt h1, h2', Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val + k₂.val + 1 - n < n)] at hv
        exact Fin.ext (by omega)
      · have h1' : a.val + k₁.val + 1 = (a.val + k₁.val + 1 - n) + n := by omega
        rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a.val + k₁.val + 1 - n < n),
          Nat.mod_eq_of_lt h2] at hv
        exact Fin.ext (by omega)
      · have h1' : a.val + k₁.val + 1 = (a.val + k₁.val + 1 - n) + n := by omega
        have h2' : a.val + k₂.val + 1 = (a.val + k₂.val + 1 - n) + n := by omega
        rw [h1', Nat.add_mod_right, h2', Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val + k₁.val + 1 - n < n),
          Nat.mod_eq_of_lt (by omega : a.val + k₂.val + 1 - n < n)] at hv
        exact Fin.ext (by omega)
    have himg : strictOut (circulantTourn r).rel a = Finset.univ.image f := by
      ext b
      rw [strictOut, Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, circulantTourn]
      constructor
      · rintro ⟨hba, hle⟩
        let d := (b.val + n - a.val) % n
        have hd_pos : 0 < d := (circulantTourn_d_add hba.symm).2
        have hd_le : d ≤ r := hle
        refine ⟨⟨d - 1, by omega⟩, Fin.ext ?_⟩
        dsimp only [f, d]
        have ha := a.isLt
        have hb := b.isLt
        by_cases hle_ab : a.val ≤ b.val
        · have hsub : b.val + n - a.val = (b.val - a.val) + n := by omega
          have hd_eq : (b.val + n - a.val) % n = b.val - a.val := by
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd_eq]
          have hadd : a.val + (b.val - a.val - 1) + 1 = b.val := by omega
          rw [hadd, Nat.mod_eq_of_lt hb]
        · have hd_eq : (b.val + n - a.val) % n = b.val + n - a.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hd_eq]
          have hadd : a.val + (b.val + n - a.val - 1) + 1 = b.val + n := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      · rintro ⟨k, rfl⟩
        have ha := a.isLt
        have hk := k.isLt
        by_cases hlt : a.val + k.val + 1 < n
        · have hfval : (f k).val = a.val + k.val + 1 := Nat.mod_eq_of_lt hlt
          refine ⟨fun h => ?_, ?_⟩
          · have hv := congrArg Fin.val h; rw [hfval] at hv; omega
          · have hsub : (f k).val + n - a.val = (k.val + 1) + n := by omega
            change ((f k).val + n - a.val) % n ≤ r
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val + 1 < n)]
            omega
        · have hsub_eq : a.val + k.val + 1 = (a.val + k.val + 1 - n) + n := by omega
          have hfval : (f k).val = a.val + k.val + 1 - n := by
            change (a.val + k.val + 1) % n = _
            conv_lhs =>
              rw [hsub_eq, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : a.val + k.val + 1 - n < n)]
          refine ⟨fun h => ?_, ?_⟩
          · have hv := congrArg Fin.val h; rw [hfval] at hv; omega
          · have hsub : (f k).val + n - a.val = k.val + 1 := by omega
            change ((f k).val + n - a.val) % n ≤ r
            rw [hsub, Nat.mod_eq_of_lt (by omega : k.val + 1 < n)]
            omega
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

private lemma circulantTourn_all_winsT1Only (r : ℕ) (a : Fin (2 * r + 1)) :
    WinsT1Only (circulantTourn r) (fun _ => (1 : ℝ)) a := by
  classical
  refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hXne : X.Nonempty
  · let n := 2 * r + 1
    let dFun : Fin n → ℕ := fun b => (b.val + n - a.val) % n
    let dstar := X.sup' hXne dFun
    obtain ⟨bstar, hbstarX, hdbstar⟩ := Finset.exists_mem_eq_sup' hXne dFun
    have hbstar_mem := Finset.mem_filter.mp (hX hbstarX)
    have hdb_pos : 0 < dstar := by
      change 0 < X.sup' hXne dFun
      rw [hdbstar]
      exact (circulantTourn_d_add hbstar_mem.2.1.symm).2
    have hdb_le : dstar ≤ r := by
      change X.sup' hXne dFun ≤ r
      rw [hdbstar]
      exact hbstar_mem.2.2
    have hX_card_le : X.card ≤ dstar := by
      have hinj : Set.InjOn dFun X := by
        intro x hx y hy hxy
        have hxOut := Finset.mem_filter.mp (hX hx)
        have hyOut := Finset.mem_filter.mp (hX hy)
        have hax := a.isLt
        have hxlt := x.isLt
        have hylt := y.isLt
        dsimp only [dFun] at hxy
        by_cases h1 : a.val ≤ x.val <;> by_cases h2 : a.val ≤ y.val
        · have hx' : x.val + n - a.val = (x.val - a.val) + n := by omega
          have hy' : y.val + n - a.val = (y.val - a.val) + n := by omega
          rw [hx', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            hy', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hxy
          exact Fin.ext (by omega)
        · have hx' : x.val + n - a.val = (x.val - a.val) + n := by omega
          rw [hx', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega : y.val + n - a.val < n)] at hxy
          exfalso; have h1' := hxOut.2.2; have h2' := hyOut.2.2
          change (x.val + n - a.val) % n ≤ r at h1'
          rw [hx', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1'
          omega
        · have hy' : y.val + n - a.val = (y.val - a.val) + n := by omega
          rw [Nat.mod_eq_of_lt (by omega : x.val + n - a.val < n),
            hy', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hxy
          exfalso; have h1' := hxOut.2.2; have h2' := hyOut.2.2
          change (y.val + n - a.val) % n ≤ r at h2'
          rw [hy', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2'
          omega
        · rw [Nat.mod_eq_of_lt (by omega : x.val + n - a.val < n),
            Nat.mod_eq_of_lt (by omega : y.val + n - a.val < n)] at hxy
          exact Fin.ext (by omega)
      have himg_sub : X.image dFun ⊆ Finset.Icc 1 dstar := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
        have hxOut := Finset.mem_filter.mp (hX hx)
        exact Finset.mem_Icc.mpr ⟨(circulantTourn_d_add hxOut.2.1.symm).2,
          Finset.le_sup' dFun hx⟩
      calc X.card = (X.image dFun).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 dstar).card := Finset.card_le_card himg_sub
        _ = dstar := by simp
    let g : Fin dstar → Fin n := fun j => ⟨(a.val + r + 1 + j.val) % n, Nat.mod_lt _ (by omega)⟩
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ heq
      have hv : (a.val + r + 1 + j₁.val) % n = (a.val + r + 1 + j₂.val) % n :=
        congrArg Fin.val heq
      have ha := a.isLt
      have hj₁ := j₁.isLt
      have hj₂ := j₂.isLt
      by_cases h1 : a.val + r + 1 + j₁.val < n <;> by_cases h2 : a.val + r + 1 + j₂.val < n
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
        exact Fin.ext (by omega)
      · have h2' : a.val + r + 1 + j₂.val = (a.val + r + 1 + j₂.val - n) + n := by omega
        rw [Nat.mod_eq_of_lt h1, h2', Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val + r + 1 + j₂.val - n < n)] at hv
        exact Fin.ext (by omega)
      · have h1' : a.val + r + 1 + j₁.val = (a.val + r + 1 + j₁.val - n) + n := by omega
        rw [h1', Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val + r + 1 + j₁.val - n < n),
          Nat.mod_eq_of_lt h2] at hv
        exact Fin.ext (by omega)
      · have h1' : a.val + r + 1 + j₁.val = (a.val + r + 1 + j₁.val - n) + n := by omega
        have h2' : a.val + r + 1 + j₂.val = (a.val + r + 1 + j₂.val - n) + n := by omega
        rw [h1', Nat.add_mod_right, h2', Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val + r + 1 + j₁.val - n < n),
          Nat.mod_eq_of_lt (by omega : a.val + r + 1 + j₂.val - n < n)] at hv
        exact Fin.ext (by omega)
    have hg_mem : ∀ j : Fin dstar,
        g j ∈ (strictIn (circulantTourn r).rel a).filter
          (fun k => ∃ b ∈ X, (circulantTourn r).rel b k) := by
      intro j
      have ha := a.isLt
      have hj := j.isLt
      have hd_g : dFun (g j) = r + 1 + j.val := by
        dsimp only [dFun, g]
        by_cases hlt : a.val + r + 1 + j.val < n
        · rw [Nat.mod_eq_of_lt hlt]
          have hsub : a.val + r + 1 + j.val + n - a.val = (r + 1 + j.val) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r + 1 + j.val < n)]
        · have hsub_eq : a.val + r + 1 + j.val = (a.val + r + 1 + j.val - n) + n := by omega
          rw [hsub_eq, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : a.val + r + 1 + j.val - n < n)]
          have hsub : a.val + r + 1 + j.val - n + n - a.val = r + 1 + j.val := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega : r + 1 + j.val < n)]
      have hne_ga : g j ≠ a := by
        intro h
        have h0 : dFun (g j) = 0 := by
          rw [h]; dsimp only [dFun]
          have : a.val + n - a.val = n := by omega
          rw [this, Nat.mod_self]
        omega
      have hrel_ga : (circulantTourn r).rel (g j) a := by
        have hadd := (circulantTourn_d_add hne_ga).1
        change (a.val + n - (g j).val) % n ≤ r
        change (a.val + n - (g j).val) % n + dFun (g j) = n at hadd
        omega
      have hrel_bg : (circulantTourn r).rel bstar (g j) := by
        change ((g j).val + n - bstar.val) % n ≤ r
        have hbstar_lt := bstar.isLt
        have hd_mod : dFun (g j) = r + 1 + j.val := hd_g
        have hdb_eq : dFun bstar = dstar := hdbstar.symm
        dsimp only [dFun] at hd_mod hdb_eq
        have hm1 : ((g j).val + n - bstar.val) % n = ((r + 1 + j.val) - dstar) := by
          have hg_lt := (g j).isLt
          by_cases h1 : a.val ≤ (g j).val <;> by_cases h2 : a.val ≤ bstar.val
          · have hdg : (g j).val - a.val = r + 1 + j.val := by
              have hsub : (g j).val + n - a.val = ((g j).val - a.val) + n := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd_mod; exact hd_mod
            have hdb : bstar.val - a.val = dstar := by
              have hsub : bstar.val + n - a.val = (bstar.val - a.val) + n := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdb_eq; exact hdb_eq
            have hdiff : (g j).val + n - bstar.val = (r + 1 + j.val - dstar) + n := by omega
            rw [hdiff, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hdg : (g j).val - a.val = r + 1 + j.val := by
              have hsub : (g j).val + n - a.val = ((g j).val - a.val) + n := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd_mod; exact hd_mod
            have hdb : bstar.val + n - a.val = dstar := by
              rw [Nat.mod_eq_of_lt (by omega)] at hdb_eq; exact hdb_eq
            have hdiff : (g j).val + n - bstar.val = r + 1 + j.val - dstar := by omega
            rw [hdiff, Nat.mod_eq_of_lt (by omega)]
          · have hdg : (g j).val + n - a.val = r + 1 + j.val := by
              rw [Nat.mod_eq_of_lt (by omega)] at hd_mod; exact hd_mod
            have hdb : bstar.val - a.val = dstar := by
              have hsub : bstar.val + n - a.val = (bstar.val - a.val) + n := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdb_eq; exact hdb_eq
            have hdiff : (g j).val + n - bstar.val = r + 1 + j.val - dstar := by omega
            rw [hdiff, Nat.mod_eq_of_lt (by omega)]
          · have hdg : (g j).val + n - a.val = r + 1 + j.val := by
              rw [Nat.mod_eq_of_lt (by omega)] at hd_mod; exact hd_mod
            have hdb : bstar.val + n - a.val = dstar := by
              rw [Nat.mod_eq_of_lt (by omega)] at hdb_eq; exact hdb_eq
            by_cases hgb : bstar.val ≤ (g j).val
            · have hdiff : (g j).val + n - bstar.val = (r + 1 + j.val - dstar) + n := by omega
              rw [hdiff, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hdiff : (g j).val + n - bstar.val = r + 1 + j.val - dstar := by omega
              exfalso; omega
        rw [hm1]
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_ga, hrel_ga⟩, bstar, hbstarX, hrel_bg⟩
    have hY_ge : dstar ≤
        ((strictIn (circulantTourn r).rel a).filter
          (fun k => ∃ b ∈ X, (circulantTourn r).rel b k)).card := by
      calc dstar = (Finset.univ.image g).card := by
            rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
        _ ≤ ((strictIn (circulantTourn r).rel a).filter
            (fun k => ∃ b ∈ X, (circulantTourn r).rel b k)).card := by
            refine Finset.card_le_card fun y hy => ?_
            rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
            exact hg_mem j
    have hle : (X.card : ℝ) ≤
        (((strictIn (circulantTourn r).rel a).filter
          (fun k => ∃ b ∈ X, (circulantTourn r).rel b k)).card : ℝ) := by
      exact_mod_cast hX_card_le.trans hY_ge
    convert hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXne, Finset.card_empty]
    exact_mod_cast Nat.zero_le _

private lemma lexProduct_circulant_isRegular {Q : Type*} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {TQ : ReflRel Q} (hTQ : IsTournament TQ)
    (r : Q → ℕ)
    (hbal : ∀ j : Q,
      ∑ j' ∈ strictOut TQ.rel j, ((2 * r j' + 1 : ℕ) : ℝ) =
        ∑ j'' ∈ strictIn TQ.rel j, ((2 * r j'' + 1 : ℕ) : ℝ)) :
    let m : Q → ℕ := fun j => 2 * r j + 1
    let TM : ∀ j, ReflRel (Fin (m j)) := fun j => circulantTourn (r j)
    let K : ℕ := (∑ j : Q, m j - 1) / 2
    IsRegularTournament (lexTournament TQ TM) K := by
  classical
  intro m TM K
  have hm_bal_nat : ∀ j : Q,
      ∑ j' ∈ strictOut TQ.rel j, m j' = ∑ j'' ∈ strictIn TQ.rel j, m j'' := by
    intro j
    have h := hbal j
    exact_mod_cast h
  have hsum_j : ∀ j : Q,
      ∑ q : Q, m q = m j + 2 * ∑ j' ∈ strictOut TQ.rel j, m j' := by
    intro j
    obtain ⟨hd1, hd2, hd3, hpart⟩ := tournament_three_way_partition hTQ j
    have huniv : Finset.univ = insert j (strictOut TQ.rel j ∪ strictIn TQ.rel j) := hpart.symm
    have hj_not : j ∉ strictOut TQ.rel j ∪ strictIn TQ.rel j := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact (Finset.disjoint_left.mp hd1 (Finset.mem_singleton_self j)) h1
      · exact (Finset.disjoint_left.mp hd2 (Finset.mem_singleton_self j)) h2
    calc ∑ q : Q, m q
        = ∑ q ∈ insert j (strictOut TQ.rel j ∪ strictIn TQ.rel j), m q := by
          rw [← huniv]
      _ = m j + ∑ q ∈ strictOut TQ.rel j ∪ strictIn TQ.rel j, m q :=
          Finset.sum_insert hj_not
      _ = m j + (∑ j' ∈ strictOut TQ.rel j, m j' + ∑ j'' ∈ strictIn TQ.rel j, m j'') := by
          rw [Finset.sum_union hd3]
      _ = m j + 2 * ∑ j' ∈ strictOut TQ.rel j, m j' := by
          rw [hm_bal_nat j]; ring
  refine ⟨isTournament_lex hTQ (fun j => (circulantTourn_isRegular (r j)).1), fun ⟨j, x⟩ => ?_⟩
  have hdecomp := (lexProduct_Hv_decomposition hTQ
    (fun j => (circulantTourn_isRegular (r j)).1) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) j x).1
  rw [hdecomp.1, Finset.card_union_of_disjoint hdecomp.2, Finset.card_image_of_injective,
    Finset.card_sigma]
  · simp only [Finset.card_univ, Fintype.card_fin]
    rw [(circulantTourn_isRegular (r j)).2 x]
    have hs := hsum_j j
    have hK : K = r j + ∑ j' ∈ strictOut TQ.rel j, m j' := by
      dsimp only [K]
      rw [hs]
      change (2 * r j + 1 + 2 * ∑ j' ∈ strictOut TQ.rel j, m j' - 1) / 2 = _
      omega
    exact hK.symm
  · intro a b hab
    exact eq_of_heq (Sigma.mk.inj hab).2

private lemma winsT1Only_scale {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {w₁ w₂ : V → ℝ} (c : ℝ) (hc : 0 < c)
    (hscale : ∀ v : V, w₂ v = c * w₁ v) {v : V}
    (hWin : WinsT1Only T w₁ v) : WinsT1Only T w₂ v := by
  refine ⟨fun u => ?_, fun X hX => ?_⟩
  · rw [hscale u]; exact mul_nonneg hc.le (hWin.1 u)
  · simp_rw [hscale, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hWin.2 X hX) hc.le

/-- **Theorem 4A(2) (`balanced_T1_only_iff_regular_T1_only`):**
Exact logical equivalence between `Balanced_T1_only` (for all balanced `(T, w)`) and
`Regular_T1_only` (for all unweighted regular tournaments). -/
theorem balanced_T1_only_iff_regular_T1_only : BalancedT1Only ↔ RegularT1Only := by
  constructor
  · intro hBal V _ _ _ T k hReg
    exact hBal V T (fun _ => (1 : ℝ)) hReg.1 (regularTournament_isBalanced hReg)
  · intro hReg V _ _ _ T w hT hBal
    have hodd : Odd (Fintype.card V) := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      exact even_tournament_no_balanced_weights hT hev hBal
    obtain ⟨_, _, w₀, hw₀_ker, _, hw₀_odd⟩ := odd_tournament_skewAdj_ker_rank_one_all_odd hT hodd
    have hw_ker : ((skewMat T).map (Int.castRingHom ℝ)) *ᵥ w = 0 :=
      skewMat_mulVec_real_eq_zero_of_balanced hT hBal.2
    have hw₀R_ker : ((skewMat T).map (Int.castRingHom ℝ)) *ᵥ (fun v => (w₀ v : ℝ)) = 0 := by
      ext i
      have hi := congrArg (Int.castRingHom ℝ) (congrFun hw₀_ker i)
      simpa [Matrix.mulVec, dotProduct] using hi
    have hw₀_ne : (fun v => (w₀ v : ℝ)) ≠ 0 := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      intro h0
      have hv0 : w₀ v₀ = 0 := Int.cast_eq_zero.mp (congrFun h0 v₀)
      rcases hw₀_odd v₀ with ⟨k, hk⟩
      omega
    obtain ⟨c, hc_eq⟩ := skewMat_ker_collinear hT hodd hw_ker hw₀R_ker hw₀_ne
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hcv0 : c * (w₀ v₀ : ℝ) = w v₀ := by
      have := congrFun hc_eq v₀
      simpa using this.symm
    have hcw0_pos : 0 < c * (w₀ v₀ : ℝ) := by rw [hcv0]; exact hBal.1 v₀
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, zero_mul] at hcw0_pos; exact lt_irrefl 0 hcw0_pos
    have hex_int : ∃ (c' : ℝ) (w' : V → ℤ), 0 < c' ∧ (∀ v : V, w v = c' * (w' v : ℝ)) ∧
        (∀ v : V, 0 < w' v ∧ Odd (w' v)) ∧ (skewMat T) *ᵥ w' = 0 := by
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · refine ⟨-c, -w₀, neg_pos.mpr hc_neg, fun v => ?_, fun v => ?_, ?_⟩
        · have hv := congrFun hc_eq v
          simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Int.cast_neg] at hv ⊢
          linarith
        · have hcv : (-c) * ((-w₀ v : ℤ) : ℝ) = w v := by
            have hv := congrFun hc_eq v
            simp only [Pi.smul_apply, smul_eq_mul, Int.cast_neg] at hv ⊢
            linarith
          have hwv_pos : 0 < (-w₀ v : ℤ) := by
            have : (0 : ℝ) < ((-w₀ v : ℤ) : ℝ) := by
              nlinarith [hBal.1 v, neg_pos.mpr hc_neg]
            exact_mod_cast this
          exact ⟨hwv_pos, (hw₀_odd v).neg⟩
        · change (skewMat T).mulVecLin (-w₀) = 0
          rw [map_neg]
          change -((skewMat T) *ᵥ w₀) = 0
          rw [hw₀_ker, neg_zero]
      · refine ⟨c, w₀, hc_pos, fun v => ?_, fun v => ?_, hw₀_ker⟩
        · have hv := congrFun hc_eq v
          simpa [Pi.smul_apply, smul_eq_mul] using hv
        · have hwv_pos : 0 < w₀ v := by
            have : (0 : ℝ) < (w₀ v : ℝ) := by
              have hv := congrFun hc_eq v
              simp only [Pi.smul_apply, smul_eq_mul] at hv
              nlinarith [hBal.1 v]
            exact_mod_cast this
          exact ⟨hwv_pos, hw₀_odd v⟩
    rcases hex_int with ⟨c', w', hc'_pos, hw_scale, hw'_pos_odd, hw'_ker⟩
    let r : V → ℕ := fun v => (w' v).toNat / 2
    have hm_eq : ∀ v : V, 2 * r v + 1 = (w' v).toNat := fun v => by
      have hpos := (hw'_pos_odd v).1
      have hodd' := (hw'_pos_odd v).2
      have hw'_eq : ((w' v).toNat : ℤ) = w' v := Int.toNat_of_nonneg hpos.le
      have hodd_nat : Odd (w' v).toNat := by
        rw [← Int.odd_coe_nat, hw'_eq]
        exact hodd'
      rcases hodd_nat with ⟨t, ht⟩
      dsimp only [r]
      omega
    have hm_cast : ∀ v : V, ((2 * r v + 1 : ℕ) : ℝ) = (w' v : ℝ) := fun v => by
      rw [hm_eq v]
      have hpos := (hw'_pos_odd v).1
      exact_mod_cast Int.toNat_of_nonneg hpos.le
    have hw'_bal : ∀ j : V,
        ∑ j' ∈ strictOut T.rel j, ((2 * r j' + 1 : ℕ) : ℝ) =
          ∑ j'' ∈ strictIn T.rel j, ((2 * r j'' + 1 : ℕ) : ℝ) := by
      intro j
      simp_rw [hm_cast]
      have hj_ker : (((skewMat T).map (Int.castRingHom ℝ)) *ᵥ (fun q => (w' q : ℝ))) j = 0 := by
        have hi := congrArg (Int.castRingHom ℝ) (congrFun hw'_ker j)
        simpa [Matrix.mulVec, dotProduct] using hi
      have hdiff :
          (∑ j' ∈ strictOut T.rel j, (w' j' : ℝ)) - ∑ j'' ∈ strictIn T.rel j, (w' j'' : ℝ) =
            0 := by
        rw [← hj_ker, strictOut, strictIn, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_sub_distrib]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [skewMat, Matrix.of_apply]
        by_cases hxj : x = j
        · subst hxj; simp
        · have hjx : j ≠ x := Ne.symm hxj
          by_cases hrel : T.rel j x
          · have hnr : ¬ T.rel x j := (hT j x hjx).mp hrel
            simp [hjx, hxj, hrel, hnr]
          · have hrev : T.rel x j := (hT x j hxj).mpr hrel
            simp [hjx, hxj, hrel, hrev]
      linarith
    let M : V → Type := fun j => Fin (2 * r j + 1)
    let TM : ∀ j, ReflRel (M j) := fun j => circulantTourn (r j)
    let K : ℕ := (∑ j : V, (2 * r j + 1) - 1) / 2
    have hLexReg : IsRegularTournament (lexTournament T TM) K :=
      lexProduct_circulant_isRegular hT r hw'_bal
    have : Nonempty (Σ j : V, M j) := ⟨⟨v₀, ⟨0, by omega⟩⟩⟩
    obtain ⟨⟨j, x⟩, hjx_win⟩ := hReg (Σ j : V, M j) (lexTournament T TM) K hLexReg
    have hDecomp := (lexProduct_Hv_decomposition hT
      (fun q => (circulantTourn_isRegular (r q)).1) (fun _ => (1 : ℝ)) (fun _ => zero_le_one) j x)
    have hQ_win := (hDecomp.2.2.2.2.mp hjx_win).2
    have hW_eq : (fun q : V => ∑ _y : M q, (1 : ℝ)) = fun q => (w' q : ℝ) := by
      ext q
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, M]
      exact hm_cast q
    rw [hW_eq] at hQ_win
    exact ⟨j, winsT1Only_scale c' hc'_pos hw_scale hQ_win⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.balanced_T1_only_iff_regular_T1_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_T1_only_iff_regular_T1_only

/-- Explicit `7`-vertex prime balanced tournament `G_7` (`w = [5, 5, 1, 1, 7, 9, 7]`, total `35`,
winners `{4, 5, 6}` of total weight `23`). -/
def g7Row (i : Fin 7) : Fin 7 → Bool :=
  match i with
  | 0 => ![false, true, true, false, false, true, false]
  | 1 => ![false, false, true, false, true, false, true]
  | 2 => ![false, false, false, true, true, true, false]
  | 3 => ![true, true, false, false, true, false, false]
  | 4 => ![true, false, false, false, false, true, false]
  | 5 => ![false, true, false, true, false, false, true]
  | 6 => ![true, false, true, true, true, false, false]

/-- `ReflRel (Fin 7)` for `G_7`. -/
def g7Tourn : ReflRel (Fin 7) where
  rel i j := i = j ∨ g7Row i j = true
  refl _ := Or.inl rfl

/-- Integer weights `[5, 5, 1, 1, 7, 9, 7]` on `G_7` (sum `35`). -/
def g7WNat : Fin 7 → ℕ := ![5, 5, 1, 1, 7, 9, 7]

private def g7Out (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => g7Row i j)

private def g7In (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => g7Row j i)

private lemma strictOut_g7_eq (i : Fin 7) : strictOut g7Tourn.rel i = g7Out i := by
  classical
  ext j
  rw [strictOut, Finset.mem_filter, g7Out, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, g7Tourn]
  fin_cases i <;> fin_cases j <;> simp [g7Row]

private lemma strictIn_g7_eq (i : Fin 7) : strictIn g7Tourn.rel i = g7In i := by
  classical
  ext j
  rw [strictIn, Finset.mem_filter, g7In, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, g7Tourn]
  fin_cases i <;> fin_cases j <;> simp [g7Row]

private lemma g7_isTournament : IsTournament g7Tourn := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [g7Tourn, g7Row] at hij ⊢

private lemma g7_isBalanced_nat :
    ∀ i : Fin 7, ∑ j ∈ strictOut g7Tourn.rel i, g7WNat j =
      ∑ k ∈ strictIn g7Tourn.rel i, g7WNat k := by
  intro i
  rw [strictOut_g7_eq, strictIn_g7_eq]
  fin_cases i <;> decide

open Classical in
private lemma g7_wins_iff_four_le (v : Fin 7) :
    WinsT1Only g7Tourn (fun i => (g7WNat i : ℝ)) v ↔ 4 ≤ v.val := by
  constructor
  · rintro ⟨_, hHall⟩
    by_contra hlt
    have hv4 : v.val < 4 := by omega
    have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      rcases (by omega : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3) with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    rcases hv_cases with rfl | rfl | rfl | rfl
    · have hX : ({5} : Finset (Fin 7)) ⊆ strictOut g7Tourn.rel 0 := by
        rw [strictOut_g7_eq]; decide
      have hle := hHall {5} hX
      have hl : (∑ b ∈ ({5} : Finset (Fin 7)), (g7WNat b : ℝ)) = 9 := by
        norm_num [g7WNat]
      have hs : ∀ {inst : DecidablePred fun k => ∃ b ∈ ({5} : Finset (Fin 7)), g7Tourn.rel b k},
          @Finset.filter (Fin 7) (fun k => ∃ b ∈ ({5} : Finset (Fin 7)), g7Tourn.rel b k) inst
            (strictIn g7Tourn.rel 0) = {3, 6} := by
        intro inst
        ext k
        rw [Finset.mem_filter, strictIn_g7_eq, g7In, Finset.mem_filter]
        fin_cases k <;> simp [g7Tourn, g7Row]
      have hr : (∑ k ∈ ({3, 6} : Finset (Fin 7)), (g7WNat k : ℝ)) = 8 := by
        norm_num [g7WNat]
      rw [hs] at hle
      dsimp only at hle
      linarith
    · have hX : ({6} : Finset (Fin 7)) ⊆ strictOut g7Tourn.rel 1 := by
        rw [strictOut_g7_eq]; decide
      have hle := hHall {6} hX
      have hl : (∑ b ∈ ({6} : Finset (Fin 7)), (g7WNat b : ℝ)) = 7 := by
        norm_num [g7WNat]
      have hs : ∀ {inst : DecidablePred fun k => ∃ b ∈ ({6} : Finset (Fin 7)), g7Tourn.rel b k},
          @Finset.filter (Fin 7) (fun k => ∃ b ∈ ({6} : Finset (Fin 7)), g7Tourn.rel b k) inst
            (strictIn g7Tourn.rel 1) = {0, 3} := by
        intro inst
        ext k
        rw [Finset.mem_filter, strictIn_g7_eq, g7In, Finset.mem_filter]
        fin_cases k <;> simp [g7Tourn, g7Row]
      have hr : (∑ k ∈ ({0, 3} : Finset (Fin 7)), (g7WNat k : ℝ)) = 6 := by
        norm_num [g7WNat]
      rw [hs] at hle
      dsimp only at hle
      linarith
    · have hX : ({4} : Finset (Fin 7)) ⊆ strictOut g7Tourn.rel 2 := by
        rw [strictOut_g7_eq]; decide
      have hle := hHall {4} hX
      have hl : (∑ b ∈ ({4} : Finset (Fin 7)), (g7WNat b : ℝ)) = 7 := by
        norm_num [g7WNat]
      have hs : ∀ {inst : DecidablePred fun k => ∃ b ∈ ({4} : Finset (Fin 7)), g7Tourn.rel b k},
          @Finset.filter (Fin 7) (fun k => ∃ b ∈ ({4} : Finset (Fin 7)), g7Tourn.rel b k) inst
            (strictIn g7Tourn.rel 2) = {0} := by
        intro inst
        ext k
        rw [Finset.mem_filter, strictIn_g7_eq, g7In, Finset.mem_filter]
        fin_cases k <;> simp [g7Tourn, g7Row]
      have hr : (∑ k ∈ ({0} : Finset (Fin 7)), (g7WNat k : ℝ)) = 5 := by
        norm_num [g7WNat]
      rw [hs] at hle
      dsimp only at hle
      linarith
    · have hX : ({0, 4} : Finset (Fin 7)) ⊆ strictOut g7Tourn.rel 3 := by
        rw [strictOut_g7_eq]; decide
      have hle := hHall {0, 4} hX
      have hl : (∑ b ∈ ({0, 4} : Finset (Fin 7)), (g7WNat b : ℝ)) = 12 := by
        norm_num [g7WNat]
      have hs : ∀ {inst : DecidablePred fun k =>
            ∃ b ∈ ({0, 4} : Finset (Fin 7)), g7Tourn.rel b k},
          @Finset.filter (Fin 7) (fun k => ∃ b ∈ ({0, 4} : Finset (Fin 7)), g7Tourn.rel b k) inst
            (strictIn g7Tourn.rel 3) = {2, 5} := by
        intro inst
        ext k
        rw [Finset.mem_filter, strictIn_g7_eq, g7In, Finset.mem_filter]
        fin_cases k <;> simp [g7Tourn, g7Row]
      have hr : (∑ k ∈ ({2, 5} : Finset (Fin 7)), (g7WNat k : ℝ)) = 10 := by
        norm_num [g7WNat]
      rw [hs] at hle
      dsimp only at hle
      linarith
  · intro hv4
    refine ⟨fun i => Nat.cast_nonneg _, fun X hX => ?_⟩
    rw [strictOut_g7_eq] at hX
    have hnn : ∀ i : Fin 7, (0 : ℝ) ≤ g7WNat i := fun i => Nat.cast_nonneg _
    have hY_ge_sum : ∀ (S : Finset (Fin 7))
        {inst : DecidablePred fun k => ∃ b ∈ X, g7Tourn.rel b k},
        (∀ k ∈ S, k ∈ g7In v ∧ ∃ b ∈ X, g7Tourn.rel b k) →
        ∑ k ∈ S, (g7WNat k : ℝ) ≤
          ∑ k ∈ @Finset.filter (Fin 7) (fun k => ∃ b ∈ X, g7Tourn.rel b k) inst
            (strictIn g7Tourn.rel v), (g7WNat k : ℝ) := by
      intro S inst hS
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hnn k)
      rw [Finset.mem_filter, strictIn_g7_eq]
      exact hS k hk
    have hv_cases : v = 4 ∨ v = 5 ∨ v = 6 := by
      rcases (by omega : v.val = 4 ∨ v.val = 5 ∨ v.val = 6) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hv_cases with rfl | rfl | rfl
    · have hOut4 : g7Out 4 = {0, 5} := by decide
      have hIn4 : g7In 4 = {1, 2, 3, 6} := by decide
      rw [hOut4] at hX
      have h1_4 : ∀ b ∈ X, b = 0 ∨ b = 5 := fun b hb => by simpa using hX hb
      by_cases h0 : (0 : Fin 7) ∈ X <;> by_cases h5 : (5 : Fin 7) ∈ X
      · have hX_le : ∑ b ∈ X, (g7WNat b : ℝ) ≤
            ∑ b ∈ ({0, 5} : Finset (Fin 7)), (g7WNat b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hX fun i _ _ => hnn i
        have h14 : (∑ b ∈ ({0, 5} : Finset (Fin 7)), (g7WNat b : ℝ)) = 14 := by norm_num [g7WNat]
        have h14' : (∑ k ∈ ({1, 2, 3, 6} : Finset (Fin 7)), (g7WNat k : ℝ)) = 14 := by
          norm_num [g7WNat]
        calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
            = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
          _ ≤ ∑ k ∈ ({1, 2, 3, 6} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
          _ ≤ _ := hY_ge_sum {1, 2, 3, 6} fun k hk => by
              rw [hIn4]
              refine ⟨hk, ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl | rfl | rfl
              · exact ⟨0, h0, by simp [g7Tourn, g7Row]⟩
              · exact ⟨0, h0, by simp [g7Tourn, g7Row]⟩
              · exact ⟨5, h5, by simp [g7Tourn, g7Row]⟩
              · exact ⟨5, h5, by simp [g7Tourn, g7Row]⟩
      · have hXsub : X ⊆ {0} := fun b hb =>
          Finset.mem_singleton.mpr ((h1_4 b hb).resolve_right fun h => h5 (h ▸ hb))
        have hX_le : ∑ b ∈ X, (g7WNat b : ℝ) ≤ (g7WNat 0 : ℝ) := by
          simpa using Finset.sum_le_sum_of_subset_of_nonneg hXsub fun i _ _ => hnn i
        have h0val : (g7WNat 0 : ℝ) = 5 := by norm_num [g7WNat]
        have h12 : (∑ k ∈ ({1, 2} : Finset (Fin 7)), (g7WNat k : ℝ)) = 6 := by norm_num [g7WNat]
        calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
            = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
          _ ≤ ∑ k ∈ ({1, 2} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
          _ ≤ _ := hY_ge_sum {1, 2} fun k hk => by
              rw [hIn4]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk with rfl | rfl
              · exact ⟨Or.inl rfl, 0, h0, by simp [g7Tourn, g7Row]⟩
              · exact ⟨Or.inr (Or.inl rfl), 0, h0, by simp [g7Tourn, g7Row]⟩
      · have hXsub : X ⊆ {5} := fun b hb =>
          Finset.mem_singleton.mpr ((h1_4 b hb).resolve_left fun h => h0 (h ▸ hb))
        have hX_le : ∑ b ∈ X, (g7WNat b : ℝ) ≤ (g7WNat 5 : ℝ) := by
          simpa using Finset.sum_le_sum_of_subset_of_nonneg hXsub fun i _ _ => hnn i
        have h5val : (g7WNat 5 : ℝ) = 9 := by norm_num [g7WNat]
        have h136 : (∑ k ∈ ({1, 3, 6} : Finset (Fin 7)), (g7WNat k : ℝ)) = 13 := by
          norm_num [g7WNat]
        calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
            = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
          _ ≤ ∑ k ∈ ({1, 3, 6} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
          _ ≤ _ := hY_ge_sum {1, 3, 6} fun k hk => by
              rw [hIn4]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
              rcases hk with rfl | rfl | rfl
              · exact ⟨Or.inl rfl, 5, h5, by simp [g7Tourn, g7Row]⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), 5, h5, by simp [g7Tourn, g7Row]⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), 5, h5, by simp [g7Tourn, g7Row]⟩
      · have hXeq : X = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb
          rcases h1_4 b hb with rfl | rfl <;> contradiction
        rw [hXeq, Finset.sum_empty]
        exact Finset.sum_nonneg fun k _ => hnn k
    · have hOut5 : g7Out 5 = {1, 3, 6} := by decide
      have hIn5 : g7In 5 = {0, 2, 4} := by decide
      rw [hOut5] at hX
      have hX_le : ∑ b ∈ X, (g7WNat b : ℝ) ≤
          ∑ b ∈ ({1, 3, 6} : Finset (Fin 7)), (g7WNat b : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hX fun i _ _ => hnn i
      have h136 : (∑ b ∈ ({1, 3, 6} : Finset (Fin 7)), (g7WNat b : ℝ)) = 13 := by norm_num [g7WNat]
      by_cases h6 : (6 : Fin 7) ∈ X
      · have h024 : (∑ k ∈ ({0, 2, 4} : Finset (Fin 7)), (g7WNat k : ℝ)) = 13 := by
          norm_num [g7WNat]
        calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
            = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
          _ ≤ ∑ k ∈ ({0, 2, 4} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
          _ ≤ _ := hY_ge_sum {0, 2, 4} fun k hk => by
              rw [hIn5]
              refine ⟨hk, 6, h6, ?_⟩
              fin_cases k <;> simp [g7Tourn, g7Row] at hk ⊢
      · by_cases h3 : (3 : Fin 7) ∈ X
        · have hXsub : X ⊆ {1, 3} := fun b hb => by
            have hmem := hX hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (h6 hb)
          have hXle13 : ∑ b ∈ X, (g7WNat b : ℝ) ≤
              ∑ b ∈ ({1, 3} : Finset (Fin 7)), (g7WNat b : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hXsub fun i _ _ => hnn i
          have h13 : (∑ b ∈ ({1, 3} : Finset (Fin 7)), (g7WNat b : ℝ)) = 6 := by norm_num [g7WNat]
          have h04 : (∑ k ∈ ({0, 4} : Finset (Fin 7)), (g7WNat k : ℝ)) = 12 := by
            norm_num [g7WNat]
          calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
              = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
            _ ≤ ∑ k ∈ ({0, 4} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
            _ ≤ _ := hY_ge_sum {0, 4} fun k hk => by
                rw [hIn5]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
                rcases hk with rfl | rfl
                · exact ⟨Or.inl rfl, 3, h3, by simp [g7Tourn, g7Row]⟩
                · exact ⟨Or.inr (Or.inr rfl), 3, h3, by simp [g7Tourn, g7Row]⟩
        · by_cases h1 : (1 : Fin 7) ∈ X
          · have hXsub : X ⊆ {1} := fun b hb => by
              have hmem := hX hb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
              rcases hmem with rfl | rfl | rfl
              · rfl
              · exact False.elim (h3 hb)
              · exact False.elim (h6 hb)
            have hXle1 : ∑ b ∈ X, (g7WNat b : ℝ) ≤ (g7WNat 1 : ℝ) := by
              simpa using Finset.sum_le_sum_of_subset_of_nonneg hXsub fun i _ _ => hnn i
            have h1val : (g7WNat 1 : ℝ) = 5 := by norm_num [g7WNat]
            have h24 : (∑ k ∈ ({2, 4} : Finset (Fin 7)), (g7WNat k : ℝ)) = 8 := by
              norm_num [g7WNat]
            calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
                = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
              _ ≤ ∑ k ∈ ({2, 4} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
              _ ≤ _ := hY_ge_sum {2, 4} fun k hk => by
                  rw [hIn5]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
                  rcases hk with rfl | rfl
                  · exact ⟨Or.inr (Or.inl rfl), 1, h1, by simp [g7Tourn, g7Row]⟩
                  · exact ⟨Or.inr (Or.inr rfl), 1, h1, by simp [g7Tourn, g7Row]⟩
          · have hXeq : X = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro b hb
              have hmem := hX hb
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl | rfl <;> contradiction
            rw [hXeq, Finset.sum_empty]
            exact Finset.sum_nonneg fun k _ => hnn k
    · have hOut6 : g7Out 6 = {0, 2, 3, 4} := by decide
      have hIn6 : g7In 6 = {1, 5} := by decide
      rw [hOut6] at hX
      by_cases h0 : (0 : Fin 7) ∈ X
      · have hX_le : ∑ b ∈ X, (g7WNat b : ℝ) ≤
            ∑ b ∈ ({0, 2, 3, 4} : Finset (Fin 7)), (g7WNat b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hX fun i _ _ => hnn i
        have h0234 : (∑ b ∈ ({0, 2, 3, 4} : Finset (Fin 7)), (g7WNat b : ℝ)) = 14 := by
          norm_num [g7WNat]
        have h15 : (∑ k ∈ ({1, 5} : Finset (Fin 7)), (g7WNat k : ℝ)) = 14 := by
          norm_num [g7WNat]
        calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
            = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
          _ ≤ ∑ k ∈ ({1, 5} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
          _ ≤ _ := hY_ge_sum {1, 5} fun k hk => by
              rw [hIn6]
              refine ⟨hk, 0, h0, ?_⟩
              fin_cases k <;> simp [g7Tourn, g7Row] at hk ⊢
      · have hXsub234 : X ⊆ {2, 3, 4} := fun b hb => by
          have hmem := hX hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl | rfl
          · exact False.elim (h0 hb)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hX_le9 : ∑ b ∈ X, (g7WNat b : ℝ) ≤
            ∑ b ∈ ({2, 3, 4} : Finset (Fin 7)), (g7WNat b : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hXsub234 fun i _ _ => hnn i
        have h234 : (∑ b ∈ ({2, 3, 4} : Finset (Fin 7)), (g7WNat b : ℝ)) = 9 := by
          norm_num [g7WNat]
        by_cases h2 : (2 : Fin 7) ∈ X
        · have h5val : (∑ k ∈ ({5} : Finset (Fin 7)), (g7WNat k : ℝ)) = 9 := by
            norm_num [g7WNat]
          calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
              = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
            _ ≤ ∑ k ∈ ({5} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
            _ ≤ _ := hY_ge_sum {5} fun k hk => by
                rw [Finset.mem_singleton] at hk; subst hk
                rw [hIn6]
                exact ⟨by simp, 2, h2, by simp [g7Tourn, g7Row]⟩
        · by_cases h4 : (4 : Fin 7) ∈ X
          · have h5val : (∑ k ∈ ({5} : Finset (Fin 7)), (g7WNat k : ℝ)) = 9 := by
              norm_num [g7WNat]
            calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
                = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
              _ ≤ ∑ k ∈ ({5} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
              _ ≤ _ := hY_ge_sum {5} fun k hk => by
                  rw [Finset.mem_singleton] at hk; subst hk
                  rw [hIn6]
                  exact ⟨by simp, 4, h4, by simp [g7Tourn, g7Row]⟩
          · by_cases h3 : (3 : Fin 7) ∈ X
            · have hXsub3 : X ⊆ {3} := fun b hb => by
                have hmem := hXsub234 hb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                rcases hmem with rfl | rfl | rfl
                · exact False.elim (h2 hb)
                · rfl
                · exact False.elim (h4 hb)
              have hXle3 : ∑ b ∈ X, (g7WNat b : ℝ) ≤ (g7WNat 3 : ℝ) := by
                simpa using Finset.sum_le_sum_of_subset_of_nonneg hXsub3 fun i _ _ => hnn i
              have h3val : (g7WNat 3 : ℝ) = 1 := by norm_num [g7WNat]
              have h1val : (∑ k ∈ ({1} : Finset (Fin 7)), (g7WNat k : ℝ)) = 5 := by
                norm_num [g7WNat]
              calc ∑ b ∈ X, (fun i => (g7WNat i : ℝ)) b
                  = ∑ b ∈ X, (g7WNat b : ℝ) := rfl
                _ ≤ ∑ k ∈ ({1} : Finset (Fin 7)), (g7WNat k : ℝ) := by linarith
                _ ≤ _ := hY_ge_sum {1} fun k hk => by
                    rw [Finset.mem_singleton] at hk; subst hk
                    rw [hIn6]
                    exact ⟨by simp, 3, h3, by simp [g7Tourn, g7Row]⟩
            · have hXeq : X = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro b hb
                have hmem := hXsub234 hb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with rfl | rfl | rfl <;> contradiction
              rw [hXeq, Finset.sum_empty]
              exact Finset.sum_nonneg fun k _ => hnn k

private def punitTourn : ReflRel PUnit where
  rel _ _ := True
  refl _ := trivial

private lemma punitTourn_isTournament : IsTournament punitTourn := fun a b hab => by
  cases a; cases b; exact False.elim (hab rfl)

private lemma punitTourn_out_in_empty (x : PUnit) :
    strictOut punitTourn.rel x = ∅ ∧ strictIn punitTourn.rel x = ∅ := by
  cases x
  exact ⟨by ext y; cases y; simp [strictOut], by ext y; cases y; simp [strictIn]⟩

private lemma punitTourn_winsT1Only (u : PUnit) : WinsT1Only punitTourn (fun _ => (1 : ℝ)) u := by
  refine ⟨fun _ => zero_le_one, fun X hX => ?_⟩
  have hEmp : strictOut punitTourn.rel u = ∅ := by
    ext x; cases x; cases u; simp [strictOut]
  rw [hEmp, Finset.subset_empty] at hX
  rw [hX, Finset.sum_empty]
  exact Finset.sum_nonneg fun _ _ => zero_le_one

/-- Concrete block type for `G_7^{(r+1)}`: light vertices `{0,1,2,3}` keep `PUnit`, winning
vertices `{4,5,6}` recursively receive `V`. -/
@[reducible] def G7BlockV (V : Type) (j : Fin 7) : Type :=
  match j with
  | 0 | 1 | 2 | 3 => PUnit
  | 4 | 5 | 6 => V

/-- Iterated vertex type of `G_7^{(r)}`. -/
@[reducible] def G7IterV : ℕ → Type
  | 0 => PUnit
  | r + 1 => Σ j : Fin 7, G7BlockV (G7IterV r) j

private instance instFintypeG7BlockV (V : Type) [Fintype V] (j : Fin 7) :
    Fintype (G7BlockV V j) :=
  match j with
  | 0 | 1 | 2 | 3 => inferInstanceAs (Fintype PUnit)
  | 4 | 5 | 6 => inferInstanceAs (Fintype V)

private instance instDecidableEqG7BlockV (V : Type) [DecidableEq V] (j : Fin 7) :
    DecidableEq (G7BlockV V j) :=
  match j with
  | 0 | 1 | 2 | 3 => inferInstanceAs (DecidableEq PUnit)
  | 4 | 5 | 6 => inferInstanceAs (DecidableEq V)

private instance instFintypeG7IterV : ∀ r : ℕ, Fintype (G7IterV r)
  | 0 => inferInstanceAs (Fintype PUnit)
  | r + 1 =>
      let _ := instFintypeG7IterV r
      inferInstanceAs (Fintype (Σ j : Fin 7, G7BlockV (G7IterV r) j))

private instance instDecidableEqG7IterV : ∀ r : ℕ, DecidableEq (G7IterV r)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | r + 1 =>
      let _ := instDecidableEqG7IterV r
      inferInstanceAs (DecidableEq (Σ j : Fin 7, G7BlockV (G7IterV r) j))

private instance instNonemptyG7IterV : ∀ r : ℕ, Nonempty (G7IterV r)
  | 0 => ⟨PUnit.unit⟩
  | _ + 1 => ⟨⟨0, PUnit.unit⟩⟩

private def g7BlockTourn {V : Type} (T : ReflRel V) (j : Fin 7) : ReflRel (G7BlockV V j) :=
  match j with
  | 0 | 1 | 2 | 3 => punitTourn
  | 4 | 5 | 6 => T

/-- Iterated balanced tournament `G_7^{(r)}`. -/
def g7IterTourn : ∀ r : ℕ, ReflRel (G7IterV r)
  | 0 => punitTourn
  | r + 1 => lexTournament g7Tourn (g7BlockTourn (g7IterTourn r))

/-- Iterated odd positive integer weights on `G_7^{(r)}` summing to `35 ^ r`. -/
def g7IterWNat : ∀ r : ℕ, G7IterV r → ℕ
  | 0, _ => 1
  | r + 1, ⟨j, x⟩ =>
      match j, x with
      | 0, _ => 5 * 35 ^ r
      | 1, _ => 5 * 35 ^ r
      | 2, _ => 1 * 35 ^ r
      | 3, _ => 1 * 35 ^ r
      | 4, x => 7 * g7IterWNat r x
      | 5, x => 9 * g7IterWNat r x
      | 6, x => 7 * g7IterWNat r x

open Classical in
private lemma g7Iter_props (r : ℕ) :
    IsTournament (g7IterTourn r) ∧
    (∀ v : G7IterV r, 0 < g7IterWNat r v ∧ Odd (g7IterWNat r v)) ∧
    (∑ v : G7IterV r, g7IterWNat r v = 35 ^ r) ∧
    IsBalancedWeighted (g7IterTourn r) (fun v => (g7IterWNat r v : ℝ)) ∧
    (∑ v ∈ Finset.univ.filter (fun v : G7IterV r =>
      WinsT1Only (g7IterTourn r) (fun u => (g7IterWNat r u : ℝ)) v), g7IterWNat r v = 23 ^ r) := by
  induction r with
  | zero =>
      refine ⟨punitTourn_isTournament, fun v => ⟨by simp [g7IterWNat], ⟨0, rfl⟩⟩, ?_, ?_, ?_⟩
      · simp [G7IterV, g7IterWNat]
      · refine ⟨fun v => by simp [g7IterWNat], fun v => ?_⟩
        cases v
        have hOut : strictOut punitTourn.rel PUnit.unit = ∅ := by
          ext x; cases x; simp [strictOut]
        have hIn : strictIn punitTourn.rel PUnit.unit = ∅ := by
          ext x; cases x; simp [strictIn]
        change (∑ j ∈ strictOut punitTourn.rel PUnit.unit, _) =
          ∑ k ∈ strictIn punitTourn.rel PUnit.unit, _
        rw [hOut, hIn]
      · have hfilt : Finset.univ.filter (fun v : G7IterV 0 =>
            WinsT1Only (g7IterTourn 0) (fun u => (g7IterWNat 0 u : ℝ)) v) = Finset.univ := by
          rw [Finset.eq_univ_iff_forall]
          rintro ⟨⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [g7IterTourn, g7IterWNat, Nat.cast_one]
          exact punitTourn_winsT1Only PUnit.unit
        rw [hfilt]
        simp [G7IterV, g7IterWNat]
  | succ r ih =>
      rcases ih with ⟨hT_r, hw_pos_odd, hsum_r, hbal_r, hwin_r⟩
      have hTM : ∀ j : Fin 7, IsTournament (g7BlockTourn (g7IterTourn r) j) := fun j => by
        fin_cases j <;> first | exact punitTourn_isTournament | exact hT_r
      have hT_succ : IsTournament (g7IterTourn (r + 1)) :=
        isTournament_lex g7_isTournament hTM
      have hpow_odd : Odd (35 ^ r) := by
        clear hT_r hw_pos_odd hsum_r hbal_r hwin_r hTM hT_succ
        induction r with
        | zero => simp
        | succ k hk =>
            rw [pow_succ]
            exact Odd.mul hk (by decide : Odd 35)
      have hw_pos_odd' : ∀ v : G7IterV (r + 1),
          0 < g7IterWNat (r + 1) v ∧ Odd (g7IterWNat (r + 1) v) := by
        rintro ⟨j, x⟩
        fin_cases j
        · exact ⟨Nat.mul_pos (by omega) (pow_pos (by omega) r),
            Odd.mul (by decide : Odd 5) hpow_odd⟩
        · exact ⟨Nat.mul_pos (by omega) (pow_pos (by omega) r),
            Odd.mul (by decide : Odd 5) hpow_odd⟩
        · exact ⟨Nat.mul_pos (by omega) (pow_pos (by omega) r),
            Odd.mul (by decide : Odd 1) hpow_odd⟩
        · exact ⟨Nat.mul_pos (by omega) (pow_pos (by omega) r),
            Odd.mul (by decide : Odd 1) hpow_odd⟩
        · exact ⟨Nat.mul_pos (by omega) (hw_pos_odd x).1,
            Odd.mul (by decide : Odd 7) (hw_pos_odd x).2⟩
        · exact ⟨Nat.mul_pos (by omega) (hw_pos_odd x).1,
            Odd.mul (by decide : Odd 9) (hw_pos_odd x).2⟩
        · exact ⟨Nat.mul_pos (by omega) (hw_pos_odd x).1,
            Odd.mul (by decide : Odd 7) (hw_pos_odd x).2⟩
      have hblock_sum : ∀ j : Fin 7,
          ∑ x : G7BlockV (G7IterV r) j, g7IterWNat (r + 1) ⟨j, x⟩ = g7WNat j * 35 ^ r := by
        intro j
        fin_cases j
        · simp [g7IterWNat, g7WNat, G7BlockV]
        · simp [g7IterWNat, g7WNat, G7BlockV]
        · simp [g7IterWNat, g7WNat, G7BlockV]
        · simp [g7IterWNat, g7WNat, G7BlockV]
        · have h1 : (∑ x : G7IterV r, 7 * g7IterWNat r x) = 7 * 35 ^ r := by
            rw [← Finset.mul_sum, hsum_r]
          exact h1
        · have h1 : (∑ x : G7IterV r, 9 * g7IterWNat r x) = 9 * 35 ^ r := by
            rw [← Finset.mul_sum, hsum_r]
          exact h1
        · have h1 : (∑ x : G7IterV r, 7 * g7IterWNat r x) = 7 * 35 ^ r := by
            rw [← Finset.mul_sum, hsum_r]
          exact h1
      have hsum_succ : ∑ v : G7IterV (r + 1), g7IterWNat (r + 1) v = 35 ^ (r + 1) := by
        calc ∑ v : G7IterV (r + 1), g7IterWNat (r + 1) v
            = ∑ j : Fin 7, ∑ x : G7BlockV (G7IterV r) j, g7IterWNat (r + 1) ⟨j, x⟩ :=
              Fintype.sum_sigma (fun v : Σ j : Fin 7, G7BlockV (G7IterV r) j =>
                g7IterWNat (r + 1) v)
          _ = ∑ j : Fin 7, g7WNat j * 35 ^ r := Finset.sum_congr rfl fun j _ => hblock_sum j
          _ = (∑ j : Fin 7, g7WNat j) * 35 ^ r := (Finset.sum_mul _ _ _).symm
          _ = 35 ^ (r + 1) := by
              have hg7sum : ∑ j : Fin 7, g7WNat j = 35 := by decide
              rw [hg7sum, pow_succ']
      have hbal_succ : IsBalancedWeighted (g7IterTourn (r + 1))
          (fun v => (g7IterWNat (r + 1) v : ℝ)) := by
        refine ⟨fun v => by dsimp only; exact_mod_cast (hw_pos_odd' v).1, fun ⟨j, x⟩ => ?_⟩
        have hdecomp := lexProduct_Hv_decomposition g7_isTournament hTM
          (fun v => (g7IterWNat (r + 1) v : ℝ)) (fun v => Nat.cast_nonneg _) j x
        dsimp only [g7IterTourn]
        rw [hdecomp.1.1, hdecomp.2.1.1,
          Finset.sum_union hdecomp.1.2, Finset.sum_union hdecomp.2.1.2,
          Finset.sum_image (fun a _ b _ hab => eq_of_heq (Sigma.mk.inj hab).2),
          Finset.sum_image (fun a _ b _ hab => eq_of_heq (Sigma.mk.inj hab).2),
          Finset.sum_sigma, Finset.sum_sigma]
        have hloc_bal :
            ∑ b ∈ strictOut (g7BlockTourn (g7IterTourn r) j).rel x,
              (g7IterWNat (r + 1) ⟨j, b⟩ : ℝ) =
            ∑ k ∈ strictIn (g7BlockTourn (g7IterTourn r) j).rel x,
              (g7IterWNat (r + 1) ⟨j, k⟩ : ℝ) := by
          fin_cases j
          · simp only [g7BlockTourn, (punitTourn_out_in_empty x).1, (punitTourn_out_in_empty x).2,
              Finset.sum_empty]
          · simp only [g7BlockTourn, (punitTourn_out_in_empty x).1, (punitTourn_out_in_empty x).2,
              Finset.sum_empty]
          · simp only [g7BlockTourn, (punitTourn_out_in_empty x).1, (punitTourn_out_in_empty x).2,
              Finset.sum_empty]
          · simp only [g7BlockTourn, (punitTourn_out_in_empty x).1, (punitTourn_out_in_empty x).2,
              Finset.sum_empty]
          · have h1 : (∑ b ∈ strictOut (g7IterTourn r).rel x,
                ((7 * g7IterWNat r b : ℕ) : ℝ)) =
                ∑ k ∈ strictIn (g7IterTourn r).rel x, ((7 * g7IterWNat r k : ℕ) : ℝ) := by
              simp_rw [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
              rw [hbal_r.2 x]
            exact h1
          · have h1 : (∑ b ∈ strictOut (g7IterTourn r).rel x,
                ((9 * g7IterWNat r b : ℕ) : ℝ)) =
                ∑ k ∈ strictIn (g7IterTourn r).rel x, ((9 * g7IterWNat r k : ℕ) : ℝ) := by
              simp_rw [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
              rw [hbal_r.2 x]
            exact h1
          · have h1 : (∑ b ∈ strictOut (g7IterTourn r).rel x,
                ((7 * g7IterWNat r b : ℕ) : ℝ)) =
                ∑ k ∈ strictIn (g7IterTourn r).rel x, ((7 * g7IterWNat r k : ℕ) : ℝ) := by
              simp_rw [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
              rw [hbal_r.2 x]
            exact h1
        have hext_bal :
            ∑ j' ∈ strictOut g7Tourn.rel j, ∑ y : G7BlockV (G7IterV r) j',
              (g7IterWNat (r + 1) ⟨j', y⟩ : ℝ) =
            ∑ j'' ∈ strictIn g7Tourn.rel j, ∑ y : G7BlockV (G7IterV r) j'',
              (g7IterWNat (r + 1) ⟨j'', y⟩ : ℝ) := by
          have hblock_real : ∀ q : Fin 7,
              ∑ y : G7BlockV (G7IterV r) q, (g7IterWNat (r + 1) ⟨q, y⟩ : ℝ) =
                (g7WNat q : ℝ) * ((35 : ℝ) ^ r) := fun q => by
            calc ∑ y : G7BlockV (G7IterV r) q, (g7IterWNat (r + 1) ⟨q, y⟩ : ℝ)
                = ((∑ y : G7BlockV (G7IterV r) q, g7IterWNat (r + 1) ⟨q, y⟩ : ℕ) : ℝ) :=
                  (Nat.cast_sum _ _).symm
              _ = ((g7WNat q * 35 ^ r : ℕ) : ℝ) := by rw [hblock_sum q]
              _ = (g7WNat q : ℝ) * ((35 : ℝ) ^ r) := by push_cast; ring
          simp_rw [hblock_real, ← Finset.sum_mul]
          have hnat : ∑ j' ∈ strictOut g7Tourn.rel j, (g7WNat j' : ℝ) =
              ∑ j'' ∈ strictIn g7Tourn.rel j, (g7WNat j'' : ℝ) := by
            exact_mod_cast g7_isBalanced_nat j
          rw [hnat]
        linarith
      have hwin_iff : ∀ j : Fin 7, ∀ x : G7BlockV (G7IterV r) j,
          WinsT1Only (g7IterTourn (r + 1)) (fun u => (g7IterWNat (r + 1) u : ℝ)) ⟨j, x⟩ ↔
            4 ≤ j.val ∧
              WinsT1Only (g7BlockTourn (g7IterTourn r) j)
                (fun y => (g7IterWNat (r + 1) ⟨j, y⟩ : ℝ)) x := by
        intro j x
        have hdecomp := lexProduct_Hv_decomposition g7_isTournament hTM
          (fun u => (g7IterWNat (r + 1) u : ℝ)) (fun u => Nat.cast_nonneg _) j x
        have hW_eq : (fun q : Fin 7 => ∑ y : G7BlockV (G7IterV r) q,
            (g7IterWNat (r + 1) ⟨q, y⟩ : ℝ)) =
            fun q => (35 : ℝ) ^ r * (g7WNat q : ℝ) := by
          ext q
          have h1 : ∑ y : G7BlockV (G7IterV r) q, (g7IterWNat (r + 1) ⟨q, y⟩ : ℝ) =
              (g7WNat q : ℝ) * (35 : ℝ) ^ r := by
            calc ∑ y : G7BlockV (G7IterV r) q, (g7IterWNat (r + 1) ⟨q, y⟩ : ℝ)
                = ((∑ y : G7BlockV (G7IterV r) q, g7IterWNat (r + 1) ⟨q, y⟩ : ℕ) : ℝ) :=
                  (Nat.cast_sum _ _).symm
              _ = ((g7WNat q * 35 ^ r : ℕ) : ℝ) := by rw [hblock_sum q]
              _ = (g7WNat q : ℝ) * ((35 : ℝ) ^ r) := by push_cast; ring
          linarith
        have hQ_iff : WinsT1Only g7Tourn (fun q => ∑ y : G7BlockV (G7IterV r) q,
            (g7IterWNat (r + 1) ⟨q, y⟩ : ℝ)) j ↔ 4 ≤ j.val := by
          rw [hW_eq]
          constructor
          · intro hW
            have hW' : WinsT1Only g7Tourn (fun q => (g7WNat q : ℝ)) j :=
              winsT1Only_scale ((1 : ℝ) / (35 : ℝ) ^ r)
                (by positivity) (fun q => by field_simp) hW
            exact (g7_wins_iff_four_le j).mp hW'
          · intro hj4
            exact winsT1Only_scale ((35 : ℝ) ^ r) (by positivity) (fun q => by ring)
              ((g7_wins_iff_four_le j).mpr hj4)
        exact hdecomp.2.2.2.2.trans (and_congr_right fun _ => hQ_iff) |>.trans and_comm
      have hwin_succ : ∑ v ∈ Finset.univ.filter (fun v : G7IterV (r + 1) =>
          WinsT1Only (g7IterTourn (r + 1)) (fun u => (g7IterWNat (r + 1) u : ℝ)) v),
          g7IterWNat (r + 1) v = 23 ^ (r + 1) := by
        let P : G7IterV (r + 1) → Prop :=
          fun v => WinsT1Only (g7IterTourn (r + 1)) (fun u => (g7IterWNat (r + 1) u : ℝ)) v
        have hsum_filt : ∑ v ∈ Finset.univ.filter P, g7IterWNat (r + 1) v =
            ∑ j : Fin 7, ∑ x : G7BlockV (G7IterV r) j,
              if P ⟨j, x⟩ then g7IterWNat (r + 1) ⟨j, x⟩ else 0 := by
          rw [Finset.sum_filter]
          exact Fintype.sum_sigma (fun v : Σ j : Fin 7, G7BlockV (G7IterV r) j =>
            if P v then g7IterWNat (r + 1) v else 0)
        rw [hsum_filt, Fin.sum_univ_seven]
        have hj0 : (∑ x : G7BlockV (G7IterV r) 0,
            if P ⟨0, x⟩ then g7IterWNat (r + 1) ⟨0, x⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            split_ifs with hP
            · exact absurd ((hwin_iff 0 x).mp hP).1 (by decide)
            · rfl
        have hj1 : (∑ x : G7BlockV (G7IterV r) 1,
            if P ⟨1, x⟩ then g7IterWNat (r + 1) ⟨1, x⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            split_ifs with hP
            · exact absurd ((hwin_iff 1 x).mp hP).1 (by decide)
            · rfl
        have hj2 : (∑ x : G7BlockV (G7IterV r) 2,
            if P ⟨2, x⟩ then g7IterWNat (r + 1) ⟨2, x⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            split_ifs with hP
            · exact absurd ((hwin_iff 2 x).mp hP).1 (by decide)
            · rfl
        have hj3 : (∑ x : G7BlockV (G7IterV r) 3,
            if P ⟨3, x⟩ then g7IterWNat (r + 1) ⟨3, x⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by
            split_ifs with hP
            · exact absurd ((hwin_iff 3 x).mp hP).1 (by decide)
            · rfl
        have hj4_iff : ∀ x : G7IterV r,
            P ⟨4, x⟩ ↔ WinsT1Only (g7IterTourn r) (fun u => (g7IterWNat r u : ℝ)) x := fun x => by
          have h := hwin_iff 4 x
          dsimp only [P]
          rw [h]
          simp only [g7BlockTourn, g7IterWNat]
          refine ⟨fun h1 => ?_, fun h1 => ⟨by decide, ?_⟩⟩
          · exact winsT1Only_scale ((1 : ℝ) / 7) (by positivity)
              (fun y => by push_cast; ring) h1.2
          · exact winsT1Only_scale 7 (by positivity) (fun y => by push_cast; ring) h1
        have hj5_iff : ∀ x : G7IterV r,
            P ⟨5, x⟩ ↔ WinsT1Only (g7IterTourn r) (fun u => (g7IterWNat r u : ℝ)) x := fun x => by
          have h := hwin_iff 5 x
          dsimp only [P]
          rw [h]
          simp only [g7BlockTourn, g7IterWNat]
          refine ⟨fun h1 => ?_, fun h1 => ⟨by decide, ?_⟩⟩
          · exact winsT1Only_scale ((1 : ℝ) / 9) (by positivity)
              (fun y => by push_cast; ring) h1.2
          · exact winsT1Only_scale 9 (by positivity) (fun y => by push_cast; ring) h1
        have hj6_iff : ∀ x : G7IterV r,
            P ⟨6, x⟩ ↔ WinsT1Only (g7IterTourn r) (fun u => (g7IterWNat r u : ℝ)) x := fun x => by
          have h := hwin_iff 6 x
          dsimp only [P]
          rw [h]
          simp only [g7BlockTourn, g7IterWNat]
          refine ⟨fun h1 => ?_, fun h1 => ⟨by decide, ?_⟩⟩
          · exact winsT1Only_scale ((1 : ℝ) / 7) (by positivity)
              (fun y => by push_cast; ring) h1.2
          · exact winsT1Only_scale 7 (by positivity) (fun y => by push_cast; ring) h1
        have hj4 : (∑ x : G7BlockV (G7IterV r) 4,
            if P ⟨4, x⟩ then g7IterWNat (r + 1) ⟨4, x⟩ else 0) = 7 * 23 ^ r := by
          have hcongr : (∑ x : G7IterV r, if P ⟨4, x⟩ then 7 * g7IterWNat r x else 0) =
              7 * ∑ x : G7IterV r, if WinsT1Only (g7IterTourn r)
                (fun u => (g7IterWNat r u : ℝ)) x then g7IterWNat r x else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hj4_iff x]
            split_ifs <;> ring
          conv_rhs at hcongr => rw [← Finset.sum_filter, hwin_r]
          exact hcongr
        have hj5 : (∑ x : G7BlockV (G7IterV r) 5,
            if P ⟨5, x⟩ then g7IterWNat (r + 1) ⟨5, x⟩ else 0) = 9 * 23 ^ r := by
          have hcongr : (∑ x : G7IterV r, if P ⟨5, x⟩ then 9 * g7IterWNat r x else 0) =
              9 * ∑ x : G7IterV r, if WinsT1Only (g7IterTourn r)
                (fun u => (g7IterWNat r u : ℝ)) x then g7IterWNat r x else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hj5_iff x]
            split_ifs <;> ring
          conv_rhs at hcongr => rw [← Finset.sum_filter, hwin_r]
          exact hcongr
        have hj6 : (∑ x : G7BlockV (G7IterV r) 6,
            if P ⟨6, x⟩ then g7IterWNat (r + 1) ⟨6, x⟩ else 0) = 7 * 23 ^ r := by
          have hcongr : (∑ x : G7IterV r, if P ⟨6, x⟩ then 7 * g7IterWNat r x else 0) =
              7 * ∑ x : G7IterV r, if WinsT1Only (g7IterTourn r)
                (fun u => (g7IterWNat r u : ℝ)) x then g7IterWNat r x else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hj6_iff x]
            split_ifs <;> ring
          conv_rhs at hcongr => rw [← Finset.sum_filter, hwin_r]
          exact hcongr
        rw [hj0, hj1, hj2, hj3, hj4, hj5, hj6]
        ring
      exact ⟨hT_succ, hw_pos_odd', hsum_succ, hbal_succ, hwin_succ⟩

open Classical in
/-- **Theorem 4B(1) (`g7_iterated_sparse_winner_fraction`):**
For every `r : ℕ`, iterating `G_7` inside its `3`-vertex winning set `{4, 5, 6}` produces:
1. a balanced weighted tournament `(T, w)` with all-odd positive integer weights summing to `35 ^ r`
   whose `T1_only` winners have exact weight `23 ^ r` (fraction `(23 / 35) ^ r`); and
2. an unweighted regular tournament `T_reg` on `35 ^ r` vertices (`k = (35 ^ r - 1) / 2`) with
   exact `T1_only` winner count `23 ^ r` (fraction `(23 / 35) ^ r`). -/
theorem g7_iterated_sparse_winner_fraction (r : ℕ) :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
        (T : ReflRel V) (w : V → ℕ),
      IsTournament T ∧
      IsBalancedWeighted T (fun v => (w v : ℝ)) ∧
      (∀ v : V, Odd (w v) ∧ 0 < w v) ∧
      (∑ v : V, w v = 35 ^ r) ∧
      ((∑ v ∈ Finset.univ.filter (fun v => WinsT1Only T (fun u => (w u : ℝ)) v), (w v : ℝ)) /
        (∑ v : V, (w v : ℝ)) = ((23 : ℝ) / 35) ^ r)) ∧
    (∃ (Vreg : Type) (_ : Fintype Vreg) (_ : DecidableEq Vreg) (_ : Nonempty Vreg)
        (Treg : ReflRel Vreg) (k : ℕ),
      IsRegularTournament Treg k ∧
      Fintype.card Vreg = 35 ^ r ∧
      ((Finset.univ.filter (fun v => WinsT1Only Treg (fun _ => (1 : ℝ)) v)).card : ℝ) /
        (Fintype.card Vreg : ℝ) = ((23 : ℝ) / 35) ^ r) := by
  obtain ⟨hT, hw_pos_odd, hsum, hbal, hwin⟩ := g7Iter_props r
  refine ⟨⟨G7IterV r, inferInstance, inferInstance, inferInstance, g7IterTourn r,
    g7IterWNat r, hT, hbal, fun v => ⟨(hw_pos_odd v).2, (hw_pos_odd v).1⟩, hsum, ?_⟩, ?_⟩
  · have hwinR : ∑ v ∈ Finset.univ.filter (fun v : G7IterV r =>
        WinsT1Only (g7IterTourn r) (fun u => (g7IterWNat r u : ℝ)) v), (g7IterWNat r v : ℝ) =
        (23 : ℝ) ^ r := by exact_mod_cast hwin
    have hsumR : ∑ v : G7IterV r, (g7IterWNat r v : ℝ) = (35 : ℝ) ^ r := by exact_mod_cast hsum
    rw [hwinR, hsumR, div_pow]
  · let rad : G7IterV r → ℕ := fun v => (g7IterWNat r v) / 2
    have hm_eq : ∀ v : G7IterV r, 2 * rad v + 1 = g7IterWNat r v := fun v => by
      rcases (hw_pos_odd v).2 with ⟨t, ht⟩
      dsimp only [rad]
      omega
    have hbal_rad : ∀ j : G7IterV r,
        ∑ j' ∈ strictOut (g7IterTourn r).rel j, ((2 * rad j' + 1 : ℕ) : ℝ) =
          ∑ j'' ∈ strictIn (g7IterTourn r).rel j, ((2 * rad j'' + 1 : ℕ) : ℝ) := by
      intro j
      simp_rw [hm_eq]
      exact hbal.2 j
    let M : G7IterV r → Type := fun v => Fin (2 * rad v + 1)
    let TM : ∀ v, ReflRel (M v) := fun v => circulantTourn (rad v)
    let K : ℕ := (∑ v : G7IterV r, (2 * rad v + 1) - 1) / 2
    let Treg := lexTournament (g7IterTourn r) TM
    have hReg : IsRegularTournament Treg K := lexProduct_circulant_isRegular hT rad hbal_rad
    obtain ⟨v₀⟩ := (inferInstance : Nonempty (G7IterV r))
    have hne_reg : Nonempty (Σ v : G7IterV r, M v) := ⟨⟨v₀, ⟨0, by omega⟩⟩⟩
    have hcard : Fintype.card (Σ v : G7IterV r, M v) = 35 ^ r := by
      rw [Fintype.card_sigma]
      simp only [M, Fintype.card_fin]
      simp_rw [hm_eq]
      exact hsum
    have hwins_eq : ∀ v : G7IterV r, ∀ x : M v,
        WinsT1Only Treg (fun _ => (1 : ℝ)) ⟨v, x⟩ ↔
          WinsT1Only (g7IterTourn r) (fun u => (g7IterWNat r u : ℝ)) v := by
      intro v x
      have hdecomp := lexProduct_Hv_decomposition hT
        (fun q => (circulantTourn_isRegular (rad q)).1) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        v x
      have hW_eq : (fun q : G7IterV r => ∑ _y : M q, (1 : ℝ)) =
          fun q => (g7IterWNat r q : ℝ) := by
        ext q
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, M]
        exact_mod_cast hm_eq q
      rw [hdecomp.2.2.2.2, hW_eq]
      exact ⟨fun h => h.2, fun h => ⟨circulantTourn_all_winsT1Only (rad v) x, h⟩⟩
    have hwin_card :
        (Finset.univ.filter (fun u : Σ v : G7IterV r, M v =>
          WinsT1Only Treg (fun _ => (1 : ℝ)) u)).card = 23 ^ r := by
      let P : G7IterV r → Prop := fun v =>
        WinsT1Only (g7IterTourn r) (fun u => (g7IterWNat r u : ℝ)) v
      have hsum_card :
          (Finset.univ.filter (fun u : Σ v : G7IterV r, M v =>
            WinsT1Only Treg (fun _ => (1 : ℝ)) u)).card =
          ∑ u : Σ v : G7IterV r, M v,
            if WinsT1Only Treg (fun _ => (1 : ℝ)) u then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hsum_card, Fintype.sum_sigma]
      have hinner : ∀ v : G7IterV r,
          (∑ x : M v, if WinsT1Only Treg (fun _ => (1 : ℝ)) ⟨v, x⟩ then 1 else 0) =
            if P v then g7IterWNat r v else 0 := by
        intro v
        have heq : (∑ x : M v, if WinsT1Only Treg (fun _ => (1 : ℝ)) ⟨v, x⟩ then 1 else 0) =
            ∑ _x : M v, if P v then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hwins_eq v x]
        rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        split_ifs <;> simp [hm_eq v]
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      exact hwin
    refine ⟨Σ v : G7IterV r, M v, inferInstance, inferInstance, hne_reg, Treg, K, hReg, hcard, ?_⟩
    rw [hwin_card, hcard]
    push_cast
    rw [div_pow]

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.g7_iterated_sparse_winner_fraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms g7_iterated_sparse_winner_fraction

end Theorem4EquivAndG7

/-! ## Section 5: `G_3(T)` Reduction, Directed Girth `≥ 5`, and Complete-Block Super-Expansion -/

section Theorem5G3AndSuperExpansion

open Classical in
/-- Directed arcs `(u, v)` of a tournament `T` (`u ≠ v` and `T.rel u v`). -/
noncomputable def tourArcs {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) : Finset (V × V) :=
  (Finset.univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2 ∧ T.rel e.1 e.2)

/-- Adjacency in the weighted complement-pair conflict graph `G_3(T)`:
two arcs `e₁, e₂` are adjacent iff they form a 2-path whose endpoints are
reversed (`e₁.2 = e₂.1 ∧ T.rel e₂.2 e₁.1 ∧ e₁.1 ≠ e₂.2`, or symmetrically). -/
def g3Adj {V : Type*} (T : ReflRel V) (e₁ e₂ : V × V) : Prop :=
  (e₁.2 = e₂.1 ∧ T.rel e₂.2 e₁.1 ∧ e₁.1 ≠ e₂.2) ∨
    (e₂.2 = e₁.1 ∧ T.rel e₁.2 e₂.1 ∧ e₂.1 ≠ e₁.2)

open Classical in
/-- Left-end `G_3` neighborhood `N_1(I)`: arcs `(k, u)` of `T` for which
there exists `(u, b) ∈ I` with `b →_T k` (`b ≠ k`). -/
noncomputable def nbhd1Arcs {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (I : Finset (V × V)) : Finset (V × V) :=
  (tourArcs T).filter (fun e => ∃ e₀ ∈ I, e₀.1 = e.2 ∧ T.rel e₀.2 e.1 ∧ e₀.2 ≠ e.1)

open Classical in
/-- Right-end `G_3` neighborhood `N_2(I)`: arcs `(v, b)` of `T` for which
there exists `(a, v) ∈ I` with `b →_T a` (`a ≠ b`). -/
noncomputable def nbhd2Arcs {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (I : Finset (V × V)) : Finset (V × V) :=
  (tourArcs T).filter (fun e => ∃ e₀ ∈ I, e₀.2 = e.1 ∧ T.rel e.2 e₀.1 ∧ e₀.1 ≠ e.2)

open Classical in
/-- Full `G_3(T)` neighborhood `N_{G_3}(I)` of an arc set `I` inside `tourArcs T`. -/
noncomputable def nbhdG3 {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (I : Finset (V × V)) : Finset (V × V) :=
  (tourArcs T).filter (fun e => ∃ e₀ ∈ I, g3Adj T e₀ e)

/-- Independence in `G_3(T)`: `I ⊆ tourArcs T` and no two arcs in `I` are `G_3(T)`-adjacent. -/
def IsG3Indep {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (I : Finset (V × V)) : Prop :=
  I ⊆ tourArcs T ∧ ∀ e₁ ∈ I, ∀ e₂ ∈ I, ¬ g3Adj T e₁ e₂

/-- Weighted arc measure `μ_w(S) = ∑_{(u, v) ∈ S} w(u) * w(v)`. -/
def arcWeightSum {V : Type*} (w : V → ℝ) (S : Finset (V × V)) : ℝ :=
  ∑ e ∈ S, w e.1 * w e.2

private lemma g3Adj_symm {V : Type*} {T : ReflRel V} {e₁ e₂ : V × V} :
    g3Adj T e₁ e₂ → g3Adj T e₂ e₁ := by
  rintro (h | h)
  · exact Or.inr h
  · exact Or.inl h

private lemma mem_tourArcs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {e : V × V} :
    e ∈ tourArcs T ↔ e.1 ≠ e.2 ∧ T.rel e.1 e.2 := by
  classical
  simp [tourArcs]

private lemma mem_nbhd1Arcs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {I : Finset (V × V)} {e : V × V} :
    e ∈ nbhd1Arcs T I ↔
      e ∈ tourArcs T ∧ ∃ e₀ ∈ I, e₀.1 = e.2 ∧ T.rel e₀.2 e.1 ∧ e₀.2 ≠ e.1 := by
  classical
  simp [nbhd1Arcs]

private lemma mem_nbhd2Arcs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {I : Finset (V × V)} {e : V × V} :
    e ∈ nbhd2Arcs T I ↔
      e ∈ tourArcs T ∧ ∃ e₀ ∈ I, e₀.2 = e.1 ∧ T.rel e.2 e₀.1 ∧ e₀.1 ≠ e.2 := by
  classical
  simp [nbhd2Arcs]

private lemma mem_nbhdG3_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} {I : Finset (V × V)} {e : V × V} :
    e ∈ nbhdG3 T I ↔ e ∈ tourArcs T ∧ ∃ e₀ ∈ I, g3Adj T e₀ e := by
  classical
  simp [nbhdG3]

private lemma nbhdG3_eq_union {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (I : Finset (V × V)) :
    nbhdG3 T I = nbhd1Arcs T I ∪ nbhd2Arcs T I := by
  ext e
  simp only [Finset.mem_union, mem_nbhdG3_iff, mem_nbhd1Arcs_iff, mem_nbhd2Arcs_iff]
  constructor
  · rintro ⟨he, e₀, he₀, (h | h)⟩
    · exact Or.inr ⟨he, e₀, he₀, h⟩
    · exact Or.inl ⟨he, e₀, he₀, h.1.symm, h.2.1, h.2.2.symm⟩
  · rintro (⟨he, e₀, he₀, h⟩ | ⟨he, e₀, he₀, h⟩)
    · exact ⟨he, e₀, he₀, Or.inr ⟨h.1.symm, h.2.1, h.2.2.symm⟩⟩
    · exact ⟨he, e₀, he₀, Or.inl h⟩

private lemma nbhdG3_mono {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) {I J : Finset (V × V)} (hIJ : I ⊆ J) :
    nbhdG3 T I ⊆ nbhdG3 T J := by
  intro e he
  rw [mem_nbhdG3_iff] at he ⊢
  rcases he with ⟨he, e₀, he₀, hadj⟩
  exact ⟨he, e₀, hIJ he₀, hadj⟩

private lemma mem_nonArcs_iff_swap_mem_tourArcs {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) (p : V × V) :
    p ∈ nonArcs T.rel ↔ p.swap ∈ tourArcs T := by
  classical
  simp only [nonArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    mem_tourArcs_iff, Prod.fst_swap, Prod.snd_swap]
  constructor
  · intro hnot
    have hne : p.2 ≠ p.1 := by
      intro heq
      apply hnot
      rw [← heq]
      exact T.refl p.2
    exact ⟨hne, (hT p.2 p.1 hne).2 hnot⟩
  · rintro ⟨hne, hrel⟩
    exact (hT p.2 p.1 hne).1 hrel

private lemma mem_univGamma_iff_g3Adj {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {ik e : V × V}
    (hik : ik ∈ nonArcs T.rel) (he : e ∈ tourArcs T) :
    e ∈ univGamma T.rel ik.1 ik.2 ↔ g3Adj T ik.swap e := by
  classical
  have hik' : ¬ T.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
  have he' : e.1 ≠ e.2 ∧ T.rel e.1 e.2 := mem_tourArcs_iff.mp he
  have hnot_ba : ¬ T.rel e.2 e.1 := (hT e.1 e.2 he'.1).1 he'.2
  simp only [univGamma, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    g3Adj, Prod.fst_swap, Prod.snd_swap]
  constructor
  · rintro ⟨_, _, (⟨hia, hbk⟩ | ⟨hai, hbk⟩)⟩
    · have hne : e.1 ≠ ik.1 := by
        intro heq
        apply hnot_ba
        rw [hbk, heq]
        have hki_ne : ik.2 ≠ ik.1 := by
          intro h12
          apply hik'
          rw [h12]
          exact T.refl ik.1
        exact (hT ik.2 ik.1 hki_ne).2 hik'
      exact Or.inr ⟨hbk, hia, hne⟩
    · have hne : ik.2 ≠ e.2 := by
        intro heq
        apply hnot_ba
        rw [← heq, hai]
        have hki_ne : ik.2 ≠ ik.1 := by
          intro h12
          apply hik'
          rw [h12]
          exact T.refl ik.1
        exact (hT ik.2 ik.1 hki_ne).2 hik'
      exact Or.inl ⟨hai.symm, hbk, hne⟩
  · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
    · exact ⟨he'.1, hnot_ba, Or.inr ⟨h1.symm, h2⟩⟩
    · exact ⟨he'.1, hnot_ba, Or.inl ⟨h2, h1⟩⟩

private lemma arcWeightSum_nonneg {V : Type*} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (S : Finset (V × V)) : 0 ≤ arcWeightSum w S :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw e.1) (hw e.2)

private lemma arcWeightSum_mono {V : Type*} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {S₁ S₂ : Finset (V × V)} (hsub : S₁ ⊆ S₂) :
    arcWeightSum w S₁ ≤ arcWeightSum w S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => mul_nonneg (hw e.1) (hw e.2)

private lemma arcWeightSum_swap {V : Type*} [DecidableEq V] (w : V → ℝ) (S : Finset (V × V)) :
    arcWeightSum w (S.image Prod.swap) = arcWeightSum w S := by
  have hinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, Prod.swap a₁ = Prod.swap a₂ → a₁ = a₂ :=
    fun _ _ _ _ h => Prod.swap_inj.mp h
  rw [arcWeightSum, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [mul_comm]

private lemma g3Indep_girth_ge_five {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {I : Finset (V × V)} (hI : IsG3Indep T I) :
    (∀ u v b : V, (u, v) ∈ I → (v, b) ∈ I → u ≠ b ∧ T.rel u b) ∧
    (∀ a : V, (a, a) ∉ I) ∧
    (∀ a b : V, ¬ ((a, b) ∈ I ∧ (b, a) ∈ I)) ∧
    (∀ a b c : V, ¬ ((a, b) ∈ I ∧ (b, c) ∈ I ∧ (c, a) ∈ I)) ∧
    (∀ a b c d : V, ¬ ((a, b) ∈ I ∧ (b, c) ∈ I ∧ (c, d) ∈ I ∧ (d, a) ∈ I)) := by
  have h2step : ∀ u v b : V, (u, v) ∈ I → (v, b) ∈ I → u ≠ b ∧ T.rel u b := by
    intro u v b huv hvb
    have huv' := mem_tourArcs_iff.mp (hI.1 huv)
    have hvb' := mem_tourArcs_iff.mp (hI.1 hvb)
    have hne : u ≠ b := by
      intro heq
      subst heq
      exact (hT u v huv'.1).1 huv'.2 hvb'.2
    have hno : ¬ g3Adj T (u, v) (v, b) := hI.2 (u, v) huv (v, b) hvb
    have hnot_bu : ¬ T.rel b u := fun hbu => hno (Or.inl ⟨rfl, hbu, hne⟩)
    exact ⟨hne, (hT u b hne).2 hnot_bu⟩
  refine ⟨h2step, ?_, ?_, ?_, ?_⟩
  · intro a haa
    exact (mem_tourArcs_iff.mp (hI.1 haa)).1 rfl
  · rintro a b ⟨hab, hba⟩
    exact (h2step a b a hab hba).1 rfl
  · rintro a b c ⟨hab, hbc, hca⟩
    have hac := h2step a b c hab hbc
    have hca' := mem_tourArcs_iff.mp (hI.1 hca)
    exact (hT a c hac.1).1 hac.2 hca'.2
  · rintro a b c d ⟨hab, hbc, hcd, hda⟩
    have hac := h2step a b c hab hbc
    have hca := h2step c d a hcd hda
    exact (hT a c hac.1).1 hac.2 hca.2

private lemma hallFlowCert_implies_G3_indep_expansion {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    [Nonempty V] (cert : HallFlowCert T w (fun v => w v / ∑ u : V, w u)) :
    ∀ I : Finset (V × V), IsG3Indep T I → arcWeightSum w I ≤ arcWeightSum w (nbhdG3 T I) := by
  set W : ℝ := ∑ u : V, w u
  have hW_pos : 0 < W := Finset.sum_pos (fun u _ => hBal.1 u) Finset.univ_nonempty
  intro I hI
  have hdem : ∀ e ∈ I, (w e.1 * w e.2) / W ≤
      ∑ s ∈ nbhdG3 T I, (if e ∈ univGamma T.rel s.2 s.1 then cert.f s.swap e else 0) := by
    intro e heI
    have heT : e ∈ tourArcs T := hI.1 heI
    have he_prop := mem_tourArcs_iff.mp heT
    have hnot_ba : ¬ T.rel e.2 e.1 := (hT e.1 e.2 he_prop.1).1 he_prop.2
    have hdg := cert.demand_ge e.1 e.2 he_prop.1 hnot_ba
    have hlhs : (w e.1 * w e.2) / W = (w e.1 / W) * w e.2 := by ring
    rw [hlhs]
    refine hdg.trans ?_
    let S₀ := (nonArcs T.rel).filter (fun ik => (e.1, e.2) ∈ univGamma T.rel ik.1 ik.2)
    have hS₀_map : ∀ ik ∈ S₀, ik.swap ∈ nbhdG3 T I := by
      intro ik hik
      have hik_mem : ik ∈ nonArcs T.rel := (Finset.mem_filter.mp hik).1
      have he_gamma : e ∈ univGamma T.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
      have hswap_T : ik.swap ∈ tourArcs T := (mem_nonArcs_iff_swap_mem_tourArcs hT ik).1 hik_mem
      have hadj : g3Adj T ik.swap e := (mem_univGamma_iff_g3Adj hT hik_mem heT).1 he_gamma
      exact mem_nbhdG3_iff.mpr ⟨hswap_T, e, heI, g3Adj_symm hadj⟩
    calc ∑ ik ∈ S₀, cert.f ik (e.1, e.2)
        = ∑ ik ∈ S₀, (if e ∈ univGamma T.rel ik.1 ik.2 then cert.f ik e else 0) := by
            refine Finset.sum_congr rfl fun ik hik => ?_
            have hmem : e ∈ univGamma T.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
            simp [hmem]
      _ = ∑ s ∈ S₀.image Prod.swap,
            (if e ∈ univGamma T.rel s.2 s.1 then cert.f s.swap e else 0) := by
            have hinj : ∀ a₁ ∈ S₀, ∀ a₂ ∈ S₀, Prod.swap a₁ = Prod.swap a₂ → a₁ = a₂ :=
              fun _ _ _ _ h => Prod.swap_inj.mp h
            rw [Finset.sum_image hinj]
            rfl
      _ ≤ ∑ s ∈ nbhdG3 T I,
            (if e ∈ univGamma T.rel s.2 s.1 then cert.f s.swap e else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro s hs
              rcases Finset.mem_image.mp hs with ⟨ik, hik, rfl⟩
              exact hS₀_map ik hik
            · intro s _ _
              split_ifs
              · exact cert.f_nonneg s.swap e
              · exact le_refl 0
  have htot : (arcWeightSum w I) / W ≤ (arcWeightSum w (nbhdG3 T I)) / W := by
    calc (arcWeightSum w I) / W
        = ∑ e ∈ I, (w e.1 * w e.2) / W := by
            simp only [arcWeightSum, div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ e ∈ I, ∑ s ∈ nbhdG3 T I,
            (if e ∈ univGamma T.rel s.2 s.1 then cert.f s.swap e else 0) :=
            Finset.sum_le_sum hdem
      _ = ∑ s ∈ nbhdG3 T I, ∑ e ∈ I,
            (if e ∈ univGamma T.rel s.2 s.1 then cert.f s.swap e else 0) := Finset.sum_comm
      _ ≤ ∑ s ∈ nbhdG3 T I, ∑ e ∈ univGamma T.rel s.2 s.1, cert.f s.swap e := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (fun e he => (Finset.mem_filter.mp he).2) fun e _ _ => cert.f_nonneg s.swap e
      _ ≤ ∑ s ∈ nbhdG3 T I, (w s.2 / W) * w s.1 := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hsT : s ∈ tourArcs T := (mem_nbhdG3_iff.mp hs).1
            have hs_prop := mem_tourArcs_iff.mp hsT
            have hnot_s : ¬ T.rel s.2 s.1 := (hT s.1 s.2 hs_prop.1).1 hs_prop.2
            exact cert.supply_le s.2 s.1 hnot_s
      _ = (arcWeightSum w (nbhdG3 T I)) / W := by
            simp only [arcWeightSum, div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => by ring
  exact (div_le_div_iff_of_pos_right hW_pos).mp htot

private def g3HallE {V : Type*} [Fintype V] [DecidableEq V] (T : ReflRel V)
    (s d : V × V) : Prop :=
  s ∈ nonArcs T.rel ∧ d ∈ univGamma T.rel s.1 s.2

open Classical in
private noncomputable def g3HallSup {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w : V → ℝ) (W : ℝ) (s : V × V) : ℝ :=
  if s ∈ nonArcs T.rel then (w s.1 / W) * w s.2 else 0

open Classical in
private noncomputable def g3HallDem {V : Type*} [Fintype V] [DecidableEq V]
    (T : ReflRel V) (w : V → ℝ) (W : ℝ) (d : V × V) : ℝ :=
  if d ∈ tourArcs T then (w d.1 / W) * w d.2 else 0

open Classical in
private lemma g3Hall_cond {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    [Nonempty V]
    (hExp : ∀ I : Finset (V × V), IsG3Indep T I →
      arcWeightSum w I ≤ arcWeightSum w (nbhdG3 T I))
    (B : Finset (V × V)) :
    (∑ d ∈ B, g3HallDem T w (∑ u : V, w u) d) ≤
      ∑ s ∈ (Finset.univ : Finset (V × V)).filter
        (fun s => ∃ d ∈ B, g3HallE T s d), g3HallSup T w (∑ u : V, w u) s := by
  set W : ℝ := ∑ u : V, w u
  have hW_pos : 0 < W := Finset.sum_pos (fun u _ => hBal.1 u) Finset.univ_nonempty
  have hw_nn : ∀ v : V, 0 ≤ w v := fun v => le_of_lt (hBal.1 v)
  let F : Finset (V × V) := B ∩ tourArcs T
  let Fgood : Finset (V × V) := F.filter (fun e => e ∈ nbhdG3 T F)
  let Fbad : Finset (V × V) := F \ Fgood
  have hF_sub_T : F ⊆ tourArcs T := Finset.inter_subset_right
  have hFbad_indep : IsG3Indep T Fbad := by
    refine ⟨Finset.Subset.trans Finset.sdiff_subset hF_sub_T, fun e₁ he₁ e₂ he₂ hadj => ?_⟩
    have he₁F : e₁ ∈ F := Finset.sdiff_subset he₁
    have he₂F : e₂ ∈ F := Finset.sdiff_subset he₂
    have he₂_not_good : e₂ ∉ Fgood := (Finset.mem_sdiff.mp he₂).2
    apply he₂_not_good
    exact Finset.mem_filter.mpr ⟨he₂F, mem_nbhdG3_iff.mpr ⟨hF_sub_T he₂F, e₁, he₁F, hadj⟩⟩
  have hdisj_good_bad : Disjoint Fgood (nbhdG3 T Fbad) := by
    rw [Finset.disjoint_left]
    intro e he_good he_nbhd
    have heF : e ∈ F := (Finset.mem_filter.mp he_good).1
    rcases mem_nbhdG3_iff.mp he_nbhd with ⟨_, e₀, he₀_bad, hadj⟩
    have he₀F : e₀ ∈ F := Finset.sdiff_subset he₀_bad
    have he₀_not_good : e₀ ∉ Fgood := (Finset.mem_sdiff.mp he₀_bad).2
    apply he₀_not_good
    exact Finset.mem_filter.mpr
      ⟨he₀F, mem_nbhdG3_iff.mpr ⟨hF_sub_T he₀F, e, heF, g3Adj_symm hadj⟩⟩
  have hunion_sub : Fgood ∪ nbhdG3 T Fbad ⊆ nbhdG3 T F := by
    refine Finset.union_subset ?_ (nbhdG3_mono T Finset.sdiff_subset)
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hF_exp : arcWeightSum w F ≤ arcWeightSum w (nbhdG3 T F) := by
    calc arcWeightSum w F
        = arcWeightSum w (Fgood ∪ Fbad) := by
            rw [Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      _ = arcWeightSum w Fgood + arcWeightSum w Fbad :=
            Finset.sum_union disjoint_sdiff_self_right
      _ ≤ arcWeightSum w Fgood + arcWeightSum w (nbhdG3 T Fbad) :=
            add_le_add (le_refl _) (hExp Fbad hFbad_indep)
      _ = arcWeightSum w (Fgood ∪ nbhdG3 T Fbad) :=
            (Finset.sum_union hdisj_good_bad).symm
      _ ≤ arcWeightSum w (nbhdG3 T F) := arcWeightSum_mono hw_nn hunion_sub
  let S₀ := (Finset.univ : Finset (V × V)).filter (fun s => ∃ d ∈ B, g3HallE T s d)
  have hnbhd_sub_swap : nbhdG3 T F ⊆ S₀.image Prod.swap := by
    intro s hs
    rcases mem_nbhdG3_iff.mp hs with ⟨hsT, d, hdF, hadj⟩
    have hdB : d ∈ B := Finset.inter_subset_left hdF
    have hdT : d ∈ tourArcs T := hF_sub_T hdF
    have hs_nonArc : s.swap ∈ nonArcs T.rel := by
      rw [mem_nonArcs_iff_swap_mem_tourArcs hT, Prod.swap_swap]
      exact hsT
    have hd_gamma : d ∈ univGamma T.rel s.swap.1 s.swap.2 := by
      rw [mem_univGamma_iff_g3Adj hT hs_nonArc hdT, Prod.swap_swap]
      exact g3Adj_symm hadj
    refine Finset.mem_image.mpr ⟨s.swap, ?_, Prod.swap_swap s⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hdB, hs_nonArc, hd_gamma⟩
  have hdem_eq : (∑ d ∈ B, g3HallDem T w W d) = (arcWeightSum w F) / W := by
    have hfilt : B.filter (fun d => d ∈ tourArcs T) = F := by
      ext d; simp [F]
    calc ∑ d ∈ B, g3HallDem T w W d
        = ∑ d ∈ F, (w d.1 / W) * w d.2 := by
            simp only [g3HallDem]
            rw [← Finset.sum_filter]
            convert rfl using 2
            exact hfilt
      _ = (arcWeightSum w F) / W := by
            simp only [arcWeightSum, div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => by ring
  have hsup_eq : (∑ s ∈ S₀, g3HallSup T w W s) =
      (arcWeightSum w (S₀.image Prod.swap)) / W := by
    have hinj : ∀ a₁ ∈ S₀, ∀ a₂ ∈ S₀, Prod.swap a₁ = Prod.swap a₂ → a₁ = a₂ :=
      fun _ _ _ _ h => Prod.swap_inj.mp h
    simp only [arcWeightSum, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_nonArc : s ∈ nonArcs T.rel := by
      rcases (Finset.mem_filter.mp hs).2 with ⟨_, _, hs_na, _⟩
      exact hs_na
    simp only [g3HallSup, hs_nonArc, ↓reduceIte, Prod.fst_swap, Prod.snd_swap]
    ring
  rw [hdem_eq, hsup_eq]
  exact (div_le_div_iff_of_pos_right hW_pos).mpr
    (hF_exp.trans (arcWeightSum_mono hw_nn hnbhd_sub_swap))

private lemma G3_indep_expansion_implies_hallFlowCert {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    [Nonempty V]
    (hExp : ∀ I : Finset (V × V), IsG3Indep T I →
      arcWeightSum w I ≤ arcWeightSum w (nbhdG3 T I)) :
    Nonempty (HallFlowCert T w (fun v => w v / ∑ u : V, w u)) := by
  set W : ℝ := ∑ u : V, w u
  have hW_pos : 0 < W := Finset.sum_pos (fun u _ => hBal.1 u) Finset.univ_nonempty
  have hw_nn : ∀ v : V, 0 ≤ w v := fun v => le_of_lt (hBal.1 v)
  have hp_nn : ∀ v : V, 0 ≤ w v / W := fun v => div_nonneg (hw_nn v) (le_of_lt hW_pos)
  have hsup_nn : ∀ s, 0 ≤ g3HallSup T w W s := fun s => by
    dsimp [g3HallSup]
    split_ifs
    · exact mul_nonneg (hp_nn s.1) (hw_nn s.2)
    · exact le_refl 0
  have hdem_nn : ∀ d, 0 ≤ g3HallDem T w W d := fun d => by
    dsimp [g3HallDem]
    split_ifs
    · exact mul_nonneg (hp_nn d.1) (hw_nn d.2)
    · exact le_refl 0
  rcases weighted_bipartite_gale_hall (g3HallE T) (g3HallSup T w W) (g3HallDem T w W)
      hsup_nn hdem_nn (fun B => g3Hall_cond hT hBal hExp B) with
    ⟨g, hg_nn, hg_supp, hg_sup, hg_dem⟩
  refine ⟨⟨g, hg_nn, ?_, ?_⟩⟩
  · intro i k hnot_ik
    have hik_nonArc : (i, k) ∈ nonArcs T.rel := by
      classical
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hnot_ik⟩
    calc ∑ e ∈ univGamma T.rel i k, g (i, k) e
        ≤ ∑ e : V × V, g (i, k) e := Finset.sum_le_univ_sum_of_nonneg (hg_nn (i, k))
      _ ≤ g3HallSup T w W (i, k) := hg_sup (i, k)
      _ = (w i / W) * w k := by simp [g3HallSup, hik_nonArc]
  · intro a b hab hnot_ba
    have habT : (a, b) ∈ tourArcs T := mem_tourArcs_iff.mpr ⟨hab, (hT a b hab).2 hnot_ba⟩
    let S₁ := (nonArcs T.rel).filter (fun ik => (a, b) ∈ univGamma T.rel ik.1 ik.2)
    have hzero : ∀ ik : V × V, ik ∉ S₁ → g ik (a, b) = 0 := by
      intro ik hik
      by_contra hnz
      exact hik (Finset.mem_filter.mpr (hg_supp ik (a, b) hnz))
    have hsum_eq : ∑ ik : V × V, g ik (a, b) = ∑ ik ∈ S₁, g ik (a, b) :=
      (Finset.sum_subset (Finset.subset_univ S₁) fun ik _ hik => hzero ik hik).symm
    calc (w a / W) * w b
        = g3HallDem T w W (a, b) := by simp [g3HallDem, habT]
      _ ≤ ∑ ik : V × V, g ik (a, b) := hg_dem (a, b)
      _ = ∑ ik ∈ S₁, g ik (a, b) := hsum_eq

/-- **Theorem 5A (Exact `G_3(T)` reduction of `HallFlowCert` and directed girth `≥ 5`).**
In any balanced weighted tournament `(T, w)` with total weight `W = ∑ v, w v`:
1. A uniform `HallFlowCert T w (fun v => w v / W)` exists iff every `G_3(T)`-independent arc
   set `I ⊆ tourArcs T` expands in `G_3(T)`: `μ(I) ≤ μ(N_{G_3}(I))`.
2. Every `G_3(T)`-independent set `I` satisfies `Z_v →_T X_v` completely at every `v` and has
   directed girth `≥ 5` (no directed 1-, 2-, 3-, or 4-cycles in `I`). -/
theorem balanced_uniform_hallFlow_iff_G3_indep_expansion
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w) :
    (Nonempty (HallFlowCert T w (fun v => w v / ∑ u : V, w u)) ↔
      ∀ I : Finset (V × V), IsG3Indep T I →
        arcWeightSum w I ≤ arcWeightSum w (nbhdG3 T I)) ∧
    (∀ I : Finset (V × V), IsG3Indep T I →
      (∀ u v b : V, (u, v) ∈ I → (v, b) ∈ I → u ≠ b ∧ T.rel u b) ∧
      (∀ a : V, (a, a) ∉ I) ∧
      (∀ a b : V, ¬ ((a, b) ∈ I ∧ (b, a) ∈ I)) ∧
      (∀ a b c : V, ¬ ((a, b) ∈ I ∧ (b, c) ∈ I ∧ (c, a) ∈ I)) ∧
      (∀ a b c d : V, ¬ ((a, b) ∈ I ∧ (b, c) ∈ I ∧ (c, d) ∈ I ∧ (d, a) ∈ I))) := by
  refine ⟨?_, fun I hI => g3Indep_girth_ge_five hT hI⟩
  by_cases hV : Nonempty V
  · constructor
    · rintro ⟨cert⟩
      exact hallFlowCert_implies_G3_indep_expansion hT hBal cert
    · intro hExp
      exact G3_indep_expansion_implies_hallFlowCert hT hBal hExp
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    constructor
    · intro _ I _
      have hIempty : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ => hEmpty.false e.1
      have hNempty : nbhdG3 T ∅ = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e _ => hEmpty.false e.1
      rw [hIempty, hNempty]
    · intro _
      refine ⟨⟨fun _ _ => 0, fun _ _ => le_refl 0, ?_, ?_⟩⟩
      · intro i; exact hEmpty.elim i
      · intro a; exact hEmpty.elim a

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.balanced_uniform_hallFlow_iff_G3_indep_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_uniform_hallFlow_iff_G3_indep_expansion

open Classical in
private lemma nbhd1_pointwise_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    {u : V} (X : Finset V) (hXne : X.Nonempty) (hXsub : X ⊆ strictOut T.rel u) :
    w u + ∑ b ∈ X, w b ≤
      2 * ∑ k ∈ (strictIn T.rel u).filter (fun k => ∃ b ∈ X, T.rel b k), w k := by
  have hw_nn : ∀ v : V, 0 ≤ w v := fun v => le_of_lt (hBal.1 v)
  have hXpos : 0 < ∑ b ∈ X, w b := Finset.sum_pos (fun b _ => hBal.1 b) hXne
  let Y : Finset V := (strictIn T.rel u).filter (fun k => ∃ b ∈ X, T.rel b k)
  let C : Finset V := strictOut T.rel u \ X
  let Z : Finset V := strictIn T.rel u \ Y
  have hpart := tournament_three_way_partition hT u
  have hCY_disj : Disjoint C Y :=
    Disjoint.mono Finset.sdiff_subset (Finset.filter_subset _ _) hpart.2.2.1
  have hCY_Z_disj : Disjoint (C ∪ Y) Z :=
    Finset.disjoint_union_left.mpr
      ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hpart.2.2.1,
       disjoint_sdiff_self_right⟩
  have hCYZ_disj1 : Disjoint ({u} : Finset V) (C ∪ Y ∪ Z) :=
    Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono_right Finset.sdiff_subset hpart.1,
         Disjoint.mono_right (Finset.filter_subset _ _) hpart.2.1⟩,
       Disjoint.mono_right Finset.sdiff_subset hpart.2.1⟩
  have huniv_sdiff : Finset.univ \ X = {u} ∪ (C ∪ Y ∪ Z) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hmem : x ∈ insert u (strictOut T.rel u ∪ strictIn T.rel u) := by
        rw [hpart.2.2.2]; exact Finset.mem_univ x
      rcases Finset.mem_insert.mp hmem with rfl | hx_oi
      · exact Or.inl rfl
      · rcases Finset.mem_union.mp hx_oi with hx_out | hx_in
        · exact Or.inr (Or.inl (Or.inl (Finset.mem_sdiff.mpr ⟨hx_out, hx⟩)))
        · by_cases hxY : x ∈ Y
          · exact Or.inr (Or.inl (Or.inr hxY))
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hx_in, hxY⟩))
    · rintro (rfl | ((hxC | hxY) | hxZ))
      · intro hx
        exact (Finset.mem_filter.mp (hXsub hx)).2.1 rfl
      · exact (Finset.mem_sdiff.mp hxC).2
      · intro hx
        exact Finset.disjoint_left.mp hpart.2.2.1 (hXsub hx) (Finset.filter_subset _ _ hxY)
      · intro hx
        exact Finset.disjoint_left.mp hpart.2.2.1 (hXsub hx) (Finset.sdiff_subset hxZ)
  have hcut_id := balanced_exact_cut_identity hT hBal X
  have hrhs_eq : ∑ x ∈ Finset.univ \ X, w x =
      w u + ∑ x ∈ C, w x + ∑ x ∈ Y, w x + ∑ x ∈ Z, w x := by
    rw [huniv_sdiff, Finset.sum_union hCYZ_disj1, Finset.sum_singleton,
      Finset.sum_union hCY_Z_disj, Finset.sum_union hCY_disj]
    ring
  have hlhs_le : ∑ b ∈ X, ∑ x ∈ Finset.univ \ X, (if T.rel b x then w b * w x else 0) ≤
      (∑ b ∈ X, w b) * (∑ x ∈ C, w x + ∑ x ∈ Y, w x) := by
    have hterm : ∀ b ∈ X, ∑ x ∈ Finset.univ \ X, (if T.rel b x then w b * w x else 0) ≤
        w b * (∑ x ∈ C, w x + ∑ x ∈ Y, w x) := by
      intro b hb
      have hbOut := Finset.mem_filter.mp (hXsub hb)
      have hnot_bu : ¬ T.rel b u := (hT u b hbOut.2.1.symm).1 hbOut.2.2
      have hsum_Z : ∑ x ∈ Z, (if T.rel b x then w b * w x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hxZ => ?_
        have hxIn : x ∈ strictIn T.rel u := Finset.sdiff_subset hxZ
        have hxNotY : x ∉ Y := (Finset.mem_sdiff.mp hxZ).2
        have hnot_bx : ¬ T.rel b x := fun hbx =>
          hxNotY (Finset.mem_filter.mpr ⟨hxIn, b, hb, hbx⟩)
        simp [hnot_bx]
      rw [huniv_sdiff, Finset.sum_union hCYZ_disj1, Finset.sum_singleton]
      simp only [hnot_bu, ↓reduceIte, zero_add]
      rw [Finset.sum_union hCY_Z_disj, hsum_Z, add_zero, Finset.sum_union hCY_disj,
        mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add ?_ ?_ <;>
        refine Finset.sum_le_sum fun x _ => ?_ <;>
        (split_ifs; exact le_refl _; exact mul_nonneg (hw_nn b) (hw_nn x))
    calc ∑ b ∈ X, ∑ x ∈ Finset.univ \ X, (if T.rel b x then w b * w x else 0)
        ≤ ∑ b ∈ X, w b * (∑ x ∈ C, w x + ∑ x ∈ Y, w x) := Finset.sum_le_sum hterm
      _ = (∑ b ∈ X, w b) * (∑ x ∈ C, w x + ∑ x ∈ Y, w x) := (Finset.sum_mul _ _ _).symm
  have hmul_le : (∑ b ∈ X, w b) * (w u + ∑ x ∈ C, w x + ∑ x ∈ Y, w x + ∑ x ∈ Z, w x) ≤
      (∑ b ∈ X, w b) * (2 * (∑ x ∈ C, w x + ∑ x ∈ Y, w x)) := by
    rw [← hrhs_eq, ← hcut_id]
    linarith
  have hstep1 : w u + ∑ x ∈ C, w x + ∑ x ∈ Y, w x + ∑ x ∈ Z, w x ≤
      2 * (∑ x ∈ C, w x + ∑ x ∈ Y, w x) :=
    (mul_le_mul_iff_right₀ hXpos).mp hmul_le
  have hdeg_bal := hBal.2 u
  have hout_split : ∑ x ∈ strictOut T.rel u, w x = ∑ b ∈ X, w b + ∑ x ∈ C, w x := by
    rw [← Finset.sum_sdiff hXsub, add_comm]
  have hYsub : Y ⊆ strictIn T.rel u := Finset.filter_subset _ _
  have hin_split : ∑ x ∈ strictIn T.rel u, w x = ∑ x ∈ Z, w x + ∑ x ∈ Y, w x := by
    rw [← Finset.sum_sdiff hYsub]
  rw [hout_split, hin_split] at hdeg_bal
  change w u + ∑ b ∈ X, w b ≤ 2 * ∑ k ∈ Y, w k
  linarith

private lemma nbhd1_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    {I : Finset (V × V)} (hI : I ⊆ tourArcs T) :
    arcWeightSum w I + ∑ u ∈ I.image Prod.fst, (w u) ^ 2 ≤
      2 * arcWeightSum w (nbhd1Arcs T I) := by
  classical
  have hw_nn : ∀ v : V, 0 ≤ w v := fun v => le_of_lt (hBal.1 v)
  let Vp : Finset V := I.image Prod.fst
  let X : V → Finset V := fun u => (I.filter (fun e => e.1 = u)).image Prod.snd
  let Y : V → Finset V := fun u =>
    (strictIn T.rel u).filter (fun k => ∃ b ∈ X u, T.rel b k)
  have hI_eq : arcWeightSum w I = ∑ u ∈ Vp, w u * ∑ b ∈ X u, w b := by
    rw [arcWeightSum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst)
      (fun e he => Finset.mem_image_of_mem _ he)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinj : ∀ e₁ ∈ I.filter (fun e => e.1 = u),
        ∀ e₂ ∈ I.filter (fun e => e.1 = u), e₁.2 = e₂.2 → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ h2
      have h11 : e₁.1 = u := (Finset.mem_filter.mp he₁).2
      have h21 : e₂.1 = u := (Finset.mem_filter.mp he₂).2
      exact Prod.ext (h11.trans h21.symm) h2
    rw [Finset.mul_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.mp he).2]
  have hN1_ge : ∑ u ∈ Vp, w u * ∑ k ∈ Y u, w k ≤ arcWeightSum w (nbhd1Arcs T I) := by
    let F : V → Finset (V × V) := fun u => (Y u).image (fun k => (k, u))
    have hsub : Vp.biUnion F ⊆ nbhd1Arcs T I := by
      intro e he
      rcases Finset.mem_biUnion.mp he with ⟨u, _, heFu⟩
      rcases Finset.mem_image.mp heFu with ⟨k, hkYu, rfl⟩
      have hkIn : k ∈ strictIn T.rel u := (Finset.mem_filter.mp hkYu).1
      rcases (Finset.mem_filter.mp hkYu).2 with ⟨b, hbXu, hbk⟩
      rcases Finset.mem_image.mp hbXu with ⟨e₀, he₀, rfl⟩
      have he₀I : e₀ ∈ I := (Finset.mem_filter.mp he₀).1
      have he₀1 : e₀.1 = u := (Finset.mem_filter.mp he₀).2
      have he₀T := mem_tourArcs_iff.mp (hI he₀I)
      have hk_prop := Finset.mem_filter.mp hkIn
      have hkT : (k, u) ∈ tourArcs T := mem_tourArcs_iff.mpr hk_prop.2
      have hbk_ne : e₀.2 ≠ k := by
        intro heq
        apply (hT k u hk_prop.2.1).1 hk_prop.2.2
        rw [← heq, ← he₀1]
        exact he₀T.2
      exact mem_nbhd1Arcs_iff.mpr ⟨hkT, e₀, he₀I, he₀1, hbk, hbk_ne⟩
    have hdisj : Set.PairwiseDisjoint (Vp : Set V) F := by
      intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_image.mp he₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨k₂, _, hk₂⟩
      exact hne (congrArg Prod.snd hk₂).symm
    calc ∑ u ∈ Vp, w u * ∑ k ∈ Y u, w k
        = ∑ u ∈ Vp, ∑ e ∈ F u, w e.1 * w e.2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hinj : ∀ k₁ ∈ Y u, ∀ k₂ ∈ Y u, (k₁, u) = (k₂, u) → k₁ = k₂ :=
              fun _ _ _ _ h => congrArg Prod.fst h
            rw [Finset.mul_sum, Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = arcWeightSum w (Vp.biUnion F) := (Finset.sum_biUnion hdisj).symm
      _ ≤ arcWeightSum w (nbhd1Arcs T I) := arcWeightSum_mono hw_nn hsub
  have hpoint : ∀ u ∈ Vp, w u + ∑ b ∈ X u, w b ≤ 2 * ∑ k ∈ Y u, w k := by
    intro u huVp
    rcases Finset.mem_image.mp huVp with ⟨e₀, he₀I, rfl⟩
    have hXu_ne : (X e₀.1).Nonempty :=
      ⟨e₀.2, Finset.mem_image.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀I, rfl⟩, rfl⟩⟩
    have hXu_sub : X e₀.1 ⊆ strictOut T.rel e₀.1 := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      have heI : e ∈ I := (Finset.mem_filter.mp he).1
      have he1 : e.1 = e₀.1 := (Finset.mem_filter.mp he).2
      have heT := mem_tourArcs_iff.mp (hI heI)
      rw [he1] at heT
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT.1.symm, heT.2⟩
    convert nbhd1_pointwise_bound hT hBal (X e₀.1) hXu_ne hXu_sub
  calc arcWeightSum w I + ∑ u ∈ Vp, (w u) ^ 2
      = ∑ u ∈ Vp, (w u * ∑ b ∈ X u, w b + w u * w u) := by
          rw [hI_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
    _ = ∑ u ∈ Vp, w u * (w u + ∑ b ∈ X u, w b) := by
          refine Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ∑ u ∈ Vp, w u * (2 * ∑ k ∈ Y u, w k) := by
          refine Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (hpoint u hu) (hw_nn u)
    _ = 2 * ∑ u ∈ Vp, w u * ∑ k ∈ Y u, w k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
    _ ≤ 2 * arcWeightSum w (nbhd1Arcs T I) := mul_le_mul_of_nonneg_left hN1_ge (by norm_num)

private lemma nbhd2_degree_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    {I : Finset (V × V)} (hI : I ⊆ tourArcs T) :
    arcWeightSum w I + ∑ v ∈ I.image Prod.snd, (w v) ^ 2 ≤
      2 * arcWeightSum w (nbhd2Arcs T I) := by
  classical
  have hT' : IsTournament T.transpose := isTournament_transpose hT
  have hBal' : IsBalancedWeighted T.transpose w := by
    refine ⟨hBal.1, fun v => ?_⟩
    have hout : strictOut T.transpose.rel v = strictIn T.rel v := rfl
    have hin : strictIn T.transpose.rel v = strictOut T.rel v := rfl
    rw [hout, hin]
    exact (hBal.2 v).symm
  let I' : Finset (V × V) := I.image Prod.swap
  have hI' : I' ⊆ tourArcs T.transpose := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have he₀T := mem_tourArcs_iff.mp (hI he₀)
    exact mem_tourArcs_iff.mpr ⟨he₀T.1.symm, he₀T.2⟩
  have hbound := nbhd1_degree_bound hT' hBal' hI'
  have hsum_I' : arcWeightSum w I' = arcWeightSum w I := arcWeightSum_swap w I
  have him_eq : I'.image Prod.fst = I.image Prod.snd := by
    ext v
    simp only [I', Finset.mem_image]
    constructor
    · rintro ⟨e, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨e₀, he₀, rfl⟩
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨e₀.swap, ⟨e₀, he₀, rfl⟩, rfl⟩
  have hN1_sub : nbhd1Arcs T.transpose I' ⊆ (nbhd2Arcs T I).image Prod.swap := by
    intro e he
    rcases mem_nbhd1Arcs_iff.mp he with ⟨heT', e₀', he₀', he₀1, hrel, hne⟩
    rcases Finset.mem_image.mp he₀' with ⟨e₀, he₀I, rfl⟩
    have heT_swap : e.swap ∈ tourArcs T := by
      have he' := mem_tourArcs_iff.mp heT'
      exact mem_tourArcs_iff.mpr ⟨he'.1.symm, he'.2⟩
    refine Finset.mem_image.mpr ⟨e.swap, ?_, Prod.swap_swap e⟩
    exact mem_nbhd2Arcs_iff.mpr ⟨heT_swap, e₀, he₀I, he₀1, hrel, hne⟩
  have hN_le : arcWeightSum w (nbhd1Arcs T.transpose I') ≤ arcWeightSum w (nbhd2Arcs T I) := by
    have hw_nn : ∀ v, 0 ≤ w v := fun v => le_of_lt (hBal.1 v)
    calc arcWeightSum w (nbhd1Arcs T.transpose I')
        ≤ arcWeightSum w ((nbhd2Arcs T I).image Prod.swap) := arcWeightSum_mono hw_nn hN1_sub
      _ = arcWeightSum w (nbhd2Arcs T I) := arcWeightSum_swap w (nbhd2Arcs T I)
  rw [hsum_I', him_eq] at hbound
  linarith

private lemma singleton_c3_and_double_expansion {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    {u v : V} (huv : u ≠ v) (hrel : T.rel u v) :
    (w u + w v) / 2 ≤ c3Weight T w u v ∧
    Disjoint (nbhd1Arcs T {(u, v)}) (nbhd2Arcs T {(u, v)}) ∧
    2 * arcWeightSum w {(u, v)} ≤ arcWeightSum w (nbhdG3 T {(u, v)}) := by
  classical
  have huvT : ({(u, v)} : Finset (V × V)) ⊆ tourArcs T := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact mem_tourArcs_iff.mpr ⟨huv, hrel⟩
  let C3 : Finset V := strictOut T.rel v ∩ strictIn T.rel u
  have hN1_eq : nbhd1Arcs T {(u, v)} = C3.image (fun k => (k, u)) := by
    ext e
    simp only [mem_nbhd1Arcs_iff, Finset.mem_singleton, exists_eq_left, Finset.mem_image,
      C3, Finset.mem_inter, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heT, he2, hvk, hvk_ne⟩
      have he_prop := mem_tourArcs_iff.mp heT
      refine ⟨e.1, ⟨⟨hvk_ne.symm, hvk⟩, ?_⟩, Prod.ext rfl he2⟩
      rw [he2]
      exact he_prop
    · rintro ⟨k, ⟨⟨hkv, hvk⟩, hku, hku_rel⟩, rfl⟩
      exact ⟨mem_tourArcs_iff.mpr ⟨hku, hku_rel⟩, rfl, hvk, hkv.symm⟩
  have hN2_eq : nbhd2Arcs T {(u, v)} = C3.image (fun b => (v, b)) := by
    ext e
    simp only [mem_nbhd2Arcs_iff, Finset.mem_singleton, exists_eq_left, Finset.mem_image,
      C3, Finset.mem_inter, strictOut, strictIn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heT, he1, hbu, hbu_ne⟩
      have he_prop := mem_tourArcs_iff.mp heT
      refine ⟨e.2, ⟨?_, ⟨hbu_ne.symm, hbu⟩⟩, Prod.ext he1 rfl⟩
      rw [he1]
      exact ⟨he_prop.1.symm, he_prop.2⟩
    · rintro ⟨b, ⟨⟨hbv, hvb⟩, hbu, hbu_rel⟩, rfl⟩
      exact ⟨mem_tourArcs_iff.mpr ⟨hbv.symm, hvb⟩, rfl, hbu_rel, hbu.symm⟩
  have hN1_sum : arcWeightSum w (nbhd1Arcs T {(u, v)}) = w u * c3Weight T w u v := by
    rw [hN1_eq, arcWeightSum]
    have hinj : ∀ k₁ ∈ C3, ∀ k₂ ∈ C3, (k₁, u) = (k₂, u) → k₁ = k₂ :=
      fun _ _ _ _ h => congrArg Prod.fst h
    rw [Finset.sum_image hinj, c3Weight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hN2_sum : arcWeightSum w (nbhd2Arcs T {(u, v)}) = w v * c3Weight T w u v := by
    rw [hN2_eq, arcWeightSum]
    have hinj : ∀ b₁ ∈ C3, ∀ b₂ ∈ C3, (v, b₁) = (v, b₂) → b₁ = b₂ :=
      fun _ _ _ _ h => congrArg Prod.snd h
    rw [Finset.sum_image hinj, c3Weight, Finset.mul_sum]
  have hdeg1 := nbhd1_degree_bound hT hBal huvT
  have him1 : ({(u, v)} : Finset (V × V)).image Prod.fst = {u} := by ext x; simp
  have hsing_sum : arcWeightSum w {(u, v)} = w u * w v := by simp [arcWeightSum]
  rw [hsing_sum, him1, Finset.sum_singleton, hN1_sum] at hdeg1
  have hwu_pos : 0 < w u := hBal.1 u
  have hc3_ge : (w u + w v) / 2 ≤ c3Weight T w u v := by
    have hmul : w u * (w v + w u) ≤ w u * (2 * c3Weight T w u v) := by linarith
    have h2 : w v + w u ≤ 2 * c3Weight T w u v := (mul_le_mul_iff_right₀ hwu_pos).mp hmul
    linarith
  have hdisj : Disjoint (nbhd1Arcs T {(u, v)}) (nbhd2Arcs T {(u, v)}) := by
    rw [hN1_eq, hN2_eq, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨k, hk, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨b, _, hkb⟩
    have hkv : k = v := (congrArg Prod.fst hkb).symm
    subst hkv
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2.1 rfl
  have hN_sum : arcWeightSum w (nbhdG3 T {(u, v)}) =
      arcWeightSum w (nbhd1Arcs T {(u, v)}) + arcWeightSum w (nbhd2Arcs T {(u, v)}) := by
    rw [nbhdG3_eq_union, arcWeightSum, Finset.sum_union hdisj]
    rfl
  have hdouble : 2 * arcWeightSum w {(u, v)} ≤ arcWeightSum w (nbhdG3 T {(u, v)}) := by
    rw [hN_sum, hN1_sum, hN2_sum, hsing_sum]
    have hwv_pos : 0 < w v := hBal.1 v
    have hsq : 0 ≤ (w u - w v) ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨hc3_ge, hdisj, hdouble⟩

private lemma complete_block_real_ineq
    {a b u v₁ v₂ w₀ eUA eBU : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hu : 0 ≤ u) (_hv₁ : 0 ≤ v₁) (_hv₂ : 0 ≤ v₂) (hw₀ : 0 ≤ w₀)
    (h1 : a * (b + u + v₁ - v₂ + w₀) ≤ 2 * eUA)
    (h2 : b * (a + u - v₁ + v₂ + w₀) ≤ 2 * eBU)
    (h3 : b + v₁ + w₀ ≤ u + v₂)
    (h4 : a + v₂ + w₀ ≤ u + v₁) :
    2 * (a * b) < 2 * (eUA + eBU) := by
  have hu_ge : a + b + 2 * w₀ ≤ 2 * u := by linarith
  rcases le_total b a with hba | hab' <;> rcases le_total v₂ v₁ with hv21 | hv12
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private lemma complete_block_superExpansion {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w)
    {A B : Finset V} (hAne : A.Nonempty) (hBne : B.Nonempty) (hAB_disj : Disjoint A B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, T.rel a b) :
    Disjoint (nbhd1Arcs T (A ×ˢ B)) (nbhd2Arcs T (A ×ˢ B)) ∧
    arcWeightSum w (A ×ˢ B) < arcWeightSum w (nbhdG3 T (A ×ˢ B)) := by
  classical
  have hw_nn : ∀ v, 0 ≤ w v := fun v => le_of_lt (hBal.1 v)
  have hdisj_N : Disjoint (nbhd1Arcs T (A ×ˢ B)) (nbhd2Arcs T (A ×ˢ B)) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_nbhd1Arcs_iff.mp he₁ with ⟨heT, e₁, he₁AB, he₁1, _⟩
    rcases mem_nbhd2Arcs_iff.mp he₂ with ⟨_, e₂, he₂AB, he₂2, _⟩
    have he1_mem : e.1 ∈ B := he₂2 ▸ (Finset.mem_product.mp he₂AB).2
    have he2_mem : e.2 ∈ A := he₁1 ▸ (Finset.mem_product.mp he₁AB).1
    have he_prop := mem_tourArcs_iff.mp heT
    exact (hT e.2 e.1 he_prop.1.symm).1 (hAB e.2 he2_mem e.1 he1_mem) he_prop.2
  let C : Finset V := (Finset.univ \ A) \ B
  let U : Finset V := C.filter (fun x => (∃ b ∈ B, T.rel b x) ∧ (∃ a ∈ A, T.rel x a))
  let V₁ : Finset V := C.filter (fun x => (∃ b ∈ B, T.rel b x) ∧ ¬ (∃ a ∈ A, T.rel x a))
  let V₂ : Finset V := C.filter (fun x => ¬ (∃ b ∈ B, T.rel b x) ∧ (∃ a ∈ A, T.rel x a))
  let W₀ : Finset V := C.filter (fun x => ¬ (∃ b ∈ B, T.rel b x) ∧ ¬ (∃ a ∈ A, T.rel x a))
  have hC_sub_A : Disjoint C A :=
    Disjoint.mono_left Finset.sdiff_subset disjoint_sdiff_self_left
  have hC_sub_B : Disjoint C B := disjoint_sdiff_self_left
  have hU_sub_C : U ⊆ C := Finset.filter_subset _ _
  let E₁ : Finset (V × V) := (U ×ˢ A).filter (fun e => T.rel e.1 e.2)
  let E₂ : Finset (V × V) := (B ×ˢ U).filter (fun e => T.rel e.1 e.2)
  have hE₁_sub : E₁ ⊆ nbhd1Arcs T (A ×ˢ B) := by
    intro e he
    have he_prod := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have he_rel : T.rel e.1 e.2 := (Finset.mem_filter.mp he).2
    have hxC : e.1 ∈ C := hU_sub_C he_prod.1
    have hne_ea : e.1 ≠ e.2 := fun h =>
      Finset.disjoint_left.mp hC_sub_A hxC (h ▸ he_prod.2)
    have heT : e ∈ tourArcs T := mem_tourArcs_iff.mpr ⟨hne_ea, he_rel⟩
    rcases (Finset.mem_filter.mp he_prod.1).2.1 with ⟨b, hbB, hbx⟩
    have hne_be : b ≠ e.1 := fun h => Finset.disjoint_left.mp hC_sub_B hxC (h ▸ hbB)
    exact mem_nbhd1Arcs_iff.mpr
      ⟨heT, (e.2, b), Finset.mem_product.mpr ⟨he_prod.2, hbB⟩, rfl, hbx, hne_be⟩
  have hE₂_sub : E₂ ⊆ nbhd2Arcs T (A ×ˢ B) := by
    intro e he
    have he_prod := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have he_rel : T.rel e.1 e.2 := (Finset.mem_filter.mp he).2
    have hxC : e.2 ∈ C := hU_sub_C he_prod.2
    have hne_be : e.1 ≠ e.2 := fun h =>
      Finset.disjoint_left.mp hC_sub_B hxC (h ▸ he_prod.1)
    have heT : e ∈ tourArcs T := mem_tourArcs_iff.mpr ⟨hne_be, he_rel⟩
    rcases (Finset.mem_filter.mp he_prod.2).2.2 with ⟨a, haA, hxa⟩
    have hne_ae : a ≠ e.2 := fun h => Finset.disjoint_left.mp hC_sub_A hxC (h ▸ haA)
    exact mem_nbhd2Arcs_iff.mpr
      ⟨heT, (a, e.1), Finset.mem_product.mpr ⟨haA, he_prod.1⟩, rfl, hxa, hne_ae⟩
  set a : ℝ := ∑ x ∈ A, w x
  set b : ℝ := ∑ x ∈ B, w x
  set u : ℝ := ∑ x ∈ U, w x
  set v₁ : ℝ := ∑ x ∈ V₁, w x
  set v₂ : ℝ := ∑ x ∈ V₂, w x
  set w₀ : ℝ := ∑ x ∈ W₀, w x
  set eUA : ℝ := arcWeightSum w E₁
  set eBU : ℝ := arcWeightSum w E₂
  have ha_pos : 0 < a := Finset.sum_pos (fun x _ => hBal.1 x) hAne
  have hb_pos : 0 < b := Finset.sum_pos (fun x _ => hBal.1 x) hBne
  have hu_nn : 0 ≤ u := Finset.sum_nonneg fun x _ => hw_nn x
  have hv₁_nn : 0 ≤ v₁ := Finset.sum_nonneg fun x _ => hw_nn x
  have hv₂_nn : 0 ≤ v₂ := Finset.sum_nonneg fun x _ => hw_nn x
  have hw₀_nn : 0 ≤ w₀ := Finset.sum_nonneg fun x _ => hw_nn x
  have hUV₁_disj : Disjoint U V₁ := by
    rw [Finset.disjoint_left]
    intro x hU hV₁
    exact (Finset.mem_filter.mp hV₁).2.2 (Finset.mem_filter.mp hU).2.2
  have hUV₁_V₂_disj : Disjoint (U ∪ V₁) V₂ := by
    rw [Finset.disjoint_left]
    intro x hUV₁ hV₂
    rcases Finset.mem_union.mp hUV₁ with hU | hV₁
    · exact (Finset.mem_filter.mp hV₂).2.1 (Finset.mem_filter.mp hU).2.1
    · exact (Finset.mem_filter.mp hV₂).2.1 (Finset.mem_filter.mp hV₁).2.1
  have hUV₁V₂_W₀_disj : Disjoint (U ∪ V₁ ∪ V₂) W₀ := by
    rw [Finset.disjoint_left]
    intro x hUV hW₀
    rcases Finset.mem_union.mp hUV with hUV₁ | hV₂
    · rcases Finset.mem_union.mp hUV₁ with hU | hV₁
      · exact (Finset.mem_filter.mp hW₀).2.1 (Finset.mem_filter.mp hU).2.1
      · exact (Finset.mem_filter.mp hW₀).2.1 (Finset.mem_filter.mp hV₁).2.1
    · exact (Finset.mem_filter.mp hW₀).2.2 (Finset.mem_filter.mp hV₂).2.2
  have hC_eq : C = U ∪ V₁ ∪ V₂ ∪ W₀ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, U, V₁, V₂, W₀]
    by_cases h1 : ∃ b ∈ B, T.rel b x <;>
      by_cases h2 : ∃ a ∈ A, T.rel x a <;>
      simp [h1, h2]
  have hsumC : ∑ x ∈ C, w x = u + v₁ + v₂ + w₀ := by
    rw [hC_eq, Finset.sum_union hUV₁V₂_W₀_disj, Finset.sum_union hUV₁_V₂_disj,
      Finset.sum_union hUV₁_disj]
  have hA_sdiff : Finset.univ \ A = B ∪ C := by
    ext x
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hxA
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hxA, hxB⟩
    · rintro (hxB | ⟨hxA, _⟩)
      · exact Finset.disjoint_right.mp hAB_disj hxB
      · exact hxA
  have hB_sdiff : Finset.univ \ B = A ∪ C := by
    ext x
    simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hxB
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr ⟨hxA, hxB⟩
    · rintro (hxA | ⟨_, hxB⟩)
      · exact Finset.disjoint_left.mp hAB_disj hxA
      · exact hxB
  have hBC_disj : Disjoint B C := hC_sub_B.symm
  have hAC_disj : Disjoint A C := hC_sub_A.symm
  have heUA_rel : ∑ x ∈ U, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0) + eUA = a * u := by
    have heUA_sum : eUA = ∑ x ∈ U, ∑ a' ∈ A, (if T.rel x a' then w a' * w x else 0) := by
      dsimp [eUA, arcWeightSum, E₁]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a' _ => ?_
      split_ifs <;> simp [mul_comm]
    rw [heUA_sum, ← Finset.sum_add_distrib]
    calc ∑ x ∈ U, (∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0) +
            ∑ a' ∈ A, (if T.rel x a' then w a' * w x else 0))
        = ∑ x ∈ U, ∑ a' ∈ A, w a' * w x := by
            refine Finset.sum_congr rfl fun x hxU => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a' ha' => ?_
            have hne : a' ≠ x := fun h =>
              Finset.disjoint_left.mp hC_sub_A (hU_sub_C hxU) (h ▸ ha')
            by_cases hax : T.rel a' x
            · have hnot : ¬ T.rel x a' := (hT a' x hne).1 hax
              simp [hax, hnot]
            · have hxa : T.rel x a' := (hT x a' hne.symm).2 hax
              simp [hax, hxa]
      _ = ∑ x ∈ U, a * w x :=
            Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = a * u := (Finset.mul_sum _ _ _).symm
  have heUA_le : eUA ≤ a * u := by
    have hnn : 0 ≤ ∑ x ∈ U, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a' _ => by
        split_ifs
        · exact mul_nonneg (hw_nn a') (hw_nn x)
        · exact le_refl 0
    linarith
  have hcutA := balanced_exact_cut_identity hT hBal A
  have hrhsA : (∑ a' ∈ A, w a') * (∑ x ∈ Finset.univ \ A, w x) = a * (b + u + v₁ + v₂ + w₀) := by
    rw [hA_sdiff, Finset.sum_union hBC_disj, hsumC]
    change a * (b + (u + v₁ + v₂ + w₀)) = _
    ring
  have hcutA_val : ∑ a' ∈ A, ∑ x ∈ Finset.univ \ A, (if T.rel a' x then w a' * w x else 0) =
      a * b + (a * u - eUA) + a * v₁ +
        (∑ x ∈ V₂, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0)) + a * w₀ := by
    rw [Finset.sum_comm, hA_sdiff, Finset.sum_union hBC_disj, hC_eq,
      Finset.sum_union hUV₁V₂_W₀_disj, Finset.sum_union hUV₁_V₂_disj, Finset.sum_union hUV₁_disj]
    have hB_term : ∑ x ∈ B, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0) = a * b := by
      calc ∑ x ∈ B, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0)
          = ∑ x ∈ B, ∑ a' ∈ A, w a' * w x := by
              refine Finset.sum_congr rfl fun x hxB => Finset.sum_congr rfl fun a' ha' => ?_
              simp [hAB a' ha' x hxB]
        _ = ∑ x ∈ B, a * w x := Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
        _ = a * b := (Finset.mul_sum _ _ _).symm
    have hV₁_term : ∑ x ∈ V₁, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0) = a * v₁ := by
      calc ∑ x ∈ V₁, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0)
          = ∑ x ∈ V₁, ∑ a' ∈ A, w a' * w x := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a' ha' => ?_
              have hxC : x ∈ C := Finset.filter_subset _ _ hx
              have hne : a' ≠ x := fun h => Finset.disjoint_left.mp hC_sub_A hxC (h ▸ ha')
              have hnot : ¬ T.rel x a' := fun hxa => (Finset.mem_filter.mp hx).2.2 ⟨a', ha', hxa⟩
              simp [(hT a' x hne).2 hnot]
        _ = ∑ x ∈ V₁, a * w x := Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
        _ = a * v₁ := (Finset.mul_sum _ _ _).symm
    have hW₀_term : ∑ x ∈ W₀, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0) = a * w₀ := by
      calc ∑ x ∈ W₀, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0)
          = ∑ x ∈ W₀, ∑ a' ∈ A, w a' * w x := by
              refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a' ha' => ?_
              have hxC : x ∈ C := Finset.filter_subset _ _ hx
              have hne : a' ≠ x := fun h => Finset.disjoint_left.mp hC_sub_A hxC (h ▸ ha')
              have hnot : ¬ T.rel x a' := fun hxa => (Finset.mem_filter.mp hx).2.2 ⟨a', ha', hxa⟩
              simp [(hT a' x hne).2 hnot]
        _ = ∑ x ∈ W₀, a * w x := Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
        _ = a * w₀ := (Finset.mul_sum _ _ _).symm
    rw [hB_term, hV₁_term, hW₀_term]
    linarith
  have hV₂_nn : 0 ≤ ∑ x ∈ V₂, ∑ a' ∈ A, (if T.rel a' x then w a' * w x else 0) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun a' _ => by
      split_ifs
      · exact mul_nonneg (hw_nn a') (hw_nn x)
      · exact le_refl 0
  have h2eUA_ge : a * (b + u + v₁ - v₂ + w₀) ≤ 2 * eUA := by
    rw [hrhsA, hcutA_val] at hcutA
    linarith
  have hA_deg : b + v₁ + w₀ ≤ u + v₂ := by
    have hmul : a * (b + v₁ + w₀) ≤ a * (u + v₂) := by linarith
    exact (mul_le_mul_iff_right₀ ha_pos).mp hmul
  have heBU_val : ∑ x ∈ U, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0) = eBU := by
    change ∑ x ∈ U, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0) =
      ∑ e ∈ (B ×ˢ U).filter (fun e => T.rel e.1 e.2), w e.1 * w e.2
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  have heBU_le : eBU ≤ b * u := by
    rw [← heBU_val]
    calc ∑ x ∈ U, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0)
        ≤ ∑ x ∈ U, ∑ b' ∈ B, w b' * w x := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b' _ => ?_
            split_ifs
            · exact le_refl _
            · exact mul_nonneg (hw_nn b') (hw_nn x)
      _ = ∑ x ∈ U, b * w x := Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = b * u := (Finset.mul_sum _ _ _).symm
  have hcutB := balanced_exact_cut_identity hT hBal B
  have hrhsB : (∑ b' ∈ B, w b') * (∑ x ∈ Finset.univ \ B, w x) = b * (a + u + v₁ + v₂ + w₀) := by
    rw [hB_sdiff, Finset.sum_union hAC_disj, hsumC]
    change b * (a + (u + v₁ + v₂ + w₀)) = _
    ring
  have hcutB_val : ∑ b' ∈ B, ∑ x ∈ Finset.univ \ B, (if T.rel b' x then w b' * w x else 0) =
      eBU + ∑ x ∈ V₁, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0) := by
    rw [Finset.sum_comm, hB_sdiff, Finset.sum_union hAC_disj, hC_eq,
      Finset.sum_union hUV₁V₂_W₀_disj, Finset.sum_union hUV₁_V₂_disj, Finset.sum_union hUV₁_disj]
    have hA_term : ∑ x ∈ A, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hxA => Finset.sum_eq_zero fun b' hb' => ?_
      have hne : x ≠ b' := fun h => Finset.disjoint_left.mp hAB_disj hxA (h ▸ hb')
      simp [(hT x b' hne).1 (hAB x hxA b' hb')]
    have hV₂_term : ∑ x ∈ V₂, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun b' hb' => ?_
      have hnot : ¬ T.rel b' x := fun hbx => (Finset.mem_filter.mp hx).2.1 ⟨b', hb', hbx⟩
      simp [hnot]
    have hW₀_term : ∑ x ∈ W₀, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun b' hb' => ?_
      have hnot : ¬ T.rel b' x := fun hbx => (Finset.mem_filter.mp hx).2.1 ⟨b', hb', hbx⟩
      simp [hnot]
    rw [hA_term, heBU_val, hV₂_term, hW₀_term]
    ring
  have hBV₁_le : ∑ x ∈ V₁, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0) ≤ b * v₁ := by
    calc ∑ x ∈ V₁, ∑ b' ∈ B, (if T.rel b' x then w b' * w x else 0)
        ≤ ∑ x ∈ V₁, ∑ b' ∈ B, w b' * w x := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b' _ => ?_
            split_ifs
            · exact le_refl _
            · exact mul_nonneg (hw_nn b') (hw_nn x)
      _ = ∑ x ∈ V₁, b * w x := Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
      _ = b * v₁ := (Finset.mul_sum _ _ _).symm
  have h2eBU_ge : b * (a + u - v₁ + v₂ + w₀) ≤ 2 * eBU := by
    rw [hrhsB, hcutB_val] at hcutB
    linarith
  have hB_deg : a + v₂ + w₀ ≤ u + v₁ := by
    have hmul : b * (a + v₂ + w₀) ≤ b * (u + v₁) := by linarith
    exact (mul_le_mul_iff_right₀ hb_pos).mp hmul
  have hstrict_2 : 2 * (a * b) < 2 * (eUA + eBU) :=
    complete_block_real_ineq ha_pos hb_pos hu_nn hv₁_nn hv₂_nn hw₀_nn
      h2eUA_ge h2eBU_ge hA_deg hB_deg
  have hstrict : a * b < eUA + eBU := by linarith
  have hAB_sum : arcWeightSum w (A ×ˢ B) = a * b := by
    rw [arcWeightSum, Finset.sum_product, Finset.sum_comm]
    calc ∑ b' ∈ B, ∑ a' ∈ A, w a' * w b'
        = ∑ b' ∈ B, a * w b' := Finset.sum_congr rfl fun b' _ => (Finset.sum_mul _ _ _).symm
      _ = a * b := (Finset.mul_sum _ _ _).symm
  have hN_sum : eUA + eBU ≤ arcWeightSum w (nbhdG3 T (A ×ˢ B)) := by
    rw [nbhdG3_eq_union, arcWeightSum, Finset.sum_union hdisj_N]
    exact add_le_add (arcWeightSum_mono hw_nn hE₁_sub) (arcWeightSum_mono hw_nn hE₂_sub)
  rw [hAB_sum]
  exact ⟨hdisj_N, lt_of_lt_of_le hstrict hN_sum⟩

/-- **Theorem 5B (Weighted `G_3(T)` degree bounds, singleton `2×` expansion, and strict
complete-block super-expansion).**
In any balanced weighted tournament `(T, w)`:
1. Left-end `N_1(I)` bound: `μ(I) + ∑ u ∈ I.image Prod.fst, (w u) ^ 2 ≤ 2 * μ(N_1(I))`
   for every `I ⊆ tourArcs T`.
2. Right-end `N_2(I)` bound: `μ(I) + ∑ v ∈ I.image Prod.snd, (w v) ^ 2 ≤ 2 * μ(N_2(I))`
   for every `I ⊆ tourArcs T`.
3. Singleton `2×` expansion: for every arc `u →_T v` (`u ≠ v`),
   `(w u + w v) / 2 ≤ c3Weight T w u v`, `Disjoint (nbhd1Arcs T {(u, v)}) (nbhd2Arcs T {(u, v)})`,
   and `2 * arcWeightSum w {(u, v)} ≤ arcWeightSum w (nbhdG3 T {(u, v)})`.
4. Strict Weighted Complete-Block Super-Expansion: for all nonempty disjoint `A, B : Finset V`
   with `∀ a ∈ A, ∀ b ∈ B, T.rel a b`,
   `Disjoint (nbhd1Arcs T (A ×ˢ B)) (nbhd2Arcs T (A ×ˢ B))` and
   `arcWeightSum w (A ×ˢ B) < arcWeightSum w (nbhdG3 T (A ×ˢ B))`. -/
theorem balanced_G3_weighted_singleton_and_completeBlock_superExpansion
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : ReflRel V} (hT : IsTournament T) {w : V → ℝ} (hBal : IsBalancedWeighted T w) :
    (∀ I : Finset (V × V), I ⊆ tourArcs T →
      arcWeightSum w I + ∑ u ∈ I.image Prod.fst, (w u) ^ 2 ≤
        2 * arcWeightSum w (nbhd1Arcs T I)) ∧
    (∀ I : Finset (V × V), I ⊆ tourArcs T →
      arcWeightSum w I + ∑ v ∈ I.image Prod.snd, (w v) ^ 2 ≤
        2 * arcWeightSum w (nbhd2Arcs T I)) ∧
    (∀ u v : V, u ≠ v → T.rel u v →
      (w u + w v) / 2 ≤ c3Weight T w u v ∧
      Disjoint (nbhd1Arcs T {(u, v)}) (nbhd2Arcs T {(u, v)}) ∧
      2 * arcWeightSum w {(u, v)} ≤ arcWeightSum w (nbhdG3 T {(u, v)})) ∧
    (∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, T.rel a b) →
      Disjoint (nbhd1Arcs T (A ×ˢ B)) (nbhd2Arcs T (A ×ˢ B)) ∧
      arcWeightSum w (A ×ˢ B) < arcWeightSum w (nbhdG3 T (A ×ˢ B))) :=
  ⟨fun _ hI => nbhd1_degree_bound hT hBal hI,
   fun _ hI => nbhd2_degree_bound hT hBal hI,
   fun _ _ huv hrel => singleton_c3_and_double_expansion hT hBal huv hrel,
   fun _ _ hA hB hdisj hAB => complete_block_superExpansion hT hBal hA hB hdisj hAB⟩

/--
info: 'DATG.Core.RegularAndBalancedTournamentClosure.balanced_G3_weighted_singleton_and_completeBlock_superExpansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms balanced_G3_weighted_singleton_and_completeBlock_superExpansion

end Theorem5G3AndSuperExpansion

end DATG.Core.RegularAndBalancedTournamentClosure
