/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.CH.SignedInverseAndStability
import DATG.Core.SchurMonotonicity
import DATG.Core.DirectedConnectivity
import DATG.Core.LayeredGirth
import DATG.Core.RegularityStability
import DATG.Core.SpectralPerron
import DATG.Core.StationaryQuadratic
import DATG.Core.AdditiveStructure
import DATG.Core.DirectedTreewidth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# DATG.Targets.CH.ConnectivityAndStationary — Stationary-Walk Ratio Inequalities, Shortcut-Free Exact `CH(q)`, Two-Cut Serial Dichotomy & Partial 2-Trees, Bordered Schur Elimination, & Quantitative Excess Descent

Target instantiation of the 26-engine DATG v3.2 Core (`SchurMonotonicity`, `DirectedConnectivity`,
`LayeredGirth`, `RegularityStability`, `SpectralPerron`, `SignedSupport`, `MeasuredStability`,
`GaloisResidual`, `DPCG`, and `DATG.Targets.CH.SignedInverseAndStability`) formalizing all four
headline theorem blocks of Astra #119 for the all-`q` Caccetta–Häggkvist Conjecture (`CH(q)`):

1. **Block 1 — Stationary-Walk Ratio Inequality & All-`q` Shortcut-Free Exact Weighted `CH(q)`
   (Astra #119 Theorem 11, Eqs. (11)–(15)):**
   - `stationary_ratio_ge_one_of_equal_marginals` & `stationary_inOut_ratio_ge_one`: Perron–Frobenius
     weight-biased stationary Markov ratio inequalities with exact equality characterization.
   - `shortcutFree_hereditary_weighted_ch`, `undirGirth_gt_weighted_ch`,
     `transitiveTriangleFree_weighted_ch3`: all-`q` hereditary weighted `CH(q)` for shortcut-free
     digraphs, orientations of undirected girth `> q`, and transitive-triangle-free `QFree(3)` digraphs.
   - `shortcutFree_weighted_ch_equality_rigidity`: for `q ≥ 3` on a nontrivial strong positive support,
     equality forces constant weights, `|V| = q + 1`, and a directed `(q + 1)`-cycle.
   - `stationary_ch3_deficit_identity`: exact `q = 3` shortcut-deficit identity (Eq. 15).
   - `subBlowup_hereditary_weighted_ch`: arbitrary sub-blow-up closure of hereditary weighted `CH(q)`.
2. **Block 2 — Two-Cut Serial Dichotomy, `3`-Vertex-Connected Minimal `CH(3)` Failures & All-`q`
   Partial `2`-Trees (Astra #119 Theorems 3–6):**
   - `minimal_failure_twoCut_serial`, `edgeCliqueSum_weighted_ch_closure`,
     `twoSum_weighted_ch3_closure`, `ch3_minimal_failure_threeVertexConnected`.
   - `acyclic_interiors_twoSum_weighted_ch` & `fvs_le_one_weighted_ch`.
   - `no_minDeg3_subdiv_hereditary_weighted_ch` & `k4MinorFree_hereditary_weighted_ch`: all-`q`
     hereditary weighted `CH(q)` for every orientation with no subdivision of a minimum-degree-`≥ 3`
     simple graph, in particular every `K₄`-minor-free graph (all partial `2`-trees, series–parallel,
     and outerplanar graphs).
3. **Block 3 — Exact Bordered Schur Elimination & Sharp Rank-One Regular Splitting Range
   (Astra #119 Theorems 1–2):**
   - `ch_bordered_schur_inv`, `interval_oneVertex_ext_not_minimal`, and
     `ch_rankOne_regular_splitting_iff`.
4. **Block 4 — Mixed Sink-Core Elimination, Shen High-Girth Exports, & Quantitative Excess Descent
   (Astra #119 Theorems 7, 9, 10):**
   - `ch_allQ_shen_high_girth_exact` & `ch_allQ_shen_quadratic_exact`.
   - `ch3_mixed_core_dual_cert` & `ch3_sink_cores_exclude_mixed_uncovered`.
   - `ch_finite_template_cutNorm_closure` & `ch_excess_descent_and_shen_stopping`.
5. **Block 5 — Unconditional Biregular Two-Block `WeightedCH D 3`, Regular-Fiber Dual Closure,
   Two-Orbit Abelian Kneser–Stationary Closure, & All-`q` Raw Eq. (14) Refutation:**
   - `biregular_twoBlock_weighted_ch3` (unconditional for ALL biregular two-block `QFree(3)`
     digraphs: zero group structure, zero `M x = 1`, zero strong connectivity) and
     `regularFiber_shortcutFree_base_weighted_ch3_of_dualPos`.
   - `twoOrbit_abelian_kneser_stationary_ch3` (Neon #46 Theorem 5 fusing
     `DATG.Core.AdditiveStructure.kneser_add` with `DATG.Core.StationaryQuadratic`).
   - `raw_eq14_allQ_refutation` (Neon #46 Theorem 3 closed-form all-`q` (`q ≥ 3`) refutation of
     raw uncancelled Eq. (14) on `C_{q+1}[C_{q+1}, K_1^q]`).
-/

namespace DATG.Targets.CH.ConnectivityAndStationary

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.SignedSupport
open DATG.Core.MeasuredStability
open DATG.Core.SchurMonotonicity
open DATG.Core.DirectedConnectivity
open DATG.Core.LayeredGirth
open DATG.Core.RegularityStability
open DATG.Core.SpectralPerron
open DATG.Targets.CH.SignedInverseAndStability

/-! ## Shared Primitives: Underlying Simple Graph & Minimal-Support Helpers -/

section SharedHelpers

variable {V : Type*}

/-- Underlying undirected simple graph of a loopless digraph `D`. -/
def undirGraph (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- Undirected degree of vertex `v` in `G : SimpleGraph V`.
Delegated to `DATG.Core.DirectedTreewidth.undirDeg`. -/
noncomputable abbrev undirDeg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  DATG.Core.DirectedTreewidth.undirDeg G v

/-- A simple undirected cycle of length `k ≥ 3` in `G : SimpleGraph V`.
Delegated to `DATG.Core.DirectedTreewidth.HasUndirCycleOfLen`. -/
abbrev HasUndirCycleOfLen (G : SimpleGraph V) (k : ℕ) : Prop :=
  DATG.Core.DirectedTreewidth.HasUndirCycleOfLen G k

/-- `G` has undirected girth strictly exceeding `q` (no simple undirected cycle of length `3 ≤ k ≤ q`). -/
def UndirGirthGt (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ q → ¬ HasUndirCycleOfLen G k

/-- `HereditaryWeightedCH D q` implies `WeightedCH D q` whenever `Nonempty V`. -/
lemma weightedCH_of_hereditary [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} (hH : HereditaryWeightedCH D q) :
    WeightedCH D q := by
  let e : {x : V // x ∈ (Finset.univ : Finset V)} ≃ V :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := hH Finset.univ Finset.univ_nonempty
  have hcomap : D.induce Finset.univ = D.comap e := rfl
  rw [hcomap, weightedCH_comap_iff] at h
  exact h

/-- Reindexing invariance of `IsMinimalPosSupport`. -/
lemma isMinimalPosSupport_reindex {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (L : Matrix V₂ V₂ ℝ) (e : V₁ ≃ V₂) :
    IsMinimalPosSupport (L.submatrix e e) ↔ IsMinimalPosSupport L := by
  constructor
  · rintro ⟨hw, hmin⟩
    refine ⟨(hasStrictPosWitness_reindex L e).1 hw, fun S hSne hSuniv hSw => ?_⟩
    let S' : Finset V₁ := S.map e.symm.toEmbedding
    have hS'ne : S'.Nonempty := hSne.map
    have hS'univ : S' ≠ Finset.univ := by
      intro heq
      apply hSuniv
      ext v
      simp only [Finset.mem_univ, iff_true]
      have hm : e.symm v ∈ S' := by rw [heq]; exact Finset.mem_univ _
      rcases Finset.mem_map.1 hm with ⟨u, hu, huq⟩
      exact (e.symm.injective huq) ▸ hu
    let eS : {x : V₁ // x ∈ S'} ≃ {y : V₂ // y ∈ S} :=
      { toFun := fun x => ⟨e x.1, by
          rcases Finset.mem_map.1 x.2 with ⟨u, hu, huq⟩
          simpa [← huq] using hu⟩
        invFun := fun y => ⟨e.symm y.1, Finset.mem_map.2 ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    have hmat : principalSub (L.submatrix e e) S' = (principalSub L S).submatrix eS eS := by
      ext i j; rfl
    exact hmin S' hS'ne hS'univ (by rw [hmat, hasStrictPosWitness_reindex]; exact hSw)
  · rintro ⟨hw, hmin⟩
    refine ⟨(hasStrictPosWitness_reindex L e).2 hw, fun S hSne hSuniv hSw => ?_⟩
    let S' : Finset V₂ := S.map e.toEmbedding
    have hS'ne : S'.Nonempty := hSne.map
    have hS'univ : S' ≠ Finset.univ := by
      intro heq
      apply hSuniv
      ext v
      simp only [Finset.mem_univ, iff_true]
      have hm : e v ∈ S' := by rw [heq]; exact Finset.mem_univ _
      rcases Finset.mem_map.1 hm with ⟨u, hu, huq⟩
      exact (e.injective huq) ▸ hu
    let eS : {x : V₁ // x ∈ S} ≃ {y : V₂ // y ∈ S'} :=
      { toFun := fun x => ⟨e x.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨e.symm y.1, by
          rcases Finset.mem_map.1 y.2 with ⟨u, hu, huq⟩
          have h1 : e.symm y.1 = u := by rw [← huq]; exact e.symm_apply_apply u
          exact h1.symm ▸ hu⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    have hmat : principalSub (L.submatrix e e) S = (principalSub L S').submatrix eS eS := by
      ext i j; rfl
    rw [hmat, hasStrictPosWitness_reindex] at hSw
    exact hmin S' hS'ne hS'univ hSw

/-- Extracting a minimal positive-support induced subdigraph from any failure of `HereditaryWeightedCH`. -/
lemma exists_minimal_support_of_not_hereditary [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hfail : ¬ HereditaryWeightedCH D q) :
    ∃ S : Finset V, S.Nonempty ∧ IsMinimalPosSupport (chSignedMat (D.induce S) q) := by
  unfold HereditaryWeightedCH at hfail
  push Not at hfail
  obtain ⟨T, hTne, hTfail⟩ := hfail
  rw [not_weightedCH_iff_hasStrictPosWitness] at hTfail
  have : Nonempty {x : V // x ∈ T} := hTne.to_subtype
  obtain ⟨Ssub, hSsub_ne, hminS⟩ := exists_minimalPosSupport_of_hasStrictPosWitness hTfail
  let S : Finset V := Ssub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSne : S.Nonempty := hSsub_ne.map
  let eS : {x : {y : V // y ∈ T} // x ∈ Ssub} ≃ {x : V // x ∈ S} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.1 y.2; exact ha ▸ a.2⟩,
         by obtain ⟨a, ha, hval⟩ := Finset.mem_map.1 y.2
            have : (⟨y.1, hval ▸ a.2⟩ : {y : V // y ∈ T}) = a := Subtype.ext hval.symm
            simpa [this] using ha⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hmat : principalSub (chSignedMat (D.induce T) q) Ssub =
      (chSignedMat (D.induce S) q).submatrix eS eS := by
    rw [chSignedMat_principalSub, chSignedMat_submatrix_equiv]
    rfl
  rw [hmat, isMinimalPosSupport_reindex] at hminS
  exact ⟨S, hSne, hminS⟩

/-- Every finite nonempty digraph on `≤ 1` vertex satisfies `WeightedCH D q`. -/
lemma weightedCH_of_card_le_one [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hcard : Fintype.card V ≤ 1) (q : ℕ) :
    WeightedCH D q := by
  intro w _
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
  let v₀ : V := Classical.arbitrary V
  refine ⟨v₀, ?_⟩
  have hout : outNbhd D v₀ = ∅ := by
    ext u
    simp only [mem_outNbhd, Finset.notMem_empty, iff_false]
    rw [Subsingleton.elim u v₀]
    exact D.loopless v₀
  have huniv : (Finset.univ : Finset V) = {v₀} := by
    ext u; simp [Subsingleton.elim u v₀]
  rw [hout, huniv]
  simp [mass]

/-- Strong connectivity on `|V| ≥ 2` guarantees nonempty out- and in-neighborhoods at every vertex. -/
lemma strong_card_ge_two_nbhd_nonempty [Fintype V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected) :
    (∀ v : V, (outNbhd D v).Nonempty) ∧ (∀ v : V, (inNbhd D v).Nonempty) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro v
    obtain ⟨u, huv⟩ := exists_ne v
    have hreach : Relation.TransGen D.adj v u :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC v u)).resolve_left huv
    clear huv
    have hex : ∃ w, D.adj v w := by
      induction hreach with
      | single h => exact ⟨_, h⟩
      | tail _ _ ih => exact ih
    rcases hex with ⟨w, hvw⟩
    exact ⟨w, mem_outNbhd.2 hvw⟩
  · intro v
    obtain ⟨u, huv⟩ := exists_ne v
    have hreach : Relation.TransGen D.adj u v :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC u v)).resolve_left huv.symm
    cases hreach with
    | single h => exact ⟨u, mem_inNbhd.2 h⟩
    | tail _ hwv => exact ⟨_, mem_inNbhd.2 hwv⟩

/-- Every nonempty minimal-support weighted `CH(q)` failure has `2 ≤ |V|`, is strongly connected,
and has nonempty out- and in-neighborhoods at every vertex. -/
lemma minimal_failure_strong_and_card_ge_two [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} (hmin : IsMinimalPosSupport (chSignedMat D q)) :
    2 ≤ Fintype.card V ∧ D.IsStronglyConnected ∧
      (∀ v : V, (outNbhd D v).Nonempty) ∧ (∀ v : V, (inNbhd D v).Nonempty) := by
  have hcard : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hle1 : Fintype.card V ≤ 1 := by omega
    exact (not_weightedCH_iff_hasStrictPosWitness D q).2 hmin.1 (weightedCH_of_card_le_one hle1 q)
  have hSC : D.IsStronglyConnected := by
    rw [isStronglyConnected_iff_cut]
    intro U hUne hUuniv
    by_contra hno
    push Not at hno
    obtain ⟨w, hw0, hwpos⟩ := (hasStrictPosWitness_sub_allOnes_iff (chLoadMat D q)).1 hmin.1
    apply hmin.2 U hUne hUuniv
    rw [chSignedMat_principalSub, ← not_weightedCH_iff_hasStrictPosWitness, weightedCH_induce_iff]
    push Not
    refine ⟨w, fun v _ => hw0 v, fun u hu => ?_⟩
    have hsub : outNbhd D u ⊆ U := by
      intro y hy
      by_contra hyU
      exact hno u hu y hyU (mem_outNbhd.1 hy)
    have hinter : outNbhd D u ∩ U = outNbhd D u := Finset.inter_eq_left.2 hsub
    have hmass_le : mass w U ≤ mass w Finset.univ := mass_mono hw0 (Finset.subset_univ U)
    have hrow := hwpos u
    rw [chLoadMat_mulVec] at hrow
    rw [hinter]
    change mass w Finset.univ < _ at hrow
    linarith
  obtain ⟨hout, hin⟩ := strong_card_ge_two_nbhd_nonempty hcard hSC
  exact ⟨hcard, hSC, hout, hin⟩

end SharedHelpers

/-! ## Block 1: Stationary-Walk Ratio Inequality & All-`q` Shortcut-Free Exact Weighted `CH(q)` (Astra #119 Theorem 11, Eqs. (11)–(15)) -/

section Block1StationaryAndShortcutFree

variable {V : Type*}

/-- **General Equal-Marginal Ratio Inequality (Astra #119 §4.1):**
For any joint probability distribution `μ : V → V → ℝ` with identical row and column marginals
(`∑ j, μ i j = ∑ j, μ j i`, `∑ i, ∑ j, μ i j = 1`) and any strictly positive observable `g > 0`,
`1 ≤ ∑ i, ∑ j, μ i j * (g j / g i)`, with equality if and only if `g j = g i` on every pair
`(i, j)` of positive mass `0 < μ i j`. Delegated to `DATG.Core.StationaryQuadratic`. -/
theorem stationary_ratio_ge_one_of_equal_marginals [Fintype V]
    {μ : V → V → ℝ} (hμ_nn : ∀ i j : V, 0 ≤ μ i j)
    (hμ_marg : ∀ i : V, ∑ j : V, μ i j = ∑ j : V, μ j i)
    (hμ_tot : ∑ i : V, ∑ j : V, μ i j = 1)
    {g : V → ℝ} (hg : ∀ i : V, 0 < g i) :
    1 ≤ ∑ i : V, ∑ j : V, μ i j * (g j / g i) ∧
    (∑ i : V, ∑ j : V, μ i j * (g j / g i) = 1 ↔
      ∀ i j : V, 0 < μ i j → g j = g i) :=
  StationaryQuadratic.stationary_ratio_ge_one_of_equal_marginals hμ_nn hμ_marg hμ_tot hg

/-- Weight-biased Markov transition matrix `P i j = [i → j] * x j / x(O_i)` (delegated to
`DATG.Core.StationaryQuadratic.weightBiasedMarkov`). -/
noncomputable abbrev weightBiasedMarkov [Fintype V] (D : Digraph V) (x : V → ℝ) : Matrix V V ℝ :=
  StationaryQuadratic.weightBiasedMarkov D x

lemma weightBiasedMarkov_isNonneg [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) : IsNonneg (weightBiasedMarkov D x) :=
  StationaryQuadratic.weightBiasedMarkov_isNonneg hx

lemma weightBiasedMarkov_pos_iff [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) (hO : ∀ v : V, (outNbhd D v).Nonempty) (i j : V) :
    0 < weightBiasedMarkov D x i j ↔ D.adj i j :=
  StationaryQuadratic.weightBiasedMarkov_pos_iff hx hO i j

lemma weightBiasedMarkov_mulVec_ones [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) (hO : ∀ v : V, (outNbhd D v).Nonempty) :
    weightBiasedMarkov D x *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 :=
  StationaryQuadratic.weightBiasedMarkov_mulVec_ones hx hO

lemma weightBiasedMarkov_isIrreducible [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    IsIrreducible (weightBiasedMarkov D x) :=
  StationaryQuadratic.weightBiasedMarkov_isIrreducible hcard hSC hx

/-- Existence of a strictly positive stationary distribution `π` for the weight-biased Markov chain
on any strongly connected finite digraph with `|V| ≥ 2` and `x > 0` (delegated to
`DATG.Core.StationaryQuadratic.exists_weightBiased_stationary`). -/
theorem exists_weightBiased_stationary [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    let P := weightBiasedMarkov D x
    ∃ π : V → ℝ, (∀ i : V, 0 < π i) ∧ (∑ i : V, π i = 1) ∧
      Pᵀ *ᵥ π = π ∧ P *ᵥ (fun _ => 1) = fun _ => 1 :=
  StationaryQuadratic.exists_weightBiased_stationary hcard hSC hx

private lemma markov_pow_mulVec_ones [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (k : ℕ) :
    (P ^ k) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hP1]

private lemma markov_pow_transpose_mulVec_stat [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    {π : V → ℝ} (hPπ : Pᵀ *ᵥ π = π) (k : ℕ) :
    (P ^ k)ᵀ *ᵥ π = π := by
  rw [← pow_transpose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hPπ]

/-- Stationary in/out ratio inequality and multi-step `s`-ratio inequality for ANY strictly positive
stationary distribution `π` of `P = weightBiasedMarkov D x` (delegating the 1-step in/out ratio to
`DATG.Core.StationaryQuadratic.stationary_inOut_ratio_ge_one_of_stat`). -/
lemma stationary_inOut_ratio_ge_one_of_stat [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x π : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (hπ_pos : ∀ i : V, 0 < π i) (hπ_sum : ∑ i : V, π i = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let P := weightBiasedMarkov D x
    let s : V → ℝ := fun i => mass x (outNbhd D i)
    let t : V → ℝ := fun i => mass x (inNbhd D i)
    let z : V → ℝ := fun i => π i / (x i * s i)
    (1 ≤ ∑ i : V, π i * (t i / s i)) ∧
    ((∑ i : V, π i * (t i / s i) = 1) ↔ ∀ i j : V, D.adj i j → z j = z i) ∧
    (∀ k : ℕ, 1 ≤ ∑ i : V, ∑ j : V, π i * (P ^ k) i j * (s j / s i)) ∧
    (∀ k : ℕ, (∑ i : V, ∑ j : V, π i * (P ^ k) i j * (s j / s i) = 1) ↔
      ∀ i j : V, 0 < (P ^ k) i j → s j = s i) := by
  dsimp only
  obtain ⟨h12_le, _, h12_eq⟩ :=
    StationaryQuadratic.stationary_inOut_ratio_ge_one_of_stat hcard hSC hx hπ_pos hπ_sum hPπ
  let P := weightBiasedMarkov D x
  let s : V → ℝ := fun i => mass x (outNbhd D i)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i : V, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hP_nn : IsNonneg P := weightBiasedMarkov_isNonneg hx
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hx hO
  have hstep : ∀ (k : ℕ),
      1 ≤ ∑ i : V, ∑ j : V, π i * (P ^ k) i j * (s j / s i) ∧
      ((∑ i : V, ∑ j : V, π i * (P ^ k) i j * (s j / s i) = 1) ↔
        ∀ i j : V, 0 < (P ^ k) i j → s j = s i) := by
    intro k
    let μ : V → V → ℝ := fun i j => π i * (P ^ k) i j
    have hμ_nn : ∀ i j, 0 ≤ μ i j := fun i j => mul_nonneg (le_of_lt (hπ_pos i)) (hP_nn.pow k i j)
    have hμ_row : ∀ i, ∑ j : V, μ i j = π i := fun i => by
      dsimp only [μ]
      rw [← Finset.mul_sum]
      have h1 := congrFun (markov_pow_mulVec_ones hP1 k) i
      simp only [Matrix.mulVec, dotProduct, mul_one] at h1
      rw [h1, mul_one]
    have hμ_col : ∀ j, ∑ i : V, μ i j = π j := fun j => by
      have h1 := congrFun (markov_pow_transpose_mulVec_stat hPπ k) j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h1
      simpa only [μ, mul_comm] using h1
    have hμ_marg : ∀ i, ∑ j : V, μ i j = ∑ j : V, μ j i := fun i => (hμ_row i).trans (hμ_col i).symm
    have hμ_tot : ∑ i : V, ∑ j : V, μ i j = 1 := by simp_rw [hμ_row]; exact hπ_sum
    obtain ⟨hle, heq⟩ := stationary_ratio_ge_one_of_equal_marginals hμ_nn hμ_marg hμ_tot hs_pos
    refine ⟨hle, heq.trans ?_⟩
    exact ⟨fun h i j hpos => h i j (mul_pos (hπ_pos i) hpos),
      fun h i j hpos => h i j (pos_of_mul_pos_right hpos (le_of_lt (hπ_pos i)))⟩
  exact ⟨h12_le, h12_eq, fun k => (hstep k).1, fun k => (hstep k).2⟩

/-- **Astra #119 Eq. (12) — Weight-Biased Stationary Markov Ratio Inequality:**
For any strongly connected finite digraph `D` on `|V| ≥ 2` vertices and strictly positive vertex
weights `x > 0`, there exists a strictly positive stationary distribution `π` for the weight-biased
Markov chain `P i j = [i → j] * x j / s i` such that:
1. `1 ≤ ∑ i, π i * (t i / s i)`, with equality iff `z i = π i / (x i * s i)` is constant across arcs;
2. For every `k : ℕ`, `1 ≤ ∑ i, ∑ j, π i * (P ^ k) i j * (s j / s i)`. -/
theorem stationary_inOut_ratio_ge_one [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    let P := weightBiasedMarkov D x
    let s : V → ℝ := fun i => mass x (outNbhd D i)
    let t : V → ℝ := fun i => mass x (inNbhd D i)
    let z : (V → ℝ) → V → ℝ := fun π i => π i / (x i * s i)
    ∃ π : V → ℝ, (∀ i : V, 0 < π i) ∧ (∑ i : V, π i = 1) ∧ Pᵀ *ᵥ π = π ∧
      (1 ≤ ∑ i : V, π i * (t i / s i)) ∧
      ((∑ i : V, π i * (t i / s i) = 1) ↔ ∀ i j : V, D.adj i j → z π j = z π i) ∧
      (∀ k : ℕ, 1 ≤ ∑ i : V, ∑ j : V, π i * (P ^ k) i j * (s j / s i)) := by
  dsimp only
  obtain ⟨π, hπ_pos, hπ_sum, hPπ, _⟩ := exists_weightBiased_stationary hcard hSC hx
  obtain ⟨h1, h2, h3, _⟩ := stationary_inOut_ratio_ge_one_of_stat hcard hSC hx hπ_pos hπ_sum hPπ
  exact ⟨π, hπ_pos, hπ_sum, hPπ, h1, h2, h3⟩

/-- **Shortcut-Free Predicate (`NoShortAlternateWalk D q`, Astra #119 Eq. (11)):**
No arc `u → v` has an alternate directed walk of length `ℓ ∈ [2, q - 1]` from `u` to `v`. -/
def NoShortAlternateWalk (D : Digraph V) (q : ℕ) : Prop :=
  ∀ u v : V, D.adj u v → ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ q - 1 → ¬ ReachIn D ℓ u v

lemma noShortAlternateWalk_induce {D : Digraph V} {q : ℕ} (S : Finset V)
    (hNo : NoShortAlternateWalk D q) : NoShortAlternateWalk (D.induce S) q := by
  have hlift : ∀ {k : ℕ} {u v : {x : V // x ∈ S}},
      ReachIn (D.induce S) k u v → ReachIn D k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨w.1, huw, ih hwv⟩
  intro u v huv ℓ hℓ2 hℓq hreach
  exact hNo u.1 v.1 huv ℓ hℓ2 hℓq (hlift hreach)

/-- Stationary `m`-step walk probability `π (w 0) * ∏_{t : Fin m} P (w t) (w (t+1))`. -/
private def walkProb [Fintype V] (P : Matrix V V ℝ) (π : V → ℝ) (m : ℕ) (w : Fin (m + 1) → V) : ℝ :=
  π (w 0) * ∏ t : Fin m, P (w t.castSucc) (w t.succ)

private lemma walkProb_nonneg [Fintype V] {P : Matrix V V ℝ} {π : V → ℝ}
    (hP : IsNonneg P) (hπ : ∀ i, 0 < π i) (m : ℕ) (w : Fin (m + 1) → V) :
    0 ≤ walkProb P π m w :=
  mul_nonneg (le_of_lt (hπ (w 0))) (Finset.prod_nonneg fun _t _ => hP _ _)

private lemma walkProb_pos_iff [Fintype V] {D : Digraph V} {x π : V → ℝ}
    (hx : ∀ v, 0 < x v) (hO : ∀ v, (outNbhd D v).Nonempty) (hπ : ∀ i, 0 < π i)
    (m : ℕ) (w : Fin (m + 1) → V) :
    0 < walkProb (weightBiasedMarkov D x) π m w ↔
      ∀ t : Fin m, D.adj (w t.castSucc) (w t.succ) := by
  unfold walkProb
  have hPnn := weightBiasedMarkov_isNonneg (D := D) hx
  constructor
  · intro hpos t
    have hprod_pos : 0 < ∏ s : Fin m, weightBiasedMarkov D x (w s.castSucc) (w s.succ) :=
      pos_of_mul_pos_right hpos (le_of_lt (hπ (w 0)))
    have ht_pos : 0 < weightBiasedMarkov D x (w t.castSucc) (w t.succ) := by
      by_contra hle
      have h0 : weightBiasedMarkov D x (w t.castSucc) (w t.succ) = 0 :=
        le_antisymm (le_of_not_gt hle) (hPnn _ _)
      have hp0 : ∏ s : Fin m, weightBiasedMarkov D x (w s.castSucc) (w s.succ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) h0
      linarith
    exact (weightBiasedMarkov_pos_iff hx hO _ _).1 ht_pos
  · intro hadj
    exact mul_pos (hπ (w 0))
      (Finset.prod_pos fun t _ => (weightBiasedMarkov_pos_iff hx hO _ _).2 (hadj t))

/-- Exact marginal law of `(w 0, w k)` under the stationary `m`-step Markov walk measure. -/
private lemma walkProb_marginal_pair [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    {π : V → ℝ} (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) :
    ∀ (m : ℕ) (k : Fin (m + 1)) (F : V → V → ℝ),
      ∑ w : Fin (m + 1) → V, walkProb P π m w * F (w 0) (w k) =
        ∑ i : V, ∑ j : V, π i * (P ^ k.val) i j * F i j := by
  intro m
  induction m with
  | zero =>
    intro k F
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    let e : (Fin 1 → V) ≃ V :=
      { toFun := fun w => w 0
        invFun := fun v _ => v
        left_inv := fun w => funext fun i => by
          have : i = 0 := Fin.ext (by omega)
          rw [this]
        right_inv := fun _ => rfl }
    calc ∑ w : Fin 1 → V, walkProb P π 0 w * F (w 0) (w 0)
        = ∑ i : V, π i * F i i := by
            rw [← Equiv.sum_comp e.symm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [e, walkProb]
      _ = ∑ i : V, ∑ j : V, π i * (P ^ 0) i j * F i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [pow_zero, Matrix.one_apply]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji.symm]
            · intro h; exact (h (Finset.mem_univ i)).elim
  | succ m ih =>
    intro k F
    let e : ((Fin (m + 1) → V) × V) ≃ (Fin (m + 2) → V) :=
      { toFun := fun p => Fin.snoc (α := fun _ => V) p.1 p.2
        invFun := fun w => (fun i => w i.castSucc, w (Fin.last (m + 1)))
        left_inv := fun ⟨w0, y⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp
        right_inv := fun w => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp [Fin.snoc_castSucc] }
    have hwp : ∀ (w0 : Fin (m + 1) → V) (y : V),
        walkProb P π (m + 1) (Fin.snoc (α := fun _ => V) w0 y) =
          walkProb P π m w0 * P (w0 (Fin.last m)) y := by
      intro w0 y
      unfold walkProb
      rw [Fin.prod_univ_castSucc]
      have h0 : Fin.snoc (α := fun _ => V) w0 y 0 = w0 0 := by
        simp
      have hlast : Fin.snoc (α := fun _ => V) w0 y (Fin.last m).castSucc = w0 (Fin.last m) :=
        Fin.snoc_castSucc (α := fun _ => V) y w0 (Fin.last m)
      have hlast2 : Fin.snoc (α := fun _ => V) w0 y (Fin.last m).succ = y := by
        simp [Fin.succ_last]
      have hmid : ∀ t : Fin m,
          P (Fin.snoc (α := fun _ => V) w0 y t.castSucc.castSucc)
            (Fin.snoc (α := fun _ => V) w0 y t.castSucc.succ) =
            P (w0 t.castSucc) (w0 t.succ) := fun t => by
        have h1 : Fin.snoc (α := fun _ => V) w0 y t.castSucc.castSucc = w0 t.castSucc :=
          Fin.snoc_castSucc (α := fun _ => V) y w0 t.castSucc
        have h2 : t.castSucc.succ = t.succ.castSucc := by ext; simp
        rw [h1, h2, Fin.snoc_castSucc]
      rw [h0, hlast, hlast2, Finset.prod_congr rfl fun t _ => hmid t]
      ring
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · -- `k = Fin.last (m + 1)`
      have hrew : ∀ w0 : Fin (m + 1) → V,
          ∑ y : V, walkProb P π (m + 1) (e (w0, y)) *
              F (e (w0, y) 0) (e (w0, y) (Fin.last (m + 1))) =
            walkProb P π m w0 * (∑ y : V, P (w0 (Fin.last m)) y * F (w0 0) y) := by
        intro w0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have he : e (w0, y) = Fin.snoc (α := fun _ => V) w0 y := rfl
        rw [he, hwp w0 y]
        have h0 : Fin.snoc (α := fun _ => V) w0 y 0 = w0 0 := by
          simp
        rw [h0, Fin.snoc_last]
        ring
      rw [Finset.sum_congr rfl fun w0 _ => hrew w0]
      rw [ih (Fin.last m) (fun i u => ∑ y : V, P u y * F i y)]
      simp only [Fin.val_last, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => by ring
    · -- `k = k'.castSucc`
      have hrew : ∀ w0 : Fin (m + 1) → V,
          ∑ y : V, walkProb P π (m + 1) (e (w0, y)) *
              F (e (w0, y) 0) (e (w0, y) k'.castSucc) =
            walkProb P π m w0 * F (w0 0) (w0 k') := by
        intro w0
        have hstep1 : ∀ y : V,
            walkProb P π (m + 1) (e (w0, y)) * F (e (w0, y) 0) (e (w0, y) k'.castSucc) =
              (walkProb P π m w0 * F (w0 0) (w0 k')) * P (w0 (Fin.last m)) y := by
          intro y
          have he : e (w0, y) = Fin.snoc (α := fun _ => V) w0 y := rfl
          rw [he, hwp w0 y]
          have h0 : Fin.snoc (α := fun _ => V) w0 y 0 = w0 0 := by
            simp
          rw [h0, Fin.snoc_castSucc]
          ring
        rw [Finset.sum_congr rfl fun y _ => hstep1 y, ← Finset.mul_sum]
        have hsum1 := congrFun hP1 (w0 (Fin.last m))
        simp only [Matrix.mulVec, dotProduct, mul_one] at hsum1
        rw [hsum1, mul_one]
      rw [Finset.sum_congr rfl fun w0 _ => hrew w0]
      simpa only [Fin.val_castSucc] using ih k' F

private lemma walkProb_marginal_zero [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    {π : V → ℝ} (hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (m : ℕ) (f : V → ℝ) :
    ∑ w : Fin (m + 1) → V, walkProb P π m w * f (w 0) = ∑ i : V, π i * f i := by
  have h := walkProb_marginal_pair (π := π) hP1 m 0 (fun i _ => f i)
  simpa only [Fin.val_zero, pow_zero] using h.trans (Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact (h (Finset.mem_univ i)).elim)

/-- Helper: extract a `ReachIn D (b - a)` walk between `w a` and `w b` along any valid walk `w`. -/
private lemma walk_reachIn_sub {D : Digraph V} {m : ℕ} {w : Fin (m + 1) → V}
    (hw : ∀ t : Fin m, D.adj (w t.castSucc) (w t.succ))
    {a b : Fin (m + 1)} (hab : a.val ≤ b.val) :
    ReachIn D (b.val - a.val) (w a) (w b) := by
  suffices ∀ d : ℕ, ∀ (a : Fin (m + 1)) (h : a.val + d ≤ m),
      ReachIn D d (w a) (w ⟨a.val + d, by omega⟩) by
    have h1 := this (b.val - a.val) a (by omega)
    have hfin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := by
      ext; dsimp; omega
    rwa [hfin] at h1
  intro d
  induction d with
  | zero =>
    intro a _
    change w a = w ⟨a.val + 0, _⟩
    rfl
  | succ d ih =>
    intro a h
    have h1 : (⟨a.val, by omega⟩ : Fin m).castSucc = a := Fin.ext rfl
    have h2 : (⟨a.val, by omega⟩ : Fin m).succ = ⟨a.val + 1, by omega⟩ := Fin.ext rfl
    have hadj : D.adj (w a) (w ⟨a.val + 1, by omega⟩) := by
      simpa only [h1, h2] using hw ⟨a.val, by omega⟩
    have hrest := ih ⟨a.val + 1, by omega⟩ (by dsimp; omega)
    have hfin : (⟨a.val + 1 + d, by omega⟩ : Fin (m + 1)) = ⟨a.val + (d + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [hfin] at hrest
    exact ⟨w ⟨a.val + 1, by omega⟩, hadj, hrest⟩

/-- Core stationary-walk inequality (Astra #119 Eq. (13)) on a strongly connected shortcut-free
`QFree(q)` digraph (`q ≥ 2`, `|V| ≥ 2`, `x > 0`), keeping the exact walk-coverage gap for rigidity! -/
private lemma shortcutFree_strong_stationary_core [Fintype V] [DecidableEq V] {D : Digraph V}
    {q : ℕ} (hq : 2 ≤ q) (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    (hQ : GaloisResidual.QFree D q) (hNo : NoShortAlternateWalk D q)
    {x π : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (hπ_pos : ∀ i : V, 0 < π i) (hπ_sum : ∑ i : V, π i = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let P := weightBiasedMarkov D x
    let s : V → ℝ := fun i => mass x (outNbhd D i)
    let t : V → ℝ := fun i => mass x (inNbhd D i)
    let W : ℝ := mass x Finset.univ
    (∀ w : Fin (q - 2 + 1) → V, (∀ r : Fin (q - 2), D.adj (w r.castSucc) (w r.succ)) →
      (Pairwise fun a b : Fin (q - 2 + 1) => Disjoint (outNbhd D (w a)) (outNbhd D (w b))) ∧
      (∀ k : Fin (q - 2 + 1), Disjoint (outNbhd D (w k)) (insert (w 0) (inNbhd D (w 0)))) ∧
      x (w 0) + t (w 0) + ∑ k : Fin (q - 2 + 1), s (w k) ≤ W) ∧
    (0 ≤ ∑ i : V, π i * ((W - x i - (q : ℝ) * s i) / s i)) ∧
    ((∀ i : V, W ≤ x i + (q : ℝ) * s i) →
      (∀ i : V, x i + (q : ℝ) * s i = W) ∧
      (∑ i : V, π i * (t i / s i) = 1) ∧
      (∀ k : Fin (q - 2 + 1), ∑ i : V, ∑ j : V, π i * (P ^ k.val) i j * (s j / s i) = 1) ∧
      (∀ w : Fin (q - 2 + 1) → V, (∀ r : Fin (q - 2), D.adj (w r.castSucc) (w r.succ)) →
        x (w 0) + t (w 0) + ∑ k : Fin (q - 2 + 1), s (w k) = W)) := by
  dsimp only
  let P := weightBiasedMarkov D x
  let s : V → ℝ := fun i => mass x (outNbhd D i)
  let t : V → ℝ := fun i => mass x (inNbhd D i)
  let W : ℝ := mass x Finset.univ
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i : V, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hP_nn : IsNonneg P := weightBiasedMarkov_isNonneg hx
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hx hO
  -- Pointwise disjointness & coverage inequality along every valid walk `w : Fin (q - 2 + 1) → V`
  have hwalk_disj : ∀ w : Fin (q - 2 + 1) → V,
      (∀ r : Fin (q - 2), D.adj (w r.castSucc) (w r.succ)) →
      (Pairwise fun a b : Fin (q - 2 + 1) => Disjoint (outNbhd D (w a)) (outNbhd D (w b))) ∧
      (∀ k : Fin (q - 2 + 1), Disjoint (outNbhd D (w k)) (insert (w 0) (inNbhd D (w 0)))) ∧
      x (w 0) + t (w 0) + ∑ k : Fin (q - 2 + 1), s (w k) ≤ W := by
    intro w hw
    have hpw : Pairwise fun a b : Fin (q - 2 + 1) => Disjoint (outNbhd D (w a)) (outNbhd D (w b)) := by
      have haux : ∀ a b : Fin (q - 2 + 1), a.val < b.val →
          Disjoint (outNbhd D (w a)) (outNbhd D (w b)) := by
        intro a b hlt
        rw [Finset.disjoint_left]
        intro z hza hzb
        have hr : ReachIn D (b.val - a.val) (w a) (w b) := walk_reachIn_sub hw (le_of_lt hlt)
        have hreach : ReachIn D (b.val - a.val + 1) (w a) z :=
          reachIn_trans hr ⟨z, mem_outNbhd.1 hzb, rfl⟩
        exact hNo (w a) z (mem_outNbhd.1 hza) (b.val - a.val + 1) (by omega) (by omega) hreach
      intro a b hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact haux a b hlt
      · exact (haux b a hgt).symm
    have hmiss : ∀ k : Fin (q - 2 + 1), Disjoint (outNbhd D (w k)) (insert (w 0) (inNbhd D (w 0))) := by
      intro k
      rw [Finset.disjoint_left]
      intro z hzk hz0
      have hr : ReachIn D k.val (w 0) (w k) := by
        have := walk_reachIn_sub hw (a := 0) (b := k) (Nat.zero_le k.val)
        simpa using this
      have hreach1 : ReachIn D (k.val + 1) (w 0) z :=
        reachIn_trans hr ⟨z, mem_outNbhd.1 hzk, rfl⟩
      rcases Finset.mem_insert.1 hz0 with rfl | hzin
      · exact hQ (k.val + 1) (by omega) (by omega) ⟨w 0, hreach1⟩
      · have hreach2 : ReachIn D (k.val + 1 + 1) (w 0) (w 0) :=
          reachIn_trans hreach1 ⟨w 0, mem_inNbhd.1 hzin, rfl⟩
        exact hQ (k.val + 1 + 1) (by omega) (by omega) ⟨w 0, hreach2⟩
    have hcov : x (w 0) + t (w 0) + ∑ k : Fin (q - 2 + 1), s (w k) ≤ W := by
      let U1 : Finset V := insert (w 0) (inNbhd D (w 0))
      let U2 : Finset V := Finset.univ.biUnion fun k : Fin (q - 2 + 1) => outNbhd D (w k)
      have hdisj12 : Disjoint U1 U2 := by
        rw [Finset.disjoint_right]
        intro z hz2 hz1
        rcases Finset.mem_biUnion.1 hz2 with ⟨k, _, hzk⟩
        exact Finset.disjoint_left.1 (hmiss k) hzk hz1
      have h1 : mass x U1 = x (w 0) + t (w 0) := by
        have hnot : w 0 ∉ inNbhd D (w 0) := by simp [mem_inNbhd, D.loopless]
        unfold U1 t mass
        rw [Finset.sum_insert hnot]
      have h2 : mass x U2 = ∑ k : Fin (q - 2 + 1), s (w k) := by
        unfold U2 s mass
        rw [Finset.sum_biUnion fun a _ b _ hab => hpw hab]
      have hle : mass x (U1 ∪ U2) ≤ W :=
        mass_mono (fun v => le_of_lt (hx v)) (Finset.subset_univ _)
      unfold mass at hle
      rw [Finset.sum_union hdisj12] at hle
      change mass x U1 + mass x U2 ≤ W at hle
      linarith
    exact ⟨hpw, hmiss, hcov⟩
  -- Stationary expectation over `w : Fin (q - 2 + 1) → V`
  let gapW : (Fin (q - 2 + 1) → V) → ℝ := fun w =>
    (W - x (w 0) - t (w 0) - ∑ k : Fin (q - 2 + 1), s (w k)) / s (w 0)
  have hterm_nn : ∀ w : Fin (q - 2 + 1) → V, 0 ≤ walkProb P π (q - 2) w * gapW w := by
    intro w
    rcases eq_or_lt_of_le (walkProb_nonneg hP_nn hπ_pos (q - 2) w) with h0 | hpos
    · rw [← h0, zero_mul]
    · have hw := (walkProb_pos_iff hx hO hπ_pos (q - 2) w).1 hpos
      have hcov := (hwalk_disj w hw).2.2
      exact mul_nonneg (le_of_lt hpos) (div_nonneg (by linarith) (le_of_lt (hs_pos (w 0))))
  have hE_gapW_nn : 0 ≤ ∑ w : Fin (q - 2 + 1) → V, walkProb P π (q - 2) w * gapW w :=
    Finset.sum_nonneg fun w _ => hterm_nn w
  -- Evaluate `∑ w, walkProb w * gapW w` via exact marginals!
  have hE_eval :
      ∑ w : Fin (q - 2 + 1) → V, walkProb P π (q - 2) w * gapW w =
        (∑ i : V, π i * ((W - x i - (q : ℝ) * s i) / s i)) -
        ((∑ i : V, π i * (t i / s i)) - 1) -
        ∑ k : Fin (q - 2 + 1), ((∑ i : V, ∑ j : V, π i * (P ^ k.val) i j * (s j / s i)) - 1) := by
    have hsplit : ∀ w : Fin (q - 2 + 1) → V,
        walkProb P π (q - 2) w * gapW w =
          walkProb P π (q - 2) w * ((W - x (w 0)) / s (w 0)) -
          walkProb P π (q - 2) w * (t (w 0) / s (w 0)) -
          ∑ k : Fin (q - 2 + 1), walkProb P π (q - 2) w * (s (w k) / s (w 0)) := by
      intro w
      dsimp only [gapW]
      rw [sub_div, sub_div, Finset.sum_div, mul_sub, mul_sub, Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [walkProb_marginal_zero hP1 (q - 2) (fun i => (W - x i) / s i),
        walkProb_marginal_zero hP1 (q - 2) (fun i => t i / s i),
        Finset.sum_comm]
    have hmarg_k : ∀ k : Fin (q - 2 + 1),
        ∑ w : Fin (q - 2 + 1) → V, walkProb P π (q - 2) w * (s (w k) / s (w 0)) =
          ∑ i : V, ∑ j : V, π i * (P ^ k.val) i j * (s j / s i) := fun k =>
      walkProb_marginal_pair (π := π) hP1 (q - 2) k (fun i j => s j / s i)
    simp_rw [hmarg_k]
    have hcard_fin : ((Fintype.card (Fin (q - 2 + 1)) : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Fintype.card_fin]
      have hnat : (q - 2 + 1 : ℕ) + 1 = q := by omega
      have hcast : ((q - 2 + 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hnat
      linarith
    have hsum_one : ∑ _k : Fin (q - 2 + 1), (1 : ℝ) = (q : ℝ) - 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact hcard_fin
    have hrew_main :
        ∑ i : V, π i * ((W - x i - (q : ℝ) * s i) / s i) =
          (∑ i : V, π i * ((W - x i) / s i)) - (q : ℝ) := by
      have hpt : ∀ i : V,
          π i * ((W - x i - (q : ℝ) * s i) / s i) =
            π i * ((W - x i) / s i) - (q : ℝ) * π i := fun i => by
        have hsi : s i ≠ 0 := ne_of_gt (hs_pos i)
        field_simp [hsi]
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ_sum, mul_one]
    rw [hrew_main, hsum_one]
    ring
  obtain ⟨hJt, _, hJk, _⟩ := stationary_inOut_ratio_ge_one_of_stat hcard hSC hx hπ_pos hπ_sum hPπ
  have hJk_sum : 0 ≤ ∑ k : Fin (q - 2 + 1),
      ((∑ i : V, ∑ j : V, π i * (P ^ k.val) i j * (s j / s i)) - 1) :=
    Finset.sum_nonneg fun k _ => sub_nonneg.2 (hJk k.val)
  have hmain_nn : 0 ≤ ∑ i : V, π i * ((W - x i - (q : ℝ) * s i) / s i) := by
    linarith
  refine ⟨hwalk_disj, hmain_nn, ?_⟩
  intro hge
  have hle0 : ∑ i : V, π i * ((W - x i - (q : ℝ) * s i) / s i) ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hπ_pos i))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hge i]) (le_of_lt (hs_pos i)))
  have hmain0 : ∑ i : V, π i * ((W - x i - (q : ℝ) * s i) / s i) = 0 :=
    le_antisymm hle0 hmain_nn
  have hrow_eq : ∀ i : V, x i + (q : ℝ) * s i = W := by
    intro i
    have hneg0 : ∑ j : V, π j * ((x j + (q : ℝ) * s j - W) / s j) = 0 := by
      have h1 : ∀ j : V, π j * ((x j + (q : ℝ) * s j - W) / s j) =
          -(π j * ((W - x j - (q : ℝ) * s j) / s j)) := fun j => by ring
      simp_rw [h1, Finset.sum_neg_distrib, hmain0, neg_zero]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (le_of_lt (hπ_pos j))
        (div_nonneg (by linarith [hge j]) (le_of_lt (hs_pos j))))).1 hneg0 i (Finset.mem_univ i)
    have hdiv0 : (x i + (q : ℝ) * s i - W) / s i = 0 :=
      (mul_eq_zero.1 hterm0).resolve_left (ne_of_gt (hπ_pos i))
    have hnum0 : x i + (q : ℝ) * s i - W = 0 :=
      (div_eq_zero_iff.1 hdiv0).resolve_right (ne_of_gt (hs_pos i))
    linarith
  have hJt_eq : ∑ i : V, π i * (t i / s i) = 1 := by linarith
  have hJk_sum0 : ∑ k : Fin (q - 2 + 1),
      ((∑ i : V, ∑ j : V, π i * (P ^ k.val) i j * (s j / s i)) - 1) = 0 := by linarith
  have hJk_eq : ∀ k : Fin (q - 2 + 1),
      ∑ i : V, ∑ j : V, π i * (P ^ k.val) i j * (s j / s i) = 1 := by
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.2 (hJk r.val))).1
      hJk_sum0 k (Finset.mem_univ _)
    exact sub_eq_zero.1 hk
  have hE0 : ∑ w : Fin (q - 2 + 1) → V, walkProb P π (q - 2) w * gapW w = 0 := by linarith
  have hwalk_eq : ∀ w : Fin (q - 2 + 1) → V,
      (∀ r : Fin (q - 2), D.adj (w r.castSucc) (w r.succ)) →
      x (w 0) + t (w 0) + ∑ k : Fin (q - 2 + 1), s (w k) = W := by
    intro w hw
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hterm_nn u)).1 hE0 w (Finset.mem_univ _)
    have hwp_pos : 0 < walkProb P π (q - 2) w :=
      (walkProb_pos_iff hx hO hπ_pos (q - 2) w).2 hw
    have hgap0 : gapW w = 0 := (mul_eq_zero.1 hterm0).resolve_left (ne_of_gt hwp_pos)
    have hnum0 : W - x (w 0) - t (w 0) - ∑ k : Fin (q - 2 + 1), s (w k) = 0 :=
      (div_eq_zero_iff.1 hgap0).resolve_right (ne_of_gt (hs_pos (w 0)))
    linarith
  exact ⟨hrow_eq, hJt_eq, hJk_eq, hwalk_eq⟩

/-- **Astra #119 Theorem 11 (Exact Shortcut-Free All-`q` Hereditary Weighted `CH(q)`):**
For ALL `q ≥ 2`, every finite `QFree(q)` digraph with no short alternate walk (`NoShortAlternateWalk D q`,
i.e., `A ∘ A^ℓ = 0` for `2 ≤ ℓ ≤ q - 1`) satisfies BOTH `HereditaryWeightedCH D q` and (when
nonempty) `WeightedCH D q`. -/
theorem shortcutFree_hereditary_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q)
    (hQ : GaloisResidual.QFree D q) (hNo : NoShortAlternateWalk D q) :
    HereditaryWeightedCH D q ∧ (Nonempty V → WeightedCH D q) := by
  have hhered : HereditaryWeightedCH D q := by
    by_contra hfail
    obtain ⟨S, hSne, hminS⟩ := exists_minimal_support_of_not_hereditary hfail
    have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
    obtain ⟨hcard, hSC, hO, _⟩ := minimal_failure_strong_and_card_ge_two hminS
    obtain ⟨x, hx0, hxgt⟩ := (hasStrictPosWitness_sub_allOnes_iff (chLoadMat (D.induce S) q)).1 hminS.1
    have hx_pos : ∀ v, 0 < x v := minimal_support_witness_pos hminS hx0 (fun i => by
      rw [chSignedMat, sub_allOnes_mulVec]; linarith [hxgt i])
    obtain ⟨π, hπ_pos, hπ_sum, hPπ, _⟩ := exists_weightBiased_stationary hcard hSC hx_pos
    have hE := (shortcutFree_strong_stationary_core hq hcard hSC (qFree_induce' D S hQ)
      (noShortAlternateWalk_induce S hNo) hx_pos hπ_pos hπ_sum hPπ).2.1
    have hneg : ∑ i : {x : V // x ∈ S},
        π i * ((mass x Finset.univ - x i - (q : ℝ) * mass x (outNbhd (D.induce S) i)) /
          mass x (outNbhd (D.induce S) i)) < 0 := by
      calc ∑ i : {x : V // x ∈ S},
            π i * ((mass x Finset.univ - x i - (q : ℝ) * mass x (outNbhd (D.induce S) i)) /
              mass x (outNbhd (D.induce S) i))
          < ∑ _i : {x : V // x ∈ S}, (0 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
            have hsi : 0 < mass x (outNbhd (D.induce S) i) :=
              Finset.sum_pos (fun u _ => hx_pos u) (hO i)
            have hrow := hxgt i
            rw [chLoadMat_mulVec] at hrow
            have hnum : mass x Finset.univ - x i - (q : ℝ) * mass x (outNbhd (D.induce S) i) < 0 := by
              change mass x Finset.univ < _ at hrow; linarith
            exact mul_neg_of_pos_of_neg (hπ_pos i) (div_neg_of_neg_of_pos hnum hsi)
        _ = 0 := by simp
    linarith
  exact ⟨hhered, fun _ => weightedCH_of_hereditary hhered⟩

/-- Helper: extract a finite vertex sequence `Fin (k + 1) → V` realizing `ReachIn D k u v`. -/
private lemma exists_walkFun_of_reachIn {D : Digraph V} :
    ∀ {k : ℕ} {u v : V}, ReachIn D k u v →
      ∃ w : Fin (k + 1) → V, w 0 = u ∧ w (Fin.last k) = v ∧
        ∀ t : Fin k, D.adj (w t.castSucc) (w t.succ)
  | 0, u, v, h => by
    change u = v at h
    subst h
    exact ⟨fun _ => u, rfl, rfl, fun t => Fin.elim0 t⟩
  | k + 1, u, v, ⟨z, huz, hzv⟩ => by
    obtain ⟨w, hw0, hwlast, hsteps⟩ := exists_walkFun_of_reachIn hzv
    refine ⟨Fin.cons u w, rfl, ?_, fun t => ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hwlast
    · refine Fin.cases ?_ (fun s => ?_) t
      · simpa [hw0] using huz
      · simpa using hsteps s

/-- **Astra #119 Theorem 11 Corollary 1 (Undirected Girth `> q` Implies Hereditary Weighted `CH(q)`):**
Every orientation (`IsOriented D`) of a graph with undirected girth `> q` (`UndirGirthGt (undirGraph D) q`)
satisfies `QFree D q`, `NoShortAlternateWalk D q`, `HereditaryWeightedCH D q`, and (when nonempty)
`WeightedCH D q` for ALL `q ≥ 2`. -/
theorem undirGirth_gt_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hor : IsOriented D)
    (hgirth : UndirGirthGt (undirGraph D) q) :
    GaloisResidual.QFree D q ∧ NoShortAlternateWalk D q ∧
      HereditaryWeightedCH D q ∧ (Nonempty V → WeightedCH D q) := by
  -- First prove `QFree D q`: a shortest directed closed walk of length `m ∈ [1, q]` is a simple
  -- undirected cycle of length `m ∈ [3, q]`.
  have hQ : GaloisResidual.QFree D q := by
    by_contra hnot
    unfold GaloisResidual.QFree at hnot
    push Not at hnot
    have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ q ∧ HasCycleOfLen D m := by
      rcases hnot with ⟨m, hm1, hmq, hcyc⟩
      exact ⟨m, hm1, hmq, hcyc⟩
    set m₀ : ℕ := Nat.find hex
    have hm₀ : 1 ≤ m₀ ∧ m₀ ≤ q ∧ HasCycleOfLen D m₀ := Nat.find_spec hex
    have hm₀_min : ∀ m < m₀, ¬ (1 ≤ m ∧ m ≤ q ∧ HasCycleOfLen D m) := fun m hm =>
      Nat.find_min hex hm
    have hm₀_ge3 : 3 ≤ m₀ := by
      by_contra hlt
      have hcases : m₀ = 1 ∨ m₀ = 2 := by omega
      rcases hcases with h1 | h2
      · rcases hm₀.2.2 with ⟨v, hcyc⟩
        rw [h1] at hcyc
        rcases hcyc with ⟨w, hvw, hweq⟩
        change w = v at hweq
        exact D.loopless v (hweq ▸ hvw)
      · rcases hm₀.2.2 with ⟨v, hcyc⟩
        rw [h2] at hcyc
        rcases hcyc with ⟨w, hvw, ⟨z, hwz, hzeq⟩⟩
        change z = v at hzeq
        exact hor v w hvw (hzeq ▸ hwz)
    rcases hm₀.2.2 with ⟨v, hcyc⟩
    obtain ⟨w, hw0, hwlast, hsteps⟩ := exists_walkFun_of_reachIn hcyc
    let φFun : Fin m₀ → V := fun i => w i.castSucc
    have hinj : Function.Injective φFun := by
      have haux : ∀ a b : Fin m₀, a.val < b.val → φFun a ≠ φFun b := by
        intro a b hlt hab
        have hr : ReachIn D (b.val - a.val) (w a.castSucc) (w b.castSucc) :=
          walk_reachIn_sub hsteps (a := a.castSucc) (b := b.castSucc) (le_of_lt hlt)
        change w a.castSucc = w b.castSucc at hab
        rw [← hab] at hr
        exact hm₀_min (b.val - a.val) (by omega) ⟨by omega, by omega, ⟨w a.castSucc, hr⟩⟩
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact haux a b hlt hab
      · exact haux b a hgt hab.symm
    apply hgirth m₀ hm₀_ge3 hm₀.2.1
    refine ⟨hm₀_ge3, ⟨φFun, hinj⟩, fun i => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk, φFun]
    by_cases hlast : i.val + 1 = m₀
    · have hmod : (i.val + 1) % m₀ = 0 := by rw [hlast, Nat.mod_self]
      have hfin0 : (⟨(i.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩ : Fin m₀).castSucc = 0 := by
        ext; exact hmod
      have hi_succ : i.succ = Fin.last m₀ := by ext; simp [hlast]
      rw [hfin0, hw0, ← hwlast, ← hi_succ]
      exact Or.inl (hsteps i)
    · have hlt : i.val + 1 < m₀ := by omega
      have hmod : (i.val + 1) % m₀ = i.val + 1 := Nat.mod_eq_of_lt hlt
      have hfin : (⟨(i.val + 1) % m₀, Nat.mod_lt _ (by omega)⟩ : Fin m₀).castSucc = i.succ := by
        ext; simp [hmod]
      rw [hfin]
      exact Or.inl (hsteps i)
  -- Next prove `NoShortAlternateWalk D q`: any walk `u ⇝ v` of length `ℓ ∈ [2, q - 1]` parallel to
  -- `u → v` is automatically simple under `QFree D q`, forming an undirected `(ℓ + 1)`-cycle!
  have hNo : NoShortAlternateWalk D q := by
    intro u v huv ℓ hℓ2 hℓq hreach
    have huv_ne : u ≠ v := fun h => D.loopless u (h ▸ huv)
    obtain ⟨w, hw0, hwlast, hsteps⟩ := exists_walkFun_of_reachIn hreach
    have hinj : Function.Injective w := by
      have haux : ∀ a b : Fin (ℓ + 1), a.val < b.val → w a ≠ w b := by
        intro a b hlt hab
        have hr : ReachIn D (b.val - a.val) (w a) (w b) := walk_reachIn_sub hsteps (le_of_lt hlt)
        rw [← hab] at hr
        exact hQ (b.val - a.val) (by omega) (by omega) ⟨w a, hr⟩
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact haux a b hlt hab
      · exact haux b a hgt hab.symm
    apply hgirth (ℓ + 1) (by omega) (by omega)
    refine ⟨by omega, ⟨w, hinj⟩, fun i => ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    by_cases hlast : i.val = ℓ
    · have hi : i = Fin.last ℓ := Fin.ext hlast
      have hmod : (i.val + 1) % (ℓ + 1) = 0 := by rw [hlast, Nat.mod_self]
      have hfin0 : (⟨(i.val + 1) % (ℓ + 1), Nat.mod_lt _ (by omega)⟩ : Fin (ℓ + 1)) = 0 :=
        Fin.ext hmod
      rw [hfin0, hi, hwlast, hw0]
      exact Or.inr huv
    · have hlt : i.val < ℓ := by omega
      have hmod : (i.val + 1) % (ℓ + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      let i' : Fin ℓ := ⟨i.val, hlt⟩
      have h1 : i = i'.castSucc := by ext; rfl
      have h2 : (⟨(i.val + 1) % (ℓ + 1), Nat.mod_lt _ (by omega)⟩ : Fin (ℓ + 1)) = i'.succ := by
        ext; simp [i', hmod]
      rw [h2, h1]
      exact Or.inl (hsteps i')
  obtain ⟨hH, hW⟩ := shortcutFree_hereditary_weighted_ch hq hQ hNo
  exact ⟨hQ, hNo, hH, hW⟩

/-- **Astra #119 Theorem 11 Corollary 2 (Transitive-Triangle-Free `QFree(3)` Exact Weighted `CH(3)`):**
Every `QFree(3)` digraph with no transitive triangle (`¬ (D.adj u v ∧ D.adj v w ∧ D.adj u w)`)
satisfies `HereditaryWeightedCH D 3` (and `WeightedCH D 3` when nonempty). -/
theorem transitiveTriangleFree_weighted_ch3 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    (hTTF : ∀ u v w : V, ¬ (D.adj u v ∧ D.adj v w ∧ D.adj u w)) :
    HereditaryWeightedCH D 3 ∧ (Nonempty V → WeightedCH D 3) := by
  have hNo : NoShortAlternateWalk D 3 := by
    intro u w huw ℓ hℓ2 hℓ3 hreach
    have hℓ : ℓ = 2 := by omega
    subst hℓ
    rcases hreach with ⟨v, huv, ⟨z, hvz, rfl⟩⟩
    exact hTTF u v z ⟨huv, hvz, huw⟩
  exact shortcutFree_hereditary_weighted_ch (by omega) hQ hNo

/-- Helper: extending a vertex backwards along a strongly connected digraph (`|V| ≥ 2`) to build a
directed walk of any given length `m` ending at `v`. -/
private lemma exists_backward_walk [Fintype V] {D : Digraph V}
    (hI : ∀ u : V, (inNbhd D u).Nonempty) :
    ∀ (m : ℕ) (v : V),
      ∃ p : Fin (m + 1) → V, p (Fin.last m) = v ∧
        ∀ t : Fin m, D.adj (p t.castSucc) (p t.succ)
  | 0, v => ⟨fun _ => v, rfl, fun t => Fin.elim0 t⟩
  | m + 1, v => by
    obtain ⟨u, hu⟩ := hI v
    obtain ⟨p, hplast, hpsteps⟩ := exists_backward_walk hI m u
    refine ⟨Fin.snoc (α := fun _ => V) p v, by simp, fun t => ?_⟩
    refine Fin.lastCases ?_ (fun s => ?_) t
    · have h1 : Fin.snoc (α := fun _ => V) p v (Fin.last m).castSucc = p (Fin.last m) :=
        Fin.snoc_castSucc (α := fun _ => V) v p (Fin.last m)
      have h2 : Fin.snoc (α := fun _ => V) p v (Fin.last m).succ = v := by
        simp [Fin.succ_last]
      rw [h1, h2, hplast]
      exact mem_inNbhd.1 hu
    · have h1 : Fin.snoc (α := fun _ => V) p v s.castSucc.castSucc = p s.castSucc :=
        Fin.snoc_castSucc (α := fun _ => V) v p s.castSucc
      have h2 : s.castSucc.succ = s.succ.castSucc := by ext; simp
      rw [h1, h2, Fin.snoc_castSucc]
      exact hpsteps s

/-- **Astra #119 Theorem 11 (Exact Equality Rigidity, all `q ≥ 3`):**
For `q ≥ 3` on any nontrivial strongly connected `QFree(q)` + `NoShortAlternateWalk(q)` digraph
with strictly positive weights `x > 0`, equality `∀ i, W ≤ x i + q * x(O_i)` forces:
1. Constant weights `∀ u v, x u = x v`;
2. `Fintype.card V = q + 1`;
3. `∀ v, outDeg D v = 1 ∧ inDeg D v = 1` (a uniformly weighted directed `(q + 1)`-cycle)! -/
theorem shortcutFree_weighted_ch_equality_rigidity [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 3 ≤ q) (hcard : 2 ≤ Fintype.card V)
    (hSC : D.IsStronglyConnected) (hQ : GaloisResidual.QFree D q)
    (hNo : NoShortAlternateWalk D q)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (heq : ∀ i : V, mass x Finset.univ ≤ x i + (q : ℝ) * mass x (outNbhd D i)) :
    (∀ u v : V, x u = x v) ∧
    Fintype.card V = q + 1 ∧
    ∀ v : V, DirectedConnectivity.outDeg D v = 1 ∧ DirectedConnectivity.inDeg D v = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hO, hI⟩ := strong_card_ge_two_nbhd_nonempty hcard hSC
  obtain ⟨π, hπ_pos, hπ_sum, hPπ, _⟩ := exists_weightBiased_stationary hcard hSC hx
  obtain ⟨hwalk_disj, _, htight⟩ :=
    shortcutFree_strong_stationary_core (by omega) hcard hSC hQ hNo hx hπ_pos hπ_sum hPπ
  obtain ⟨hrow_eq, hJt_eq, hJk_eq, hwalk_eq⟩ := htight heq
  obtain ⟨_, hJt_iff, _, hJk_iff⟩ :=
    stationary_inOut_ratio_ge_one_of_stat hcard hSC hx hπ_pos hπ_sum hPπ
  let s : V → ℝ := fun i => mass x (outNbhd D i)
  -- Helper: any function constant along directed arcs is globally constant by strong connectivity
  have hconst_of_arc : ∀ f : V → ℝ, (∀ a b : V, D.adj a b → f b = f a) → ∀ u v : V, f u = f v := by
    intro f hf u v
    have hreach := hSC u v
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a b hab _ ih => rw [← ih, hf a b hab]
  -- 1. `k = 1 < q - 2 + 1` (`q ≥ 3`) makes `s` constant, hence `x` constant!
  have hs_arc : ∀ a b : V, D.adj a b → s b = s a := by
    have hk1 : (1 : ℕ) < q - 2 + 1 := by omega
    have h1 := (hJk_iff 1).1 (hJk_eq ⟨1, hk1⟩)
    intro a b hab
    exact h1 a b (by simpa [pow_one] using (weightBiasedMarkov_pos_iff hx hO a b).2 hab)
  have hs_const : ∀ u v : V, s u = s v := hconst_of_arc s hs_arc
  have hx_const : ∀ u v : V, x u = x v := by
    intro u v
    have hu := hrow_eq u
    have hv := hrow_eq v
    have hsuv := hs_const u v
    dsimp only [s] at hsuv
    dsimp only at hu hv
    rw [hsuv] at hu
    linarith
  -- 2. Constant `z` makes `π` constant; uniform `x` and `π` make `outDeg` and `inDeg` constant `r`!
  have hz_const : ∀ u v : V, π u / (x u * s u) = π v / (x v * s v) :=
    hconst_of_arc (fun i => π i / (x i * s i)) (hJt_iff.1 hJt_eq)
  have hπ_const : ∀ u v : V, π u = π v := by
    intro u v
    have hz := hz_const u v
    have hxu := hx_const u v
    have hsu := hs_const u v
    have hden_pos : 0 < x v * s v := mul_pos (hx v) (Finset.sum_pos (fun a _ => hx a) (hO v))
    rw [hxu, hsu] at hz
    exact (div_left_inj' (ne_of_gt hden_pos)).1 hz
  let v₀ : V := Classical.arbitrary V
  set c : ℝ := x v₀
  have hc_pos : 0 < c := hx v₀
  have hs_eq_deg : ∀ v : V, s v = c * ((outNbhd D v).card : ℝ) := by
    intro v
    dsimp only [s, mass]
    have h1 : ∑ u ∈ outNbhd D v, x u = ∑ _u ∈ outNbhd D v, c :=
      Finset.sum_congr rfl fun u _ => hx_const u v₀
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  set r : ℕ := (outNbhd D v₀).card
  have hr_pos : 1 ≤ r := Finset.card_pos.2 (hO v₀)
  have hout_const : ∀ v : V, (outNbhd D v).card = r := by
    intro v
    have h1 := hs_const v v₀
    rw [hs_eq_deg v, hs_eq_deg v₀] at h1
    have h2 : ((outNbhd D v).card : ℝ) = (r : ℝ) := mul_left_cancel₀ (ne_of_gt hc_pos) h1
    exact_mod_cast h2
  have hin_const : ∀ v : V, (inNbhd D v).card = r := by
    intro v
    have hstat := congrFun hPπ v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov,
      StationaryQuadratic.weightBiasedMarkov, StationaryQuadratic.outMass, Matrix.of_apply] at hstat
    have hin_filt : inNbhd D v = Finset.univ.filter fun u => D.adj u v := by
      ext u; simp [mem_inNbhd]
    have hsum : ∑ u : V, (if D.adj u v then x v / mass x (outNbhd D u) else 0) * π u =
        π v * ((inNbhd D v).card : ℝ) / (r : ℝ) := by
      have hterm : ∀ u : V,
          (if D.adj u v then x v / mass x (outNbhd D u) else 0) * π u =
            if D.adj u v then π v / (r : ℝ) else 0 := by
        intro u
        split_ifs with huv
        · have hxu : x v = c := hx_const v v₀
          have hsu : mass x (outNbhd D u) = c * (r : ℝ) := by
            simpa [s, hout_const u] using hs_eq_deg u
          have hπu : π u = π v := hπ_const u v
          rw [hxu, hsu, hπu]
          have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          field_simp [ne_of_gt hc_pos, hr_ne]
        · ring
      simp_rw [hterm]
      rw [← Finset.sum_filter, ← hin_filt, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum] at hstat
    have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hmul : π v * ((inNbhd D v).card : ℝ) = π v * (r : ℝ) := by
      have := (div_eq_iff (ne_of_gt hr_posR)).1 hstat
      linarith
    have hcast : ((inNbhd D v).card : ℝ) = (r : ℝ) := mul_left_cancel₀ (ne_of_gt (hπ_pos v)) hmul
    exact_mod_cast hcast
  have hcard_eq : Fintype.card V = q * r + 1 := by
    have hrow0 := hrow_eq v₀
    dsimp only at hrow0
    have hW : mass x Finset.univ = c * (Fintype.card V : ℝ) := by
      unfold mass
      have h1 : ∑ u : V, x u = ∑ _u : V, c := Finset.sum_congr rfl fun u _ => hx_const u v₀
      rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hs0 : mass x (outNbhd D v₀) = c * (r : ℝ) := hs_eq_deg v₀
    rw [hW, hs0] at hrow0
    have hcast : (Fintype.card V : ℝ) = ((q * r + 1 : ℕ) : ℝ) := by
      have h1 : c * (Fintype.card V : ℝ) = c * ((q : ℝ) * (r : ℝ) + 1) := by
        change c + (q : ℝ) * (c * (r : ℝ)) = c * (Fintype.card V : ℝ) at hrow0
        linarith
      have h2 := mul_left_cancel₀ (ne_of_gt hc_pos) h1
      push_cast
      linarith
    exact_mod_cast hcast
  -- 3. Twin-neighborhood equality for sibling out-neighbors via full walk coverage
  have hwalk_cover_univ : ∀ w : Fin (q - 2 + 1) → V,
      (∀ r : Fin (q - 2), D.adj (w r.castSucc) (w r.succ)) →
      insert (w 0) (inNbhd D (w 0)) ∪
        Finset.univ.biUnion (fun k : Fin (q - 2 + 1) => outNbhd D (w k)) = Finset.univ := by
    intro w hw
    obtain ⟨hpw, hmiss, _⟩ := hwalk_disj w hw
    have heqW := hwalk_eq w hw
    dsimp only at heqW
    let U1 : Finset V := insert (w 0) (inNbhd D (w 0))
    let U2 : Finset V := Finset.univ.biUnion fun k : Fin (q - 2 + 1) => outNbhd D (w k)
    have hdisj12 : Disjoint U1 U2 := by
      rw [Finset.disjoint_right]
      intro z hz2 hz1
      rcases Finset.mem_biUnion.1 hz2 with ⟨k, _, hzk⟩
      exact Finset.disjoint_left.1 (hmiss k) hzk hz1
    have hmass_union : mass x (U1 ∪ U2) = mass x Finset.univ := by
      have h1 : mass x U1 = x (w 0) + mass x (inNbhd D (w 0)) := by
        have hnot : w 0 ∉ inNbhd D (w 0) := by simp [mem_inNbhd, D.loopless]
        unfold U1 mass; rw [Finset.sum_insert hnot]
      have h2 : mass x U2 = ∑ k : Fin (q - 2 + 1), mass x (outNbhd D (w k)) := by
        unfold U2 mass; rw [Finset.sum_biUnion fun a _ b _ hab => hpw hab]
      unfold mass
      rw [Finset.sum_union hdisj12]
      change mass x U1 + mass x U2 = mass x Finset.univ
      linarith
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z : V, z ∉ U1 ∪ U2 := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_iff_forall.2 hall)
    have hsub : insert z (U1 ∪ U2) ⊆ Finset.univ := Finset.subset_univ _
    have hmono := mass_mono (fun u => le_of_lt (hx u)) hsub
    unfold mass at hmono
    rw [Finset.sum_insert hz] at hmono
    change x z + mass x (U1 ∪ U2) ≤ mass x Finset.univ at hmono
    linarith [hx z]
  have hsibling_eq : ∀ v a b : V, D.adj v a → D.adj v b → outNbhd D a = outNbhd D b := by
    intro v a b hva hvb
    obtain ⟨p, hplast, hpsteps⟩ := exists_backward_walk hI (q - 3) v
    have hlen : (q - 3) + 1 + 1 = q - 2 + 1 := by omega
    have hlen2 : (q - 3) + 1 = q - 2 := by omega
    let mkWalk : V → Fin (q - 2 + 1) → V := fun y k =>
      Fin.snoc (α := fun _ => V) p y (Fin.cast hlen.symm k)
    have hmk_valid : ∀ y : V, D.adj v y →
        ∀ t : Fin (q - 2), D.adj (mkWalk y t.castSucc) (mkWalk y t.succ) := by
      intro y hvy t
      let t' : Fin ((q - 3) + 1) := Fin.cast hlen2.symm t
      have h1 : Fin.cast hlen.symm t.castSucc = t'.castSucc := by ext; simp [t']
      have h2 : Fin.cast hlen.symm t.succ = t'.succ := by ext; simp [t']
      dsimp only [mkWalk]
      rw [h1, h2]
      refine Fin.lastCases ?_ (fun s => ?_) t'
      · have ha : Fin.snoc (α := fun _ => V) p y (Fin.last (q - 3)).castSucc = p (Fin.last (q - 3)) :=
          Fin.snoc_castSucc (α := fun _ => V) y p (Fin.last (q - 3))
        have hb : Fin.snoc (α := fun _ => V) p y (Fin.last (q - 3)).succ = y := by
          simp [Fin.succ_last]
        rw [ha, hb, hplast]
        exact hvy
      · have ha : Fin.snoc (α := fun _ => V) p y s.castSucc.castSucc = p s.castSucc :=
          Fin.snoc_castSucc (α := fun _ => V) y p s.castSucc
        have hb : s.castSucc.succ = s.succ.castSucc := by ext; simp
        rw [ha, hb, Fin.snoc_castSucc]
        exact hpsteps s
    let lastK : Fin (q - 2 + 1) := Fin.last (q - 2)
    have hmk_last : ∀ y : V, mkWalk y lastK = y := fun y => by
      dsimp only [mkWalk, lastK]
      have hf : Fin.cast hlen.symm (Fin.last (q - 2)) = Fin.last (q - 3 + 1) := by
        ext; dsimp; omega
      rw [hf, Fin.snoc_last]
    have hmk_init : ∀ y : V, ∀ k : Fin (q - 2 + 1), k ≠ lastK → mkWalk y k = mkWalk a k := by
      intro y k hk
      have hlt : k.val < q - 3 + 1 := by
        have hne : k.val ≠ q - 2 := fun h => hk (Fin.ext h)
        omega
      let k' : Fin (q - 3 + 1) := ⟨k.val, hlt⟩
      have hf : Fin.cast hlen.symm k = k'.castSucc := by ext; rfl
      dsimp only [mkWalk]
      rw [hf, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hmk_zero : ∀ y : V, mkWalk y 0 = mkWalk a 0 := fun y =>
      hmk_init y 0 (by intro h; have := congrArg Fin.val h; dsimp [lastK] at this; omega)
    let U : Finset V :=
      insert (mkWalk a 0) (inNbhd D (mkWalk a 0)) ∪
        (Finset.univ.erase lastK).biUnion fun k : Fin (q - 2 + 1) => outNbhd D (mkWalk a k)
    have hcomp : ∀ y : V, D.adj v y → outNbhd D y = Finset.univ \ U := by
      intro y hvy
      have hval := hmk_valid y hvy
      obtain ⟨hpw, hmiss, _⟩ := hwalk_disj (mkWalk y) hval
      have hcov := hwalk_cover_univ (mkWalk y) hval
      have hdisj : Disjoint (outNbhd D y) U := by
        rw [Finset.disjoint_right]
        intro z hzU hzy
        rw [← hmk_last y] at hzy
        rcases Finset.mem_union.1 hzU with hz0 | hzbi
        · rw [← hmk_zero y] at hz0
          exact Finset.disjoint_left.1 (hmiss lastK) hzy hz0
        · rcases Finset.mem_biUnion.1 hzbi with ⟨k, hk, hzk⟩
          have hkne : k ≠ lastK := (Finset.mem_erase.1 hk).1
          rw [← hmk_init y k hkne] at hzk
          exact Finset.disjoint_left.1 (hpw hkne.symm) hzy hzk
      have hunion : U ∪ outNbhd D y = Finset.univ := by
        rw [← hcov]
        ext z
        simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true]
        constructor
        · rintro ((hz0 | ⟨k, hkne, hzk⟩) | hzy)
          · exact Or.inl (by rwa [hmk_zero y])
          · exact Or.inr ⟨k, by rwa [hmk_init y k hkne]⟩
          · exact Or.inr ⟨lastK, by rwa [hmk_last y]⟩
        · rintro (hz0 | ⟨k, hzk⟩)
          · exact Or.inl (Or.inl (by rwa [← hmk_zero y]))
          · by_cases hkl : k = lastK
            · subst hkl; exact Or.inr (by rwa [← hmk_last y])
            · exact Or.inl (Or.inr ⟨k, hkl, by rwa [← hmk_init y k hkl]⟩)
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hzy hzU; exact Finset.disjoint_left.1 hdisj hzy hzU
      · intro hnot
        have hm : z ∈ U ∪ outNbhd D y := hunion ▸ Finset.mem_univ z
        exact (Finset.mem_union.1 hm).resolve_left hnot
    rw [hcomp a hva, hcomp b hvb]
  -- 4. Every out-neighborhood twin class has size exactly `r`, so `r ∣ |V| = q * r + 1` ⇒ `r = 1`!
  have hfiber_card : ∀ u : V, (Finset.univ.filter fun w : V => outNbhd D w = outNbhd D u).card = r := by
    intro u
    let cls : Finset V := Finset.univ.filter fun w : V => outNbhd D w = outNbhd D u
    apply le_antisymm
    · obtain ⟨y, hy⟩ := hO u
      have hsub : cls ⊆ inNbhd D y := by
        intro w hw
        have heq_w : outNbhd D w = outNbhd D u := (Finset.mem_filter.1 hw).2
        exact mem_inNbhd.2 (mem_outNbhd.1 (heq_w.symm ▸ hy))
      exact (Finset.card_le_card hsub).trans (le_of_eq (hin_const y))
    · obtain ⟨p, hp⟩ := hI u
      have hsub : outNbhd D p ⊆ cls := by
        intro w hw
        exact Finset.mem_filter.2 ⟨Finset.mem_univ w,
          hsibling_eq p w u (mem_outNbhd.1 hw) (mem_inNbhd.1 hp)⟩
      exact (le_of_eq (hout_const p).symm).trans (Finset.card_le_card hsub)
  have hr_dvd : r ∣ Fintype.card V := by
    let imgs : Finset (Finset V) := Finset.univ.image (outNbhd D)
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := imgs) (f := outNbhd D) (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))
    rw [Finset.card_univ] at hpart
    have hconst_fib : ∀ A ∈ imgs, (Finset.univ.filter fun w : V => outNbhd D w = A).card = r := by
      intro A hA
      rcases Finset.mem_image.1 hA with ⟨u, _, rfl⟩
      exact hfiber_card u
    rw [Finset.sum_congr rfl hconst_fib, Finset.sum_const, smul_eq_mul] at hpart
    exact ⟨imgs.card, by rw [hpart, mul_comm]⟩
  have hr1 : r = 1 := by
    rcases hr_dvd with ⟨k, hk⟩
    have hdvd1 : r ∣ 1 := by
      have : r ∣ q * r + 1 := ⟨k, by omega⟩
      exact (Nat.dvd_add_right (dvd_mul_left r q)).1 this
    exact Nat.eq_one_of_dvd_one hdvd1
  refine ⟨hx_const, by rw [hcard_eq, hr1, mul_one], fun v => ?_⟩
  have hout_eq : DirectedConnectivity.outDeg D v = (outNbhd D v).card := by
    unfold DirectedConnectivity.outDeg
    congr 1; ext u; simp [mem_outNbhd]
  have hin_eq : DirectedConnectivity.inDeg D v = (inNbhd D v).card := by
    unfold DirectedConnectivity.inDeg
    congr 1; ext u; simp [mem_inNbhd]
  rw [hout_eq, hin_eq, hout_const v, hin_const v, hr1]
  exact ⟨rfl, rfl⟩

/-- **Astra #119 Eq. (15) — Exact `q = 3` Shortcut-Deficit Identity:**
On any strongly connected oriented digraph `D` (`|V| ≥ 2`) with strictly positive weights `x > 0`
and stationary distribution `π` for `weightBiasedMarkov D x`:
`∑ i, π i * ((x(R_i) - s i) / s i) = ∑ i, π i * ((W - x i - 3 * s i) / s i) - (∑ i, π i * (t i / s i) - 1)`,
and consequently `0 ≤ ∑ i, π i * ((x(R_i) - s i) / s i)` implies `∃ i, x i + 3 * s i ≤ W`. -/
theorem stationary_ch3_deficit_identity [Fintype V] [DecidableEq V]
    {D : Digraph V} (hor : IsOriented D) (hcard : 2 ≤ Fintype.card V)
    (hSC : D.IsStronglyConnected) {x π : V → ℝ} (hx : ∀ v : V, 0 < x v)
    (hπ_pos : ∀ i : V, 0 < π i) (hπ_sum : ∑ i : V, π i = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s : V → ℝ := fun i => mass x (outNbhd D i)
    let t : V → ℝ := fun i => mass x (inNbhd D i)
    let W : ℝ := mass x Finset.univ
    (∑ i : V, π i * ((mass x (nonAdjNbhd D i) - s i) / s i) =
      ∑ i : V, π i * ((W - x i - 3 * s i) / s i) - (∑ i : V, π i * (t i / s i) - 1)) ∧
    (0 ≤ ∑ i : V, π i * ((mass x (nonAdjNbhd D i) - s i) / s i) →
      ∃ i : V, x i + 3 * s i ≤ W) := by
  dsimp only
  let s : V → ℝ := fun i => mass x (outNbhd D i)
  let t : V → ℝ := fun i => mass x (inNbhd D i)
  let W : ℝ := mass x Finset.univ
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i : V, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hpart : ∀ i : V, W = x i + s i + t i + mass x (nonAdjNbhd D i) := by
    intro i
    have hout : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
      ext j; simp [mem_outNbhd]
    have hin : inNbhd D i = Finset.univ.filter fun j => D.adj j i := by
      ext j; simp [mem_inNbhd]
    have hsingle : x i = ∑ j : V, if j = i then x j else 0 := by simp
    dsimp only [W, s, t]
    unfold mass
    rw [hout, hin, nonAdjNbhd, hsingle, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [D.loopless j]
    · by_cases h1 : D.adj i j
      · have hno : ¬ D.adj j i := hor i j h1
        simp [hji, h1, hno]
      · by_cases h2 : D.adj j i <;> simp [hji, h1, h2]
  have hid : ∑ i : V, π i * ((mass x (nonAdjNbhd D i) - s i) / s i) =
      ∑ i : V, π i * ((W - x i - 3 * s i) / s i) - (∑ i : V, π i * (t i / s i) - 1) := by
    have hpt : ∀ i : V,
        π i * ((mass x (nonAdjNbhd D i) - s i) / s i) =
          π i * ((W - x i - 3 * s i) / s i) - π i * (t i / s i) + π i := by
      intro i
      have hsi : s i ≠ 0 := ne_of_gt (hs_pos i)
      have hp := hpart i
      field_simp [hsi]
      rw [hp]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ_sum]
    ring
  refine ⟨hid, fun hnn => ?_⟩
  have hJt := (stationary_inOut_ratio_ge_one_of_stat hcard hSC hx hπ_pos hπ_sum hPπ).1
  have hmain_nn : 0 ≤ ∑ i : V, π i * ((W - x i - 3 * s i) / s i) := by linarith
  by_contra hall
  push Not at hall
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hneg : ∑ i : V, π i * ((W - x i - 3 * s i) / s i) < 0 := by
    calc ∑ i : V, π i * ((W - x i - 3 * s i) / s i)
        < ∑ _i : V, (0 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            mul_neg_of_pos_of_neg (hπ_pos i)
              (div_neg_of_neg_of_pos (by linarith [hall i]) (hs_pos i))
      _ = 0 := by simp
  linarith

/-- **Astra #119 §4.1 (Arbitrary Sub-Blow-Up Closure of Hereditary Weighted `CH(q)`):**
Replacing every vertex `i` of a hereditarily valid template `B` by a hereditarily valid digraph
`H i` and keeping ANY subset of the prescribed cross-arcs (i.e., any `Subdigraph D (Digraph.lex B H)`)
preserves `HereditaryWeightedCH · q` for all `q : ℕ`. -/
theorem subBlowup_hereditary_weighted_ch {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {B : Digraph ι} {H : ∀ i, Digraph (α i)} {D : Digraph (Σ i, α i)} {q : ℕ}
    (hsub : Subdigraph D (Digraph.lex B H))
    (hB : HereditaryWeightedCH B q) (hH : ∀ i : ι, HereditaryWeightedCH (H i) q) :
    HereditaryWeightedCH D q := by
  intro S hSne
  rw [weightedCH_induce_iff]
  intro w hw
  let I : Finset ι := S.image Sigma.fst
  have hIne : I.Nonempty := hSne.image Sigma.fst
  let fib : ι → Finset (Σ i, α i) := fun i => S.filter fun u => u.1 = i
  let W_I : ι → ℝ := fun i => mass w (fib i)
  have hWI_nn : ∀ i ∈ I, 0 ≤ W_I i := fun i _ =>
    Finset.sum_nonneg fun u hu => hw u (Finset.mem_filter.1 hu).1
  obtain ⟨i₀, hi₀I, hi₀_le⟩ := (weightedCH_induce_iff B I q).1 (hB I hIne) W_I hWI_nn
  let F₀ : Finset (α i₀) := Finset.univ.filter fun a : α i₀ => (⟨i₀, a⟩ : Σ i, α i) ∈ S
  have hF₀_ne : F₀.Nonempty := by
    rcases Finset.mem_image.1 hi₀I with ⟨⟨i, a⟩, hua, hi⟩
    dsimp only at hi
    subst hi
    exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hua⟩⟩
  let w₀ : α i₀ → ℝ := fun a => w ⟨i₀, a⟩
  have hw₀_nn : ∀ a ∈ F₀, 0 ≤ w₀ a := fun a ha => hw ⟨i₀, a⟩ (Finset.mem_filter.1 ha).2
  obtain ⟨a₀, ha₀F, ha₀_le⟩ := (weightedCH_induce_iff (H i₀) F₀ q).1 (hH i₀ F₀ hF₀_ne) w₀ hw₀_nn
  have ha₀S : (⟨i₀, a₀⟩ : Σ i, α i) ∈ S := (Finset.mem_filter.1 ha₀F).2
  -- Relating fiber masses and total mass
  have hsum_I : mass W_I I = mass w S := by
    dsimp only [W_I]
    unfold mass
    have hdisj : (I : Set ι).PairwiseDisjoint fib := by
      intro i _ j _ hij
      change Disjoint (fib i) (fib j)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hij ((Finset.mem_filter.1 hu1).2.symm.trans (Finset.mem_filter.1 hu2).2)
    have hbi : I.biUnion fib = S := by
      ext u
      simp only [Finset.mem_biUnion, fib, Finset.mem_filter, I, Finset.mem_image]
      constructor
      · rintro ⟨_, _, huS, _⟩; exact huS
      · intro huS; exact ⟨u.1, ⟨u, huS, rfl⟩, huS, rfl⟩
    rw [← Finset.sum_biUnion hdisj, hbi]
  have hmass_F₀ : mass w₀ F₀ = W_I i₀ := by
    unfold mass w₀ W_I
    refine Finset.sum_bij (fun a _ => (⟨i₀, a⟩ : Σ i, α i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro a ha; exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, rfl⟩
    · intro a b _ _ h; cases h; rfl
    · intro ⟨i, a⟩ hu
      rcases Finset.mem_filter.1 hu with ⟨huS, hi⟩
      dsimp only at hi; subst hi
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, huS⟩, rfl⟩
  -- Split `outNbhd D ⟨i₀, a₀⟩ ∩ S` into internal fiber `F₀` and cross fibers over `outNbhd B i₀ ∩ I`
  let inner : Finset (Σ i, α i) :=
    (outNbhd (H i₀) a₀ ∩ F₀).map ⟨fun b => ⟨i₀, b⟩, fun _ _ h => by cases h; rfl⟩
  let outer : Finset (Σ i, α i) := (outNbhd B i₀ ∩ I).biUnion fib
  have hsub_out : outNbhd D ⟨i₀, a₀⟩ ∩ S ⊆ inner ∪ outer := by
    intro ⟨j, b⟩ hy
    rcases Finset.mem_inter.1 hy with ⟨hyO, hyS⟩
    rcases hsub ⟨i₀, a₀⟩ ⟨j, b⟩ (mem_outNbhd.1 hyO) with hBj | ⟨hEq, hHb⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, ?_, Finset.mem_filter.2 ⟨hyS, rfl⟩⟩)
      exact Finset.mem_inter.2 ⟨mem_outNbhd.2 hBj, Finset.mem_image.2 ⟨⟨j, b⟩, hyS, rfl⟩⟩
    · dsimp only at hEq hHb; subst hEq
      refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨b, ?_, rfl⟩)
      exact Finset.mem_inter.2 ⟨mem_outNbhd.2 hHb, Finset.mem_filter.2 ⟨Finset.mem_univ b, hyS⟩⟩
  have hdisj_io : Disjoint inner outer := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_map.1 hu1 with ⟨b, _, rfl⟩
    rcases Finset.mem_biUnion.1 hu2 with ⟨j, hj, hfib⟩
    have hj_eq : i₀ = j := (Finset.mem_filter.1 hfib).2
    subst hj_eq
    exact B.loopless i₀ (mem_outNbhd.1 (Finset.mem_inter.1 hj).1)
  have hmass_inner : mass w inner = mass w₀ (outNbhd (H i₀) a₀ ∩ F₀) := by
    unfold mass inner w₀
    rw [Finset.sum_map]
    rfl
  have hmass_outer : mass w outer = mass W_I (outNbhd B i₀ ∩ I) := by
    dsimp only [outer, W_I]
    unfold mass
    have hdisj : ((outNbhd B i₀ ∩ I : Finset ι) : Set ι).PairwiseDisjoint fib := by
      intro i _ j _ hij
      change Disjoint (fib i) (fib j)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact hij ((Finset.mem_filter.1 hu1).2.symm.trans (Finset.mem_filter.1 hu2).2)
    rw [Finset.sum_biUnion hdisj]
  have hout_le : mass w (outNbhd D ⟨i₀, a₀⟩ ∩ S) ≤
      mass w₀ (outNbhd (H i₀) a₀ ∩ F₀) + mass W_I (outNbhd B i₀ ∩ I) := by
    have h1 : mass w (outNbhd D ⟨i₀, a₀⟩ ∩ S) ≤ mass w (inner ∪ outer) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub_out fun u hu _ => ?_
      rcases Finset.mem_union.1 hu with hu1 | hu2
      · rcases Finset.mem_map.1 hu1 with ⟨b, hb, rfl⟩
        exact hw ⟨i₀, b⟩ (Finset.mem_filter.1 (Finset.mem_inter.1 hb).2).2
      · rcases Finset.mem_biUnion.1 hu2 with ⟨_, _, hfib⟩
        exact hw u (Finset.mem_filter.1 hfib).1
    have h2 : mass w (inner ∪ outer) = mass w inner + mass w outer := Finset.sum_union hdisj_io
    linarith
  refine ⟨⟨i₀, a₀⟩, ha₀S, ?_⟩
  rw [hmass_F₀] at ha₀_le
  rw [hsum_I] at hi₀_le
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  nlinarith

end Block1StationaryAndShortcutFree

/-! ## Block 2: Two-Cut Serial Dichotomy, `3`-Vertex-Connected Minimal `CH(3)` Failures, Acyclic-Interior Closure, & All-`q` $K_4$-Minor-Free / Partial `2`-Trees (Astra #119 Theorems 3–6) -/

section Block2TwoCutAndMinorFree

variable {V : Type*}

private lemma nodup_getElem_inj {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (h : l[i]'hi = l[j]'hj) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

private lemma exists_reachIn_of_transGen {D : Digraph V} {u v : V}
    (h : Relation.TransGen D.adj u v) : ∃ k : ℕ, 1 ≤ k ∧ ReachIn D k u v := by
  induction h with
  | single hab => exact ⟨1, le_rfl, ⟨_, hab, rfl⟩⟩
  | tail _ hbc ih =>
    rcases ih with ⟨k, hk, hr⟩
    exact ⟨k + 1, by omega, reachIn_trans hr ⟨_, hbc, rfl⟩⟩

/-- Acyclicity of a digraph: no directed cycle of any length `k ≥ 1`. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ HasCycleOfLen D k

lemma isAcyclic_induce {D : Digraph V} (S : Finset V) (hA : IsAcyclic D) :
    IsAcyclic (D.induce S) := by
  have hlift : ∀ {k : ℕ} {u v : {x : V // x ∈ S}},
      ReachIn (D.induce S) k u v → ReachIn D k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨w.1, huw, ih hwv⟩
  intro k hk ⟨v, hv⟩
  exact hA k hk ⟨v.1, hlift hv⟩

lemma exists_sink_of_isAcyclic [Fintype V] [Nonempty V] {D : Digraph V} (hA : IsAcyclic D) :
    ∃ s : V, outNbhd D s = ∅ := by
  by_contra hall
  push Not at hall
  have hSF : D.SinkFree := fun v => by
    obtain ⟨y, hy⟩ := hall v
    exact ⟨y, mem_outNbhd.1 hy⟩
  obtain ⟨m, hm1, _, hcyc⟩ := exists_cycle_le_card_of_sinkFree D hSF
  exact hA m hm1 hcyc

private lemma isTwoCut_op [Fintype V] [DecidableEq V] {D : Digraph V} {a b : V} {X Y : Finset V}
    (hcut : IsTwoCut D a b X Y) : IsTwoCut D.op a b X Y :=
  ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1, hcut.2.2.2.2.1, hcut.2.2.2.2.2.1,
   hcut.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.1, hcut.2.2.2.2.2.2.2.2.1,
   fun u hu v hv => ⟨(hcut.2.2.2.2.2.2.2.2.2 u hu v hv).2, (hcut.2.2.2.2.2.2.2.2.2 u hu v hv).1⟩⟩

private lemma chLoadMat_eq_digraphMatrix [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ) :
    chLoadMat D q = DirectedConnectivity.digraphMatrix D (q : ℝ) := by
  ext i j
  simp [chLoadMat, adjMat, DirectedConnectivity.digraphMatrix]

/-- **Astra #119 Theorem 4 (Two-Cut Serial Dichotomy, all `q ≥ 2`):**
On any minimal-support weighted `CH(q)` failure with a `2`-vertex separator `(a, b, X, Y)`:
1. The terminals `a, b` are nonadjacent (`¬ D.adj a b ∧ ¬ D.adj b a`);
2. Up to swapping `a, b`, all boundary arcs follow the serial cyclic orientation
   `a → X → b → Y → a`, and all four boundary interfaces are nonempty. -/
theorem minimal_failure_twoCut_serial [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hmin : IsMinimalPosSupport (chSignedMat D q))
    {a b : V} {X Y : Finset V} (hcut : IsTwoCut D a b X Y) :
    (¬ D.adj a b ∧ ¬ D.adj b a) ∧
    ((outNbhd D a ⊆ X ∧ inNbhd D b ⊆ X ∧ outNbhd D b ⊆ Y ∧ inNbhd D a ⊆ Y ∧
      (outNbhd D a ∩ X).Nonempty ∧ (inNbhd D b ∩ X).Nonempty ∧
      (outNbhd D b ∩ Y).Nonempty ∧ (inNbhd D a ∩ Y).Nonempty) ∨
     (outNbhd D b ⊆ X ∧ inNbhd D a ⊆ X ∧ outNbhd D a ⊆ Y ∧ inNbhd D b ⊆ Y ∧
      (outNbhd D b ∩ X).Nonempty ∧ (inNbhd D a ∩ X).Nonempty ∧
      (outNbhd D a ∩ Y).Nonempty ∧ (inNbhd D b ∩ Y).Nonempty)) := by
  -- Helper proving the out-neighborhood split on any minimal failure with a 2-cut
  have hout_split : ∀ (G : Digraph V), IsMinimalPosSupport (chSignedMat G q) →
      IsTwoCut G a b X Y →
      (¬ G.adj a b ∧ ¬ G.adj b a) ∧
      ((outNbhd G a ⊆ X ∧ outNbhd G b ⊆ Y) ∨ (outNbhd G b ⊆ X ∧ outNbhd G a ⊆ Y)) := by
    intro G hminG hcutG
    obtain ⟨_, _, hOG, _⟩ := minimal_failure_strong_and_card_ge_two hminG
    let M := chLoadMat G q
    have hM_nn : ∀ i j : V, 0 ≤ M i j := chLoadMat_nonneg G q
    have hM_diag : ∀ i : V, 0 < M i i := fun i => by
      dsimp only [M]; rw [chLoadMat_diag]; exact zero_lt_one
    have hM_eq : M = DirectedConnectivity.digraphMatrix G (q : ℝ) := chLoadMat_eq_digraphMatrix G q
    obtain ⟨w, hw0, hwgt⟩ := (hasStrictPosWitness_sub_allOnes_iff M).1 hminG.1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    -- Step A: On any side `(A, B)` of the 2-cut, `a` and `b` have NO common out-neighbor in `A ∪ {a, b}`
    have hno_common : ∀ A B : Finset V, IsTwoCut G a b A B →
        ∀ c ∈ insert a (insert b A), ¬ (G.adj a c ∧ G.adj b c) := by
      intro A B hAB c hc ⟨hac, hbc⟩
      have hblk : DirectedConnectivity.IsTwoCutBlockMatrix M a b A B :=
        hM_eq ▸ DirectedConnectivity.isTwoCut_implies_twoCutBlockMatrix hAB (q : ℝ)
      obtain ⟨lamA, lamB, hlamA, hlamB, hpack, _, y, hyB, hy_esc⟩ :=
        DirectedConnectivity.minimal_support_twoCut_escape hM_nn hM_diag hblk hminG hw0 hwgt
      have hne_ac : a ≠ c := fun h => G.loopless a (h ▸ hac)
      have hne_bc : b ≠ c := fun h => G.loopless b (h ▸ hbc)
      have hMac : M a c = (q : ℝ) := by simp [M, chLoadMat, adjMat, hne_ac, hac]
      have hMbc : M b c = (q : ℝ) := by simp [M, chLoadMat, adjMat, hne_bc, hbc]
      have hsum_le : lamA * (q : ℝ) + lamB * (q : ℝ) ≤ 1 := by
        have := hpack c hc
        rwa [hMac, hMbc] at this
      have hne_ay : a ≠ y := fun h => hAB.2.2.2.1 (h ▸ hyB)
      have hne_by : b ≠ y := fun h => hAB.2.2.2.2.1 (h ▸ hyB)
      have hMay : M a y ≤ (q : ℝ) := by
        simp only [M, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, hne_ay, ↓reduceIte, zero_add]
        split_ifs <;> linarith
      have hMby : M b y ≤ (q : ℝ) := by
        simp only [M, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, hne_by, ↓reduceIte, zero_add]
        split_ifs <;> linarith
      nlinarith
    -- Step B: On any side `(A, B)`, `a` and `b` CANNOT both have an out-neighbor in `insert a (insert b A)`
    have hno_both : ∀ A B : Finset V, IsTwoCut G a b A B →
        ¬ ((∃ c₁ ∈ insert a (insert b A), G.adj a c₁) ∧
           (∃ c₂ ∈ insert a (insert b A), G.adj b c₂)) := by
      intro A B hAB ⟨⟨c₁, hc₁, hac₁⟩, ⟨c₂, hc₂, hbc₂⟩⟩
      have hblk : DirectedConnectivity.IsTwoCutBlockMatrix M a b A B :=
        hM_eq ▸ DirectedConnectivity.isTwoCut_implies_twoCutBlockMatrix hAB (q : ℝ)
      obtain ⟨lamA, lamB, hlamA, hlamB, hpack, _, y, hyB, hy_esc⟩ :=
        DirectedConnectivity.minimal_support_twoCut_escape hM_nn hM_diag hblk hminG hw0 hwgt
      have hne_ac₁ : a ≠ c₁ := fun h => G.loopless a (h ▸ hac₁)
      have hne_bc₂ : b ≠ c₂ := fun h => G.loopless b (h ▸ hbc₂)
      have hMac₁ : M a c₁ = (q : ℝ) := by simp [M, chLoadMat, adjMat, hne_ac₁, hac₁]
      have hMbc₂ : M b c₂ = (q : ℝ) := by simp [M, chLoadMat, adjMat, hne_bc₂, hbc₂]
      have hA_le : lamA * (q : ℝ) ≤ 1 := by
        have h1 := hpack c₁ hc₁
        have h2 : 0 ≤ lamB * M b c₁ := mul_nonneg hlamB (hM_nn b c₁)
        rw [hMac₁] at h1; linarith
      have hB_le : lamB * (q : ℝ) ≤ 1 := by
        have h1 := hpack c₂ hc₂
        have h2 : 0 ≤ lamA * M a c₂ := mul_nonneg hlamA (hM_nn a c₂)
        rw [hMbc₂] at h1; linarith
      have hne_ay : a ≠ y := fun h => hAB.2.2.2.1 (h ▸ hyB)
      have hne_by : b ≠ y := fun h => hAB.2.2.2.2.1 (h ▸ hyB)
      have hnot_both_y : ¬ (G.adj a y ∧ G.adj b y) :=
        hno_common B A (DirectedConnectivity.isTwoCut_symm_sides hAB) y
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyB))
      by_cases hay : G.adj a y
      · have hby : ¬ G.adj b y := fun h => hnot_both_y ⟨hay, h⟩
        have hMay : M a y = (q : ℝ) := by simp [M, chLoadMat, adjMat, hne_ay, hay]
        have hMby : M b y = 0 := by simp [M, chLoadMat, adjMat, hne_by, hby]
        rw [hMay, hMby] at hy_esc; linarith
      · by_cases hby : G.adj b y
        · have hMay : M a y = 0 := by simp [M, chLoadMat, adjMat, hne_ay, hay]
          have hMby : M b y = (q : ℝ) := by simp [M, chLoadMat, adjMat, hne_by, hby]
          rw [hMay, hMby] at hy_esc; linarith
        · have hMay : M a y = 0 := by simp [M, chLoadMat, adjMat, hne_ay, hay]
          have hMby : M b y = 0 := by simp [M, chLoadMat, adjMat, hne_by, hby]
          rw [hMay, hMby] at hy_esc; linarith
    have hcov_sides : ∀ v : V, v ∈ insert a (insert b X) ∨ v ∈ insert a (insert b Y) := by
      intro v
      by_cases hva : v = a
      · subst hva; exact Or.inl (Finset.mem_insert_self _ _)
      · by_cases hvb : v = b
        · subst hvb; exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · rcases Finset.mem_union.1 (hcutG.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
          · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvX))
          · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvY))
    have hno_ab : ¬ G.adj a b := by
      intro hab
      obtain ⟨v, hv⟩ := hOG b
      have hbv : G.adj b v := mem_outNbhd.1 hv
      rcases hcov_sides v with hvX | hvY
      · exact hno_both X Y hcutG
          ⟨⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b X), hab⟩, ⟨v, hvX, hbv⟩⟩
      · exact hno_both Y X (DirectedConnectivity.isTwoCut_symm_sides hcutG)
          ⟨⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b Y), hab⟩, ⟨v, hvY, hbv⟩⟩
    have hno_ba : ¬ G.adj b a := by
      intro hba
      obtain ⟨v, hv⟩ := hOG a
      have hav : G.adj a v := mem_outNbhd.1 hv
      rcases hcov_sides v with hvX | hvY
      · exact hno_both X Y hcutG ⟨⟨v, hvX, hav⟩, ⟨a, Finset.mem_insert_self a _, hba⟩⟩
      · exact hno_both Y X (DirectedConnectivity.isTwoCut_symm_sides hcutG)
          ⟨⟨v, hvY, hav⟩, ⟨a, Finset.mem_insert_self a _, hba⟩⟩
    have hout_in_XY : ∀ t ∈ ({a, b} : Finset V), ∀ v ∈ outNbhd G t, v ∈ X ∨ v ∈ Y := by
      intro t ht v hv
      have htv : G.adj t v := mem_outNbhd.1 hv
      have hva : v ≠ a := by
        intro h; subst h
        rcases Finset.mem_insert.1 ht with rfl | htb
        · exact G.loopless _ htv
        · rw [Finset.mem_singleton.1 htb] at htv; exact hno_ba htv
      have hvb : v ≠ b := by
        intro h; subst h
        rcases Finset.mem_insert.1 ht with rfl | htb
        · exact hno_ab htv
        · rw [Finset.mem_singleton.1 htb] at htv; exact G.loopless _ htv
      exact Finset.mem_union.1 (hcutG.2.2.2.2.2.2.2.2.1 ▸
        Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩)
    obtain ⟨xa, hxa⟩ := hOG a
    obtain ⟨xb, hxb⟩ := hOG b
    refine ⟨⟨hno_ab, hno_ba⟩, ?_⟩
    rcases hout_in_XY a (Finset.mem_insert_self a {b}) xa hxa with hxaX | hxaY
    · left
      have hb_sub_Y : outNbhd G b ⊆ Y := by
        intro v hv
        rcases hout_in_XY b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) v hv with hvX | hvY
        · exfalso
          exact hno_both X Y hcutG
            ⟨⟨xa, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxaX), mem_outNbhd.1 hxa⟩,
             ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvX), mem_outNbhd.1 hv⟩⟩
        · exact hvY
      have hxbY : xb ∈ Y := hb_sub_Y hxb
      have ha_sub_X : outNbhd G a ⊆ X := by
        intro v hv
        rcases hout_in_XY a (Finset.mem_insert_self a {b}) v hv with hvX | hvY
        · exact hvX
        · exfalso
          exact hno_both Y X (DirectedConnectivity.isTwoCut_symm_sides hcutG)
            ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvY), mem_outNbhd.1 hv⟩,
             ⟨xb, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxbY), mem_outNbhd.1 hxb⟩⟩
      exact ⟨ha_sub_X, hb_sub_Y⟩
    · right
      have hb_sub_X : outNbhd G b ⊆ X := by
        intro v hv
        rcases hout_in_XY b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) v hv with hvX | hvY
        · exact hvX
        · exfalso
          exact hno_both Y X (DirectedConnectivity.isTwoCut_symm_sides hcutG)
            ⟨⟨xa, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxaY), mem_outNbhd.1 hxa⟩,
             ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvY), mem_outNbhd.1 hv⟩⟩
      have hxbX : xb ∈ X := hb_sub_X hxb
      have ha_sub_Y : outNbhd G a ⊆ Y := by
        intro v hv
        rcases hout_in_XY a (Finset.mem_insert_self a {b}) v hv with hvX | hvY
        · exfalso
          exact hno_both X Y hcutG
            ⟨⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvX), mem_outNbhd.1 hv⟩,
             ⟨xb, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxbX), mem_outNbhd.1 hxb⟩⟩
        · exact hvY
      exact ⟨hb_sub_X, ha_sub_Y⟩
  obtain ⟨hno_edge, hout_cases⟩ := hout_split D hmin hcut
  have hmin_op : IsMinimalPosSupport (chSignedMat D.op q) := by
    rw [← chSignedMat_transpose_eq_op]
    exact (isMinimalPosSupport_transpose_iff (chSignedMat D q)).2 hmin
  have hin_cases_op := (hout_split D.op hmin_op (isTwoCut_op hcut)).2
  have hop_eq : ∀ v : V, outNbhd D.op v = inNbhd D v := fun v => by
    ext u; simp [mem_outNbhd, mem_inNbhd, Digraph.op]
  rw [hop_eq a, hop_eq b] at hin_cases_op
  obtain ⟨_, hSC, hO, hI⟩ := minimal_failure_strong_and_card_ge_two hmin
  -- Helper: parallel orientation (`outNbhd a ⊆ A ∧ inNbhd b ⊆ B`) disconnects `insert a A`!
  have hno_parallel : ∀ A B : Finset V, IsTwoCut D a b A B →
      outNbhd D a ⊆ A → inNbhd D b ⊆ B → False := by
    intro A B hAB haA hbB
    let U : Finset V := insert a A
    have hUne : U.Nonempty := ⟨a, Finset.mem_insert_self a A⟩
    have hUuniv : U ≠ Finset.univ := by
      intro heq
      have hbU : b ∈ U := heq ▸ Finset.mem_univ b
      rcases Finset.mem_insert.1 hbU with hba | hbA
      · exact hAB.1 hba.symm
      · exact hAB.2.2.1 hbA
    obtain ⟨u, huU, v, hvU, huv⟩ := (isStronglyConnected_iff_cut D).1 hSC U hUne hUuniv
    rcases Finset.mem_insert.1 huU with rfl | huA
    · exact hvU (Finset.mem_insert_of_mem (haA (mem_outNbhd.2 huv)))
    · by_cases hvb : v = b
      · subst hvb
        exact Finset.disjoint_left.1 hAB.2.2.2.2.2.2.2.1 huA (hbB (mem_inNbhd.2 huv))
      · have hva : v ≠ a := fun h => hvU (h ▸ Finset.mem_insert_self a A)
        rcases Finset.mem_union.1 (hAB.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvA | hvB
        · exact hvU (Finset.mem_insert_of_mem hvA)
        · exact (hAB.2.2.2.2.2.2.2.2.2 u huA v hvB).1 huv
  refine ⟨hno_edge, ?_⟩
  rcases hout_cases with ⟨haX, hbY⟩ | ⟨hbX, haY⟩
  · rcases hin_cases_op with ⟨hiaX, hibY⟩ | ⟨hibX, hiaY⟩
    · exact (hno_parallel X Y hcut haX hibY).elim
    · left
      refine ⟨haX, hibX, hbY, hiaY, ?_, ?_, ?_, ?_⟩
      · rw [Finset.inter_eq_left.2 haX]; exact hO a
      · rw [Finset.inter_eq_left.2 hibX]; exact hI b
      · rw [Finset.inter_eq_left.2 hbY]; exact hO b
      · rw [Finset.inter_eq_left.2 hiaY]; exact hI a
  · rcases hin_cases_op with ⟨hiaX, hibY⟩ | ⟨hibX, hiaY⟩
    · right
      refine ⟨hbX, hiaX, haY, hibY, ?_, ?_, ?_, ?_⟩
      · rw [Finset.inter_eq_left.2 hbX]; exact hO b
      · rw [Finset.inter_eq_left.2 hiaX]; exact hI a
      · rw [Finset.inter_eq_left.2 haY]; exact hO a
      · rw [Finset.inter_eq_left.2 hibY]; exact hI b
    · exact (hno_parallel Y X (DirectedConnectivity.isTwoCut_symm_sides hcut) haY hibX).elim

/-- Helper: restrict a hereditary `WeightedCH` property from a larger induced shore `K` to any
nonempty subset `S ⊆ K`. -/
private lemma weightedCH_induce_of_subset [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} {K S : Finset V} (hSne : S.Nonempty) (hSK : S ⊆ K)
    (hK : HereditaryWeightedCH (D.induce K) q) :
    WeightedCH (D.induce S) q := by
  let Ssub : Finset {x : V // x ∈ K} := Finset.univ.filter fun x => x.1 ∈ S
  have hSsub_ne : Ssub.Nonempty := by
    obtain ⟨x, hxS⟩ := hSne
    exact ⟨⟨x, hSK hxS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxS⟩⟩
  let e : {x : {y : V // y ∈ K} // x ∈ Ssub} ≃ {x : V // x ∈ S} :=
    { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
      invFun := fun y => ⟨⟨y.1, hSK y.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have h := hK Ssub hSsub_ne
  have hcomap : (D.induce K).induce Ssub = (D.induce S).comap e := rfl
  rw [hcomap, weightedCH_comap_iff] at h
  exact h

/-- Helper: if a minimal support `S` inside a `2`-cut `(a, b, X, Y)` meets BOTH `X` and `Y`, then
BOTH terminals `a, b` lie in `S` and induce a `2`-cut on `D.induce S`! -/
private lemma minimal_support_twoCut_spans_both [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) {a b : V} {X Y S : Finset V}
    (hcut : IsTwoCut D a b X Y) (hSne : S.Nonempty)
    (hminS : IsMinimalPosSupport (chSignedMat (D.induce S) q))
    (hSX : (S ∩ X).Nonempty) (hSY : (S ∩ Y).Nonempty) :
    ∃ (haS : a ∈ S) (hbS : b ∈ S),
      IsTwoCut (D.induce S) ⟨a, haS⟩ ⟨b, hbS⟩
        (Finset.univ.filter fun u : {x : V // x ∈ S} => u.1 ∈ X)
        (Finset.univ.filter fun u : {x : V // x ∈ S} => u.1 ∈ Y) := by
  have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
  let SX : Finset {x : V // x ∈ S} := Finset.univ.filter fun u => u.1 ∈ X
  let SY : Finset {x : V // x ∈ S} := Finset.univ.filter fun u => u.1 ∈ Y
  have hSX_ne : SX.Nonempty := by
    obtain ⟨x, hx⟩ := hSX
    exact ⟨⟨x, (Finset.mem_inter.1 hx).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_inter.1 hx).2⟩⟩
  have hSY_ne : SY.Nonempty := by
    obtain ⟨y, hy⟩ := hSY
    exact ⟨⟨y, (Finset.mem_inter.1 hy).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_inter.1 hy).2⟩⟩
  have hdisj : Disjoint SX SY := by
    rw [Finset.disjoint_left]
    intro u huX huY
    exact Finset.disjoint_left.1 hcut.2.2.2.2.2.2.2.1 (Finset.mem_filter.1 huX).2 (Finset.mem_filter.1 huY).2
  have hno_cross : ∀ u ∈ SX, ∀ v ∈ SY, ¬ (D.induce S).adj u v ∧ ¬ (D.induce S).adj v u :=
    fun u hu v hv => hcut.2.2.2.2.2.2.2.2.2 u.1 (Finset.mem_filter.1 hu).2 v.1 (Finset.mem_filter.1 hv).2
  have haS : a ∈ S := by
    by_contra ha_not
    by_cases hbS : b ∈ S
    · -- `b ∈ S`, `a ∉ S`: `IsOneSum (D.induce S) ⟨b, hbS⟩ SX SY`
      have h1sum : IsOneSum (D.induce S) ⟨b, hbS⟩ SX SY := by
        refine ⟨hSX_ne, hSY_ne, hdisj, by simp [SX, hcut.2.2.1], by simp [SY, hcut.2.2.2.2.1], ?_, hno_cross⟩
        ext u
        simp only [Finset.mem_insert, Finset.mem_union, SX, SY, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases hub : u.1 = b
        · exact Or.inl (Subtype.ext hub)
        · have hua : u.1 ≠ a := fun h => ha_not (h ▸ u.2)
          exact Or.inr (Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.2 ⟨hub, Finset.mem_erase.2 ⟨hua, Finset.mem_univ u.1⟩⟩))
      exact minimal_failure_no_oneSum hq h1sum hminS
    · -- Neither `a` nor `b` in `S`: disconnects `SX` from `SY`, contradicting strong connectivity
      obtain ⟨_, hSC, _, _⟩ := minimal_failure_strong_and_card_ge_two hminS
      have hSX_univ : SX ≠ Finset.univ := by
        intro heq
        obtain ⟨y, hy⟩ := hSY_ne
        exact Finset.disjoint_left.1 hdisj (heq ▸ Finset.mem_univ y) hy
      obtain ⟨u, huX, v, hvX, huv⟩ := (isStronglyConnected_iff_cut (D.induce S)).1 hSC SX hSX_ne hSX_univ
      have hva : v.1 ≠ a := fun h => ha_not (h ▸ v.2)
      have hvb : v.1 ≠ b := fun h => hbS (h ▸ v.2)
      have hvY : v ∈ SY := by
        rcases Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v.1⟩⟩) with hX | hY
        · exact (hvX (Finset.mem_filter.2 ⟨Finset.mem_univ v, hX⟩)).elim
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ v, hY⟩
      exact (hno_cross u huX v hvY).1 huv
  have hbS : b ∈ S := by
    by_contra hb_not
    have h1sum : IsOneSum (D.induce S) ⟨a, haS⟩ SX SY := by
      refine ⟨hSX_ne, hSY_ne, hdisj, by simp [SX, hcut.2.1], by simp [SY, hcut.2.2.2.1], ?_, hno_cross⟩
      ext u
      simp only [Finset.mem_insert, Finset.mem_union, SX, SY, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases hua : u.1 = a
      · exact Or.inl (Subtype.ext hua)
      · have hub : u.1 ≠ b := fun h => hb_not (h ▸ u.2)
        exact Or.inr (Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
          Finset.mem_erase.2 ⟨hub, Finset.mem_erase.2 ⟨hua, Finset.mem_univ u.1⟩⟩))
    exact minimal_failure_no_oneSum hq h1sum hminS
  refine ⟨haS, hbS, ?_⟩
  refine ⟨fun h => hcut.1 (congrArg Subtype.val h), by simp [hcut.2.1], by simp [hcut.2.2.1],
    by simp [hcut.2.2.2.1], by simp [hcut.2.2.2.2.1], hSX_ne, hSY_ne, hdisj, ?_, hno_cross⟩
  ext u
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
    true_and]
  constructor
  · rintro (huX | huY)
    · exact ⟨fun h => hcut.2.2.1 (by rw [h] at huX; exact huX),
        fun h => hcut.2.1 (by rw [h] at huX; exact huX)⟩
    · exact ⟨fun h => hcut.2.2.2.2.1 (by rw [h] at huY; exact huY),
        fun h => hcut.2.2.2.1 (by rw [h] at huY; exact huY)⟩
  · rintro ⟨hub, hua⟩
    have hua' : u.1 ≠ a := fun h => hua (Subtype.ext h)
    have hub' : u.1 ≠ b := fun h => hub (Subtype.ext h)
    exact Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
      Finset.mem_erase.2 ⟨hub', Finset.mem_erase.2 ⟨hua', Finset.mem_univ u.1⟩⟩)

/-- **Astra #119 Theorem 4 Corollary 1 (All-`q` Edge-Clique-Sum Closure):**
For ALL `q ≥ 2`, gluing two hereditarily weighted-`CH(q)` digraphs along an adjacent pair of
terminals (`D.adj a b ∨ D.adj b a`) preserves `HereditaryWeightedCH` and `WeightedCH`. -/
theorem edgeCliqueSum_weighted_ch_closure [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) {a b : V} {X Y : Finset V}
    (hcut : IsTwoCut D a b X Y) (hedge : D.adj a b ∨ D.adj b a)
    (hX : HereditaryWeightedCH (D.induce (insert a (insert b X))) q)
    (hY : HereditaryWeightedCH (D.induce (insert a (insert b Y))) q) :
    HereditaryWeightedCH D q ∧ WeightedCH D q := by
  have : Nonempty V := ⟨a⟩
  have hhered : HereditaryWeightedCH D q := by
    by_contra hfail
    obtain ⟨S, hSne, hminS⟩ := exists_minimal_support_of_not_hereditary hfail
    by_cases hSX : (S ∩ X).Nonempty
    · by_cases hSY : (S ∩ Y).Nonempty
      · have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
        obtain ⟨haS, hbS, hcutS⟩ := minimal_support_twoCut_spans_both hq hcut hSne hminS hSX hSY
        have hno := (minimal_failure_twoCut_serial hq hminS hcutS).1
        rcases hedge with hab | hba
        · exact hno.1 hab
        · exact hno.2 hba
      · rw [Finset.not_nonempty_iff_eq_empty] at hSY
        have hsub : S ⊆ insert a (insert b X) := by
          intro v hvS
          by_cases hva : v = a
          · subst hva; exact Finset.mem_insert_self _ _
          · by_cases hvb : v = b
            · subst hvb; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
                Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvX)
              · exfalso
                have : v ∈ S ∩ Y := Finset.mem_inter.2 ⟨hvS, hvY⟩
                rw [hSY] at this; exact Finset.notMem_empty v this
        exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) q).2 hminS.1
          (weightedCH_induce_of_subset hSne hsub hX)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSX
      have hsub : S ⊆ insert a (insert b Y) := by
        intro v hvS
        by_cases hva : v = a
        · subst hva; exact Finset.mem_insert_self _ _
        · by_cases hvb : v = b
          · subst hvb; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
              Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
            · exfalso
              have : v ∈ S ∩ X := Finset.mem_inter.2 ⟨hvS, hvX⟩
              rw [hSX] at this; exact Finset.notMem_empty v this
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvY)
      exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) q).2 hminS.1
        (weightedCH_induce_of_subset hSne hsub hY)
  exact ⟨hhered, weightedCH_of_hereditary hhered⟩

/-- **No `2`-Cut Minimal Failure at `q = 3` (Astra #119 Theorem 4 Corollary 2):**
NO minimal-support weighted `CH(3)` failure admits a `2`-vertex separator `(a, b, X, Y)`. -/
theorem minimal_failure_no_twoCut_q3 [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hmin : IsMinimalPosSupport (chSignedMat D 3))
    {a b : V} {X Y : Finset V} (hcut : IsTwoCut D a b X Y) : False := by
  have hserial_contra : ∀ (a b : V) (X Y : Finset V), IsTwoCut D a b X Y →
      outNbhd D a ⊆ X → inNbhd D b ⊆ X → outNbhd D b ⊆ Y → inNbhd D a ⊆ Y → False := by
    intro a b X Y hcut' haX hibX hbY hiaY
    obtain ⟨_, _, _, hu_pos, _, _, hMu, _, _, _⟩ := ch_minimal_failure_properties (by omega) hmin
    let B := (chSignedMat D 3)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    have hrow : ∀ i : V, u i + 3 * mass u (outNbhd D i) = T + 1 := fun i => by
      have h := hMu i
      rw [chLoadMat_mulVec] at h
      simpa using h
    have hu_nn : ∀ i : V, 0 ≤ u i := fun i => le_of_lt (hu_pos i)
    -- Proper `WeightedCH` on `X` and `Y`
    have hX_prop : X ≠ Finset.univ := fun heq => hcut'.2.1 (heq ▸ Finset.mem_univ a)
    have hY_prop : Y ≠ Finset.univ := fun heq => hcut'.2.2.2.1 (heq ▸ Finset.mem_univ a)
    have hWX : WeightedCH (D.induce X) 3 := by
      by_contra hfail
      rw [not_weightedCH_iff_hasStrictPosWitness, ← chSignedMat_principalSub] at hfail
      exact hmin.2 X hcut'.2.2.2.2.2.1 hX_prop hfail
    have hWY : WeightedCH (D.induce Y) 3 := by
      by_contra hfail
      rw [not_weightedCH_iff_hasStrictPosWitness, ← chSignedMat_principalSub] at hfail
      exact hmin.2 Y hcut'.2.2.2.2.2.2.1 hY_prop hfail
    obtain ⟨x₀, hx₀X, hx₀_le⟩ := (weightedCH_induce_iff D X 3).1 hWX u (fun v _ => hu_nn v)
    obtain ⟨y₀, hy₀Y, hy₀_le⟩ := (weightedCH_induce_iff D Y 3).1 hWY u (fun v _ => hu_nn v)
    -- `outNbhd D x₀ ⊆ insert b (outNbhd D x₀ ∩ X)` and symmetrically for `y₀`
    have hx₀_out : outNbhd D x₀ ⊆ insert b (outNbhd D x₀ ∩ X) := by
      intro z hz
      have hx₀z : D.adj x₀ z := mem_outNbhd.1 hz
      by_cases hzb : z = b
      · subst hzb; exact Finset.mem_insert_self _ _
      · have hza : z ≠ a := fun h =>
          Finset.disjoint_left.1 hcut'.2.2.2.2.2.2.2.1 hx₀X (hiaY (mem_inNbhd.2 (h ▸ hx₀z)))
        rcases Finset.mem_union.1 (hcut'.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, Finset.mem_univ z⟩⟩) with hzX | hzY
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hz, hzX⟩)
        · exact ((hcut'.2.2.2.2.2.2.2.2.2 x₀ hx₀X z hzY).1 hx₀z).elim
    have hy₀_out : outNbhd D y₀ ⊆ insert a (outNbhd D y₀ ∩ Y) := by
      intro z hz
      have hy₀z : D.adj y₀ z := mem_outNbhd.1 hz
      by_cases hza : z = a
      · subst hza; exact Finset.mem_insert_self _ _
      · have hzb : z ≠ b := fun h =>
          Finset.disjoint_left.1 hcut'.2.2.2.2.2.2.2.1 (hibX (mem_inNbhd.2 (h ▸ hy₀z))) hy₀Y
        rcases Finset.mem_union.1 (hcut'.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, Finset.mem_univ z⟩⟩) with hzX | hzY
        · exact ((hcut'.2.2.2.2.2.2.2.2.2 z hzX y₀ hy₀Y).2 hy₀z).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hz, hzY⟩)
    have hX_ineq : T + 1 ≤ mass u X + 3 * u b := by
      have h1 : mass u (outNbhd D x₀) ≤ u b + mass u (outNbhd D x₀ ∩ X) := by
        have hm := mass_mono hu_nn hx₀_out
        have hnot : b ∉ outNbhd D x₀ ∩ X := fun h => hcut'.2.2.1 (Finset.mem_inter.1 h).2
        unfold mass at hm ⊢
        rwa [Finset.sum_insert hnot] at hm
      have hr := hrow x₀
      norm_num at hx₀_le
      linarith
    have hY_ineq : T + 1 ≤ mass u Y + 3 * u a := by
      have h1 : mass u (outNbhd D y₀) ≤ u a + mass u (outNbhd D y₀ ∩ Y) := by
        have hm := mass_mono hu_nn hy₀_out
        have hnot : a ∉ outNbhd D y₀ ∩ Y := fun h => hcut'.2.2.2.1 (Finset.mem_inter.1 h).2
        unfold mass at hm ⊢
        rwa [Finset.sum_insert hnot] at hm
      have hr := hrow y₀
      norm_num at hy₀_le
      linarith
    have ha_ineq : T + 1 ≤ u a + 3 * mass u X := by
      have hm := mass_mono hu_nn haX
      linarith [hrow a]
    have hb_ineq : T + 1 ≤ u b + 3 * mass u Y := by
      have hm := mass_mono hu_nn hbY
      linarith [hrow b]
    have hpartT : T = u a + u b + mass u X + mass u Y := by
      have huniv : (Finset.univ : Finset V) = insert a (insert b (X ∪ Y)) := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
        by_cases hva : v = a
        · exact Or.inl hva
        · by_cases hvb : v = b
          · exact Or.inr (Or.inl hvb)
          · exact Or.inr (Or.inr (Finset.mem_union.1 (hcut'.2.2.2.2.2.2.2.2.1 ▸
              Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩)))
      have ha_not : a ∉ insert b (X ∪ Y) := by simp [hcut'.1, hcut'.2.1, hcut'.2.2.2.1]
      have hb_not : b ∉ X ∪ Y := by simp [hcut'.2.2.1, hcut'.2.2.2.2.1]
      dsimp only [T]
      unfold mass
      rw [huniv, Finset.sum_insert ha_not, Finset.sum_insert hb_not,
        Finset.sum_union hcut'.2.2.2.2.2.2.2.1]
      ring
    linarith
  rcases (minimal_failure_twoCut_serial (by omega) hmin hcut).2 with
    ⟨haX, hibX, hbY, hiaY, _⟩ | ⟨hbX, hiaX, haY, hibY, _⟩
  · exact hserial_contra a b X Y hcut haX hibX hbY hiaY
  · exact hserial_contra b a X Y (DirectedConnectivity.isTwoCut_swap_ab hcut) hbX hiaX haY hibY

/-- **Astra #119 Theorem 4 Corollary 2 (Arbitrary `2`-Sum Closure at `q = 3`):**
At `q = 3`, gluing ANY two hereditarily weighted-`CH(3)` digraphs along a `2`-vertex separator
`{a, b}` (adjacent OR nonadjacent!) preserves `HereditaryWeightedCH · 3` and `WeightedCH · 3`. -/
theorem twoSum_weighted_ch3_closure [Fintype V] [DecidableEq V]
    {D : Digraph V} {a b : V} {X Y : Finset V}
    (hcut : IsTwoCut D a b X Y)
    (hX : HereditaryWeightedCH (D.induce (insert a (insert b X))) 3)
    (hY : HereditaryWeightedCH (D.induce (insert a (insert b Y))) 3) :
    HereditaryWeightedCH D 3 ∧ WeightedCH D 3 := by
  have : Nonempty V := ⟨a⟩
  have hhered : HereditaryWeightedCH D 3 := by
    by_contra hfail
    obtain ⟨S, hSne, hminS⟩ := exists_minimal_support_of_not_hereditary hfail
    by_cases hSX : (S ∩ X).Nonempty
    · by_cases hSY : (S ∩ Y).Nonempty
      · have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
        obtain ⟨_, _, hcutS⟩ := minimal_support_twoCut_spans_both (by omega) hcut hSne hminS hSX hSY
        exact minimal_failure_no_twoCut_q3 hminS hcutS
      · rw [Finset.not_nonempty_iff_eq_empty] at hSY
        have hsub : S ⊆ insert a (insert b X) := by
          intro v hvS
          by_cases hva : v = a
          · subst hva; exact Finset.mem_insert_self _ _
          · by_cases hvb : v = b
            · subst hvb; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
                Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvX)
              · exfalso
                have : v ∈ S ∩ Y := Finset.mem_inter.2 ⟨hvS, hvY⟩
                rw [hSY] at this; exact Finset.notMem_empty v this
        exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) 3).2 hminS.1
          (weightedCH_induce_of_subset hSne hsub hX)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSX
      have hsub : S ⊆ insert a (insert b Y) := by
        intro v hvS
        by_cases hva : v = a
        · subst hva; exact Finset.mem_insert_self _ _
        · by_cases hvb : v = b
          · subst hvb; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
              Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
            · exfalso
              have : v ∈ S ∩ X := Finset.mem_inter.2 ⟨hvS, hvX⟩
              rw [hSX] at this; exact Finset.notMem_empty v this
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvY)
      exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) 3).2 hminS.1
        (weightedCH_induce_of_subset hSne hsub hY)
  exact ⟨hhered, weightedCH_of_hereditary hhered⟩

/-- **Astra #119 Theorem 4 Corollary 3 (Every Minimal Weighted `CH(3)` Failure Is `3`-Vertex-Connected):**
For any `QFree(3)` minimal-support weighted `CH(3)` failure `D`:
1. `4 ≤ Fintype.card V`;
2. Removing ANY subset `S` of `≤ 2` vertices leaves the underlying undirected graph connected
   (no `0`-, `1`-, or `2`-vertex separator). -/
theorem ch3_minimal_failure_threeVertexConnected [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    (hmin : IsMinimalPosSupport (chSignedMat D 3)) :
    4 ≤ Fintype.card V ∧
    (∀ S : Finset V, S.card ≤ 2 → (undirGraph (D.induce Sᶜ)).Connected) := by
  obtain ⟨hcard2, hSC, hO, _⟩ := minimal_failure_strong_and_card_ge_two hmin
  have hSF : D.SinkFree := fun v => by
    obtain ⟨y, hy⟩ := hO v
    exact ⟨y, mem_outNbhd.1 hy⟩
  have hcard4 : 4 ≤ Fintype.card V := by
    obtain ⟨m, hm1, hmV, hcyc⟩ := exists_cycle_le_card_of_sinkFree D hSF
    by_contra hlt
    have hm3 : m ≤ 3 := by omega
    exact hQ m hm1 hm3 hcyc
  refine ⟨hcard4, fun S hScard => ?_⟩
  have hSc_card : 2 ≤ Sᶜ.card := by
    have := Finset.card_compl S
    omega
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty {x : V // x ∈ Sᶜ} := hSc_ne.to_subtype
  by_contra hnot_conn
  let G := undirGraph (D.induce Sᶜ)
  let u₀ : {x : V // x ∈ Sᶜ} := Classical.arbitrary _
  let Asub : Finset {x : V // x ∈ Sᶜ} := Finset.univ.filter fun x => G.Reachable u₀ x
  have hAsub_ne : Asub.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl u₀⟩⟩
  have hAsub_prop : Asub ≠ Finset.univ := by
    intro heq
    apply hnot_conn
    refine ⟨fun x y => ?_⟩
    have hx : G.Reachable u₀ x := (Finset.mem_filter.1 (heq ▸ Finset.mem_univ x)).2
    have hy : G.Reachable u₀ y := (Finset.mem_filter.1 (heq ▸ Finset.mem_univ y)).2
    exact hx.symm.trans hy
  let Bsub : Finset {x : V // x ∈ Sᶜ} := Asubᶜ
  have hBsub_ne : Bsub.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
    exact hAsub_prop hemp
  let A : Finset V := Asub.map ⟨Subtype.val, Subtype.val_injective⟩
  let B : Finset V := Bsub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hAne : A.Nonempty := hAsub_ne.map
  have hBne : B.Nonempty := hBsub_ne.map
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_map.1 hvA with ⟨x, hxA, rfl⟩
    rcases Finset.mem_map.1 hvB with ⟨y, hyB, hyx⟩
    have : y = x := Subtype.ext hyx
    subst this
    exact (Finset.mem_compl.1 hyB) hxA
  have hunion : A ∪ B = Sᶜ := by
    ext v
    simp only [Finset.mem_union, A, B, Finset.mem_map, Function.Embedding.coeFn_mk, Bsub,
      Finset.mem_compl]
    constructor
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact Finset.mem_compl.1 x.2
    · intro hv
      by_cases hreach : ⟨v, Finset.mem_compl.2 hv⟩ ∈ Asub
      · exact Or.inl ⟨⟨v, Finset.mem_compl.2 hv⟩, hreach, rfl⟩
      · exact Or.inr ⟨⟨v, Finset.mem_compl.2 hv⟩, hreach, rfl⟩
  have hno_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ D.adj u v ∧ ¬ D.adj v u := by
    intro u huA v hvB
    rcases Finset.mem_map.1 huA with ⟨x, hxA, rfl⟩
    rcases Finset.mem_map.1 hvB with ⟨y, hyB, rfl⟩
    have hrx : G.Reachable u₀ x := (Finset.mem_filter.1 hxA).2
    have hnry : ¬ G.Reachable u₀ y := fun hr =>
      (Finset.mem_compl.1 hyB) (Finset.mem_filter.2 ⟨Finset.mem_univ y, hr⟩)
    exact ⟨fun huv => hnry (hrx.trans (SimpleGraph.Adj.reachable (Or.inl huv))),
      fun hvu => hnry (hrx.trans (SimpleGraph.Adj.reachable (Or.inr hvu)))⟩
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hSemp : S = ∅ := Finset.card_eq_zero.1 h0
    have hAuniv : A ≠ Finset.univ := fun heq => by
      obtain ⟨b, hb⟩ := hBne
      exact Finset.disjoint_left.1 hdisj (heq ▸ Finset.mem_univ b) hb
    obtain ⟨u, huA, v, hvA, huv⟩ := (isStronglyConnected_iff_cut D).1 hSC A hAne hAuniv
    have hvB : v ∈ B := by
      have hvAB : v ∈ A ∪ B := by rw [hunion, hSemp]; simp
      exact (Finset.mem_union.1 hvAB).resolve_left hvA
    exact (hno_cross u huA v hvB).1 huv
  · obtain ⟨c, hcS⟩ := Finset.card_eq_one.1 h1
    have h1sum : IsOneSum D c A B := by
      refine ⟨hAne, hBne, hdisj, ?_, ?_, ?_, hno_cross⟩
      · intro hcA
        have hcSc : c ∈ Sᶜ := hunion ▸ Finset.mem_union_left B hcA
        exact (Finset.mem_compl.1 hcSc) (hcS ▸ Finset.mem_singleton_self c)
      · intro hcB
        have hcSc : c ∈ Sᶜ := hunion ▸ Finset.mem_union_right A hcB
        exact (Finset.mem_compl.1 hcSc) (hcS ▸ Finset.mem_singleton_self c)
      · rw [hunion, hcS]
        ext v; simp
    exact minimal_failure_no_oneSum (by omega) h1sum hmin
  · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.1 h2
    have h2cut : IsTwoCut D a b A B := by
      have hnot_in : ∀ t ∈ ({a, b} : Finset V), t ∉ A ∧ t ∉ B := fun t ht =>
        ⟨fun htA => (Finset.mem_compl.1 (hunion ▸ Finset.mem_union_left B htA)) (hSab ▸ ht),
         fun htB => (Finset.mem_compl.1 (hunion ▸ Finset.mem_union_right A htB)) (hSab ▸ ht)⟩
      refine ⟨hab, (hnot_in a (Finset.mem_insert_self a {b})).1,
        (hnot_in b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1,
        (hnot_in a (Finset.mem_insert_self a {b})).2,
        (hnot_in b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2,
        hAne, hBne, hdisj, ?_, hno_cross⟩
      rw [hunion, hSab]
      ext v
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or,
        Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    exact minimal_failure_no_twoCut_q3 hmin h2cut

/-- **Acyclic Exit Layer Compression Lemma (Astra #119 §2.2):**
In a strongly connected digraph `D` with an acyclic nonempty subset `S` whose only external exits go
to a single vertex `b ∉ S`, every `x ∈ S` reaches `b` inside `insert b S`; defining `d(x)` as the
minimum length of a directed walk in `insert b S` from `x` to `b`, for any `L ≥ 1` with
`{x ∈ S | L ≤ d(x)}` nonempty, the capped distance layers `Layer 0 = {b}`,
`Layer j = {x ∈ S | d(x) = j}` (`1 ≤ j < L`), `Layer L = {x ∈ S | L ≤ d(x)}` partition `insert b S`,
and EVERY layer `1 ≤ j ≤ L` contains a vertex `x_j ∈ Layer j` with `outNbhd D x_j ⊆ Layer (j - 1)`. -/
private lemma acyclic_exit_layer_compression [Fintype V] [DecidableEq V]
    {D : Digraph V} (hSC : D.IsStronglyConnected)
    {b : V} {S : Finset V} (hbS : b ∉ S) (hA : IsAcyclic (D.induce S))
    (hexit : ∀ x ∈ S, ∀ y : V, D.adj x y → y ∈ S ∨ y = b) :
    ∃ distB : V → ℕ,
      (∀ x ∈ S, 1 ≤ distB x ∧ ReachIn D (distB x) x b) ∧
      (∀ x (hx : x ∈ S), ∀ k : ℕ, 1 ≤ k → ReachIn (D.induce (insert b S)) k
        ⟨x, Finset.mem_insert_of_mem hx⟩ ⟨b, Finset.mem_insert_self b S⟩ → distB x ≤ k) ∧
      (∀ (L : ℕ), 1 ≤ L → (∃ x ∈ S, L ≤ distB x) →
        let Layer : ℕ → Finset V := fun j =>
          if j = 0 then {b}
          else if j < L then S.filter fun x => distB x = j
          else S.filter fun x => L ≤ distB x
        (∀ j : ℕ, 1 ≤ j → j ≤ L → ∃ x ∈ Layer j, outNbhd D x ⊆ Layer (j - 1)) ∧
        (Finset.range (L + 1)).biUnion Layer = insert b S ∧
        ((Finset.range (L + 1) : Set ℕ).PairwiseDisjoint Layer)) := by
  -- Every `x ∈ S` reaches `b` inside `insert b S` in `k ≥ 1` steps
  have hreach_b : ∀ x (hx : x ∈ S), ∃ k : ℕ, 1 ≤ k ∧
      ReachIn (D.induce (insert b S)) k ⟨x, Finset.mem_insert_of_mem hx⟩
        ⟨b, Finset.mem_insert_self b S⟩ := by
    intro x hxS
    have hxb : x ≠ b := fun h => hbS (h ▸ hxS)
    have htr : Relation.TransGen D.adj x b :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC x b)).resolve_left hxb.symm
    obtain ⟨k, hk1, hr⟩ := exists_reachIn_of_transGen htr
    obtain ⟨w, hw0, hwlast, hsteps⟩ := exists_walkFun_of_reachIn hr
    have hex_out : ∃ m : ℕ, ∃ hm : m ≤ k, w ⟨m, by omega⟩ ∉ S :=
      ⟨k, le_rfl, by
        rw [show (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl, hwlast]
        exact hbS⟩
    set m₀ : ℕ := Nat.find hex_out
    have hm₀_spec := Nat.find_spec hex_out
    change ∃ hm : m₀ ≤ k, w ⟨m₀, by omega⟩ ∉ S at hm₀_spec
    obtain ⟨hm₀_le, hm₀_not⟩ := hm₀_spec
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      have hnot0 : w 0 ∉ S := by
        have hfin : (⟨m₀, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hm0
        rwa [hfin] at hm₀_not
      exact hnot0 (hw0.symm ▸ hxS)
    have hprev_in : ∀ t : ℕ, (ht : t < m₀) → w ⟨t, by omega⟩ ∈ S := by
      intro t ht
      by_contra hnot
      exact Nat.find_min hex_out ht ⟨le_trans (le_of_lt ht) hm₀_le, hnot⟩
    have hm₀_eq_b : w ⟨m₀, by omega⟩ = b := by
      have hp := hprev_in (m₀ - 1) (by omega)
      have hadj : D.adj (w ⟨m₀ - 1, by omega⟩) (w ⟨m₀, by omega⟩) := by
        have h1 : (⟨m₀ - 1, by omega⟩ : Fin k).castSucc = ⟨m₀ - 1, by omega⟩ := Fin.ext rfl
        have h2 : (⟨m₀ - 1, by omega⟩ : Fin k).succ = ⟨m₀, by omega⟩ := Fin.ext (by dsimp; omega)
        simpa only [h1, h2] using hsteps ⟨m₀ - 1, by omega⟩
      exact (hexit _ hp _ hadj).resolve_left hm₀_not
    -- Build the induced walk of length `m₀` inside `insert b S`
    have hin_ins : ∀ t : ℕ, (ht : t ≤ m₀) → w ⟨t, by omega⟩ ∈ insert b S := fun t ht => by
      by_cases htm : t = m₀
      · subst htm; rw [hm₀_eq_b]; exact Finset.mem_insert_self b S
      · exact Finset.mem_insert_of_mem (hprev_in t (by omega))
    have hbuild : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d ≤ m₀),
        ReachIn (D.induce (insert b S)) d
          ⟨w ⟨a, by omega⟩, hin_ins a (by omega)⟩
          ⟨w ⟨a + d, by omega⟩, hin_ins (a + d) ha⟩ := by
      intro d
      induction d with
      | zero => intro a _; rfl
      | succ d ih =>
        intro a ha
        have hadj : D.adj (w ⟨a, by omega⟩) (w ⟨a + 1, by omega⟩) := by
          have h1 : (⟨a, by omega⟩ : Fin k).castSucc = ⟨a, by omega⟩ := Fin.ext rfl
          have h2 : (⟨a, by omega⟩ : Fin k).succ = ⟨a + 1, by omega⟩ := Fin.ext rfl
          simpa only [h1, h2] using hsteps ⟨a, by omega⟩
        have hrest := ih (a + 1) (by omega)
        have hfin : (⟨w ⟨a + 1 + d, by omega⟩, hin_ins (a + 1 + d) (by omega)⟩ : {v : V // v ∈ insert b S}) =
            ⟨w ⟨a + (d + 1), by omega⟩, hin_ins (a + (d + 1)) ha⟩ :=
          Subtype.ext (congrArg w (Fin.ext (by dsimp; omega)))
        rw [hfin] at hrest
        exact ⟨⟨w ⟨a + 1, by omega⟩, hin_ins (a + 1) (by omega)⟩, hadj, hrest⟩
    refine ⟨m₀, hm₀_pos, ?_⟩
    have h0 := hbuild m₀ 0 (by omega)
    have hs1 : (⟨w ⟨0, by omega⟩, hin_ins 0 (by omega)⟩ : {v : V // v ∈ insert b S}) =
        ⟨x, Finset.mem_insert_of_mem hxS⟩ := Subtype.ext hw0
    have hs2 : (⟨w ⟨0 + m₀, by omega⟩, hin_ins (0 + m₀) (by omega)⟩ : {v : V // v ∈ insert b S}) =
        ⟨b, Finset.mem_insert_self b S⟩ := Subtype.ext (by simpa using hm₀_eq_b)
    rwa [hs1, hs2] at h0
  let distB : V → ℕ := fun x => if hx : x ∈ S then Nat.find (hreach_b x hx) else 0
  have hlift : ∀ {k : ℕ} {u v : {x : V // x ∈ insert b S}},
      ReachIn (D.induce (insert b S)) k u v → ReachIn D k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨w.1, huw, ih hwv⟩
  have hdist_spec : ∀ x (hx : x ∈ S),
      1 ≤ distB x ∧
      ReachIn (D.induce (insert b S)) (distB x)
        ⟨x, Finset.mem_insert_of_mem hx⟩ ⟨b, Finset.mem_insert_self b S⟩ := fun x hx => by
    simp only [distB, hx, ↓reduceDIte]
    exact Nat.find_spec (hreach_b x hx)
  have hdist_min : ∀ x (hx : x ∈ S) (k : ℕ), 1 ≤ k →
      ReachIn (D.induce (insert b S)) k ⟨x, Finset.mem_insert_of_mem hx⟩ ⟨b, Finset.mem_insert_self b S⟩ →
      distB x ≤ k := fun x hx k hk hr => by
    simp only [distB, hx, ↓reduceDIte]
    exact Nat.find_min' (hreach_b x hx) ⟨hk, hr⟩
  have hdist_step_le : ∀ x ∈ S, ∀ y ∈ S, D.adj x y → distB x ≤ distB y + 1 := by
    intro x hx y hy hxy
    have hry := (hdist_spec y hy).2
    exact hdist_min x hx (distB y + 1) (by omega) ⟨⟨y, Finset.mem_insert_of_mem hy⟩, hxy, hry⟩
  have hdist_eq1_of_adj_b : ∀ x ∈ S, D.adj x b → distB x = 1 := by
    intro x hx hxb
    have hge := (hdist_spec x hx).1
    have hle := hdist_min x hx 1 le_rfl ⟨⟨b, Finset.mem_insert_self b S⟩, hxb, rfl⟩
    omega
  have hex_next : ∀ x ∈ S, 2 ≤ distB x → ∃ y ∈ S, D.adj x y ∧ distB y = distB x - 1 := by
    intro x hx hge2
    have hspec := (hdist_spec x hx).2
    have hrew : distB x = (distB x - 1) + 1 := by omega
    rw [hrew] at hspec
    rcases hspec with ⟨y, hxy, hyb⟩
    have hyS : y.1 ∈ S := by
      rcases Finset.mem_insert.1 y.2 with hyb_eq | hyS
      · exfalso
        have h1 := hdist_eq1_of_adj_b x hx (hyb_eq ▸ hxy)
        omega
      · exact hyS
    have hle : distB y.1 ≤ distB x - 1 := hdist_min y.1 hyS (distB x - 1) (by omega) hyb
    have hge : distB x ≤ distB y.1 + 1 := hdist_step_le x hx y.1 hyS hxy
    exact ⟨y.1, hyS, hxy, by omega⟩
  refine ⟨distB, fun x hx => ⟨(hdist_spec x hx).1, hlift (hdist_spec x hx).2⟩, hdist_min, ?_⟩
  intro L hL1 hTailL_ne
  let Layer : ℕ → Finset V := fun j =>
    if j = 0 then {b}
    else if j < L then S.filter fun x => distB x = j
    else S.filter fun x => L ≤ distB x
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hjL
    let Tail : Finset V := S.filter fun x => j ≤ distB x
    have hTail_ne : Tail.Nonempty := by
      obtain ⟨x, hxS, hxL⟩ := hTailL_ne
      exact ⟨x, Finset.mem_filter.2 ⟨hxS, le_trans hjL hxL⟩⟩
    have : Nonempty {x : V // x ∈ Tail} := hTail_ne.to_subtype
    have hTail_acyc : IsAcyclic (D.induce Tail) := by
      have hsub : ∀ v ∈ Tail, v ∈ S := fun v hv => (Finset.mem_filter.1 hv).1
      intro k hk ⟨v, hv⟩
      have hliftT : ∀ {m : ℕ} {a c : {x : V // x ∈ Tail}},
          ReachIn (D.induce Tail) m a c → ReachIn (D.induce S) m ⟨a.1, hsub a.1 a.2⟩ ⟨c.1, hsub c.1 c.2⟩ := by
        intro m
        induction m with
        | zero => intro a c h; change a = c at h; subst h; rfl
        | succ m ih => rintro a c ⟨w, haw, hwc⟩; exact ⟨⟨w.1, hsub w.1 w.2⟩, haw, ih hwc⟩
      exact hA k hk ⟨⟨v.1, hsub v.1 v.2⟩, hliftT hv⟩
    obtain ⟨xj, hxj_sink⟩ := exists_sink_of_isAcyclic hTail_acyc
    have hxjS : xj.1 ∈ S := (Finset.mem_filter.1 xj.2).1
    have hxj_ge : j ≤ distB xj.1 := (Finset.mem_filter.1 xj.2).2
    have hno_out_tail : ∀ y ∈ Tail, ¬ D.adj xj.1 y := by
      intro y hy hadj
      have hm : (⟨y, hy⟩ : {v : V // v ∈ Tail}) ∈ outNbhd (D.induce Tail) xj := mem_outNbhd.2 hadj
      rw [hxj_sink] at hm; exact Finset.notMem_empty _ hm
    have hxj_layer : xj.1 ∈ Layer j := by
      dsimp only [Layer]
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      split_ifs with hlt
      · refine Finset.mem_filter.2 ⟨hxjS, ?_⟩
        by_contra hne
        have hgt : j + 1 ≤ distB xj.1 := by omega
        obtain ⟨y, hyS, hxy, hdy⟩ := hex_next xj.1 hxjS (by omega)
        exact hno_out_tail y (Finset.mem_filter.2 ⟨hyS, by omega⟩) hxy
      · exact Finset.mem_filter.2 ⟨hxjS, by omega⟩
    refine ⟨xj.1, hxj_layer, fun y hy => ?_⟩
    have hxy : D.adj xj.1 y := mem_outNbhd.1 hy
    rcases hexit xj.1 hxjS y hxy with hyS | rfl
    · have hynot : ¬ j ≤ distB y := fun hge =>
        hno_out_tail y (Finset.mem_filter.2 ⟨hyS, hge⟩) hxy
      have hdy_ge1 : 1 ≤ distB y := (hdist_spec y hyS).1
      have hdy_eq : distB y = j - 1 := by
        have hstep := hdist_step_le xj.1 hxjS y hyS hxy
        omega
      have hj2 : 2 ≤ j := by omega
      dsimp only [Layer]
      have hjm1_ne0 : j - 1 ≠ 0 := by omega
      have hjm1_ltL : j - 1 < L := by omega
      simp only [hjm1_ne0, hjm1_ltL, ↓reduceIte, Finset.mem_filter]
      exact ⟨hyS, hdy_eq⟩
    · have hdx1 : distB xj.1 = 1 := hdist_eq1_of_adj_b xj.1 hxjS hxy
      have hj1_eq : j = 1 := by omega
      rw [hj1_eq]
      simp
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨j, _, hv⟩
      split_ifs at hv
      · exact Or.inl (Finset.mem_singleton.1 hv)
      · exact Or.inr (Finset.mem_filter.1 hv).1
      · exact Or.inr (Finset.mem_filter.1 hv).1
    · rintro (rfl | hvS)
      · exact ⟨0, by omega, by simp⟩
      · by_cases hlt : distB v < L
        · have hd1 : 1 ≤ distB v := (hdist_spec v hvS).1
          refine ⟨distB v, by omega, ?_⟩
          have hd0 : distB v ≠ 0 := by omega
          simpa [hd0, hlt] using hvS
        · refine ⟨L, by omega, ?_⟩
          have hL0 : L ≠ 0 := by omega
          simp only [hL0, lt_irrefl, ↓reduceIte, Finset.mem_filter]
          exact ⟨hvS, by omega⟩
  · intro i hi j hj hij
    have hi_le : i ≤ L := by
      have := Finset.mem_range.1 hi; omega
    have hj_le : j ≤ L := by
      have := Finset.mem_range.1 hj; omega
    change Disjoint (Layer i) (Layer j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    dsimp only [Layer] at hxi hxj
    by_cases hi0 : i = 0
    · simp only [hi0, ↓reduceIte, Finset.mem_singleton] at hxi
      have hj0 : j ≠ 0 := fun h => hij (hi0.trans h.symm)
      simp only [hj0, ↓reduceIte] at hxj
      split_ifs at hxj
      · exact hbS (hxi ▸ (Finset.mem_filter.1 hxj).1)
      · exact hbS (hxi ▸ (Finset.mem_filter.1 hxj).1)
    · by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte, Finset.mem_singleton] at hxj
        simp only [hi0, ↓reduceIte] at hxi
        split_ifs at hxi
        · exact hbS (hxj ▸ (Finset.mem_filter.1 hxi).1)
        · exact hbS (hxj ▸ (Finset.mem_filter.1 hxi).1)
      · simp only [hi0, hj0, ↓reduceIte] at hxi hxj
        by_cases hiL : i < L <;> by_cases hjL : j < L
        · simp only [hiL, hjL, ↓reduceIte, Finset.mem_filter] at hxi hxj
          exact hij (hxi.2.symm.trans hxj.2)
        · simp only [hiL, hjL, ↓reduceIte, Finset.mem_filter] at hxi hxj
          omega
        · simp only [hiL, hjL, ↓reduceIte, Finset.mem_filter] at hxi hxj
          omega
        · omega

/-- **Astra #119 §2.2 (Feedback Vertex Set `≤ 1` Exact Weighted `CH(q)`, all `q ≥ 2`):**
Every finite `QFree(q)` digraph (`q ≥ 2`) with a feedback vertex set `F` of size `≤ 1`
(`IsAcyclic (D.induce Fᶜ)`) satisfies `HereditaryWeightedCH D q` (and `WeightedCH D q` when nonempty). -/
theorem fvs_le_one_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree D q)
    {F : Finset V} (hFcard : F.card ≤ 1) (hA : IsAcyclic (D.induce Fᶜ)) :
    HereditaryWeightedCH D q ∧ (Nonempty V → WeightedCH D q) := by
  have hhered : HereditaryWeightedCH D q := by
    by_contra hfail
    obtain ⟨S₀, hS₀ne, hmin⟩ := exists_minimal_support_of_not_hereditary hfail
    let D' := D.induce S₀
    have : Nonempty {x : V // x ∈ S₀} := hS₀ne.to_subtype
    have hQ' : GaloisResidual.QFree D' q := qFree_induce' D S₀ hQ
    obtain ⟨hcard2, hSC, hO, _⟩ := minimal_failure_strong_and_card_ge_two hmin
    let F' : Finset {x : V // x ∈ S₀} := Finset.univ.filter fun x => x.1 ∈ F
    have hF'card : F'.card ≤ 1 := by
      have hinj : (F'.map ⟨Subtype.val, Subtype.val_injective⟩).card ≤ F.card :=
        Finset.card_le_card fun v hv => by
          rcases Finset.mem_map.1 hv with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.1 hx).2
      rw [Finset.card_map] at hinj
      omega
    have hA' : IsAcyclic (D'.induce F'ᶜ) := by
      have hmemFc : ∀ u : {x : {y : V // y ∈ S₀} // x ∈ F'ᶜ}, u.1.1 ∈ Fᶜ := fun u => by
        have hu := Finset.mem_compl.1 u.2
        simp only [F', Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_compl.2 hu
      have hlift : ∀ {k : ℕ} {a c : {x : {y : V // y ∈ S₀} // x ∈ F'ᶜ}},
          ReachIn (D'.induce F'ᶜ) k a c →
          ReachIn (D.induce Fᶜ) k ⟨a.1.1, hmemFc a⟩ ⟨c.1.1, hmemFc c⟩ := by
        intro k
        induction k with
        | zero => intro a c h; change a = c at h; exact Subtype.ext (congrArg (fun z => z.1.1) h)
        | succ k ih =>
          rintro a c ⟨w, haw, hwc⟩
          exact ⟨⟨w.1.1, hmemFc w⟩, haw, ih hwc⟩
      intro k hk ⟨v, hv⟩
      exact hA k hk ⟨⟨v.1.1, hmemFc v⟩, hlift hv⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hF'card with h0 | h1
    · have hF'emp : F' = ∅ := Finset.card_eq_zero.1 h0
      have hSF : D'.SinkFree := fun v => by
        obtain ⟨y, hy⟩ := hO v; exact ⟨y, mem_outNbhd.1 hy⟩
      obtain ⟨m, hm1, _, ⟨v, hv⟩⟩ := exists_cycle_le_card_of_sinkFree D' hSF
      have hmem : ∀ u : {x : V // x ∈ S₀}, u ∈ F'ᶜ := fun u => by simp [hF'emp]
      have hlift0 : ∀ {k : ℕ} {a c : {x : V // x ∈ S₀}},
          ReachIn D' k a c → ReachIn (D'.induce F'ᶜ) k ⟨a, hmem a⟩ ⟨c, hmem c⟩ := by
        intro k
        induction k with
        | zero => intro a c h; change a = c at h; exact Subtype.ext h
        | succ k ih => rintro a c ⟨w, haw, hwc⟩; exact ⟨⟨w, hmem w⟩, haw, ih hwc⟩
      exact hA' m hm1 ⟨⟨v, hmem v⟩, hlift0 hv⟩
    · obtain ⟨r, hrF'⟩ := Finset.card_eq_one.1 h1
      let S : Finset {x : V // x ∈ S₀} := Finset.univ.erase r
      have hSeq : S = F'ᶜ := by ext x; simp [S, hrF']
      have hSA : IsAcyclic (D'.induce S) := hSeq.symm ▸ hA'
      have hexit : ∀ x ∈ S, ∀ y, D'.adj x y → y ∈ S ∨ y = r := fun _ _ y _ => by
        by_cases hyr : y = r
        · exact Or.inr hyr
        · exact Or.inl (Finset.mem_erase.2 ⟨hyr, Finset.mem_univ y⟩)
      obtain ⟨distB, hdist_reach, _, hlayer⟩ :=
        acyclic_exit_layer_compression hSC (Finset.notMem_erase r _) hSA hexit
      -- Every `x ∈ outNbhd D' r` lies in `S` and has `q ≤ distB x` by `QFree D' q`!
      have hout_ge : ∀ x ∈ outNbhd D' r, x ∈ S ∧ q ≤ distB x := by
        intro x hx
        have hrx : D'.adj r x := mem_outNbhd.1 hx
        have hxr : x ≠ r := fun h => D'.loopless r (h ▸ hrx)
        have hxS : x ∈ S := Finset.mem_erase.2 ⟨hxr, Finset.mem_univ x⟩
        refine ⟨hxS, ?_⟩
        by_contra hlt
        have hcyc : ReachIn D' (distB x + 1) r r := ⟨x, hrx, (hdist_reach x hxS).2⟩
        exact hQ' (distB x + 1) (by omega) (by omega) ⟨r, hcyc⟩
      obtain ⟨x₀, hx₀⟩ := hO r
      obtain ⟨hstep, hcov, hpw⟩ := hlayer q (by omega) ⟨x₀, (hout_ge x₀ hx₀).1, (hout_ge x₀ hx₀).2⟩
      let Layer : ℕ → Finset {x : V // x ∈ S₀} := fun j =>
        if j = 0 then {r}
        else if j < q then S.filter fun x => distB x = j
        else S.filter fun x => q ≤ distB x
      obtain ⟨_, _, _, hu_pos, _, _, hMu, _, _, _⟩ := ch_minimal_failure_properties hq hmin
      let u := (chSignedMat D' q)⁻¹ *ᵥ fun _ => 1
      let T : ℝ := ∑ i, u i
      have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu_pos i)
      have hrow : ∀ i, u i + (q : ℝ) * mass u (outNbhd D' i) = T + 1 := fun i => by
        dsimp only [u, T, D']
        have h := hMu i
        rw [chLoadMat_mulVec] at h
        exact h
      have hLayer_ineq : ∀ j : ℕ, 1 ≤ j → j ≤ q →
          T + 1 ≤ mass u (Layer j) + (q : ℝ) * mass u (Layer (j - 1)) := by
        intro j hj1 hjq
        obtain ⟨xj, hxjL, hxj_out⟩ := hstep j hj1 hjq
        have h1 : u xj ≤ mass u (Layer j) := mass_le_of_mem hu_nn hxjL
        have h2 : mass u (outNbhd D' xj) ≤ mass u (Layer (j - 1)) := mass_mono hu_nn hxj_out
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith [hrow xj]
      have hLayer0_ineq : T + 1 ≤ mass u (Layer 0) + (q : ℝ) * mass u (Layer q) := by
        have hout_sub : outNbhd D' r ⊆ Layer q := fun x hx => by
          dsimp only [Layer]
          have hq0 : q ≠ 0 := by omega
          simp only [hq0, lt_irrefl, ↓reduceIte, Finset.mem_filter]
          exact hout_ge x hx
        have hL0 : mass u (Layer 0) = u r := by simp [Layer, mass]
        have h2 := mass_mono hu_nn hout_sub
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith [hrow r]
      -- Sum the `q + 1` layer inequalities
      have hsum_L : ∑ j ∈ Finset.range (q + 1), mass u (Layer j) = T := by
        have hbi : (Finset.range (q + 1)).biUnion Layer = Finset.univ := by
          rw [hcov]
          ext v; simp
        dsimp only [T]
        change ∑ j ∈ Finset.range (q + 1), ∑ v ∈ Layer j, u v = ∑ v ∈ Finset.univ, u v
        rw [← Finset.sum_biUnion hpw, hbi]
      have hsum_ineq : ∑ j ∈ Finset.range (q + 1), (T + 1) ≤
          ∑ j ∈ Finset.range (q + 1), (mass u (Layer j) + (q : ℝ) * mass u (Layer (if j = 0 then q else j - 1))) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ q := by have := Finset.mem_range.1 hj; omega
        by_cases hj0 : j = 0
        · subst hj0; simpa using hLayer0_ineq
        · simp only [hj0, ↓reduceIte]
          exact hLayer_ineq j (by omega) hj_le
      have hshift_sum : ∑ j ∈ Finset.range (q + 1), mass u (Layer (if j = 0 then q else j - 1)) =
          ∑ j ∈ Finset.range (q + 1), mass u (Layer j) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ineq
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sum, hsum_L] at hsum_ineq
      push_cast at hsum_ineq
      have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      nlinarith
  exact ⟨hhered, fun _ => weightedCH_of_hereditary hhered⟩

private lemma minimal_failure_twoCut_acyclic_interiors_false [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQG : GaloisResidual.QFree G q)
    (hminG : IsMinimalPosSupport (chSignedMat G q))
    {a' b' : V} {X' Y' : Finset V} (hcutG : IsTwoCut G a' b' X' Y')
    (hAX' : IsAcyclic (G.induce X')) (hAY' : IsAcyclic (G.induce Y'))
    (haX : outNbhd G a' ⊆ X') (hibX : inNbhd G b' ⊆ X')
    (hbY : outNbhd G b' ⊆ Y') (hiaY : inNbhd G a' ⊆ Y') : False := by
  obtain ⟨_, hSC, hOG, _⟩ := minimal_failure_strong_and_card_ge_two hminG
  have hexitX : ∀ x ∈ X', ∀ z, G.adj x z → z ∈ X' ∨ z = b' := by
    intro x hx z hxz
    by_cases hzb : z = b'
    · exact Or.inr hzb
    · have hza : z ≠ a' := fun h =>
        Finset.disjoint_left.1 hcutG.2.2.2.2.2.2.2.1 hx (hiaY (mem_inNbhd.2 (h ▸ hxz)))
      rcases Finset.mem_union.1 (hcutG.2.2.2.2.2.2.2.2.1 ▸
          Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, Finset.mem_univ z⟩⟩) with hzX | hzY
      · exact Or.inl hzX
      · exact ((hcutG.2.2.2.2.2.2.2.2.2 x hx z hzY).1 hxz).elim
  have hexitY : ∀ y ∈ Y', ∀ z, G.adj y z → z ∈ Y' ∨ z = a' := by
    intro y hy z hyz
    by_cases hza : z = a'
    · exact Or.inr hza
    · have hzb : z ≠ b' := fun h =>
        Finset.disjoint_left.1 hcutG.2.2.2.2.2.2.2.1 (hibX (mem_inNbhd.2 (h ▸ hyz))) hy
      rcases Finset.mem_union.1 (hcutG.2.2.2.2.2.2.2.2.1 ▸
          Finset.mem_erase.2 ⟨hzb, Finset.mem_erase.2 ⟨hza, Finset.mem_univ z⟩⟩) with hzX | hzY
      · exact ((hcutG.2.2.2.2.2.2.2.2.2 z hzX y hy).2 hyz).elim
      · exact Or.inl hzY
  obtain ⟨distB, hdistB_reach, _, hlayerX⟩ :=
    acyclic_exit_layer_compression hSC hcutG.2.2.1 hAX' hexitX
  obtain ⟨distA, hdistA_reach, _, hlayerY⟩ :=
    acyclic_exit_layer_compression hSC hcutG.2.2.2.1 hAY' hexitY
  obtain ⟨x_min, hx_min_O, hx_min_le⟩ := (outNbhd G a').exists_min_image distB (hOG a')
  obtain ⟨y_min, hy_min_O, hy_min_le⟩ := (outNbhd G b').exists_min_image distA (hOG b')
  set LX : ℕ := distB x_min
  set LY : ℕ := distA y_min
  have hLX1 : 1 ≤ LX := (hdistB_reach x_min (haX hx_min_O)).1
  have hLY1 : 1 ≤ LY := (hdistA_reach y_min (hbY hy_min_O)).1
  have hsum_ge : q + 1 ≤ LX + LY + 2 := by
    by_contra hlt
    have hr1 : ReachIn G (LX + 1) a' b' :=
      ⟨x_min, mem_outNbhd.1 hx_min_O, (hdistB_reach x_min (haX hx_min_O)).2⟩
    have hr2 : ReachIn G (LY + 1) b' a' :=
      ⟨y_min, mem_outNbhd.1 hy_min_O, (hdistA_reach y_min (hbY hy_min_O)).2⟩
    exact hQG ((LX + 1) + (LY + 1)) (by omega) (by omega) ⟨a', reachIn_trans hr1 hr2⟩
  obtain ⟨hstepX, hcovX, hpwX⟩ := hlayerX LX hLX1 ⟨x_min, haX hx_min_O, le_rfl⟩
  obtain ⟨hstepY, hcovY, hpwY⟩ := hlayerY LY hLY1 ⟨y_min, hbY hy_min_O, le_rfl⟩
  let LayX : ℕ → Finset V := fun j =>
    if j = 0 then {b'} else if j < LX then X'.filter fun x => distB x = j else X'.filter fun x => LX ≤ distB x
  let LayY : ℕ → Finset V := fun j =>
    if j = 0 then {a'} else if j < LY then Y'.filter fun y => distA y = j else Y'.filter fun y => LY ≤ distA y
  obtain ⟨_, _, _, hu_pos, _, _, hMu, _, _, _⟩ := ch_minimal_failure_properties hq hminG
  let u := (chSignedMat G q)⁻¹ *ᵥ fun _ => 1
  let T : ℝ := ∑ i, u i
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu_pos i)
  have hrow : ∀ i, u i + (q : ℝ) * mass u (outNbhd G i) = T + 1 := fun i => by
    have h := hMu i; rw [chLoadMat_mulVec] at h; simpa using h
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hX_in : ∀ j, 1 ≤ j → j ≤ LX → T + 1 ≤ mass u (LayX j) + (q : ℝ) * mass u (LayX (j - 1)) := by
    intro j hj1 hjL
    obtain ⟨xj, hxjL, hxjO⟩ := hstepX j hj1 hjL
    have h1 := mass_le_of_mem hu_nn hxjL
    have h2 := mass_mono hu_nn hxjO
    nlinarith [hrow xj]
  have hY_in : ∀ j, 1 ≤ j → j ≤ LY → T + 1 ≤ mass u (LayY j) + (q : ℝ) * mass u (LayY (j - 1)) := by
    intro j hj1 hjL
    obtain ⟨yj, hyjL, hyjO⟩ := hstepY j hj1 hjL
    have h1 := mass_le_of_mem hu_nn hyjL
    have h2 := mass_mono hu_nn hyjO
    nlinarith [hrow yj]
  have ha_in : T + 1 ≤ mass u (LayY 0) + (q : ℝ) * mass u (LayX LX) := by
    have hsub : outNbhd G a' ⊆ LayX LX := fun x hx => by
      dsimp only [LayX]
      have hL0 : LX ≠ 0 := by omega
      simp only [hL0, lt_irrefl, ↓reduceIte, Finset.mem_filter]
      exact ⟨haX hx, hx_min_le x hx⟩
    have h0 : mass u (LayY 0) = u a' := by simp [LayY, mass]
    have h2 := mass_mono hu_nn hsub
    nlinarith [hrow a']
  have hb_in : T + 1 ≤ mass u (LayX 0) + (q : ℝ) * mass u (LayY LY) := by
    have hsub : outNbhd G b' ⊆ LayY LY := fun y hy => by
      dsimp only [LayY]
      have hL0 : LY ≠ 0 := by omega
      simp only [hL0, lt_irrefl, ↓reduceIte, Finset.mem_filter]
      exact ⟨hbY hy, hy_min_le y hy⟩
    have h0 : mass u (LayX 0) = u b' := by simp [LayX, mass]
    have h2 := mass_mono hu_nn hsub
    nlinarith [hrow b']
  have hsumX : ∑ j ∈ Finset.range (LX + 1), mass u (LayX j) = mass u (insert b' X') := by
    change ∑ j ∈ Finset.range (LX + 1), ∑ v ∈ LayX j, u v = ∑ v ∈ insert b' X', u v
    rw [← Finset.sum_biUnion hpwX, hcovX]
  have hsumY : ∑ j ∈ Finset.range (LY + 1), mass u (LayY j) = mass u (insert a' Y') := by
    change ∑ j ∈ Finset.range (LY + 1), ∑ v ∈ LayY j, u v = ∑ v ∈ insert a' Y', u v
    rw [← Finset.sum_biUnion hpwY, hcovY]
  have hsum_tot : mass u (insert b' X') + mass u (insert a' Y') = T := by
    have hdisj_sides : Disjoint (insert b' X') (insert a' Y') := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_insert.1 hv1 with rfl | hvX <;>
        rcases Finset.mem_insert.1 hv2 with hba | hvY
      · exact hcutG.1 hba.symm
      · exact hcutG.2.2.2.2.1 hvY
      · exact hcutG.2.1 (hba ▸ hvX)
      · exact Finset.disjoint_left.1 hcutG.2.2.2.2.2.2.2.1 hvX hvY
    have hunion_sides : insert b' X' ∪ insert a' Y' = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hva : v = a'
      · exact Or.inr (Or.inl hva)
      · by_cases hvb : v = b'
        · exact Or.inl (Or.inl hvb)
        · rcases Finset.mem_union.1 (hcutG.2.2.2.2.2.2.2.2.1 ▸
            Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
          · exact Or.inl (Or.inr hvX)
          · exact Or.inr (Or.inr hvY)
    dsimp only [T]
    unfold mass
    rw [← Finset.sum_union hdisj_sides, hunion_sides]
  have hsum_X_chain : (LX : ℝ) * (T + 1) ≤
      (∑ j ∈ Finset.range LX, mass u (LayX (j + 1))) + (q : ℝ) * (∑ j ∈ Finset.range LX, mass u (LayX j)) := by
    have h1 : ∑ j ∈ Finset.range LX, (T + 1) ≤
        ∑ j ∈ Finset.range LX, (mass u (LayX (j + 1)) + (q : ℝ) * mass u (LayX j)) :=
      Finset.sum_le_sum fun j hj => by
        have := Finset.mem_range.1 hj
        simpa using hX_in (j + 1) (by omega) (by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h1
    exact h1
  have hsum_Y_chain : (LY : ℝ) * (T + 1) ≤
      (∑ j ∈ Finset.range LY, mass u (LayY (j + 1))) + (q : ℝ) * (∑ j ∈ Finset.range LY, mass u (LayY j)) := by
    have h1 : ∑ j ∈ Finset.range LY, (T + 1) ≤
        ∑ j ∈ Finset.range LY, (mass u (LayY (j + 1)) + (q : ℝ) * mass u (LayY j)) :=
      Finset.sum_le_sum fun j hj => by
        have := Finset.mem_range.1 hj
        simpa using hY_in (j + 1) (by omega) (by omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h1
    exact h1
  have hX_split1 : mass u (LayX 0) + ∑ j ∈ Finset.range LX, mass u (LayX (j + 1)) =
      mass u (insert b' X') := by
    rw [← hsumX, Finset.sum_range_succ']
    ring
  have hX_split2 : (∑ j ∈ Finset.range LX, mass u (LayX j)) + mass u (LayX LX) =
      mass u (insert b' X') := by
    rw [← hsumX, Finset.sum_range_succ]
  have hY_split1 : mass u (LayY 0) + ∑ j ∈ Finset.range LY, mass u (LayY (j + 1)) =
      mass u (insert a' Y') := by
    rw [← hsumY, Finset.sum_range_succ']
    ring
  have hY_split2 : (∑ j ∈ Finset.range LY, mass u (LayY j)) + mass u (LayY LY) =
      mass u (insert a' Y') := by
    rw [← hsumY, Finset.sum_range_succ]
  have hcomb : ((LX : ℝ) + (LY : ℝ) + 2) * (T + 1) ≤ ((q : ℝ) + 1) * T := by
    nlinarith
  have hgeR : ((q : ℝ) + 1) ≤ (LX : ℝ) + (LY : ℝ) + 2 := by
    exact_mod_cast hsum_ge
  have hT_pos : 0 < T := Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
  nlinarith

/-- **Astra #119 §2.2 (Acyclic-Interior All-`q` `2`-Sum Closure):**
For ALL `q ≥ 2`, if a `QFree(q)` digraph `D` has a `2`-cut `(a, b, X, Y)` whose two interiors `X, Y`
are both acyclic (`IsAcyclic (D.induce X) ∧ IsAcyclic (D.induce Y)`) and whose closed shores
`insert a (insert b X)` and `insert a (insert b Y)` satisfy `HereditaryWeightedCH · q`, then `D`
itself satisfies `HereditaryWeightedCH D q` and `WeightedCH D q`. -/
theorem acyclic_interiors_twoSum_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree D q)
    {a b : V} {X Y : Finset V} (hcut : IsTwoCut D a b X Y)
    (hAX : IsAcyclic (D.induce X)) (hAY : IsAcyclic (D.induce Y))
    (hX : HereditaryWeightedCH (D.induce (insert a (insert b X))) q)
    (hY : HereditaryWeightedCH (D.induce (insert a (insert b Y))) q) :
    HereditaryWeightedCH D q ∧ WeightedCH D q := by
  have : Nonempty V := ⟨a⟩
  have hhered : HereditaryWeightedCH D q := by
    by_contra hfail
    obtain ⟨S, hSne, hminS⟩ := exists_minimal_support_of_not_hereditary hfail
    by_cases hSX : (S ∩ X).Nonempty
    · by_cases hSY : (S ∩ Y).Nonempty
      · have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
        obtain ⟨haS, hbS, hcutS⟩ := minimal_support_twoCut_spans_both hq hcut hSne hminS hSX hSY
        let SX' : Finset {x : V // x ∈ S} := Finset.univ.filter fun u => u.1 ∈ X
        let SY' : Finset {x : V // x ∈ S} := Finset.univ.filter fun u => u.1 ∈ Y
        have hAX' : IsAcyclic ((D.induce S).induce SX') := by
          have hlift : ∀ {k : ℕ} {u v : {x : {y : V // y ∈ S} // x ∈ SX'}},
              ReachIn ((D.induce S).induce SX') k u v →
              ReachIn (D.induce X) k ⟨u.1.1, (Finset.mem_filter.1 u.2).2⟩
                ⟨v.1.1, (Finset.mem_filter.1 v.2).2⟩ := by
            intro k
            induction k with
            | zero => intro u v h; change u = v at h; exact Subtype.ext (congrArg (fun z => z.1.1) h)
            | succ k ih =>
              rintro u v ⟨w, huw, hwv⟩
              exact ⟨⟨w.1.1, (Finset.mem_filter.1 w.2).2⟩, huw, ih hwv⟩
          intro k hk ⟨v, hv⟩
          exact hAX k hk ⟨⟨v.1.1, (Finset.mem_filter.1 v.2).2⟩, hlift hv⟩
        have hAY' : IsAcyclic ((D.induce S).induce SY') := by
          have hlift : ∀ {k : ℕ} {u v : {x : {y : V // y ∈ S} // x ∈ SY'}},
              ReachIn ((D.induce S).induce SY') k u v →
              ReachIn (D.induce Y) k ⟨u.1.1, (Finset.mem_filter.1 u.2).2⟩
                ⟨v.1.1, (Finset.mem_filter.1 v.2).2⟩ := by
            intro k
            induction k with
            | zero => intro u v h; change u = v at h; exact Subtype.ext (congrArg (fun z => z.1.1) h)
            | succ k ih =>
              rintro u v ⟨w, huw, hwv⟩
              exact ⟨⟨w.1.1, (Finset.mem_filter.1 w.2).2⟩, huw, ih hwv⟩
          intro k hk ⟨v, hv⟩
          exact hAY k hk ⟨⟨v.1.1, (Finset.mem_filter.1 v.2).2⟩, hlift hv⟩
        rcases (minimal_failure_twoCut_serial hq hminS hcutS).2 with
          ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩
        · exact minimal_failure_twoCut_acyclic_interiors_false hq (qFree_induce' D S hQ) hminS
            hcutS hAX' hAY' h1 h2 h3 h4
        · exact minimal_failure_twoCut_acyclic_interiors_false hq (qFree_induce' D S hQ) hminS
            (DirectedConnectivity.isTwoCut_swap_ab hcutS) hAX' hAY' h1 h2 h3 h4
      · rw [Finset.not_nonempty_iff_eq_empty] at hSY
        have hsub : S ⊆ insert a (insert b X) := by
          intro v hvS
          by_cases hva : v = a
          · subst hva; exact Finset.mem_insert_self _ _
          · by_cases hvb : v = b
            · subst hvb; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
                Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvX)
              · exfalso
                have : v ∈ S ∩ Y := Finset.mem_inter.2 ⟨hvS, hvY⟩
                rw [hSY] at this; exact Finset.notMem_empty v this
        exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) q).2 hminS.1
          (weightedCH_induce_of_subset hSne hsub hX)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSX
      have hsub : S ⊆ insert a (insert b Y) := by
        intro v hvS
        by_cases hva : v = a
        · subst hva; exact Finset.mem_insert_self _ _
        · by_cases hvb : v = b
          · subst hvb; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · rcases Finset.mem_union.1 (hcut.2.2.2.2.2.2.2.2.1 ▸
              Finset.mem_erase.2 ⟨hvb, Finset.mem_erase.2 ⟨hva, Finset.mem_univ v⟩⟩) with hvX | hvY
            · exfalso
              have : v ∈ S ∩ X := Finset.mem_inter.2 ⟨hvS, hvX⟩
              rw [hSX] at this; exact Finset.notMem_empty v this
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvY)
      exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) q).2 hminS.1
        (weightedCH_induce_of_subset hSne hsub hY)
  exact ⟨hhered, weightedCH_of_hereditary hhered⟩

/-! ### Section 2.5: Degree-2 Chain Suppression, Subdivisions of Minimum Degree `≥ 3`, & $K_4$-Minor-Free / Partial `2`-Trees (Astra #119 Theorem 6) -/

/-- Undirected walk in a simple graph `G : SimpleGraph V`.
Delegated to `DATG.Core.DirectedTreewidth.IsUndirWalk`. -/
abbrev IsUndirWalk (G : SimpleGraph V) : List V → Prop :=
  DATG.Core.DirectedTreewidth.IsUndirWalk G

private lemma isUndirWalk_reverse {G : SimpleGraph V} :
    ∀ {p : List V}, IsUndirWalk G p → IsUndirWalk G p.reverse := by
  have hsnoc : ∀ {p : List V} {u : V}, IsUndirWalk G p →
      (∀ (hp : p ≠ []), G.Adj (p.getLast hp) u) → IsUndirWalk G (p ++ [u]) := by
    intro p
    induction p with
    | nil => intro _ _ _; trivial
    | cons a r ih =>
      intro u hw hlast
      cases r with
      | nil => exact ⟨hlast (List.cons_ne_nil a []), trivial⟩
      | cons b t =>
        exact ⟨hw.1, ih hw.2 fun _ => by simpa [List.getLast_cons (List.cons_ne_nil b t)] using hlast (List.cons_ne_nil a _)⟩
  intro p
  induction p with
  | nil => intro _; trivial
  | cons a r ih =>
    intro hw
    cases r with
    | nil => trivial
    | cons b t =>
      rw [List.reverse_cons]
      refine hsnoc (ih hw.2) fun hne => ?_
      have hlast : (b :: t).reverse.getLast hne = b := by
        rw [List.getLast_reverse]; rfl
      rw [hlast]
      exact hw.1.symm

private lemma isUndirWalk_map {W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : V → W) (hf : ∀ u v, G₁.Adj u v → G₂.Adj (f u) (f v)) :
    ∀ {p : List V}, IsUndirWalk G₁ p → IsUndirWalk G₂ (p.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => ⟨hf _ _ hw.1, isUndirWalk_map f hf hw.2⟩

/-- `G : SimpleGraph V` contains a subdivision of a nonempty simple graph `H` of minimum degree `≥ 3`.
Delegated to `DATG.Core.DirectedTreewidth.HasMinDeg3Subdiv`. -/
abbrev HasMinDeg3Subdiv [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  DATG.Core.DirectedTreewidth.HasMinDeg3Subdiv G

/-- `G : SimpleGraph V` contains `H : SimpleGraph W` as a graph minor.
Delegated to `DATG.Core.DirectedTreewidth.HasMinor`. -/
abbrev HasMinor [Fintype V] [DecidableEq V] {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  DATG.Core.DirectedTreewidth.HasMinor G H

/-- `G` contains a `K_4` minor. Delegated to `DATG.Core.DirectedTreewidth.HasK4Minor`. -/
abbrev HasK4Minor [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  DATG.Core.DirectedTreewidth.HasK4Minor G

/-- `G` is `$K_4$-minor-free`. Delegated to `DATG.Core.DirectedTreewidth.K4MinorFree`. -/
abbrev K4MinorFree [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  DATG.Core.DirectedTreewidth.K4MinorFree G

/-- Transitivity of the graph minor relation `HasMinor`.
Delegated to `DATG.Core.DirectedTreewidth.hasMinor_trans`. -/
lemma hasMinor_trans [Fintype V] [DecidableEq V]
    {W U : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    (h12 : HasMinor G₁ G₂) (h23 : HasMinor G₂ G₃) :
    HasMinor G₁ G₃ :=
  DATG.Core.DirectedTreewidth.hasMinor_trans h12 h23
private lemma minimal_failure_hasMinDeg3Subdiv [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQG : GaloisResidual.QFree G q)
    (hminG : IsMinimalPosSupport (chSignedMat G q)) :
    HasMinDeg3Subdiv (undirGraph G) := by
  have horG : IsOriented G := fun u v huv hvu => hQG 2 (by omega) hq ⟨u, ⟨v, huv, ⟨u, hvu, rfl⟩⟩⟩
  obtain ⟨hcard2, hSC, hO, hI⟩ := minimal_failure_strong_and_card_ge_two hminG
  have hdeg_eq : ∀ v : V, undirDeg (undirGraph G) v = (outNbhd G v).card + (inNbhd G v).card := by
    intro v
    have hdisj : Disjoint (outNbhd G v) (inNbhd G v) := by
      rw [Finset.disjoint_left]
      intro u huO huI
      exact horG v u (mem_outNbhd.1 huO) (mem_inNbhd.1 huI)
    have hunion : Finset.univ.filter (fun u => (undirGraph G).Adj v u) = outNbhd G v ∪ inNbhd G v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_outNbhd, mem_inNbhd]
      rfl
    unfold undirDeg DATG.Core.DirectedTreewidth.undirDeg
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hdeg_ge2 : ∀ v : V, 2 ≤ undirDeg (undirGraph G) v := fun v => by
    rw [hdeg_eq v]
    have h1 := Finset.card_pos.2 (hO v)
    have h2 := Finset.card_pos.2 (hI v)
    omega
  let B : Finset V := Finset.univ.filter fun v => 3 ≤ undirDeg (undirGraph G) v
  -- 1. `B` must be nonempty (otherwise `G` is `1`-regular on `n ≥ q + 1`, satisfying `WeightedCH`!)
  have hBne : B.Nonempty := by
    by_contra hBemp
    rw [Finset.not_nonempty_iff_eq_empty] at hBemp
    have hreg : ∀ v : V, (outNbhd G v).card = 1 ∧ (inNbhd G v).card = 1 := fun v => by
      have hvnot : v ∉ B := by rw [hBemp]; exact Finset.notMem_empty v
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvnot
      rw [hdeg_eq v] at hvnot
      have h1 := Finset.card_pos.2 (hO v)
      have h2 := Finset.card_pos.2 (hI v)
      omega
    have hSF : G.SinkFree := fun v => by obtain ⟨y, hy⟩ := hO v; exact ⟨y, mem_outNbhd.1 hy⟩
    have hn_ge : q + 1 ≤ Fintype.card V := by
      obtain ⟨m, hm1, hmW, hcyc⟩ := exists_cycle_le_card_of_sinkFree G hSF
      by_contra hlt
      exact hQG m hm1 (by omega) hcyc
    have hW : WeightedCH G q := by
      intro w hw
      by_contra hall
      push Not at hall
      have hsum_gt : (Fintype.card V : ℝ) * mass w Finset.univ <
          ∑ v : V, (w v + (q : ℝ) * mass w (outNbhd G v)) := by
        have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hall v)
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      have hsum_out : ∑ v : V, mass w (outNbhd G v) = mass w Finset.univ := by
        have h1 : ∑ v : V, mass w (outNbhd G v) =
            ∑ v : V, ∑ u : V, if G.adj v u then w u else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          unfold mass
          have hfilt : outNbhd G v = Finset.univ.filter fun u => G.adj v u := by
            ext u; simp [mem_outNbhd]
          rw [hfilt, Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        unfold mass
        refine Finset.sum_congr rfl fun u _ => ?_
        have hfilt : inNbhd G u = Finset.univ.filter fun v => G.adj v u := by
          ext v; simp [mem_inNbhd]
        rw [← Finset.sum_filter, ← hfilt, Finset.sum_const, (hreg u).2, one_nsmul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_out] at hsum_gt
      have hmass_nn : 0 ≤ mass w Finset.univ := mass_nonneg hw _
      have hcast : ((q : ℝ) + 1) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_ge
      change (Fintype.card V : ℝ) * mass w Finset.univ < mass w Finset.univ + (q : ℝ) * mass w Finset.univ at hsum_gt
      nlinarith
    exact (not_weightedCH_iff_hasStrictPosWitness G q).2 hminG.1 hW
  -- Every vertex outside `B` has `outDeg = 1` and `inDeg = 1`
  have hnotB_deg : ∀ v : V, v ∉ B → (outNbhd G v).card = 1 ∧ (inNbhd G v).card = 1 := by
    intro v hv
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
    rw [hdeg_eq v] at hv
    have h1 := Finset.card_pos.2 (hO v)
    have h2 := Finset.card_pos.2 (hI v)
    omega
  obtain ⟨hdeg1_in, hdeg1_out⟩ := minimal_failure_degree_one_rigidity hq hminG
  -- Helper: forward deterministic walk from any `v : V` hitting `B` in `k ≥ 0` steps
  have hfwd_hit : ∀ v : V, ∃ (k : ℕ) (p : List V) (b : B),
      p.length = k + 1 ∧ IsDirPath G v b.1 p ∧ (∀ x ∈ p, x ≠ b.1 → x ∉ B) := by
    intro v
    by_cases hvB : v ∈ B
    · exact ⟨0, [v], ⟨v, hvB⟩, rfl, ⟨List.cons_ne_nil v [], List.nodup_singleton v, trivial, rfl, rfl⟩,
        fun x hx hxv => (hxv (List.mem_singleton.1 hx)).elim⟩
    · obtain ⟨b₀, hb₀B⟩ := hBne
      have htr : Relation.TransGen G.adj v b₀ :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC v b₀)).resolve_left (fun h => hvB (h ▸ hb₀B))
      obtain ⟨m, _, hr⟩ := exists_reachIn_of_transGen htr
      obtain ⟨w, hw0, hwlast, hsteps⟩ := exists_walkFun_of_reachIn hr
      have hexB : ∃ t : ℕ, ∃ ht : t ≤ m, w ⟨t, by omega⟩ ∈ B :=
        ⟨m, le_rfl, by
          rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from Fin.ext rfl, hwlast]
          exact hb₀B⟩
      set t₀ : ℕ := Nat.find hexB
      have ht₀_spec := Nat.find_spec hexB
      change ∃ ht : t₀ ≤ m, w ⟨t₀, by omega⟩ ∈ B at ht₀_spec
      obtain ⟨ht₀_le, ht₀B⟩ := ht₀_spec
      have ht₀_pos : 1 ≤ t₀ := by
        by_contra h0
        have ht0 : t₀ = 0 := by omega
        have hfin : (⟨t₀, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext ht0
        rw [hfin] at ht₀B
        exact hvB (hw0 ▸ ht₀B)
      have hprev_notB : ∀ s : ℕ, (hs : s < t₀) → w ⟨s, by omega⟩ ∉ B := fun s hs hB =>
        Nat.find_min hexB hs ⟨le_trans (le_of_lt hs) ht₀_le, hB⟩
      have hdistinct : ∀ s₁ s₂ : ℕ, (h1 : s₁ ≤ t₀) → (h2 : s₂ ≤ t₀) → s₁ < s₂ →
          w ⟨s₁, by omega⟩ ≠ w ⟨s₂, by omega⟩ := by
        intro s₁ s₂ h1 h2 hlt heq
        by_cases hs2t : s₂ = t₀
        · subst hs2t
          exact hprev_notB s₁ hlt (heq.symm ▸ ht₀B)
        · have hper : ∀ d : ℕ, (hd : s₂ + d ≤ t₀) → w ⟨s₁ + d, by omega⟩ = w ⟨s₂ + d, by omega⟩ := by
            intro d
            induction d with
            | zero => intro _; exact heq
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              have hnotB : w ⟨s₁ + d, by omega⟩ ∉ B := hprev_notB (s₁ + d) (by omega)
              have hadj1 : G.adj (w ⟨s₁ + d, by omega⟩) (w ⟨s₁ + d + 1, by omega⟩) := by
                have ha1 : (⟨s₁ + d, by omega⟩ : Fin m).castSucc = ⟨s₁ + d, by omega⟩ := Fin.ext rfl
                have ha2 : (⟨s₁ + d, by omega⟩ : Fin m).succ = ⟨s₁ + d + 1, by omega⟩ := Fin.ext rfl
                simpa only [ha1, ha2] using hsteps ⟨s₁ + d, by omega⟩
              have hadj2 : G.adj (w ⟨s₁ + d, by omega⟩) (w ⟨s₂ + d + 1, by omega⟩) := by
                rw [hprev]
                have ha1 : (⟨s₂ + d, by omega⟩ : Fin m).castSucc = ⟨s₂ + d, by omega⟩ := Fin.ext rfl
                have ha2 : (⟨s₂ + d, by omega⟩ : Fin m).succ = ⟨s₂ + d + 1, by omega⟩ := Fin.ext rfl
                simpa only [ha1, ha2] using hsteps ⟨s₂ + d, by omega⟩
              obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hnotB_deg _ hnotB).1
              have hz1 : w ⟨s₁ + d + 1, by omega⟩ = z :=
                Finset.mem_singleton.1 (hz ▸ mem_outNbhd.2 hadj1)
              have hz2 : w ⟨s₂ + d + 1, by omega⟩ = z :=
                Finset.mem_singleton.1 (hz ▸ mem_outNbhd.2 hadj2)
              exact hz1.trans hz2.symm
          have hcontra := hper (t₀ - s₂) (by omega)
          have hfin1 : (⟨s₂ + (t₀ - s₂), by omega⟩ : Fin (m + 1)) = ⟨t₀, by omega⟩ := by
            ext; dsimp; omega
          rw [hfin1] at hcontra
          exact hprev_notB (s₁ + (t₀ - s₂)) (by omega) (hcontra.symm ▸ ht₀B)
      let p : List V := (List.finRange (t₀ + 1)).map fun i => w ⟨i.val, by omega⟩
      have hp_len : p.length = t₀ + 1 := by simp [p]
      have hp_ne : p ≠ [] := by intro h; have := congrArg List.length h; simp [p] at this
      have hp_nd : p.Nodup := by
        refine (List.nodup_finRange (t₀ + 1)).map_on fun i _ j _ heq => ?_
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hdistinct i.val j.val (by omega) (by omega) hlt heq
        · exact hdistinct j.val i.val (by omega) (by omega) hgt heq.symm
      have hp_walk : IsDirWalk G p := by
        have haux : ∀ (l : List (Fin (t₀ + 1))),
            (∀ idx : ℕ, (h : idx + 1 < l.length) →
              (l[idx + 1]'h).val = (l[idx]'(by omega)).val + 1) →
            IsDirWalk G (l.map fun i => w ⟨i.val, by omega⟩) := by
          intro l
          induction l with
          | nil => intro _; trivial
          | cons i r ih =>
            intro hcons
            cases r with
            | nil => trivial
            | cons j t =>
              refine ⟨?_, ih fun idx hidx => hcons (idx + 1) (by simpa using hidx)⟩
              have hsucc : j.val = i.val + 1 := hcons 0 (by simp)
              have ha1 : (⟨i.val, by omega⟩ : Fin m).castSucc = ⟨i.val, by omega⟩ := Fin.ext rfl
              have ha2 : (⟨i.val, by omega⟩ : Fin m).succ = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
              simpa only [ha1, ha2] using hsteps ⟨i.val, by omega⟩
        refine haux (List.finRange (t₀ + 1)) fun idx hidx => ?_
        simp only [List.length_finRange] at hidx
        simp [List.getElem_finRange]
      have hp_head : p.head hp_ne = v := by
        have : p[0]'(by rw [hp_len]; omega) = v := by simp [p, hw0]
        simpa [List.head_eq_getElem_zero] using this
      have hp_last : p.getLast hp_ne = w ⟨t₀, by omega⟩ := by
        rw [List.getLast_eq_getElem]
        simp [p]
      refine ⟨t₀, p, ⟨w ⟨t₀, by omega⟩, ht₀B⟩, hp_len, ⟨hp_ne, hp_nd, hp_walk, hp_head, hp_last⟩, ?_⟩
      intro x hx hxne
      rcases List.mem_map.1 hx with ⟨i, _, rfl⟩
      by_cases hit : i.val = t₀
      · exfalso; apply hxne; congr 1; ext; exact hit
      · exact hprev_notB i.val (by omega)
  have hchain_rigid : ∀ (a b : B) (p : List V),
      3 ≤ p.length → IsDirPath G a.1 b.1 p → (∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B) →
      ∃ (v₁ vL : V),
        outNbhd G a.1 = {v₁} ∧ inNbhd G b.1 = {vL} ∧
        v₁ ∉ B ∧ vL ∉ B ∧
        a ≠ b ∧ ¬ G.adj a.1 b.1 ∧ ¬ G.adj b.1 a.1 := by
    intro a b p hlen ⟨hne, hnd, hwk, hhd, hlt⟩ hint
    have hv1_mem : p[1]'(by omega) ∈ p := List.getElem_mem _
    have hv1_ne_a : p[1]'(by omega) ≠ a.1 := by
      rw [← hhd, List.head_eq_getElem_zero]
      intro heq
      have := nodup_getElem_inj hnd (by omega) (by omega) heq
      omega
    have hv1_ne_b : p[1]'(by omega) ≠ b.1 := by
      rw [← hlt, List.getLast_eq_getElem]
      intro heq
      have := nodup_getElem_inj hnd (by omega) (by omega) heq
      omega
    have hv1_notB : p[1]'(by omega) ∉ B := hint _ hv1_mem hv1_ne_a hv1_ne_b
    have hvL_mem : p[p.length - 2]'(by omega) ∈ p := List.getElem_mem _
    have hvL_ne_a : p[p.length - 2]'(by omega) ≠ a.1 := by
      rw [← hhd, List.head_eq_getElem_zero]
      intro heq
      have := nodup_getElem_inj hnd (by omega) (by omega) heq
      omega
    have hvL_ne_b : p[p.length - 2]'(by omega) ≠ b.1 := by
      rw [← hlt, List.getLast_eq_getElem]
      intro heq
      have := nodup_getElem_inj hnd (by omega) (by omega) heq
      omega
    have hvL_notB : p[p.length - 2]'(by omega) ∉ B := hint _ hvL_mem hvL_ne_a hvL_ne_b
    have hstep_p : ∀ i : ℕ, (hi : i + 1 < p.length) → G.adj (p[i]'(by omega)) (p[i + 1]'hi) := by
      have haux : ∀ (l : List V), IsDirWalk G l →
          ∀ i : ℕ, (hi : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'hi) := by
        intro l
        induction l with
        | nil => intro _ _ hi; simp at hi
        | cons u r ih =>
          intro hw i hi
          cases r with
          | nil => simp at hi
          | cons v t =>
            cases i with
            | zero => exact hw.1
            | succ i' => exact ih hw.2 i' (by simpa using hi)
      exact haux p hwk
    have ha_v1 : G.adj a.1 (p[1]'(by omega)) := by
      have := hstep_p 0 (by omega)
      rwa [← List.head_eq_getElem_zero hne, hhd] at this
    have hvL_b : G.adj (p[p.length - 2]'(by omega)) b.1 := by
      have h1 := hstep_p (p.length - 2) (by omega)
      have hidx : p[p.length - 2 + 1]'(by omega) = b.1 := by
        rw [← hlt, List.getLast_eq_getElem]; congr 1; omega
      rwa [hidx] at h1
    have hout_a : outNbhd G a.1 = {p[1]'(by omega)} :=
      (hdeg1_in a.1 (p[1]'(by omega)) ha_v1 (hnotB_deg _ hv1_notB).2).2
    have hin_b : inNbhd G b.1 = {p[p.length - 2]'(by omega)} :=
      (hdeg1_out (p[p.length - 2]'(by omega)) b.1 hvL_b (hnotB_deg _ hvL_notB).1).2
    have hout_a_card : (outNbhd G a.1).card = 1 := by rw [hout_a, Finset.card_singleton]
    have hin_b_card : (inNbhd G b.1).card = 1 := by rw [hin_b, Finset.card_singleton]
    have hin_a_ge2 : 2 ≤ (inNbhd G a.1).card := by
      have ha3 : 3 ≤ undirDeg (undirGraph G) a.1 := (Finset.mem_filter.1 a.2).2
      rw [hdeg_eq a.1, hout_a_card] at ha3; omega
    have hout_b_ge2 : 2 ≤ (outNbhd G b.1).card := by
      have hb3 : 3 ≤ undirDeg (undirGraph G) b.1 := (Finset.mem_filter.1 b.2).2
      rw [hdeg_eq b.1, hin_b_card] at hb3; omega
    have hab_ne : a ≠ b := fun heq => by
      subst heq; omega
    have hno_ab : ¬ G.adj a.1 b.1 := fun hab => by
      have hmem : b.1 ∈ outNbhd G a.1 := mem_outNbhd.2 hab
      rw [hout_a, Finset.mem_singleton] at hmem
      exact hv1_notB (hmem ▸ b.2)
    have hno_ba : ¬ G.adj b.1 a.1 := by
      intro hba
      set L : ℕ := p.length - 1
      have hL2 : 2 ≤ L := by omega
      have hp_reach : ∀ d : ℕ, (hd : d ≤ L) → ReachIn G d (p[0]'(by omega)) (p[d]'(by omega)) := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          exact reachIn_trans (ih (by omega)) ⟨p[d + 1]'(by omega), hstep_p d (by omega), rfl⟩
      have hq_le_L : q ≤ L := by
        by_contra hltL
        have hrab : ReachIn G L a.1 b.1 := by
          have h1 := hp_reach L le_rfl
          have h0 : p[0]'(by omega) = a.1 := by rw [← List.head_eq_getElem_zero hne, hhd]
          have hL : p[L]'(by omega) = b.1 := by rw [← List.getLast_eq_getElem hne, hlt]
          rwa [h0, hL] at h1
        have hcyc : ReachIn G (L + 1) a.1 a.1 := reachIn_trans hrab ⟨a.1, hba, rfl⟩
        exact hQG (L + 1) (by omega) (by omega) ⟨a.1, hcyc⟩
      let Pset : Finset V := p.toFinset
      let U : Finset V := Finset.univ \ Pset
      have hp_out : ∀ i : ℕ, (hi : i < L) → outNbhd G (p[i]'(by omega)) = {p[i + 1]'(by omega)} := by
        intro i hi
        cases i with
        | zero =>
          have h0 : p[0]'(by omega) = a.1 := by rw [← List.head_eq_getElem_zero hne, hhd]
          rwa [h0]
        | succ i' =>
          have hnotB : p[i' + 1]'(by omega) ∉ B := by
            refine hint _ (List.getElem_mem _) ?_ ?_
            · rw [← hhd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hnd (by omega) (by omega) heq; omega
            · rw [← hlt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hnd (by omega) (by omega) heq; omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hnotB_deg _ hnotB).1
          have hm : p[i' + 2]'(by omega) ∈ outNbhd G (p[i' + 1]'(by omega)) :=
            mem_outNbhd.2 (hstep_p (i' + 1) (by omega))
          rw [hz, Finset.mem_singleton] at hm
          rw [hz, hm]
      have hp_in : ∀ i : ℕ, 1 ≤ i → (hi : i ≤ L) → inNbhd G (p[i]'(by omega)) = {p[i - 1]'(by omega)} := by
        intro i hi1 hiL
        by_cases hit : i = L
        · subst hit
          have hL : p[L]'(by omega) = b.1 := by rw [← List.getLast_eq_getElem hne, hlt]
          have hLm1 : p[L - 1]'(by omega) = p[p.length - 2]'(by omega) := by congr 1
          rw [hL, hLm1]; exact hin_b
        · have hnotB : p[i]'(by omega) ∉ B := by
            refine hint _ (List.getElem_mem _) ?_ ?_
            · rw [← hhd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hnd (by omega) (by omega) heq; omega
            · rw [← hlt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hnd (by omega) (by omega) heq; omega
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hnotB_deg _ hnotB).2
          have hm : p[i - 1]'(by omega) ∈ inNbhd G (p[i]'(by omega)) := by
            have hs := hstep_p (i - 1) (by omega)
            have hidx : p[i - 1 + 1]'(by omega) = p[i]'(by omega) := by congr 1; omega
            rw [hidx] at hs
            exact mem_inNbhd.2 hs
          rw [hz, Finset.mem_singleton] at hm
          rw [hz, hm]
      have hUne : U.Nonempty := by
        obtain ⟨z, hzI, hzb⟩ : ∃ z ∈ inNbhd G a.1, z ≠ b.1 := by
          by_contra hall
          push Not at hall
          have hsub : inNbhd G a.1 ⊆ {b.1} := fun z hz => Finset.mem_singleton.2 (hall z hz)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_singleton] at hle; omega
        refine ⟨z, Finset.mem_sdiff.2 ⟨Finset.mem_univ z, fun hzP => ?_⟩⟩
        rcases List.getElem_of_mem (List.mem_toFinset.1 hzP) with ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0
          have h0 : p[0]'(by omega) = a.1 := by rw [← List.head_eq_getElem_zero hne, hhd]
          rw [h0] at hzI
          exact G.loopless a.1 (mem_inNbhd.1 hzI)
        · by_cases hiL : i = L
          · subst hiL
            have hL : p[L]'(by omega) = b.1 := by rw [← List.getLast_eq_getElem hne, hlt]
            exact hzb hL
          · have hm : a.1 ∈ outNbhd G (p[i]'(by omega)) := mem_outNbhd.2 (mem_inNbhd.1 hzI)
            rw [hp_out i (by omega), Finset.mem_singleton] at hm
            have h0 : p[0]'(by omega) = a.1 := by rw [← List.head_eq_getElem_zero hne, hhd]
            have := nodup_getElem_inj hnd (by omega) (by omega) (h0.trans hm)
            omega
      have hU_prop : U ≠ Finset.univ := fun heq => by
        have haU : a.1 ∈ U := heq ▸ Finset.mem_univ a.1
        exact (Finset.mem_sdiff.1 haU).2 (List.mem_toFinset.2 (hhd ▸ List.head_mem hne))
      have hWU : WeightedCH (G.induce U) q := by
        by_contra hfail
        rw [not_weightedCH_iff_hasStrictPosWitness, ← chSignedMat_principalSub] at hfail
        exact hminG.2 U hUne hU_prop hfail
      obtain ⟨_, _, _, hu_pos, _, _, hMu, _, _, _⟩ := ch_minimal_failure_properties hq hminG
      let u := (chSignedMat G q)⁻¹ *ᵥ fun _ => 1
      let T : ℝ := ∑ i, u i
      have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu_pos i)
      have hrow : ∀ i, u i + (q : ℝ) * mass u (outNbhd G i) = T + 1 := fun i => by
        have h := hMu i; rw [chLoadMat_mulVec] at h; simpa using h
      obtain ⟨u₀, hu₀U, hu₀_le⟩ := (weightedCH_induce_iff G U q).1 hWU u (fun v _ => hu_nn v)
      have hu₀_out : outNbhd G u₀ ⊆ insert a.1 (outNbhd G u₀ ∩ U) := by
        intro z hz
        by_cases hza : z = a.1
        · subst hza; exact Finset.mem_insert_self _ _
        · by_cases hzP : z ∈ Pset
          · exfalso
            rcases List.getElem_of_mem (List.mem_toFinset.1 hzP) with ⟨i, hi, rfl⟩
            have hi1 : 1 ≤ i := by
              by_contra h0
              have hiz : i = 0 := by omega
              subst hiz
              exact hza (by rw [← List.head_eq_getElem_zero hne, hhd])
            have hm : u₀ ∈ inNbhd G (p[i]'(by omega)) := mem_inNbhd.2 (mem_outNbhd.1 hz)
            rw [hp_in i hi1 (by omega), Finset.mem_singleton] at hm
            exact (Finset.mem_sdiff.1 hu₀U).2 (List.mem_toFinset.2 (by rw [hm]; exact List.getElem_mem _))
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.2 ⟨hz, Finset.mem_sdiff.2 ⟨Finset.mem_univ z, hzP⟩⟩)
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hU_ineq : T + 1 ≤ mass u U + (q : ℝ) * u a.1 := by
        have hm := mass_mono hu_nn hu₀_out
        have ha_not : a.1 ∉ outNbhd G u₀ ∩ U := fun h =>
          (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).2).2 (List.mem_toFinset.2 (hhd ▸ List.head_mem hne))
        unfold mass at hm
        rw [Finset.sum_insert ha_not] at hm
        change mass u (outNbhd G u₀) ≤ u a.1 + mass u (outNbhd G u₀ ∩ U) at hm
        nlinarith [hrow u₀]
      have hp_row : ∀ i : ℕ, (hi : i < L) →
          T + 1 = u (p[i]'(by omega)) + (q : ℝ) * u (p[i + 1]'(by omega)) := fun i hi => by
        have hr := hrow (p[i]'(by omega))
        rw [hp_out i hi] at hr
        simpa [mass] using hr.symm
      have hsum_P : mass u Pset = ∑ i : Fin (L + 1), u (p[i.val]'(by omega)) := by
        unfold mass
        refine Finset.sum_bij (fun x hx => ⟨p.idxOf x, by
          have := List.idxOf_lt_length_iff.2 (List.mem_toFinset.1 hx); omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x hx y hy h
          have hidx : p.idxOf x = p.idxOf y := congrArg Fin.val h
          have hx' := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (List.mem_toFinset.1 hx))
          have hy' := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (List.mem_toFinset.1 hy))
          rw [← hx', ← hy']; congr 1
        · intro i _
          refine ⟨p[i.val]'(by omega), List.mem_toFinset.2 (List.getElem_mem _), Fin.ext ?_⟩
          exact nodup_getElem_inj hnd (List.idxOf_lt_length_iff.2 (List.getElem_mem _)) (by omega)
            (List.getElem_idxOf _)
        · intro x hx
          congr 1
          exact (List.getElem_idxOf (List.idxOf_lt_length_iff.2 (List.mem_toFinset.1 hx))).symm
      have hpartT : T = mass u U + mass u Pset := by
        dsimp only [T, U]; unfold mass
        rw [Finset.sum_sdiff (Finset.subset_univ Pset)]
      have hsum_chain : (L : ℝ) * (T + 1) =
          (∑ i : Fin L, u (p[i.val]'(by omega))) + (q : ℝ) * ∑ i : Fin L, u (p[i.val + 1]'(by omega)) := by
        have h1 : ∑ _i : Fin L, (T + 1) =
            ∑ i : Fin L, (u (p[i.val]'(by omega)) + (q : ℝ) * u (p[i.val + 1]'(by omega))) :=
          Finset.sum_congr rfl fun i _ => hp_row i.val i.isLt
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum] at h1
        exact h1
      have hP1 : (∑ i : Fin L, u (p[i.val]'(by omega))) + u b.1 = mass u Pset := by
        rw [hsum_P, Fin.sum_univ_castSucc]
        have hL : p[(Fin.last L).val]'(by omega) = b.1 := by
          simp only [Fin.val_last]; rw [← List.getLast_eq_getElem hne, hlt]
        rw [hL]; rfl
      have hP2 : u a.1 + ∑ i : Fin L, u (p[i.val + 1]'(by omega)) = mass u Pset := by
        rw [hsum_P, Fin.sum_univ_succ]
        have h0 : p[(0 : Fin (L + 1)).val]'(by omega) = a.1 := by
          simp only [Fin.val_zero]; rw [← List.head_eq_getElem_zero hne, hhd]
        rw [h0]; rfl
      have hcomb : ((L : ℝ) + 1) * (T + 1) ≤ ((q : ℝ) + 1) * T - (q : ℝ) * mass u U - u b.1 := by
        nlinarith
      have hq_leR : (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hq_le_L
      have hT_pos : 0 < T := Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
      have hU_nn : 0 ≤ mass u U := mass_nonneg hu_nn U
      have hub_pos : 0 < u b.1 := hu_pos b.1
      nlinarith
    exact ⟨p[1]'(by omega), p[p.length - 2]'(by omega), hout_a, hin_b, hv1_notB, hvL_notB,
      hab_ne, hno_ab, hno_ba⟩
  let DirChain : B → B → Prop := fun a b =>
    G.adj a.1 b.1 ∨ ∃ p : List V, 3 ≤ p.length ∧ IsDirPath G a.1 b.1 p ∧
      ∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B
  have hno_both_dir : ∀ a b : B, ¬ (DirChain a b ∧ DirChain b a) := by
    rintro a b ⟨h1, h2⟩
    rcases h1 with hab | ⟨p₁, hp₁_len, hp₁_path, hp₁_int⟩
    · rcases h2 with hba | ⟨p₂, hp₂_len, hp₂_path, hp₂_int⟩
      · exact horG a.1 b.1 hab hba
      · obtain ⟨_, _, _, _, _, _, _, _, hno_ab⟩ := hchain_rigid b a p₂ hp₂_len hp₂_path hp₂_int
        exact hno_ab hab
    · obtain ⟨_, _, hout_a, _, _, _, _, _, hno_ba⟩ := hchain_rigid a b p₁ hp₁_len hp₁_path hp₁_int
      rcases h2 with hba | ⟨p₂, hp₂_len, hp₂_path, hp₂_int⟩
      · exact hno_ba hba
      · obtain ⟨_, _, _, hin_a, _, _, _, _, _⟩ := hchain_rigid b a p₂ hp₂_len hp₂_path hp₂_int
        have ha3 : 3 ≤ undirDeg (undirGraph G) a.1 := (Finset.mem_filter.1 a.2).2
        rw [hdeg_eq a.1, hout_a, hin_a, Finset.card_singleton, Finset.card_singleton] at ha3
        omega
  have hno_self : ∀ a : B, ¬ DirChain a a := by
    rintro a (haa | ⟨p, hlen, hpath, hint⟩)
    · exact G.loopless a.1 haa
    · obtain ⟨_, _, _, _, _, _, hne, _, _⟩ := hchain_rigid a a p hlen hpath hint
      exact hne rfl
  let H : SimpleGraph B :=
    { Adj := fun a b => DirChain a b ∨ DirChain b a
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => h.elim (hno_self a) (hno_self a)⟩ }
  have hex_dirPath : ∀ a b : B, DirChain a b →
      ∃ p : List V, IsDirPath G a.1 b.1 p ∧ ∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B := by
    intro a b h
    rcases h with hab | ⟨p, _, hpath, hint⟩
    · have hne : a.1 ≠ b.1 := fun heq => G.loopless a.1 (heq ▸ hab)
      exact ⟨[a.1, b.1], ⟨List.cons_ne_nil _ _, by simp [hne], ⟨hab, trivial⟩, rfl, rfl⟩,
        fun x hx hxa hxb => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; tauto⟩
    · exact ⟨p, hpath, hint⟩
  have hH_deg : ∀ a : B, 3 ≤ undirDeg H a := by
    intro a
    have hmap_ex : ∀ u : V, (undirGraph G).Adj a.1 u →
        ∃ b : B, H.Adj a b ∧
          ((G.adj a.1 u ∧ DirChain a b ∧
              (u = b.1 ∨ ∃ p : List V, 3 ≤ p.length ∧ IsDirPath G a.1 b.1 p ∧
                (∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B) ∧ outNbhd G a.1 = {u})) ∨
           (G.adj u a.1 ∧ DirChain b a ∧
              (u = b.1 ∨ ∃ p : List V, 3 ≤ p.length ∧ IsDirPath G b.1 a.1 p ∧
                (∀ x ∈ p, x ≠ b.1 → x ≠ a.1 → x ∉ B) ∧ inNbhd G a.1 = {u}))) := by
      intro u hau
      rcases hau with hau_f | hua_b
      · by_cases huB : u ∈ B
        · refine ⟨⟨u, huB⟩, Or.inl (Or.inl hau_f), Or.inl ⟨hau_f, Or.inl hau_f, Or.inl rfl⟩⟩
        · obtain ⟨k, p, b, hplen, ⟨hpne, hpnd, hpwk, hphd, hplt⟩, hpint⟩ := hfwd_hit u
          have ha_not_p : a.1 ∉ p := fun hap => by
            by_cases hab : a.1 = b.1
            · have h1 := (hdeg1_in a.1 u hau_f (hnotB_deg u huB).2).1
              have hk1 : 1 ≤ k := by
                by_contra h0; have hk0 : k = 0 := by omega
                have : u = b.1 := by
                  cases p with
                  | nil => exact (hpne rfl).elim
                  | cons x r =>
                    cases r with
                    | nil => exact hphd.symm.trans hplt
                    | cons _ _ => simp at hplen; omega
                exact huB (this ▸ b.2)
              have hprev_mem : p[k - 1]'(by omega) ∈ p := List.getElem_mem _
              have hprev_ne_b : p[k - 1]'(by omega) ≠ b.1 := by
                rw [← hplt, List.getLast_eq_getElem]
                intro heq
                have := nodup_getElem_inj hpnd (by omega) (by omega) heq
                omega
              have hprev_notB : p[k - 1]'(by omega) ∉ B := hpint _ hprev_mem hprev_ne_b
              have hstep_last : G.adj (p[k - 1]'(by omega)) b.1 := by
                have haux : ∀ (l : List V), IsDirWalk G l →
                    ∀ i : ℕ, (hi : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'hi) := by
                  intro l; induction l with
                  | nil => intro _ _ hi; simp at hi
                  | cons x r ih =>
                    intro hw i hi; cases r with
                    | nil => simp at hi
                    | cons y t => cases i with | zero => exact hw.1 | succ i' => exact ih hw.2 i' (by simpa using hi)
                have hst := haux p hpwk (k - 1) (by omega)
                have hidx : p[k - 1 + 1]'(by omega) = b.1 := by
                  rw [← hplt, List.getLast_eq_getElem]; congr 1; omega
                rwa [hidx] at hst
              have h2 := (hdeg1_out _ b.1 hstep_last (hnotB_deg _ hprev_notB).1).1
              have ha3 : 3 ≤ undirDeg (undirGraph G) a.1 := (Finset.mem_filter.1 a.2).2
              rw [hdeg_eq a.1, h1, hab, h2] at ha3; omega
            · exact hpint a.1 hap hab a.2
          have hp_walk2 : IsDirWalk G (a.1 :: p) := by
            cases p with
            | nil => exact (hpne rfl).elim
            | cons x r =>
              rw [List.head_cons] at hphd
              exact ⟨hphd.symm ▸ hau_f, hpwk⟩
          have hp_path2 : IsDirPath G a.1 b.1 (a.1 :: p) :=
            ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨ha_not_p, hpnd⟩, hp_walk2, rfl,
             by simpa [List.getLast_cons hpne] using hplt⟩
          have hk1 : 1 ≤ k := by
            by_contra h0; have hk0 : k = 0 := by omega
            have : u = b.1 := by
              cases p with
              | nil => exact (hpne rfl).elim
              | cons x r =>
                cases r with
                | nil => exact hphd.symm.trans hplt
                | cons _ _ => simp at hplen; omega
            exact huB (this ▸ b.2)
          have hp_int2 : ∀ x ∈ a.1 :: p, x ≠ a.1 → x ≠ b.1 → x ∉ B := fun x hx hxa hxb =>
            hpint x ((List.mem_cons.1 hx).resolve_left hxa) hxb
          have hdir : DirChain a b := Or.inr ⟨a.1 :: p, by simp [hplen]; omega, hp_path2, hp_int2⟩
          have hout_a : outNbhd G a.1 = {u} := (hdeg1_in a.1 u hau_f (hnotB_deg u huB).2).2
          exact ⟨b, Or.inl hdir, Or.inl ⟨hau_f, hdir, Or.inr ⟨a.1 :: p, by simp [hplen]; omega,
            hp_path2, hp_int2, hout_a⟩⟩⟩
      · by_cases huB : u ∈ B
        · refine ⟨⟨u, huB⟩, Or.inr (Or.inl hua_b), Or.inr ⟨hua_b, Or.inl hua_b, Or.inl rfl⟩⟩
        · obtain ⟨b₀, hb₀B⟩ := hBne
          have htr : Relation.TransGen G.adj b₀ u :=
            (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC b₀ u)).resolve_left (fun h => huB (h.symm ▸ hb₀B))
          obtain ⟨m, _, hr⟩ := exists_reachIn_of_transGen htr
          obtain ⟨w, hw0, hwlast, hsteps⟩ := exists_walkFun_of_reachIn hr
          have hexB : ∃ t : ℕ, ∃ ht : t ≤ m, w ⟨m - t, by omega⟩ ∈ B :=
            ⟨m, le_rfl, by
              rw [show (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 from Fin.ext (by dsimp; omega), hw0]
              exact hb₀B⟩
          set t₀ : ℕ := Nat.find hexB
          have ht₀_spec := Nat.find_spec hexB
          change ∃ ht : t₀ ≤ m, w ⟨m - t₀, by omega⟩ ∈ B at ht₀_spec
          obtain ⟨ht₀_le, ht₀B⟩ := ht₀_spec
          have ht₀_pos : 1 ≤ t₀ := by
            by_contra h0
            have ht0 : t₀ = 0 := by omega
            have hfin : (⟨m - t₀, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by dsimp; omega)
            rw [hfin] at ht₀B
            exact huB (hwlast ▸ ht₀B)
          have hprev_notB : ∀ s : ℕ, s < t₀ → w ⟨m - s, by omega⟩ ∉ B := fun s hs hB =>
            Nat.find_min hexB hs ⟨le_trans (le_of_lt hs) ht₀_le, hB⟩
          have hdistinct : ∀ s₁ s₂ : ℕ, (h1 : s₁ ≤ t₀) → (h2 : s₂ ≤ t₀) → s₁ < s₂ →
              w ⟨m - s₁, by omega⟩ ≠ w ⟨m - s₂, by omega⟩ := by
            intro s₁ s₂ h1 h2 hlt heq
            by_cases hs2t : s₂ = t₀
            · subst hs2t
              exact hprev_notB s₁ hlt (heq.symm ▸ ht₀B)
            · have hper : ∀ d : ℕ, (hd : s₂ + d ≤ t₀) →
                  w ⟨m - (s₁ + d), by omega⟩ = w ⟨m - (s₂ + d), by omega⟩ := by
                intro d
                induction d with
                | zero => intro _; exact heq
                | succ d ih =>
                  intro hd
                  have hprev := ih (by omega)
                  have hnotB : w ⟨m - (s₁ + d), by omega⟩ ∉ B := hprev_notB (s₁ + d) (by omega)
                  have hadj1 : G.adj (w ⟨m - (s₁ + d + 1), by omega⟩) (w ⟨m - (s₁ + d), by omega⟩) := by
                    have ha1 : (⟨m - (s₁ + d + 1), by omega⟩ : Fin m).castSucc = ⟨m - (s₁ + d + 1), by omega⟩ := Fin.ext rfl
                    have ha2 : (⟨m - (s₁ + d + 1), by omega⟩ : Fin m).succ = ⟨m - (s₁ + d), by omega⟩ := Fin.ext (by dsimp; omega)
                    simpa only [ha1, ha2] using hsteps ⟨m - (s₁ + d + 1), by omega⟩
                  have hadj2 : G.adj (w ⟨m - (s₂ + d + 1), by omega⟩) (w ⟨m - (s₁ + d), by omega⟩) := by
                    rw [hprev]
                    have ha1 : (⟨m - (s₂ + d + 1), by omega⟩ : Fin m).castSucc = ⟨m - (s₂ + d + 1), by omega⟩ := Fin.ext rfl
                    have ha2 : (⟨m - (s₂ + d + 1), by omega⟩ : Fin m).succ = ⟨m - (s₂ + d), by omega⟩ := Fin.ext (by dsimp; omega)
                    simpa only [ha1, ha2] using hsteps ⟨m - (s₂ + d + 1), by omega⟩
                  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hnotB_deg _ hnotB).2
                  have hz1 : w ⟨m - (s₁ + d + 1), by omega⟩ = z :=
                    Finset.mem_singleton.1 (hz ▸ mem_inNbhd.2 hadj1)
                  have hz2 : w ⟨m - (s₂ + d + 1), by omega⟩ = z :=
                    Finset.mem_singleton.1 (hz ▸ mem_inNbhd.2 hadj2)
                  exact hz1.trans hz2.symm
              have hcontra := hper (t₀ - s₂) (by omega)
              have hfin1 : (⟨m - (s₂ + (t₀ - s₂)), by omega⟩ : Fin (m + 1)) = ⟨m - t₀, by omega⟩ := by
                ext; dsimp; omega
              rw [hfin1] at hcontra
              exact hprev_notB (s₁ + (t₀ - s₂)) (by omega) (hcontra.symm ▸ ht₀B)
          let p : List V := (List.finRange (t₀ + 1)).map fun i => w ⟨m - t₀ + i.val, by omega⟩
          have hp_len : p.length = t₀ + 1 := by simp [p]
          have hp_ne : p ≠ [] := by intro h; have := congrArg List.length h; simp [p] at this
          have hp_nd : p.Nodup := by
            refine (List.nodup_finRange (t₀ + 1)).map_on fun i _ j _ heq => ?_
            by_contra hne
            have hrew : ∀ k : Fin (t₀ + 1), (⟨m - t₀ + k.val, by omega⟩ : Fin (m + 1)) = ⟨m - (t₀ - k.val), by omega⟩ :=
              fun k => Fin.ext (by dsimp; omega)
            rw [hrew i, hrew j] at heq
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact hdistinct (t₀ - j.val) (t₀ - i.val) (by omega) (by omega) (by omega) heq.symm
            · exact hdistinct (t₀ - i.val) (t₀ - j.val) (by omega) (by omega) (by omega) heq
          have hp_walk : IsDirWalk G p := by
            have haux : ∀ (l : List (Fin (t₀ + 1))),
                (∀ idx : ℕ, (h : idx + 1 < l.length) →
                  (l[idx + 1]'h).val = (l[idx]'(by omega)).val + 1) →
                IsDirWalk G (l.map fun i => w ⟨m - t₀ + i.val, by omega⟩) := by
              intro l; induction l with
              | nil => intro _; trivial
              | cons i r ih =>
                intro hcons; cases r with
                | nil => trivial
                | cons j t =>
                  refine ⟨?_, ih fun idx hidx => hcons (idx + 1) (by simpa using hidx)⟩
                  have hsucc : j.val = i.val + 1 := hcons 0 (by simp)
                  have ha1 : (⟨m - t₀ + i.val, by omega⟩ : Fin m).castSucc = ⟨m - t₀ + i.val, by omega⟩ := Fin.ext rfl
                  have ha2 : (⟨m - t₀ + i.val, by omega⟩ : Fin m).succ = ⟨m - t₀ + j.val, by omega⟩ := Fin.ext (by dsimp; omega)
                  simpa only [ha1, ha2] using hsteps ⟨m - t₀ + i.val, by omega⟩
            refine haux (List.finRange (t₀ + 1)) fun idx hidx => ?_
            simp only [List.length_finRange] at hidx
            simp [List.getElem_finRange]
          let b : B := ⟨w ⟨m - t₀, by omega⟩, ht₀B⟩
          have hp_head : p.head hp_ne = b.1 := by
            have : p[0]'(by rw [hp_len]; omega) = b.1 := by simp [p, b]
            simpa [List.head_eq_getElem_zero] using this
          have hp_last : p.getLast hp_ne = u := by
            rw [List.getLast_eq_getElem]
            have hidx : (⟨m - t₀ + t₀, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by dsimp; omega)
            simp [p, hidx, hwlast]
          have hp_int : ∀ x ∈ p, x ≠ b.1 → x ∉ B := by
            intro x hx hxb
            rcases List.mem_map.1 hx with ⟨i, _, rfl⟩
            by_cases hi0 : i.val = 0
            · exfalso; apply hxb; dsimp only [b]; congr 1; ext; simp [hi0]
            · have hrew : (⟨m - t₀ + i.val, by omega⟩ : Fin (m + 1)) = ⟨m - (t₀ - i.val), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hrew]; exact hprev_notB (t₀ - i.val) (by omega)
          have ha_not_p : a.1 ∉ p := fun hap => by
            by_cases hab : a.1 = b.1
            · have h2 := (hdeg1_out u a.1 hua_b (hnotB_deg u huB).1).1
              have hnext_notB : w ⟨m - t₀ + 1, by omega⟩ ∉ B := by
                have hrew : (⟨m - t₀ + 1, by omega⟩ : Fin (m + 1)) = ⟨m - (t₀ - 1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hrew]; exact hprev_notB (t₀ - 1) (by omega)
              have hstep0 : G.adj b.1 (w ⟨m - t₀ + 1, by omega⟩) := by
                have ha1 : (⟨m - t₀, by omega⟩ : Fin m).castSucc = ⟨m - t₀, by omega⟩ := Fin.ext rfl
                have ha2 : (⟨m - t₀, by omega⟩ : Fin m).succ = ⟨m - t₀ + 1, by omega⟩ := Fin.ext rfl
                simpa only [ha1, ha2] using hsteps ⟨m - t₀, by omega⟩
              have h1 := (hdeg1_in b.1 _ hstep0 (hnotB_deg _ hnext_notB).2).1
              have ha3 : 3 ≤ undirDeg (undirGraph G) a.1 := (Finset.mem_filter.1 a.2).2
              rw [hdeg_eq a.1, hab, h1, ← hab, h2] at ha3; omega
            · exact hp_int a.1 hap hab a.2
          let p2 : List V := p ++ [a.1]
          have hp2_ne : p2 ≠ [] := by simp [p2]
          have hp2_nd : p2.Nodup := by
            rw [List.nodup_append]
            exact ⟨hp_nd, List.nodup_singleton a.1, fun x hx y hy hxy =>
              ha_not_p (by rw [← List.mem_singleton.1 hy, ← hxy]; exact hx)⟩
          have hp2_walk : IsDirWalk G p2 :=
            DirectedConnectivity.isDirWalk_append_arc hp_ne (List.cons_ne_nil a.1 []) hp_walk trivial
              (by rw [hp_last]; exact hua_b)
          have hp2_path : IsDirPath G b.1 a.1 p2 :=
            ⟨hp2_ne, hp2_nd, hp2_walk, by simpa [p2, List.head_append_of_ne_nil hp_ne] using hp_head,
             by simp [p2]⟩
          have hp2_int : ∀ x ∈ p2, x ≠ b.1 → x ≠ a.1 → x ∉ B := fun x hx hxb hxa => by
            rcases List.mem_append.1 hx with hxp | hx1
            · exact hp_int x hxp hxb
            · exact (hxa (List.mem_singleton.1 hx1)).elim
          have hdir : DirChain b a := Or.inr ⟨p2, by simp [p2, hp_len]; omega, hp2_path, hp2_int⟩
          have hin_a : inNbhd G a.1 = {u} := (hdeg1_out u a.1 hua_b (hnotB_deg u huB).1).2
          exact ⟨b, Or.inr hdir, Or.inr ⟨hua_b, hdir, Or.inr ⟨p2, by simp [p2, hp_len]; omega,
            hp2_path, hp2_int, hin_a⟩⟩⟩
    let S_G : Finset V := Finset.univ.filter fun u => (undirGraph G).Adj a.1 u
    let S_H : Finset B := Finset.univ.filter fun b => H.Adj a b
    have hcard_le : S_G.card ≤ S_H.card := by
      have hmap_ex' : ∀ u ∈ S_G, ∃ b ∈ S_H,
          ((G.adj a.1 u ∧ DirChain a b ∧
              (u = b.1 ∨ ∃ p : List V, 3 ≤ p.length ∧ IsDirPath G a.1 b.1 p ∧
                (∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B) ∧ outNbhd G a.1 = {u})) ∨
           (G.adj u a.1 ∧ DirChain b a ∧
              (u = b.1 ∨ ∃ p : List V, 3 ≤ p.length ∧ IsDirPath G b.1 a.1 p ∧
                (∀ x ∈ p, x ≠ b.1 → x ≠ a.1 → x ∉ B) ∧ inNbhd G a.1 = {u}))) := fun u hu => by
        obtain ⟨b, hHb, hspec⟩ := hmap_ex u (Finset.mem_filter.1 hu).2
        exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, hHb⟩, hspec⟩
      choose f hf_mem hf_spec using hmap_ex'
      refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ S_G then f u h else a) ?_ ?_
      · intro u hu; simp only [Finset.mem_coe] at hu ⊢; simp [hu, hf_mem u hu]
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe] at hu₁ hu₂
        simp only [hu₁, hu₂, ↓reduceDIte] at heq
        rcases hf_spec u₁ hu₁ with ⟨hf1, hdc1, h1⟩ | ⟨hb1, hdc1, h1⟩ <;>
          rcases hf_spec u₂ hu₂ with ⟨hf2, hdc2, h2⟩ | ⟨hb2, hdc2, h2⟩
        · rcases h1 with hu1_eq | ⟨_, _, _, _, hout1⟩
          · rcases h2 with hu2_eq | ⟨_, _, _, _, hout2⟩
            · exact hu1_eq.trans ((congrArg Subtype.val heq).trans hu2_eq.symm)
            · have hm : u₁ ∈ outNbhd G a.1 := mem_outNbhd.2 hf1
              rw [hout2, Finset.mem_singleton] at hm; exact hm
          · have hm : u₂ ∈ outNbhd G a.1 := mem_outNbhd.2 hf2
            rw [hout1, Finset.mem_singleton] at hm; exact hm.symm
        · exfalso; rw [heq] at hdc1; exact hno_both_dir a (f u₂ hu₂) ⟨hdc1, hdc2⟩
        · exfalso; rw [heq] at hdc1; exact hno_both_dir a (f u₂ hu₂) ⟨hdc2, hdc1⟩
        · rcases h1 with hu1_eq | ⟨_, _, _, _, hin1⟩
          · rcases h2 with hu2_eq | ⟨_, _, _, _, hin2⟩
            · exact hu1_eq.trans ((congrArg Subtype.val heq).trans hu2_eq.symm)
            · have hm : u₁ ∈ inNbhd G a.1 := mem_inNbhd.2 hb1
              rw [hin2, Finset.mem_singleton] at hm; exact hm
          · have hm : u₂ ∈ inNbhd G a.1 := mem_inNbhd.2 hb2
            rw [hin1, Finset.mem_singleton] at hm; exact hm.symm
    have ha3 : 3 ≤ S_G.card := (Finset.mem_filter.1 a.2).2
    have hSH_eq : S_H.card = undirDeg H a := by
      unfold undirDeg; congr 1; ext b; simp [S_H]
    rw [← hSH_eq]
    exact le_trans ha3 hcard_le
  have hdir_path_ex : ∀ a b : B, DirChain a b →
      ∃ p : List V, IsDirPath G a.1 b.1 p ∧ ∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B := hex_dirPath
  let Pdir : (a b : B) → DirChain a b → List V := fun a b h => Classical.choose (hdir_path_ex a b h)
  have hPdir : ∀ a b (h : DirChain a b),
      IsDirPath G a.1 b.1 (Pdir a b h) ∧ ∀ x ∈ Pdir a b h, x ≠ a.1 → x ≠ b.1 → x ∉ B :=
    fun a b h => Classical.choose_spec (hdir_path_ex a b h)
  let P : (a b : B) → H.Adj a b → List V := fun a b h =>
    if h1 : DirChain a b then Pdir a b h1
    else (Pdir b a (h.resolve_left h1)).reverse
  refine ⟨B, H, hBne, hH_deg, P, ?_, ?_, ?_⟩
  · intro a b h
    dsimp only [P]
    split_ifs with h1
    · obtain ⟨⟨hne, hnd, hwk, hhd, hlt⟩, hint⟩ := hPdir a b h1
      have hwkU : IsUndirWalk (undirGraph G) (Pdir a b h1) := by
        have haux : ∀ l : List V, IsDirWalk G l → IsUndirWalk (undirGraph G) l := fun l => by
          induction l with
          | nil => intro _; trivial
          | cons u r ih => intro hw; cases r with | nil => trivial | cons v t => exact ⟨Or.inl hw.1, ih hw.2⟩
        exact haux _ hwk
      exact ⟨hne, hnd, hwkU, hhd, hlt, hint⟩
    · have h2 : DirChain b a := h.resolve_left h1
      obtain ⟨⟨hne, hnd, hwk, hhd, hlt⟩, hint⟩ := hPdir b a h2
      have hwkU : IsUndirWalk (undirGraph G) (Pdir b a h2) := by
        have haux : ∀ l : List V, IsDirWalk G l → IsUndirWalk (undirGraph G) l := fun l => by
          induction l with
          | nil => intro _; trivial
          | cons u r ih => intro hw; cases r with | nil => trivial | cons v t => exact ⟨Or.inl hw.1, ih hw.2⟩
        exact haux _ hwk
      have hneR : (Pdir b a h2).reverse ≠ [] := by simp [hne]
      refine ⟨hneR, List.nodup_reverse.2 hnd, isUndirWalk_reverse hwkU, ?_, ?_, ?_⟩
      · rw [List.head_reverse]; exact hlt
      · rw [List.getLast_reverse]; exact hhd
      · intro x hx hxa hxb
        exact hint x (List.mem_reverse.1 hx) hxb hxa
  · intro a b h
    dsimp only [P]
    by_cases h1 : DirChain a b
    · have hnot2 : ¬ DirChain b a := fun h2 => hno_both_dir a b ⟨h1, h2⟩
      simp [h1, hnot2]
    · have h2 : DirChain b a := h.resolve_left h1
      simp [h1, h2]
  · have hinterior_unique : ∀ (a b c d : B) (p q' : List V),
        IsDirPath G a.1 b.1 p → (∀ z ∈ p, z ≠ a.1 → z ≠ b.1 → z ∉ B) →
        IsDirPath G c.1 d.1 q' → (∀ z ∈ q', z ≠ c.1 → z ≠ d.1 → z ∉ B) →
        ∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∈ q' → x ≠ c.1 → x ≠ d.1 → a = c ∧ b = d := by
      intro a b c d p q' ⟨hpne, hpnd, hpwk, hphd, hplt⟩ hpint ⟨hqne, hqnd, hqwk, hqhd, hqlt⟩ hqint
        x hxp hxa hxb hxq hxc hxd
      have hstep_walk : ∀ (l : List V), IsDirWalk G l →
          ∀ i : ℕ, (hi : i + 1 < l.length) → G.adj (l[i]'(by omega)) (l[i + 1]'hi) := by
        intro l; induction l with
        | nil => intro _ _ hi; simp at hi
        | cons u r ih =>
          intro hw i hi; cases r with
          | nil => simp at hi
          | cons v t => cases i with | zero => exact hw.1 | succ i' => exact ih hw.2 i' (by simpa using hi)
      rcases List.getElem_of_mem hxp with ⟨ip, hip, hpx⟩
      rcases List.getElem_of_mem hxq with ⟨iq, hiq, hqx⟩
      have hfwd : ∀ t : ℕ, (h1 : ip + t < p.length) → (h2 : iq + t < q'.length) →
          p[ip + t]'h1 = q'[iq + t]'h2 := by
        intro t
        induction t with
        | zero => intro _ _; exact hpx.trans hqx.symm
        | succ t ih =>
          intro h1 h2
          have hprev := ih (by omega) (by omega)
          have hnotB : p[ip + t]'(by omega) ∉ B := by
            refine hpint _ (List.getElem_mem _) ?_ ?_
            · rw [← hphd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq
              have hip0 : ip ≠ 0 := fun h0 => hxa (by
                rw [← hpx, ← hphd, List.head_eq_getElem_zero]; congr 1)
              omega
            · rw [← hplt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq; omega
          have hadj1 := hstep_walk p hpwk (ip + t) h1
          have hadj2 : G.adj (p[ip + t]'(by omega)) (q'[iq + t + 1]'h2) :=
            hprev ▸ hstep_walk q' hqwk (iq + t) h2
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hnotB_deg _ hnotB).1
          exact (Finset.mem_singleton.1 (hz ▸ mem_outNbhd.2 hadj1)).trans
            (Finset.mem_singleton.1 (hz ▸ mem_outNbhd.2 hadj2)).symm
      have hbd : b = d := by
        let dp := p.length - 1 - ip
        let dq := q'.length - 1 - iq
        rcases le_total dp dq with hle | hle
        · have hmin_eq := hfwd dp (by omega) (by omega)
          have hlast : p[ip + dp]'(by omega) = b.1 := by
            rw [← hplt, List.getLast_eq_getElem]; congr 1; omega
          rw [hlast] at hmin_eq
          by_cases heq_d : iq + dp = q'.length - 1
          · apply Subtype.ext; rw [hmin_eq, ← hqlt, List.getLast_eq_getElem]; congr 1
          · exfalso
            refine hqint (q'[iq + dp]'(by omega)) (List.getElem_mem _) ?_ ?_ (hmin_eq ▸ b.2)
            · rw [← hqhd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hqnd (by omega) (by omega) heq
              have hiq0 : iq ≠ 0 := fun h0 => hxc (by
                rw [← hqx, ← hqhd, List.head_eq_getElem_zero]; congr 1)
              omega
            · rw [← hqlt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hqnd (by omega) (by omega) heq; omega
        · have hmin_eq := hfwd dq (by omega) (by omega)
          have hlast : q'[iq + dq]'(by omega) = d.1 := by
            rw [← hqlt, List.getLast_eq_getElem]; congr 1; omega
          rw [hlast] at hmin_eq
          by_cases heq_p : ip + dq = p.length - 1
          · apply Subtype.ext; rw [← hmin_eq, ← hplt, List.getLast_eq_getElem]; congr 1; exact heq_p.symm
          · exfalso
            refine hpint (p[ip + dq]'(by omega)) (List.getElem_mem _) ?_ ?_ (hmin_eq.symm ▸ d.2)
            · rw [← hphd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq
              have hip0 : ip ≠ 0 := fun h0 => hxa (by
                rw [← hpx, ← hphd, List.head_eq_getElem_zero]; congr 1)
              omega
            · rw [← hplt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq; omega
      have hbwd : ∀ t : ℕ, (h1 : t ≤ ip) → (h2 : t ≤ iq) →
          p[ip - t]'(by omega) = q'[iq - t]'(by omega) := by
        intro t
        induction t with
        | zero => intro _ _; exact hpx.trans hqx.symm
        | succ t ih =>
          intro h1 h2
          have hprev := ih (by omega) (by omega)
          have hnotB : p[ip - t]'(by omega) ∉ B := by
            refine hpint _ (List.getElem_mem _) ?_ ?_
            · rw [← hphd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq; omega
            · rw [← hplt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq
              have hipL : ip ≠ p.length - 1 := fun hL => hxb (by
                rw [← hpx, ← hplt, List.getLast_eq_getElem]; congr 1)
              omega
          have hadj1 : G.adj (p[ip - (t + 1)]'(by omega)) (p[ip - t]'(by omega)) := by
            have hs := hstep_walk p hpwk (ip - (t + 1)) (by omega)
            have hi : p[ip - (t + 1) + 1]'(by omega) = p[ip - t]'(by omega) := by congr 1; omega
            rwa [hi] at hs
          have hadj2 : G.adj (q'[iq - (t + 1)]'(by omega)) (p[ip - t]'(by omega)) := by
            rw [hprev]
            have hs := hstep_walk q' hqwk (iq - (t + 1)) (by omega)
            have hi : q'[iq - (t + 1) + 1]'(by omega) = q'[iq - t]'(by omega) := by congr 1; omega
            rwa [hi] at hs
          obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hnotB_deg _ hnotB).2
          exact (Finset.mem_singleton.1 (hz ▸ mem_inNbhd.2 hadj1)).trans
            (Finset.mem_singleton.1 (hz ▸ mem_inNbhd.2 hadj2)).symm
      have hac : a = c := by
        rcases le_total ip iq with hle | hle
        · have hmin_eq := hbwd ip le_rfl hle
          have h0 : p[ip - ip]'(by omega) = a.1 := by
            have : ip - ip = 0 := Nat.sub_self ip
            simp only [this]; rw [← List.head_eq_getElem_zero hpne, hphd]
          rw [h0] at hmin_eq
          by_cases heq_0 : iq - ip = 0
          · apply Subtype.ext; rw [hmin_eq, ← hqhd, List.head_eq_getElem_zero hqne]; congr 1
          · exfalso
            refine hqint (q'[iq - ip]'(by omega)) (List.getElem_mem _) ?_ ?_ (hmin_eq ▸ a.2)
            · rw [← hqhd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hqnd (by omega) (by omega) heq; omega
            · rw [← hqlt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hqnd (by omega) (by omega) heq
              have hiqL : iq ≠ q'.length - 1 := fun hL => hxd (by
                rw [← hqx, ← hqlt, List.getLast_eq_getElem]; congr 1)
              omega
        · have hmin_eq := hbwd iq hle le_rfl
          have h0 : q'[iq - iq]'(by omega) = c.1 := by
            have : iq - iq = 0 := Nat.sub_self iq
            simp only [this]; rw [← List.head_eq_getElem_zero hqne, hqhd]
          rw [h0] at hmin_eq
          by_cases heq_0 : ip - iq = 0
          · apply Subtype.ext; rw [← hmin_eq, ← hphd, List.head_eq_getElem_zero hpne]; congr 1; exact heq_0.symm
          · exfalso
            refine hpint (p[ip - iq]'(by omega)) (List.getElem_mem _) ?_ ?_ (hmin_eq.symm ▸ c.2)
            · rw [← hphd, List.head_eq_getElem_zero]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq; omega
            · rw [← hplt, List.getLast_eq_getElem]
              intro heq; have := nodup_getElem_inj hpnd (by omega) (by omega) heq
              have hipL : ip ≠ p.length - 1 := fun hL => hxb (by
                rw [← hpx, ← hplt, List.getLast_eq_getElem]; congr 1)
              omega
      exact ⟨hac, hbd⟩
    intro a b hab c d hcd hne_e x hx hxa hxb y hy hyc hyd hxy
    subst hxy
    dsimp only [P] at hx hy
    split_ifs at hx hy with h1 h2 h2'
    · obtain ⟨rfl, rfl⟩ := hinterior_unique a b c d _ _ (hPdir a b h1).1 (hPdir a b h1).2
        (hPdir c d h2).1 (hPdir c d h2).2 x hx hxa hxb hy hyc hyd
      exact hne_e rfl
    · have h2r := hcd.resolve_left h2
      obtain ⟨rfl, rfl⟩ := hinterior_unique a b d c _ _ (hPdir a b h1).1 (hPdir a b h1).2
        (hPdir d c h2r).1 (hPdir d c h2r).2 x hx hxa hxb (List.mem_reverse.1 hy) hyd hyc
      exact hne_e Sym2.eq_swap
    · have h1r := hab.resolve_left h1
      obtain ⟨rfl, rfl⟩ := hinterior_unique b a c d _ _ (hPdir b a h1r).1 (hPdir b a h1r).2
        (hPdir c d h2').1 (hPdir c d h2').2 x (List.mem_reverse.1 hx) hxb hxa hy hyc hyd
      exact hne_e Sym2.eq_swap
    · have h1r := hab.resolve_left h1
      have h2r := hcd.resolve_left h2'
      obtain ⟨rfl, rfl⟩ := hinterior_unique b a d c _ _ (hPdir b a h1r).1 (hPdir b a h1r).2
        (hPdir d c h2r).1 (hPdir d c h2r).2 x (List.mem_reverse.1 hx) hxb hxa
        (List.mem_reverse.1 hy) hyd hyc
      exact hne_e rfl

/-- **Astra #119 Theorem 6 (No Minimum-Degree-`≥ 3` Subdivision ⇒ All-`q` Hereditary Weighted `CH(q)`):**
For ALL `q ≥ 2`, if a finite `QFree(q)` digraph `D` has an underlying undirected graph containing
no subdivision of a simple graph of minimum degree `≥ 3`, then `HereditaryWeightedCH D q` (and
`WeightedCH D q` when nonempty) holds! -/
theorem no_minDeg3_subdiv_hereditary_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree D q)
    (hNoSub : ¬ HasMinDeg3Subdiv (undirGraph D)) :
    HereditaryWeightedCH D q ∧ (Nonempty V → WeightedCH D q) := by
  have hlift_subdiv : ∀ S : Finset V, HasMinDeg3Subdiv (undirGraph (D.induce S)) →
      HasMinDeg3Subdiv (undirGraph D) := by
    rintro S ⟨B₀, H₀, hB₀ne, hdeg₀, P₀, hP₀_path, hP₀_rev, hP₀_disj⟩
    let B : Finset V := B₀.map ⟨Subtype.val, Subtype.val_injective⟩
    have hBne : B.Nonempty := hB₀ne.map
    let eB : B₀ ≃ B :=
      { toFun := fun b => ⟨b.1.1, Finset.mem_map.2 ⟨b.1, b.2, rfl⟩⟩
        invFun := fun b =>
          ⟨⟨b.1, by rcases Finset.mem_map.1 b.2 with ⟨x, _, hval⟩; exact hval ▸ x.2⟩,
           by rcases Finset.mem_map.1 b.2 with ⟨x, hx, hval⟩
              have : (⟨b.1, by rcases Finset.mem_map.1 b.2 with ⟨y, _, hy⟩; exact hy ▸ y.2⟩ : {y : V // y ∈ S}) = x :=
                Subtype.ext hval.symm
              simpa [this] using hx⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    let H : SimpleGraph B := H₀.comap eB.symm
    have hH_deg : ∀ b : B, 3 ≤ undirDeg H b := fun b => by
      have heq : undirDeg H b = undirDeg H₀ (eB.symm b) := by
        unfold undirDeg
        refine Finset.card_bij (fun c _ => eB.symm c) ?_ ?_ ?_
        · intro c hc; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩
        · intro c₁ _ c₂ _ h; exact eB.symm.injective h
        · intro c hc
          refine ⟨eB c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, eB.symm_apply_apply c⟩
          change H₀.Adj (eB.symm b) (eB.symm (eB c))
          rw [eB.symm_apply_apply]
          exact (Finset.mem_filter.1 hc).2
      rw [heq]; exact hdeg₀ (eB.symm b)
    let P : (a b : B) → H.Adj a b → List V := fun a b h =>
      (P₀ (eB.symm a) (eB.symm b) h).map Subtype.val
    refine ⟨B, H, hBne, hH_deg, P, ?_, ?_, ?_⟩
    · intro a b h
      obtain ⟨hne₀, hnd₀, hwk₀, hhd₀, hlt₀, hint₀⟩ := hP₀_path (eB.symm a) (eB.symm b) h
      have hne : P a b h ≠ [] := mt List.map_eq_nil_iff.1 hne₀
      refine ⟨hne, hnd₀.map Subtype.val_injective,
        isUndirWalk_map Subtype.val (fun _ _ hadj => hadj) hwk₀, ?_, ?_, ?_⟩
      · rw [List.head_map, hhd₀]; rfl
      · rw [List.getLast_map, hlt₀]; rfl
      · intro x hx hxa hxb hxB
        rcases List.mem_map.1 hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_map.1 hxB with ⟨v, hvB₀, hvu⟩
        have : u = v := Subtype.ext hvu.symm
        subst this
        exact hint₀ u hu (fun h' => hxa (congrArg Subtype.val h'))
          (fun h' => hxb (congrArg Subtype.val h')) hvB₀
    · intro a b h
      dsimp only [P]
      rw [hP₀_rev (eB.symm a) (eB.symm b) h, List.map_reverse]
    · intro a b hab c d hcd hne_e x hx hxa hxb y hy hyc hyd hxy
      rcases List.mem_map.1 hx with ⟨u, hu, rfl⟩
      rcases List.mem_map.1 hy with ⟨v, hv, rfl⟩
      have hne_e0 : s(eB.symm a, eB.symm b) ≠ s(eB.symm c, eB.symm d) := by
        intro heq
        apply hne_e
        rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [eB.symm.injective h1, eB.symm.injective h2]
        · rw [eB.symm.injective h1, eB.symm.injective h2, Sym2.eq_swap]
      exact hP₀_disj (eB.symm a) (eB.symm b) hab (eB.symm c) (eB.symm d) hcd hne_e0
        u hu (fun h => hxa (congrArg Subtype.val h)) (fun h => hxb (congrArg Subtype.val h))
        v hv (fun h => hyc (congrArg Subtype.val h)) (fun h => hyd (congrArg Subtype.val h))
        (Subtype.ext hxy)
  have hhered : HereditaryWeightedCH D q := by
    by_contra hfail
    obtain ⟨S, hSne, hminS⟩ := exists_minimal_support_of_not_hereditary hfail
    have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
    exact hNoSub (hlift_subdiv S (minimal_failure_hasMinDeg3Subdiv hq (qFree_induce' D S hQ) hminS))
  exact ⟨hhered, fun _ => weightedCH_of_hereditary hhered⟩

/-- Every subdivision of a simple graph `H` on `B ⊆ V` yields `HasMinor G H`.
Delegated to `DATG.Core.DirectedTreewidth.hasMinor_of_hasMinDeg3Subdiv`. -/
private lemma hasMinor_of_hasMinDeg3Subdiv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hsub : HasMinDeg3Subdiv G) :
    ∃ (B : Finset V) (H : SimpleGraph B), B.Nonempty ∧ (∀ b : B, 3 ≤ undirDeg H b) ∧ HasMinor G H :=
  DATG.Core.DirectedTreewidth.hasMinor_of_hasMinDeg3Subdiv hsub

/-- **Dirac's Lemma (Astra #119 Theorem 6):**
Delegated to `DATG.Core.DirectedTreewidth.exists_deg_le_two_outside_clique_of_k4MinorFree`. -/
private lemma exists_deg_le_two_outside_clique_of_k4MinorFree.{u} :
    ∀ (n : ℕ), 3 ≤ n → ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → K4MinorFree G →
      ∀ (x y : V), (x = y ∨ G.Adj x y) → ∃ v : V, v ≠ x ∧ v ≠ y ∧ undirDeg G v ≤ 2 :=
  DATG.Core.DirectedTreewidth.exists_deg_le_two_outside_clique_of_k4MinorFree

/-- **Astra #119 Theorem 6 (All-`q` $K_4$-Minor-Free / Partial `2`-Trees Exact Hereditary Weighted `CH(q)`):**
For ALL `q ≥ 2`, EVERY orientation `D ∈ QFree(q)` of a `$K_4$-minor-free` simple graph (in
particular every partial `2`-tree, every series–parallel graph, and every outerplanar graph!)
satisfies `HereditaryWeightedCH D q` (and `WeightedCH D q` when nonempty). -/
theorem k4MinorFree_hereditary_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree D q)
    (hK4 : K4MinorFree (undirGraph D)) :
    HereditaryWeightedCH D q ∧ (Nonempty V → WeightedCH D q) := by
  refine no_minDeg3_subdiv_hereditary_weighted_ch hq hQ fun hsub => ?_
  obtain ⟨B, H, hBne, hdeg, hminor⟩ := hasMinor_of_hasMinDeg3Subdiv hsub
  have hfreeH : K4MinorFree H := fun hHK4 => hK4 (hasMinor_trans hminor hHK4)
  obtain ⟨b₀, hb₀B⟩ := hBne
  have hB3 : 3 ≤ Fintype.card B := by
    have h3 := hdeg ⟨b₀, hb₀B⟩
    unfold undirDeg DATG.Core.DirectedTreewidth.undirDeg at h3
    have hle : (Finset.univ.filter fun c : B => H.Adj ⟨b₀, hb₀B⟩ c).card ≤ Fintype.card B :=
      Finset.card_le_univ _
    omega
  obtain ⟨v, _, _, hvle⟩ := exists_deg_le_two_outside_clique_of_k4MinorFree (Fintype.card B) hB3 H
    rfl hfreeH ⟨b₀, hb₀B⟩ ⟨b₀, hb₀B⟩ (Or.inl rfl)
  have := hdeg v
  omega

end Block2TwoCutAndMinorFree

/-! ## Block 3: Exact Bordered Schur Elimination & Sharp Rank-One Regular Splitting Range (Astra #119 Theorems 1–2) -/

section Block3BorderedSchurAndRegularSplitting

variable {V : Type*}

private lemma chLoadMat_principalSub [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ) (F : Finset V) :
    principalSub (chLoadMat D q) F = chLoadMat (D.induce F) q := by
  ext i j
  simp only [principalSub, chLoadMat, adjMat, Digraph.induce, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  exact if_congr Subtype.ext_iff.symm rfl rfl

private lemma mat_mul_eq_one_comm {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α ℝ}
    (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hAu : IsUnit A.det := isUnit_iff_exists_inv.2 ⟨B.det, hdet⟩
  have hB : B = A⁻¹ := by
    calc B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hAu, Matrix.one_mul]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB]
  exact Matrix.nonsing_inv_mul A hAu

/-- **Astra #119 Theorem 1 (Exact Bordered Schur Elimination — Valid Even When `d_F = 0`):**
For ANY finite digraph `D`, `q ≥ 2`, and vertex subset `F : Finset V`:
1. The load principal block `M_{F,F} = chLoadMat (D.induce F) q` satisfies
   `det(M_{F,F}) ≡ 1 [ZMOD q]` and is unconditionally invertible over `ℝ`;
2. `det(N_{F,F}) = det(M_{F,F}) * d_F`, where `d_F = 1 - ∑ (M_{F,F}⁻¹ *ᵥ 1)`;
3. Whenever `N = chSignedMat D q` is invertible with `B = N⁻¹`, `u = B *ᵥ 1`, `v = Bᵀ *ᵥ 1`,
   `T = ∑ u`, the bordered operator `D_F = [[D_blk, -a], [-bᵀ, d_F]]` on `Fᶜ ⊕ Unit` has exact
   two-sided inverse `[[B_{K,K}, u_K], [v_Kᵀ, 1 + T]]` unconditionally (even when `d_F = 0`!),
   yielding:
   - `B_{K,K} *ᵥ a = d_F • u_K`, `B_{K,K}ᵀ *ᵥ b = d_F • v_K`,
     `v_K ⬝ᵥ a = d_F * (1 + T) - 1`, `b ⬝ᵥ u_K = d_F * (1 + T) - 1`;
   - When `d_F ≠ 0`: `N_{F,F}` is invertible, `schurCompElim N F = D_blk - d_F⁻¹ • (a ⊗ b)`,
     and `B_{K,K} = (schurCompElim N F)⁻¹`;
   - When `d_F = 0`: `a` and `b` span the exact `1`-dimensional right and left nullspaces of `B_{K,K}`
     with `v_K ⬝ᵥ a = -1` and `b ⬝ᵥ u_K = -1`. -/
theorem ch_bordered_schur_inv [Fintype V] [DecidableEq V]
    (D : Digraph V) {q : ℕ} (hq : 2 ≤ q) (F : Finset V) :
    let M := chLoadMat D q
    let N := chSignedMat D q
    let K := Fᶜ
    let M_FF := principalSub M F
    let C := M_FF⁻¹
    let L := blockSub M K F
    let R := blockSub M F K
    let D_blk := schurCompElim M F
    let a : {x : V // x ∈ K} → ℝ := (fun _ => (1 : ℝ)) - L *ᵥ (C *ᵥ (fun _ => (1 : ℝ)))
    let b : {x : V // x ∈ K} → ℝ := (fun _ => (1 : ℝ)) - Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))
    let d_F : ℝ := 1 - ∑ i : {x : V // x ∈ F}, (C *ᵥ (fun _ => (1 : ℝ))) i
    (chLoadMatInt (D.induce F) q).det ≡ 1 [ZMOD (q : ℤ)] ∧
    IsUnit M_FF.det ∧
    (principalSub N F).det = M_FF.det * d_F ∧
    (IsUnit N.det →
      let B := N⁻¹
      let u := B *ᵥ (fun _ => (1 : ℝ))
      let v := Bᵀ *ᵥ (fun _ => (1 : ℝ))
      let T := ∑ x : V, u x
      let B_KK := principalSub B K
      let u_K : {x : V // x ∈ K} → ℝ := fun i => u i.1
      let v_K : {x : V // x ∈ K} → ℝ := fun i => v i.1
      let borderedOp : Matrix ({x : V // x ∈ K} ⊕ Unit) ({x : V // x ∈ K} ⊕ Unit) ℝ :=
        Matrix.fromBlocks D_blk (Matrix.of fun i _ => -a i) (Matrix.of fun _ j => -b j)
          (Matrix.of fun _ _ => d_F)
      let borderedInv : Matrix ({x : V // x ∈ K} ⊕ Unit) ({x : V // x ∈ K} ⊕ Unit) ℝ :=
        Matrix.fromBlocks B_KK (Matrix.of fun i _ => u_K i) (Matrix.of fun _ j => v_K j)
          (Matrix.of fun _ _ => 1 + T)
      borderedOp * borderedInv = 1 ∧
      borderedInv * borderedOp = 1 ∧
      B_KK *ᵥ a = d_F • u_K ∧
      B_KKᵀ *ᵥ b = d_F • v_K ∧
      dotProduct v_K a = d_F * (1 + T) - 1 ∧
      dotProduct b u_K = d_F * (1 + T) - 1 ∧
      (d_F ≠ 0 →
        IsUnit (principalSub N F).det ∧
        schurCompElim N F = D_blk - d_F⁻¹ • Matrix.vecMulVec a b ∧
        B_KK = (schurCompElim N F)⁻¹) ∧
      (d_F = 0 →
        B_KK *ᵥ a = 0 ∧
        B_KKᵀ *ᵥ b = 0 ∧
        dotProduct v_K a = -1 ∧
        dotProduct b u_K = -1 ∧
        (∀ h : {x : V // x ∈ K} → ℝ, B_KK *ᵥ h = 0 → h = (-(dotProduct v_K h)) • a) ∧
        (∀ h : {x : V // x ∈ K} → ℝ, B_KKᵀ *ᵥ h = 0 → h = (-(dotProduct h u_K)) • b))) := by
  intro M N K M_FF C L R D_blk a b d_F
  have hMFF_eq : M_FF = chLoadMat (D.induce F) q := chLoadMat_principalSub D q F
  obtain ⟨hmod, _, _, hMFF_unit'⟩ := ch_loadMat_det_mod_q_eq_one (D.induce F) hq
  have hMFF_unit : IsUnit M_FF.det := hMFF_eq.symm ▸ hMFF_unit'
  have hN_eq : M - Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) = N := by
    ext i j; simp [N, M, chSignedMat, allOnes_apply, Matrix.vecMulVec_apply]
  have hdF_eq : (1 - dotProduct (fun _ : {x : V // x ∈ F} => (1 : ℝ)) (C *ᵥ fun _ => (1 : ℝ))) = d_F := by
    simp [d_F, dotProduct]
  obtain ⟨hdet_NF, hbor⟩ := SchurMonotonicity.bordered_schur_inv M (fun _ => 1) (fun _ => 1) F hMFF_unit
  rw [hN_eq, hdF_eq] at hdet_NF hbor
  refine ⟨hmod, hMFF_unit, hdet_NF, ?_⟩
  intro hN_unit
  simpa only [dotProduct, one_mul] using hbor hN_unit

/-- **Astra #119 Theorem 1 Corollary (One-Vertex Extension of `I(qr+1, r)` Cannot Be a Minimal Failure):**
For ALL `q ≥ 2` and `r ≥ 1`, if a `QFree(q)` digraph `D` contains an induced copy of the extremal
circulant `I(q * r + 1, r)` on `|V| - 1` vertices, then `D` CANNOT be a minimal positive-support
weighted `CH(q)` failure! -/
theorem interval_oneVertex_ext_not_minimal [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hQ : GaloisResidual.QFree D q)
    {F : Finset V} (hFc : Fᶜ.card = 1)
    (e : {x : V // x ∈ F} ≃ Fin (q * r + 1))
    (hiso : D.induce F = (cyclicIntervalDigraph (q * r + 1) r).comap e) :
    ¬ IsMinimalPosSupport (chSignedMat D q) := by
  intro hmin
  let m : ℕ := q * r + 1
  have hm_pos : 0 < m := Nat.succ_pos (q * r)
  have hr_lt_m : r < m := by dsimp only [m]; nlinarith
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  obtain ⟨hN_unit, _, _, hu_pos, hv_pos, _, _, _, _, _⟩ := ch_minimal_failure_properties hq hmin
  -- Every vertex of `cyclicIntervalDigraph m r` has exact out-degree `r` and in-degree `r`
  have hI_outDeg : ∀ i : Fin m, (outNbhd (cyclicIntervalDigraph m r) i).card = r := by
    intro i
    have heq : outNbhd (cyclicIntervalDigraph m r) i =
        (Finset.range r).image fun t => cycShift i (t + 1) := by
      ext j
      simp only [mem_outNbhd, cyclicIntervalDigraph, CyclicIntervalRel, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨cycDist m i j - 1, by omega, ?_⟩
        have hadd : cycDist m i j - 1 + 1 = cycDist m i j := by omega
        rw [hadd, cycShift_cycDist]
      · rintro ⟨t, ht, rfl⟩
        rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : t + 1 < m)]
        omega
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro t₁ ht₁ t₂ ht₂ hsh
    have h1 := Finset.mem_range.1 ht₁
    have h2 := Finset.mem_range.1 ht₂
    have heq' := (cycShift_cycShift_eq_iff i (by omega : t₁ + 1 < m) (by omega : t₂ + 1 < m)).1 hsh
    omega
  have hI_inDeg : ∀ i : Fin m, (inNbhd (cyclicIntervalDigraph m r) i).card = r := by
    intro i
    have heq : inNbhd (cyclicIntervalDigraph m r) i =
        (Finset.range r).image fun t => cycShiftBack i (t + 1) := by
      ext j
      simp only [mem_inNbhd, cyclicIntervalDigraph, CyclicIntervalRel, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨cycDist m j i - 1, by omega, ?_⟩
        have hadd : cycDist m j i - 1 + 1 = cycDist m j i := by omega
        rw [hadd]
        have hsh : cycShift j (cycDist m j i) = i := cycShift_cycDist j i
        exact (congrArg (fun z => cycShiftBack z (cycDist m j i)) hsh.symm).trans
          (cycShiftBack_cycShift j (cycDist m j i))
      · rintro ⟨t, ht, rfl⟩
        have hsh : cycShift (cycShiftBack i (t + 1)) (t + 1) = i := cycShift_cycShiftBack i (t + 1)
        have hmod := (cycShift_eq_iff (cycShiftBack i (t + 1)) i (t + 1)).1 hsh
        rw [Nat.mod_eq_of_lt (by omega : t + 1 < m)] at hmod
        omega
    rw [heq, Finset.card_image_of_injOn, Finset.card_range]
    intro t₁ ht₁ t₂ ht₂ hsh
    have h1 := Finset.mem_range.1 ht₁
    have h2 := Finset.mem_range.1 ht₂
    have hd1 : cycDist m (cycShiftBack i (t₁ + 1)) i = t₁ + 1 := by
      rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt (by omega : t₁ + 1 < m)]
    have hd2 : cycDist m (cycShiftBack i (t₂ + 1)) i = t₂ + 1 := by
      rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt (by omega : t₂ + 1 < m)]
    have hdist_eq : cycDist m (cycShiftBack i (t₁ + 1)) i = cycDist m (cycShiftBack i (t₂ + 1)) i :=
      congrArg (fun z => cycDist m z i) hsh
    omega
  -- Transport `r`-regularity to `D.induce F` via `e`
  have hF_outDeg : ∀ x : {y : V // y ∈ F}, (outNbhd (D.induce F) x).card = r := fun x => by
    have hbij : (outNbhd (D.induce F) x).card = (outNbhd (cyclicIntervalDigraph m r) (e x)).card := by
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        rw [mem_outNbhd] at hy ⊢
        rw [hiso] at hy
        exact hy
      · intro _ _ _ _ h; exact e.injective h
      · intro j hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        rw [mem_outNbhd, hiso]
        show (cyclicIntervalDigraph (q * r + 1) r).adj (e x) (e (e.symm j))
        rw [e.apply_symm_apply]
        exact mem_outNbhd.1 hj
    rw [hbij, hI_outDeg]
  have hF_inDeg : ∀ x : {y : V // y ∈ F}, (inNbhd (D.induce F) x).card = r := fun x => by
    have hbij : (inNbhd (D.induce F) x).card = (inNbhd (cyclicIntervalDigraph m r) (e x)).card := by
      refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
      · intro y hy
        rw [mem_inNbhd] at hy ⊢
        rw [hiso] at hy
        exact hy
      · intro _ _ _ _ h; exact e.injective h
      · intro j hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        rw [mem_inNbhd, hiso]
        show (cyclicIntervalDigraph (q * r + 1) r).adj (e (e.symm j)) (e x)
        rw [e.apply_symm_apply]
        exact mem_inNbhd.1 hj
    rw [hbij, hI_inDeg]
  -- Apply `ch_bordered_schur_inv` on `F`!
  obtain ⟨_, hMFF_unit, _, hbor⟩ := ch_bordered_schur_inv D hq F
  obtain ⟨_, _, _, _, _, _, _, hsing⟩ := hbor hN_unit
  let M_FF := principalSub (chLoadMat D q) F
  let C := M_FF⁻¹
  have hMFF_eq : M_FF = chLoadMat (D.induce F) q := chLoadMat_principalSub D q F
  -- `M_FF *ᵥ 1 = m • 1` and `M_FFᵀ *ᵥ 1 = m • 1` ⇒ `C *ᵥ 1 = m⁻¹ • 1` and `Cᵀ *ᵥ 1 = m⁻¹ • 1`!
  have hC1 : C *ᵥ (fun _ => (1 : ℝ)) = fun _ => (m : ℝ)⁻¹ := by
    have hM1 : M_FF *ᵥ (fun _ => (m : ℝ)⁻¹) = fun _ => (1 : ℝ) := by
      ext x
      rw [hMFF_eq, chLoadMat_mulVec]
      simp only [mass, Finset.sum_const, hF_outDeg x, nsmul_eq_mul]
      have hm_eq : (1 : ℝ) + (q : ℝ) * ((r : ℝ)) = (m : ℝ) := by
        dsimp only [m]; push_cast; ring
      field_simp [hm_posR.ne']
      linarith
    have h1 := congrArg (C *ᵥ ·) hM1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_FF hMFF_unit, Matrix.one_mulVec] at h1
    exact h1.symm
  have hCT1 : Cᵀ *ᵥ (fun _ => (1 : ℝ)) = fun _ => (m : ℝ)⁻¹ := by
    have hMT1 : M_FFᵀ *ᵥ (fun _ => (m : ℝ)⁻¹) = fun _ => (1 : ℝ) := by
      ext x
      rw [hMFF_eq, chLoadMat_transpose_mulVec]
      simp only [mass, Finset.sum_const, hF_inDeg x, nsmul_eq_mul]
      have hm_eq : (1 : ℝ) + (q : ℝ) * ((r : ℝ)) = (m : ℝ) := by
        dsimp only [m]; push_cast; ring
      field_simp [hm_posR.ne']
      linarith
    have hC_T_inv : Cᵀ * M_FFᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv M_FF hMFF_unit, Matrix.transpose_one]
    have h1 := congrArg (Cᵀ *ᵥ ·) hMT1
    rw [Matrix.mulVec_mulVec, hC_T_inv, Matrix.one_mulVec] at h1
    exact h1.symm
  have hF_card : Fintype.card {x : V // x ∈ F} = m := by
    simpa [Fintype.card_fin] using Fintype.card_congr e
  have hdF_zero : (1 : ℝ) - ∑ i : {x : V // x ∈ F}, (C *ᵥ (fun _ => (1 : ℝ))) i = 0 := by
    rw [hC1, Finset.sum_const, Finset.card_univ, hF_card, nsmul_eq_mul, mul_inv_cancel₀ hm_posR.ne', sub_self]
  obtain ⟨_, _, hva_eq, hbu_eq, _, _⟩ := hsing hdF_zero
  -- Extract the unique outside vertex `k₀` with `Fᶜ = {k₀}`
  obtain ⟨k₀, hk₀_eq⟩ := Finset.card_eq_one.1 hFc
  have hk₀_mem : k₀ ∈ Fᶜ := hk₀_eq ▸ Finset.mem_singleton_self k₀
  have hK_univ : (Finset.univ : Finset {x : V // x ∈ Fᶜ}) = {⟨k₀, hk₀_mem⟩} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.1 (hk₀_eq ▸ x.2))
  let a : {x : V // x ∈ Fᶜ} → ℝ :=
    (fun _ => (1 : ℝ)) - blockSub (chLoadMat D q) Fᶜ F *ᵥ (C *ᵥ (fun _ => (1 : ℝ)))
  let b : {x : V // x ∈ Fᶜ} → ℝ :=
    (fun _ => (1 : ℝ)) - (blockSub (chLoadMat D q) F Fᶜ)ᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))
  have ha_neg : a ⟨k₀, hk₀_mem⟩ < 0 := by
    have hdot : ((chSignedMat D q)⁻¹ᵀ *ᵥ (fun _ => (1 : ℝ))) k₀ * a ⟨k₀, hk₀_mem⟩ = -1 := by
      simpa [dotProduct, hK_univ, a, C, M_FF] using hva_eq
    have hv0 : 0 < ((chSignedMat D q)⁻¹ᵀ *ᵥ (fun _ => (1 : ℝ))) k₀ := hv_pos k₀
    nlinarith
  have hb_neg : b ⟨k₀, hk₀_mem⟩ < 0 := by
    have hdot : b ⟨k₀, hk₀_mem⟩ * ((chSignedMat D q)⁻¹ *ᵥ (fun _ => (1 : ℝ))) k₀ = -1 := by
      simpa [dotProduct, hK_univ, b, C, M_FF] using hbu_eq
    have hu0 : 0 < ((chSignedMat D q)⁻¹ *ᵥ (fun _ => (1 : ℝ))) k₀ := hu_pos k₀
    nlinarith
  -- Compute `a k₀` and `b k₀` in terms of `J = e(O_{k₀} ∩ F)` and `P = e(I_{k₀} ∩ F)`
  let J : Finset (Fin m) := Finset.univ.filter fun j => D.adj k₀ (e.symm j).1
  let P : Finset (Fin m) := Finset.univ.filter fun p => D.adj (e.symm p).1 k₀
  have ha_val : a ⟨k₀, hk₀_mem⟩ = 1 - (q : ℝ) * (J.card : ℝ) * (m : ℝ)⁻¹ := by
    dsimp only [a]
    rw [Pi.sub_apply, hC1]
    congr 1
    simp only [Matrix.mulVec, dotProduct, blockSub, Matrix.submatrix_apply, chLoadMat, adjMat,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← Finset.sum_mul]
    have hsum : ∑ x : {y : V // y ∈ F},
        ((if k₀ = x.1 then (1 : ℝ) else 0) + (q : ℝ) * (if D.adj k₀ x.1 then 1 else 0)) =
        (q : ℝ) * (J.card : ℝ) := by
      have h1 : ∀ x : {y : V // y ∈ F}, k₀ ≠ x.1 := fun x h => (Finset.mem_compl.1 hk₀_mem) (h ▸ x.2)
      calc ∑ x : {y : V // y ∈ F},
            ((if k₀ = x.1 then (1 : ℝ) else 0) + (q : ℝ) * (if D.adj k₀ x.1 then 1 else 0))
          = ∑ x : {y : V // y ∈ F}, (q : ℝ) * (if D.adj k₀ x.1 then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => by simp [h1 x]
        _ = (q : ℝ) * ∑ x : {y : V // y ∈ F}, (if D.adj k₀ x.1 then (1 : ℝ) else 0) := by
              rw [← Finset.mul_sum]
        _ = (q : ℝ) * ∑ j : Fin m, (if D.adj k₀ (e.symm j).1 then (1 : ℝ) else 0) := by
              congr 1
              exact (Equiv.sum_comp e.symm (fun x => if D.adj k₀ x.1 then (1 : ℝ) else 0)).symm
        _ = (q : ℝ) * (J.card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
  have hb_val : b ⟨k₀, hk₀_mem⟩ = 1 - (q : ℝ) * (P.card : ℝ) * (m : ℝ)⁻¹ := by
    dsimp only [b]
    rw [Pi.sub_apply, hCT1]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, blockSub, Matrix.submatrix_apply,
      chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    rw [← Finset.sum_mul]
    have hsum : ∑ x : {y : V // y ∈ F},
        ((if x.1 = k₀ then (1 : ℝ) else 0) + (q : ℝ) * (if D.adj x.1 k₀ then 1 else 0)) =
        (q : ℝ) * (P.card : ℝ) := by
      have h1 : ∀ x : {y : V // y ∈ F}, x.1 ≠ k₀ := fun x h => (Finset.mem_compl.1 hk₀_mem) (h ▸ x.2)
      calc ∑ x : {y : V // y ∈ F},
            ((if x.1 = k₀ then (1 : ℝ) else 0) + (q : ℝ) * (if D.adj x.1 k₀ then 1 else 0))
          = ∑ x : {y : V // y ∈ F}, (q : ℝ) * (if D.adj x.1 k₀ then 1 else 0) :=
              Finset.sum_congr rfl fun x _ => by simp [h1 x]
        _ = (q : ℝ) * ∑ x : {y : V // y ∈ F}, (if D.adj x.1 k₀ then (1 : ℝ) else 0) := by
              rw [← Finset.mul_sum]
        _ = (q : ℝ) * ∑ p : Fin m, (if D.adj (e.symm p).1 k₀ then (1 : ℝ) else 0) := by
              congr 1
              exact (Equiv.sum_comp e.symm (fun x => if D.adj x.1 k₀ then (1 : ℝ) else 0)).symm
        _ = (q : ℝ) * (P.card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
  have hJ_ge : r + 1 ≤ J.card := by
    rw [ha_val] at ha_neg
    have hmul : (m : ℝ) < (q : ℝ) * (J.card : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right ha_neg hm_posR
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hm_posR.ne', mul_one, zero_mul] at h1
      linarith
    have hnat : q * r + 1 < q * J.card := by exact_mod_cast hmul
    nlinarith
  have hP_ge : r + 1 ≤ P.card := by
    rw [hb_val] at hb_neg
    have hmul : (m : ℝ) < (q : ℝ) * (P.card : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hb_neg hm_posR
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hm_posR.ne', mul_one, zero_mul] at h1
      linarith
    have hnat : q * r + 1 < q * P.card := by exact_mod_cast hmul
    nlinarith
  -- Cyclic sumset contradiction: `Disjoint (P.image (cycShift · 1)) (cycSumset J ((q - 2) * r + 1))`!
  let L : ℕ := (q - 2) * r + 1
  let P' : Finset (Fin m) := P.image fun p => cycShift p 1
  have hP'_card : P'.card = P.card := by
    refine Finset.card_image_of_injective P fun p₁ p₂ h => ?_
    have := congrArg (fun z => cycShiftBack z 1) h
    simpa [cycShiftBack_cycShift] using this
  have hlift_I : ∀ {s : ℕ} {i j : Fin m},
      ReachIn (cyclicIntervalDigraph m r) s i j → ReachIn D s (e.symm i).1 (e.symm j).1 := by
    intro s
    induction s with
    | zero => intro i j h; subst h; rfl
    | succ s ih =>
      rintro i j ⟨k, hik, hkj⟩
      have hadj : D.adj (e.symm i).1 (e.symm k).1 := by
        have h' : (D.induce F).adj (e.symm i) (e.symm k) := by
          rw [hiso]
          show (cyclicIntervalDigraph (q * r + 1) r).adj (e (e.symm i)) (e (e.symm k))
          rw [e.apply_symm_apply, e.apply_symm_apply]; exact hik
        exact h'
      exact ⟨(e.symm k).1, hadj, ih hkj⟩
  have hLm : L < m := by
    have h1 : (q - 2) * r + 2 * r = q * r := by
      have : (q - 2 + 2) * r = q * r := by congr 1; omega
      linarith
    dsimp only [L, m]; omega
  have hdisj : Disjoint P' (cycSumset J L) := by
    rw [Finset.disjoint_left]
    intro x hxP' hxSum
    rcases Finset.mem_image.1 hxP' with ⟨p, hpP, rfl⟩
    rcases (mem_cycSumset_iff_cycDist hLm).1 hxSum with ⟨j, hjJ, h1x, hLx⟩
    have hkj : D.adj k₀ (e.symm j).1 := (Finset.mem_filter.1 hjJ).2
    have hpk : D.adj (e.symm p).1 k₀ := (Finset.mem_filter.1 hpP).2
    by_cases hjp : j = p
    · subst hjp
      exact hQ 2 (by omega) hq ⟨k₀, ⟨(e.symm j).1, hkj, ⟨k₀, hpk, rfl⟩⟩⟩
    · have hd_pos : 1 ≤ cycDist m j p := cycDist_pos_of_ne hjp
      have hd_lt : cycDist m j p < m := cycDist_lt j p
      have hsh : cycShift j (cycDist m j p + 1) = cycShift p 1 := by
        rw [← cycShift_add, cycShift_cycDist]
      have hd_ne : cycDist m j p + 1 ≠ m := fun heq => by
        have hx_eq : cycShift p 1 = j := by
          rw [← hsh, heq]
          exact (cycShift_eq_iff j j m).2 (by rw [Nat.mod_self, cycDist_self])
        rw [hx_eq, cycDist_self] at h1x; omega
      have hd_x : cycDist m j (cycShift p 1) = cycDist m j p + 1 := by
        have hmod := (cycShift_eq_iff j (cycShift p 1) (cycDist m j p + 1)).1 hsh
        rw [Nat.mod_eq_of_lt (by omega : cycDist m j p + 1 < m)] at hmod
        exact hmod.symm
      have hd_le : cycDist m j p ≤ (q - 2) * r := by dsimp only [L] at hLx; omega
      obtain ⟨s, hs1, hsq, _, hwalk⟩ := cycDist_path_steps (m := m) (d := r) (k := q - 2) hr hd_pos hd_le
      have h1_path : ReachIn D (s + 1) k₀ (e.symm p).1 := ⟨(e.symm j).1, hkj, hlift_I hwalk⟩
      have h2_path : ReachIn D 1 (e.symm p).1 k₀ := ⟨k₀, hpk, rfl⟩
      have hcyc : ReachIn D ((s + 1) + 1) k₀ k₀ := reachIn_trans h1_path h2_path
      exact hQ ((s + 1) + 1) (by omega) (by omega) ⟨k₀, hcyc⟩
  have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
  have hP'ne : P'.Nonempty := Finset.card_pos.1 (by omega)
  have hsum_le := (cyclic_interval_sumset_rigidity (by omega : 1 ≤ L) hJne hP'ne hdisj).1
  rw [hP'_card] at hsum_le
  have hq_mul : (q - 2) * r + 2 * r = q * r := by
    have : (q - 2 + 2) * r = q * r := by congr 1; omega
    linarith
  dsimp only [L, m] at hsum_le
  omega

/-- **Astra #119 Theorem 2 (Exact Rank-One Regular Splitting Range for `CH(q)`):**
For ANY finite digraph `D` on `|V| ≥ 2` vertices with `q ≥ 2` and inverse-positive signed matrix
`N = chSignedMat D q` (`IsInvNonneg N`), let `B = N⁻¹`, `u = B *ᵥ 1`, `v = Bᵀ *ᵥ 1`, `T = ∑ u`,
`c = min_{i,j} B i j / (u i * v j)`, and `t* = c / (1 - T * c)`. Then:
1. `0 < u i`, `0 < v i`, `0 < T`, `0 ≤ c`, `T * c < 1`, and `0 ≤ t* < 1` strictly;
2. For EVERY `t ≥ 0`, `N = (N + t • J) - (t • J)` is a regular splitting (`IsRegularSplitting`)
   IF AND ONLY IF `t ≤ t*`;
3. Whenever `0 ≤ t ≤ t*`, `(N + t • J)⁻¹ = B - (t / (1 + t * T)) • (u ⊗ v)` and
   `perronRoot ((N + t • J)⁻¹ * (t • J)) = (t * T) / (1 + t * T) < 1`. -/
theorem ch_rankOne_regular_splitting_iff [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (D : Digraph V) {q : ℕ} (_hq : 2 ≤ q)
    (hN : IsInvNonneg (chSignedMat D q)) :
    let N := chSignedMat D q
    let B := N⁻¹
    let u := B *ᵥ (fun _ => (1 : ℝ))
    let v := Bᵀ *ᵥ (fun _ => (1 : ℝ))
    let T := ∑ i : V, u i
    let hVne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    let c : ℝ :=
      (Finset.univ : Finset (V × V)).inf'
        (@Finset.univ_nonempty (V × V) _ (inferInstance : Nonempty (V × V)))
        (fun p => B p.1 p.2 / (u p.1 * v p.2))
    let tStar : ℝ := c / (1 - T * c)
    (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ 0 < T ∧ 0 ≤ c ∧ T * c < 1 ∧ 0 ≤ tStar ∧ tStar < 1 ∧
    (∀ t : ℝ, 0 ≤ t →
      (IsRegularSplitting N (N + t • allOnes) (t • allOnes) ↔ t ≤ tStar)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ tStar →
      (N + t • allOnes)⁻¹ = B - (t / (1 + t * T)) • Matrix.vecMulVec u v ∧
      perronRoot ((N + t • allOnes)⁻¹ * (t • allOnes)) = (t * T) / (1 + t * T) ∧
      perronRoot ((N + t • allOnes)⁻¹ * (t • allOnes)) < 1) := by
  intro N B u v T hVne c tStar
  obtain ⟨hu_pos, hv_pos, hT_pos, hc_nn, hTc_lt1, htStar_nn, hiff, hformula⟩ :=
    SchurMonotonicity.rankOne_regular_splitting_iff hn hN
  have hM_eq : N + (allOnes : Matrix V V ℝ) = chLoadMat D q := by
    dsimp only [N, chSignedMat]; rw [sub_add_cancel]
  have hM_nn : IsNonneg (N + (allOnes : Matrix V V ℝ)) := hM_eq ▸ chLoadMat_nonneg D q
  have hM_diag : ∀ i : V, (0 : ℝ) < (N + (allOnes : Matrix V V ℝ)) i i := fun i => by
    rw [hM_eq, chLoadMat_diag D q i]; exact zero_lt_one
  have hM_inv_sum : (1 : ℝ) ≤ ∑ i : V, ((N + (allOnes : Matrix V V ℝ)) i i)⁻¹ := by
    have heq : ∑ i : V, ((N + (allOnes : Matrix V V ℝ)) i i)⁻¹ = (Fintype.card V : ℝ) := by
      rw [hM_eq]; simp [chLoadMat_diag D q]
    rw [heq]
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have htStar_lt1 : tStar < 1 :=
    SchurMonotonicity.rankOne_regular_splitting_tStar_lt_one hn hN hM_nn hM_diag hM_inv_sum
  exact ⟨hu_pos, hv_pos, hT_pos, hc_nn, hTc_lt1, htStar_nn, htStar_lt1, hiff, hformula⟩

end Block3BorderedSchurAndRegularSplitting

/-! ## Block 4: Mixed Sink-Core Elimination, Shen High-Girth Exports, & Quantitative Excess Descent (Astra #119 Theorems 7, 9, 10) -/

section Block4MixedSinkCoreAndExcessDescent

variable {V : Type*}

/-! ### 4.1 All-`q` Exact Shen High-Girth & Quadratic Threshold Exports -/

/-- **All-`q` Exact Shen High-Girth `CH(q)` Export:**
Direct export from `DATG.Core.LayeredGirth.high_girth_qFree_exact_bound`: every nonempty finite
`QFree(q)` digraph with minimum out-degree `≥ r ≥ 1` and `2 * r - 2 ≤ q` satisfies
`q * r + 1 ≤ |V|`. -/
theorem ch_allQ_shen_high_girth_exact [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {r q : ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ (outNbhd D v).card)
    (hq : 2 * r - 2 ≤ q) (hQ : GaloisResidual.QFree D q) :
    q * r + 1 ≤ Fintype.card V := by
  have hdeg' : ∀ v : V, r ≤ LayeredGirth.outDeg D v := fun v => by
    simpa [LayeredGirth.outDeg, outNbhd] using hdeg v
  have h := LayeredGirth.high_girth_qFree_exact_bound D hr hdeg' hq hQ
  linarith

/-- **Small-Order Shen Stopping Criterion:**
Every nonempty finite `QFree(q)` digraph (`q ≥ 1`) of order `|V| ≤ q * ⌊(q + 2) / 2⌋` satisfies
ordinary `CH(q)`: `∃ x : V, 1 + q * |O_x| ≤ |V|`. -/
theorem ch_allQ_shen_small_order_stopping [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {q : ℕ} (hq : 1 ≤ q)
    (hn : Fintype.card V ≤ q * ((q + 2) / 2))
    (hQ : GaloisResidual.QFree D q) :
    ∃ x : V, 1 + q * (outNbhd D x).card ≤ Fintype.card V := by
  by_contra h
  push Not at h
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  let r : ℕ := (Fintype.card V + q - 1) / q
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) (by omega)
  have hqr_ge : Fintype.card V ≤ q * r := by
    have hdm := Nat.div_add_mod (Fintype.card V + q - 1) q
    have hmod_lt : (Fintype.card V + q - 1) % q < q := Nat.mod_lt _ (by omega)
    dsimp only [r]
    omega
  have hdeg : ∀ v : V, r ≤ (outNbhd D v).card := by
    intro v
    have hv : Fintype.card V ≤ q * (outNbhd D v).card := by have := h v; omega
    have hlt : Fintype.card V + q - 1 < q * ((outNbhd D v).card + 1) := by
      have : q * ((outNbhd D v).card + 1) = q * (outNbhd D v).card + q := by ring
      omega
    have hmul_le : q * r ≤ Fintype.card V + q - 1 := Nat.mul_div_le _ _
    have : q * r < q * ((outNbhd D v).card + 1) := lt_of_le_of_lt hmul_le hlt
    have hlt' : r < (outNbhd D v).card + 1 := Nat.lt_of_mul_lt_mul_left this
    omega
  have hr_le : r ≤ (q + 2) / 2 := by
    have hlt : Fintype.card V + q - 1 < q * ((q + 2) / 2 + 1) := by
      have : q * ((q + 2) / 2 + 1) = q * ((q + 2) / 2) + q := by ring
      omega
    have hmul_le : q * r ≤ Fintype.card V + q - 1 := Nat.mul_div_le _ _
    have : q * r < q * ((q + 2) / 2 + 1) := lt_of_le_of_lt hmul_le hlt
    have hlt' : r < (q + 2) / 2 + 1 := Nat.lt_of_mul_lt_mul_left this
    omega
  have h2r : 2 * r - 2 ≤ q := by omega
  have hshen := ch_allQ_shen_high_girth_exact D hr1 hdeg h2r hQ
  omega

/-- **All-`q` Exact Shen Quadratic Small-Degree Threshold Export:**
Direct export from `DATG.Core.LayeredGirth.high_girth_quadratic_threshold`: every nonempty finite
digraph with minimum out-degree `≥ r ≥ 1` and `2 * r ^ 2 - 3 * r + 1 ≤ |V|` contains a directed
cycle of length `m ≥ 1` with `r * (m - 1) < |V|`. -/
theorem ch_allQ_shen_quadratic_exact [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) {r : ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ (outNbhd D v).card)
    (hn : 2 * r ^ 2 - 3 * r + 1 ≤ Fintype.card V) :
    ∃ m : ℕ, 1 ≤ m ∧ r * (m - 1) < Fintype.card V ∧ HasCycleOfLen D m := by
  have hdeg' : ∀ v : V, r ≤ LayeredGirth.outDeg D v := fun v => by
    simpa [LayeredGirth.outDeg, outNbhd] using hdeg v
  exact LayeredGirth.high_girth_quadratic_threshold D hr hdeg' hn

/-! ### 4.2 All-`d` Mixed Core Dual Certificate & Unconditional Sink-Core Mixed Elimination (Astra #119 Theorem 7) -/

private lemma card_cyclicInterval_inDeg {m d : ℕ} (hd : d < m) (j : Fin m) :
    (Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i j).card = d := by
  have heq : (Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i j) =
      (Finset.range d).image fun t => cycShiftBack j (t + 1) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, CyclicIntervalRel, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨cycDist m i j - 1, by omega, ?_⟩
      have hadd : cycDist m i j - 1 + 1 = cycDist m i j := by omega
      rw [hadd]
      have hsh : cycShift i (cycDist m i j) = j := cycShift_cycDist i j
      exact (congrArg (fun z => cycShiftBack z (cycDist m i j)) hsh.symm).trans
        (cycShiftBack_cycShift i (cycDist m i j))
    · rintro ⟨t, ht, rfl⟩
      rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt (by omega : t + 1 < m)]
      omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ hsh
  have h1 := Finset.mem_range.1 ht₁
  have h2 := Finset.mem_range.1 ht₂
  have hd1 : cycDist m (cycShiftBack j (t₁ + 1)) j = t₁ + 1 := by
    rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt (by omega : t₁ + 1 < m)]
  have hd2 : cycDist m (cycShiftBack j (t₂ + 1)) j = t₂ + 1 := by
    rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt (by omega : t₂ + 1 < m)]
  have hdist_eq : cycDist m (cycShiftBack j (t₁ + 1)) j = cycDist m (cycShiftBack j (t₂ + 1)) j :=
    congrArg (fun z => cycDist m z j) hsh
  omega

private lemma card_cyclicInterval_outDeg {m d : ℕ} (hd : d < m) (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => CyclicIntervalRel m d i j).card = d := by
  have heq : (Finset.univ.filter fun j : Fin m => CyclicIntervalRel m d i j) =
      (Finset.range d).image fun t => cycShift i (t + 1) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, CyclicIntervalRel, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨cycDist m i j - 1, by omega, ?_⟩
      have hadd : cycDist m i j - 1 + 1 = cycDist m i j := by omega
      rw [hadd, cycShift_cycDist]
    · rintro ⟨t, ht, rfl⟩
      rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : t + 1 < m)]
      omega
  rw [heq, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ hsh
  have h1 := Finset.mem_range.1 ht₁
  have h2 := Finset.mem_range.1 ht₂
  have heq' := (cycShift_cycShift_eq_iff i (by omega : t₁ + 1 < m) (by omega : t₂ + 1 < m)).1 hsh
  omega

private lemma mass_partition_cores_local [Fintype V] [DecidableEq V] {m : ℕ}
    (μ : V → ℝ) (K : Fin m → Finset V) (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (N : Finset V) :
    mass μ N =
      (∑ i : Fin m, mass μ (N ∩ K i)) +
        mass μ (N ∩ (Finset.univ \ Finset.univ.biUnion K)) := by
  let B := Finset.univ.biUnion K
  have h1 : mass μ N = mass μ (N ∩ B) + mass μ (N ∩ (Finset.univ \ B)) := by
    have hpart : (N ∩ B) ∪ (N ∩ (Finset.univ \ B)) = N := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]; tauto
    have hdisj : Disjoint (N ∩ B) (N ∩ (Finset.univ \ B)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2).2 (Finset.mem_inter.1 hx1).2
    unfold mass
    rw [← Finset.sum_union hdisj, hpart]
  have h2 : N ∩ B = Finset.univ.biUnion fun i => N ∩ K i := by ext x; simp [B]
  rw [h1, h2]
  unfold mass
  rw [Finset.sum_biUnion fun i _ j _ hij =>
    (hK_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right]

/-- **Astra #119 Theorem 7 (All-`d` Mixed Core Dual Certificate — Eq. (7)):**
For ANY `d ≥ 1`, `m = 3 * d + 1`, disjoint cores `K : Fin m → Finset V` with no illegal
cross-core arcs, nonnegative weights `w` with `mass w univ = m`, and internal dual probabilities
`lam i` on `K i` obeying the internal column cap `lam i u + 3 * ∑_{v ∈ K i, v → u} lam i v ≤ 1`,
setting `U = univ \ ⋃ K` and `h x = ∑ i, ∑ v ∈ I_x ∩ K i, lam i v`:
1. `∑ i, ∑ v ∈ K i, lam i v * (w v + 3 * w(O_v)) ≤ m * (m - w(U)) + 3 * ∑ x ∈ U, w x * h x`;
2. `∃ i, ∃ v ∈ K i, w v + 3 * w(O_v) ≤ m - (1 / m) * ∑ x ∈ U, w x * (m - 3 * h x)`;
3. If `∀ x ∈ U, h x ≤ d + 1 / 3`, then `∃ i, ∃ v ∈ K i, w v + 3 * w(O_v) ≤ m` — ignoring ALL
   arcs inside `U` (arbitrary cyclic or illegal light-to-light arcs!). -/
theorem ch3_mixed_core_dual_cert [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 1 ≤ d) (D : Digraph V)
    (K : Fin (3 * d + 1) → Finset V)
    (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (hK_arcs : ∀ i j : Fin (3 * d + 1), i ≠ j →
      ∀ u ∈ K i, ∀ v ∈ K j, D.adj u v → CyclicIntervalRel (3 * d + 1) d i j)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw_tot : mass w Finset.univ = ((3 * d + 1 : ℕ) : ℝ))
    (lam : Fin (3 * d + 1) → V → ℝ)
    (hlam_nn : ∀ i v, 0 ≤ lam i v)
    (hlam_prob : ∀ i, ∑ v ∈ K i, lam i v = 1)
    (hlam_cap : ∀ i, ∀ u ∈ K i,
      lam i u + 3 * ∑ v ∈ K i, (if D.adj v u then lam i v else 0) ≤ 1) :
    let m : ℕ := 3 * d + 1
    let U : Finset V := Finset.univ \ Finset.univ.biUnion K
    let h : V → ℝ := fun x => ∑ i : Fin m, ∑ v ∈ inNbhd D x ∩ K i, lam i v
    (∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v)) ≤
        (m : ℝ) * ((m : ℝ) - mass w U) + 3 * ∑ x ∈ U, w x * h x) ∧
    (∃ i : Fin m, ∃ v ∈ K i,
        w v + 3 * mass w (outNbhd D v) ≤
          (m : ℝ) - (1 / (m : ℝ)) * ∑ x ∈ U, w x * ((m : ℝ) - 3 * h x)) ∧
    ((∀ x ∈ U, h x ≤ (d : ℝ) + 1 / 3) →
        ∃ i : Fin m, ∃ v ∈ K i, w v + 3 * mass w (outNbhd D v) ≤ (m : ℝ)) := by
  intro m U h
  have hd_lt_m : d < m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos (3 * d)
  have hm_cast : (m : ℝ) = 3 * (d : ℝ) + 1 := by dsimp only [m]; push_cast; ring
  have hsum_cores : ∑ i : Fin m, mass w (K i) = (m : ℝ) - mass w U := by
    have hdisj_BU : Disjoint (Finset.univ.biUnion K) U := disjoint_sdiff_self_right
    have hunion_BU : Finset.univ.biUnion K ∪ U = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have htot : mass w (Finset.univ.biUnion K) + mass w U = (m : ℝ) := by
      have : mass w (Finset.univ.biUnion K) + mass w U = mass w Finset.univ := by
        unfold mass; rw [← Finset.sum_union hdisj_BU, hunion_BU]
      linarith
    have hbi : mass w (Finset.univ.biUnion K) = ∑ i : Fin m, mass w (K i) := by
      unfold mass
      exact Finset.sum_biUnion fun i _ j _ hij => hK_disj hij
    linarith
  -- Step 1: Decompose `mass w (outNbhd D v)` for each `v ∈ K i`
  have hrow_ub : ∀ i : Fin m, ∀ v ∈ K i,
      mass w (outNbhd D v) ≤
        mass w (outNbhd D v ∩ K i) +
          (∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j)) +
          mass w (outNbhd D v ∩ U) := by
    intro i v hv
    rw [mass_partition_cores_local w K hK_disj (outNbhd D v)]
    have hsum_j : ∑ j : Fin m, mass w (outNbhd D v ∩ K j) ≤
        mass w (outNbhd D v ∩ K i) +
          ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      gcongr
      calc ∑ j ∈ Finset.univ.erase i, mass w (outNbhd D v ∩ K j)
          = ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j),
              mass w (outNbhd D v ∩ K j) := by
            refine (Finset.sum_subset ?_ ?_).symm
            · intro j hj
              have hrel := (Finset.mem_filter.1 hj).2
              refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ j⟩
              intro heq; subst heq; have := hrel.1; rw [cycDist_self] at this; omega
            · intro j hj hnot
              have hji : j ≠ i := (Finset.mem_erase.1 hj).1
              have hnotrel : ¬ CyclicIntervalRel m d i j := by
                intro hrel; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j, hrel⟩)
              have hemp : outNbhd D v ∩ K j = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro y hy
                exact hnotrel (hK_arcs i j hji.symm v hv y (Finset.mem_inter.1 hy).2
                  (mem_outNbhd.1 (Finset.mem_inter.1 hy).1))
              simp [hemp, mass]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j) :=
            Finset.sum_le_sum fun j _ => mass_mono hw Finset.inter_subset_right
    linarith
  -- Step 2: Sum each of the three pieces over `i : Fin m` and `v ∈ K i`
  have hpiece1 : ∀ i : Fin m,
      ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v ∩ K i)) ≤ mass w (K i) := by
    intro i
    have hrewrite : ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v ∩ K i)) =
        ∑ u ∈ K i, w u * (lam i u + 3 * ∑ v ∈ K i, if D.adj v u then lam i v else 0) := by
      have hA : ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v ∩ K i)) =
          (∑ v ∈ K i, lam i v * w v) +
            3 * ∑ v ∈ K i, lam i v * mass w (outNbhd D v ∩ K i) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      have hB : ∑ v ∈ K i, lam i v * mass w (outNbhd D v ∩ K i) =
          ∑ u ∈ K i, w u * ∑ v ∈ K i, (if D.adj v u then lam i v else 0) := by
        have h1 : ∀ v ∈ K i, mass w (outNbhd D v ∩ K i) =
            ∑ u ∈ K i, if D.adj v u then w u else 0 := fun v _ => by
          unfold mass
          rw [← Finset.sum_filter]
          congr 1; ext u; simp [mem_outNbhd, and_comm]
        calc ∑ v ∈ K i, lam i v * mass w (outNbhd D v ∩ K i)
            = ∑ v ∈ K i, ∑ u ∈ K i, lam i v * (if D.adj v u then w u else 0) := by
                refine Finset.sum_congr rfl fun v hv => by rw [h1 v hv, Finset.mul_sum]
          _ = ∑ u ∈ K i, ∑ v ∈ K i, lam i v * (if D.adj v u then w u else 0) := Finset.sum_comm
          _ = ∑ u ∈ K i, w u * ∑ v ∈ K i, (if D.adj v u then lam i v else 0) := by
                refine Finset.sum_congr rfl fun u _ => by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hA, hB]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hrewrite]
    calc ∑ u ∈ K i, w u * (lam i u + 3 * ∑ v ∈ K i, if D.adj v u then lam i v else 0)
        ≤ ∑ u ∈ K i, w u * 1 :=
            Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hlam_cap i u hu) (hw u)
      _ = mass w (K i) := by simp [mass]
  have hpiece2 :
      ∑ i : Fin m, ∑ v ∈ K i,
          lam i v * (3 * ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j)) =
        3 * (d : ℝ) * ((m : ℝ) - mass w U) := by
    have h1 : ∀ i : Fin m,
        ∑ v ∈ K i, lam i v * (3 * ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j)) =
          3 * ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j) := fun i => by
      rw [← Finset.sum_mul, hlam_prob i, one_mul]
    simp_rw [h1, ← Finset.mul_sum]
    have hswap :
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j) =
          (d : ℝ) * ∑ j : Fin m, mass w (K j) := by
      have hite : ∀ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j) =
            ∑ j : Fin m, if CyclicIntervalRel m d i j then mass w (K j) else 0 := fun i => by
        rw [Finset.sum_filter]
      simp_rw [hite]
      rw [Finset.sum_comm]
      calc ∑ j : Fin m, ∑ i : Fin m, (if CyclicIntervalRel m d i j then mass w (K j) else 0)
          = ∑ j : Fin m, ((Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i j).card : ℝ) *
              mass w (K j) := by
              refine Finset.sum_congr rfl fun j _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j : Fin m, (d : ℝ) * mass w (K j) := by
              refine Finset.sum_congr rfl fun j _ => by rw [card_cyclicInterval_inDeg hd_lt_m j]
        _ = (d : ℝ) * ∑ j : Fin m, mass w (K j) := by rw [← Finset.mul_sum]
    rw [hswap, hsum_cores]; ring
  have hpiece3 :
      ∑ i : Fin m, ∑ v ∈ K i, lam i v * (3 * mass w (outNbhd D v ∩ U)) =
        3 * ∑ x ∈ U, w x * h x := by
    have hinner : ∀ i : Fin m,
        ∑ v ∈ K i, lam i v * mass w (outNbhd D v ∩ U) =
          ∑ x ∈ U, w x * ∑ v ∈ inNbhd D x ∩ K i, lam i v := fun i => by
      have h1 : ∀ v ∈ K i, mass w (outNbhd D v ∩ U) = ∑ x ∈ U, if D.adj v x then w x else 0 :=
        fun v _ => by
          unfold mass; rw [← Finset.sum_filter]; congr 1; ext x; simp [mem_outNbhd, and_comm]
      calc ∑ v ∈ K i, lam i v * mass w (outNbhd D v ∩ U)
          = ∑ v ∈ K i, ∑ x ∈ U, lam i v * (if D.adj v x then w x else 0) :=
              Finset.sum_congr rfl fun v hv => by rw [h1 v hv, Finset.mul_sum]
        _ = ∑ x ∈ U, ∑ v ∈ K i, lam i v * (if D.adj v x then w x else 0) := Finset.sum_comm
        _ = ∑ x ∈ U, w x * ∑ v ∈ K i, (if D.adj v x then lam i v else 0) :=
              Finset.sum_congr rfl fun x _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ = ∑ x ∈ U, w x * ∑ v ∈ inNbhd D x ∩ K i, lam i v :=
              Finset.sum_congr rfl fun x _ => by
                congr 1; rw [← Finset.sum_filter]; congr 1; ext v; simp [mem_inNbhd, and_comm]
    calc ∑ i : Fin m, ∑ v ∈ K i, lam i v * (3 * mass w (outNbhd D v ∩ U))
        = 3 * ∑ i : Fin m, ∑ v ∈ K i, lam i v * mass w (outNbhd D v ∩ U) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = 3 * ∑ i : Fin m, ∑ x ∈ U, w x * ∑ v ∈ inNbhd D x ∩ K i, lam i v := by
            congr 1; exact Finset.sum_congr rfl fun i _ => hinner i
      _ = 3 * ∑ x ∈ U, ∑ i : Fin m, w x * ∑ v ∈ inNbhd D x ∩ K i, lam i v := by
            congr 1; exact Finset.sum_comm
      _ = 3 * ∑ x ∈ U, w x * h x := by
            congr 1; refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
  -- Combine all three pieces
  have hmain : ∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v)) ≤
      (m : ℝ) * ((m : ℝ) - mass w U) + 3 * ∑ x ∈ U, w x * h x := by
    have hsplit : ∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v)) ≤
        (∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v ∩ K i))) +
        (∑ i : Fin m, ∑ v ∈ K i,
          lam i v * (3 * ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), mass w (K j))) +
        (∑ i : Fin m, ∑ v ∈ K i, lam i v * (3 * mass w (outNbhd D v ∩ U))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v hv => ?_
      have hle := hrow_ub i v hv
      have hnn := hlam_nn i v
      nlinarith
    have hsum1 : ∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v ∩ K i)) ≤
        (m : ℝ) - mass w U := by
      calc ∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v ∩ K i))
          ≤ ∑ i : Fin m, mass w (K i) := Finset.sum_le_sum fun i _ => hpiece1 i
        _ = (m : ℝ) - mass w U := hsum_cores
    rw [hpiece2, hpiece3] at hsplit
    have hfact : (m : ℝ) * ((m : ℝ) - mass w U) =
        ((m : ℝ) - mass w U) + 3 * (d : ℝ) * ((m : ℝ) - mass w U) := by
      rw [hm_cast]; ring
    linarith
  -- Deduce existence of a core vertex attaining the averaged bound
  let bound : ℝ := (m : ℝ) - (1 / (m : ℝ)) * ∑ x ∈ U, w x * ((m : ℝ) - 3 * h x)
  have hbound_mul : (m : ℝ) * bound = (m : ℝ) * ((m : ℝ) - mass w U) + 3 * ∑ x ∈ U, w x * h x := by
    dsimp only [bound]
    have hsum_U : ∑ x ∈ U, w x * ((m : ℝ) - 3 * h x) =
        (m : ℝ) * mass w U - 3 * ∑ x ∈ U, w x * h x := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · unfold mass; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum_U]
    field_simp [hm_pos.ne']
    ring
  have hex : ∃ i : Fin m, ∃ v ∈ K i, w v + 3 * mass w (outNbhd D v) ≤ bound := by
    by_contra hno
    push Not at hno
    have hstrict_i : ∀ i : Fin m, bound < ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v)) := by
      intro i
      have hpos_ex : ∃ v ∈ K i, 0 < lam i v := by
        by_contra hzero
        push Not at hzero
        have h0 : ∑ v ∈ K i, lam i v = 0 :=
          Finset.sum_eq_zero fun v hv => le_antisymm (hzero v hv) (hlam_nn i v)
        linarith [hlam_prob i]
      obtain ⟨v₀, hv₀, hlam₀⟩ := hpos_ex
      have hlt : ∑ v ∈ K i, lam i v * bound <
          ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v)) :=
        Finset.sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (le_of_lt (hno i v hv)) (hlam_nn i v))
          ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hno i v₀ hv₀) hlam₀⟩
      rw [← Finset.sum_mul, hlam_prob i, one_mul] at hlt
      exact hlt
    have hsum_gt : (m : ℝ) * bound <
        ∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v)) := by
      have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
        (fun i _ => hstrict_i i)
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
    linarith
  refine ⟨hmain, hex, ?_⟩
  intro hh_le
  obtain ⟨i, v, hv, hle⟩ := hex
  refine ⟨i, v, hv, ?_⟩
  have hnonneg : 0 ≤ ∑ x ∈ U, w x * ((m : ℝ) - 3 * h x) :=
    Finset.sum_nonneg fun x hx => mul_nonneg (hw x) (by linarith [hh_le x hx, hm_cast])
  have hsub : 0 ≤ (1 / (m : ℝ)) * ∑ x ∈ U, w x * ((m : ℝ) - 3 * h x) := by positivity
  dsimp only [bound] at hle
  linarith

/-- **Astra #119 Theorem 7 — Unconditional Sink-Core Mixed Elimination (NO Discrepancy Guard):**
Under the core hypotheses of `MeasuredStability` at `q = 3` (all `d ≥ 1`, `m = 3 * d + 1`,
`η = cleanupEta 3 d = 1 / (192 * m)`) — with **NO local discrepancy hypothesis (`hdisc`)** and
completely **unrestricted arcs inside `U = V \ ⋃ K`** — if every core `K i` contains an internal
sink `s i ∈ K i`, then:
1. Every cross-core arc obeys `CyclicIntervalRel m d`;
2. Some core sink `s i` satisfies the exact quantitative load bound
   `w (s i) + 3 * w(O_{s i}) ≤ m - w(U) / m`;
3. In particular, whenever `0 < w(U)`, some sink strictly beats `m` (`w (s i) + 3 * w(O_{s i}) < m`),
   eliminating EVERY nonempty mixed uncovered set of positive mass! -/
theorem ch3_sink_cores_exclude_mixed_uncovered [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 1 ≤ d) (D : Digraph V) (hQ : GaloisResidual.QFree D 3)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (hw_tot : mass w Finset.univ = ((3 * d + 1 : ℕ) : ℝ))
    (K : Fin (3 * d + 1) → Finset V)
    (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (hw_load : ∀ x : V, w x + 3 * mass w (outNbhd D x) ≥ ((3 * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hp_load : ∀ x : V, p x + 3 * mass p (inNbhd D x) ≥ ((3 * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hw_core : ∀ i, 1 - cleanupEta 3 d ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + cleanupEta 3 d)
    (hp_core : ∀ i, 1 - cleanupEta 3 d ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + cleanupEta 3 d)
    (hw_unc : mass w (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta 3 d)
    (hp_unc : mass p (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta 3 d)
    (hw_link_out : ∀ i j, CyclicIntervalRel (3 * d + 1) d i j →
      ∀ u ∈ K i, mass w (K j \ outNbhd D u) ≤ cleanupEta 3 d)
    (hw_link_in : ∀ i j, CyclicIntervalRel (3 * d + 1) d i j →
      ∀ v ∈ K j, mass w (K i \ inNbhd D v) ≤ cleanupEta 3 d)
    (hp_link_out : ∀ i j, CyclicIntervalRel (3 * d + 1) d i j →
      ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ cleanupEta 3 d)
    (_hp_link_in : ∀ i j, CyclicIntervalRel (3 * d + 1) d i j →
      ∀ v ∈ K j, mass p (K i \ inNbhd D v) ≤ cleanupEta 3 d)
    (s : Fin (3 * d + 1) → V)
    (hs_mem : ∀ i, s i ∈ K i)
    (hs_sink : ∀ i, ∀ v ∈ K i, ¬ D.adj (s i) v) :
    let m : ℕ := 3 * d + 1
    let U : Finset V := Finset.univ \ Finset.univ.biUnion K
    (∀ i j : Fin m, i ≠ j → ∀ u ∈ K i, ∀ v ∈ K j, D.adj u v → CyclicIntervalRel m d i j) ∧
    (∃ i : Fin m, w (s i) + 3 * mass w (outNbhd D (s i)) ≤ (m : ℝ) - mass w U / (m : ℝ)) ∧
    (0 < mass w U → ∃ i : Fin m, w (s i) + 3 * mass w (outNbhd D (s i)) < (m : ℝ)) := by
  intro m U
  let η : ℝ := cleanupEta 3 d
  have hm_cast : (m : ℝ) = 3 * (d : ℝ) + 1 := by dsimp only [m]; push_cast; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos (3 * d)
  have hη_eq : η = 1 / (192 * (m : ℝ)) := by
    dsimp only [η, cleanupEta, m]; ring
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hmη : (m : ℝ) * η = 1 / 192 := by
    rw [hη_eq]; field_simp [hm_pos.ne']
  have hη_le : η ≤ 1 / 768 := by
    rw [hη_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hd_lt_m : d < m := by dsimp only [m]; omega
  have h3η : 3 * η < 1 := by linarith
  have hOriented : IsOriented D := isOriented_of_qFree (by omega) hQ
  -- Step 1: No illegal inter-core arcs (`i ≠ j, u ∈ K i, v ∈ K j, u → v` ⇒ `CyclicIntervalRel m d i j`)
  have hno_mid : ∀ i j : Fin m, d + 1 ≤ cycDist m j i → cycDist m j i ≤ 2 * d →
      ∀ u ∈ K i, ∀ v ∈ K j, ¬ D.adj u v := by
    intro i j ht1 ht2 u hu v hv huv
    let k := cycShift j d
    have hjk : CyclicIntervalRel m d j k :=
      ⟨by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m]; exact hd,
       by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m]⟩
    have hki : CyclicIntervalRel m d k i := by
      have hsh : cycShift k (cycDist m j i - d) = i := by
        dsimp only [k]; rw [cycShift_add]
        have hsum : d + (cycDist m j i - d) = cycDist m j i := by omega
        rw [hsum, cycShift_cycDist]
      have hmod := (cycShift_eq_iff k i (cycDist m j i - d)).1 hsh
      rw [Nat.mod_eq_of_lt (by omega : cycDist m j i - d < m)] at hmod
      refine ⟨by omega, by omega⟩
    have hkk : 2 * η < mass w (K k) := by linarith [(hw_core k).1, h3η]
    obtain ⟨z, _, hvz, hzu⟩ := link_compose_two hw hkk (hw_link_out j k hjk v hv) (hw_link_in k i hki u hu)
    exact hQ 3 (by omega) le_rfl ⟨u, ⟨v, huv, ⟨z, hvz, ⟨u, hzu, rfl⟩⟩⟩⟩
  have hK_arcs : ∀ i j : Fin m, i ≠ j → ∀ u ∈ K i, ∀ v ∈ K j, D.adj u v →
      CyclicIntervalRel m d i j := by
    intro i j hij u hu v hv huv
    by_contra hnot
    have hd_ij_pos : 1 ≤ cycDist m i j := cycDist_pos_of_ne hij
    have hd_ij_gt : d < cycDist m i j := by
      by_contra hle; exact hnot ⟨hd_ij_pos, by omega⟩
    have hsym : cycDist m i j + cycDist m j i = 3 * d + 1 := cycDist_symm_add hij
    have ht1 : 1 ≤ cycDist m j i := cycDist_pos_of_ne hij.symm
    have ht2 : cycDist m j i ≤ 2 * d := by omega
    by_cases hgt : d + 1 ≤ cycDist m j i
    · exact hno_mid i j hgt ht2 u hu v hv huv
    · have hji : CyclicIntervalRel m d j i := ⟨ht1, by omega⟩
      -- `v ∉ inNbhd D u` by digon exclusion, so `w v ≤ mass w (K j \ inNbhd D u) ≤ η`
      have hvu_not : ¬ D.adj v u := hOriented u v huv
      have hv_sdiff : v ∈ K j \ inNbhd D u := Finset.mem_sdiff.2 ⟨hv, fun h => hvu_not (mem_inNbhd.1 h)⟩
      have hwv : w v ≤ η := le_trans (mass_le_of_mem hw hv_sdiff) (hw_link_in j i hji u hu)
      -- Bound `mass w (outNbhd D v)` over all cores `l ≠ j` and `U`
      have hout_v : mass w (outNbhd D v) ≤
          mass w (outNbhd D v ∩ K j) + (d : ℝ) * (1 + η) + (d : ℝ) * η + η := by
        rw [mass_partition_cores_local w K hK_disj (outNbhd D v)]
        have hU_le : mass w (outNbhd D v ∩ U) ≤ η :=
          le_trans (mass_mono hw Finset.inter_subset_right) hw_unc
        have hother : ∑ l ∈ Finset.univ.erase j, mass w (outNbhd D v ∩ K l) ≤
            (d : ℝ) * (1 + η) + (d : ℝ) * η := by
          let Sfwd := Finset.univ.filter fun l : Fin m => CyclicIntervalRel m d j l
          let Sbwd := Finset.univ.filter fun l : Fin m => CyclicIntervalRel m d l j
          have hdisj_fb : Disjoint Sfwd Sbwd := by
            rw [Finset.disjoint_left]
            intro l hl1 hl2
            have h1 := (Finset.mem_filter.1 hl1).2
            have h2 := (Finset.mem_filter.1 hl2).2
            have hlj : j ≠ l := fun h => by subst h; have := h1.1; rw [cycDist_self] at this; omega
            have hs : cycDist m j l + cycDist m l j = 3 * d + 1 := cycDist_symm_add hlj
            have h1_le : cycDist m j l ≤ d := h1.2
            have h2_le : cycDist m l j ≤ d := h2.2
            omega
          have hsub_u : Sfwd ∪ Sbwd ⊆ Finset.univ.erase j := by
            intro l hl
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ l⟩
            intro heq; subst heq
            rcases Finset.mem_union.1 hl with h1 | h2
            · have := (Finset.mem_filter.1 h1).2.1; rw [cycDist_self] at this; omega
            · have := (Finset.mem_filter.1 h2).2.1; rw [cycDist_self] at this; omega
          have hzero_rest : ∀ l ∈ Finset.univ.erase j, l ∉ Sfwd ∪ Sbwd →
              mass w (outNbhd D v ∩ K l) = 0 := by
            intro l hl hnotl
            have hlj : l ≠ j := (Finset.mem_erase.1 hl).1
            have hnfwd : ¬ CyclicIntervalRel m d j l := fun h =>
              hnotl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ l, h⟩))
            have hnbwd : ¬ CyclicIntervalRel m d l j := fun h =>
              hnotl (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ l, h⟩))
            have hs : cycDist m l j + cycDist m j l = 3 * d + 1 := cycDist_symm_add hlj
            have h1 : 1 ≤ cycDist m j l := cycDist_pos_of_ne hlj.symm
            have h2 : 1 ≤ cycDist m l j := cycDist_pos_of_ne hlj
            have hmid1 : d + 1 ≤ cycDist m l j := by
              by_contra hle; exact hnbwd ⟨h2, by omega⟩
            have hmid2 : cycDist m l j ≤ 2 * d := by
              have : d < cycDist m j l := by by_contra hle; exact hnfwd ⟨h1, by omega⟩
              omega
            have hemp : outNbhd D v ∩ K l = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro z hz
              exact hno_mid j l hmid1 hmid2 v hv z (Finset.mem_inter.1 hz).2
                (mem_outNbhd.1 (Finset.mem_inter.1 hz).1)
            simp [hemp, mass]
          rw [← Finset.sum_subset hsub_u hzero_rest, Finset.sum_union hdisj_fb]
          have hfwd_sum : ∑ l ∈ Sfwd, mass w (outNbhd D v ∩ K l) ≤ (d : ℝ) * (1 + η) := by
            calc ∑ l ∈ Sfwd, mass w (outNbhd D v ∩ K l)
                ≤ ∑ l ∈ Sfwd, (1 + η) := Finset.sum_le_sum fun l _ =>
                    le_trans (mass_mono hw Finset.inter_subset_right) (hw_core l).2
              _ = (Sfwd.card : ℝ) * (1 + η) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = (d : ℝ) * (1 + η) := by rw [card_cyclicInterval_outDeg hd_lt_m j]
          have hbwd_sum : ∑ l ∈ Sbwd, mass w (outNbhd D v ∩ K l) ≤ (d : ℝ) * η := by
            calc ∑ l ∈ Sbwd, mass w (outNbhd D v ∩ K l)
                ≤ ∑ l ∈ Sbwd, η := Finset.sum_le_sum fun l hl => by
                    have hlj := (Finset.mem_filter.1 hl).2
                    have hsub : outNbhd D v ∩ K l ⊆ K l \ inNbhd D v := by
                      intro z hz
                      refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hz).2, fun hzv =>
                        hOriented v z (mem_outNbhd.1 (Finset.mem_inter.1 hz).1) (mem_inNbhd.1 hzv)⟩
                    exact le_trans (mass_mono hw hsub) (hw_link_in l j hlj v hv)
              _ = (Sbwd.card : ℝ) * η := by simp [nsmul_eq_mul]
              _ = (d : ℝ) * η := by rw [card_cyclicInterval_inDeg hd_lt_m j]
          linarith
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        linarith
      -- Therefore `η < mass w (outNbhd D v ∩ K j)`, closing a triangle `u → v → z → u`!
      have hself_gt : η < mass w (outNbhd D v ∩ K j) := by
        have hload := hw_load v
        have h6d : (6 * (d : ℝ) + 7) * η < 1 - 1 / 32 := by
          have : 6 * (d : ℝ) + 7 ≤ 2 * (m : ℝ) + 5 := by linarith
          have : (6 * (d : ℝ) + 7) * η ≤ (2 * (m : ℝ) + 5) * η := by nlinarith
          nlinarith
        nlinarith
      obtain ⟨z, hz, hzu⟩ := in_hit_of_missing_le hw Finset.inter_subset_right
        (hw_link_in j i hji u hu) hself_gt
      exact hQ 3 (by omega) le_rfl
        ⟨u, ⟨v, huv, ⟨z, mem_outNbhd.1 (Finset.mem_inter.1 hz).1, ⟨u, hzu, rfl⟩⟩⟩⟩
  -- Step 2: Sink weight lower bound `w (s i) ≥ 1 - 1/32 - 3 * (d + 1) * η`
  have hs_weight : ∀ i : Fin m, 1 - 1 / 32 - 3 * ((d : ℝ) + 1) * η ≤ w (s i) := by
    intro i
    have hout_s : mass w (outNbhd D (s i)) ≤ (d : ℝ) * (1 + η) + η := by
      rw [mass_partition_cores_local w K hK_disj (outNbhd D (s i))]
      have hU_le : mass w (outNbhd D (s i) ∩ U) ≤ η :=
        le_trans (mass_mono hw Finset.inter_subset_right) hw_unc
      have hsum_j : ∑ j : Fin m, mass w (outNbhd D (s i) ∩ K j) ≤ (d : ℝ) * (1 + η) := by
        let Sfwd := Finset.univ.filter fun j : Fin m => CyclicIntervalRel m d i j
        have hzero : ∀ j ∈ (Finset.univ : Finset (Fin m)), j ∉ Sfwd →
            mass w (outNbhd D (s i) ∩ K j) = 0 := by
          intro j _ hnot
          have hemp : outNbhd D (s i) ∩ K j = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            by_cases hji : j = i
            · subst hji
              exact hs_sink j y (Finset.mem_inter.1 hy).2 (mem_outNbhd.1 (Finset.mem_inter.1 hy).1)
            · exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ j,
                hK_arcs i j (Ne.symm hji) (s i) (hs_mem i) y (Finset.mem_inter.1 hy).2
                  (mem_outNbhd.1 (Finset.mem_inter.1 hy).1)⟩)
          simp [hemp, mass]
        rw [← Finset.sum_subset (Finset.subset_univ Sfwd) hzero]
        calc ∑ j ∈ Sfwd, mass w (outNbhd D (s i) ∩ K j)
            ≤ ∑ j ∈ Sfwd, (1 + η) := Finset.sum_le_sum fun j _ =>
                le_trans (mass_mono hw Finset.inter_subset_right) (hw_core j).2
          _ = (Sfwd.card : ℝ) * (1 + η) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (d : ℝ) * (1 + η) := by rw [card_cyclicInterval_outDeg hd_lt_m i]
      linarith
    have hload := hw_load (s i)
    nlinarith
  -- Step 3: Visible-class stats for every light vertex `x ∈ U`
  have hvis_stats_local : ∀ {μ : V → ℝ}, (∀ x, 0 ≤ μ x) →
      (∀ i, mass μ (K i) ≤ 1 + η) → (mass μ U ≤ η) →
      ∀ {N : Finset V} {x : V}, μ x + 3 * mass μ N ≥ (m : ℝ) - 1 / 32 → μ x ≤ η →
      let S := Finset.univ.filter fun i : Fin m => η < mass μ (N ∩ K i)
      (d + 1 ≤ S.card) ∧
      (S.card = d + 1 → ∀ a ∈ S, 5 / 16 + η ≤ mass μ (N ∩ K a)) := by
    intro μ hμ hμ_core hμ_unc N x hload hlight S
    have hN_mass : (d : ℝ) + (31 / 32 - η) / 3 ≤ mass μ N := by linarith
    have hlow : mass μ N - ((m : ℝ) + 1) * η ≤ ∑ i ∈ S, mass μ (N ∩ K i) := by
      rw [mass_partition_cores_local μ K hK_disj N]
      have hU_le : mass μ (N ∩ U) ≤ η := le_trans (mass_mono hμ Finset.inter_subset_right) hμ_unc
      have hsplit : ∑ i : Fin m, mass μ (N ∩ K i) =
          (∑ i ∈ S, mass μ (N ∩ K i)) + ∑ i ∈ Finset.univ \ S, mass μ (N ∩ K i) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      have hrest : ∑ i ∈ Finset.univ \ S, mass μ (N ∩ K i) ≤ (m : ℝ) * η := by
        calc ∑ i ∈ Finset.univ \ S, mass μ (N ∩ K i)
            ≤ ∑ _i ∈ Finset.univ \ S, η := Finset.sum_le_sum fun i hi => by
                have hnot : ¬ (η < mass μ (N ∩ K i)) := fun h =>
                  (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
                linarith
          _ = ((Finset.univ \ S).card : ℝ) * η := by simp [nsmul_eq_mul]
          _ ≤ (m : ℝ) * η := by
                have hcle : ((Finset.univ \ S).card : ℝ) ≤ (m : ℝ) := by
                  exact_mod_cast (Finset.card_le_univ (Finset.univ \ S)).trans_eq (by simp)
                nlinarith
      linarith
    have hsum_ge : (d : ℝ) + 5 / 16 ≤ ∑ i ∈ S, mass μ (N ∩ K i) := by
      have hmarg : (3 * ((m : ℝ) + 1) + 1) * η ≤ 1 / 32 := by nlinarith
      linarith
    have hcard_ge : d + 1 ≤ S.card := by
      by_contra hlt
      have hle_d : S.card ≤ d := by omega
      have hup : ∑ i ∈ S, mass μ (N ∩ K i) ≤ (d : ℝ) * (1 + η) := by
        calc ∑ i ∈ S, mass μ (N ∩ K i)
            ≤ ∑ _i ∈ S, (1 + η) := Finset.sum_le_sum fun i _ =>
                le_trans (mass_mono hμ Finset.inter_subset_right) (hμ_core i)
          _ = (S.card : ℝ) * (1 + η) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (1 + η) := by
                have : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle_d
                nlinarith
      have hdη : (d : ℝ) * η < 5 / 16 := by nlinarith
      linarith
    refine ⟨hcard_ge, fun hcard_eq a ha => ?_⟩
    have hdef_nn : ∀ i ∈ S, 0 ≤ (1 + η) - mass μ (N ∩ K i) := fun i _ =>
      sub_nonneg.2 (le_trans (mass_mono hμ Finset.inter_subset_right) (hμ_core i))
    have hsum_def : ∑ i ∈ S, ((1 + η) - mass μ (N ∩ K i)) ≤ 11 / 16 + ((d : ℝ) + 1) * η := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_eq, nsmul_eq_mul]
      push_cast; linarith
    have ha_def : (1 + η) - mass μ (N ∩ K a) ≤ ∑ i ∈ S, ((1 + η) - mass μ (N ∩ K i)) :=
      Finset.single_le_sum hdef_nn ha
    have hsum_strict : (d : ℝ) + 5 / 16 + ((d : ℝ) + 1) * η ≤ ∑ i ∈ S, mass μ (N ∩ K i) := by
      have hmarg : (3 * ((m : ℝ) + 1) + 3 * ((d : ℝ) + 1) + 1) * η ≤ 1 / 32 := by nlinarith
      linarith
    have hsum_def' : ∑ i ∈ S, ((1 + η) - mass μ (N ∩ K i)) ≤ 11 / 16 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_eq, nsmul_eq_mul]
      push_cast; linarith
    linarith
  -- Step 4: Every `x ∈ U` has at most `d` core sinks pointing to it!
  have hsink_in_le : ∀ x ∈ U, (Finset.univ.filter fun i : Fin m => D.adj (s i) x).card ≤ d := by
    intro x hxU
    have hwx : w x ≤ η := le_trans (mass_le_of_mem hw hxU) hw_unc
    have hpx : p x ≤ η := le_trans (mass_le_of_mem hp hxU) hp_unc
    let J := visOut D w K η x
    let P := visIn D p K η x
    let Sx := Finset.univ.filter fun i : Fin m => D.adj (s i) x
    have hJ_stats := hvis_stats_local hw (fun i => (hw_core i).2) hw_unc (hw_load x) hwx
    have hP_stats := hvis_stats_local hp (fun i => (hp_core i).2) hp_unc (hp_load x) hpx
    -- `Disjoint (P ∪ Sx) (cycSumset J d)`
    have hdisj : Disjoint (P ∪ Sx) (cycSumset J d) := by
      rw [Finset.disjoint_left]
      intro i hi hsum
      rcases (mem_cycSumset_iff_cycDist hd_lt_m).1 hsum with ⟨j, hjJ, h1, h2⟩
      have hji : CyclicIntervalRel m d j i := ⟨h1, h2⟩
      have hj_mass : η < mass w (outNbhd D x ∩ K j) := (Finset.mem_filter.1 hjJ).2
      rcases Finset.mem_union.1 hi with hiP | hiS
      · have hi_mass : η < mass p (inNbhd D x ∩ K i) := (Finset.mem_filter.1 hiP).2
        obtain ⟨u, hu⟩ := nonempty_of_mass_pos (lt_trans hη_pos hj_mass)
        obtain ⟨v, hv, huv⟩ := out_hit_of_missing_le hp Finset.inter_subset_right
          (hp_link_out j i hji u (Finset.mem_inter.1 hu).2) hi_mass
        exact hQ 3 (by omega) le_rfl
          ⟨x, ⟨u, mem_outNbhd.1 (Finset.mem_inter.1 hu).1,
            ⟨v, huv, ⟨x, mem_inNbhd.1 (Finset.mem_inter.1 hv).1, rfl⟩⟩⟩⟩
      · have hsix : D.adj (s i) x := (Finset.mem_filter.1 hiS).2
        obtain ⟨u, hu, hus⟩ := in_hit_of_missing_le hw Finset.inter_subset_right
          (hw_link_in j i hji (s i) (hs_mem i)) hj_mass
        exact hQ 3 (by omega) le_rfl
          ⟨x, ⟨u, mem_outNbhd.1 (Finset.mem_inter.1 hu).1, ⟨s i, hus, ⟨x, hsix, rfl⟩⟩⟩⟩
    have hJ_ge : d + 1 ≤ J.card := hJ_stats.1
    have hP_ge : d + 1 ≤ P.card := hP_stats.1
    have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
    have hPne : P.Nonempty := Finset.card_pos.1 (by omega)
    have hPSne : (P ∪ Sx).Nonempty := hPne.mono Finset.subset_union_left
    have hrig := cyclic_interval_sumset_rigidity hd hJne hPSne hdisj
    have hP_le_PS : P.card ≤ (P ∪ Sx).card := Finset.card_le_card Finset.subset_union_left
    have hJ_card : J.card = d + 1 := by omega
    have hP_card : P.card = d + 1 := by omega
    have hPS_card : (P ∪ Sx).card = d + 1 := by omega
    have hSx_sub_P : Sx ⊆ P := by
      have hP_eq : P = P ∪ Sx := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      intro i hi; rw [hP_eq]; exact Finset.mem_union_right P hi
    -- `J ∩ P` is nonempty (both for `d ≥ 2` via `cyclic_interval_sumset_rigidity` and `d = 1` via `cyclic_sumset_len_one_four`)
    have hdisj_P : Disjoint P (cycSumset J d) := hdisj.mono_left Finset.subset_union_left
    have hJP_ne : (J ∩ P).Nonempty := by
      by_cases hd2 : 2 ≤ d
      · have hrigP := cyclic_interval_sumset_rigidity hd hJne hPne hdisj_P
        obtain ⟨a, ⟨hJa, hPa⟩, _⟩ := hrigP.2 hd2 (by omega)
        refine ⟨a, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
        · rw [hJa, mem_cycInterval_iff a a (by omega), cycDist_self]; omega
        · rw [hPa, hP_card, Nat.add_sub_cancel, mem_cycInterval_back_iff a a hd_lt_m, cycDist_self]
          exact Nat.zero_le d
      · have hd1 : d = 1 := by omega
        subst hd1
        rcases cyclic_sumset_len_one_four hJ_card hP_card hdisj_P with ⟨a, ⟨hJa, hPa⟩, _⟩ | ⟨a, hJa, hPJ⟩
        · refine ⟨a, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
          · rw [hJa, mem_cycInterval_iff a a (by omega), cycDist_self]; omega
          · rw [hPa, mem_cycInterval_back_iff a a (by omega), cycDist_self]; omega
        · refine ⟨a, Finset.mem_inter.2 ⟨?_, ?_⟩⟩
          · rw [hJa]; exact Finset.mem_insert_self _ _
          · rw [hPJ, hJa]; exact Finset.mem_insert_self _ _
    obtain ⟨a, haJP⟩ := hJP_ne
    have haJ : a ∈ J := (Finset.mem_inter.1 haJP).1
    have haP : a ∈ P := (Finset.mem_inter.1 haJP).2
    -- In core `K a`, `mass w (outNbhd D x ∩ K a) ≥ 5/16 + η` forces `s a ∈ outNbhd D x`, hence `a ∉ Sx`!
    have hmass_a : 5 / 16 + η ≤ mass w (outNbhd D x ∩ K a) := hJ_stats.2 hJ_card a haJ
    have hsa_out : s a ∈ outNbhd D x := by
      by_contra hnot
      have hsub : outNbhd D x ∩ K a ⊆ K a \ {s a} := by
        intro z hz
        refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hz).2, ?_⟩
        rw [Finset.mem_singleton]
        rintro rfl
        exact hnot (Finset.mem_inter.1 hz).1
      have hmass_sdiff : mass w (K a \ {s a}) = mass w (K a) - w (s a) := by
        have hdisj_sa : Disjoint (K a \ {s a}) {s a} := disjoint_sdiff_self_left
        have hunion_sa : (K a \ {s a}) ∪ {s a} = K a :=
          Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.2 (hs_mem a))
        have hsum : mass w (K a \ {s a}) + mass w {s a} = mass w (K a) := by
          unfold mass; rw [← Finset.sum_union hdisj_sa, hunion_sa]
        have hsing : mass w {s a} = w (s a) := by simp [mass]
        linarith
      have hle := le_trans (mass_mono hw hsub) (le_of_eq hmass_sdiff)
      have hws := hs_weight a
      have hcore_a := (hw_core a).2
      have hsmall : (3 * (d : ℝ) + 4) * η < 1 / 16 := by nlinarith
      linarith
    have ha_not_Sx : a ∉ Sx := fun haSx =>
      hOriented x (s a) (mem_outNbhd.1 hsa_out) (Finset.mem_filter.1 haSx).2
    have hSx_ssub : Sx ⊂ P := Finset.ssubset_iff_subset_ne.2 ⟨hSx_sub_P, fun heq => ha_not_Sx (heq ▸ haP)⟩
    have hlt : Sx.card < P.card := Finset.card_lt_card hSx_ssub
    change Sx.card ≤ d
    omega
  -- Step 5: Apply `ch3_mixed_core_dual_cert` with point-mass duals `lam i v = if v = s i then 1 else 0`!
  let lam : Fin m → V → ℝ := fun i v => if v = s i then 1 else 0
  have hlam_nn : ∀ i v, 0 ≤ lam i v := fun i v => by dsimp only [lam]; split_ifs <;> norm_num
  have hlam_prob : ∀ i, ∑ v ∈ K i, lam i v = 1 := fun i => by
    dsimp only [lam]; simp [hs_mem i]
  have hlam_cap : ∀ i, ∀ u ∈ K i,
      lam i u + 3 * ∑ v ∈ K i, (if D.adj v u then lam i v else 0) ≤ 1 := by
    intro i u hu
    have hzero : ∑ v ∈ K i, (if D.adj v u then lam i v else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      dsimp only [lam]
      split_ifs with h1 h2
      · subst h2; exact (hs_sink i u hu h1).elim
      · rfl
      · rfl
    rw [hzero, mul_zero, add_zero]
    dsimp only [lam]; split_ifs <;> norm_num
  obtain ⟨hsum_cert, _, _⟩ :=
    ch3_mixed_core_dual_cert hd D K hK_disj hK_arcs w hw hw_tot lam hlam_nn hlam_prob hlam_cap
  have hsum_sinks : ∑ i : Fin m, (w (s i) + 3 * mass w (outNbhd D (s i))) ≤
      (m : ℝ) * ((m : ℝ) - mass w U / (m : ℝ)) := by
    have hlhs : ∑ i : Fin m, ∑ v ∈ K i, lam i v * (w v + 3 * mass w (outNbhd D v)) =
        ∑ i : Fin m, (w (s i) + 3 * mass w (outNbhd D (s i))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [lam]
      rw [Finset.sum_eq_single (s i)]
      · simp
      · intro v _ hne; simp [hne]
      · intro h; exact (h (hs_mem i)).elim
    have hh_le : ∀ x ∈ U, ∑ i : Fin m, ∑ v ∈ inNbhd D x ∩ K i, lam i v ≤ (d : ℝ) := by
      intro x hxU
      have heq : ∑ i : Fin m, ∑ v ∈ inNbhd D x ∩ K i, lam i v =
          ((Finset.univ.filter fun i : Fin m => D.adj (s i) x).card : ℝ) := by
        have hterm : ∀ i : Fin m, ∑ v ∈ inNbhd D x ∩ K i, lam i v =
            if D.adj (s i) x then (1 : ℝ) else 0 := fun i => by
          dsimp only [lam]
          by_cases hsix : D.adj (s i) x
          · have hmem : s i ∈ inNbhd D x ∩ K i := Finset.mem_inter.2 ⟨mem_inNbhd.2 hsix, hs_mem i⟩
            simp only [hsix, ↓reduceIte]
            rw [Finset.sum_eq_single (s i)]
            · simp
            · intro v _ hne; simp [hne]
            · intro h; exact (h hmem).elim
          · simp only [hsix, ↓reduceIte]
            refine Finset.sum_eq_zero fun v hv => ?_
            have hne : v ≠ s i := fun heq => hsix (heq ▸ mem_inNbhd.1 (Finset.mem_inter.1 hv).1)
            simp [hne]
        simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [heq]
      exact_mod_cast hsink_in_le x hxU
    have hrhs_le : (m : ℝ) * ((m : ℝ) - mass w U) +
        3 * ∑ x ∈ U, w x * (∑ i : Fin m, ∑ v ∈ inNbhd D x ∩ K i, lam i v) ≤
        (m : ℝ) * ((m : ℝ) - mass w U / (m : ℝ)) := by
      have hU_sum : ∑ x ∈ U, w x * (∑ i : Fin m, ∑ v ∈ inNbhd D x ∩ K i, lam i v) ≤
          (d : ℝ) * mass w U := by
        calc ∑ x ∈ U, w x * (∑ i : Fin m, ∑ v ∈ inNbhd D x ∩ K i, lam i v)
            ≤ ∑ x ∈ U, w x * (d : ℝ) :=
                Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hh_le x hx) (hw x)
          _ = (d : ℝ) * mass w U := by
                unfold mass; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      have hm_div : (m : ℝ) * ((m : ℝ) - mass w U / (m : ℝ)) = (m : ℝ) * (m : ℝ) - mass w U := by
        field_simp [hm_pos.ne']
      rw [hm_div]
      nlinarith [hm_cast]
    linarith
  have hex_sink : ∃ i : Fin m, w (s i) + 3 * mass w (outNbhd D (s i)) ≤ (m : ℝ) - mass w U / (m : ℝ) := by
    by_contra hno
    push Not at hno
    have hgt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun i _ => hno i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgt
    linarith
  refine ⟨hK_arcs, hex_sink, fun hU_pos => ?_⟩
  obtain ⟨i, hi⟩ := hex_sink
  exact ⟨i, lt_of_le_of_lt hi (sub_lt_self _ (div_pos hU_pos hm_pos))⟩

/-! ### 4.3 Finite-Template Cut-Norm Neighborhood & Quantitative Excess Descent (Astra #119 Theorems 9–10) -/

/-- Labelled directed cut norm `‖A - H‖_□` (delegated to `DATG.Core.RegularityStability.dirCutNorm`). -/
noncomputable abbrev dirCutNorm [Fintype V] (A H : Matrix V V ℝ) : ℝ :=
  RegularityStability.dirCutNorm A H

lemma dirCutNorm_nonneg [Fintype V] (A H : Matrix V V ℝ) : 0 ≤ dirCutNorm A H :=
  RegularityStability.dirCutNorm_nonneg A H

lemma abs_sum_sub_le_dirCutNorm [Fintype V] (hn : 1 ≤ Fintype.card V)
    (A H : Matrix V V ℝ) (S T : Finset V) :
    |∑ i ∈ S, ∑ j ∈ T, (A i j - H i j)| ≤ ((Fintype.card V : ℝ) ^ 2) * dirCutNorm A H :=
  RegularityStability.abs_sum_sub_le_dirCutNorm hn A H S T

/-- **Astra #119 Theorem 9 (Finite-Template Directed Cut-Norm Neighborhood):**
Let `F` be ANY loopless template on `ι`, `lbl : V → ι` partition `V` into fibres `fib i` of
proportions `p i = |fib i| / n`, `b i = ∑ j ∈ O_i^F, p j`, and `H` be the complete blow-up kernel
of `F`. Without ANY girth hypothesis on `D`:
1. If `∃ i, (fib i).Nonempty ∧ dirCutNorm (adjMat D) H < p i * (1 / q - b i)`, then
   `∃ x : V, 1 + q * |O_x| ≤ |V|`;
2. In particular, if `∃ i, (fib i).Nonempty ∧ p i + q * b i ≤ 1 ∧ dirCutNorm (adjMat D) H < (p i)^2 / q`,
   then `∃ x : V, 1 + q * |O_x| ≤ |V|`. -/
theorem ch_finite_template_cutNorm_closure [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 1 ≤ Fintype.card V) {q : ℕ} (hq : 1 ≤ q)
    (D : Digraph V) (F : Digraph ι) (lbl : V → ι) :
    let n : ℝ := (Fintype.card V : ℝ)
    let fib : ι → Finset V := fun i => Finset.univ.filter fun x => lbl x = i
    let p : ι → ℝ := fun i => ((fib i).card : ℝ) / n
    let b : ι → ℝ := fun i => ∑ j ∈ outNbhd F i, p j
    let H : Matrix V V ℝ := Matrix.of fun u v => if F.adj (lbl u) (lbl v) then 1 else 0
    ((∃ i : ι, (fib i).Nonempty ∧ dirCutNorm (adjMat D) H < p i * (1 / (q : ℝ) - b i)) →
        ∃ x : V, 1 + q * (outNbhd D x).card ≤ Fintype.card V) ∧
    ((∃ i : ι, (fib i).Nonempty ∧ p i + (q : ℝ) * b i ≤ 1 ∧
        dirCutNorm (adjMat D) H < (p i) ^ 2 / (q : ℝ)) →
        ∃ x : V, 1 + q * (outNbhd D x).card ≤ Fintype.card V) := by
  intro n fib p b H
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hmain : (∃ i : ι, (fib i).Nonempty ∧ dirCutNorm (adjMat D) H < p i * (1 / (q : ℝ) - b i)) →
      ∃ x : V, 1 + q * (outNbhd D x).card ≤ Fintype.card V := by
    rintro ⟨i, _, hlt⟩
    by_contra hno
    push Not at hno
    have hdeg_ge : ∀ x : V, n / (q : ℝ) ≤ ((outNbhd D x).card : ℝ) := fun x => by
      have hnat : Fintype.card V ≤ q * (outNbhd D x).card := by have := hno x; omega
      have hreal : n ≤ (q : ℝ) * ((outNbhd D x).card : ℝ) := by dsimp only [n]; exact_mod_cast hnat
      exact (div_le_iff₀ hq_pos).2 (by linarith)
    have hsumA : p i * (1 / (q : ℝ)) * n ^ 2 ≤ ∑ x ∈ fib i, ∑ y : V, adjMat D x y := by
      have hrow : ∀ x : V, ∑ y : V, adjMat D x y = ((outNbhd D x).card : ℝ) := fun x => by
        simp only [adjMat, Matrix.of_apply]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext y; simp [mem_outNbhd]
      simp_rw [hrow]
      calc p i * (1 / (q : ℝ)) * n ^ 2
          = ((fib i).card : ℝ) * (n / (q : ℝ)) := by
              dsimp only [p]; field_simp [hn_pos.ne', hq_pos.ne']
        _ = ∑ _x ∈ fib i, (n / (q : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ x ∈ fib i, ((outNbhd D x).card : ℝ) := Finset.sum_le_sum fun x _ => hdeg_ge x
    have hsumH : ∑ x ∈ fib i, ∑ y : V, H x y = p i * b i * n ^ 2 := by
      have hrowH : ∀ x ∈ fib i, ∑ y : V, H x y = b i * n := fun x hx => by
        have hlx : lbl x = i := (Finset.mem_filter.1 hx).2
        have h1 : ∑ y : V, H x y = ∑ y : V, if F.adj i (lbl y) then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun y _ => by simp [H, hlx]
        rw [h1]
        have hpart : (Finset.univ : Finset V).filter (fun y => F.adj i (lbl y)) =
            (outNbhd F i).biUnion fib := by
          ext y; simp [fib, mem_outNbhd]
        have hdisj : Set.PairwiseDisjoint (outNbhd F i : Set ι) fib := by
          intro j₁ _ j₂ _ hne
          change Disjoint (fib j₁) (fib j₂)
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact hne ((Finset.mem_filter.1 hy1).2.symm.trans (Finset.mem_filter.1 hy2).2)
        rw [← Finset.sum_filter, hpart, Finset.sum_biUnion hdisj]
        have hbi : b i * n = ∑ j ∈ outNbhd F i, ((fib j).card : ℝ) := by
          dsimp only [b, p]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => div_mul_cancel₀ _ hn_pos.ne'
        rw [hbi]
        refine Finset.sum_congr rfl fun j _ => by simp [nsmul_eq_mul]
      calc ∑ x ∈ fib i, ∑ y : V, H x y
          = ∑ _x ∈ fib i, (b i * n) := Finset.sum_congr rfl hrowH
        _ = ((fib i).card : ℝ) * (b i * n) := by simp [nsmul_eq_mul]
        _ = p i * b i * n ^ 2 := by dsimp only [p]; field_simp [hn_pos.ne']
    have hdiff : p i * (1 / (q : ℝ) - b i) * n ^ 2 ≤
        ∑ x ∈ fib i, ∑ y ∈ (Finset.univ : Finset V), (adjMat D x y - H x y) := by
      simp_rw [Finset.sum_sub_distrib]
      linarith
    have hcut := abs_sum_sub_le_dirCutNorm hn (adjMat D) H (fib i) Finset.univ
    have hle : p i * (1 / (q : ℝ) - b i) * n ^ 2 ≤ n ^ 2 * dirCutNorm (adjMat D) H :=
      le_trans hdiff (le_trans (le_abs_self _) hcut)
    have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos hn_pos
    nlinarith
  refine ⟨hmain, ?_⟩
  rintro ⟨i, hne, htight, hlt⟩
  apply hmain
  refine ⟨i, hne, ?_⟩
  have hpi_nn : 0 ≤ p i := by dsimp only [p]; positivity
  have hgap : (p i) ^ 2 / (q : ℝ) ≤ p i * (1 / (q : ℝ) - b i) := by
    have h1 : p i / (q : ℝ) ≤ 1 / (q : ℝ) - b i := by
      rw [div_le_iff₀ hq_pos]
      have h2 : (1 / (q : ℝ) - b i) * (q : ℝ) = 1 - (q : ℝ) * b i := by
        field_simp [hq_pos.ne']
      linarith
    have h2 : p i * (p i / (q : ℝ)) = (p i) ^ 2 / (q : ℝ) := by ring
    nlinarith
  exact lt_of_lt_of_le hlt hgap

/-- Minimum unweighted out-degree `δ⁺(D)` of a nonempty finite digraph. -/
noncomputable def minOutDeg [Fintype V] [Nonempty V] (D : Digraph V) : ℕ :=
  (Finset.univ : Finset V).inf' Finset.univ_nonempty (fun v => (outNbhd D v).card)

/-- Integer `CH(q)` excess `e(D) = 1 + q * δ⁺(D) - |V|`. Ordinary `CH(q)` holds iff `e(D) ≤ 0`. -/
noncomputable def chExcess [Fintype V] [Nonempty V] (D : Digraph V) (q : ℕ) : ℤ :=
  1 + (q : ℤ) * (minOutDeg D : ℤ) - (Fintype.card V : ℤ)

lemma minOutDeg_le [Fintype V] [Nonempty V] (D : Digraph V) (v : V) :
    minOutDeg D ≤ (outNbhd D v).card :=
  Finset.inf'_le _ (Finset.mem_univ v)

lemma exists_minOutDeg [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, (outNbhd D v).card = minOutDeg D := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun v : V => (outNbhd D v).card)
  exact ⟨v, hv.symm⟩

/-- **Cut-Norm Sufficiency for Prescribed Interval Deficit (Astra #119 Theorem 10 Remark):**
Being within `η² / (32 * m³ * d)` in directed cut norm of ANY kernel equal to `1` on the
prescribed rectangles of `I(m, d)` implies the exact density-deficit bound Eq. (9). -/
theorem dirCutNorm_le_implies_interval_deficit [Fintype V] [DecidableEq V]
    {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hn : 1 ≤ Fintype.card V)
    (part : Fin (q * d + 1) → Finset V)
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : Fin (q * d + 1), CyclicIntervalRel (q * d + 1) d i j →
      ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1)
    (hcut : dirCutNorm (adjMat D) H ≤
      (cleanupEta q d) ^ 2 / (32 * (((q * d + 1 : ℕ) : ℝ) ^ 3) * (d : ℝ))) :
    ∑ e ∈ (Finset.univ : Finset (Fin (q * d + 1) × Fin (q * d + 1))).filter
        (fun e => CyclicIntervalRel (q * d + 1) d e.1 e.2),
      (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
        (1 - dirDensity D (part e.1) (part e.2)) ≤
      (cleanupEta q d) ^ 2 / (32 * (((q * d + 1 : ℕ) : ℝ) ^ 2)) := by
  let m : ℕ := q * d + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos (q * d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_lt_m : d < m := by dsimp only [m]; nlinarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hterm_le : ∀ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
      (fun e => CyclicIntervalRel m d e.1 e.2),
      (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
        (1 - dirDensity D (part e.1) (part e.2)) ≤ dirCutNorm (adjMat D) H := by
    intro e he
    have hrel := (Finset.mem_filter.1 he).2
    have hmul_dens : ((part e.1).card : ℝ) * ((part e.2).card : ℝ) *
        (1 - dirDensity D (part e.1) (part e.2)) =
        ∑ x ∈ part e.1, ∑ y ∈ part e.2, (H x y - adjMat D x y) := by
      rw [mul_sub, mul_one]
      have hkd : ((part e.1).card : ℝ) * ((part e.2).card : ℝ) * dirDensity D (part e.1) (part e.2) =
          kernelSum (dirKernel D) (part e.1) (part e.2) :=
        mul_kernelDensity_eq_kernelSum (dirKernel D) (part e.1) (part e.2)
      rw [hkd]
      unfold kernelSum dirKernel
      have hcard_eq : ((part e.1).card : ℝ) * ((part e.2).card : ℝ) =
          ∑ x ∈ part e.1, ∑ y ∈ part e.2, H x y := by
        calc ((part e.1).card : ℝ) * ((part e.2).card : ℝ)
            = ∑ _x ∈ part e.1, ∑ _y ∈ part e.2, (1 : ℝ) := by simp [nsmul_eq_mul]
          _ = ∑ x ∈ part e.1, ∑ y ∈ part e.2, H x y :=
              Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => (hH_one e.1 e.2 hrel x hx y hy).symm
      rw [hcard_eq]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        simp [adjMat]
    have hrew : (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
        (1 - dirDensity D (part e.1) (part e.2)) =
        (∑ x ∈ part e.1, ∑ y ∈ part e.2, (H x y - adjMat D x y)) / ((Fintype.card V : ℝ) ^ 2) := by
      rw [← hmul_dens]; ring
    rw [hrew, div_le_iff₀ hn2_pos]
    have hneg : ∑ x ∈ part e.1, ∑ y ∈ part e.2, (H x y - adjMat D x y) =
        -(∑ x ∈ part e.1, ∑ y ∈ part e.2, (adjMat D x y - H x y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
    rw [hneg]
    have hcut_e := abs_sum_sub_le_dirCutNorm hn (adjMat D) H (part e.1) (part e.2)
    linarith [neg_le_abs (∑ x ∈ part e.1, ∑ y ∈ part e.2, (adjMat D x y - H x y))]
  have hcard_edges : ((Finset.univ : Finset (Fin m × Fin m)).filter
      (fun e => CyclicIntervalRel m d e.1 e.2)).card = m * d := by
    have hbi : (Finset.univ : Finset (Fin m × Fin m)).filter
        (fun e => CyclicIntervalRel m d e.1 e.2) =
        (Finset.univ : Finset (Fin m)).biUnion fun i =>
          ((Finset.univ : Finset (Fin m)).filter (fun j => CyclicIntervalRel m d i j)).image (fun j => (i, j)) := by
      ext ⟨i, j⟩
      simp
    rw [hbi, Finset.card_biUnion]
    · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        card_cyclicInterval_outDeg hd_lt_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.1 he1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 he2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  calc ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => CyclicIntervalRel m d e.1 e.2),
        (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
          (1 - dirDensity D (part e.1) (part e.2))
      ≤ ∑ _e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => CyclicIntervalRel m d e.1 e.2),
          dirCutNorm (adjMat D) H := Finset.sum_le_sum hterm_le
    _ = ((m * d : ℕ) : ℝ) * dirCutNorm (adjMat D) H := by
          rw [Finset.sum_const, hcard_edges, nsmul_eq_mul]
    _ ≤ ((m * d : ℕ) : ℝ) * ((cleanupEta q d) ^ 2 / (32 * ((m : ℝ) ^ 3) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hcut (by positivity)
    _ = (cleanupEta q d) ^ 2 / (32 * ((m : ℝ) ^ 2)) := by
          push_cast; field_simp [hm_pos.ne', hd_pos.ne']

/-- **Astra #119 Theorem 10 (Quantitative Excess Descent & Shen High-Girth Stopping — Eqs. (9)–(10)):**
Let `q ≥ 3`, `d ≥ 1`, `m = q * d + 1`, `η = cleanupEta q d = 1 / (64 * q * m)`.
For any nonempty `QFree(q)` digraph `D` admitting a near-balanced partition `part : Fin m → Finset V`
with approximate minimum semidegrees `1 + q * d±(x) ≥ (m - 1 / 32) * (n / m)` and prescribed
interval density deficit `≤ η² / (32 * m²)` (Eq. (9)), there exists a cleaned global partition
`label : V → Fin m` with parts `V_i = {x | label x = i}` such that:
1. Every part `V_i` is nonempty and obeys the exact size window
   `(1 - η) * (n / m) ≤ |V_i| ≤ (1 + 2 * η) * (n / m)`;
2. Every cross-arc `x → y` (`label x ≠ label y`) follows `CyclicIntervalRel m d`;
3. **Quantitative Excess Descent (Eq. (10)):** Some cleaned part `V_i` has induced excess at least
   the global excess (`chExcess D q ≤ chExcess (D.induce V_i) q`);
4. **Unconditional Shen Stopping:** Whenever `(1 + 2 * η) * n / m ≤ q * ⌊(q + 2) / 2⌋`, `D`
   unconditionally satisfies ordinary `CH(q)` (`∃ x : V, 1 + q * |O_x| ≤ |V|`). -/
theorem ch_excess_descent_and_shen_stopping [Fintype V] [DecidableEq V] [Nonempty V]
    {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : GaloisResidual.QFree D q)
    (part : Fin (q * d + 1) → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (hpart_card : ∀ i,
      (1 - cleanupEta q d / 2) * ((Fintype.card V : ℝ) / ((q * d + 1 : ℕ) : ℝ)) ≤
        ((part i).card : ℝ) ∧
      ((part i).card : ℝ) ≤
        (1 + cleanupEta q d / 2) * ((Fintype.card V : ℝ) / ((q * d + 1 : ℕ) : ℝ)))
    (houtDeg : ∀ x : V,
      (((q * d + 1 : ℕ) : ℝ) - 1 / 32) * ((Fintype.card V : ℝ) / ((q * d + 1 : ℕ) : ℝ)) ≤
        1 + (q : ℝ) * ((outNbhd D x).card : ℝ))
    (hinDeg : ∀ x : V,
      (((q * d + 1 : ℕ) : ℝ) - 1 / 32) * ((Fintype.card V : ℝ) / ((q * d + 1 : ℕ) : ℝ)) ≤
        1 + (q : ℝ) * ((inNbhd D x).card : ℝ))
    (hdeficit :
      ∑ e ∈ (Finset.univ : Finset (Fin (q * d + 1) × Fin (q * d + 1))).filter
          (fun e => CyclicIntervalRel (q * d + 1) d e.1 e.2),
        (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
          (1 - dirDensity D (part e.1) (part e.2)) ≤
        (cleanupEta q d) ^ 2 / (32 * (((q * d + 1 : ℕ) : ℝ) ^ 2))) :
    let m : ℕ := q * d + 1
    let η : ℝ := cleanupEta q d
    ∃ label : V → Fin m,
      let Vp : Fin m → Finset V := fun i => Finset.univ.filter fun x => label x = i
      (∀ i, (Vp i).Nonempty) ∧
      (∀ i, (1 - η) * ((Fintype.card V : ℝ) / (m : ℝ)) ≤ ((Vp i).card : ℝ) ∧
        ((Vp i).card : ℝ) ≤ (1 + 2 * η) * ((Fintype.card V : ℝ) / (m : ℝ))) ∧
      (∀ x y : V, D.adj x y → label x ≠ label y → CyclicIntervalRel m d (label x) (label y)) ∧
      (∃ i : Fin m, ∀ (_hne : Nonempty {x : V // x ∈ Vp i}), chExcess D q ≤ chExcess (D.induce (Vp i)) q) ∧
      ((1 + 2 * η) * ((Fintype.card V : ℝ) / (m : ℝ)) ≤ ((q * ((q + 2) / 2) : ℕ) : ℝ) →
        ∃ x : V, 1 + q * (outNbhd D x).card ≤ Fintype.card V) := by
  intro m η
  let n : ℕ := Fintype.card V
  have hn_posN : 0 < n := Fintype.card_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos (q * d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_posN
  have hd_lt_m : d < m := by dsimp only [m]; nlinarith
  have hη_pos : 0 < η := by
    dsimp only [η, cleanupEta]
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hη_lt1 : η < 1 := by
    dsimp only [η, cleanupEta]
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by
      have : 4 ≤ m := by dsimp only [m]; nlinarith
      exact_mod_cast this
    rw [div_lt_one (by positivity)]
    nlinarith
  -- Uniform weight `w = p = fun _ => m / n` and exact core extraction + cleanup
  let c : ℝ := (m : ℝ) / (n : ℝ)
  have hc_pos : 0 < c := div_pos hm_pos hn_pos
  let w : V → ℝ := fun _ => c
  have hw : ∀ x, 0 ≤ w x := fun _ => le_of_lt hc_pos
  have hmass_const : ∀ S : Finset V, mass w S = c * (S.card : ℝ) := fun S => by
    unfold mass w; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hw_load : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≥ (m : ℝ) - 1 / 32 := by
    intro x
    rw [hmass_const]
    have h1 := mul_le_mul_of_nonneg_left (houtDeg x) (le_of_lt hc_pos)
    have h2 : c * (((m : ℝ) - 1 / 32) * ((n : ℝ) / (m : ℝ))) = (m : ℝ) - 1 / 32 := by
      dsimp only [c]; field_simp [hm_pos.ne', hn_pos.ne']
    have h3 : c * (1 + (q : ℝ) * ((outNbhd D x).card : ℝ)) =
        w x + (q : ℝ) * (c * ((outNbhd D x).card : ℝ)) := by dsimp only [w]; ring
    linarith
  have hp_load : ∀ x : V, w x + (q : ℝ) * mass w (inNbhd D x) ≥ (m : ℝ) - 1 / 32 := by
    intro x
    rw [hmass_const]
    have h1 := mul_le_mul_of_nonneg_left (hinDeg x) (le_of_lt hc_pos)
    have h2 : c * (((m : ℝ) - 1 / 32) * ((n : ℝ) / (m : ℝ))) = (m : ℝ) - 1 / 32 := by
      dsimp only [c]; field_simp [hm_pos.ne', hn_pos.ne']
    have h3 : c * (1 + (q : ℝ) * ((inNbhd D x).card : ℝ)) =
        w x + (q : ℝ) * (c * ((inNbhd D x).card : ℝ)) := by dsimp only [w]; ring
    linarith
  have hw_part : ∀ i : Fin m, 1 - η / 2 ≤ mass w (part i) ∧ mass w (part i) ≤ 1 + η / 2 := by
    intro i
    rw [hmass_const]
    have hlo := mul_le_mul_of_nonneg_left (hpart_card i).1 (le_of_lt hc_pos)
    have hhi := mul_le_mul_of_nonneg_left (hpart_card i).2 (le_of_lt hc_pos)
    have hcn : c * ((n : ℝ) / (m : ℝ)) = 1 := by dsimp only [c]; field_simp [hm_pos.ne', hn_pos.ne']
    constructor <;> nlinarith
  have henergy :
      let ν : V → ℝ := fun x => w x + w x
      ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => CyclicIntervalRel m d e.1 e.2),
        ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) ≤ η ^ 2 / 8 := by
    change weightedMissingLinkEnergy D (CyclicIntervalRel m d) (fun x => w x + w x) part ≤ η ^ 2 / 8
    have h2c : (fun x : V => w x + w x) = (fun _ => 2 * c) := by funext _; dsimp only [w]; ring
    rw [h2c, weightedMissingLinkEnergy_const]
    have hrewrite :
        (2 * c) ^ 2 * ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => CyclicIntervalRel m d e.1 e.2),
          ((part e.1).card : ℝ) * ((part e.2).card : ℝ) *
            (1 - dirDensity D (part e.1) (part e.2)) =
        (4 * (m : ℝ) ^ 2) * ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
            (fun e => CyclicIntervalRel m d e.1 e.2),
          (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((n : ℝ) ^ 2)) *
            (1 - dirDensity D (part e.1) (part e.2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [c]
      field_simp [hn_pos.ne']
      ring
    rw [hrewrite]
    have hmul := mul_le_mul_of_nonneg_left hdeficit (show (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2 by positivity)
    have hrhs : 4 * (m : ℝ) ^ 2 * (η ^ 2 / (32 * (m : ℝ) ^ 2)) = η ^ 2 / 8 := by
      field_simp [(sq_pos_of_pos hm_pos).ne']; ring
    linarith
  obtain ⟨K, _, hK_disj, hw_core, _, hw_unc, _, hw_lo, hw_li, _, _, _⟩ :=
    extract_cores_from_edit_distance D w w hw hw part hpart_disj hpart_cover
      hη_pos hw_part hw_part henergy
  have hdisc : q = 3 → ∀ i : Fin m, ∑ x ∈ K i, max (w x - w x) 0 ≤ 1 / 16 := fun _ _ => by
    simp only [sub_self, max_self, Finset.sum_const_zero]; norm_num
  obtain ⟨label, hext, hcross⟩ :=
    twoWeight_interval_partition_cleanup hq hd D hQFree w w hw hw K hK_disj
      hw_load hp_load hw_core hw_core hw_unc hw_unc hw_lo hw_li hw_lo hw_li hdisc
  refine ⟨label, ?_⟩
  let Vp : Fin m → Finset V := fun i => Finset.univ.filter fun x => label x = i
  have hK_sub_Vp : ∀ i : Fin m, K i ⊆ Vp i := fun i u hu =>
    Finset.mem_filter.2 ⟨Finset.mem_univ u, hext i u hu⟩
  have hVp_sub_KU : ∀ i : Fin m, Vp i ⊆ K i ∪ (Finset.univ \ Finset.univ.biUnion K) := by
    intro i x hx
    by_cases hxK : x ∈ Finset.univ.biUnion K
    · rcases Finset.mem_biUnion.1 hxK with ⟨j, _, hxj⟩
      have hji : j = i := (hext j x hxj).symm.trans (Finset.mem_filter.1 hx).2
      exact Finset.mem_union_left _ (hji ▸ hxj)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxK⟩)
  have hVp_card : ∀ i : Fin m,
      (1 - η) * ((n : ℝ) / (m : ℝ)) ≤ ((Vp i).card : ℝ) ∧
      ((Vp i).card : ℝ) ≤ (1 + 2 * η) * ((n : ℝ) / (m : ℝ)) := by
    intro i
    have hinv_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos hn_pos hm_pos
    have hcn : (n : ℝ) / (m : ℝ) * c = 1 := by dsimp only [c]; field_simp [hm_pos.ne', hn_pos.ne']
    constructor
    · have h1 := le_trans (hw_core i).1 (mass_mono hw (hK_sub_Vp i))
      rw [hmass_const] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hinv_pos)
      nlinarith
    · have h1 : mass w (Vp i) ≤ mass w (K i) + mass w (Finset.univ \ Finset.univ.biUnion K) :=
        le_trans (mass_mono hw (hVp_sub_KU i)) (mass_union_le hw _ _)
      have h2 : mass w (Vp i) ≤ 1 + 2 * η := by linarith [(hw_core i).2, hw_unc]
      rw [hmass_const] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hinv_pos)
      nlinarith
  have hVp_ne : ∀ i : Fin m, (Vp i).Nonempty := fun i => by
    have hpos : (0 : ℝ) < ((Vp i).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) (div_pos hn_pos hm_pos)) (hVp_card i).1
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  -- Quantitative excess descent: `m * chExcess D q ≤ ∑ i, chExcess (D.induce (Vp i)) q`
  have hsum_Vp : ∑ i : Fin m, (Vp i).card = n := by
    have hdisj_V : Pairwise fun i j : Fin m => Disjoint (Vp i) (Vp j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hij ((Finset.mem_filter.1 hx1).2.symm.trans (Finset.mem_filter.1 hx2).2)
    have hcov_V : Finset.univ.biUnion Vp = Finset.univ := by
      ext x; simp [Vp]
    calc ∑ i : Fin m, (Vp i).card
        = (Finset.univ.biUnion Vp).card :=
            (Finset.card_biUnion fun i _ j _ hij => hdisj_V hij).symm
      _ = n := by rw [hcov_V, Finset.card_univ]
  have hVp_inst : ∀ i : Fin m, Nonempty {x : V // x ∈ Vp i} := fun i =>
    let ⟨u, hu⟩ := hVp_ne i; ⟨⟨u, hu⟩⟩
  have hrow_exc : ∀ i : Fin m,
      let : Nonempty {x : V // x ∈ Vp i} := hVp_inst i
      (n : ℤ) + chExcess D q ≤
        chExcess (D.induce (Vp i)) q + ((Vp i).card : ℤ) +
          (q : ℤ) * ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), ((Vp j).card : ℤ) := by
    intro i
    let : Nonempty {x : V // x ∈ Vp i} := hVp_inst i
    obtain ⟨xi, hxi_deg⟩ := exists_minOutDeg (D.induce (Vp i))
    have hxi_lbl : label xi.1 = i := (Finset.mem_filter.1 xi.2).2
    have hout_sub : outNbhd D xi.1 ⊆
        (outNbhd D xi.1 ∩ Vp i) ∪
          (Finset.univ.filter (fun j => CyclicIntervalRel m d i j)).biUnion Vp := by
      intro y hy
      by_cases hyi : label y = i
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, Finset.mem_filter.2 ⟨Finset.mem_univ y, hyi⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨label y, ?_,
          Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩⟩)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hrel := hcross xi.1 y (mem_outNbhd.1 hy) (by rw [hxi_lbl]; exact Ne.symm hyi)
        rwa [hxi_lbl] at hrel
    have hinner_card : (outNbhd D xi.1 ∩ Vp i).card = (outNbhd (D.induce (Vp i)) xi).card := by
      refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_inter.1 hy).2⟩) ?_ ?_ ?_
      · intro y hy
        exact (mem_outNbhd (D := D.induce (Vp i))).2 ((mem_outNbhd (D := D)).1 (Finset.mem_inter.1 hy).1)
      · intro y₁ _ y₂ _ h; exact congrArg Subtype.val h
      · intro y hy
        exact ⟨y.1, Finset.mem_inter.2 ⟨(mem_outNbhd (D := D)).2 ((mem_outNbhd (D := D.induce (Vp i))).1 hy), y.2⟩,
          Subtype.eta _ _⟩
    have hdeg_le : minOutDeg D ≤ minOutDeg (D.induce (Vp i)) +
        ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), (Vp j).card := by
      calc minOutDeg D ≤ (outNbhd D xi.1).card := minOutDeg_le D xi.1
        _ ≤ ((outNbhd D xi.1 ∩ Vp i) ∪
              (Finset.univ.filter (fun j => CyclicIntervalRel m d i j)).biUnion Vp).card :=
              Finset.card_le_card hout_sub
        _ ≤ (outNbhd D xi.1 ∩ Vp i).card +
              ((Finset.univ.filter (fun j => CyclicIntervalRel m d i j)).biUnion Vp).card :=
              Finset.card_union_le _ _
        _ ≤ minOutDeg (D.induce (Vp i)) +
              ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), (Vp j).card := by
              rw [hinner_card, hxi_deg]
              exact Nat.add_le_add_left Finset.card_biUnion_le _
    have hdeg_leZ : (minOutDeg D : ℤ) ≤ (minOutDeg (D.induce (Vp i)) : ℤ) +
        ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), ((Vp j).card : ℤ) := by
      exact_mod_cast hdeg_le
    have hcard_sub : Fintype.card {x : V // x ∈ Vp i} = (Vp i).card := Fintype.card_coe (Vp i)
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    unfold chExcess
    rw [hcard_sub]
    dsimp only [n]
    nlinarith
  have hsum_exc : (m : ℤ) * chExcess D q ≤
      ∑ i : Fin m, @chExcess {x : V // x ∈ Vp i} _ (hVp_inst i) (D.induce (Vp i)) q := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow_exc i
    have hL : ∑ _i : Fin m, ((n : ℤ) + chExcess D q) = (m : ℤ) * (n : ℤ) + (m : ℤ) * chExcess D q := by
      simp [Finset.sum_const, mul_add]
    have hsum_VpZ : ∑ i : Fin m, ((Vp i).card : ℤ) = (n : ℤ) := by exact_mod_cast hsum_Vp
    have hsum_dbl : ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), ((Vp j).card : ℤ) =
        (d : ℤ) * (n : ℤ) := by
      have hite : ∀ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), ((Vp j).card : ℤ) =
            ∑ j : Fin m, if CyclicIntervalRel m d i j then ((Vp j).card : ℤ) else 0 := fun i => by
        rw [Finset.sum_filter]
      simp_rw [hite]
      rw [Finset.sum_comm]
      calc ∑ j : Fin m, ∑ i : Fin m, (if CyclicIntervalRel m d i j then ((Vp j).card : ℤ) else 0)
          = ∑ j : Fin m, ((Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i j).card : ℤ) *
              ((Vp j).card : ℤ) := by
              refine Finset.sum_congr rfl fun j _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ j : Fin m, (d : ℤ) * ((Vp j).card : ℤ) := by
              refine Finset.sum_congr rfl fun j _ => by rw [card_cyclicInterval_inDeg hd_lt_m j]
        _ = (d : ℤ) * ∑ j : Fin m, ((Vp j).card : ℤ) := by rw [← Finset.mul_sum]
        _ = (d : ℤ) * (n : ℤ) := by rw [hsum_VpZ]
    have hR : ∑ i : Fin m,
        (@chExcess {x : V // x ∈ Vp i} _ (hVp_inst i) (D.induce (Vp i)) q + ((Vp i).card : ℤ) +
          (q : ℤ) * ∑ j ∈ Finset.univ.filter (fun j => CyclicIntervalRel m d i j), ((Vp j).card : ℤ)) =
        (∑ i : Fin m, @chExcess {x : V // x ∈ Vp i} _ (hVp_inst i) (D.induce (Vp i)) q) +
          (m : ℤ) * (n : ℤ) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_VpZ, hsum_dbl]
      have hmZ : (m : ℤ) = (q : ℤ) * (d : ℤ) + 1 := by dsimp only [m]; push_cast; ring
      rw [hmZ]; ring
    rw [hL, hR] at h1
    linarith
  have hex_i : ∃ i : Fin m, chExcess D q ≤
      @chExcess {x : V // x ∈ Vp i} _ (hVp_inst i) (D.induce (Vp i)) q := by
    by_contra hno
    push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin m)).Nonempty)
      (fun i _ => hno i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hex_desc : ∃ i : Fin m, ∀ (_hne : Nonempty {x : V // x ∈ Vp i}),
      chExcess D q ≤ chExcess (D.induce (Vp i)) q := by
    refine ⟨i₀, fun hne => ?_⟩
    have heq : hne = hVp_inst i₀ := Subsingleton.elim _ _
    rw [heq]; exact hi₀
  refine ⟨hVp_ne, hVp_card, hcross, hex_desc, ?_⟩
  -- Unconditional Shen stopping from `(1 + 2 * η) * n / m ≤ q * ⌊(q + 2) / 2⌋`!
  intro hshen_sz
  let : Nonempty {x : V // x ∈ Vp i₀} := hVp_inst i₀
  have hQ_sub : GaloisResidual.QFree (D.induce (Vp i₀)) q := by
    intro ℓ hℓ1 hℓq ⟨u, hu⟩
    have hlift : ∀ {k : ℕ} {a b : {x : V // x ∈ Vp i₀}},
        ReachIn (D.induce (Vp i₀)) k a b → ReachIn D k a.1 b.1 := by
      intro k
      induction k with
      | zero => intro a b h; subst h; rfl
      | succ k ih => rintro a b ⟨c, hac, hcb⟩; exact ⟨c.1, hac, ih hcb⟩
    exact hQFree ℓ hℓ1 hℓq ⟨u.1, hlift hu⟩
  have hcard_i0_le : Fintype.card {x : V // x ∈ Vp i₀} ≤ q * ((q + 2) / 2) := by
    rw [Fintype.card_coe]
    have hR : ((Vp i₀).card : ℝ) ≤ ((q * ((q + 2) / 2) : ℕ) : ℝ) :=
      le_trans (hVp_card i₀).2 hshen_sz
    exact_mod_cast hR
  obtain ⟨x₀, hx₀⟩ := ch_allQ_shen_small_order_stopping (D.induce (Vp i₀)) (by omega) hcard_i0_le hQ_sub
  have hexc_i0_le0 : chExcess (D.induce (Vp i₀)) q ≤ 0 := by
    have hmin_le : minOutDeg (D.induce (Vp i₀)) ≤ (outNbhd (D.induce (Vp i₀)) x₀).card :=
      minOutDeg_le (D.induce (Vp i₀)) x₀
    have hnat : 1 + q * minOutDeg (D.induce (Vp i₀)) ≤ Fintype.card {x : V // x ∈ Vp i₀} :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left q hmin_le) 1) hx₀
    have hz : 1 + (q : ℤ) * (minOutDeg (D.induce (Vp i₀)) : ℤ) ≤
        (Fintype.card {x : V // x ∈ Vp i₀} : ℤ) := by exact_mod_cast hnat
    unfold chExcess
    linarith
  have hexc_le0 : chExcess D q ≤ 0 := le_trans hi₀ hexc_i0_le0
  obtain ⟨v₀, hv₀⟩ := exists_minOutDeg D
  refine ⟨v₀, ?_⟩
  rw [hv₀]
  unfold chExcess at hexc_le0
  have hz : (1 + q * minOutDeg D : ℤ) ≤ (Fintype.card V : ℤ) := by linarith
  exact_mod_cast hz

end Block4MixedSinkCoreAndExcessDescent

/-! ## Block 5: Unconditional Biregular Two-Block `WeightedCH D 3`, Regular-Fiber Dual Closure, Two-Orbit Abelian Kneser–Stationary Closure, & All-`q` Raw Eq. (14) Refutation -/

section Block5TwoBlockKneserAndRefutation

open scoped Pointwise

variable {V : Type*}

/-! ### 5.1 Universal Dual Certificate, Unconditional Biregular Two-Block `WeightedCH D 3`, & Regular-Fiber Dual Corollary -/

/-- **Dual Sub-Unit Certificate for `WeightedCH D q`:**
If a nonnegative vector `y : V → ℝ` has total mass `1 ≤ ∑ v, y v` and satisfies
`y u + q * y(I_u) ≤ 1` at every vertex `u` (equivalently `(M_q(D)ᵀ *ᵥ y) u ≤ 1`), then
`WeightedCH D q` holds unconditionally. -/
theorem weightedCH_of_dual_sub_ones [Fintype V] {D : Digraph V} {q : ℕ}
    {y : V → ℝ} (hy_nn : ∀ v : V, 0 ≤ y v) (hy_sum : 1 ≤ ∑ v : V, y v)
    (hy_dual : ∀ u : V, y u + (q : ℝ) * mass y (inNbhd D u) ≤ 1) :
    WeightedCH D q := by
  intro w hw
  by_contra hno
  push Not at hno
  have hex_pos : ∃ v₀ : V, 0 < y v₀ := by
    by_contra h0
    push Not at h0
    have hall0 : ∀ v : V, y v = 0 := fun v => le_antisymm (h0 v) (hy_nn v)
    have hs0 : ∑ v : V, y v = 0 := Finset.sum_eq_zero fun v _ => hall0 v
    linarith
  obtain ⟨v₀, hv₀⟩ := hex_pos
  have hstrict : ∑ v : V, y v * mass w Finset.univ <
      ∑ v : V, y v * (w v + (q : ℝ) * mass w (outNbhd D v)) := by
    refine Finset.sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (le_of_lt (hno v)) (hy_nn v)) ?_
    exact ⟨v₀, Finset.mem_univ v₀, mul_lt_mul_of_pos_left (hno v₀) hv₀⟩
  have hlhs : mass w Finset.univ ≤ ∑ v : V, y v * mass w Finset.univ := by
    rw [← Finset.sum_mul]
    have hW_nn : 0 ≤ mass w Finset.univ := Finset.sum_nonneg fun u _ => hw u
    nlinarith
  have hswap : ∑ v : V, y v * mass w (outNbhd D v) = ∑ u : V, mass y (inNbhd D u) * w u := by
    have hL : ∑ v : V, y v * mass w (outNbhd D v) =
        ∑ v : V, ∑ u : V, if D.adj v u then y v * w u else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hout : outNbhd D v = Finset.univ.filter fun u => D.adj v u := by
        ext u; simp [mem_outNbhd]
      unfold mass
      rw [hout, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    have hR : ∑ u : V, mass y (inNbhd D u) * w u =
        ∑ u : V, ∑ v : V, if D.adj v u then y v * w u else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hin : inNbhd D u = Finset.univ.filter fun v => D.adj v u := by
        ext v; simp [mem_inNbhd]
      unfold mass
      rw [hin, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hL, hR, Finset.sum_comm]
  have hrhs : ∑ v : V, y v * (w v + (q : ℝ) * mass w (outNbhd D v)) ≤ mass w Finset.univ := by
    calc ∑ v : V, y v * (w v + (q : ℝ) * mass w (outNbhd D v))
        = (∑ v : V, y v * w v) + (q : ℝ) * ∑ v : V, y v * mass w (outNbhd D v) := by
            have hrew : ∀ v : V, y v * (w v + (q : ℝ) * mass w (outNbhd D v)) =
                y v * w v + (q : ℝ) * (y v * mass w (outNbhd D v)) := fun _ => by ring
            simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ u : V, y u * w u) + (q : ℝ) * ∑ u : V, mass y (inNbhd D u) * w u := by rw [hswap]
      _ = ∑ u : V, (y u + (q : ℝ) * mass y (inNbhd D u)) * w u := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ∑ u : V, 1 * w u :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hy_dual u) (hw u)
      _ = mass w Finset.univ := by unfold mass; simp
  linarith

/-- **Headline Theorem 1 — Unconditional Exact `WeightedCH D 3` for ALL Biregular Two-Block
`QFree(3)` Digraphs:**
Zero group/Cayley structure, zero `M x = 1` positivity hypothesis, and zero strong-connectivity
hypothesis! Every finite `QFree(3)` digraph admitting a biregular two-block partition
`V = V₀ ⊔ V₁` satisfies `WeightedCH D 3` via a block-constant dual certificate across all four
quadrants of the `2 × 2` dual block quotient. -/
theorem biregular_twoBlock_weighted_ch3 [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    {V₀ V₁ : Finset V} {d₀₀ d₁₁ d₀₁ d₁₀ : ℕ}
    (hB : StationaryQuadratic.IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀) :
    WeightedCH D 3 := by
  set a : ℝ := StationaryQuadratic.twoBlockA V₀ d₀₀
  set b : ℝ := StationaryQuadratic.twoBlockB V₁ d₁₁
  set p : ℝ := StationaryQuadratic.twoBlockP V₁ d₀₁
  set q : ℝ := StationaryQuadratic.twoBlockQ V₀ d₁₀
  obtain ⟨ha_nn, hb_nn, _, hprod⟩ :=
    StationaryQuadratic.biregular_twoBlock_secondNbhd_product_bound hQ hB
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  have h1ma_eq : 1 - a = (1 + 3 * (d₀₀ : ℝ)) / (V₀.card : ℝ) := by
    dsimp only [a, StationaryQuadratic.twoBlockA]; ring
  have h1mb_eq : 1 - b = (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ) := by
    dsimp only [b, StationaryQuadratic.twoBlockB]; ring
  have h1ma_pos : 0 < 1 - a := by rw [h1ma_eq]; positivity
  have h1mb_pos : 0 < 1 - b := by rw [h1mb_eq]; positivity
  have hp_nn : 0 ≤ p := by dsimp only [p, StationaryQuadratic.twoBlockP]; positivity
  have hq_nn : 0 ≤ q := by dsimp only [q, StationaryQuadratic.twoBlockQ]; positivity
  set N₀ : ℝ := 1 - b - 3 * q
  set N₁ : ℝ := 1 - a - 3 * p
  set Δ : ℝ := (1 - a) * (1 - b) - 9 * p * q
  -- Exhibit nonnegative block masses `(U, W)` with `U + W ≥ 1` and `Q' (U, W) ≤ (1, 1)` across all 4 quadrants
  have hex_UW : ∃ U W : ℝ, 0 ≤ U ∧ 0 ≤ W ∧ 1 ≤ U + W ∧
      (1 - a) * U + 3 * q * W ≤ 1 ∧ 3 * p * U + (1 - b) * W ≤ 1 := by
    by_cases h1 : N₀ ≤ 0 ∧ 0 ≤ N₁
    · refine ⟨1 / (1 - a), 0, by positivity, le_rfl, ?_, ?_, ?_⟩
      · have : 1 ≤ 1 / (1 - a) := (one_le_div h1ma_pos).2 (by linarith)
        linarith
      · rw [mul_zero, add_zero, mul_one_div_cancel h1ma_pos.ne']
      · rw [mul_zero, add_zero, mul_one_div, div_le_one h1ma_pos]
        dsimp only [N₁] at h1; linarith
    · by_cases h2 : 0 ≤ N₀ ∧ N₁ ≤ 0
      · refine ⟨0, 1 / (1 - b), le_rfl, by positivity, ?_, ?_, ?_⟩
        · have : 1 ≤ 1 / (1 - b) := (one_le_div h1mb_pos).2 (by linarith)
          linarith
        · rw [mul_zero, zero_add, mul_one_div, div_le_one h1mb_pos]
          dsimp only [N₀] at h2; linarith
        · rw [mul_zero, zero_add, mul_one_div_cancel h1mb_pos.ne']
      · by_cases h3 : 0 < N₀ ∧ 0 < N₁
        · have hΔ_pos : 0 < Δ := by
            have h3q : 3 * q < 1 - b := by dsimp only [N₀] at h3; linarith
            have h3p : 3 * p < 1 - a := by dsimp only [N₁] at h3; linarith
            have hmul : (3 * p) * (3 * q) < (1 - a) * (1 - b) :=
              mul_lt_mul'' h3p h3q (by positivity) (by positivity)
            dsimp only [Δ]; linarith
          refine ⟨N₀ / Δ, N₁ / Δ, div_nonneg (le_of_lt h3.1) (le_of_lt hΔ_pos),
            div_nonneg (le_of_lt h3.2) (le_of_lt hΔ_pos), ?_, ?_, ?_⟩
          · have hnum : Δ ≤ N₀ + N₁ := by
              have hlt_a : a < 1 - 3 * p := by dsimp only [N₁] at h3; linarith
              have hlt_b : b < 1 - 3 * q := by dsimp only [N₀] at h3; linarith
              have hab : a * b < (1 - 3 * p) * (1 - 3 * q) :=
                mul_lt_mul'' hlt_a hlt_b ha_nn hb_nn
              have hid : N₀ + N₁ - Δ = (1 - 3 * p) * (1 - 3 * q) - a * b := by
                dsimp only [N₀, N₁, Δ]; ring
              linarith
            rw [← add_div, one_le_div hΔ_pos]; exact hnum
          · have heq : (1 - a) * (N₀ / Δ) + 3 * q * (N₁ / Δ) = 1 := by
              field_simp [hΔ_pos.ne']; dsimp only [N₀, N₁, Δ]; ring
            linarith
          · have heq : 3 * p * (N₀ / Δ) + (1 - b) * (N₁ / Δ) = 1 := by
              field_simp [hΔ_pos.ne']; dsimp only [N₀, N₁, Δ]; ring
            linarith
        · -- Fourth quadrant: `N₀ < 0 ∧ N₁ < 0`
          have hN0_neg : N₀ < 0 := by
            by_contra hge; push Not at hge
            by_cases hN1 : N₁ ≤ 0
            · exact h2 ⟨hge, hN1⟩
            · push Not at hN1
              rcases eq_or_lt_of_le hge with h0 | hpos
              · exact h1 ⟨le_of_eq h0.symm, le_of_lt hN1⟩
              · exact h3 ⟨hpos, hN1⟩
          have hN1_neg : N₁ < 0 := by
            by_contra hge; push Not at hge
            exact h1 ⟨le_of_lt hN0_neg, hge⟩
          have hΔ_neg : Δ < 0 := by
            have h3q : 1 - b < 3 * q := by dsimp only [N₀] at hN0_neg; linarith
            have h3p : 1 - a < 3 * p := by dsimp only [N₁] at hN1_neg; linarith
            have hmul : (1 - a) * (1 - b) < (3 * p) * (3 * q) :=
              mul_lt_mul'' h3p h3q (le_of_lt h1ma_pos) (le_of_lt h1mb_pos)
            dsimp only [Δ]; linarith
          have hΔ_ne : Δ ≠ 0 := ne_of_lt hΔ_neg
          refine ⟨N₀ / Δ, N₁ / Δ, div_nonneg_of_nonpos (le_of_lt hN0_neg) (le_of_lt hΔ_neg),
            div_nonneg_of_nonpos (le_of_lt hN1_neg) (le_of_lt hΔ_neg), ?_, ?_, ?_⟩
          · -- `U + W ≥ 1 ↔ (1 - 3p)(1 - 3q) ≤ a * b` since `Δ < 0`
            have hprod_key : (1 - 3 * p) * (1 - 3 * q) ≤ a * b := by
              by_cases hp13 : 3 * p ≤ 1
              · by_cases hq13 : 3 * q ≤ 1
                · have ha_gt : 1 - 3 * p < a := by dsimp only [N₁] at hN1_neg; linarith
                  have hb_gt : 1 - 3 * q < b := by dsimp only [N₀] at hN0_neg; linarith
                  exact le_of_lt (mul_lt_mul'' ha_gt hb_gt (by linarith) (by linarith))
                · have hneg : (1 - 3 * p) * (1 - 3 * q) ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
                  exact le_trans hneg (mul_nonneg ha_nn hb_nn)
              · by_cases hq13 : 3 * q ≤ 1
                · have hneg : (1 - 3 * p) * (1 - 3 * q) ≤ 0 :=
                    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
                  exact le_trans hneg (mul_nonneg ha_nn hb_nn)
                · push Not at hp13 hq13
                  have h2pq : 0 ≤ 2 * p + q - 1 := by linarith
                  have hp2q : 0 ≤ p + 2 * q - 1 := by linarith
                  have hmax1 : max 0 (2 * p + q - 1) = 2 * p + q - 1 := max_eq_right h2pq
                  have hmax2 : max 0 (p + 2 * q - 1) = p + 2 * q - 1 := max_eq_right hp2q
                  rw [hmax1, hmax2] at hprod
                  have hid : (2 * p + q - 1) * (p + 2 * q - 1) - (1 - 3 * p) * (1 - 3 * q) =
                      2 * (p - q) ^ 2 := by ring
                  nlinarith [sq_nonneg (p - q)]
            have hnum : N₀ + N₁ ≤ Δ := by
              have hid : N₀ + N₁ - Δ = (1 - 3 * p) * (1 - 3 * q) - a * b := by
                dsimp only [N₀, N₁, Δ]; ring
              linarith
            rw [← add_div, le_div_iff_of_neg hΔ_neg, one_mul]
            exact hnum
          · have heq : (1 - a) * (N₀ / Δ) + 3 * q * (N₁ / Δ) = 1 := by
              field_simp [hΔ_ne]; dsimp only [N₀, N₁, Δ]; ring
            linarith
          · have heq : 3 * p * (N₀ / Δ) + (1 - b) * (N₁ / Δ) = 1 := by
              field_simp [hΔ_ne]; dsimp only [N₀, N₁, Δ]; ring
            linarith
  obtain ⟨U, W, hU_nn, hW_nn, hUW_ge1, hrow0, hrow1⟩ := hex_UW
  let y : V → ℝ := fun v => if v ∈ V₀ then U / (V₀.card : ℝ) else W / (V₁.card : ℝ)
  have hy_nn : ∀ v : V, 0 ≤ y v := fun v => by
    dsimp only [y]; split_ifs
    · exact div_nonneg hU_nn (le_of_lt hn₀_pos)
    · exact div_nonneg hW_nn (le_of_lt hn₁_pos)
  obtain ⟨hm₀, hm₁, hmtot⟩ := StationaryQuadratic.twoBlock_const_masses hB U W
  have hy_sum : 1 ≤ ∑ v : V, y v := by
    change 1 ≤ mass y Finset.univ
    rw [hmtot]; exact hUW_ge1
  have hy_dual : ∀ u : V, y u + ((3 : ℕ) : ℝ) * mass y (inNbhd D u) ≤ 1 := by
    intro u
    rcases hB.mem_or_mem u with hu₀ | hu₁
    · have hyu : y u = U / (V₀.card : ℝ) := by dsimp only [y]; simp [hu₀]
      have hin : mass y (inNbhd D u) = (d₀₀ : ℝ) / (V₀.card : ℝ) * U + q * W := (hm₀ u hu₀).2
      rw [hyu, hin]
      have hlhs : U / (V₀.card : ℝ) + ((3 : ℕ) : ℝ) * ((d₀₀ : ℝ) / (V₀.card : ℝ) * U + q * W) =
          (1 - a) * U + 3 * q * W := by
        rw [h1ma_eq]; push_cast; ring
      linarith
    · have hnot₀ : u ∉ V₀ := Finset.disjoint_right.1 hB.disj hu₁
      have hyu : y u = W / (V₁.card : ℝ) := by dsimp only [y]; simp [hnot₀]
      have hin : mass y (inNbhd D u) = p * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W := (hm₁ u hu₁).2
      rw [hyu, hin]
      have hlhs : W / (V₁.card : ℝ) + ((3 : ℕ) : ℝ) * (p * U + (d₁₁ : ℝ) / (V₁.card : ℝ) * W) =
          3 * p * U + (1 - b) * W := by
        rw [h1mb_eq]; push_cast; ring
      linarith
  exact weightedCH_of_dual_sub_ones hy_nn hy_sum hy_dual

private lemma reachIn_op_iff {D : Digraph V} :
    ∀ (k : ℕ) (u v : V), ReachIn D.op k u v ↔ ReachIn D k v u
  | 0, u, v => by change u = v ↔ v = u; exact eq_comm
  | k + 1, u, v => by
    constructor
    · rintro ⟨w, huw, hwv⟩
      have hvw : ReachIn D k v w := (reachIn_op_iff k w v).1 hwv
      have hsnoc : ∀ (m : ℕ) (a b c : V), ReachIn D m a b → D.adj b c → ReachIn D (m + 1) a c := by
        intro m
        induction m with
        | zero => intro a b c hab hbc; change a = b at hab; subst hab; exact ⟨c, hbc, rfl⟩
        | succ m ih => rintro a b c ⟨x, hax, hxb⟩ hbc; exact ⟨x, hax, ih x b c hxb hbc⟩
      exact hsnoc k v w u hvw huw
    · intro h
      have hlast : ∀ (m : ℕ) (a b : V), ReachIn D (m + 1) a b → ∃ w, ReachIn D m a w ∧ D.adj w b := by
        intro m
        induction m with
        | zero => rintro a b ⟨w, haw, hwb⟩; change w = b at hwb; subst hwb; exact ⟨a, rfl, haw⟩
        | succ m ih =>
          rintro a b ⟨x, hax, hxb⟩
          obtain ⟨w, hxw, hwb⟩ := ih x b hxb
          exact ⟨w, ⟨x, hax, hxw⟩, hwb⟩
      obtain ⟨w, hvw, hwu⟩ := hlast k v u h
      exact ⟨w, hwu, (reachIn_op_iff k w v).2 hvw⟩

private lemma isStronglyConnected_op {D : Digraph V} (hSC : D.IsStronglyConnected) :
    D.op.IsStronglyConnected := by
  intro u v
  have hrev : ∀ a b : V, Relation.ReflTransGen D.adj a b → Relation.ReflTransGen D.op.adj b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih => exact Relation.ReflTransGen.head hxy ih
  exact hrev v u (hSC v u)

private lemma qFree_op {D : Digraph V} {q : ℕ} (hQ : GaloisResidual.QFree D q) :
    GaloisResidual.QFree D.op q := fun m hm1 hmq ⟨v, hcyc⟩ =>
  hQ m hm1 hmq ⟨v, (reachIn_op_iff m v v).1 hcyc⟩

/-- **Companion Corollary — Dual-Reversal `WeightedCH D 3` for Arbitrary Regular-Fiber Lexicographic
Compositions Over Shortcut-Free Bases:**
For any strongly connected shortcut-free `QFree(3)` base `B` (`|ι| ≥ 2`) and arbitrary regular
`QFree(3)` fibers `H i` (which may contain internal shortcuts!), whenever the dual load equation
`(chLoadMat (B.lex H) 3)ᵀ *ᵥ y = 1` admits a strictly positive solution `y > 0`, we have
`1 ≤ ∑ v, y v` and `WeightedCH (B.lex H) 3`. -/
theorem regularFiber_shortcutFree_base_weighted_ch3_of_dualPos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Digraph ι} (hcardB : 2 ≤ Fintype.card ι) (hSCB : B.IsStronglyConnected)
    (hQB : GaloisResidual.QFree B 3) (hNTB : StationaryQuadratic.NoTransitiveTriangle B)
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {H : ∀ i, Digraph (α i)} {d : ι → ℕ}
    (hQH : ∀ i, GaloisResidual.QFree (H i) 3)
    (hreg : ∀ i, StationaryQuadratic.IsRegularDigraph (H i) (d i))
    {y : (Σ i, α i) → ℝ} (hy : ∀ v, 0 < y v)
    (hdual : (chLoadMat (B.lex H) 3)ᵀ *ᵥ y = fun _ => 1) :
    (1 ≤ ∑ v, y v) ∧ WeightedCH (B.lex H) 3 := by
  let D := B.lex H
  let Dop := B.op.lex (fun i => (H i).op)
  have hadj_op : ∀ u v : Σ i, α i, Dop.adj u v ↔ D.adj v u := by
    intro ⟨i, a⟩ ⟨j, b⟩
    change (B.adj j i ∨ ∃ h : i = j, (H j).adj b (h ▸ a)) ↔
           (B.adj j i ∨ ∃ h : j = i, (H i).adj (h ▸ b) a)
    constructor
    · rintro (hB | ⟨rfl, hH⟩)
      · exact Or.inl hB
      · exact Or.inr ⟨rfl, hH⟩
    · rintro (hB | ⟨rfl, hH⟩)
      · exact Or.inl hB
      · exact Or.inr ⟨rfl, hH⟩
  have hdual_row : ∀ u : Σ i, α i, y u + 3 * mass y (inNbhd D u) = 1 := by
    intro u
    have hu := congrFun hdual u
    simp only [chLoadMat, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_ofNat] at hu
    have hin_eq : ((adjMat D)ᵀ *ᵥ y) u = mass y (inNbhd D u) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, adjMat, Matrix.of_apply, mass]
      have hin : inNbhd D u = Finset.univ.filter fun v => D.adj v u := by
        ext v; simp [mem_inNbhd]
      rw [hin, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hin_eq] at hu
    exact hu
  have hload_op : StationaryQuadratic.loadMatrix Dop 3 *ᵥ y = fun _ => 1 := by
    ext u
    rw [StationaryQuadratic.loadMatrix_mulVec]
    have hout_eq : outNbhd Dop u = inNbhd D u := by
      ext v; simp [mem_outNbhd, mem_inNbhd, hadj_op]
    unfold StationaryQuadratic.outMass
    rw [hout_eq]
    exact hdual_row u
  have hSC_Bop : B.op.IsStronglyConnected := isStronglyConnected_op hSCB
  have hQ_Bop : GaloisResidual.QFree B.op 3 := qFree_op hQB
  have hNT_Bop : StationaryQuadratic.NoTransitiveTriangle B.op :=
    fun a b c hab hbc hac => hNTB c b a hbc hab hac
  have hQ_Hop : ∀ i, GaloisResidual.QFree (H i).op 3 := fun i => qFree_op (hQH i)
  have hreg_Hop : ∀ i, StationaryQuadratic.IsRegularDigraph (H i).op (d i) := fun i v => by
    have hout : outNbhd (H i).op v = inNbhd (H i) v := by
      ext u; simp only [mem_outNbhd, mem_inNbhd]; rfl
    have hin : inNbhd (H i).op v = outNbhd (H i) v := by
      ext u; simp only [mem_outNbhd, mem_inNbhd]; rfl
    rw [hout, hin]
    exact ⟨(hreg i v).2, (hreg i v).1⟩
  have hcard_Dop : 2 ≤ Fintype.card (Σ i, α i) := by
    rw [Fintype.card_sigma]
    calc 2 ≤ Fintype.card ι := hcardB
      _ = ∑ _i : ι, 1 := by simp
      _ ≤ ∑ i : ι, Fintype.card (α i) := Finset.sum_le_sum fun i _ => Fintype.card_pos
  have hSC_Dop : Dop.IsStronglyConnected :=
    StationaryQuadratic.lex_isStronglyConnected hcardB hSC_Bop (fun i => (H i).op)
  obtain ⟨π, hπ_pos, hπ_sum, hPπ, _⟩ :=
    StationaryQuadratic.exists_weightBiased_stationary hcard_Dop hSC_Dop hy
  have hres := StationaryQuadratic.regularFiber_shortcutFree_base_quadratic_le_one
    hcardB hSC_Bop hQ_Bop hNT_Bop hQ_Hop hreg_Hop hy hload_op hπ_pos hπ_sum hPπ
  have hy_sum : 1 ≤ ∑ v, y v := hres.2.1
  refine ⟨hy_sum, weightedCH_of_dual_sub_ones (fun v => le_of_lt (hy v)) hy_sum ?_⟩
  intro u
  have := hdual_row u
  push_cast
  linarith

/-! ### 5.2 Neon #46 Theorem 5 — Unconditional Kneser–Stationary Closure for ALL 2-Orbit Abelian `QFree(3)` Digraphs -/

/-- Group translation action of an Abelian group `G` on the two coset orbits
`V = (G ⧸ K₀) ⊕ (G ⧸ K₁)`. -/
def twoOrbitShift {G : Type*} [AddCommGroup G] (K₀ K₁ : AddSubgroup G) (g : G) :
    (G ⧸ K₀) ⊕ (G ⧸ K₁) → (G ⧸ K₀) ⊕ (G ⧸ K₁)
  | Sum.inl a => Sum.inl ((g : G ⧸ K₀) + a)
  | Sum.inr b => Sum.inr ((g : G ⧸ K₁) + b)

private lemma twoOrbitShift_add {G : Type*} [AddCommGroup G] (K₀ K₁ : AddSubgroup G)
    (g₁ g₂ : G) (v : (G ⧸ K₀) ⊕ (G ⧸ K₁)) :
    twoOrbitShift K₀ K₁ g₁ (twoOrbitShift K₀ K₁ g₂ v) = twoOrbitShift K₀ K₁ (g₁ + g₂) v := by
  cases v with
  | inl a => simp [twoOrbitShift, QuotientAddGroup.mk_add, add_assoc]
  | inr b => simp [twoOrbitShift, QuotientAddGroup.mk_add, add_assoc]

private lemma twoOrbitShift_zero {G : Type*} [AddCommGroup G] (K₀ K₁ : AddSubgroup G)
    (v : (G ⧸ K₀) ⊕ (G ⧸ K₁)) :
    twoOrbitShift K₀ K₁ 0 v = v := by
  cases v with
  | inl a => simp [twoOrbitShift]
  | inr b => simp [twoOrbitShift]

/-- Translation bijection on `(G ⧸ K₀) ⊕ (G ⧸ K₁)` induced by `g : G`. -/
def twoOrbitShiftEquiv {G : Type*} [AddCommGroup G] (K₀ K₁ : AddSubgroup G) (g : G) :
    ((G ⧸ K₀) ⊕ (G ⧸ K₁)) ≃ ((G ⧸ K₀) ⊕ (G ⧸ K₁)) where
  toFun := twoOrbitShift K₀ K₁ g
  invFun := twoOrbitShift K₀ K₁ (-g)
  left_inv v := by rw [twoOrbitShift_add, neg_add_cancel, twoOrbitShift_zero]
  right_inv v := by rw [twoOrbitShift_add, add_neg_cancel, twoOrbitShift_zero]

/-- `G`-invariance predicate for a two-orbit Abelian digraph on `(G ⧸ K₀) ⊕ (G ⧸ K₁)`. -/
def IsTwoOrbitAbelianDigraph {G : Type*} [AddCommGroup G] (K₀ K₁ : AddSubgroup G)
    (D : Digraph ((G ⧸ K₀) ⊕ (G ⧸ K₁))) : Prop :=
  ∀ (g : G) (u v : (G ⧸ K₀) ⊕ (G ⧸ K₁)),
    D.adj u v → D.adj (twoOrbitShift K₀ K₁ g u) (twoOrbitShift K₀ K₁ g v)

private lemma twoOrbitShift_adj_iff {G : Type*} [AddCommGroup G] {K₀ K₁ : AddSubgroup G}
    {D : Digraph ((G ⧸ K₀) ⊕ (G ⧸ K₁))} (hinv : IsTwoOrbitAbelianDigraph K₀ K₁ D)
    (g : G) (u v : (G ⧸ K₀) ⊕ (G ⧸ K₁)) :
    D.adj (twoOrbitShift K₀ K₁ g u) (twoOrbitShift K₀ K₁ g v) ↔ D.adj u v := by
  constructor
  · intro h
    have hback := hinv (-g) _ _ h
    rwa [twoOrbitShift_add, twoOrbitShift_add, neg_add_cancel, twoOrbitShift_zero,
      twoOrbitShift_zero] at hback
  · exact hinv g u v

/-- Fiberwise preimage cardinality under `QuotientAddGroup.mk : G → G ⧸ K`. -/
private lemma card_preimage_quotientAddGroup {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) (S : Finset (G ⧸ K)) :
    (Finset.univ.filter fun g : G => (g : G ⧸ K) ∈ S).card = S.card * Fintype.card K := by
  let pre : Finset G := Finset.univ.filter fun g : G => (g : G ⧸ K) ∈ S
  have hmaps : ∀ g ∈ pre, (g : G ⧸ K) ∈ S := fun g hg => (Finset.mem_filter.1 hg).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ q ∈ S, (pre.filter fun g : G => (g : G ⧸ K) = q).card = Fintype.card K := by
    intro q hq
    obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective q
    have heq : (pre.filter fun g : G => (g : G ⧸ K) = (g₀ : G ⧸ K)) =
        (Finset.univ : Finset K).image fun k => g₀ + k.1 := by
      ext g
      simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, hgk⟩
        have hmem : -g₀ + g ∈ K := QuotientAddGroup.eq.1 hgk.symm
        exact ⟨⟨-g₀ + g, hmem⟩, add_neg_cancel_left g₀ g⟩
      · rintro ⟨k, rfl⟩
        have hmk : ((g₀ + k.1 : G) : G ⧸ K) = (g₀ : G ⧸ K) := by
          rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff k.1).2 k.2, add_zero]
        exact ⟨hmk.symm ▸ hq, hmk⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ hk
      exact Subtype.ext (add_left_cancel hk)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Every two-orbit Abelian digraph on `(G ⧸ K₀) ⊕ (G ⧸ K₁)` satisfies `IsBiregularTwoBlock`. -/
theorem isBiregularTwoBlock_of_twoOrbitAbelian
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K₀ K₁ : AddSubgroup G) {D : Digraph ((G ⧸ K₀) ⊕ (G ⧸ K₁))}
    (hinv : IsTwoOrbitAbelianDigraph K₀ K₁ D) :
    let V₀ : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let V₁ : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let d₀₀ : ℕ := (outNbhd D (Sum.inl 0) ∩ V₀).card
    let d₁₁ : ℕ := (outNbhd D (Sum.inr 0) ∩ V₁).card
    let d₀₁ : ℕ := (outNbhd D (Sum.inl 0) ∩ V₁).card
    let d₁₀ : ℕ := (outNbhd D (Sum.inr 0) ∩ V₀).card
    StationaryQuadratic.IsBiregularTwoBlock D V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ := by
  intro V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀
  have hmem0 : ∀ v : (G ⧸ K₀) ⊕ (G ⧸ K₁), v ∈ V₀ ↔ ∃ a, v = Sum.inl a := by
    intro v
    simp only [V₀, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  have hmem1 : ∀ v : (G ⧸ K₀) ⊕ (G ⧸ K₁), v ∈ V₁ ↔ ∃ b, v = Sum.inr b := by
    intro v
    simp only [V₁, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨b, h⟩ => ⟨b, h.symm⟩, fun ⟨b, h⟩ => ⟨b, h.symm⟩⟩
  have hshift_V0 : ∀ (g : G) (v : (G ⧸ K₀) ⊕ (G ⧸ K₁)),
      twoOrbitShift K₀ K₁ g v ∈ V₀ ↔ v ∈ V₀ := by
    intro g v; cases v <;> simp [twoOrbitShift, V₀]
  have hshift_V1 : ∀ (g : G) (v : (G ⧸ K₀) ⊕ (G ⧸ K₁)),
      twoOrbitShift K₀ K₁ g v ∈ V₁ ↔ v ∈ V₁ := by
    intro g v; cases v <;> simp [twoOrbitShift, V₁]
  have hout_shift : ∀ (g : G) (u : (G ⧸ K₀) ⊕ (G ⧸ K₁)) (W : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁))),
      (∀ v, twoOrbitShift K₀ K₁ g v ∈ W ↔ v ∈ W) →
      (outNbhd D (twoOrbitShift K₀ K₁ g u) ∩ W).card = (outNbhd D u ∩ W).card := by
    intro g u W hW
    let e := twoOrbitShiftEquiv K₀ K₁ g
    have heq : outNbhd D (e u) ∩ W = (outNbhd D u ∩ W).map e.toEmbedding := by
      ext w
      simp only [Finset.mem_inter, mem_outNbhd, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro ⟨hadj, hwW⟩
        refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
        · have hsh : D.adj (twoOrbitShift K₀ K₁ g u) (twoOrbitShift K₀ K₁ g (e.symm w)) := by
            change D.adj (e u) (e (e.symm w)); rwa [e.apply_symm_apply w]
          exact (twoOrbitShift_adj_iff hinv g u (e.symm w)).1 hsh
        · have hw' : twoOrbitShift K₀ K₁ g (e.symm w) ∈ W := by
            change e (e.symm w) ∈ W; rwa [e.apply_symm_apply w]
          exact (hW (e.symm w)).1 hw'
      · rintro ⟨v, ⟨hadj, hvW⟩, rfl⟩
        exact ⟨(twoOrbitShift_adj_iff hinv g u v).2 hadj, (hW v).2 hvW⟩
    change (outNbhd D (e u) ∩ W).card = (outNbhd D u ∩ W).card
    rw [heq, Finset.card_map]
  have hin_shift : ∀ (g : G) (u : (G ⧸ K₀) ⊕ (G ⧸ K₁)) (W : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁))),
      (∀ v, twoOrbitShift K₀ K₁ g v ∈ W ↔ v ∈ W) →
      (inNbhd D (twoOrbitShift K₀ K₁ g u) ∩ W).card = (inNbhd D u ∩ W).card := by
    intro g u W hW
    let e := twoOrbitShiftEquiv K₀ K₁ g
    have heq : inNbhd D (e u) ∩ W = (inNbhd D u ∩ W).map e.toEmbedding := by
      ext w
      simp only [Finset.mem_inter, mem_inNbhd, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro ⟨hadj, hwW⟩
        refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
        · have hsh : D.adj (twoOrbitShift K₀ K₁ g (e.symm w)) (twoOrbitShift K₀ K₁ g u) := by
            change D.adj (e (e.symm w)) (e u); rwa [e.apply_symm_apply w]
          exact (twoOrbitShift_adj_iff hinv g (e.symm w) u).1 hsh
        · have hw' : twoOrbitShift K₀ K₁ g (e.symm w) ∈ W := by
            change e (e.symm w) ∈ W; rwa [e.apply_symm_apply w]
          exact (hW (e.symm w)).1 hw'
      · rintro ⟨v, ⟨hadj, hvW⟩, rfl⟩
        exact ⟨(twoOrbitShift_adj_iff hinv g v u).2 hadj, (hW v).2 hvW⟩
    change (inNbhd D (e u) ∩ W).card = (inNbhd D u ∩ W).card
    rw [heq, Finset.card_map]
  have hout00 : ∀ v ∈ V₀, (outNbhd D v ∩ V₀).card = d₀₀ := by
    intro v hv
    rcases (hmem0 v).1 hv with ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective a
    simpa [twoOrbitShift] using hout_shift g (Sum.inl 0) V₀ (hshift_V0 g)
  have hout11 : ∀ v ∈ V₁, (outNbhd D v ∩ V₁).card = d₁₁ := by
    intro v hv
    rcases (hmem1 v).1 hv with ⟨b, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective b
    simpa [twoOrbitShift] using hout_shift g (Sum.inr 0) V₁ (hshift_V1 g)
  have hout01 : ∀ v ∈ V₀, (outNbhd D v ∩ V₁).card = d₀₁ := by
    intro v hv
    rcases (hmem0 v).1 hv with ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective a
    simpa [twoOrbitShift] using hout_shift g (Sum.inl 0) V₁ (hshift_V1 g)
  have hout10 : ∀ v ∈ V₁, (outNbhd D v ∩ V₀).card = d₁₀ := by
    intro v hv
    rcases (hmem1 v).1 hv with ⟨b, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective b
    simpa [twoOrbitShift] using hout_shift g (Sum.inr 0) V₀ (hshift_V0 g)
  -- Double counting helper: `∑ u ∈ A, |outNbhd u ∩ B| = ∑ v ∈ B, |inNbhd v ∩ A|`
  have hdbl : ∀ (A B : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁))),
      ∑ u ∈ A, (outNbhd D u ∩ B).card = ∑ v ∈ B, (inNbhd D v ∩ A).card := by
    intro A B
    have hL : ∑ u ∈ A, (outNbhd D u ∩ B).card =
        ∑ u ∈ A, ∑ v ∈ B, if D.adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp [mem_outNbhd, and_comm]
    have hR : ∑ v ∈ B, (inNbhd D v ∩ A).card =
        ∑ v ∈ B, ∑ u ∈ A, if D.adj u v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext u; simp [mem_inNbhd, and_comm]
    rw [hL, hR, Finset.sum_comm]
  have hin00_const : ∀ v ∈ V₀, (inNbhd D v ∩ V₀).card = (inNbhd D (Sum.inl 0) ∩ V₀).card := by
    intro v hv; rcases (hmem0 v).1 hv with ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective a
    simpa [twoOrbitShift] using hin_shift g (Sum.inl 0) V₀ (hshift_V0 g)
  have hin11_const : ∀ v ∈ V₁, (inNbhd D v ∩ V₁).card = (inNbhd D (Sum.inr 0) ∩ V₁).card := by
    intro v hv; rcases (hmem1 v).1 hv with ⟨b, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective b
    simpa [twoOrbitShift] using hin_shift g (Sum.inr 0) V₁ (hshift_V1 g)
  have hin01_const : ∀ v ∈ V₁, (inNbhd D v ∩ V₀).card = (inNbhd D (Sum.inr 0) ∩ V₀).card := by
    intro v hv; rcases (hmem1 v).1 hv with ⟨b, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective b
    simpa [twoOrbitShift] using hin_shift g (Sum.inr 0) V₀ (hshift_V0 g)
  have hin10_const : ∀ v ∈ V₀, (inNbhd D v ∩ V₁).card = (inNbhd D (Sum.inl 0) ∩ V₁).card := by
    intro v hv; rcases (hmem0 v).1 hv with ⟨a, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective a
    simpa [twoOrbitShift] using hin_shift g (Sum.inl 0) V₁ (hshift_V1 g)
  have hne0 : V₀.Nonempty := ⟨Sum.inl 0, (hmem0 _).2 ⟨0, rfl⟩⟩
  have hne1 : V₁.Nonempty := ⟨Sum.inr 0, (hmem1 _).2 ⟨0, rfl⟩⟩
  have hin00 : ∀ v ∈ V₀, (inNbhd D v ∩ V₀).card = d₀₀ := by
    have hsum := hdbl V₀ V₀
    rw [Finset.sum_congr rfl hout00, Finset.sum_congr rfl hin00_const,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
    have heq := Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 hne0) hsum.symm
    intro v hv; rw [hin00_const v hv, heq]
  have hin11 : ∀ v ∈ V₁, (inNbhd D v ∩ V₁).card = d₁₁ := by
    have hsum := hdbl V₁ V₁
    rw [Finset.sum_congr rfl hout11, Finset.sum_congr rfl hin11_const,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
    have heq := Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 hne1) hsum.symm
    intro v hv; rw [hin11_const v hv, heq]
  have hin01 : ∀ v ∈ V₁, (inNbhd D v ∩ V₀).card * V₁.card = d₀₁ * V₀.card := by
    have hsum := hdbl V₀ V₁
    rw [Finset.sum_congr rfl hout01, Finset.sum_congr rfl hin01_const,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
    intro v hv; rw [hin01_const v hv, mul_comm _ V₁.card, ← hsum, mul_comm]
  have hin10 : ∀ v ∈ V₀, (inNbhd D v ∩ V₁).card * V₀.card = d₁₀ * V₁.card := by
    have hsum := hdbl V₁ V₀
    rw [Finset.sum_congr rfl hout10, Finset.sum_congr rfl hin10_const,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum
    intro v hv; rw [hin10_const v hv, mul_comm _ V₀.card, ← hsum, mul_comm]
  refine ⟨?_, ?_, hne0, hne1, hout00, hin00, hout11, hin11, hout01, hout10, hin01, hin10⟩
  · rw [Finset.disjoint_left]; intro v hv0 hv1
    rcases (hmem0 v).1 hv0 with ⟨a, rfl⟩
    rcases (hmem1 _).1 hv1 with ⟨b, h⟩
    cases h
  · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true, hmem0, hmem1]
    cases v with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩

/-- **Unconditional Exact `WeightedCH D 3` for ALL Two-Orbit Abelian `QFree(3)` Digraphs**
(zero strong connectivity, zero `M x = 1` assumption). -/
theorem twoOrbit_abelian_weighted_ch3
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K₀ K₁ : AddSubgroup G) {D : Digraph ((G ⧸ K₀) ⊕ (G ⧸ K₁))}
    (hinv : IsTwoOrbitAbelianDigraph K₀ K₁ D) (hQ : GaloisResidual.QFree D 3) :
    WeightedCH D 3 :=
  biregular_twoBlock_weighted_ch3 hQ (isBiregularTwoBlock_of_twoOrbitAbelian K₀ K₁ hinv)

/-- **Neon #46 Kneser Density-Slack Lemma (`AdditiveStructure.kneser_add` × `abelian_cayley_girth_outDeg_bound_via_kneser`):**
For any strongly connected two-orbit Abelian `QFree(3)` digraph `D` on `(G ⧸ K₀) ⊕ (G ⧸ K₁)`,
lifting the cross-orbit adjacency sets to `G` and applying Kneser's Addition Theorem
(`DATG.Core.AdditiveStructure.kneser_add`) to `U = S₀₁ + S₁₀` yields stabilizer index `k ≥ 2` and
coset counts `r₁, r₂ ≥ 1` with `r₁ + r₂ ≤ k` such that:
- `p₀₁ ≤ r₁ / k` and `p₁₀ ≤ r₂ / k`;
- `a₀, a₁ ≥ 3 * (r₁ + r₂) / k - 2 - 1 / k` and `0 ≤ a₀, 0 ≤ a₁`. -/
theorem twoOrbit_abelian_kneser_density_slack
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K₀ K₁ : AddSubgroup G) {D : Digraph ((G ⧸ K₀) ⊕ (G ⧸ K₁))}
    (hinv : IsTwoOrbitAbelianDigraph K₀ K₁ D)
    (hSC : D.IsStronglyConnected) (hQ : GaloisResidual.QFree D 3) :
    let V₀ : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let V₁ : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    let d₀₀ : ℕ := (outNbhd D (Sum.inl 0) ∩ V₀).card
    let d₁₁ : ℕ := (outNbhd D (Sum.inr 0) ∩ V₁).card
    let d₀₁ : ℕ := (outNbhd D (Sum.inl 0) ∩ V₁).card
    let d₁₀ : ℕ := (outNbhd D (Sum.inr 0) ∩ V₀).card
    let a₀ := StationaryQuadratic.twoBlockA V₀ d₀₀
    let a₁ := StationaryQuadratic.twoBlockB V₁ d₁₁
    let p₀₁ := StationaryQuadratic.twoBlockP V₁ d₀₁
    let p₁₀ := StationaryQuadratic.twoBlockQ V₀ d₁₀
    0 ≤ a₀ ∧ 0 ≤ a₁ ∧ p₀₁ + p₁₀ ≤ 1 ∧
    ∃ k r₁ r₂ : ℕ, 2 ≤ k ∧ 1 ≤ r₁ ∧ 1 ≤ r₂ ∧ r₁ + r₂ ≤ k ∧
      p₀₁ ≤ (r₁ : ℝ) / (k : ℝ) ∧ p₁₀ ≤ (r₂ : ℝ) / (k : ℝ) ∧
      3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) ≤ a₀ ∧
      3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) ≤ a₁ := by
  intro V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀ a₀ a₁ p₀₁ p₁₀
  have hB := isBiregularTwoBlock_of_twoOrbitAbelian K₀ K₁ hinv
  obtain ⟨ha₀_nn, ha₁_nn, he_nn, _⟩ :=
    StationaryQuadratic.biregular_twoBlock_secondNbhd_product_bound hQ hB
  obtain ⟨hd₀₁_pos, hd₁₀_pos⟩ := hB.pos_cross_degrees_of_strong hSC
  have hV₀_card : V₀.card = Fintype.card (G ⧸ K₀) := by simp [V₀]
  have hV₁_card : V₁.card = Fintype.card (G ⧸ K₁) := by simp [V₁]
  have hG_K0 : Fintype.card G = V₀.card * Fintype.card K₀ := by
    have h := card_preimage_quotientAddGroup K₀ (Finset.univ : Finset (G ⧸ K₀))
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at h
    rw [hV₀_card]; exact h
  have hG_K1 : Fintype.card G = V₁.card * Fintype.card K₁ := by
    have h := card_preimage_quotientAddGroup K₁ (Finset.univ : Finset (G ⧸ K₁))
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at h
    rw [hV₁_card]; exact h
  -- Lift the four adjacency slices to `G`
  let S₀₁ : Finset G := Finset.univ.filter fun g => D.adj (Sum.inl 0) (Sum.inr (g : G ⧸ K₁))
  let S₁₀ : Finset G := Finset.univ.filter fun g => D.adj (Sum.inr 0) (Sum.inl (g : G ⧸ K₀))
  let S₀₀ : Finset G := Finset.univ.filter fun g => D.adj (Sum.inl 0) (Sum.inl (g : G ⧸ K₀))
  let S₁₁ : Finset G := Finset.univ.filter fun g => D.adj (Sum.inr 0) (Sum.inr (g : G ⧸ K₁))
  have hS₀₁_card : S₀₁.card = d₀₁ * Fintype.card K₁ := by
    let Q₀₁ : Finset (G ⧸ K₁) := Finset.univ.filter fun b => D.adj (Sum.inl 0) (Sum.inr b)
    have hQcard : Q₀₁.card = d₀₁ := by
      have heq : outNbhd D (Sum.inl 0) ∩ V₁ = Q₀₁.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext v; cases v <;> simp [V₁, Q₀₁, mem_outNbhd]
      rw [show d₀₁ = (outNbhd D (Sum.inl 0) ∩ V₁).card from rfl, heq, Finset.card_map]
    have hpre : S₀₁ = Finset.univ.filter fun g : G => (g : G ⧸ K₁) ∈ Q₀₁ := by
      ext g; simp [S₀₁, Q₀₁]
    rw [hpre, card_preimage_quotientAddGroup K₁ Q₀₁, hQcard]
  have hS₁₀_card : S₁₀.card = d₁₀ * Fintype.card K₀ := by
    let Q₁₀ : Finset (G ⧸ K₀) := Finset.univ.filter fun a => D.adj (Sum.inr 0) (Sum.inl a)
    have hQcard : Q₁₀.card = d₁₀ := by
      have heq : outNbhd D (Sum.inr 0) ∩ V₀ = Q₁₀.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext v; cases v <;> simp [V₀, Q₁₀, mem_outNbhd]
      rw [show d₁₀ = (outNbhd D (Sum.inr 0) ∩ V₀).card from rfl, heq, Finset.card_map]
    have hpre : S₁₀ = Finset.univ.filter fun g : G => (g : G ⧸ K₀) ∈ Q₁₀ := by
      ext g; simp [S₁₀, Q₁₀]
    rw [hpre, card_preimage_quotientAddGroup K₀ Q₁₀, hQcard]
  have hS₀₀_card : S₀₀.card = d₀₀ * Fintype.card K₀ := by
    let Q₀₀ : Finset (G ⧸ K₀) := Finset.univ.filter fun a => D.adj (Sum.inl 0) (Sum.inl a)
    have hQcard : Q₀₀.card = d₀₀ := by
      have heq : outNbhd D (Sum.inl 0) ∩ V₀ = Q₀₀.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext v; cases v <;> simp [V₀, Q₀₀, mem_outNbhd]
      rw [show d₀₀ = (outNbhd D (Sum.inl 0) ∩ V₀).card from rfl, heq, Finset.card_map]
    have hpre : S₀₀ = Finset.univ.filter fun g : G => (g : G ⧸ K₀) ∈ Q₀₀ := by
      ext g; simp [S₀₀, Q₀₀]
    rw [hpre, card_preimage_quotientAddGroup K₀ Q₀₀, hQcard]
  have hS₁₁_card : S₁₁.card = d₁₁ * Fintype.card K₁ := by
    let Q₁₁ : Finset (G ⧸ K₁) := Finset.univ.filter fun b => D.adj (Sum.inr 0) (Sum.inr b)
    have hQcard : Q₁₁.card = d₁₁ := by
      have heq : outNbhd D (Sum.inr 0) ∩ V₁ = Q₁₁.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext v; cases v <;> simp [V₁, Q₁₁, mem_outNbhd]
      rw [show d₁₁ = (outNbhd D (Sum.inr 0) ∩ V₁).card from rfl, heq, Finset.card_map]
    have hpre : S₁₁ = Finset.univ.filter fun g : G => (g : G ⧸ K₁) ∈ Q₁₁ := by
      ext g; simp [S₁₁, Q₁₁]
    rw [hpre, card_preimage_quotientAddGroup K₁ Q₁₁, hQcard]
  have hK0_pos : 0 < Fintype.card K₀ := Fintype.card_pos_iff.mpr ⟨⟨0, K₀.zero_mem⟩⟩
  have hK1_pos : 0 < Fintype.card K₁ := Fintype.card_pos_iff.mpr ⟨⟨0, K₁.zero_mem⟩⟩
  have hS₀₁_ne : S₀₁.Nonempty := Finset.card_pos.1 (by rw [hS₀₁_card]; exact Nat.mul_pos hd₀₁_pos hK1_pos)
  have hS₁₀_ne : S₁₀.Nonempty := Finset.card_pos.1 (by rw [hS₁₀_card]; exact Nat.mul_pos hd₁₀_pos hK0_pos)
  let U : Finset G := S₀₁ + S₁₀
  have hU_ne : U.Nonempty := hS₀₁_ne.add hS₁₀_ne
  -- `K₀, K₁ ≤ stab S₀₁ ≤ stab U`
  have hK0_le_stab : K₀ ≤ AdditiveStructure.stab U := by
    refine le_trans ?_ (AdditiveStructure.stab_le_stab_add_right S₀₁ S₁₀)
    intro k hk
    refine AdditiveStructure.mem_stab_iff_forall_mem.2 fun g hg => ?_
    have hadj : D.adj (Sum.inl 0) (Sum.inr (g : G ⧸ K₁)) := (Finset.mem_filter.1 hg).2
    have hsh := hinv k _ _ hadj
    simp only [twoOrbitShift, (QuotientAddGroup.eq_zero_iff k).2 hk, zero_add,
      ← QuotientAddGroup.mk_add] at hsh
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsh⟩
  have hK1_le_stab : K₁ ≤ AdditiveStructure.stab U := by
    refine le_trans ?_ (AdditiveStructure.stab_le_stab_add_right S₀₁ S₁₀)
    intro k hk
    refine AdditiveStructure.mem_stab_iff_forall_mem.2 fun g hg => ?_
    have hadj : D.adj (Sum.inl 0) (Sum.inr (g : G ⧸ K₁)) := (Finset.mem_filter.1 hg).2
    have hmk : ((k + g : G) : G ⧸ K₁) = (g : G ⧸ K₁) := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff k).2 hk, zero_add]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmk.symm ▸ hadj⟩
  -- `0 ∉ U` (no 2-cycles) and `Disjoint S₀₀ (-U)`, `Disjoint S₁₁ (-U)` (no 3-cycles)
  have h0_not_U : (0 : G) ∉ U := by
    intro h0
    rcases Finset.mem_add.1 h0 with ⟨g₁, hg₁, g₂, hg₂, hsum0⟩
    have h1 : D.adj (Sum.inl 0) (Sum.inr (g₁ : G ⧸ K₁)) := (Finset.mem_filter.1 hg₁).2
    have h2 : D.adj (Sum.inr 0) (Sum.inl (g₂ : G ⧸ K₀)) := (Finset.mem_filter.1 hg₂).2
    have h2' := hinv g₁ _ _ h2
    simp only [twoOrbitShift, add_zero, ← QuotientAddGroup.mk_add, hsum0,
      QuotientAddGroup.mk_zero] at h2'
    exact hQ 2 (by omega) (by omega) ⟨Sum.inl 0, ⟨Sum.inr (g₁ : G ⧸ K₁), h1, ⟨Sum.inl 0, h2', rfl⟩⟩⟩
  have hdisj_S00 : Disjoint S₀₀ (-U) := by
    rw [Finset.disjoint_left]
    intro g₀ hg₀ hgneg
    have hneg_mem : -g₀ ∈ U := by simpa using hgneg
    rcases Finset.mem_add.1 hneg_mem with ⟨g₁, hg₁, g₂, hg₂, hsum_neg⟩
    have hsum0 : g₀ + g₁ + g₂ = 0 := by
      calc g₀ + g₁ + g₂ = g₀ + (g₁ + g₂) := add_assoc _ _ _
        _ = g₀ + (-g₀) := by rw [hsum_neg]
        _ = 0 := add_neg_cancel _
    have h0 : D.adj (Sum.inl 0) (Sum.inl (g₀ : G ⧸ K₀)) := (Finset.mem_filter.1 hg₀).2
    have h1 := hinv g₀ _ _ (Finset.mem_filter.1 hg₁).2
    have h2 := hinv (g₀ + g₁) _ _ (Finset.mem_filter.1 hg₂).2
    simp only [twoOrbitShift, add_zero, ← QuotientAddGroup.mk_add] at h1 h2
    rw [hsum0, QuotientAddGroup.mk_zero] at h2
    exact hQ 3 (by omega) (le_refl 3)
      ⟨Sum.inl 0, ⟨Sum.inl (g₀ : G ⧸ K₀), h0, ⟨Sum.inr ((g₀ + g₁ : G) : G ⧸ K₁), h1, ⟨Sum.inl 0, h2, rfl⟩⟩⟩⟩
  have hdisj_S11 : Disjoint S₁₁ (-U) := by
    rw [Finset.disjoint_left]
    intro g₁ hg₁ hgneg
    have hneg_mem : -g₁ ∈ U := by simpa using hgneg
    rcases Finset.mem_add.1 hneg_mem with ⟨a, ha, b, hb, hsum_neg⟩
    have hsum0 : g₁ + b + a = 0 := by
      calc g₁ + b + a = g₁ + (a + b) := by abel
        _ = g₁ + (-g₁) := by rw [hsum_neg]
        _ = 0 := add_neg_cancel _
    have h0 : D.adj (Sum.inr 0) (Sum.inr (g₁ : G ⧸ K₁)) := (Finset.mem_filter.1 hg₁).2
    have h1 := hinv g₁ _ _ (Finset.mem_filter.1 hb).2
    have h2 := hinv (g₁ + b) _ _ (Finset.mem_filter.1 ha).2
    simp only [twoOrbitShift, add_zero, ← QuotientAddGroup.mk_add] at h1 h2
    rw [hsum0, QuotientAddGroup.mk_zero] at h2
    exact hQ 3 (by omega) (le_refl 3)
      ⟨Sum.inr 0, ⟨Sum.inr (g₁ : G ⧸ K₁), h0, ⟨Sum.inl ((g₁ + b : G) : G ⧸ K₀), h1, ⟨Sum.inr 0, h2, rfl⟩⟩⟩⟩
  -- Stabilizer `Hsub = stab U` and finite set `Hfin = stabFinset U`
  let Hsub : AddSubgroup G := AdditiveStructure.stab U
  let Hfin : Finset G := AdditiveStructure.stabFinset U
  have hH_pos : 1 ≤ Hfin.card := AdditiveStructure.stabFinset_card_pos hU_ne
  have hH_dvd_G : Hfin.card ∣ Fintype.card G := by
    have hle : Hsub ≤ AdditiveStructure.stab (Finset.univ : Finset G) := fun _ _ => by
      simp [AdditiveStructure.stab]
    have h := AdditiveStructure.card_subgroup_dvd_card_of_le_stab (AdditiveStructure.stab_finite hU_ne) hle
    simpa [Hfin, AdditiveStructure.stabFinset, hU_ne, Finset.card_univ] using h
  have hH_dvd_U : Hfin.card ∣ U.card := AdditiveStructure.card_stabFinset_dvd_card hU_ne
  have hH_dvd_S01 : Hfin.card ∣ (S₀₁ + Hfin).card := by
    have hle : Hsub ≤ AdditiveStructure.stab (S₀₁ + Hfin) := by
      intro h hh
      refine AdditiveStructure.mem_stab_iff_forall_mem.2 fun x hx => ?_
      rcases Finset.mem_add.1 hx with ⟨s, hs, h', hh', rfl⟩
      refine Finset.mem_add.2 ⟨s, hs, h + h',
        (AdditiveStructure.mem_stabFinset hU_ne).2 (Hsub.add_mem hh ((AdditiveStructure.mem_stabFinset hU_ne).1 hh')),
        by abel⟩
    have h := AdditiveStructure.card_subgroup_dvd_card_of_le_stab (AdditiveStructure.stab_finite hU_ne) hle
    simpa [Hfin, AdditiveStructure.stabFinset, hU_ne] using h
  have hH_dvd_S10 : Hfin.card ∣ (S₁₀ + Hfin).card := by
    have hle : Hsub ≤ AdditiveStructure.stab (S₁₀ + Hfin) := by
      intro h hh
      refine AdditiveStructure.mem_stab_iff_forall_mem.2 fun x hx => ?_
      rcases Finset.mem_add.1 hx with ⟨s, hs, h', hh', rfl⟩
      refine Finset.mem_add.2 ⟨s, hs, h + h',
        (AdditiveStructure.mem_stabFinset hU_ne).2 (Hsub.add_mem hh ((AdditiveStructure.mem_stabFinset hU_ne).1 hh')),
        by abel⟩
    have h := AdditiveStructure.card_subgroup_dvd_card_of_le_stab (AdditiveStructure.stab_finite hU_ne) hle
    simpa [Hfin, AdditiveStructure.stabFinset, hU_ne] using h
  let k : ℕ := Fintype.card G / Hfin.card
  let r₁ : ℕ := (S₀₁ + Hfin).card / Hfin.card
  let r₂ : ℕ := (S₁₀ + Hfin).card / Hfin.card
  let r : ℕ := U.card / Hfin.card
  have hk_mul : k * Hfin.card = Fintype.card G := Nat.div_mul_cancel hH_dvd_G
  have hr₁_mul : r₁ * Hfin.card = (S₀₁ + Hfin).card := Nat.div_mul_cancel hH_dvd_S01
  have hr₂_mul : r₂ * Hfin.card = (S₁₀ + Hfin).card := Nat.div_mul_cancel hH_dvd_S10
  have hr_mul : r * Hfin.card = U.card := Nat.div_mul_cancel hH_dvd_U
  -- Apply **Kneser's Addition Theorem (`AdditiveStructure.kneser_add`)** to `U = S₀₁ + S₁₀`!
  have hknes : (S₀₁ + Hfin).card + (S₁₀ + Hfin).card ≤ U.card + Hfin.card :=
    AdditiveStructure.kneser_add hS₀₁_ne hS₁₀_ne
  have hr_knes : r₁ + r₂ ≤ r + 1 := by
    have h1 : (r₁ + r₂) * Hfin.card ≤ (r + 1) * Hfin.card := by
      rw [add_mul, add_mul, one_mul, hr₁_mul, hr₂_mul, hr_mul]; exact hknes
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  -- `Disjoint Hfin (-U)`, hence `1 + r ≤ k` and `2 ≤ k`
  have hdisj_HU : Disjoint Hfin (-U) := by
    rw [Finset.disjoint_left]
    intro h hh hneg
    have hnegU : -h ∈ U := by simpa using hneg
    have hstab : h ∈ Hsub := (AdditiveStructure.mem_stabFinset hU_ne).1 hh
    have h0U : (0 : G) ∈ U := by
      have := (AdditiveStructure.mem_stab_iff_forall_mem.1 hstab) hnegU
      simpa using this
    exact h0_not_U h0U
  have hr_pos : 1 ≤ r := by
    have hpos : 0 < U.card := Finset.card_pos.2 hU_ne
    by_contra h0
    have hr0 : r = 0 := Nat.lt_one_iff.1 (Nat.not_le.1 h0)
    rw [hr0, zero_mul] at hr_mul; omega
  have hr₁_pos : 1 ≤ r₁ := by
    have hpos : 0 < (S₀₁ + Hfin).card := Finset.card_pos.2 (hS₀₁_ne.add (AdditiveStructure.stabFinset_nonempty hU_ne))
    by_contra h0
    have hr0 : r₁ = 0 := Nat.lt_one_iff.1 (Nat.not_le.1 h0)
    rw [hr0, zero_mul] at hr₁_mul; omega
  have hr₂_pos : 1 ≤ r₂ := by
    have hpos : 0 < (S₁₀ + Hfin).card := Finset.card_pos.2 (hS₁₀_ne.add (AdditiveStructure.stabFinset_nonempty hU_ne))
    by_contra h0
    have hr0 : r₂ = 0 := Nat.lt_one_iff.1 (Nat.not_le.1 h0)
    rw [hr0, zero_mul] at hr₂_mul; omega
  have hHU_le_G : (1 + r) * Hfin.card ≤ k * Hfin.card := by
    have hle := Finset.card_le_univ (Hfin ∪ (-U))
    rw [Finset.card_union_of_disjoint hdisj_HU, Finset.card_neg, ← hk_mul, ← hr_mul] at hle
    linarith
  have h1r_le_k : 1 + r ≤ k := Nat.le_of_mul_le_mul_right hHU_le_G (by omega)
  have hk_ge2 : 2 ≤ k := by omega
  have hr12_le_k : r₁ + r₂ ≤ k := by omega
  -- Internal `H`-coset Hamidoune/Kneser bound on `S₀₀ ∩ Hfin` and `S₁₁ ∩ Hfin`
  have hH_card_eq : Hfin.card = Fintype.card Hsub := by
    have heq : Hfin = (Finset.univ : Finset Hsub).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext g
      simp only [Hfin, AdditiveStructure.mem_stabFinset hU_ne, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun hg => ⟨⟨g, hg⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
    rw [heq, Finset.card_map, Finset.card_univ]
  have hS00_H_bound : 3 * (S₀₀ ∩ Hfin).card + Fintype.card K₀ ≤ Hfin.card := by
    let K₀H : AddSubgroup Hsub :=
      { carrier := {x : Hsub | x.1 ∈ K₀}
        zero_mem' := K₀.zero_mem
        add_mem' := fun hx hy => K₀.add_mem hx hy
        neg_mem' := fun hx => K₀.neg_mem hx }
    let S₀₀H : Finset (Hsub ⧸ K₀H) :=
      ((Finset.univ : Finset Hsub).filter fun h => h.1 ∈ S₀₀).image (QuotientAddGroup.mk)
    have hreach_nsmul : ∀ (m : ℕ) (q : Hsub ⧸ K₀H), q ∈ m • S₀₀H →
        ∃ h : Hsub, (h : Hsub ⧸ K₀H) = q ∧ ReachIn D m (Sum.inl 0) (Sum.inl (h.1 : G ⧸ K₀)) := by
      intro m
      induction m with
      | zero =>
        intro q hq
        rw [zero_nsmul, Finset.mem_zero] at hq
        exact ⟨0, hq.symm, rfl⟩
      | succ m ih =>
        intro q hq
        rw [succ_nsmul] at hq
        rcases Finset.mem_add.1 hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
        obtain ⟨h₁, rfl, hr₁⟩ := ih q₁ hq₁
        rcases Finset.mem_image.1 hq₂ with ⟨h₂, hh₂, rfl⟩
        have hh₂S : h₂.1 ∈ S₀₀ := (Finset.mem_filter.1 hh₂).2
        have hadj : D.adj (Sum.inl 0) (Sum.inl (h₂.1 : G ⧸ K₀)) := (Finset.mem_filter.1 hh₂S).2
        have hadj' := hinv h₁.1 _ _ hadj
        simp only [twoOrbitShift, add_zero, ← QuotientAddGroup.mk_add] at hadj'
        have hsnoc : ∀ (t : ℕ) (a b c : (G ⧸ K₀) ⊕ (G ⧸ K₁)),
            ReachIn D t a b → D.adj b c → ReachIn D (t + 1) a c := by
          intro t
          induction t with
          | zero => intro a b c hab hbc; change a = b at hab; subst hab; exact ⟨c, hbc, rfl⟩
          | succ t iht => rintro a b c ⟨x, hax, hxb⟩ hbc; exact ⟨x, hax, iht x b c hxb hbc⟩
        exact ⟨h₁ + h₂, by rw [QuotientAddGroup.mk_add], hsnoc m _ _ _ hr₁ hadj'⟩
    have hQ_S00H : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → (0 : Hsub ⧸ K₀H) ∉ m • S₀₀H := by
      intro m hm1 hm3 h0
      obtain ⟨h, hh0, hreach⟩ := hreach_nsmul m 0 h0
      have hhK : h.1 ∈ K₀ := (QuotientAddGroup.eq_zero_iff h).1 hh0
      rw [(QuotientAddGroup.eq_zero_iff h.1).2 hhK] at hreach
      exact hQ m hm1 hm3 ⟨Sum.inl 0, hreach⟩
    have hham := AdditiveStructure.abelian_cayley_girth_outDeg_bound_via_kneser S₀₀H (by omega : 2 ≤ 3) hQ_S00H
    have hK0H_eq : Fintype.card K₀H = Fintype.card K₀ := by
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hK0_le_stab y.2⟩, y.2⟩
          left_inv := fun x => by cases x; rfl
          right_inv := fun y => by cases y; rfl }
    have hpre_H : (Finset.univ.filter fun h : Hsub => (h : Hsub ⧸ K₀H) ∈ S₀₀H).card =
        (S₀₀ ∩ Hfin).card := by
      have heq : (S₀₀ ∩ Hfin) =
          (Finset.univ.filter fun h : Hsub => (h : Hsub ⧸ K₀H) ∈ S₀₀H).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext g
        simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Hfin, AdditiveStructure.mem_stabFinset hU_ne]
        constructor
        · rintro ⟨hgS, hgH⟩
          exact ⟨⟨g, hgH⟩, Finset.mem_image.2 ⟨⟨g, hgH⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgS⟩, rfl⟩, rfl⟩
        · rintro ⟨h, hhimg, rfl⟩
          rcases Finset.mem_image.1 hhimg with ⟨h', hh', hmk⟩
          have hdiffH : -h' + h ∈ K₀H := QuotientAddGroup.eq.1 hmk
          have hdiff : -h'.1 + h.1 ∈ K₀ := hdiffH
          have hadj' : D.adj (Sum.inl 0) (Sum.inl (h'.1 : G ⧸ K₀)) :=
            (Finset.mem_filter.1 (Finset.mem_filter.1 hh').2).2
          have hmkG : (h.1 : G ⧸ K₀) = (h'.1 : G ⧸ K₀) :=
            (QuotientAddGroup.eq.2 hdiff).symm
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmkG.symm ▸ hadj'⟩, h.2⟩
      rw [heq, Finset.card_map]
    have hS00H_mul := card_preimage_quotientAddGroup K₀H S₀₀H
    have hH_mul := card_preimage_quotientAddGroup K₀H (Finset.univ : Finset (Hsub ⧸ K₀H))
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hH_mul
    rw [hpre_H, hK0H_eq] at hS00H_mul
    rw [hK0H_eq, ← hH_card_eq] at hH_mul
    have hmul := Nat.mul_le_mul_right (Fintype.card K₀) hham
    rw [add_mul, one_mul, mul_assoc, ← hS00H_mul, ← hH_mul] at hmul
    exact hmul
  have hS11_H_bound : 3 * (S₁₁ ∩ Hfin).card + Fintype.card K₁ ≤ Hfin.card := by
    let K₁H : AddSubgroup Hsub :=
      { carrier := {x : Hsub | x.1 ∈ K₁}
        zero_mem' := K₁.zero_mem
        add_mem' := fun hx hy => K₁.add_mem hx hy
        neg_mem' := fun hx => K₁.neg_mem hx }
    let S₁₁H : Finset (Hsub ⧸ K₁H) :=
      ((Finset.univ : Finset Hsub).filter fun h => h.1 ∈ S₁₁).image (QuotientAddGroup.mk)
    have hreach_nsmul : ∀ (m : ℕ) (q : Hsub ⧸ K₁H), q ∈ m • S₁₁H →
        ∃ h : Hsub, (h : Hsub ⧸ K₁H) = q ∧ ReachIn D m (Sum.inr 0) (Sum.inr (h.1 : G ⧸ K₁)) := by
      intro m
      induction m with
      | zero =>
        intro q hq
        rw [zero_nsmul, Finset.mem_zero] at hq
        exact ⟨0, hq.symm, rfl⟩
      | succ m ih =>
        intro q hq
        rw [succ_nsmul] at hq
        rcases Finset.mem_add.1 hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
        obtain ⟨h₁, rfl, hr₁⟩ := ih q₁ hq₁
        rcases Finset.mem_image.1 hq₂ with ⟨h₂, hh₂, rfl⟩
        have hh₂S : h₂.1 ∈ S₁₁ := (Finset.mem_filter.1 hh₂).2
        have hadj : D.adj (Sum.inr 0) (Sum.inr (h₂.1 : G ⧸ K₁)) := (Finset.mem_filter.1 hh₂S).2
        have hadj' := hinv h₁.1 _ _ hadj
        simp only [twoOrbitShift, add_zero, ← QuotientAddGroup.mk_add] at hadj'
        have hsnoc : ∀ (t : ℕ) (a b c : (G ⧸ K₀) ⊕ (G ⧸ K₁)),
            ReachIn D t a b → D.adj b c → ReachIn D (t + 1) a c := by
          intro t
          induction t with
          | zero => intro a b c hab hbc; change a = b at hab; subst hab; exact ⟨c, hbc, rfl⟩
          | succ t iht => rintro a b c ⟨x, hax, hxb⟩ hbc; exact ⟨x, hax, iht x b c hxb hbc⟩
        exact ⟨h₁ + h₂, by rw [QuotientAddGroup.mk_add], hsnoc m _ _ _ hr₁ hadj'⟩
    have hQ_S11H : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → (0 : Hsub ⧸ K₁H) ∉ m • S₁₁H := by
      intro m hm1 hm3 h0
      obtain ⟨h, hh0, hreach⟩ := hreach_nsmul m 0 h0
      have hhK : h.1 ∈ K₁ := (QuotientAddGroup.eq_zero_iff h).1 hh0
      rw [(QuotientAddGroup.eq_zero_iff h.1).2 hhK] at hreach
      exact hQ m hm1 hm3 ⟨Sum.inr 0, hreach⟩
    have hham := AdditiveStructure.abelian_cayley_girth_outDeg_bound_via_kneser S₁₁H (by omega : 2 ≤ 3) hQ_S11H
    have hK1H_eq : Fintype.card K₁H = Fintype.card K₁ := by
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hK1_le_stab y.2⟩, y.2⟩
          left_inv := fun x => by cases x; rfl
          right_inv := fun y => by cases y; rfl }
    have hpre_H : (Finset.univ.filter fun h : Hsub => (h : Hsub ⧸ K₁H) ∈ S₁₁H).card =
        (S₁₁ ∩ Hfin).card := by
      have heq : (S₁₁ ∩ Hfin) =
          (Finset.univ.filter fun h : Hsub => (h : Hsub ⧸ K₁H) ∈ S₁₁H).map
            ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext g
        simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Hfin, AdditiveStructure.mem_stabFinset hU_ne]
        constructor
        · rintro ⟨hgS, hgH⟩
          exact ⟨⟨g, hgH⟩, Finset.mem_image.2 ⟨⟨g, hgH⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgS⟩, rfl⟩, rfl⟩
        · rintro ⟨h, hhimg, rfl⟩
          rcases Finset.mem_image.1 hhimg with ⟨h', hh', hmk⟩
          have hdiffH : -h' + h ∈ K₁H := QuotientAddGroup.eq.1 hmk
          have hdiff : -h'.1 + h.1 ∈ K₁ := hdiffH
          have hadj' : D.adj (Sum.inr 0) (Sum.inr (h'.1 : G ⧸ K₁)) :=
            (Finset.mem_filter.1 (Finset.mem_filter.1 hh').2).2
          have hmkG : (h.1 : G ⧸ K₁) = (h'.1 : G ⧸ K₁) :=
            (QuotientAddGroup.eq.2 hdiff).symm
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmkG.symm ▸ hadj'⟩, h.2⟩
      rw [heq, Finset.card_map]
    have hS11H_mul := card_preimage_quotientAddGroup K₁H S₁₁H
    have hH_mul := card_preimage_quotientAddGroup K₁H (Finset.univ : Finset (Hsub ⧸ K₁H))
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hH_mul
    rw [hpre_H, hK1H_eq] at hS11H_mul
    rw [hK1H_eq, ← hH_card_eq] at hH_mul
    have hmul := Nat.mul_le_mul_right (Fintype.card K₁) hham
    rw [add_mul, one_mul, mul_assoc, ← hS11H_mul, ← hH_mul] at hmul
    exact hmul
  -- Combine inside `Hfin` and outside `Hfin ∪ (-U)` to deduce `a₀, a₁ ≥ 3(r₁+r₂)/k - 2 - 1/k`
  have hS00_out : (S₀₀ \ Hfin).card ≤ (k - (r₁ + r₂)) * Hfin.card := by
    have hsub : S₀₀ \ Hfin ⊆ Finset.univ \ (Hfin ∪ (-U)) := by
      intro g hg
      rcases Finset.mem_sdiff.1 hg with ⟨hgS, hgNH⟩
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ g, ?_⟩
      rw [Finset.mem_union]; rintro (hH | hnegU)
      · exact hgNH hH
      · exact Finset.disjoint_left.1 hdisj_S00 hgS hnegU
    have hle := Finset.card_le_card hsub
    have hR : (Finset.univ \ (Hfin ∪ (-U))).card = (k - (1 + r)) * Hfin.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_union_of_disjoint hdisj_HU, Finset.card_neg, ← hk_mul, ← hr_mul,
        Nat.sub_mul, add_mul, one_mul]
    rw [hR] at hle
    exact le_trans hle (Nat.mul_le_mul_right Hfin.card (by omega))
  have hS11_out : (S₁₁ \ Hfin).card ≤ (k - (r₁ + r₂)) * Hfin.card := by
    have hsub : S₁₁ \ Hfin ⊆ Finset.univ \ (Hfin ∪ (-U)) := by
      intro g hg
      rcases Finset.mem_sdiff.1 hg with ⟨hgS, hgNH⟩
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ g, ?_⟩
      rw [Finset.mem_union]; rintro (hH | hnegU)
      · exact hgNH hH
      · exact Finset.disjoint_left.1 hdisj_S11 hgS hnegU
    have hle := Finset.card_le_card hsub
    have hR : (Finset.univ \ (Hfin ∪ (-U))).card = (k - (1 + r)) * Hfin.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_union_of_disjoint hdisj_HU, Finset.card_neg, ← hk_mul, ← hr_mul,
        Nat.sub_mul, add_mul, one_mul]
    rw [hR] at hle
    exact le_trans hle (Nat.mul_le_mul_right Hfin.card (by omega))
  have hS00_tot : 3 * S₀₀.card + Fintype.card K₀ ≤ (3 * (k - (r₁ + r₂)) + 1) * Hfin.card := by
    have hsp := Finset.card_sdiff_add_card_inter S₀₀ Hfin
    have h3 : 3 * S₀₀.card = 3 * (S₀₀ \ Hfin).card + 3 * (S₀₀ ∩ Hfin).card := by omega
    rw [h3, add_mul, one_mul, mul_assoc]
    have h3out : 3 * (S₀₀ \ Hfin).card ≤ 3 * ((k - (r₁ + r₂)) * Hfin.card) :=
      Nat.mul_le_mul_left 3 hS00_out
    omega
  have hS11_tot : 3 * S₁₁.card + Fintype.card K₁ ≤ (3 * (k - (r₁ + r₂)) + 1) * Hfin.card := by
    have hsp := Finset.card_sdiff_add_card_inter S₁₁ Hfin
    have h3 : 3 * S₁₁.card = 3 * (S₁₁ \ Hfin).card + 3 * (S₁₁ ∩ Hfin).card := by omega
    rw [h3, add_mul, one_mul, mul_assoc]
    have h3out : 3 * (S₁₁ \ Hfin).card ≤ 3 * ((k - (r₁ + r₂)) * Hfin.card) :=
      Nat.mul_le_mul_left 3 hS11_out
    omega
  -- Translate integer bounds to real bounds on `p₀₁, p₁₀, a₀, a₁`
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos (α := G))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hH_posR : (0 : ℝ) < (Hfin.card : ℝ) := by exact_mod_cast (by omega : 0 < Hfin.card)
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  have hp01_le : p₀₁ ≤ (r₁ : ℝ) / (k : ℝ) := by
    have hsub : S₀₁.card ≤ (S₀₁ + Hfin).card :=
      Finset.card_le_card (AdditiveStructure.subset_add_of_zero_mem (AdditiveStructure.zero_mem_stabFinset hU_ne))
    have hnat : S₀₁.card * k ≤ r₁ * Fintype.card G := by
      calc S₀₁.card * k ≤ (S₀₁ + Hfin).card * k := Nat.mul_le_mul_right k hsub
        _ = r₁ * (k * Hfin.card) := by rw [← hr₁_mul]; ring
        _ = r₁ * Fintype.card G := by rw [hk_mul]
    have hR : (d₀₁ : ℝ) * (k : ℝ) * (Fintype.card K₁ : ℝ) ≤
        (r₁ : ℝ) * (V₁.card : ℝ) * (Fintype.card K₁ : ℝ) := by
      have : ((S₀₁.card * k : ℕ) : ℝ) ≤ ((r₁ * Fintype.card G : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hS₀₁_card, hG_K1] at this; push_cast at this; linarith
    have hK1R : (0 : ℝ) < (Fintype.card K₁ : ℝ) := by exact_mod_cast hK1_pos
    have hR' : (d₀₁ : ℝ) * (k : ℝ) ≤ (r₁ : ℝ) * (V₁.card : ℝ) :=
      le_of_mul_le_mul_right hR hK1R
    dsimp only [p₀₁, StationaryQuadratic.twoBlockP]
    rw [div_le_div_iff₀ hn₁_pos hk_pos]; exact hR'
  have hp10_le : p₁₀ ≤ (r₂ : ℝ) / (k : ℝ) := by
    have hsub : S₁₀.card ≤ (S₁₀ + Hfin).card :=
      Finset.card_le_card (AdditiveStructure.subset_add_of_zero_mem (AdditiveStructure.zero_mem_stabFinset hU_ne))
    have hnat : S₁₀.card * k ≤ r₂ * Fintype.card G := by
      calc S₁₀.card * k ≤ (S₁₀ + Hfin).card * k := Nat.mul_le_mul_right k hsub
        _ = r₂ * (k * Hfin.card) := by rw [← hr₂_mul]; ring
        _ = r₂ * Fintype.card G := by rw [hk_mul]
    have hR : (d₁₀ : ℝ) * (k : ℝ) * (Fintype.card K₀ : ℝ) ≤
        (r₂ : ℝ) * (V₀.card : ℝ) * (Fintype.card K₀ : ℝ) := by
      have : ((S₁₀.card * k : ℕ) : ℝ) ≤ ((r₂ * Fintype.card G : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hS₁₀_card, hG_K0] at this; push_cast at this; linarith
    have hK0R : (0 : ℝ) < (Fintype.card K₀ : ℝ) := by exact_mod_cast hK0_pos
    have hR' : (d₁₀ : ℝ) * (k : ℝ) ≤ (r₂ : ℝ) * (V₀.card : ℝ) :=
      le_of_mul_le_mul_right hR hK0R
    dsimp only [p₁₀, StationaryQuadratic.twoBlockQ]
    rw [div_le_div_iff₀ hn₀_pos hk_pos]; exact hR'
  have ha0_ge : 3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) ≤ a₀ := by
    have hnat : k * (3 * S₀₀.card + Fintype.card K₀) ≤ (3 * (k - (r₁ + r₂)) + 1) * Fintype.card G := by
      rw [← hk_mul]
      calc k * (3 * S₀₀.card + Fintype.card K₀)
          ≤ k * ((3 * (k - (r₁ + r₂)) + 1) * Hfin.card) := Nat.mul_le_mul_left k hS00_tot
        _ = (3 * (k - (r₁ + r₂)) + 1) * (k * Hfin.card) := by ring
    have hK0R : (0 : ℝ) < (Fintype.card K₀ : ℝ) := by exact_mod_cast hK0_pos
    have hR : (k : ℝ) * (1 + 3 * (d₀₀ : ℝ)) * (Fintype.card K₀ : ℝ) ≤
        (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) * (V₀.card : ℝ) * (Fintype.card K₀ : ℝ) := by
      have h1 : ((k * (3 * S₀₀.card + Fintype.card K₀) : ℕ) : ℝ) ≤
          (((3 * (k - (r₁ + r₂)) + 1) * Fintype.card G : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hS₀₀_card, hG_K0] at h1
      push_cast [Nat.cast_sub hr12_le_k] at h1
      push_cast
      linarith
    have hR' : (k : ℝ) * (1 + 3 * (d₀₀ : ℝ)) ≤
        (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) * (V₀.card : ℝ) :=
      le_of_mul_le_mul_right hR hK0R
    have hdiv : (1 + 3 * (d₀₀ : ℝ)) / (V₀.card : ℝ) ≤
        (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) / (k : ℝ) := by
      rw [div_le_div_iff₀ hn₀_pos hk_pos]; linarith
    have hid : 1 - (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) / (k : ℝ) =
        3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) := by
      field_simp [hk_pos.ne']; ring
    dsimp only [a₀, StationaryQuadratic.twoBlockA]; linarith
  have ha1_ge : 3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) ≤ a₁ := by
    have hnat : k * (3 * S₁₁.card + Fintype.card K₁) ≤ (3 * (k - (r₁ + r₂)) + 1) * Fintype.card G := by
      rw [← hk_mul]
      calc k * (3 * S₁₁.card + Fintype.card K₁)
          ≤ k * ((3 * (k - (r₁ + r₂)) + 1) * Hfin.card) := Nat.mul_le_mul_left k hS11_tot
        _ = (3 * (k - (r₁ + r₂)) + 1) * (k * Hfin.card) := by ring
    have hK1R : (0 : ℝ) < (Fintype.card K₁ : ℝ) := by exact_mod_cast hK1_pos
    have hR : (k : ℝ) * (1 + 3 * (d₁₁ : ℝ)) * (Fintype.card K₁ : ℝ) ≤
        (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) * (V₁.card : ℝ) * (Fintype.card K₁ : ℝ) := by
      have h1 : ((k * (3 * S₁₁.card + Fintype.card K₁) : ℕ) : ℝ) ≤
          (((3 * (k - (r₁ + r₂)) + 1) * Fintype.card G : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hS₁₁_card, hG_K1] at h1
      push_cast [Nat.cast_sub hr12_le_k] at h1
      push_cast
      linarith
    have hR' : (k : ℝ) * (1 + 3 * (d₁₁ : ℝ)) ≤
        (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) * (V₁.card : ℝ) :=
      le_of_mul_le_mul_right hR hK1R
    have hdiv : (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ) ≤
        (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) / (k : ℝ) := by
      rw [div_le_div_iff₀ hn₁_pos hk_pos]; linarith
    have hid : 1 - (3 * ((k : ℝ) - ((r₁ + r₂ : ℕ) : ℝ)) + 1) / (k : ℝ) =
        3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) := by
      field_simp [hk_pos.ne']; ring
    dsimp only [a₁, StationaryQuadratic.twoBlockB]; linarith
  have hs_le1 : p₀₁ + p₁₀ ≤ 1 := by
    dsimp only [p₀₁, p₁₀]
    have : 0 ≤ 1 - StationaryQuadratic.twoBlockP V₁ d₀₁ - StationaryQuadratic.twoBlockQ V₀ d₁₀ := he_nn
    linarith
  exact ⟨ha₀_nn, ha₁_nn, hs_le1, k, r₁, r₂, hk_ge2, hr₁_pos, hr₂_pos, hr12_le_k,
    hp01_le, hp10_le, ha0_ge, ha1_ge⟩

/-- Pure real-algebraic Subcase 2c closure for Neon #46 Theorem 5 (`3(r₁+r₂) = 2k + 1`, `k = 3t + 1`). -/
private lemma twoOrbit_kneser_subcase2c_pos
    {a₀ a₁ p₀₁ p₁₀ X₀ X₁ : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (ha₀_lt1 : a₀ < 1) (ha₁_nn : 0 ≤ a₁) (hp₁₀_pos : 0 < p₁₀)
    (hX₀_pos : 0 < X₀) (hX₁_pos : 0 < X₁)
    (hrow0 : (1 - a₀) * X₀ + 3 * p₀₁ * X₁ = 1)
    (hrow1 : 3 * p₁₀ * X₀ + (1 - a₁) * X₁ = 1)
    (hs_gt : 2 / 3 < p₀₁ + p₁₀)
    (hp₁₀_le : p₁₀ ≤ (t : ℝ) / (3 * (t : ℝ) + 1))
    (hs_le : p₀₁ + p₁₀ ≤ (2 * (t : ℝ) + 1) / (3 * (t : ℝ) + 1)) :
    0 < p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 +
      ((p₀₁ + p₁₀) * (1 - (p₀₁ + p₁₀)) - 2 * p₀₁ * p₁₀) * X₀ * X₁ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hden_pos : (0 : ℝ) < 3 * (t : ℝ) + 1 := by positivity
  set s : ℝ := p₀₁ + p₁₀
  set u : ℝ := 3 * p₀₁ - 1
  set v : ℝ := 1 - 3 * p₁₀
  have hv_ge : 1 / (3 * (t : ℝ) + 1) ≤ v := by
    dsimp only [v]
    have h1 : 3 * p₁₀ ≤ 3 * (t : ℝ) / (3 * (t : ℝ) + 1) := by
      calc 3 * p₁₀ ≤ 3 * ((t : ℝ) / (3 * (t : ℝ) + 1)) := by linarith
        _ = 3 * (t : ℝ) / (3 * (t : ℝ) + 1) := by ring
    have h2 : 1 - 3 * (t : ℝ) / (3 * (t : ℝ) + 1) = 1 / (3 * (t : ℝ) + 1) := by
      field_simp [hden_pos.ne']; ring
    linarith
  have hv_pos : 0 < v := lt_of_lt_of_le (by positivity) hv_ge
  have hv_lt1 : v < 1 := by dsimp only [v]; linarith
  have hu_pos : 0 < u := by
    dsimp only [u]
    have hp₁₀_lt : p₁₀ < 1 / 3 := by
      have : (t : ℝ) / (3 * (t : ℝ) + 1) < 1 / 3 := by
        rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      linarith
    linarith
  have hu_le_2v : u ≤ 2 * v := by
    have huv_le : u - v ≤ 1 / (3 * (t : ℝ) + 1) := by
      have hs_eq : u - v = 3 * (p₀₁ + p₁₀) - 2 := by dsimp only [u, v]; ring
      have h3s : 3 * (p₀₁ + p₁₀) ≤ (6 * (t : ℝ) + 3) / (3 * (t : ℝ) + 1) := by
        calc 3 * (p₀₁ + p₁₀) ≤ 3 * ((2 * (t : ℝ) + 1) / (3 * (t : ℝ) + 1)) := by linarith
          _ = (6 * (t : ℝ) + 3) / (3 * (t : ℝ) + 1) := by ring
      have hsub : (6 * (t : ℝ) + 3) / (3 * (t : ℝ) + 1) - 2 = 1 / (3 * (t : ℝ) + 1) := by
        field_simp [hden_pos.ne']; ring
      linarith
    linarith
  set Δ : ℝ := (1 - a₀) * (1 - a₁) - (1 + u) * (1 - v)
  have hΔX₀ : Δ * X₀ = -(u + a₁) := by
    have h1 : (1 - a₀) * X₀ + (1 + u) * X₁ = 1 := by dsimp only [u]; linarith
    have h2 : (1 - v) * X₀ + (1 - a₁) * X₁ = 1 := by dsimp only [v]; linarith
    linear_combination (1 - a₁) * h1 - (1 + u) * h2
  have hΔX₁ : Δ * X₁ = v - a₀ := by
    have h1 : (1 - a₀) * X₀ + (1 + u) * X₁ = 1 := by dsimp only [u]; linarith
    have h2 : (1 - v) * X₀ + (1 - a₁) * X₁ = 1 := by dsimp only [v]; linarith
    linear_combination -(1 - v) * h1 + (1 - a₀) * h2
  have hΔ_neg : Δ < 0 := by nlinarith
  have hv_lt_a₀ : v < a₀ := by nlinarith
  have ha₀_pos : 0 < a₀ := lt_trans hv_pos hv_lt_a₀
  have hX₀_eq : (-Δ) * X₀ = u + a₁ := by linarith
  have hX₁_eq : (-Δ) * X₁ = a₀ - v := by linarith
  -- Evaluate affine lower bound `L(z) = p₁₀ * z * u - (2 * p₀₁ * p₁₀ - s * (1 - s)) * (z - v)`
  let C : ℝ := 2 * p₀₁ * p₁₀ - s * (1 - s)
  let L : ℝ → ℝ := fun z => p₁₀ * z * u - C * (z - v)
  have hLv_pos : 0 < L v := by
    dsimp only [L]; rw [sub_self, mul_zero, sub_zero]; positivity
  have hL1_pos : 0 < L 1 := by
    have hL1_id : L 1 = ((1 - v) / 9) * (3 * v * (1 + v) - (u - 2 * v) ^ 2) := by
      have hp01 : p₀₁ = (1 + u) / 3 := by dsimp only [u]; ring
      have hp10 : p₁₀ = (1 - v) / 3 := by dsimp only [v]; ring
      have hs : s = (2 + u - v) / 3 := by dsimp only [s]; rw [hp01, hp10]; ring
      dsimp only [L, C]
      rw [hp01, hp10, hs]; ring
    have hsq_lt : (u - 2 * v) ^ 2 < 4 * v ^ 2 := by nlinarith
    have hbrack : 0 < 3 * v * (1 + v) - (u - 2 * v) ^ 2 := by nlinarith
    rw [hL1_id]
    exact mul_pos (by linarith) hbrack
  have hLa₀_pos : 0 < L a₀ := by
    have h1mv_pos : 0 < 1 - v := by linarith
    have hconv : (1 - v) * L a₀ = (1 - a₀) * L v + (a₀ - v) * L 1 := by
      dsimp only [L]; ring
    have hpos : 0 < (1 - a₀) * L v + (a₀ - v) * L 1 := by
      have h1 : 0 < (1 - a₀) * L v := mul_pos (by linarith) hLv_pos
      have h2 : 0 < (a₀ - v) * L 1 := mul_pos (by linarith) hL1_pos
      linarith
    nlinarith
  have hnegΔ_pos : 0 < -Δ := by linarith
  have hQ_ge : X₀ * L a₀ ≤
      (-Δ) * (p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 - C * X₀ * X₁) := by
    have hp01_pos : 0 < p₀₁ := by dsimp only [u] at hu_pos; linarith
    have hterm2 : 0 ≤ (-Δ) * (p₀₁ * a₁ * X₁ ^ 2) := by positivity
    have hterm_a1 : 0 ≤ X₀ * (p₁₀ * a₀ * a₁) := by positivity
    have hdecomp : (-Δ) * (p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 - C * X₀ * X₁) =
        X₀ * L a₀ + X₀ * (p₁₀ * a₀ * a₁) + (-Δ) * (p₀₁ * a₁ * X₁ ^ 2) := by
      have h1 : (-Δ) * (p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 - C * X₀ * X₁) =
          X₀ * (p₁₀ * a₀ * ((-Δ) * X₀) - C * ((-Δ) * X₁)) + (-Δ) * (p₀₁ * a₁ * X₁ ^ 2) := by ring
      rw [h1, hX₀_eq, hX₁_eq]; dsimp only [L]; ring
    linarith
  have hXL_pos : 0 < X₀ * L a₀ := mul_pos hX₀_pos hLa₀_pos
  have hQ_pos : 0 < p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 - C * X₀ * X₁ :=
    pos_of_mul_pos_right (lt_of_lt_of_le hXL_pos hQ_ge) (le_of_lt hnegΔ_pos)
  have hEq : p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 +
      (s * (1 - s) - 2 * p₀₁ * p₁₀) * X₀ * X₁ =
      p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 - C * X₀ * X₁ := by
    dsimp only [C]; ring
  linarith

/-- Pure real-algebraic nonnegativity of the two-orbit stationary quadratic form `Q₂ ≥ 0`
from the Kneser density-slack tuple `(k, r₁, r₂)`. -/
private lemma twoOrbit_kneser_quadratic_nonneg
    {a₀ a₁ p₀₁ p₁₀ X₀ X₁ : ℝ} {k r₁ r₂ : ℕ}
    (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (ha₀_lt1 : a₀ < 1) (ha₁_lt1 : a₁ < 1)
    (hp₀₁_pos : 0 < p₀₁) (hp₁₀_pos : 0 < p₁₀) (hs_le1 : p₀₁ + p₁₀ ≤ 1)
    (hX₀_pos : 0 < X₀) (hX₁_pos : 0 < X₁)
    (hrow0 : (1 - a₀) * X₀ + 3 * p₀₁ * X₁ = 1)
    (hrow1 : 3 * p₁₀ * X₀ + (1 - a₁) * X₁ = 1)
    (hk_ge2 : 2 ≤ k)
    (hp01_le : p₀₁ ≤ (r₁ : ℝ) / (k : ℝ)) (hp10_le : p₁₀ ≤ (r₂ : ℝ) / (k : ℝ))
    (ha0_ge : 3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) ≤ a₀)
    (ha1_ge : 3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ) ≤ a₁) :
    0 ≤ p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 +
      ((p₀₁ + p₁₀) * (1 - (p₀₁ + p₁₀)) - 2 * p₀₁ * p₁₀) * X₀ * X₁ := by
  set s : ℝ := p₀₁ + p₁₀
  by_cases hs23 : s ≤ 2 / 3
  · -- Case 1: `s ≤ 2 / 3`
    have hcoeff : 0 ≤ s * (1 - s) - 2 * p₀₁ * p₁₀ := by
      have hid : s * (1 - s) - 2 * p₀₁ * p₁₀ = s * (1 - 3 / 2 * s) + (p₀₁ - p₁₀) ^ 2 / 2 := by
        dsimp only [s]; ring
      have hs_pos : 0 ≤ s := by dsimp only [s]; linarith
      have h1 : 0 ≤ s * (1 - 3 / 2 * s) := mul_nonneg hs_pos (by linarith)
      have h2 : 0 ≤ (p₀₁ - p₁₀) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
      linarith
    have h1 : 0 ≤ p₁₀ * a₀ * X₀ ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hp₁₀_pos) ha₀_nn) (sq_nonneg X₀)
    have h2 : 0 ≤ p₀₁ * a₁ * X₁ ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hp₀₁_pos) ha₁_nn) (sq_nonneg X₁)
    have h3 : 0 ≤ (s * (1 - s) - 2 * p₀₁ * p₁₀) * X₀ * X₁ :=
      mul_nonneg (mul_nonneg hcoeff (le_of_lt hX₀_pos)) (le_of_lt hX₁_pos)
    linarith
  · -- Case 2: `s > 2 / 3` ⇒ integer inequality `2 * k + 1 ≤ 3 * (r₁ + r₂)`
    push Not at hs23
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hs_le_rk : s ≤ ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) := by
      dsimp only [s]; push_cast; rw [add_div]; linarith
    have h3r_ge : 2 * k + 1 ≤ 3 * (r₁ + r₂) := by
      have hlt : (2 : ℝ) / 3 < ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) := lt_of_lt_of_le hs23 hs_le_rk
      have hmul : 2 * (k : ℝ) < 3 * ((r₁ + r₂ : ℕ) : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hk_pos] at hlt; linarith
      have hnat : 2 * k < 3 * (r₁ + r₂) := by exact_mod_cast hmul
      omega
    by_cases h2b : 2 * k + 2 ≤ 3 * (r₁ + r₂)
    · -- Subcases 2a (`k = 2`) & 2b (`3 * (r₁ + r₂) ≥ 2 * k + 2`) unified via `a_*` + AM-GM!
      set aStar : ℝ := 3 * ((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ) - 2 - 1 / (k : ℝ)
      have haStar_nn : 0 ≤ aStar := by
        have h1 : (2 * k + 2 : ℝ) ≤ 3 * ((r₁ + r₂ : ℕ) : ℝ) := by exact_mod_cast h2b
        have h2 : aStar = (3 * ((r₁ + r₂ : ℕ) : ℝ) - 2 * (k : ℝ) - 1) / (k : ℝ) := by
          dsimp only [aStar]; field_simp [hk_pos.ne']
        rw [h2]; exact div_nonneg (by linarith) (le_of_lt hk_pos)
      set u : ℝ := Real.sqrt (p₀₁ * p₁₀)
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hu_sq : u ^ 2 = p₀₁ * p₁₀ := Real.sq_sqrt (le_of_lt (mul_pos hp₀₁_pos hp₁₀_pos))
      have h2u_le_s : 2 * u ≤ s := by
        have hs_nn : 0 ≤ s := by dsimp only [s]; linarith
        have hsq : (2 * u) ^ 2 ≤ s ^ 2 := by
          have h1 : (2 * u) ^ 2 = 4 * p₀₁ * p₁₀ := by rw [mul_pow, hu_sq]; ring
          have h2 : s ^ 2 - 4 * p₀₁ * p₁₀ = (p₀₁ - p₁₀) ^ 2 := by dsimp only [s]; ring
          linarith [sq_nonneg (p₀₁ - p₁₀)]
        exact le_of_sq_le_sq hsq hs_nn
      have hamgm : 2 * u * X₀ * X₁ ≤ p₁₀ * X₀ ^ 2 + p₀₁ * X₁ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt p₁₀ * X₀ - Real.sqrt p₀₁ * X₁) ^ 2 := sq_nonneg _
        have h1 : (Real.sqrt p₁₀) ^ 2 = p₁₀ := Real.sq_sqrt (le_of_lt hp₁₀_pos)
        have h2 : (Real.sqrt p₀₁) ^ 2 = p₀₁ := Real.sq_sqrt (le_of_lt hp₀₁_pos)
        have h3 : Real.sqrt p₁₀ * Real.sqrt p₀₁ = u := by
          dsimp only [u]; rw [← Real.sqrt_mul (le_of_lt hp₁₀_pos), mul_comm]
        have hid : (Real.sqrt p₁₀ * X₀ - Real.sqrt p₀₁ * X₁) ^ 2 =
            p₁₀ * X₀ ^ 2 + p₀₁ * X₁ ^ 2 - 2 * u * X₀ * X₁ := by
          calc (Real.sqrt p₁₀ * X₀ - Real.sqrt p₀₁ * X₁) ^ 2
              = (Real.sqrt p₁₀) ^ 2 * X₀ ^ 2 + (Real.sqrt p₀₁) ^ 2 * X₁ ^ 2 -
                2 * (Real.sqrt p₁₀ * Real.sqrt p₀₁) * X₀ * X₁ := by ring
            _ = p₁₀ * X₀ ^ 2 + p₀₁ * X₁ ^ 2 - 2 * u * X₀ * X₁ := by rw [h1, h2, h3]
        linarith
      have hbrack : 0 ≤ 2 * aStar * u + s * (1 - s) - 2 * u ^ 2 := by
        have h1 : 0 ≤ aStar + 1 - 3 / 2 * s := by
          have h2k2 : (2 * k + 2 : ℝ) ≤ 3 * ((r₁ + r₂ : ℕ) : ℝ) := by exact_mod_cast h2b
          have hbound : aStar + 1 - 3 / 2 * (((r₁ + r₂ : ℕ) : ℝ) / (k : ℝ)) =
              (3 * ((r₁ + r₂ : ℕ) : ℝ) - 2 * (k : ℝ) - 2) / (2 * (k : ℝ)) := by
            dsimp only [aStar]; field_simp [hk_pos.ne']; ring
          have hnn : 0 ≤ (3 * ((r₁ + r₂ : ℕ) : ℝ) - 2 * (k : ℝ) - 2) / (2 * (k : ℝ)) :=
            div_nonneg (by linarith) (mul_nonneg (by norm_num) (le_of_lt hk_pos))
          linarith
        have hid : 2 * aStar * u + s * (1 - s) - 2 * u ^ 2 =
            2 * u * (aStar + 1 - 3 / 2 * s) + (s - 2 * u) * (1 - s + u) := by ring
        rw [hid]
        exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg (by linarith) (by linarith))
      have hQ_lb : (2 * aStar * u + s * (1 - s) - 2 * u ^ 2) * X₀ * X₁ ≤
          p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 + (s * (1 - s) - 2 * p₀₁ * p₁₀) * X₀ * X₁ := by
        have h1 : aStar * (p₁₀ * X₀ ^ 2 + p₀₁ * X₁ ^ 2) ≤ p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 := by
          have ha0' : aStar * (p₁₀ * X₀ ^ 2) ≤ a₀ * (p₁₀ * X₀ ^ 2) :=
            mul_le_mul_of_nonneg_right ha0_ge (mul_nonneg (le_of_lt hp₁₀_pos) (sq_nonneg X₀))
          have ha1' : aStar * (p₀₁ * X₁ ^ 2) ≤ a₁ * (p₀₁ * X₁ ^ 2) :=
            mul_le_mul_of_nonneg_right ha1_ge (mul_nonneg (le_of_lt hp₀₁_pos) (sq_nonneg X₁))
          linarith
        have h2 : aStar * (2 * u * X₀ * X₁) ≤ aStar * (p₁₀ * X₀ ^ 2 + p₀₁ * X₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm haStar_nn
        have h3 : (2 * aStar * u + s * (1 - s) - 2 * u ^ 2) * X₀ * X₁ =
            aStar * (2 * u * X₀ * X₁) + (s * (1 - s) - 2 * p₀₁ * p₁₀) * X₀ * X₁ := by
          rw [hu_sq]; ring
        linarith
      have hprod_nn : 0 ≤ (2 * aStar * u + s * (1 - s) - 2 * u ^ 2) * X₀ * X₁ :=
        mul_nonneg (mul_nonneg hbrack (le_of_lt hX₀_pos)) (le_of_lt hX₁_pos)
      linarith
    · -- Subcase 2c: `3 * (r₁ + r₂) = 2 * k + 1` ⇒ `k = 3 * t + 1`, `r₁ + r₂ = 2 * t + 1`, `t ≥ 1`
      have heq_3r : 3 * (r₁ + r₂) = 2 * k + 1 := by omega
      let t : ℕ := k / 3
      have hk_eq : k = 3 * t + 1 := by omega
      have ht_ge1 : 1 ≤ t := by omega
      have hr_sum : r₁ + r₂ = 2 * t + 1 := by omega
      have hkR : (k : ℝ) = 3 * (t : ℝ) + 1 := by exact_mod_cast hk_eq
      have hrR : ((r₁ + r₂ : ℕ) : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast hr_sum
      have hs_le' : p₀₁ + p₁₀ ≤ (2 * (t : ℝ) + 1) / (3 * (t : ℝ) + 1) := by
        rw [← hrR, ← hkR]; exact hs_le_rk
      by_cases hr2_le : r₂ ≤ t
      · have hp10_le' : p₁₀ ≤ (t : ℝ) / (3 * (t : ℝ) + 1) := by
          calc p₁₀ ≤ (r₂ : ℝ) / (k : ℝ) := hp10_le
            _ ≤ (t : ℝ) / (3 * (t : ℝ) + 1) := by
                rw [hkR]; exact div_le_div_of_nonneg_right (by exact_mod_cast hr2_le) (by positivity)
        exact le_of_lt (twoOrbit_kneser_subcase2c_pos ht_ge1 ha₀_lt1 ha₁_nn hp₁₀_pos hX₀_pos hX₁_pos
          hrow0 hrow1 hs23 hp10_le' hs_le')
      · have hr1_le : r₁ ≤ t := by omega
        have hp01_le' : p₀₁ ≤ (t : ℝ) / (3 * (t : ℝ) + 1) := by
          calc p₀₁ ≤ (r₁ : ℝ) / (k : ℝ) := hp01_le
            _ ≤ (t : ℝ) / (3 * (t : ℝ) + 1) := by
                rw [hkR]; exact div_le_div_of_nonneg_right (by exact_mod_cast hr1_le) (by positivity)
        have hrow1' : (1 - a₁) * X₁ + 3 * p₁₀ * X₀ = 1 := by linarith [hrow1]
        have hrow0' : 3 * p₀₁ * X₁ + (1 - a₀) * X₀ = 1 := by linarith [hrow0]
        have hs23' : 2 / 3 < p₁₀ + p₀₁ := by dsimp only [s] at hs23; linarith
        have hs_le'' : p₁₀ + p₀₁ ≤ (2 * (t : ℝ) + 1) / (3 * (t : ℝ) + 1) := by linarith [hs_le']
        have hpos := twoOrbit_kneser_subcase2c_pos ht_ge1 ha₁_lt1 ha₀_nn hp₀₁_pos hX₁_pos hX₀_pos
          hrow1' hrow0' hs23' hp01_le' hs_le''
        have hsym : p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 + (s * (1 - s) - 2 * p₀₁ * p₁₀) * X₀ * X₁ =
            p₀₁ * a₁ * X₁ ^ 2 + p₁₀ * a₀ * X₀ ^ 2 +
            ((p₁₀ + p₀₁) * (1 - (p₁₀ + p₀₁)) - 2 * p₁₀ * p₀₁) * X₁ * X₀ := by
          dsimp only [s]; ring
        linarith

/-- Nonnegative `stationaryScore D x π` implies `1 ≤ ∑ v, x v` for any exact load solution
`(I + 3 A) *ᵥ x = 1` on a strongly connected oriented digraph. -/
private lemma sum_x_ge_one_of_stationaryScore_nonneg
    {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hOr : IsOriented D) (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x π : V → ℝ} (hx : ∀ v, 0 < x v)
    (hload : StationaryQuadratic.loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v, π v = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π)
    (hS_nn : 0 ≤ StationaryQuadratic.stationaryScore D x π) :
    1 ≤ ∑ v, x v := by
  have hnon_eq : ∀ v, nonAdjNbhd D v = StationaryQuadratic.nonNbhd D v := by
    intro v; ext u
    simp only [nonAdjNbhd, Finset.mem_filter, Finset.mem_univ, true_and,
      StationaryQuadratic.mem_nonNbhd, StationaryQuadratic.NonEdge]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩⟩
  have hS_eq : ∑ i, π i * ((mass x (nonAdjNbhd D i) - mass x (outNbhd D i)) / mass x (outNbhd D i)) =
      StationaryQuadratic.stationaryScore D x π := by
    unfold StationaryQuadratic.stationaryScore StationaryQuadratic.nonMass StationaryQuadratic.outMass
    exact Finset.sum_congr rfl fun i _ => by rw [hnon_eq i]
  have hdef := (stationary_ch3_deficit_identity hOr hcard hSC hx hπ_pos hπ_sum hPπ).2
  rw [hS_eq] at hdef
  obtain ⟨i₀, hi₀⟩ := hdef hS_nn
  have hl := congrFun hload i₀
  rw [StationaryQuadratic.loadMatrix_mulVec] at hl
  unfold StationaryQuadratic.outMass mass at hl
  dsimp only at hi₀
  unfold mass at hi₀
  linarith

/-- **Headline Theorem 2 — Neon #46 Theorem 5 (Unconditional Kneser–Stationary Closure for ALL
2-Orbit Abelian `QFree(3)` Digraphs):**
For ANY finite Abelian group `G`, ANY two subgroups `K₀, K₁ ≤ G`, and ANY strongly connected
`G`-invariant `QFree(3)` digraph `D` on `(G ⧸ K₀) ⊕ (G ⧸ K₁)` (equal OR unequal orbit sizes,
arbitrary shortcuts, no saturation, no antichain, no `y > 0` hypothesis), every positive exact load
`(I + 3 • A) *ᵥ x = 1` and stationary distribution `π` satisfy:
1. `0 ≤ StationaryQuadratic.stationaryScore D x π` (proved directly via Kneser's Addition Theorem
   `DATG.Core.AdditiveStructure.kneser_add` + `abelian_cayley_girth_outDeg_bound_via_kneser`);
2. `1 ≤ ∑ v, x v`;
3. `WeightedCH D 3`. -/
theorem twoOrbit_abelian_kneser_stationary_ch3
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (K₀ K₁ : AddSubgroup G) {D : Digraph ((G ⧸ K₀) ⊕ (G ⧸ K₁))}
    (hinv : IsTwoOrbitAbelianDigraph K₀ K₁ D)
    (hSC : D.IsStronglyConnected) (hQ : GaloisResidual.QFree D 3)
    {x π : ((G ⧸ K₀) ⊕ (G ⧸ K₁)) → ℝ}
    (hx : ∀ v, 0 < x v)
    (hload : StationaryQuadratic.loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v, π v = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    0 ≤ StationaryQuadratic.stationaryScore D x π ∧
    1 ≤ ∑ v, x v ∧
    WeightedCH D 3 := by
  let V₀ : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let V₁ : Finset ((G ⧸ K₀) ⊕ (G ⧸ K₁)) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let d₀₀ : ℕ := (outNbhd D (Sum.inl 0) ∩ V₀).card
  let d₁₁ : ℕ := (outNbhd D (Sum.inr 0) ∩ V₁).card
  let d₀₁ : ℕ := (outNbhd D (Sum.inl 0) ∩ V₁).card
  let d₁₀ : ℕ := (outNbhd D (Sum.inr 0) ∩ V₀).card
  have hB := isBiregularTwoBlock_of_twoOrbitAbelian K₀ K₁ hinv
  obtain ⟨hd₀₁_pos, hd₁₀_pos⟩ := hB.pos_cross_degrees_of_strong hSC
  have hcardD : 2 ≤ Fintype.card ((G ⧸ K₀) ⊕ (G ⧸ K₁)) := hB.card_ge_two
  -- `x` and `π` are invariant under `twoOrbitShift` by uniqueness of `loadMatrix` & stationary law
  have hx_shift : ∀ (g : G) (v : (G ⧸ K₀) ⊕ (G ⧸ K₁)),
      x (twoOrbitShift K₀ K₁ g v) = x v := by
    intro g
    have hload_g : StationaryQuadratic.loadMatrix D 3 *ᵥ (fun v => x (twoOrbitShift K₀ K₁ g v)) =
        fun _ => 1 := by
      ext v
      rw [StationaryQuadratic.loadMatrix_mulVec]
      let e := twoOrbitShiftEquiv K₀ K₁ g
      have hout : outNbhd D (e v) = (outNbhd D v).map e.toEmbedding := by
        ext w; simp only [mem_outNbhd, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hadj
          have hsh : D.adj (twoOrbitShift K₀ K₁ g v) (twoOrbitShift K₀ K₁ g (e.symm w)) := by
            change D.adj (e v) (e (e.symm w)); rwa [e.apply_symm_apply w]
          exact ⟨e.symm w, (twoOrbitShift_adj_iff hinv g v (e.symm w)).1 hsh, e.apply_symm_apply w⟩
        · rintro ⟨u, hu, rfl⟩; exact (twoOrbitShift_adj_iff hinv g v u).2 hu
      have hm : StationaryQuadratic.outMass D (fun u => x (e u)) v =
          StationaryQuadratic.outMass D x (e v) := by
        unfold StationaryQuadratic.outMass mass
        rw [hout, Finset.sum_map]; rfl
      change x (e v) + 3 * StationaryQuadratic.outMass D (fun u => x (e u)) v = 1
      rw [hm]
      have := congrFun hload (e v)
      rwa [StationaryQuadratic.loadMatrix_mulVec] at this
    have heq := StationaryQuadratic.loadMatrix_nat_mulVec_injective D (by omega : 2 ≤ 3)
      (hload_g.trans hload.symm)
    intro v; exact congrFun heq v
  have hx_const0 : ∀ a : G ⧸ K₀, x (Sum.inl a) = x (Sum.inl 0) := fun a => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective a
    simpa [twoOrbitShift] using hx_shift g (Sum.inl 0)
  have hx_const1 : ∀ b : G ⧸ K₁, x (Sum.inr b) = x (Sum.inr 0) := fun b => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective b
    simpa [twoOrbitShift] using hx_shift g (Sum.inr 0)
  have hπ_shift : ∀ (g : G) (v : (G ⧸ K₀) ⊕ (G ⧸ K₁)),
      π (twoOrbitShift K₀ K₁ g v) = π v := by
    intro g
    let e := twoOrbitShiftEquiv K₀ K₁ g
    let π' : ((G ⧸ K₀) ⊕ (G ⧸ K₁)) → ℝ := fun v => π (e v)
    have hP_shift : ∀ u w, weightBiasedMarkov D x (e u) (e w) = weightBiasedMarkov D x u w := by
      intro u w
      have hout : outNbhd D (e u) = (outNbhd D u).map e.toEmbedding := by
        ext z; simp only [mem_outNbhd, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hadj
          have hsh : D.adj (twoOrbitShift K₀ K₁ g u) (twoOrbitShift K₀ K₁ g (e.symm z)) := by
            change D.adj (e u) (e (e.symm z)); rwa [e.apply_symm_apply z]
          exact ⟨e.symm z, (twoOrbitShift_adj_iff hinv g u (e.symm z)).1 hsh, e.apply_symm_apply z⟩
        · rintro ⟨z', hz', rfl⟩; exact (twoOrbitShift_adj_iff hinv g u z').2 hz'
      have hs : StationaryQuadratic.outMass D x (e u) = StationaryQuadratic.outMass D x u := by
        unfold StationaryQuadratic.outMass mass
        rw [hout, Finset.sum_map]
        exact Finset.sum_congr rfl fun z _ => hx_shift g z
      simp only [StationaryQuadratic.weightBiasedMarkov, Matrix.of_apply, hs]
      change (if D.adj (twoOrbitShift K₀ K₁ g u) (twoOrbitShift K₀ K₁ g w)
        then x (twoOrbitShift K₀ K₁ g w) / StationaryQuadratic.outMass D x u else 0) = _
      rw [twoOrbitShift_adj_iff hinv g u w, hx_shift g w]
    have hπ'_stat : (weightBiasedMarkov D x)ᵀ *ᵥ π' = π' := by
      ext v
      have hv := congrFun hPπ (e v)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hv ⊢
      rw [← Equiv.sum_comp e] at hv
      have hcongr : ∑ u, weightBiasedMarkov D x (e u) (e v) * π (e u) =
          ∑ u, weightBiasedMarkov D x u v * π' u :=
        Finset.sum_congr rfl fun u _ => by rw [hP_shift u v]
      rwa [hcongr] at hv
    have hπ'_sum : ∑ v, π' v = 1 := by
      dsimp only [π']; rw [Equiv.sum_comp e, hπ_sum]
    have heq := StationaryQuadratic.weightBiased_stationary_unique hcardD hSC hx
      hπ_pos hπ_sum hPπ (fun v => le_of_lt (hπ_pos (e v))) hπ'_sum hπ'_stat
    intro v; exact congrFun heq v
  have hπ_const0 : ∀ a : G ⧸ K₀, π (Sum.inl a) = π (Sum.inl 0) := fun a => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective a
    simpa [twoOrbitShift] using hπ_shift g (Sum.inl 0)
  have hπ_const1 : ∀ b : G ⧸ K₁, π (Sum.inr b) = π (Sum.inr 0) := fun b => by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective b
    simpa [twoOrbitShift] using hπ_shift g (Sum.inr 0)
  -- Block totals `X₀, X₁`, stationary block masses `P₀, P₁`, and normalized parameters
  set n₀ : ℝ := (V₀.card : ℝ)
  set n₁ : ℝ := (V₁.card : ℝ)
  have hn₀_pos : 0 < n₀ := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₀)
  have hn₁_pos : 0 < n₁ := Nat.cast_pos.2 (Finset.card_pos.2 hB.nonempty₁)
  set X₀ : ℝ := n₀ * x (Sum.inl 0)
  set X₁ : ℝ := n₁ * x (Sum.inr 0)
  set P₀ : ℝ := n₀ * π (Sum.inl 0)
  set P₁ : ℝ := n₁ * π (Sum.inr 0)
  have hX₀_pos : 0 < X₀ := mul_pos hn₀_pos (hx (Sum.inl 0))
  have hX₁_pos : 0 < X₁ := mul_pos hn₁_pos (hx (Sum.inr 0))
  have hP₀_pos : 0 < P₀ := mul_pos hn₀_pos (hπ_pos (Sum.inl 0))
  have hP₁_pos : 0 < P₁ := mul_pos hn₁_pos (hπ_pos (Sum.inr 0))
  set a₀ : ℝ := StationaryQuadratic.twoBlockA V₀ d₀₀
  set a₁ : ℝ := StationaryQuadratic.twoBlockB V₁ d₁₁
  set p₀₁ : ℝ := StationaryQuadratic.twoBlockP V₁ d₀₁
  set p₁₀ : ℝ := StationaryQuadratic.twoBlockQ V₀ d₁₀
  have hp₀₁_pos : 0 < p₀₁ := div_pos (by exact_mod_cast hd₀₁_pos) hn₁_pos
  have hp₁₀_pos : 0 < p₁₀ := div_pos (by exact_mod_cast hd₁₀_pos) hn₀_pos
  have ha₀_lt1 : a₀ < 1 := by
    dsimp only [a₀, StationaryQuadratic.twoBlockA]
    have : 0 < (1 + 3 * (d₀₀ : ℝ)) / n₀ := by positivity
    linarith
  have ha₁_lt1 : a₁ < 1 := by
    dsimp only [a₁, StationaryQuadratic.twoBlockB]
    have : 0 < (1 + 3 * (d₁₁ : ℝ)) / n₁ := by positivity
    linarith
  have hx_eq_block : x = fun v => if v ∈ V₀ then X₀ / n₀ else X₁ / n₁ := by
    ext v; cases v with
    | inl a =>
      have hm : Sum.inl a ∈ V₀ := by simp [V₀]
      simp only [hm, ↓reduceIte, X₀, mul_div_cancel_left₀ _ hn₀_pos.ne', hx_const0 a]
    | inr b =>
      have hm : Sum.inr b ∉ V₀ := by simp [V₀]
      simp only [hm, ↓reduceIte, X₁, mul_div_cancel_left₀ _ hn₁_pos.ne', hx_const1 b]
  obtain ⟨hm₀, hm₁, hmtot⟩ := StationaryQuadratic.twoBlock_const_masses hB X₀ X₁
  have hm₀' : ∀ v ∈ V₀, StationaryQuadratic.outMass D x v = (d₀₀ : ℝ) / n₀ * X₀ + p₀₁ * X₁ ∧
      StationaryQuadratic.inMass D x v = (d₀₀ : ℝ) / n₀ * X₀ + p₁₀ * X₁ := by
    intro v hv; rw [hx_eq_block]; exact hm₀ v hv
  have hm₁' : ∀ v ∈ V₁, StationaryQuadratic.outMass D x v = p₁₀ * X₀ + (d₁₁ : ℝ) / n₁ * X₁ ∧
      StationaryQuadratic.inMass D x v = p₀₁ * X₀ + (d₁₁ : ℝ) / n₁ * X₁ := by
    intro v hv; rw [hx_eq_block]; exact hm₁ v hv
  set s₀ : ℝ := StationaryQuadratic.outMass D x (Sum.inl 0)
  set s₁ : ℝ := StationaryQuadratic.outMass D x (Sum.inr 0)
  have hmem0_0 : Sum.inl (0 : G ⧸ K₀) ∈ V₀ := by simp [V₀]
  have hmem1_0 : Sum.inr (0 : G ⧸ K₁) ∈ V₁ := by simp [V₁]
  have hs₀_eq : s₀ = (d₀₀ : ℝ) / n₀ * X₀ + p₀₁ * X₁ := (hm₀' _ hmem0_0).1
  have hs₁_eq : s₁ = p₁₀ * X₀ + (d₁₁ : ℝ) / n₁ * X₁ := (hm₁' _ hmem1_0).1
  have hs₀_pos : 0 < s₀ := by
    rw [hs₀_eq]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn₀_pos)) (le_of_lt hX₀_pos))
      (mul_pos hp₀₁_pos hX₁_pos)
  have hs₁_pos : 0 < s₁ := by
    rw [hs₁_eq]
    exact add_pos_of_pos_of_nonneg
      (mul_pos hp₁₀_pos hX₀_pos)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hn₁_pos)) (le_of_lt hX₁_pos))
  -- Primal 2×2 system
  have hrow0 : (1 - a₀) * X₀ + 3 * p₀₁ * X₁ = 1 := by
    have h := congrFun hload (Sum.inl 0)
    rw [StationaryQuadratic.loadMatrix_mulVec] at h
    change x (Sum.inl 0) + 3 * s₀ = 1 at h
    rw [hs₀_eq] at h
    have hx0 : x (Sum.inl 0) = X₀ / n₀ := by dsimp only [X₀]; field_simp [hn₀_pos.ne']
    rw [hx0] at h
    have ha0_eq : (1 - a₀) * X₀ = X₀ / n₀ + 3 * ((d₀₀ : ℝ) / n₀ * X₀) := by
      dsimp only [a₀, StationaryQuadratic.twoBlockA]; ring
    linarith
  have hrow1 : 3 * p₁₀ * X₀ + (1 - a₁) * X₁ = 1 := by
    have h := congrFun hload (Sum.inr 0)
    rw [StationaryQuadratic.loadMatrix_mulVec] at h
    change x (Sum.inr 0) + 3 * s₁ = 1 at h
    rw [hs₁_eq] at h
    have hx1 : x (Sum.inr 0) = X₁ / n₁ := by dsimp only [X₁]; field_simp [hn₁_pos.ne']
    rw [hx1] at h
    have ha1_eq : (1 - a₁) * X₁ = X₁ / n₁ + 3 * ((d₁₁ : ℝ) / n₁ * X₁) := by
      dsimp only [a₁, StationaryQuadratic.twoBlockB]; ring
    linarith
  -- Stationary cut balance between `V₀` and `V₁`: `P₀ / s₀ * (p₀₁ * X₁) = P₁ / s₁ * (p₁₀ * X₀)`
  have hP_sum : P₀ + P₁ = 1 := by
    have hsp : ∑ v : (G ⧸ K₀) ⊕ (G ⧸ K₁), π v = (∑ v ∈ V₀, π v) + ∑ v ∈ V₁, π v := by
      rw [← Finset.sum_union hB.disj, hB.cover]
    have h0 : ∑ v ∈ V₀, π v = P₀ := by
      calc ∑ v ∈ V₀, π v = ∑ _v ∈ V₀, π (Sum.inl 0) :=
            Finset.sum_congr rfl fun v hv => by
              rcases Finset.mem_map.1 hv with ⟨a, _, rfl⟩; exact hπ_const0 a
        _ = P₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ v ∈ V₁, π v = P₁ := by
      calc ∑ v ∈ V₁, π v = ∑ _v ∈ V₁, π (Sum.inr 0) :=
            Finset.sum_congr rfl fun v hv => by
              rcases Finset.mem_map.1 hv with ⟨b, _, rfl⟩; exact hπ_const1 b
        _ = P₁ := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hcut_bal : P₀ * (p₀₁ * X₁ / s₀) = P₁ * (p₁₀ * X₀ / s₁) := by
    -- Sum `(Pᵀ *ᵥ π) v = π v` over `v ∈ V₀`, and split incoming sum over `V₀` and `V₁`
    have hstat_V0 : ∑ v ∈ V₀, ((weightBiasedMarkov D x)ᵀ *ᵥ π) v = P₀ := by
      calc ∑ v ∈ V₀, ((weightBiasedMarkov D x)ᵀ *ᵥ π) v = ∑ v ∈ V₀, π v :=
            Finset.sum_congr rfl fun v _ => congrFun hPπ v
        _ = ∑ _v ∈ V₀, π (Sum.inl 0) := Finset.sum_congr rfl fun v hv => by
            rcases Finset.mem_map.1 hv with ⟨a, _, rfl⟩; exact hπ_const0 a
        _ = P₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hexpand : ∑ v ∈ V₀, ((weightBiasedMarkov D x)ᵀ *ᵥ π) v =
        (∑ u ∈ V₀, ∑ v ∈ V₀, weightBiasedMarkov D x u v * π u) +
        ∑ u ∈ V₁, ∑ v ∈ V₀, weightBiasedMarkov D x u v * π u := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      have hsp : ∀ f : ((G ⧸ K₀) ⊕ (G ⧸ K₁)) → ℝ, ∑ u, f u = (∑ u ∈ V₀, f u) + ∑ u ∈ V₁, f u :=
        fun f => by rw [← Finset.sum_union hB.disj, hB.cover]
      exact hsp _
    have h00 : ∑ u ∈ V₀, ∑ v ∈ V₀, weightBiasedMarkov D x u v * π u =
        P₀ * ((d₀₀ : ℝ) / n₀ * X₀ / s₀) := by
      have hrow : ∀ u ∈ V₀, ∑ v ∈ V₀, weightBiasedMarkov D x u v * π u =
          π (Sum.inl 0) * ((d₀₀ : ℝ) / n₀ * X₀ / s₀) := by
        intro u hu
        rcases Finset.mem_map.1 hu with ⟨a, _, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk] at hu ⊢
        have hsu : StationaryQuadratic.outMass D x (Sum.inl a) = s₀ := by
          rw [(hm₀' _ hu).1, hs₀_eq]
        have hrew : ∀ v ∈ V₀, weightBiasedMarkov D x (Sum.inl a) v * π (Sum.inl a) =
            if D.adj (Sum.inl a) v then (X₀ / n₀ / s₀) * π (Sum.inl 0) else 0 := by
          intro v hv
          rcases Finset.mem_map.1 hv with ⟨a', _, rfl⟩
          dsimp only [Function.Embedding.coeFn_mk]
          simp only [StationaryQuadratic.weightBiasedMarkov, Matrix.of_apply,
            hsu, hx_const0 a', hπ_const0 a]
          have hx0 : x (Sum.inl 0) = X₀ / n₀ := by dsimp only [X₀]; field_simp [hn₀_pos.ne']
          rw [hx0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : V₀.filter (fun v => D.adj (Sum.inl a) v) = outNbhd D (Sum.inl a) ∩ V₀ := by
          ext v; simp [mem_outNbhd, and_comm]
        rw [hfilt, hB.out₀₀ _ hu]; ring
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
      dsimp only [P₀]; ring
    have h10 : ∑ u ∈ V₁, ∑ v ∈ V₀, weightBiasedMarkov D x u v * π u =
        P₁ * (p₁₀ * X₀ / s₁) := by
      have hrow : ∀ u ∈ V₁, ∑ v ∈ V₀, weightBiasedMarkov D x u v * π u =
          π (Sum.inr 0) * (p₁₀ * X₀ / s₁) := by
        intro u hu
        rcases Finset.mem_map.1 hu with ⟨b, _, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk] at hu ⊢
        have hsu : StationaryQuadratic.outMass D x (Sum.inr b) = s₁ := by
          rw [(hm₁' _ hu).1, hs₁_eq]
        have hrew : ∀ v ∈ V₀, weightBiasedMarkov D x (Sum.inr b) v * π (Sum.inr b) =
            if D.adj (Sum.inr b) v then (X₀ / n₀ / s₁) * π (Sum.inr 0) else 0 := by
          intro v hv
          rcases Finset.mem_map.1 hv with ⟨a', _, rfl⟩
          dsimp only [Function.Embedding.coeFn_mk]
          simp only [StationaryQuadratic.weightBiasedMarkov, Matrix.of_apply,
            hsu, hx_const0 a', hπ_const1 b]
          have hx0 : x (Sum.inl 0) = X₀ / n₀ := by dsimp only [X₀]; field_simp [hn₀_pos.ne']
          rw [hx0]; split_ifs <;> ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : V₀.filter (fun v => D.adj (Sum.inr b) v) = outNbhd D (Sum.inr b) ∩ V₀ := by
          ext v; simp [mem_outNbhd, and_comm]
        rw [hfilt, hB.out₁₀ _ hu]
        dsimp only [p₁₀, StationaryQuadratic.twoBlockQ]; ring
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
      dsimp only [P₁]; ring
    rw [hexpand, h00, h10] at hstat_V0
    have hsub : P₀ - P₀ * ((d₀₀ : ℝ) / n₀ * X₀ / s₀) = P₀ * (p₀₁ * X₁ / s₀) := by
      have h1 : P₀ - P₀ * ((d₀₀ : ℝ) / n₀ * X₀ / s₀) = P₀ * ((s₀ - (d₀₀ : ℝ) / n₀ * X₀) / s₀) := by
        field_simp [hs₀_pos.ne']
      rw [h1, hs₀_eq]; ring
    linarith
  -- Exact 2-orbit quadratic identity for `D_den * stationaryScore D x π`
  set D_den : ℝ := p₁₀ * X₀ * s₀ + p₀₁ * X₁ * s₁
  have hDden_pos : 0 < D_den :=
    add_pos (mul_pos (mul_pos hp₁₀_pos hX₀_pos) hs₀_pos) (mul_pos (mul_pos hp₀₁_pos hX₁_pos) hs₁_pos)
  have hP₀_div : P₀ / s₀ = p₁₀ * X₀ / D_den := by
    have h1 : (P₀ / s₀) * (p₀₁ * X₁) = (P₁ / s₁) * (p₁₀ * X₀) := by
      have := hcut_bal; field_simp [hs₀_pos.ne', hs₁_pos.ne'] at this ⊢; linarith
    have h2 : (P₀ / s₀) * D_den = p₁₀ * X₀ * (P₀ + P₁) := by
      dsimp only [D_den]
      have h3 : (P₀ / s₀) * (p₁₀ * X₀ * s₀) = p₁₀ * X₀ * P₀ := by field_simp [hs₀_pos.ne']
      have h4 : (P₀ / s₀) * (p₀₁ * X₁ * s₁) = p₁₀ * X₀ * P₁ := by
        calc (P₀ / s₀) * (p₀₁ * X₁ * s₁) = ((P₀ / s₀) * (p₀₁ * X₁)) * s₁ := by ring
          _ = ((P₁ / s₁) * (p₁₀ * X₀)) * s₁ := by rw [h1]
          _ = p₁₀ * X₀ * P₁ := by field_simp [hs₁_pos.ne']
      linarith
    rw [hP_sum, mul_one] at h2
    exact (eq_div_iff hDden_pos.ne').2 h2
  have hP₁_div : P₁ / s₁ = p₀₁ * X₁ / D_den := by
    have h1 : (P₀ / s₀) * (p₀₁ * X₁) = (P₁ / s₁) * (p₁₀ * X₀) := by
      have := hcut_bal; field_simp [hs₀_pos.ne', hs₁_pos.ne'] at this ⊢; linarith
    have h2 : (P₁ / s₁) * (p₁₀ * X₀) = (p₁₀ * X₀ / D_den) * (p₀₁ * X₁) := by
      rw [← h1, hP₀_div]
    have hpX_ne : p₁₀ * X₀ ≠ 0 := ne_of_gt (mul_pos hp₁₀_pos hX₀_pos)
    have h3 : (P₁ / s₁) * (p₁₀ * X₀) = (p₀₁ * X₁ / D_den) * (p₁₀ * X₀) := by rw [h2]; ring
    exact mul_right_cancel₀ hpX_ne h3
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  set s : ℝ := p₀₁ + p₁₀
  have hS_quad : D_den * StationaryQuadratic.stationaryScore D x π =
      p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 + (s * (1 - s) - 2 * p₀₁ * p₁₀) * X₀ * X₁ := by
    unfold StationaryQuadratic.stationaryScore
    have hsp : ∀ f : ((G ⧸ K₀) ⊕ (G ⧸ K₁)) → ℝ, ∑ v, f v = (∑ v ∈ V₀, f v) + ∑ v ∈ V₁, f v :=
      fun f => by rw [← Finset.sum_union hB.disj, hB.cover]
    rw [hsp]
    have hV0_sum : ∑ v ∈ V₀, π v * ((StationaryQuadratic.nonMass D x v -
        StationaryQuadratic.outMass D x v) / StationaryQuadratic.outMass D x v) =
        (P₀ / s₀) * (a₀ * X₀ + (1 - 2 * p₀₁ - p₁₀) * X₁) := by
      have hterm : ∀ v ∈ V₀, π v * ((StationaryQuadratic.nonMass D x v -
          StationaryQuadratic.outMass D x v) / StationaryQuadratic.outMass D x v) =
          (π (Sum.inl 0) / s₀) * (a₀ * X₀ + (1 - 2 * p₀₁ - p₁₀) * X₁) := by
        intro v hv
        rcases Finset.mem_map.1 hv with ⟨a, _, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk] at hv ⊢
        have hpart := StationaryQuadratic.oriented_vertex_partition_sum hOr x (Sum.inl a)
        have htot : mass x Finset.univ = X₀ + X₁ := by rw [hx_eq_block]; exact hmtot
        have hvx : x (Sum.inl a) = X₀ / n₀ := by
          rw [hx_const0 a]; dsimp only [X₀]; field_simp [hn₀_pos.ne']
        have houtv := (hm₀' _ hv).1
        have hinvv := (hm₀' _ hv).2
        have ha0_exp : a₀ * X₀ = X₀ - X₀ / n₀ - 3 * ((d₀₀ : ℝ) / n₀ * X₀) := by
          dsimp only [a₀, StationaryQuadratic.twoBlockA]; ring
        have hdiff : StationaryQuadratic.nonMass D x (Sum.inl a) -
            StationaryQuadratic.outMass D x (Sum.inl a) =
            a₀ * X₀ + (1 - 2 * p₀₁ - p₁₀) * X₁ := by linarith
        have hsu : StationaryQuadratic.outMass D x (Sum.inl a) = s₀ := by rw [houtv, hs₀_eq]
        rw [hπ_const0 a, hdiff, hsu]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      dsimp only [P₀]; ring
    have hV1_sum : ∑ v ∈ V₁, π v * ((StationaryQuadratic.nonMass D x v -
        StationaryQuadratic.outMass D x v) / StationaryQuadratic.outMass D x v) =
        (P₁ / s₁) * (a₁ * X₁ + (1 - p₀₁ - 2 * p₁₀) * X₀) := by
      have hterm : ∀ v ∈ V₁, π v * ((StationaryQuadratic.nonMass D x v -
          StationaryQuadratic.outMass D x v) / StationaryQuadratic.outMass D x v) =
          (π (Sum.inr 0) / s₁) * (a₁ * X₁ + (1 - p₀₁ - 2 * p₁₀) * X₀) := by
        intro v hv
        rcases Finset.mem_map.1 hv with ⟨b, _, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk] at hv ⊢
        have hpart := StationaryQuadratic.oriented_vertex_partition_sum hOr x (Sum.inr b)
        have htot : mass x Finset.univ = X₀ + X₁ := by rw [hx_eq_block]; exact hmtot
        have hvx : x (Sum.inr b) = X₁ / n₁ := by
          rw [hx_const1 b]; dsimp only [X₁]; field_simp [hn₁_pos.ne']
        have houtv := (hm₁' _ hv).1
        have hinvv := (hm₁' _ hv).2
        have ha1_exp : a₁ * X₁ = X₁ - X₁ / n₁ - 3 * ((d₁₁ : ℝ) / n₁ * X₁) := by
          dsimp only [a₁, StationaryQuadratic.twoBlockB]; ring
        have hdiff : StationaryQuadratic.nonMass D x (Sum.inr b) -
            StationaryQuadratic.outMass D x (Sum.inr b) =
            a₁ * X₁ + (1 - p₀₁ - 2 * p₁₀) * X₀ := by linarith
        have hsu : StationaryQuadratic.outMass D x (Sum.inr b) = s₁ := by rw [houtv, hs₁_eq]
        rw [hπ_const1 b, hdiff, hsu]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      dsimp only [P₁]; ring
    rw [hV0_sum, hV1_sum, hP₀_div, hP₁_div]
    dsimp only [s]
    field_simp [hDden_pos.ne']; ring
  -- Now prove `Q₂ ≥ 0` directly from `twoOrbit_abelian_kneser_density_slack`!
  obtain ⟨ha₀_nn, ha₁_nn, hs_le1, k, r₁, r₂, hk_ge2, _, _, _,
    hp01_le, hp10_le, ha0_ge, ha1_ge⟩ :=
    twoOrbit_abelian_kneser_density_slack K₀ K₁ hinv hSC hQ
  have hQ₂_nn : 0 ≤ p₁₀ * a₀ * X₀ ^ 2 + p₀₁ * a₁ * X₁ ^ 2 +
      (s * (1 - s) - 2 * p₀₁ * p₁₀) * X₀ * X₁ :=
    twoOrbit_kneser_quadratic_nonneg ha₀_nn ha₁_nn ha₀_lt1 ha₁_lt1 hp₀₁_pos hp₁₀_pos hs_le1
      hX₀_pos hX₁_pos hrow0 hrow1 hk_ge2 hp01_le hp10_le ha0_ge ha1_ge
  have hS_nn : 0 ≤ StationaryQuadratic.stationaryScore D x π :=
    nonneg_of_mul_nonneg_right
      (by linarith [hS_quad, hQ₂_nn] : 0 ≤ D_den * StationaryQuadratic.stationaryScore D x π)
      hDden_pos
  have hσ_ge1 : 1 ≤ ∑ v, x v :=
    sum_x_ge_one_of_stationaryScore_nonneg hOr hcardD hSC hx hload hπ_pos hπ_sum hPπ hS_nn
  exact ⟨hS_nn, hσ_ge1, twoOrbit_abelian_weighted_ch3 K₀ K₁ hinv hQ⟩

/-! ### 5.3 Neon #46 Theorem 3 — Closed-Form All-`q` (`q ≥ 3`) Refutation of Raw Uncancelled Eq. (14) -/

/-- Self-converse tight `QFree(q)` SBA `D_q = C_{q+1}[C_{q+1}, K_1, ..., K_1]` of order `2q + 1`
(`q ≥ 3`), represented on `Fin (q + 1) ⊕ Fin q` (fiber `0 = C_{q+1}` on `inl`, singletons `1..q`
on `inr`). -/
def refutationBlowupDigraph (q : ℕ) (hq : 3 ≤ q) : Digraph (Fin (q + 1) ⊕ Fin q) where
  adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => b.val = (a.val + 1) % (q + 1)
    | Sum.inl _, Sum.inr r => r.val = 0
    | Sum.inr r, Sum.inr r' => r'.val = r.val + 1
    | Sum.inr r, Sum.inl _ => r.val = q - 1
  loopless := fun u h => by
    cases u with
    | inl a =>
      change a.val = (a.val + 1) % (q + 1) at h
      have ha : a.val < q + 1 := a.isLt
      by_cases hlt : a.val < q
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · have haq : a.val = q := by omega
        rw [haq, Nat.mod_self] at h; omega
    | inr r => change r.val = r.val + 1 at h; omega

/-- **Neon #46 Theorem 3 — Closed-Form All-`q` (`q ≥ 3`) Refutation of Raw Uncancelled Eq. (14):**
On the self-converse tight `QFree(q)` digraph `D_q = C_{q+1}[C_{q+1}, K_1^q]` of order `2q + 1`:
1. `D_q` is strongly connected, `QFree D_q q`, and self-converse via an explicit reversal `rev`;
2. `x = y > 0` solves BOTH `(I + q A) x = 1` and `(I + q A)ᵀ x = 1`, with `σ = ∑ x = 1`,
   `J_t = 0`, and `S^{(q)}_{D_q}(x) = 0`;
3. For every `1 ≤ k ≤ q - 2`,
   `J'_k := ∑ i, ∑ j, π i * (P ^ k) i j * (s j / s i) - 1 = (1 - (q + 2)⁻¹ ^ k) / ((q + 1) * (q² + 2q + 2)) > 0`;
4. Consequently, BOTH forward and reverse raw uncancelled Eq. (14) scores are strictly negative:
   `S^{(q)}_full(D_q, x, π) = S^{(q)}_full(D_q.op, x, π ∘ rev) = -∑_{k=1}^{q-2} J'_k < 0`. -/
theorem raw_eq14_allQ_refutation {q : ℕ} (hq : 3 ≤ q) :
    let V := Fin (q + 1) ⊕ Fin q
    let D := refutationBlowupDigraph q hq
    let Q : ℝ := (q : ℝ)
    Fintype.card V = 2 * q + 1 ∧
    D.IsStronglyConnected ∧
    GaloisResidual.QFree D q ∧
    ∃ (x π : V → ℝ) (rev : V ≃ V),
      (∀ u v : V, D.op.adj u v ↔ D.adj (rev u) (rev v)) ∧
      (∀ v : V, x (rev v) = x v) ∧
      (∀ v : V, 0 < x v) ∧
      (∑ v : V, x v = 1) ∧
      (StationaryQuadratic.loadMatrix D Q *ᵥ x = fun _ => 1) ∧
      ((StationaryQuadratic.loadMatrix D Q)ᵀ *ᵥ x = fun _ => 1) ∧
      (∀ v : V, 0 < π v) ∧
      (∑ v : V, π v = 1) ∧
      ((weightBiasedMarkov D x)ᵀ *ᵥ π = π) ∧
      (∑ i : V, π i * (mass x (inNbhd D i) / mass x (outNbhd D i)) = 1) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ q - 2 →
        (∑ i : V, ∑ j : V, π i * ((weightBiasedMarkov D x) ^ k) i j *
            (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1 =
          (1 - (Q + 2)⁻¹ ^ k) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2)) ∧
        0 < (∑ i : V, ∑ j : V, π i * ((weightBiasedMarkov D x) ^ k) i j *
            (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1) ∧
      (let S_full :=
          ((∑ v : V, x v) - 1) * (∑ i : V, π i / mass x (outNbhd D i)) -
          ((∑ i : V, π i * (mass x (inNbhd D i) / mass x (outNbhd D i))) - 1) -
          ∑ k ∈ Finset.Icc 1 (q - 2),
            ((∑ i : V, ∑ j : V, π i * ((weightBiasedMarkov D x) ^ k) i j *
                (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1)
        let π_rev : V → ℝ := fun v => π (rev v)
        let S_full_op :=
          ((∑ v : V, x v) - 1) * (∑ i : V, π_rev i / mass x (outNbhd D.op i)) -
          ((∑ i : V, π_rev i * (mass x (inNbhd D.op i) / mass x (outNbhd D.op i))) - 1) -
          ∑ k ∈ Finset.Icc 1 (q - 2),
            ((∑ i : V, ∑ j : V, π_rev i * ((weightBiasedMarkov D.op x) ^ k) i j *
                (mass x (outNbhd D.op j) / mass x (outNbhd D.op i))) - 1)
        S_full = -∑ k ∈ Finset.Icc 1 (q - 2),
          (1 - (Q + 2)⁻¹ ^ k) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2)) ∧
        S_full < 0 ∧ S_full_op = S_full ∧ S_full_op < 0) := by
  intro V D Q
  have hQ3 : (3 : ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hq
  have hQ1_pos : 0 < Q + 1 := by linarith
  have hQ2_pos : 0 < Q + 2 := by linarith
  have hden_pos : 0 < Q ^ 2 + 2 * Q + 2 := by nlinarith
  have hcard : Fintype.card V = 2 * q + 1 := by
    simp only [V, Fintype.card_sum, Fintype.card_fin]; omega
  -- Strong connectivity of `D`
  have hSC : D.IsStronglyConnected := by
    have hr_chain : ∀ (r₁ r₂ : Fin q), r₁.val ≤ r₂.val → D.Reaches (Sum.inr r₁) (Sum.inr r₂) := by
      intro r₁ r₂ hle
      suffices ∀ d : ℕ, ∀ (r : Fin q) (h : r.val + d < q),
          D.Reaches (Sum.inr r) (Sum.inr ⟨r.val + d, h⟩) by
        have h1 := this (r₂.val - r₁.val) r₁ (by omega)
        have hfin : (⟨r₁.val + (r₂.val - r₁.val), by omega⟩ : Fin q) = r₂ := Fin.ext (by dsimp; omega)
        rwa [hfin] at h1
      intro d
      induction d with
      | zero => intro r _; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro r h
        have hstep : D.adj (Sum.inr r) (Sum.inr ⟨r.val + 1, by omega⟩) := rfl
        have hrest := ih ⟨r.val + 1, by omega⟩ (by dsimp; omega)
        have hfin : (⟨r.val + 1 + d, by omega⟩ : Fin q) = ⟨r.val + (d + 1), h⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at hrest
        exact Relation.ReflTransGen.head hstep hrest
    let r0 : Fin q := ⟨0, by omega⟩
    let rL : Fin q := ⟨q - 1, by omega⟩
    have h0L : D.Reaches (Sum.inr r0) (Sum.inr rL) := hr_chain r0 rL (by dsimp [r0, rL]; omega)
    have hto0 : ∀ u : V, D.Reaches u (Sum.inr r0) := fun u => by
      cases u with
      | inl a => exact Relation.ReflTransGen.single (rfl : D.adj (Sum.inl a) (Sum.inr r0))
      | inr r =>
        have hstep1 : D.adj (Sum.inr rL) (Sum.inl 0) := rfl
        have hstep2 : D.adj (Sum.inl 0) (Sum.inr r0) := rfl
        exact (hr_chain r rL (by have := r.isLt; dsimp [rL]; omega)).trans
          (Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2))
    have hfrom0 : ∀ v : V, D.Reaches (Sum.inr r0) v := fun v => by
      cases v with
      | inl b => exact h0L.trans (Relation.ReflTransGen.single (rfl : D.adj (Sum.inr rL) (Sum.inl b)))
      | inr r => exact hr_chain r0 r (by dsimp [r0]; omega)
    intro u v; exact (hto0 u).trans (hfrom0 v)
  -- `QFree D q` via projection onto the `(q + 1)`-cycle base
  have hQfree : GaloisResidual.QFree D q := by
    let proj : V → Fin (q + 1) := fun u =>
      match u with
      | Sum.inl _ => 0
      | Sum.inr r => ⟨r.val + 1, by omega⟩
    have hwalk : ∀ (m : ℕ) (u v : V), ReachIn D m u v →
        (∃ a b : Fin (q + 1), u = Sum.inl a ∧ v = Sum.inl b ∧ b.val = (a.val + m) % (q + 1)) ∨
        (∃ s : ℕ, 1 ≤ s ∧ s ≤ m ∧ (proj v).val = ((proj u).val + s) % (q + 1)) ∨
        (m = 0 ∧ u = v) := by
      intro m
      induction m with
      | zero => intro u v h; exact Or.inr (Or.inr ⟨rfl, h⟩)
      | succ m ih =>
        rintro u v ⟨w, huw, hwv⟩
        have hstep := ih w v hwv
        cases u with
        | inl a =>
          cases w with
          | inl c =>
            change c.val = (a.val + 1) % (q + 1) at huw
            rcases hstep with ⟨c', b, hcc', rfl, hcb⟩ | ⟨s, hs1, hsm, hpr⟩ | ⟨rfl, rfl⟩
            · cases hcc'
              left; refine ⟨a, b, rfl, rfl, ?_⟩
              rw [hcb, huw, Nat.mod_add_mod, add_assoc, add_comm 1 m]
            · right; left; exact ⟨s, hs1, by omega, hpr⟩
            · left; exact ⟨a, c, rfl, rfl, huw⟩
          | inr r =>
            change r.val = 0 at huw
            have hpw : (proj (Sum.inr r)).val = 1 := by dsimp [proj]; omega
            rcases hstep with ⟨_, _, hne, _, _⟩ | ⟨s, hs1, hsm, hpr⟩ | ⟨rfl, rfl⟩
            · cases hne
            · right; left; refine ⟨s + 1, by omega, by omega, ?_⟩
              rw [hpr, hpw]; dsimp [proj]; rw [Nat.zero_add, add_comm 1 s]
            · right; left; refine ⟨1, le_rfl, by omega, ?_⟩
              rw [hpw]; dsimp [proj]; exact (Nat.mod_eq_of_lt (by omega : 1 < q + 1)).symm
        | inr r =>
          cases w with
          | inl c =>
            change r.val = q - 1 at huw
            have hpu : (proj (Sum.inr r)).val = q := by dsimp [proj]; omega
            have hpw : (proj (Sum.inl c)).val = 0 := rfl
            rcases hstep with ⟨_, b, _, rfl, _⟩ | ⟨s, hs1, hsm, hpr⟩ | ⟨rfl, rfl⟩
            · right; left; refine ⟨1, le_rfl, by omega, ?_⟩
              change (0 : ℕ) = (r.val + 1 + 1) % (q + 1)
              rw [show r.val + 1 + 1 = q + 1 by omega, Nat.mod_self]
            · right; left; refine ⟨s + 1, by omega, by omega, ?_⟩
              rw [hpr, hpw, hpu, Nat.zero_add]
              have : (q + (s + 1)) % (q + 1) = (q + 1 + s) % (q + 1) := by congr 1; omega
              rw [this, Nat.add_mod_left]
            · right; left; refine ⟨1, le_rfl, by omega, ?_⟩
              change (0 : ℕ) = (r.val + 1 + 1) % (q + 1)
              rw [show r.val + 1 + 1 = q + 1 by omega, Nat.mod_self]
          | inr r' =>
            change r'.val = r.val + 1 at huw
            have hpu' : (proj (Sum.inr r')).val = (proj (Sum.inr r)).val + 1 := by dsimp [proj]; omega
            rcases hstep with ⟨_, _, hne, _, _⟩ | ⟨s, hs1, hsm, hpr⟩ | ⟨rfl, rfl⟩
            · cases hne
            · right; left; refine ⟨s + 1, by omega, by omega, ?_⟩
              rw [hpr, hpu', add_assoc, add_comm 1 s]
            · right; left; refine ⟨1, le_rfl, by omega, ?_⟩
              rw [hpu', Nat.mod_eq_of_lt (by have := r'.isLt; dsimp [proj]; omega)]
    intro m hm1 hmq ⟨u, hcyc⟩
    rcases hwalk m u u hcyc with ⟨a, b, hu1, hu2, hab⟩ | ⟨s, hs1, hsm, hpr⟩ | ⟨hm0, _⟩
    · rw [hu1] at hu2; cases hu2
      have ha : a.val < q + 1 := a.isLt
      by_cases hlt : a.val + m < q + 1
      · rw [Nat.mod_eq_of_lt hlt] at hab; omega
      · have h2 : a.val + m = (a.val + m - (q + 1)) + (q + 1) := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · have hp : (proj u).val < q + 1 := (proj u).isLt
      by_cases hlt : (proj u).val + s < q + 1
      · rw [Nat.mod_eq_of_lt hlt] at hpr; omega
      · have h2 : (proj u).val + s = ((proj u).val + s - (q + 1)) + (q + 1) := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hpr; omega
    · omega
  -- Explicit `x`, `π`, and self-converse reversal `rev`
  let x : V → ℝ := fun u => match u with
    | Sum.inl _ => 1 / (Q + 1) ^ 2
    | Sum.inr _ => 1 / (Q + 1)
  let π : V → ℝ := fun u => match u with
    | Sum.inl _ => (Q + 2) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2))
    | Sum.inr _ => (Q + 1) / (Q ^ 2 + 2 * Q + 2)
  let revFun : V → V := fun u => match u with
    | Sum.inl a => Sum.inl ⟨(q + 1 - a.val) % (q + 1), Nat.mod_lt _ (by omega)⟩
    | Sum.inr r => Sum.inr ⟨q - 1 - r.val, by have := r.isLt; omega⟩
  have hrev_inv : ∀ u : V, revFun (revFun u) = u := fun u => by
    cases u with
    | inl a =>
      simp only [revFun]; congr 1; apply Fin.ext
      have ha : a.val < q + 1 := a.isLt
      by_cases h0 : a.val = 0
      · simp [h0]
      · have h1 : (q + 1 - a.val) % (q + 1) = q + 1 - a.val := Nat.mod_eq_of_lt (by omega)
        dsimp only
        rw [h1, show q + 1 - (q + 1 - a.val) = a.val by omega, Nat.mod_eq_of_lt ha]
    | inr r =>
      simp only [revFun]; congr 1; apply Fin.ext
      have hr : r.val < q := r.isLt; dsimp; omega
  let rev : V ≃ V := ⟨revFun, revFun, hrev_inv, hrev_inv⟩
  have hrev_adj_fwd : ∀ u v : V, D.op.adj u v → D.adj (rev u) (rev v) := by
    intro u v
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
        change av = (bv + 1) % (q + 1) →
          (q + 1 - bv) % (q + 1) = ((q + 1 - av) % (q + 1) + 1) % (q + 1)
        intro h; rw [h]
        by_cases hb0 : bv = 0
        · subst hb0
          rw [Nat.sub_zero, Nat.mod_self, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < q + 1),
            show q + 1 - 1 = q by omega,
            Nat.mod_eq_of_lt (by omega : q < q + 1), Nat.mod_self]
        · by_cases hb_lt : bv < q
          · rw [Nat.mod_eq_of_lt (by omega : bv + 1 < q + 1),
              Nat.mod_eq_of_lt (by omega : q + 1 - bv < q + 1),
              Nat.mod_eq_of_lt (by omega : q + 1 - (bv + 1) < q + 1),
              show q + 1 - (bv + 1) + 1 = q + 1 - bv by omega,
              Nat.mod_eq_of_lt (by omega : q + 1 - bv < q + 1)]
          · have hbq : bv = q := by omega
            rw [hbq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_add,
              show q + 1 - q = 1 by omega]
      | inr r =>
        change r.val = q - 1 → q - 1 - r.val = 0
        have hr : r.val < q := r.isLt; omega
    | inr r =>
      cases v with
      | inl b =>
        change r.val = 0 → q - 1 - r.val = q - 1
        have hr : r.val < q := r.isLt; omega
      | inr r' =>
        change r.val = r'.val + 1 → q - 1 - r'.val = q - 1 - r.val + 1
        have hr : r.val < q := r.isLt; have hr' : r'.val < q := r'.isLt; omega
  have hrev_adj : ∀ u v : V, D.op.adj u v ↔ D.adj (rev u) (rev v) := fun u v =>
    ⟨hrev_adj_fwd u v, fun h => by
      have h' := hrev_adj_fwd (rev v) (rev u) h
      rwa [show rev (rev v) = v from hrev_inv v, show rev (rev u) = u from hrev_inv u] at h'⟩
  have hx_rev : ∀ v : V, x (rev v) = x v := fun v => by cases v <;> rfl
  have hx_pos : ∀ v : V, 0 < x v := fun v => by cases v <;> dsimp [x] <;> positivity
  have hπ_pos : ∀ v : V, 0 < π v := fun v => by cases v <;> dsimp [π] <;> positivity
  have hx_sum : ∑ v : V, x v = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hQ1_pos.ne']; ring
  have hπ_sum : ∑ v : V, π v = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [π, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [hQ1_pos.ne', hden_pos.ne']; ring
  -- Explicit out-masses `s` and in-masses `t` (`s = t` everywhere!)
  set s₀ : ℝ := (Q + 2) / (Q + 1) ^ 2
  set s₁ : ℝ := 1 / (Q + 1)
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₁_pos : 0 < s₁ := by positivity
  have hs_inl : ∀ a : Fin (q + 1), mass x (outNbhd D (Sum.inl a)) = s₀ := fun a => by
    let nxt : Fin (q + 1) := ⟨(a.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
    let r0 : Fin q := ⟨0, by omega⟩
    have hout : outNbhd D (Sum.inl a) = {Sum.inl nxt, Sum.inr r0} := by
      ext u; cases u with
      | inl b => simp [mem_outNbhd, D, refutationBlowupDigraph, nxt, Fin.ext_iff]
      | inr r => simp [mem_outNbhd, D, refutationBlowupDigraph, r0, Fin.ext_iff]
    unfold mass
    rw [hout, Finset.sum_pair (by simp)]
    dsimp only [x, s₀]; field_simp [hQ1_pos.ne']; ring
  have hs_inr : ∀ r : Fin q, mass x (outNbhd D (Sum.inr r)) = s₁ := fun r => by
    by_cases hlast : r.val = q - 1
    · have hout : outNbhd D (Sum.inr r) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext u; cases u with
        | inl b => simp [mem_outNbhd, D, refutationBlowupDigraph, hlast]
        | inr r' =>
          have hr' : r'.val < q := r'.isLt
          simp only [mem_outNbhd, D, refutationBlowupDigraph, hlast, Finset.mem_map, Finset.mem_univ,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
          omega
      unfold mass
      rw [hout, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, s₁]
      dsimp only [Q]; push_cast; field_simp [hQ1_pos.ne']
    · have hr_lt : r.val + 1 < q := by have := r.isLt; omega
      let r' : Fin q := ⟨r.val + 1, hr_lt⟩
      have hout : outNbhd D (Sum.inr r) = {Sum.inr r'} := by
        ext u; cases u with
        | inl b => simp [mem_outNbhd, D, refutationBlowupDigraph, hlast]
        | inr r'' => simp [mem_outNbhd, D, refutationBlowupDigraph, r', Fin.ext_iff]
      unfold mass; rw [hout, Finset.sum_singleton]
  have ht_eq_s : ∀ v : V, mass x (inNbhd D v) = mass x (outNbhd D v) := fun v => by
    have hin_eq : inNbhd D v = (outNbhd D (rev v)).map rev.symm.toEmbedding := by
      ext u; simp only [mem_inNbhd, Finset.mem_map, mem_outNbhd, Equiv.coe_toEmbedding]
      constructor
      · intro huv
        exact ⟨rev u, (hrev_adj v u).1 huv, rev.symm_apply_apply u⟩
      · rintro ⟨w, hvw, rfl⟩
        have h1 := (hrev_adj v (rev.symm w)).2 (by simpa using hvw)
        exact h1
    unfold mass
    rw [hin_eq, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding]
    have hcongr : ∑ w ∈ outNbhd D (rev v), x (rev.symm w) = mass x (outNbhd D (rev v)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have := hx_rev (rev.symm w); simpa using this.symm
    rw [hcongr]
    change mass x (outNbhd D (rev v)) = mass x (outNbhd D v)
    cases v with
    | inl a => simp only [rev, revFun, Equiv.coe_fn_mk]; rw [hs_inl, hs_inl]
    | inr r => simp only [rev, revFun, Equiv.coe_fn_mk]; rw [hs_inr, hs_inr]
  -- Primal and dual exact load equations `(I + q A) x = 1` and `(I + q A)ᵀ x = 1`
  have hload : StationaryQuadratic.loadMatrix D Q *ᵥ x = fun _ => 1 := by
    ext v
    rw [StationaryQuadratic.loadMatrix_mulVec]
    unfold StationaryQuadratic.outMass
    cases v with
    | inl a => rw [hs_inl a]; dsimp only [x, s₀]; field_simp [hQ1_pos.ne']; ring
    | inr r => rw [hs_inr r]; dsimp only [x, s₁]; field_simp [hQ1_pos.ne']; ring
  have hloadT : (StationaryQuadratic.loadMatrix D Q)ᵀ *ᵥ x = fun _ => 1 := by
    ext v
    rw [StationaryQuadratic.loadMatrix_transpose_mulVec]
    unfold StationaryQuadratic.inMass
    rw [ht_eq_s v]
    have hv := congrFun hload v
    rwa [StationaryQuadratic.loadMatrix_mulVec] at hv
  -- Transition entries of `P = weightBiasedMarkov D x`
  let P := weightBiasedMarkov D x
  set p : ℝ := (Q + 2)⁻¹
  have hp_pos : 0 < p := inv_pos.2 hQ2_pos
  have hP_inl_inl : ∀ a b : Fin (q + 1),
      P (Sum.inl a) (Sum.inl b) = if b.val = (a.val + 1) % (q + 1) then p else 0 := fun a b => by
    simp only [P, StationaryQuadratic.weightBiasedMarkov,
      StationaryQuadratic.outMass, Matrix.of_apply, hs_inl a]
    split_ifs with h1 h2 h2
    · dsimp only [x, s₀, p]; field_simp [hQ1_pos.ne', hQ2_pos.ne']
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · rfl
  have hP_inl_inr : ∀ (a : Fin (q + 1)) (r : Fin q),
      P (Sum.inl a) (Sum.inr r) = if r.val = 0 then 1 - p else 0 := fun a r => by
    simp only [P, StationaryQuadratic.weightBiasedMarkov,
      StationaryQuadratic.outMass, Matrix.of_apply, hs_inl a]
    split_ifs with h1 h2 h2
    · dsimp only [x, s₀, p]; field_simp [hQ1_pos.ne', hQ2_pos.ne']; ring
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · rfl
  have hP_inr_inr : ∀ r r' : Fin q,
      P (Sum.inr r) (Sum.inr r') = if r'.val = r.val + 1 then 1 else 0 := fun r r' => by
    simp only [P, StationaryQuadratic.weightBiasedMarkov,
      StationaryQuadratic.outMass, Matrix.of_apply, hs_inr r]
    split_ifs with h1 h2 h2
    · dsimp only [x, s₁]; exact div_self (ne_of_gt (by positivity))
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · rfl
  have hP_inr_inl : ∀ (r : Fin q) (b : Fin (q + 1)),
      P (Sum.inr r) (Sum.inl b) = if r.val = q - 1 then 1 / (Q + 1) else 0 := fun r b => by
    simp only [P, StationaryQuadratic.weightBiasedMarkov,
      StationaryQuadratic.outMass, Matrix.of_apply, hs_inr r]
    split_ifs with h1 h2 h2
    · dsimp only [x, s₁]; field_simp [hQ1_pos.ne']
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · rfl
  -- Verify `Pᵀ *ᵥ π = π`
  have hPπ : Pᵀ *ᵥ π = π := by
    ext v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type]
    cases v with
    | inl b =>
      simp_rw [hP_inl_inl, hP_inr_inl]
      let prev : Fin (q + 1) := ⟨(b.val + q) % (q + 1), Nat.mod_lt _ (by omega)⟩
      have hprev : ∀ a : Fin (q + 1), (b.val = (a.val + 1) % (q + 1)) ↔ a = prev := by
        intro a
        have ha : a.val < q + 1 := a.isLt; have hb : b.val < q + 1 := b.isLt
        constructor
        · intro h; apply Fin.ext; dsimp only [prev]
          rw [h, Nat.mod_add_mod]
          have : a.val + 1 + q = a.val + (q + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        · rintro rfl; dsimp only [prev]
          rw [Nat.mod_add_mod]
          have : b.val + q + 1 = b.val + (q + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      have h1 : ∑ a : Fin (q + 1), (if b.val = (a.val + 1) % (q + 1) then p else 0) * π (Sum.inl a) =
          p * π (Sum.inl prev) := by
        rw [Finset.sum_eq_single prev]
        · simp [(hprev prev).2 rfl]
        · intro a _ hne; simp [mt (hprev a).1 hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      let rL : Fin q := ⟨q - 1, by omega⟩
      have h2 : ∑ r : Fin q, (if r.val = q - 1 then 1 / (Q + 1) else 0) * π (Sum.inr r) =
          1 / (Q + 1) * π (Sum.inr rL) := by
        rw [Finset.sum_eq_single rL]
        · simp [rL]
        · intro r _ hne; have : r.val ≠ q - 1 := fun hv => hne (Fin.ext hv); simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, h2]
      dsimp only [π, p]; field_simp [hQ1_pos.ne', hQ2_pos.ne', hden_pos.ne']; ring
    | inr r =>
      simp_rw [hP_inl_inr, hP_inr_inr]
      by_cases hr0 : r.val = 0
      · have h2 : ∑ r' : Fin q, (if r.val = r'.val + 1 then (1 : ℝ) else 0) * π (Sum.inr r') = 0 :=
          Finset.sum_eq_zero fun r' _ => by
            have hne : r.val ≠ r'.val + 1 := by omega
            simp only [hne, ↓reduceIte, zero_mul]
        rw [h2, add_zero]
        simp only [hr0, ↓reduceIte, π, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, p]
        push_cast; field_simp [hQ1_pos.ne', hQ2_pos.ne', hden_pos.ne']; ring
      · have h1 : ∑ a : Fin (q + 1), (if r.val = 0 then 1 - p else 0) * π (Sum.inl a) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [hr0]
        rw [h1, zero_add]
        let rprev : Fin q := ⟨r.val - 1, by have := r.isLt; omega⟩
        rw [Finset.sum_eq_single rprev]
        · have : r.val = rprev.val + 1 := by dsimp [rprev]; omega
          simp [this, π]
        · intro r' _ hne
          have : r.val ≠ r'.val + 1 := fun h => hne (Fin.ext (by dsimp [rprev]; omega))
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
  have hJt_eq1 : ∑ i : V, π i * (mass x (inNbhd D i) / mass x (outNbhd D i)) = 1 := by
    have h1 : ∀ i : V, π i * (mass x (inNbhd D i) / mass x (outNbhd D i)) = π i := fun i => by
      rw [ht_eq_s i]
      have hs0 : mass x (outNbhd D i) ≠ 0 := by
        cases i with
        | inl a => rw [hs_inl a]; exact hs₀_pos.ne'
        | inr r => rw [hs_inr r]; exact hs₁_pos.ne'
      rw [div_self hs0, mul_one]
    simp_rw [h1, hπ_sum]
  -- Row-stochasticity of `P` and `k`-step `inr`-exit probabilities for `k ≤ q`
  have hO_D : ∀ v : V, (outNbhd D v).Nonempty :=
    (strong_card_ge_two_nbhd_nonempty (by omega : 2 ≤ Fintype.card V) hSC).1
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hx_pos hO_D
  have hPk_inr : ∀ (k : ℕ) (r : Fin q), r.val + k < q →
      ∑ j : Fin q, (P ^ k) (Sum.inr r) (Sum.inr j) = 1 := by
    intro k
    induction k with
    | zero =>
      intro r _
      simp only [pow_zero, Matrix.one_apply, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    | succ k ih =>
      intro r hrk
      rw [pow_succ']
      have hmul : ∀ j : Fin q, (P * P ^ k) (Sum.inr r) (Sum.inr j) =
          (P ^ k) (Sum.inr ⟨r.val + 1, by omega⟩) (Sum.inr j) := fun j => by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, hP_inr_inl, hP_inr_inr]
        have hnotL : r.val ≠ q - 1 := by omega
        simp only [hnotL, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
        let rnxt : Fin q := ⟨r.val + 1, by omega⟩
        rw [Finset.sum_eq_single rnxt]
        · simp [rnxt]
        · intro r' _ hne
          have : r'.val ≠ r.val + 1 := fun h => hne (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hmul]
      exact ih ⟨r.val + 1, by omega⟩ (by dsimp; omega)
  have hPk_inl : ∀ (k : ℕ), k ≤ q → ∀ (a : Fin (q + 1)),
      ∑ j : Fin q, (P ^ k) (Sum.inl a) (Sum.inr j) = 1 - p ^ k := by
    intro k
    induction k with
    | zero =>
      intro _ a
      simp [pow_zero]
    | succ k ih =>
      intro hk a
      rw [pow_succ']
      let nxt : Fin (q + 1) := ⟨(a.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
      let r0 : Fin q := ⟨0, by omega⟩
      have hmul : ∀ j : Fin q, (P * P ^ k) (Sum.inl a) (Sum.inr j) =
          p * (P ^ k) (Sum.inl nxt) (Sum.inr j) + (1 - p) * (P ^ k) (Sum.inr r0) (Sum.inr j) := fun j => by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, hP_inl_inl, hP_inl_inr]
        have h1 : ∑ b : Fin (q + 1), (if b.val = (a.val + 1) % (q + 1) then p else 0) *
            (P ^ k) (Sum.inl b) (Sum.inr j) = p * (P ^ k) (Sum.inl nxt) (Sum.inr j) := by
          rw [Finset.sum_eq_single nxt]
          · simp [nxt]
          · intro b _ hne; have : b.val ≠ (a.val + 1) % (q + 1) := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : ∑ r : Fin q, (if r.val = 0 then 1 - p else 0) * (P ^ k) (Sum.inr r) (Sum.inr j) =
            (1 - p) * (P ^ k) (Sum.inr r0) (Sum.inr j) := by
          rw [Finset.sum_eq_single r0]
          · simp [r0]
          · intro r _ hne; have : r.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2]
      simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [ih (by omega) nxt, hPk_inr k r0 (by dsimp [r0]; omega)]
      ring
  -- Exact closed form of `J'_k` for every `1 ≤ k ≤ q - 2`
  have hJk : ∀ k : ℕ, 1 ≤ k → k ≤ q - 2 →
      (∑ i : V, ∑ j : V, π i * (P ^ k) i j *
          (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1 =
        (1 - (Q + 2)⁻¹ ^ k) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2)) ∧
      0 < (∑ i : V, ∑ j : V, π i * (P ^ k) i j *
          (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1 := by
    intro k hk1 hk2
    have hP1k : (P ^ k) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := markov_pow_mulVec_ones hP1 k
    have hPπk : (P ^ k)ᵀ *ᵥ π = π := markov_pow_transpose_mulVec_stat hPπ k
    have htot1 : ∑ i : V, ∑ j : V, π i * (P ^ k) i j = 1 := by
      have hrow : ∀ i : V, ∑ j : V, π i * (P ^ k) i j = π i := fun i => by
        rw [← Finset.mul_sum]
        have hi := congrFun hP1k i
        simp only [Matrix.mulVec, dotProduct, mul_one] at hi
        rw [hi, mul_one]
      simp_rw [hrow, hπ_sum]
    have hcross01 : ∑ a : Fin (q + 1), ∑ r : Fin q, π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inr r) =
        ((Q + 2) / (Q ^ 2 + 2 * Q + 2)) * (1 - p ^ k) := by
      have hrow : ∀ a : Fin (q + 1),
          ∑ r : Fin q, π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inr r) =
          π (Sum.inl a) * (1 - p ^ k) := fun a => by
        rw [← Finset.mul_sum, hPk_inl k (by omega) a]
      simp_rw [hrow, π, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]; push_cast; field_simp [hQ1_pos.ne', hden_pos.ne']
    have hcross10 : ∑ r : Fin q, ∑ a : Fin (q + 1), π (Sum.inr r) * (P ^ k) (Sum.inr r) (Sum.inl a) =
        ((Q + 2) / (Q ^ 2 + 2 * Q + 2)) * (1 - p ^ k) := by
      have hrow0 : ∑ a : Fin (q + 1),
          ((∑ b : Fin (q + 1), π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inl b)) +
           ∑ r : Fin q, π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inr r)) =
          ∑ a : Fin (q + 1), π (Sum.inl a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hi := congrFun hP1k (Sum.inl a)
        simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_sum_type] at hi
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hi, mul_one]
      have hcol0 : ∑ b : Fin (q + 1),
          ((∑ a : Fin (q + 1), π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inl b)) +
           ∑ r : Fin q, π (Sum.inr r) * (P ^ k) (Sum.inr r) (Sum.inl b)) =
          ∑ b : Fin (q + 1), π (Sum.inl b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb := congrFun hPπk (Sum.inl b)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type] at hb
        have hc1 : ∑ a : Fin (q + 1), π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inl b) =
            ∑ a : Fin (q + 1), (P ^ k) (Sum.inl a) (Sum.inl b) * π (Sum.inl a) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        have hc2 : ∑ r : Fin q, π (Sum.inr r) * (P ^ k) (Sum.inr r) (Sum.inl b) =
            ∑ r : Fin q, (P ^ k) (Sum.inr r) (Sum.inl b) * π (Sum.inr r) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hc1, hc2]; exact hb
      rw [Finset.sum_add_distrib] at hrow0 hcol0
      rw [Finset.sum_comm (f := fun b a => π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inl b)),
        Finset.sum_comm (f := fun b r => π (Sum.inr r) * (P ^ k) (Sum.inr r) (Sum.inl b))] at hcol0
      linarith
    have hdiff : (∑ i : V, ∑ j : V, π i * (P ^ k) i j *
        (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1 =
        ∑ i : V, ∑ j : V, π i * (P ^ k) i j * (mass x (outNbhd D j) / mass x (outNbhd D i) - 1) := by
      have hrew : ∀ i j : V, π i * (P ^ k) i j * (mass x (outNbhd D j) / mass x (outNbhd D i) - 1) =
          π i * (P ^ k) i j * (mass x (outNbhd D j) / mass x (outNbhd D i)) - π i * (P ^ k) i j :=
        fun _ _ => by ring
      simp_rw [hrew, Finset.sum_sub_distrib, htot1]
    have hsplit : ∑ i : V, ∑ j : V, π i * (P ^ k) i j *
        (mass x (outNbhd D j) / mass x (outNbhd D i) - 1) =
        (∑ a : Fin (q + 1), ∑ r : Fin q, π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inr r) * (s₁ / s₀ - 1)) +
        (∑ r : Fin q, ∑ a : Fin (q + 1), π (Sum.inr r) * (P ^ k) (Sum.inr r) (Sum.inl a) * (s₀ / s₁ - 1)) := by
      rw [Fintype.sum_sum_type]
      have hL : ∀ a : Fin (q + 1), ∑ j : V, π (Sum.inl a) * (P ^ k) (Sum.inl a) j *
          (mass x (outNbhd D j) / mass x (outNbhd D (Sum.inl a)) - 1) =
          ∑ r : Fin q, π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inr r) * (s₁ / s₀ - 1) := fun a => by
        rw [Fintype.sum_sum_type]
        have h0 : ∑ b : Fin (q + 1), π (Sum.inl a) * (P ^ k) (Sum.inl a) (Sum.inl b) *
            (mass x (outNbhd D (Sum.inl b)) / mass x (outNbhd D (Sum.inl a)) - 1) = 0 :=
          Finset.sum_eq_zero fun b _ => by rw [hs_inl b, hs_inl a, div_self hs₀_pos.ne', sub_self, mul_zero]
        rw [h0, zero_add]
        exact Finset.sum_congr rfl fun r _ => by rw [hs_inr r, hs_inl a]
      have hR : ∀ r : Fin q, ∑ j : V, π (Sum.inr r) * (P ^ k) (Sum.inr r) j *
          (mass x (outNbhd D j) / mass x (outNbhd D (Sum.inr r)) - 1) =
          ∑ a : Fin (q + 1), π (Sum.inr r) * (P ^ k) (Sum.inr r) (Sum.inl a) * (s₀ / s₁ - 1) := fun r => by
        rw [Fintype.sum_sum_type]
        have h0 : ∑ r' : Fin q, π (Sum.inr r) * (P ^ k) (Sum.inr r) (Sum.inr r') *
            (mass x (outNbhd D (Sum.inr r')) / mass x (outNbhd D (Sum.inr r)) - 1) = 0 :=
          Finset.sum_eq_zero fun r' _ => by rw [hs_inr r', hs_inr r, div_self hs₁_pos.ne', sub_self, mul_zero]
        rw [h0, add_zero]
        exact Finset.sum_congr rfl fun a _ => by rw [hs_inl a, hs_inr r]
      rw [Finset.sum_congr rfl fun a _ => hL a, Finset.sum_congr rfl fun r _ => hR r]
    rw [hdiff, hsplit]
    simp_rw [← Finset.sum_mul]
    rw [hcross01, hcross10]
    have hval : ((Q + 2) / (Q ^ 2 + 2 * Q + 2)) * (1 - p ^ k) * (s₁ / s₀ - 1) +
        ((Q + 2) / (Q ^ 2 + 2 * Q + 2)) * (1 - p ^ k) * (s₀ / s₁ - 1) =
        (1 - (Q + 2)⁻¹ ^ k) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2)) := by
      dsimp only [s₀, s₁, p]
      field_simp [hQ1_pos.ne', hQ2_pos.ne', hden_pos.ne']; ring
    refine ⟨hval, ?_⟩
    rw [hval]
    have hp_lt1 : (Q + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hpk_lt1 : (Q + 2)⁻¹ ^ k < 1 := pow_lt_one₀ (by positivity) hp_lt1 (by omega)
    exact div_pos (by linarith) (by positivity)
  -- Assemble forward & reverse raw Eq. (14) strict negativity
  refine ⟨hcard, hSC, hQfree, x, π, rev, hrev_adj, hx_rev, hx_pos, hx_sum, hload, hloadT,
    hπ_pos, hπ_sum, hPπ, hJt_eq1, hJk, ?_⟩
  dsimp only
  have hS_full_eq : ((∑ v : V, x v) - 1) * (∑ i : V, π i / mass x (outNbhd D i)) -
      ((∑ i : V, π i * (mass x (inNbhd D i) / mass x (outNbhd D i))) - 1) -
      ∑ k ∈ Finset.Icc 1 (q - 2),
        ((∑ i : V, ∑ j : V, π i * (P ^ k) i j * (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1) =
      -∑ k ∈ Finset.Icc 1 (q - 2), (1 - (Q + 2)⁻¹ ^ k) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2)) := by
    rw [hx_sum, hJt_eq1, sub_self, zero_mul, sub_zero, zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
    exact (hJk k hk1 hk2).1
  have hS_full_neg : -∑ k ∈ Finset.Icc 1 (q - 2),
      (1 - (Q + 2)⁻¹ ^ k) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2)) < 0 := by
    have hne : (Finset.Icc 1 (q - 2)).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
    have hpos : 0 < ∑ k ∈ Finset.Icc 1 (q - 2),
        (1 - (Q + 2)⁻¹ ^ k) / ((Q + 1) * (Q ^ 2 + 2 * Q + 2)) := by
      refine Finset.sum_pos (fun k hk => ?_) hne
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hk2⟩
      have := (hJk k hk1 hk2)
      linarith
    linarith
  -- Transport `S_full_op = S_full` via the reversal isomorphism `rev`
  have hout_op : ∀ i : V, mass x (outNbhd D.op i) = mass x (outNbhd D (rev i)) := fun i => by
    have heq : outNbhd D.op i = (outNbhd D (rev i)).map rev.symm.toEmbedding := by
      ext u; simp only [mem_outNbhd, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨rev u, (hrev_adj i u).1 h, rev.symm_apply_apply u⟩
      · rintro ⟨w, hw, rfl⟩; exact (hrev_adj i (rev.symm w)).2 (by simpa using hw)
    unfold mass; rw [heq, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := hx_rev (rev.symm w); simpa using this.symm
  have hin_op : ∀ i : V, mass x (inNbhd D.op i) = mass x (inNbhd D (rev i)) := fun i => by
    have heq : inNbhd D.op i = (inNbhd D (rev i)).map rev.symm.toEmbedding := by
      ext u; simp only [mem_inNbhd, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨rev u, (hrev_adj u i).1 h, rev.symm_apply_apply u⟩
      · rintro ⟨w, hw, rfl⟩; exact (hrev_adj (rev.symm w) i).2 (by simpa using hw)
    unfold mass; rw [heq, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := hx_rev (rev.symm w); simpa using this.symm
  have hP_op : ∀ i j : V, weightBiasedMarkov D.op x i j = P (rev i) (rev j) := fun i j => by
    simp only [P, weightBiasedMarkov, StationaryQuadratic.weightBiasedMarkov,
      StationaryQuadratic.outMass, Matrix.of_apply, hrev_adj i j, hout_op i, hx_rev j]
  have hP_op_pow : ∀ (k : ℕ) (i j : V), ((weightBiasedMarkov D.op x) ^ k) i j = (P ^ k) (rev i) (rev j) := by
    intro k
    induction k with
    | zero => intro i j; simp [pow_zero, Matrix.one_apply, rev.injective.eq_iff]
    | succ k ih =>
      intro i j
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp rev (fun u => P (rev i) u * (P ^ k) u (rev j))]
      refine Finset.sum_congr rfl fun u _ => by rw [hP_op i u, ih u j]
  have hS_op_eq :
      ((∑ v : V, x v) - 1) * (∑ i : V, π (rev i) / mass x (outNbhd D.op i)) -
      ((∑ i : V, π (rev i) * (mass x (inNbhd D.op i) / mass x (outNbhd D.op i))) - 1) -
      ∑ k ∈ Finset.Icc 1 (q - 2),
        ((∑ i : V, ∑ j : V, π (rev i) * ((weightBiasedMarkov D.op x) ^ k) i j *
            (mass x (outNbhd D.op j) / mass x (outNbhd D.op i))) - 1) =
      ((∑ v : V, x v) - 1) * (∑ i : V, π i / mass x (outNbhd D i)) -
      ((∑ i : V, π i * (mass x (inNbhd D i) / mass x (outNbhd D i))) - 1) -
      ∑ k ∈ Finset.Icc 1 (q - 2),
        ((∑ i : V, ∑ j : V, π i * (P ^ k) i j *
            (mass x (outNbhd D j) / mass x (outNbhd D i))) - 1) := by
    have h1 : ∑ i : V, π (rev i) / mass x (outNbhd D.op i) = ∑ i : V, π i / mass x (outNbhd D i) := by
      simp_rw [hout_op]; exact Equiv.sum_comp rev (fun i => π i / mass x (outNbhd D i))
    have h2 : ∑ i : V, π (rev i) * (mass x (inNbhd D.op i) / mass x (outNbhd D.op i)) =
        ∑ i : V, π i * (mass x (inNbhd D i) / mass x (outNbhd D i)) := by
      simp_rw [hin_op, hout_op]
      exact Equiv.sum_comp rev (fun i => π i * (mass x (inNbhd D i) / mass x (outNbhd D i)))
    have h3 : ∀ k : ℕ,
        ∑ i : V, ∑ j : V, π (rev i) * ((weightBiasedMarkov D.op x) ^ k) i j *
          (mass x (outNbhd D.op j) / mass x (outNbhd D.op i)) =
        ∑ i : V, ∑ j : V, π i * (P ^ k) i j * (mass x (outNbhd D j) / mass x (outNbhd D i)) := fun k => by
      simp_rw [hP_op_pow k, hout_op]
      have hinner : ∀ i : V,
          ∑ j : V, π (rev i) * (P ^ k) (rev i) (rev j) *
            (mass x (outNbhd D (rev j)) / mass x (outNbhd D (rev i))) =
          ∑ j : V, π (rev i) * (P ^ k) (rev i) j *
            (mass x (outNbhd D j) / mass x (outNbhd D (rev i))) := fun i =>
        Equiv.sum_comp rev (fun j => π (rev i) * (P ^ k) (rev i) j *
          (mass x (outNbhd D j) / mass x (outNbhd D (rev i))))
      simp_rw [hinner]
      exact Equiv.sum_comp rev (fun i => ∑ j : V, π i * (P ^ k) i j *
        (mass x (outNbhd D j) / mass x (outNbhd D i)))
    rw [h1, h2]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [h3 k]
  refine ⟨hS_full_eq, by linarith, hS_op_eq, by linarith⟩

end Block5TwoBlockKneserAndRefutation

/-! ## Block 6: Convergent Stationary Chain, Exact Schur Trace on Separators, Minimal-Failure `C - 1 ≥ 1 / T`, Direct Non-Hereditary Closure, & Sharp Spectral Stability (§4.7, §4.8, §4.11) -/

section Block6ConvergentSchurDirectAndSpectral

variable {V : Type*}

/-! ### 6.1 Convergent Stationary Chain, Exact Schur Trace on Separators, & Minimal-Failure `C - 1 ≥ 1 / T` (§4.7) -/

/-- **Convergent Stationary Chain (`L^r → m`, Astra §4.7):**
On any strongly connected finite digraph `D` (`|V| ≥ 2`) with positive exact load
`(chLoadMat D q) *ᵥ x = 1` (`1 ≤ q`) and positive stationary probability `π` of
`weightBiasedMarkov D x`, the lazy chain `L = secondMarkov D q x` is primitive with Perron root `1`
and converges entrywise to the dual stationary law `m = dualProb π (outMass D x)`. -/
theorem ch_secondMarkov_pow_tendsto [Fintype V] [DecidableEq V] [Nonempty V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {q : ℕ} (hq : 1 ≤ q) {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : chLoadMat D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let L := StationaryQuadratic.secondMarkov D (q : ℝ) x
    let m := StationaryQuadratic.dualProb π (StationaryQuadratic.outMass D x)
    IsPrimitive L ∧
    perronRoot L = 1 ∧
    ∀ i j : V, Filter.Tendsto (fun r : ℕ => (L ^ r) i j) Filter.atTop (nhds (m j)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hload' : StationaryQuadratic.loadMatrix D (q : ℝ) *ᵥ x = fun _ => 1 := hload
  have hprim := (StationaryQuadratic.secondMarkov_isPrimitive hcard hSC hqR hx hload').1
  obtain ⟨hρ, htend⟩ := StationaryQuadratic.secondMarkov_pow_tendsto hcard hSC hqR hx hload' hπ_pos hPπ
  exact ⟨hprim, hρ, htend⟩

/-- **Exact Schur Trace `T_S` on General Retained Sets & `1`-Cut / `2`-Cut Separators (Astra §4.7):**
For any strongly connected finite digraph `D` (`|V| ≥ 2`) with positive exact load
`(chLoadMat D q) *ᵥ x = 1` (`1 ≤ q`) and positive stationary law `π`:
1. On every nonempty retained set `S`, `T_S = schurTraceChain L S` is nonnegative row-stochastic
   with stationary restriction `m|_S / m(S)` and satisfies the exact iterated tower identity;
2. Across any `1`-cut `IsOneCut D c A B` (equivalently `IsOneSum D c A B`) or `2`-cut
   `IsTwoCut D a b A B`, `T_S` decomposes additively branch-by-branch. -/
theorem ch_secondMarkov_schurTrace_on_separators [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {q : ℕ} (hq : 1 ≤ q) {x π : V → ℝ} (hx : ∀ i, 0 < x i)
    (hload : chLoadMat D q *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ i, 0 < π i) (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let L := StationaryQuadratic.secondMarkov D (q : ℝ) x
    let m := StationaryQuadratic.dualProb π (StationaryQuadratic.outMass D x)
    (∀ (S : Finset V), S.Nonempty →
      let T_S := StationaryQuadratic.schurTraceChain L S
      let m_S : {u : V // u ∈ S} → ℝ := fun u => m u.1 / mass m S
      IsNonneg T_S ∧
      T_S *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧
      T_Sᵀ *ᵥ m_S = m_S ∧
      ∀ (K : Finset V) (_hKne : K.Nonempty) (hKS : K ⊆ S),
        StationaryQuadratic.schurTraceChain T_S (SchurMonotonicity.nestedSub K S) =
          (StationaryQuadratic.schurTraceChain L K).submatrix
            (SchurMonotonicity.nestedSubEquiv hKS) (SchurMonotonicity.nestedSubEquiv hKS)) ∧
    (∀ {c : V} {A B : Finset V}, IsOneSum D c A B →
      StationaryQuadratic.schurTraceChain L ({c} : Finset V) =
        principalSub L ({c} : Finset V) +
          blockSub L ({c} : Finset V) A *
            (principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹ *
            blockSub L A ({c} : Finset V) +
          blockSub L ({c} : Finset V) B *
            (principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹ *
            blockSub L B ({c} : Finset V)) ∧
    (∀ {a b : V} {A B : Finset V}, IsTwoCut D a b A B →
      StationaryQuadratic.schurTraceChain L ({a, b} : Finset V) =
        principalSub L ({a, b} : Finset V) +
          blockSub L ({a, b} : Finset V) A *
            (principalSub ((1 : Matrix V V ℝ) - L) A)⁻¹ *
            blockSub L A ({a, b} : Finset V) +
          blockSub L ({a, b} : Finset V) B *
            (principalSub ((1 : Matrix V V ℝ) - L) B)⁻¹ *
            blockSub L B ({a, b} : Finset V)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hload' : StationaryQuadratic.loadMatrix D (q : ℝ) *ᵥ x = fun _ => 1 := hload
  obtain ⟨hgen, h1cut, h2cut⟩ :=
    StationaryQuadratic.secondMarkov_schurTrace_on_separators hcard hSC hqR hx hload' hπ_pos hPπ
  exact ⟨hgen, fun h1 => h1cut ((isOneSum_iff_isOneCut D _ _ _).mp h1), fun h2 => h2cut h2⟩

/-- **Minimal-Failure Quantitative Quadratic Gap (`C - 1 ≥ 1 / T` in Both Orientations, Astra §4.7):**
On EVERY nonempty minimal-support weighted `CH(q)` failure (`IsMinimalPosSupport (chSignedMat D q)`),
with canonical common mass `T = ∑ ((chSignedMat D q)⁻¹ *ᵥ 1) > 0` and normalized positive exact loads
`x = u / (T + 1)`, `y = v / (T + 1)`:
1. `1 / T ≤ stationaryQuad D q m - 1` for every positive stationary law `π` of `D`;
2. `1 / T ≤ stationaryQuad D.op q m_op - 1` for every positive stationary law `π_op` of `D.op`
   with the SAME `T`;
3. At `q = 3` (`QFree D 3`), `0 ≤ stationaryScore D x π → 1 / T ≤ stationaryStepCorrection D x m h`. -/
theorem ch_minimal_failure_stationaryQuad_ge [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} (hmin : IsMinimalPosSupport (chSignedMat D q)) :
    let B : Matrix V V ℝ := (chSignedMat D q)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    let x : V → ℝ := fun i => u i / (T + 1)
    let y : V → ℝ := fun i => v i / (T + 1)
    0 < T ∧
    (∀ i : V, 0 < x i) ∧
    (∀ i : V, 0 < y i) ∧
    chLoadMat D q *ᵥ x = (fun _ => 1) ∧
    chLoadMat D.op q *ᵥ y = (fun _ => 1) ∧
    ∑ i : V, x i = T / (T + 1) ∧
    ∑ i : V, y i = T / (T + 1) ∧
    (∀ π : V → ℝ, (∀ i, 0 < π i) → (weightBiasedMarkov D x)ᵀ *ᵥ π = π →
      1 / T ≤ StationaryQuadratic.stationaryQuad D (q : ℝ)
        (StationaryQuadratic.dualProb π (StationaryQuadratic.outMass D x)) - 1) ∧
    (∀ π_op : V → ℝ, (∀ i, 0 < π_op i) → (weightBiasedMarkov D.op y)ᵀ *ᵥ π_op = π_op →
      1 / T ≤ StationaryQuadratic.stationaryQuad D.op (q : ℝ)
        (StationaryQuadratic.dualProb π_op (StationaryQuadratic.outMass D.op y)) - 1) ∧
    (q = 3 → GaloisResidual.QFree D 3 → ∀ π : V → ℝ, (∀ i, 0 < π i) →
      (weightBiasedMarkov D x)ᵀ *ᵥ π = π → 0 ≤ StationaryQuadratic.stationaryScore D x π →
      1 / T ≤ StationaryQuadratic.stationaryStepCorrection D x
        (StationaryQuadratic.dualProb π (StationaryQuadratic.outMass D x))
        (StationaryQuadratic.normPotential π x (StationaryQuadratic.outMass D x))) := by
  obtain ⟨hcard, hSC, _, _⟩ := minimal_failure_strong_and_card_ge_two hmin
  have hmin' : IsMinimalPosSupport (StationaryQuadratic.loadMatrix D (q : ℝ) - allOnes) := hmin
  obtain ⟨hT, hx, hy, hMx, hMy, hxsum, hysum, hC, hCop, hE3⟩ :=
    StationaryQuadratic.minimal_support_load_stationaryQuad_sub_one_ge_inv_mass hcard hSC (q : ℝ) hmin'
  refine ⟨hT, hx, hy, hMx, hMy, hxsum, hysum, hC, hCop, ?_⟩
  intro hq3 hQ3 π hπ hPπ hS
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ3
  have hqR : ((q : ℕ) : ℝ) = 3 := by subst hq3; norm_num
  exact hE3 hqR hOr π hπ hPπ hS

/-! ### 6.2 Direct Non-Hereditary 1-Sum, 1-Sum Tree, & Lexicographic Substitution Closures (§2.2, §4.8) -/

/-- Target-level re-export of `IsOneSum ↔ DirectedConnectivity.IsOneCut`. -/
theorem ch_isOneSum_iff_isOneCut [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) (A B : Finset V) :
    IsOneSum D v A B ↔ IsOneCut D v A B :=
  isOneSum_iff_isOneCut D v A B

/-- Direct non-hereditary 1-cut `WeightedCH` closure (`IsOneCut` form, all `q : ℕ`). -/
theorem ch_oneCut_direct_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} {v : V} {A B : Finset V}
    (hcut : IsOneCut D v A B)
    (hG1 : WeightedCH (D.induce (insert v A)) q)
    (hG2 : WeightedCH (D.induce (insert v B)) q) :
    WeightedCH D q :=
  oneSum_direct_weighted_ch ((isOneSum_iff_isOneCut D v A B).mpr hcut) hG1 hG2

/-- Inductive 1-sum tree certificate over directly certified (non-hereditary!) leaf blocks. -/
inductive OneSumTreeCert [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ) : Finset V → Prop
  | leaf {S : Finset V} : WeightedCH (D.induce S) q → OneSumTreeCert D q S
  | glue {S : Finset V} {v : {x : V // x ∈ S}} {A B : Finset {x : V // x ∈ S}} :
      IsOneCut (D.induce S) v A B →
      OneSumTreeCert D q ((insert v A).map ⟨Subtype.val, Subtype.val_injective⟩) →
      OneSumTreeCert D q ((insert v B).map ⟨Subtype.val, Subtype.val_injective⟩) →
      OneSumTreeCert D q S

/-- **Iterated Direct Non-Hereditary 1-Sum Tree Closure (Astra §4.8):**
Any finite subdigraph `D[S]` decomposed as a tree of 1-sums of directly certified leaf blocks
satisfies `WeightedCH (D.induce S) q` with ZERO hereditary hypothesis on any leaf! -/
theorem oneSumTreeCert_weightedCH [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}
    {S : Finset V} (hcert : OneSumTreeCert D q S) :
    WeightedCH (D.induce S) q := by
  induction hcert with
  | leaf hW => exact hW
  | @glue S v A B hcut _ _ ihA ihB =>
    have hpull : ∀ (T : Finset {x : V // x ∈ S}),
        WeightedCH (D.induce (T.map ⟨Subtype.val, Subtype.val_injective⟩)) q →
        WeightedCH ((D.induce S).induce T) q := by
      intro T hWT
      let eT : {x : {y : V // y ∈ S} // x ∈ T} ≃
          {z : V // z ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩} :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun z =>
            ⟨⟨z.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.mp z.2; exact ha ▸ a.2⟩,
             by obtain ⟨a, ha, hval⟩ := Finset.mem_map.mp z.2
                have : (⟨z.1, hval ▸ a.2⟩ : {y : V // y ∈ S}) = a := Subtype.ext hval.symm
                simpa [this] using ha⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      have hcomap : (D.induce S).induce T =
          (D.induce (T.map ⟨Subtype.val, Subtype.val_injective⟩)).comap eT := rfl
      rw [hcomap, weightedCH_comap_iff]
      exact hWT
    exact ch_oneCut_direct_weighted_ch hcut (hpull (insert v A) ihA) (hpull (insert v B) ihB)

/-- Whole-digraph corollary of `oneSumTreeCert_weightedCH`. -/
theorem oneSumTreeCert_univ_weightedCH [Fintype V] [DecidableEq V] {D : Digraph V} {q : ℕ}
    (hcert : OneSumTreeCert D q Finset.univ) :
    WeightedCH D q := by
  let e : {x : V // x ∈ (Finset.univ : Finset V)} ≃ V :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := oneSumTreeCert_weightedCH hcert
  have hcomap : D.induce Finset.univ = D.comap e := rfl
  rw [hcomap, weightedCH_comap_iff] at h
  exact h

/-- **Unconditional `WeightedCH D 3` for Every Nonempty Regular `QFree(3)` Digraph (Astra §4.8):**
Uses `StationaryQuadratic.regular_qFree3_card_ge` (`1 + 3 d ≤ |V|`) and uniform dual certificate
`y ≡ 1 / |V|` in `weightedCH_of_dual_sub_ones`. -/
theorem regular_qFree3_weighted_ch3 [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3) {d : ℕ}
    (hreg : ∀ v : V, (outNbhd D v).card = d ∧ (inNbhd D v).card = d) :
    WeightedCH D 3 := by
  have hcard : 1 + 3 * d ≤ Fintype.card V := StationaryQuadratic.regular_qFree3_card_ge hQ hreg
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine weightedCH_of_dual_sub_ones (y := fun _ => (1 : ℝ) / (Fintype.card V : ℝ))
    (fun _ => div_nonneg zero_le_one hn_pos.le) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hn_pos.ne']
  · intro u
    unfold mass
    rw [Finset.sum_const, (hreg u).2, nsmul_eq_mul]
    have hcardR : (1 : ℝ) + 3 * (d : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    have h1 : (1 : ℝ) / (Fintype.card V : ℝ) + ((3 : ℕ) : ℝ) * ((d : ℝ) * (1 / (Fintype.card V : ℝ))) =
        (1 + 3 * (d : ℝ)) / (Fintype.card V : ℝ) := by push_cast; ring
    rw [h1, div_le_one hn_pos]
    exact hcardR

/-- **Direct Non-Hereditary Regular-Fiber Over Transitive-Triangle-Free Base `WeightedCH D 3` (Astra §4.8):**
Arbitrary nonempty regular `QFree(3)` fibers `H i` over ANY nonempty transitive-triangle-free
`QFree(3)` base `B` yield `WeightedCH D 3` for EVERY spanning subdigraph `Subdigraph D (B.lex H)` —
removing strong connectivity, `|ι| ≥ 2`, and the positive dual-load hypothesis! -/
theorem regularFiber_ttf_base_direct_weighted_ch3
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Digraph ι} (hQB : GaloisResidual.QFree B 3)
    (hTTF : ∀ u v w : ι, ¬ (B.adj u v ∧ B.adj v w ∧ B.adj u w))
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {H : ∀ i, Digraph (α i)} {d : ι → ℕ}
    (hQH : ∀ i, GaloisResidual.QFree (H i) 3)
    (hreg : ∀ i, StationaryQuadratic.IsRegularDigraph (H i) (d i))
    {D : Digraph (Σ i, α i)} (hsub : Subdigraph D (Digraph.lex B H)) :
    WeightedCH D 3 := by
  have hWB : WeightedCH B 3 := (transitiveTriangleFree_weighted_ch3 hQB hTTF).2 inferInstance
  have hWH : ∀ i : ι, WeightedCH (H i) 3 := fun i =>
    regular_qFree3_weighted_ch3 (hQH i) (hreg i)
  exact subBlowup_direct_weighted_ch hsub hWB hWH

/-- **Direct Non-Hereditary Biregular-Two-Block-Fiber Over Transitive-Triangle-Free Base `WeightedCH D 3` (Astra §4.8):**
Arbitrary biregular two-block `QFree(3)` fibers `H i` over ANY nonempty transitive-triangle-free
`QFree(3)` base `B` yield `WeightedCH D 3` for EVERY spanning subdigraph `Subdigraph D (B.lex H)`. -/
theorem biregularTwoBlockFiber_ttf_base_direct_weighted_ch3
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Digraph ι} (hQB : GaloisResidual.QFree B 3)
    (hTTF : ∀ u v w : ι, ¬ (B.adj u v ∧ B.adj v w ∧ B.adj u w))
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {H : ∀ i, Digraph (α i)}
    (hQH : ∀ i, GaloisResidual.QFree (H i) 3)
    (hB : ∀ i, ∃ (V₀ V₁ : Finset (α i)) (d₀₀ d₁₁ d₀₁ d₁₀ : ℕ),
      StationaryQuadratic.IsBiregularTwoBlock (H i) V₀ V₁ d₀₀ d₁₁ d₀₁ d₁₀)
    {D : Digraph (Σ i, α i)} (hsub : Subdigraph D (Digraph.lex B H)) :
    WeightedCH D 3 := by
  have hWB : WeightedCH B 3 := (transitiveTriangleFree_weighted_ch3 hQB hTTF).2 inferInstance
  have hWH : ∀ i : ι, WeightedCH (H i) 3 := fun i => by
    obtain ⟨V₀, V₁, d₀₀, d₁₁, d₀₁, d₁₀, hBi⟩ := hB i
    exact biregular_twoBlock_weighted_ch3 (hQH i) hBi
  exact subBlowup_direct_weighted_ch hsub hWB hWH

/-! ### 6.3 Sharp Degree-Free Cut-Norm & Two-Law Spectral Interval Stability (§4.11) -/

/-- **Degree-Free Cut-Norm Interval Deficit Sufficiency (Astra §4.11):**
For a pairwise disjoint partition `part : Fin (q * d + 1) → Finset V`, being within
`η² / (32 * m³)` in directed cut norm (eliminating the extra `d` factor!) suffices for Eq. (9). -/
theorem dirCutNorm_le_implies_interval_deficit_sharp [Fintype V] [DecidableEq V]
    {q d : ℕ}
    (D : Digraph V) (hn : 1 ≤ Fintype.card V)
    (part : Fin (q * d + 1) → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : Fin (q * d + 1), CyclicIntervalRel (q * d + 1) d i j →
      ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1)
    (hcut : dirCutNorm (adjMat D) H ≤
      (cleanupEta q d) ^ 2 / (32 * (((q * d + 1 : ℕ) : ℝ) ^ 3))) :
    ∑ e ∈ (Finset.univ : Finset (Fin (q * d + 1) × Fin (q * d + 1))).filter
        (fun e => CyclicIntervalRel (q * d + 1) d e.1 e.2),
      (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
        (1 - dirDensity D (part e.1) (part e.2)) ≤
      (cleanupEta q d) ^ 2 / (32 * (((q * d + 1 : ℕ) : ℝ) ^ 2)) := by
  let m : ℕ := q * d + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos (q * d)
  have h1 := uniform_template_deficit_le_card_mul_dirCutNorm D (CyclicIntervalRel m d) hn part
    hpart_disj H hH_one
  rw [Fintype.card_fin] at h1
  have hAeq : SpectralPerron.adjMatrix D = adjMat D := rfl
  rw [hAeq] at h1
  calc _ ≤ (m : ℝ) * dirCutNorm (adjMat D) H := h1
    _ ≤ (m : ℝ) * ((cleanupEta q d) ^ 2 / (32 * ((m : ℝ) ^ 3))) :=
        mul_le_mul_of_nonneg_left hcut hm_pos.le
    _ = (cleanupEta q d) ^ 2 / (32 * ((m : ℝ) ^ 2)) := by
        field_simp [hm_pos.ne']

/-- **Spectral Two-Law Cyclic-Interval Cleanup Export for `CH(q)` (Astra §4.11):**
Directly wires `RegularityStability.twoLaw_spectral_interval_cleanup`: under balanced part masses
and `√d · σ₁(H - A) · ‖w + p‖₂² ≤ (cleanupEta q d)² / 8` (retaining the `q = 3` discrepancy guard),
`D` snaps to exact zero-error cyclic-interval cross-arc rigidity. -/
theorem ch_twoLaw_spectral_interval_cleanup [Fintype V] [DecidableEq V] [Nonempty V]
    {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : GaloisResidual.QFree D q)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (part : Fin (q * d + 1) → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : Fin (q * d + 1), CyclicIntervalRel (q * d + 1) d i j →
      ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1)
    (hw_load : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hp_load : ∀ x : V, p x + (q : ℝ) * mass p (inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hw_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass w (part i) ∧
      mass w (part i) ≤ 1 + cleanupEta q d / 2)
    (hp_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass p (part i) ∧
      mass p (part i) ≤ 1 + cleanupEta q d / 2)
    (hspec : Real.sqrt (d : ℝ) * SpectralGap.singularVal1 (H - adjMat D) *
      (∑ x : V, (w x + p x) ^ 2) ≤ (cleanupEta q d) ^ 2 / 8)
    (hdisc : q = 3 → ∀ i, ∑ x ∈ part i, max (w x - p x) 0 ≤ 1 / 16) :
    ∃ K : Fin (q * d + 1) → Finset V, ∃ label : V → Fin (q * d + 1),
      (∀ i, K i ⊆ part i) ∧
      (∀ i, 1 - cleanupEta q d ≤ mass w (K i)) ∧
      (∀ i, ∀ u ∈ K i, label u = i) ∧
      (∀ x y : V, D.adj x y → label x ≠ label y →
        CyclicIntervalRel (q * d + 1) d (label x) (label y)) :=
  twoLaw_spectral_interval_cleanup hq hd D hQFree w p hw hp part hpart_disj hpart_cover H hH_one
    hw_load hp_load hw_part hp_part hspec hdisc

end Block6ConvergentSchurDirectAndSpectral

end DATG.Targets.CH.ConnectivityAndStationary
