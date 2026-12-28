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

/-- Undirected degree of vertex `v` in a finite simple graph `G`. -/
noncomputable def undirDeg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u : V => G.Adj v u).card

/-- A simple undirected cycle of length `k ≥ 3` in `G : SimpleGraph V`. -/
def HasUndirCycleOfLen (G : SimpleGraph V) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∃ φ : Fin k ↪ V, ∀ i : Fin k,
    G.Adj (φ i) (φ ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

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
`(i, j)` of positive mass `0 < μ i j`. -/
theorem stationary_ratio_ge_one_of_equal_marginals [Fintype V]
    {μ : V → V → ℝ} (hμ_nn : ∀ i j : V, 0 ≤ μ i j)
    (hμ_marg : ∀ i : V, ∑ j : V, μ i j = ∑ j : V, μ j i)
    (hμ_tot : ∑ i : V, ∑ j : V, μ i j = 1)
    {g : V → ℝ} (hg : ∀ i : V, 0 < g i) :
    1 ≤ ∑ i : V, ∑ j : V, μ i j * (g j / g i) ∧
    (∑ i : V, ∑ j : V, μ i j * (g j / g i) = 1 ↔
      ∀ i j : V, 0 < μ i j → g j = g i) := by
  let gap : V → V → ℝ := fun i j => g j / g i - 1 - Real.log (g j / g i)
  have hgap_nn : ∀ i j : V, 0 ≤ gap i j := fun i j => by
    have hr : 0 < g j / g i := div_pos (hg j) (hg i)
    have hlog := Real.log_le_sub_one_of_pos hr
    dsimp only [gap]; linarith
  have hgap_eq0 : ∀ i j : V, gap i j = 0 ↔ g j = g i := by
    intro i j
    have hr : 0 < g j / g i := div_pos (hg j) (hg i)
    constructor
    · intro h0
      by_contra hne
      have hr_ne1 : g j / g i ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq (ne_of_gt (hg i))).1 h1)
      have hlog_ne0 : Real.log (g j / g i) ≠ 0 := by
        intro hl0
        have hexp := congrArg Real.exp hl0
        rw [Real.exp_log hr, Real.exp_zero] at hexp
        exact hr_ne1 hexp
      have hlt : Real.log (g j / g i) + 1 < Real.exp (Real.log (g j / g i)) :=
        Real.add_one_lt_exp hlog_ne0
      rw [Real.exp_log hr] at hlt
      dsimp only [gap] at h0
      linarith
    · intro heq
      dsimp only [gap]
      rw [heq, div_self (ne_of_gt (hg i)), Real.log_one]
      ring
  have hlog_cancel : ∑ i : V, ∑ j : V, μ i j * Real.log (g j / g i) = 0 := by
    have hsplit : ∀ i j : V, μ i j * Real.log (g j / g i) =
        μ i j * Real.log (g j) - μ i j * Real.log (g i) := fun i j => by
      rw [Real.log_div (ne_of_gt (hg j)) (ne_of_gt (hg i))]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 : ∑ i : V, ∑ j : V, μ i j * Real.log (g j) =
        ∑ j : V, (∑ i : V, μ i j) * Real.log (g j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    have h2 : ∑ i : V, ∑ j : V, μ i j * Real.log (g i) =
        ∑ i : V, (∑ j : V, μ i j) * Real.log (g i) :=
      Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [h1, h2]
    have heq : ∑ j : V, (∑ i : V, μ i j) * Real.log (g j) =
        ∑ i : V, (∑ j : V, μ i j) * Real.log (g i) :=
      Finset.sum_congr rfl fun i _ => by rw [hμ_marg i]
    linarith
  have hsum_gap : ∑ i : V, ∑ j : V, μ i j * gap i j =
      (∑ i : V, ∑ j : V, μ i j * (g j / g i)) - 1 := by
    have hrew : ∀ i j : V, μ i j * gap i j =
        μ i j * (g j / g i) - μ i j - μ i j * Real.log (g j / g i) := fun i j => by
      dsimp only [gap]; ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    linarith
  have hsum_nn : 0 ≤ ∑ i : V, ∑ j : V, μ i j * gap i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hμ_nn i j) (hgap_nn i j)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq i j hpos
    have hsum0 : ∑ a : V, ∑ b : V, μ a b * gap a b = 0 := by linarith
    have hrow0 : ∑ b : V, μ i b * gap i b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => mul_nonneg (hμ_nn a b) (hgap_nn a b))).1 hsum0 i (Finset.mem_univ i)
    have hterm0 : μ i j * gap i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (hμ_nn i b) (hgap_nn i b))).1
        hrow0 j (Finset.mem_univ j)
    exact (hgap_eq0 i j).1 ((mul_eq_zero.1 hterm0).resolve_left (ne_of_gt hpos))
  · intro hconst
    have hsum0 : ∑ i : V, ∑ j : V, μ i j * gap i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_lt_of_le (hμ_nn i j) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [(hgap_eq0 i j).2 (hconst i j hpos), mul_zero]
    linarith

/-- Weight-biased Markov transition matrix `P i j = [i → j] * x j / x(O_i)`. -/
noncomputable def weightBiasedMarkov [Fintype V] (D : Digraph V) (x : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if D.adj i j then x j / mass x (outNbhd D i) else 0

lemma weightBiasedMarkov_isNonneg [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) : IsNonneg (weightBiasedMarkov D x) := by
  intro i j
  simp only [weightBiasedMarkov, Matrix.of_apply]
  split_ifs
  · exact div_nonneg (le_of_lt (hx j)) (mass_nonneg (fun v => le_of_lt (hx v)) _)
  · exact le_rfl

lemma weightBiasedMarkov_pos_iff [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) (hO : ∀ v : V, (outNbhd D v).Nonempty) (i j : V) :
    0 < weightBiasedMarkov D x i j ↔ D.adj i j := by
  have hs_pos : 0 < mass x (outNbhd D i) :=
    Finset.sum_pos (fun u _ => hx u) (hO i)
  simp only [weightBiasedMarkov, Matrix.of_apply]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => div_pos (hx j) hs_pos⟩
  · exact ⟨fun h0 => (lt_irrefl 0 h0).elim, fun h' => (h h').elim⟩

lemma weightBiasedMarkov_mulVec_ones [Fintype V] {D : Digraph V} {x : V → ℝ}
    (hx : ∀ v : V, 0 < x v) (hO : ∀ v : V, (outNbhd D v).Nonempty) :
    weightBiasedMarkov D x *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  ext i
  have hs_pos : 0 < mass x (outNbhd D i) := Finset.sum_pos (fun u _ => hx u) (hO i)
  simp only [Matrix.mulVec, dotProduct, weightBiasedMarkov, Matrix.of_apply, mul_one]
  have hfilt : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
    ext j; simp [mem_outNbhd]
  calc ∑ j : V, (if D.adj i j then x j / mass x (outNbhd D i) else 0)
      = ∑ j ∈ outNbhd D i, x j / mass x (outNbhd D i) := by
          rw [hfilt, Finset.sum_filter]
    _ = mass x (outNbhd D i) / mass x (outNbhd D i) := by
          unfold mass; rw [Finset.sum_div]
    _ = 1 := div_self (ne_of_gt hs_pos)

lemma weightBiasedMarkov_isIrreducible [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    IsIrreducible (weightBiasedMarkov D x) := by
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hA_irr : IsIrreducible (adjMatrix D) :=
    (isStronglyConnected_iff_isIrreducible_adjMatrix D hcard).1 hSC
  refine ⟨weightBiasedMarkov_isNonneg hx, fun i j => ?_⟩
  obtain ⟨k, hk, hpos⟩ := hA_irr.2 i j
  refine ⟨k, hk, ?_⟩
  rw [pow_apply_pos_iff_exists_walk (weightBiasedMarkov_isNonneg hx)]
  obtain ⟨w, hw0, hwlast, hsteps⟩ :=
    (pow_apply_pos_iff_exists_walk (adjMatrix_isNonneg D) k i j).1 hpos
  refine ⟨w, hw0, hwlast, fun t => ?_⟩
  exact (weightBiasedMarkov_pos_iff hx hO _ _).2 ((adjMatrix_pos_iff D _ _).1 (hsteps t))

/-- Existence of a strictly positive stationary distribution `π` for the weight-biased Markov chain
on any strongly connected finite digraph with `|V| ≥ 2` and `x > 0` (via `SpectralPerron`). -/
theorem exists_weightBiased_stationary [Fintype V] [DecidableEq V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hSC : D.IsStronglyConnected)
    {x : V → ℝ} (hx : ∀ v : V, 0 < x v) :
    let P := weightBiasedMarkov D x
    ∃ π : V → ℝ, (∀ i : V, 0 < π i) ∧ (∑ i : V, π i = 1) ∧
      Pᵀ *ᵥ π = π ∧ P *ᵥ (fun _ => 1) = fun _ => 1 := by
  dsimp only
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hP_irr := weightBiasedMarkov_isIrreducible hcard hSC hx
  have hP1 : weightBiasedMarkov D x *ᵥ (fun _ => (1 : ℝ)) = (1 : ℝ) • (fun _ => 1) := by
    simpa using weightBiasedMarkov_mulVec_ones hx hO
  have hρ1 : perronRoot (weightBiasedMarkov D x) = 1 :=
    (eigenvalue_eq_perronRoot_of_pos_eigenvector hP_irr.1 (fun _ => zero_lt_one) hP1).symm
  obtain ⟨_, π, _, _, hπ_pos, hπ_sum, _, _, hPπ⟩ := perron_frobenius_exists_right_and_left hP_irr
  rw [hρ1, one_smul] at hPπ
  exact ⟨π, hπ_pos, hπ_sum, hPπ, weightBiasedMarkov_mulVec_ones hx hO⟩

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
stationary distribution `π` of `P = weightBiasedMarkov D x`. -/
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
  let P := weightBiasedMarkov D x
  let s : V → ℝ := fun i => mass x (outNbhd D i)
  let t : V → ℝ := fun i => mass x (inNbhd D i)
  let z : V → ℝ := fun i => π i / (x i * s i)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hs_pos : ∀ i : V, 0 < s i := fun i => Finset.sum_pos (fun u _ => hx u) (hO i)
  have hz_pos : ∀ i : V, 0 < z i := fun i => div_pos (hπ_pos i) (mul_pos (hx i) (hs_pos i))
  have hP_nn : IsNonneg P := weightBiasedMarkov_isNonneg hx
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := weightBiasedMarkov_mulVec_ones hx hO
  -- General `k`-step equal-marginal transition distribution `μ_k i j = π i * (P ^ k) i j`
  have hstep : ∀ (k : ℕ) (g : V → ℝ), (∀ i, 0 < g i) →
      1 ≤ ∑ i : V, ∑ j : V, π i * (P ^ k) i j * (g j / g i) ∧
      ((∑ i : V, ∑ j : V, π i * (P ^ k) i j * (g j / g i) = 1) ↔
        ∀ i j : V, 0 < (P ^ k) i j → g j = g i) := by
    intro k g hg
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
    have hμ_tot : ∑ i : V, ∑ j : V, μ i j = 1 := by
      simp_rw [hμ_row]; exact hπ_sum
    obtain ⟨hle, heq⟩ := stationary_ratio_ge_one_of_equal_marginals hμ_nn hμ_marg hμ_tot hg
    refine ⟨hle, heq.trans ?_⟩
    constructor
    · intro h i j hpos
      exact h i j (mul_pos (hπ_pos i) hpos)
    · intro h i j hpos
      exact h i j (pos_of_mul_pos_right hpos (le_of_lt (hπ_pos i)))
  -- Key Eq. (12) identity: `∑ i, ∑ j, π i * P i j * (z j / z i) = ∑ j, π j * (t j / s j)`
  have hid12 : ∑ i : V, ∑ j : V, π i * (P ^ 1) i j * (z j / z i) =
      ∑ j : V, π j * (t j / s j) := by
    simp only [pow_one]
    have hterm : ∀ i j : V, π i * P i j * (z j / z i) =
        if D.adj i j then x i * (π j / s j) else 0 := by
      intro i j
      simp only [P, weightBiasedMarkov, Matrix.of_apply, z]
      split_ifs with h
      · have h1 : π i ≠ 0 := ne_of_gt (hπ_pos i)
        have h2 : x j ≠ 0 := ne_of_gt (hx j)
        have h3 : mass x (outNbhd D i) ≠ 0 := ne_of_gt (hs_pos i)
        have h4 : mass x (outNbhd D j) ≠ 0 := ne_of_gt (hs_pos j)
        have h5 : x i ≠ 0 := ne_of_gt (hx i)
        dsimp only [s]
        field_simp [h1, h2, h3, h4, h5]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hin : inNbhd D j = Finset.univ.filter fun i => D.adj i j := by
      ext i; simp [mem_inNbhd]
    calc ∑ i : V, (if D.adj i j then x i * (π j / s j) else 0)
        = ∑ i ∈ inNbhd D j, x i * (π j / s j) := by rw [hin, Finset.sum_filter]
      _ = t j * (π j / s j) := by dsimp only [t, mass]; rw [← Finset.sum_mul]
      _ = π j * (t j / s j) := by ring
  obtain ⟨h12_le, h12_eq⟩ := hstep 1 z hz_pos
  rw [hid12] at h12_le h12_eq
  refine ⟨h12_le, h12_eq.trans ?_, fun k => (hstep k s hs_pos).1, fun k => (hstep k s hs_pos).2⟩
  constructor
  · intro h i j hij
    exact h i j (by simpa [pow_one] using (weightBiasedMarkov_pos_iff hx hO i j).2 hij)
  · intro h i j hpos
    exact h i j ((weightBiasedMarkov_pos_iff hx hO i j).1 (by simpa [pow_one] using hpos))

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
      Matrix.of_apply] at hstat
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

/-- Undirected walk in a simple graph `G : SimpleGraph V`. -/
def IsUndirWalk (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | u :: v :: t => G.Adj u v ∧ IsUndirWalk G (v :: t)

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

private lemma isUndirWalk_mono {G₁ G₂ : SimpleGraph V} (h : ∀ u v, G₁.Adj u v → G₂.Adj u v) :
    ∀ {p : List V}, IsUndirWalk G₁ p → IsUndirWalk G₂ p
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => ⟨h _ _ hw.1, isUndirWalk_mono h hw.2⟩

private lemma isUndirWalk_map {W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (f : V → W) (hf : ∀ u v, G₁.Adj u v → G₂.Adj (f u) (f v)) :
    ∀ {p : List V}, IsUndirWalk G₁ p → IsUndirWalk G₂ (p.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, hw => ⟨hf _ _ hw.1, isUndirWalk_map f hf hw.2⟩

private lemma isUndirWalk_reachable {G : SimpleGraph V} :
    ∀ {p : List V} (hp : p ≠ []), IsUndirWalk G p →
      ∀ x ∈ p, G.Reachable (p.head hp) x
  | [], hp, _, _, _ => (hp rfl).elim
  | [a], _, _, x, hx => by
      rw [List.mem_singleton.1 hx]; exact SimpleGraph.Reachable.refl a
  | a :: b :: t, _, hw, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact SimpleGraph.Reachable.refl x
      · exact (SimpleGraph.Adj.reachable hw.1).trans
          (isUndirWalk_reachable (List.cons_ne_nil b t) hw.2 x hxt)

/-- `G : SimpleGraph V` contains a subdivision of a nonempty simple graph `H` on a branch vertex
subset `B ⊆ V` of minimum degree `≥ 3`: every `H`-edge `{a, b}` is realized by a simple `G`-path
between `a` and `b` whose internal vertices lie outside `B`, and distinct `H`-edges have pairwise
disjoint internal vertex sets. -/
def HasMinDeg3Subdiv [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (B : Finset V) (H : SimpleGraph B),
    B.Nonempty ∧
    (∀ b : B, 3 ≤ undirDeg H b) ∧
    ∃ P : (a b : B) → H.Adj a b → List V,
      (∀ a b (h : H.Adj a b),
        ∃ hne : P a b h ≠ [],
          (P a b h).Nodup ∧
          IsUndirWalk G (P a b h) ∧
          (P a b h).head hne = a.1 ∧
          (P a b h).getLast hne = b.1 ∧
          ∀ x ∈ P a b h, x ≠ a.1 → x ≠ b.1 → x ∉ B) ∧
      (∀ a b (h : H.Adj a b), P b a h.symm = (P a b h).reverse) ∧
      (∀ a b (hab : H.Adj a b) c d (hcd : H.Adj c d),
        s(a, b) ≠ s(c, d) →
        ∀ x ∈ P a b hab, x ≠ a.1 → x ≠ b.1 →
        ∀ y ∈ P c d hcd, y ≠ c.1 → y ≠ d.1 → x ≠ y)

/-- `G : SimpleGraph V` contains `H : SimpleGraph W` as a graph minor: pairwise disjoint nonempty
connected branch sets `branch : W → Finset V` with at least one `G`-edge between `branch w₁` and
`branch w₂` whenever `H.Adj w₁ w₂`. -/
def HasMinor [Fintype V] [DecidableEq V] {W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ branch : W → Finset V,
    (∀ w : W, (branch w).Nonempty) ∧
    (Pairwise fun w₁ w₂ : W => Disjoint (branch w₁) (branch w₂)) ∧
    (∀ w : W, (G.induce (branch w : Set V)).Connected) ∧
    (∀ w₁ w₂ : W, H.Adj w₁ w₂ → ∃ u ∈ branch w₁, ∃ v ∈ branch w₂, G.Adj u v)

/-- `G` contains a `K_4` minor. -/
def HasK4Minor [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  HasMinor G (⊤ : SimpleGraph (Fin 4))

/-- `G` is `$K_4$-minor-free` (equivalently a partial `2`-tree / series–parallel graph). -/
def K4MinorFree [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ¬ HasK4Minor G

/-- Transitivity of the graph minor relation `HasMinor`. -/
lemma hasMinor_trans [Fintype V] [DecidableEq V]
    {W U : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    (h12 : HasMinor G₁ G₂) (h23 : HasMinor G₂ G₃) :
    HasMinor G₁ G₃ := by
  rcases h12 with ⟨b₁, hb₁_ne, hb₁_disj, hb₁_conn, hb₁_adj⟩
  rcases h23 with ⟨b₂, hb₂_ne, hb₂_disj, hb₂_conn, hb₂_adj⟩
  let b : U → Finset V := fun u => (b₂ u).biUnion b₁
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨w, hw⟩ := hb₂_ne u
    obtain ⟨v, hv⟩ := hb₁_ne w
    exact ⟨v, Finset.mem_biUnion.2 ⟨w, hw, hv⟩⟩
  · intro u₁ u₂ hu
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_biUnion.1 hv₁ with ⟨w₁, hw₁, hvw₁⟩
    rcases Finset.mem_biUnion.1 hv₂ with ⟨w₂, hw₂, hvw₂⟩
    have hwne : w₁ ≠ w₂ := fun h => Finset.disjoint_left.1 (hb₂_disj hu) hw₁ (h ▸ hw₂)
    exact Finset.disjoint_left.1 (hb₁_disj hwne) hvw₁ hvw₂
  · intro u
    have : Nonempty (b u : Set V) := by
      obtain ⟨w, hw⟩ := hb₂_ne u
      obtain ⟨v, hv⟩ := hb₁_ne w
      exact ⟨⟨v, Finset.mem_biUnion.2 ⟨w, hw, hv⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    rcases Finset.mem_biUnion.1 x.2 with ⟨wx, hwx, hx_in⟩
    rcases Finset.mem_biUnion.1 y.2 with ⟨wy, hwy, hy_in⟩
    -- Lift reachability inside a single branch `b₁ w` to `G₁.induce (b u)`
    have hlift_branch : ∀ (w : W) (hw : w ∈ b₂ u) (a c : V) (ha : a ∈ b₁ w) (hc : c ∈ b₁ w),
        (G₁.induce (b u : Set V)).Reachable
          ⟨a, Finset.mem_biUnion.2 ⟨w, hw, ha⟩⟩ ⟨c, Finset.mem_biUnion.2 ⟨w, hw, hc⟩⟩ := by
      intro w hw a c ha hc
      obtain ⟨walk⟩ := (hb₁_conn w) ⟨a, ha⟩ ⟨c, hc⟩
      have hmap : ∀ {p q : (b₁ w : Set V)}, (G₁.induce (b₁ w : Set V)).Walk p q →
          (G₁.induce (b u : Set V)).Reachable
            ⟨p.1, Finset.mem_biUnion.2 ⟨w, hw, p.2⟩⟩ ⟨q.1, Finset.mem_biUnion.2 ⟨w, hw, q.2⟩⟩ := by
        intro p q wl
        induction wl with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p r q hadj _ ih =>
          exact (SimpleGraph.Adj.reachable (show (G₁.induce (b u : Set V)).Adj
            ⟨p.1, Finset.mem_biUnion.2 ⟨w, hw, p.2⟩⟩ ⟨r.1, Finset.mem_biUnion.2 ⟨w, hw, r.2⟩⟩ from hadj)).trans ih
      exact hmap walk
    obtain ⟨w2⟩ := (hb₂_conn u) ⟨wx, hwx⟩ ⟨wy, hwy⟩
    -- Induct on the walk `w2` in `G₂.induce (b₂ u)`
    have hwalk_lift : ∀ {p q : (b₂ u : Set W)}, (G₂.induce (b₂ u : Set W)).Walk p q →
        ∀ (a : V) (ha : a ∈ b₁ p.1) (c : V) (hc : c ∈ b₁ q.1),
          (G₁.induce (b u : Set V)).Reachable
            ⟨a, Finset.mem_biUnion.2 ⟨p.1, p.2, ha⟩⟩ ⟨c, Finset.mem_biUnion.2 ⟨q.1, q.2, hc⟩⟩ := by
      intro p q wl
      induction wl with
      | @nil r => intro a ha c hc; exact hlift_branch r.1 r.2 a c ha hc
      | @cons p r q hadj _ ih =>
        intro a ha c hc
        obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := hb₁_adj p.1 r.1 hadj
        exact (hlift_branch p.1 p.2 a v₁ ha hv₁).trans
          ((SimpleGraph.Adj.reachable (show (G₁.induce (b u : Set V)).Adj
            ⟨v₁, Finset.mem_biUnion.2 ⟨p.1, p.2, hv₁⟩⟩ ⟨v₂, Finset.mem_biUnion.2 ⟨r.1, r.2, hv₂⟩⟩ from hv12)).trans
            (ih v₂ hv₂ c hc))
    exact hwalk_lift w2 x.1 hx_in y.1 hy_in
  · intro u₁ u₂ hu
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := hb₂_adj u₁ u₂ hu
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := hb₁_adj w₁ w₂ hw12
    exact ⟨v₁, Finset.mem_biUnion.2 ⟨w₁, hw₁, hv₁⟩, v₂, Finset.mem_biUnion.2 ⟨w₂, hw₂, hv₂⟩, hv12⟩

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
    unfold undirDeg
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

/-- Every subdivision of a simple graph `H` on `B ⊆ V` yields `HasMinor G H` (attaching each
subdivided path interior to one endpoint). -/
private lemma hasMinor_of_hasMinDeg3Subdiv [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hsub : HasMinDeg3Subdiv G) :
    ∃ (B : Finset V) (H : SimpleGraph B), B.Nonempty ∧ (∀ b : B, 3 ≤ undirDeg H b) ∧ HasMinor G H := by
  rcases hsub with ⟨B, H, hBne, hdeg, P, hP_path, hP_rev, hP_disj⟩
  let idx : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  -- Attach to each `a : B` the vertex `a.1` plus all internal vertices of paths `P a b h` with `idx a < idx b`
  let edgeInt : B → B → Finset V := fun a b =>
    if h : H.Adj a b ∧ (idx a).val < (idx b).val then
      (P a b h.1).toFinset.filter fun x => x ≠ a.1 ∧ x ≠ b.1
    else ∅
  let branch : B → Finset V := fun a => insert a.1 (Finset.univ.biUnion fun b : B => edgeInt a b)
  refine ⟨B, H, hBne, hdeg, branch, fun a => ⟨a.1, Finset.mem_insert_self a.1 _⟩, ?_, ?_, ?_⟩
  · -- Pairwise disjointness of `branch`
    intro a₁ a₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hnotB_int : ∀ (a b : B) (z : V), z ∈ edgeInt a b → z ∉ B := by
      intro a b z hz
      dsimp only [edgeInt] at hz
      split_ifs at hz with h
      · rcases Finset.mem_filter.1 hz with ⟨hzP, hza, hzb⟩
        exact (hP_path a b h.1).choose_spec.2.2.2.2 z (List.mem_toFinset.1 hzP) hza hzb
      · exact (Finset.notMem_empty z hz).elim
    rcases Finset.mem_insert.1 hx1 with rfl | hx1'
    · rcases Finset.mem_insert.1 hx2 with h12 | hx2'
      · exact hne (Subtype.ext h12)
      · rcases Finset.mem_biUnion.1 hx2' with ⟨b₂, _, hz⟩
        exact hnotB_int a₂ b₂ a₁.1 hz a₁.2
    · rcases Finset.mem_biUnion.1 hx1' with ⟨b₁, _, hz1⟩
      rcases Finset.mem_insert.1 hx2 with rfl | hx2'
      · exact hnotB_int a₁ b₁ a₂.1 hz1 a₂.2
      · rcases Finset.mem_biUnion.1 hx2' with ⟨b₂, _, hz2⟩
        dsimp only [edgeInt] at hz1 hz2
        split_ifs at hz1 with h1
        · split_ifs at hz2 with h2
          · rcases Finset.mem_filter.1 hz1 with ⟨hxP1, hxa1, hxb1⟩
            rcases Finset.mem_filter.1 hz2 with ⟨hxP2, hxa2, hxb2⟩
            have hse : s(a₁, b₁) ≠ s(a₂, b₂) := by
              intro heq
              rcases Sym2.eq_iff.1 heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
              · exact hne rfl
              · omega
            exact hP_disj a₁ b₁ h1.1 a₂ b₂ h2.1 hse x (List.mem_toFinset.1 hxP1) hxa1 hxb1
              x (List.mem_toFinset.1 hxP2) hxa2 hxb2 rfl
          · exact (Finset.notMem_empty x hz2).elim
        · exact (Finset.notMem_empty x hz1).elim
  · -- Connectedness of each `branch a` in `G`
    intro a
    have : Nonempty (branch a : Set V) := ⟨⟨a.1, Finset.mem_insert_self a.1 _⟩⟩
    suffices hreach_a : ∀ x : (branch a : Set V),
        (G.induce (branch a : Set V)).Reachable ⟨a.1, Finset.mem_insert_self a.1 _⟩ x by
      refine ⟨fun x y => (hreach_a x).symm.trans (hreach_a y)⟩
    intro x
    rcases Finset.mem_insert.1 x.2 with hxa | hxbi
    · have : x = ⟨a.1, Finset.mem_insert_self a.1 _⟩ := Subtype.ext hxa
      rw [this]
    · rcases Finset.mem_biUnion.1 hxbi with ⟨b, _, hxint⟩
      dsimp only [edgeInt] at hxint
      split_ifs at hxint with hab
      · rcases Finset.mem_filter.1 hxint with ⟨hxP, hxa, hxb⟩
        set p := P a b hab.1
        have hP' := hP_path a b hab.1
        change ∃ hne : p ≠ [], p.Nodup ∧ IsUndirWalk G p ∧ p.head hne = a.1 ∧
          p.getLast hne = b.1 ∧ ∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B at hP'
        obtain ⟨hne, hnd, hwk, hhd, hlt, _⟩ := hP'
        -- Every vertex of `p.dropLast` lies in `branch a`!
        have hdrop_in : ∀ z ∈ p.dropLast, z ∈ branch a := by
          intro z hz
          by_cases hza : z = a.1
          · subst hza; exact Finset.mem_insert_self _ _
          · have hzb : z ≠ b.1 := by
              intro hEq; subst hEq
              have hsp := List.dropLast_append_getLast hne
              rw [← hsp, List.nodup_append] at hnd
              exact hnd.2.2 b.1 hz (p.getLast hne) (List.mem_singleton.2 rfl) hlt.symm
            refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ b, ?_⟩)
            dsimp only [edgeInt]; rw [dite_eq_left hab]
            exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.dropLast_subset p hz), hza, hzb⟩
        have hdrop_ne : p.dropLast ≠ [] := by
          intro hemp
          have hlen1 : p.length ≤ 1 := by
            have := congrArg List.length hemp; simp at this; omega
          have hxmem := List.mem_toFinset.1 hxP
          cases hp : p with
          | nil => exact hne hp
          | cons u r =>
            cases r with
            | nil =>
              have hu_eq : u = a.1 := by simpa [hp] using hhd
              rw [hp] at hxmem
              exact hxa ((List.mem_singleton.1 hxmem).trans hu_eq)
            | cons _ _ => rw [hp] at hlen1; simp at hlen1
        have hdrop_wk : IsUndirWalk G p.dropLast := by
          have haux : ∀ (l₁ l₂ : List V), IsUndirWalk G (l₁ ++ l₂) → IsUndirWalk G l₁ := by
            intro l₁; induction l₁ with
            | nil => intro _ _; trivial
            | cons u r ih => intro l₂ hw; cases r with | nil => trivial | cons v t => exact ⟨hw.1, ih l₂ hw.2⟩
          exact haux p.dropLast [p.getLast hne] (by rwa [List.dropLast_append_getLast hne])
        have hx_drop : x.1 ∈ p.dropLast := by
          have hsp := List.dropLast_append_getLast hne
          have hm : x.1 ∈ p.dropLast ++ [p.getLast hne] := hsp.symm ▸ List.mem_toFinset.1 hxP
          rcases List.mem_append.1 hm with h1 | h2
          · exact h1
          · exact (hxb ((List.mem_singleton.1 h2).trans hlt)).elim
        have hdrop_hd : p.dropLast.head hdrop_ne = a.1 := by
          have h1 := List.head_append_of_ne_nil (l' := [p.getLast hne]) (w₁ := by simp) hdrop_ne
          rw [← h1]
          simpa [List.dropLast_append_getLast hne] using hhd
        -- Lift `hdrop_wk` to `G.induce (branch a)`
        have hlift : ∀ (l : List V) (hlne : l ≠ []), IsUndirWalk G l →
            (hlin : ∀ z ∈ l, z ∈ branch a) →
            ∀ z (hz : z ∈ l),
              (G.induce (branch a : Set V)).Reachable
                ⟨l.head hlne, hlin _ (List.head_mem hlne)⟩ ⟨z, hlin z hz⟩ := by
          intro l; induction l with
          | nil => intro hlne; exact (hlne rfl).elim
          | cons u r ih =>
            intro _ hw hlin z hz
            cases r with
            | nil =>
              have hzu : z = u := List.mem_singleton.1 hz
              subst hzu; exact SimpleGraph.Reachable.refl _
            | cons v t =>
              rcases List.mem_cons.1 hz with rfl | hzt
              · exact SimpleGraph.Reachable.refl _
              · exact (SimpleGraph.Adj.reachable (show (G.induce (branch a : Set V)).Adj
                  ⟨u, hlin u (List.mem_cons_self ..)⟩
                  ⟨v, hlin v (List.mem_cons_of_mem u (List.mem_cons_self ..))⟩ from hw.1)).trans
                  (ih (List.cons_ne_nil v t) hw.2 (fun y hy => hlin y (List.mem_cons_of_mem u hy)) z hzt)
        have hreach := hlift p.dropLast hdrop_ne hdrop_wk hdrop_in x.1 hx_drop
        have hEq1 : (⟨p.dropLast.head hdrop_ne, hdrop_in _ (List.head_mem hdrop_ne)⟩ : (branch a : Set V)) =
            ⟨a.1, Finset.mem_insert_self a.1 _⟩ := Subtype.ext hdrop_hd
        rwa [hEq1] at hreach
      · exact (Finset.notMem_empty x.1 hxint).elim
  · -- Every `H`-edge `{a, b}` has a crossing `G`-edge between `branch a` and `branch b`
    have hdir_edge : ∀ a b : B, H.Adj a b → (idx a).val < (idx b).val →
        ∃ u ∈ branch a, ∃ v ∈ branch b, G.Adj u v := by
      intro a b hab hlt_idx
      set p := P a b hab
      have hP' := hP_path a b hab
      change ∃ hne : p ≠ [], p.Nodup ∧ IsUndirWalk G p ∧ p.head hne = a.1 ∧
        p.getLast hne = b.1 ∧ ∀ x ∈ p, x ≠ a.1 → x ≠ b.1 → x ∉ B at hP'
      obtain ⟨hne, hnd, hwk, hhd, hlt, _⟩ := hP'
      have hlen2 : 2 ≤ p.length := by
        by_contra hlt2
        cases hp : p with
        | nil => exact hne hp
        | cons u r =>
          cases r with
          | nil =>
            have ha_eq : u = a.1 := by simpa [hp] using hhd
            have hb_eq : u = b.1 := by simpa [hp] using hlt
            exact H.loopless.irrefl a (Subtype.ext (ha_eq.symm.trans hb_eq) ▸ hab)
          | cons _ _ => rw [hp] at hlt2; simp at hlt2
      let u := p[p.length - 2]'(by omega)
      have hu_mem : u ∈ p := List.getElem_mem _
      have hu_ne_b : u ≠ b.1 := by
        rw [← hlt, List.getLast_eq_getElem]
        intro heq
        have := nodup_getElem_inj hnd (by omega) (by omega) heq
        omega
      have hu_branch : u ∈ branch a := by
        by_cases hua : u = a.1
        · rw [hua]; exact Finset.mem_insert_self a.1 _
        · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ b, ?_⟩)
          dsimp only [edgeInt]
          have hcond : H.Adj a b ∧ (idx a).val < (idx b).val := ⟨hab, hlt_idx⟩
          rw [dite_eq_left hcond]
          exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hu_mem, hua, hu_ne_b⟩
      have hu_adj_b : G.Adj u b.1 := by
        have hstep : ∀ (l : List V), IsUndirWalk G l →
            ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
          intro l; induction l with
          | nil => intro _ _ hi; simp at hi
          | cons x r ih =>
            intro hw i hi; cases r with
            | nil => simp at hi
            | cons y t => cases i with | zero => exact hw.1 | succ i' => exact ih hw.2 i' (by simpa using hi)
        have h1 := hstep p hwk (p.length - 2) (by omega)
        have hidx : p[p.length - 2 + 1]'(by omega) = b.1 := by
          rw [← hlt, List.getLast_eq_getElem]; congr 1; omega
        rwa [hidx] at h1
      exact ⟨u, hu_branch, b.1, Finset.mem_insert_self b.1 _, hu_adj_b⟩
    intro a b hab
    have hne : a ≠ b := fun h => H.loopless.irrefl a (h ▸ hab)
    have hidx_ne : (idx a).val ≠ (idx b).val := fun h => hne (idx.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · exact hdir_edge a b hab hlt
    · obtain ⟨u, hu, v, hv, huv⟩ := hdir_edge b a hab.symm hgt
      exact ⟨v, hv, u, hu, huv.symm⟩

/-- Helper: every finite nonempty simple graph of minimum degree `≥ 2` contains a simple undirected
cycle of length `k ≥ 3`. -/
private lemma exists_undirCycle_of_minDeg_ge_two [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} (hdeg : ∀ v : V, 2 ≤ undirDeg G v) :
    ∃ k : ℕ, HasUndirCycleOfLen G k := by
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ p : List V, p.length = m ∧ 1 ≤ m ∧ p.Nodup ∧ IsUndirWalk G p
  have hS1 : 1 ∈ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Fintype.card_pos (α := V); omega),
      [Classical.arbitrary V], rfl, le_rfl, List.nodup_singleton _, trivial⟩
  obtain ⟨m, hmS, hm_max⟩ := S.exists_max_image id ⟨1, hS1⟩
  obtain ⟨p, hplen, hm1, hpnd, hpwk⟩ := (Finset.mem_filter.1 hmS).2
  have hpne : p ≠ [] := fun h => by rw [h] at hplen; simp at hplen; omega
  let u₀ := p.head hpne
  -- Every neighbor of `u₀` MUST lie in `p` (else prepending it yields a strictly longer simple path!)
  have hnbr_in_p : ∀ z : V, G.Adj u₀ z → z ∈ p := by
    intro z hzu
    by_contra hznot
    let p' : List V := z :: p
    have hp'nd : p'.Nodup := List.nodup_cons.2 ⟨hznot, hpnd⟩
    have hp'wk : IsUndirWalk G p' := by
      dsimp only [p']
      cases hp : p with
      | nil => exact (hpne hp).elim
      | cons a r =>
        have ha : a = u₀ := by simp [u₀, hp]
        exact ⟨ha ▸ hzu.symm, hp ▸ hpwk⟩
    have hp'le : p'.length ≤ Fintype.card V := by
      have hcard := List.toFinset_card_of_nodup hp'nd
      have hle : p'.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have hm1S : m + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by simp [p', hplen] at hp'le; omega),
      p', by simp [p', hplen], by omega, hp'nd, hp'wk⟩
    have := hm_max (m + 1) hm1S
    simp at this
  have hlen2 : 2 ≤ p.length := by
    have hu2 := hdeg u₀
    unfold undirDeg at hu2
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun u => G.Adj u₀ u).card)
    have hzp := hnbr_in_p z (Finset.mem_filter.1 hz).2
    have hzu : z ≠ u₀ := fun h => G.loopless.irrefl u₀ (h ▸ (Finset.mem_filter.1 hz).2)
    cases hp : p with
    | nil => exact (hpne hp).elim
    | cons a r =>
      cases r with
      | nil =>
        rw [hp] at hzp
        have : z = a := List.mem_singleton.1 hzp
        have ha : a = u₀ := by simp [u₀, hp]
        exact (hzu (this.trans ha)).elim
      | cons _ _ => simp
  -- Since `undirDeg G u₀ ≥ 2`, pick a neighbor `z` of `u₀` distinct from `p[1]`!
  obtain ⟨z, hz_adj, hz_ne1⟩ : ∃ z : V, G.Adj u₀ z ∧ z ≠ p[1]'(by omega) := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun u => G.Adj u₀ u) ⊆ {p[1]'(by omega)} := fun u hu =>
      Finset.mem_singleton.2 (hall u (Finset.mem_filter.1 hu).2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have := hdeg u₀
    unfold undirDeg at this; omega
  rcases List.getElem_of_mem (hnbr_in_p z hz_adj) with ⟨r, hr_lt, hpr⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have h01 : r = 0 ∨ r = 1 := by omega
    rcases h01 with rfl | rfl
    · have hp0 : p[0]'(by omega) = u₀ := (List.head_eq_getElem_zero hpne).symm
      rw [← hpr, hp0] at hz_adj
      exact G.loopless.irrefl u₀ hz_adj
    · exact hz_ne1 hpr.symm
  -- Build the simple cycle `φ : Fin (r + 1) ↪ V` given by `i ↦ p[i.val]`!
  let φFun : Fin (r + 1) → V := fun i => p[i.val]'(by omega)
  have hφ_inj : Function.Injective φFun := fun i j hij =>
    Fin.ext (nodup_getElem_inj hpnd (by omega) (by omega) hij)
  have hstep : ∀ (l : List V), IsUndirWalk G l →
      ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
    intro l; induction l with
    | nil => intro _ _ hi; simp at hi
    | cons a t ih =>
      intro hw i hi; cases t with
      | nil => simp at hi
      | cons b s => cases i with | zero => exact hw.1 | succ i' => exact ih hw.2 i' (by simpa using hi)
  refine ⟨r + 1, by omega, ⟨φFun, hφ_inj⟩, fun i => ?_⟩
  dsimp only [Function.Embedding.coeFn_mk, φFun]
  by_cases hil : i.val = r
  · have hmod : (i.val + 1) % (r + 1) = 0 := by rw [hil, Nat.mod_self]
    have h1 : p[i.val]'(by omega) = z := by rw [← hpr]; congr 1
    have h2 : p[(i.val + 1) % (r + 1)]'(by omega) = u₀ := by
      simp only [hmod]; exact (List.head_eq_getElem_zero hpne).symm
    rw [h1, h2]
    exact hz_adj.symm
  · have hmod : (i.val + 1) % (r + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : p[(i.val + 1) % (r + 1)]'(by omega) = p[i.val + 1]'(by omega) := by congr 1
    rw [h2]
    exact hstep p hpwk i.val (by omega)

/-- Helper: every induced subgraph of `G` is a minor of `G`! -/
private lemma hasMinor_induce [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    HasMinor G (G.induce (S : Set V)) := by
  refine ⟨fun u => {u.1}, fun u => Finset.singleton_nonempty u.1,
    fun u v huv => Finset.disjoint_singleton.2 (fun h => huv (Subtype.ext h)), fun u => ?_, ?_⟩
  · have : Nonempty (({u.1} : Finset V) : Set V) := ⟨⟨u.1, Finset.mem_singleton_self u.1⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx : x.1 = u.1 := Finset.mem_singleton.1 x.2
    have hy : y.1 = u.1 := Finset.mem_singleton.1 y.2
    have : x = y := Subtype.ext (hx.trans hy.symm)
    rw [this]
  · intro u v huv
    exact ⟨u.1, Finset.mem_singleton_self u.1, v.1, Finset.mem_singleton_self v.1, huv⟩

/-- **Dirac's Lemma (Astra #119 Theorem 6):**
In every `$K_4$-minor-free` simple graph `G` on `|V| ≥ 3` vertices, given any prescribed clique
`{x, y}` (`x = y ∨ G.Adj x y`), there exists a vertex `v ∉ {x, y}` with `undirDeg G v ≤ 2`. -/
private lemma exists_deg_le_two_outside_clique_of_k4MinorFree.{u} :
    ∀ (n : ℕ), 3 ≤ n → ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → K4MinorFree G →
      ∀ (x y : V), (x = y ∨ G.Adj x y) → ∃ v : V, v ≠ x ∧ v ≠ y ∧ undirDeg G v ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn3 V _ _ G hcardV hfree x y hxy
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    -- Base case `n = 3`
    by_cases hn3eq : n = 3
    · have hpair_le : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
      have hex : ∃ v : V, v ∉ ({x, y} : Finset V) := by
        by_contra hall; push Not at hall
        have huniv : ({x, y} : Finset V) = Finset.univ := Finset.eq_univ_iff_forall.2 hall
        have := congrArg Finset.card huniv
        rw [Finset.card_univ, hcardV, hn3eq] at this; omega
      obtain ⟨v, hv⟩ := hex
      have hsub : (Finset.univ.filter fun u => G.Adj v u) ⊆ Finset.univ.erase v := fun u hu =>
        Finset.mem_erase.2 ⟨fun h => G.loopless.irrefl v (h ▸ (Finset.mem_filter.1 hu).2), Finset.mem_univ u⟩
      have hdeg : undirDeg G v ≤ 2 := by
        unfold undirDeg
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcardV, hn3eq] at h1
        omega
      exact ⟨v, fun h => hv (by subst h; exact Finset.mem_insert_self _ _),
        fun h => hv (by subst h; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hdeg⟩
    -- Inductive step `n ≥ 4`: assume for contradiction every `v ∉ {x, y}` has `undirDeg G v ≥ 3`
    have hn4 : 4 ≤ n := by omega
    by_contra hno_deg2
    push Not at hno_deg2
    have hdeg_out : ∀ v : V, v ≠ x → v ≠ y → 3 ≤ undirDeg G v := fun v hvx hvy => by
      have := hno_deg2 v hvx hvy; omega
    -- Helper: undirected degree of `u ∈ S` in `G.induce S` equals `undirDeg G u` when all neighbors lie in `S`
    have hdeg_induce_eq : ∀ (S : Finset V) (u : {v : V // v ∈ S}),
        (∀ w : V, G.Adj u.1 w → w ∈ S) → undirDeg (G.induce (S : Set V)) u = undirDeg G u.1 := by
      intro S u hnbr
      unfold undirDeg
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.2 ⟨Finset.mem_univ w.1, (Finset.mem_filter.1 hw).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        have hadj : G.Adj u.1 w := (Finset.mem_filter.1 hw).2
        exact ⟨⟨w, hnbr w hadj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    -- Case 1: `G` is disconnected (0-cut)
    have hconn : G.Connected := by
      by_contra hdisc
      let C : Finset V := Finset.univ.filter fun v => G.Reachable x v
      have hxC : x ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ x, SimpleGraph.Reachable.refl x⟩
      have hyC : y ∈ C := Finset.mem_filter.2 ⟨Finset.mem_univ y,
        hxy.elim (fun h => h ▸ SimpleGraph.Reachable.refl x) SimpleGraph.Adj.reachable⟩
      have hC_prop : C ≠ Finset.univ := by
        intro heq; apply hdisc
        refine ⟨fun u v => ?_⟩
        exact ((Finset.mem_filter.1 (heq ▸ Finset.mem_univ u)).2).symm.trans
          (Finset.mem_filter.1 (heq ▸ Finset.mem_univ v)).2
      let A : Finset V := Cᶜ
      have hAne : A.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
        exact hC_prop hemp
      have hA_closed : ∀ u ∈ A, ∀ w : V, G.Adj u w → w ∈ A := fun u hu w huw =>
        Finset.mem_compl.2 fun hwC => (Finset.mem_compl.1 hu)
          (Finset.mem_filter.2 ⟨Finset.mem_univ u,
            (Finset.mem_filter.1 hwC).2.trans (SimpleGraph.Adj.reachable huw.symm)⟩)
      have hA_deg : ∀ u : {v : V // v ∈ A}, 3 ≤ undirDeg (G.induce (A : Set V)) u := fun u => by
        rw [hdeg_induce_eq A u (hA_closed u.1 u.2)]
        exact hdeg_out u.1 (fun h => (Finset.mem_compl.1 u.2) (h ▸ hxC))
          (fun h => (Finset.mem_compl.1 u.2) (h ▸ hyC))
      obtain ⟨a₀, ha₀⟩ := hAne
      have hA_ge3 : 3 ≤ Fintype.card {v : V // v ∈ A} := by
        have h3 := hA_deg ⟨a₀, ha₀⟩
        unfold undirDeg at h3
        exact le_trans h3 (Finset.card_le_univ _)
      have hA_lt : Fintype.card {v : V // v ∈ A} < n := by
        rw [Fintype.card_coe, ← hcardV]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun heq => by
          have hxA : x ∈ A := heq ▸ Finset.mem_univ x
          exact (Finset.mem_compl.1 hxA) hxC)
      have hfreeA : K4MinorFree (G.induce (A : Set V)) := fun hK4 =>
        hfree (hasMinor_trans (hasMinor_induce G A) hK4)
      obtain ⟨v, _, _, hvle⟩ := ih (Fintype.card {v : V // v ∈ A}) hA_lt hA_ge3 (G.induce (A : Set V))
        rfl hfreeA ⟨a₀, ha₀⟩ ⟨a₀, ha₀⟩ (Or.inl rfl)
      have := hA_deg v; omega
    -- Helper: extracting a separation `(A, B)` when `G.induce Sᶜ` is disconnected
    have hsep_of_not_conn : ∀ (S : Finset V), Sᶜ.Nonempty → ¬ (G.induce ((Sᶜ : Finset V) : Set V)).Connected →
        ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Sᶜ ∧
          ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
      intro S hScne hnotc
      let Gc := G.induce ((Sᶜ : Finset V) : Set V)
      have : Nonempty ((Sᶜ : Finset V) : Set V) := hScne.to_subtype
      let u₀ : ((Sᶜ : Finset V) : Set V) := Classical.arbitrary _
      let Asub : Finset ((Sᶜ : Finset V) : Set V) := Finset.univ.filter fun u => Gc.Reachable u₀ u
      have hAsub_ne : Asub.Nonempty := ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ u₀, SimpleGraph.Reachable.refl u₀⟩⟩
      have hAsub_prop : Asub ≠ Finset.univ := fun heq => hnotc ⟨fun a b =>
        ((Finset.mem_filter.1 (heq ▸ Finset.mem_univ a)).2).symm.trans
          (Finset.mem_filter.1 (heq ▸ Finset.mem_univ b)).2⟩
      let Bsub : Finset ((Sᶜ : Finset V) : Set V) := Asubᶜ
      have hBsub_ne : Bsub.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hemp
        exact hAsub_prop hemp
      let A : Finset V := Asub.map ⟨Subtype.val, Subtype.val_injective⟩
      let B : Finset V := Bsub.map ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨A, B, hAsub_ne.map, hBsub_ne.map, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hvA hvB
        rcases Finset.mem_map.1 hvA with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.1 hvB with ⟨b, hb, hba⟩
        exact (Finset.mem_compl.1 hb) ((Subtype.ext hba : b = a) ▸ ha)
      · ext v
        simp only [Finset.mem_union, A, B, Finset.mem_map, Function.Embedding.coeFn_mk, Bsub,
          Finset.mem_compl]
        constructor
        · rintro (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩)
          · exact Finset.mem_compl.1 a.2
          · exact Finset.mem_compl.1 b.2
        · intro hv
          by_cases hm : ⟨v, Finset.mem_compl.2 hv⟩ ∈ Asub
          · exact Or.inl ⟨⟨v, Finset.mem_compl.2 hv⟩, hm, rfl⟩
          · exact Or.inr ⟨⟨v, Finset.mem_compl.2 hv⟩, hm, rfl⟩
      · intro u huA v hvB huv
        rcases Finset.mem_map.1 huA with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.1 hvB with ⟨b, hb, rfl⟩
        exact (Finset.mem_compl.1 hb) (Finset.mem_filter.2 ⟨Finset.mem_univ b,
          (Finset.mem_filter.1 ha).2.trans (SimpleGraph.Adj.reachable (G := Gc) huv)⟩)
    -- Case 2: `G` has no `1`-cut (`∀ c, (G.induce ({c}ᶜ)).Connected`)
    have hno_oneCut : ∀ c : V, (G.induce ((({c} : Finset V)ᶜ : Finset V) : Set V)).Connected := by
      intro c
      by_contra hnotc
      have hScne : ({c} : Finset V)ᶜ.Nonempty := by
        have h1 : ({c} : Finset V)ᶜ.card = n - 1 := by
          rw [Finset.card_compl, Finset.card_singleton, hcardV]
        exact Finset.card_pos.1 (by omega)
      obtain ⟨A, B, hAne, hBne, hdisj, hunion, hnoAB⟩ := hsep_of_not_conn {c} hScne hnotc
      -- `{x, y}` cannot meet both `A` and `B` since `x = y ∨ G.Adj x y`!
      have hside : (x ∉ A ∧ y ∉ A) ∨ (x ∉ B ∧ y ∉ B) := by
        by_cases hxA : x ∈ A
        · right
          refine ⟨fun hxB => Finset.disjoint_left.1 hdisj hxA hxB, fun hyB => ?_⟩
          rcases hxy with rfl | hadj
          · exact Finset.disjoint_left.1 hdisj hxA hyB
          · exact hnoAB x hxA y hyB hadj
        · by_cases hyA : y ∈ A
          · right
            refine ⟨fun hxB => ?_, fun hyB => Finset.disjoint_left.1 hdisj hyA hyB⟩
            rcases hxy with rfl | hadj
            · exact hxA hyA
            · exact hnoAB y hyA x hxB hadj.symm
          · exact Or.inl ⟨hxA, hyA⟩
      have hkill : ∀ (X Y : Finset V), X.Nonempty → Y.Nonempty → Disjoint X Y →
          X ∪ Y = ({c} : Finset V)ᶜ → (∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v) →
          x ∉ X → y ∉ X → False := by
        intro X Y hXne hYne hXY hunXY hnoXY hxX hyX
        let S : Finset V := insert c X
        have hS_nbr : ∀ u ∈ X, ∀ w : V, G.Adj u w → w ∈ S := fun u hu w huw => by
          by_cases hwc : w = c
          · subst hwc; exact Finset.mem_insert_self _ _
          · have hwXY : w ∈ X ∪ Y := hunXY ▸ Finset.mem_compl.2 (by simp [hwc])
            rcases Finset.mem_union.1 hwXY with hwX | hwY
            · exact Finset.mem_insert_of_mem hwX
            · exact (hnoXY u hu w hwY huw).elim
        have hX_deg : ∀ u : {v : V // v ∈ S}, u.1 ≠ c → 3 ≤ undirDeg (G.induce (S : Set V)) u := by
          intro u huc
          have huX : u.1 ∈ X := (Finset.mem_insert.1 u.2).resolve_left huc
          rw [hdeg_induce_eq S u (hS_nbr u.1 huX)]
          exact hdeg_out u.1 (fun h => hxX (h ▸ huX)) (fun h => hyX (h ▸ huX))
        obtain ⟨u₀, hu₀X⟩ := hXne
        have hu₀c : u₀ ≠ c := fun h => by
          have : c ∈ ({c} : Finset V)ᶜ := hunXY ▸ Finset.mem_union_left Y (h ▸ hu₀X)
          exact (Finset.mem_compl.1 this) (Finset.mem_singleton_self c)
        have hS_ge3 : 3 ≤ Fintype.card {v : V // v ∈ S} := by
          have h3 := hX_deg ⟨u₀, Finset.mem_insert_of_mem hu₀X⟩ hu₀c
          unfold undirDeg at h3
          exact le_trans h3 (Finset.card_le_univ _)
        have hS_lt : Fintype.card {v : V // v ∈ S} < n := by
          rw [Fintype.card_coe, ← hcardV]
          obtain ⟨y₀, hy₀Y⟩ := hYne
          have hy₀S : y₀ ∉ S := fun hm => by
            rcases Finset.mem_insert.1 hm with rfl | hy₀X
            · exact (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_right X hy₀Y)) (Finset.mem_singleton_self y₀)
            · exact Finset.disjoint_left.1 hXY hy₀X hy₀Y
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun heq => hy₀S (heq ▸ Finset.mem_univ y₀))
        have hfreeS : K4MinorFree (G.induce (S : Set V)) := fun hK4 =>
          hfree (hasMinor_trans (hasMinor_induce G S) hK4)
        obtain ⟨v, hvc, _, hvle⟩ := ih (Fintype.card {v : V // v ∈ S}) hS_lt hS_ge3 (G.induce (S : Set V))
          rfl hfreeS ⟨c, Finset.mem_insert_self c X⟩ ⟨c, Finset.mem_insert_self c X⟩ (Or.inl rfl)
        have := hX_deg v (fun h => hvc (Subtype.ext h)); omega
      rcases hside with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
      · exact hkill A B hAne hBne hdisj hunion hnoAB hxA hyA
      · exact hkill B A hBne hAne hdisj.symm (by rw [Finset.union_comm]; exact hunion)
          (fun u hu v hv hadj => hnoAB v hv u hu hadj.symm) hxB hyB
    -- Case 3: `G` has no `2`-cut (`∀ a b, a ≠ b → (G.induce ({a, b}ᶜ)).Connected`)
    have hno_twoCut : ∀ a b : V, a ≠ b → (G.induce ((({a, b} : Finset V)ᶜ : Finset V) : Set V)).Connected := by
      intro a b hab
      by_contra hnotc
      have hScne : ({a, b} : Finset V)ᶜ.Nonempty := by
        have h1 : ({a, b} : Finset V)ᶜ.card = n - 2 := by
          rw [Finset.card_compl, Finset.card_pair hab, hcardV]
        exact Finset.card_pos.1 (by omega)
      obtain ⟨A, B, hAne, hBne, hdisj, hunion, hnoAB⟩ := hsep_of_not_conn {a, b} hScne hnotc
      have hside : (x ∉ A ∧ y ∉ A) ∨ (x ∉ B ∧ y ∉ B) := by
        by_cases hxA : x ∈ A
        · right
          refine ⟨fun hxB => Finset.disjoint_left.1 hdisj hxA hxB, fun hyB => ?_⟩
          rcases hxy with rfl | hadj
          · exact Finset.disjoint_left.1 hdisj hxA hyB
          · exact hnoAB x hxA y hyB hadj
        · by_cases hyA : y ∈ A
          · right
            refine ⟨fun hxB => ?_, fun hyB => Finset.disjoint_left.1 hdisj hyA hyB⟩
            rcases hxy with rfl | hadj
            · exact hxA hyA
            · exact hnoAB y hyA x hxB hadj.symm
          · exact Or.inl ⟨hxA, hyA⟩
      have hkill : ∀ (X Y : Finset V), X.Nonempty → Y.Nonempty → Disjoint X Y →
          X ∪ Y = ({a, b} : Finset V)ᶜ → (∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v) →
          x ∉ X → y ∉ X → False := by
        intro X Y hXne hYne hXY hunXY hnoXY hxX hyX
        let S : Finset V := insert a (insert b X)
        have haS : a ∈ S := Finset.mem_insert_self a _
        have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b X)
        -- Form `G'` on `S` by adding the cut-edge `a — b` to `G.induce S`!
        let G' : SimpleGraph {v : V // v ∈ S} :=
          { Adj := fun u v => G.Adj u.1 v.1 ∨ (u.1 = a ∧ v.1 = b) ∨ (u.1 = b ∧ v.1 = a)
            symm := ⟨fun u v h => by
              rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h1.symm
              · exact Or.inr (Or.inr ⟨h2, h1⟩)
              · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
            loopless := ⟨fun u h => by
              rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact G.loopless.irrefl u.1 h1
              · exact hab (h1.symm.trans h2)
              · exact hab (h2.symm.trans h1)⟩ }
        -- Show `HasMinor G G'` by taking a connected component `K` of `G.induce Y` and merging `K` into `a`!
        have hminorG' : HasMinor G G' := by
          obtain ⟨y₀, hy₀Y⟩ := hYne
          let GY := G.induce (Y : Set V)
          let Ksub : Finset (Y : Set V) := Finset.univ.filter fun u => GY.Reachable ⟨y₀, hy₀Y⟩ u
          let K : Finset V := Ksub.map ⟨Subtype.val, Subtype.val_injective⟩
          have hKne : K.Nonempty := ⟨y₀, Finset.mem_map.2 ⟨⟨y₀, hy₀Y⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩, rfl⟩⟩
          have hKY : K ⊆ Y := fun v hv => by rcases Finset.mem_map.1 hv with ⟨u, _, rfl⟩; exact u.2
          have hK_disj_S : Disjoint K S := by
            rw [Finset.disjoint_left]
            intro v hvK hvS
            have hvY : v ∈ Y := hKY hvK
            rcases Finset.mem_insert.1 hvS with rfl | hvS'
            · exact (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_right X hvY)) (Finset.mem_insert_self v {b})
            · rcases Finset.mem_insert.1 hvS' with rfl | hvX
              · exact (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_right X hvY))
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
              · exact Finset.disjoint_left.1 hXY hvX hvY
          -- `K` has an edge to `a` (else `{b}` disconnects `K` from `a`, contradicting `hno_oneCut b`!)
          have hK_adj_a : ∃ k₁ ∈ K, G.Adj a k₁ := by
            by_contra hno
            push Not at hno
            have ha_mem : a ∈ ({b} : Finset V)ᶜ := Finset.mem_compl.2 (by simp [hab])
            have hy₀_mem : y₀ ∈ ({b} : Finset V)ᶜ := Finset.mem_compl.2 fun h => by
              have hb : y₀ = b := Finset.mem_singleton.1 h
              exact (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_right X hy₀Y))
                (by rw [hb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            obtain ⟨walk⟩ := (hno_oneCut b) ⟨y₀, hy₀_mem⟩ ⟨a, ha_mem⟩
            -- Along `walk` in `G.induce {b}ᶜ`, stay in `K`: impossible since `a ∉ K`!
            have hstay : ∀ {p q : ((({b} : Finset V)ᶜ : Finset V) : Set V)},
                (G.induce ((({b} : Finset V)ᶜ : Finset V) : Set V)).Walk p q → p.1 ∈ K → q.1 ∈ K := by
              intro p q wl
              induction wl with
              | nil => intro hp; exact hp
              | @cons p r q hadj _ ih =>
                intro hpK
                apply ih
                have hr_ne_b : r.1 ≠ b := fun h => (Finset.mem_compl.1 r.2) (Finset.mem_singleton.2 h)
                have hr_ne_a : r.1 ≠ a := fun h => hno p.1 hpK (h ▸ hadj.symm)
                have hrXY : r.1 ∈ X ∪ Y := hunXY ▸ Finset.mem_compl.2 (by simp [hr_ne_a, hr_ne_b])
                rcases Finset.mem_union.1 hrXY with hrX | hrY
                · exact (hnoXY r.1 hrX p.1 (hKY hpK) hadj.symm).elim
                · rcases Finset.mem_map.1 hpK with ⟨pY, hpYK, hpEq⟩
                  refine Finset.mem_map.2 ⟨⟨r.1, hrY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  exact (Finset.mem_filter.1 hpYK).2.trans
                    (SimpleGraph.Adj.reachable (show GY.Adj pY ⟨r.1, hrY⟩ from by
                      change G.Adj pY.1 r.1; dsimp at hpEq; rw [hpEq]; exact hadj))
            have haK : a ∈ K := hstay walk (Finset.mem_map.2 ⟨⟨y₀, hy₀Y⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩, rfl⟩)
            exact Finset.disjoint_left.1 hK_disj_S haK haS
          -- Symmetrically `K` has an edge to `b`!
          have hK_adj_b : ∃ k₂ ∈ K, G.Adj k₂ b := by
            by_contra hno
            push Not at hno
            have hb_mem : b ∈ ({a} : Finset V)ᶜ := Finset.mem_compl.2 (by simp [hab.symm])
            have hy₀_mem : y₀ ∈ ({a} : Finset V)ᶜ := Finset.mem_compl.2 fun h => by
              have ha : y₀ = a := Finset.mem_singleton.1 h
              exact (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_right X hy₀Y))
                (by rw [ha]; exact Finset.mem_insert_self a {b})
            obtain ⟨walk⟩ := (hno_oneCut a) ⟨y₀, hy₀_mem⟩ ⟨b, hb_mem⟩
            have hstay : ∀ {p q : ((({a} : Finset V)ᶜ : Finset V) : Set V)},
                (G.induce ((({a} : Finset V)ᶜ : Finset V) : Set V)).Walk p q → p.1 ∈ K → q.1 ∈ K := by
              intro p q wl
              induction wl with
              | nil => intro hp; exact hp
              | @cons p r q hadj _ ih =>
                intro hpK
                apply ih
                have hr_ne_a : r.1 ≠ a := fun h => (Finset.mem_compl.1 r.2) (Finset.mem_singleton.2 h)
                have hr_ne_b : r.1 ≠ b := fun h => hno p.1 hpK (h ▸ hadj)
                have hrXY : r.1 ∈ X ∪ Y := hunXY ▸ Finset.mem_compl.2 (by simp [hr_ne_a, hr_ne_b])
                rcases Finset.mem_union.1 hrXY with hrX | hrY
                · exact (hnoXY r.1 hrX p.1 (hKY hpK) hadj.symm).elim
                · rcases Finset.mem_map.1 hpK with ⟨pY, hpYK, hpEq⟩
                  refine Finset.mem_map.2 ⟨⟨r.1, hrY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  exact (Finset.mem_filter.1 hpYK).2.trans
                    (SimpleGraph.Adj.reachable (show GY.Adj pY ⟨r.1, hrY⟩ from by
                      change G.Adj pY.1 r.1; dsimp at hpEq; rw [hpEq]; exact hadj))
            have hbK : b ∈ K := hstay walk (Finset.mem_map.2 ⟨⟨y₀, hy₀Y⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩, rfl⟩)
            exact Finset.disjoint_left.1 hK_disj_S hbK hbS
          -- Build branch sets: `branch a = insert a K`, `branch u = {u}` for `u ≠ a`!
          let br : {v : V // v ∈ S} → Finset V := fun u => if u.1 = a then insert a K else {u.1}
          refine ⟨br, fun u => by dsimp only [br]; split_ifs <;> simp, ?_, ?_, ?_⟩
          · intro u v huv
            dsimp only [br]
            split_ifs with hu hv hv'
            · exact (huv (Subtype.ext (hu.trans hv.symm))).elim
            · rw [Finset.disjoint_right]
              intro z hz1 hz2
              have hzv : z = v.1 := Finset.mem_singleton.1 hz1
              subst hzv
              rcases Finset.mem_insert.1 hz2 with h1 | h2
              · exact hv h1
              · exact Finset.disjoint_left.1 hK_disj_S h2 v.2
            · rw [Finset.disjoint_left]
              intro z hz1 hz2
              have hzu : z = u.1 := Finset.mem_singleton.1 hz1
              subst hzu
              rcases Finset.mem_insert.1 hz2 with h1 | h2
              · exact hu h1
              · exact Finset.disjoint_left.1 hK_disj_S h2 u.2
            · exact Finset.disjoint_singleton.2 (fun h => huv (Subtype.ext h))
          · intro u
            by_cases hu : u.1 = a
            · have hbr_eq : br u = insert a K := by simp [br, hu]
              rw [hbr_eq]
              let aK : Finset V := insert a K
              change (G.induce (aK : Set V)).Connected
              have : Nonempty (aK : Set V) := ⟨⟨a, Finset.mem_insert_self a K⟩⟩
              obtain ⟨k₁, hk₁K, hak₁⟩ := hK_adj_a
              have hy₀_in : y₀ ∈ aK := Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨⟨y₀, hy₀Y⟩,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩, rfl⟩)
              have hK_conn : ∀ z (hzK : z ∈ K), (G.induce (aK : Set V)).Reachable
                  ⟨y₀, hy₀_in⟩ ⟨z, Finset.mem_insert_of_mem hzK⟩ := by
                intro z hzK
                rcases Finset.mem_map.1 hzK with ⟨zY, hzYK, rfl⟩
                obtain ⟨wl⟩ := (Finset.mem_filter.1 hzYK).2
                have hlift : ∀ {p q : (Y : Set V)}, (w' : GY.Walk p q) → ∀ (hpK : p ∈ Ksub),
                    (G.induce (aK : Set V)).Reachable
                      ⟨p.1, Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨p, hpK, rfl⟩)⟩
                      ⟨q.1, Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨q,
                        Finset.mem_filter.2 ⟨Finset.mem_univ q,
                          (Finset.mem_filter.1 hpK).2.trans w'.reachable⟩, rfl⟩)⟩ := by
                  intro p q w'
                  induction w' with
                  | nil => intro _; exact SimpleGraph.Reachable.refl _
                  | @cons p r q hadj rest ih =>
                    intro hpK
                    have hrK : r ∈ Ksub := Finset.mem_filter.2 ⟨Finset.mem_univ r,
                      (Finset.mem_filter.1 hpK).2.trans (SimpleGraph.Adj.reachable (G := GY) hadj)⟩
                    exact (SimpleGraph.Adj.reachable (show (G.induce (aK : Set V)).Adj
                      ⟨p.1, Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨p, hpK, rfl⟩)⟩
                      ⟨r.1, Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨r, hrK, rfl⟩)⟩ from hadj)).trans (ih hrK)
                exact hlift wl (Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩)
              have hreach_a : ∀ z : (aK : Set V),
                  (G.induce (aK : Set V)).Reachable ⟨a, Finset.mem_insert_self a K⟩ z := by
                intro z
                rcases Finset.mem_insert.1 z.2 with hza | hzK
                · have : z = ⟨a, Finset.mem_insert_self a K⟩ := Subtype.ext hza
                  rw [this]
                · exact (SimpleGraph.Adj.reachable (show (G.induce (aK : Set V)).Adj
                    ⟨a, Finset.mem_insert_self a K⟩ ⟨k₁, Finset.mem_insert_of_mem hk₁K⟩ from hak₁)).trans
                    ((hK_conn k₁ hk₁K).symm.trans (hK_conn z.1 hzK))
              exact ⟨fun p q => (hreach_a p).symm.trans (hreach_a q)⟩
            · have hbr_eq : br u = {u.1} := by simp [br, hu]
              rw [hbr_eq]
              have : Nonempty (({u.1} : Finset V) : Set V) := ⟨⟨u.1, Finset.mem_singleton_self u.1⟩⟩
              refine ⟨fun p q => ?_⟩
              have hp : p.1 = u.1 := Finset.mem_singleton.1 p.2
              have hq : q.1 = u.1 := Finset.mem_singleton.1 q.2
              have : p = q := Subtype.ext (hp.trans hq.symm)
              rw [this]
          · intro u v huv
            have hmem_self : ∀ w : {v : V // v ∈ S}, w.1 ∈ br w := fun w => by
              dsimp only [br]; split_ifs with hw
              · rw [hw]; exact Finset.mem_insert_self a K
              · exact Finset.mem_singleton_self w.1
            rcases huv with hadj | ⟨hua, hvb⟩ | ⟨hub, hva⟩
            · exact ⟨u.1, hmem_self u, v.1, hmem_self v, hadj⟩
            · obtain ⟨k₂, hk₂K, hk₂b⟩ := hK_adj_b
              refine ⟨k₂, ?_, v.1, hmem_self v, hvb ▸ hk₂b⟩
              dsimp only [br]; simp only [hua, ↓reduceIte]; exact Finset.mem_insert_of_mem hk₂K
            · obtain ⟨k₂, hk₂K, hk₂b⟩ := hK_adj_b
              refine ⟨u.1, hmem_self u, k₂, ?_, hub ▸ hk₂b.symm⟩
              dsimp only [br]; simp only [hva, ↓reduceIte]; exact Finset.mem_insert_of_mem hk₂K
        have hfreeG' : K4MinorFree G' := fun hK4 => hfree (hasMinor_trans hminorG' hK4)
        -- Every `u ∈ X` has identical degree in `G'` and `G` (`≥ 3`)!
        have hS_nbr : ∀ u ∈ X, ∀ w : V, G.Adj u w → w ∈ S := fun u hu w huw => by
          by_cases hwa : w = a
          · subst hwa; exact haS
          · by_cases hwb : w = b
            · subst hwb; exact hbS
            · have hwXY : w ∈ X ∪ Y := hunXY ▸ Finset.mem_compl.2 (show w ∉ ({a, b} : Finset V) by simp [hwa, hwb])
              rcases Finset.mem_union.1 hwXY with hwX | hwY
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwX)
              · exact (hnoXY u hu w hwY huw).elim
        have hX_deg : ∀ u : {v : V // v ∈ S}, u.1 ≠ a → u.1 ≠ b → 3 ≤ undirDeg G' u := by
          intro u hua hub
          have huX : u.1 ∈ X := ((Finset.mem_insert.1 u.2).resolve_left hua |> Finset.mem_insert.1).resolve_left hub
          have hEqDeg : undirDeg G' u = undirDeg (G.induce (S : Set V)) u := by
            unfold undirDeg; congr 1; ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, G', hua, hub, false_and, or_false]
            rfl
          rw [hEqDeg, hdeg_induce_eq S u (hS_nbr u.1 huX)]
          exact hdeg_out u.1 (fun h => hxX (h ▸ huX)) (fun h => hyX (h ▸ huX))
        obtain ⟨u₀, hu₀X⟩ := hXne
        have hu₀a : u₀ ≠ a := fun h => (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_left Y (h ▸ hu₀X)))
          (Finset.mem_insert_self a {b})
        have hu₀b : u₀ ≠ b := fun h => (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_left Y (h ▸ hu₀X)))
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hS_ge3 : 3 ≤ Fintype.card {v : V // v ∈ S} := by
          have h3 := hX_deg ⟨u₀, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu₀X)⟩ hu₀a hu₀b
          unfold undirDeg at h3
          exact le_trans h3 (Finset.card_le_univ _)
        have hS_lt : Fintype.card {v : V // v ∈ S} < n := by
          rw [Fintype.card_coe, ← hcardV]
          obtain ⟨y₀, hy₀Y⟩ := hYne
          have hy₀S : y₀ ∉ S := fun hm => by
            rcases Finset.mem_insert.1 hm with rfl | hm'
            · exact (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_right X hy₀Y)) (Finset.mem_insert_self y₀ {b})
            · rcases Finset.mem_insert.1 hm' with rfl | hy₀X
              · exact (Finset.mem_compl.1 (hunXY ▸ Finset.mem_union_right X hy₀Y))
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₀))
              · exact Finset.disjoint_left.1 hXY hy₀X hy₀Y
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun heq => hy₀S (heq ▸ Finset.mem_univ y₀))
        have hab_G' : G'.Adj ⟨a, haS⟩ ⟨b, hbS⟩ := Or.inr (Or.inl ⟨rfl, rfl⟩)
        obtain ⟨v, hva, hvb, hvle⟩ := ih (Fintype.card {v : V // v ∈ S}) hS_lt hS_ge3 G'
          rfl hfreeG' ⟨a, haS⟩ ⟨b, hbS⟩ (Or.inr hab_G')
        have := hX_deg v (fun h => hva (Subtype.ext h)) (fun h => hvb (Subtype.ext h)); omega
      rcases hside with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
      · exact hkill A B hAne hBne hdisj hunion hnoAB hxA hyA
      · exact hkill B A hBne hAne hdisj.symm (by rw [Finset.union_comm]; exact hunion)
          (fun u hu v hv hadj => hnoAB v hv u hu hadj.symm) hxB hyB
    -- Case 4: `G` is `3`-vertex-connected on `n ≥ 4` vertices ⇒ build an explicit `K_4`-minor!
    -- First: `3`-connectivity on `n ≥ 4` forces EVERY vertex `v : V` to have `3 ≤ undirDeg G v`!
    have hall_deg3 : ∀ v : V, 3 ≤ undirDeg G v := by
      intro v
      by_contra hlt3
      let Nv : Finset V := Finset.univ.filter fun u => G.Adj v u
      have hNv_le2 : Nv.card ≤ 2 := by
        have : undirDeg G v = Nv.card := rfl
        omega
      have hv_not_Nv : v ∉ Nv := fun h => G.loopless.irrefl v (Finset.mem_filter.1 h).2
      have hcompl_card : 2 ≤ Nvᶜ.card := by
        rw [Finset.card_compl, hcardV]; omega
      have hrest_ne : (Nvᶜ.erase v).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem (Finset.mem_compl.2 hv_not_Nv)]; omega)
      obtain ⟨z, hz_mem⟩ := hrest_ne
      have hzv : z ≠ v := (Finset.mem_erase.1 hz_mem).1
      have hz_c : z ∈ Nvᶜ := (Finset.mem_erase.1 hz_mem).2
      -- Removing `Nv` (`|Nv| ≤ 2`) isolates `v` from `z`, contradicting `hconn` / `hno_oneCut` / `hno_twoCut`!
      have hnot_conn : ¬ (G.induce ((Nvᶜ : Finset V) : Set V)).Connected := by
        intro hc
        obtain ⟨wl⟩ := hc ⟨v, Finset.mem_compl.2 hv_not_Nv⟩ ⟨z, hz_c⟩
        cases wl with
        | nil => exact hzv rfl
        | @cons _ w _ hadj _ =>
          exact (Finset.mem_compl.1 w.2) (Finset.mem_filter.2 ⟨Finset.mem_univ w.1, hadj⟩)
      have hcases : Nv.card = 0 ∨ Nv.card = 1 ∨ Nv.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hNv0 : Nv = ∅ := Finset.card_eq_zero.1 h0
        have : Nonempty ((Nvᶜ : Finset V) : Set V) := ⟨⟨v, Finset.mem_compl.2 hv_not_Nv⟩⟩
        apply hnot_conn
        refine ⟨fun a b => ?_⟩
        obtain ⟨wl⟩ := hconn a.1 b.1
        have hlift : ∀ {p q : V}, G.Walk p q →
            (G.induce ((Nvᶜ : Finset V) : Set V)).Reachable ⟨p, by simp [hNv0]⟩ ⟨q, by simp [hNv0]⟩ := by
          intro p q w'; induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p r q hadj _ ih =>
            exact (SimpleGraph.Adj.reachable (show (G.induce ((Nvᶜ : Finset V) : Set V)).Adj
              ⟨p, by simp [hNv0]⟩ ⟨r, by simp [hNv0]⟩ from hadj)).trans ih
        exact hlift wl
      · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
        rw [hc] at hnot_conn; exact hnot_conn (hno_oneCut c)
      · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 h2
        rw [hab_eq] at hnot_conn; exact hnot_conn (hno_twoCut a b hab)
    -- Remove `w := x`; `G₁ = G.induce ({w}ᶜ)` has min degree `≥ 2`, hence contains a cycle `C`!
    let w : V := x
    let G₁ := G.induce ((({w} : Finset V)ᶜ : Finset V) : Set V)
    have hW1_ne : ({w} : Finset V)ᶜ.Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_compl, Finset.card_singleton, hcardV]; omega)
    have : Nonempty ((({w} : Finset V)ᶜ : Finset V) : Set V) := hW1_ne.to_subtype
    have hG₁_deg2 : ∀ u : ((({w} : Finset V)ᶜ : Finset V) : Set V), 2 ≤ undirDeg G₁ u := by
      intro u
      have hu3 := hall_deg3 u.1
      let Nu : Finset V := Finset.univ.filter fun z => G.Adj u.1 z
      have hsub : Nu.erase w ⊆ (Finset.univ.filter fun z : ((({w} : Finset V)ᶜ : Finset V) : Set V) => G₁.Adj u z).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro z hz
        rcases Finset.mem_erase.1 hz with ⟨hzw, hzNu⟩
        exact Finset.mem_map.2 ⟨⟨z, Finset.mem_compl.2 (show z ∉ ({w} : Finset V) by simp [hzw])⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hzNu).2⟩, rfl⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_map] at hcard_le
      have herase : Nu.card - 1 ≤ (Nu.erase w).card := by
        by_cases hwm : w ∈ Nu
        · rw [Finset.card_erase_of_mem hwm]
        · rw [Finset.erase_eq_of_notMem hwm]; omega
      have hNu_eq : Nu.card = undirDeg G u.1 := rfl
      have hG1_eq : (Finset.univ.filter fun z : ((({w} : Finset V)ᶜ : Finset V) : Set V) => G₁.Adj u z).card =
          undirDeg G₁ u := rfl
      omega
    obtain ⟨k, hk3, φ, hφ_adj⟩ := exists_undirCycle_of_minDeg_ge_two hG₁_deg2
    -- `C` is the cycle vertices in `V`; `w ∉ C`
    let C : Finset V := Finset.univ.image fun i : Fin k => (φ i).1
    have hw_not_C : w ∉ C := by
      intro hwC
      rcases Finset.mem_image.1 hwC with ⟨i, _, hi⟩
      exact (Finset.mem_compl.1 (φ i).2) (Finset.mem_singleton.2 hi)
    -- Let `K` be the connected component of `w` in `G.induce Cᶜ`
    let GCc := G.induce ((Cᶜ : Finset V) : Set V)
    let Ksub : Finset ((Cᶜ : Finset V) : Set V) := Finset.univ.filter fun u => GCc.Reachable ⟨w, Finset.mem_compl.2 hw_not_C⟩ u
    let K : Finset V := Ksub.map ⟨Subtype.val, Subtype.val_injective⟩
    have hwK : w ∈ K := Finset.mem_map.2 ⟨⟨w, Finset.mem_compl.2 hw_not_C⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩, rfl⟩
    have hK_disj_C : Disjoint K C := by
      rw [Finset.disjoint_left]
      intro v hvK hvC
      rcases Finset.mem_map.1 hvK with ⟨u, _, rfl⟩
      exact (Finset.mem_compl.1 u.2) hvC
    -- Attachments of `K` on the cycle `C`
    let Attach : Finset (Fin k) := Finset.univ.filter fun i : Fin k => ∃ u ∈ K, G.Adj u (φ i).1
    have hAttach_ge3 : 3 ≤ Attach.card := by
      by_contra hlt3
      let S : Finset V := Attach.image fun i => (φ i).1
      have hS_card : S.card ≤ 2 := (Finset.card_image_le).trans (by omega)
      have hS_sub_C : S ⊆ C := fun v hv => by
        rcases Finset.mem_image.1 hv with ⟨i, _, rfl⟩
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
      -- Pick a cycle vertex `φ j₀ ∉ S` (exists since `k ≥ 3 > Attach.card`)
      have hex_j₀ : ∃ j₀ : Fin k, j₀ ∉ Attach := by
        by_contra hall; push Not at hall
        have huniv : Attach = Finset.univ := Finset.eq_univ_iff_forall.2 hall
        have := congrArg Finset.card huniv
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      obtain ⟨j₀, hj₀_not⟩ := hex_j₀
      have hj₀_not_S : (φ j₀).1 ∉ S := fun hm => by
        rcases Finset.mem_image.1 hm with ⟨i, hiA, heq⟩
        exact hj₀_not ((φ.injective (Subtype.ext heq)) ▸ hiA)
      have hw_not_S : w ∉ S := fun hm => hw_not_C (hS_sub_C hm)
      -- Removing `S` (`|S| ≤ 2`) separates `w ∈ K` from `(φ j₀).1 ∈ C \ S`, contradicting 3-connectivity!
      have hnot_connS : ¬ (G.induce ((Sᶜ : Finset V) : Set V)).Connected := by
        intro hc
        obtain ⟨wl⟩ := hc ⟨w, Finset.mem_compl.2 hw_not_S⟩ ⟨(φ j₀).1, Finset.mem_compl.2 hj₀_not_S⟩
        have hstay : ∀ {p q : ((Sᶜ : Finset V) : Set V)}, (G.induce ((Sᶜ : Finset V) : Set V)).Walk p q → p.1 ∈ K → q.1 ∈ K := by
          intro p q w'
          induction w' with
          | nil => intro hp; exact hp
          | @cons p r q hadj _ ih =>
            intro hpK
            apply ih
            by_cases hrC : r.1 ∈ C
            · exfalso
              rcases Finset.mem_image.1 hrC with ⟨i, _, hiEq⟩
              have hiA : i ∈ Attach := Finset.mem_filter.2 ⟨Finset.mem_univ i, p.1, hpK, hiEq ▸ hadj⟩
              have hrS : r.1 ∈ S := Finset.mem_image.2 ⟨i, hiA, hiEq⟩
              exact (Finset.mem_compl.1 r.2) hrS
            · rcases Finset.mem_map.1 hpK with ⟨pC, hpCK, hpEq⟩
              refine Finset.mem_map.2 ⟨⟨r.1, Finset.mem_compl.2 hrC⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              exact (Finset.mem_filter.1 hpCK).2.trans
                (SimpleGraph.Adj.reachable (show GCc.Adj pC ⟨r.1, Finset.mem_compl.2 hrC⟩ from by
                  change G.Adj pC.1 r.1; dsimp at hpEq; rw [hpEq]; exact hadj))
        exact Finset.disjoint_left.1 hK_disj_C (hstay wl hwK) (Finset.mem_image.2 ⟨j₀, Finset.mem_univ j₀, rfl⟩)
      have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
        have : Nonempty ((Sᶜ : Finset V) : Set V) := ⟨⟨w, Finset.mem_compl.2 hw_not_S⟩⟩
        apply hnot_connS
        refine ⟨fun a b => ?_⟩
        obtain ⟨wl⟩ := hconn a.1 b.1
        have hlift : ∀ {p q : V}, G.Walk p q →
            (G.induce ((Sᶜ : Finset V) : Set V)).Reachable ⟨p, by simp [hS0]⟩ ⟨q, by simp [hS0]⟩ := by
          intro p q w'; induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p r q hadj _ ih =>
            exact (SimpleGraph.Adj.reachable (show (G.induce ((Sᶜ : Finset V) : Set V)).Adj
              ⟨p, by simp [hS0]⟩ ⟨r, by simp [hS0]⟩ from hadj)).trans ih
        exact hlift wl
      · obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
        rw [hc] at hnot_connS; exact hnot_connS (hno_oneCut c)
      · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 h2
        rw [hab_eq] at hnot_connS; exact hnot_connS (hno_twoCut a b hab)
    -- Extract 3 distinct ordered attachments `i₀ < i₁ < i₂` in `Attach`!
    obtain ⟨i₀, hi₀A, hi₀_min⟩ := Attach.exists_min_image Fin.val (Finset.card_pos.1 (by omega))
    have hA1_ne : (Attach.erase i₀).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hi₀A]; omega)
    obtain ⟨i₁, hi₁E, hi₁_min⟩ := (Attach.erase i₀).exists_min_image Fin.val hA1_ne
    have hi₁A : i₁ ∈ Attach := (Finset.mem_erase.1 hi₁E).2
    have hi₀₁ : i₀.val < i₁.val := by
      have hne : i₁ ≠ i₀ := (Finset.mem_erase.1 hi₁E).1
      have hle := hi₀_min i₁ hi₁A
      have := Fin.val_ne_of_ne hne; omega
    have hA2_ne : ((Attach.erase i₀).erase i₁).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hi₁E, Finset.card_erase_of_mem hi₀A]; omega)
    obtain ⟨i₂, hi₂E⟩ := hA2_ne
    have hi₂E1 : i₂ ∈ Attach.erase i₀ := (Finset.mem_erase.1 hi₂E).2
    have hi₂A : i₂ ∈ Attach := (Finset.mem_erase.1 hi₂E1).2
    have hi₁₂ : i₁.val < i₂.val := by
      have hne : i₂ ≠ i₁ := (Finset.mem_erase.1 hi₂E).1
      have hle := hi₁_min i₂ hi₂E1
      have := Fin.val_ne_of_ne hne; omega
    -- Split the cycle into 3 connected arcs + `K` = explicit `K_4` minor!
    let Arc0 : Finset (Fin k) := Finset.univ.filter fun j => i₀.val ≤ j.val ∧ j.val < i₁.val
    let Arc1 : Finset (Fin k) := Finset.univ.filter fun j => i₁.val ≤ j.val ∧ j.val < i₂.val
    let Arc2 : Finset (Fin k) := Finset.univ.filter fun j => i₂.val ≤ j.val ∨ j.val < i₀.val
    let br : Fin 4 → Finset V
      | 0 => Arc0.image fun j => (φ j).1
      | 1 => Arc1.image fun j => (φ j).1
      | 2 => Arc2.image fun j => (φ j).1
      | 3 => K
    have hφ_inj_val : Function.Injective (fun j : Fin k => (φ j).1) := fun a b h => φ.injective (Subtype.ext h)
    -- Helper: stepping forward along the cycle in `G`
    have hstep_cyc : ∀ j : Fin k, G.Adj (φ j).1 (φ ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1 :=
      fun j => hφ_adj j
    -- Connectedness of an arc `Arc` of indices in `Fin k`
    have harc_conn : ∀ (Arc : Finset (Fin k)) (r₀ : Fin k) (hr₀ : r₀ ∈ Arc)
        (hreach_r : ∀ j ∈ Arc, ∃ t : ℕ, (∀ s < t, (⟨(r₀.val + s) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ Arc) ∧
          (⟨(r₀.val + t) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j),
        (G.induce ((Arc.image fun j => (φ j).1) : Set V)).Connected := by
      intro Arc r₀ hr₀ hreach_r
      let Img : Finset V := Arc.image fun j => (φ j).1
      have : Nonempty (Img : Set V) := ⟨⟨(φ r₀).1, Finset.mem_image.2 ⟨r₀, hr₀, rfl⟩⟩⟩
      have hto_r₀ : ∀ x : (Img : Set V),
          (G.induce (Img : Set V)).Reachable ⟨(φ r₀).1, Finset.mem_image.2 ⟨r₀, hr₀, rfl⟩⟩ x := by
        intro x
        rcases Finset.mem_image.1 x.2 with ⟨j, hjArc, hjEq⟩
        obtain ⟨t, ht_in, ht_eq⟩ := hreach_r j hjArc
        have hwalk : ∀ d : ℕ, (hd : d ≤ t) →
            (hmem : (⟨(r₀.val + d) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ Arc) →
            (G.induce (Img : Set V)).Reachable ⟨(φ r₀).1, Finset.mem_image.2 ⟨r₀, hr₀, rfl⟩⟩
              ⟨(φ ⟨(r₀.val + d) % k, Nat.mod_lt _ (by omega)⟩).1, Finset.mem_image.2 ⟨_, hmem, rfl⟩⟩ := by
          intro d
          induction d with
          | zero =>
            intro _ hmem0
            have h0 : (⟨(r₀.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r₀ :=
              Fin.ext (by simp [Nat.mod_eq_of_lt r₀.isLt])
            have heq_sub : (⟨(φ ⟨(r₀.val + 0) % k, Nat.mod_lt _ (by omega)⟩).1,
                Finset.mem_image.2 ⟨_, hmem0, rfl⟩⟩ : (Img : Set V)) =
                ⟨(φ r₀).1, Finset.mem_image.2 ⟨r₀, hr₀, rfl⟩⟩ :=
              Subtype.ext (congrArg (fun z => (φ z).1) h0)
            rw [heq_sub]
          | succ d ih =>
            intro hd hmem
            have hprev_mem := ht_in d (by omega)
            have hprev := ih (by omega) hprev_mem
            have hadj : G.Adj (φ ⟨(r₀.val + d) % k, Nat.mod_lt _ (by omega)⟩).1
                (φ ⟨(r₀.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩).1 := by
              have h1 := hstep_cyc ⟨(r₀.val + d) % k, Nat.mod_lt _ (by omega)⟩
              have hmod : ((r₀.val + d) % k + 1) % k = (r₀.val + (d + 1)) % k := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              have hfin : (⟨((r₀.val + d) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                  ⟨(r₀.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
              rwa [hfin] at h1
            exact hprev.trans (SimpleGraph.Adj.reachable (show (G.induce (Img : Set V)).Adj
              ⟨(φ ⟨(r₀.val + d) % k, Nat.mod_lt _ (by omega)⟩).1, Finset.mem_image.2 ⟨_, hprev_mem, rfl⟩⟩
              ⟨(φ ⟨(r₀.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩).1, Finset.mem_image.2 ⟨_, hmem, rfl⟩⟩ from hadj))
        have hres := hwalk t le_rfl (ht_eq.symm ▸ hjArc)
        have hEqx : (⟨(φ ⟨(r₀.val + t) % k, Nat.mod_lt _ (by omega)⟩).1,
            Finset.mem_image.2 ⟨_, ht_eq.symm ▸ hjArc, rfl⟩⟩ : (Img : Set V)) = x :=
          Subtype.ext (by dsimp; rw [ht_eq, hjEq])
        rwa [hEqx] at hres
      exact ⟨fun a b => (hto_r₀ a).symm.trans (hto_r₀ b)⟩
    apply hfree
    refine ⟨br, ?_, ?_, ?_, ?_⟩
    · intro r; fin_cases r
      · exact ⟨(φ i₀).1, Finset.mem_image.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₀₁⟩, rfl⟩⟩
      · exact ⟨(φ i₁).1, Finset.mem_image.2 ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₁₂⟩, rfl⟩⟩
      · exact ⟨(φ i₂).1, Finset.mem_image.2 ⟨i₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl le_rfl⟩, rfl⟩⟩
      · exact ⟨w, hwK⟩
    · intro r₁ r₂ hr
      have hdisj_arc : ∀ A₁ A₂ : Finset (Fin k), Disjoint A₁ A₂ →
          Disjoint (A₁.image fun j => (φ j).1) (A₂.image fun j => (φ j).1) := fun A₁ A₂ hA => by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.1 hv1 with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.1 hv2 with ⟨j₂, hj₂, heq⟩
        exact Finset.disjoint_left.1 hA hj₁ (hφ_inj_val heq ▸ hj₂)
      have hsubC : ∀ A : Finset (Fin k), (A.image fun j => (φ j).1) ⊆ C := fun A v hv => by
        rcases Finset.mem_image.1 hv with ⟨j, _, rfl⟩; exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
      have hd01 : Disjoint Arc0 Arc1 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
      have hd02 : Disjoint Arc0 Arc2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
      have hd12 : Disjoint Arc1 Arc2 := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
      fin_cases r₁ <;> fin_cases r₂
      · exact (hr rfl).elim
      · exact hdisj_arc Arc0 Arc1 hd01
      · exact hdisj_arc Arc0 Arc2 hd02
      · exact (hK_disj_C.symm).mono_left (hsubC Arc0)
      · exact hdisj_arc Arc1 Arc0 hd01.symm
      · exact (hr rfl).elim
      · exact hdisj_arc Arc1 Arc2 hd12
      · exact (hK_disj_C.symm).mono_left (hsubC Arc1)
      · exact hdisj_arc Arc2 Arc0 hd02.symm
      · exact hdisj_arc Arc2 Arc1 hd12.symm
      · exact (hr rfl).elim
      · exact (hK_disj_C.symm).mono_left (hsubC Arc2)
      · exact hK_disj_C.mono_right (hsubC Arc0)
      · exact hK_disj_C.mono_right (hsubC Arc1)
      · exact hK_disj_C.mono_right (hsubC Arc2)
      · exact (hr rfl).elim
    · intro r; fin_cases r
      · refine harc_conn Arc0 i₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₀₁⟩) fun j hj => ?_
        have hjv := (Finset.mem_filter.1 hj).2
        refine ⟨j.val - i₀.val, fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
        dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine harc_conn Arc1 i₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₁₂⟩) fun j hj => ?_
        have hjv := (Finset.mem_filter.1 hj).2
        refine ⟨j.val - i₁.val, fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
        dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine harc_conn Arc2 i₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl le_rfl⟩) fun j hj => ?_
        rcases (Finset.mem_filter.1 hj).2 with hge | hlt
        · refine ⟨j.val - i₂.val, fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩,
            Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
          dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · refine ⟨k - i₂.val + j.val, fun s hs => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (by dsimp; have : i₂.val + (k - i₂.val + j.val) = k + j.val := by omega
                        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])⟩
          dsimp
          by_cases hwrap : i₂.val + s < k
          · left; rw [Nat.mod_eq_of_lt hwrap]; omega
          · right
            have hsub : i₂.val + s = k + (i₂.val + s - k) := by omega
            rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      · -- Connectedness of `K` in `G`
        have : Nonempty (K : Set V) := ⟨⟨w, hwK⟩⟩
        have hto_w : ∀ z : (K : Set V), (G.induce (K : Set V)).Reachable ⟨w, hwK⟩ z := by
          intro z
          rcases Finset.mem_map.1 z.2 with ⟨zC, hzCK, hzEq⟩
          obtain ⟨wl⟩ := (Finset.mem_filter.1 hzCK).2
          have hlift : ∀ {p q : ((Cᶜ : Finset V) : Set V)}, (w' : GCc.Walk p q) → ∀ (hpK : p ∈ Ksub),
              (G.induce (K : Set V)).Reachable ⟨p.1, Finset.mem_map.2 ⟨p, hpK, rfl⟩⟩
                ⟨q.1, Finset.mem_map.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q,
                  (Finset.mem_filter.1 hpK).2.trans w'.reachable⟩, rfl⟩⟩ := by
            intro p q w'
            induction w' with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons p r q hadj _ ih =>
              intro hpK
              have hrK : r ∈ Ksub := Finset.mem_filter.2 ⟨Finset.mem_univ r,
                (Finset.mem_filter.1 hpK).2.trans (SimpleGraph.Adj.reachable (G := GCc) hadj)⟩
              exact (SimpleGraph.Adj.reachable (show (G.induce (K : Set V)).Adj
                ⟨p.1, Finset.mem_map.2 ⟨p, hpK, rfl⟩⟩
                ⟨r.1, Finset.mem_map.2 ⟨r, hrK, rfl⟩⟩ from hadj)).trans (ih hrK)
          have hres := hlift wl (Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩)
          have hEqz : (⟨zC.1, Finset.mem_map.2 ⟨zC, hzCK, rfl⟩⟩ : (K : Set V)) = z := Subtype.ext hzEq
          rwa [hEqz] at hres
        exact ⟨fun a b => (hto_w a).symm.trans (hto_w b)⟩
    · -- All 6 pairs of distinct vertices in `Fin 4` have a crossing edge!
      have he01 : ∃ u ∈ br 0, ∃ v ∈ br 1, G.Adj u v := by
        let j : Fin k := ⟨i₁.val - 1, by omega⟩
        have hj0 : j ∈ Arc0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [j]; omega, by dsimp [j]; omega⟩
        have hsucc : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₁ := by
          ext; dsimp [j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact ⟨(φ j).1, Finset.mem_image.2 ⟨j, hj0, rfl⟩,
          (φ i₁).1, Finset.mem_image.2 ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₁₂⟩, rfl⟩,
          hsucc ▸ hstep_cyc j⟩
      have he12 : ∃ u ∈ br 1, ∃ v ∈ br 2, G.Adj u v := by
        let j : Fin k := ⟨i₂.val - 1, by omega⟩
        have hj1 : j ∈ Arc1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp [j]; omega, by dsimp [j]; omega⟩
        have hsucc : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₂ := by
          ext; dsimp [j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact ⟨(φ j).1, Finset.mem_image.2 ⟨j, hj1, rfl⟩,
          (φ i₂).1, Finset.mem_image.2 ⟨i₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl le_rfl⟩, rfl⟩,
          hsucc ▸ hstep_cyc j⟩
      have he20 : ∃ u ∈ br 2, ∃ v ∈ br 0, G.Adj u v := by
        let j : Fin k := ⟨(i₀.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        have hj2 : j ∈ Arc2 := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          by_cases hi0 : i₀.val = 0
          · left; dsimp [j]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · right; dsimp [j]
            have h1 : i₀.val + k - 1 = k + (i₀.val - 1) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        have hsucc : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i₀ := by
          ext; dsimp [j]
          by_cases hi0 : i₀.val = 0
          · have hinner : (i₀.val + k - 1) % k = k - 1 := by
              rw [hi0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
            rw [hinner, show k - 1 + 1 = k by omega, Nat.mod_self, hi0]
          · have hinner : (i₀.val + k - 1) % k = i₀.val - 1 := by
              have h1 : i₀.val + k - 1 = k + (i₀.val - 1) := by omega
              rw [h1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
            rw [hinner, show i₀.val - 1 + 1 = i₀.val by omega, Nat.mod_eq_of_lt i₀.isLt]
        exact ⟨(φ j).1, Finset.mem_image.2 ⟨j, hj2, rfl⟩,
          (φ i₀).1, Finset.mem_image.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₀₁⟩, rfl⟩,
          hsucc ▸ hstep_cyc j⟩
      have he30 : ∃ u ∈ br 3, ∃ v ∈ br 0, G.Adj u v := by
        obtain ⟨u, huK, hu_adj⟩ := (Finset.mem_filter.1 hi₀A).2
        exact ⟨u, huK, (φ i₀).1, Finset.mem_image.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₀₁⟩, rfl⟩, hu_adj⟩
      have he31 : ∃ u ∈ br 3, ∃ v ∈ br 1, G.Adj u v := by
        obtain ⟨u, huK, hu_adj⟩ := (Finset.mem_filter.1 hi₁A).2
        exact ⟨u, huK, (φ i₁).1, Finset.mem_image.2 ⟨i₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hi₁₂⟩, rfl⟩, hu_adj⟩
      have he32 : ∃ u ∈ br 3, ∃ v ∈ br 2, G.Adj u v := by
        obtain ⟨u, huK, hu_adj⟩ := (Finset.mem_filter.1 hi₂A).2
        exact ⟨u, huK, (φ i₂).1, Finset.mem_image.2 ⟨i₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl le_rfl⟩, rfl⟩, hu_adj⟩
      intro r₁ r₂ hr
      have hne : r₁ ≠ r₂ := hr
      fin_cases r₁ <;> fin_cases r₂
      · exact (hne rfl).elim
      · exact he01
      · obtain ⟨u, hu, v, hv, h⟩ := he20; exact ⟨v, hv, u, hu, h.symm⟩
      · obtain ⟨u, hu, v, hv, h⟩ := he30; exact ⟨v, hv, u, hu, h.symm⟩
      · obtain ⟨u, hu, v, hv, h⟩ := he01; exact ⟨v, hv, u, hu, h.symm⟩
      · exact (hne rfl).elim
      · exact he12
      · obtain ⟨u, hu, v, hv, h⟩ := he31; exact ⟨v, hv, u, hu, h.symm⟩
      · exact he20
      · obtain ⟨u, hu, v, hv, h⟩ := he12; exact ⟨v, hv, u, hu, h.symm⟩
      · exact (hne rfl).elim
      · obtain ⟨u, hu, v, hv, h⟩ := he32; exact ⟨v, hv, u, hu, h.symm⟩
      · exact he30
      · exact he31
      · exact he32
      · exact (hne rfl).elim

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
    unfold undirDeg at h3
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
  have hCM : C * M_FF = 1 := Matrix.nonsing_inv_mul M_FF hMFF_unit
  have hMC : M_FF * C = 1 := Matrix.mul_nonsing_inv M_FF hMFF_unit
  -- Determinant identity: `det(N_FF) = det(M_FF) * d_F` via `Matrix.det_fromBlocks₁₁ / ₂₂`
  have hdet_NF : (principalSub N F).det = M_FF.det * d_F := by
    let col1 : Matrix {x : V // x ∈ F} Unit ℝ := Matrix.of fun _ _ => 1
    let row1 : Matrix Unit {x : V // x ∈ F} ℝ := Matrix.of fun _ _ => 1
    have hMFF_u : IsUnit M_FF := (Matrix.isUnit_iff_isUnit_det _).mpr hMFF_unit
    obtain ⟨iM⟩ := hMFF_u.nonempty_invertible
    let : Invertible M_FF := iM
    let : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
    have hinv_eq : ⅟M_FF = C := invOf_eq_nonsing_inv M_FF
    have h1 := Matrix.det_fromBlocks₁₁ M_FF (-col1) (-row1) (1 : Matrix Unit Unit ℝ)
    have h2 := Matrix.det_fromBlocks₂₂ M_FF (-col1) (-row1) (1 : Matrix Unit Unit ℝ)
    have hN_eq : M_FF - (-col1) * ⅟(1 : Matrix Unit Unit ℝ) * (-row1) = principalSub N F := by
      ext i j
      simp [M_FF, col1, row1, principalSub, N, chSignedMat, allOnes_apply, Matrix.mul_apply]
      rfl
    have hdF_eq : ((1 : Matrix Unit Unit ℝ) - (-row1) * ⅟M_FF * (-col1)).det = d_F := by
      rw [Matrix.det_unique, hinv_eq]
      simp [row1, col1, d_F, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      exact Finset.sum_comm
    rw [hN_eq, Matrix.det_one, one_mul] at h2
    rw [hdF_eq] at h1
    exact h2.symm.trans h1
  refine ⟨hmod, hMFF_unit, hdet_NF, ?_⟩
  intro hN_unit B u v T B_KK u_K v_K borderedOp borderedInv
  have hNB : N * B = 1 := Matrix.mul_nonsing_inv N hN_unit
  have hBN : B * N = 1 := Matrix.nonsing_inv_mul N hN_unit
  have hsum_v_eq_T : ∑ x : V, v x = T := by
    dsimp only [v, T, u]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    exact Finset.sum_comm
  -- Global identities: `M * B = 1 + 1 ⊗ v`, `M *ᵥ u = (1 + T) • 1`
  have hMB : M * B = 1 + Matrix.vecMulVec (fun _ => (1 : ℝ)) v := by
    have hsub : M * B - allOnes * B = 1 := by
      rw [← Matrix.sub_mul]; exact hNB
    have hallB : allOnes * B = Matrix.vecMulVec (fun _ => (1 : ℝ)) v := by
      ext i j
      simp only [Matrix.mul_apply, allOnes_apply, one_mul, Matrix.vecMulVec_apply, v,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    rw [hallB] at hsub
    exact eq_add_of_sub_eq hsub
  have hMu : M *ᵥ u = (1 + T) • (fun _ => (1 : ℝ)) := by
    have hNu : N *ᵥ u = fun _ => (1 : ℝ) := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
    ext i
    have h1 : (M *ᵥ u) i - (allOnes *ᵥ u) i = 1 := by
      have hi := congrFun hNu i
      simpa [N, M, chSignedMat, Matrix.sub_mulVec] using hi
    have h2 : (allOnes *ᵥ u) i = T := by
      simp [Matrix.mulVec, dotProduct, allOnes_apply, T]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    linarith
  -- Helper: split any sum over `V` into `K = Fᶜ` and `F`
  have hsum_split : ∀ f : V → ℝ, ∑ x : V, f x =
      (∑ x : {y : V // y ∈ K}, f x.1) + ∑ x : {y : V // y ∈ F}, f x.1 := fun f => by
    have hdisj : Disjoint K F := disjoint_compl_left
    have hunion : K ∪ F = Finset.univ := by ext x; simp [K]; tauto
    calc ∑ x : V, f x = ∑ x ∈ K ∪ F, f x := by rw [hunion]
      _ = (∑ x ∈ K, f x) + ∑ x ∈ F, f x := Finset.sum_union hdisj
      _ = (∑ x : {y : V // y ∈ K}, f x.1) + ∑ x : {y : V // y ∈ F}, f x.1 := by
          rw [Finset.sum_coe_sort K f, Finset.sum_coe_sort F f]
  -- Block decompositions of `M * B = 1 + 1 ⊗ v` and `M *ᵥ u = (1 + T) • 1`
  let B_FK : Matrix {x : V // x ∈ F} {x : V // x ∈ K} ℝ := blockSub B F K
  let u_F : {x : V // x ∈ F} → ℝ := fun i => u i.1
  have hF_B : R * B_KK + M_FF * B_FK = Matrix.vecMulVec (fun _ => (1 : ℝ)) v_K := by
    ext i j
    have hij := congrFun (congrFun hMB i.1) j.1
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_compl.1 j.2) (h ▸ i.2)
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add,
      Matrix.vecMulVec_apply, one_mul, Matrix.mul_apply] at hij ⊢
    rw [hsum_split] at hij
    exact hij
  have hBFK_eq : B_FK = C * Matrix.vecMulVec (fun _ => (1 : ℝ)) v_K - C * R * B_KK := by
    have h1 : C * (R * B_KK + M_FF * B_FK) = C * Matrix.vecMulVec (fun _ => (1 : ℝ)) v_K :=
      congrArg (C * ·) hF_B
    rw [Matrix.mul_add, ← Matrix.mul_assoc C M_FF B_FK, hCM, Matrix.one_mul,
      ← Matrix.mul_assoc C R B_KK] at h1
    exact eq_sub_of_add_eq' h1
  have hK_B : principalSub M K * B_KK + L * B_FK =
      1 + Matrix.vecMulVec (fun _ => (1 : ℝ)) v_K := by
    ext i j
    have hij := congrFun (congrFun hMB i.1) j.1
    simp only [Matrix.add_apply, Matrix.one_apply, Subtype.ext_iff, Matrix.vecMulVec_apply,
      one_mul, Matrix.mul_apply] at hij ⊢
    rw [hsum_split] at hij
    exact hij
  -- Block `(1,1)` of `borderedOp * borderedInv = 1`
  have hblk11 : D_blk * B_KK - Matrix.vecMulVec a v_K = 1 := by
    have h1 := hK_B
    rw [hBFK_eq, Matrix.mul_sub, ← Matrix.mul_assoc L (C * R) B_KK, ← Matrix.mul_assoc L C R,
      ← Matrix.mul_assoc L C (Matrix.vecMulVec _ v_K)] at h1
    have hsub : D_blk * B_KK = principalSub M K * B_KK - L * C * R * B_KK := by
      dsimp only [D_blk, schurCompElim, L, R, C, M_FF, K]
      rw [Matrix.sub_mul]
    have hLCv : (L * C) * Matrix.vecMulVec (fun _ => (1 : ℝ)) v_K =
        Matrix.vecMulVec (L *ᵥ (C *ᵥ (fun _ => (1 : ℝ)))) v_K := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_one, one_mul]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    have ha_vec : Matrix.vecMulVec (fun _ => (1 : ℝ)) v_K -
        Matrix.vecMulVec (L *ᵥ (C *ᵥ (fun _ => (1 : ℝ)))) v_K = Matrix.vecMulVec a v_K := by
      ext i j; simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, a, Pi.sub_apply]; ring
    ext i j
    have hij := congrFun (congrFun h1 i) j
    have hs := congrFun (congrFun hsub i) j
    have hlc := congrFun (congrFun hLCv i) j
    have hav := congrFun (congrFun ha_vec i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij hs hav ⊢
    linarith
  -- `F`-row and `K`-row of `M *ᵥ u = (1 + T) • 1`
  have hF_u : R *ᵥ u_K + M_FF *ᵥ u_F = (1 + T) • (fun _ => (1 : ℝ)) := by
    ext i
    have hi := congrFun hMu i.1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one] at hi ⊢
    rw [hsum_split] at hi
    exact hi
  have huF_eq : u_F = (1 + T) • (C *ᵥ (fun _ => (1 : ℝ))) - C *ᵥ (R *ᵥ u_K) := by
    have hCMu : C *ᵥ (M_FF *ᵥ u_F) = u_F := by
      rw [Matrix.mulVec_mulVec, hCM, Matrix.one_mulVec]
    have h1 := congrArg (C *ᵥ ·) hF_u
    rw [Matrix.mulVec_add, hCMu, Matrix.mulVec_smul] at h1
    exact eq_sub_of_add_eq' h1
  have hK_u : principalSub M K *ᵥ u_K + L *ᵥ u_F = (1 + T) • (fun _ => (1 : ℝ)) := by
    ext i
    have hi := congrFun hMu i.1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one] at hi ⊢
    rw [hsum_split] at hi
    exact hi
  -- Block `(1,2)` of `borderedOp * borderedInv = 1`
  have hblk12 : D_blk *ᵥ u_K - (1 + T) • a = 0 := by
    have h1 := hK_u
    rw [huF_eq, Matrix.mulVec_sub, Matrix.mulVec_smul] at h1
    ext i
    have hi := congrFun h1 i
    have hsub : (D_blk *ᵥ u_K) i = (principalSub M K *ᵥ u_K) i - (L *ᵥ (C *ᵥ (R *ᵥ u_K))) i := by
      dsimp only [D_blk, schurCompElim, L, R, C, M_FF, K]
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rfl
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, a] at hi ⊢
    linarith
  -- Helper: `1_F ⬝ᵥ (C *ᵥ (R *ᵥ w)) = (Rᵀ *ᵥ (Cᵀ *ᵥ 1_F)) ⬝ᵥ w`
  have hdot_CR : ∀ w : {x : V // x ∈ K} → ℝ,
      dotProduct (fun _ : {x : V // x ∈ F} => (1 : ℝ)) (C *ᵥ (R *ᵥ w)) =
        dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ : {x : V // x ∈ F} => (1 : ℝ)))) w := fun w => by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, one_mul, mul_one]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : ∀ j : {x : V // x ∈ F},
        ∑ i : {x : V // x ∈ F}, ∑ k : {x : V // x ∈ K}, C i j * (R j k * w k) =
        ∑ k : {x : V // x ∈ K}, ∑ i : {x : V // x ∈ F}, C i j * (R j k * w k) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by ring
  -- Block `(2,1)` of `borderedOp * borderedInv = 1`: `B_KKᵀ *ᵥ b = d_F • v_K`
  have hblk21 : B_KKᵀ *ᵥ b = d_F • v_K := by
    ext j
    have hvj : v_K j = (∑ i : {x : V // x ∈ K}, B_KK i j) + ∑ i : {x : V // x ∈ F}, B_FK i j := by
      have h1 : v_K j = ∑ x : V, B x j.1 := by
        simp only [v_K, v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
      rw [h1, hsum_split]; rfl
    have hsum_BFK : ∑ i : {x : V // x ∈ F}, B_FK i j =
        (1 - d_F) * v_K j - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))) (fun i => B_KK i j) := by
      have hcol : (fun i => B_FK i j) =
          v_K j • (C *ᵥ (fun _ => (1 : ℝ))) - C *ᵥ (R *ᵥ (fun i => B_KK i j)) := by
        ext i
        have hij := congrFun (congrFun hBFK_eq i) j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one] at hij ⊢
        rw [hij]
        have h1 : ∑ x : {y : V // y ∈ F}, C i x * (1 * v_K j) = v_K j * ∑ x, C i x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have h2 : ∑ x : {y : V // y ∈ K}, (∑ z : {y : V // y ∈ F}, C i z * R z x) * B_KK x j =
            ∑ z : {y : V // y ∈ F}, C i z * ∑ x : {y : V // y ∈ K}, R z x * B_KK x j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [h1, h2]
      calc ∑ i : {x : V // x ∈ F}, B_FK i j
          = ∑ i : {x : V // x ∈ F}, (v_K j * (C *ᵥ (fun _ => (1 : ℝ))) i -
              (C *ᵥ (R *ᵥ (fun k => B_KK k j))) i) := by
              refine Finset.sum_congr rfl fun i _ => congrFun hcol i
        _ = v_K j * (∑ i, (C *ᵥ (fun _ => (1 : ℝ))) i) -
              dotProduct (fun _ => (1 : ℝ)) (C *ᵥ (R *ᵥ (fun k => B_KK k j))) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
              simp [dotProduct]
        _ = (1 - d_F) * v_K j - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))) (fun k => B_KK k j) := by
              rw [hdot_CR]; dsimp only [d_F]; ring
    have hBtb : (B_KKᵀ *ᵥ b) j = (∑ i : {x : V // x ∈ K}, B_KK i j) -
        dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))) (fun i => B_KK i j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, b, Pi.sub_apply, mul_sub,
        mul_one, Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  -- Block `(2,2)` of `borderedOp * borderedInv = 1`: `b ⬝ᵥ u_K = d_F * (1 + T) - 1`
  have hblk22 : dotProduct b u_K = d_F * (1 + T) - 1 := by
    have hT_split : T = (∑ i : {x : V // x ∈ K}, u_K i) + ∑ i : {x : V // x ∈ F}, u_F i :=
      hsum_split u
    have hsum_uF : ∑ i : {x : V // x ∈ F}, u_F i =
        (1 + T) * (1 - d_F) - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))) u_K := by
      calc ∑ i : {x : V // x ∈ F}, u_F i
          = ∑ i : {x : V // x ∈ F}, ((1 + T) * (C *ᵥ (fun _ => (1 : ℝ))) i - (C *ᵥ (R *ᵥ u_K)) i) :=
              Finset.sum_congr rfl fun i _ => congrFun huF_eq i
        _ = (1 + T) * (∑ i, (C *ᵥ (fun _ => (1 : ℝ))) i) -
              dotProduct (fun _ => (1 : ℝ)) (C *ᵥ (R *ᵥ u_K)) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [dotProduct]
        _ = (1 + T) * (1 - d_F) - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))) u_K := by
              rw [hdot_CR]; dsimp only [d_F]; ring
    have hbu : dotProduct b u_K = (∑ i : {x : V // x ∈ K}, u_K i) -
        dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ (fun _ => (1 : ℝ)))) u_K := by
      simp only [dotProduct, b, Pi.sub_apply, sub_mul, one_mul, Finset.sum_sub_distrib]
    linarith
  -- Assemble `borderedOp * borderedInv = 1` and deduce `borderedInv * borderedOp = 1`!
  have hOpInv : borderedOp * borderedInv = 1 := by
    dsimp only [borderedOp, borderedInv]
    rw [Matrix.fromBlocks_multiply]
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h11 := congrFun (congrFun hblk11 i) j
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Fintype.univ_punit, Finset.sum_singleton, neg_mul, Matrix.one_apply, Sum.inl.injEq]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.one_apply] at h11
        linarith
      | inr j =>
        have h12 := congrFun hblk12 i
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Fintype.univ_punit, Finset.sum_singleton, neg_mul, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec, dotProduct] at h12
        linarith
    | inr i =>
      cases j with
      | inl j =>
        have h21 := congrFun hblk21 j
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Fintype.univ_punit, Finset.sum_singleton, neg_mul, Matrix.one_apply, reduceCtorEq, ↓reduceIte]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at h21
        have hsum : ∑ k : {x : V // x ∈ K}, -(b k * B_KK k j) = -(∑ k, B_KK k j * b k) := by
          rw [Finset.sum_neg_distrib]; congr 1; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hsum]; linarith
      | inr j =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Fintype.univ_punit, Finset.sum_singleton, neg_mul, Matrix.one_apply, Subsingleton.elim i j, ↓reduceIte]
        have hsum : ∑ k : {x : V // x ∈ K}, -(b k * u_K k) = -dotProduct b u_K := by
          rw [Finset.sum_neg_distrib]; rfl
        rw [hsum]; linarith
  have hInvOp : borderedInv * borderedOp = 1 := mat_mul_eq_one_comm hOpInv
  -- Extract `B_KK *ᵥ a = d_F • u_K` and `v_K ⬝ᵥ a = d_F * (1 + T) - 1` from `hInvOp`!
  have hBKK_a : B_KK *ᵥ a = d_F • u_K := by
    ext i
    have h12 := congrFun (congrFun hInvOp (Sum.inl i)) (Sum.inr ())
    dsimp only [borderedInv, borderedOp] at h12
    rw [Matrix.fromBlocks_multiply] at h12
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton, mul_neg, Matrix.one_apply, reduceCtorEq, ↓reduceIte] at h12
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_neg_distrib] at h12
    linarith
  have hvK_a : dotProduct v_K a = d_F * (1 + T) - 1 := by
    have h22 := congrFun (congrFun hInvOp (Sum.inr ())) (Sum.inr ())
    dsimp only [borderedInv, borderedOp] at h22
    rw [Matrix.fromBlocks_multiply] at h22
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton, mul_neg, Matrix.one_apply_eq] at h22
    rw [Finset.sum_neg_distrib] at h22
    change -(dotProduct v_K a) + (1 + T) * d_F = 1 at h22
    linarith
  refine ⟨hOpInv, hInvOp, hBKK_a, hblk21, hvK_a, hblk22, ?_, ?_⟩
  · -- Non-singular branch `d_F ≠ 0`
    intro hdF_ne
    have hNF_unit : IsUnit (principalSub N F).det := by
      rw [hdet_NF, isUnit_iff_ne_zero]
      exact mul_ne_zero (isUnit_iff_ne_zero.1 hMFF_unit) hdF_ne
    obtain ⟨hSC_unit, hBKK_eq⟩ := inv_principal_compl_eq_schurCompElim_inv N F hN_unit hNF_unit
    have hleft_inv : (D_blk - d_F⁻¹ • Matrix.vecMulVec a b) * B_KK = 1 := by
      have hvec : (Matrix.vecMulVec a b) * B_KK = d_F • Matrix.vecMulVec a v_K := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : ∑ k : {x : V // x ∈ K}, a i * b k * B_KK k j = a i * (B_KKᵀ *ᵥ b) j := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1, hblk21, Pi.smul_apply, smul_eq_mul]; ring
      rw [Matrix.sub_mul, smul_mul_assoc, hvec, smul_smul, inv_mul_cancel₀ hdF_ne, one_smul]
      exact hblk11
    have hschur_eq : schurCompElim N F = D_blk - d_F⁻¹ • Matrix.vecMulVec a b := by
      have hBKK_eq' : B_KK = (schurCompElim N F)⁻¹ := hBKK_eq
      calc schurCompElim N F = (D_blk - d_F⁻¹ • Matrix.vecMulVec a b) * B_KK * schurCompElim N F := by
            rw [hleft_inv, Matrix.one_mul]
        _ = (D_blk - d_F⁻¹ • Matrix.vecMulVec a b) * ((schurCompElim N F)⁻¹ * schurCompElim N F) := by
            rw [hBKK_eq', Matrix.mul_assoc]
        _ = D_blk - d_F⁻¹ • Matrix.vecMulVec a b := by
            rw [Matrix.nonsing_inv_mul _ hSC_unit, Matrix.mul_one]
    exact ⟨hNF_unit, hschur_eq, hBKK_eq⟩
  · -- Singular branch `d_F = 0`: exact nullity `1` right and left nullspaces!
    intro hdF0
    have hBa0 : B_KK *ᵥ a = 0 := by rw [hBKK_a, hdF0, zero_smul]
    have hBb0 : B_KKᵀ *ᵥ b = 0 := by rw [hblk21, hdF0, zero_smul]
    have hva1 : dotProduct v_K a = -1 := by rw [hvK_a, hdF0]; ring
    have hbu1 : dotProduct b u_K = -1 := by rw [hblk22, hdF0]; ring
    refine ⟨hBa0, hBb0, hva1, hbu1, ?_, ?_⟩
    · -- Right nullspace is spanned by `a`
      intro h hh
      let z : ({x : V // x ∈ K} ⊕ Unit) → ℝ := Sum.elim h (fun _ => 0)
      have hz_img : borderedInv *ᵥ z = Sum.elim (fun _ => (0 : ℝ)) (fun _ => dotProduct v_K h) := by
        ext x; cases x with
        | inl i =>
          have hi := congrFun hh i
          simp only [borderedInv, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
          simpa [Matrix.mulVec, dotProduct] using hi
        | inr u0 =>
          simp only [borderedInv, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
            Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      have hz_back : borderedOp *ᵥ (borderedInv *ᵥ z) = z := by
        rw [Matrix.mulVec_mulVec, hOpInv, Matrix.one_mulVec]
      rw [hz_img] at hz_back
      ext i
      have hi := congrFun hz_back (Sum.inl i)
      simp only [borderedOp, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add,
        Fintype.univ_punit, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    · -- Left nullspace is spanned by `b`
      intro h hh
      have hOpInvT : borderedOpᵀ * borderedInvᵀ = 1 := by
        rw [← Matrix.transpose_mul, hInvOp, Matrix.transpose_one]
      let z : ({x : V // x ∈ K} ⊕ Unit) → ℝ := Sum.elim h (fun _ => 0)
      have hz_img : borderedInvᵀ *ᵥ z = Sum.elim (fun _ => (0 : ℝ)) (fun _ => dotProduct h u_K) := by
        ext x; cases x with
        | inl i =>
          have hi := congrFun hh i
          simp only [borderedInv, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
            Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hi
        | inr u0 =>
          simp only [borderedInv, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
            Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hz_back : borderedOpᵀ *ᵥ (borderedInvᵀ *ᵥ z) = z := by
        rw [Matrix.mulVec_mulVec, hOpInvT, Matrix.one_mulVec]
      rw [hz_img] at hz_back
      ext i
      have hi := congrFun hz_back (Sum.inl i)
      simp only [borderedOp, z, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, zero_add, Fintype.univ_punit, Finset.sum_singleton,
        Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith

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
  have hNB : N * B = 1 := Matrix.mul_nonsing_inv N hN.1
  have hBN : B * N = 1 := Matrix.nonsing_inv_mul N hN.1
  have hu_pos : ∀ i : V, 0 < u i := by
    intro i
    by_contra hle
    push Not at hle
    have hnn : ∀ j : V, 0 ≤ B i j := fun j => hN.2 i j
    have hsum0 : ∑ j : V, B i j = 0 :=
      le_antisymm (by simpa [u, Matrix.mulVec, dotProduct] using hle) (Finset.sum_nonneg fun j _ => hnn j)
    have hzero : ∀ j : V, B i j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 hsum0 j (Finset.mem_univ j)
    have h1 := congrFun (congrFun hBN i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [hzero] at h1
  have hv_pos : ∀ j : V, 0 < v j := by
    intro j
    by_contra hle
    push Not at hle
    have hnn : ∀ i : V, 0 ≤ B i j := fun i => hN.2 i j
    have hsum0 : ∑ i : V, B i j = 0 :=
      le_antisymm (by simpa [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hle)
        (Finset.sum_nonneg fun i _ => hnn i)
    have hzero : ∀ i : V, B i j = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn k).1 hsum0 i (Finset.mem_univ i)
    have h1 := congrFun (congrFun hNB j) j
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp [hzero] at h1
  have hT_pos : 0 < T := Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
  have hsum_v : ∑ j : V, v j = T := by
    dsimp only [v, T, u]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    exact Finset.sum_comm
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    rw [Finset.le_inf'_iff]
    intro p _
    exact div_nonneg (hN.2 p.1 p.2) (le_of_lt (mul_pos (hu_pos p.1) (hv_pos p.2)))
  have hc_le : ∀ i j : V, c * (u i * v j) ≤ B i j := by
    intro i j
    have hle : c ≤ B i j / (u i * v j) := Finset.inf'_le _ (Finset.mem_univ (i, j))
    exact (le_div_iff₀ (mul_pos (hu_pos i) (hv_pos j))).1 hle
  -- `T * c < 1` (equality forces rank-1 `B = c • (u ⊗ v)`, impossible on `|V| ≥ 2`!)
  have hTc_lt1 : T * c < 1 := by
    have hsum_le : c * (T * T) ≤ T := by
      have h1 : ∑ i : V, ∑ j : V, c * (u i * v j) ≤ ∑ i : V, ∑ j : V, B i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc_le i j
      have hL : ∑ i : V, ∑ j : V, c * (u i * v j) = c * (T * T) := by
        calc ∑ i : V, ∑ j : V, c * (u i * v j)
            = ∑ i : V, c * (u i * ∑ j : V, v j) :=
                Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ = c * ((∑ i : V, u i) * T) := by
                rw [hsum_v, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = c * (T * T) := rfl
      have hR : ∑ i : V, ∑ j : V, B i j = T := by
        dsimp only [T, u]; simp [Matrix.mulVec, dotProduct]
      linarith
    have hTc_le1 : T * c ≤ 1 := by nlinarith
    rcases lt_or_eq_of_le hTc_le1 with hlt | heq
    · exact hlt
    · exfalso
      have hdiff0 : ∑ i : V, ∑ j : V, (B i j - c * (u i * v j)) = 0 := by
        have hR : ∑ i : V, ∑ j : V, B i j = T := by
          dsimp only [T, u]; simp [Matrix.mulVec, dotProduct]
        have hL : ∑ i : V, ∑ j : V, c * (u i * v j) = c * (T * T) := by
          calc ∑ i : V, ∑ j : V, c * (u i * v j)
              = ∑ i : V, c * (u i * ∑ j : V, v j) :=
                  Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
            _ = c * ((∑ i : V, u i) * T) := by
                  rw [hsum_v, ← Finset.mul_sum, ← Finset.sum_mul]
            _ = c * (T * T) := rfl
        simp_rw [Finset.sum_sub_distrib, hR, hL]
        nlinarith
      have hB_eq : ∀ i j : V, B i j = c * (u i * v j) := by
        intro i j
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
          Finset.sum_nonneg fun l _ => sub_nonneg.2 (hc_le k l)).1 hdiff0 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
          sub_nonneg.2 (hc_le i l)).1 hi0 j (Finset.mem_univ j)
        linarith
      obtain ⟨i₁, i₂, hne⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card V)
      let w : V → ℝ := fun k => if k = i₁ then v i₂ else if k = i₂ then -v i₁ else 0
      have hBw : B *ᵥ w = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, hB_eq, w, Pi.zero_apply]
        have h1 : ∑ k : V, c * (u i * v k) * (if k = i₁ then v i₂ else if k = i₂ then -v i₁ else 0) =
            c * (u i * v i₁) * v i₂ + c * (u i * v i₂) * (-v i₁) := by
          rw [Finset.sum_eq_add i₁ i₂ hne]
          · simp [hne.symm]
          · rintro k _ ⟨hk1, hk2⟩; simp [hk1, hk2]
          · intro h; exact (h (Finset.mem_univ i₁)).elim
          · intro h; exact (h (Finset.mem_univ i₂)).elim
        rw [h1]; ring
      have hw0 : w = 0 := by
        have := congrArg (N *ᵥ ·) hBw
        rw [Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      have hi1 := congrFun hw0 i₁
      simp only [w, ↓reduceIte, Pi.zero_apply] at hi1
      linarith [hv_pos i₂]
  have hden_pos : 0 < 1 - T * c := sub_pos.2 hTc_lt1
  have htStar_nn : 0 ≤ tStar := div_nonneg hc_nn (le_of_lt hden_pos)
  -- Sherman–Morrison right inverse for every `t ≥ 0`
  have hSM : ∀ t : ℝ, 0 ≤ t →
      (N + t • allOnes) * (B - (t / (1 + t * T)) • Matrix.vecMulVec u v) = 1 := by
    intro t ht
    have h1t_pos : 0 < 1 + t * T := by positivity
    have hallB : allOnes * B = Matrix.vecMulVec (fun _ => (1 : ℝ)) v := by
      ext i j
      simp only [Matrix.mul_apply, allOnes_apply, one_mul, Matrix.vecMulVec_apply, v,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    have hNuv : N * Matrix.vecMulVec u v = Matrix.vecMulVec (fun _ => (1 : ℝ)) v := by
      have hNu : N *ᵥ u = fun _ => (1 : ℝ) := by
        dsimp only [u]; rw [Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul]
      have h1 : ∑ k : V, N i k * (u k * v j) = (N *ᵥ u) i * v j := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hNu]; simp
    have halluv : allOnes * Matrix.vecMulVec u v = T • Matrix.vecMulVec (fun _ => (1 : ℝ)) v := by
      ext i j
      simp only [Matrix.mul_apply, allOnes_apply, one_mul, Matrix.vecMulVec_apply,
        Matrix.smul_apply, smul_eq_mul, T]
      rw [← Finset.sum_mul]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      hNB, hallB, hNuv, halluv, smul_smul, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, one_mul]
    have hcoeff : t - t / (1 + t * T) - t * (t / (1 + t * T) * T) = 0 := by
      field_simp [h1t_pos.ne']; ring
    linear_combination hcoeff * v j
  -- Strict upper bound `tStar < 1` (since `tStar ≥ 1` forces `M⁻¹ ≥ 0` ⇒ `M = 1` ⇒ contradiction!)
  have htStar_lt1 : tStar < 1 := by
    by_contra hge
    push Not at hge
    have hc_ge : 1 / (1 + T) ≤ c := by
      dsimp only [tStar] at hge
      have h1 : 1 - T * c ≤ c := by
        have h2 := (le_div_iff₀ hden_pos).1 hge
        linarith
      rw [div_le_iff₀ (by positivity : 0 < 1 + T)]
      nlinarith
    let M := chLoadMat D q
    have hM_eq : N + (1 : ℝ) • allOnes = M := by
      dsimp only [N, M, chSignedMat]; rw [one_smul, sub_add_cancel]
    let Minv := B - (1 / (1 + 1 * T)) • Matrix.vecMulVec u v
    have hM_right : M * Minv = 1 := by rw [← hM_eq]; exact hSM 1 zero_le_one
    have hM_left : Minv * M = 1 := mat_mul_eq_one_comm hM_right
    have hMinv_nn : ∀ i j : V, 0 ≤ Minv i j := fun i j => by
      dsimp only [Minv]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, one_mul]
      have h1 := hc_le i j
      have huv_pos : 0 < u i * v j := mul_pos (hu_pos i) (hv_pos j)
      nlinarith
    have hMinv_diag : ∀ i j : V, i ≠ j → Minv i j = 0 := by
      intro i j hij
      have h0 := congrFun (congrFun hM_left i) j
      simp only [Matrix.mul_apply, Matrix.one_apply, hij, ↓reduceIte] at h0
      have hterm : Minv i j * M j j ≤ ∑ k : V, Minv i k * M k j :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hMinv_nn i k) (chLoadMat_nonneg D q k j)) (Finset.mem_univ j)
      have hMjj : M j j = 1 := chLoadMat_diag D q j
      rw [hMjj, mul_one] at hterm
      linarith [hMinv_nn i j]
    have hMinv_one : Minv = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have h1 := congrFun (congrFun hM_left i) i
        simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        rw [Finset.sum_eq_single i] at h1
        · have hMii : M i i = 1 := chLoadMat_diag D q i
          rw [hMii, mul_one] at h1; rw [Matrix.one_apply_eq]; exact h1
        · intro k _ hki; rw [hMinv_diag i k hki.symm, zero_mul]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · simp [hij, hMinv_diag i j hij]
    have hM_one : M = 1 := by rw [hMinv_one, Matrix.mul_one] at hM_right; exact hM_right
    have hN_one : N = 1 - allOnes := by dsimp only [N, chSignedMat]; rw [← hM_one]
    have hNu : N *ᵥ u = fun _ => (1 : ℝ) := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
    have hsum_eq : ∑ i : V, (N *ᵥ u) i = (Fintype.card V : ℝ) := by
      rw [hNu]; simp
    have hsum_N : ∑ i : V, (N *ᵥ u) i = T - (Fintype.card V : ℝ) * T := by
      have hrow : ∀ i : V, (N *ᵥ u) i = u i - T := fun i => by
        rw [hN_one, Matrix.sub_mulVec, Matrix.one_mulVec]
        simp [Matrix.mulVec, dotProduct, allOnes_apply, T]
      simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    have hnR : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    nlinarith
  -- Equivalence `IsRegularSplitting N (N + t • J) (t • J) ↔ t ≤ tStar` for `t ≥ 0`
  have hiff : ∀ t : ℝ, 0 ≤ t →
      (IsRegularSplitting N (N + t • allOnes) (t • allOnes) ↔ t ≤ tStar) := by
    intro t ht
    have h1t_pos : 0 < 1 + t * T := by positivity
    let Pt := N + t • allOnes
    let Ct := B - (t / (1 + t * T)) • Matrix.vecMulVec u v
    have hPtCt : Pt * Ct = 1 := hSM t ht
    have hPt_unit : IsUnit Pt.det := by
      have hdet := congrArg Matrix.det hPtCt
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_exists_inv.2 ⟨Ct.det, hdet⟩
    have hPt_inv : Pt⁻¹ = Ct := by
      calc Pt⁻¹ = Pt⁻¹ * (Pt * Ct) := by rw [hPtCt, Matrix.mul_one]
        _ = (Pt⁻¹ * Pt) * Ct := (Matrix.mul_assoc _ _ _).symm
        _ = Ct := by rw [Matrix.nonsing_inv_mul Pt hPt_unit, Matrix.one_mul]
    have hnn_iff : IsNonneg Ct ↔ t ≤ tStar := by
      constructor
      · intro hCt_nn
        have hfrac_le : t / (1 + t * T) ≤ c := by
          dsimp only [c]
          rw [Finset.le_inf'_iff]
          intro p _
          have hp := hCt_nn p.1 p.2
          simp only [Ct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] at hp
          exact (le_div_iff₀ (mul_pos (hu_pos p.1) (hv_pos p.2))).2 (by linarith)
        have h1 : t ≤ c * (1 + t * T) := (div_le_iff₀ h1t_pos).1 hfrac_le
        exact (le_div_iff₀ hden_pos).2 (by nlinarith)
      · intro htle i j
        have h1 : t * (1 - T * c) ≤ c := (le_div_iff₀ hden_pos).1 htle
        have hfrac_le : t / (1 + t * T) ≤ c := (div_le_iff₀ h1t_pos).2 (by nlinarith)
        have h2 := hc_le i j
        have huv_pos : 0 < u i * v j := mul_pos (hu_pos i) (hv_pos j)
        simp only [Ct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
        nlinarith
    constructor
    · intro hs
      exact hnn_iff.1 (hPt_inv ▸ hs.2.1.2)
    · intro htle
      refine ⟨by ext i j; simp, ⟨hPt_unit, hPt_inv ▸ hnn_iff.2 htle⟩,
        fun i j => by simp [allOnes_apply, ht]⟩
  refine ⟨hu_pos, hv_pos, hT_pos, hc_nn, hTc_lt1, htStar_nn, htStar_lt1, hiff, ?_⟩
  intro t ht htle
  have h1t_pos : 0 < 1 + t * T := by positivity
  let Pt := N + t • allOnes
  let Ct := B - (t / (1 + t * T)) • Matrix.vecMulVec u v
  have hPtCt : Pt * Ct = 1 := hSM t ht
  have hPt_unit : IsUnit Pt.det := by
    have hdet := congrArg Matrix.det hPtCt
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.2 ⟨Ct.det, hdet⟩
  have hPt_inv : Pt⁻¹ = Ct := by
    calc Pt⁻¹ = Pt⁻¹ * (Pt * Ct) := by rw [hPtCt, Matrix.mul_one]
      _ = (Pt⁻¹ * Pt) * Ct := (Matrix.mul_assoc _ _ _).symm
      _ = Ct := by rw [Matrix.nonsing_inv_mul Pt hPt_unit, Matrix.one_mul]
  have hs : IsRegularSplitting N Pt (t • allOnes) := (hiff t ht).2 htle
  have hratio := perronRoot_weak_regular_eq_ratio hs.toWeakFirst hN
  have hH_nn : IsNonneg (B * (t • allOnes)) := hratio.1
  have hH_eig : (B * (t • allOnes)) *ᵥ u = (t * T) • u := by
    ext i
    rw [mul_smul_comm, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hBa : ((B * allOnes) *ᵥ u) i = u i * T := by
      rw [← Matrix.mulVec_mulVec]
      have hallu : allOnes *ᵥ u = fun _ => T := by
        ext k; simp [Matrix.mulVec, dotProduct, allOnes_apply, T]
      rw [hallu]
      simp only [Matrix.mulVec, dotProduct, u, mul_one]
      rw [← Finset.sum_mul]
    rw [hBa]; ring
  have hρH : perronRoot (B * (t • allOnes)) = t * T :=
    (eigenvalue_eq_perronRoot_of_pos_eigenvector hH_nn hu_pos hH_eig).symm
  have hρ_eq : perronRoot (Pt⁻¹ * (t • allOnes)) = (t * T) / (1 + t * T) := by
    rw [hratio.2, hρH]
  have hρ_lt1 : perronRoot (Pt⁻¹ * (t • allOnes)) < 1 := by
    rw [hρ_eq, div_lt_one h1t_pos]; linarith
  exact ⟨hPt_inv, hρ_eq, hρ_lt1⟩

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
      · refine Finset.sum_congr rfl fun u _ => by ring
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

/-- Labelled directed cut norm
`‖A - H‖_□ = n⁻² * max_{S, T ⊆ V} |∑_{i ∈ S, j ∈ T} (A i j - H i j)|`. -/
noncomputable def dirCutNorm [Fintype V] (A H : Matrix V V ℝ) : ℝ :=
  if Fintype.card V = 0 then 0 else
  ((Finset.univ : Finset (Finset V × Finset V)).sup'
    ⟨(∅, ∅), Finset.mem_univ _⟩
    (fun ST => |∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - H i j)|)) / ((Fintype.card V : ℝ) ^ 2)

lemma dirCutNorm_nonneg [Fintype V] (A H : Matrix V V ℝ) : 0 ≤ dirCutNorm A H := by
  unfold dirCutNorm
  split_ifs
  · exact le_rfl
  · refine div_nonneg ?_ (sq_nonneg _)
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun ST : Finset V × Finset V => |∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - H i j)|)
        (Finset.mem_univ (∅, ∅)))

lemma abs_sum_sub_le_dirCutNorm [Fintype V] (hn : 1 ≤ Fintype.card V)
    (A H : Matrix V V ℝ) (S T : Finset V) :
    |∑ i ∈ S, ∑ j ∈ T, (A i j - H i j)| ≤ ((Fintype.card V : ℝ) ^ 2) * dirCutNorm A H := by
  unfold dirCutNorm
  have hne : Fintype.card V ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
    positivity
  rw [mul_div_cancel₀ _ hn2.ne']
  exact Finset.le_sup' (fun ST : Finset V × Finset V => |∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - H i j)|)
    (Finset.mem_univ (S, T))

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

end DATG.Targets.CH.ConnectivityAndStationary
