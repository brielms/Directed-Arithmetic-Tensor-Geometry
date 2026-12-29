/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.ProfileAutomaton
import DATG.Core.DirectedTreewidth
import DATG.Core.Bridges
import DATG.Targets.ES
import DATG.Targets.ES.ClosuresAndPaper2Complete
import DATG.Targets.ES.MarkedAsym
import DATG.Targets.NL.PartialFourTrees
import Mathlib.Tactic

/-!
# DATG.Targets.ES.BoundedTreewidth — Bounded-Treewidth Erdős–Székely (`ES-QK`) with Arbitrary Digons

Complete bounded-treewidth Erdős–Székely (`ES-QK`) closures for finite nonempty sink-free
loopless digraphs (**arbitrary digons and unbounded degrees allowed!**), built directly on
`DATG.Core.ProfileAutomaton` (Engine #41), `DATG.Core.DirectedTreewidth`, `DATG.Targets.NL.PartialFourTrees`,
`DATG.Targets.ES.MarkedAsym`, and `DATG.Targets.ES.ClosuresAndPaper2Complete`:

1. **Headline Breakthrough (`partialThreeTree_es_qk_full`, `tw ≤ 3`, arbitrary digons!):**
   For every finite nonempty sink-free digraph `D` with `IsPartialKTree (digraphUnderlying D) 3`,
   proves `∃ col, D.asym.IsAcyclicColoring 2 col`, `D.asym.HasFracAcyclicCover 2`,
   `γ_cov(D) ≥ 1 / 2`, `v_QK(D) ≤ 1 / 2`, `2 * q₂(D) ≤ |V|`, unweighted `∃ K, 2 * |K| ≤ |V|`,
   AND weighted half-weight quasi-kernel `∀ w ≥ 0, ∃ K, ∑_{v ∈ K} w v ≤ (1 / 2) * ∑_v w v`!
2. **Strengthened `tw ≤ 2` (`partialTwoTree_es_qk_two_thirds`, arbitrary digons!):**
   Upgrades coverage strictly to `γ_cov(D) ≥ 2 / 3` alongside `v_QK(D) ≤ 1 / 2`,
   `2 * q₂(D) ≤ |V|`, and weighted half-weight quasi-kernel!
3. **Unconditional `tw ≤ 4` (`partialFourTree_es_qk_four_sevenths`, arbitrary digons!):**
   Combines `NL.PartialFourTrees` (`HasFracAcyclicCover _ (7 / 3)`) with `ES` bridges to prove
   `γ_cov(D) ≥ 3 / 7`, `v_QK(D) ≤ 4 / 7`, `7 * q₂(D) ≤ 4 * |V|`, and weighted `(4 / 7)`-QK!
4. **Sharpness Witness `T₈` (`oriented_partialFourTree_T8_not_two_dicolorable`):**
   Explicit 8-vertex oriented `4`-tree `T₈` (`22` arcs, sink-free) proving
   `IsKTree (digraphUnderlying T₈) 4`, `IsPartialKTree (digraphUnderlying T₈) 4`, AND
   `∀ col : Fin 8 → Fin 2, ¬ T₈.IsAcyclicColoring 2 col`, showing `tw ≤ 3` is sharp for `vecChi ≤ 2`.
-/

namespace DATG.Targets.ES.BoundedTreewidth

open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Bridges
open DATG.Core.DirectedTreewidth
open DATG.Core.ProfileAutomaton

/-! ## Section 1: Underlying-Graph Monotonicity & Weighted QK Extraction Helpers -/

section Helpers

variable {V : Type*}

/-- Deleting digons yields a spanning subgraph of the underlying undirected graph. -/
lemma digraphUnderlying_asym_le (D : HoleRotation.Digraph V) :
    digraphUnderlying D.asym ≤ digraphUnderlying D := by
  intro u v huv
  rcases huv with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Extracting a weighted `2`-quasi-kernel `∑_{v ∈ K} w v ≤ c * ∑_v w v` from any
probability distribution `μ` over `D.qkFinset 2` with vertex membership load `≤ c`. -/
lemma weighted_qk_of_membership_dist [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) {c : ℝ} {μ : Finset V → ℝ}
    (hprob : HoleRotation.Digraph.IsProbDist (D.qkFinset 2) μ)
    (hload : ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ c)
    (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ c * ∑ v : V, w v := by
  have hexp : ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v ≤ c * ∑ v : V, w v := by
    have hswap : ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v =
        ∑ v : V, w v * ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) := by
      have h1 : ∀ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v =
          ∑ v : V, if v ∈ Q then w v * μ Q else 0 := by
        intro Q _
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun v => v ∈ Q) = Q := by ext v; simp
        rw [hf]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    calc w v * ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0)
        ≤ w v * c := mul_le_mul_of_nonneg_left (hload v) (hw v)
      _ = c * w v := mul_comm _ _
  have hexK : ∃ K ∈ D.qkFinset 2, ∑ v ∈ K, w v ≤ c * ∑ v : V, w v := by
    by_contra hnot
    push Not at hnot
    have hpos_ex : ∃ Q₀ ∈ D.qkFinset 2, 0 < μ Q₀ := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ Q ∈ D.qkFinset 2, μ Q ≤ 0 := Finset.sum_nonpos fun Q hQ => hall0 Q hQ
      linarith [hprob.2.2]
    obtain ⟨Q₀, hQ₀, hμ₀⟩ := hpos_ex
    have hstrict : c * ∑ v : V, w v < ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v := by
      calc c * ∑ v : V, w v
          = ∑ Q ∈ D.qkFinset 2, μ Q * (c * ∑ v : V, w v) := by
            rw [← Finset.sum_mul, hprob.2.2, one_mul]
        _ < ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v :=
            Finset.sum_lt_sum
              (fun Q hQ => mul_le_mul_of_nonneg_left (le_of_lt (hnot Q hQ)) (hprob.1 Q hQ))
              ⟨Q₀, hQ₀, mul_lt_mul_of_pos_left (hnot Q₀ hQ₀) hμ₀⟩
    linarith
  obtain ⟨K, hKmem, hKw⟩ := hexK
  exact ⟨K, HoleRotation.Digraph.mem_qkFinset.mp hKmem, hKw⟩

end Helpers

/-! ## Section 2: Bounded-Treewidth `ES-QK` Closures (`tw ≤ 3`, `tw ≤ 2`, `tw ≤ 4`, Digons Allowed!) -/

section BoundedTreewidthESQK

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Headline Breakthrough — Full `ES-QK` on All Sink-Free Digraphs of Treewidth `≤ 3` (Digons Allowed!):**
For EVERY finite nonempty sink-free loopless digraph `D` whose underlying simple graph is a
partial `3`-tree (`IsPartialKTree (digraphUnderlying D) 3`, arbitrary digons & unbounded degrees):
1. `∃ col : V → Fin 2, D.asym.IsAcyclicColoring 2 col`,
2. `D.asym.HasFracAcyclicCover 2`,
3. `(hrToCov D).HasCovGe (1 / 2 : ℝ)`,
4. `(1 / 2 : ℝ) ≤ (hrToCov D).gammaCov`,
5. `(1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2`,
6. `DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ)`,
7. `2 * (hrToCov D).q2 ≤ Fintype.card V`,
8. `∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V`,
9. `∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v`. -/
theorem partialThreeTree_es_qk_full (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (h3 : IsPartialKTree (digraphUnderlying D) 3) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    (∃ col : V → Fin 2, D.asym.IsAcyclicColoring 2 col) ∧
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  have h3asym : IsPartialKTree (digraphUnderlying D.asym) 3 :=
    isPartialKTree_mono (digraphUnderlying_asym_le D) h3
  have h2col : ∃ col : V → Fin 2, D.asym.IsAcyclicColoring 2 col :=
    partialThreeTree_isAcyclicColoring_two D.asym_isOriented h3asym
  exact ⟨h2col, MarkedAsym.es_qk_full_of_asym_two_dicoloring D hsf h2col⟩

/-- **Strengthened `tw ≤ 2` `ES-QK` Closure (`γ_cov ≥ 2 / 3`, Arbitrary Digons!):**
For EVERY finite nonempty sink-free digraph `D` of treewidth `≤ 2` (`IsPartialKTree (digraphUnderlying D) 2`,
arbitrary digons & unbounded degrees), strengthens coverage strictly to `γ_cov(D) ≥ 2 / 3`
alongside `v_QK(D) ≤ 1 / 2`, `2 * q₂(D) ≤ |V|`, and weighted half-weight quasi-kernel! -/
theorem partialTwoTree_es_qk_two_thirds (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (h2 : IsPartialKTree (digraphUnderlying D) 2) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover (3 / 2 : ℝ) ∧
    (hrToCov D).HasCovGe (2 / 3 : ℝ) ∧
    (2 / 3 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (2 / 3 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
  have h2asym : IsPartialKTree (digraphUnderlying D.asym) 2 :=
    isPartialKTree_mono (digraphUnderlying_asym_le D) h2
  have hcov : D.asym.HasFracAcyclicCover (3 / 2 : ℝ) :=
    partialTwoTree_hasFracAcyclicCover_three_halves D.asym_isOriented h2asym
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ :=
    ClosuresAndPaper2Complete.partialTwoTree_es_qk_two_thirds D hsf h2asym
  obtain ⟨μ, hprob, hload⟩ := D.nl_to_es_qk_membership_bridge hsf hcov
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (3 / 2 : ℝ)) = 1 / 2 := by norm_num
  have hload_half : ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := fun v => by
    rw [← hmax]; convert hload v
  have hweighted : ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v :=
    weighted_qk_of_membership_dist D hprob hload_half
  obtain ⟨K, hK, hK1⟩ := hweighted (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hKcard : 2 * K.card ≤ Fintype.card V := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hK1
    have hr : (2 : ℝ) * (K.card : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hcov, hHasCov, hGamCov, hGamDPCG, hVQK, hQ2, ⟨K, hK, hKcard⟩, hweighted⟩

/-- **Unconditional `tw ≤ 4` `ES-QK` Closure (`γ_cov ≥ 3 / 7`, `v_QK ≤ 4 / 7`, Arbitrary Digons!):**
For EVERY finite nonempty sink-free digraph `D` of treewidth `≤ 4` (`IsPartialKTree (digraphUnderlying D) 4`,
arbitrary digons & unbounded degrees), combines `NL.PartialFourTrees` (`HasFracAcyclicCover _ (7 / 3)`)
with `ES` bridges to prove `γ_cov(D) ≥ 3 / 7`, `v_QK(D) ≤ 4 / 7`, `7 * q₂(D) ≤ 4 * |V|`,
unweighted `∃ K, 7 * |K| ≤ 4 * |V|`, and weighted `(4 / 7)`-QK! -/
theorem partialFourTree_es_qk_four_sevenths (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (h4 : IsPartialKTree (digraphUnderlying D) 4) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover (7 / 3 : ℝ) ∧
    (hrToCov D).HasCovGe (3 / 7 : ℝ) ∧
    (3 / 7 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (3 / 7 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (4 / 7 : ℝ) ∧
    7 * (hrToCov D).q2 ≤ 4 * Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 7 * K.card ≤ 4 * Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (4 / 7 : ℝ) * ∑ v : V, w v) := by
  have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
  have h4asym : IsPartialKTree (digraphUnderlying D.asym) 4 :=
    isPartialKTree_mono (digraphUnderlying_asym_le D) h4
  have hcov : D.asym.HasFracAcyclicCover (7 / 3 : ℝ) :=
    (DATG.Targets.NL.PartialFourTrees.partialFourTree_vecChiF_le_seven_thirds
      D.asym_isOriented h4asym).2
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ :=
    ClosuresAndPaper2Complete.partialFourTree_es_qk_four_sevenths D hsf h4asym
  obtain ⟨μ, hprob, hload⟩ := D.nl_to_es_qk_membership_bridge hsf hcov
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (7 / 3 : ℝ)) = 4 / 7 := by norm_num
  have hload_47 : ∀ v : V, ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 4 / 7 := fun v => by
    rw [← hmax]; convert hload v
  have hweighted : ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (4 / 7 : ℝ) * ∑ v : V, w v :=
    weighted_qk_of_membership_dist D hprob hload_47
  obtain ⟨K, hK, hK1⟩ := hweighted (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hKcard : 7 * K.card ≤ 4 * Fintype.card V := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hK1
    have hr : (7 : ℝ) * (K.card : ℝ) ≤ (4 : ℝ) * (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hcov, hHasCov, hGamCov, hGamDPCG, hVQK, hQ2, ⟨K, hK, hKcard⟩, hweighted⟩

end BoundedTreewidthESQK

/-! ## Section 3: Sharpness Witness `T₈` (`tw = 4` Oriented `4`-Tree with `vecChi > 2`) -/

section SharpnessWitnessT8

/-- Boolean adjacency of the vertex-minimal 8-vertex oriented `4`-tree `T₈` (`22` arcs):
- Base `I(5, 2)` on `{0, 1, 2, 3, 4}`: `u → u + 1, u + 2 (mod 5)`;
- Cap `5` on `{0, 1, 2, 3}`: `5 → {0, 2}`, `{1, 3} → 5`;
- Cap `6` on `{0, 1, 2, 4}`: `6 → {1, 4}`, `{0, 2} → 6`;
- Cap `7` on `{0, 1, 3, 4}`: `7 → {0, 3}`, `{1, 4} → 7`. -/
def t8AdjBool (u v : Fin 8) : Bool :=
  match u.val, v.val with
  | 0, 1 | 0, 2 | 1, 2 | 1, 3 | 2, 3 | 2, 4 | 3, 4 | 3, 0 | 4, 0 | 4, 1 => true
  | 5, 0 | 5, 2 | 1, 5 | 3, 5 => true
  | 6, 1 | 6, 4 | 0, 6 | 2, 6 => true
  | 7, 0 | 7, 3 | 1, 7 | 4, 7 => true
  | _, _ => false

/-- The explicit 8-vertex oriented `4`-tree `T₈ : HoleRotation.Digraph (Fin 8)`. -/
def T8 : HoleRotation.Digraph (Fin 8) where
  adj u v := t8AdjBool u v = true
  loopless v := by fin_cases v <;> decide

instance : DecidableRel T8.adj := fun u v => by
  change Decidable (t8AdjBool u v = true); infer_instance

/-- The 11 blocking directed triangles of `T₈` certifying `vecChi(T₈) ≥ 3`. -/
private def t8BlockingTris : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0, 1, 3), (1, 2, 4), (2, 3, 0), (3, 4, 1), (4, 0, 2),
   (5, 0, 1), (5, 2, 3), (6, 1, 2), (6, 4, 0), (7, 0, 1), (7, 3, 4)]

private lemma t8BlockingTris_valid :
    t8BlockingTris.all (fun t => t8AdjBool t.1 t.2.1 && t8AdjBool t.2.1 t.2.2 && t8AdjBool t.2.2 t.1) = true := by
  decide +kernel

private def maskBit (m : ℕ) (v : Fin 8) : ℕ :=
  (m >>> v.val) % 2

private lemma t8_all_masks_hit_mono_tri :
    (List.range 256).all (fun m =>
      t8BlockingTris.any (fun t =>
        Nat.beq (maskBit m t.1) (maskBit m t.2.1) &&
        Nat.beq (maskBit m t.2.1) (maskBit m t.2.2))) = true := by
  decide +kernel

private def t8Encode (col : Fin 8 → Fin 2) : ℕ :=
  (col 0).val + 2 * (col 1).val + 4 * (col 2).val + 8 * (col 3).val +
  16 * (col 4).val + 32 * (col 5).val + 64 * (col 6).val + 128 * (col 7).val

private lemma t8_maskBit_encode (col : Fin 8 → Fin 2) (v : Fin 8) :
    maskBit (t8Encode col) v = (col v).val := by
  have h0 := (col 0).isLt; have h1 := (col 1).isLt
  have h2 := (col 2).isLt; have h3 := (col 3).isLt
  have h4 := (col 4).isLt; have h5 := (col 5).isLt
  have h6 := (col 6).isLt; have h7 := (col 7).isLt
  fin_cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, maskBit, t8Encode,
      Nat.shiftRight_eq_div_pow] <;>
    norm_num <;>
    omega

private lemma t8_encode_lt (col : Fin 8 → Fin 2) :
    t8Encode col < 256 := by
  have h0 := (col 0).isLt; have h1 := (col 1).isLt
  have h2 := (col 2).isLt; have h3 := (col 3).isLt
  have h4 := (col 4).isLt; have h5 := (col 5).isLt
  have h6 := (col 6).isLt; have h7 := (col 7).isLt
  dsimp only [t8Encode]
  omega

private def t8UndirBool (u v : Fin 8) : Bool :=
  t8AdjBool u v || t8AdjBool v u

private lemma t8Undir_iff (u v : Fin 8) :
    (digraphUnderlying T8).Adj u v ↔ t8UndirBool u v = true := by
  change (T8.adj u v ∨ T8.adj v u) ↔ t8UndirBool u v = true
  simp [T8, t8UndirBool, Bool.or_eq_true]

private lemma t8_k4_bool_check :
    (List.finRange 8).all (fun i =>
      (List.finRange 8).all (fun j1 =>
        (List.finRange 8).all (fun j2 =>
          if j1.val < i.val && j2.val < i.val && !Nat.beq j1.val j2.val &&
             t8UndirBool j1 i && t8UndirBool j2 i
          then t8UndirBool j1 j2 else true)) &&
      Nat.beq ((List.finRange 8).countP (fun j => j.val < i.val && t8UndirBool j i))
        (min i.val 4)) = true := by
  decide +kernel

/-- **Sharpness Witness `T₈` (`tw = 4` Oriented `4`-Tree Is NOT `2`-Dicolorable):**
`T₈` is a sink-free, `22`-arc oriented `4`-tree (`IsKTree _ 4` and `IsPartialKTree _ 4`) that
has NO acyclic `2`-coloring (`∀ col : Fin 8 → Fin 2, ¬ T₈.IsAcyclicColoring 2 col`), proving
that treewidth `≤ 3` is sharp for `vecChi ≤ 2`. -/
theorem oriented_partialFourTree_T8_not_two_dicolorable :
    T8.IsOriented ∧
    T8.IsSinkFree ∧
    (Finset.univ.filter (fun p : Fin 8 × Fin 8 => T8.adj p.1 p.2)).card = 22 ∧
    IsKTree (digraphUnderlying T8) 4 ∧
    IsPartialKTree (digraphUnderlying T8) 4 ∧
    ∀ col : Fin 8 → Fin 2, ¬ T8.IsAcyclicColoring 2 col := by
  have hOr : T8.IsOriented := by
    intro u v
    revert u v
    decide +kernel
  have hSF : T8.IsSinkFree := by
    intro v
    revert v
    decide +kernel
  have hArcs : (Finset.univ.filter (fun p : Fin 8 × Fin 8 => T8.adj p.1 p.2)).card = 22 := by
    have hcount : ((List.finRange 8).flatMap (fun u =>
        (List.finRange 8).map (fun v => (u, v)))).countP (fun p => t8AdjBool p.1 p.2) = 22 := by
      decide +kernel
    have hcard_eq : (Finset.univ.filter (fun p : Fin 8 × Fin 8 => T8.adj p.1 p.2)).card =
        ((List.finRange 8).flatMap (fun u =>
          (List.finRange 8).map (fun v => (u, v)))).countP (fun p => t8AdjBool p.1 p.2) := by
      rw [List.countP_eq_length_filter]
      have hnodup : ((List.finRange 8).flatMap (fun u =>
          (List.finRange 8).map (fun v => (u, v)))).Nodup := by
        refine List.nodup_flatMap.mpr ⟨fun u _ =>
          (List.nodup_finRange 8).map (fun _ _ h => Prod.mk.inj h |>.2), ?_⟩
        refine List.Pairwise.imp (fun hne p hp1 hp2 => ?_) (List.nodup_finRange 8)
        rcases List.mem_map.mp hp1 with ⟨v1, _, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨v2, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
      rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
      apply congrArg Finset.card
      ext ⟨u, v⟩
      rw [Finset.mem_filter, List.mem_toFinset, List.mem_filter]
      simp [T8]
    rw [hcard_eq, hcount]
  have hK4 : IsKTree (digraphUnderlying T8) 4 := by
    let ord : Fin (Fintype.card (Fin 8)) ≃ Fin 8 := (Fin.castOrderIso (Fintype.card_fin 8)).toEquiv
    refine ⟨ord, ?_⟩
    intro i
    have hi_all := List.all_eq_true.mp t8_k4_bool_check (ord i) (List.mem_finRange _)
    simp only [Bool.and_eq_true, Nat.beq_eq] at hi_all
    refine ⟨fun j₁ j₂ h1 h2 hne ha1 ha2 => ?_, ?_⟩
    · have hclq := List.all_eq_true.mp (List.all_eq_true.mp hi_all.1 (ord j₁) (List.mem_finRange _))
        (ord j₂) (List.mem_finRange _)
      have h1' : (ord j₁).val < (ord i).val := h1
      have h2' : (ord j₂).val < (ord i).val := h2
      have hne' : (ord j₁).val ≠ (ord j₂).val := fun h => hne (ord.injective (Fin.ext h))
      have ha1' : t8UndirBool (ord j₁) (ord i) = true := (t8Undir_iff _ _).mp ha1
      have ha2' : t8UndirBool (ord j₂) (ord i) = true := (t8Undir_iff _ _).mp ha2
      have hne_beq : Nat.beq (ord j₁).val (ord j₂).val = false := by
        cases h : Nat.beq (ord j₁).val (ord j₂).val
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hne'
      simp only [h1', h2', decide_true, hne_beq, Bool.not_false, ha1', ha2', and_self, ite_true] at hclq
      exact (t8Undir_iff _ _).mpr hclq
    · have hcard1 : (Finset.univ.filter (fun j : Fin (Fintype.card (Fin 8)) =>
          j < i ∧ (digraphUnderlying T8).Adj (ord j) (ord i))).card =
          (Finset.univ.filter (fun j : Fin 8 =>
            j < ord i ∧ (digraphUnderlying T8).Adj j (ord i))).card := by
        refine Finset.card_bij (fun j _ => ord j)
          (fun j hj => by
            rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩)
          (fun a _ b _ h => ord.injective h)
          (fun j hj => by
            rcases Finset.mem_filter.mp hj with ⟨_, hlt, hadj⟩
            exact ⟨ord.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa using hadj⟩,
              ord.apply_symm_apply j⟩)
      have hcard2 : (Finset.univ.filter (fun j : Fin 8 =>
            j < ord i ∧ (digraphUnderlying T8).Adj j (ord i))).card =
          (List.finRange 8).countP (fun j => j.val < (ord i).val && t8UndirBool j (ord i)) := by
        rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]
        apply congrArg Finset.card
        ext j
        simp [t8Undir_iff]
      rw [hcard1, hcard2, hi_all.2]
      rfl
  have hNo2 : ∀ col : Fin 8 → Fin 2, ¬ T8.IsAcyclicColoring 2 col := by
    intro col hcol
    let m : ℕ := t8Encode col
    have hm_mem : m ∈ List.range 256 := List.mem_range.mpr (t8_encode_lt col)
    have hhit := List.all_eq_true.mp t8_all_masks_hit_mono_tri m hm_mem
    obtain ⟨t, ht_mem, ht_mono⟩ := List.any_eq_true.mp hhit
    have ht_adj := List.all_eq_true.mp t8BlockingTris_valid t ht_mem
    simp only [Bool.and_eq_true, Nat.beq_eq] at ht_mono ht_adj
    simp only [m, t8_maskBit_encode] at ht_mono
    have hcab : col t.1 = col t.2.1 := Fin.ext ht_mono.1
    have hcbc : col t.2.1 = col t.2.2 := Fin.ext ht_mono.2
    let c0 : Fin 2 := col t.1
    let S : Finset (Fin 8) := Finset.univ.filter (fun v => col v = c0)
    have h1 : t.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h2 : t.2.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcab.symm⟩
    have h3 : t.2.2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcab.trans hcbc).symm⟩
    have hcyc : Relation.TransGen (T8.stepIn S) t.1 t.1 :=
      ((Relation.TransGen.single ⟨h1, h2, ht_adj.1.1⟩).tail ⟨h2, h3, ht_adj.1.2⟩).tail
        ⟨h3, h1, ht_adj.2⟩
    exact hcol c0 t.1 hcyc
  exact ⟨hOr, hSF, hArcs, hK4, isPartialKTree_of_isKTree hK4, hNo2⟩

end SharpnessWitnessT8

end DATG.Targets.ES.BoundedTreewidth
