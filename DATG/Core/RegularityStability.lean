/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Core.FlagSOS
import DATG.Core.MeasuredStability
import DATG.Core.SpectralGap
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Data.Matrix.Basic

/-!
# DATG.Core.RegularityStability — Multi-Channel Directed Regularity, All-`q` Cycle Removal, & Quantitative Stability-to-Exactness

Sovereign, maximum-generality core engine for multi-channel bounded-kernel Szemerédi regularity,
all-`q` directed cycle counting and removal, classical extremal stability benchmarks, and the
quantitative regularity–stability–exactness pipeline bridged directly to `DATG.Core.FlagSOS` and
`DATG.Core.MeasuredStability`:

1. **Multi-Channel Bounded-Kernel Energy Increment & Directed Szemerédi Regularity Lemma:**
   - Bounded `[0, 1]`-valued kernels `K : V → V → ℝ`, pair densities `kernelDensity K A B`
     (specializing to `dirDensity G A B` and two-channel `(G, G.op)` directed regularity
     `dirBiChannel G`), multi-channel `ε`-regularity `IsMultiRegular Ks ε A B`, and exact
     `L²`-projection partition energy `kernelEnergy` / `multiEnergy`.
   - Exact orthogonal refinement identity (`pairEnergy_refine_eq`), unconditional refinement
     monotonicity (`multiEnergy_le_of_refines`), irregular-pair energy increment
     (`energy_increment_of_irregular`), and equitabilisation energy loss bound
     (`multiEnergy_equitabilise_sub_le`).
   - **Full Multi-Channel Bounded-Kernel Szemerédi Regularity Lemma**
     (`multiKernel_regularity_lemma`) and **Directed Szemerédi Regularity Lemma**
     (`directed_regularity_lemma`) producing exact equipartitions of bounded size controlling both
     pair count and vertex-weighted mass of irregular ordered pairs across all `c` channels.
   - **Directed Reduced Digraph (`reducedDigraph`, `orientedReducedDigraph`), Cleaning Lemma
     (`cleanedDigraph_deleted_arcs_le`), & Cluster Out-Degree Preservation
     (`reducedDigraph_good_clusters_outDeg`).**

2. **All-`q` Directed Cycle Counting Lemma & Directed `q`-Cycle Removal Lemma:**
   - One-step typicality (`regular_typical_degree`, `dirRegular_typical_outDeg`,
     `dirRegular_typical_inDeg`).
   - **All-`q` Directed Cycle Counting Lemma** (`directed_cycle_counting_lemma` and injective
     simple-cycle version `directed_simple_cycle_counting_lemma`) for every `q ≥ 3`.
   - **Reduced-Digraph Transfer Lemmas** (`reducedDigraph_no_cycle_of_len`,
     `reducedDigraph_qfree_of_ge_four`, `orientedReducedDigraph_qfree`,
     `reducedDigraph_qfree_of_few_cycles`).
   - **All-`q` Directed `q`-Cycle Removal Lemma** (`directed_cycle_removal_lemma` and
     `directed_qfree_removal_lemma`) with explicit `DATG.Core.FlagSOS` induced-density bridge.

3. **Classical Extremal Stability Benchmarks:**
   - **Andrásfai–Erdős–Sós Theorem** (`andrasfai_erdos_sos`): every triangle-free simple graph on
     `n` vertices with minimum degree `> 2n / 5` is bipartite.
   - **Sharp Quantitative Triangle-Free Stability & Erdős–Simonovits Stability**
     (`triangle_free_exact_stability`, `triangle_free_stability`, `near_triangle_free_stability`).
   - **Oriented / Digon-Free Density Stability & Tournament Regularity Stability**
     (`digon_free_stability`, `tournament_regularity_stability`).

4. **Quantitative Regularity–Stability–Exactness Pipeline Bridged to `DATG.Core.MeasuredStability`:**
   - General weighted edit-distance stability-to-exactness theorem
     (`regularity_edit_stability_to_exact_interval_core`) and strict-excess contradiction
     (`regularity_edit_stability_contradicts_excess`).
   - Uniform regularity-block density snap-to-exactness
     (`uniform_block_density_to_exact_interval_core` and
     `uniform_block_density_contradicts_excess`) invoking
     `MeasuredStability.twoWeight_interval_cleanup_of_edit_distance` directly.

5. **Labelled Directed Cut-Norm & All-`q` `FlagSOS` Removal Bridges:**
   - `directed_cycle_removal_of_flagSOS` and `directed_qfree_removal_of_flagSOS`: all-`q`
     `FlagSOS` induced-density directed cycle and `QFree(q)` removal lemmas.
   - `dirCutNorm` (`‖A - H‖_□`) for arbitrary finite real matrices `Matrix V V ℝ`, with
     nonnegativity, symmetry, triangle inequality, subadditivity, and scaling invariance.
-/

open Finset
open scoped BigOperators Classical

namespace DATG.Core.RegularityStability

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.FlagSOS
open DATG.Core.MeasuredStability

/-! ## Section 1: Multi-Channel Bounded-Kernel Energy Increment & Directed Szemerédi Regularity -/

section MultiChannelRegularity

variable {V : Type*}

/-- A bounded `[0, 1]`-valued directed kernel on vertex type `V`. -/
def IsBoundedKernel (K : V → V → ℝ) : Prop :=
  ∀ u v : V, 0 ≤ K u v ∧ K u v ≤ 1

/-- A finite `c`-tuple of bounded `[0, 1]`-valued directed kernels on `V`. -/
def IsBoundedKernels {c : ℕ} (Ks : Fin c → V → V → ℝ) : Prop :=
  ∀ i : Fin c, IsBoundedKernel (Ks i)

/-- Indicator kernel of a directed graph `G : Coverage.Digraph V`. -/
noncomputable def dirKernel (G : Digraph V) (u v : V) : ℝ :=
  if G.adj u v then 1 else 0

/-- Two-channel directed kernel tuple `(fwd, bwd)` encoding both `G` and `G.op` simultaneously. -/
noncomputable def dirBiChannel (G : Digraph V) : Fin 2 → V → V → ℝ
  | ⟨0, _⟩ => dirKernel G
  | ⟨1, _⟩ => dirKernel G.op

lemma dirKernel_isBounded (G : Digraph V) : IsBoundedKernel (dirKernel G) := by
  intro u v
  unfold dirKernel
  split_ifs <;> constructor <;> norm_num

lemma dirBiChannel_isBounded (G : Digraph V) : IsBoundedKernels (dirBiChannel G) := by
  intro i
  fin_cases i
  · exact dirKernel_isBounded G
  · exact dirKernel_isBounded G.op

/-- Total kernel weight `∑_{a ∈ A, b ∈ B} K a b`. -/
noncomputable def kernelSum (K : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, K a b

/-- Pair kernel density `d_K(A, B) = (∑_{a ∈ A, b ∈ B} K a b) / (|A| * |B|)`. -/
noncomputable def kernelDensity (K : V → V → ℝ) (A B : Finset V) : ℝ :=
  kernelSum K A B / ((A.card : ℝ) * (B.card : ℝ))

/-- Directed arc density `d_G(A, B)` from `A` to `B`. -/
noncomputable def dirDensity (G : Digraph V) (A B : Finset V) : ℝ :=
  kernelDensity (dirKernel G) A B

lemma kernelSum_nonneg {K : V → V → ℝ} (hK : IsBoundedKernel K) (A B : Finset V) :
    0 ≤ kernelSum K A B :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => (hK a b).1

lemma kernelSum_le_card_mul {K : V → V → ℝ} (hK : IsBoundedKernel K) (A B : Finset V) :
    kernelSum K A B ≤ (A.card : ℝ) * (B.card : ℝ) := by
  unfold kernelSum
  calc
    ∑ a ∈ A, ∑ b ∈ B, K a b
      ≤ ∑ _a ∈ A, ∑ _b ∈ B, (1 : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => (hK a b).2
    _ = (A.card : ℝ) * (B.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]

lemma kernelDensity_nonneg {K : V → V → ℝ} (hK : IsBoundedKernel K) (A B : Finset V) :
    0 ≤ kernelDensity K A B :=
  div_nonneg (kernelSum_nonneg hK A B) (by positivity)

lemma kernelDensity_le_one {K : V → V → ℝ} (hK : IsBoundedKernel K) (A B : Finset V) :
    kernelDensity K A B ≤ 1 := by
  unfold kernelDensity
  by_cases h : (A.card : ℝ) * (B.card : ℝ) = 0
  · simp [h]
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm h)
    exact (div_le_one hpos).2 (kernelSum_le_card_mul hK A B)

lemma mul_kernelDensity_eq_kernelSum (K : V → V → ℝ) (A B : Finset V) :
    ((A.card : ℝ) * (B.card : ℝ)) * kernelDensity K A B = kernelSum K A B := by
  unfold kernelDensity
  by_cases hA : A = ∅
  · subst hA; simp [kernelSum]
  · by_cases hB : B = ∅
    · subst hB; simp [kernelSum]
    · have hApos : (0 : ℝ) < (A.card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA)
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hB)
      have hmul : (A.card : ℝ) * (B.card : ℝ) ≠ 0 := (mul_pos hApos hBpos).ne'
      field_simp [hmul]

lemma kernelSum_op (G : Digraph V) (A B : Finset V) :
    kernelSum (dirKernel G.op) A B = kernelSum (dirKernel G) B A := by
  unfold kernelSum dirKernel
  rw [Finset.sum_comm]
  rfl

lemma kernelDensity_op (G : Digraph V) (A B : Finset V) :
    dirDensity G.op A B = dirDensity G B A := by
  unfold dirDensity kernelDensity
  rw [kernelSum_op, mul_comm]

lemma dirKernelSum_eq_card_arcs (G : Digraph V) (A B : Finset V) :
    kernelSum (dirKernel G) A B =
      (((A ×ˢ B).filter fun p => G.adj p.1 p.2).card : ℝ) := by
  unfold kernelSum dirKernel
  rw [← Finset.sum_product']
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma dirKernelSum_eq_sum_outDeg (G : Digraph V) (A B : Finset V) :
    kernelSum (dirKernel G) A B =
      ∑ a ∈ A, ((B.filter fun b => G.adj a b).card : ℝ) := by
  unfold kernelSum dirKernel
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

/-- Single-channel `ε`-regularity of an ordered pair `(A, B)` for kernel `K`. -/
def IsKernelRegular (K : V → V → ℝ) (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B,
    ε * (A.card : ℝ) ≤ (A'.card : ℝ) →
    ε * (B.card : ℝ) ≤ (B'.card : ℝ) →
    |kernelDensity K A' B' - kernelDensity K A B| ≤ ε

/-- Multi-channel `ε`-regularity of `(A, B)` across all `c` channels simultaneously. -/
def IsMultiRegular {c : ℕ} (Ks : Fin c → V → V → ℝ) (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ i : Fin c, IsKernelRegular (Ks i) ε A B

lemma isKernelRegular_op_iff (G : Digraph V) (ε : ℝ) (A B : Finset V) :
    IsKernelRegular (dirKernel G.op) ε A B ↔ IsKernelRegular (dirKernel G) ε B A := by
  constructor
  · intro h B' hB' A' hA' hBsz hAsz
    have h1 := h A' hA' B' hB' hAsz hBsz
    change |dirDensity G.op A' B' - dirDensity G.op A B| ≤ ε at h1
    rwa [kernelDensity_op, kernelDensity_op] at h1
  · intro h A' hA' B' hB' hAsz hBsz
    have h1 := h B' hB' A' hA' hBsz hAsz
    change |dirDensity G B' A' - dirDensity G B A| ≤ ε at h1
    change |dirDensity G.op A' B' - dirDensity G.op A B| ≤ ε
    rwa [kernelDensity_op, kernelDensity_op]

/-- Two-channel directed regularity on `(A, B)` is equivalent to simultaneous forward and backward
`ε`-regularity on `(A, B)` and `(B, A)`. -/
theorem isMultiRegular_dirBiChannel_iff (G : Digraph V) (ε : ℝ) (A B : Finset V) :
    IsMultiRegular (dirBiChannel G) ε A B ↔
      IsKernelRegular (dirKernel G) ε A B ∧ IsKernelRegular (dirKernel G) ε B A := by
  constructor
  · intro h
    exact ⟨h 0, (isKernelRegular_op_iff G ε A B).1 (h 1)⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · exact h1
    · exact (isKernelRegular_op_iff G ε A B).2 h2

lemma isKernelRegular_of_ge_one {K : V → V → ℝ} (hK : IsBoundedKernel K) {ε : ℝ}
    (hε : 1 ≤ ε) (A B : Finset V) : IsKernelRegular K ε A B := by
  intro A' _ B' _ _ _
  have h1 := kernelDensity_nonneg hK A' B'
  have h2 := kernelDensity_le_one hK A' B'
  have h3 := kernelDensity_nonneg hK A B
  have h4 := kernelDensity_le_one hK A B
  rw [abs_le]
  constructor <;> linarith

lemma isKernelRegular_of_card_le_one (K : V → V → ℝ) {ε : ℝ} (hε : 0 < ε)
    {A B : Finset V} (hA : A.card ≤ 1) (hB : B.card ≤ 1) :
    IsKernelRegular K ε A B := by
  intro A' hA' B' hB' hAsz hBsz
  have hAeq : A' = A := by
    by_cases hA0 : A.card = 0
    · have : A = ∅ := Finset.card_eq_zero.1 hA0
      subst this
      exact Finset.subset_empty.1 hA'
    · have hA1 : A.card = 1 := by omega
      have hA'pos : 0 < (A'.card : ℝ) := lt_of_lt_of_le (by rw [hA1]; simp [hε]) hAsz
      have hA'1 : 1 ≤ A'.card := by exact_mod_cast (by
        by_contra hlt
        have h0 : A'.card = 0 := by omega
        simp [h0] at hA'pos)
      exact Finset.eq_of_subset_of_card_le hA' (by omega)
  have hBeq : B' = B := by
    by_cases hB0 : B.card = 0
    · have : B = ∅ := Finset.card_eq_zero.1 hB0
      subst this
      exact Finset.subset_empty.1 hB'
    · have hB1 : B.card = 1 := by omega
      have hB'pos : 0 < (B'.card : ℝ) := lt_of_lt_of_le (by rw [hB1]; simp [hε]) hBsz
      have hB'1 : 1 ≤ B'.card := by exact_mod_cast (by
        by_contra hlt
        have h0 : B'.card = 0 := by omega
        simp [h0] at hB'pos)
      exact Finset.eq_of_subset_of_card_le hB' (by omega)
  rw [hAeq, hBeq, sub_self, abs_zero]
  exact le_of_lt hε

/-! ### Exact `L²`-Projection Energy & Orthogonal Refinement Identity -/

/-- Unnormalized pair energy term `|A| |B| d_K(A, B)²`. -/
noncomputable def pairEnergyTerm (K : V → V → ℝ) (A B : Finset V) : ℝ :=
  ((A.card : ℝ) * (B.card : ℝ)) * (kernelDensity K A B) ^ 2

lemma pairEnergyTerm_nonneg (K : V → V → ℝ) (A B : Finset V) :
    0 ≤ pairEnergyTerm K A B := by
  unfold pairEnergyTerm
  positivity

lemma pairEnergyTerm_eq_sq_div (K : V → V → ℝ) (A B : Finset V) :
    pairEnergyTerm K A B = (kernelSum K A B) ^ 2 / ((A.card : ℝ) * (B.card : ℝ)) := by
  unfold pairEnergyTerm kernelDensity
  by_cases h : (A.card : ℝ) * (B.card : ℝ) = 0
  · simp [h]
  · field_simp [h]

section PartitionEnergy

variable [DecidableEq V]

lemma kernelSum_biUnion_left (K : V → V → ℝ) (PA : Finset (Finset V))
    (hdisj : (PA : Set (Finset V)).PairwiseDisjoint id) (B : Finset V) :
    kernelSum K (PA.biUnion id) B = ∑ X ∈ PA, kernelSum K X B := by
  unfold kernelSum
  rw [Finset.sum_biUnion hdisj]
  rfl

lemma kernelSum_biUnion_right (K : V → V → ℝ) (A : Finset V) (PB : Finset (Finset V))
    (hdisj : (PB : Set (Finset V)).PairwiseDisjoint id) :
    kernelSum K A (PB.biUnion id) = ∑ Y ∈ PB, kernelSum K A Y := by
  unfold kernelSum
  calc
    ∑ a ∈ A, ∑ b ∈ PB.biUnion id, K a b
      = ∑ a ∈ A, ∑ Y ∈ PB, ∑ b ∈ Y, K a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_biUnion hdisj
    _ = ∑ Y ∈ PB, ∑ a ∈ A, ∑ b ∈ Y, K a b := Finset.sum_comm

/-- **Exact Orthogonal Projection / Variance Decomposition Identity for Pair Energy:**
Partitioning `A = ⋃ PA` and `B = ⋃ PB` into pairwise disjoint pieces increases the unnormalized
pair energy `|A| |B| d_K(A, B)²` by the exact weighted variance
`∑_{X ∈ PA, Y ∈ PB} |X| |Y| (d_K(X, Y) - d_K(A, B))²`. -/
theorem pairEnergy_refine_eq (K : V → V → ℝ) {A B : Finset V}
    {PA PB : Finset (Finset V)}
    (hPA_disj : (PA : Set (Finset V)).PairwiseDisjoint id)
    (hPB_disj : (PB : Set (Finset V)).PairwiseDisjoint id)
    (hPA_eq : PA.biUnion id = A)
    (hPB_eq : PB.biUnion id = B) :
    ∑ X ∈ PA, ∑ Y ∈ PB, pairEnergyTerm K X Y =
      pairEnergyTerm K A B +
        ∑ X ∈ PA, ∑ Y ∈ PB,
          ((X.card : ℝ) * (Y.card : ℝ)) * (kernelDensity K X Y - kernelDensity K A B) ^ 2 := by
  set d := kernelDensity K A B
  have hcardA : ∑ X ∈ PA, (X.card : ℝ) = (A.card : ℝ) := by
    rw [← hPA_eq, Finset.card_biUnion hPA_disj, Nat.cast_sum]; rfl
  have hcardB : ∑ Y ∈ PB, (Y.card : ℝ) = (B.card : ℝ) := by
    rw [← hPB_eq, Finset.card_biUnion hPB_disj, Nat.cast_sum]; rfl
  have hcardProd : ∑ X ∈ PA, ∑ Y ∈ PB, (X.card : ℝ) * (Y.card : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) := by
    rw [← Finset.sum_mul_sum, hcardA, hcardB]
  have hsumK : ∑ X ∈ PA, ∑ Y ∈ PB,
      ((X.card : ℝ) * (Y.card : ℝ)) * kernelDensity K X Y =
      ((A.card : ℝ) * (B.card : ℝ)) * d := by
    simp_rw [mul_kernelDensity_eq_kernelSum]
    rw [mul_kernelDensity_eq_kernelSum, ← hPA_eq, kernelSum_biUnion_left K PA hPA_disj]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [← hPB_eq, kernelSum_biUnion_right K X PB hPB_disj]
  have hexpand :
      ∑ X ∈ PA, ∑ Y ∈ PB,
        ((X.card : ℝ) * (Y.card : ℝ)) * (kernelDensity K X Y - d) ^ 2 =
      (∑ X ∈ PA, ∑ Y ∈ PB, pairEnergyTerm K X Y) -
        2 * d * (∑ X ∈ PA, ∑ Y ∈ PB, ((X.card : ℝ) * (Y.card : ℝ)) * kernelDensity K X Y) +
        d ^ 2 * (∑ X ∈ PA, ∑ Y ∈ PB, (X.card : ℝ) * (Y.card : ℝ)) := by
    have hterm : ∀ X ∈ PA, ∀ Y ∈ PB,
        ((X.card : ℝ) * (Y.card : ℝ)) * (kernelDensity K X Y - d) ^ 2 =
        pairEnergyTerm K X Y -
          2 * d * (((X.card : ℝ) * (Y.card : ℝ)) * kernelDensity K X Y) +
          d ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by
      intro X _ Y _; unfold pairEnergyTerm; ring
    trans ∑ X ∈ PA, ∑ Y ∈ PB,
        (pairEnergyTerm K X Y -
          2 * d * (((X.card : ℝ) * (Y.card : ℝ)) * kernelDensity K X Y) +
          d ^ 2 * ((X.card : ℝ) * (Y.card : ℝ)))
    · exact Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => hterm X hX Y hY
    · simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hsumK, hcardProd]
  unfold pairEnergyTerm
  ring

lemma pairEnergy_refine_ge (K : V → V → ℝ) {A B : Finset V}
    {PA PB : Finset (Finset V)}
    (hPA_disj : (PA : Set (Finset V)).PairwiseDisjoint id)
    (hPB_disj : (PB : Set (Finset V)).PairwiseDisjoint id)
    (hPA_eq : PA.biUnion id = A)
    (hPB_eq : PB.biUnion id = B) :
    pairEnergyTerm K A B ≤ ∑ X ∈ PA, ∑ Y ∈ PB, pairEnergyTerm K X Y := by
  rw [pairEnergy_refine_eq K hPA_disj hPB_disj hPA_eq hPB_eq]
  have hnn : 0 ≤ ∑ X ∈ PA, ∑ Y ∈ PB,
      ((X.card : ℝ) * (Y.card : ℝ)) * (kernelDensity K X Y - kernelDensity K A B) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  linarith

/-- Normalized single-channel partition energy `q(K, P) ∈ [0, 1]`. -/
noncomputable def kernelEnergy [Fintype V] (K : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  (∑ A ∈ P.parts, ∑ B ∈ P.parts, pairEnergyTerm K A B) / ((Fintype.card V : ℝ) ^ 2)

/-- Multi-channel partition energy `q(Ks, P) = ∑_{i : Fin c} q(Ks i, P) ∈ [0, c]`. -/
noncomputable def multiEnergy [Fintype V] {c : ℕ} (Ks : Fin c → V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : ℝ :=
  ∑ i : Fin c, kernelEnergy (Ks i) P

lemma kernelEnergy_nonneg [Fintype V] (K : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    0 ≤ kernelEnergy K P := by
  unfold kernelEnergy
  exact div_nonneg
    (Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun B _ => pairEnergyTerm_nonneg K A B)
    (sq_nonneg _)

lemma kernelEnergy_le_one [Fintype V] {K : V → V → ℝ} (hK : IsBoundedKernel K)
    (P : Finpartition (Finset.univ : Finset V)) :
    kernelEnergy K P ≤ 1 := by
  unfold kernelEnergy
  by_cases hn : Fintype.card V = 0
  · simp [hn]
  · have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      have : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
    rw [div_le_one hnpos]
    have hsum_card : ∑ A ∈ P.parts, (A.card : ℝ) = (Fintype.card V : ℝ) := by
      rw [← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
    calc
      ∑ A ∈ P.parts, ∑ B ∈ P.parts, pairEnergyTerm K A B
        ≤ ∑ A ∈ P.parts, ∑ B ∈ P.parts, (A.card : ℝ) * (B.card : ℝ) := by
          refine Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B _ => ?_
          unfold pairEnergyTerm
          have h1 : (kernelDensity K A B) ^ 2 ≤ 1 := by
            have h0 := kernelDensity_nonneg hK A B
            have hle := kernelDensity_le_one hK A B
            nlinarith
          nlinarith [show (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) by positivity]
      _ = (∑ A ∈ P.parts, (A.card : ℝ)) * (∑ B ∈ P.parts, (B.card : ℝ)) :=
          (Finset.sum_mul_sum _ _ _ _).symm
      _ = (Fintype.card V : ℝ) ^ 2 := by rw [hsum_card]; ring

/-- Boundedness of multi-channel partition energy: `0 ≤ multiEnergy Ks P ≤ c`. -/
theorem multiEnergy_bounds [Fintype V] {c : ℕ} {Ks : Fin c → V → V → ℝ}
    (hKs : IsBoundedKernels Ks) (P : Finpartition (Finset.univ : Finset V)) :
    0 ≤ multiEnergy Ks P ∧ multiEnergy Ks P ≤ (c : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => kernelEnergy_nonneg (Ks i) P
  · calc
      multiEnergy Ks P ≤ ∑ _i : Fin c, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => kernelEnergy_le_one (hKs i) P
      _ = (c : ℝ) := by simp [Finset.sum_const, Fintype.card_fin]

/-- Helper: decomposing `Q.parts` into fibers over `P.parts` when `Q ≤ P`. -/
private lemma refinement_parts_partition [Fintype V]
    {P Q : Finpartition (Finset.univ : Finset V)} (hQP : Q ≤ P) :
    (∀ A ∈ P.parts, (Q.parts.filter fun X => X ⊆ A).biUnion id = A) ∧
    (Q.parts = P.parts.biUnion fun A => Q.parts.filter fun X => X ⊆ A) ∧
    (P.parts : Set (Finset V)).PairwiseDisjoint (fun A => Q.parts.filter fun X => X ⊆ A) := by
  have huniq : ∀ X ∈ Q.parts, ∀ A ∈ P.parts, ∀ B ∈ P.parts, X ⊆ A → X ⊆ B → A = B := by
    intro X hXQ A hAP B hBP hXA hXB
    by_contra hne
    have hXne : X.Nonempty := Q.nonempty_of_mem_parts hXQ
    obtain ⟨v, hv⟩ := hXne
    exact Finset.disjoint_left.1 (P.disjoint hAP hBP hne) (hXA hv) (hXB hv)
  refine ⟨?_, ?_, ?_⟩
  · intro A hAP
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
    constructor
    · rintro ⟨X, ⟨_, hXA⟩, hvX⟩
      exact hXA hvX
    · intro hvA
      have hvU : v ∈ (Finset.univ : Finset V) := Finset.mem_univ v
      obtain ⟨X, hXQ, hvX⟩ := Q.exists_mem hvU
      obtain ⟨B, hBP, hXB⟩ := hQP hXQ
      have hAB : B = A := by
        by_contra hne
        exact Finset.disjoint_left.1 (P.disjoint hBP hAP hne) (hXB hvX) hvA
      subst hAB
      exact ⟨X, ⟨hXQ, hXB⟩, hvX⟩
  · ext X
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hXQ
      obtain ⟨A, hAP, hXA⟩ := hQP hXQ
      exact ⟨A, hAP, hXQ, hXA⟩
    · rintro ⟨_, _, hXQ, _⟩
      exact hXQ
  · intro A hAP B hBP hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro X hXA hXB
    exact hne (huniq X (Finset.mem_filter.1 hXA).1 A hAP B hBP
      (Finset.mem_filter.1 hXA).2 (Finset.mem_filter.1 hXB).2)

/-- **Exact Refinement Monotonicity (`kernelEnergy`):** Refining a partition never decreases
single-channel kernel energy. -/
theorem kernelEnergy_le_of_refines [Fintype V] (K : V → V → ℝ)
    {P Q : Finpartition (Finset.univ : Finset V)} (hQP : Q ≤ P) :
    kernelEnergy K P ≤ kernelEnergy K Q := by
  obtain ⟨hcov, hQeq, hPdisj⟩ := refinement_parts_partition hQP
  unfold kernelEnergy
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hQ_sum : ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts, pairEnergyTerm K X Y =
      ∑ A ∈ P.parts, ∑ B ∈ P.parts,
        ∑ X ∈ Q.parts.filter (fun X => X ⊆ A),
          ∑ Y ∈ Q.parts.filter (fun Y => Y ⊆ B), pairEnergyTerm K X Y := by
    conv_lhs => rw [hQeq]
    rw [Finset.sum_biUnion hPdisj]
    refine Finset.sum_congr rfl fun A _ => ?_
    trans ∑ X ∈ Q.parts.filter (fun X => X ⊆ A),
        ∑ B ∈ P.parts, ∑ Y ∈ Q.parts.filter (fun Y => Y ⊆ B), pairEnergyTerm K X Y
    · refine Finset.sum_congr rfl fun X _ => Finset.sum_biUnion hPdisj
    · exact Finset.sum_comm
  rw [hQ_sum]
  refine Finset.sum_le_sum fun A hAP => Finset.sum_le_sum fun B hBP => ?_
  have hdisjA : ((Q.parts.filter fun X => X ⊆ A) : Set (Finset V)).PairwiseDisjoint id :=
    Q.supIndep.pairwiseDisjoint.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hdisjB : ((Q.parts.filter fun Y => Y ⊆ B) : Set (Finset V)).PairwiseDisjoint id :=
    Q.supIndep.pairwiseDisjoint.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
  exact pairEnergy_refine_ge K hdisjA hdisjB (hcov A hAP) (hcov B hBP)

/-- **Exact Refinement Monotonicity (`multiEnergy`):** Refining a partition never decreases
multi-channel partition energy. -/
theorem multiEnergy_le_of_refines [Fintype V] {c : ℕ} (Ks : Fin c → V → V → ℝ)
    {P Q : Finpartition (Finset.univ : Finset V)} (hQP : Q ≤ P) :
    multiEnergy Ks P ≤ multiEnergy Ks Q :=
  Finset.sum_le_sum fun i _ => kernelEnergy_le_of_refines (Ks i) hQP

/-- Pairwise bipartition `{W, A \ W}` of `A` along any subset `W ⊆ A`. -/
private def bipartFinset (A W : Finset V) : Finset (Finset V) :=
  {W, A \ W}

private lemma bipartFinset_disjoint (A W : Finset V) :
    (bipartFinset A W : Set (Finset V)).PairwiseDisjoint id := by
  intro X hX Y hY hne
  simp only [bipartFinset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
  · exact (hne rfl).elim
  · exact disjoint_sdiff_self_right
  · exact disjoint_sdiff_self_left
  · exact (hne rfl).elim

private lemma bipartFinset_biUnion {A W : Finset V} (hWA : W ⊆ A) :
    (bipartFinset A W).biUnion id = A := by
  ext v
  simp only [bipartFinset, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
  constructor
  · rintro ⟨_, rfl | rfl, hv⟩
    · exact hWA hv
    · exact (Finset.mem_sdiff.1 hv).1
  · intro hv
    by_cases hvW : v ∈ W
    · exact ⟨W, Or.inl rfl, hvW⟩
    · exact ⟨A \ W, Or.inr rfl, Finset.mem_sdiff.2 ⟨hv, hvW⟩⟩

/-- **Witnessed Single-Pair Energy Defect:** If `PA` refines `{A', A \ A'}` and `PB` refines
`{B', B \ B'}` for an `ε`-irregularity witness `(A', B')` of `(A, B)`, the unnormalized pair
energy increases by at least `ε⁴ |A| |B|`. -/
lemma pairEnergy_defect_of_witness (K : V → V → ℝ) {ε : ℝ} (hε : 0 < ε)
    {A B A' B' : Finset V} (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hAsz : ε * (A.card : ℝ) ≤ (A'.card : ℝ))
    (hBsz : ε * (B.card : ℝ) ≤ (B'.card : ℝ))
    (hdev : ε < |kernelDensity K A' B' - kernelDensity K A B|)
    {PA PB : Finset (Finset V)}
    (hPA_disj : (PA : Set (Finset V)).PairwiseDisjoint id)
    (hPB_disj : (PB : Set (Finset V)).PairwiseDisjoint id)
    (hPA_eq : PA.biUnion id = A)
    (hPB_eq : PB.biUnion id = B)
    (hPA_ref : ∀ X ∈ PA, X ⊆ A' ∨ Disjoint X A')
    (hPB_ref : ∀ Y ∈ PB, Y ⊆ B' ∨ Disjoint Y B') :
    pairEnergyTerm K A B + ε ^ 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤
      ∑ X ∈ PA, ∑ Y ∈ PB, pairEnergyTerm K X Y := by
  -- First refine `A × B` to `{A', A \ A'} × {B', B \ B'}`
  have hstep1 : pairEnergyTerm K A B + ε ^ 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤
      ∑ U ∈ bipartFinset A A', ∑ W ∈ bipartFinset B B', pairEnergyTerm K U W := by
    rw [pairEnergy_refine_eq K (bipartFinset_disjoint A A') (bipartFinset_disjoint B B')
      (bipartFinset_biUnion hA') (bipartFinset_biUnion hB')]
    have hsingle :
        ((A'.card : ℝ) * (B'.card : ℝ)) * (kernelDensity K A' B' - kernelDensity K A B) ^ 2 ≤
          ∑ U ∈ bipartFinset A A', ∑ W ∈ bipartFinset B B',
            ((U.card : ℝ) * (W.card : ℝ)) * (kernelDensity K U W - kernelDensity K A B) ^ 2 := by
      have hinner : ∀ U ∈ bipartFinset A A',
          0 ≤ ∑ W ∈ bipartFinset B B',
            ((U.card : ℝ) * (W.card : ℝ)) * (kernelDensity K U W - kernelDensity K A B) ^ 2 :=
        fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have h1 : ∑ W ∈ bipartFinset B B',
          ((A'.card : ℝ) * (W.card : ℝ)) * (kernelDensity K A' W - kernelDensity K A B) ^ 2 ≤
          ∑ U ∈ bipartFinset A A', ∑ W ∈ bipartFinset B B',
            ((U.card : ℝ) * (W.card : ℝ)) * (kernelDensity K U W - kernelDensity K A B) ^ 2 :=
        Finset.single_le_sum (f := fun U => ∑ W ∈ bipartFinset B B',
          ((U.card : ℝ) * (W.card : ℝ)) * (kernelDensity K U W - kernelDensity K A B) ^ 2)
          hinner (Finset.mem_insert_self A' _)
      have h2 :
          ((A'.card : ℝ) * (B'.card : ℝ)) * (kernelDensity K A' B' - kernelDensity K A B) ^ 2 ≤
          ∑ W ∈ bipartFinset B B',
            ((A'.card : ℝ) * (W.card : ℝ)) * (kernelDensity K A' W - kernelDensity K A B) ^ 2 :=
        Finset.single_le_sum (f := fun W =>
          ((A'.card : ℝ) * (W.card : ℝ)) * (kernelDensity K A' W - kernelDensity K A B) ^ 2)
          (fun _ _ => by positivity) (Finset.mem_insert_self B' _)
      exact h2.trans h1
    have hsq : ε ^ 2 ≤ (kernelDensity K A' B' - kernelDensity K A B) ^ 2 := by
      have h1 : ε ^ 2 ≤ |kernelDensity K A' B' - kernelDensity K A B| ^ 2 := by nlinarith
      simpa [sq_abs] using h1
    have hmul : ε ^ 2 * ((A.card : ℝ) * (B.card : ℝ)) ≤ (A'.card : ℝ) * (B'.card : ℝ) := by
      have hA_nn : (0 : ℝ) ≤ ε * (A.card : ℝ) := by positivity
      have hB_nn : (0 : ℝ) ≤ ε * (B.card : ℝ) := by positivity
      calc
        ε ^ 2 * ((A.card : ℝ) * (B.card : ℝ))
          = (ε * (A.card : ℝ)) * (ε * (B.card : ℝ)) := by ring
        _ ≤ (A'.card : ℝ) * (B'.card : ℝ) := mul_le_mul hAsz hBsz hB_nn (le_trans hA_nn hAsz)
    have h4 : ε ^ 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤
        ((A'.card : ℝ) * (B'.card : ℝ)) * (kernelDensity K A' B' - kernelDensity K A B) ^ 2 := by
      calc
        ε ^ 4 * ((A.card : ℝ) * (B.card : ℝ))
          = (ε ^ 2 * ((A.card : ℝ) * (B.card : ℝ))) * ε ^ 2 := by ring
        _ ≤ ((A'.card : ℝ) * (B'.card : ℝ)) * (kernelDensity K A' B' - kernelDensity K A B) ^ 2 :=
            mul_le_mul hmul hsq (sq_nonneg _) (by positivity)
    linarith
  -- Second refine `{A', A \ A'} × {B', B \ B'}` to `PA × PB`
  have hstep2 :
      ∑ U ∈ bipartFinset A A', ∑ W ∈ bipartFinset B B', pairEnergyTerm K U W ≤
        ∑ X ∈ PA, ∑ Y ∈ PB, pairEnergyTerm K X Y := by
    let PA0 := PA.filter fun X => X.Nonempty
    let PB0 := PB.filter fun Y => Y.Nonempty
    have hPA0_eq : ∀ U ∈ bipartFinset A A', (PA0.filter fun X => X ⊆ U).biUnion id = U := by
      intro U hU
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq, PA0]
      constructor
      · rintro ⟨X, ⟨⟨_, _⟩, hXU⟩, hvX⟩; exact hXU hvX
      · intro hvU
        have hvA : v ∈ A := by
          rw [← bipartFinset_biUnion hA']
          exact Finset.mem_biUnion.2 ⟨U, hU, hvU⟩
        rw [← hPA_eq] at hvA
        rcases Finset.mem_biUnion.1 hvA with ⟨X, hX, hvX⟩
        refine ⟨X, ⟨⟨hX, ⟨v, hvX⟩⟩, ?_⟩, hvX⟩
        simp only [bipartFinset, Finset.mem_insert, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · rcases hPA_ref X hX with hsub | hdisj
          · exact hsub
          · exact (Finset.disjoint_left.1 hdisj hvX hvU).elim
        · rcases hPA_ref X hX with hsub | hdisj
          · exact ((Finset.mem_sdiff.1 hvU).2 (hsub hvX)).elim
          · intro w hwX
            have hwA : w ∈ A := by rw [← hPA_eq]; exact Finset.mem_biUnion.2 ⟨X, hX, hwX⟩
            exact Finset.mem_sdiff.2 ⟨hwA, Finset.disjoint_left.1 hdisj hwX⟩
    have hPB0_eq : ∀ W ∈ bipartFinset B B', (PB0.filter fun Y => Y ⊆ W).biUnion id = W := by
      intro W hW
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq, PB0]
      constructor
      · rintro ⟨Y, ⟨⟨_, _⟩, hYW⟩, hvY⟩; exact hYW hvY
      · intro hvW
        have hvB : v ∈ B := by
          rw [← bipartFinset_biUnion hB']
          exact Finset.mem_biUnion.2 ⟨W, hW, hvW⟩
        rw [← hPB_eq] at hvB
        rcases Finset.mem_biUnion.1 hvB with ⟨Y, hY, hvY⟩
        refine ⟨Y, ⟨⟨hY, ⟨v, hvY⟩⟩, ?_⟩, hvY⟩
        simp only [bipartFinset, Finset.mem_insert, Finset.mem_singleton] at hW
        rcases hW with rfl | rfl
        · rcases hPB_ref Y hY with hsub | hdisj
          · exact hsub
          · exact (Finset.disjoint_left.1 hdisj hvY hvW).elim
        · rcases hPB_ref Y hY with hsub | hdisj
          · exact ((Finset.mem_sdiff.1 hvW).2 (hsub hvY)).elim
          · intro w hwY
            have hwB : w ∈ B := by rw [← hPB_eq]; exact Finset.mem_biUnion.2 ⟨Y, hY, hwY⟩
            exact Finset.mem_sdiff.2 ⟨hwB, Finset.disjoint_left.1 hdisj hwY⟩
    have hPA0_part : PA0 = (bipartFinset A A').biUnion (fun U => PA0.filter fun X => X ⊆ U) := by
      ext X
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hX
        have hXPA : X ∈ PA := (Finset.mem_filter.1 hX).1
        rcases hPA_ref X hXPA with hsub | hdisj
        · exact ⟨A', by simp [bipartFinset], hX, hsub⟩
        · refine ⟨A \ A', by simp [bipartFinset], hX, fun w hw => ?_⟩
          have hwA : w ∈ A := by rw [← hPA_eq]; exact Finset.mem_biUnion.2 ⟨X, hXPA, hw⟩
          exact Finset.mem_sdiff.2 ⟨hwA, Finset.disjoint_left.1 hdisj hw⟩
      · rintro ⟨_, _, hX, _⟩; exact hX
    have hPB0_part : PB0 = (bipartFinset B B').biUnion (fun W => PB0.filter fun Y => Y ⊆ W) := by
      ext Y
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hY
        have hYPB : Y ∈ PB := (Finset.mem_filter.1 hY).1
        rcases hPB_ref Y hYPB with hsub | hdisj
        · exact ⟨B', by simp [bipartFinset], hY, hsub⟩
        · refine ⟨B \ B', by simp [bipartFinset], hY, fun w hw => ?_⟩
          have hwB : w ∈ B := by rw [← hPB_eq]; exact Finset.mem_biUnion.2 ⟨Y, hYPB, hw⟩
          exact Finset.mem_sdiff.2 ⟨hwB, Finset.disjoint_left.1 hdisj hw⟩
      · rintro ⟨_, _, hY, _⟩; exact hY
    have hPA0_pdisj : (bipartFinset A A' : Set (Finset V)).PairwiseDisjoint
        (fun U => PA0.filter fun X => X ⊆ U) := by
      intro U₁ hU₁ U₂ hU₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro X h1 h2
      obtain ⟨v, hv⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
      exact Finset.disjoint_left.1 (bipartFinset_disjoint A A' hU₁ hU₂ hne)
        ((Finset.mem_filter.1 h1).2 hv) ((Finset.mem_filter.1 h2).2 hv)
    have hPB0_pdisj : (bipartFinset B B' : Set (Finset V)).PairwiseDisjoint
        (fun W => PB0.filter fun Y => Y ⊆ W) := by
      intro W₁ hW₁ W₂ hW₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro Y h1 h2
      obtain ⟨v, hv⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
      exact Finset.disjoint_left.1 (bipartFinset_disjoint B B' hW₁ hW₂ hne)
        ((Finset.mem_filter.1 h1).2 hv) ((Finset.mem_filter.1 h2).2 hv)
    have hle0 :
        ∑ U ∈ bipartFinset A A', ∑ W ∈ bipartFinset B B', pairEnergyTerm K U W ≤
          ∑ X ∈ PA0, ∑ Y ∈ PB0, pairEnergyTerm K X Y := by
      have hrhs : ∑ X ∈ PA0, ∑ Y ∈ PB0, pairEnergyTerm K X Y =
          ∑ U ∈ bipartFinset A A', ∑ W ∈ bipartFinset B B',
            ∑ X ∈ PA0.filter (fun X => X ⊆ U),
              ∑ Y ∈ PB0.filter (fun Y => Y ⊆ W), pairEnergyTerm K X Y := by
        conv_lhs => rw [hPA0_part]
        rw [Finset.sum_biUnion hPA0_pdisj]
        refine Finset.sum_congr rfl fun U _ => ?_
        trans ∑ X ∈ PA0.filter (fun X => X ⊆ U),
            ∑ W ∈ bipartFinset B B',
              ∑ Y ∈ PB0.filter (fun Y => Y ⊆ W), pairEnergyTerm K X Y
        · refine Finset.sum_congr rfl fun X _ => by
            conv_lhs => rw [hPB0_part]
            exact Finset.sum_biUnion hPB0_pdisj
        · exact Finset.sum_comm
      rw [hrhs]
      refine Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun W hW => ?_
      have hdA : ((PA0.filter fun X => X ⊆ U) : Set (Finset V)).PairwiseDisjoint id :=
        hPA_disj.subset (Finset.coe_subset.2
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      have hdB : ((PB0.filter fun Y => Y ⊆ W) : Set (Finset V)).PairwiseDisjoint id :=
        hPB_disj.subset (Finset.coe_subset.2
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      exact pairEnergy_refine_ge K hdA hdB (hPA0_eq U hU) (hPB0_eq W hW)
    refine hle0.trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => pairEnergyTerm_nonneg K _ _) |>.trans ?_
    exact Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => pairEnergyTerm_nonneg K _ _)
  exact hstep1.trans hstep2

/-- **Multi-Channel Irregular-Pair Energy Increment (Non-Equitable Refinement):**
Given ANY partition `P` of `Finset.univ` with `k = #P.parts` parts, there exists a refinement
`Q ≤ P` with `#Q.parts ≤ k * 4 ^ k` whose multi-channel energy increases by at least
`ε⁴ * (weighted irregular pair mass)`. -/
theorem energy_increment_of_irregular [Fintype V] {c : ℕ}
    (Ks : Fin c → V → V → ℝ) {ε : ℝ} (hε : 0 < ε)
    (P : Finpartition (Finset.univ : Finset V)) :
    ∃ Q : Finpartition (Finset.univ : Finset V),
      Q ≤ P ∧
      Q.parts.card ≤ P.parts.card * 4 ^ P.parts.card ∧
      multiEnergy Ks P +
        ε ^ 4 *
          ((∑ p ∈ (P.parts ×ˢ P.parts).filter
              (fun p => ¬ IsMultiRegular Ks ε p.1 p.2),
              (p.1.card : ℝ) * (p.2.card : ℝ)) / ((Fintype.card V : ℝ) ^ 2)) ≤
        multiEnergy Ks Q := by
  let irreg : Finset (Finset V × Finset V) :=
    (P.parts ×ˢ P.parts).filter fun p => ¬ IsMultiRegular Ks ε p.1 p.2
  have hwit : ∀ p ∈ irreg,
      ∃ i : Fin c, ∃ A' ⊆ p.1, ∃ B' ⊆ p.2,
        ε * (p.1.card : ℝ) ≤ (A'.card : ℝ) ∧
        ε * (p.2.card : ℝ) ≤ (B'.card : ℝ) ∧
        ε < |kernelDensity (Ks i) A' B' - kernelDensity (Ks i) p.1 p.2| := by
    intro p hp
    have hnot : ¬ IsMultiRegular Ks ε p.1 p.2 := (Finset.mem_filter.1 hp).2
    unfold IsMultiRegular IsKernelRegular at hnot
    push Not at hnot
    exact hnot
  let chOf : Finset V × Finset V → Option (Fin c × Finset V × Finset V) := fun p =>
    if hp : p ∈ irreg then
      let h1 := hwit p hp
      let i := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let A' := Classical.choose h2
      let h3 := Classical.choose_spec h2
      let B' := Classical.choose h3.2
      some (i, A', B')
    else none
  have hch_spec : ∀ p (hp : p ∈ irreg),
      ∃ i A' B', chOf p = some (i, A', B') ∧
        A' ⊆ p.1 ∧ B' ⊆ p.2 ∧
        ε * (p.1.card : ℝ) ≤ (A'.card : ℝ) ∧
        ε * (p.2.card : ℝ) ≤ (B'.card : ℝ) ∧
        ε < |kernelDensity (Ks i) A' B' - kernelDensity (Ks i) p.1 p.2| := by
    intro p hp
    have h1 := hwit p hp
    let i := Classical.choose h1
    have h2 := Classical.choose_spec h1
    let A' := Classical.choose h2
    have h3 := Classical.choose_spec h2
    let B' := Classical.choose h3.2
    have h4 := Classical.choose_spec h3.2
    refine ⟨i, A', B', ?_, h3.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩
    dsimp only [chOf]
    rw [dite_eq_left hp]
  -- Generator family inside each part `A ∈ P.parts` (at most `2 * #P.parts` subsets)
  let leftPiece (A B : Finset V) : Finset (Finset V) :=
    match chOf (A, B) with
    | some (_, A', _) => {A'}
    | none => ∅
  let rightPiece (A B : Finset V) : Finset (Finset V) :=
    match chOf (B, A) with
    | some (_, _, B') => {B'}
    | none => ∅
  let leftGen (A : Finset V) : Finset (Finset V) := P.parts.biUnion (leftPiece A)
  let rightGen (A : Finset V) : Finset (Finset V) := P.parts.biUnion (rightPiece A)
  let gen (A : Finset V) : Finset (Finset V) := leftGen A ∪ rightGen A
  have hgen_card : ∀ A : Finset V, (gen A).card ≤ 2 * P.parts.card := by
    intro A
    have hL : (leftGen A).card ≤ P.parts.card := by
      calc
        (leftGen A).card ≤ ∑ B ∈ P.parts, (leftPiece A B).card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ P.parts, 1 := Finset.sum_le_sum fun B _ => by
            dsimp only [leftPiece]; cases chOf (A, B) <;> simp
        _ = P.parts.card := by simp
    have hR : (rightGen A).card ≤ P.parts.card := by
      calc
        (rightGen A).card ≤ ∑ B ∈ P.parts, (rightPiece A B).card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ P.parts, 1 := Finset.sum_le_sum fun B _ => by
            dsimp only [rightPiece]; cases chOf (B, A) <;> simp
        _ = P.parts.card := by simp
    calc
      (gen A).card ≤ (leftGen A).card + (rightGen A).card := Finset.card_union_le _ _
      _ ≤ P.parts.card + P.parts.card := Nat.add_le_add hL hR
      _ = 2 * P.parts.card := by omega
  let sig (A : Finset V) (v : V) : Finset (Finset V) := (gen A).filter fun S => v ∈ S
  let atom (A : Finset V) (T : Finset (Finset V)) : Finset V := A.filter fun v => sig A v = T
  let atoms (A : Finset V) : Finset (Finset V) := (A.image (sig A)).image (atom A)
  have hatoms_nonempty : ∀ A : Finset V, ∀ X ∈ atoms A, X.Nonempty := by
    intro A X hX
    rcases Finset.mem_image.1 hX with ⟨T, hT, rfl⟩
    rcases Finset.mem_image.1 hT with ⟨v, hvA, rfl⟩
    exact ⟨v, Finset.mem_filter.2 ⟨hvA, rfl⟩⟩
  have hatoms_sub : ∀ A : Finset V, ∀ X ∈ atoms A, X ⊆ A := by
    intro A X hX
    rcases Finset.mem_image.1 hX with ⟨T, _, rfl⟩
    exact Finset.filter_subset _ _
  have hatoms_disj : ∀ A : Finset V, (atoms A : Set (Finset V)).PairwiseDisjoint id := by
    intro A X hX Y hY hne
    rcases Finset.mem_image.1 hX with ⟨T₁, _, rfl⟩
    rcases Finset.mem_image.1 hY with ⟨T₂, _, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hT : T₁ = T₂ := (Finset.mem_filter.1 hv1).2.symm.trans (Finset.mem_filter.1 hv2).2
    exact hne (by rw [hT])
  have hatoms_union : ∀ A : Finset V, (atoms A).biUnion id = A := by
    intro A
    ext v
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨X, hX, hvX⟩; exact hatoms_sub A X hX hvX
    · intro hvA
      exact ⟨atom A (sig A v),
        Finset.mem_image.2 ⟨sig A v, Finset.mem_image.2 ⟨v, hvA, rfl⟩, rfl⟩,
        Finset.mem_filter.2 ⟨hvA, rfl⟩⟩
  have hatoms_card : ∀ A : Finset V, (atoms A).card ≤ 4 ^ P.parts.card := by
    intro A
    calc
      (atoms A).card ≤ (A.image (sig A)).card := Finset.card_image_le
      _ ≤ (gen A).powerset.card := Finset.card_le_card fun T hT => by
          rcases Finset.mem_image.1 hT with ⟨v, _, rfl⟩
          exact Finset.mem_powerset.2 (Finset.filter_subset _ _)
      _ = 2 ^ (gen A).card := Finset.card_powerset _
      _ ≤ 2 ^ (2 * P.parts.card) := Nat.pow_le_pow_right (by omega) (hgen_card A)
      _ = 4 ^ P.parts.card := by rw [pow_mul]; norm_num
  have hatoms_ref_gen : ∀ A : Finset V, ∀ S ∈ gen A, ∀ X ∈ atoms A, X ⊆ S ∨ Disjoint X S := by
    intro A S hS X hX
    rcases Finset.mem_image.1 hX with ⟨T, _, rfl⟩
    by_cases hST : S ∈ T
    · left
      intro v hv
      have hTv : sig A v = T := (Finset.mem_filter.1 hv).2
      rw [← hTv] at hST
      exact (Finset.mem_filter.1 hST).2
    · right
      rw [Finset.disjoint_left]
      intro v hv hvS
      have hTv : sig A v = T := (Finset.mem_filter.1 hv).2
      exact hST (hTv ▸ Finset.mem_filter.2 ⟨hS, hvS⟩)
  -- Assemble the refined `Finpartition` `Q`
  let Qparts : Finset (Finset V) := P.parts.biUnion atoms
  have hQ_pdisj : (P.parts : Set (Finset V)).PairwiseDisjoint atoms := by
    intro A hAP B hBP hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro X hXA hXB
    obtain ⟨v, hv⟩ := hatoms_nonempty A X hXA
    exact Finset.disjoint_left.1 (P.disjoint hAP hBP hne)
      (hatoms_sub A X hXA hv) (hatoms_sub B X hXB hv)
  have hQ_indep : Qparts.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hne
    rcases Finset.mem_biUnion.1 hX with ⟨A, hAP, hXA⟩
    rcases Finset.mem_biUnion.1 hY with ⟨B, hBP, hYB⟩
    by_cases hAB : A = B
    · subst hAB; exact hatoms_disj A hXA hYB hne
    · exact (P.disjoint hAP hBP hAB).mono (hatoms_sub A X hXA) (hatoms_sub B Y hYB)
  have hQ_sup : Qparts.sup id = (Finset.univ : Finset V) := by
    rw [Finset.sup_eq_biUnion]
    ext v
    simp only [Qparts, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨A, hAP, hvA⟩ := P.exists_mem (Finset.mem_univ v)
    rw [← hatoms_union A] at hvA
    rcases Finset.mem_biUnion.1 hvA with ⟨X, hXA, hvX⟩
    exact ⟨X, ⟨A, hAP, hXA⟩, hvX⟩
  have hQ_not_bot : ∅ ∉ Qparts := by
    intro hemp
    rcases Finset.mem_biUnion.1 hemp with ⟨A, _, hA⟩
    exact (hatoms_nonempty A ∅ hA).ne_empty rfl
  let Q : Finpartition (Finset.univ : Finset V) := ⟨Qparts, hQ_indep, hQ_sup, hQ_not_bot⟩
  have hQP : Q ≤ P := by
    intro X hX
    rcases Finset.mem_biUnion.1 hX with ⟨A, hAP, hXA⟩
    exact ⟨A, hAP, hatoms_sub A X hXA⟩
  have hQ_card : Q.parts.card ≤ P.parts.card * 4 ^ P.parts.card := by
    calc
      Q.parts.card ≤ ∑ A ∈ P.parts, (atoms A).card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ P.parts, 4 ^ P.parts.card := Finset.sum_le_sum fun A _ => hatoms_card A
      _ = P.parts.card * 4 ^ P.parts.card := by simp [Finset.sum_const, smul_eq_mul]
  -- Now prove the exact energy increment
  have hQ_filter_eq : ∀ A ∈ P.parts, Q.parts.filter (fun X => X ⊆ A) = atoms A := by
    intro A hAP
    ext X
    simp only [Finset.mem_filter, Q, Qparts, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨B, hBP, hXB⟩, hXA⟩
      have hAB : B = A := by
        by_contra hne
        obtain ⟨v, hv⟩ := hatoms_nonempty B X hXB
        exact Finset.disjoint_left.1 (P.disjoint hBP hAP hne) (hatoms_sub B X hXB hv) (hXA hv)
      rwa [← hAB]
    · intro hXA
      exact ⟨⟨A, hAP, hXA⟩, hatoms_sub A X hXA⟩
  have hQ_energy_eq : ∀ i : Fin c,
      ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts, pairEnergyTerm (Ks i) X Y =
        ∑ A ∈ P.parts, ∑ B ∈ P.parts,
          ∑ X ∈ atoms A, ∑ Y ∈ atoms B, pairEnergyTerm (Ks i) X Y := by
    intro i
    change ∑ X ∈ Qparts, ∑ Y ∈ Qparts, pairEnergyTerm (Ks i) X Y = _
    dsimp only [Qparts]
    rw [Finset.sum_biUnion hQ_pdisj]
    refine Finset.sum_congr rfl fun A _ => ?_
    trans ∑ X ∈ atoms A, ∑ B ∈ P.parts, ∑ Y ∈ atoms B, pairEnergyTerm (Ks i) X Y
    · refine Finset.sum_congr rfl fun X _ => Finset.sum_biUnion hQ_pdisj
    · exact Finset.sum_comm
  -- Pairwise nonnegative delta in every channel, and ≥ ε⁴ |A| |B| in the witnessed channel
  let delta (i : Fin c) (p : Finset V × Finset V) : ℝ :=
    (∑ X ∈ atoms p.1, ∑ Y ∈ atoms p.2, pairEnergyTerm (Ks i) X Y) -
      pairEnergyTerm (Ks i) p.1 p.2
  have hdelta_nn : ∀ i : Fin c, ∀ p : Finset V × Finset V, 0 ≤ delta i p := by
    intro i ⟨A, B⟩
    dsimp only [delta]
    have hge := pairEnergy_refine_ge (Ks i) (hatoms_disj A) (hatoms_disj B)
      (hatoms_union A) (hatoms_union B)
    linarith
  have hdelta_sum_p : ∀ p ∈ irreg,
      ε ^ 4 * ((p.1.card : ℝ) * (p.2.card : ℝ)) ≤ ∑ i : Fin c, delta i p := by
    intro p hp
    rcases p with ⟨A, B⟩
    obtain ⟨hAP, hBP⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
    obtain ⟨i, A', B', hch, hA'sub, hB'sub, hAsz, hBsz, hdev⟩ := hch_spec (A, B) hp
    have hA'_gen : A' ∈ gen A := by
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨B, hBP, ?_⟩)
      dsimp only [leftPiece]; rw [hch]; exact Finset.mem_singleton_self _
    have hB'_gen : B' ∈ gen B := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨A, hAP, ?_⟩)
      dsimp only [rightPiece]; rw [hch]; exact Finset.mem_singleton_self _
    have hdef := pairEnergy_defect_of_witness (Ks i) hε hA'sub hB'sub hAsz hBsz hdev
      (hatoms_disj A) (hatoms_disj B) (hatoms_union A) (hatoms_union B)
      (hatoms_ref_gen A A' hA'_gen) (hatoms_ref_gen B B' hB'_gen)
    have hdi : ε ^ 4 * ((A.card : ℝ) * (B.card : ℝ)) ≤ delta i (A, B) := by
      dsimp only [delta]; linarith
    exact hdi.trans (Finset.single_le_sum (fun j _ => hdelta_nn j (A, B)) (Finset.mem_univ i))
  have htotal_delta :
      ε ^ 4 * (∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ)) ≤
        ∑ i : Fin c, ∑ p ∈ P.parts ×ˢ P.parts, delta i p := by
    calc
      ε ^ 4 * (∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ))
        = ∑ p ∈ irreg, ε ^ 4 * ((p.1.card : ℝ) * (p.2.card : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ irreg, ∑ i : Fin c, delta i p := Finset.sum_le_sum hdelta_sum_p
      _ ≤ ∑ p ∈ P.parts ×ˢ P.parts, ∑ i : Fin c, delta i p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ => Finset.sum_nonneg fun i _ => hdelta_nn i p
      _ = ∑ i : Fin c, ∑ p ∈ P.parts ×ˢ P.parts, delta i p := Finset.sum_comm
  refine ⟨Q, hQP, hQ_card, ?_⟩
  have hdiff : multiEnergy Ks Q - multiEnergy Ks P =
      (∑ i : Fin c, ∑ p ∈ P.parts ×ˢ P.parts, delta i p) / ((Fintype.card V : ℝ) ^ 2) := by
    unfold multiEnergy kernelEnergy
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_div]
    rw [← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQ_energy_eq i, ← Finset.sum_sub_distrib, Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_sub_distrib]
  have hdiv :
      ε ^ 4 * ((∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ)) / ((Fintype.card V : ℝ) ^ 2)) ≤
        (∑ i : Fin c, ∑ p ∈ P.parts ×ˢ P.parts, delta i p) / ((Fintype.card V : ℝ) ^ 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right htotal_delta (sq_nonneg _)
  linarith

/-! ### Equitabilisation Energy Loss Bound & Full Multi-Channel Szemerédi Regularity Lemma -/

/-- **Equitabilisation Energy Loss Bound (Single Channel):**
Equitabilising any partition `Q` into `k' = a + b` parts of size `m` or `m + 1` (`1 ≤ m`)
decreases `kernelEnergy K Q` by at most `4 * #Q.parts / k'`. -/
theorem kernelEnergy_equitabilise_sub_le [Fintype V] {K : V → V → ℝ}
    (hK : IsBoundedKernel K) (Q : Finpartition (Finset.univ : Finset V))
    {a b m : ℕ} (hm : 1 ≤ m)
    (h : a * m + b * (m + 1) = (Finset.univ : Finset V).card) :
    kernelEnergy K Q - kernelEnergy K (Q.equitabilise h) ≤
      4 * (Q.parts.card : ℝ) / ((a + b : ℕ) : ℝ) := by
  let R := Q.equitabilise h
  have hR_card : R.parts.card = a + b := Q.card_parts_equitabilise h (by omega)
  let Rsub (X : Finset V) : Finset (Finset V) := R.parts.filter fun u => u ⊆ X
  let core (X : Finset V) : Finset V := (Rsub X).biUnion id
  have hcore_sub : ∀ X, core X ⊆ X := by
    intro X v hv
    rcases Finset.mem_biUnion.1 hv with ⟨u, hu, hvu⟩
    exact (Finset.mem_filter.1 hu).2 hvu
  have hRsub_disj : (Q.parts : Set (Finset V)).PairwiseDisjoint Rsub := by
    intro X hX Y hY hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u huX huY
    obtain ⟨v, hv⟩ := R.nonempty_of_mem_parts (Finset.mem_filter.1 huX).1
    exact Finset.disjoint_left.1 (Q.disjoint hX hY hne)
      ((Finset.mem_filter.1 huX).2 hv) ((Finset.mem_filter.1 huY).2 hv)
  -- Step 1: Bound `∑_{X, Y ∈ Q} (|X||Y| d(X,Y)² - kernelSum(core X, core Y)² / (|X||Y|))`
  have hpair_diff : ∀ X ∈ Q.parts, ∀ Y ∈ Q.parts,
      pairEnergyTerm K X Y -
        (kernelSum K (core X) (core Y)) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ)) ≤
      2 * (((X \ core X).card : ℝ) * (Y.card : ℝ) + (X.card : ℝ) * ((Y \ core Y).card : ℝ)) := by
    intro X hX Y hY
    have hXpos : (0 : ℝ) < (X.card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (Q.nonempty_of_mem_parts hX)
    have hYpos : (0 : ℝ) < (Y.card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (Q.nonempty_of_mem_parts hY)
    have hMpos : (0 : ℝ) < (X.card : ℝ) * (Y.card : ℝ) := mul_pos hXpos hYpos
    set s1 := kernelSum K X Y
    set s2 := kernelSum K (core X) (core Y)
    have hs2_nn : 0 ≤ s2 := kernelSum_nonneg hK _ _
    have hs1_le : s1 ≤ (X.card : ℝ) * (Y.card : ℝ) := kernelSum_le_card_mul hK _ _
    have hs2_le : s2 ≤ s1 := by
      unfold s1 s2 kernelSum
      refine Finset.sum_le_sum_of_subset_of_nonneg (hcore_sub X)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => (hK _ _).1) |>.trans ?_
      exact Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (hcore_sub Y) fun _ _ _ => (hK _ _).1
    have hdiff_le : s1 - s2 ≤
        ((X \ core X).card : ℝ) * (Y.card : ℝ) + (X.card : ℝ) * ((Y \ core Y).card : ℝ) := by
      have hXpart : X = core X ∪ (X \ core X) := (Finset.union_sdiff_of_subset (hcore_sub X)).symm
      have hYpart : Y = core Y ∪ (Y \ core Y) := (Finset.union_sdiff_of_subset (hcore_sub Y)).symm
      have hsplit : s1 = s2 + kernelSum K (core X) (Y \ core Y) + kernelSum K (X \ core X) Y := by
        unfold s1 s2 kernelSum
        conv_lhs => rw [hXpart]
        rw [Finset.sum_union disjoint_sdiff_self_right]
        have h1 : ∑ a ∈ core X, ∑ b ∈ Y, K a b =
            (∑ a ∈ core X, ∑ b ∈ core Y, K a b) + ∑ a ∈ core X, ∑ b ∈ Y \ core Y, K a b := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => rw [hYpart]
          exact Finset.sum_union disjoint_sdiff_self_right
        rw [h1]
      have hb1 : kernelSum K (core X) (Y \ core Y) ≤ (X.card : ℝ) * ((Y \ core Y).card : ℝ) := by
        calc
          kernelSum K (core X) (Y \ core Y) ≤ ((core X).card : ℝ) * ((Y \ core Y).card : ℝ) :=
            kernelSum_le_card_mul hK _ _
          _ ≤ (X.card : ℝ) * ((Y \ core Y).card : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (hcore_sub X))
              (Nat.cast_nonneg _)
      have hb2 : kernelSum K (X \ core X) Y ≤ ((X \ core X).card : ℝ) * (Y.card : ℝ) :=
        kernelSum_le_card_mul hK _ _
      linarith
    rw [pairEnergyTerm_eq_sq_div, ← sub_div, div_le_iff₀ hMpos]
    have hsum_le : s1 + s2 ≤ 2 * ((X.card : ℝ) * (Y.card : ℝ)) := by linarith
    have hdiff_nn : 0 ≤ s1 - s2 := by linarith
    calc
      s1 ^ 2 - s2 ^ 2 = (s1 + s2) * (s1 - s2) := by ring
      _ ≤ (2 * ((X.card : ℝ) * (Y.card : ℝ))) *
          (((X \ core X).card : ℝ) * (Y.card : ℝ) + (X.card : ℝ) * ((Y \ core Y).card : ℝ)) :=
        mul_le_mul hsum_le hdiff_le hdiff_nn (by positivity)
      _ = 2 * (((X \ core X).card : ℝ) * (Y.card : ℝ) + (X.card : ℝ) * ((Y \ core Y).card : ℝ)) *
          ((X.card : ℝ) * (Y.card : ℝ)) := by ring
  -- Step 2: Lower bound `∑_{u ∈ Rsub X, v ∈ Rsub Y} pairEnergyTerm K u v`
  have hcore_energy : ∀ X ∈ Q.parts, ∀ Y ∈ Q.parts,
      (kernelSum K (core X) (core Y)) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ)) ≤
        ∑ u ∈ Rsub X, ∑ v ∈ Rsub Y, pairEnergyTerm K u v := by
    intro X _ Y _
    have hdisjX : (Rsub X : Set (Finset V)).PairwiseDisjoint id :=
      R.supIndep.pairwiseDisjoint.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have hdisjY : (Rsub Y : Set (Finset V)).PairwiseDisjoint id :=
      R.supIndep.pairwiseDisjoint.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have href := pairEnergy_refine_ge K hdisjX hdisjY (rfl : (Rsub X).biUnion id = core X)
      (rfl : (Rsub Y).biUnion id = core Y)
    refine le_trans ?_ href
    rw [pairEnergyTerm_eq_sq_div]
    by_cases hc : ((core X).card : ℝ) * ((core Y).card : ℝ) = 0
    · have h0 : core X = ∅ ∨ core Y = ∅ := by
        rcases mul_eq_zero.1 hc with h1 | h2
        · left; exact Finset.card_eq_zero.1 (by exact_mod_cast h1)
        · right; exact Finset.card_eq_zero.1 (by exact_mod_cast h2)
      have hnum0 : kernelSum K (core X) (core Y) = 0 := by
        rcases h0 with h1 | h2
        · rw [h1]; simp [kernelSum]
        · rw [h2]; simp [kernelSum]
      rw [hnum0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity
    · have hcpos : 0 < ((core X).card : ℝ) * ((core Y).card : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hc)
      have hle : ((core X).card : ℝ) * ((core Y).card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) :=
        mul_le_mul (by exact_mod_cast Finset.card_le_card (hcore_sub X))
          (by exact_mod_cast Finset.card_le_card (hcore_sub Y)) (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hcpos hle
  -- Step 3: Compare `∑_{X, Y ∈ Q} ∑_{u ∈ Rsub X, v ∈ Rsub Y}` with `∑_{u, v ∈ R}`
  have hR_ge :
      ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts, ∑ u ∈ Rsub X, ∑ v ∈ Rsub Y, pairEnergyTerm K u v ≤
        ∑ u ∈ R.parts, ∑ v ∈ R.parts, pairEnergyTerm K u v := by
    let U := Q.parts.biUnion Rsub
    have hU_sub : U ⊆ R.parts := Finset.biUnion_subset.2 fun X _ => Finset.filter_subset _ _
    have hU_eq : ∑ u ∈ U, ∑ v ∈ U, pairEnergyTerm K u v =
        ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts, ∑ u ∈ Rsub X, ∑ v ∈ Rsub Y, pairEnergyTerm K u v := by
      dsimp only [U]
      rw [Finset.sum_biUnion hRsub_disj]
      refine Finset.sum_congr rfl fun X _ => ?_
      trans ∑ u ∈ Rsub X, ∑ Y ∈ Q.parts, ∑ v ∈ Rsub Y, pairEnergyTerm K u v
      · exact Finset.sum_congr rfl fun u _ => Finset.sum_biUnion hRsub_disj
      · exact Finset.sum_comm
    rw [← hU_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg hU_sub
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => pairEnergyTerm_nonneg K _ _) |>.trans ?_
    exact Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ => pairEnergyTerm_nonneg K _ _
  -- Step 4: Combine and use `card_parts_equitabilise_subset_le`
  set n : ℕ := Fintype.card V
  have hn_eq : (Finset.univ : Finset V).card = n := Finset.card_univ
  have hQ_card_sum : ∑ X ∈ Q.parts, (X.card : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_sum, Q.sum_card_parts, hn_eq]
  have hbad_sum : ∑ X ∈ Q.parts, ((X \ core X).card : ℝ) ≤ (Q.parts.card : ℝ) * (m : ℝ) := by
    calc
      ∑ X ∈ Q.parts, ((X \ core X).card : ℝ)
        ≤ ∑ _X ∈ Q.parts, (m : ℝ) := by
          refine Finset.sum_le_sum fun X hX => ?_
          exact_mod_cast Q.card_parts_equitabilise_subset_le h hX
      _ = (Q.parts.card : ℝ) * (m : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdiff_num :
      (∑ X ∈ Q.parts, ∑ Y ∈ Q.parts, pairEnergyTerm K X Y) -
        (∑ u ∈ R.parts, ∑ v ∈ R.parts, pairEnergyTerm K u v) ≤
      4 * (n : ℝ) * ((Q.parts.card : ℝ) * (m : ℝ)) := by
    have h1 :
        (∑ X ∈ Q.parts, ∑ Y ∈ Q.parts, pairEnergyTerm K X Y) -
          (∑ u ∈ R.parts, ∑ v ∈ R.parts, pairEnergyTerm K u v) ≤
        ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts,
          (pairEnergyTerm K X Y -
            (kernelSum K (core X) (core Y)) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ))) := by
      have h2 :
          ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts,
            (kernelSum K (core X) (core Y)) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ)) ≤
          ∑ u ∈ R.parts, ∑ v ∈ R.parts, pairEnergyTerm K u v :=
        (Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun Y hY => hcore_energy X hX Y hY).trans
          hR_ge
      simp_rw [Finset.sum_sub_distrib]
      linarith
    have h2 :
        ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts,
          (pairEnergyTerm K X Y -
            (kernelSum K (core X) (core Y)) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ))) ≤
        4 * (n : ℝ) * (∑ X ∈ Q.parts, ((X \ core X).card : ℝ)) := by
      calc
        ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts,
            (pairEnergyTerm K X Y -
              (kernelSum K (core X) (core Y)) ^ 2 / ((X.card : ℝ) * (Y.card : ℝ)))
          ≤ ∑ X ∈ Q.parts, ∑ Y ∈ Q.parts,
              2 * (((X \ core X).card : ℝ) * (Y.card : ℝ) +
                (X.card : ℝ) * ((Y \ core Y).card : ℝ)) :=
            Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun Y hY => hpair_diff X hX Y hY
        _ = 2 * ((∑ X ∈ Q.parts, ((X \ core X).card : ℝ)) * (∑ Y ∈ Q.parts, (Y.card : ℝ)) +
              (∑ X ∈ Q.parts, (X.card : ℝ)) * (∑ Y ∈ Q.parts, ((Y \ core Y).card : ℝ))) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
        _ = 4 * (n : ℝ) * (∑ X ∈ Q.parts, ((X \ core X).card : ℝ)) := by
            rw [hQ_card_sum]; ring
    nlinarith
  have hmab_le_n : ((a + b : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hnat : (a + b) * m ≤ n := by
      rw [← hn_eq, ← h]; nlinarith
    exact_mod_cast hnat
  unfold kernelEnergy
  rw [← sub_div]
  by_cases hn0 : n = 0
  · simp only [n] at hn0
    rw [hn0]; simp; positivity
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by
      have : 0 < a + b := by
        by_contra h0
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        rw [ha0, hb0] at h
        simp [hn_eq] at h
        omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (sq_pos_of_pos hnpos) hab_pos]
    have h1 : ((a + b : ℕ) : ℝ) * (4 * (n : ℝ) * ((Q.parts.card : ℝ) * (m : ℝ))) ≤
        4 * (Q.parts.card : ℝ) * (n : ℝ) ^ 2 := by
      have hmul : 4 * (n : ℝ) * (Q.parts.card : ℝ) * (((a + b : ℕ) : ℝ) * (m : ℝ)) ≤
          4 * (n : ℝ) * (Q.parts.card : ℝ) * (n : ℝ) := by
        exact mul_le_mul_of_nonneg_left hmab_le_n (by positivity)
      linarith
    have h2 :
        ((∑ A ∈ Q.parts, ∑ B ∈ Q.parts, pairEnergyTerm K A B) -
          ∑ A ∈ R.parts, ∑ B ∈ R.parts, pairEnergyTerm K A B) * ((a + b : ℕ) : ℝ) ≤
        (4 * (n : ℝ) * ((Q.parts.card : ℝ) * (m : ℝ))) * ((a + b : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hdiff_num (le_of_lt hab_pos)
    linarith

/-- **Multi-Channel Equitabilisation Energy Loss Bound:** Equitabilising `Q` into `a + b` parts
of size `m` or `m + 1` (`1 ≤ m`) decreases `multiEnergy Ks Q` by at most `4 c #Q.parts / (a + b)`. -/
theorem multiEnergy_equitabilise_sub_le [Fintype V] {c : ℕ}
    {Ks : Fin c → V → V → ℝ} (hKs : IsBoundedKernels Ks)
    (Q : Finpartition (Finset.univ : Finset V))
    {a b m : ℕ} (hm : 1 ≤ m)
    (h : a * m + b * (m + 1) = (Finset.univ : Finset V).card) :
    multiEnergy Ks Q - multiEnergy Ks (Q.equitabilise h) ≤
      4 * (c : ℝ) * (Q.parts.card : ℝ) / ((a + b : ℕ) : ℝ) := by
  unfold multiEnergy
  rw [← Finset.sum_sub_distrib]
  calc
    ∑ i : Fin c, (kernelEnergy (Ks i) Q - kernelEnergy (Ks i) (Q.equitabilise h))
      ≤ ∑ _i : Fin c, (4 * (Q.parts.card : ℝ) / ((a + b : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => kernelEnergy_equitabilise_sub_le (hKs i) Q hm h
    _ = 4 * (c : ℝ) * (Q.parts.card : ℝ) / ((a + b : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Single-step cluster-count tower bound for multi-channel regularity. -/
noncomputable def multiRegStepBound (c : ℕ) (ε : ℝ) (k : ℕ) : ℕ :=
  (Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1) * k * 4 ^ k

/-- Explicit tower upper bound `M(c, ε, m₀)` on the number of parts in the Multi-Channel
Szemerédi Regularity Lemma. -/
noncomputable def multiRegBound (c : ℕ) (ε : ℝ) (m₀ : ℕ) : ℕ :=
  (multiRegStepBound c ε)^[Nat.floor (8 * (c : ℝ) / ε ^ 5) + 1] m₀

private lemma multiRegStepBound_ge (c : ℕ) (ε : ℝ) (k : ℕ) : k ≤ multiRegStepBound c ε k := by
  unfold multiRegStepBound
  have h1 : 1 ≤ Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have h2 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
  calc
    k = 1 * k * 1 := by ring
    _ ≤ (Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1) * k * 4 ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul_right k h1) h2

private lemma multiRegStepBound_mono (c : ℕ) (ε : ℝ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    multiRegStepBound c ε k₁ ≤ multiRegStepBound c ε k₂ := by
  unfold multiRegStepBound
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.pow_le_pow_right (by omega) h)

private lemma multiRegStepBound_iterate_mono (c : ℕ) (ε : ℝ) (m₀ : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (multiRegStepBound c ε)^[i] m₀ ≤ (multiRegStepBound c ε)^[j] m₀ := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (multiRegStepBound_ge c ε _)

private lemma equipartition_part_card_ge_half_div [Fintype V]
    {P : Finpartition (Finset.univ : Finset V)} (hEq : P.IsEquipartition)
    (hkn : P.parts.card ≤ Fintype.card V) (hk0 : 0 < P.parts.card)
    {A : Finset V} (hA : A ∈ P.parts) :
    (Fintype.card V : ℝ) ≤ 2 * (P.parts.card : ℝ) * (A.card : ℝ) := by
  set n := Fintype.card V
  set k := P.parts.card
  have hq_le : n / k ≤ A.card := by
    have := hEq.average_le_card_part hA
    simpa [Finset.card_univ] using this
  have hq_pos : 1 ≤ n / k := Nat.div_pos hkn hk0
  have hmod : n % k < k := Nat.mod_lt n hk0
  have hdiv : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hnat : n ≤ 2 * k * A.card := by nlinarith
  exact_mod_cast hnat

/-- **Full Multi-Channel Bounded-Kernel Szemerédi Regularity Lemma:**
For every `c : ℕ`, every `ε > 0`, every `m₀ ≥ 1`, every finite vertex set `V` with
`m₀ ≤ Fintype.card V`, and every `c`-tuple of bounded `[0, 1]`-valued directed kernels
`Ks : Fin c → V → V → ℝ`, there exists an **equipartition** `P` of `Finset.univ` with
`m₀ ≤ #P.parts ≤ multiRegBound c ε m₀` simultaneously controlling BOTH:
1. the fraction of irregular ordered pairs (`≤ ε * (#P.parts)²`), AND
2. the vertex-weighted irregular pair mass (`≤ ε * |V|²`)
across all `c` channels simultaneously. -/
theorem multiKernel_regularity_lemma [Fintype V] {c : ℕ}
    (Ks : Fin c → V → V → ℝ) (hKs : IsBoundedKernels Ks)
    {ε : ℝ} (hε : 0 < ε) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hn : m₀ ≤ Fintype.card V) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      P.IsEquipartition ∧
      m₀ ≤ P.parts.card ∧
      P.parts.card ≤ multiRegBound c ε m₀ ∧
      (((P.parts ×ˢ P.parts).filter
          (fun p => ¬ IsMultiRegular Ks ε p.1 p.2)).card : ℝ) ≤
        ε * (P.parts.card : ℝ) ^ 2 ∧
      (∑ p ∈ (P.parts ×ˢ P.parts).filter
          (fun p => ¬ IsMultiRegular Ks ε p.1 p.2),
          (p.1.card : ℝ) * (p.2.card : ℝ)) ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
  let M := multiRegBound c ε m₀
  let T := Nat.floor (8 * (c : ℝ) / ε ^ 5) + 1
  -- Case 1: `|V| ≤ M` → singleton equipartition `⊥` has zero irregular pairs
  by_cases hsmall : Fintype.card V ≤ M
  · refine ⟨⊥, Finpartition.bot_isEquipartition _, ?_, ?_, ?_, ?_⟩
    · simpa [Finpartition.card_bot] using hn
    · simpa [Finpartition.card_bot] using hsmall
    · have hemp : ((⊥ : Finpartition (Finset.univ : Finset V)).parts ×ˢ
          (⊥ : Finpartition (Finset.univ : Finset V)).parts).filter
            (fun p => ¬ IsMultiRegular Ks ε p.1 p.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hnot
        rcases Finset.mem_product.1 hp with ⟨h1, h2⟩
        simp only [Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at h1 h2
        rcases h1 with ⟨u, hu⟩
        rcases h2 with ⟨v, hv⟩
        rw [← hu, ← hv] at hnot
        exact hnot fun i => isKernelRegular_of_card_le_one (Ks i) hε (by simp) (by simp)
      rw [hemp]; simp; positivity
    · have hemp : ((⊥ : Finpartition (Finset.univ : Finset V)).parts ×ˢ
          (⊥ : Finpartition (Finset.univ : Finset V)).parts).filter
            (fun p => ¬ IsMultiRegular Ks ε p.1 p.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hnot
        rcases Finset.mem_product.1 hp with ⟨h1, h2⟩
        simp only [Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at h1 h2
        rcases h1 with ⟨u, hu⟩
        rcases h2 with ⟨v, hv⟩
        rw [← hu, ← hv] at hnot
        exact hnot fun i => isKernelRegular_of_card_le_one (Ks i) hε (by simp) (by simp)
      rw [hemp]; simp; positivity
  -- Case 2: `1 ≤ ε` → any equipartition of size `m₀` has zero irregular pairs
  have hM_le_n : M ≤ Fintype.card V := by omega
  by_cases hε1 : 1 ≤ ε
  · obtain ⟨P₀, hP₀_eq, hP₀_card⟩ :=
      Finpartition.exists_equipartition_card_eq (Finset.univ : Finset V) (by omega : m₀ ≠ 0)
        (by simpa [Finset.card_univ] using hn)
    have hemp : (P₀.parts ×ˢ P₀.parts).filter
        (fun p => ¬ IsMultiRegular Ks ε p.1 p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hnot
      exact hnot fun i => isKernelRegular_of_ge_one (hKs i) hε1 p.1 p.2
    refine ⟨P₀, hP₀_eq, hP₀_card.ge,
      hP₀_card.le.trans (multiRegStepBound_iterate_mono c ε m₀ (Nat.zero_le T)),
      by rw [hemp]; simp; positivity, by rw [hemp]; simp; positivity⟩
  -- Case 3: `0 < ε < 1` and `M < |V|`; induct on energy step `i ≤ T`
  let Good (P : Finpartition (Finset.univ : Finset V)) : Prop :=
    (((P.parts ×ˢ P.parts).filter (fun p => ¬ IsMultiRegular Ks ε p.1 p.2)).card : ℝ) ≤
        ε * (P.parts.card : ℝ) ^ 2 ∧
    (∑ p ∈ (P.parts ×ˢ P.parts).filter (fun p => ¬ IsMultiRegular Ks ε p.1 p.2),
        (p.1.card : ℝ) * (p.2.card : ℝ)) ≤
        ε * (Fintype.card V : ℝ) ^ 2
  have hind : ∀ i : ℕ, i ≤ T →
      ∃ P : Finpartition (Finset.univ : Finset V),
        P.IsEquipartition ∧
        m₀ ≤ P.parts.card ∧
        P.parts.card ≤ (multiRegStepBound c ε)^[i] m₀ ∧
        (Good P ∨ (i : ℝ) * (ε ^ 5 / 8) ≤ multiEnergy Ks P) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨P₀, hP₀_eq, hP₀_card⟩ :=
        Finpartition.exists_equipartition_card_eq (Finset.univ : Finset V) (by omega : m₀ ≠ 0)
          (by simpa [Finset.card_univ] using hn)
      refine ⟨P₀, hP₀_eq, hP₀_card.ge, by simpa using hP₀_card.le, Or.inr ?_⟩
      simpa using (multiEnergy_bounds hKs P₀).1
    | succ i ih =>
      intro hiT
      obtain ⟨P, hP_eq, hP_lo, hP_hi, hP_or⟩ := ih (Nat.le_of_succ_le hiT)
      rcases hP_or with hgood | hE
      · refine ⟨P, hP_eq, hP_lo,
          hP_hi.trans (multiRegStepBound_iterate_mono c ε m₀ (Nat.le_succ i)), Or.inl hgood⟩
      · by_cases hgood : Good P
        · refine ⟨P, hP_eq, hP_lo,
            hP_hi.trans (multiRegStepBound_iterate_mono c ε m₀ (Nat.le_succ i)), Or.inl hgood⟩
        · -- `P` fails `Good`, so its weighted irregular mass is `≥ ε / 4 * n²`
          let k := P.parts.card
          have hk_pos : 0 < k := lt_of_lt_of_le (by omega) hP_lo
          let k' := multiRegStepBound c ε k
          have hk'_le_iter : k' ≤ (multiRegStepBound c ε)^[i + 1] m₀ := by
            rw [Function.iterate_succ_apply']
            exact multiRegStepBound_mono c ε hP_hi
          have hk'_le_n : k' ≤ Fintype.card V :=
            (hk'_le_iter.trans (multiRegStepBound_iterate_mono c ε m₀ hiT)).trans hM_le_n
          have hk_le_n : k ≤ Fintype.card V := (multiRegStepBound_ge c ε k).trans hk'_le_n
          have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
            exact_mod_cast lt_of_lt_of_le hk_pos hk_le_n
          let irreg := (P.parts ×ˢ P.parts).filter fun p => ¬ IsMultiRegular Ks ε p.1 p.2
          have hw_irreg : (ε / 4) * (Fintype.card V : ℝ) ^ 2 ≤
              ∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ) := by
            by_cases h1 : ε * (Fintype.card V : ℝ) ^ 2 <
                ∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ)
            · nlinarith [sq_nonneg (Fintype.card V : ℝ)]
            · have h2 : ε * (k : ℝ) ^ 2 < (irreg.card : ℝ) := by
                by_contra hle
                push Not at h1 hle
                exact hgood ⟨hle, h1⟩
              have hterm : ∀ p ∈ irreg,
                  (Fintype.card V : ℝ) ^ 2 ≤
                    4 * (k : ℝ) ^ 2 * ((p.1.card : ℝ) * (p.2.card : ℝ)) := by
                intro p hp
                rcases Finset.mem_product.1 (Finset.mem_filter.1 hp).1 with ⟨hp1, hp2⟩
                have ha := equipartition_part_card_ge_half_div hP_eq hk_le_n hk_pos hp1
                have hb := equipartition_part_card_ge_half_div hP_eq hk_le_n hk_pos hp2
                nlinarith
              have hsum : (irreg.card : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
                  4 * (k : ℝ) ^ 2 * (∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ)) := by
                calc
                  (irreg.card : ℝ) * (Fintype.card V : ℝ) ^ 2
                    = ∑ _p ∈ irreg, (Fintype.card V : ℝ) ^ 2 := by
                        simp [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ p ∈ irreg, 4 * (k : ℝ) ^ 2 * ((p.1.card : ℝ) * (p.2.card : ℝ)) :=
                        Finset.sum_le_sum hterm
                  _ = 4 * (k : ℝ) ^ 2 * (∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ)) :=
                        (Finset.mul_sum _ _ _).symm
              have hk2_pos : (0 : ℝ) < 4 * (k : ℝ) ^ 2 := by
                have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
                positivity
              nlinarith
          -- Apply non-equitable refinement `Q`
          obtain ⟨Q, _, hQ_card, hQ_inc⟩ := energy_increment_of_irregular Ks hε P
          have hQ_gain : multiEnergy Ks P + ε ^ 5 / 4 ≤ multiEnergy Ks Q := by
            have hdiv : ε / 4 ≤
                (∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ)) / ((Fintype.card V : ℝ) ^ 2) := by
              rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
              exact hw_irreg
            have hmul : ε ^ 4 * (ε / 4) ≤
                ε ^ 4 * ((∑ p ∈ irreg, (p.1.card : ℝ) * (p.2.card : ℝ)) /
                  ((Fintype.card V : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
            linarith [show ε ^ 4 * (ε / 4) = ε ^ 5 / 4 by ring]
          -- Equitabilise `Q` into `k'` parts
          let m := Fintype.card V / k'
          let b := Fintype.card V % k'
          let a := k' - b
          have hk'_pos : 0 < k' := lt_of_lt_of_le hk_pos (multiRegStepBound_ge c ε k)
          have hm_pos : 1 ≤ m := Nat.div_pos hk'_le_n hk'_pos
          have hab_eq : a + b = k' := Nat.sub_add_cancel (le_of_lt (Nat.mod_lt _ hk'_pos))
          have hsplit : a * m + b * (m + 1) = (Finset.univ : Finset V).card := by
            rw [Finset.card_univ]
            have h1 : b < k' := Nat.mod_lt _ hk'_pos
            have h2 : k' * m + b = Fintype.card V := Nat.div_add_mod (Fintype.card V) k'
            dsimp only [a]
            rw [Nat.sub_mul, Nat.mul_add, mul_one, ← add_assoc,
              Nat.sub_add_cancel (Nat.mul_le_mul_right m (le_of_lt h1))]
            exact h2
          let R := Q.equitabilise hsplit
          have hR_eq : R.IsEquipartition := Finpartition.equitabilise_isEquipartition
          have hR_card : R.parts.card = k' := by
            rw [Q.card_parts_equitabilise hsplit (by omega), hab_eq]
          have hloss := multiEnergy_equitabilise_sub_le hKs Q hm_pos hsplit
          rw [hab_eq] at hloss
          have hloss_le : 4 * (c : ℝ) * (Q.parts.card : ℝ) / (k' : ℝ) ≤ ε ^ 5 / 8 := by
            have hk'R : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'_pos
            rw [div_le_iff₀ hk'R]
            have hQle : (Q.parts.card : ℝ) ≤ (k : ℝ) * (4 : ℝ) ^ k := by exact_mod_cast hQ_card
            have hceil : 32 * (c : ℝ) / ε ^ 5 ≤
                ((Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1 : ℕ) : ℝ) := by
              have h1 := Nat.le_ceil (32 * (c : ℝ) / ε ^ 5)
              push_cast; linarith
            have hε5 : 0 < ε ^ 5 := pow_pos hε 5
            have hmul_c : 32 * (c : ℝ) ≤
                ε ^ 5 * ((Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1 : ℕ) : ℝ) := by
              have := (div_le_iff₀ hε5).1 hceil
              linarith
            have hk'_cast : (k' : ℝ) =
                ((Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1 : ℕ) : ℝ) * ((k : ℝ) * (4 : ℝ) ^ k) := by
              dsimp only [k', multiRegStepBound]; push_cast; ring
            rw [hk'_cast]
            have h4k_nn : (0 : ℝ) ≤ (k : ℝ) * (4 : ℝ) ^ k := by positivity
            have hstep : 32 * (c : ℝ) * (Q.parts.card : ℝ) ≤
                ε ^ 5 * ((Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1 : ℕ) : ℝ) *
                  ((k : ℝ) * (4 : ℝ) ^ k) := by
              calc
                32 * (c : ℝ) * (Q.parts.card : ℝ)
                  ≤ 32 * (c : ℝ) * ((k : ℝ) * (4 : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_left hQle (by positivity)
                _ ≤ (ε ^ 5 * ((Nat.ceil (32 * (c : ℝ) / ε ^ 5) + 1 : ℕ) : ℝ)) *
                    ((k : ℝ) * (4 : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_right hmul_c h4k_nn
            linarith
          refine ⟨R, hR_eq, hP_lo.trans (by rw [hR_card]; exact multiRegStepBound_ge c ε k),
            by rw [hR_card]; exact hk'_le_iter, Or.inr ?_⟩
          push_cast
          linarith
  obtain ⟨P, hP_eq, hP_lo, hP_hi, hP_or⟩ := hind T le_rfl
  refine ⟨P, hP_eq, hP_lo, hP_hi, ?_⟩
  rcases hP_or with hgood | hE
  · exact hgood
  · exfalso
    have hT_gt : 8 * (c : ℝ) / ε ^ 5 < (T : ℝ) := by
      dsimp only [T]; push_cast; exact Nat.lt_floor_add_one _
    have hε5 : 0 < ε ^ 5 := pow_pos hε 5
    have hgt_c : (c : ℝ) < (T : ℝ) * (ε ^ 5 / 8) := by
      have h1 : 8 * (c : ℝ) < (T : ℝ) * ε ^ 5 := (div_lt_iff₀ hε5).1 hT_gt
      linarith
    linarith [(multiEnergy_bounds hKs P).2]

/-- **Directed Szemerédi Regularity Lemma (Alon–Shapira 2004):**
Specialization of `multiKernel_regularity_lemma` to the 2-channel kernel `(G, G.op)`:
every finite digraph on `n ≥ m₀` vertices possesses an equipartition `P` with
`m₀ ≤ #P.parts ≤ multiRegBound 2 ε m₀` whose irregular ordered pairs (failing forward OR backward
`ε`-regularity) occupy at most `ε (#P.parts)²` pairs and at most `ε n²` vertex pairs. -/
theorem directed_regularity_lemma [Fintype V] (G : Digraph V)
    {ε : ℝ} (hε : 0 < ε) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hn : m₀ ≤ Fintype.card V) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      P.IsEquipartition ∧
      m₀ ≤ P.parts.card ∧
      P.parts.card ≤ multiRegBound 2 ε m₀ ∧
      (((P.parts ×ˢ P.parts).filter
          (fun p => ¬ (IsKernelRegular (dirKernel G) ε p.1 p.2 ∧
            IsKernelRegular (dirKernel G) ε p.2 p.1))).card : ℝ) ≤
        ε * (P.parts.card : ℝ) ^ 2 ∧
      (∑ p ∈ (P.parts ×ˢ P.parts).filter
          (fun p => ¬ (IsKernelRegular (dirKernel G) ε p.1 p.2 ∧
            IsKernelRegular (dirKernel G) ε p.2 p.1)),
          (p.1.card : ℝ) * (p.2.card : ℝ)) ≤
        ε * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨P, hEq, hlo, hhi, hc, hw⟩ :=
    multiKernel_regularity_lemma (dirBiChannel G) (dirBiChannel_isBounded G) hε hm₀ hn
  have hfilt :
      (P.parts ×ˢ P.parts).filter (fun p => ¬ IsMultiRegular (dirBiChannel G) ε p.1 p.2) =
      (P.parts ×ˢ P.parts).filter
        (fun p => ¬ (IsKernelRegular (dirKernel G) ε p.1 p.2 ∧
          IsKernelRegular (dirKernel G) ε p.2 p.1)) := by
    ext p
    simp only [Finset.mem_filter, isMultiRegular_dirBiChannel_iff]
  rw [hfilt] at hc hw
  exact ⟨P, hEq, hlo, hhi, hc, hw⟩

/-! ### Directed Reduced Digraph, Cleaning Lemma, & Cluster Out-Degree Preservation -/

/-- The **directed reduced digraph** `R(G, P, ε, d)` on clusters `P.parts`:
`A → B` iff `A ≠ B`, `(A, B)` is `ε`-regular in `G`, and `dirDensity G A B ≥ d`. -/
def reducedDigraph [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) (ε d : ℝ) :
    Digraph {A : Finset V // A ∈ P.parts} where
  adj A B := A ≠ B ∧ IsKernelRegular (dirKernel G) ε A.1 B.1 ∧ d ≤ dirDensity G A.1 B.1
  loopless _ h := h.1 rfl

/-- The **oriented reduced digraph** `R_or(G, P, ε, d)`: keeps at most one direction between each
pair of distinct clusters (picking the higher-density direction, breaking ties by an arbitrary
linear embedding into `Fin #P.parts`), so it is unconditionally `IsOriented`. -/
noncomputable def orientedReducedDigraph [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) (ε d : ℝ) :
    Digraph {A : Finset V // A ∈ P.parts} where
  adj A B :=
    (reducedDigraph G P ε d).adj A B ∧
    (¬ (reducedDigraph G P ε d).adj B A ∨
      dirDensity G B.1 A.1 < dirDensity G A.1 B.1 ∨
      (dirDensity G B.1 A.1 = dirDensity G A.1 B.1 ∧
        (Fintype.equivFin {X : Finset V // X ∈ P.parts} A).val <
        (Fintype.equivFin {X : Finset V // X ∈ P.parts} B).val))
  loopless A h := (reducedDigraph G P ε d).loopless A h.1

lemma orientedReducedDigraph_sub [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) (ε d : ℝ) :
    Subdigraph (orientedReducedDigraph G P ε d) (reducedDigraph G P ε d) :=
  fun _ _ h => h.1

lemma orientedReducedDigraph_isOriented [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) (ε d : ℝ) :
    IsOriented (orientedReducedDigraph G P ε d) := by
  intro A B ⟨hAB, h1⟩ ⟨hBA, h2⟩
  rcases h1 with hnBA | hlt1 | ⟨heq1, hord1⟩
  · exact hnBA hBA
  · rcases h2 with hnAB | hlt2 | ⟨heq2, _⟩
    · exact hnAB hAB
    · linarith
    · linarith
  · rcases h2 with hnAB | hlt2 | ⟨_, hord2⟩
    · exact hnAB hAB
    · linarith
    · omega

/-- Unique cluster of `P` containing a vertex `v : V`. -/
noncomputable def partOf [Fintype V] (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    {A : Finset V // A ∈ P.parts} :=
  ⟨Classical.choose (P.exists_mem (Finset.mem_univ v)),
    (Classical.choose_spec (P.exists_mem (Finset.mem_univ v))).1⟩

lemma mem_partOf [Fintype V] (P : Finpartition (Finset.univ : Finset V)) (v : V) :
    v ∈ (partOf P v).1 :=
  (Classical.choose_spec (P.exists_mem (Finset.mem_univ v))).2

lemma partOf_eq_iff [Fintype V] {P : Finpartition (Finset.univ : Finset V)}
    {v : V} {A : {X : Finset V // X ∈ P.parts}} :
    partOf P v = A ↔ v ∈ A.1 := by
  constructor
  · rintro rfl; exact mem_partOf P v
  · intro hvA
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.1 (P.disjoint (partOf P v).2 A.2 hne) (mem_partOf P v) hvA

/-- The **cleaned subdigraph** `G_clean(P, ε, d) ⊆ G` keeping only arcs `(u, v)` whose host
clusters `(partOf P u, partOf P v)` form an arc in `reducedDigraph G P ε d`. -/
noncomputable def cleanedDigraph [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) (ε d : ℝ) : Digraph V where
  adj u v := G.adj u v ∧ (reducedDigraph G P ε d).adj (partOf P u) (partOf P v)
  loopless v h := G.loopless v h.1

lemma cleanedDigraph_sub [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) (ε d : ℝ) :
    Subdigraph (cleanedDigraph G P ε d) G :=
  fun _ _ h => h.1

/-- Every directed walk in `cleanedDigraph G P ε d` projects to a directed walk of the same length
in `reducedDigraph G P ε d`. -/
lemma cleanedDigraph_reachIn_proj [Fintype V] {G : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {ε d : ℝ}
    {m : ℕ} {u v : V} (h : ReachIn (cleanedDigraph G P ε d) m u v) :
    ReachIn (reducedDigraph G P ε d) m (partOf P u) (partOf P v) := by
  induction m generalizing u with
  | zero => subst h; rfl
  | succ m ih =>
    rcases h with ⟨w, huw, hwv⟩
    exact ⟨partOf P w, huw.2, ih hwv⟩

/-- **Directed Regularity Cleaning Lemma:**
For any equipartition `P` of `V` into `k ≥ m₀ ≥ 1` parts whose irregular ordered pair mass is
at most `ε n²`, deleting all internal, irregular, and sparse (`< d`) arcs removes at most
`(d + ε + 1 / m₀) * n²` arcs from `G`. -/
theorem cleanedDigraph_deleted_arcs_le [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (hEq : P.IsEquipartition) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hk : m₀ ≤ P.parts.card)
    {ε d : ℝ} (hd : 0 ≤ d)
    (hirreg : (∑ p ∈ (P.parts ×ˢ P.parts).filter
        (fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2),
        (p.1.card : ℝ) * (p.2.card : ℝ)) ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    ((arcSet G \ arcSet (cleanedDigraph G P ε d)).card : ℝ) ≤
      (d + ε + 1 / (m₀ : ℝ)) * (Fintype.card V : ℝ) ^ 2 := by
  set n : ℕ := Fintype.card V
  set k : ℕ := P.parts.card
  let del := arcSet G \ arcSet (cleanedDigraph G P ε d)
  let inPart := del.filter fun e => partOf P e.1 = partOf P e.2
  let irregArcs := del.filter fun e => ¬ IsKernelRegular (dirKernel G) ε (partOf P e.1).1 (partOf P e.2).1
  let sparseArcs := del.filter fun e => dirDensity G (partOf P e.1).1 (partOf P e.2).1 < d
  have hcover : del ⊆ inPart ∪ irregArcs ∪ sparseArcs := by
    intro e he
    have heG : G.adj e.1 e.2 := mem_arcSet.1 (Finset.mem_sdiff.1 he).1
    have hnc : ¬ (cleanedDigraph G P ε d).adj e.1 e.2 := by
      intro hc; exact (Finset.mem_sdiff.1 he).2 (mem_arcSet.2 hc)
    have hnr : ¬ (reducedDigraph G P ε d).adj (partOf P e.1) (partOf P e.2) :=
      fun hr => hnc ⟨heG, hr⟩
    simp only [reducedDigraph, not_and_or, not_ne_iff, not_le] at hnr
    rcases hnr with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, h1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, h3⟩)
  have hdel_le : (del.card : ℝ) ≤ (inPart.card : ℝ) + (irregArcs.card : ℝ) + (sparseArcs.card : ℝ) := by
    have h1 : del.card ≤ inPart.card + irregArcs.card + sparseArcs.card :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  -- Bound 1: internal arcs `≤ n² / m₀` (sharp via looplessness `|A| - 1 ≤ n / k`)
  have hin_le : (inPart.card : ℝ) ≤ (1 / (m₀ : ℝ)) * (n : ℝ) ^ 2 := by
    have hsub : inPart ⊆ P.parts.biUnion fun A => (A ×ˢ A).filter fun e => e.1 ≠ e.2 := by
      intro e he
      have heG : G.adj e.1 e.2 := mem_arcSet.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 he).1).1
      have hpeq : partOf P e.1 = partOf P e.2 := (Finset.mem_filter.1 he).2
      refine Finset.mem_biUnion.2 ⟨(partOf P e.1).1, (partOf P e.1).2,
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_partOf P e.1, ?_⟩,
          fun h => G.loopless e.1 (h ▸ heG)⟩⟩
      rw [hpeq]; exact mem_partOf P e.2
    have hcard_off : ∀ A ∈ P.parts, ((A ×ˢ A).filter fun e => e.1 ≠ e.2).card ≤ A.card * (n / k) := by
      intro A hAP
      have hle : A.card ≤ n / k + 1 := by
        have := hEq.card_part_le_average_add_one hAP
        simpa [Finset.card_univ, n, k] using this
      have hoff : ((A ×ˢ A).filter fun e => e.1 ≠ e.2).card = A.card * (A.card - 1) := by
        have h1 : (A ×ˢ A).filter (fun e => e.1 ≠ e.2) =
            A.biUnion fun u => (A.erase u).image (fun v => (u, v)) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hu, hv⟩, hne⟩
            exact ⟨u, hu, v, ⟨hne.symm, hv⟩, rfl, rfl⟩
          · rintro ⟨u', hu', v', ⟨hne, hv'⟩, rfl, rfl⟩
            exact ⟨⟨hu', hv'⟩, hne.symm⟩
        rw [h1, Finset.card_biUnion]
        · have h2 : ∀ u ∈ A, ((A.erase u).image (fun v => (u, v))).card = A.card - 1 := by
            intro u hu
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              Finset.card_erase_of_mem hu]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
        · intro u₁ _ u₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.1 hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      rw [hoff]
      exact Nat.mul_le_mul_left A.card (Nat.sub_le_of_le_add hle)
    have hnat : inPart.card ≤ n * (n / k) := by
      calc
        inPart.card ≤ (P.parts.biUnion fun A => (A ×ˢ A).filter fun e => e.1 ≠ e.2).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ A ∈ P.parts, ((A ×ˢ A).filter fun e => e.1 ≠ e.2).card := Finset.card_biUnion_le
        _ ≤ ∑ A ∈ P.parts, A.card * (n / k) := Finset.sum_le_sum hcard_off
        _ = (∑ A ∈ P.parts, A.card) * (n / k) := (Finset.sum_mul _ _ _).symm
        _ = n * (n / k) := by rw [P.sum_card_parts, Finset.card_univ]
    have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (m₀ : ℝ) := by
      have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
      rw [le_div_iff₀ hm0_pos]
      have hnat2 : (n / k) * m₀ ≤ n := by
        calc
          (n / k) * m₀ ≤ (n / k) * k := Nat.mul_le_mul_left _ hk
          _ ≤ n := Nat.div_mul_le_self n k
      exact_mod_cast hnat2
    have hcast : (inPart.card : ℝ) ≤ (n : ℝ) * ((n / k : ℕ) : ℝ) := by exact_mod_cast hnat
    calc
      (inPart.card : ℝ) ≤ (n : ℝ) * ((n / k : ℕ) : ℝ) := hcast
      _ ≤ (n : ℝ) * ((n : ℝ) / (m₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)
      _ = (1 / (m₀ : ℝ)) * (n : ℝ) ^ 2 := by ring
  -- Bound 2: irregular-pair arcs `≤ ε n²`
  have hirreg_le : (irregArcs.card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    let irregPairs := (P.parts ×ˢ P.parts).filter fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2
    have hsub : irregArcs ⊆ irregPairs.biUnion fun p => p.1 ×ˢ p.2 := by
      intro e he
      have hnr : ¬ IsKernelRegular (dirKernel G) ε (partOf P e.1).1 (partOf P e.2).1 :=
        (Finset.mem_filter.1 he).2
      exact Finset.mem_biUnion.2 ⟨((partOf P e.1).1, (partOf P e.2).1),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(partOf P e.1).2, (partOf P e.2).2⟩, hnr⟩,
        Finset.mem_product.2 ⟨mem_partOf P e.1, mem_partOf P e.2⟩⟩
    have hnat : irregArcs.card ≤ ∑ p ∈ irregPairs, p.1.card * p.2.card := by
      calc
        irregArcs.card ≤ (irregPairs.biUnion fun p => p.1 ×ˢ p.2).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ irregPairs, (p.1 ×ˢ p.2).card := Finset.card_biUnion_le
        _ = ∑ p ∈ irregPairs, p.1.card * p.2.card :=
            Finset.sum_congr rfl fun _ _ => Finset.card_product _ _
    have hcast : (irregArcs.card : ℝ) ≤ ∑ p ∈ irregPairs, (p.1.card : ℝ) * (p.2.card : ℝ) := by
      exact_mod_cast hnat
    exact hcast.trans hirreg
  -- Bound 3: sparse-pair arcs `≤ d n²`
  have hsparse_le : (sparseArcs.card : ℝ) ≤ d * (n : ℝ) ^ 2 := by
    let sparsePairs := (P.parts ×ˢ P.parts).filter fun p => dirDensity G p.1 p.2 < d
    have hsub : sparseArcs ⊆ sparsePairs.biUnion fun p => (p.1 ×ˢ p.2).filter fun e => G.adj e.1 e.2 := by
      intro e he
      have heG : G.adj e.1 e.2 := mem_arcSet.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 he).1).1
      have hsp : dirDensity G (partOf P e.1).1 (partOf P e.2).1 < d := (Finset.mem_filter.1 he).2
      exact Finset.mem_biUnion.2 ⟨((partOf P e.1).1, (partOf P e.2).1),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(partOf P e.1).2, (partOf P e.2).2⟩, hsp⟩,
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_partOf P e.1, mem_partOf P e.2⟩, heG⟩⟩
    have hcard_le : (sparseArcs.card : ℝ) ≤
        ∑ p ∈ sparsePairs, (((p.1 ×ˢ p.2).filter fun e => G.adj e.1 e.2).card : ℝ) := by
      have hnat : sparseArcs.card ≤
          ∑ p ∈ sparsePairs, ((p.1 ×ˢ p.2).filter fun e => G.adj e.1 e.2).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hsum_parts : ∑ A ∈ P.parts, (A.card : ℝ) = (n : ℝ) := by
      rw [← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
    calc
      (sparseArcs.card : ℝ)
        ≤ ∑ p ∈ sparsePairs, kernelSum (dirKernel G) p.1 p.2 := by
            simpa only [← dirKernelSum_eq_card_arcs] using hcard_le
      _ ≤ ∑ p ∈ sparsePairs, d * ((p.1.card : ℝ) * (p.2.card : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlt : dirDensity G p.1 p.2 < d := (Finset.mem_filter.1 hp).2
            rw [← mul_kernelDensity_eq_kernelSum]
            have hmul : ((p.1.card : ℝ) * (p.2.card : ℝ)) * dirDensity G p.1 p.2 ≤
                ((p.1.card : ℝ) * (p.2.card : ℝ)) * d :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
            unfold dirDensity at hmul
            linarith
      _ ≤ ∑ p ∈ P.parts ×ˢ P.parts, d * ((p.1.card : ℝ) * (p.2.card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
      _ = d * (∑ A ∈ P.parts, ∑ B ∈ P.parts, (A.card : ℝ) * (B.card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_product]
      _ = d * (n : ℝ) ^ 2 := by
            rw [← Finset.sum_mul_sum, hsum_parts]; ring
  linarith

/-- **Cluster Out-Degree Preservation under Cleaning:**
If `G` has minimum out-degree `≥ α * n` and `P` is an equipartition with `k ≥ m₀ ≥ 1` parts and
weighted irregular-pair mass `≤ ε n²`, then for ANY tolerance `γ > 0`:
1. The total vertex mass of clusters `A ∈ P.parts` having irregular out-mass `> γ * n` is at most
   `(ε / γ) * n`;
2. Every remaining (good) cluster `A` satisfies the exact weighted out-degree lower bound
   `∑_{B : R.adj A B} |B| ≥ (α - d - γ - 1 / m₀) * n`. -/
theorem reducedDigraph_good_clusters_outDeg [Fintype V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (hEq : P.IsEquipartition) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hk : m₀ ≤ P.parts.card)
    {α ε d γ : ℝ} (hd : 0 ≤ d) (hγ : 0 < γ)
    (hminDeg : ∀ v : V, α * (Fintype.card V : ℝ) ≤ (degOut G v : ℝ))
    (hirreg : (∑ p ∈ (P.parts ×ˢ P.parts).filter
        (fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2),
        (p.1.card : ℝ) * (p.2.card : ℝ)) ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    let irregOutMass (A : Finset V) : ℝ :=
      ∑ B ∈ P.parts.filter (fun B => ¬ IsKernelRegular (dirKernel G) ε A B), (B.card : ℝ)
    let badClusters := P.parts.filter fun A => γ * (Fintype.card V : ℝ) < irregOutMass A
    (∑ A ∈ badClusters, (A.card : ℝ)) ≤ (ε / γ) * (Fintype.card V : ℝ) ∧
    ∀ A : {X : Finset V // X ∈ P.parts}, A.1 ∉ badClusters →
      (α - d - γ - 1 / (m₀ : ℝ)) * (Fintype.card V : ℝ) ≤
        ∑ B ∈ Finset.univ.filter (fun B : {X : Finset V // X ∈ P.parts} =>
          (reducedDigraph G P ε d).adj A B), (B.1.card : ℝ) := by
  intro irregOutMass badClusters
  set n : ℕ := Fintype.card V
  set k : ℕ := P.parts.card
  have hsum_parts : ∑ B ∈ P.parts, (B.card : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_sum, P.sum_card_parts, Finset.card_univ]
  -- Part 1: Markov bound on bad clusters
  have hbad_le : (∑ A ∈ badClusters, (A.card : ℝ)) ≤ (ε / γ) * (n : ℝ) := by
    by_cases hn0 : n = 0
    · have h0 : ∑ A ∈ badClusters, (A.card : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro A hA
        have hsub : A ⊆ (Finset.univ : Finset V) := Finset.subset_univ A
        have hle : A.card ≤ n := by simpa [Finset.card_univ] using Finset.card_le_card hsub
        have : A.card = 0 := by omega
        simp [this]
      rw [h0, hn0]; simp
    · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hsum_irreg : ∑ A ∈ P.parts, (A.card : ℝ) * irregOutMass A =
          ∑ p ∈ (P.parts ×ˢ P.parts).filter
            (fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2),
            (p.1.card : ℝ) * (p.2.card : ℝ) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun A _ => ?_
        dsimp only [irregOutMass]
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        split_ifs <;> ring
      have hmarkov : γ * (n : ℝ) * (∑ A ∈ badClusters, (A.card : ℝ)) ≤ ε * (n : ℝ) ^ 2 := by
        calc
          γ * (n : ℝ) * (∑ A ∈ badClusters, (A.card : ℝ))
            = ∑ A ∈ badClusters, (A.card : ℝ) * (γ * (n : ℝ)) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by ring
          _ ≤ ∑ A ∈ badClusters, (A.card : ℝ) * irregOutMass A :=
                Finset.sum_le_sum fun A hA =>
                  mul_le_mul_of_nonneg_left (le_of_lt (Finset.mem_filter.1 hA).2) (Nat.cast_nonneg _)
          _ ≤ ∑ A ∈ P.parts, (A.card : ℝ) * irregOutMass A :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun A _ _ => mul_nonneg (Nat.cast_nonneg _)
                    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = ∑ p ∈ (P.parts ×ˢ P.parts).filter
                (fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2),
                (p.1.card : ℝ) * (p.2.card : ℝ) := hsum_irreg
          _ ≤ ε * (n : ℝ) ^ 2 := hirreg
      have h1 : γ * (∑ A ∈ badClusters, (A.card : ℝ)) ≤ ε * (n : ℝ) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
      linarith
  refine ⟨hbad_le, ?_⟩
  -- Part 2: Out-degree preservation for every good cluster `A`
  intro A hAgood
  have hApos : (0 : ℝ) < (A.1.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (P.nonempty_of_mem_parts A.2)
  have hAirreg : irregOutMass A.1 ≤ γ * (n : ℝ) := by
    by_contra hgt
    push Not at hgt
    exact hAgood (Finset.mem_filter.2 ⟨A.2, hgt⟩)
  -- Total arcs leaving `A.1` in `G` is `∑_{B ∈ P.parts} kernelSum (dirKernel G) A.1 B ≥ α * n * |A.1|`
  have htot_eq : ∑ B ∈ P.parts, kernelSum (dirKernel G) A.1 B = ∑ a ∈ A.1, (degOut G a : ℝ) := by
    rw [← kernelSum_biUnion_right (dirKernel G) A.1 P.parts P.supIndep.pairwiseDisjoint]
    have huniv : P.parts.biUnion id = (Finset.univ : Finset V) := by
      rw [← Finset.sup_eq_biUnion, P.sup_parts]
    rw [huniv, dirKernelSum_eq_sum_outDeg]
    rfl
  have htot_ge : α * (n : ℝ) * (A.1.card : ℝ) ≤ ∑ B ∈ P.parts, kernelSum (dirKernel G) A.1 B := by
    rw [htot_eq]
    calc
      α * (n : ℝ) * (A.1.card : ℝ)
        = ∑ _a ∈ A.1, α * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ A.1, (degOut G a : ℝ) := Finset.sum_le_sum fun a _ => hminDeg a
  -- Upper bound each `B ∈ P.parts`
  have hterm_le : ∀ B ∈ P.parts,
      kernelSum (dirKernel G) A.1 B ≤
        (if B = A.1 then (A.1.card : ℝ) * ((n / k : ℕ) : ℝ) else 0) +
        (if ¬ IsKernelRegular (dirKernel G) ε A.1 B then (A.1.card : ℝ) * (B.card : ℝ) else 0) +
        d * ((A.1.card : ℝ) * (B.card : ℝ)) +
        (if B ≠ A.1 ∧ IsKernelRegular (dirKernel G) ε A.1 B ∧ d ≤ dirDensity G A.1 B
          then (A.1.card : ℝ) * (B.card : ℝ) else 0) := by
    intro B hBP
    by_cases hBA : B = A.1
    · subst hBA
      have hcard_le : A.1.card ≤ n / k + 1 := by
        have := hEq.card_part_le_average_add_one A.2
        simpa [Finset.card_univ, n, k] using this
      have hks : kernelSum (dirKernel G) A.1 A.1 ≤ (A.1.card : ℝ) * ((n / k : ℕ) : ℝ) := by
        rw [dirKernelSum_eq_sum_outDeg]
        have hpt : ∀ a ∈ A.1, ((A.1.filter fun b => G.adj a b).card : ℝ) ≤ ((n / k : ℕ) : ℝ) := by
          intro a ha
          have hsub : A.1.filter (fun b => G.adj a b) ⊆ A.1.erase a := by
            intro b hb
            exact Finset.mem_erase.2
              ⟨fun hba => G.loopless a (hba ▸ (Finset.mem_filter.1 hb).2),
                (Finset.mem_filter.1 hb).1⟩
          have hnat : (A.1.filter fun b => G.adj a b).card ≤ n / k :=
            ((Finset.card_le_card hsub).trans (le_of_eq (Finset.card_erase_of_mem ha))).trans
              (Nat.sub_le_of_le_add hcard_le)
          exact_mod_cast hnat
        calc
          ∑ a ∈ A.1, ((A.1.filter fun b => G.adj a b).card : ℝ)
            ≤ ∑ _a ∈ A.1, ((n / k : ℕ) : ℝ) := Finset.sum_le_sum hpt
          _ = (A.1.card : ℝ) * ((n / k : ℕ) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
      have hnn1 : 0 ≤ if ¬ IsKernelRegular (dirKernel G) ε A.1 A.1
          then (A.1.card : ℝ) * (A.1.card : ℝ) else 0 := by split_ifs <;> positivity
      have hnn2 : 0 ≤ d * ((A.1.card : ℝ) * (A.1.card : ℝ)) := by positivity
      linarith
    · by_cases hreg : IsKernelRegular (dirKernel G) ε A.1 B
      · by_cases hdens : d ≤ dirDensity G A.1 B
        · have hle := kernelSum_le_card_mul (dirKernel_isBounded G) A.1 B
          simp only [hBA, hreg, hdens, ↓reduceIte, not_true_eq_false, ne_eq, not_false_eq_true,
            and_self, zero_add]
          have hnn : 0 ≤ d * ((A.1.card : ℝ) * (B.card : ℝ)) := by positivity
          linarith
        · push Not at hdens
          have hle : kernelSum (dirKernel G) A.1 B ≤ d * ((A.1.card : ℝ) * (B.card : ℝ)) := by
            rw [← mul_kernelDensity_eq_kernelSum]
            have h1 := mul_le_mul_of_nonneg_left (le_of_lt hdens)
              (show (0 : ℝ) ≤ (A.1.card : ℝ) * (B.card : ℝ) by positivity)
            unfold dirDensity at h1
            linarith
          simp only [hBA, hreg, ↓reduceIte, not_true_eq_false, ne_eq, not_false_eq_true,
            true_and, zero_add, not_le.2 hdens, add_zero]
          exact hle
      · have hle := kernelSum_le_card_mul (dirKernel_isBounded G) A.1 B
        simp only [hBA, hreg, ↓reduceIte, not_false_eq_true, ne_eq, false_and, and_false,
          zero_add, add_zero]
        have hnn : 0 ≤ d * ((A.1.card : ℝ) * (B.card : ℝ)) := by positivity
        linarith
  have hsum_ub := Finset.sum_le_sum hterm_le
  simp_rw [Finset.sum_add_distrib] at hsum_ub
  have hterm1 : ∑ B ∈ P.parts, (if B = A.1 then (A.1.card : ℝ) * ((n / k : ℕ) : ℝ) else 0) =
      (A.1.card : ℝ) * ((n / k : ℕ) : ℝ) := by
    simp [A.2]
  have hterm2 : ∑ B ∈ P.parts,
      (if ¬ IsKernelRegular (dirKernel G) ε A.1 B then (A.1.card : ℝ) * (B.card : ℝ) else 0) =
      (A.1.card : ℝ) * irregOutMass A.1 := by
    dsimp only [irregOutMass]
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> ring
  have hterm3 : ∑ B ∈ P.parts, d * ((A.1.card : ℝ) * (B.card : ℝ)) =
      (A.1.card : ℝ) * (d * (n : ℝ)) := by
    calc
      ∑ B ∈ P.parts, d * ((A.1.card : ℝ) * (B.card : ℝ))
        = d * (A.1.card : ℝ) * ∑ B ∈ P.parts, (B.card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => by ring
      _ = (A.1.card : ℝ) * (d * (n : ℝ)) := by rw [hsum_parts]; ring
  have hterm4 : ∑ B ∈ P.parts,
      (if B ≠ A.1 ∧ IsKernelRegular (dirKernel G) ε A.1 B ∧ d ≤ dirDensity G A.1 B
        then (A.1.card : ℝ) * (B.card : ℝ) else 0) =
      (A.1.card : ℝ) *
        ∑ B ∈ Finset.univ.filter (fun B : {X : Finset V // X ∈ P.parts} =>
          (reducedDigraph G P ε d).adj A B), (B.1.card : ℝ) := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_coe_sort P.parts]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hiff : (B.1 ≠ A.1 ∧ IsKernelRegular (dirKernel G) ε A.1 B.1 ∧ d ≤ dirDensity G A.1 B.1) ↔
        (reducedDigraph G P ε d).adj A B := by
      simp only [reducedDigraph, ne_eq, Subtype.ext_iff, eq_comm]
    by_cases h1 : (reducedDigraph G P ε d).adj A B
    · rw [ite_eq_left (hiff.2 h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 (hiff.1 h)), ite_eq_right h1, mul_zero]
  rw [hterm1, hterm2, hterm3, hterm4] at hsum_ub
  have hdiv : ((n / k : ℕ) : ℝ) ≤ (1 / (m₀ : ℝ)) * (n : ℝ) := by
    have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    rw [one_div_mul_eq_div, le_div_iff₀ hm0_pos]
    have hnat : (n / k) * m₀ ≤ n :=
      (Nat.mul_le_mul_left _ hk).trans (Nat.div_mul_le_self n k)
    exact_mod_cast hnat
  nlinarith

end PartitionEnergy

end MultiChannelRegularity

/-! ## Section 2: One-Step Typicality, All-`q` Directed Cycle Counting & Removal Lemmas, & `FlagSOS` Bridge -/

section DirectedCycleCountingAndRemoval

variable {V : Type*}

/-- Weighted kernel out-degree `∑_{b ∈ B} K a b` of a vertex `a` into `B`. -/
noncomputable def kernelDeg (K : V → V → ℝ) (B : Finset V) (a : V) : ℝ :=
  ∑ b ∈ B, K a b

/-- **One-Step Typicality Lemma (Lower Tail):**
In any `ε`-regular pair `(A, B)` for a `[0, 1]`-bounded kernel `K` (`ε > 0`), at most `ε |A|`
vertices `a ∈ A` have kernel degree into `B` strictly below `(d_K(A, B) - ε) |B|`. -/
theorem regular_typical_degree_low {K : V → V → ℝ} (_hK : IsBoundedKernel K)
    {ε : ℝ} (hε : 0 < ε) {A B : Finset V} (hreg : IsKernelRegular K ε A B) :
    ((A.filter fun a => kernelDeg K B a < (kernelDensity K A B - ε) * (B.card : ℝ)).card : ℝ) ≤
      ε * (A.card : ℝ) := by
  let S := A.filter fun a => kernelDeg K B a < (kernelDensity K A B - ε) * (B.card : ℝ)
  by_cases hε1 : 1 < ε
  · have hle : (S.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · push Not at hε1
    by_cases hB : B = ∅
    · subst hB
      have hS0 : S = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _ hlt
        simp [kernelDeg] at hlt
      change (S.card : ℝ) ≤ ε * (A.card : ℝ)
      rw [hS0, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_contra hgt
      push Not at hgt
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hB)
      have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt (by positivity) hgt
      have hSne : S.Nonempty := Finset.card_pos.1 (by exact_mod_cast hSpos)
      have hBsz : ε * (B.card : ℝ) ≤ (B.card : ℝ) := by nlinarith
      have hdev := hreg S (Finset.filter_subset _ _) B (Finset.Subset.refl _) (le_of_lt hgt) hBsz
      have hsum_lt : kernelSum K S B < (kernelDensity K A B - ε) * ((S.card : ℝ) * (B.card : ℝ)) := by
        unfold kernelSum
        calc
          ∑ a ∈ S, ∑ b ∈ B, K a b
            < ∑ _a ∈ S, (kernelDensity K A B - ε) * (B.card : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hSne fun a ha => (Finset.mem_filter.1 ha).2
          _ = (kernelDensity K A B - ε) * ((S.card : ℝ) * (B.card : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hdens_lt : kernelDensity K S B < kernelDensity K A B - ε := by
        unfold kernelDensity
        rw [div_lt_iff₀ (mul_pos hSpos hBpos)]
        exact hsum_lt
      have hlow := (abs_le.1 hdev).1
      linarith

/-- **One-Step Typicality Lemma (Upper Tail):**
In any `ε`-regular pair `(A, B)` for a `[0, 1]`-bounded kernel `K` (`ε > 0`), at most `ε |A|`
vertices `a ∈ A` have kernel degree into `B` strictly above `(d_K(A, B) + ε) |B|`. -/
theorem regular_typical_degree_high {K : V → V → ℝ} (_hK : IsBoundedKernel K)
    {ε : ℝ} (hε : 0 < ε) {A B : Finset V} (hreg : IsKernelRegular K ε A B) :
    ((A.filter fun a => (kernelDensity K A B + ε) * (B.card : ℝ) < kernelDeg K B a).card : ℝ) ≤
      ε * (A.card : ℝ) := by
  let S := A.filter fun a => (kernelDensity K A B + ε) * (B.card : ℝ) < kernelDeg K B a
  by_cases hε1 : 1 < ε
  · have hle : (S.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · push Not at hε1
    by_cases hB : B = ∅
    · subst hB
      have hS0 : S = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _ hlt
        simp [kernelDeg] at hlt
      change (S.card : ℝ) ≤ ε * (A.card : ℝ)
      rw [hS0, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_contra hgt
      push Not at hgt
      have hBpos : (0 : ℝ) < (B.card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hB)
      have hSpos : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_lt (by positivity) hgt
      have hSne : S.Nonempty := Finset.card_pos.1 (by exact_mod_cast hSpos)
      have hBsz : ε * (B.card : ℝ) ≤ (B.card : ℝ) := by nlinarith
      have hdev := hreg S (Finset.filter_subset _ _) B (Finset.Subset.refl _) (le_of_lt hgt) hBsz
      have hsum_gt : (kernelDensity K A B + ε) * ((S.card : ℝ) * (B.card : ℝ)) < kernelSum K S B := by
        unfold kernelSum
        calc
          (kernelDensity K A B + ε) * ((S.card : ℝ) * (B.card : ℝ))
            = ∑ _a ∈ S, (kernelDensity K A B + ε) * (B.card : ℝ) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ < ∑ a ∈ S, ∑ b ∈ B, K a b :=
              Finset.sum_lt_sum_of_nonempty hSne fun a ha => (Finset.mem_filter.1 ha).2
      have hdens_gt : kernelDensity K A B + ε < kernelDensity K S B := by
        unfold kernelDensity
        rw [lt_div_iff₀ (mul_pos hSpos hBpos)]
        exact hsum_gt
      have hhi := (abs_le.1 hdev).2
      linarith

/-- Digraph specialization of `regular_typical_degree_low` for forward out-degrees. -/
theorem dirRegular_typical_outDeg (G : Digraph V) {ε d : ℝ} (hε : 0 < ε)
    {A B : Finset V} (hreg : IsKernelRegular (dirKernel G) ε A B)
    (hd : d ≤ dirDensity G A B) :
    ((A.filter fun a => ((B.filter fun b => G.adj a b).card : ℝ) < (d - ε) * (B.card : ℝ)).card : ℝ) ≤
      ε * (A.card : ℝ) := by
  have hdeg : ∀ a : V, ((B.filter fun b => G.adj a b).card : ℝ) = kernelDeg (dirKernel G) B a := by
    intro a
    unfold kernelDeg dirKernel
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have hsub :
      (A.filter fun a => ((B.filter fun b => G.adj a b).card : ℝ) < (d - ε) * (B.card : ℝ)) ⊆
      (A.filter fun a => kernelDeg (dirKernel G) B a < (dirDensity G A B - ε) * (B.card : ℝ)) := by
    intro a ha
    rcases Finset.mem_filter.1 ha with ⟨haA, hlt⟩
    refine Finset.mem_filter.2 ⟨haA, ?_⟩
    rw [← hdeg a]
    have hmul : (d - ε) * (B.card : ℝ) ≤ (dirDensity G A B - ε) * (B.card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hle : ((A.filter fun a =>
        ((B.filter fun b => G.adj a b).card : ℝ) < (d - ε) * (B.card : ℝ)).card : ℝ) ≤
      ((A.filter fun a =>
        kernelDeg (dirKernel G) B a < (dirDensity G A B - ε) * (B.card : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hle.trans (regular_typical_degree_low (dirKernel_isBounded G) hε hreg)

/-- Digraph specialization of `regular_typical_degree_low` for backward in-degrees. -/
theorem dirRegular_typical_inDeg (G : Digraph V) {ε d : ℝ} (hε : 0 < ε)
    {A B : Finset V} (hreg : IsKernelRegular (dirKernel G) ε A B)
    (hd : d ≤ dirDensity G A B) :
    ((B.filter fun b => ((A.filter fun a => G.adj a b).card : ℝ) < (d - ε) * (A.card : ℝ)).card : ℝ) ≤
      ε * (B.card : ℝ) := by
  have hreg_op : IsKernelRegular (dirKernel G.op) ε B A :=
    (isKernelRegular_op_iff G ε B A).2 hreg
  have hd_op : d ≤ dirDensity G.op B A := by rwa [kernelDensity_op]
  exact dirRegular_typical_outDeg G.op hε hreg_op hd_op

/-! ### Directed Cycle Tuples & All-`q` Regular Chain Walk / Cycle Counting -/

/-- Cyclic successor `i ↦ (i + 1) mod q` on `Fin q`. -/
def cycNext {q : ℕ} (i : Fin q) : Fin q :=
  ⟨(i.val + 1) % q, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- A closed directed walk of length `q` represented as `f : Fin q → V`. -/
def IsDirCycleWalk (G : Digraph V) (q : ℕ) (f : Fin q → V) : Prop :=
  ∀ i : Fin q, G.adj (f i) (f (cycNext i))

/-- A simple (vertex-injective) directed `q`-cycle represented as `f : Fin q ↪ V`. -/
def IsSimpleDirCycle (G : Digraph V) (q : ℕ) (f : Fin q ↪ V) : Prop :=
  ∀ i : Fin q, G.adj (f i) (f (cycNext i))

/-- Total count of closed directed `q`-walks in `G`. -/
noncomputable def dirCycleWalkCount [Fintype V] (G : Digraph V) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin q → V => IsDirCycleWalk G q f).card

/-- Total count of labeled simple directed `q`-cycles in `G`. -/
noncomputable def simpleDirCycleCount [Fintype V] (G : Digraph V) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin q ↪ V => IsSimpleDirCycle G q f).card

lemma hasCycleOfLen_iff_exists_dirCycleWalk {G : Digraph V} {q : ℕ} (hq : 1 ≤ q) :
    HasCycleOfLen G q ↔ ∃ f : Fin q → V, IsDirCycleWalk G q f := by
  constructor
  · rintro ⟨v₀, hcyc⟩
    have hex : ∀ k : ℕ, ∀ u w : V, ReachIn G k u w →
        ∃ g : ℕ → V, g 0 = u ∧ g k = w ∧ ∀ j < k, G.adj (g j) (g (j + 1)) := by
      intro k
      induction k with
      | zero => intro u w h; exact ⟨fun _ => u, rfl, h, fun _ hj => by omega⟩
      | succ k ih =>
        intro u w ⟨z, huz, hzw⟩
        obtain ⟨g', hg0, hgk, hstep⟩ := ih z w hzw
        refine ⟨fun j => if j = 0 then u else g' (j - 1), by simp, by simp [hgk], ?_⟩
        intro j hj
        cases j with
        | zero => simpa [hg0] using huz
        | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          exact hstep j' (by omega)
    obtain ⟨g, hg0, hgq, hstep⟩ := hex q v₀ v₀ hcyc
    refine ⟨fun i => g i.val, fun i => ?_⟩
    by_cases hlast : i.val + 1 = q
    · have hmod : (i.val + 1) % q = 0 := by rw [hlast, Nat.mod_self]
      have hgi := hstep i.val i.isLt
      rw [hlast, hgq, ← hg0] at hgi
      simpa [cycNext, hmod] using hgi
    · have hlt : i.val + 1 < q := by omega
      have hmod : (i.val + 1) % q = i.val + 1 := Nat.mod_eq_of_lt hlt
      simpa [cycNext, hmod] using hstep i.val i.isLt
  · rintro ⟨f, hf⟩
    have hreach : ∀ t : ℕ, t ≤ q →
        ReachIn G t (f ⟨0, hq⟩) (f ⟨t % q, Nat.mod_lt _ hq⟩) := by
      intro t
      induction t with
      | zero => intro _; simp [ReachIn]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hlt : t < q := by omega
        have hmod : t % q = t := Nat.mod_eq_of_lt hlt
        have hstep := hf ⟨t, hlt⟩
        have h1 : ReachIn G 1 (f ⟨t, hlt⟩) (f ⟨(t + 1) % q, Nat.mod_lt _ hq⟩) :=
          ⟨_, hstep, rfl⟩
        have hprev' : ReachIn G t (f ⟨0, hq⟩) (f ⟨t, hlt⟩) := by
          convert hprev using 2
          exact Fin.ext hmod.symm
        exact reachIn_trans hprev' h1
    have h0 := hreach q le_rfl
    have h0' : ReachIn G q (f ⟨0, hq⟩) (f ⟨0, hq⟩) := by
      convert h0 using 2
      exact Fin.ext (Nat.mod_self q).symm
    exact ⟨f ⟨0, hq⟩, h0'⟩

/-- Directed walks of length `r` through `W : Fin (r + 1) → Finset V` starting in `A` and ending
in `B`. -/
noncomputable def regularChainWalks [Fintype V] [DecidableEq V] (G : Digraph V) {r : ℕ}
    (W : Fin (r + 1) → Finset V) (A B : Finset V) : Finset (Fin (r + 1) → V) :=
  Finset.univ.filter fun f =>
    f 0 ∈ A ∧ f (Fin.last r) ∈ B ∧ (∀ j, f j ∈ W j) ∧
      ∀ j : Fin r, G.adj (f j.castSucc) (f j.succ)

/-- **Regular Chain Walk Counting Lemma (Induction on length `r ≥ 1`):**
Along any `ε`-regular chain `(W₀, ..., W_r)` of pairwise density `≥ d` (`0 < ε`, `2ε ≤ d`),
for any `A ⊆ W₀` with `|A| ≥ (d - ε)|W₀|` and `B ⊆ W_r` with `|B| ≥ (d - ε)|W_r|`, the number
of directed walks from `A` to `B` through `W` is at least
`(d - 2ε)^(r - 1) * (d - ε)^2 * (∏_{j : Fin r} |W_j|) * |B|`. -/
lemma regular_chain_walk_count [Fintype V] [DecidableEq V] (G : Digraph V)
    {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε ≤ d) :
    ∀ (r : ℕ), 1 ≤ r →
      ∀ (W : Fin (r + 1) → Finset V) (A B : Finset V),
        A ⊆ W 0 → B ⊆ W (Fin.last r) →
        (d - ε) * ((W 0).card : ℝ) ≤ (A.card : ℝ) →
        (d - ε) * ((W (Fin.last r)).card : ℝ) ≤ (B.card : ℝ) →
        (∀ j : Fin r, IsKernelRegular (dirKernel G) ε (W j.castSucc) (W j.succ) ∧
          d ≤ dirDensity G (W j.castSucc) (W j.succ)) →
        (d - 2 * ε) ^ (r - 1) * (d - ε) ^ 2 *
          (∏ j : Fin r, ((W j.castSucc).card : ℝ)) * (B.card : ℝ) ≤
          ((regularChainWalks G W A B).card : ℝ) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ W A B hAsub hBsub hAsz hBsz hreg
    by_cases hr0 : r = 0
    · subst hr0
      -- Base case `r = 1`
      have h0reg := (hreg 0).1
      have h0dens := (hreg 0).2
      have hAeps : ε * ((W 0).card : ℝ) ≤ (A.card : ℝ) := by
        have : ε * ((W 0).card : ℝ) ≤ (d - ε) * ((W 0).card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith
      have hBeps : ε * ((W (Fin.last 1)).card : ℝ) ≤ (B.card : ℝ) := by
        have : ε * ((W (Fin.last 1)).card : ℝ) ≤ (d - ε) * ((W (Fin.last 1)).card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith
      have hdev := h0reg A hAsub B hBsub hAeps hBeps
      have hdens_AB : d - ε ≤ dirDensity G A B := by
        have hlow := (abs_le.1 hdev).1
        unfold dirDensity at h0dens ⊢
        linarith
      have harcs_ge : (d - ε) * ((A.card : ℝ) * (B.card : ℝ)) ≤
          (((A ×ˢ B).filter fun p => G.adj p.1 p.2).card : ℝ) := by
        rw [← dirKernelSum_eq_card_arcs, ← mul_kernelDensity_eq_kernelSum]
        have hmul := mul_le_mul_of_nonneg_left hdens_AB
          (show (0 : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) by positivity)
        unfold dirDensity at hmul
        linarith
      have hbij : ((A ×ˢ B).filter fun p => G.adj p.1 p.2).card ≤
          (regularChainWalks G W A B).card := by
        let emb : V × V → (Fin 2 → V) := fun p => Fin.cons p.1 (fun _ => p.2)
        have hinj : Function.Injective emb := by
          intro p₁ p₂ heq
          apply Prod.ext
          · simpa [emb] using congr_fun heq 0
          · simpa [emb] using congr_fun heq 1
        have hsub : ((A ×ˢ B).filter fun p => G.adj p.1 p.2).image emb ⊆
            regularChainWalks G W A B := by
          intro f hf
          rcases Finset.mem_image.1 hf with ⟨⟨a, b⟩, hp, rfl⟩
          rcases Finset.mem_filter.1 hp with ⟨hab, hadj⟩
          rcases Finset.mem_product.1 hab with ⟨haA, hbB⟩
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, haA, hbB, ?_, ?_⟩
          · intro j
            fin_cases j
            · exact hAsub haA
            · exact hBsub hbB
          · intro j
            fin_cases j
            exact hadj
        rw [← Finset.card_image_of_injective _ hinj]
        exact Finset.card_le_card hsub
      have hcast : (((A ×ˢ B).filter fun p => G.adj p.1 p.2).card : ℝ) ≤
          ((regularChainWalks G W A B).card : ℝ) := by exact_mod_cast hbij
      have hprod1 : (∏ j : Fin 1, ((W j.castSucc).card : ℝ)) = ((W 0).card : ℝ) := by
        simp
      rw [hprod1]
      simp only [Nat.sub_self, pow_zero, one_mul]
      have hmul2 : (d - ε) ^ 2 * ((W 0).card : ℝ) * (B.card : ℝ) ≤
          (d - ε) * ((A.card : ℝ) * (B.card : ℝ)) := by
        have h1 : (d - ε) * ((d - ε) * ((W 0).card : ℝ)) ≤ (d - ε) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hAsz (by linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) B.card)
        linarith
      linarith
    · -- Inductive step `r ≥ 1` (length `r + 1 ≥ 2`)
      have hr1 : 1 ≤ r := by omega
      let W' : Fin (r + 1) → Finset V := fun j => W j.succ
      let Aext (a : V) : Finset V := (W 1).filter fun b => G.adj a b
      let Good0 : Finset V := A.filter fun a => (d - ε) * ((W 1).card : ℝ) ≤ ((Aext a).card : ℝ)
      have hbad_sub : A \ Good0 ⊆
          (W 0).filter fun a => ((W 1).filter fun b => G.adj a b).card < (d - ε) * ((W 1).card : ℝ) := by
        intro a ha
        rcases Finset.mem_sdiff.1 ha with ⟨haA, haNG⟩
        refine Finset.mem_filter.2 ⟨hAsub haA, ?_⟩
        by_contra hge
        push Not at hge
        exact haNG (Finset.mem_filter.2 ⟨haA, hge⟩)
      have hbad_le : ((A \ Good0).card : ℝ) ≤ ε * ((W 0).card : ℝ) := by
        have h1 : ((A \ Good0).card : ℝ) ≤
            (((W 0).filter fun a =>
              ((W 1).filter fun b => G.adj a b).card < (d - ε) * ((W 1).card : ℝ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hbad_sub
        exact h1.trans (dirRegular_typical_outDeg G hε (hreg 0).1 (hreg 0).2)
      have hGood0_card : (d - 2 * ε) * ((W 0).card : ℝ) ≤ (Good0.card : ℝ) := by
        have hsp : Good0.card + (A \ Good0).card = A.card := by
          rw [add_comm]
          exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hspR : (Good0.card : ℝ) + ((A \ Good0).card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsp
        linarith
      -- Lower bound walks for each `a ∈ Good0` by IH
      have hstep_ih : ∀ a ∈ Good0,
          (d - 2 * ε) ^ (r - 1) * (d - ε) ^ 2 *
            (∏ j : Fin r, ((W' j.castSucc).card : ℝ)) * (B.card : ℝ) ≤
            ((regularChainWalks G W' (Aext a) B).card : ℝ) := by
        intro a ha
        have hAsz' : (d - ε) * ((W' 0).card : ℝ) ≤ ((Aext a).card : ℝ) := (Finset.mem_filter.1 ha).2
        have hBsz' : (d - ε) * ((W' (Fin.last r)).card : ℝ) ≤ (B.card : ℝ) := by
          simpa [W', Fin.succ_last] using hBsz
        have hBsub' : B ⊆ W' (Fin.last r) := by
          simpa [W', Fin.succ_last] using hBsub
        exact ih hr1 W' (Aext a) B (Finset.filter_subset _ _) hBsub' hAsz' hBsz'
          fun j => hreg j.succ
      -- Inject `Σ a ∈ Good0, regularChainWalks G W' (Aext a) B` into `regularChainWalks G W A B`
      let S := Good0.sigma fun a => regularChainWalks G W' (Aext a) B
      let emb : (Σ _ : V, Fin (r + 1) → V) → (Fin (r + 2) → V) := fun p => Fin.cons p.1 p.2
      have hinj : Function.Injective emb := by
        intro ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ heq
        have ha : a₁ = a₂ := by simpa [emb] using congr_fun heq 0
        subst ha
        congr 1
        funext j
        simpa [emb] using congr_fun heq j.succ
      have hsub_emb : S.image emb ⊆ regularChainWalks G W A B := by
        intro g hg
        rcases Finset.mem_image.1 hg with ⟨⟨a, f⟩, hp, rfl⟩
        rcases Finset.mem_sigma.1 hp with ⟨haG, hf⟩
        rcases Finset.mem_filter.1 hf with ⟨_, hf0, hflast, hfW, hfadj⟩
        have haA : a ∈ A := (Finset.mem_filter.1 haG).1
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · simpa [emb] using haA
        · change (Fin.cons (α := fun _ => V) a f) (Fin.last (r + 1)) ∈ B
          rw [← Fin.succ_last, Fin.cons_succ]
          exact hflast
        · intro j
          refine Fin.cases ?_ ?_ j
          · simpa [emb] using hAsub haA
          · intro j'; simpa [emb, W'] using hfW j'
        · intro j
          refine Fin.cases ?_ ?_ j
          · simpa [emb] using (Finset.mem_filter.1 hf0).2
          · intro j'; simpa [emb] using hfadj j'
      have hcard_ge : ∑ a ∈ Good0, ((regularChainWalks G W' (Aext a) B).card : ℝ) ≤
          ((regularChainWalks G W A B).card : ℝ) := by
        have hnat : ∑ a ∈ Good0, (regularChainWalks G W' (Aext a) B).card ≤
            (regularChainWalks G W A B).card := by
          rw [← Finset.card_sigma, ← Finset.card_image_of_injective S hinj]
          exact Finset.card_le_card hsub_emb
        exact_mod_cast hnat
      have hprod_split :
          ∏ j : Fin (r + 1), ((W j.castSucc).card : ℝ) =
            ((W 0).card : ℝ) * ∏ j : Fin r, ((W' j.castSucc).card : ℝ) := by
        rw [Fin.prod_univ_succ]
        rfl
      have hpow_eq : (d - 2 * ε) ^ r = (d - 2 * ε) * (d - 2 * ε) ^ (r - 1) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr_eq, pow_succ']
      calc
        (d - 2 * ε) ^ (r + 1 - 1) * (d - ε) ^ 2 *
            (∏ j : Fin (r + 1), ((W j.castSucc).card : ℝ)) * (B.card : ℝ)
          = ((d - 2 * ε) * ((W 0).card : ℝ)) *
              ((d - 2 * ε) ^ (r - 1) * (d - ε) ^ 2 *
                (∏ j : Fin r, ((W' j.castSucc).card : ℝ)) * (B.card : ℝ)) := by
              rw [Nat.add_sub_cancel, hprod_split, hpow_eq]; ring
        _ ≤ (Good0.card : ℝ) *
              ((d - 2 * ε) ^ (r - 1) * (d - ε) ^ 2 *
                (∏ j : Fin r, ((W' j.castSucc).card : ℝ)) * (B.card : ℝ)) := by
              have hnn : 0 ≤ (d - 2 * ε) ^ (r - 1) * (d - ε) ^ 2 *
                  (∏ j : Fin r, ((W' j.castSucc).card : ℝ)) * (B.card : ℝ) := by
                have h1 : 0 ≤ d - 2 * ε := by linarith
                have h3 : 0 ≤ ∏ j : Fin r, ((W' j.castSucc).card : ℝ) :=
                  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
                exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1 _) (sq_nonneg _)) h3)
                  (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_right hGood0_card hnn
        _ = ∑ _a ∈ Good0,
              ((d - 2 * ε) ^ (r - 1) * (d - ε) ^ 2 *
                (∏ j : Fin r, ((W' j.castSucc).card : ℝ)) * (B.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Good0, ((regularChainWalks G W' (Aext a) B).card : ℝ) :=
              Finset.sum_le_sum hstep_ih
        _ ≤ ((regularChainWalks G W A B).card : ℝ) := hcard_ge

/-- **All-`q` Directed Cycle Counting Lemma (Closed Walks in `∏ U_i`):**
For EVERY `q ≥ 3`, every `0 < ε` and `d` with `2 * ε ≤ d`, and any `q` vertex subsets
`U : Fin q → Finset V` (not required to be disjoint) whose consecutive pairs `(U i, U (cycNext i))`
are `ε`-regular with density `≥ d`, the number of directed `q`-cycles `f : Fin q → V` with
`∀ i, f i ∈ U i` is at least `(1 - 2ε) * (d - 2ε)^(q - 3) * (d - ε)^3 * ∏_i |U i|`. -/
theorem directed_cycle_counting_lemma [Fintype V] [DecidableEq V] (G : Digraph V)
    {q : ℕ} (hq : 3 ≤ q) {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε ≤ d)
    (U : Fin q → Finset V)
    (hreg : ∀ i : Fin q,
      IsKernelRegular (dirKernel G) ε (U i) (U (cycNext i)) ∧
      d ≤ dirDensity G (U i) (U (cycNext i))) :
    (1 - 2 * ε) * (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 * (∏ i : Fin q, ((U i).card : ℝ)) ≤
      ((Finset.univ.filter fun f : Fin q → V =>
        (∀ i : Fin q, f i ∈ U i) ∧ IsDirCycleWalk G q f).card : ℝ) := by
  let i0 : Fin q := ⟨0, by omega⟩
  let i1 : Fin q := ⟨1, by omega⟩
  let iLast : Fin q := ⟨q - 1, by omega⟩
  have hnext0 : cycNext i0 = i1 := by
    apply Fin.ext; simp [cycNext, i0, i1, Nat.mod_eq_of_lt (by omega : 1 < q)]
  have hnextLast : cycNext iLast = i0 := by
    apply Fin.ext
    simp only [cycNext, iLast, i0]
    have hqeq : q - 1 + 1 = q := by omega
    rw [hqeq, Nat.mod_self]
  let out1 (v : V) : Finset V := (U i1).filter fun b => G.adj v b
  let inLast (v : V) : Finset V := (U iLast).filter fun a => G.adj a v
  let Good0 : Finset V := (U i0).filter fun v =>
    (d - ε) * ((U i1).card : ℝ) ≤ ((out1 v).card : ℝ) ∧
    (d - ε) * ((U iLast).card : ℝ) ≤ ((inLast v).card : ℝ)
  have hGood0_card : (1 - 2 * ε) * ((U i0).card : ℝ) ≤ (Good0.card : ℝ) := by
    let badOut := (U i0).filter fun v => ((out1 v).card : ℝ) < (d - ε) * ((U i1).card : ℝ)
    let badIn := (U i0).filter fun v => ((inLast v).card : ℝ) < (d - ε) * ((U iLast).card : ℝ)
    have hsub : U i0 \ Good0 ⊆ badOut ∪ badIn := by
      intro v hv
      rcases Finset.mem_sdiff.1 hv with ⟨hv0, hvNG⟩
      simp only [Good0, Finset.mem_filter, hv0, true_and, not_and_or, not_le] at hvNG
      rcases hvNG with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv0, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv0, h2⟩)
    have hbo : (badOut.card : ℝ) ≤ ε * ((U i0).card : ℝ) := by
      have h0 := hreg i0
      rw [hnext0] at h0
      exact dirRegular_typical_outDeg G hε h0.1 h0.2
    have hbi : (badIn.card : ℝ) ≤ ε * ((U i0).card : ℝ) := by
      have hl := hreg iLast
      rw [hnextLast] at hl
      exact dirRegular_typical_inDeg G hε hl.1 hl.2
    have hdiff_le : ((U i0 \ Good0).card : ℝ) ≤ (badOut.card : ℝ) + (badIn.card : ℝ) := by
      have hnat : (U i0 \ Good0).card ≤ badOut.card + badIn.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast hnat
    have hsp : Good0.card + (U i0 \ Good0).card = (U i0).card := by
      rw [add_comm]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hspR : (Good0.card : ℝ) + ((U i0 \ Good0).card : ℝ) = ((U i0).card : ℝ) := by
      exact_mod_cast hsp
    linarith
  -- Define chain `W` of length `r = q - 2 ≥ 1`: `W j = U (j + 1)`
  let r : ℕ := q - 2
  have hr1 : 1 ≤ r := by omega
  have hrq : r + 1 = q - 1 := by omega
  let W : Fin (r + 1) → Finset V := fun j => U ⟨j.val + 1, by omega⟩
  have hW0 : W 0 = U i1 := by rfl
  have hWlast : W (Fin.last r) = U iLast := by
    dsimp only [W, iLast, Fin.last]
    congr 1; apply Fin.ext; dsimp only; omega
  have hWreg : ∀ j : Fin r,
      IsKernelRegular (dirKernel G) ε (W j.castSucc) (W j.succ) ∧
      d ≤ dirDensity G (W j.castSucc) (W j.succ) := by
    intro j
    have hnext : cycNext (⟨j.val + 1, by omega⟩ : Fin q) = ⟨j.val + 2, by omega⟩ := by
      apply Fin.ext
      simp only [cycNext]
      exact Nat.mod_eq_of_lt (by omega)
    simpa only [W, Fin.val_castSucc, Fin.val_succ, hnext] using hreg ⟨j.val + 1, by omega⟩
  -- For each `v₀ ∈ Good0`, apply `regular_chain_walk_count`
  have hper_v : ∀ v ∈ Good0,
      (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 *
        ((∏ j : Fin r, ((W j.castSucc).card : ℝ)) * ((U iLast).card : ℝ)) ≤
        ((regularChainWalks G W (out1 v) (inLast v)).card : ℝ) := by
    intro v hv
    have hv1 : (d - ε) * ((W 0).card : ℝ) ≤ ((out1 v).card : ℝ) := (Finset.mem_filter.1 hv).2.1
    have hv2 : (d - ε) * ((W (Fin.last r)).card : ℝ) ≤ ((inLast v).card : ℝ) := by
      rw [hWlast]; exact (Finset.mem_filter.1 hv).2.2
    have hcnt := regular_chain_walk_count G hε hdε r hr1 W (out1 v) (inLast v)
      (by rw [hW0]; exact Finset.filter_subset _ _)
      (by rw [hWlast]; exact Finset.filter_subset _ _)
      hv1 hv2 hWreg
    have hr3 : r - 1 = q - 3 := by omega
    rw [hr3] at hcnt
    have hnn : 0 ≤ (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 2 *
        (∏ j : Fin r, ((W j.castSucc).card : ℝ)) := by
      have h1 : 0 ≤ d - 2 * ε := by linarith
      have h3 : 0 ≤ ∏ j : Fin r, ((W j.castSucc).card : ℝ) :=
        Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      exact mul_nonneg (mul_nonneg (pow_nonneg h1 _) (sq_nonneg _)) h3
    have hmul := mul_le_mul_of_nonneg_left hv2 hnn
    rw [hWlast] at hmul
    linarith
  -- Inject `Σ v ∈ Good0, regularChainWalks G W (out1 v) (inLast v)` into `q`-cycles in `∏ U`
  let S := Good0.sigma fun v => regularChainWalks G W (out1 v) (inLast v)
  let emb : (Σ _ : V, Fin (r + 1) → V) → (Fin q → V) := fun p i =>
    if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
  have hinj : Function.Injective emb := by
    intro p₁ p₂ heq
    rcases p₁ with ⟨v₁, f₁⟩
    rcases p₂ with ⟨v₂, f₂⟩
    have hv : v₁ = v₂ := by
      have h0 := congr_fun heq i0
      dsimp only [emb, i0] at h0
      rw [dite_eq_left rfl, dite_eq_left rfl] at h0
      exact h0
    subst hv
    congr 1
    funext j
    have hj := congr_fun heq ⟨j.val + 1, by omega⟩
    dsimp only [emb] at hj
    have hne0 : ¬ (j.val + 1 = 0) := Nat.succ_ne_zero j.val
    rw [dite_eq_right hne0, dite_eq_right hne0] at hj
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin (r + 1)) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
    rwa [hfin] at hj
  have hsub_emb : S.image emb ⊆
      Finset.univ.filter fun f : Fin q → V => (∀ i : Fin q, f i ∈ U i) ∧ IsDirCycleWalk G q f := by
    intro f hf
    rcases Finset.mem_image.1 hf with ⟨⟨v, g⟩, hp, rfl⟩
    rcases Finset.mem_sigma.1 hp with ⟨hvG, hg⟩
    rcases Finset.mem_filter.1 hg with ⟨_, hg0, hglast, hgW, hgadj⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · have hieq : i = i0 := Fin.ext hi
        subst hieq
        dsimp only [emb, i0]
        rw [dite_eq_left rfl]
        exact (Finset.mem_filter.1 hvG).1
      · dsimp only [emb]
        rw [dite_eq_right hi]
        have hmem := hgW ⟨i.val - 1, by omega⟩
        dsimp only [W] at hmem
        convert hmem using 2
        apply Fin.ext; dsimp only; omega
    · intro i
      by_cases hi0 : i.val = 0
      · have hnext : cycNext i = i1 := by
          apply Fin.ext; simp [cycNext, i1, hi0, Nat.mod_eq_of_lt (by omega : 1 < q)]
        rw [hnext]
        dsimp only [emb]
        rw [dite_eq_left hi0, dite_eq_right (show ¬ (i1.val = 0) from Nat.one_ne_zero)]
        have h0eq : (⟨i1.val - 1, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp [i1])
        rw [h0eq]
        exact (Finset.mem_filter.1 hg0).2
      · by_cases hilast : i.val = q - 1
        · have hnext : cycNext i = i0 := by
            apply Fin.ext; simp only [cycNext, i0]
            have : i.val + 1 = q := by omega
            rw [this, Nat.mod_self]
          rw [hnext]
          dsimp only [emb]
          rw [dite_eq_right hi0, dite_eq_left (rfl : i0.val = 0)]
          have hidx : (⟨i.val - 1, by omega⟩ : Fin (r + 1)) = Fin.last r := by
            apply Fin.ext; dsimp only [Fin.last]; omega
          rw [hidx]
          exact (Finset.mem_filter.1 hglast).2
        · have hnext_val : (cycNext i).val = i.val + 1 := by
            simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
          have hnext_ne0 : ¬ ((cycNext i).val = 0) := by omega
          dsimp only [emb]
          rw [dite_eq_right hi0, dite_eq_right hnext_ne0]
          have hj : i.val - 1 < r := by omega
          have hstep := hgadj ⟨i.val - 1, hj⟩
          convert hstep using 2
          · apply Fin.ext; dsimp only [Fin.val_castSucc]
          · apply Fin.ext; dsimp only [Fin.val_succ]; rw [hnext_val]; omega
  have hcard_ge : ∑ v ∈ Good0, ((regularChainWalks G W (out1 v) (inLast v)).card : ℝ) ≤
      ((Finset.univ.filter fun f : Fin q → V =>
        (∀ i : Fin q, f i ∈ U i) ∧ IsDirCycleWalk G q f).card : ℝ) := by
    have hnat : ∑ v ∈ Good0, (regularChainWalks G W (out1 v) (inLast v)).card ≤
        (Finset.univ.filter fun f : Fin q → V =>
          (∀ i : Fin q, f i ∈ U i) ∧ IsDirCycleWalk G q f).card := by
      rw [← Finset.card_sigma, ← Finset.card_image_of_injective S hinj]
      exact Finset.card_le_card hsub_emb
    exact_mod_cast hnat
  -- Match product `∏ i : Fin q, |U i| = |U i0| * (∏ j : Fin r, |W j.castSucc|) * |U iLast|`
  have hprod_eq : ∏ i : Fin q, ((U i).card : ℝ) =
      ((U i0).card : ℝ) * ((∏ j : Fin r, ((W j.castSucc).card : ℝ)) * ((U iLast).card : ℝ)) := by
    have hq_eq : q = r + 1 + 1 := by omega
    let e : Fin q ≃ Fin (r + 1 + 1) := finCongr hq_eq
    rw [← Equiv.prod_comp e.symm (fun i => ((U i).card : ℝ))]
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h0 : e.symm 0 = i0 := by apply Fin.ext; rfl
    have hlast : e.symm (Fin.last r).succ = iLast := by
      apply Fin.ext; simp [e, iLast, Fin.last]; omega
    rw [h0, hlast]
    congr 1
  by_cases h12 : 1 - 2 * ε ≤ 0
  · have hlhs_le : (1 - 2 * ε) * (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 *
        (∏ i : Fin q, ((U i).card : ℝ)) ≤ 0 := by
      have h1 : 0 ≤ (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 * (∏ i : Fin q, ((U i).card : ℝ)) := by
        have hda : 0 ≤ d - 2 * ε := by linarith
        have hdb : 0 ≤ d - ε := by linarith
        have hp : 0 ≤ ∏ i : Fin q, ((U i).card : ℝ) :=
          Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        exact mul_nonneg (mul_nonneg (pow_nonneg hda _) (pow_nonneg hdb _)) hp
      nlinarith
    exact hlhs_le.trans (Nat.cast_nonneg _)
  · push Not at h12
    have hnn_inner : 0 ≤ (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 *
        ((∏ j : Fin r, ((W j.castSucc).card : ℝ)) * ((U iLast).card : ℝ)) := by
      have h1 : 0 ≤ d - 2 * ε := by linarith
      have h2 : 0 ≤ d - ε := by linarith
      have h3 : 0 ≤ ∏ j : Fin r, ((W j.castSucc).card : ℝ) :=
        Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      exact mul_nonneg (mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _))
        (mul_nonneg h3 (Nat.cast_nonneg _))
    calc
      (1 - 2 * ε) * (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 * (∏ i : Fin q, ((U i).card : ℝ))
        = ((1 - 2 * ε) * ((U i0).card : ℝ)) *
            ((d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 *
              ((∏ j : Fin r, ((W j.castSucc).card : ℝ)) * ((U iLast).card : ℝ))) := by
            rw [hprod_eq]; ring
      _ ≤ (Good0.card : ℝ) *
            ((d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 *
              ((∏ j : Fin r, ((W j.castSucc).card : ℝ)) * ((U iLast).card : ℝ))) :=
            mul_le_mul_of_nonneg_right hGood0_card hnn_inner
      _ = ∑ _v ∈ Good0,
            ((d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 *
              ((∏ j : Fin r, ((W j.castSucc).card : ℝ)) * ((U iLast).card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Good0, ((regularChainWalks G W (out1 v) (inLast v)).card : ℝ) :=
            Finset.sum_le_sum hper_v
      _ ≤ ((Finset.univ.filter fun f : Fin q → V =>
            (∀ i : Fin q, f i ∈ U i) ∧ IsDirCycleWalk G q f).card : ℝ) := hcard_ge

/-- Upper bound on non-injective tuples in a product box `∏_{i : Fin q} U i`. -/
private lemma card_noninjective_box_le [Fintype V] [DecidableEq V] {q m : ℕ} (hm : 1 ≤ m)
    (U : Fin q → Finset V) (hU : ∀ i : Fin q, m ≤ (U i).card) :
    ((Finset.univ.filter fun f : Fin q → V =>
        (∀ i : Fin q, f i ∈ U i) ∧ ¬ Function.Injective f).card : ℝ) ≤
      ((q : ℝ) ^ 2 / (m : ℝ)) * ∏ i : Fin q, ((U i).card : ℝ) := by
  let nonInj := Finset.univ.filter fun f : Fin q → V =>
    (∀ i : Fin q, f i ∈ U i) ∧ ¬ Function.Injective f
  let pairSet (p : Fin q × Fin q) : Finset (Fin q → V) :=
    if p.1 = p.2 then ∅
    else Finset.univ.filter fun f : Fin q → V => (∀ i, f i ∈ U i) ∧ f p.1 = f p.2
  have hsub : nonInj ⊆ Finset.univ.biUnion pairSet := by
    intro f hf
    rcases (Finset.mem_filter.1 hf).2 with ⟨hmem, hninj⟩
    unfold Function.Injective at hninj
    push Not at hninj
    rcases hninj with ⟨i, j, hij, hne⟩
    refine Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, ?_⟩
    simp only [pairSet, hne, ↓reduceIte]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem, hij⟩
  have hpair_card : ∀ p : Fin q × Fin q,
      (pairSet p).card * m ≤ ∏ i : Fin q, (U i).card := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · simp [pairSet, hij]
    · simp only [pairSet, hij, ↓reduceIte]
      let box := Fintype.piFinset fun k : {x : Fin q // x ≠ j} => U k.1
      let proj : (Fin q → V) → (∀ k : {x : Fin q // x ≠ j}, V) := fun f k => f k.1
      have hinj_on : Set.InjOn proj
          (Finset.univ.filter fun f : Fin q → V => (∀ k, f k ∈ U k) ∧ f i = f j) := by
        intro f₁ hf₁ f₂ hf₂ heq
        funext k
        by_cases hkj : k = j
        · subst hkj
          have h1 := (Finset.mem_filter.1 hf₁).2.2
          have h2 := (Finset.mem_filter.1 hf₂).2.2
          have hi_eq : f₁ i = f₂ i := congr_fun heq ⟨i, hij⟩
          exact h1.symm.trans (hi_eq.trans h2)
        · exact congr_fun heq ⟨k, hkj⟩
      have hmaps : ((Finset.univ.filter fun f : Fin q → V =>
          (∀ k, f k ∈ U k) ∧ f i = f j).image proj) ⊆ box := by
        intro g hg
        rcases Finset.mem_image.1 hg with ⟨f, hf, rfl⟩
        rw [Fintype.mem_piFinset]
        intro k
        exact (Finset.mem_filter.1 hf).2.1 k.1
      have hle_box : (Finset.univ.filter fun f : Fin q → V =>
          (∀ k, f k ∈ U k) ∧ f i = f j).card ≤ box.card := by
        rw [← Finset.card_image_of_injOn hinj_on]
        exact Finset.card_le_card hmaps
      have hbox_card : box.card = ∏ k ∈ Finset.univ.erase j, (U k).card := by
        rw [Fintype.card_piFinset]
        refine Finset.prod_bij (fun k _ => k.1)
          (fun k _ => Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩)
          (fun k₁ _ k₂ _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_erase.1 hk).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hprod_j : (∏ k ∈ Finset.univ.erase j, (U k).card) * (U j).card =
          ∏ k : Fin q, (U k).card := by
        rw [mul_comm]
        exact Finset.mul_prod_erase Finset.univ (fun k => (U k).card) (Finset.mem_univ j)
      calc
        (Finset.univ.filter fun f : Fin q → V => (∀ k, f k ∈ U k) ∧ f i = f j).card * m
          ≤ box.card * (U j).card := Nat.mul_le_mul hle_box (hU j)
        _ = ∏ k : Fin q, (U k).card := by rw [hbox_card, hprod_j]
  have htot_nat : nonInj.card * m ≤ q ^ 2 * ∏ i : Fin q, (U i).card := by
    calc
      nonInj.card * m
        ≤ (Finset.univ.biUnion pairSet).card * m :=
            Nat.mul_le_mul_right m (Finset.card_le_card hsub)
      _ ≤ (∑ p : Fin q × Fin q, (pairSet p).card) * m :=
            Nat.mul_le_mul_right m Finset.card_biUnion_le
      _ = ∑ p : Fin q × Fin q, (pairSet p).card * m := Finset.sum_mul _ _ _
      _ ≤ ∑ _p : Fin q × Fin q, ∏ i : Fin q, (U i).card :=
            Finset.sum_le_sum fun p _ => hpair_card p
      _ = q ^ 2 * ∏ i : Fin q, (U i).card := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, sq]
  have htotR : (nonInj.card : ℝ) * (m : ℝ) ≤ (q : ℝ) ^ 2 * ∏ i : Fin q, ((U i).card : ℝ) := by
    have h1 : ((nonInj.card * m : ℕ) : ℝ) ≤ ((q ^ 2 * ∏ i : Fin q, (U i).card : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
  exact htotR

/-- **All-`q` Simple (Vertex-Injective) Directed Cycle Counting Lemma:**
Under the hypotheses of `directed_cycle_counting_lemma`, if every `U i` has size `≥ m ≥ 1`, then
the number of simple (injective) directed `q`-cycles `f : Fin q ↪ V` in `∏ U i` is at least
`((1 - 2ε)(d - 2ε)^(q - 3)(d - ε)^3 - q² / m) * ∏_i |U i|`. -/
theorem directed_simple_cycle_counting_lemma [Fintype V] [DecidableEq V] (G : Digraph V)
    {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε ≤ d)
    (U : Fin q → Finset V) (hU : ∀ i : Fin q, m ≤ (U i).card)
    (hreg : ∀ i : Fin q,
      IsKernelRegular (dirKernel G) ε (U i) (U (cycNext i)) ∧
      d ≤ dirDensity G (U i) (U (cycNext i))) :
    ((1 - 2 * ε) * (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3 - (q : ℝ) ^ 2 / (m : ℝ)) *
        (∏ i : Fin q, ((U i).card : ℝ)) ≤
      ((Finset.univ.filter fun f : Fin q ↪ V =>
        (∀ i : Fin q, f i ∈ U i) ∧ IsSimpleDirCycle G q f).card : ℝ) := by
  let allWalks := Finset.univ.filter fun f : Fin q → V =>
    (∀ i : Fin q, f i ∈ U i) ∧ IsDirCycleWalk G q f
  let injWalks := allWalks.filter fun f => Function.Injective f
  let nonInjWalks := allWalks.filter fun f => ¬ Function.Injective f
  have hsplit : injWalks.card + nonInjWalks.card = allWalks.card :=
    Finset.card_filter_add_card_filter_not _
  have hnoninj_sub : nonInjWalks ⊆ Finset.univ.filter fun f : Fin q → V =>
      (∀ i : Fin q, f i ∈ U i) ∧ ¬ Function.Injective f := by
    intro f hf
    rcases Finset.mem_filter.1 hf with ⟨hf1, hninj⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hf1).2.1, hninj⟩
  have hnoninj_le : (nonInjWalks.card : ℝ) ≤
      ((q : ℝ) ^ 2 / (m : ℝ)) * ∏ i : Fin q, ((U i).card : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hnoninj_sub : (nonInjWalks.card : ℝ) ≤ _).trans
      (card_noninjective_box_le hm U hU)
  have hinj_eq : injWalks.card =
      (Finset.univ.filter fun f : Fin q ↪ V =>
        (∀ i : Fin q, f i ∈ U i) ∧ IsSimpleDirCycle G q f).card := by
    symm
    refine Finset.card_bij (fun f _ => (f : Fin q → V)) ?_ ?_ ?_
    · intro f hf
      rcases (Finset.mem_filter.1 hf).2 with ⟨hmem, hcyc⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem, hcyc⟩, f.injective⟩
    · intro f₁ _ f₂ _ h; ext i; exact congr_fun h i
    · intro g hg
      rcases Finset.mem_filter.1 hg with ⟨hg1, hginj⟩
      rcases (Finset.mem_filter.1 hg1).2 with ⟨hmem, hcyc⟩
      exact ⟨⟨g, hginj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem, hcyc⟩, rfl⟩
  have hcnt := directed_cycle_counting_lemma G hq hε hdε U hreg
  have hspR : (injWalks.card : ℝ) + (nonInjWalks.card : ℝ) = (allWalks.card : ℝ) := by
    exact_mod_cast hsplit
  rw [← hinj_eq]
  linarith

/-- Explicit positive cycle-counting constant `(1 - 2ε)(d - 2ε)^(q - 3)(d - ε)^3`. -/
noncomputable def cycleCountConst (q : ℕ) (ε d : ℝ) : ℝ :=
  (1 - 2 * ε) * (d - 2 * ε) ^ (q - 3) * (d - ε) ^ 3

lemma cycleCountConst_pos {q : ℕ} {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε < d) (hd1 : d ≤ 1) :
    0 < cycleCountConst q ε d := by
  unfold cycleCountConst
  have h1 : 0 < 1 - 2 * ε := by linarith
  have h2 : 0 < d - 2 * ε := by linarith
  have h3 : 0 < d - ε := by linarith
  positivity

/-! ### Reduced-Digraph Transfer Lemmas & All-`q` Directed `q`-Cycle Removal Lemma -/

/-- **Reduced-Digraph Cycle Transfer Lemma (`m ≥ 3`):**
For any equipartition `P` with `1 ≤ k ≤ n`, `m ≥ 3`, `0 < ε`, `2ε < d ≤ 1`: if `G` has fewer than
`(cycleCountConst m ε d / 2) * (n / (2k))^m` simple directed `m`-cycles and
`4 * m² * k ≤ cycleCountConst m ε d * n`, then `reducedDigraph G P ε d` has **NO** directed closed
walk of length `m`. -/
theorem reducedDigraph_no_cycle_of_len [Fintype V] [DecidableEq V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (hEq : P.IsEquipartition) (hk_pos : 1 ≤ P.parts.card) (hkn : P.parts.card ≤ Fintype.card V)
    {m : ℕ} (hm : 3 ≤ m) {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε < d) (hd1 : d ≤ 1)
    (hn_large : 4 * (m : ℝ) ^ 2 * (P.parts.card : ℝ) ≤
      cycleCountConst m ε d * (Fintype.card V : ℝ))
    (hfew : (simpleDirCycleCount G m : ℝ) <
      (cycleCountConst m ε d / 2) * ((Fintype.card V : ℝ) / (2 * (P.parts.card : ℝ))) ^ m) :
    ¬ HasCycleOfLen (reducedDigraph G P ε d) m := by
  intro hcyc
  obtain ⟨fR, hfR⟩ := (hasCycleOfLen_iff_exists_dirCycleWalk (by omega : 1 ≤ m)).1 hcyc
  set n := Fintype.card V
  set k := P.parts.card
  let U : Fin m → Finset V := fun i => (fR i).1
  let mmin : ℕ := n / k
  have hmmin_pos : 1 ≤ mmin := Nat.div_pos hkn (by omega)
  have hU_ge : ∀ i : Fin m, mmin ≤ (U i).card := fun i => by
    have := hEq.average_le_card_part (fR i).2
    simpa [Finset.card_univ, U, mmin, n, k] using this
  have hU_reg : ∀ i : Fin m,
      IsKernelRegular (dirKernel G) ε (U i) (U (cycNext i)) ∧
      d ≤ dirDensity G (U i) (U (cycNext i)) :=
    fun i => ⟨(hfR i).2.1, (hfR i).2.2⟩
  have hcnt := directed_simple_cycle_counting_lemma G hm hmmin_pos hε (le_of_lt hdε) U hU_ge hU_reg
  have hle_tot :
      ((Finset.univ.filter fun f : Fin m ↪ V =>
          (∀ i : Fin m, f i ∈ U i) ∧ IsSimpleDirCycle G m f).card : ℝ) ≤
        (simpleDirCycleCount G m : ℝ) := by
    have hsub : (Finset.univ.filter fun f : Fin m ↪ V =>
        (∀ i : Fin m, f i ∈ U i) ∧ IsSimpleDirCycle G m f) ⊆
        (Finset.univ.filter fun f : Fin m ↪ V => IsSimpleDirCycle G m f) := fun f hf =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hf).2.2⟩
    unfold simpleDirCycleCount
    exact_mod_cast Finset.card_le_card hsub
  have hmmin_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (mmin : ℝ) := by
    have hkR : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    rw [div_le_iff₀ hkR]
    have hmod : n % k < k := Nat.mod_lt n (by omega)
    have hdiv : k * mmin + n % k = n := Nat.div_add_mod n k
    have hnat : n ≤ mmin * (2 * k) := by nlinarith
    exact_mod_cast hnat
  have hmmin_posR : (0 : ℝ) < (mmin : ℝ) := by exact_mod_cast (by omega : 0 < mmin)
  have hcoeff : cycleCountConst m ε d / 2 ≤
      cycleCountConst m ε d - (m : ℝ) ^ 2 / (mmin : ℝ) := by
    have h1 : (m : ℝ) ^ 2 / (mmin : ℝ) ≤ cycleCountConst m ε d / 2 := by
      rw [div_le_iff₀ hmmin_posR]
      have hkR : (0 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      have h2 : (m : ℝ) ^ 2 * (2 * (k : ℝ)) ≤ cycleCountConst m ε d / 2 * (n : ℝ) := by linarith
      have h3 : (m : ℝ) ^ 2 ≤ cycleCountConst m ε d / 2 * ((n : ℝ) / (2 * (k : ℝ))) := by
        rw [← mul_div_assoc, le_div_iff₀ hkR]; linarith
      have hc_pos : 0 < cycleCountConst m ε d := cycleCountConst_pos hε hdε hd1
      nlinarith
    linarith
  have hprod_ge : ((n : ℝ) / (2 * (k : ℝ))) ^ m ≤ ∏ i : Fin m, ((U i).card : ℝ) := by
    have haux : ∀ s : Finset (Fin m),
        ((n : ℝ) / (2 * (k : ℝ))) ^ s.card ≤ ∏ i ∈ s, ((U i).card : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_le_mul (hmmin_ge.trans (by exact_mod_cast hU_ge a)) ih
          (by positivity) (Nat.cast_nonneg _)
    simpa [Finset.card_univ, Fintype.card_fin] using haux Finset.univ
  have hfinal : (cycleCountConst m ε d / 2) * ((n : ℝ) / (2 * (k : ℝ))) ^ m ≤
      (simpleDirCycleCount G m : ℝ) := by
    have hcc_pos : 0 < cycleCountConst m ε d / 2 :=
      half_pos (cycleCountConst_pos hε hdε hd1)
    have h1 : (cycleCountConst m ε d / 2) * ((n : ℝ) / (2 * (k : ℝ))) ^ m ≤
        (cycleCountConst m ε d / 2) * (∏ i : Fin m, ((U i).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hcc_pos)
    have h2 : (cycleCountConst m ε d / 2) * (∏ i : Fin m, ((U i).card : ℝ)) ≤
        (cycleCountConst m ε d - (m : ℝ) ^ 2 / (mmin : ℝ)) * (∏ i : Fin m, ((U i).card : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    have hcnt' : (cycleCountConst m ε d - (m : ℝ) ^ 2 / (mmin : ℝ)) * (∏ i : Fin m, ((U i).card : ℝ)) ≤
        ((Finset.univ.filter fun f : Fin m ↪ V =>
          (∀ i : Fin m, f i ∈ U i) ∧ IsSimpleDirCycle G m f).card : ℝ) := hcnt
    linarith
  linarith

/-- **Strict `QFree q` Transfer to the Unmodified Reduced Digraph (`q ≥ 4`):**
For `q ≥ 4`, if `G` has sufficiently few simple directed `m`-cycles for every `3 ≤ m ≤ q`
(in particular, if `G` is `QFree G q`), then `reducedDigraph G P ε d` is **strictly `QFree q`**
(including zero 2-cycles, since any 2-cycle repeats into a 4-walk ruled out by `m = 4 ≤ q`!). -/
theorem reducedDigraph_qfree_of_ge_four [Fintype V] [DecidableEq V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (hEq : P.IsEquipartition) (hk_pos : 1 ≤ P.parts.card) (hkn : P.parts.card ≤ Fintype.card V)
    {q : ℕ} (hq : 4 ≤ q) {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε < d) (hd1 : d ≤ 1)
    (hn_large : ∀ m, 3 ≤ m → m ≤ q →
      4 * (m : ℝ) ^ 2 * (P.parts.card : ℝ) ≤ cycleCountConst m ε d * (Fintype.card V : ℝ))
    (hfew : ∀ m, 3 ≤ m → m ≤ q →
      (simpleDirCycleCount G m : ℝ) <
        (cycleCountConst m ε d / 2) * ((Fintype.card V : ℝ) / (2 * (P.parts.card : ℝ))) ^ m) :
    QFree (reducedDigraph G P ε d) q := by
  intro m hm1 hmq hcyc
  by_cases hm3 : 3 ≤ m
  · exact reducedDigraph_no_cycle_of_len G P hEq hk_pos hkn hm3 hε hdε hd1
      (hn_large m hm3 hmq) (hfew m hm3 hmq) hcyc
  · have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rcases hcyc with ⟨A, ⟨B, hAB, hBA⟩⟩
      exact (reducedDigraph G P ε d).loopless A (hBA ▸ hAB)
    · rcases hcyc with ⟨A, h2⟩
      have h4 : HasCycleOfLen (reducedDigraph G P ε d) 4 := ⟨A, reachIn_trans h2 h2⟩
      exact reducedDigraph_no_cycle_of_len G P hEq hk_pos hkn (by omega : 3 ≤ 4) hε hdε hd1
        (hn_large 4 (by omega) hq) (hfew 4 (by omega) hq) h4

/-- **Strict `QFree q` Transfer to the Oriented Reduced Digraph (ALL `q ≥ 3`):**
For EVERY `q ≥ 3` (including `q = 3`), if `G` has sufficiently few simple directed `m`-cycles for
`3 ≤ m ≤ q` (in particular, if `G` is `QFree G q`), then `orientedReducedDigraph G P ε d` is
**strictly `QFree q`**. -/
theorem orientedReducedDigraph_qfree [Fintype V] [DecidableEq V] (G : Digraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (hEq : P.IsEquipartition) (hk_pos : 1 ≤ P.parts.card) (hkn : P.parts.card ≤ Fintype.card V)
    {q : ℕ} (_hq : 3 ≤ q) {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε < d) (hd1 : d ≤ 1)
    (hn_large : ∀ m, 3 ≤ m → m ≤ q →
      4 * (m : ℝ) ^ 2 * (P.parts.card : ℝ) ≤ cycleCountConst m ε d * (Fintype.card V : ℝ))
    (hfew : ∀ m, 3 ≤ m → m ≤ q →
      (simpleDirCycleCount G m : ℝ) <
        (cycleCountConst m ε d / 2) * ((Fintype.card V : ℝ) / (2 * (P.parts.card : ℝ))) ^ m) :
    QFree (orientedReducedDigraph G P ε d) q := by
  intro m hm1 hmq hcyc
  by_cases hm3 : 3 ≤ m
  · have hcycR : HasCycleOfLen (reducedDigraph G P ε d) m := by
      rcases hcyc with ⟨A, hwalk⟩
      exact ⟨A, reachIn_mono (orientedReducedDigraph_sub G P ε d) hwalk⟩
    exact reducedDigraph_no_cycle_of_len G P hEq hk_pos hkn hm3 hε hdε hd1
      (hn_large m hm3 hmq) (hfew m hm3 hmq) hcycR
  · exact (qFree_two_iff_isOriented _).2 (orientedReducedDigraph_isOriented G P ε d)
      m hm1 (by omega) hcyc

/-- **End-to-End Reduced-Digraph `QFree` Transfer Theorem:**
For every `q ≥ 3`, `ε, d > 0` with `2ε < d ≤ 1`, and `m₀ ≥ 1`, there exist `η > 0` and `N₀ : ℕ`
such that EVERY digraph `G` on `n ≥ N₀` vertices having `< η n^m` simple directed `m`-cycles for
all `3 ≤ m ≤ q` (in particular, every `QFree G q` digraph!) possesses a Regularity equipartition `P`
(`m₀ ≤ #P.parts ≤ multiRegBound 2 ε m₀`, irregular pair mass `≤ ε n²`) whose oriented reduced
digraph `orientedReducedDigraph G P ε d` is **strictly `QFree q`** (and for `q ≥ 4`, whose full
`reducedDigraph G P ε d` is itself strictly `QFree q`). -/
theorem reducedDigraph_qfree_of_few_cycles {q m₀ : ℕ} (hq : 3 ≤ q) (hm₀ : 1 ≤ m₀)
    {ε d : ℝ} (hε : 0 < ε) (hdε : 2 * ε < d) (hd1 : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V),
        N₀ ≤ Fintype.card V →
        (∀ m, 3 ≤ m → m ≤ q → (simpleDirCycleCount G m : ℝ) < η * (Fintype.card V : ℝ) ^ m) →
        ∃ P : Finpartition (Finset.univ : Finset V),
          P.IsEquipartition ∧
          m₀ ≤ P.parts.card ∧
          P.parts.card ≤ multiRegBound 2 ε m₀ ∧
          (∑ p ∈ (P.parts ×ˢ P.parts).filter
              (fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2),
              (p.1.card : ℝ) * (p.2.card : ℝ)) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
          (∀ m, 3 ≤ m → m ≤ q → ¬ HasCycleOfLen (reducedDigraph G P ε d) m) ∧
          QFree (orientedReducedDigraph G P ε d) q ∧
          (4 ≤ q → QFree (reducedDigraph G P ε d) q) := by
  let M : ℕ := multiRegBound 2 ε m₀
  have hM_ge : m₀ ≤ M := multiRegStepBound_iterate_mono 2 ε m₀ (Nat.zero_le _)
  have hM_pos : 1 ≤ M := le_trans hm₀ hM_ge
  let cmin : ℝ := cycleCountConst q ε d
  have hcmin_pos : 0 < cmin := cycleCountConst_pos hε hdε hd1
  have hc_ge : ∀ m, 3 ≤ m → m ≤ q → cmin ≤ cycleCountConst m ε d := by
    intro m hm3 hmq
    unfold cmin cycleCountConst
    have h1 : 0 < 1 - 2 * ε := by linarith
    have h2 : 0 < d - 2 * ε := by linarith
    have h2le1 : d - 2 * ε ≤ 1 := by linarith
    have h3 : 0 < d - ε := by linarith
    have hpow : (d - 2 * ε) ^ (q - 3) ≤ (d - 2 * ε) ^ (m - 3) :=
      pow_le_pow_of_le_one (le_of_lt h2) h2le1 (by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (le_of_lt h1)) (pow_nonneg (le_of_lt h3) 3)
  let η : ℝ := (cmin / 2) / (2 * (M : ℝ)) ^ q
  have hM2_ge1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    linarith
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact div_pos (half_pos hcmin_pos) (pow_pos (by linarith) q)
  let N₀ : ℕ := max M (Nat.ceil (4 * (q : ℝ) ^ 2 * (M : ℝ) / cmin) + 1)
  refine ⟨η, hη_pos, N₀, ?_⟩
  intro V _ _ G hN₀ hfew
  have hm₀n : m₀ ≤ Fintype.card V := hM_ge.trans (le_trans (le_max_left _ _) hN₀)
  obtain ⟨P, hEq, hlo, hhi, _, hirreg2⟩ := directed_regularity_lemma G hε hm₀ hm₀n
  have hirreg1 : (∑ p ∈ (P.parts ×ˢ P.parts).filter
      (fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2),
      (p.1.card : ℝ) * (p.2.card : ℝ)) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity).trans hirreg2
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpP, hnr⟩
    exact Finset.mem_filter.2 ⟨hpP, fun h => hnr h.1⟩
  have hk_pos : 1 ≤ P.parts.card := le_trans hm₀ hlo
  have hkn : P.parts.card ≤ Fintype.card V := hhi.trans (le_trans (le_max_left _ _) hN₀)
  have hn_large : ∀ m, 3 ≤ m → m ≤ q →
      4 * (m : ℝ) ^ 2 * (P.parts.card : ℝ) ≤ cycleCountConst m ε d * (Fintype.card V : ℝ) := by
    intro m hm3 hmq
    have hn_ge : 4 * (q : ℝ) ^ 2 * (M : ℝ) / cmin ≤ (Fintype.card V : ℝ) := by
      have h1 : Nat.ceil (4 * (q : ℝ) ^ 2 * (M : ℝ) / cmin) ≤ Fintype.card V :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN₀)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hmul : 4 * (q : ℝ) ^ 2 * (M : ℝ) ≤ cmin * (Fintype.card V : ℝ) := by
      have := (div_le_iff₀ hcmin_pos).1 hn_ge; linarith
    have hm_le : (m : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
      have : (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmq
      nlinarith
    have hk_le : (P.parts.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhi
    have hc_m := hc_ge m hm3 hmq
    have hstep1 : 4 * (m : ℝ) ^ 2 * (P.parts.card : ℝ) ≤ 4 * (q : ℝ) ^ 2 * (M : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) P.parts.card]
    have hstep2 : cmin * (Fintype.card V : ℝ) ≤ cycleCountConst m ε d * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hc_m (Nat.cast_nonneg _)
    linarith
  have hfew' : ∀ m, 3 ≤ m → m ≤ q →
      (simpleDirCycleCount G m : ℝ) <
        (cycleCountConst m ε d / 2) * ((Fintype.card V : ℝ) / (2 * (P.parts.card : ℝ))) ^ m := by
    intro m hm3 hmq
    have h1 := hfew m hm3 hmq
    have hpow_le : (2 * (P.parts.card : ℝ)) ^ m ≤ (2 * (M : ℝ)) ^ q := by
      have hbase : 2 * (P.parts.card : ℝ) ≤ 2 * (M : ℝ) := by
        have : (P.parts.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhi
        linarith
      calc
        (2 * (P.parts.card : ℝ)) ^ m ≤ (2 * (M : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
        _ ≤ (2 * (M : ℝ)) ^ q := pow_le_pow_right₀ hM2_ge1 hmq
    have h2kp : 0 < (2 * (P.parts.card : ℝ)) ^ m := by
      have : (0 : ℝ) < (P.parts.card : ℝ) := by exact_mod_cast (by omega : 0 < P.parts.card)
      positivity
    have hη_le : η ≤ (cycleCountConst m ε d / 2) / (2 * (P.parts.card : ℝ)) ^ m := by
      dsimp only [η]
      calc
        cmin / 2 / (2 * (M : ℝ)) ^ q
          ≤ (cycleCountConst m ε d / 2) / (2 * (M : ℝ)) ^ q :=
            div_le_div_of_nonneg_right (by linarith [hc_ge m hm3 hmq]) (by positivity)
        _ ≤ (cycleCountConst m ε d / 2) / (2 * (P.parts.card : ℝ)) ^ m :=
            div_le_div_of_nonneg_left (by linarith [hcmin_pos, hc_ge m hm3 hmq]) h2kp hpow_le
    have hmul : η * (Fintype.card V : ℝ) ^ m ≤
        (cycleCountConst m ε d / 2) * ((Fintype.card V : ℝ) / (2 * (P.parts.card : ℝ))) ^ m := by
      rw [div_pow, mul_div_assoc', ← div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_right hη_le (by positivity)
    linarith
  exact ⟨P, hEq, hlo, hhi, hirreg1,
    fun m hm3 hmq => reducedDigraph_no_cycle_of_len G P hEq hk_pos hkn hm3 hε hdε hd1
      (hn_large m hm3 hmq) (hfew' m hm3 hmq),
    orientedReducedDigraph_qfree G P hEq hk_pos hkn hq hε hdε hd1 hn_large hfew',
    fun hq4 => reducedDigraph_qfree_of_ge_four G P hEq hk_pos hkn hq4 hε hdε hd1 hn_large hfew'⟩

/-- **All-`q` Directed `q`-Cycle Removal Lemma (Alon–Shapira 2004):**
For EVERY `q ≥ 3` and EVERY `δ > 0`, there exists `η = η(q, δ) > 0` such that EVERY finite
digraph `G` on `n` vertices containing fewer than `η n^q` labeled simple directed `q`-cycles can
be made completely free of simple directed `q`-cycles by deleting at most `δ n²` arcs. -/
theorem directed_cycle_removal_lemma {q : ℕ} (hq : 3 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V),
        (simpleDirCycleCount G q : ℝ) < η * (Fintype.card V : ℝ) ^ q →
        ∃ G' : Digraph V,
          Subdigraph G' G ∧
          ((arcSet G \ arcSet G').card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 ∧
          simpleDirCycleCount G' q = 0 := by
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  let d : ℝ := δ' / 3
  let ε : ℝ := δ' / 9
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hd_pos : 0 ≤ d := by dsimp only [d]; linarith
  have hdε : 2 * ε < d := by dsimp only [ε, d]; linarith
  have hd1 : d ≤ 1 := by dsimp only [d]; linarith
  let m₀ : ℕ := Nat.ceil (3 / δ') + 1
  have hm₀ : 1 ≤ m₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hm₀_inv : 1 / (m₀ : ℝ) ≤ δ' / 3 := by
    have hm₀R : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have hceil : 3 / δ' ≤ (m₀ : ℝ) := by
      dsimp only [m₀]; push_cast; linarith [Nat.le_ceil (3 / δ')]
    have hmul : 3 ≤ (m₀ : ℝ) * δ' := (div_le_iff₀ hδ'_pos).1 hceil
    rw [div_le_div_iff₀ hm₀R (by norm_num : (0 : ℝ) < 3)]
    linarith
  let M : ℕ := multiRegBound 2 ε m₀
  have hM_ge : m₀ ≤ M := multiRegStepBound_iterate_mono 2 ε m₀ (Nat.zero_le _)
  have hM_pos : 1 ≤ M := le_trans hm₀ hM_ge
  let c_cnt : ℝ := cycleCountConst q ε d
  have hc_pos : 0 < c_cnt := cycleCountConst_pos hε_pos hdε hd1
  let N₀ : ℕ := max M (Nat.ceil (4 * (q : ℝ) ^ 2 * (M : ℝ) / c_cnt) + 1)
  have hN₀_pos : 1 ≤ N₀ := hM_pos.trans (le_max_left _ _)
  let η : ℝ := min (1 / (N₀ : ℝ) ^ q) ((c_cnt / 2) / (2 * (M : ℝ)) ^ q)
  have hη_pos : 0 < η := by
    have hN0R : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    exact lt_min (div_pos zero_lt_one (pow_pos hN0R q))
      (div_pos (half_pos hc_pos) (pow_pos (by linarith) q))
  refine ⟨η, hη_pos, ?_⟩
  intro V _ _ G hfew
  by_cases hsmall : Fintype.card V < N₀
  · -- Small graph: `< η n^q < 1`, so `G` already has zero simple directed `q`-cycles!
    have hlt1 : (simpleDirCycleCount G q : ℝ) < 1 := by
      have hn_le : (Fintype.card V : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hsmall
      have hN0R : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
      have h1 : η * (Fintype.card V : ℝ) ^ q ≤ (1 / (N₀ : ℝ) ^ q) * (N₀ : ℝ) ^ q := by
        exact mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le q)
          (by positivity) (by positivity)
      have h2 : (1 / (N₀ : ℝ) ^ q) * (N₀ : ℝ) ^ q = 1 := by
        field_simp [(pow_pos hN0R q).ne']
      linarith
    have hzero : simpleDirCycleCount G q = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (simpleDirCycleCount G q : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    refine ⟨G, subdigraph_refl G, ?_, hzero⟩
    rw [sdiff_self]; simp; positivity
  · -- Large graph `n ≥ N₀`: apply Directed Szemerédi Regularity + Cleaning
    push Not at hsmall
    have hm₀n : m₀ ≤ Fintype.card V := hM_ge.trans (le_trans (le_max_left _ _) hsmall)
    obtain ⟨P, hEq, hlo, hhi, _, hirreg2⟩ := directed_regularity_lemma G hε_pos hm₀ hm₀n
    have hirreg1 : (∑ p ∈ (P.parts ×ˢ P.parts).filter
        (fun p => ¬ IsKernelRegular (dirKernel G) ε p.1 p.2),
        (p.1.card : ℝ) * (p.2.card : ℝ)) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity).trans hirreg2
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpP, hnr⟩
      exact Finset.mem_filter.2 ⟨hpP, fun h => hnr h.1⟩
    let G' := cleanedDigraph G P ε d
    have hdel : ((arcSet G \ arcSet G').card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
      have h1 := cleanedDigraph_deleted_arcs_le G P hEq hm₀ hlo hd_pos hirreg1
      have hsum : d + ε + 1 / (m₀ : ℝ) ≤ δ := by
        dsimp only [d, ε]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
    have hno_cycR : ¬ HasCycleOfLen (reducedDigraph G P ε d) q := by
      have hk_pos : 1 ≤ P.parts.card := le_trans hm₀ hlo
      have hkn : P.parts.card ≤ Fintype.card V := hhi.trans (le_trans (le_max_left _ _) hsmall)
      have hn_large : 4 * (q : ℝ) ^ 2 * (P.parts.card : ℝ) ≤
          c_cnt * (Fintype.card V : ℝ) := by
        have hn_ge : 4 * (q : ℝ) ^ 2 * (M : ℝ) / c_cnt ≤ (Fintype.card V : ℝ) := by
          have h1 : Nat.ceil (4 * (q : ℝ) ^ 2 * (M : ℝ) / c_cnt) ≤ Fintype.card V :=
            le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hsmall)
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have hmul : 4 * (q : ℝ) ^ 2 * (M : ℝ) ≤ c_cnt * (Fintype.card V : ℝ) := by
          have := (div_le_iff₀ hc_pos).1 hn_ge; linarith
        have hk_le : (P.parts.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhi
        nlinarith
      have hfew' : (simpleDirCycleCount G q : ℝ) <
          (c_cnt / 2) * ((Fintype.card V : ℝ) / (2 * (P.parts.card : ℝ))) ^ q := by
        have hpow_le : (2 * (P.parts.card : ℝ)) ^ q ≤ (2 * (M : ℝ)) ^ q :=
          pow_le_pow_left₀ (by positivity) (by
            have : (P.parts.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhi
            linarith) q
        have h2kp : 0 < (2 * (P.parts.card : ℝ)) ^ q := by
          have : (0 : ℝ) < (P.parts.card : ℝ) := by exact_mod_cast (by omega : 0 < P.parts.card)
          positivity
        have hη_le : η ≤ (c_cnt / 2) / (2 * (P.parts.card : ℝ)) ^ q :=
          (min_le_right _ _).trans (div_le_div_of_nonneg_left (le_of_lt (half_pos hc_pos)) h2kp hpow_le)
        have hmul : η * (Fintype.card V : ℝ) ^ q ≤
            (c_cnt / 2) * ((Fintype.card V : ℝ) / (2 * (P.parts.card : ℝ))) ^ q := by
          rw [div_pow, mul_div_assoc', ← div_mul_eq_mul_div]
          exact mul_le_mul_of_nonneg_right hη_le (by positivity)
        linarith
      exact reducedDigraph_no_cycle_of_len G P hEq hk_pos hkn hq hε_pos hdε hd1 hn_large hfew'
    have hzero' : simpleDirCycleCount G' q = 0 := by
      unfold simpleDirCycleCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ hcyc
      have hwalk : HasCycleOfLen G' q :=
        (hasCycleOfLen_iff_exists_dirCycleWalk (by omega : 1 ≤ q)).2 ⟨f, hcyc⟩
      rcases hwalk with ⟨v₀, hv₀⟩
      exact hno_cycR ⟨partOf P v₀, cleanedDigraph_reachIn_proj hv₀⟩
    exact ⟨G', cleanedDigraph_sub G P ε d, hdel, hzero'⟩

/-- Monotonicity of `simpleDirCycleCount` under subdigraph inclusion. -/
lemma simpleDirCycleCount_mono [Fintype V] {G₁ G₂ : Digraph V} (hsub : Subdigraph G₁ G₂) (q : ℕ) :
    simpleDirCycleCount G₁ q ≤ simpleDirCycleCount G₂ q := by
  unfold simpleDirCycleCount
  refine Finset.card_le_card fun f hf => ?_
  rw [Finset.mem_filter] at hf ⊢
  exact ⟨Finset.mem_univ _, fun i => hsub _ _ (hf.2 i)⟩

/-- A shortest closed directed walk is vertex-injective, yielding the exact equivalence
`QFree G q ↔ ∀ m ∈ [2, q], simpleDirCycleCount G m = 0`. -/
theorem qFree_iff_simpleDirCycleCount_eq_zero [Fintype V] (G : Digraph V) (q : ℕ) :
    QFree G q ↔ ∀ m : ℕ, 2 ≤ m → m ≤ q → simpleDirCycleCount G m = 0 := by
  constructor
  · intro hQ m hm2 hmq
    unfold simpleDirCycleCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hcyc
    exact hQ m (by omega) hmq ((hasCycleOfLen_iff_exists_dirCycleWalk (by omega : 1 ≤ m)).2 ⟨f, hcyc⟩)
  · intro hzero
    by_contra hnotQ
    unfold QFree at hnotQ
    push Not at hnotQ
    have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ q ∧ HasCycleOfLen G m := hnotQ
    set m₀ : ℕ := Nat.find hex with hm₀_def
    have hspec := Nat.find_spec hex
    rw [← hm₀_def] at hspec
    rcases hspec with ⟨hm₀1, hm₀q, hcyc⟩
    have hmin : ∀ k < m₀, ¬ (1 ≤ k ∧ k ≤ q ∧ HasCycleOfLen G k) := fun k hk =>
      Nat.find_min hex (hm₀_def ▸ hk)
    have hm₀2 : 2 ≤ m₀ := by
      by_contra hlt
      have h1 : m₀ = 1 := by omega
      rw [h1] at hcyc
      rcases hcyc with ⟨v, ⟨w, hvw, hwv⟩⟩
      exact G.loopless v (hwv ▸ hvw)
    obtain ⟨f, hf⟩ := (hasCycleOfLen_iff_exists_dirCycleWalk hm₀1).1 hcyc
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      let d : ℕ := cycDist m₀ i j
      have hd1 : 1 ≤ d := cycDist_pos_of_ne hne
      have hdm : d < m₀ := cycDist_lt i j
      have hwalk : ∀ t : ℕ, ReachIn G t (f i) (f (cycShift i t)) := by
        intro t
        induction t with
        | zero => simp [cycShift_zero, ReachIn]
        | succ t ih =>
          have hstep : G.adj (f (cycShift i t)) (f (cycShift i (t + 1))) := by
            have heq : cycNext (cycShift i t) = cycShift i (t + 1) := by
              apply Fin.ext
              simp only [cycNext, cycShift, Nat.mod_add_mod, Nat.add_assoc]
            rw [← heq]
            exact hf (cycShift i t)
          exact reachIn_trans ih ⟨_, hstep, rfl⟩
      have hd_cyc : ReachIn G d (f i) (f i) := by
        have h1 := hwalk d
        rwa [cycShift_cycDist, ← hij] at h1
      exact hmin d hdm ⟨hd1, by omega, ⟨f i, hd_cyc⟩⟩
    have hpos : 0 < simpleDirCycleCount G m₀ := by
      unfold simpleDirCycleCount
      exact Finset.card_pos.2 ⟨⟨f, hinj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩
    have h0 := hzero m₀ hm₀2 hm₀q
    omega

/-- **All-`q` Directed `QFree q` Removal Lemma:**
For EVERY `q ≥ 3` and EVERY `δ > 0`, there exists `η = η(q, δ) > 0` such that EVERY finite
digraph `G` on `n` vertices containing fewer than `η n^m` simple directed `m`-cycles for every
`2 ≤ m ≤ q` can be made **strictly `QFree q`** (free of all directed closed walks of length
`1 ≤ m ≤ q`) by deleting at most `δ n²` arcs. -/
theorem directed_qfree_removal_lemma {q : ℕ} (hq : 3 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V),
        (∀ m, 2 ≤ m → m ≤ q → (simpleDirCycleCount G m : ℝ) < η * (Fintype.card V : ℝ) ^ m) →
        ∃ G' : Digraph V,
          Subdigraph G' G ∧
          ((arcSet G \ arcSet G').card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 ∧
          QFree G' q := by
  let δ' : ℝ := min (δ / 2) 1
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) zero_lt_one
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  let d : ℝ := δ' / 3
  let ε : ℝ := δ' / 9
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hd_pos : 0 ≤ d := by dsimp only [d]; linarith
  have hdε : 2 * ε < d := by dsimp only [ε, d]; linarith
  have hd1 : d ≤ 1 := by dsimp only [d]; linarith [min_le_right (δ / 2) (1 : ℝ)]
  let m₀ : ℕ := Nat.ceil (3 / δ') + 1
  have hm₀ : 1 ≤ m₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hm₀_inv : 1 / (m₀ : ℝ) ≤ δ' / 3 := by
    have hm₀R : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have hceil : 3 / δ' ≤ (m₀ : ℝ) := by
      dsimp only [m₀]; push_cast; linarith [Nat.le_ceil (3 / δ')]
    have hmul : 3 ≤ (m₀ : ℝ) * δ' := (div_le_iff₀ hδ'_pos).1 hceil
    rw [div_le_div_iff₀ hm₀R (by norm_num : (0 : ℝ) < 3)]
    linarith
  obtain ⟨η₁, hη₁_pos, N₀, htrans⟩ := reducedDigraph_qfree_of_few_cycles hq hm₀ hε_pos hdε hd1
  let N₁ : ℕ := max N₀ 1
  have hN₁_pos : 1 ≤ N₁ := le_max_right _ _
  let η : ℝ := min (min η₁ (δ / 2)) (1 / (N₁ : ℝ) ^ q)
  have hη_pos : 0 < η := by
    have hN1R : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
    exact lt_min (lt_min hη₁_pos (half_pos hδ)) (div_pos zero_lt_one (pow_pos hN1R q))
  refine ⟨η, hη_pos, ?_⟩
  intro V _ _ G hfew
  by_cases hsmall : Fintype.card V < N₁
  · -- Small graph: every `2 ≤ m ≤ q` has `< η n^m ≤ 1` simple `m`-cycles, so `G` is already `QFree q`
    have hzero : ∀ m, 2 ≤ m → m ≤ q → simpleDirCycleCount G m = 0 := by
      intro m hm2 hmq
      have h1 := hfew m hm2 hmq
      have hN1R : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_pos
      have hn_le : (Fintype.card V : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_of_lt hsmall
      have hpow : (Fintype.card V : ℝ) ^ m ≤ (N₁ : ℝ) ^ q :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le m).trans (pow_le_pow_right₀ hN1R hmq)
      have hprod : η * (Fintype.card V : ℝ) ^ m ≤ (1 / (N₁ : ℝ) ^ q) * (N₁ : ℝ) ^ q :=
        mul_le_mul (min_le_right _ _) hpow (by positivity) (by positivity)
      have h1eq : (1 / (N₁ : ℝ) ^ q) * (N₁ : ℝ) ^ q = 1 := by
        have hN1pos : (0 : ℝ) < (N₁ : ℝ) ^ q := pow_pos (by linarith) q
        field_simp [hN1pos.ne']
      have hlt1 : (simpleDirCycleCount G m : ℝ) < 1 := by linarith
      by_contra hne
      have hge1 : (1 : ℝ) ≤ (simpleDirCycleCount G m : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    refine ⟨G, subdigraph_refl G, ?_, (qFree_iff_simpleDirCycleCount_eq_zero G q).2 hzero⟩
    rw [sdiff_self]; simp; positivity
  · -- Large graph `n ≥ N₁ ≥ N₀`: strip digons to get oriented `G₁`, then clean via Regularity
    push Not at hsmall
    let G₁ : Digraph V :=
      { adj := fun u v => G.adj u v ∧ ¬ G.adj v u
        loopless := fun v h => G.loopless v h.1 }
    have hG₁_sub : Subdigraph G₁ G := fun _ _ h => h.1
    have hG₁_or : IsOriented G₁ := fun _ _ h1 h2 => h1.2 h2.1
    have hdigon_le : ((arcSet G \ arcSet G₁).card : ℝ) ≤ (simpleDirCycleCount G 2 : ℝ) := by
      have hsub : arcSet G \ arcSet G₁ ⊆
          (Finset.univ.filter fun φ : Fin 2 ↪ V => IsSimpleDirCycle G 2 φ).image
            (fun φ => (φ 0, φ 1)) := by
        intro p hp
        have h1 : G.adj p.1 p.2 := mem_arcSet.1 (Finset.mem_sdiff.1 hp).1
        have hnot : ¬ G₁.adj p.1 p.2 := fun h => (Finset.mem_sdiff.1 hp).2 (mem_arcSet.2 h)
        have h2 : G.adj p.2 p.1 := by
          by_contra hn; exact hnot ⟨h1, hn⟩
        have hne : p.1 ≠ p.2 := fun heq => G.loopless p.1 (heq ▸ h1)
        let φ : Fin 2 ↪ V := ⟨![p.1, p.2], by
          intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
        refine Finset.mem_image.2 ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩, rfl⟩
        fin_cases i
        · exact h1
        · exact h2
      have hnat : (arcSet G \ arcSet G₁).card ≤ simpleDirCycleCount G 2 :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      exact_mod_cast hnat
    have hN₀n : N₀ ≤ Fintype.card V := (le_max_left N₀ 1).trans hsmall
    have hfew₁ : ∀ m, 3 ≤ m → m ≤ q →
        (simpleDirCycleCount G₁ m : ℝ) < η₁ * (Fintype.card V : ℝ) ^ m := by
      intro m hm3 hmq
      have hmono : (simpleDirCycleCount G₁ m : ℝ) ≤ (simpleDirCycleCount G m : ℝ) := by
        exact_mod_cast simpleDirCycleCount_mono hG₁_sub m
      have h1 := hfew m (by omega) hmq
      have hηle : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hmul : η * (Fintype.card V : ℝ) ^ m ≤ η₁ * (Fintype.card V : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hηle (by positivity)
      linarith
    obtain ⟨P, hEq, hlo, _, hirreg1, hnoCycR, _, _⟩ := htrans G₁ hN₀n hfew₁
    let G' := cleanedDigraph G₁ P ε d
    have hG'_sub : Subdigraph G' G := subdigraph_trans (cleanedDigraph_sub G₁ P ε d) hG₁_sub
    have hdel_G1 : ((arcSet G₁ \ arcSet G').card : ℝ) ≤ (δ / 2) * (Fintype.card V : ℝ) ^ 2 := by
      have h1 := cleanedDigraph_deleted_arcs_le G₁ P hEq hm₀ hlo hd_pos hirreg1
      have hsum : d + ε + 1 / (m₀ : ℝ) ≤ δ / 2 := by
        dsimp only [d, ε]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
    have hdel_tot : ((arcSet G \ arcSet G').card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
      have hsub_del : arcSet G \ arcSet G' ⊆ (arcSet G \ arcSet G₁) ∪ (arcSet G₁ \ arcSet G') := by
        intro e he
        rcases Finset.mem_sdiff.1 he with ⟨heG, heNG'⟩
        by_cases heG1 : e ∈ arcSet G₁
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨heG1, heNG'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨heG, heG1⟩)
      have hcard_tot : ((arcSet G \ arcSet G').card : ℝ) ≤
          ((arcSet G \ arcSet G₁).card : ℝ) + ((arcSet G₁ \ arcSet G').card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_del).trans (Finset.card_union_le _ _)
      have h2 := hfew 2 le_rfl (by omega)
      have hηδ : η ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hdig : ((arcSet G \ arcSet G₁).card : ℝ) ≤ (δ / 2) * (Fintype.card V : ℝ) ^ 2 := by
        have hmul : η * (Fintype.card V : ℝ) ^ 2 ≤ (δ / 2) * (Fintype.card V : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hηδ (sq_nonneg _)
        linarith
      linarith
    have hQFree' : QFree G' q := by
      intro m hm1 hmq hcyc
      by_cases hm3 : 3 ≤ m
      · rcases hcyc with ⟨v₀, hv₀⟩
        exact hnoCycR m hm3 hmq ⟨partOf P v₀, cleanedDigraph_reachIn_proj hv₀⟩
      · exact (qFree_two_iff_isOriented G').2 (isOriented_mono (cleanedDigraph_sub G₁ P ε d) hG₁_or)
          m hm1 (by omega) hcyc
    exact ⟨G', hG'_sub, hdel_tot, hQFree'⟩

/-! ### Direct Bridge to `DATG.Core.FlagSOS` Induced-Subdigraph Densities -/

/-- Exact decomposition of `simpleDirCycleCount G q` as the sum of `FlagSOS.embCount` over all
labeled `FinDigraph q` patterns containing the canonical directed `q`-cycle. -/
theorem simpleDirCycleCount_eq_sum_flagSOS_embCount [Fintype V] (G : Digraph V) (q : ℕ) :
    simpleDirCycleCount G q =
      ∑ H ∈ (Finset.univ : Finset (FinDigraph q)).filter
          (fun H => ∀ i : Fin q, H.adj i (cycNext i) = true),
        embCount H.toDigraph G := by
  let patSet := (Finset.univ : Finset (FinDigraph q)).filter
    fun H => ∀ i : Fin q, H.adj i (cycNext i) = true
  have hsum : ∑ H ∈ patSet, embCount H.toDigraph G =
      ∑ H ∈ patSet,
        ((Finset.univ : Finset (Fin q ↪ V)).filter fun f =>
          toFinDigraph (pullbackDigraph G f) = H).card := by
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold embCount indEmbs
    congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isInducedEmb_finDigraph_iff, eq_comm]
  rw [hsum, Finset.sum_card_fiberwise_eq_card_filter]
  unfold simpleDirCycleCount
  congr 1; ext f
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, patSet, Finset.mem_filter, IsSimpleDirCycle]
  refine forall_congr' fun i => ?_
  simp [pullbackDigraph]

/-- Exact real density bridge: for `q ≤ |V|`, the falling-factorial normalized directed `q`-cycle
density equals the sum of `FlagSOS.indDensityR` over all `FinDigraph q` containing `C_q`. -/
theorem simpleDirCycle_density_eq_sum_flagSOS_indDensityR [Fintype V] (G : Digraph V)
    {q : ℕ} :
    (simpleDirCycleCount G q : ℝ) / (((Fintype.card V).descFactorial q : ℕ) : ℝ) =
      ∑ H ∈ (Finset.univ : Finset (FinDigraph q)).filter
          (fun H => ∀ i : Fin q, H.adj i (cycNext i) = true),
        indDensityR H.toDigraph G := by
  rw [simpleDirCycleCount_eq_sum_flagSOS_embCount G q, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold indDensityR indDensity
  push_cast
  rfl

/-- For any oriented digraph `G`, `simpleDirCycleCount G 3` coincides identically with
`FlagSOS.embCount cyc3Fin.toDigraph G`. -/
theorem oriented_simpleDirCycleCount_three_eq_flagSOS [Fintype V] (G : Digraph V)
    (hOr : IsOriented G) :
    simpleDirCycleCount G 3 = embCount cyc3Fin.toDigraph G := by
  unfold simpleDirCycleCount embCount indEmbs
  congr 1; ext f
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, IsSimpleDirCycle, IsInducedEmb]
  constructor
  · intro hcyc
    refine ⟨f.injective, fun i j => ?_⟩
    have h01 : G.adj (f 0) (f 1) := by simpa [cycNext] using hcyc 0
    have h12 : G.adj (f 1) (f 2) := by simpa [cycNext] using hcyc 1
    have h20 : G.adj (f 2) (f 0) := by simpa [cycNext] using hcyc 2
    fin_cases i <;> fin_cases j <;>
      simp [cyc3Fin, FinDigraph.toDigraph, G.loopless, h01, h12, h20,
        hOr _ _ h01, hOr _ _ h12, hOr _ _ h20]
  · rintro ⟨_, hadj⟩ i
    fin_cases i
    · exact (hadj 0 1).1 (by simp [cyc3Fin, FinDigraph.toDigraph])
    · exact (hadj 1 2).1 (by simp [cyc3Fin, FinDigraph.toDigraph])
    · exact (hadj 2 0).1 (by simp [cyc3Fin, FinDigraph.toDigraph])

/-- **`FlagSOS`-Bridged Directed 3-Cycle Removal Lemma:**
For every `δ > 0`, there exists `η > 0` such that EVERY oriented digraph `G` on `n` vertices with
`FlagSOS.indDensityR cyc3Fin.toDigraph G < η` can be made `QFree 3` (free of all directed
triangles) by deleting at most `δ n²` arcs. -/
theorem directed_cycle3_removal_of_flagSOS {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V),
        IsOriented G →
        indDensityR cyc3Fin.toDigraph G < η →
        ∃ G' : Digraph V,
          Subdigraph G' G ∧
          ((arcSet G \ arcSet G').card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 ∧
          QFree G' 3 := by
  obtain ⟨η, hη, hrem⟩ := directed_cycle_removal_lemma (le_refl 3) hδ
  refine ⟨η, hη, ?_⟩
  intro V _ _ G hOr hdens
  by_cases hn3 : Fintype.card V < 3
  · -- Any oriented digraph on `< 3` vertices is trivially `QFree 3`
    refine ⟨G, subdigraph_refl G, by simp; positivity, ?_⟩
    rw [qFree_iff_simpleDirCycleCount_eq_zero]
    intro m hm2 hm3
    have hm_cases : m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl
    · exact (qFree_iff_simpleDirCycleCount_eq_zero G 2).1 ((qFree_two_iff_isOriented G).2 hOr)
        2 le_rfl le_rfl
    · unfold simpleDirCycleCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ _
      have := Fintype.card_le_of_injective f f.injective
      simp at this; omega
  · push Not at hn3
    have hdesc_le : (((Fintype.card V).descFactorial 3 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      have hnat : (Fintype.card V).descFactorial 3 ≤ (Fintype.card V) ^ 3 := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, pow_succ, pow_zero,
          one_mul, mul_one]
        exact (Nat.mul_le_mul (Nat.sub_le _ 2)
          (Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.le_refl _))).trans_eq (by ring)
      exact_mod_cast hnat
    have hdesc_pos : (0 : ℝ) < (((Fintype.card V).descFactorial 3 : ℕ) : ℝ) := by
      exact_mod_cast descFactorial_pos_of_le hn3
    have hfew : (simpleDirCycleCount G 3 : ℝ) < η * (Fintype.card V : ℝ) ^ 3 := by
      rw [oriented_simpleDirCycleCount_three_eq_flagSOS G hOr]
      have h1 : (embCount cyc3Fin.toDigraph G : ℝ) <
          η * (((Fintype.card V).descFactorial 3 : ℕ) : ℝ) := by
        unfold indDensityR indDensity at hdens
        push_cast at hdens
        exact (div_lt_iff₀ hdesc_pos).1 hdens
      have h2 : η * (((Fintype.card V).descFactorial 3 : ℕ) : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hdesc_le (le_of_lt hη)
      linarith
    obtain ⟨G', hsub, hdel, hzero3⟩ := hrem G hfew
    refine ⟨G', hsub, hdel, ?_⟩
    rw [qFree_iff_simpleDirCycleCount_eq_zero]
    intro m hm2 hm3
    have hm_cases : m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl
    · exact (qFree_iff_simpleDirCycleCount_eq_zero G' 2).1
        ((qFree_two_iff_isOriented G').2 (isOriented_mono hsub hOr)) 2 le_rfl le_rfl
    · exact hzero3

/-- **All-`q` `FlagSOS`-Bridged Directed `q`-Cycle Removal Lemma:**
For every `q ≥ 3` and `δ > 0`, there exists `η > 0` such that EVERY digraph `G` on `V` whose
sum of `FlagSOS.indDensityR H.toDigraph G` over all `H : FinDigraph q` containing the canonical
directed `q`-cycle is `< η` can be made free of simple directed `q`-cycles by deleting at most
`δ * |V|²` arcs. -/
theorem directed_cycle_removal_of_flagSOS {q : ℕ} (hq : 3 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V),
        (∑ H ∈ (Finset.univ : Finset (FinDigraph q)).filter
            (fun H => ∀ i : Fin q, H.adj i (cycNext i) = true),
          indDensityR H.toDigraph G) < η →
        ∃ G' : Digraph V,
          Subdigraph G' G ∧
          ((arcSet G \ arcSet G').card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 ∧
          simpleDirCycleCount G' q = 0 := by
  obtain ⟨η, hη, hrem⟩ := directed_cycle_removal_lemma hq hδ
  refine ⟨η, hη, ?_⟩
  intro V _ _ G hdens
  by_cases hnq : Fintype.card V < q
  · refine ⟨G, subdigraph_refl G, by simp; positivity, ?_⟩
    unfold simpleDirCycleCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ _
    have := Fintype.card_le_of_injective f f.injective
    simp at this; omega
  · push Not at hnq
    have hdesc_le : (((Fintype.card V).descFactorial q : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ q := by
      have hnat : ∀ m : ℕ, (Fintype.card V).descFactorial m ≤ (Fintype.card V) ^ m := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Nat.descFactorial_succ, pow_succ']
          exact Nat.mul_le_mul (Nat.sub_le _ _) ih
      exact_mod_cast hnat q
    have hdesc_pos : (0 : ℝ) < (((Fintype.card V).descFactorial q : ℕ) : ℝ) := by
      exact_mod_cast descFactorial_pos_of_le hnq
    have hfew : (simpleDirCycleCount G q : ℝ) < η * (Fintype.card V : ℝ) ^ q := by
      rw [← simpleDirCycle_density_eq_sum_flagSOS_indDensityR G] at hdens
      have h1 : (simpleDirCycleCount G q : ℝ) <
          η * (((Fintype.card V).descFactorial q : ℕ) : ℝ) := (div_lt_iff₀ hdesc_pos).1 hdens
      have h2 : η * (((Fintype.card V).descFactorial q : ℕ) : ℝ) ≤ η * (Fintype.card V : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left hdesc_le (le_of_lt hη)
      linarith
    exact hrem G hfew

/-- **All-`q` `FlagSOS`-Bridged Directed `QFree(q)` Removal Lemma:**
For every `q ≥ 3` and `δ > 0`, there exists `η > 0` such that EVERY digraph `G` on `V` whose
sum of `FlagSOS.indDensityR H.toDigraph G` over all `H : FinDigraph m` containing `C_m` is `< η`
for every `2 ≤ m ≤ q` can be made `QFree q` by deleting at most `δ * |V|²` arcs. -/
theorem directed_qfree_removal_of_flagSOS {q : ℕ} (hq : 3 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V),
        (∀ m : ℕ, 2 ≤ m → m ≤ q →
          (∑ H ∈ (Finset.univ : Finset (FinDigraph m)).filter
              (fun H => ∀ i : Fin m, H.adj i (cycNext i) = true),
            indDensityR H.toDigraph G) < η) →
        ∃ G' : Digraph V,
          Subdigraph G' G ∧
          ((arcSet G \ arcSet G').card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2 ∧
          QFree G' q := by
  obtain ⟨η, hη, hrem⟩ := directed_qfree_removal_lemma hq hδ
  refine ⟨η, hη, ?_⟩
  intro V _ _ G hdens
  by_cases hn0 : Fintype.card V = 0
  · refine ⟨G, subdigraph_refl G, by simp; positivity, ?_⟩
    intro m hm1 _ ⟨v, _⟩
    have := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  · refine hrem G fun m hm2 hmq => ?_
    by_cases hnm : Fintype.card V < m
    · have hzero : simpleDirCycleCount G m = 0 := by
        unfold simpleDirCycleCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ _
        have := Fintype.card_le_of_injective f f.injective
        simp at this; omega
      rw [hzero, Nat.cast_zero]
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      positivity
    · push Not at hnm
      have hdesc_le : (((Fintype.card V).descFactorial m : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ m := by
        have hnat : ∀ k : ℕ, (Fintype.card V).descFactorial k ≤ (Fintype.card V) ^ k := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.descFactorial_succ, pow_succ']
            exact Nat.mul_le_mul (Nat.sub_le _ _) ih
        exact_mod_cast hnat m
      have hdesc_pos : (0 : ℝ) < (((Fintype.card V).descFactorial m : ℕ) : ℝ) := by
        exact_mod_cast descFactorial_pos_of_le hnm
      have hd := hdens m hm2 hmq
      rw [← simpleDirCycle_density_eq_sum_flagSOS_indDensityR G] at hd
      have h1 : (simpleDirCycleCount G m : ℝ) <
          η * (((Fintype.card V).descFactorial m : ℕ) : ℝ) := (div_lt_iff₀ hdesc_pos).1 hd
      have h2 : η * (((Fintype.card V).descFactorial m : ℕ) : ℝ) ≤ η * (Fintype.card V : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hdesc_le (le_of_lt hη)
      linarith

end DirectedCycleCountingAndRemoval

/-! ## Section 3: Classical Extremal Stability Benchmarks (Andrásfai–Erdős–Sós, Erdős–Simonovits, & Tournaments) -/

section ClassicalExtremalStability

variable {V : Type*}

/-- Vertex degree in a finite simple graph `G : SimpleGraph V`. -/
noncomputable def sDeg [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u : V => G.Adj v u).card

/-- A simple graph is triangle-free if no three vertices are pairwise adjacent. -/
def IsTriangleFree (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w

/-- A simple graph is bipartite if it possesses a proper 2-coloring `V → Bool`. -/
def IsBipartite (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ u v : V, G.Adj u v → color u ≠ color v

/-- Exact `k`-step walk reachability in a simple graph `G`. -/
def SReachIn (G : SimpleGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, G.Adj u w ∧ SReachIn G k w v

private lemma sReachIn_trans {G : SimpleGraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h1 : SReachIn G k₁ u v) (h2 : SReachIn G k₂ v w) :
    SReachIn G (k₁ + k₂) u w := by
  induction k₁ generalizing u with
  | zero => subst h1; simpa using h2
  | succ k ih =>
    rcases h1 with ⟨z, huz, hzv⟩
    rw [Nat.succ_add]
    exact ⟨z, huz, ih hzv⟩

private lemma sReachIn_symm {G : SimpleGraph V} {k : ℕ} {u v : V}
    (h : SReachIn G k u v) : SReachIn G k v u := by
  induction k generalizing u with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    have h1 : SReachIn G k v w := ih hwv
    have h2 : SReachIn G 1 w u := ⟨u, G.symm.symm _ _ huw, rfl⟩
    exact sReachIn_trans h1 h2

private lemma sReachIn_to_cycle_fun {G : SimpleGraph V} {L : ℕ} (_hL : 1 ≤ L) {v₀ : V}
    (h : SReachIn G L v₀ v₀) :
    ∃ f : Fin L → V, ∀ i : Fin L, G.Adj (f i) (f (cycNext i)) := by
  have hex : ∀ k : ℕ, ∀ u w : V, SReachIn G k u w →
      ∃ g : ℕ → V, g 0 = u ∧ g k = w ∧ ∀ j < k, G.Adj (g j) (g (j + 1)) := by
    intro k
    induction k with
    | zero => intro u w h0; exact ⟨fun _ => u, rfl, h0, fun _ hj => by omega⟩
    | succ k ih =>
      intro u w ⟨z, huz, hzw⟩
      obtain ⟨g', hg0, hgk, hstep⟩ := ih z w hzw
      refine ⟨fun j => if j = 0 then u else g' (j - 1), by simp, by simp [hgk], ?_⟩
      intro j hj
      cases j with
      | zero => simpa [hg0] using huz
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact hstep j' (by omega)
  obtain ⟨g, hg0, hgL, hstep⟩ := hex L v₀ v₀ h
  refine ⟨fun i => g i.val, fun i => ?_⟩
  by_cases hlast : i.val + 1 = L
  · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
    have hgi := hstep i.val i.isLt
    rw [hlast, hgL, ← hg0] at hgi
    simpa [cycNext, hmod] using hgi
  · have hlt : i.val + 1 < L := by omega
    have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
    simpa [cycNext, hmod] using hstep i.val i.isLt

/-- A simple graph with no odd closed walk is bipartite (2-colorable). -/
theorem isBipartite_of_no_odd_closed_walk (G : SimpleGraph V)
    (hnoodd : ∀ k : ℕ, Odd k → ∀ v : V, ¬ SReachIn G k v v) :
    IsBipartite G := by
  let SReach : V → V → Prop := fun u v => ∃ k : ℕ, SReachIn G k u v
  let setoid : Setoid V :=
    { r := SReach
      iseqv :=
        { refl := fun v => ⟨0, rfl⟩
          symm := fun ⟨k, hk⟩ => ⟨k, sReachIn_symm hk⟩
          trans := fun ⟨k₁, h1⟩ ⟨k₂, h2⟩ => ⟨k₁ + k₂, sReachIn_trans h1 h2⟩ } }
  let comp (v : V) : Quotient setoid := Quotient.mk setoid v
  let root (c : Quotient setoid) : V := Quotient.out c
  have hroot_reach : ∀ v : V, SReach (root (comp v)) v := fun v =>
    Quotient.exact (Quotient.out_eq (comp v))
  let color : V → Bool := fun v => decide (∃ k : ℕ, Odd k ∧ SReachIn G k (root (comp v)) v)
  refine ⟨color, fun u v huv heq => ?_⟩
  have hcomp_eq : comp u = comp v := Quotient.sound ⟨1, ⟨v, huv, rfl⟩⟩
  let r := root (comp u)
  have hrv : root (comp v) = r := by dsimp only [r]; rw [hcomp_eq]
  by_cases hu : ∃ k : ℕ, Odd k ∧ SReachIn G k r u
  · have hv : ∃ k : ℕ, Odd k ∧ SReachIn G k r v := by
      have hcu : color u = true := decide_eq_true hu
      have hcv : color v = true := heq.symm.trans hcu
      rw [← hrv]
      exact of_decide_eq_true hcv
    rcases hu with ⟨k₁, hk₁, hw₁⟩
    rcases hv with ⟨k₂, hk₂, hw₂⟩
    have hcyc : SReachIn G (k₁ + 1 + k₂) r r :=
      sReachIn_trans (sReachIn_trans hw₁ ⟨v, huv, rfl⟩) (sReachIn_symm hw₂)
    rcases hk₁ with ⟨a, rfl⟩
    rcases hk₂ with ⟨b, rfl⟩
    exact hnoodd (2 * a + 1 + 1 + (2 * b + 1)) ⟨a + b + 1, by ring⟩ r hcyc
  · have hv : ¬ ∃ k : ℕ, Odd k ∧ SReachIn G k r v := by
      have hcu : color u = false := decide_eq_false hu
      have hcv : color v = false := heq.symm.trans hcu
      rw [← hrv]
      exact of_decide_eq_false hcv
    obtain ⟨k₁, hw₁⟩ := hroot_reach u
    obtain ⟨k₂, hw₂⟩ := hroot_reach v
    rw [hrv] at hw₂
    have hk₁_even : Even k₁ := by
      rcases Nat.even_or_odd k₁ with he | ho
      · exact he
      · exact (hu ⟨k₁, ho, hw₁⟩).elim
    have hk₂_even : Even k₂ := by
      rcases Nat.even_or_odd k₂ with he | ho
      · exact he
      · exact (hv ⟨k₂, ho, hw₂⟩).elim
    have hcyc : SReachIn G (k₁ + 1 + k₂) r r :=
      sReachIn_trans (sReachIn_trans hw₁ ⟨v, huv, rfl⟩) (sReachIn_symm hw₂)
    rcases hk₁_even with ⟨a, rfl⟩
    rcases hk₂_even with ⟨b, rfl⟩
    exact hnoodd (a + a + 1 + (b + b)) ⟨a + b, by ring⟩ r hcyc

/-- **Andrásfai–Erdős–Sós Theorem (1974):**
Every triangle-free finite simple graph on `n` vertices with minimum degree strictly exceeding
`2n / 5` (`2 * n < 5 * deg(v)` for all `v`) is bipartite. -/
theorem andrasfai_erdos_sos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htf : IsTriangleFree G)
    (hminDeg : ∀ v : V, 2 * Fintype.card V < 5 * sDeg G v) :
    IsBipartite G := by
  apply isBipartite_of_no_odd_closed_walk
  by_contra hhas
  push Not at hhas
  have hex : ∃ L : ℕ, Odd L ∧ ∃ v : V, SReachIn G L v v := hhas
  set L : ℕ := Nat.find hex with hL_def
  have hspec := Nat.find_spec hex
  rw [← hL_def] at hspec
  rcases hspec with ⟨hL_odd, v₀, hcyc⟩
  have hmin : ∀ k < L, ¬ (Odd k ∧ ∃ v : V, SReachIn G k v v) := fun k hk =>
    Nat.find_min hex (hL_def ▸ hk)
  have hL_ne1 : L ≠ 1 := by
    intro h1
    rw [h1] at hcyc
    rcases hcyc with ⟨w, hvw, hwv⟩
    exact G.loopless.irrefl v₀ (hwv ▸ hvw)
  have hL_ne3 : L ≠ 3 := by
    intro h3
    rw [h3] at hcyc
    rcases hcyc with ⟨w, hvw, ⟨z, hwz, ⟨u, hzu, huv⟩⟩⟩
    rw [huv] at hzu
    exact htf v₀ w z hvw hwz (G.symm.symm _ _ hzu)
  have hL_ge5 : 5 ≤ L := by
    rcases hL_odd with ⟨m, hm⟩
    omega
  obtain ⟨f, hf⟩ := sReachIn_to_cycle_fun (by omega : 1 ≤ L) hcyc
  -- Walking `t` steps along the cycle `f`
  have hf_walk : ∀ (a : Fin L) (t : ℕ), SReachIn G t (f a) (f (cycShift a t)) := by
    intro a t
    induction t with
    | zero => simp [cycShift_zero, SReachIn]
    | succ t ih =>
      have hstep : G.Adj (f (cycShift a t)) (f (cycShift a (t + 1))) := by
        have heq : cycNext (cycShift a t) = cycShift a (t + 1) := by
          apply Fin.ext
          simp only [cycNext, cycShift, Nat.mod_add_mod, Nat.add_assoc]
        rw [← heq]
        exact hf (cycShift a t)
      exact sReachIn_trans ih ⟨_, hstep, rfl⟩
  -- Key claim: every vertex `x : V` has at most 2 neighbors on the shortest odd cycle `f`
  have hdeg_on_C : ∀ x : V, (Finset.univ.filter fun i : Fin L => G.Adj x (f i)).card ≤ 2 := by
    intro x
    set Sx : Finset (Fin L) := Finset.univ.filter fun i : Fin L => G.Adj x (f i)
    by_contra hgt
    have hr3 : 3 ≤ Sx.card := by omega
    set r : ℕ := Sx.card with hr_def
    let e : Fin r ↪o Fin L := Sx.orderEmbOfFin hr_def.symm
    have he_mem : ∀ t : Fin r, G.Adj x (f (e t)) := fun t =>
      (Finset.mem_filter.1 (Sx.orderEmbOfFin_mem hr_def.symm t)).2
    have he_strict : ∀ t₁ t₂ : Fin r, t₁ < t₂ → (e t₁).val < (e t₂).val :=
      fun _ _ h => e.strictMono h
    let gap (t : Fin r) : ℕ := cycDist L (e t) (e (cycNext t))
    -- Every gap is `≥ 2` (cannot be 0 by injectivity, cannot be 1 by triangle-freeness)
    have hgap_ge2 : ∀ t : Fin r, 2 ≤ gap t := by
      intro t
      have hne_t : t ≠ cycNext t := by
        intro heq
        have hval := congr_arg Fin.val heq
        dsimp only [cycNext] at hval
        by_cases hlt : t.val + 1 < r
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have hlast : t.val + 1 = r := by omega
          rw [hlast, Nat.mod_self] at hval; omega
      have hne_e : e t ≠ e (cycNext t) := fun h => hne_t (e.injective h)
      have hpos : 1 ≤ gap t := cycDist_pos_of_ne hne_e
      have hne1 : gap t ≠ 1 := by
        intro h1
        have hsh : cycNext (e t) = e (cycNext t) := by
          have h2 : cycShift (e t) 1 = e (cycNext t) := by
            rw [← h1]; exact cycShift_cycDist (e t) (e (cycNext t))
          simpa [cycNext, cycShift] using h2
        have hadj_c : G.Adj (f (e t)) (f (e (cycNext t))) := by
          rw [← hsh]; exact hf (e t)
        exact htf x (f (e t)) (f (e (cycNext t))) (he_mem t) hadj_c (he_mem (cycNext t))
      omega
    -- The `r` gaps sum to `L`
    have hgap_sum : ∑ t : Fin r, gap t = L := by
      have hgap_lt : ∀ (j : ℕ) (hj : j + 1 < r),
          gap ⟨j, by omega⟩ = (e ⟨j + 1, hj⟩).val - (e ⟨j, by omega⟩).val := by
        intro j hj
        have hnext : cycNext (⟨j, by omega⟩ : Fin r) = ⟨j + 1, hj⟩ := by
          apply Fin.ext; simp [cycNext, Nat.mod_eq_of_lt hj]
        dsimp only [gap]
        rw [hnext]
        have hlt_v : (e ⟨j, by omega⟩).val < (e ⟨j + 1, hj⟩).val :=
          he_strict ⟨j, by omega⟩ ⟨j + 1, hj⟩ (by simp [Fin.lt_def])
        unfold cycDist
        have h1 : (e ⟨j + 1, hj⟩).val + L - (e ⟨j, by omega⟩).val =
            ((e ⟨j + 1, hj⟩).val - (e ⟨j, by omega⟩).val) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (e ⟨j + 1, hj⟩).isLt; omega)]
      have hgap_last : gap ⟨r - 1, by omega⟩ =
          (e ⟨0, by omega⟩).val + L - (e ⟨r - 1, by omega⟩).val := by
        have hnext : cycNext (⟨r - 1, by omega⟩ : Fin r) = ⟨0, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]
          have : r - 1 + 1 = r := by omega
          rw [this, Nat.mod_self]
        dsimp only [gap]
        rw [hnext]
        have hlt_v : (e ⟨0, by omega⟩).val < (e ⟨r - 1, by omega⟩).val :=
          he_strict ⟨0, by omega⟩ ⟨r - 1, by omega⟩ (by simp [Fin.lt_def]; omega)
        unfold cycDist
        exact Nat.mod_eq_of_lt (by omega)
      let stepDiff (j : ℕ) : ℕ :=
        if hj : j + 1 < r then (e ⟨j + 1, hj⟩).val - (e ⟨j, by omega⟩).val else 0
      have htele : ∀ m : ℕ, (hm : m < r) →
          ∑ j ∈ Finset.range m, stepDiff j =
            (e ⟨m, hm⟩).val - (e ⟨0, by omega⟩).val := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, ih (by omega)]
          have hsd : stepDiff m = (e ⟨m + 1, hm⟩).val - (e ⟨m, by omega⟩).val := by
            dsimp only [stepDiff]; rw [dite_eq_left hm]
          rw [hsd]
          have h1 : (e ⟨0, by omega⟩).val ≤ (e ⟨m, by omega⟩).val := by
            by_cases hm0 : m = 0
            · subst hm0; exact le_rfl
            · exact le_of_lt (he_strict ⟨0, by omega⟩ ⟨m, by omega⟩ (by simp [Fin.lt_def]; omega))
          have h2 : (e ⟨m, by omega⟩).val ≤ (e ⟨m + 1, hm⟩).val :=
            le_of_lt (he_strict ⟨m, by omega⟩ ⟨m + 1, hm⟩ (by simp [Fin.lt_def]))
          omega
      let gapNat (j : ℕ) : ℕ := if hj : j < r then gap ⟨j, hj⟩ else 0
      have hsum_range : ∑ t : Fin r, gap t =
          (∑ j ∈ Finset.range (r - 1), gapNat j) + gap ⟨r - 1, by omega⟩ := by
        have hsplit : ∑ t : Fin r, gap t = ∑ j ∈ Finset.range r, gapNat j := by
          rw [← Fin.sum_univ_eq_sum_range gapNat r]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [gapNat]
          rw [dite_eq_left t.isLt]
        rw [hsplit]
        have hr_eq : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr_eq]
        rw [Finset.sum_range_succ]
        congr 1
        dsimp only [gapNat]
        rw [dite_eq_left (by omega : r - 1 < r)]
      rw [hsum_range]
      have hcongr : ∑ j ∈ Finset.range (r - 1), gapNat j =
          ∑ j ∈ Finset.range (r - 1), stepDiff j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        dsimp only [gapNat, stepDiff]
        rw [dite_eq_left (by omega : j < r), dite_eq_left (by omega : j + 1 < r)]
        exact hgap_lt j (by omega)
      rw [hcongr, htele (r - 1) (by omega), hgap_last]
      have h0le : (e ⟨0, by omega⟩).val ≤ (e ⟨r - 1, by omega⟩).val :=
        le_of_lt (he_strict ⟨0, by omega⟩ ⟨r - 1, by omega⟩ (by simp [Fin.lt_def]; omega))
      omega
    -- Some gap `gap t₀` must be odd (since the sum `L` is odd)
    have hex_odd : ∃ t₀ : Fin r, Odd (gap t₀) := by
      by_contra hall
      push Not at hall
      have heven_all : ∀ t ∈ (Finset.univ : Finset (Fin r)), Even (gap t) := fun t _ =>
        (Nat.even_or_odd (gap t)).resolve_right (hall t)
      have hsum_even : Even (∑ t : Fin r, gap t) := by
        have haux : ∀ s : Finset (Fin r), (∀ t ∈ s, Even (gap t)) → Even (∑ t ∈ s, gap t) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; exact ⟨0, rfl⟩
          | insert a s ha ih =>
            intro h
            rw [Finset.sum_insert ha]
            exact (h a (Finset.mem_insert_self _ _)).add
              (ih fun t ht => h t (Finset.mem_insert_of_mem ht))
        exact haux Finset.univ heven_all
      rw [hgap_sum] at hsum_even
      exact (Nat.not_even_iff_odd.2 hL_odd) hsum_even
    obtain ⟨t₀, ht₀_odd⟩ := hex_odd
    have hrest_ge : 2 * (r - 1) ≤ ∑ t ∈ Finset.univ.erase t₀, gap t := by
      calc
        2 * (r - 1) = (Finset.univ.erase t₀).card * 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ t₀), Finset.card_univ,
              Fintype.card_fin]; ring
        _ = ∑ _t ∈ Finset.univ.erase t₀, 2 := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ Finset.univ.erase t₀, gap t := Finset.sum_le_sum fun t _ => hgap_ge2 t
    have hsum_split : gap t₀ + ∑ t ∈ Finset.univ.erase t₀, gap t = L := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ t₀), hgap_sum]
    have hltL : gap t₀ + 2 < L := by omega
    have hodd2 : Odd (gap t₀ + 2) := by
      rcases ht₀_odd with ⟨a, ha⟩; exact ⟨a + 1, by omega⟩
    -- Build shorter odd closed walk `x → f (e t₀) ⇝ f (e (cycNext t₀)) → x`
    have hwalk_mid : SReachIn G (gap t₀) (f (e t₀)) (f (e (cycNext t₀))) := by
      have h1 := hf_walk (e t₀) (gap t₀)
      rwa [cycShift_cycDist] at h1
    have hshort : SReachIn G (gap t₀ + 2) x x := by
      have h1 : SReachIn G (1 + gap t₀ + 1) x x :=
        sReachIn_trans (sReachIn_trans ⟨f (e t₀), he_mem t₀, rfl⟩ hwalk_mid)
          ⟨x, G.symm.symm _ _ (he_mem (cycNext t₀)), rfl⟩
      convert h1 using 1
      omega
    exact hmin (gap t₀ + 2) hltL ⟨hodd2, x, hshort⟩
  -- Double count incidences `(i, x) ∈ Fin L × V` with `G.Adj (f i) x`
  have hdouble : ∑ i : Fin L, sDeg G (f i) =
      ∑ x : V, (Finset.univ.filter fun i : Fin L => G.Adj x (f i)).card := by
    unfold sDeg
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : G.Adj (f i) x
    · rw [ite_eq_left h, ite_eq_left (G.symm.symm _ _ h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (G.symm.symm _ _ h'))]
  have hlhs : 2 * Fintype.card V * L < 5 * ∑ i : Fin L, sDeg G (f i) := by
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun i _ => hminDeg (f i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum] at hlt
    linarith
  have hrhs : ∑ x : V, (Finset.univ.filter fun i : Fin L => G.Adj x (f i)).card ≤
      2 * Fintype.card V := by
    calc
      ∑ x : V, (Finset.univ.filter fun i : Fin L => G.Adj x (f i)).card
        ≤ ∑ _x : V, 2 := Finset.sum_le_sum fun x _ => hdeg_on_C x
      _ = 2 * Fintype.card V := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  nlinarith

/-! ### Sharp Quantitative Triangle-Free Stability & Erdős–Simonovits Stability -/

/-- Real-valued undirected edge count `e(G) = (1 / 2) * ∑_v deg(v)`. -/
noncomputable def simpleEdgeCount [Fintype V] (G : SimpleGraph V) : ℝ :=
  (∑ v : V, (sDeg G v : ℝ)) / 2

/-- Real-valued internal undirected edge count `e(S)` inside `S`. -/
noncomputable def simpleInternalEdges (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (∑ u ∈ S, ((S.filter fun w => G.Adj u w).card : ℝ)) / 2

/-- Real-valued cross undirected edge count `e(A, B)` between disjoint `A, B`. -/
noncomputable def simpleCrossEdges (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  ∑ a ∈ A, ((B.filter fun b => G.Adj a b).card : ℝ)

/-- Symmetric edit distance between `G` and the complete bipartite graph `K(A, B)`:
`e(A) + e(B) + (|A||B| - e(A, B))`. -/
noncomputable def bipartEditDist (G : SimpleGraph V) (A B : Finset V) : ℝ :=
  simpleInternalEdges G A + simpleInternalEdges G B +
    ((A.card : ℝ) * (B.card : ℝ) - simpleCrossEdges G A B)

/-- **Sharp Quantitative Triangle-Free Stability (Füredi 2015 / Mantel Stability):**
Every triangle-free simple graph `G` on `n` vertices possesses a bipartition `(A, B = univ \ A)`
with `A` independent (`e(A) = 0`),
`e(B) + (|A| - n / 2)² ≤ n² / 4 - e(G)`, and
`bipartEditDist G A B ≤ 3 * (n² / 4 - e(G))`. -/
theorem triangle_free_exact_stability [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htf : IsTriangleFree G) :
    ∃ A : Finset V,
      let B := Finset.univ \ A
      simpleInternalEdges G A = 0 ∧
      simpleInternalEdges G B + ((A.card : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 ≤
        (Fintype.card V : ℝ) ^ 2 / 4 - simpleEdgeCount G ∧
      bipartEditDist G A B ≤ 3 * ((Fintype.card V : ℝ) ^ 2 / 4 - simpleEdgeCount G) := by
  by_cases hV : IsEmpty V
  · refine ⟨∅, ?_, ?_, ?_⟩
    · simp [simpleInternalEdges]
    · simp [simpleInternalEdges, simpleEdgeCount]
    · simp [bipartEditDist, simpleInternalEdges, simpleCrossEdges, simpleEdgeCount]
  · have hne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.univ_nonempty_iff]; exact not_isEmpty_iff.1 hV
    obtain ⟨vstar, _, hmax⟩ := Finset.univ.exists_max_image (sDeg G) hne
    let A : Finset V := Finset.univ.filter fun u => G.Adj vstar u
    let B : Finset V := Finset.univ \ A
    have hA_card : A.card = sDeg G vstar := rfl
    have hB_card : (B.card : ℝ) = (Fintype.card V : ℝ) - (A.card : ℝ) := by
      have hsp : B.card + A.card = Fintype.card V := by
        simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      have hspR : (B.card : ℝ) + (A.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hsp
      linarith
    -- `A = N(v*)` is an independent set because `G` is triangle-free
    have hA_indep : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w := fun u hu w hw hadj =>
      htf vstar u w (Finset.mem_filter.1 hu).2 hadj (Finset.mem_filter.1 hw).2
    have heA0 : simpleInternalEdges G A = 0 := by
      unfold simpleInternalEdges
      have h0 : ∑ u ∈ A, ((A.filter fun w => G.Adj u w).card : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have hemp : A.filter (fun w => G.Adj u w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact fun w hw => hA_indep u hu w hw
        simp [hemp]
      rw [h0]; simp
    -- Cross-edge symmetry `e(A, B) = e(B, A)`
    have hcross_symm : simpleCrossEdges G A B = simpleCrossEdges G B A := by
      unfold simpleCrossEdges
      simp_rw [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases h : G.Adj a b
      · rw [ite_eq_left h, ite_eq_left (G.symm.symm _ _ h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (G.symm.symm _ _ h'))]
    -- Degree decomposition `sDeg G x = d_A(x) + d_B(x)`
    have hdeg_split : ∀ x : V,
        (sDeg G x : ℝ) =
          ((A.filter fun y => G.Adj x y).card : ℝ) +
          ((B.filter fun y => G.Adj x y).card : ℝ) := by
      intro x
      have hunion : (Finset.univ.filter fun y => G.Adj x y) =
          (A.filter fun y => G.Adj x y) ∪ (B.filter fun y => G.Adj x y) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, B,
          Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (A.filter fun y => G.Adj x y) (B.filter fun y => G.Adj x y) :=
        disjoint_sdiff_self_right.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      unfold sDeg
      rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hsumA : ∑ u ∈ A, (sDeg G u : ℝ) = simpleCrossEdges G A B := by
      calc
        ∑ u ∈ A, (sDeg G u : ℝ)
          = ∑ u ∈ A, (((A.filter fun y => G.Adj u y).card : ℝ) +
              ((B.filter fun y => G.Adj u y).card : ℝ)) :=
              Finset.sum_congr rfl fun u _ => hdeg_split u
        _ = (∑ u ∈ A, ((A.filter fun y => G.Adj u y).card : ℝ)) + simpleCrossEdges G A B :=
              Finset.sum_add_distrib
        _ = simpleCrossEdges G A B := by
              have h0 : ∑ u ∈ A, ((A.filter fun y => G.Adj u y).card : ℝ) = 0 := by
                unfold simpleInternalEdges at heA0; linarith
              linarith
    have hsumB : ∑ w ∈ B, (sDeg G w : ℝ) = simpleCrossEdges G A B + 2 * simpleInternalEdges G B := by
      calc
        ∑ w ∈ B, (sDeg G w : ℝ)
          = ∑ w ∈ B, (((A.filter fun y => G.Adj w y).card : ℝ) +
              ((B.filter fun y => G.Adj w y).card : ℝ)) :=
              Finset.sum_congr rfl fun w _ => hdeg_split w
        _ = simpleCrossEdges G B A + ∑ w ∈ B, ((B.filter fun y => G.Adj w y).card : ℝ) :=
              Finset.sum_add_distrib
        _ = simpleCrossEdges G A B + 2 * simpleInternalEdges G B := by
              rw [← hcross_symm]; unfold simpleInternalEdges; ring
    have htot_edges : simpleEdgeCount G = simpleCrossEdges G A B + simpleInternalEdges G B := by
      have huniv : ∑ v : V, (sDeg G v : ℝ) = (∑ u ∈ A, (sDeg G u : ℝ)) + ∑ w ∈ B, (sDeg G w : ℝ) := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ A)]
      unfold simpleEdgeCount
      rw [huniv, hsumA, hsumB]
      ring
    -- Key inequality: `e(G) + e(B) = ∑_{w ∈ B} d(w) ≤ |B| * |A|`
    have hsumB_le : ∑ w ∈ B, (sDeg G w : ℝ) ≤ (B.card : ℝ) * (A.card : ℝ) := by
      calc
        ∑ w ∈ B, (sDeg G w : ℝ)
          ≤ ∑ _w ∈ B, (A.card : ℝ) := Finset.sum_le_sum fun w _ => by
              rw [hA_card]; exact_mod_cast hmax w (Finset.mem_univ w)
        _ = (B.card : ℝ) * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hkey : simpleEdgeCount G + simpleInternalEdges G B ≤ (A.card : ℝ) * (B.card : ℝ) := by
      linarith
    have hid : (A.card : ℝ) * (B.card : ℝ) =
        (Fintype.card V : ℝ) ^ 2 / 4 - ((A.card : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 := by
      rw [hB_card]; ring
    have heB_nn : 0 ≤ simpleInternalEdges G B := by
      unfold simpleInternalEdges
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
    refine ⟨A, heA0, ?_, ?_⟩
    · linarith
    · unfold bipartEditDist
      have hsq_nn : 0 ≤ ((A.card : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 := sq_nonneg _
      linarith

/-- **Mantel's Theorem (1907)** as a 1-line corollary of `triangle_free_exact_stability`. -/
theorem mantel_of_exact_stability [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htf : IsTriangleFree G) :
    simpleEdgeCount G ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
  obtain ⟨A, _, hstab, _⟩ := triangle_free_exact_stability G htf
  have heB_nn : 0 ≤ simpleInternalEdges G (Finset.univ \ A) := by
    unfold simpleInternalEdges
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
  have hsq_nn : 0 ≤ ((A.card : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 := sq_nonneg _
  linarith

/-- **Erdős–Simonovits Triangle-Free Stability Theorem:**
For every `ε > 0`, there exists `η > 0` such that every triangle-free simple graph on `n` vertices
with at least `(1 / 4 - η) n²` edges is within `ε n²` edge-edits of a balanced complete bipartite
graph `K(A, B)` with `||A| - n / 2| ≤ ε n`. -/
theorem triangle_free_stability {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        IsTriangleFree G →
        (1 / 4 - η) * (Fintype.card V : ℝ) ^ 2 ≤ simpleEdgeCount G →
        ∃ A : Finset V,
          bipartEditDist G A (Finset.univ \ A) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
          |(A.card : ℝ) - (Fintype.card V : ℝ) / 2| ≤ ε * (Fintype.card V : ℝ) := by
  let η : ℝ := min (ε / 3) (ε ^ 2)
  have hη : 0 < η := lt_min (by linarith) (sq_pos_of_pos hε)
  refine ⟨η, hη, ?_⟩
  intro V _ _ G htf hedge
  obtain ⟨A, _, hstab, hedit⟩ := triangle_free_exact_stability G htf
  have heB_nn : 0 ≤ simpleInternalEdges G (Finset.univ \ A) := by
    unfold simpleInternalEdges
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
  have hgap : (Fintype.card V : ℝ) ^ 2 / 4 - simpleEdgeCount G ≤ η * (Fintype.card V : ℝ) ^ 2 := by
    linarith
  refine ⟨A, ?_, ?_⟩
  · have h3 : 3 * η ≤ ε := by linarith [min_le_left (ε / 3) (ε ^ 2)]
    have hmul : 3 * η * (Fintype.card V : ℝ) ^ 2 ≤ ε * (Fintype.card V : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    linarith
  · have hsq : ((A.card : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 ≤ (ε * (Fintype.card V : ℝ)) ^ 2 := by
      have hη2 : η ≤ ε ^ 2 := min_le_right _ _
      have hmul : η * (Fintype.card V : ℝ) ^ 2 ≤ ε ^ 2 * (Fintype.card V : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
      nlinarith
    have hnn : 0 ≤ ε * (Fintype.card V : ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith

/-- Symmetric digraph associated to a simple graph `G : SimpleGraph V`. -/
def simpleToDigraph (G : SimpleGraph V) : Digraph V where
  adj u v := G.Adj u v
  loopless v := G.loopless.irrefl v

/-- **Near-Triangle-Free Stability (Removal Lemma + Erdős–Simonovits Stability):**
For every `ε > 0`, there exists `η > 0` such that EVERY simple graph `G` on `n` vertices with
fewer than `η n³` labeled triangles and at least `(1 / 4 - η) n²` edges is within `ε n²`
edge-edits of a balanced complete bipartite graph `K(A, B)` with `||A| - n / 2| ≤ ε n`. -/
theorem near_triangle_free_stability {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        (simpleDirCycleCount (simpleToDigraph G) 3 : ℝ) < η * (Fintype.card V : ℝ) ^ 3 →
        (1 / 4 - η) * (Fintype.card V : ℝ) ^ 2 ≤ simpleEdgeCount G →
        ∃ A : Finset V,
          bipartEditDist G A (Finset.univ \ A) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
          |(A.card : ℝ) - (Fintype.card V : ℝ) / 2| ≤ ε * (Fintype.card V : ℝ) := by
  let δ : ℝ := min (ε / 8) (ε ^ 2 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨η₀, hη₀, hrem⟩ := directed_cycle_removal_lemma (le_refl 3) hδ
  let η : ℝ := min η₀ δ
  have hη : 0 < η := lt_min hη₀ hδ
  refine ⟨η, hη, ?_⟩
  intro V _ _ G htri hedge
  have htri' : (simpleDirCycleCount (simpleToDigraph G) 3 : ℝ) < η₀ * (Fintype.card V : ℝ) ^ 3 := by
    have hmul : η * (Fintype.card V : ℝ) ^ 3 ≤ η₀ * (Fintype.card V : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
  obtain ⟨D', hD'sub, hD'del, hD'zero⟩ := hrem (simpleToDigraph G) htri'
  -- Symmetrized simple subgraph `G'` keeping `{u, v}` iff BOTH `(u, v)` and `(v, u)` survive in `D'`
  let G' : SimpleGraph V :=
    { Adj := fun u v => D'.adj u v ∧ D'.adj v u
      symm := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
      loopless := ⟨fun v h => D'.loopless v h.1⟩ }
  have hG'_sub : ∀ u v : V, G'.Adj u v → G.Adj u v := fun u v h => hD'sub u v h.1
  have hG'_tf : IsTriangleFree G' := by
    intro u v w huv hvw huw
    have hne_uv : u ≠ v := G'.ne_of_adj huv
    have hne_vw : v ≠ w := G'.ne_of_adj hvw
    have hne_uw : u ≠ w := G'.ne_of_adj huw
    let φ : Fin 3 ↪ V := ⟨![u, v, w], by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    have hcyc : IsSimpleDirCycle D' 3 φ := by
      intro i; fin_cases i
      · exact huv.1
      · exact hvw.1
      · exact huw.2
    have hpos : 0 < simpleDirCycleCount D' 3 :=
      Finset.card_pos.2 ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcyc⟩⟩
    omega
  -- Compare `G` and `G'`: at most `2 * |arcSet (simpleToDigraph G) \ arcSet D'|` ordered pairs differ
  let diffPairs : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2
  have hdiff_le : (diffPairs.card : ℝ) ≤ 2 * δ * (Fintype.card V : ℝ) ^ 2 := by
    let del := arcSet (simpleToDigraph G) \ arcSet D'
    have hsub : diffPairs ⊆ del ∪ del.image Prod.swap := by
      intro ⟨u, v⟩ hp
      rcases (Finset.mem_filter.1 hp).2 with ⟨huv, hnot⟩
      by_cases h1 : D'.adj u v
      · have h2 : ¬ D'.adj v u := fun h => hnot ⟨h1, h⟩
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, u), ?_, rfl⟩)
        exact Finset.mem_sdiff.2 ⟨mem_arcSet.2 (G.symm.symm _ _ huv), fun hm => h2 (mem_arcSet.1 hm)⟩
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.2 ⟨mem_arcSet.2 huv, fun hm => h1 (mem_arcSet.1 hm)⟩)
    have hnat : diffPairs.card ≤ 2 * del.card := by
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : (del.image Prod.swap).card ≤ del.card := Finset.card_image_le
      omega
    have hcast : (diffPairs.card : ℝ) ≤ 2 * (del.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hdeg_diff : ∑ v : V, (sDeg G v : ℝ) - ∑ v : V, (sDeg G' v : ℝ) = (diffPairs.card : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ v : V, (sDeg G v : ℝ) - (sDeg G' v : ℝ) =
        ((Finset.univ.filter fun u : V => G.Adj v u ∧ ¬ G'.Adj v u).card : ℝ) := by
      intro v
      have hsub : (Finset.univ.filter fun u : V => G'.Adj v u) ⊆
          (Finset.univ.filter fun u : V => G.Adj v u) :=
        fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hG'_sub v u (Finset.mem_filter.1 hu).2⟩
      have hsdiff : (Finset.univ.filter fun u : V => G.Adj v u) \
          (Finset.univ.filter fun u : V => G'.Adj v u) =
          Finset.univ.filter fun u : V => G.Adj v u ∧ ¬ G'.Adj v u := by
        ext u; simp [Finset.mem_sdiff, Finset.mem_filter]
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      rw [hsdiff] at hc
      have hG'eq : (Finset.univ.filter fun u : V => G'.Adj v u).card = sDeg G' v := by
        unfold sDeg; congr 1; ext u; simp
      have hGeq : (Finset.univ.filter fun u : V => G.Adj v u).card = sDeg G v := rfl
      rw [hG'eq, hGeq] at hc
      have hcR : ((Finset.univ.filter fun u : V => G.Adj v u ∧ ¬ G'.Adj v u).card : ℝ) +
          (sDeg G' v : ℝ) = (sDeg G v : ℝ) := by exact_mod_cast hc
      linarith
    rw [Finset.sum_congr rfl fun v _ => hpt v, ← Nat.cast_sum]
    congr 1
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_prod_type']
    symm
    exact Finset.card_filter _ _
  have hedge' : simpleEdgeCount G - δ * (Fintype.card V : ℝ) ^ 2 ≤ simpleEdgeCount G' := by
    unfold simpleEdgeCount; linarith
  -- Apply sharp triangle-free stability to `G'`
  obtain ⟨A, _, hstab', hedit'⟩ := triangle_free_exact_stability G' hG'_tf
  let B := Finset.univ \ A
  have heB'_nn : 0 ≤ simpleInternalEdges G' B := by
    unfold simpleInternalEdges
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
  have hgap' : (Fintype.card V : ℝ) ^ 2 / 4 - simpleEdgeCount G' ≤
      (η + δ) * (Fintype.card V : ℝ) ^ 2 := by linarith
  -- Compare `bipartEditDist G A B` with `bipartEditDist G' A B`
  have hedit_diff : bipartEditDist G A B - bipartEditDist G' A B ≤ δ * (Fintype.card V : ℝ) ^ 2 := by
    have hcross_mono : simpleCrossEdges G' A B ≤ simpleCrossEdges G A B := by
      unfold simpleCrossEdges
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases h' : G'.Adj a b
      · rw [ite_eq_left h', ite_eq_left (hG'_sub a b h')]
      · rw [ite_eq_right h']
        split_ifs <;> norm_num
    have hint_diff : (simpleInternalEdges G A - simpleInternalEdges G' A) +
        (simpleInternalEdges G B - simpleInternalEdges G' B) ≤ (diffPairs.card : ℝ) / 2 := by
      have hsub_union :
          ((A ×ˢ A).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) ∪
          ((B ×ˢ B).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) ⊆ diffPairs := by
        intro p hp
        rcases Finset.mem_union.1 hp with h1 | h2
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h1).2⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h2).2⟩
      have hdisj : Disjoint
          ((A ×ˢ A).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2)
          ((B ×ˢ B).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact Finset.disjoint_left.1 disjoint_sdiff_self_right
          (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).1
          (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).1
      have hset_diff : ∀ S : Finset V,
          2 * (simpleInternalEdges G S - simpleInternalEdges G' S) =
            (((S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2).card : ℝ) := by
        intro S
        have hG'_eq : simpleInternalEdges G' S =
            (∑ u ∈ S, ((S.filter fun w => G'.Adj u w).card : ℝ)) / 2 := by
          unfold simpleInternalEdges
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          congr 2; ext w; simp
        have hG_eq : simpleInternalEdges G S =
            (∑ u ∈ S, ((S.filter fun w => G.Adj u w).card : ℝ)) / 2 := rfl
        have hdiv2 : 2 * (simpleInternalEdges G S - simpleInternalEdges G' S) =
            (∑ u ∈ S, ((S.filter fun w => G.Adj u w).card : ℝ)) -
            (∑ u ∈ S, ((S.filter fun w => G'.Adj u w).card : ℝ)) := by
          rw [hG_eq, hG'_eq]; ring
        rw [hdiv2, ← Finset.sum_sub_distrib]
        have hptS : ∀ u ∈ S,
            ((S.filter fun w => G.Adj u w).card : ℝ) -
            ((S.filter fun w => G'.Adj u w).card : ℝ) =
            ((S.filter fun w => G.Adj u w ∧ ¬ G'.Adj u w).card : ℝ) := by
          intro u _
          have hsub : (S.filter fun w => G'.Adj u w) ⊆ (S.filter fun w => G.Adj u w) :=
            fun w hw => Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hw).1, hG'_sub u w (Finset.mem_filter.1 hw).2⟩
          have hsdiff : (S.filter fun w => G.Adj u w) \ (S.filter fun w => G'.Adj u w) =
              S.filter fun w => G.Adj u w ∧ ¬ G'.Adj u w := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
          have hc := Finset.card_sdiff_add_card_eq_card hsub
          rw [hsdiff] at hc
          have hcR : ((S.filter fun w => G.Adj u w ∧ ¬ G'.Adj u w).card : ℝ) +
              ((S.filter fun w => G'.Adj u w).card : ℝ) =
              ((S.filter fun w => G.Adj u w).card : ℝ) := by exact_mod_cast hc
          linarith
        rw [Finset.sum_congr rfl hptS, ← Nat.cast_sum]
        congr 1
        simp_rw [Finset.card_filter]
        rw [Finset.sum_product]
      have hcard_le :
          (((A ×ˢ A).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2).card : ℝ) +
          (((B ×ˢ B).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2).card : ℝ) ≤
          (diffPairs.card : ℝ) := by
        have hnat : ((A ×ˢ A).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2).card +
            ((B ×ˢ B).filter fun p => G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2).card ≤ diffPairs.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsub_union
        exact_mod_cast hnat
      linarith [hset_diff A, hset_diff B]
    unfold bipartEditDist
    linarith
  refine ⟨A, ?_, ?_⟩
  · have hη_le : η ≤ δ := min_le_right _ _
    have h8δ : 8 * δ ≤ ε := by linarith [min_le_left (ε / 8) (ε ^ 2 / 2)]
    have hmul : (3 * (η + δ) + δ) * (Fintype.card V : ℝ) ^ 2 ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
      have : 3 * (η + δ) + δ ≤ ε := by linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith
  · have hη_le : η ≤ δ := min_le_right _ _
    have h2δ : 2 * δ ≤ ε ^ 2 := by linarith [min_le_right (ε / 8) (ε ^ 2 / 2)]
    have hsq : ((A.card : ℝ) - (Fintype.card V : ℝ) / 2) ^ 2 ≤ (ε * (Fintype.card V : ℝ)) ^ 2 := by
      have hmul : (η + δ) * (Fintype.card V : ℝ) ^ 2 ≤ ε ^ 2 * (Fintype.card V : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      nlinarith
    have hnn : 0 ≤ ε * (Fintype.card V : ℝ) := by positivity
    rw [abs_le]
    constructor <;> nlinarith

/-! ### Directed 2-Cycle / Digon-Free Density Stability & Tournament Regularity Stability -/

/-- **Directed 2-Cycle / Digon-Free Stability:**
Every finite digraph `G` on `n` vertices with at most `η₁ n²` labeled digons (`simpleDirCycleCount G 2`)
and at least `(1 / 2 - η₂) n²` arcs is within `(2 η₁ + η₂) n²` arc-edits of a tournament `T`
(removing `≤ η₁ n²` digon arcs and adding `≤ (η₁ + η₂) n²` missing orientation arcs). -/
theorem digon_free_stability [Fintype V] [DecidableEq V] (G : Digraph V)
    {η₁ η₂ : ℝ}
    (hdig : (simpleDirCycleCount G 2 : ℝ) ≤ η₁ * (Fintype.card V : ℝ) ^ 2)
    (hdens : (1 / 2 - η₂) * (Fintype.card V : ℝ) ^ 2 ≤ ((arcSet G).card : ℝ)) :
    ∃ T : Digraph V,
      GaloisResidual.IsTournament T ∧
      ((arcSet G \ arcSet T).card : ℝ) ≤ η₁ * (Fintype.card V : ℝ) ^ 2 ∧
      ((arcSet T \ arcSet G).card : ℝ) ≤ (η₁ + η₂) * (Fintype.card V : ℝ) ^ 2 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₁ : Digraph V :=
    { adj := fun u v => G.adj u v ∧ ¬ G.adj v u
      loopless := fun v h => G.loopless v h.1 }
  let T : Digraph V :=
    { adj := fun u v => G₁.adj u v ∨ (u ≠ v ∧ ¬ G₁.adj u v ∧ ¬ G₁.adj v u ∧ (e u).val < (e v).val)
      loopless := fun v h => by
        rcases h with h1 | ⟨hne, _⟩
        · exact G₁.loopless v h1
        · exact hne rfl }
  have hT_tour : GaloisResidual.IsTournament T := by
    refine ⟨?_, ?_⟩
    · intro u v huv hvu
      rcases huv with h1 | ⟨_, hn1, hn2, hlt1⟩ <;> rcases hvu with h2 | ⟨_, hn3, hn4, hlt2⟩
      · exact h1.2 h2.1
      · exact hn4 h1
      · exact hn2 h2
      · omega
    · intro u v huv
      by_cases h1 : G₁.adj u v
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : G₁.adj v u
        · exact Or.inr (Or.inl h2)
        · have hne_val : (e u).val ≠ (e v).val := fun h => huv (e.injective (Fin.ext h))
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · exact Or.inl (Or.inr ⟨huv, h1, h2, hlt⟩)
          · exact Or.inr (Or.inr ⟨huv.symm, h2, h1, hgt⟩)
  -- `arcSet G₁ ⊆ arcSet T`, so `arcSet G \ arcSet T ⊆ arcSet G \ arcSet G₁`
  have hG1_sub_T : Subdigraph G₁ T := fun _ _ h => Or.inl h
  have hdel_le : ((arcSet G \ arcSet T).card : ℝ) ≤ (simpleDirCycleCount G 2 : ℝ) := by
    have hsub1 : arcSet G \ arcSet T ⊆ arcSet G \ arcSet G₁ :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (arcSet_mono hG1_sub_T)
    have hsub2 : arcSet G \ arcSet G₁ ⊆
        (Finset.univ.filter fun φ : Fin 2 ↪ V => IsSimpleDirCycle G 2 φ).image
          (fun φ => (φ 0, φ 1)) := by
      intro p hp
      have h1 : G.adj p.1 p.2 := mem_arcSet.1 (Finset.mem_sdiff.1 hp).1
      have hnot : ¬ G₁.adj p.1 p.2 := fun h => (Finset.mem_sdiff.1 hp).2 (mem_arcSet.2 h)
      have h2 : G.adj p.2 p.1 := by by_contra hn; exact hnot ⟨h1, hn⟩
      have hne : p.1 ≠ p.2 := fun heq => G.loopless p.1 (heq ▸ h1)
      let φ : Fin 2 ↪ V := ⟨![p.1, p.2], by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
      refine Finset.mem_image.2 ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩, rfl⟩
      fin_cases i
      · exact h1
      · exact h2
    have hnat : (arcSet G \ arcSet T).card ≤ simpleDirCycleCount G 2 :=
      (Finset.card_le_card (hsub1.trans hsub2)).trans Finset.card_image_le
    exact_mod_cast hnat
  -- Exact arc count of any tournament: `2 * |arcSet T| = n * (n - 1) ≤ n²`
  have hT_arcs : 2 * (arcSet T).card = Fintype.card V * (Fintype.card V - 1) := by
    have hrev : (arcSet T).card = (arcSet T.op).card := by
      refine Finset.card_bij (fun p _ => p.swap)
        (fun p hp => mem_arcSet.2 (show T.op.adj p.2 p.1 from mem_arcSet.1 hp))
        (fun _ _ _ _ h => Prod.swap_injective h)
        (fun p hp => ⟨p.swap, mem_arcSet.2 (show T.adj p.2 p.1 from mem_arcSet.1 hp),
          Prod.swap_swap p⟩)
    have hdisj : Disjoint (arcSet T) (arcSet T.op) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hT_tour.1 p.1 p.2 (mem_arcSet.1 hp1) (mem_arcSet.1 hp2)
    have hunion : arcSet T ∪ arcSet T.op = Finset.univ.filter fun p : V × V => p.1 ≠ p.2 := by
      ext ⟨u, v⟩
      simp only [Finset.mem_union, mem_arcSet, Digraph.op, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (h | h) <;> (intro heq; subst heq; exact T.loopless u h)
      · exact hT_tour.2 u v
    have hcard_off : (Finset.univ.filter fun p : V × V => p.1 ≠ p.2).card =
        Fintype.card V * (Fintype.card V - 1) := by
      have h1 : (Finset.univ.filter fun p : V × V => p.1 ≠ p.2) =
          Finset.univ.biUnion fun u : V => (Finset.univ.erase u).image (fun v => (u, v)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_erase, and_true, Prod.mk.injEq]
        constructor
        · intro hne; exact ⟨u, v, hne.symm, rfl, rfl⟩
        · rintro ⟨_, _, hne, rfl, rfl⟩; exact hne.symm
      rw [h1, Finset.card_biUnion]
      · have h2 : ∀ u ∈ (Finset.univ : Finset V),
            ((Finset.univ.erase u).image (fun v => (u, v))).card = Fintype.card V - 1 := by
          intro u _
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_off, ← hrev] at hsum
    omega
  have hT_le : ((arcSet T).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
    have hnat : 2 * (arcSet T).card ≤ Fintype.card V * Fintype.card V := by
      rw [hT_arcs]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    have hcast : 2 * ((arcSet T).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      simpa [sq] using (by exact_mod_cast hnat : (2 * (arcSet T).card : ℝ) ≤ _)
    linarith
  -- `|arcSet T \ arcSet G| = |arcSet T| - |arcSet G ∩ arcSet T| = |arcSet T| - |arcSet G| + |arcSet G \ arcSet T|`
  have hdiff_id : ((arcSet T \ arcSet G).card : ℝ) + ((arcSet G).card : ℝ) =
      ((arcSet T).card : ℝ) + ((arcSet G \ arcSet T).card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_inter (arcSet T) (arcSet G)
    have h2 := Finset.card_sdiff_add_card_inter (arcSet G) (arcSet T)
    rw [Finset.inter_comm] at h2
    have hnat : (arcSet T \ arcSet G).card + (arcSet G).card =
        (arcSet T).card + (arcSet G \ arcSet T).card := by omega
    exact_mod_cast hnat
  exact ⟨T, hT_tour, hdel_le.trans hdig, by linarith⟩

/-- **Tournament Regularity Stability (Bridged to `DATG.Core.FlagSOS.tournament_c3_variance_identity`):**
For every finite tournament `G` (`FlagSOS.IsTournament G`) on `n` vertices and `η ≥ 0` with
`c3UnordCount G ≥ (1 / 24 - η) n³`, the out-degree variance satisfies
`∑ v, (2 * degOut G v - (n - 1))² ≤ 8 * η * n³`, and for every `γ > 0`, at most
`(8 * η / γ²) * n` vertices deviate from `(n - 1) / 2` by more than `(γ / 2) * n`. -/
theorem tournament_regularity_stability [Fintype V] (G : Digraph V)
    (hT : FlagSOS.IsTournament G) {η : ℝ}
    (hc3 : (1 / 24 - η) * (Fintype.card V : ℝ) ^ 3 ≤ (c3UnordCount G : ℝ)) :
    (∑ v : V, (2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 ≤
      8 * η * (Fintype.card V : ℝ) ^ 3) ∧
    ∀ {γ : ℝ}, 0 < γ →
      ((Finset.univ.filter fun v : V =>
          γ * (Fintype.card V : ℝ) < |2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)|).card : ℝ) ≤
        (8 * η / γ ^ 2) * (Fintype.card V : ℝ) := by
  have hidZ := tournament_c3_variance_identity G hT
  have hidR : 24 * (c3UnordCount G : ℝ) +
      3 * ∑ v : V, (2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 1) := by
    have hcast := congr_arg (Int.cast (R := ℝ)) hidZ
    push_cast at hcast
    exact hcast
  have hvar : ∑ v : V, (2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 ≤
      8 * η * (Fintype.card V : ℝ) ^ 3 := by
    have hn_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨hvar, fun {γ} hγ => ?_⟩
  let bad := Finset.univ.filter fun v : V =>
    γ * (Fintype.card V : ℝ) < |2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)|
  by_cases hn0 : Fintype.card V = 0
  · have hbad0 : bad = ∅ := by
      have : IsEmpty V := Fintype.card_eq_zero_iff.1 hn0
      exact Finset.eq_empty_of_isEmpty bad
    change (bad.card : ℝ) ≤ (8 * η / γ ^ 2) * (Fintype.card V : ℝ)
    rw [hbad0, hn0]; simp
  · have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hmarkov : (γ * (Fintype.card V : ℝ)) ^ 2 * (bad.card : ℝ) ≤
        8 * η * (Fintype.card V : ℝ) ^ 3 := by
      calc
        (γ * (Fintype.card V : ℝ)) ^ 2 * (bad.card : ℝ)
          = ∑ _v ∈ bad, (γ * (Fintype.card V : ℝ)) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ bad, (2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hlt := (Finset.mem_filter.1 hv).2
              have h1 : (γ * (Fintype.card V : ℝ)) ^ 2 ≤
                  |2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)| ^ 2 := by
                have hnn : 0 ≤ γ * (Fintype.card V : ℝ) := by positivity
                nlinarith
              simpa [sq_abs] using h1
        _ ≤ ∑ v : V, (2 * (degOut G v : ℝ) - ((Fintype.card V : ℝ) - 1)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => sq_nonneg _
        _ ≤ 8 * η * (Fintype.card V : ℝ) ^ 3 := hvar
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hγ)]
    have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hnpos
    nlinarith

end ClassicalExtremalStability

/-! ## Section 4: Quantitative Regularity–Stability–Exactness Pipeline Bridged to `DATG.Core.MeasuredStability` -/

section RegularityStabilityExactnessPipeline

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Averaged weighted missing-link discrepancy energy of a partition `part : ι → Finset V`
against a prescribed template relation `T : ι → ι → Prop` under total weight `ν`. -/
noncomputable def weightedMissingLinkEnergy {ι : Type*} [Fintype ι]
    (D : Digraph V) (T : ι → ι → Prop) (ν : V → ℝ) (part : ι → Finset V) : ℝ :=
  ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
    ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x)

/-- Exact identity expressing `weightedMissingLinkEnergy` for constant weight `ν x = c` in terms
of Pillar 1's directed pair densities `dirDensity D (part e.1) (part e.2)`. -/
lemma weightedMissingLinkEnergy_const {ι : Type*} [Fintype ι]
    (D : Digraph V) (T : ι → ι → Prop) (c : ℝ) (part : ι → Finset V) :
    weightedMissingLinkEnergy D T (fun _ => c) part =
      c ^ 2 * ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
        ((part e.1).card : ℝ) * ((part e.2).card : ℝ) *
          (1 - dirDensity D (part e.1) (part e.2)) := by
  unfold weightedMissingLinkEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hinner : ∀ x ∈ part e.1,
      c * mass (fun _ => c) (part e.2 \ outNbhd D x) =
        c ^ 2 * (((part e.2).card : ℝ) - ((part e.2).filter fun y => D.adj x y).card) := by
    intro x _
    unfold mass
    rw [Finset.sum_const, nsmul_eq_mul]
    have hfilt : part e.2 \ outNbhd D x = (part e.2).filter fun y => ¬ D.adj x y := by
      ext y; simp [Finset.mem_sdiff, Finset.mem_filter, mem_outNbhd]
    have hsp := Finset.card_filter_add_card_filter_not (s := part e.2) (fun y => D.adj x y)
    have hspR : (((part e.2).filter fun y => D.adj x y).card : ℝ) +
        (((part e.2).filter fun y => ¬ D.adj x y).card : ℝ) = ((part e.2).card : ℝ) := by
      exact_mod_cast hsp
    rw [hfilt]
    have hdiff : (((part e.2).filter fun y => ¬ D.adj x y).card : ℝ) =
        ((part e.2).card : ℝ) - (((part e.2).filter fun y => D.adj x y).card : ℝ) := by linarith
    rw [hdiff]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← dirKernelSum_eq_sum_outDeg,
    ← mul_kernelDensity_eq_kernelSum]
  unfold dirDensity
  ring

/-- **General Weighted Edit-Distance Stability-to-Exactness Theorem:**
Directly invokes `DATG.Core.MeasuredStability.twoWeight_interval_cleanup_of_edit_distance`:
if a `QFree D q` digraph (`q ≥ 3, d ≥ 1, m = q * d + 1`) possesses a partition `part : Fin m → Finset V`
whose averaged weighted missing-link energy against the cyclic-interval template `I(m, d)` is at
most `(cleanupEta q d)² / 8` (under approximate primal/dual load bounds and the `q = 3` discrepancy
guard), then it snaps to **exact zero-error cyclic-interval cross-arc rigidity**. -/
theorem regularity_edit_stability_to_exact_interval_core {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (part : Fin (q * d + 1) → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (hw_load : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hp_load : ∀ x : V, p x + (q : ℝ) * mass p (inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hw_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass w (part i) ∧
      mass w (part i) ≤ 1 + cleanupEta q d / 2)
    (hp_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass p (part i) ∧
      mass p (part i) ≤ 1 + cleanupEta q d / 2)
    (henergy : weightedMissingLinkEnergy D (CyclicIntervalRel (q * d + 1) d)
        (fun x => w x + p x) part ≤ (cleanupEta q d) ^ 2 / 8)
    (hdisc : q = 3 → ∀ i, ∑ x ∈ part i, max (w x - p x) 0 ≤ 1 / 16) :
    ∃ K : Fin (q * d + 1) → Finset V, ∃ label : V → Fin (q * d + 1),
      (∀ i, K i ⊆ part i) ∧
      (∀ i, 1 - cleanupEta q d ≤ mass w (K i)) ∧
      (∀ i, ∀ u ∈ K i, label u = i) ∧
      (∀ x y : V, D.adj x y → label x ≠ label y →
        CyclicIntervalRel (q * d + 1) d (label x) (label y)) :=
  twoWeight_interval_cleanup_of_edit_distance hq hd D hQFree w p hw hp part hpart_disj
    hpart_cover hw_load hp_load hw_part hp_part henergy hdisc

/-- **Exactness Contradicts Strict Global Load Excess:**
Under the hypotheses of `regularity_edit_stability_to_exact_interval_core`, if every nonempty
proper induced subset `S ⊂ V` contains a vertex satisfying `w x + q * mass w (outNbhd D x ∩ S) ≤ mass w S`,
then strict global load excess `∀ x, mass w Finset.univ < w x + q * mass w (outNbhd D x)` is
impossible. -/
theorem regularity_edit_stability_contradicts_excess {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (part : Fin (q * d + 1) → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (hw_load : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hp_load : ∀ x : V, p x + (q : ℝ) * mass p (inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hw_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass w (part i) ∧
      mass w (part i) ≤ 1 + cleanupEta q d / 2)
    (hp_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass p (part i) ∧
      mass p (part i) ≤ 1 + cleanupEta q d / 2)
    (henergy : weightedMissingLinkEnergy D (CyclicIntervalRel (q * d + 1) d)
        (fun x => w x + p x) part ≤ (cleanupEta q d) ^ 2 / 8)
    (hdisc : q = 3 → ∀ i, ∑ x ∈ part i, max (w x - p x) 0 ≤ 1 / 16)
    (hproper_inner : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, w x + (q : ℝ) * mass w (outNbhd D x ∩ S) ≤ mass w S)
    (hexcess : ∀ x : V, mass w Finset.univ < w x + (q : ℝ) * mass w (outNbhd D x)) :
    False := by
  obtain ⟨K, label, _, hKw, hext, hcross⟩ :=
    regularity_edit_stability_to_exact_interval_core hq hd D hQFree w p hw hp part hpart_disj
      hpart_cover hw_load hp_load hw_part hp_part henergy hdisc
  have hη_lt1 : cleanupEta q d < 1 := by
    unfold cleanupEta
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hm4 : (4 : ℝ) ≤ ((q * d + 1 : ℕ) : ℝ) := by
      have : 4 ≤ q * d + 1 := by nlinarith
      exact_mod_cast this
    rw [div_lt_one (by positivity)]
    nlinarith
  have hK_ne : ∀ i : Fin (q * d + 1), (K i).Nonempty := fun i =>
    nonempty_of_mass_pos (by linarith [hKw i])
  obtain ⟨x, hx⟩ := partition_interval_inner_closure D w hw label hcross fun i => by
    let Vi := Finset.univ.filter fun x : V => label x = i
    have hVi_ne : Vi.Nonempty := by
      obtain ⟨u, hu⟩ := hK_ne i
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hext i u hu⟩⟩
    have hVi_proper : Vi ≠ Finset.univ := by
      intro huniv
      let j : Fin (q * d + 1) := cycShift i 1
      have hji : j ≠ i := by
        intro heq
        have h1 := congr_arg (cycDist (q * d + 1) i) heq
        have hm_gt1 : 1 < q * d + 1 := by nlinarith
        rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hm_gt1, cycDist_self] at h1
        omega
      obtain ⟨v, hv⟩ := hK_ne j
      have hv_in : v ∈ Vi := huniv ▸ Finset.mem_univ v
      exact hji ((hext j v hv).symm.trans (Finset.mem_filter.1 hv_in).2)
    exact hproper_inner Vi hVi_ne hVi_proper
  linarith [hexcess x]

/-- **Uniform Regularity-Block Density Snap-to-Exactness Theorem:**
Bridges Pillar 1's directed pair density `dirDensity D (part i) (part j)` directly to Pillar 4's
`MeasuredStability.twoWeight_interval_cleanup_of_edit_distance`:
if a `QFree D q` digraph (`q ≥ 3, d ≥ 1, m = q * d + 1`) on `n ≥ 1` vertices has a near-balanced
partition `part : Fin m → Finset V` with minimum out/in-degree `1 + q d±(x) ≥ (1 - 1 / (32 m)) n`
and averaged cross-block density deficit
`∑_{e ∈ I(m, d)} (|part e.1| |part e.2| / n²) (1 - dirDensity D (part e.1) (part e.2)) ≤ η² / (32 m²)`
(where `η = cleanupEta q d`), then `D` snaps to **exact zero-error cyclic-interval cross-arc
rigidity** (the `q = 3` discrepancy guard is discharged automatically by `w = p`). -/
theorem uniform_block_density_to_exact_interval_core {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q) (hn : 1 ≤ Fintype.card V)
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
    ∃ K : Fin (q * d + 1) → Finset V, ∃ label : V → Fin (q * d + 1),
      (∀ i, K i ⊆ part i) ∧
      (∀ i, (1 - cleanupEta q d) * ((Fintype.card V : ℝ) / ((q * d + 1 : ℕ) : ℝ)) ≤
        ((K i).card : ℝ)) ∧
      (∀ i, ∀ u ∈ K i, label u = i) ∧
      (∀ x y : V, D.adj x y → label x ≠ label y →
        CyclicIntervalRel (q * d + 1) d (label x) (label y)) := by
  let m : ℕ := q * d + 1
  let n : ℕ := Fintype.card V
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos (q * d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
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
  have hw_part : ∀ i : Fin m, 1 - cleanupEta q d / 2 ≤ mass w (part i) ∧
      mass w (part i) ≤ 1 + cleanupEta q d / 2 := by
    intro i
    rw [hmass_const]
    have hlo := mul_le_mul_of_nonneg_left (hpart_card i).1 (le_of_lt hc_pos)
    have hhi := mul_le_mul_of_nonneg_left (hpart_card i).2 (le_of_lt hc_pos)
    have hcn : c * ((n : ℝ) / (m : ℝ)) = 1 := by dsimp only [c]; field_simp [hm_pos.ne', hn_pos.ne']
    constructor <;> nlinarith
  have henergy : weightedMissingLinkEnergy D (CyclicIntervalRel m d) (fun x => w x + w x) part ≤
      (cleanupEta q d) ^ 2 / 8 := by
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
    have hrhs : 4 * (m : ℝ) ^ 2 * ((cleanupEta q d) ^ 2 / (32 * (m : ℝ) ^ 2)) =
        (cleanupEta q d) ^ 2 / 8 := by
      field_simp [(sq_pos_of_pos hm_pos).ne']
      ring
    linarith
  have hdisc : q = 3 → ∀ i : Fin m, ∑ x ∈ part i, max (w x - w x) 0 ≤ 1 / 16 := by
    intro _ i
    simp only [sub_self, max_self, Finset.sum_const_zero]
    norm_num
  obtain ⟨K, label, hKsub, hKw, hext, hcross⟩ :=
    regularity_edit_stability_to_exact_interval_core hq hd D hQFree w w hw hw part hpart_disj
      hpart_cover hw_load hp_load hw_part hw_part henergy hdisc
  refine ⟨K, label, hKsub, ?_, hext, hcross⟩
  intro i
  have h1 := hKw i
  rw [hmass_const] at h1
  have hinv_pos : 0 < (n : ℝ) / (m : ℝ) := div_pos hn_pos hm_pos
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hinv_pos)
  have hcn : (n : ℝ) / (m : ℝ) * c = 1 := by dsimp only [c]; field_simp [hm_pos.ne', hn_pos.ne']
  nlinarith

/-- **Uniform Block-Density Exactness Contradicts Strict Global Degree Excess:**
Under the hypotheses of `uniform_block_density_to_exact_interval_core`, if every nonempty proper
induced subset `S ⊂ V` contains a vertex with `1 + q * |O_x ∩ S| ≤ |S|`, then globally there
exists a vertex `x : V` with `1 + q * |O_x| ≤ |V|`. -/
theorem uniform_block_density_contradicts_excess {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q) (hn : 1 ≤ Fintype.card V)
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
        (cleanupEta q d) ^ 2 / (32 * (((q * d + 1 : ℕ) : ℝ) ^ 2)))
    (hproper_inner : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, 1 + q * (outNbhd D x ∩ S).card ≤ S.card) :
    ∃ x : V, 1 + q * (outNbhd D x).card ≤ Fintype.card V := by
  obtain ⟨K, label, _, hKcard, hext, hcross⟩ :=
    uniform_block_density_to_exact_interval_core hq hd D hQFree hn part hpart_disj hpart_cover
      hpart_card houtDeg hinDeg hdeficit
  have hη_lt1 : cleanupEta q d < 1 := by
    unfold cleanupEta
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hm4 : (4 : ℝ) ≤ ((q * d + 1 : ℕ) : ℝ) := by
      have : 4 ≤ q * d + 1 := by nlinarith
      exact_mod_cast this
    rw [div_lt_one (by positivity)]
    nlinarith
  have hm_pos : (0 : ℝ) < ((q * d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (q * d)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hK_ne : ∀ i : Fin (q * d + 1), (K i).Nonempty := fun i => by
    have hpos : (0 : ℝ) < ((K i).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) (div_pos hn_pos hm_pos)) (hKcard i)
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  refine partition_interval_inner_closure_unweighted D label hcross fun i => ?_
  let Vi := Finset.univ.filter fun x : V => label x = i
  have hVi_ne : Vi.Nonempty := by
    obtain ⟨u, hu⟩ := hK_ne i
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hext i u hu⟩⟩
  have hVi_proper : Vi ≠ Finset.univ := by
    intro huniv
    let j : Fin (q * d + 1) := cycShift i 1
    have hji : j ≠ i := by
      intro heq
      have h1 := congr_arg (cycDist (q * d + 1) i) heq
      have hm_gt1 : 1 < q * d + 1 := by nlinarith
      rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hm_gt1, cycDist_self] at h1
      omega
    obtain ⟨v, hv⟩ := hK_ne j
    have hv_in : v ∈ Vi := huniv ▸ Finset.mem_univ v
    exact hji ((hext j v hv).symm.trans (Finset.mem_filter.1 hv_in).2)
  exact hproper_inner Vi hVi_ne hVi_proper

end RegularityStabilityExactnessPipeline

/-! ## Section 5: Labelled Directed Cut-Norm for Finite Real Matrices -/

section DirectedCutNorm

variable {V : Type*}

/-- Labelled directed cut-norm of the difference of two real matrices:
`‖A - H‖_□ = |V|⁻² * max_{S, T ⊆ V} |∑_{i ∈ S, j ∈ T} (A i j - H i j)|`. -/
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

lemma dirCutNorm_self [Fintype V] (A : Matrix V V ℝ) : dirCutNorm A A = 0 := by
  unfold dirCutNorm
  split_ifs with h0
  · rfl
  · have hsup : ((Finset.univ : Finset (Finset V × Finset V)).sup'
        ⟨(∅, ∅), Finset.mem_univ _⟩
        (fun ST => |∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - A i j)|)) = 0 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun ST _ => ?_
        simp
      · exact le_trans (by simp)
          (Finset.le_sup' (fun ST : Finset V × Finset V => |∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - A i j)|)
            (Finset.mem_univ (∅, ∅)))
    rw [hsup, zero_div]

lemma dirCutNorm_symm [Fintype V] (A H : Matrix V V ℝ) : dirCutNorm A H = dirCutNorm H A := by
  unfold dirCutNorm
  split_ifs with h0
  · rfl
  · congr 1
    have hpt : ∀ ST : Finset V × Finset V,
        |∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - H i j)| =
        |∑ i ∈ ST.1, ∑ j ∈ ST.2, (H i j - A i j)| := fun ST => by
      have hneg : ∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - H i j) =
          -(∑ i ∈ ST.1, ∑ j ∈ ST.2, (H i j - A i j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hneg, abs_neg]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ST _ => ?_
      rw [hpt ST]
      exact Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, (H i j - A i j)|)
        (Finset.mem_univ ST)
    · refine Finset.sup'_le _ _ fun ST _ => ?_
      rw [← hpt ST]
      exact Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, (A i j - H i j)|)
        (Finset.mem_univ ST)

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

/-- Triangle inequality for the directed cut-norm: `‖A - C‖_□ ≤ ‖A - B‖_□ + ‖B - C‖_□`. -/
theorem dirCutNorm_triangle [Fintype V] (A B C : Matrix V V ℝ) :
    dirCutNorm A C ≤ dirCutNorm A B + dirCutNorm B C := by
  unfold dirCutNorm
  split_ifs with h0
  · linarith
  · have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      have : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      positivity
    rw [← add_div, div_le_div_iff_of_pos_right hn2]
    refine Finset.sup'_le _ _ fun ST _ => ?_
    have hsplit : ∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - C i j) =
        (∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - B i j)) +
        (∑ i ∈ ST.1, ∑ j ∈ ST.2, (B i j - C i j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans
      (add_le_add
        (Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, (A i j - B i j)|)
          (Finset.mem_univ ST))
        (Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, (B i j - C i j)|)
          (Finset.mem_univ ST)))

/-- Subadditivity of the directed cut-norm:
`‖(A₁ + A₂) - (H₁ + H₂)‖_□ ≤ ‖A₁ - H₁‖_□ + ‖A₂ - H₂‖_□`. -/
theorem dirCutNorm_add_le [Fintype V] (A₁ A₂ H₁ H₂ : Matrix V V ℝ) :
    dirCutNorm (A₁ + A₂) (H₁ + H₂) ≤ dirCutNorm A₁ H₁ + dirCutNorm A₂ H₂ := by
  unfold dirCutNorm
  split_ifs with h0
  · linarith
  · have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      have : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      positivity
    rw [← add_div, div_le_div_iff_of_pos_right hn2]
    refine Finset.sup'_le _ _ fun ST _ => ?_
    have hsplit : ∑ i ∈ ST.1, ∑ j ∈ ST.2, ((A₁ + A₂) i j - (H₁ + H₂) i j) =
        (∑ i ∈ ST.1, ∑ j ∈ ST.2, (A₁ i j - H₁ i j)) +
        (∑ i ∈ ST.1, ∑ j ∈ ST.2, (A₂ i j - H₂ i j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.add_apply]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans
      (add_le_add
        (Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, (A₁ i j - H₁ i j)|)
          (Finset.mem_univ ST))
        (Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, (A₂ i j - H₂ i j)|)
          (Finset.mem_univ ST)))

/-- Absolute homogeneity of the directed cut-norm: `‖c • A - c • H‖_□ = |c| * ‖A - H‖_□`. -/
theorem dirCutNorm_smul [Fintype V] (c : ℝ) (A H : Matrix V V ℝ) :
    dirCutNorm (c • A) (c • H) = |c| * dirCutNorm A H := by
  unfold dirCutNorm
  split_ifs with h0
  · simp
  · rw [mul_div_assoc']
    congr 1
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ST _ => ?_
      have hfac : ∑ i ∈ ST.1, ∑ j ∈ ST.2, ((c • A) i j - (c • H) i j) =
          c * ∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - H i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
      rw [hfac, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, (A i j - H i j)|)
          (Finset.mem_univ ST))
        (abs_nonneg c)
    · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
      · rw [← hc0, zero_mul]
        exact le_trans (abs_nonneg _)
          (Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, ((c • A) i j - (c • H) i j)|)
            (Finset.mem_univ (∅, ∅)))
      · rw [← le_div_iff₀' hcpos]
        refine Finset.sup'_le _ _ fun ST _ => ?_
        rw [le_div_iff₀' hcpos]
        have hfac : |c| * |∑ i ∈ ST.1, ∑ j ∈ ST.2, (A i j - H i j)| =
            |∑ i ∈ ST.1, ∑ j ∈ ST.2, ((c • A) i j - (c • H) i j)| := by
          rw [← abs_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
        rw [hfac]
        exact Finset.le_sup' (fun X : Finset V × Finset V => |∑ i ∈ X.1, ∑ j ∈ X.2, ((c • A) i j - (c • H) i j)|)
          (Finset.mem_univ ST)

end DirectedCutNorm

/-! ## Section 6: Two-Law Spectral Stability (`√d · σ₁(H - A) · ‖ν‖₂²`), Degree-Free Cut-Norm Stability, & Robust Removal Transfer -/

section TwoLawSpectralStability

open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact Bilinear Representation of Weighted Missing-Link Energy:**
Given any finite template relation `T : ι → ι → Prop`, a pairwise disjoint partition
`part : ι → Finset V`, and ANY comparison matrix `H : Matrix V V ℝ` equal to `1` on every
prescribed `T`-block (`part i × part j` with `T i j`), the weighted missing-link energy equals
`∑ i, ξ i ⬝ᵥ ((H - A) *ᵥ ζ i)` where `ξ i = ν · 1_{part i}` and
`ζ i = ν · 1_{⋃_{j : T i j} part j}`. -/
theorem weightedMissingLinkEnergy_eq_sum_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Digraph V) (T : ι → ι → Prop) (ν : V → ℝ) (part : ι → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : ι, T i j → ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1) :
    let A : Matrix V V ℝ := SpectralPerron.adjMatrix D
    let Tset : ι → Finset V := fun i => (Finset.univ.filter fun j : ι => T i j).biUnion part
    let ξ : ι → V → ℝ := fun i x => if x ∈ part i then ν x else 0
    let ζ : ι → V → ℝ := fun i y => if y ∈ Tset i then ν y else 0
    weightedMissingLinkEnergy D T ν part = ∑ i : ι, (ξ i) ⬝ᵥ ((H - A) *ᵥ ζ i) := by
  dsimp only
  let A : Matrix V V ℝ := SpectralPerron.adjMatrix D
  let Tset : ι → Finset V := fun i => (Finset.univ.filter fun j : ι => T i j).biUnion part
  let ξ : ι → V → ℝ := fun i x => if x ∈ part i then ν x else 0
  let ζ : ι → V → ℝ := fun i y => if y ∈ Tset i then ν y else 0
  have hLHS : weightedMissingLinkEnergy D T ν part =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j : ι => T i j),
        ∑ x ∈ part i, ν x * mass ν (part j \ outNbhd D x) := by
    unfold weightedMissingLinkEnergy
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hLHS]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbil : (ξ i) ⬝ᵥ ((H - A) *ᵥ ζ i) =
      ∑ x ∈ part i, ∑ y ∈ Tset i, ν x * (H x y - A x y) * ν y := by
    simp only [dotProduct, Matrix.mulVec, ξ, ζ]
    have h1 : ∀ x : V,
        (if x ∈ part i then ν x else 0) * (∑ y : V, (H - A) x y * (if y ∈ Tset i then ν y else 0)) =
        if x ∈ part i then ∑ y ∈ Tset i, ν x * (H x y - A x y) * ν y else 0 := fun x => by
      split_ifs with hx
      · rw [Finset.mul_sum]
        have h2 : ∑ y : V, ν x * ((H - A) x y * (if y ∈ Tset i then ν y else 0)) =
            ∑ y : V, if y ∈ Tset i then ν x * (H x y - A x y) * ν y else 0 :=
          Finset.sum_congr rfl fun y _ => by
            split_ifs <;> simp only [Matrix.sub_apply] <;> ring
        rw [h2, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun y : V => y ∈ Tset i) = Tset i := by
          ext y; simp
        rw [hfilt]
      · simp
    simp_rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun x : V => x ∈ part i) = part i := by
      ext x; simp
    rw [hfilt]
  rw [hbil, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hpd : ((Finset.univ.filter fun j : ι => T i j) : Set ι).PairwiseDisjoint part :=
    fun a _ b _ hab => hpart_disj hab
  dsimp only [Tset]
  rw [Finset.sum_biUnion hpd]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hTij : T i j := (Finset.mem_filter.mp hj).2
  unfold mass
  rw [Finset.mul_sum]
  have hsdiff : part j \ outNbhd D x = (part j).filter fun y => ¬ D.adj x y := by
    ext y; simp [Finset.mem_sdiff, Finset.mem_filter, mem_outNbhd]
  rw [hsdiff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hHxy : H x y = 1 := hH_one i j hTij x hx y hy
  simp only [A, SpectralPerron.adjMatrix, hHxy]
  split_ifs <;> ring

/-- **Two-Law Spectral Stability Bound (`√d · σ₁(H - A) · ‖ν‖₂²`):**
For ANY finite template `(ι, T)` with maximum indegree at most `d`, ANY partition `part : ι → Finset V`,
ANY comparison matrix `H` equal to `1` on every `T`-block, and ANY real weight `ν : V → ℝ` on a
nonempty vertex set `V`:
`weightedMissingLinkEnergy D T ν part ≤ √d · σ₁(H - A) · ∑ x, (ν x)²`. -/
theorem weightedMissingLinkEnergy_le_sqrt_deg_mul_singularVal1 [Nonempty V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Digraph V) (T : ι → ι → Prop) {d : ℕ}
    (hinDeg : ∀ j : ι, (Finset.univ.filter fun i : ι => T i j).card ≤ d)
    (ν : V → ℝ) (part : ι → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : ι, T i j → ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1) :
    weightedMissingLinkEnergy D T ν part ≤
      Real.sqrt (d : ℝ) * SpectralGap.singularVal1 (H - SpectralPerron.adjMatrix D) *
        (∑ x : V, (ν x) ^ 2) := by
  let A : Matrix V V ℝ := SpectralPerron.adjMatrix D
  let B : Matrix V V ℝ := H - A
  let Tset : ι → Finset V := fun i => (Finset.univ.filter fun j : ι => T i j).biUnion part
  let ξ : ι → V → ℝ := fun i x => if x ∈ part i then ν x else 0
  let ζ : ι → V → ℝ := fun i y => if y ∈ Tset i then ν y else 0
  rw [weightedMissingLinkEnergy_eq_sum_bilinear D T ν part hpart_disj H hH_one]
  have hstep1 : ∑ i : ι, (ξ i) ⬝ᵥ (B *ᵥ ζ i) ≤
      SpectralGap.singularVal1 B *
        ∑ i : ι, Real.sqrt ((ξ i) ⬝ᵥ (ξ i)) * Real.sqrt ((ζ i) ⬝ᵥ (ζ i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := (le_abs_self _).trans (SpectralGap.abs_bilinear_le_singularVal1 B (ξ i) (ζ i))
    linarith
  have hnorm_xi : ∀ i : ι, (ξ i) ⬝ᵥ (ξ i) = ∑ x ∈ part i, (ν x) ^ 2 := fun i => by
    simp only [dotProduct, ξ]
    have hpt : ∀ x : V, (if x ∈ part i then ν x else 0) * (if x ∈ part i then ν x else 0) =
        if x ∈ part i then (ν x) ^ 2 else 0 := fun x => by split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun x : V => x ∈ part i) = part i := by ext x; simp
    rw [hfilt]
  have hnorm_zeta : ∀ i : ι, (ζ i) ⬝ᵥ (ζ i) =
      ∑ j ∈ Finset.univ.filter (fun j : ι => T i j), ∑ y ∈ part j, (ν y) ^ 2 := fun i => by
    simp only [dotProduct, ζ]
    have hpt : ∀ y : V, (if y ∈ Tset i then ν y else 0) * (if y ∈ Tset i then ν y else 0) =
        if y ∈ Tset i then (ν y) ^ 2 else 0 := fun y => by split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun y : V => y ∈ Tset i) = Tset i := by ext y; simp
    rw [hfilt]
    have hpd : ((Finset.univ.filter fun j : ι => T i j) : Set ι).PairwiseDisjoint part :=
      fun a _ b _ hab => hpart_disj hab
    exact Finset.sum_biUnion hpd
  have hsum_xi : ∑ i : ι, (ξ i) ⬝ᵥ (ξ i) = ∑ x : V, (ν x) ^ 2 := by
    simp_rw [hnorm_xi]
    have hpd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint part :=
      fun a _ b _ hab => hpart_disj hab
    rw [← Finset.sum_biUnion hpd, hpart_cover]
  have hsum_zeta : ∑ i : ι, (ζ i) ⬝ᵥ (ζ i) ≤ (d : ℝ) * ∑ x : V, (ν x) ^ 2 := by
    simp_rw [hnorm_zeta, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ j : ι,
        ∑ i : ι, (if T i j then ∑ y ∈ part j, (ν y) ^ 2 else 0) =
          (((Finset.univ.filter fun i : ι => T i j).card : ℕ) : ℝ) * ∑ y ∈ part j, (ν y) ^ 2 :=
      fun j => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hinner]
    calc ∑ j : ι, (((Finset.univ.filter fun i : ι => T i j).card : ℕ) : ℝ) * ∑ y ∈ part j, (ν y) ^ 2
        ≤ ∑ j : ι, (d : ℝ) * ∑ y ∈ part j, (ν y) ^ 2 := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hinDeg j))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (d : ℝ) * ∑ j : ι, ∑ y ∈ part j, (ν y) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (d : ℝ) * ∑ x : V, (ν x) ^ 2 := by
          congr 1
          have hpd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint part :=
            fun a _ b _ hab => hpart_disj hab
          rw [← Finset.sum_biUnion hpd, hpart_cover]
  have hCS : ∑ i : ι, Real.sqrt ((ξ i) ⬝ᵥ (ξ i)) * Real.sqrt ((ζ i) ⬝ᵥ (ζ i)) ≤
      Real.sqrt (d : ℝ) * (∑ x : V, (ν x) ^ 2) := by
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => Real.sqrt ((ξ i) ⬝ᵥ (ξ i))) (fun i => Real.sqrt ((ζ i) ⬝ᵥ (ζ i)))
    have hsq_xi : ∑ i : ι, (Real.sqrt ((ξ i) ⬝ᵥ (ξ i))) ^ 2 = ∑ x : V, (ν x) ^ 2 := by
      rw [← hsum_xi]
      exact Finset.sum_congr rfl fun i _ =>
        Real.sq_sqrt (by rw [hnorm_xi]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq_zeta : ∑ i : ι, (Real.sqrt ((ζ i) ⬝ᵥ (ζ i))) ^ 2 = ∑ i : ι, (ζ i) ⬝ᵥ (ζ i) :=
      Finset.sum_congr rfl fun i _ =>
        Real.sq_sqrt (by rw [hnorm_zeta]; exact Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsq_xi, hsq_zeta] at hcs_sq
    have hnu_nn : 0 ≤ ∑ x : V, (ν x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbound_sq : (∑ i : ι, Real.sqrt ((ξ i) ⬝ᵥ (ξ i)) * Real.sqrt ((ζ i) ⬝ᵥ (ζ i))) ^ 2 ≤
        (Real.sqrt (d : ℝ) * (∑ x : V, (ν x) ^ 2)) ^ 2 := by
      calc (∑ i : ι, Real.sqrt ((ξ i) ⬝ᵥ (ξ i)) * Real.sqrt ((ζ i) ⬝ᵥ (ζ i))) ^ 2
          ≤ (∑ x : V, (ν x) ^ 2) * (∑ i : ι, (ζ i) ⬝ᵥ (ζ i)) := hcs_sq
        _ ≤ (∑ x : V, (ν x) ^ 2) * ((d : ℝ) * ∑ x : V, (ν x) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_zeta hnu_nn
        _ = (Real.sqrt (d : ℝ) * (∑ x : V, (ν x) ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    have hL_nn : 0 ≤ ∑ i : ι, Real.sqrt ((ξ i) ⬝ᵥ (ξ i)) * Real.sqrt ((ζ i) ⬝ᵥ (ζ i)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hR_nn : 0 ≤ Real.sqrt (d : ℝ) * (∑ x : V, (ν x) ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) hnu_nn
    nlinarith
  calc ∑ i : ι, (ξ i) ⬝ᵥ (B *ᵥ ζ i)
      ≤ SpectralGap.singularVal1 B *
          ∑ i : ι, Real.sqrt ((ξ i) ⬝ᵥ (ξ i)) * Real.sqrt ((ζ i) ⬝ᵥ (ζ i)) := hstep1
    _ ≤ SpectralGap.singularVal1 B * (Real.sqrt (d : ℝ) * (∑ x : V, (ν x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS (SpectralGap.singularVal1_nonneg B)
    _ = Real.sqrt (d : ℝ) * SpectralGap.singularVal1 B * (∑ x : V, (ν x) ^ 2) := by ring

/-- **Degree-Free Cut-Norm Deficit Bound (General Template):**
For ANY finite template `(ι, T)` and ANY pairwise disjoint partition `part : ι → Finset V` with
`H = 1` on `T`-blocks, the normalized prescribed-block deficit is bounded by
`|ι| · dirCutNorm A H` (WITHOUT multiplying by the template degree `d`!). -/
theorem uniform_template_deficit_le_card_mul_dirCutNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Digraph V) (T : ι → ι → Prop) (hn : 1 ≤ Fintype.card V)
    (part : ι → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : ι, T i j → ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1) :
    ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
      (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
        (1 - dirDensity D (part e.1) (part e.2)) ≤
      (Fintype.card ι : ℝ) * dirCutNorm (SpectralPerron.adjMatrix D) H := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hn2_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have henergy_eq :
      ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
        (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
          (1 - dirDensity D (part e.1) (part e.2)) =
      weightedMissingLinkEnergy D T (fun _ => 1) part / ((Fintype.card V : ℝ) ^ 2) := by
    rw [weightedMissingLinkEnergy_const, one_pow, one_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [henergy_eq, weightedMissingLinkEnergy_eq_sum_bilinear D T (fun _ => 1) part hpart_disj H hH_one]
  rw [div_le_iff₀ hn2_pos]
  let Tset : ι → Finset V := fun i => (Finset.univ.filter fun j : ι => T i j).biUnion part
  have hterm : ∀ i : ι,
      ((fun x => if x ∈ part i then (1 : ℝ) else 0) ⬝ᵥ
        ((H - SpectralPerron.adjMatrix D) *ᵥ fun y => if y ∈ Tset i then (1 : ℝ) else 0)) ≤
      ((Fintype.card V : ℝ) ^ 2) * dirCutNorm (SpectralPerron.adjMatrix D) H := fun i => by
    have hbil :
        ((fun x => if x ∈ part i then (1 : ℝ) else 0) ⬝ᵥ
          ((H - SpectralPerron.adjMatrix D) *ᵥ fun y => if y ∈ Tset i then (1 : ℝ) else 0)) =
        -(∑ x ∈ part i, ∑ y ∈ Tset i, (SpectralPerron.adjMatrix D x y - H x y)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
      have h1 : ∀ x : V,
          (if x ∈ part i then (1 : ℝ) else 0) *
            ∑ y : V, (H x y - SpectralPerron.adjMatrix D x y) * (if y ∈ Tset i then 1 else 0) =
          if x ∈ part i then ∑ y ∈ Tset i, (H x y - SpectralPerron.adjMatrix D x y) else 0 := fun x => by
        split_ifs with hx
        · rw [one_mul]
          have h2 : ∑ y : V, (H x y - SpectralPerron.adjMatrix D x y) * (if y ∈ Tset i then (1 : ℝ) else 0) =
              ∑ y : V, if y ∈ Tset i then (H x y - SpectralPerron.adjMatrix D x y) else 0 :=
            Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          rw [h2, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun y : V => y ∈ Tset i) = Tset i := by ext y; simp
          rw [hf]
        · simp
      simp_rw [h1, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun x : V => x ∈ part i) = part i := by ext x; simp
      rw [hf, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hbil]
    have hcut := abs_sum_sub_le_dirCutNorm hn (SpectralPerron.adjMatrix D) H (part i) (Tset i)
    linarith [neg_le_abs (∑ x ∈ part i, ∑ y ∈ Tset i, (SpectralPerron.adjMatrix D x y - H x y))]
  calc ∑ i : ι,
        ((fun x => if x ∈ part i then (1 : ℝ) else 0) ⬝ᵥ
          ((H - SpectralPerron.adjMatrix D) *ᵥ fun y => if y ∈ Tset i then (1 : ℝ) else 0))
      ≤ ∑ _i : ι, ((Fintype.card V : ℝ) ^ 2) * dirCutNorm (SpectralPerron.adjMatrix D) H :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (Fintype.card ι : ℝ) * (((Fintype.card V : ℝ) ^ 2) * dirCutNorm (SpectralPerron.adjMatrix D) H) := by
        simp
    _ = (Fintype.card ι : ℝ) * dirCutNorm (SpectralPerron.adjMatrix D) H * (Fintype.card V : ℝ) ^ 2 := by
        ring

/-- **Uniform Spectral Stability Deficit Bound (`√d · σ₁(H - A) / n`):**
For ANY finite template `(ι, T)` with maximum indegree at most `d`, ANY partition `part : ι → Finset V`,
and ANY comparison matrix `H = 1` on `T`-blocks, the normalized prescribed-block deficit is at most
`√d · σ₁(H - A) / |V|`. -/
theorem uniform_template_deficit_le_sqrt_deg_mul_singularVal1 [Nonempty V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Digraph V) (T : ι → ι → Prop) {d : ℕ}
    (hinDeg : ∀ j : ι, (Finset.univ.filter fun i : ι => T i j).card ≤ d)
    (part : ι → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : ι, T i j → ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1) :
    ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
      (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
        (1 - dirDensity D (part e.1) (part e.2)) ≤
      Real.sqrt (d : ℝ) * SpectralGap.singularVal1 (H - SpectralPerron.adjMatrix D) /
        (Fintype.card V : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have henergy_eq :
      ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
        (((part e.1).card : ℝ) * ((part e.2).card : ℝ) / ((Fintype.card V : ℝ) ^ 2)) *
          (1 - dirDensity D (part e.1) (part e.2)) =
      weightedMissingLinkEnergy D T (fun _ => 1) part / ((Fintype.card V : ℝ) ^ 2) := by
    rw [weightedMissingLinkEnergy_const, one_pow, one_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [henergy_eq]
  have hspec := weightedMissingLinkEnergy_le_sqrt_deg_mul_singularVal1 D T hinDeg (fun _ => 1)
    part hpart_disj hpart_cover H hH_one
  have hsum1 : ∑ _x : V, (1 : ℝ) ^ 2 = (Fintype.card V : ℝ) := by simp
  rw [hsum1] at hspec
  calc weightedMissingLinkEnergy D T (fun _ => 1) part / ((Fintype.card V : ℝ) ^ 2)
      ≤ (Real.sqrt (d : ℝ) * SpectralGap.singularVal1 (H - SpectralPerron.adjMatrix D) *
          (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hspec (sq_nonneg _)
    _ = Real.sqrt (d : ℝ) * SpectralGap.singularVal1 (H - SpectralPerron.adjMatrix D) /
          (Fintype.card V : ℝ) := by
        field_simp [hn_pos.ne']

/-- **Two-Law Spectral Core Extraction (General Template of Maximum Indegree `≤ d`):**
Under balanced part masses `[1 - η / 2, 1 + η / 2]` for both `w ≥ 0` and `p ≥ 0`, the single
spectral criterion `√d · σ₁(H - A) · ‖w + p‖₂² ≤ η² / 8` yields simultaneous cores `K i ⊆ part i`
with two-law link density `≤ η` and inherited local discrepancy. -/
theorem twoLaw_spectral_core_extraction_general [Nonempty V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Digraph V) (T : ι → ι → Prop) {d : ℕ}
    (hinDeg : ∀ j : ι, (Finset.univ.filter fun i : ι => T i j).card ≤ d)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (part : ι → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (H : Matrix V V ℝ)
    (hH_one : ∀ i j : ι, T i j → ∀ x ∈ part i, ∀ y ∈ part j, H x y = 1)
    {η : ℝ} (hη : 0 < η)
    (hw_part : ∀ i, 1 - η / 2 ≤ mass w (part i) ∧ mass w (part i) ≤ 1 + η / 2)
    (hp_part : ∀ i, 1 - η / 2 ≤ mass p (part i) ∧ mass p (part i) ≤ 1 + η / 2)
    (hspec : Real.sqrt (d : ℝ) * SpectralGap.singularVal1 (H - SpectralPerron.adjMatrix D) *
      (∑ x : V, (w x + p x) ^ 2) ≤ η ^ 2 / 8) :
    ∃ K : ι → Finset V,
      (∀ i, K i ⊆ part i) ∧
      (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, 1 - η ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + η) ∧
      (∀ i, 1 - η ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + η) ∧
      mass w (Finset.univ \ Finset.univ.biUnion K) ≤ η ∧
      mass p (Finset.univ \ Finset.univ.biUnion K) ≤ η ∧
      (∀ i j, T i j → ∀ u ∈ K i, mass w (K j \ outNbhd D u) ≤ η) ∧
      (∀ i j, T i j → ∀ v ∈ K j, mass w (K i \ inNbhd D v) ≤ η) ∧
      (∀ i j, T i j → ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ η) ∧
      (∀ i j, T i j → ∀ v ∈ K j, mass p (K i \ inNbhd D v) ≤ η) ∧
      (∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ ∑ x ∈ part i, max (w x - p x) 0) := by
  have henergy : weightedMissingLinkEnergy D T (fun x => w x + p x) part ≤ η ^ 2 / 8 :=
    (weightedMissingLinkEnergy_le_sqrt_deg_mul_singularVal1 D T hinDeg (fun x => w x + p x)
      part hpart_disj hpart_cover H hH_one).trans hspec
  exact extract_cores_from_edit_distance_general D T w p hw hp part hpart_disj hpart_cover
    hη hw_part hp_part henergy

private lemma card_cyclicInterval_inDeg {m d : ℕ} (hdm : d < m) (j : Fin m) :
    (Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i j).card = d := by
  have hm : 0 < m := by omega
  let e : Fin d → Fin m := fun r =>
    ⟨(j.val + m - (r.val + 1)) % m, Nat.mod_lt _ hm⟩
  have hshift_e : ∀ r : Fin d, cycShift (e r) (r.val + 1) = j := fun r => by
    ext
    simp only [cycShift, e]
    have h1 : (j.val + m - (r.val + 1)) % m + (r.val + 1) ≡
        (j.val + m - (r.val + 1)) + (r.val + 1) [MOD m] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
    have h2 : j.val + m - (r.val + 1) + (r.val + 1) = j.val + m := by omega
    rw [h2] at h1
    change ((j.val + m - (r.val + 1)) % m + (r.val + 1)) % m = j.val
    have h3 : (j.val + m) % m = j.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    exact Eq.trans h1 h3
  have hdist_e : ∀ r : Fin d, cycDist m (e r) j = r.val + 1 := fun r => by
    have h := (cycShift_eq_iff (e r) j (r.val + 1)).mp (hshift_e r)
    rw [Nat.mod_eq_of_lt (by omega)] at h
    exact h.symm
  have hmem : ∀ r : Fin d, CyclicIntervalRel m d (e r) j := fun r =>
    ⟨by rw [hdist_e r]; omega, by rw [hdist_e r]; omega⟩
  have hinj : Function.Injective e := by
    intro r₁ r₂ heq
    have h1 := congrArg (fun x => cycDist m x j) heq
    rw [hdist_e r₁, hdist_e r₂] at h1
    exact Fin.ext (by omega)
  have hset : (Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i j) =
      Finset.univ.image e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hrel
      rcases hrel with ⟨h1, h2⟩
      let r : Fin d := ⟨cycDist m i j - 1, by omega⟩
      refine ⟨r, ?_⟩
      have hshift : cycShift (e r) (cycDist m i j) = j := by
        have hr1 : r.val + 1 = cycDist m i j := by dsimp [r]; omega
        rw [← hr1]
        exact hshift_e r
      have hshift_i : cycShift i (cycDist m i j) = j := cycShift_cycDist i j
      have heq : cycShift (e r) (cycDist m i j) = cycShift i (cycDist m i j) :=
        hshift.trans hshift_i.symm
      ext
      have hval := congrArg Fin.val heq
      simp only [cycShift] at hval
      have hmod : (e r).val ≡ i.val [MOD m] :=
        Nat.ModEq.add_right_cancel' (cycDist m i j) hval
      rw [Nat.ModEq, Nat.mod_eq_of_lt (e r).isLt, Nat.mod_eq_of_lt i.isLt] at hmod
      exact hmod
    · rintro ⟨r, rfl⟩
      exact hmem r
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Two-Law Spectral Cyclic-Interval Cleanup Theorem:**
Direct spectral specialization of `twoWeight_interval_cleanup_of_edit_distance`: if
`√d · σ₁(H - A) · ‖w + p‖₂² ≤ (cleanupEta q d)² / 8` (retaining the `q = 3` local discrepancy guard),
then `D` snaps to exact zero-error cyclic-interval cross-arc rigidity. -/
theorem twoLaw_spectral_interval_cleanup [Nonempty V] {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q)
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
    (hspec : Real.sqrt (d : ℝ) * SpectralGap.singularVal1 (H - SpectralPerron.adjMatrix D) *
      (∑ x : V, (w x + p x) ^ 2) ≤ (cleanupEta q d) ^ 2 / 8)
    (hdisc : q = 3 → ∀ i, ∑ x ∈ part i, max (w x - p x) 0 ≤ 1 / 16) :
    ∃ K : Fin (q * d + 1) → Finset V, ∃ label : V → Fin (q * d + 1),
      (∀ i, K i ⊆ part i) ∧
      (∀ i, 1 - cleanupEta q d ≤ mass w (K i)) ∧
      (∀ i, ∀ u ∈ K i, label u = i) ∧
      (∀ x y : V, D.adj x y → label x ≠ label y →
        CyclicIntervalRel (q * d + 1) d (label x) (label y)) := by
  have hdm : d < q * d + 1 := by nlinarith
  have hinDeg : ∀ j : Fin (q * d + 1),
      (Finset.univ.filter fun i : Fin (q * d + 1) => CyclicIntervalRel (q * d + 1) d i j).card ≤ d :=
    fun j => le_of_eq (card_cyclicInterval_inDeg hdm j)
  have henergy : weightedMissingLinkEnergy D (CyclicIntervalRel (q * d + 1) d)
      (fun x => w x + p x) part ≤ (cleanupEta q d) ^ 2 / 8 :=
    (weightedMissingLinkEnergy_le_sqrt_deg_mul_singularVal1 D (CyclicIntervalRel (q * d + 1) d)
      hinDeg (fun x => w x + p x) part hpart_disj hpart_cover H hH_one).trans hspec
  exact regularity_edit_stability_to_exact_interval_core hq hd D hQFree w p hw hp part
    hpart_disj hpart_cover hw_load hp_load hw_part hp_part henergy hdisc

/-- **Robust Arc-Removal Transfer for Weighted Missing-Link Energy:**
Deleting at most `δ · |V|²` arcs from `D` to form a spanning subdigraph `D'` increases the weighted
missing-link energy of any pairwise disjoint partition `part` by at most `δ · |V|² · M²`, where
`0 ≤ ν x ≤ M` for all `x : V`. At `ν ≡ 1`, the normalized prescribed-block deficit increases by
at most `δ`. -/
theorem weightedMissingLinkEnergy_subdigraph_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D D' : Digraph V} (hsub : Subdigraph D' D) (T : ι → ι → Prop)
    (ν : V → ℝ) {M δ : ℝ} (hν_nn : ∀ x, 0 ≤ ν x) (hν_le : ∀ x, ν x ≤ M)
    (part : ι → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hdel : (((arcSet D \ arcSet D').card : ℕ) : ℝ) ≤ δ * ((Fintype.card V : ℝ) ^ 2)) :
    weightedMissingLinkEnergy D' T ν part ≤
      weightedMissingLinkEnergy D T ν part + δ * ((Fintype.card V : ℝ) ^ 2) * M ^ 2 := by
  have hdiff : weightedMissingLinkEnergy D' T ν part - weightedMissingLinkEnergy D T ν part =
      ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
        ∑ p ∈ (part e.1 ×ˢ part e.2).filter (fun p => D.adj p.1 p.2 ∧ ¬ D'.adj p.1 p.2),
          ν p.1 * ν p.2 := by
    unfold weightedMissingLinkEnergy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    have hrow : ∀ x ∈ part e.1,
        ν x * mass ν (part e.2 \ outNbhd D' x) - ν x * mass ν (part e.2 \ outNbhd D x) =
        ∑ y ∈ (part e.2).filter (fun y => D.adj x y ∧ ¬ D'.adj x y), ν x * ν y := by
      intro x _
      rw [← mul_sub]
      unfold mass
      have hsub_sdiff : part e.2 \ outNbhd D x ⊆ part e.2 \ outNbhd D' x := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hy2, hyn⟩
        exact Finset.mem_sdiff.mpr ⟨hy2, fun h' => hyn (mem_outNbhd.mpr (hsub x y (mem_outNbhd.mp h')))⟩
      have hsdiff_eq : (part e.2 \ outNbhd D' x) \ (part e.2 \ outNbhd D x) =
          (part e.2).filter fun y => D.adj x y ∧ ¬ D'.adj x y := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_filter, mem_outNbhd]
        tauto
      have hsum_add := Finset.sum_sdiff hsub_sdiff (f := ν)
      rw [hsdiff_eq] at hsum_add
      have hsub_eq : ∑ y ∈ part e.2 \ outNbhd D' x, ν y - ∑ y ∈ part e.2 \ outNbhd D x, ν y =
          ∑ y ∈ (part e.2).filter (fun y => D.adj x y ∧ ¬ D'.adj x y), ν y := by linarith
      rw [hsub_eq, Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow]
    have hprod : ∑ x ∈ part e.1, ∑ y ∈ (part e.2).filter (fun y => D.adj x y ∧ ¬ D'.adj x y), ν x * ν y =
        ∑ p ∈ (part e.1 ×ˢ part e.2).filter (fun p => D.adj p.1 p.2 ∧ ¬ D'.adj p.1 p.2), ν p.1 * ν p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_filter]
    exact hprod
  have hrect_disj :
      (((Finset.univ : Finset (ι × ι)).filter fun e => T e.1 e.2) : Set (ι × ι)).PairwiseDisjoint
        (fun e => (part e.1 ×ˢ part e.2).filter fun p => D.adj p.1 p.2 ∧ ¬ D'.adj p.1 p.2) := by
    intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
    by_cases hfst : e₁.1 = e₂.1
    · have hsnd : e₁.2 ≠ e₂.2 := fun h => hne (Prod.ext hfst h)
      exact Finset.disjoint_left.mp (hpart_disj hsnd) h1.2 h2.2
    · exact Finset.disjoint_left.mp (hpart_disj hfst) h1.1 h2.1
  have hbi_sub :
      (((Finset.univ : Finset (ι × ι)).filter fun e => T e.1 e.2).biUnion
        fun e => (part e.1 ×ˢ part e.2).filter fun p => D.adj p.1 p.2 ∧ ¬ D'.adj p.1 p.2) ⊆
      arcSet D \ arcSet D' := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, _, hpe⟩
    have hcond := (Finset.mem_filter.mp hpe).2
    exact Finset.mem_sdiff.mpr ⟨mem_arcSet.mpr hcond.1, fun h => hcond.2 (mem_arcSet.mp h)⟩
  have hbound :
      ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
        ∑ p ∈ (part e.1 ×ˢ part e.2).filter (fun p => D.adj p.1 p.2 ∧ ¬ D'.adj p.1 p.2),
          ν p.1 * ν p.2 ≤
      (((arcSet D \ arcSet D').card : ℕ) : ℝ) * M ^ 2 := by
    rw [← Finset.sum_biUnion hrect_disj]
    calc ∑ p ∈ (((Finset.univ : Finset (ι × ι)).filter fun e => T e.1 e.2).biUnion
            fun e => (part e.1 ×ˢ part e.2).filter fun p => D.adj p.1 p.2 ∧ ¬ D'.adj p.1 p.2),
            ν p.1 * ν p.2
        ≤ ∑ p ∈ arcSet D \ arcSet D', ν p.1 * ν p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hbi_sub
            (fun p _ _ => mul_nonneg (hν_nn p.1) (hν_nn p.2))
      _ ≤ ∑ _p ∈ arcSet D \ arcSet D', M ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h1 : ν p.1 * ν p.2 ≤ M * M :=
            mul_le_mul (hν_le p.1) (hν_le p.2) (hν_nn p.2) ((hν_nn p.1).trans (hν_le p.1))
          simpa only [sq] using h1
      _ = (((arcSet D \ arcSet D').card : ℕ) : ℝ) * M ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right hdel (sq_nonneg M)
  linarith

end TwoLawSpectralStability

end DATG.Core.RegularityStability

