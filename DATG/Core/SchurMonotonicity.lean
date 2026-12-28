/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SignedSupport
import DATG.Core.SpectralGap
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# DATG.Core.SchurMonotonicity — Non-$Z$ Inverse-Positivity, Schur-Complement Monotonicity, Fiedler–Pták Equivalences, Berman–Plemmons Splittings, & Trace-Deficit Compression

Sovereign, maximum-generality real and complex matrix-analysis engine for inverse-positive
operators, Schur-complement elimination, monotone splittings, spectral localization, and
bilinear trace-deficit conservation laws:

1. **General Block Inversion & Schur-Complement Inverse-Positivity (Zero $Z$-Matrix Assumption):**
   - Block partitioning (`blockSub`, `blockEquiv`, `schurComp`, `schurCompElim`), determinant
     factorization (`det_eq_det_compl_mul_det_schurComp`), and full four-block **Banachiewicz
     Block Inversion** (`banachiewicz_block_inv`, `inv_principal_eq_schurComp_inv`,
     `inv_principal_compl_eq_schurCompElim_inv`) with block Gaussian elimination
     (`schurComp_mulVec_elimination`).
   - **Inverse-Positivity Closure under Schur Complements** for arbitrary non-$Z$ matrices
     (`schurComp_inv_nonneg`, `schurCompElim_inv_nonneg`), preserving strict off-diagonal
     positivity, strict diagonal positivity, full entrywise strict positivity, and strict positive
     witnesses (`schurComp_inv_strict_offdiag_pos`, `schurComp_inv_strict_diag_pos`,
     `schurComp_inv_pos`, `schurComp_hasStrictPosWitness`), plus non-$Z$ coupling rigidity
     (`inv_nonneg_coupling_zero_of_nonneg`).
   - **Crabtree–Haynsworth Quotient Identity** for iterated Schur eliminations without assuming
     global invertibility (`crabtree_haynsworth_quotient`, `crabtree_haynsworth_inv_nonneg`).
   - **Inverse Antitonicity** (`inv_le_inv_of_le_of_inv_nonneg`) and one-sided / two-sided sign
     comparison bounds for Schur complements, including general sign-split decompositions
     `M = A₀ + P - N` (`schurComp_le_principalSub_of_nonpos_coupling`,
     `schurComp_le_principalSub_of_nonneg_coupling`,
     `principalSub_le_schurComp_of_opposite_sign_coupling`, `schurComp_sign_split_bounds`,
     `schurComp_mono_elim_block`).
2. **Collatz Monotonicity, Fiedler–Pták $M$-Matrix Equivalences, & Berman–Plemmons Splittings:**
   - **Collatz Inverse-Monotonicity Equivalence** (`inv_nonneg_iff_monotone`) for arbitrary real
     matrices.
   - **Fiedler–Pták $M$-Matrix Theorem** (`fiedler_ptak_m_matrix_equivalences`): five-way
     equivalence for $Z$-matrices between inverse-positivity, strict semipositivity,
     `HasStrictPosWitness`, inverse-positivity of every nonempty principal submatrix, and strict
     positivity of every nonempty principal minor via Schur induction; plus $M$-matrix entrywise
     comparison (`IsZMatrix.inv_nonneg_of_le`) and minimal-support exclusion for $Z$-matrices on
     `≥ 2` indices (`IsZMatrix.not_isMinimalPosSupport_of_two_le_card`).
   - General nonnegative spectral contraction equivalences (`perronRoot_lt_one_iff_equivalences`),
     general transpose invariance `perronRoot Kᵀ = perronRoot K` without irreducibility
     (`perronRoot_transpose_eq_general`), and similarity invariance `perronRoot (P⁻¹ * Q) =
     perronRoot (Q * P⁻¹)` (`perronRoot_conj_eq_of_isUnit`).
   - **Berman–Plemmons Regular & Weak-Regular Splitting Theorems** (zero $Z$-matrix assumption
     on `M`!) for first-kind (`P⁻¹ * Q ≥ 0`), second-kind (`Q * P⁻¹ ≥ 0`), and regular
     (`Q ≥ 0`) splittings (`berman_plemmons_weak_regular_first`,
     `berman_plemmons_weak_regular_second`, `berman_plemmons_regular_splitting`).
   - Exact splitting spectral-radius formula `perronRoot (P⁻¹ * Q) = perronRoot (M⁻¹ * Q) /
     (1 + perronRoot (M⁻¹ * Q))` (`perronRoot_weak_regular_eq_ratio`), **Varga's Splitting
     Comparison** (`varga_splitting_comparison`), and **Woźnicki's Splitting Comparison**
     (`woznicki_splitting_comparison`, `regular_splitting_comparison_of_inv_le`).
3. **Spectral Localization (Gershgorin / Brauer / Ostrowski) & Diagonal Dominance:**
   - **Gershgorin Circle Theorem** (`gershgorin_circle_theorem_field`, `gershgorin_circle_theorem`,
     `gershgorin_circle_theorem_col`), **Brauer Ovals of Cassini** (`brauer_ovals_of_cassini_field`,
     `brauer_ovals_of_cassini`), and **Ostrowski Row–Column Product Localization** for every
     `α ∈ [0, 1]` (`ostrowski_spectral_localization_field`, `ostrowski_spectral_localization`).
   - Strict row/column, Brauer pair, and Ostrowski diagonal-dominance invertibility
     (`strictDiagDom_invertible`, `strictColDiagDom_invertible`, `brauer_pair_dom_invertible`,
     `ostrowski_diagDom_invertible`) and corresponding $M$-matrix criteria via continuous
     diagonal homotopy (`strictDiagDom_zMatrix_inv_nonneg`, `strictColDiagDom_zMatrix_inv_nonneg`,
     `brauer_zMatrix_inv_nonneg`, `ostrowski_zMatrix_inv_nonneg`).
4. **General Non-$Z$ Inverse-Positive Bilinear & Trace-Deficit Compression Laws:**
   - Exact **Trace-Deficit Identity** (`inv_trace_deficit_identity`,
     `inv_trace_deficit_identity_right`), **Positive-vs.-Negative Sign Balance Law**
     (`inv_nonneg_sign_balance_law`, `inv_nonneg_posPart_negPart_balance_law`), and bounded-below
     negative-entry bilinear energy bound (`inv_nonneg_pos_offdiag_deficit_bound`).
   - Row-sum, column-sum, diagonal, and primal–dual bilinear energy bounds
     (`inv_nonneg_row_sum_upper_bound`, `inv_nonneg_row_sum_lower_bound`,
     `inv_nonneg_col_sum_upper_bound`, `inv_nonneg_col_sum_lower_bound`,
     `inv_nonneg_diag_bounds`, `inv_nonneg_primal_dual_bilinear_energy`).
   - **Schur-Compressed Non-$Z$ Witness Theorems** (`schur_compressed_nonZ_witness`,
     `schur_compressed_minimal_support_witness`,
     `schur_compressed_rankOne_shift_strict_offdiag_pos`) coupling `DATG.Core.SignedSupport` with
     Banachiewicz Schur closure and trace-deficit compression.
5. **Bordered Schur Elimination at Singular Pivots & Exact Rank-One Regular Splitting Threshold:**
   - **Bordered Schur Elimination** (`bordered_schur_inv`): for ANY real matrix `M`, rank-one
     perturbation `N = M - u₀ ⊗ v₀`, and invertible principal block `M_{F,F}`, constructs the
     unconditional exact two-sided inverse of the bordered Schur operator `[[D_blk, -a], [-bᵀ, d_F]]`
     (valid even when the pivot `d_F = 1 - v₀_F ⬝ᵥ (M_{F,F}⁻¹ *ᵥ u₀_F)` vanishes, characterizing
     the exact 1-dimensional right and left nullspaces of `(N⁻¹)_{K,K}`).
   - **Exact Rank-One Regular Splitting Threshold** (`rankOne_regular_splitting_iff`,
     `rankOne_regular_splitting_tStar_lt_one`): for ANY inverse-positive matrix `N` on `|V| ≥ 2`
     indices, characterizes `IsRegularSplitting N (N + t • J) (t • J) ↔ t ≤ t*` with exact
     threshold `t* = c / (1 - T * c)` and exact Sherman–Morrison inverse and Perron root.
-/

namespace DATG.Core.SchurMonotonicity

open Matrix Finset
open SignedSupport (principalSub HasStrictPosWitness IsMinimalPosSupport allOnes)
open SpectralPerron (IsNonneg IsPos cwUpper cwLower perronRoot)
open scoped BigOperators Classical

/-! ## Section 1: General Block Inversion, Schur-Complement Inverse-Positivity & Quotient Identities -/

section BlockInversionAndSchur

variable {V : Type*}

/-- A finite square real matrix `M` is inverse-positive if it is invertible (`IsUnit M.det`)
and its inverse is entrywise nonnegative (`∀ i j, 0 ≤ M⁻¹ i j`). No sign restriction is placed
on the entries of `M` itself. -/
def IsInvNonneg [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) : Prop :=
  IsUnit M.det ∧ IsNonneg M⁻¹

lemma isInvNonneg_of_mul_eq_one [Fintype V] [DecidableEq V] {M B : Matrix V V ℝ}
    (hMB : M * B = 1) (hB : IsNonneg B) :
    IsInvNonneg M ∧ M⁻¹ = B := by
  have hdet1 : M.det * B.det = 1 := by
    rw [← Matrix.det_mul, hMB, Matrix.det_one]
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  have hinv : M⁻¹ = B := by
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * B) := by rw [hMB]
      _ = (M⁻¹ * M) * B := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * B := by rw [Matrix.nonsing_inv_mul M hu]
      _ = B := Matrix.one_mul _
  exact ⟨⟨hu, hinv ▸ hB⟩, hinv⟩

/-- Reindexing commutes with matrix inversion for any bijection `e : V₁ ≃ V₂` and any square
matrix `M : Matrix V₂ V₂ ℝ` (regardless of whether `M` is invertible). -/
lemma inv_submatrix_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (M : Matrix V₂ V₂ ℝ) (e : V₁ ≃ V₂) :
    (M.submatrix e e)⁻¹ = (M⁻¹).submatrix e e := by
  have hdet : (M.submatrix e e).det = M.det := Matrix.det_submatrix_equiv_self e M
  by_cases hu : IsUnit M.det
  · have hu' : IsUnit (M.submatrix e e).det := hdet.symm ▸ hu
    have hmul : (M.submatrix e e) * ((M⁻¹).submatrix e e) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
      rw [Equiv.sum_comp e (fun k => M (e i) k * M⁻¹ k (e j))]
      have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) (e i)) (e j)
      simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h1
    calc (M.submatrix e e)⁻¹
        = (M.submatrix e e)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (M.submatrix e e)⁻¹ * ((M.submatrix e e) * ((M⁻¹).submatrix e e)) := by rw [hmul]
      _ = ((M.submatrix e e)⁻¹ * (M.submatrix e e)) * ((M⁻¹).submatrix e e) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = 1 * ((M⁻¹).submatrix e e) := by rw [Matrix.nonsing_inv_mul _ hu']
      _ = (M⁻¹).submatrix e e := Matrix.one_mul _
  · have hu' : ¬ IsUnit (M.submatrix e e).det := fun h => hu (hdet ▸ h)
    have h0 : M⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact Ring.inverse_non_unit M (fun h => hu ((Matrix.isUnit_iff_isUnit_det M).mp h))
    have h0' : (M.submatrix e e)⁻¹ = 0 := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact Ring.inverse_non_unit _ (fun h => hu' ((Matrix.isUnit_iff_isUnit_det _).mp h))
    rw [h0, h0']
    rfl

/-- Reindexing invariance of `IsInvNonneg`. -/
theorem isInvNonneg_reindex {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (M : Matrix V₂ V₂ ℝ) (e : V₁ ≃ V₂) :
    IsInvNonneg (M.submatrix e e) ↔ IsInvNonneg M :=
  SignedSupport.isUnit_det_and_inv_nonneg_reindex M e

/-- Transpose invariance of `IsInvNonneg`. -/
theorem isInvNonneg_transpose_iff [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    IsInvNonneg Mᵀ ↔ IsInvNonneg M := by
  have hinvT : ∀ A : Matrix V V ℝ, IsUnit A.det → (Aᵀ)⁻¹ = (A⁻¹)ᵀ := by
    intro A hu
    have huT : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hu
    have h1 : Aᵀ * (A⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hu, Matrix.transpose_one]
    calc (Aᵀ)⁻¹ = (Aᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Aᵀ)⁻¹ * (Aᵀ * (A⁻¹)ᵀ) := by rw [h1]
      _ = ((Aᵀ)⁻¹ * Aᵀ) * (A⁻¹)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (A⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ huT]
      _ = (A⁻¹)ᵀ := Matrix.one_mul _
  constructor
  · rintro ⟨huT, hnnT⟩
    have hu : IsUnit M.det := by simpa [Matrix.det_transpose] using huT
    refine ⟨hu, fun i j => ?_⟩
    have h := hnnT j i
    rwa [hinvT M hu, Matrix.transpose_apply] at h
  · rintro ⟨hu, hnn⟩
    have huT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hu
    refine ⟨huT, fun i j => ?_⟩
    rw [hinvT M hu, Matrix.transpose_apply]
    exact hnn j i

/-- Product closure of inverse-positive matrices. -/
theorem isInvNonneg_mul [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hA : IsInvNonneg A) (hB : IsInvNonneg B) :
    IsInvNonneg (A * B) := by
  have h1 : (A * B) * (B⁻¹ * A⁻¹) = 1 := by
    calc (A * B) * (B⁻¹ * A⁻¹)
        = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * 1 * A⁻¹ := by rw [Matrix.mul_nonsing_inv B hB.1]
      _ = A * A⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv A hA.1
  exact (isInvNonneg_of_mul_eq_one h1 (hB.2.mul hA.2)).1

/-- The identity matrix is inverse-positive. -/
theorem isInvNonneg_one [Fintype V] [DecidableEq V] :
    IsInvNonneg (1 : Matrix V V ℝ) :=
  (isInvNonneg_of_mul_eq_one (Matrix.mul_one 1) SpectralPerron.isNonneg_one).1

/-- A diagonal matrix is inverse-positive if and only if every diagonal entry is strictly positive. -/
theorem isInvNonneg_diagonal_iff [Fintype V] [DecidableEq V] (d : V → ℝ) :
    IsInvNonneg (Matrix.diagonal d) ↔ ∀ i : V, 0 < d i := by
  constructor
  · rintro ⟨hu, hnn⟩ i
    have hdet : (Matrix.diagonal d).det = ∏ k : V, d k := Matrix.det_diagonal
    have hne : d i ≠ 0 := by
      intro h0
      have hprod0 : ∏ k : V, d k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [hdet, hprod0] at hu
      exact isUnit_iff_ne_zero.mp hu rfl
    have hinv_eq : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k => (d k)⁻¹) := by
      have hmul : Matrix.diagonal d * Matrix.diagonal (fun k => (d k)⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hab : a = b
        · subst hab
          have hne_a : d a ≠ 0 := by
            intro h0
            have hprod0 : ∏ k : V, d k = 0 := Finset.prod_eq_zero (Finset.mem_univ a) h0
            rw [hdet, hprod0] at hu
            exact isUnit_iff_ne_zero.mp hu rfl
          simp [mul_inv_cancel₀ hne_a]
        · simp [hab]
      calc (Matrix.diagonal d)⁻¹
          = (Matrix.diagonal d)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (Matrix.diagonal d)⁻¹ * (Matrix.diagonal d * Matrix.diagonal (fun k => (d k)⁻¹)) := by
            rw [hmul]
        _ = ((Matrix.diagonal d)⁻¹ * Matrix.diagonal d) * Matrix.diagonal (fun k => (d k)⁻¹) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = 1 * Matrix.diagonal (fun k => (d k)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hu]
        _ = Matrix.diagonal (fun k => (d k)⁻¹) := Matrix.one_mul _
    have hge : 0 ≤ (d i)⁻¹ := by
      have := hnn i i
      simpa [hinv_eq] using this
    exact inv_pos.mp (lt_of_le_of_ne hge (Ne.symm (inv_ne_zero hne)))
  · intro hpos
    have h1 : Matrix.diagonal d * Matrix.diagonal (fun k => (d k)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [mul_inv_cancel₀ (ne_of_gt (hpos a))]
      · simp [hab]
    have hnn : IsNonneg (Matrix.diagonal (fun k => (d k)⁻¹)) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [inv_nonneg.mpr (le_of_lt (hpos i))]
      · simp [hij]
    exact (isInvNonneg_of_mul_eq_one h1 hnn).1

/-- **Matrix Inverse Antitonicity:** if `A` and `B` are both inverse-positive (no $Z$-matrix
assumption!) and `A ≤ B` entrywise, then `B⁻¹ ≤ A⁻¹` entrywise. -/
theorem inv_le_inv_of_le_of_inv_nonneg [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hA : IsInvNonneg A) (hB : IsInvNonneg B) (hAB : ∀ i j : V, A i j ≤ B i j) :
    ∀ i j : V, B⁻¹ i j ≤ A⁻¹ i j := by
  have hdiff : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ B B⁻¹,
      Matrix.mul_nonsing_inv B hB.1, Matrix.mul_one, Matrix.nonsing_inv_mul A hA.1,
      Matrix.one_mul]
  have hBA : IsNonneg (B - A) := fun i j => sub_nonneg.mpr (hAB i j)
  have hprod : IsNonneg (A⁻¹ * (B - A) * B⁻¹) := (hA.2.mul hBA).mul hB.2
  intro i j
  have hnn := hprod i j
  rw [← hdiff, Matrix.sub_apply] at hnn
  linarith

/-- Rectangular block submatrix `M_{S, T}` extracted on row set `S` and column set `T`. -/
def blockSub {R : Type*} (M : Matrix V V R) (S T : Finset V) :
    Matrix {i : V // i ∈ S} {j : V // j ∈ T} R :=
  M.submatrix Subtype.val Subtype.val

@[simp]
lemma blockSub_apply {R : Type*} (M : Matrix V V R) (S T : Finset V)
    (i : {x : V // x ∈ S}) (j : {y : V // y ∈ T}) :
    blockSub M S T i j = M i.1 j.1 := rfl

lemma blockSub_self_eq_principalSub (M : Matrix V V ℝ) (S : Finset V) :
    blockSub M S S = principalSub M S := rfl

lemma blockSub_transpose {R : Type*} (M : Matrix V V R) (S T : Finset V) :
    blockSub Mᵀ S T = (blockSub M T S)ᵀ := rfl

/-- Canonical partition equivalence `{i // i ∈ S} ⊕ {i // i ∈ Sᶜ} ≃ V` induced by `S : Finset V`. -/
def blockEquiv [Fintype V] [DecidableEq V] (S : Finset V) :
    ({i : V // i ∈ S} ⊕ {i : V // i ∈ Sᶜ}) ≃ V where
  toFun
    | Sum.inl x => x.1
    | Sum.inr y => y.1
  invFun v :=
    if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, Finset.mem_compl.mpr hv⟩
  left_inv
    | Sum.inl ⟨v, hv⟩ => by simp [hv]
    | Sum.inr ⟨v, hv⟩ => by
        have hnot : v ∉ S := Finset.mem_compl.mp hv
        simp [hnot]
  right_inv v := by
    by_cases hv : v ∈ S <;> simp [hv]

lemma submatrix_blockEquiv_eq_fromBlocks [Fintype V] [DecidableEq V] {R : Type*}
    (M : Matrix V V R) (S : Finset V) :
    M.submatrix (blockEquiv S) (blockEquiv S) =
      Matrix.fromBlocks (blockSub M S S) (blockSub M S Sᶜ)
        (blockSub M Sᶜ S) (blockSub M Sᶜ Sᶜ) := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Schur complement `M / M_{Sᶜ, Sᶜ}` eliminating `Sᶜ` onto `S`:
`schurComp M S = M_{S, S} - M_{S, Sᶜ} * (M_{Sᶜ, Sᶜ})⁻¹ * M_{Sᶜ, S}`. -/
noncomputable def schurComp [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (S : Finset V) :
    Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ :=
  principalSub M S - blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S

/-- Schur complement `M / M_{F, F}` eliminating `F` onto `Fᶜ`:
`schurCompElim M F = M_{Fᶜ, Fᶜ} - M_{Fᶜ, F} * (M_{F, F})⁻¹ * M_{F, Fᶜ}`. -/
noncomputable def schurCompElim [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (F : Finset V) :
    Matrix {i : V // i ∈ Fᶜ} {i : V // i ∈ Fᶜ} ℝ :=
  principalSub M Fᶜ - blockSub M Fᶜ F * (principalSub M F)⁻¹ * blockSub M F Fᶜ

/-- Exact identification between eliminating `F` (`schurCompElim M F`) and keeping `Fᶜ`
(`schurComp M Fᶜ`). -/
lemma schurCompElim_eq_schurComp_compl [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (F : Finset V) :
    schurCompElim M F = schurComp M Fᶜ := by
  let e : {x : V // x ∈ F} ≃ {x : V // x ∈ Fᶜᶜ} :=
    Equiv.subtypeEquivRight (by simp)
  have hD : principalSub M F = (principalSub M Fᶜᶜ).submatrix e e := by
    ext a b; rfl
  have hDinv : (principalSub M F)⁻¹ = ((principalSub M Fᶜᶜ)⁻¹).submatrix e e := by
    rw [hD, inv_submatrix_equiv]
  ext i j
  simp only [schurCompElim, schurComp, Matrix.sub_apply, Matrix.mul_apply, blockSub_apply]
  congr 1
  have hinner : ∀ a : {x : V // x ∈ F},
      (∑ b : {x : V // x ∈ F}, M i.1 b.1 * (principalSub M F)⁻¹ b a) * M a.1 j.1 =
      (∑ b : {x : V // x ∈ Fᶜᶜ}, M i.1 b.1 * (principalSub M Fᶜᶜ)⁻¹ b (e a)) * M (e a).1 j.1 := by
    intro a
    congr 1
    rw [hDinv]
    simpa [e] using
      Equiv.sum_comp e (fun b : {x : V // x ∈ Fᶜᶜ} => M i.1 b.1 * (principalSub M Fᶜᶜ)⁻¹ b (e a))
  calc ∑ a : {x : V // x ∈ F},
        (∑ b : {x : V // x ∈ F}, M i.1 b.1 * (principalSub M F)⁻¹ b a) * M a.1 j.1
      = ∑ a : {x : V // x ∈ F},
        (∑ b : {x : V // x ∈ Fᶜᶜ}, M i.1 b.1 * (principalSub M Fᶜᶜ)⁻¹ b (e a)) * M (e a).1 j.1 :=
        Finset.sum_congr rfl fun a _ => hinner a
    _ = ∑ a : {x : V // x ∈ Fᶜᶜ},
        (∑ b : {x : V // x ∈ Fᶜᶜ}, M i.1 b.1 * (principalSub M Fᶜᶜ)⁻¹ b a) * M a.1 j.1 :=
        Equiv.sum_comp e
          (fun a : {x : V // x ∈ Fᶜᶜ} =>
            (∑ b : {x : V // x ∈ Fᶜᶜ}, M i.1 b.1 * (principalSub M Fᶜᶜ)⁻¹ b a) * M a.1 j.1)

lemma schurComp_transpose [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (S : Finset V) :
    schurComp Mᵀ S = (schurComp M S)ᵀ := by
  have hinvT : ((principalSub M Sᶜ)ᵀ)⁻¹ = ((principalSub M Sᶜ)⁻¹)ᵀ := by
    by_cases hu : IsUnit (principalSub M Sᶜ).det
    · have huT : IsUnit (principalSub M Sᶜ)ᵀ.det := by simpa [Matrix.det_transpose] using hu
      have h1 : (principalSub M Sᶜ)ᵀ * ((principalSub M Sᶜ)⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
      calc ((principalSub M Sᶜ)ᵀ)⁻¹
          = ((principalSub M Sᶜ)ᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((principalSub M Sᶜ)ᵀ)⁻¹ * ((principalSub M Sᶜ)ᵀ * ((principalSub M Sᶜ)⁻¹)ᵀ) := by
            rw [h1]
        _ = (((principalSub M Sᶜ)ᵀ)⁻¹ * (principalSub M Sᶜ)ᵀ) * ((principalSub M Sᶜ)⁻¹)ᵀ :=
            (Matrix.mul_assoc _ _ _).symm
        _ = 1 * ((principalSub M Sᶜ)⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ huT]
        _ = ((principalSub M Sᶜ)⁻¹)ᵀ := Matrix.one_mul _
    · have huT : ¬ IsUnit (principalSub M Sᶜ)ᵀ.det := by simpa [Matrix.det_transpose] using hu
      have h0 : (principalSub M Sᶜ)⁻¹ = 0 := by
        rw [Matrix.nonsing_inv_eq_ringInverse]
        exact Ring.inverse_non_unit _ (fun h => hu ((Matrix.isUnit_iff_isUnit_det _).mp h))
      have h0T : ((principalSub M Sᶜ)ᵀ)⁻¹ = 0 := by
        rw [Matrix.nonsing_inv_eq_ringInverse]
        exact Ring.inverse_non_unit _ (fun h => huT ((Matrix.isUnit_iff_isUnit_det _).mp h))
      rw [h0, h0T, Matrix.transpose_zero]
  unfold schurComp
  rw [SignedSupport.principalSub_transpose, SignedSupport.principalSub_transpose,
    blockSub_transpose, blockSub_transpose, hinvT, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]

lemma schurCompElim_transpose [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (F : Finset V) :
    schurCompElim Mᵀ F = (schurCompElim M F)ᵀ := by
  rw [schurCompElim_eq_schurComp_compl, schurCompElim_eq_schurComp_compl, schurComp_transpose]

/-- **Schur Determinant Identity:** if `M_{Sᶜ, Sᶜ}` is invertible, then
`det M = det M_{Sᶜ, Sᶜ} * det (schurComp M S)`. -/
theorem det_eq_det_compl_mul_det_schurComp [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (hD : IsUnit (principalSub M Sᶜ).det) :
    M.det = (principalSub M Sᶜ).det * (schurComp M S).det := by
  have hDu : IsUnit (principalSub M Sᶜ) := (Matrix.isUnit_iff_isUnit_det _).mpr hD
  obtain ⟨iD⟩ := hDu.nonempty_invertible
  let : Invertible (principalSub M Sᶜ) := iD
  have hinv_eq : ⅟(principalSub M Sᶜ) = (principalSub M Sᶜ)⁻¹ := invOf_eq_nonsing_inv _
  have h1 := Matrix.det_fromBlocks₂₂ (blockSub M S S) (blockSub M S Sᶜ)
    (blockSub M Sᶜ S) (principalSub M Sᶜ)
  rw [hinv_eq] at h1
  rw [← blockSub_self_eq_principalSub M Sᶜ, ← submatrix_blockEquiv_eq_fromBlocks M S,
    Matrix.det_submatrix_equiv_self] at h1
  simpa [schurComp, blockSub_self_eq_principalSub] using h1

/-- Schur determinant factorization for `schurCompElim M F`. -/
theorem det_eq_det_mul_det_schurCompElim [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (F : Finset V) (hF : IsUnit (principalSub M F).det) :
    M.det = (principalSub M F).det * (schurCompElim M F).det := by
  let e : {x : V // x ∈ F} ≃ {x : V // x ∈ Fᶜᶜ} := Equiv.subtypeEquivRight (by simp)
  have hFdet : (principalSub M F).det = (principalSub M Fᶜᶜ).det :=
    Matrix.det_submatrix_equiv_self e (principalSub M Fᶜᶜ)
  rw [schurCompElim_eq_schurComp_compl, hFdet]
  exact det_eq_det_compl_mul_det_schurComp M Fᶜ (hFdet ▸ hF)

/-- When `M_{Sᶜ, Sᶜ}` is invertible, `M` is invertible if and only if `schurComp M S` is
invertible. -/
theorem isUnit_det_iff_isUnit_det_schurComp [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (hD : IsUnit (principalSub M Sᶜ).det) :
    IsUnit M.det ↔ IsUnit (schurComp M S).det := by
  rw [det_eq_det_compl_mul_det_schurComp M S hD, IsUnit.mul_iff]
  exact ⟨fun h => h.2, fun h => ⟨hD, h⟩⟩

/-- **Banachiewicz Four-Block Inversion Formula:** if `M` and `M_{Sᶜ, Sᶜ}` are invertible, then
the Schur complement `C = schurComp M S` is invertible and all four blocks of `M⁻¹` are given
explicitly by:
- `(M⁻¹)_{S, S} = C⁻¹`,
- `(M⁻¹)_{S, Sᶜ} = -(C⁻¹ * M_{S, Sᶜ} * D⁻¹)`,
- `(M⁻¹)_{Sᶜ, S} = -(D⁻¹ * M_{Sᶜ, S} * C⁻¹)`,
- `(M⁻¹)_{Sᶜ, Sᶜ} = D⁻¹ + D⁻¹ * M_{Sᶜ, S} * C⁻¹ * M_{S, Sᶜ} * D⁻¹`,
where `D = principalSub M Sᶜ`. No sign or $Z$-matrix condition is assumed on `M`. -/
theorem banachiewicz_block_inv [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V)
    (hM : IsUnit M.det) (hD : IsUnit (principalSub M Sᶜ).det) :
    let C := schurComp M S
    let D := principalSub M Sᶜ
    let B₁₂ := blockSub M S Sᶜ
    let B₂₁ := blockSub M Sᶜ S
    IsUnit C.det ∧
      principalSub M⁻¹ S = C⁻¹ ∧
      blockSub M⁻¹ S Sᶜ = -(C⁻¹ * B₁₂ * D⁻¹) ∧
      blockSub M⁻¹ Sᶜ S = -(D⁻¹ * B₂₁ * C⁻¹) ∧
      principalSub M⁻¹ Sᶜ = D⁻¹ + D⁻¹ * B₂₁ * C⁻¹ * B₁₂ * D⁻¹ := by
  have hC : IsUnit (schurComp M S).det := (isUnit_det_iff_isUnit_det_schurComp M S hD).mp hM
  have hDu : IsUnit (principalSub M Sᶜ) := (Matrix.isUnit_iff_isUnit_det _).mpr hD
  have hCu : IsUnit (schurComp M S) := (Matrix.isUnit_iff_isUnit_det _).mpr hC
  have hMu_blk : IsUnit (M.submatrix (blockEquiv S) (blockEquiv S)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact hM
  obtain ⟨iD⟩ := hDu.nonempty_invertible
  obtain ⟨iC⟩ := hCu.nonempty_invertible
  obtain ⟨iM⟩ := hMu_blk.nonempty_invertible
  let : Invertible (principalSub M Sᶜ) := iD
  have hDinv : ⅟(principalSub M Sᶜ) = (principalSub M Sᶜ)⁻¹ := invOf_eq_nonsing_inv _
  let : Invertible (blockSub M S S - blockSub M S Sᶜ * ⅟(principalSub M Sᶜ) * blockSub M Sᶜ S) :=
    by simpa [schurComp, blockSub_self_eq_principalSub, hDinv] using iC
  let : Invertible (Matrix.fromBlocks (blockSub M S S) (blockSub M S Sᶜ)
      (blockSub M Sᶜ S) (principalSub M Sᶜ)) := by
    simpa [submatrix_blockEquiv_eq_fromBlocks M S, blockSub_self_eq_principalSub] using iM
  have hCinv : ⅟(blockSub M S S - blockSub M S Sᶜ * ⅟(principalSub M Sᶜ) * blockSub M Sᶜ S) =
      (schurComp M S)⁻¹ := by
    rw [invOf_eq_nonsing_inv]
    simp [schurComp, blockSub_self_eq_principalSub, hDinv]
  have hblk := Matrix.invOf_fromBlocks₂₂_eq (blockSub M S S) (blockSub M S Sᶜ)
    (blockSub M Sᶜ S) (principalSub M Sᶜ)
  rw [invOf_eq_nonsing_inv, hCinv, hDinv] at hblk
  have hre : (Matrix.fromBlocks (blockSub M S S) (blockSub M S Sᶜ)
      (blockSub M Sᶜ S) (principalSub M Sᶜ))⁻¹ =
      Matrix.fromBlocks (principalSub M⁻¹ S) (blockSub M⁻¹ S Sᶜ)
        (blockSub M⁻¹ Sᶜ S) (principalSub M⁻¹ Sᶜ) := by
    rw [← blockSub_self_eq_principalSub M Sᶜ, ← submatrix_blockEquiv_eq_fromBlocks M S,
      inv_submatrix_equiv, submatrix_blockEquiv_eq_fromBlocks M⁻¹ S]
    rfl
  rw [hre] at hblk
  refine ⟨hC, ?_, ?_, ?_, ?_⟩
  · ext i j
    simpa using congrFun (congrFun hblk (Sum.inl i)) (Sum.inl j)
  · ext i j
    simpa using congrFun (congrFun hblk (Sum.inl i)) (Sum.inr j)
  · ext i j
    simpa using congrFun (congrFun hblk (Sum.inr i)) (Sum.inl j)
  · ext i j
    simpa using congrFun (congrFun hblk (Sum.inr i)) (Sum.inr j)

/-- **Banachiewicz Principal-Inverse Identity:** when `M` and `M_{Sᶜ, Sᶜ}` are invertible,
`schurComp M S` is invertible and `(M⁻¹)_{S, S} = (schurComp M S)⁻¹`. -/
theorem inv_principal_eq_schurComp_inv [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V)
    (hM : IsUnit M.det) (hD : IsUnit (principalSub M Sᶜ).det) :
    IsUnit (schurComp M S).det ∧ principalSub M⁻¹ S = (schurComp M S)⁻¹ := by
  have h := banachiewicz_block_inv M S hM hD
  exact ⟨h.1, h.2.1⟩

/-- **Banachiewicz Elimination Identity:** when `M` and `M_{F, F}` are invertible,
`schurCompElim M F` is invertible and `(M⁻¹)_{Fᶜ, Fᶜ} = (schurCompElim M F)⁻¹`. -/
theorem inv_principal_compl_eq_schurCompElim_inv [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (F : Finset V)
    (hM : IsUnit M.det) (hF : IsUnit (principalSub M F).det) :
    IsUnit (schurCompElim M F).det ∧ principalSub M⁻¹ Fᶜ = (schurCompElim M F)⁻¹ := by
  let e : {x : V // x ∈ F} ≃ {x : V // x ∈ Fᶜᶜ} := Equiv.subtypeEquivRight (by simp)
  have hFdet : (principalSub M F).det = (principalSub M Fᶜᶜ).det :=
    Matrix.det_submatrix_equiv_self e (principalSub M Fᶜᶜ)
  rw [schurCompElim_eq_schurComp_compl]
  exact inv_principal_eq_schurComp_inv M Fᶜ hM (hFdet ▸ hF)

/-- **Four-Block Banachiewicz Elimination Formula** written directly in terms of `F` and `Fᶜ`. -/
theorem banachiewicz_block_inv_elim [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (F : Finset V)
    (hM : IsUnit M.det) (hF : IsUnit (principalSub M F).det) :
    let C := schurCompElim M F
    let D := principalSub M F
    let B₁₂ := blockSub M Fᶜ F
    let B₂₁ := blockSub M F Fᶜ
    IsUnit C.det ∧
      principalSub M⁻¹ Fᶜ = C⁻¹ ∧
      blockSub M⁻¹ Fᶜ F = -(C⁻¹ * B₁₂ * D⁻¹) ∧
      blockSub M⁻¹ F Fᶜ = -(D⁻¹ * B₂₁ * C⁻¹) ∧
      principalSub M⁻¹ F = D⁻¹ + D⁻¹ * B₂₁ * C⁻¹ * B₁₂ * D⁻¹ := by
  let e : {x : V // x ∈ F} ≃ {x : V // x ∈ Fᶜᶜ} := Equiv.subtypeEquivRight (by simp)
  have hFdet : (principalSub M F).det = (principalSub M Fᶜᶜ).det :=
    Matrix.det_submatrix_equiv_self e (principalSub M Fᶜᶜ)
  have hF' : IsUnit (principalSub M Fᶜᶜ).det := hFdet ▸ hF
  have hDinv : (principalSub M F)⁻¹ = ((principalSub M Fᶜᶜ)⁻¹).submatrix e e := by
    have hD : principalSub M F = (principalSub M Fᶜᶜ).submatrix e e := by ext a b; rfl
    rw [hD, inv_submatrix_equiv]
  obtain ⟨hC, h11, h12, h21, h22⟩ := banachiewicz_block_inv M Fᶜ hM hF'
  have hCeq : schurCompElim M F = schurComp M Fᶜ := schurCompElim_eq_schurComp_compl M F
  have he_val : ∀ a : {x : V // x ∈ F}, (e a).1 = a.1 := fun _ => rfl
  refine ⟨hCeq ▸ hC, hCeq ▸ h11, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun h12 i) (e j)
    simp only [blockSub_apply, Matrix.neg_apply, Matrix.mul_apply, hCeq, hDinv,
      Matrix.submatrix_apply, he_val] at hij ⊢
    rw [hij]
    congr 1
    exact (Equiv.sum_comp e fun a : {x : V // x ∈ Fᶜᶜ} =>
      (∑ b : {x : V // x ∈ Fᶜ}, (schurComp M Fᶜ)⁻¹ i b * M b.1 a.1) *
        (principalSub M Fᶜᶜ)⁻¹ a (e j)).symm
  · ext i j
    have hij := congrFun (congrFun h21 (e i)) j
    simp only [blockSub_apply, Matrix.neg_apply, Matrix.mul_apply, hCeq, hDinv,
      Matrix.submatrix_apply, he_val] at hij ⊢
    rw [hij]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact (Equiv.sum_comp e fun a : {x : V // x ∈ Fᶜᶜ} =>
      (principalSub M Fᶜᶜ)⁻¹ (e i) a * M a.1 b.1).symm
  · ext i j
    have hij := congrFun (congrFun h22 (e i)) (e j)
    simp only [SignedSupport.principalSub_apply, Matrix.add_apply, Matrix.mul_apply, blockSub_apply,
      hCeq, hDinv, Matrix.submatrix_apply, he_val] at hij ⊢
    rw [hij]
    congr 1
    symm
    have hinner : ∀ a : {x : V // x ∈ F},
        (∑ c : {x : V // x ∈ Fᶜ},
          (∑ b : {x : V // x ∈ Fᶜ},
            (∑ d : {x : V // x ∈ F}, (principalSub M Fᶜᶜ)⁻¹ (e i) (e d) * M d.1 b.1) *
              (schurComp M Fᶜ)⁻¹ b c) * M c.1 a.1) * (principalSub M Fᶜᶜ)⁻¹ (e a) (e j) =
        (∑ c : {x : V // x ∈ Fᶜ},
          (∑ b : {x : V // x ∈ Fᶜ},
            (∑ d : {x : V // x ∈ Fᶜᶜ}, (principalSub M Fᶜᶜ)⁻¹ (e i) d * M d.1 b.1) *
              (schurComp M Fᶜ)⁻¹ b c) * M c.1 (e a).1) * (principalSub M Fᶜᶜ)⁻¹ (e a) (e j) := by
      intro a
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      exact Equiv.sum_comp e fun d : {x : V // x ∈ Fᶜᶜ} =>
        (principalSub M Fᶜᶜ)⁻¹ (e i) d * M d.1 b.1
    rw [Finset.sum_congr rfl fun a _ => hinner a]
    exact Equiv.sum_comp e fun a : {x : V // x ∈ Fᶜᶜ} =>
      (∑ c : {x : V // x ∈ Fᶜ},
        (∑ b : {x : V // x ∈ Fᶜ},
          (∑ d : {x : V // x ∈ Fᶜᶜ}, (principalSub M Fᶜᶜ)⁻¹ (e i) d * M d.1 b.1) *
            (schurComp M Fᶜ)⁻¹ b c) * M c.1 a.1) * (principalSub M Fᶜᶜ)⁻¹ a (e j)

/-- **Exact Block Gaussian Elimination:** for ANY vector `x : V → ℝ`, whenever `M_{Sᶜ, Sᶜ}` is
invertible, `schurComp M S *ᵥ x|_S = (M *ᵥ x)|_S - M_{S, Sᶜ} * (M_{Sᶜ, Sᶜ})⁻¹ *ᵥ (M *ᵥ x)|_{Sᶜ}`. -/
theorem schurComp_mulVec_elimination [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (S : Finset V) (hD : IsUnit (principalSub M Sᶜ).det) (x : V → ℝ) :
    schurComp M S *ᵥ (fun i => x i.1) =
      (fun i => (M *ᵥ x) i.1) -
        (blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹) *ᵥ (fun j => (M *ᵥ x) j.1) := by
  let xS : {i : V // i ∈ S} → ℝ := fun i => x i.1
  let xF : {j : V // j ∈ Sᶜ} → ℝ := fun j => x j.1
  have hsplit : ∀ v : V,
      (M *ᵥ x) v = (∑ j : {j : V // j ∈ S}, M v j.1 * xS j) +
        (∑ j : {j : V // j ∈ Sᶜ}, M v j.1 * xF j) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, xS, xF]
    rw [← Finset.sum_add_sum_compl S (fun j => M v j * x j)]
    congr 1
    · rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => M v j * x j)]
    · rw [Finset.univ_eq_attach, Finset.sum_attach Sᶜ (fun j => M v j * x j)]
  have hMS : (fun i : {i : V // i ∈ S} => (M *ᵥ x) i.1) =
      principalSub M S *ᵥ xS + blockSub M S Sᶜ *ᵥ xF := by
    ext i; exact hsplit i.1
  have hMF : (fun j : {j : V // j ∈ Sᶜ} => (M *ᵥ x) j.1) =
      blockSub M Sᶜ S *ᵥ xS + principalSub M Sᶜ *ᵥ xF := by
    ext j; exact hsplit j.1
  rw [hMS, hMF, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (blockSub M S Sᶜ) (principalSub M Sᶜ)⁻¹ (principalSub M Sᶜ),
    Matrix.nonsing_inv_mul _ hD, Matrix.mul_one, schurComp, Matrix.sub_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- **Inverse-Positivity Closure under Schur Complements (Arbitrary Non-$Z$ Matrices!):**
if `M` is inverse-positive (`IsUnit M.det ∧ IsNonneg M⁻¹`) and `M_{Sᶜ, Sᶜ}` is invertible, then
`schurComp M S` is ALSO inverse-positive — with ZERO $Z$-matrix assumption on `M`. -/
theorem schurComp_inv_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsInvNonneg M) (S : Finset V)
    (hD : IsUnit (principalSub M Sᶜ).det) :
    IsInvNonneg (schurComp M S) := by
  obtain ⟨hC, hinv⟩ := inv_principal_eq_schurComp_inv M S hM.1 hD
  refine ⟨hC, fun i j => ?_⟩
  rw [← hinv, SignedSupport.principalSub_apply]
  exact hM.2 i.1 j.1

/-- Elimination form of `schurComp_inv_nonneg`: eliminating any invertible principal block `F`
from an arbitrary non-$Z$ inverse-positive matrix preserves inverse-positivity. -/
theorem schurCompElim_inv_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsInvNonneg M) (F : Finset V)
    (hF : IsUnit (principalSub M F).det) :
    IsInvNonneg (schurCompElim M F) := by
  obtain ⟨hC, hinv⟩ := inv_principal_compl_eq_schurCompElim_inv M F hM.1 hF
  refine ⟨hC, fun i j => ?_⟩
  rw [← hinv, SignedSupport.principalSub_apply]
  exact hM.2 i.1 j.1

/-- **Preservation of Strict Off-Diagonal Inverse Positivity** under Schur complements. -/
theorem schurComp_inv_strict_offdiag_pos [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsUnit M.det) (S : Finset V)
    (hD : IsUnit (principalSub M Sᶜ).det)
    (hoff : ∀ i j : V, i ≠ j → 0 < M⁻¹ i j) :
    ∀ i j : {x : V // x ∈ S}, i ≠ j → 0 < (schurComp M S)⁻¹ i j := by
  obtain ⟨_, hinv⟩ := inv_principal_eq_schurComp_inv M S hM hD
  intro i j hij
  rw [← hinv, SignedSupport.principalSub_apply]
  exact hoff i.1 j.1 (fun h => hij (Subtype.ext h))

/-- Elimination form of `schurComp_inv_strict_offdiag_pos`. -/
theorem schurCompElim_inv_strict_offdiag_pos [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsUnit M.det) (F : Finset V)
    (hF : IsUnit (principalSub M F).det)
    (hoff : ∀ i j : V, i ≠ j → 0 < M⁻¹ i j) :
    ∀ i j : {x : V // x ∈ Fᶜ}, i ≠ j → 0 < (schurCompElim M F)⁻¹ i j := by
  obtain ⟨_, hinv⟩ := inv_principal_compl_eq_schurCompElim_inv M F hM hF
  intro i j hij
  rw [← hinv, SignedSupport.principalSub_apply]
  exact hoff i.1 j.1 (fun h => hij (Subtype.ext h))

/-- **Preservation of Strict Diagonal Inverse Positivity** under Schur complements. -/
theorem schurComp_inv_strict_diag_pos [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsUnit M.det) (S : Finset V)
    (hD : IsUnit (principalSub M Sᶜ).det)
    (hdiag : ∀ i : V, 0 < M⁻¹ i i) :
    ∀ i : {x : V // x ∈ S}, 0 < (schurComp M S)⁻¹ i i := by
  obtain ⟨_, hinv⟩ := inv_principal_eq_schurComp_inv M S hM hD
  intro i
  rw [← hinv, SignedSupport.principalSub_apply]
  exact hdiag i.1

/-- Elimination form of `schurComp_inv_strict_diag_pos`. -/
theorem schurCompElim_inv_strict_diag_pos [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsUnit M.det) (F : Finset V)
    (hF : IsUnit (principalSub M F).det)
    (hdiag : ∀ i : V, 0 < M⁻¹ i i) :
    ∀ i : {x : V // x ∈ Fᶜ}, 0 < (schurCompElim M F)⁻¹ i i := by
  obtain ⟨_, hinv⟩ := inv_principal_compl_eq_schurCompElim_inv M F hM hF
  intro i
  rw [← hinv, SignedSupport.principalSub_apply]
  exact hdiag i.1

/-- **Preservation of Full Entrywise Strict Inverse Positivity** under Schur complements. -/
theorem schurComp_inv_pos [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsUnit M.det) (S : Finset V)
    (hD : IsUnit (principalSub M Sᶜ).det) (hpos : IsPos M⁻¹) :
    IsPos (schurComp M S)⁻¹ := by
  obtain ⟨_, hinv⟩ := inv_principal_eq_schurComp_inv M S hM hD
  intro i j
  rw [← hinv, SignedSupport.principalSub_apply]
  exact hpos i.1 j.1

/-- Every Schur complement of an inverse-positive matrix (with invertible eliminated block)
inherits a strict positive witness `HasStrictPosWitness (schurComp M S)`. -/
theorem schurComp_hasStrictPosWitness [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsInvNonneg M) (S : Finset V)
    (hD : IsUnit (principalSub M Sᶜ).det) :
    HasStrictPosWitness (schurComp M S) := by
  have hC := schurComp_inv_nonneg hM S hD
  exact SignedSupport.hasStrictPosWitness_of_inv_nonneg hC.1 hC.2

/-- **Non-$Z$ Coupling Rigidity Theorem:** in ANY inverse-positive matrix `M`, if a principal
block `D = M_{Sᶜ, Sᶜ}` is itself inverse-positive, then neither off-diagonal coupling block
`M_{S, Sᶜ}` nor `M_{Sᶜ, S}` can be nonzero entrywise nonnegative:
- `(∀ i j, 0 ≤ blockSub M S Sᶜ i j) → blockSub M S Sᶜ = 0`;
- `(∀ i j, 0 ≤ blockSub M Sᶜ S i j) → blockSub M Sᶜ S = 0`. -/
theorem inv_nonneg_coupling_zero_of_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsInvNonneg M) (S : Finset V)
    (hD : IsInvNonneg (principalSub M Sᶜ)) :
    ((∀ i j, 0 ≤ blockSub M S Sᶜ i j) → blockSub M S Sᶜ = 0) ∧
    ((∀ i j, 0 ≤ blockSub M Sᶜ S i j) → blockSub M Sᶜ S = 0) := by
  obtain ⟨hC, h11, h12, h21, _⟩ := banachiewicz_block_inv M S hM.1 hD.1
  have hCnn : IsNonneg (schurComp M S)⁻¹ := fun i j => by
    rw [← h11, SignedSupport.principalSub_apply]
    exact hM.2 i.1 j.1
  constructor
  · intro hB12
    have hprod0 : (schurComp M S)⁻¹ * blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹ = 0 := by
      ext i j
      have hge : 0 ≤ ((schurComp M S)⁻¹ * blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹) i j :=
        Finset.sum_nonneg fun k _ => mul_nonneg
          (Finset.sum_nonneg fun l _ => mul_nonneg (hCnn i l) (hB12 l k)) (hD.2 k j)
      have hle : ((schurComp M S)⁻¹ * blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹) i j ≤ 0 := by
        have := hM.2 i.1 j.1
        have hblk := congrFun (congrFun h12 i) j
        simp only [blockSub_apply, Matrix.neg_apply] at hblk
        linarith
      exact le_antisymm hle hge
    calc blockSub M S Sᶜ
        = (1 : Matrix _ _ ℝ) * blockSub M S Sᶜ * (1 : Matrix _ _ ℝ) := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = (schurComp M S * (schurComp M S)⁻¹) * blockSub M S Sᶜ *
            ((principalSub M Sᶜ)⁻¹ * principalSub M Sᶜ) := by
          rw [Matrix.mul_nonsing_inv _ hC, Matrix.nonsing_inv_mul _ hD.1]
      _ = schurComp M S * ((schurComp M S)⁻¹ * blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹) *
            principalSub M Sᶜ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hprod0, Matrix.mul_zero, Matrix.zero_mul]
  · intro hB21
    have hprod0 : (principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S * (schurComp M S)⁻¹ = 0 := by
      ext i j
      have hge : 0 ≤ ((principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S * (schurComp M S)⁻¹) i j :=
        Finset.sum_nonneg fun k _ => mul_nonneg
          (Finset.sum_nonneg fun l _ => mul_nonneg (hD.2 i l) (hB21 l k)) (hCnn k j)
      have hle : ((principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S * (schurComp M S)⁻¹) i j ≤ 0 := by
        have := hM.2 i.1 j.1
        have hblk := congrFun (congrFun h21 i) j
        simp only [blockSub_apply, Matrix.neg_apply] at hblk
        linarith
      exact le_antisymm hle hge
    calc blockSub M Sᶜ S
        = (1 : Matrix _ _ ℝ) * blockSub M Sᶜ S * (1 : Matrix _ _ ℝ) := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = (principalSub M Sᶜ * (principalSub M Sᶜ)⁻¹) * blockSub M Sᶜ S *
            ((schurComp M S)⁻¹ * schurComp M S) := by
          rw [Matrix.mul_nonsing_inv _ hD.1, Matrix.nonsing_inv_mul _ hC]
      _ = principalSub M Sᶜ * ((principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S * (schurComp M S)⁻¹) *
            schurComp M S := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hprod0, Matrix.mul_zero, Matrix.zero_mul]

/-- The nested subset of `{y : V // y ∈ S}` consisting of elements in `K`. -/
def nestedSub [DecidableEq V] (K S : Finset V) : Finset {y : V // y ∈ S} :=
  Finset.univ.filter fun y => y.1 ∈ K

/-- Canonical bijection identifying `{x : {y // y ∈ S} // x ∈ nestedSub K S}` with
`{y : V // y ∈ K}` whenever `K ⊆ S`. -/
def nestedSubEquiv [DecidableEq V] {K S : Finset V} (hKS : K ⊆ S) :
    {x : {y : V // y ∈ S} // x ∈ nestedSub K S} ≃ {y : V // y ∈ K} where
  toFun x := ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
  invFun y := ⟨⟨y.1, hKS y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- **Crabtree–Haynsworth Quotient Identity (Iterated Schur Complements):**
for ANY square matrix `M` (not even requiring `M` itself to be invertible!) and nested subsets
`K ⊆ S`, if `M_{Sᶜ, Sᶜ}` and `M_{Kᶜ, Kᶜ}` are invertible, then letting
`K_S = nestedSub K S`, the complement block `(schurComp M S)_{K_Sᶜ, K_Sᶜ}` is invertible and
`schurComp (schurComp M S) K_S = (schurComp M K).submatrix (nestedSubEquiv hKS) (nestedSubEquiv hKS)`. -/
theorem crabtree_haynsworth_quotient [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) {K S : Finset V} (hKS : K ⊆ S)
    (hSc : IsUnit (principalSub M Sᶜ).det) (hKc : IsUnit (principalSub M Kᶜ).det) :
    IsUnit (principalSub (schurComp M S) (nestedSub K S)ᶜ).det ∧
      schurComp (schurComp M S) (nestedSub K S) =
        (schurComp M K).submatrix (nestedSubEquiv hKS) (nestedSubEquiv hKS) := by
  let KS : Finset {y : V // y ∈ S} := nestedSub K S
  -- Partition `Kᶜ` into `G = Kᶜ ∩ S` (isomorphic to `KSᶜ`) and `F = Sᶜ`
  let D : Matrix {y : V // y ∈ Kᶜ} {y : V // y ∈ Kᶜ} ℝ := principalSub M Kᶜ
  let G_in_Kc : Finset {y : V // y ∈ Kᶜ} := Finset.univ.filter fun y => y.1 ∈ S
  let eG : {x : {y : V // y ∈ S} // x ∈ KSᶜ} ≃ {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc} :=
    { toFun := fun x =>
        ⟨⟨x.1.1, Finset.mem_compl.mpr fun hxK =>
            (Finset.mem_compl.mp x.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2⟩⟩
      invFun := fun y =>
        ⟨⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩,
          Finset.mem_compl.mpr fun hyKS =>
            (Finset.mem_compl.mp y.1.2) (Finset.mem_filter.mp hyKS).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun y => Subtype.ext (Subtype.ext rfl) }
  let eF : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ} ≃ {z : V // z ∈ Sᶜ} :=
    { toFun := fun y =>
        ⟨y.1.1, Finset.mem_compl.mpr fun hyS =>
            (Finset.mem_compl.mp y.2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩)⟩
      invFun := fun z =>
        ⟨⟨z.1, Finset.mem_compl.mpr fun hzK => (Finset.mem_compl.mp z.2) (hKS hzK)⟩,
          Finset.mem_compl.mpr fun hzG =>
            (Finset.mem_compl.mp z.2) (Finset.mem_filter.mp hzG).2⟩
      left_inv := fun y => Subtype.ext (Subtype.ext rfl)
      right_inv := fun z => Subtype.ext rfl }
  have hDF_eq : principalSub D G_in_Kcᶜ = (principalSub M Sᶜ).submatrix eF eF := by
    ext a b; rfl
  have hDF_u : IsUnit (principalSub D G_in_Kcᶜ).det := by
    rw [hDF_eq, Matrix.det_submatrix_equiv_self]
    exact hSc
  have hDF_inv : (principalSub D G_in_Kcᶜ)⁻¹ = ((principalSub M Sᶜ)⁻¹).submatrix eF eF := by
    rw [hDF_eq, inv_submatrix_equiv]
  -- Apply Banachiewicz to `D = M_{Kᶜ, Kᶜ}` with kept block `G_in_Kc` and eliminated block `G_in_Kcᶜ ≃ Sᶜ`
  obtain ⟨hCG_u, hD11, hD12, hD21, hD22⟩ := banachiewicz_block_inv D G_in_Kc hKc hDF_u
  -- Identify `principalSub (schurComp M S) KSᶜ` with `(schurComp D G_in_Kc).submatrix eG eG`
  have hCG_eq : principalSub (schurComp M S) KSᶜ = (schurComp D G_in_Kc).submatrix eG eG := by
    ext i j
    simp only [SignedSupport.principalSub_apply, schurComp, Matrix.sub_apply, Matrix.mul_apply,
      blockSub_apply, Matrix.submatrix_apply, D, hDF_inv]
    congr 1
    have hinner : ∀ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
        (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          M i.1.1 b.1.1 * (principalSub M Sᶜ)⁻¹ (eF b) (eF a)) * M a.1.1 j.1.1 =
        (∑ b : {z : V // z ∈ Sᶜ},
          M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)) * M (eF a).1 j.1.1 := by
      intro a
      congr 1
      exact Equiv.sum_comp eF fun b : {z : V // z ∈ Sᶜ} =>
        M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)
    symm
    calc ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
            M i.1.1 b.1.1 * (principalSub M Sᶜ)⁻¹ (eF b) (eF a)) * M a.1.1 j.1.1
        = ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {z : V // z ∈ Sᶜ},
            M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)) * M (eF a).1 j.1.1 :=
          Finset.sum_congr rfl fun a _ => hinner a
      _ = ∑ a : {z : V // z ∈ Sᶜ},
          (∑ b : {z : V // z ∈ Sᶜ}, M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 j.1.1 :=
          Equiv.sum_comp eF fun a : {z : V // z ∈ Sᶜ} =>
            (∑ b : {z : V // z ∈ Sᶜ}, M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 j.1.1
  have hKS_u : IsUnit (principalSub (schurComp M S) KSᶜ).det := by
    rw [hCG_eq, Matrix.det_submatrix_equiv_self]
    exact hCG_u
  refine ⟨hKS_u, ?_⟩
  -- Compute both sides entrywise using block expansion of `D⁻¹` from Banachiewicz
  let C_G := schurComp D G_in_Kc
  let B_KG : Matrix {x : {y : V // y ∈ S} // x ∈ KS} {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc} ℝ :=
    Matrix.of fun i g => M i.1.1 g.1.1
  let B_KF : Matrix {x : {y : V // y ∈ S} // x ∈ KS} {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ} ℝ :=
    Matrix.of fun i f => M i.1.1 f.1.1
  let B_GK : Matrix {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc} {x : {y : V // y ∈ S} // x ∈ KS} ℝ :=
    Matrix.of fun g j => M g.1.1 j.1.1
  let B_FK : Matrix {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ} {x : {y : V // y ∈ S} // x ∈ KS} ℝ :=
    Matrix.of fun f j => M f.1.1 j.1.1
  let D_GF := blockSub D G_in_Kc G_in_Kcᶜ
  let D_FG := blockSub D G_in_Kcᶜ G_in_Kc
  let D_FF_inv := (principalSub D G_in_Kcᶜ)⁻¹
  -- Algebraic factorization of the four-term expansion of `[B_KG B_KF] * D⁻¹ * [B_GK ; B_FK]`
  have hRHS_expand : ∀ i j : {x : {y : V // y ∈ S} // x ∈ KS},
      (blockSub M K Kᶜ * D⁻¹ * blockSub M Kᶜ K) (nestedSubEquiv hKS i) (nestedSubEquiv hKS j) =
      (B_KF * D_FF_inv * B_FK +
        (B_KG - B_KF * D_FF_inv * D_FG) * C_G⁻¹ * (B_GK - D_GF * D_FF_inv * B_FK)) i j := by
    intro i j
    let eBlk := blockEquiv G_in_Kc
    have hsum_split :
        (blockSub M K Kᶜ * D⁻¹ * blockSub M Kᶜ K) (nestedSubEquiv hKS i) (nestedSubEquiv hKS j) =
        (B_KG * principalSub D⁻¹ G_in_Kc * B_GK +
         B_KG * blockSub D⁻¹ G_in_Kc G_in_Kcᶜ * B_FK +
         B_KF * blockSub D⁻¹ G_in_Kcᶜ G_in_Kc * B_GK +
         B_KF * principalSub D⁻¹ G_in_Kcᶜ * B_FK) i j := by
      -- Split each sum over `{z // z ∈ Kᶜ}` along `eBlk : G_in_Kc ⊕ G_in_Kcᶜ ≃ {z // z ∈ Kᶜ}`
      have hmid : ∀ b : {z : V // z ∈ Kᶜ},
          (∑ a : {z : V // z ∈ Kᶜ}, M i.1.1 a.1 * D⁻¹ a b) =
          (∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc}, M i.1.1 a.1.1 * D⁻¹ a.1 b) +
          (∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ}, M i.1.1 a.1.1 * D⁻¹ a.1 b) := by
        intro b
        rw [← Equiv.sum_comp eBlk (fun a : {z : V // z ∈ Kᶜ} => M i.1.1 a.1 * D⁻¹ a b),
          Fintype.sum_sum_type]
        rfl
      simp only [Matrix.mul_apply, blockSub_apply, nestedSubEquiv, Equiv.coe_fn_mk]
      rw [← Equiv.sum_comp eBlk (fun b : {z : V // z ∈ Kᶜ} =>
        (∑ a : {z : V // z ∈ Kᶜ}, M i.1.1 a.1 * D⁻¹ a b) * M b.1 j.1.1), Fintype.sum_sum_type]
      simp_rw [eBlk, blockEquiv, Equiv.coe_fn_mk, hmid, add_mul, Finset.sum_add_distrib]
      simp only [Matrix.add_apply, Matrix.mul_apply, B_KG, B_KF, B_GK, B_FK, Matrix.of_apply,
        SignedSupport.principalSub_apply, blockSub_apply]
      ring
    rw [hsum_split, hD11, hD12, hD21, hD22]
    have halg :
        B_KG * C_G⁻¹ * B_GK +
        B_KG * -(C_G⁻¹ * D_GF * D_FF_inv) * B_FK +
        B_KF * -(D_FF_inv * D_FG * C_G⁻¹) * B_GK +
        B_KF * (D_FF_inv + D_FF_inv * D_FG * C_G⁻¹ * D_GF * D_FF_inv) * B_FK =
        B_KF * D_FF_inv * B_FK +
        (B_KG - B_KF * D_FF_inv * D_FG) * C_G⁻¹ * (B_GK - D_GF * D_FF_inv * B_FK) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [halg]
  -- Match each term of `schurComp (schurComp M S) KS` with the factored expression
  have h1 : ∀ i j : {x : {y : V // y ∈ S} // x ∈ KS},
      principalSub (schurComp M S) KS i j = M i.1.1 j.1.1 - (B_KF * D_FF_inv * B_FK) i j := by
    intro i j
    simp only [SignedSupport.principalSub_apply, schurComp, Matrix.sub_apply, Matrix.mul_apply,
      blockSub_apply, B_KF, B_FK, Matrix.of_apply, D_FF_inv, hDF_inv, Matrix.submatrix_apply]
    congr 1
    symm
    calc ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
            M i.1.1 b.1.1 * (principalSub M Sᶜ)⁻¹ (eF b) (eF a)) * M a.1.1 j.1.1
        = ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {z : V // z ∈ Sᶜ},
            M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)) * M (eF a).1 j.1.1 :=
          Finset.sum_congr rfl fun a _ => by
            congr 1
            exact Equiv.sum_comp eF fun b : {z : V // z ∈ Sᶜ} =>
              M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)
      _ = ∑ a : {z : V // z ∈ Sᶜ},
          (∑ b : {z : V // z ∈ Sᶜ}, M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 j.1.1 :=
          Equiv.sum_comp eF fun a : {z : V // z ∈ Sᶜ} =>
            (∑ b : {z : V // z ∈ Sᶜ}, M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 j.1.1
  have h2 : ∀ i g,
      blockSub (schurComp M S) KS KSᶜ i g = (B_KG - B_KF * D_FF_inv * D_FG) i (eG g) := by
    intro i g
    simp only [blockSub_apply, schurComp, Matrix.sub_apply, Matrix.mul_apply,
      B_KG, B_KF, D_FG, D, Matrix.of_apply, D_FF_inv, hDF_inv, Matrix.submatrix_apply,
      SignedSupport.principalSub_apply]
    congr 1
    symm
    calc ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
            M i.1.1 b.1.1 * (principalSub M Sᶜ)⁻¹ (eF b) (eF a)) * M a.1.1 g.1.1
        = ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {z : V // z ∈ Sᶜ},
            M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)) * M (eF a).1 g.1.1 :=
          Finset.sum_congr rfl fun a _ => by
            congr 1
            exact Equiv.sum_comp eF fun b : {z : V // z ∈ Sᶜ} =>
              M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)
      _ = ∑ a : {z : V // z ∈ Sᶜ},
          (∑ b : {z : V // z ∈ Sᶜ}, M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 g.1.1 :=
          Equiv.sum_comp eF fun a : {z : V // z ∈ Sᶜ} =>
            (∑ b : {z : V // z ∈ Sᶜ}, M i.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 g.1.1
  have h3 : ∀ g j,
      blockSub (schurComp M S) KSᶜ KS g j = (B_GK - D_GF * D_FF_inv * B_FK) (eG g) j := by
    intro g j
    simp only [blockSub_apply, schurComp, Matrix.sub_apply, Matrix.mul_apply,
      B_GK, B_FK, D_GF, D, Matrix.of_apply, D_FF_inv, hDF_inv, Matrix.submatrix_apply,
      SignedSupport.principalSub_apply]
    congr 1
    symm
    calc ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
            M g.1.1 b.1.1 * (principalSub M Sᶜ)⁻¹ (eF b) (eF a)) * M a.1.1 j.1.1
        = ∑ a : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kcᶜ},
          (∑ b : {z : V // z ∈ Sᶜ},
            M g.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)) * M (eF a).1 j.1.1 :=
          Finset.sum_congr rfl fun a _ => by
            congr 1
            exact Equiv.sum_comp eF fun b : {z : V // z ∈ Sᶜ} =>
              M g.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b (eF a)
      _ = ∑ a : {z : V // z ∈ Sᶜ},
          (∑ b : {z : V // z ∈ Sᶜ}, M g.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 j.1.1 :=
          Equiv.sum_comp eF fun a : {z : V // z ∈ Sᶜ} =>
            (∑ b : {z : V // z ∈ Sᶜ}, M g.1.1 b.1 * (principalSub M Sᶜ)⁻¹ b a) * M a.1 j.1.1
  have hCG_inv : (principalSub (schurComp M S) KSᶜ)⁻¹ = (C_G⁻¹).submatrix eG eG := by
    rw [hCG_eq, inv_submatrix_equiv]
  ext i j
  change principalSub (schurComp M S) KS i j -
      (blockSub (schurComp M S) KS KSᶜ * (principalSub (schurComp M S) KSᶜ)⁻¹ *
        blockSub (schurComp M S) KSᶜ KS) i j =
    M i.1.1 j.1.1 -
      (blockSub M K Kᶜ * D⁻¹ * blockSub M Kᶜ K) (nestedSubEquiv hKS i) (nestedSubEquiv hKS j)
  rw [h1 i j, hRHS_expand i j, Matrix.add_apply]
  have hmid_eq :
      (blockSub (schurComp M S) KS KSᶜ * (principalSub (schurComp M S) KSᶜ)⁻¹ *
        blockSub (schurComp M S) KSᶜ KS) i j =
      ((B_KG - B_KF * D_FF_inv * D_FG) * C_G⁻¹ * (B_GK - D_GF * D_FF_inv * B_FK)) i j := by
    simp only [Matrix.mul_apply, hCG_inv, Matrix.submatrix_apply]
    have hterm : ∀ a : {x : {y : V // y ∈ S} // x ∈ KSᶜ},
        (∑ b : {x : {y : V // y ∈ S} // x ∈ KSᶜ},
          blockSub (schurComp M S) KS KSᶜ i b * C_G⁻¹ (eG b) (eG a)) *
          blockSub (schurComp M S) KSᶜ KS a j =
        (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc},
          (B_KG - B_KF * D_FF_inv * D_FG) i b * C_G⁻¹ b (eG a)) *
          (B_GK - D_GF * D_FF_inv * B_FK) (eG a) j := by
      intro a
      rw [h3 a j]
      congr 1
      calc ∑ b : {x : {y : V // y ∈ S} // x ∈ KSᶜ},
            blockSub (schurComp M S) KS KSᶜ i b * C_G⁻¹ (eG b) (eG a)
          = ∑ b : {x : {y : V // y ∈ S} // x ∈ KSᶜ},
            (B_KG - B_KF * D_FF_inv * D_FG) i (eG b) * C_G⁻¹ (eG b) (eG a) :=
            Finset.sum_congr rfl fun b _ => by rw [h2 i b]
        _ = ∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc},
            (B_KG - B_KF * D_FF_inv * D_FG) i b * C_G⁻¹ b (eG a) :=
            Equiv.sum_comp eG fun b =>
              (B_KG - B_KF * D_FF_inv * D_FG) i b * C_G⁻¹ b (eG a)
    rw [Finset.sum_congr rfl fun a _ => hterm a]
    exact Equiv.sum_comp eG fun a =>
      (∑ b : {y : {z : V // z ∈ Kᶜ} // y ∈ G_in_Kc},
        (B_KG - B_KF * D_FF_inv * D_FG) i b * C_G⁻¹ b a) *
        (B_GK - D_GF * D_FF_inv * B_FK) a j
  rw [hmid_eq]
  ring

/-- **Iterated Schur Inverse-Positivity Closure:** if `M` is inverse-positive and both `M_{Sᶜ, Sᶜ}`
and `M_{Kᶜ, Kᶜ}` are invertible (`K ⊆ S`), then the iterated Schur complement
`schurComp (schurComp M S) K_S` is inverse-positive. -/
theorem crabtree_haynsworth_inv_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsInvNonneg M) {K S : Finset V} (hKS : K ⊆ S)
    (hSc : IsUnit (principalSub M Sᶜ).det) (hKc : IsUnit (principalSub M Kᶜ).det) :
    IsInvNonneg (schurComp (schurComp M S) (nestedSub K S)) := by
  obtain ⟨_, hquot⟩ := crabtree_haynsworth_quotient M hKS hSc hKc
  rw [hquot, isInvNonneg_reindex]
  exact schurComp_inv_nonneg hM K hKc

/-! ### One-Sided & Two-Sided Sign Comparisons for Schur Complements -/

/-- If `D⁻¹ ≥ 0` and both coupling blocks are entrywise nonpositive, then `schurComp M S ≤ M_{S, S}`
entrywise. -/
theorem schurComp_le_principalSub_of_nonpos_coupling [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (S : Finset V) (hDnn : IsNonneg (principalSub M Sᶜ)⁻¹)
    (h12 : ∀ i j, blockSub M S Sᶜ i j ≤ 0) (h21 : ∀ i j, blockSub M Sᶜ S i j ≤ 0) :
    ∀ i j, schurComp M S i j ≤ principalSub M S i j := by
  intro i j
  simp only [schurComp, Matrix.sub_apply]
  have hprod_nn : 0 ≤ (blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    have h1 := h12 i b
    have h2 := hDnn b a
    have h3 := h21 a j
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h2]
  linarith

/-- If `D⁻¹ ≥ 0` and both coupling blocks are entrywise nonnegative, then `schurComp M S ≤ M_{S, S}`
entrywise. -/
theorem schurComp_le_principalSub_of_nonneg_coupling [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (S : Finset V) (hDnn : IsNonneg (principalSub M Sᶜ)⁻¹)
    (h12 : ∀ i j, 0 ≤ blockSub M S Sᶜ i j) (h21 : ∀ i j, 0 ≤ blockSub M Sᶜ S i j) :
    ∀ i j, schurComp M S i j ≤ principalSub M S i j := by
  intro i j
  simp only [schurComp, Matrix.sub_apply]
  have hprod_nn : 0 ≤ (blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (h12 i b) (hDnn b a)) (h21 a j)
  linarith

/-- If `D⁻¹ ≥ 0` and the coupling blocks have opposite entrywise signs, then
`M_{S, S} ≤ schurComp M S` entrywise. -/
theorem principalSub_le_schurComp_of_opposite_sign_coupling [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (S : Finset V) (hDnn : IsNonneg (principalSub M Sᶜ)⁻¹)
    (hopp : ((∀ i j, blockSub M S Sᶜ i j ≤ 0) ∧ (∀ i j, 0 ≤ blockSub M Sᶜ S i j)) ∨
      ((∀ i j, 0 ≤ blockSub M S Sᶜ i j) ∧ (∀ i j, blockSub M Sᶜ S i j ≤ 0))) :
    ∀ i j, principalSub M S i j ≤ schurComp M S i j := by
  intro i j
  simp only [schurComp, Matrix.sub_apply]
  have hprod_np : (blockSub M S Sᶜ * (principalSub M Sᶜ)⁻¹ * blockSub M Sᶜ S) i j ≤ 0 := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => ?_
    rcases hopp with ⟨h12, h21⟩ | ⟨h12, h21⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (h12 i b) (hDnn b a))
        (h21 a j)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h12 i b) (hDnn b a)) (h21 a j)
  linarith

/-- **Two-Sided Sign-Split Comparison for General Schur Complements:**
for ANY matrix `M = A₀ + P - N` where `A₀` has zero coupling across `(S, Sᶜ)` (for instance,
`A₀` is diagonal), `P ≥ 0`, `N ≥ 0`, and `(principalSub M Sᶜ)⁻¹ ≥ 0`, the Schur complement
satisfies the exact two-sided entrywise sandwich:
`M_{S,S} - (P_{S,Sᶜ} D⁻¹ P_{Sᶜ,S} + N_{S,Sᶜ} D⁻¹ N_{Sᶜ,S}) ≤ schurComp M S ≤ M_{S,S} + (P_{S,Sᶜ} D⁻¹ N_{Sᶜ,S} + N_{S,Sᶜ} D⁻¹ P_{Sᶜ,S})`. -/
theorem schurComp_sign_split_bounds [Fintype V] [DecidableEq V]
    {M A₀ P N : Matrix V V ℝ} (S : Finset V)
    (hsplit : M = A₀ + P - N)
    (hA0_12 : ∀ i : {x : V // x ∈ S}, ∀ j : {y : V // y ∈ Sᶜ}, A₀ i.1 j.1 = 0)
    (hA0_21 : ∀ i : {x : V // x ∈ Sᶜ}, ∀ j : {y : V // y ∈ S}, A₀ i.1 j.1 = 0)
    (hP : IsNonneg P) (hN : IsNonneg N)
    (hDnn : IsNonneg (principalSub M Sᶜ)⁻¹) :
    let Dinv := (principalSub M Sᶜ)⁻¹
    let P12 := blockSub P S Sᶜ
    let N12 := blockSub N S Sᶜ
    let P21 := blockSub P Sᶜ S
    let N21 := blockSub N Sᶜ S
    ∀ i j : {x : V // x ∈ S},
      principalSub M S i j - (P12 * Dinv * P21 + N12 * Dinv * N21) i j ≤ schurComp M S i j ∧
      schurComp M S i j ≤ principalSub M S i j + (P12 * Dinv * N21 + N12 * Dinv * P21) i j := by
  intro Dinv P12 N12 P21 N21
  have hB12 : blockSub M S Sᶜ = P12 - N12 := by
    ext i j
    simp [hsplit, hA0_12 i j, P12, N12]
  have hB21 : blockSub M Sᶜ S = P21 - N21 := by
    ext i j
    simp [hsplit, hA0_21 i j, P21, N21]
  have hexpand : blockSub M S Sᶜ * Dinv * blockSub M Sᶜ S =
      (P12 * Dinv * P21 + N12 * Dinv * N21) - (P12 * Dinv * N21 + N12 * Dinv * P21) := by
    rw [hB12, hB21, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have hnn_same : IsNonneg (P12 * Dinv * P21 + N12 * Dinv * N21) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul]
    exact add_nonneg
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hP i.1 b.1) (hDnn b a)) (hP a.1 j.1))
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hN i.1 b.1) (hDnn b a)) (hN a.1 j.1))
  have hnn_cross : IsNonneg (P12 * Dinv * N21 + N12 * Dinv * P21) := by
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_mul]
    exact add_nonneg
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hP i.1 b.1) (hDnn b a)) (hN a.1 j.1))
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hN i.1 b.1) (hDnn b a)) (hP a.1 j.1))
  intro i j
  have heq : schurComp M S i j =
      principalSub M S i j - (P12 * Dinv * P21 + N12 * Dinv * N21) i j +
        (P12 * Dinv * N21 + N12 * Dinv * P21) i j := by
    simp only [schurComp, Matrix.sub_apply]
    change principalSub M S i j - (blockSub M S Sᶜ * Dinv * blockSub M Sᶜ S) i j = _
    rw [hexpand, Matrix.sub_apply]
    ring
  have h1 := hnn_same i j
  have h2 := hnn_cross i j
  constructor <;> linarith

/-- **Eliminated-Block Monotonicity of Schur Complements:** if `M₁, M₂` share the same `(S, S)`
and same-sign coupling blocks `(S, Sᶜ)`, `(Sᶜ, S)`, and the eliminated blocks satisfy
`M₁_{Sᶜ, Sᶜ} ≤ M₂_{Sᶜ, Sᶜ}` with both inverse-positive, then `schurComp M₁ S ≤ schurComp M₂ S`
entrywise. -/
theorem schurComp_mono_elim_block [Fintype V] [DecidableEq V]
    {M₁ M₂ : Matrix V V ℝ} (S : Finset V)
    (hSS : principalSub M₁ S = principalSub M₂ S)
    (h12 : blockSub M₁ S Sᶜ = blockSub M₂ S Sᶜ)
    (h21 : blockSub M₁ Sᶜ S = blockSub M₂ Sᶜ S)
    (hsame : ((∀ i j, blockSub M₁ S Sᶜ i j ≤ 0) ∧ (∀ i j, blockSub M₁ Sᶜ S i j ≤ 0)) ∨
      ((∀ i j, 0 ≤ blockSub M₁ S Sᶜ i j) ∧ (∀ i j, 0 ≤ blockSub M₁ Sᶜ S i j)))
    (hD1 : IsInvNonneg (principalSub M₁ Sᶜ)) (hD2 : IsInvNonneg (principalSub M₂ Sᶜ))
    (hDle : ∀ i j, principalSub M₁ Sᶜ i j ≤ principalSub M₂ Sᶜ i j) :
    ∀ i j, schurComp M₁ S i j ≤ schurComp M₂ S i j := by
  have hinv_le := inv_le_inv_of_le_of_inv_nonneg hD1 hD2 hDle
  intro i j
  simp only [schurComp, Matrix.sub_apply, hSS, h12, h21]
  have hdiff_nn :
      0 ≤ (blockSub M₂ S Sᶜ * ((principalSub M₁ Sᶜ)⁻¹ - (principalSub M₂ Sᶜ)⁻¹) *
        blockSub M₂ Sᶜ S) i j := by
    simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    have hd : 0 ≤ (principalSub M₁ Sᶜ)⁻¹ b a - (principalSub M₂ Sᶜ)⁻¹ b a :=
      sub_nonneg.mpr (hinv_le b a)
    rcases hsame with ⟨h12np, h21np⟩ | ⟨h12nn, h21nn⟩
    · have h1 : blockSub M₂ S Sᶜ i b ≤ 0 := h12 ▸ h12np i b
      have h2 : blockSub M₂ Sᶜ S a j ≤ 0 := h21 ▸ h21np a j
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 hd]
    · have h1 : 0 ≤ blockSub M₂ S Sᶜ i b := h12 ▸ h12nn i b
      have h2 : 0 ≤ blockSub M₂ Sᶜ S a j := h21 ▸ h21nn a j
      exact mul_nonneg (mul_nonneg h1 hd) h2
  have hsub_eq :
      blockSub M₂ S Sᶜ * ((principalSub M₁ Sᶜ)⁻¹ - (principalSub M₂ Sᶜ)⁻¹) * blockSub M₂ Sᶜ S =
      blockSub M₂ S Sᶜ * (principalSub M₁ Sᶜ)⁻¹ * blockSub M₂ Sᶜ S -
      blockSub M₂ S Sᶜ * (principalSub M₂ Sᶜ)⁻¹ * blockSub M₂ Sᶜ S := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub_eq, Matrix.sub_apply] at hdiff_nn
  linarith

end BlockInversionAndSchur

/-! ## Section 2: Collatz Monotonicity, Fiedler–Pták $M$-Matrix Equivalences & Berman–Plemmons Splittings -/

section CollatzFiedlerPtakBermanPlemmons

variable {V : Type*}

/-- Collatz inverse-monotonicity predicate: `M *ᵥ x ≥ 0 → x ≥ 0` for every real vector `x`. -/
def IsInvMonotone [Fintype V] (M : Matrix V V ℝ) : Prop :=
  ∀ x : V → ℝ, (∀ i : V, 0 ≤ (M *ᵥ x) i) → ∀ i : V, 0 ≤ x i

/-- **Collatz Inverse-Monotonicity Theorem:** an arbitrary finite square real matrix `M` is
inverse-positive if and only if it is inverse-monotone (`M *ᵥ x ≥ 0 → x ≥ 0`). -/
theorem inv_nonneg_iff_monotone [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    IsInvNonneg M ↔ IsInvMonotone M := by
  constructor
  · rintro ⟨hu, hnn⟩ x hMx i
    have hxeq : x = M⁻¹ *ᵥ (M *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
    rw [hxeq]
    exact hnn.mulVec_nonneg hMx i
  · intro hmono
    have hker : ∀ x : V → ℝ, M *ᵥ x = 0 → x = 0 := by
      intro x hMx
      have hge : ∀ i, 0 ≤ x i := hmono x fun i => by rw [hMx]; exact le_rfl
      have hneg : M *ᵥ (-x) = 0 := by rw [Matrix.mulVec_neg, hMx, neg_zero]
      have hle : ∀ i, 0 ≤ (-x) i := hmono (-x) fun i => by rw [hneg]; exact le_rfl
      ext i
      have h1 := hge i
      have h2 := hle i
      simp only [Pi.neg_apply] at h2
      simp only [Pi.zero_apply]
      linarith
    have hdet_ne : M.det ≠ 0 := by
      intro hdet0
      obtain ⟨x, hxne, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      exact hxne (hker x hMx)
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
    refine ⟨hu, fun i j => ?_⟩
    let col : V → ℝ := M⁻¹ *ᵥ Pi.single j (1 : ℝ)
    have hMcol : ∀ k : V, 0 ≤ (M *ᵥ col) k := by
      intro k
      dsimp only [col]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
    have hnn := hmono col hMcol i
    have hcol_eq : col i = M⁻¹ i j := by simp [col]
    rwa [hcol_eq] at hnn

/-- A real square matrix is a $Z$-matrix if all its off-diagonal entries are nonpositive. -/
def IsZMatrix (M : Matrix V V ℝ) : Prop :=
  ∀ i j : V, i ≠ j → M i j ≤ 0

lemma IsZMatrix.transpose {M : Matrix V V ℝ} (hZ : IsZMatrix M) : IsZMatrix Mᵀ :=
  fun i j hij => hZ j i hij.symm

lemma IsZMatrix.toPrincipalSub {M : Matrix V V ℝ} (hZ : IsZMatrix M) (S : Finset V) :
    IsZMatrix (SignedSupport.principalSub M S) :=
  fun i j hij => hZ i.1 j.1 (fun h => hij (Subtype.ext h))

lemma IsZMatrix.submatrix_equiv {V₁ V₂ : Type*} {M : Matrix V₂ V₂ ℝ}
    (hZ : IsZMatrix M) (e : V₁ ≃ V₂) :
    IsZMatrix (M.submatrix e e) :=
  fun i j hij => hZ (e i) (e j) (fun h => hij (e.injective h))

/-- **Schur Closure of $Z$-Matrices:** the Schur complement of a $Z$-matrix with respect to any
eliminated block having nonnegative inverse is again a $Z$-matrix. -/
theorem IsZMatrix.toSchurComp [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hZ : IsZMatrix M) (S : Finset V) (hDnn : IsNonneg (SignedSupport.principalSub M Sᶜ)⁻¹) :
    IsZMatrix (SchurMonotonicity.schurComp M S) := by
  have h12 : ∀ i j, blockSub M S Sᶜ i j ≤ 0 := fun i j =>
    hZ i.1 j.1 fun heq => (Finset.mem_compl.mp j.2) (heq ▸ i.2)
  have h21 : ∀ i j, blockSub M Sᶜ S i j ≤ 0 := fun i j =>
    hZ i.1 j.1 fun heq => (Finset.mem_compl.mp i.2) (heq.symm ▸ j.2)
  have hle := schurComp_le_principalSub_of_nonpos_coupling S hDnn h12 h21
  intro i j hij
  exact (hle i j).trans (hZ i.1 j.1 (fun h => hij (Subtype.ext h)))

/-- For any inverse-positive $Z$-matrix, every diagonal entry of `M` and of `M⁻¹` is strictly
positive and satisfies `1 ≤ M i i * M⁻¹ i i`. -/
theorem IsZMatrix.diag_pos_of_inv_nonneg [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hZ : IsZMatrix M) (hM : IsInvNonneg M) (i : V) :
    0 < M i i ∧ 0 < M⁻¹ i i ∧ 1 ≤ M i i * M⁻¹ i i := by
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv M hM.1) i) i
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  rw [← Finset.add_sum_erase Finset.univ (fun j => M i j * M⁻¹ j i) (Finset.mem_univ i)] at h1
  have hoff_np : ∑ j ∈ Finset.univ.erase i, M i j * M⁻¹ j i ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (hZ i j (Finset.mem_erase.mp hj).1.symm) (hM.2 j i)
  have hprod : 1 ≤ M i i * M⁻¹ i i := by linarith
  have hBii_pos : 0 < M⁻¹ i i := by
    refine lt_of_le_of_ne (hM.2 i i) (Ne.symm fun h0 => ?_)
    rw [h0, mul_zero] at hprod
    linarith
  have hMii_pos : 0 < M i i := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hprod) (le_of_lt hBii_pos)
  exact ⟨hMii_pos, hBii_pos, hprod⟩

/-- For any $Z$-matrix, every nonnegative strict positive witness `w ≥ 0` with `M *ᵥ w > 0` is
strictly positive in every coordinate. -/
theorem IsZMatrix.witness_strict_pos [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hZ : IsZMatrix M) {w : V → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwpos : ∀ i, 0 < (M *ᵥ w) i) :
    ∀ i : V, 0 < w i := by
  intro i
  refine lt_of_le_of_ne (hw0 i) (Ne.symm fun h0 => ?_)
  have hsum : (M *ᵥ w) i = M i i * w i + ∑ j ∈ Finset.univ.erase i, M i j * w j := by
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.add_sum_erase Finset.univ (fun j => M i j * w j) (Finset.mem_univ i)).symm
  have hoff_np : ∑ j ∈ Finset.univ.erase i, M i j * w j ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (hZ i j (Finset.mem_erase.mp hj).1.symm) (hw0 j)
  have hlt := hwpos i
  rw [hsum, h0, mul_zero, zero_add] at hlt
  linarith

/-- **Collatz Ray-Projection Proof of Strict Semipositivity ⇒ Inverse-Monotonicity for
$Z$-Matrices:** if `IsZMatrix M` and `∃ x > 0, M *ᵥ x > 0`, then `IsInvMonotone M` (and hence
`IsInvNonneg M`). -/
theorem IsZMatrix.inv_monotone_of_strict_semipos [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hZ : IsZMatrix M) {x : V → ℝ} (hx : ∀ i, 0 < x i) (hMx : ∀ i, 0 < (M *ᵥ x) i) :
    IsInvMonotone M := by
  intro h hMh
  by_contra hnot
  push Not at hnot
  let N : Finset V := Finset.univ.filter fun i : V => h i < 0
  have hN_ne : N.Nonempty := by
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let ratio : V → ℝ := fun i => x i / (-h i)
  obtain ⟨i₀, hi₀N, hi₀_min⟩ := N.exists_min_image ratio hN_ne
  have hi₀_neg : h i₀ < 0 := (Finset.mem_filter.mp hi₀N).2
  set t : ℝ := ratio i₀
  have ht_pos : 0 < t := div_pos (hx i₀) (neg_pos.mpr hi₀_neg)
  let z : V → ℝ := x + t • h
  have hz0 : ∀ i, 0 ≤ z i := by
    intro i
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hiN : i ∈ N
    · have hi_neg : h i < 0 := (Finset.mem_filter.mp hiN).2
      have hle : t ≤ x i / (-h i) := hi₀_min i hiN
      have hmul : t * (-h i) ≤ x i := (le_div_iff₀ (neg_pos.mpr hi_neg)).mp hle
      linarith
    · have hi_nn : 0 ≤ h i := by
        by_contra hlt
        exact hiN (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩)
      have := hx i
      nlinarith
  have hzi₀ : z i₀ = 0 := by
    simp only [z, t, ratio, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : -h i₀ ≠ 0 := ne_of_gt (neg_pos.mpr hi₀_neg)
    have h1 : x i₀ / (-h i₀) * h i₀ = -(x i₀ / (-h i₀) * (-h i₀)) := by ring
    rw [h1, div_mul_cancel₀ _ hne]
    ring
  have hMz_pos : 0 < (M *ᵥ z) i₀ := by
    have hlin : (M *ᵥ z) i₀ = (M *ᵥ x) i₀ + t * (M *ᵥ h) i₀ := by
      simp [z, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hlin]
    have := hMx i₀
    have := hMh i₀
    nlinarith
  have hMz_np : (M *ᵥ z) i₀ ≤ 0 := by
    have hsum : (M *ᵥ z) i₀ = M i₀ i₀ * z i₀ + ∑ j ∈ Finset.univ.erase i₀, M i₀ j * z j := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.add_sum_erase Finset.univ (fun j => M i₀ j * z j) (Finset.mem_univ i₀)).symm
    rw [hsum, hzi₀, mul_zero, zero_add]
    exact Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (hZ i₀ j (Finset.mem_erase.mp hj).1.symm) (hz0 j)
  linarith

/-- Helper for Fiedler–Pták `(c) → (d)`: every inverse-positive $Z$-matrix whose nonempty
principal submatrices are inverse-positive has strictly positive determinant. -/
private lemma zMatrix_det_pos_of_all_principal_inv_nonneg :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ),
      Fintype.card W = n → IsZMatrix M →
      (∀ S : Finset W, S.Nonempty → IsInvNonneg (principalSub M S)) →
      0 < M.det := by
  intro n
  induction n with
  | zero =>
    intro W _ _ M hcard _ _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    rw [Matrix.det_isEmpty]
    exact zero_lt_one
  | succ k ih =>
    intro W _ _ M hcard hZ hprin
    have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let i₀ : W := Classical.arbitrary W
    let S₁ : Finset W := {i₀}
    let T : Finset W := S₁ᶜ
    have hM_inv : IsInvNonneg M := by
      let e : {x : W // x ∈ (Finset.univ : Finset W)} ≃ W :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, Finset.mem_univ x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have h1 : principalSub M Finset.univ = M.submatrix e e := rfl
      have h2 := hprin Finset.univ Finset.univ_nonempty
      rwa [h1, isInvNonneg_reindex] at h2
    have hT_inv : IsInvNonneg (principalSub M T) := by
      by_cases hTne : T.Nonempty
      · exact hprin T hTne
      · rw [Finset.not_nonempty_iff_eq_empty] at hTne
        have : IsEmpty {x : W // x ∈ T} := ⟨fun x => by rw [hTne] at x; exact Finset.notMem_empty x.1 x.2⟩
        refine ⟨by rw [Matrix.det_isEmpty]; exact isUnit_one, fun i => isEmptyElim i⟩
    have hT_card : Fintype.card {x : W // x ∈ T} = k := by
      rw [Fintype.card_coe]
      have hcompl : T.card = Fintype.card W - S₁.card := Finset.card_compl S₁
      simp only [S₁, Finset.card_singleton, hcard] at hcompl
      omega
    have hT_prin : ∀ U : Finset {x : W // x ∈ T}, U.Nonempty →
        IsInvNonneg (principalSub (principalSub M T) U) := by
      intro U hUne
      let U' : Finset W := U.map ⟨Subtype.val, Subtype.val_injective⟩
      let eU : {x : {y : W // y ∈ T} // x ∈ U} ≃ {y : W // y ∈ U'} :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.mp y.2; exact ha ▸ a.2⟩,
              by
                obtain ⟨a, haU, ha⟩ := Finset.mem_map.mp y.2
                have heq : (⟨y.1, ha ▸ a.2⟩ : {y : W // y ∈ T}) = a := Subtype.ext ha.symm
                simpa [heq] using haU⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      have hsub : principalSub (principalSub M T) U = (principalSub M U').submatrix eU eU := by
        ext a b; rfl
      rw [hsub, isInvNonneg_reindex]
      exact hprin U' hUne.map
    have hT_det_pos : 0 < (principalSub M T).det :=
      ih (principalSub M T) hT_card (hZ.toPrincipalSub T) hT_prin
    have hC_inv : IsInvNonneg (schurComp M S₁) := schurComp_inv_nonneg hM_inv S₁ hT_inv.1
    have hC_Z : IsZMatrix (schurComp M S₁) := hZ.toSchurComp S₁ hT_inv.2
    let p₀ : {x : W // x ∈ S₁} := ⟨i₀, Finset.mem_singleton_self i₀⟩
    let : Unique {x : W // x ∈ S₁} :=
      { default := p₀
        uniq := fun x => Subtype.ext (Finset.mem_singleton.mp x.2) }
    have hC_det_pos : 0 < (schurComp M S₁).det := by
      rw [Matrix.det_unique]
      exact (hC_Z.diag_pos_of_inv_nonneg hC_inv default).1
    rw [det_eq_det_compl_mul_det_schurComp M S₁ hT_inv.1]
    exact mul_pos hT_det_pos hC_det_pos

/-- Helper for Fiedler–Pták `(d) → (b)`: Schur-induction construction of a strictly positive
vector `x > 0` with `M *ᵥ x > 0` whenever `IsZMatrix M` and every nonempty principal minor is
strictly positive. -/
private lemma zMatrix_strict_semipos_of_principal_minors_pos :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ),
      Fintype.card W = n → IsZMatrix M →
      (∀ S : Finset W, S.Nonempty → 0 < (principalSub M S).det) →
      ∃ x : W → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i := by
  intro n
  induction n with
  | zero =>
    intro W _ _ M hcard _ _
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | succ k ih =>
    intro W _ _ M hcard hZ hdet_pos
    have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let i₀ : W := Classical.arbitrary W
    let F : Finset W := {i₀}
    let K : Finset W := Fᶜ
    let p₀ : {x : W // x ∈ F} := ⟨i₀, Finset.mem_singleton_self i₀⟩
    let : Unique {x : W // x ∈ F} :=
      { default := p₀
        uniq := fun x => Subtype.ext (Finset.mem_singleton.mp x.2) }
    have hMii_pos : 0 < M i₀ i₀ := by
      have h1 := hdet_pos F (Finset.singleton_nonempty i₀)
      rwa [Matrix.det_unique] at h1
    have hF_inv : IsInvNonneg (principalSub M F) := by
      have hD_diag : principalSub M F = Matrix.diagonal (fun _ => M i₀ i₀) := by
        ext a b
        have ha : a = p₀ := Unique.eq_default a
        have hb : b = p₀ := Unique.eq_default b
        subst ha hb
        simp [p₀]
      rw [hD_diag, isInvNonneg_diagonal_iff]
      intro _; exact hMii_pos
    have hF_inv_entry : (principalSub M F)⁻¹ p₀ p₀ = (M i₀ i₀)⁻¹ := by
      have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (principalSub M F) hF_inv.1) p₀) p₀
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_unique, Finset.sum_singleton,
        SignedSupport.principalSub_apply] at h1
      change M i₀ i₀ * (principalSub M F)⁻¹ p₀ p₀ = 1 at h1
      exact eq_inv_of_mul_eq_one_right h1
    let C : Matrix {x : W // x ∈ K} {x : W // x ∈ K} ℝ := schurCompElim M F
    have hC_entry : ∀ a b : {x : W // x ∈ K},
        C a b = M a.1 b.1 - M a.1 i₀ * (M i₀ i₀)⁻¹ * M i₀ b.1 := by
      intro a b
      simp only [C, schurCompElim, Matrix.sub_apply, Matrix.mul_apply, blockSub_apply,
        SignedSupport.principalSub_apply, Finset.univ_unique, Finset.sum_singleton]
      change M a.1 b.1 - M a.1 i₀ * (principalSub M F)⁻¹ p₀ p₀ * M i₀ b.1 = _
      rw [hF_inv_entry]
    have hC_Z : IsZMatrix C := by
      rw [show C = schurComp M Fᶜ from schurCompElim_eq_schurComp_compl M F]
      let e : {x : W // x ∈ F} ≃ {x : W // x ∈ Fᶜᶜ} := Equiv.subtypeEquivRight (by simp)
      have hDnn : IsNonneg (principalSub M Fᶜᶜ)⁻¹ := by
        have hD : principalSub M F = (principalSub M Fᶜᶜ).submatrix e e := by ext a b; rfl
        have h2 : IsInvNonneg ((principalSub M Fᶜᶜ).submatrix e e) := hD ▸ hF_inv
        exact ((isInvNonneg_reindex (principalSub M Fᶜᶜ) e).mp h2).2
      exact hZ.toSchurComp Fᶜ hDnn
    have hK_card : Fintype.card {x : W // x ∈ K} = k := by
      rw [Fintype.card_coe]
      have hcompl : K.card = Fintype.card W - F.card := Finset.card_compl F
      simp only [F, Finset.card_singleton, hcard] at hcompl
      omega
    -- Every nonempty principal minor of `C` is strictly positive via 1-step Schur determinant factorization
    have hC_minors : ∀ U : Finset {x : W // x ∈ K}, U.Nonempty → 0 < (principalSub C U).det := by
      intro U hUne
      let U_W : Finset W := U.map ⟨Subtype.val, Subtype.val_injective⟩
      let S' : Finset W := insert i₀ U_W
      have hi₀_not : i₀ ∉ U_W := by
        intro hmem
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hmem
        have ha' : a.1 = i₀ := ha
        exact (Finset.mem_compl.mp a.2) (Finset.mem_singleton.mpr ha')
      let N := principalSub M S'
      let F_in_S' : Finset {x : W // x ∈ S'} := {⟨i₀, Finset.mem_insert_self i₀ U_W⟩}
      let p₀' : {y : {x : W // x ∈ S'} // y ∈ F_in_S'} :=
        ⟨⟨i₀, Finset.mem_insert_self i₀ U_W⟩, Finset.mem_singleton_self _⟩
      let : Unique {y : {x : W // x ∈ S'} // y ∈ F_in_S'} :=
        { default := p₀'
          uniq := fun x => Subtype.ext (Finset.mem_singleton.mp x.2) }
      have hN_F_det : (principalSub N F_in_S').det = M i₀ i₀ := by
        rw [Matrix.det_unique]; rfl
      have hN_F_u : IsUnit (principalSub N F_in_S').det := by
        rw [hN_F_det]; exact isUnit_iff_ne_zero.mpr (ne_of_gt hMii_pos)
      have hN_F_inv : (principalSub N F_in_S')⁻¹ p₀' p₀' = (M i₀ i₀)⁻¹ := by
        have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (principalSub N F_in_S') hN_F_u) p₀') p₀'
        simp only [Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_unique, Finset.sum_singleton,
          SignedSupport.principalSub_apply] at h1
        change M i₀ i₀ * (principalSub N F_in_S')⁻¹ p₀' p₀' = 1 at h1
        exact eq_inv_of_mul_eq_one_right h1
      let eU : {x : {y : W // y ∈ K} // x ∈ U} ≃ {y : {x : W // x ∈ S'} // y ∈ F_in_S'ᶜ} :=
        { toFun := fun x =>
            ⟨⟨x.1.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩,
              Finset.mem_compl.mpr fun hmem =>
                (Finset.mem_compl.mp x.1.2)
                  (Finset.mem_singleton.mpr (congrArg Subtype.val (Finset.mem_singleton.mp hmem)))⟩
          invFun := fun y =>
            have hy_ne : y.1.1 ≠ i₀ := fun heq =>
              (Finset.mem_compl.mp y.2) (Finset.mem_singleton.mpr (Subtype.ext heq))
            have hy_UW : y.1.1 ∈ U_W := (Finset.mem_insert.mp y.1.2).resolve_left hy_ne
            have hy_K : y.1.1 ∈ K := Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hy_ne)
            ⟨⟨y.1.1, hy_K⟩, by
              obtain ⟨a, haU, ha⟩ := Finset.mem_map.mp hy_UW
              have heq : (⟨y.1.1, hy_K⟩ : {y : W // y ∈ K}) = a := Subtype.ext ha.symm
              simpa [heq] using haU⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      have hCU_eq : principalSub C U = (schurCompElim N F_in_S').submatrix eU eU := by
        ext a b
        simp only [SignedSupport.principalSub_apply, hC_entry, Matrix.submatrix_apply,
          schurCompElim, Matrix.sub_apply, Matrix.mul_apply, blockSub_apply, Finset.univ_unique,
          Finset.sum_singleton]
        change M a.1.1 b.1.1 - M a.1.1 i₀ * (M i₀ i₀)⁻¹ * M i₀ b.1.1 =
          M a.1.1 b.1.1 - M a.1.1 i₀ * (principalSub N F_in_S')⁻¹ p₀' p₀' * M i₀ b.1.1
        rw [hN_F_inv]
      have hdet_eq : N.det = M i₀ i₀ * (principalSub C U).det := by
        have h1 := det_eq_det_mul_det_schurCompElim N F_in_S' hN_F_u
        rw [hN_F_det] at h1
        have h2 : (principalSub C U).det = (schurCompElim N F_in_S').det := by
          rw [hCU_eq, Matrix.det_submatrix_equiv_self]
        rw [h2]
        exact h1
      have hN_pos : 0 < N.det := hdet_pos S' (Finset.insert_nonempty i₀ U_W)
      rw [hdet_eq] at hN_pos
      exact pos_of_mul_pos_right hN_pos (le_of_lt hMii_pos)
    obtain ⟨xK, hxK_pos, hCxK_pos⟩ := ih C hK_card hC_Z hC_minors
    -- Lift `xK` to `x : W → ℝ` with a sufficiently small positive residual `ε` at coordinate `i₀`
    by_cases hKne : K.Nonempty
    · have : Nonempty {x : W // x ∈ K} := hKne.to_subtype
      let bound : {x : W // x ∈ K} → ℝ := fun a =>
        (C *ᵥ xK) a / (1 + (-M a.1 i₀) / M i₀ i₀)
      have hbound_pos : ∀ a : {x : W // x ∈ K}, 0 < bound a := fun a => by
        have hneg : 0 ≤ -M a.1 i₀ :=
          neg_nonneg.mpr (hZ a.1 i₀ (Finset.mem_singleton.not.mp (Finset.mem_compl.mp a.2)))
        have hden : 0 < 1 + (-M a.1 i₀) / M i₀ i₀ := by
          have : 0 ≤ (-M a.1 i₀) / M i₀ i₀ := div_nonneg hneg (le_of_lt hMii_pos)
          linarith
        exact div_pos (hCxK_pos a) hden
      let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty bound
      have hε_pos : 0 < ε := by
        obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty bound
        change 0 < Finset.univ.inf' Finset.univ_nonempty bound
        rw [ha₀]; exact hbound_pos a₀
      have hε_le : ∀ a : {x : W // x ∈ K}, ε * ((-M a.1 i₀) / M i₀ i₀) < (C *ᵥ xK) a := fun a => by
        have hneg : 0 ≤ -M a.1 i₀ :=
          neg_nonneg.mpr (hZ a.1 i₀ (Finset.mem_singleton.not.mp (Finset.mem_compl.mp a.2)))
        have hr : 0 ≤ (-M a.1 i₀) / M i₀ i₀ := div_nonneg hneg (le_of_lt hMii_pos)
        have hle : ε ≤ bound a := Finset.inf'_le bound (Finset.mem_univ a)
        have hden : 0 < 1 + (-M a.1 i₀) / M i₀ i₀ := by linarith
        have hmul : ε * (1 + (-M a.1 i₀) / M i₀ i₀) ≤ (C *ᵥ xK) a := (le_div_iff₀ hden).mp hle
        linarith
      let rowSum : ℝ := ∑ b : {x : W // x ∈ K}, M i₀ b.1 * xK b
      have hrowSum_np : rowSum ≤ 0 :=
        Finset.sum_nonpos fun b _ =>
          mul_nonpos_of_nonpos_of_nonneg
            (hZ i₀ b.1 (Ne.symm (Finset.mem_singleton.not.mp (Finset.mem_compl.mp b.2))))
            (le_of_lt (hxK_pos b))
      let xi₀ : ℝ := (M i₀ i₀)⁻¹ * (ε - rowSum)
      have hxi₀_pos : 0 < xi₀ := mul_pos (inv_pos.mpr hMii_pos) (by linarith)
      let x : W → ℝ := fun w => if hw : w ∈ K then xK ⟨w, hw⟩ else xi₀
      have hx_pos : ∀ w : W, 0 < x w := fun w => by
        dsimp only [x]
        split_ifs with hw
        · exact hxK_pos ⟨w, hw⟩
        · exact hxi₀_pos
      have hsplit_mv : ∀ w : W,
          (M *ᵥ x) w = M w i₀ * xi₀ + ∑ b : {y : W // y ∈ K}, M w b.1 * xK b := by
        intro w
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ (fun j => M w j * x j) (Finset.mem_univ i₀)]
        have hi₀_notK : i₀ ∉ K := by simp [K, F]
        have hK_eq : Finset.univ.erase i₀ = K := by
          ext y; simp [K, F]
        rw [hK_eq]
        congr 1
        · simp [x, hi₀_notK]
        · rw [Finset.univ_eq_attach, ← Finset.sum_attach K (fun j => M w j * x j)]
          refine Finset.sum_congr rfl fun b _ => by simp [x, b.2]
      refine ⟨x, hx_pos, fun w => ?_⟩
      rw [hsplit_mv w]
      by_cases hw : w = i₀
      · subst hw
        have hcalc : M i₀ i₀ * xi₀ + ∑ b : {y : W // y ∈ K}, M i₀ b.1 * xK b = ε := by
          change M i₀ i₀ * ((M i₀ i₀)⁻¹ * (ε - rowSum)) + rowSum = ε
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hMii_pos), one_mul]
          ring
        rw [hcalc]
        exact hε_pos
      · have hwK : w ∈ K := Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hw)
        let a : {y : W // y ∈ K} := ⟨w, hwK⟩
        have hCxK : (C *ᵥ xK) a =
            (∑ b : {y : W // y ∈ K}, M w b.1 * xK b) - M w i₀ * (M i₀ i₀)⁻¹ * rowSum := by
          simp only [Matrix.mulVec, dotProduct, hC_entry, a, rowSum, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        have hcalc : M w i₀ * xi₀ + ∑ b : {y : W // y ∈ K}, M w b.1 * xK b =
            (C *ᵥ xK) a - ε * ((-M w i₀) / M i₀ i₀) := by
          rw [hCxK]
          dsimp only [xi₀]
          ring
        rw [hcalc]
        linarith [hε_le a]
    · -- `K = ∅`, so `W` is the singleton `{i₀}`
      rw [Finset.not_nonempty_iff_eq_empty] at hKne
      have hsub : ∀ w : W, w = i₀ := fun w => by
        by_contra hne
        have hmem : w ∈ K := Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hne)
        rw [hKne] at hmem
        exact Finset.notMem_empty w hmem
      refine ⟨fun _ => 1, fun _ => zero_lt_one, fun w => ?_⟩
      rw [hsub w]
      simp only [Matrix.mulVec, dotProduct, mul_one]
      rw [Finset.sum_eq_single i₀ (fun b _ hb => False.elim (hb (hsub b)))
        (fun h => False.elim (h (Finset.mem_univ i₀)))]
      exact hMii_pos

/-- **Fiedler–Pták $M$-Matrix Equivalence Theorem:**
for any $Z$-matrix `M : Matrix V V ℝ` (`∀ i ≠ j, M i j ≤ 0`), the following five conditions are
pairwise equivalent:
1. `IsInvNonneg M` (`M` is invertible with `M⁻¹ ≥ 0`);
2. `∃ x : V → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < (M *ᵥ x) i)` (strict semipositivity);
3. `HasStrictPosWitness M` (`∃ w ≥ 0, M *ᵥ w > 0`);
4. `∀ S : Finset V, S.Nonempty → IsInvNonneg (principalSub M S)` (every nonempty principal
   submatrix is inverse-positive);
5. `∀ S : Finset V, S.Nonempty → 0 < (principalSub M S).det` (every nonempty principal minor is
   strictly positive). -/
theorem fiedler_ptak_m_matrix_equivalences [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hZ : IsZMatrix M) :
    (IsInvNonneg M ↔ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) ∧
    (IsInvNonneg M ↔ HasStrictPosWitness M) ∧
    (IsInvNonneg M ↔ ∀ S : Finset V, S.Nonempty → IsInvNonneg (principalSub M S)) ∧
    (IsInvNonneg M ↔ ∀ S : Finset V, S.Nonempty → 0 < (principalSub M S).det) := by
  have h12 : IsInvNonneg M → ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i := by
    intro hM
    refine ⟨M⁻¹ *ᵥ fun _ => 1,
      fun i => (SignedSupport.inv_nonneg_row_pos (Matrix.nonsing_inv_mul M hM.1) hM.2 i).2,
      fun i => ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.1, Matrix.one_mulVec]
    exact zero_lt_one
  have h23 : (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) → HasStrictPosWitness M :=
    fun ⟨x, hx, hMx⟩ => ⟨x, fun i => le_of_lt (hx i), hMx⟩
  have h32 : HasStrictPosWitness M → ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i :=
    fun ⟨w, hw0, hwpos⟩ => ⟨w, hZ.witness_strict_pos hw0 hwpos, hwpos⟩
  have h24 : (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) →
      ∀ S : Finset V, S.Nonempty → IsInvNonneg (principalSub M S) := by
    rintro ⟨x, hx, hMx⟩ S _
    rw [inv_nonneg_iff_monotone]
    refine (hZ.toPrincipalSub S).inv_monotone_of_strict_semipos (x := fun i => x i.1)
      (fun i => hx i.1) (fun i => ?_)
    have hsplit : (M *ᵥ x) i.1 =
        (principalSub M S *ᵥ fun j => x j.1) i + ∑ j ∈ Sᶜ, M i.1 j * x j := by
      simp only [Matrix.mulVec, dotProduct, SignedSupport.principalSub_apply]
      rw [← Finset.sum_add_sum_compl S (fun j => M i.1 j * x j)]
      congr 1
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => M i.1 j * x j)]
    have hout_np : ∑ j ∈ Sᶜ, M i.1 j * x j ≤ 0 :=
      Finset.sum_nonpos fun j hj =>
        mul_nonpos_of_nonpos_of_nonneg
          (hZ i.1 j fun heq => (Finset.mem_compl.mp hj) (heq ▸ i.2))
          (le_of_lt (hx j))
    linarith [hMx i.1]
  have h45 : (∀ S : Finset V, S.Nonempty → IsInvNonneg (principalSub M S)) →
      ∀ S : Finset V, S.Nonempty → 0 < (principalSub M S).det := by
    intro hprin S _
    refine zMatrix_det_pos_of_all_principal_inv_nonneg (Fintype.card {x : V // x ∈ S})
      (principalSub M S) rfl (hZ.toPrincipalSub S) fun U hUne => ?_
    let U' : Finset V := U.map ⟨Subtype.val, Subtype.val_injective⟩
    let eU : {x : {y : V // y ∈ S} // x ∈ U} ≃ {y : V // y ∈ U'} :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.mp y.2; exact ha ▸ a.2⟩,
            by
              obtain ⟨a, haU, ha⟩ := Finset.mem_map.mp y.2
              have heq : (⟨y.1, ha ▸ a.2⟩ : {y : V // y ∈ S}) = a := Subtype.ext ha.symm
              simpa [heq] using haU⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    have hsub : principalSub (principalSub M S) U = (principalSub M U').submatrix eU eU := by
      ext a b; rfl
    rw [hsub, isInvNonneg_reindex]
    exact hprin U' hUne.map
  have h52 : (∀ S : Finset V, S.Nonempty → 0 < (principalSub M S).det) →
      ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i :=
    zMatrix_strict_semipos_of_principal_minors_pos (Fintype.card V) M rfl hZ
  have h21 : (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) → IsInvNonneg M := by
    rintro ⟨x, hx, hMx⟩
    exact (inv_nonneg_iff_monotone M).mpr (hZ.inv_monotone_of_strict_semipos hx hMx)
  exact ⟨⟨h12, h21⟩, ⟨fun h => h23 (h12 h), fun h => h21 (h32 h)⟩,
    ⟨fun h => h24 (h12 h), fun h => h21 (h52 (h45 h))⟩,
    ⟨fun h => h45 (h24 (h12 h)), fun h => h21 (h52 h)⟩⟩

/-- **$M$-Matrix Comparison Theorem:** if `M₁` is inverse-positive, `M₂` is a $Z$-matrix, and
`M₁ ≤ M₂` entrywise, then `M₂` is also inverse-positive and `M₂⁻¹ ≤ M₁⁻¹` entrywise. -/
theorem IsZMatrix.inv_nonneg_of_le [Fintype V] [DecidableEq V] {M₁ M₂ : Matrix V V ℝ}
    (hZ₂ : IsZMatrix M₂) (hM₁ : IsInvNonneg M₁) (hle : ∀ i j : V, M₁ i j ≤ M₂ i j) :
    IsInvNonneg M₂ ∧ ∀ i j : V, M₂⁻¹ i j ≤ M₁⁻¹ i j := by
  let x : V → ℝ := M₁⁻¹ *ᵥ fun _ => 1
  have hx : ∀ i, 0 < x i := fun i =>
    (SignedSupport.inv_nonneg_row_pos (Matrix.nonsing_inv_mul M₁ hM₁.1) hM₁.2 i).2
  have hM₂x : ∀ i, 0 < (M₂ *ᵥ x) i := fun i => by
    have h1 : (M₁ *ᵥ x) i = 1 := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₁ hM₁.1, Matrix.one_mulVec]
    have h2 : (M₁ *ᵥ x) i ≤ (M₂ *ᵥ x) i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle i j) (le_of_lt (hx j))
    linarith
  have hM₂ : IsInvNonneg M₂ :=
    (fiedler_ptak_m_matrix_equivalences hZ₂).1.mpr ⟨x, hx, hM₂x⟩
  exact ⟨hM₂, inv_le_inv_of_le_of_inv_nonneg hM₁ hM₂ hle⟩

/-- **Bridge to `DATG.Core.SignedSupport.IsMinimalPosSupport`:** no $Z$-matrix on `≥ 2` indices
can have minimal positive support (since every nonempty principal submatrix inherits a strict
positive witness). Hence every minimal positive support of size `≥ 2` is genuinely non-$Z$. -/
theorem IsZMatrix.not_isMinimalPosSupport_of_two_le_card [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hZ : IsZMatrix M) (hcard : 2 ≤ Fintype.card V) :
    ¬ IsMinimalPosSupport M := by
  intro hmin
  have hM : IsInvNonneg M := (fiedler_ptak_m_matrix_equivalences hZ).2.1.mpr hmin.1
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₀ : V := Classical.arbitrary V
  let S : Finset V := {i₀}
  have hSuniv : S ≠ Finset.univ := fun heq => by
    have h1 := congrArg Finset.card heq
    simp only [S, Finset.card_singleton, Finset.card_univ] at h1
    omega
  have hS_inv : IsInvNonneg (SignedSupport.principalSub M S) :=
    (fiedler_ptak_m_matrix_equivalences hZ).2.2.1.mp hM S (Finset.singleton_nonempty i₀)
  exact hmin.2 S (Finset.singleton_nonempty i₀) hSuniv
    (SignedSupport.hasStrictPosWitness_of_inv_nonneg hS_inv.1 hS_inv.2)

/-! ### General Nonnegative Contraction Equivalences, Transpose & Similarity Invariance of `perronRoot` -/

/-- **Four-Way Spectral Contraction Equivalence (Arbitrary Nonnegative Matrices, Possibly
Reducible):** for ANY nonnegative matrix `K` on a nonempty finite type, the following are
equivalent:
1. `perronRoot K < 1`;
2. `∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (K *ᵥ x) i < x i`;
3. `∀ i j : V, Summable fun k : ℕ => (K ^ k) i j`;
4. `∀ i j : V, Filter.Tendsto (fun k : ℕ => (K ^ k) i j) Filter.atTop (nhds 0)`. -/
theorem perronRoot_lt_one_iff_equivalences [Fintype V] [DecidableEq V] [Nonempty V]
    {K : Matrix V V ℝ} (hK : IsNonneg K) :
    (perronRoot K < 1 ↔ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (K *ᵥ x) i < x i) ∧
    (perronRoot K < 1 ↔ ∀ i j : V, Summable fun k : ℕ => (K ^ k) i j) ∧
    (perronRoot K < 1 ↔
      ∀ i j : V, Filter.Tendsto (fun k : ℕ => (K ^ k) i j) Filter.atTop (nhds 0)) := by
  have h12 : perronRoot K < 1 → ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (K *ᵥ x) i < x i := by
    intro hlt
    have hne : {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper K x}.Nonempty :=
      ⟨cwUpper K (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
    obtain ⟨r, ⟨x, hx, rfl⟩, hrlt⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨x, hx, fun i => ?_⟩
    have h1 := SpectralPerron.mulVec_le_cwUpper_mul K hx i
    have h2 : cwUpper K x * x i < 1 * x i := mul_lt_mul_of_pos_right hrlt (hx i)
    linarith
  have h21 : (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (K *ᵥ x) i < x i) → perronRoot K < 1 := by
    rintro ⟨x, hx, hlt⟩
    have hcw : cwUpper K x < 1 := by
      rw [cwUpper, Finset.sup'_lt_iff]
      intro i _
      exact (div_lt_one (hx i)).mpr (hlt i)
    exact lt_of_le_of_lt (SpectralPerron.perronRoot_le_cwUpper hK hx) hcw
  have h23 : (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (K *ᵥ x) i < x i) →
      ∀ i j : V, Summable fun k : ℕ => (K ^ k) i j := by
    rintro ⟨x, hx, hlt⟩
    have hcw : cwUpper K x < 1 := by
      rw [cwUpper, Finset.sup'_lt_iff]
      intro i _
      exact (div_lt_one (hx i)).mpr (hlt i)
    exact (SignedSupport.geometric_series_inv_nonneg_of_cwUpper_lt_one hK hx hcw).1
  have h34 : (∀ i j : V, Summable fun k : ℕ => (K ^ k) i j) →
      ∀ i j : V, Filter.Tendsto (fun k : ℕ => (K ^ k) i j) Filter.atTop (nhds 0) :=
    fun hsum i j => (hsum i j).tendsto_atTop_zero
  have h42 : (∀ i j : V, Filter.Tendsto (fun k : ℕ => (K ^ k) i j) Filter.atTop (nhds 0)) →
      ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (K *ᵥ x) i < x i := by
    intro htend
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    set δ : ℝ := 1 / (2 * (Fintype.card V : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hexN : ∀ p : V × V, ∃ N : ℕ, ∀ m ≥ N, (K ^ m) p.1 p.2 < δ := by
      intro p
      have h := (Metric.tendsto_atTop.mp (htend p.1 p.2)) δ hδ_pos
      obtain ⟨N, hN⟩ := h
      refine ⟨N, fun m hm => ?_⟩
      have h1 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hK.pow m p.1 p.2)] at h1
      exact h1
    choose Nmap hNmap using hexN
    let N : ℕ := (Finset.univ.sup Nmap) + 1
    have hN_ge : ∀ i j : V, Nmap (i, j) ≤ N := fun i j =>
      le_trans (Finset.le_sup (f := Nmap) (Finset.mem_univ (i, j))) (Nat.le_succ _)
    have hKN_lt : ∀ i : V, ((K ^ N) *ᵥ fun _ => 1) i < 1 / 2 := fun i => by
      simp only [Matrix.mulVec, dotProduct, mul_one]
      calc ∑ j : V, (K ^ N) i j
          < ∑ _j : V, δ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
            fun j _ => hNmap (i, j) N (hN_ge i j)
        _ = (Fintype.card V : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 / 2 := by dsimp only [δ]; field_simp [ne_of_gt hcard_pos]
    let e : V → ℝ := fun _ => 1
    let x : V → ℝ := fun i => ∑ k ∈ Finset.range N, ((K ^ k) *ᵥ e) i
    have hx_pos : ∀ i : V, 0 < x i := fun i => by
      have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (Nat.succ_pos _)
      have hge1 : 1 ≤ x i := by
        have h1 := Finset.single_le_sum
          (fun k _ => (hK.pow k).mulVec_nonneg (fun _ => zero_le_one) i) h0mem
        simpa [e] using h1
      linarith
    have hKx_lt : ∀ i : V, (K *ᵥ x) i < x i := fun i => by
      have hKsum : (K *ᵥ x) i = ∑ k ∈ Finset.range N, ((K ^ (k + 1)) *ᵥ e) i := by
        simp only [Matrix.mulVec, dotProduct, x, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (K *ᵥ ((K ^ k) *ᵥ e)) i = ((K ^ (k + 1)) *ᵥ e) i := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
        simpa [Matrix.mulVec, dotProduct, Finset.mul_sum] using h1
      have htele : (∑ k ∈ Finset.range N, ((K ^ (k + 1)) *ᵥ e) i) + ((K ^ 0) *ᵥ e) i =
          (∑ k ∈ Finset.range N, ((K ^ k) *ᵥ e) i) + ((K ^ N) *ᵥ e) i := by
        have h1 := Finset.sum_range_succ' (fun k => ((K ^ k) *ᵥ e) i) N
        have h2 := Finset.sum_range_succ (fun k => ((K ^ k) *ᵥ e) i) N
        linarith
      rw [hKsum]
      have h0eq : ((K ^ 0) *ᵥ e) i = 1 := by simp [e]
      have hltN := hKN_lt i
      dsimp only [x]
      linarith
    exact ⟨x, hx_pos, hKx_lt⟩
  exact ⟨⟨h12, h21⟩, ⟨fun h => h23 (h12 h), fun h => h21 (h42 (h34 h))⟩,
    ⟨fun h => h34 (h23 (h12 h)), fun h => h21 (h42 h)⟩⟩

/-- Scaling homogeneity of `perronRoot` for positive scalars `c > 0` (arbitrary nonnegative `K`). -/
lemma perronRoot_smul_of_pos [Fintype V] [Nonempty V] {K : Matrix V V ℝ} (hK : IsNonneg K)
    {c : ℝ} (hc : 0 < c) :
    perronRoot (c • K) = c * perronRoot K := by
  have hcw : ∀ x : V → ℝ, cwUpper (c • K) x = c * cwUpper K x := fun x => by
    unfold cwUpper
    have hfun : (fun i => ((c • K) *ᵥ x) i / x i) = fun i => c * ((K *ᵥ x) i / x i) := by
      ext i
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [hfun]
    have h1 : ∀ i ∈ (Finset.univ : Finset V),
        c * ((K *ᵥ x) i / x i) ≤ c * Finset.univ.sup' Finset.univ_nonempty (fun j => (K *ᵥ x) j / x j) :=
      fun i hi => mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => (K *ᵥ x) j / x j) hi) (le_of_lt hc)
    apply le_antisymm
    · exact Finset.sup'_le _ _ h1
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => (K *ᵥ x) j / x j)
      rw [hi₀]
      exact Finset.le_sup' (fun i => c * ((K *ᵥ x) i / x i)) (Finset.mem_univ i₀)
  apply le_antisymm
  · have hne : {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper K x}.Nonempty :=
      ⟨cwUpper K (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
    rw [← div_le_iff₀' hc]
    refine le_csInf hne ?_
    rintro r ⟨x, hx, rfl⟩
    rw [div_le_iff₀' hc, ← hcw x]
    exact SpectralPerron.perronRoot_le_cwUpper (hK.smul (le_of_lt hc)) hx
  · have hne : {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper (c • K) x}.Nonempty :=
      ⟨cwUpper (c • K) (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨x, hx, rfl⟩
    rw [hcw x]
    exact mul_le_mul_of_nonneg_left (SpectralPerron.perronRoot_le_cwUpper hK hx) (le_of_lt hc)

/-- **General Transpose Invariance of `perronRoot` (No Irreducibility Required!):**
for EVERY nonnegative square matrix `K` (reducible or irreducible), `perronRoot Kᵀ = perronRoot K`. -/
theorem perronRoot_transpose_eq_general [Fintype V] [DecidableEq V] [Nonempty V]
    {K : Matrix V V ℝ} (hK : IsNonneg K) :
    perronRoot Kᵀ = perronRoot K := by
  have hKt : IsNonneg Kᵀ := (SpectralPerron.isNonneg_transpose_iff K).mpr hK
  have hiff : ∀ r : ℝ, 0 < r → (perronRoot Kᵀ < r ↔ perronRoot K < r) := by
    intro r hr
    have h1 : perronRoot Kᵀ < r ↔ perronRoot (r⁻¹ • Kᵀ) < 1 := by
      rw [perronRoot_smul_of_pos hKt (inv_pos.mpr hr)]
      constructor
      · intro h
        have := mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
        rwa [inv_mul_cancel₀ (ne_of_gt hr)] at this
      · intro h
        have := mul_lt_mul_of_pos_left h hr
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr), one_mul, mul_one] at this
    have h2 : perronRoot K < r ↔ perronRoot (r⁻¹ • K) < 1 := by
      rw [perronRoot_smul_of_pos hK (inv_pos.mpr hr)]
      constructor
      · intro h
        have := mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
        rwa [inv_mul_cancel₀ (ne_of_gt hr)] at this
      · intro h
        have := mul_lt_mul_of_pos_left h hr
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr), one_mul, mul_one] at this
    rw [h1, h2, (perronRoot_lt_one_iff_equivalences (hKt.smul (inv_nonneg.mpr (le_of_lt hr)))).2.2,
      (perronRoot_lt_one_iff_equivalences (hK.smul (inv_nonneg.mpr (le_of_lt hr)))).2.2]
    have hpowT : ∀ m : ℕ, ∀ i j : V, (((r⁻¹ • Kᵀ) ^ m) i j) = (((r⁻¹ • K) ^ m) j i) := by
      intro m i j
      have hsm : r⁻¹ • Kᵀ = (r⁻¹ • K)ᵀ := rfl
      rw [hsm, SpectralPerron.pow_transpose, Matrix.transpose_apply]
    constructor
    · intro h i j; simpa only [hpowT] using h j i
    · intro h i j; simpa only [hpowT] using h j i
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set r : ℝ := (perronRoot K + perronRoot Kᵀ) / 2
    have hr : 0 < r := by dsimp only [r]; linarith [SpectralPerron.perronRoot_nonneg hK]
    have hltK : perronRoot K < r := by dsimp only [r]; linarith
    have hltKt : perronRoot Kᵀ < r := (hiff r hr).mpr hltK
    dsimp only [r] at hltKt; linarith
  · by_contra hgt
    push Not at hgt
    set r : ℝ := (perronRoot Kᵀ + perronRoot K) / 2
    have hr : 0 < r := by dsimp only [r]; linarith [SpectralPerron.perronRoot_nonneg hKt]
    have hltKt : perronRoot Kᵀ < r := by dsimp only [r]; linarith
    have hltK : perronRoot K < r := (hiff r hr).mp hltKt
    dsimp only [r] at hltK; linarith

/-- **Similarity Invariance of `perronRoot` (`P⁻¹ * Q` vs. `Q * P⁻¹`):**
if `P` is invertible and both `P⁻¹ * Q` and `Q * P⁻¹` are nonnegative, then
`perronRoot (P⁻¹ * Q) = perronRoot (Q * P⁻¹)` (even when reducible). -/
theorem perronRoot_conj_eq_of_isUnit [Fintype V] [DecidableEq V] [Nonempty V]
    {P Q : Matrix V V ℝ} (hP : IsUnit P.det)
    (h1 : IsNonneg (P⁻¹ * Q)) (h2 : IsNonneg (Q * P⁻¹)) :
    perronRoot (P⁻¹ * Q) = perronRoot (Q * P⁻¹) := by
  let T := P⁻¹ * Q
  let U := Q * P⁻¹
  have hconj : ∀ m : ℕ, T ^ m = P⁻¹ * (U ^ m) * P ∧ U ^ m = P * (T ^ m) * P⁻¹ := by
    intro m
    induction m with
    | zero =>
      simp [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv P hP]
    | succ m ih =>
      constructor
      · rw [pow_succ, ih.1, pow_succ]
        calc P⁻¹ * U ^ m * P * (P⁻¹ * Q)
            = P⁻¹ * U ^ m * (P * P⁻¹) * Q := by simp only [Matrix.mul_assoc]
          _ = P⁻¹ * U ^ m * 1 * Q := by rw [Matrix.mul_nonsing_inv P hP]
          _ = P⁻¹ * U ^ m * (Q * (P⁻¹ * P)) := by
              rw [Matrix.mul_one, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
          _ = P⁻¹ * (U ^ m * U) * P := by simp only [U, Matrix.mul_assoc]
      · rw [pow_succ, ih.2, pow_succ]
        calc P * T ^ m * P⁻¹ * (Q * P⁻¹)
            = P * T ^ m * (P⁻¹ * Q) * P⁻¹ := by simp only [Matrix.mul_assoc]
          _ = P * (T ^ m * T) * P⁻¹ := by simp only [T, Matrix.mul_assoc]
  have hmul_tendsto : ∀ (A B : Matrix V V ℝ) (F : ℕ → Matrix V V ℝ),
      (∀ i j : V, Filter.Tendsto (fun m => F m i j) Filter.atTop (nhds 0)) →
      ∀ i j : V, Filter.Tendsto (fun m => (A * F m * B) i j) Filter.atTop (nhds 0) := by
    intro A B F hF i j
    have hrew : (fun m => (A * F m * B) i j) =
        fun m => ∑ a : V, ∑ b : V, (A i b * B a j) * F m b a := by
      funext m
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hrew]
    have hsum0 : (0 : ℝ) = ∑ _a : V, ∑ _b : V, (0 : ℝ) := by simp
    rw [hsum0]
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    simpa using (hF b a).const_mul (A i b * B a j)
  have hiff : ∀ r : ℝ, 0 < r → (perronRoot T < r ↔ perronRoot U < r) := by
    intro r hr
    have hrT : perronRoot T < r ↔ perronRoot (r⁻¹ • T) < 1 := by
      rw [perronRoot_smul_of_pos h1 (inv_pos.mpr hr)]
      constructor
      · intro h; have := mul_lt_mul_of_pos_left h (inv_pos.mpr hr); rwa [inv_mul_cancel₀ (ne_of_gt hr)] at this
      · intro h; have := mul_lt_mul_of_pos_left h hr; rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr), one_mul, mul_one] at this
    have hrU : perronRoot U < r ↔ perronRoot (r⁻¹ • U) < 1 := by
      rw [perronRoot_smul_of_pos h2 (inv_pos.mpr hr)]
      constructor
      · intro h; have := mul_lt_mul_of_pos_left h (inv_pos.mpr hr); rwa [inv_mul_cancel₀ (ne_of_gt hr)] at this
      · intro h; have := mul_lt_mul_of_pos_left h hr; rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr), one_mul, mul_one] at this
    rw [hrT, hrU, (perronRoot_lt_one_iff_equivalences (h1.smul (inv_nonneg.mpr (le_of_lt hr)))).2.2,
      (perronRoot_lt_one_iff_equivalences (h2.smul (inv_nonneg.mpr (le_of_lt hr)))).2.2]
    constructor
    · intro hT i j
      have hUeq : (fun m => ((r⁻¹ • U) ^ m) i j) =
          fun m => (P * ((r⁻¹ • T) ^ m) * P⁻¹) i j := by
        funext m
        simp only [smul_pow, Matrix.mul_smul, Matrix.smul_mul, (hconj m).2]
      rw [hUeq]
      exact hmul_tendsto P P⁻¹ (fun m => (r⁻¹ • T) ^ m) hT i j
    · intro hU i j
      have hTeq : (fun m => ((r⁻¹ • T) ^ m) i j) =
          fun m => (P⁻¹ * ((r⁻¹ • U) ^ m) * P) i j := by
        funext m
        simp only [smul_pow, Matrix.mul_smul, Matrix.smul_mul, (hconj m).1]
      rw [hTeq]
      exact hmul_tendsto P⁻¹ P (fun m => (r⁻¹ • U) ^ m) hU i j
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set r : ℝ := (perronRoot U + perronRoot T) / 2
    have hr : 0 < r := by dsimp only [r]; linarith [SpectralPerron.perronRoot_nonneg h2]
    have hlt := (hiff r hr).mpr (show perronRoot U < r by dsimp only [r]; linarith)
    dsimp only [r] at hlt; linarith
  · by_contra hgt
    push Not at hgt
    set r : ℝ := (perronRoot T + perronRoot U) / 2
    have hr : 0 < r := by dsimp only [r]; linarith [SpectralPerron.perronRoot_nonneg h1]
    have hlt := (hiff r hr).mp (show perronRoot T < r by dsimp only [r]; linarith)
    dsimp only [r] at hlt; linarith

/-! ### Berman–Plemmons Regular & Weak-Regular Splitting Theorems (Zero $Z$-Matrix Assumption!) -/

/-- A regular splitting `M = P - Q`: `P` is inverse-positive and `Q ≥ 0`. -/
def IsRegularSplitting [Fintype V] [DecidableEq V] (M P Q : Matrix V V ℝ) : Prop :=
  M = P - Q ∧ IsInvNonneg P ∧ IsNonneg Q

/-- A weak regular splitting of the first kind `M = P - Q`: `P` is inverse-positive and
`P⁻¹ * Q ≥ 0` (even if `Q` has negative entries!). -/
def IsWeakRegularSplittingFirst [Fintype V] [DecidableEq V] (M P Q : Matrix V V ℝ) : Prop :=
  M = P - Q ∧ IsInvNonneg P ∧ IsNonneg (P⁻¹ * Q)

/-- A weak regular splitting of the second kind `M = P - Q`: `P` is inverse-positive and
`Q * P⁻¹ ≥ 0` (even if `Q` has negative entries!). -/
def IsWeakRegularSplittingSecond [Fintype V] [DecidableEq V] (M P Q : Matrix V V ℝ) : Prop :=
  M = P - Q ∧ IsInvNonneg P ∧ IsNonneg (Q * P⁻¹)

lemma IsRegularSplitting.toWeakFirst [Fintype V] [DecidableEq V] {M P Q : Matrix V V ℝ}
    (h : IsRegularSplitting M P Q) : IsWeakRegularSplittingFirst M P Q :=
  ⟨h.1, h.2.1, h.2.1.2.mul h.2.2⟩

lemma IsRegularSplitting.toWeakSecond [Fintype V] [DecidableEq V] {M P Q : Matrix V V ℝ}
    (h : IsRegularSplitting M P Q) : IsWeakRegularSplittingSecond M P Q :=
  ⟨h.1, h.2.1, h.2.2.mul h.2.1.2⟩

lemma isWeakRegularSplittingSecond_iff_transpose_first [Fintype V] [DecidableEq V]
    (M P Q : Matrix V V ℝ) :
    IsWeakRegularSplittingSecond M P Q ↔ IsWeakRegularSplittingFirst Mᵀ Pᵀ Qᵀ := by
  have hinvT : ∀ hP : IsUnit P.det, (Pᵀ)⁻¹ = (P⁻¹)ᵀ := by
    intro hP
    have hPT : IsUnit Pᵀ.det := by simpa [Matrix.det_transpose] using hP
    have h1 : Pᵀ * (P⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hP, Matrix.transpose_one]
    calc (Pᵀ)⁻¹ = (Pᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Pᵀ)⁻¹ * (Pᵀ * (P⁻¹)ᵀ) := by rw [h1]
      _ = ((Pᵀ)⁻¹ * Pᵀ) * (P⁻¹)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (P⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ hPT]
      _ = (P⁻¹)ᵀ := Matrix.one_mul _
  constructor
  · rintro ⟨hM, hP, hQP⟩
    refine ⟨by rw [hM, Matrix.transpose_sub], (isInvNonneg_transpose_iff P).mpr hP, ?_⟩
    rw [hinvT hP.1, ← Matrix.transpose_mul]
    exact (SpectralPerron.isNonneg_transpose_iff _).mpr hQP
  · rintro ⟨hMT, hPT, hPtQt⟩
    have hP : IsInvNonneg P := (isInvNonneg_transpose_iff P).mp hPT
    refine ⟨?_, hP, ?_⟩
    · have := congrArg Matrix.transpose hMT
      simpa [Matrix.transpose_sub] using this
    · rw [hinvT hP.1, ← Matrix.transpose_mul] at hPtQt
      exact (SpectralPerron.isNonneg_transpose_iff _).mp hPtQt

/-- **Berman–Plemmons Weak Regular Splitting Theorem (First Kind, Zero $Z$-Matrix Assumption!):**
for ANY real matrix `M` with a weak regular splitting `M = P - Q` (`IsInvNonneg P`,
`IsNonneg (P⁻¹ * Q)`), the following six conditions are equivalent:
1. `IsInvNonneg M`;
2. `HasStrictPosWitness M`;
3. `∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, ((P⁻¹ * Q) *ᵥ x) i < x i`;
4. `perronRoot (P⁻¹ * Q) < 1`;
5. `∀ i j : V, Summable fun k : ℕ => ((P⁻¹ * Q) ^ k) i j`;
6. `∀ i j : V, Filter.Tendsto (fun k : ℕ => ((P⁻¹ * Q) ^ k) i j) Filter.atTop (nhds 0)`.
Moreover, when any (hence all) of these hold, the Neumann series gives the exact inverse:
`M⁻¹ = Matrix.of (fun i j => ∑' k : ℕ, ((P⁻¹ * Q) ^ k) i j) * P⁻¹`. -/
theorem berman_plemmons_weak_regular_first [Fintype V] [DecidableEq V] [Nonempty V]
    {M P Q : Matrix V V ℝ} (hs : IsWeakRegularSplittingFirst M P Q) :
    (IsInvNonneg M ↔ HasStrictPosWitness M) ∧
    (IsInvNonneg M ↔ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, ((P⁻¹ * Q) *ᵥ x) i < x i) ∧
    (IsInvNonneg M ↔ perronRoot (P⁻¹ * Q) < 1) ∧
    (IsInvNonneg M ↔ ∀ i j : V, Summable fun k : ℕ => ((P⁻¹ * Q) ^ k) i j) ∧
    (IsInvNonneg M ↔
      ∀ i j : V, Filter.Tendsto (fun k : ℕ => ((P⁻¹ * Q) ^ k) i j) Filter.atTop (nhds 0)) ∧
    (IsInvNonneg M →
      M⁻¹ = Matrix.of (fun i j => ∑' k : ℕ, ((P⁻¹ * Q) ^ k) i j) * P⁻¹) := by
  rcases hs with ⟨hM_eq, hP, hT⟩
  let T : Matrix V V ℝ := P⁻¹ * Q
  have hfact : M = P * (1 - T) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP.1,
      Matrix.one_mul, hM_eq]
  have hPM : P⁻¹ * M = 1 - T := by
    rw [hM_eq, Matrix.mul_sub, Matrix.nonsing_inv_mul P hP.1]
  have h12 : IsInvNonneg M → HasStrictPosWitness M := fun hM =>
    SignedSupport.hasStrictPosWitness_of_inv_nonneg hM.1 hM.2
  have h23 : HasStrictPosWitness M → ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (T *ᵥ x) i < x i := by
    rintro ⟨w, hw0, hwpos⟩
    have hPinvMw : ∀ i, 0 < (P⁻¹ *ᵥ (M *ᵥ w)) i := fun i => by
      obtain ⟨j₀, hj₀⟩ := (SignedSupport.inv_nonneg_row_pos (Matrix.nonsing_inv_mul P hP.1) hP.2 i).1
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hP.2 i j) (le_of_lt (hwpos j)))
        ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hwpos j₀)⟩
    have hlt : ∀ i, (T *ᵥ w) i < w i := fun i => by
      have hi := hPinvMw i
      rw [Matrix.mulVec_mulVec, hPM, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi
      linarith
    have hw_pos : ∀ i, 0 < w i := fun i =>
      lt_of_le_of_lt (hT.mulVec_nonneg hw0 i) (hlt i)
    exact ⟨w, hw_pos, hlt⟩
  have h31 : (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (T *ᵥ x) i < x i) →
      IsInvNonneg M ∧ M⁻¹ = Matrix.of (fun i j => ∑' k : ℕ, (T ^ k) i j) * P⁻¹ := by
    rintro ⟨x, hx, hlt⟩
    have hcw : cwUpper T x < 1 := by
      rw [cwUpper, Finset.sup'_lt_iff]
      intro i _
      exact (div_lt_one (hx i)).mpr (hlt i)
    obtain ⟨_, hQnn, hQleft, hQright⟩ :=
      SignedSupport.geometric_series_inv_nonneg_of_cwUpper_lt_one hT hx hcw
    let Qser : Matrix V V ℝ := Matrix.of fun i j => ∑' k : ℕ, (T ^ k) i j
    let S : Matrix V V ℝ := Qser * P⁻¹
    have hMS : M * S = 1 := by
      calc M * S = P * (1 - T) * (Qser * P⁻¹) := by rw [hfact]
        _ = P * ((1 - T) * Qser) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * 1 * P⁻¹ := by rw [hQleft]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv P hP.1]
    exact isInvNonneg_of_mul_eq_one hMS (SpectralPerron.IsNonneg.mul hQnn hP.2)
  have heqT := perronRoot_lt_one_iff_equivalences hT
  have h13 : IsInvNonneg M ↔ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, (T *ᵥ x) i < x i :=
    ⟨fun h => h23 (h12 h), fun h => (h31 h).1⟩
  have h14 : IsInvNonneg M ↔ perronRoot T < 1 := h13.trans heqT.1.symm
  refine ⟨⟨h12, fun h => (h31 (h23 h)).1⟩, h13, h14, h14.trans heqT.2.1, h14.trans heqT.2.2,
    fun h => (h31 (h13.mp h)).2⟩

/-- **Berman–Plemmons Weak Regular Splitting Theorem (Second Kind, Zero $Z$-Matrix Assumption!):**
for ANY real matrix `M` with a weak regular splitting of the second kind `M = P - Q`
(`IsInvNonneg P`, `IsNonneg (Q * P⁻¹)`), `M` is inverse-positive if and only if
`perronRoot (Q * P⁻¹) < 1`, equivalently `∃ x > 0, (Q * P⁻¹) *ᵥ x < x`, equivalently
`(Q * P⁻¹)^k` is summable, equivalently `(Q * P⁻¹)^k → 0`. -/
theorem berman_plemmons_weak_regular_second [Fintype V] [DecidableEq V] [Nonempty V]
    {M P Q : Matrix V V ℝ} (hs : IsWeakRegularSplittingSecond M P Q) :
    (IsInvNonneg M ↔ ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, ((Q * P⁻¹) *ᵥ x) i < x i) ∧
    (IsInvNonneg M ↔ perronRoot (Q * P⁻¹) < 1) ∧
    (IsInvNonneg M ↔ ∀ i j : V, Summable fun k : ℕ => ((Q * P⁻¹) ^ k) i j) ∧
    (IsInvNonneg M ↔
      ∀ i j : V, Filter.Tendsto (fun k : ℕ => ((Q * P⁻¹) ^ k) i j) Filter.atTop (nhds 0)) := by
  have hT := berman_plemmons_weak_regular_first
    ((isWeakRegularSplittingSecond_iff_transpose_first M P Q).mp hs)
  have hinvT : (Pᵀ)⁻¹ = (P⁻¹)ᵀ := by
    have hPT : IsUnit Pᵀ.det := by simpa [Matrix.det_transpose] using hs.2.1.1
    have h1 : Pᵀ * (P⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hs.2.1.1, Matrix.transpose_one]
    calc (Pᵀ)⁻¹ = (Pᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Pᵀ)⁻¹ * (Pᵀ * (P⁻¹)ᵀ) := by rw [h1]
      _ = ((Pᵀ)⁻¹ * Pᵀ) * (P⁻¹)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (P⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ hPT]
      _ = (P⁻¹)ᵀ := Matrix.one_mul _
  have hU_eq : (Pᵀ)⁻¹ * Qᵀ = (Q * P⁻¹)ᵀ := by
    rw [hinvT, ← Matrix.transpose_mul]
  have hρ_eq : perronRoot ((Pᵀ)⁻¹ * Qᵀ) = perronRoot (Q * P⁻¹) := by
    rw [hU_eq, perronRoot_transpose_eq_general hs.2.2]
  have h1ρ : IsInvNonneg M ↔ perronRoot (Q * P⁻¹) < 1 := by
    rw [← isInvNonneg_transpose_iff M, ← hρ_eq]
    exact hT.2.2.1
  have heqU := perronRoot_lt_one_iff_equivalences hs.2.2
  exact ⟨h1ρ.trans heqU.1, h1ρ, h1ρ.trans heqU.2.1, h1ρ.trans heqU.2.2⟩

/-- **Berman–Plemmons Regular Splitting Theorem** (bridging directly to
`DATG.Core.SignedSupport.matrix_loss_iff_perron_lt_one` with zero $Z$-matrix assumption on `M`). -/
theorem berman_plemmons_regular_splitting [Fintype V] [DecidableEq V] [Nonempty V]
    {M P Q : Matrix V V ℝ} (hs : IsRegularSplitting M P Q) :
    (IsInvNonneg M ↔ HasStrictPosWitness M) ∧
    (IsInvNonneg M ↔ perronRoot (P⁻¹ * Q) < 1) ∧
    (perronRoot (P⁻¹ * Q) = perronRoot (Q * P⁻¹)) ∧
    (IsInvNonneg M ↔
      ∀ i j : V, Filter.Tendsto (fun k : ℕ => ((P⁻¹ * Q) ^ k) i j) Filter.atTop (nhds 0)) := by
  have hfirst := berman_plemmons_weak_regular_first hs.toWeakFirst
  have hsim := perronRoot_conj_eq_of_isUnit hs.2.1.1 hs.toWeakFirst.2.2 hs.toWeakSecond.2.2
  have hbridge : HasStrictPosWitness M ↔ perronRoot (P⁻¹ * Q) < 1 := by
    rw [hs.1]
    exact SignedSupport.matrix_loss_iff_perron_lt_one
      (Matrix.mul_nonsing_inv P hs.2.1.1) (Matrix.nonsing_inv_mul P hs.2.1.1) hs.2.1.2 hs.2.2
  exact ⟨hfirst.1, hfirst.1.trans hbridge, hsim, hfirst.2.2.2.2.1⟩

/-! ### Exact Splitting Spectral-Radius Formula & Varga / Woźnicki Splitting Comparison Theorems -/

/-- **Exact Berman–Plemmons Splitting Formula:** for ANY weak regular splitting of the first kind
`M = P - Q` of an inverse-positive matrix `M` (no $Z$-matrix or irreducibility assumptions!),
`M⁻¹ * Q` is entrywise nonnegative and
`perronRoot (P⁻¹ * Q) = perronRoot (M⁻¹ * Q) / (1 + perronRoot (M⁻¹ * Q))`. -/
theorem perronRoot_weak_regular_eq_ratio [Fintype V] [DecidableEq V] [Nonempty V]
    {M P Q : Matrix V V ℝ} (hs : IsWeakRegularSplittingFirst M P Q) (hM : IsInvNonneg M) :
    IsNonneg (M⁻¹ * Q) ∧
      perronRoot (P⁻¹ * Q) = perronRoot (M⁻¹ * Q) / (1 + perronRoot (M⁻¹ * Q)) := by
  rcases hs with ⟨hM_eq, hP, hT_nn⟩
  let T : Matrix V V ℝ := P⁻¹ * Q
  let H : Matrix V V ℝ := M⁻¹ * Q
  have hρT_lt1 : perronRoot T < 1 :=
    (berman_plemmons_weak_regular_first ⟨hM_eq, hP, hT_nn⟩).2.2.1.mp hM
  have hρT_nn : 0 ≤ perronRoot T := SpectralPerron.perronRoot_nonneg hT_nn
  have hPM : P⁻¹ * M = 1 - T := by
    rw [hM_eq, Matrix.mul_sub, Matrix.nonsing_inv_mul P hP.1]
  have hM_inv_eq := (berman_plemmons_weak_regular_first ⟨hM_eq, hP, hT_nn⟩).2.2.2.2.2 hM
  let Qser : Matrix V V ℝ := Matrix.of fun i j => ∑' k : ℕ, (T ^ k) i j
  have hQser_nn : IsNonneg Qser := fun i j => tsum_nonneg fun k => hT_nn.pow k i j
  have hH_eq_QT : H = Qser * T := by
    change M⁻¹ * Q = Qser * (P⁻¹ * Q)
    rw [hM_inv_eq, Matrix.mul_assoc]
  have hH_nn : IsNonneg H := hH_eq_QT ▸ hQser_nn.mul hT_nn
  have hρH_nn : 0 ≤ perronRoot H := SpectralPerron.perronRoot_nonneg hH_nn
  have h1T_inv : (1 - T) * Qser = 1 ∧ Qser * (1 - T) = 1 := by
    have h1 : Qser * (1 - T) = 1 := by
      calc Qser * (1 - T) = Qser * (P⁻¹ * M) := by rw [← hPM]
        _ = (Qser * P⁻¹) * M := (Matrix.mul_assoc _ _ _).symm
        _ = M⁻¹ * M := by rw [← hM_inv_eq]
        _ = 1 := Matrix.nonsing_inv_mul M hM.1
    have h2 : (1 - T) * Qser = 1 := by
      calc (1 - T) * Qser = (P⁻¹ * M) * Qser := by rw [← hPM]
        _ = P⁻¹ * M * (Qser * 1) := by rw [Matrix.mul_one]
        _ = P⁻¹ * M * (Qser * (P⁻¹ * P)) := by rw [Matrix.nonsing_inv_mul P hP.1]
        _ = P⁻¹ * (M * (Qser * P⁻¹)) * P := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * (M * M⁻¹) * P := by rw [← hM_inv_eq]
        _ = P⁻¹ * 1 * P := by rw [Matrix.mul_nonsing_inv M hM.1]
        _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul P hP.1]
    exact ⟨h2, h1⟩
  have hHT_comm : H = T * Qser := by
    have h1 : Qser * T = Qser - 1 := by
      have h := h1T_inv.2
      rw [Matrix.mul_sub, Matrix.mul_one] at h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.sub_apply] at hij ⊢
      linarith
    have h2 : T * Qser = Qser - 1 := by
      have h := h1T_inv.1
      rw [Matrix.sub_mul, Matrix.one_mul] at h
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.sub_apply] at hij ⊢
      linarith
    rw [hH_eq_QT, h1, h2]
  have hQser_eq_1H : Qser = 1 + H := by
    have := h1T_inv.2
    rw [Matrix.mul_sub, Matrix.mul_one] at this
    rw [hH_eq_QT]
    abel_nf
    calc Qser = (Qser - Qser * T) + Qser * T := by abel
      _ = 1 + Qser * T := by rw [this]
  refine ⟨hH_nn, ?_⟩
  -- Inequality 1: `perronRoot T ≤ perronRoot H / (1 + perronRoot H)`
  have hle1 : perronRoot T ≤ perronRoot H / (1 + perronRoot H) := by
    have hstep : ∀ s : ℝ, perronRoot H < s → perronRoot T ≤ s / (1 + s) := by
      intro s hs_gt
      have hs_pos : 0 < s := lt_of_le_of_lt hρH_nn hs_gt
      have hneH : {r : ℝ | ∃ y : V → ℝ, (∀ i, 0 < y i) ∧ r = cwUpper H y}.Nonempty :=
        ⟨cwUpper H (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
      obtain ⟨r, ⟨y, hy, rfl⟩, hrlt⟩ := exists_lt_of_csInf_lt hneH hs_gt
      have hHy_le : ∀ i, (H *ᵥ y) i ≤ s * y i := fun i =>
        (SpectralPerron.mulVec_le_cwUpper_mul H hy i).trans
          (mul_le_mul_of_nonneg_right (le_of_lt hrlt) (le_of_lt (hy i)))
      let x : V → ℝ := Qser *ᵥ y
      have hx_eq : x = y + H *ᵥ y := by
        dsimp only [x]
        rw [hQser_eq_1H, Matrix.add_mulVec, Matrix.one_mulVec]
      have hx_pos : ∀ i, 0 < x i := fun i => by
        rw [hx_eq, Pi.add_apply]
        have := hy i
        have := hH_nn.mulVec_nonneg (fun j => le_of_lt (hy j)) i
        linarith
      have hTx_eq : T *ᵥ x = H *ᵥ y := by
        dsimp only [x]
        rw [Matrix.mulVec_mulVec, ← hHT_comm]
      have hcw_le : cwUpper T x ≤ s / (1 + s) := by
        rw [SpectralPerron.cwUpper_le_iff T hx_pos]
        intro i
        have h1 : (T *ᵥ x) i ≤ s * y i := hTx_eq ▸ hHy_le i
        have h2 : x i = y i + (T *ᵥ x) i := by
          rw [hTx_eq, hx_eq, Pi.add_apply]
        have h1s : 0 < 1 + s := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ h1s]
        nlinarith
      exact (SpectralPerron.perronRoot_le_cwUpper hT_nn hx_pos).trans hcw_le
    by_contra hgt
    push Not at hgt
    -- Pick `s > perronRoot H` so close that `s / (1 + s) < perronRoot T`
    have hden1 : 0 < 1 + perronRoot H := by linarith
    have hgap : 0 < perronRoot T - perronRoot H / (1 + perronRoot H) := sub_pos.mpr hgt
    let ε : ℝ := (perronRoot T - perronRoot H / (1 + perronRoot H)) / 2
    have hε_pos : 0 < ε := by positivity
    let s : ℝ := perronRoot H + ε
    have hs_gt : perronRoot H < s := by dsimp only [s]; linarith
    have h1 := hstep s hs_gt
    have hdiff : s / (1 + s) - perronRoot H / (1 + perronRoot H) ≤ ε := by
      have hden_s : 0 < 1 + s := by dsimp only [s]; linarith
      have hid : s / (1 + s) - perronRoot H / (1 + perronRoot H) =
          ε / ((1 + s) * (1 + perronRoot H)) := by
        dsimp only [s]
        field_simp [ne_of_gt hden_s, ne_of_gt hden1]
        ring
      rw [hid]
      have hge1 : 1 ≤ (1 + s) * (1 + perronRoot H) := by nlinarith
      exact div_le_self (le_of_lt hε_pos) hge1
    dsimp only [ε] at hdiff
    linarith
  -- Inequality 2: `perronRoot H / (1 + perronRoot H) ≤ perronRoot T`
  have hle2 : perronRoot H / (1 + perronRoot H) ≤ perronRoot T := by
    have hstep : ∀ r : ℝ, perronRoot T < r → r < 1 → perronRoot H ≤ r / (1 - r) := by
      intro r hr_gt hr_lt1
      have hr_pos : 0 < r := lt_of_le_of_lt hρT_nn hr_gt
      have hneT : {t : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ t = cwUpper T x}.Nonempty :=
        ⟨cwUpper T (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
      obtain ⟨t, ⟨x, hx, rfl⟩, htlt⟩ := exists_lt_of_csInf_lt hneT hr_gt
      have hTx_le : ∀ i, (T *ᵥ x) i ≤ r * x i := fun i =>
        (SpectralPerron.mulVec_le_cwUpper_mul T hx i).trans
          (mul_le_mul_of_nonneg_right (le_of_lt htlt) (le_of_lt (hx i)))
      let y : V → ℝ := (1 - T) *ᵥ x
      have hy_ge : ∀ i, (1 - r) * x i ≤ y i := fun i => by
        simp only [y, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        linarith [hTx_le i]
      have hy_pos : ∀ i, 0 < y i := fun i =>
        lt_of_lt_of_le (mul_pos (sub_pos.mpr hr_lt1) (hx i)) (hy_ge i)
      have hHy_eq : H *ᵥ y = T *ᵥ x := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec, hHT_comm, Matrix.mul_assoc, h1T_inv.2, Matrix.mul_one]
      have hcw_le : cwUpper H y ≤ r / (1 - r) := by
        rw [SpectralPerron.cwUpper_le_iff H hy_pos]
        intro i
        rw [hHy_eq]
        have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
        rw [div_mul_eq_mul_div, le_div_iff₀ h1r]
        have h1 := hTx_le i
        have h2 := hy_ge i
        nlinarith
      exact (SpectralPerron.perronRoot_le_cwUpper hH_nn hy_pos).trans hcw_le
    have hH_le : perronRoot H ≤ perronRoot T / (1 - perronRoot T) := by
      by_contra hgt
      push Not at hgt
      have h1T : 0 < 1 - perronRoot T := sub_pos.mpr hρT_lt1
      have hnum_lt : perronRoot T < perronRoot H / (1 + perronRoot H) := by
        have h1H : 0 < 1 + perronRoot H := by linarith
        rw [lt_div_iff₀ h1H]
        rw [div_lt_iff₀ h1T] at hgt
        linarith
      -- Choose `r` strictly between `perronRoot T` and `min 1 (perronRoot H / (1 + perronRoot H))`
      have hHfrac_lt1 : perronRoot H / (1 + perronRoot H) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      let r : ℝ := (perronRoot T + perronRoot H / (1 + perronRoot H)) / 2
      have hr_gt : perronRoot T < r := by dsimp only [r]; linarith
      have hr_lt1 : r < 1 := by dsimp only [r]; linarith
      have hr_ltH : r < perronRoot H / (1 + perronRoot H) := by dsimp only [r]; linarith
      have h1 := hstep r hr_gt hr_lt1
      have h2 : r / (1 - r) < perronRoot H := by
        rw [div_lt_iff₀ (sub_pos.mpr hr_lt1)]
        rw [lt_div_iff₀ (by linarith)] at hr_ltH
        linarith
      linarith
    have h1T : 0 < 1 - perronRoot T := sub_pos.mpr hρT_lt1
    have h1H : 0 < 1 + perronRoot H := by linarith
    rw [div_le_iff₀ h1H]
    rw [le_div_iff₀ h1T] at hH_le
    linarith
  exact le_antisymm hle1 hle2

/-- **Varga's Splitting Comparison Theorem (Generalized to Weak Regular Splittings of the First
Kind!):** if `M = P₁ - Q₁ = P₂ - Q₂` are two weak regular splittings of the first kind of an
inverse-positive matrix `M`, and `Q₁ ≤ Q₂` entrywise (equivalently `P₁ ≤ P₂`), then
`perronRoot (P₁⁻¹ * Q₁) ≤ perronRoot (P₂⁻¹ * Q₂)`. -/
theorem varga_splitting_comparison [Fintype V] [DecidableEq V] [Nonempty V]
    {M P₁ Q₁ P₂ Q₂ : Matrix V V ℝ}
    (hs₁ : IsWeakRegularSplittingFirst M P₁ Q₁)
    (hs₂ : IsWeakRegularSplittingFirst M P₂ Q₂)
    (hM : IsInvNonneg M) (hQle : ∀ i j : V, Q₁ i j ≤ Q₂ i j) :
    perronRoot (P₁⁻¹ * Q₁) ≤ perronRoot (P₂⁻¹ * Q₂) := by
  obtain ⟨hH₁_nn, hρ₁⟩ := perronRoot_weak_regular_eq_ratio hs₁ hM
  obtain ⟨hH₂_nn, hρ₂⟩ := perronRoot_weak_regular_eq_ratio hs₂ hM
  have hH_le : ∀ i j : V, (M⁻¹ * Q₁) i j ≤ (M⁻¹ * Q₂) i j := fun i j =>
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hQle k j) (hM.2 i k)
  have hρH_le : perronRoot (M⁻¹ * Q₁) ≤ perronRoot (M⁻¹ * Q₂) :=
    SpectralPerron.perronRoot_mono hH₁_nn hH_le
  have hnn1 : 0 ≤ perronRoot (M⁻¹ * Q₁) := SpectralPerron.perronRoot_nonneg hH₁_nn
  have hnn2 : 0 ≤ perronRoot (M⁻¹ * Q₂) := SpectralPerron.perronRoot_nonneg hH₂_nn
  rw [hρ₁, hρ₂, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Woźnicki / Berman–Plemmons Splitting Comparison Theorem (Zero $Z$-Matrix Assumption!):**
if `M = P₁ - Q₁` is a weak regular splitting of the first kind, `M = P₂ - Q₂` is a weak regular
splitting of the second kind, `M` is inverse-positive, and `P₂⁻¹ ≤ P₁⁻¹` entrywise, then
`perronRoot (P₁⁻¹ * Q₁) ≤ perronRoot (Q₂ * P₂⁻¹)`. -/
theorem woznicki_splitting_comparison [Fintype V] [DecidableEq V] [Nonempty V]
    {M P₁ Q₁ P₂ Q₂ : Matrix V V ℝ}
    (hs₁ : IsWeakRegularSplittingFirst M P₁ Q₁)
    (hs₂ : IsWeakRegularSplittingSecond M P₂ Q₂)
    (hM : IsInvNonneg M) (hPinv : ∀ i j : V, P₂⁻¹ i j ≤ P₁⁻¹ i j) :
    perronRoot (P₁⁻¹ * Q₁) ≤ perronRoot (Q₂ * P₂⁻¹) := by
  let T₁ := P₁⁻¹ * Q₁
  let T₂ := P₂⁻¹ * Q₂
  let U₂ := Q₂ * P₂⁻¹
  have hdiff_M : (T₂ - T₁) * M⁻¹ = P₁⁻¹ - P₂⁻¹ := by
    have hT₁ : T₁ = 1 - P₁⁻¹ * M := by
      have h1 : P₁⁻¹ * M = 1 - T₁ := by
        rw [hs₁.1, Matrix.mul_sub, Matrix.nonsing_inv_mul P₁ hs₁.2.1.1]
      ext i j
      have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.sub_apply] at hij ⊢
      linarith
    have hT₂ : T₂ = 1 - P₂⁻¹ * M := by
      have h2 : P₂⁻¹ * M = 1 - T₂ := by
        rw [hs₂.1, Matrix.mul_sub, Matrix.nonsing_inv_mul P₂ hs₂.2.1.1]
      ext i j
      have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.sub_apply] at hij ⊢
      linarith
    have hsub : T₂ - T₁ = (P₁⁻¹ - P₂⁻¹) * M := by
      rw [hT₁, hT₂, Matrix.sub_mul]
      abel
    rw [hsub, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM.1, Matrix.mul_one]
  have hcomm : T₂ * M⁻¹ = M⁻¹ * U₂ := by
    have hMT₂ : M * T₂ = U₂ * M := by
      calc M * T₂ = (P₂ - Q₂) * (P₂⁻¹ * Q₂) := by rw [hs₂.1]
        _ = P₂ * (P₂⁻¹ * Q₂) - Q₂ * (P₂⁻¹ * Q₂) := Matrix.sub_mul _ _ _
        _ = (P₂ * P₂⁻¹) * Q₂ - (Q₂ * P₂⁻¹) * Q₂ := by simp only [Matrix.mul_assoc]
        _ = Q₂ - U₂ * Q₂ := by rw [Matrix.mul_nonsing_inv P₂ hs₂.2.1.1, Matrix.one_mul]
        _ = U₂ * P₂ - U₂ * Q₂ := by
            simp only [U₂, Matrix.mul_assoc, Matrix.nonsing_inv_mul P₂ hs₂.2.1.1, Matrix.mul_one]
        _ = U₂ * (P₂ - Q₂) := (Matrix.mul_sub _ _ _).symm
        _ = U₂ * M := by rw [← hs₂.1]
    calc T₂ * M⁻¹ = (M⁻¹ * M) * T₂ * M⁻¹ := by rw [Matrix.nonsing_inv_mul M hM.1, Matrix.one_mul]
      _ = M⁻¹ * (M * T₂) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (U₂ * M) * M⁻¹ := by rw [hMT₂]
      _ = M⁻¹ * U₂ * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * U₂ := by rw [Matrix.mul_nonsing_inv M hM.1, Matrix.mul_one]
  have hneU : {r : ℝ | ∃ y : V → ℝ, (∀ i, 0 < y i) ∧ r = cwUpper U₂ y}.Nonempty :=
    ⟨cwUpper U₂ (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
  refine le_csInf hneU ?_
  rintro r ⟨y, hy, rfl⟩
  let x : V → ℝ := M⁻¹ *ᵥ y
  have hx_pos : ∀ i : V, 0 < x i := fun i => by
    obtain ⟨j₀, hj₀⟩ := (SignedSupport.inv_nonneg_row_pos (Matrix.nonsing_inv_mul M hM.1) hM.2 i).1
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hM.2 i j) (le_of_lt (hy j)))
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hy j₀)⟩
  have hcw_le : cwUpper T₁ x ≤ cwUpper U₂ y := by
    rw [SpectralPerron.cwUpper_le_iff T₁ hx_pos]
    intro i
    have h1 : 0 ≤ ((P₁⁻¹ - P₂⁻¹) *ᵥ y) i :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (sub_nonneg.mpr (hPinv i j)) (le_of_lt (hy j))
    have h2 : (T₁ *ᵥ x) i ≤ (T₂ *ᵥ x) i := by
      have hsub : (((T₂ - T₁) * M⁻¹) *ᵥ y) i = (T₂ *ᵥ x) i - (T₁ *ᵥ x) i := by
        rw [Matrix.sub_mul, Matrix.sub_mulVec, Pi.sub_apply, ← Matrix.mulVec_mulVec y T₂ M⁻¹,
          ← Matrix.mulVec_mulVec y T₁ M⁻¹]
      rw [← hdiff_M, hsub] at h1
      linarith
    have h3 : (T₂ *ᵥ x) i = (M⁻¹ *ᵥ (U₂ *ᵥ y)) i := by
      dsimp only [x]
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    have h4 : (M⁻¹ *ᵥ (U₂ *ᵥ y)) i ≤ cwUpper U₂ y * x i := by
      have hle_vec : ∀ j, (U₂ *ᵥ y) j ≤ (cwUpper U₂ y • y) j := fun j =>
        SpectralPerron.mulVec_le_cwUpper_mul U₂ hy j
      have := hM.2.mulVec_mono hle_vec i
      simpa [x, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using this
    linarith
  exact (SpectralPerron.perronRoot_le_cwUpper hs₁.2.2 hx_pos).trans hcw_le

/-- **Regular Splitting Comparison via Inverse Ordering:** if `M = P₁ - Q₁ = P₂ - Q₂` are both
regular splittings of inverse-positive `M` and `P₂⁻¹ ≤ P₁⁻¹` entrywise (a strictly weaker
assumption than `P₁ ≤ P₂`), then `perronRoot (P₁⁻¹ * Q₁) ≤ perronRoot (P₂⁻¹ * Q₂)`. -/
theorem regular_splitting_comparison_of_inv_le [Fintype V] [DecidableEq V] [Nonempty V]
    {M P₁ Q₁ P₂ Q₂ : Matrix V V ℝ}
    (hs₁ : IsRegularSplitting M P₁ Q₁) (hs₂ : IsRegularSplitting M P₂ Q₂)
    (hM : IsInvNonneg M) (hPinv : ∀ i j : V, P₂⁻¹ i j ≤ P₁⁻¹ i j) :
    perronRoot (P₁⁻¹ * Q₁) ≤ perronRoot (P₂⁻¹ * Q₂) := by
  have h1 := woznicki_splitting_comparison hs₁.toWeakFirst hs₂.toWeakSecond hM hPinv
  rwa [← perronRoot_conj_eq_of_isUnit hs₂.2.1.1 hs₂.toWeakFirst.2.2 hs₂.toWeakSecond.2.2] at h1

end CollatzFiedlerPtakBermanPlemmons

/-! ## Section 3: Spectral Localization (Gershgorin / Brauer / Ostrowski) & Diagonal Dominance -/

section SpectralLocalization

variable {V : Type*}

/-- Deleted row absolute sum `R_i(A) = ∑_{j ≠ i} ‖A i j‖` over any normed additive group. -/
def rowRadius {K : Type*} [NormedAddCommGroup K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- Deleted column absolute sum `C_j(A) = ∑_{i ≠ j} ‖A i j‖` over any normed additive group. -/
def colRadius {K : Type*} [NormedAddCommGroup K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (j : V) : ℝ :=
  ∑ i ∈ Finset.univ.erase j, ‖A i j‖

lemma rowRadius_nonneg {K : Type*} [NormedAddCommGroup K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (i : V) : 0 ≤ rowRadius A i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma colRadius_nonneg {K : Type*} [NormedAddCommGroup K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (j : V) : 0 ≤ colRadius A j :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma rowRadius_transpose {K : Type*} [NormedAddCommGroup K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (i : V) : rowRadius Aᵀ i = colRadius A i := rfl

lemma colRadius_transpose {K : Type*} [NormedAddCommGroup K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) (j : V) : colRadius Aᵀ j = rowRadius A j := rfl

/-- Fundamental row norm bound for any eigenpair `A *ᵥ v = lam • v` over any `[NormedField K]`:
`‖lam - A i i‖ * ‖v i‖ ≤ ∑_{j ≠ i} ‖A i j‖ * ‖v j‖`. -/
private lemma eig_row_norm_le {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    {A : Matrix V V K} {lam : K} {v : V → K} (hv : A *ᵥ v = lam • v) (i : V) :
    ‖lam - A i i‖ * ‖v i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := by
  have hi := congrFun hv i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  rw [← Finset.add_sum_erase Finset.univ (fun j => A i j * v j) (Finset.mem_univ i)] at hi
  have hsub : (lam - A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    linear_combination -hi
  calc ‖lam - A i i‖ * ‖v i‖
      = ‖(lam - A i i) * v i‖ := (norm_mul _ _).symm
    _ = ‖∑ j ∈ Finset.univ.erase i, A i j * v j‖ := by rw [hsub]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j * v j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ :=
        Finset.sum_congr rfl fun j _ => norm_mul _ _

/-- **Gershgorin Circle Theorem (General Normed Field):** for every eigenpair `A *ᵥ v = lam • v`
with `v ≠ 0`, `‖lam - A i i‖ ≤ rowRadius A i` for some `i : V`. -/
theorem gershgorin_circle_theorem_field {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) {lam : K} {v : V → K} (hv_ne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    ∃ i : V, ‖lam - A i i‖ ≤ rowRadius A i := by
  have hneV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv_ne (funext isEmptyElim)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : V => ‖v k‖)
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hle
    have hvi0 : ‖v i‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
    apply hv_ne
    ext k
    have hk : ‖v k‖ ≤ ‖v i‖ := hi ▸ Finset.le_sup' (fun j => ‖v j‖) (Finset.mem_univ k)
    exact norm_le_zero_iff.mp (hvi0 ▸ hk)
  refine ⟨i, ?_⟩
  have h1 := eig_row_norm_le hv i
  have h2 : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ≤ rowRadius A i * ‖v i‖ := by
    rw [rowRadius, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact hi ▸ Finset.le_sup' (fun k => ‖v k‖) (Finset.mem_univ j)
  have h3 : ‖lam - A i i‖ * ‖v i‖ ≤ rowRadius A i * ‖v i‖ := h1.trans h2
  exact le_of_mul_le_mul_right h3 hvi_pos

/-- **Gershgorin Circle Theorem over `ℂ`:** every complex eigenvalue `lam` of `A : Matrix V V ℂ`
lies in the union of closed Gershgorin row disks `{z | ‖z - A i i‖ ≤ ∑_{j ≠ i} ‖A i j‖}`. -/
theorem gershgorin_circle_theorem [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) {lam : ℂ} {v : V → ℂ} (hv_ne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    ∃ i : V, ‖lam - A i i‖ ≤ rowRadius A i :=
  gershgorin_circle_theorem_field A hv_ne hv

/-- **Column Gershgorin Circle Theorem (General Normed Field):** every eigenvalue `lam` of `A`
also lies in the union of closed Gershgorin column disks `{z | ‖z - A j j‖ ≤ colRadius A j}`. -/
theorem gershgorin_circle_theorem_col {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) {lam : K} {v : V → K} (hv_ne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    ∃ j : V, ‖lam - A j j‖ ≤ colRadius A j := by
  have hdet0 : (A - lam • (1 : Matrix V V K)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
  have hdetT0 : (Aᵀ - lam • (1 : Matrix V V K)).det = 0 := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_transpose]
    exact hdet0
  obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  have hu_eig : Aᵀ *ᵥ u = lam • u := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hu_zero
    exact sub_eq_zero.mp hu_zero
  obtain ⟨j, hj⟩ := gershgorin_circle_theorem_field Aᵀ hu_ne hu_eig
  exact ⟨j, by simpa [rowRadius_transpose] using hj⟩

/-- **Brauer's Ovals of Cassini Theorem (General Normed Field):**
for any matrix `A` on `≥ 2` indices (`[Nontrivial V]`), every eigenvalue `lam` lies in the union
of the Brauer ovals `{z | ‖z - A i i‖ * ‖z - A j j‖ ≤ R_i(A) * R_j(A)}` over unordered distinct
pairs `i ≠ j`. -/
theorem brauer_ovals_of_cassini_field {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    [Nontrivial V] (A : Matrix V V K) {lam : K} {v : V → K}
    (hv_ne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    ∃ i j : V, i ≠ j ∧ ‖lam - A i i‖ * ‖lam - A j j‖ ≤ rowRadius A i * rowRadius A j := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : V => ‖v k‖)
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hle
    have hvi0 : ‖v i‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
    apply hv_ne
    ext k
    have hk : ‖v k‖ ≤ ‖v i‖ := hi ▸ Finset.le_sup' (fun m => ‖v m‖) (Finset.mem_univ k)
    exact norm_le_zero_iff.mp (hvi0 ▸ hk)
  have herase_ne : (Finset.univ.erase i).Nonempty := by
    obtain ⟨w, hwi⟩ := exists_ne i
    exact ⟨w, Finset.mem_erase.mpr ⟨hwi, Finset.mem_univ w⟩⟩
  obtain ⟨j, hj_mem, hj⟩ := Finset.exists_mem_eq_sup' herase_ne (fun k : V => ‖v k‖)
  have hij : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
  refine ⟨i, j, hij, ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (v j)) with hvj0 | hvj_pos
  · -- All off-`i` coordinates of `v` vanish, so `lam = A i i`
    have hv_zero_off : ∀ k ∈ Finset.univ.erase i, v k = 0 := fun k hk => by
      have hle : ‖v k‖ ≤ ‖v j‖ := hj ▸ Finset.le_sup' (fun m => ‖v m‖) hk
      exact norm_le_zero_iff.mp (hvj0 ▸ hle)
    have h1 := eig_row_norm_le hv i
    have hsum0 : ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v k‖ = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [hv_zero_off k hk]
    rw [hsum0] at h1
    have hlam_eq : ‖lam - A i i‖ = 0 := by
      have hle0 : ‖lam - A i i‖ ≤ 0 := nonpos_of_mul_nonpos_left h1 hvi_pos
      exact le_antisymm hle0 (norm_nonneg _)
    rw [hlam_eq, zero_mul]
    exact mul_nonneg (rowRadius_nonneg A i) (rowRadius_nonneg A j)
  · have hbound_i : ‖lam - A i i‖ * ‖v i‖ ≤ rowRadius A i * ‖v j‖ := by
      calc ‖lam - A i i‖ * ‖v i‖
          ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v k‖ := eig_row_norm_le hv i
        _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖v j‖ :=
            Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hj ▸ Finset.le_sup' (fun m => ‖v m‖) hk) (norm_nonneg _)
        _ = rowRadius A i * ‖v j‖ := (Finset.sum_mul _ _ _).symm
    have hbound_j : ‖lam - A j j‖ * ‖v j‖ ≤ rowRadius A j * ‖v i‖ := by
      calc ‖lam - A j j‖ * ‖v j‖
          ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v k‖ := eig_row_norm_le hv j
        _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖v i‖ :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left
                (hi ▸ Finset.le_sup' (fun m => ‖v m‖) (Finset.mem_univ k)) (norm_nonneg _)
        _ = rowRadius A j * ‖v i‖ := (Finset.sum_mul _ _ _).symm
    have hmul : (‖lam - A i i‖ * ‖v i‖) * (‖lam - A j j‖ * ‖v j‖) ≤
        (rowRadius A i * ‖v j‖) * (rowRadius A j * ‖v i‖) :=
      mul_le_mul hbound_i hbound_j (mul_nonneg (norm_nonneg _) (le_of_lt hvj_pos))
        (mul_nonneg (rowRadius_nonneg A i) (le_of_lt hvj_pos))
    have hpos : 0 < ‖v i‖ * ‖v j‖ := mul_pos hvi_pos hvj_pos
    have hrearr : (‖lam - A i i‖ * ‖lam - A j j‖) * (‖v i‖ * ‖v j‖) ≤
        (rowRadius A i * rowRadius A j) * (‖v i‖ * ‖v j‖) := by linarith
    exact le_of_mul_le_mul_right hrearr hpos

/-- **Brauer's Ovals of Cassini Theorem over `ℂ`.** -/
theorem brauer_ovals_of_cassini [Fintype V] [DecidableEq V] [Nontrivial V]
    (A : Matrix V V ℂ) {lam : ℂ} {v : V → ℂ} (hv_ne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    ∃ i j : V, i ≠ j ∧ ‖lam - A i i‖ * ‖lam - A j j‖ ≤ rowRadius A i * rowRadius A j :=
  brauer_ovals_of_cassini_field A hv_ne hv

/-- **Ostrowski's Row–Column Product Spectral Localization Theorem (General Normed Field):**
for EVERY `α ∈ [0, 1]` and EVERY eigenpair `A *ᵥ v = lam • v` (`v ≠ 0`), there exists `i : V`
such that `‖lam - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α)`. -/
theorem ostrowski_spectral_localization_field {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    (A : Matrix V V K) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {lam : K} {v : V → K} (hv_ne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    ∃ i : V, ‖lam - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · obtain ⟨j, hj⟩ := gershgorin_circle_theorem_col A hv_ne hv
    refine ⟨j, ?_⟩
    simpa [Real.rpow_zero, Real.rpow_one] using hj
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt1
  · obtain ⟨i, hi⟩ := gershgorin_circle_theorem_field A hv_ne hv
    refine ⟨i, ?_⟩
    simpa [Real.rpow_zero, Real.rpow_one] using hi
  -- Interior case `0 < α < 1`: apply Hölder's inequality with `p = 1/α`, `q = 1/(1 - α)`
  by_contra hall
  push Not at hall
  set p : ℝ := 1 / α
  set q : ℝ := 1 / (1 - α)
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hp_gt1 : 1 < p := one_lt_div hα_pos |>.mpr hα_lt1
  have hq_pos : 0 < q := one_div_pos.mpr h1mα_pos
  have hpq : Real.HolderConjugate p q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    dsimp only [p, q]
    field_simp [ne_of_gt hα_pos, ne_of_gt h1mα_pos]
    ring
  have hinv_p : 1 / p = α := by dsimp only [p]; field_simp [ne_of_gt hα_pos]
  have hinv_q : 1 / q = 1 - α := by dsimp only [q]; field_simp [ne_of_gt h1mα_pos]
  have hαq_nn : 0 ≤ α * q := mul_nonneg (le_of_lt hα_pos) (le_of_lt hq_pos)
  -- For each `i`, Hölder gives `‖lam - A i i‖ * ‖v i‖ ≤ R_i^α * (∑_{j ≠ i} ‖A i j‖ * ‖v j‖^q)^(1 - α)`
  have hrow_holder : ∀ i : V,
      ‖lam - A i i‖ ^ q * ‖v i‖ ^ q ≤
        (rowRadius A i) ^ (α * q) * ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := by
    intro i
    let f : V → ℝ := fun j => ‖A i j‖ ^ α
    let g : V → ℝ := fun j => ‖A i j‖ ^ (1 - α) * ‖v j‖
    have hfg : ∀ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ = f j * g j := fun j _ => by
      dsimp only [f, g]
      rw [← mul_assoc, ← Real.rpow_add' (norm_nonneg _) (by norm_num : α + (1 - α) ≠ 0)]
      have hsum1 : α + (1 - α) = 1 := by ring
      rw [hsum1, Real.rpow_one]
    have h1 : ‖lam - A i i‖ * ‖v i‖ ≤
        (∑ j ∈ Finset.univ.erase i, f j ^ p) ^ (1 / p) *
        (∑ j ∈ Finset.univ.erase i, g j ^ q) ^ (1 / q) := by
      calc ‖lam - A i i‖ * ‖v i‖
          ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ := eig_row_norm_le hv i
        _ = ∑ j ∈ Finset.univ.erase i, f j * g j := Finset.sum_congr rfl hfg
        _ ≤ _ := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ.erase i) hpq
            (fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
            (fun j _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
    have hf_sum : ∑ j ∈ Finset.univ.erase i, f j ^ p = rowRadius A i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f, p]
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (ne_of_gt hα_pos), Real.rpow_one]
    have hg_sum : ∑ j ∈ Finset.univ.erase i, g j ^ q =
        ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [g, q]
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (ne_of_gt h1mα_pos), Real.rpow_one]
    rw [hf_sum, hg_sum, hinv_p, hinv_q] at h1
    have hrhs_sum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hpow := Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1 (le_of_lt hq_pos)
    rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (rowRadius_nonneg A i) _)
        (Real.rpow_nonneg hrhs_sum_nn _),
      ← Real.rpow_mul (rowRadius_nonneg A i), ← Real.rpow_mul hrhs_sum_nn,
      show (1 - α) * q = 1 by dsimp only [q]; field_simp [ne_of_gt h1mα_pos],
      Real.rpow_one] at hpow
    exact hpow
  -- Derive `colRadius A i * ‖v i‖^q ≤ ∑_{j ≠ i} ‖A i j‖ * ‖v j‖^q`, strict whenever `v i ≠ 0`
  have hterm_le : ∀ i : V,
      colRadius A i * ‖v i‖ ^ q ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := by
    intro i
    by_cases hvi : v i = 0
    · rw [hvi, norm_zero, Real.zero_rpow (ne_of_gt hq_pos), mul_zero]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    · have hvi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi
      have hR_pos : 0 < rowRadius A i := by
        by_contra hRle
        have hR0 : rowRadius A i = 0 := le_antisymm (le_of_not_gt hRle) (rowRadius_nonneg A i)
        have hgt := hall i
        rw [hR0, Real.zero_rpow (ne_of_gt hα_pos), zero_mul] at hgt
        have h1 := hrow_holder i
        rw [hR0, Real.zero_rpow (ne_of_gt (mul_pos hα_pos hq_pos)), zero_mul] at h1
        have hpos_lhs : 0 < ‖lam - A i i‖ ^ q * ‖v i‖ ^ q :=
          mul_pos (Real.rpow_pos_of_pos hgt q) (Real.rpow_pos_of_pos hvi_pos q)
        linarith
      have hgt_q : (rowRadius A i) ^ (α * q) * colRadius A i < ‖lam - A i i‖ ^ q := by
        have h1 := Real.rpow_lt_rpow
          (mul_nonneg (Real.rpow_nonneg (rowRadius_nonneg A i) _)
            (Real.rpow_nonneg (colRadius_nonneg A i) _))
          (hall i) hq_pos
        rw [Real.mul_rpow (Real.rpow_nonneg (rowRadius_nonneg A i) _)
            (Real.rpow_nonneg (colRadius_nonneg A i) _),
          ← Real.rpow_mul (rowRadius_nonneg A i), ← Real.rpow_mul (colRadius_nonneg A i),
          show (1 - α) * q = 1 by dsimp only [q]; field_simp [ne_of_gt h1mα_pos],
          Real.rpow_one] at h1
        exact h1
      have hRpow_pos : 0 < (rowRadius A i) ^ (α * q) := Real.rpow_pos_of_pos hR_pos _
      have hlt_mul : (rowRadius A i) ^ (α * q) * (colRadius A i * ‖v i‖ ^ q) <
          (rowRadius A i) ^ (α * q) * ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q := by
        have h1 : (rowRadius A i) ^ (α * q) * colRadius A i * ‖v i‖ ^ q <
            ‖lam - A i i‖ ^ q * ‖v i‖ ^ q :=
          mul_lt_mul_of_pos_right hgt_q (Real.rpow_pos_of_pos hvi_pos q)
        have h2 := hrow_holder i
        linarith
      exact le_of_lt (lt_of_mul_lt_mul_left hlt_mul (le_of_lt hRpow_pos))
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i : V, v i ≠ 0 := by
    by_contra hall0
    push Not at hall0
    exact hv_ne (funext hall0)
  have hstrict_i₀ :
      colRadius A i₀ * ‖v i₀‖ ^ q < ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * ‖v j‖ ^ q := by
    have hvi_pos : 0 < ‖v i₀‖ := norm_pos_iff.mpr hi₀_ne
    have hR_pos : 0 < rowRadius A i₀ := by
      by_contra hRle
      have hR0 : rowRadius A i₀ = 0 := le_antisymm (le_of_not_gt hRle) (rowRadius_nonneg A i₀)
      have hgt := hall i₀
      rw [hR0, Real.zero_rpow (ne_of_gt hα_pos), zero_mul] at hgt
      have h1 := hrow_holder i₀
      rw [hR0, Real.zero_rpow (ne_of_gt (mul_pos hα_pos hq_pos)), zero_mul] at h1
      have hpos_lhs : 0 < ‖lam - A i₀ i₀‖ ^ q * ‖v i₀‖ ^ q :=
        mul_pos (Real.rpow_pos_of_pos hgt q) (Real.rpow_pos_of_pos hvi_pos q)
      linarith
    have hgt_q : (rowRadius A i₀) ^ (α * q) * colRadius A i₀ < ‖lam - A i₀ i₀‖ ^ q := by
      have h1 := Real.rpow_lt_rpow
        (mul_nonneg (Real.rpow_nonneg (rowRadius_nonneg A i₀) _)
          (Real.rpow_nonneg (colRadius_nonneg A i₀) _))
        (hall i₀) hq_pos
      rw [Real.mul_rpow (Real.rpow_nonneg (rowRadius_nonneg A i₀) _)
          (Real.rpow_nonneg (colRadius_nonneg A i₀) _),
        ← Real.rpow_mul (rowRadius_nonneg A i₀), ← Real.rpow_mul (colRadius_nonneg A i₀),
        show (1 - α) * q = 1 by dsimp only [q]; field_simp [ne_of_gt h1mα_pos],
        Real.rpow_one] at h1
      exact h1
    have hRpow_pos : 0 < (rowRadius A i₀) ^ (α * q) := Real.rpow_pos_of_pos hR_pos _
    have hlt_mul : (rowRadius A i₀) ^ (α * q) * (colRadius A i₀ * ‖v i₀‖ ^ q) <
        (rowRadius A i₀) ^ (α * q) * ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ * ‖v j‖ ^ q := by
      have h1 : (rowRadius A i₀) ^ (α * q) * colRadius A i₀ * ‖v i₀‖ ^ q <
          ‖lam - A i₀ i₀‖ ^ q * ‖v i₀‖ ^ q :=
        mul_lt_mul_of_pos_right hgt_q (Real.rpow_pos_of_pos hvi_pos q)
      have h2 := hrow_holder i₀
      linarith
    exact lt_of_mul_lt_mul_left hlt_mul (le_of_lt hRpow_pos)
  have hsum_lt : ∑ i : V, colRadius A i * ‖v i‖ ^ q <
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q :=
    Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, Finset.mem_univ i₀, hstrict_i₀⟩
  have hsum_eq : ∑ i : V, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q =
      ∑ j : V, colRadius A j * ‖v j‖ ^ q := by
    have hrew1 : ∑ i : V, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ‖v j‖ ^ q =
        ∑ i : V, ∑ j : V, if i ≠ j then ‖A i j‖ * ‖v j‖ ^ q else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j; simp [ne_comm]
    have hrew2 : ∑ j : V, colRadius A j * ‖v j‖ ^ q =
        ∑ j : V, ∑ i : V, if i ≠ j then ‖A i j‖ * ‖v j‖ ^ q else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [colRadius, Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp
    rw [hrew1, hrew2, Finset.sum_comm]
  linarith

/-- **Ostrowski's Row–Column Product Spectral Localization Theorem over `ℂ`.** -/
theorem ostrowski_spectral_localization [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {lam : ℂ} {v : V → ℂ} (hv_ne : v ≠ 0) (hv : A *ᵥ v = lam • v) :
    ∃ i : V, ‖lam - A i i‖ ≤ (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) :=
  ostrowski_spectral_localization_field A hα0 hα1 hv_ne hv

/-! ### Diagonal Dominance Invertibility & $M$-Matrix Criteria -/

/-- **Strict Row Diagonal Dominance Invertibility** over any normed field `K`. -/
theorem strictDiagDom_invertible {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    {A : Matrix V V K} (hdom : ∀ i : V, rowRadius A i < ‖A i i‖) :
    IsUnit A.det := by
  refine isUnit_iff_ne_zero.mpr fun hdet0 => ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨i, hi⟩ := gershgorin_circle_theorem_field A hv_ne (lam := 0) (by simpa using hv0)
  rw [zero_sub, norm_neg] at hi
  linarith [hdom i]

/-- **Strict Column Diagonal Dominance Invertibility** over any normed field `K`. -/
theorem strictColDiagDom_invertible {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    {A : Matrix V V K} (hdom : ∀ j : V, colRadius A j < ‖A j j‖) :
    IsUnit A.det := by
  rw [← Matrix.det_transpose]
  exact strictDiagDom_invertible (A := Aᵀ) fun i => by
    simpa [rowRadius_transpose] using hdom i

/-- **Brauer–Ostrowski Pair-Dominance Invertibility** over any normed field `K`:
if `[Nontrivial V]` and `R_i(A) * R_j(A) < ‖A i i‖ * ‖A j j‖` for all `i ≠ j`, then `A` is
invertible. -/
theorem brauer_pair_dom_invertible {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    [Nontrivial V] {A : Matrix V V K}
    (hdom : ∀ i j : V, i ≠ j → rowRadius A i * rowRadius A j < ‖A i i‖ * ‖A j j‖) :
    IsUnit A.det := by
  refine isUnit_iff_ne_zero.mpr fun hdet0 => ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨i, j, hij, hij_le⟩ := brauer_ovals_of_cassini_field A hv_ne (lam := 0) (by simpa using hv0)
  rw [zero_sub, norm_neg, zero_sub, norm_neg] at hij_le
  linarith [hdom i j hij]

/-- **Ostrowski Row–Column Product Dominance Invertibility** over any normed field `K`:
if `0 ≤ α ≤ 1` and `R_i(A)^α * C_i(A)^(1 - α) < ‖A i i‖` for every `i`, then `A` is
invertible. -/
theorem ostrowski_diagDom_invertible {K : Type*} [NormedField K] [Fintype V] [DecidableEq V]
    {A : Matrix V V K} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdom : ∀ i : V, (rowRadius A i) ^ α * (colRadius A i) ^ (1 - α) < ‖A i i‖) :
    IsUnit A.det := by
  refine isUnit_iff_ne_zero.mpr fun hdet0 => ?_
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨i, hi⟩ := ostrowski_spectral_localization_field A hα0 hα1 hv_ne (lam := 0) (by simpa using hv0)
  rw [zero_sub, norm_neg] at hi
  linarith [hdom i]

/-- **Strict Row Diagonal Dominance $M$-Matrix Criterion:** every strictly row diagonally
dominant $Z$-matrix (`∑_{j ≠ i} |M i j| < M i i`, which forces `0 < M i i`) is inverse-positive. -/
theorem strictDiagDom_zMatrix_inv_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hZ : IsZMatrix M) (hdom : ∀ i : V, rowRadius M i < M i i) :
    IsInvNonneg M := by
  refine (fiedler_ptak_m_matrix_equivalences hZ).1.mpr ⟨fun _ => 1, fun _ => zero_lt_one, fun i => ?_⟩
  have hsum : (M *ᵥ fun _ => 1) i = M i i - rowRadius M i := by
    simp only [Matrix.mulVec, dotProduct, mul_one, rowRadius]
    rw [← Finset.add_sum_erase Finset.univ (fun j => M i j) (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ = -∑ j ∈ Finset.univ.erase i, M i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (hZ i j (Finset.mem_erase.mp hj).1.symm)]
    linarith
  linarith [hdom i]

/-- **Strict Column Diagonal Dominance $M$-Matrix Criterion:** every strictly column diagonally
dominant $Z$-matrix (`∑_{i ≠ j} |M i j| < M j j`) is inverse-positive. -/
theorem strictColDiagDom_zMatrix_inv_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hZ : IsZMatrix M) (hdom : ∀ j : V, colRadius M j < M j j) :
    IsInvNonneg M := by
  rw [← isInvNonneg_transpose_iff]
  exact strictDiagDom_zMatrix_inv_nonneg hZ.transpose fun i => by
    simpa [rowRadius_transpose] using hdom i

/-- **General Diagonal-Homotopy $M$-Matrix Principle:** if `M` is a $Z$-matrix with positive
diagonal such that along the linear off-diagonal homotopy
`M(t) = diag(M) + t • (M - diag(M))` (`t ∈ [0, 1]`), every nonempty principal minor
`(principalSub (M t) S).det` is nonzero, then `IsInvNonneg M`. -/
theorem zMatrix_inv_nonneg_of_homotopy_det_ne_zero [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hZ : IsZMatrix M) (hdiag : ∀ i : V, 0 < M i i)
    (hdet_ne : ∀ (S : Finset V), S.Nonempty → ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      (principalSub (Matrix.diagonal (fun i => M i i) +
        t • (M - Matrix.diagonal (fun i => M i i))) S).det ≠ 0) :
    IsInvNonneg M := by
  refine (fiedler_ptak_m_matrix_equivalences hZ).2.2.2.mpr fun S hSne => ?_
  let f : ℝ → ℝ := fun t =>
    (principalSub (Matrix.diagonal (fun i => M i i) +
      t • (M - Matrix.diagonal (fun i => M i i))) S).det
  have hf_cont : Continuous f := by
    have hmat : Continuous (fun t : ℝ =>
        principalSub (Matrix.diagonal (fun i => M i i) +
          t • (M - Matrix.diagonal (fun i => M i i))) S) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [SignedSupport.principalSub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      exact continuous_const.add (continuous_id.mul continuous_const)
    exact Continuous.matrix_det hmat
  have hf0_pos : 0 < f 0 := by
    have hsub0 : principalSub (Matrix.diagonal (fun i => M i i) +
        (0 : ℝ) • (M - Matrix.diagonal (fun i => M i i))) S =
        Matrix.diagonal (fun i : {x : V // x ∈ S} => M i.1 i.1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [hij, hval]
    dsimp only [f]
    rw [hsub0, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => hdiag i.1
  have hf1_eq : f 1 = (principalSub M S).det := by
    dsimp only [f]
    congr 1
    ext i j
    simp
  have hf1_ne : f 1 ≠ 0 := hdet_ne S hSne 1 ⟨zero_le_one, le_rfl⟩
  rw [← hf1_eq]
  refine lt_of_le_of_ne ?_ hf1_ne.symm
  by_contra hlt
  push Not at hlt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨le_of_lt hlt, le_of_lt hf0_pos⟩
  obtain ⟨t, ht_mem, hft0⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn h0_mem
  exact hdet_ne S hSne t ht_mem hft0

/-- **Brauer Pair-Dominance $M$-Matrix Criterion:** every $Z$-matrix on `≥ 2` indices with
positive diagonal satisfying `R_i(M) * R_j(M) < M i i * M j j` for all `i ≠ j` is
inverse-positive. -/
theorem brauer_zMatrix_inv_nonneg [Fintype V] [DecidableEq V] [Nontrivial V]
    {M : Matrix V V ℝ} (hZ : IsZMatrix M) (hdiag : ∀ i : V, 0 < M i i)
    (hdom : ∀ i j : V, i ≠ j → rowRadius M i * rowRadius M j < M i i * M j j) :
    IsInvNonneg M := by
  refine zMatrix_inv_nonneg_of_homotopy_det_ne_zero hZ hdiag fun S hSne t ht => ?_
  let Mt : Matrix V V ℝ := Matrix.diagonal (fun i => M i i) +
    t • (M - Matrix.diagonal (fun i => M i i))
  let N := principalSub Mt S
  by_cases hcard : S.card = 1
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
    let p₀ : {x : V // x ∈ ({i₀} : Finset V)} := ⟨i₀, Finset.mem_singleton_self i₀⟩
    let : Unique {x : V // x ∈ ({i₀} : Finset V)} :=
      { default := p₀, uniq := fun x => Subtype.ext (Finset.mem_singleton.mp x.2) }
    rw [Matrix.det_unique]
    change Mt i₀ i₀ ≠ 0
    simp only [Mt, Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.sub_apply, sub_self, smul_eq_mul, mul_zero, add_zero]
    exact ne_of_gt (hdiag i₀)
  · have h2 : 2 ≤ S.card := by
      have hpos : 0 < S.card := hSne.card_pos
      omega
    have : Nontrivial {x : V // x ∈ S} := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_coe]; omega)
    have hN_row_le : ∀ a : {x : V // x ∈ S}, rowRadius N a ≤ rowRadius M a.1 := by
      intro a
      simp only [rowRadius, N, Mt]
      have hsub : ∑ b ∈ Finset.univ.erase a, ‖Mt a.1 b.1‖ ≤
          ∑ b ∈ Finset.univ.erase a, ‖M a.1 b.1‖ := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hne : a.1 ≠ b.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h).symm
        simp only [Mt, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add,
          Matrix.smul_apply, Matrix.sub_apply, sub_zero, smul_eq_mul, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2
      refine hsub.trans ?_
      let f : {x : V // x ∈ S} → V := Subtype.val
      have hmap : ∑ b ∈ Finset.univ.erase a, ‖M a.1 b.1‖ =
          ∑ v ∈ (Finset.univ.erase a).map ⟨f, Subtype.val_injective⟩, ‖M a.1 v‖ :=
        (Finset.sum_map (Finset.univ.erase a) ⟨f, Subtype.val_injective⟩ fun v => ‖M a.1 v‖).symm
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
      intro v hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h), Finset.mem_univ _⟩
    have hN_diag : ∀ a : {x : V // x ∈ S}, ‖N a a‖ = M a.1 a.1 := fun a => by
      simp only [N, Mt, SignedSupport.principalSub_apply, Matrix.add_apply,
        Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.sub_apply, sub_self, smul_eq_mul,
        mul_zero, add_zero, Real.norm_eq_abs, abs_of_pos (hdiag a.1)]
    have hu := brauer_pair_dom_invertible (A := N) fun a b hab => by
      rw [hN_diag a, hN_diag b]
      have h1 : rowRadius N a * rowRadius N b ≤ rowRadius M a.1 * rowRadius M b.1 :=
        mul_le_mul (hN_row_le a) (hN_row_le b) (rowRadius_nonneg N b) (rowRadius_nonneg M a.1)
      exact lt_of_le_of_lt h1 (hdom a.1 b.1 (fun h => hab (Subtype.ext h)))
    exact isUnit_iff_ne_zero.mp hu

/-- **Ostrowski Row–Column Dominance $M$-Matrix Criterion:** every $Z$-matrix with positive
diagonal satisfying `R_i(M)^α * C_i(M)^(1 - α) < M i i` for some `α ∈ [0, 1]` and all `i` is
inverse-positive. -/
theorem ostrowski_zMatrix_inv_nonneg [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hZ : IsZMatrix M) (hdiag : ∀ i : V, 0 < M i i)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdom : ∀ i : V, (rowRadius M i) ^ α * (colRadius M i) ^ (1 - α) < M i i) :
    IsInvNonneg M := by
  refine zMatrix_inv_nonneg_of_homotopy_det_ne_zero hZ hdiag fun S _ t ht => ?_
  let Mt : Matrix V V ℝ := Matrix.diagonal (fun i => M i i) +
    t • (M - Matrix.diagonal (fun i => M i i))
  let N := principalSub Mt S
  have hN_row_le : ∀ a : {x : V // x ∈ S}, rowRadius N a ≤ rowRadius M a.1 := fun a => by
    simp only [rowRadius, N, Mt]
    have hsub : ∑ b ∈ Finset.univ.erase a, ‖Mt a.1 b.1‖ ≤
        ∑ b ∈ Finset.univ.erase a, ‖M a.1 b.1‖ := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hne : a.1 ≠ b.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h).symm
      simp only [Mt, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add,
        Matrix.smul_apply, Matrix.sub_apply, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    refine hsub.trans ?_
    have hmap : ∑ b ∈ Finset.univ.erase a, ‖M a.1 b.1‖ =
        ∑ v ∈ (Finset.univ.erase a).map ⟨Subtype.val, Subtype.val_injective⟩, ‖M a.1 v‖ :=
      (Finset.sum_map (Finset.univ.erase a) ⟨Subtype.val, Subtype.val_injective⟩ fun v => ‖M a.1 v‖).symm
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h), Finset.mem_univ _⟩
  have hN_col_le : ∀ a : {x : V // x ∈ S}, colRadius N a ≤ colRadius M a.1 := fun a => by
    simp only [colRadius, N, Mt]
    have hsub : ∑ b ∈ Finset.univ.erase a, ‖Mt b.1 a.1‖ ≤
        ∑ b ∈ Finset.univ.erase a, ‖M b.1 a.1‖ := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hne : b.1 ≠ a.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
      simp only [Mt, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add,
        Matrix.smul_apply, Matrix.sub_apply, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    refine hsub.trans ?_
    have hmap : ∑ b ∈ Finset.univ.erase a, ‖M b.1 a.1‖ =
        ∑ v ∈ (Finset.univ.erase a).map ⟨Subtype.val, Subtype.val_injective⟩, ‖M v a.1‖ :=
      (Finset.sum_map (Finset.univ.erase a) ⟨Subtype.val, Subtype.val_injective⟩ fun v => ‖M v a.1‖).symm
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h), Finset.mem_univ _⟩
  have hN_diag : ∀ a : {x : V // x ∈ S}, ‖N a a‖ = M a.1 a.1 := fun a => by
    simp only [N, Mt, SignedSupport.principalSub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.sub_apply, sub_self, smul_eq_mul,
      mul_zero, add_zero, Real.norm_eq_abs, abs_of_pos (hdiag a.1)]
  have hu := ostrowski_diagDom_invertible (A := N) hα0 hα1 fun a => by
    rw [hN_diag a]
    have h1 : (rowRadius N a) ^ α ≤ (rowRadius M a.1) ^ α :=
      Real.rpow_le_rpow (rowRadius_nonneg N a) (hN_row_le a) hα0
    have h2 : (colRadius N a) ^ (1 - α) ≤ (colRadius M a.1) ^ (1 - α) :=
      Real.rpow_le_rpow (colRadius_nonneg N a) (hN_col_le a) (sub_nonneg.mpr hα1)
    have hprod : (rowRadius N a) ^ α * (colRadius N a) ^ (1 - α) ≤
        (rowRadius M a.1) ^ α * (colRadius M a.1) ^ (1 - α) :=
      mul_le_mul h1 h2 (Real.rpow_nonneg (colRadius_nonneg N a) _)
        (Real.rpow_nonneg (rowRadius_nonneg M a.1) _)
    exact lt_of_le_of_lt hprod (hdom a.1)
  exact isUnit_iff_ne_zero.mp hu

end SpectralLocalization

/-! ## Section 4: General Non-$Z$ Inverse-Positive Bilinear & Trace-Deficit Compression Laws -/

section TraceDeficitAndCompression

variable {V : Type*}

/-- **Exact Trace-Deficit Identity (Left Inverse):** for ANY matrices `B, M` with `B * M = 1`,
`∑ i, B i i * M i i + ∑ i, ∑ j ∈ univ.erase i, B i j * M j i = |V|`. -/
theorem inv_trace_deficit_identity [Fintype V] [DecidableEq V] {M B : Matrix V V ℝ}
    (hBM : B * M = 1) :
    (∑ i : V, B i i * M i i) + ∑ i : V, ∑ j ∈ Finset.univ.erase i, B i j * M j i =
      (Fintype.card V : ℝ) := by
  have htr := congrArg Matrix.trace hBM
  rw [Matrix.trace_one] at htr
  rw [← Finset.sum_add_distrib]
  have hrow : ∀ i : V,
      B i i * M i i + ∑ j ∈ Finset.univ.erase i, B i j * M j i = (B * M) i i := fun i => by
    simp only [Matrix.mul_apply]
    exact Finset.add_sum_erase Finset.univ (fun j => B i j * M j i) (Finset.mem_univ i)
  simp_rw [hrow]
  simpa [Matrix.trace, Matrix.diag] using htr

/-- **Exact Trace-Deficit Identity (Right Inverse):** for ANY matrices `M, B` with `M * B = 1`,
`∑ i, M i i * B i i + ∑ i, ∑ j ∈ univ.erase i, M i j * B j i = |V|`. -/
theorem inv_trace_deficit_identity_right [Fintype V] [DecidableEq V] {M B : Matrix V V ℝ}
    (hMB : M * B = 1) :
    (∑ i : V, M i i * B i i) + ∑ i : V, ∑ j ∈ Finset.univ.erase i, M i j * B j i =
      (Fintype.card V : ℝ) :=
  inv_trace_deficit_identity hMB

/-- **Exact Positive-Entry vs. Negative-Entry Sign Balance Law:**
for ANY matrices `B, M` with `B * M = 1`, the off-diagonal negative-entry bilinear energy equals
the off-diagonal positive-entry bilinear energy plus the diagonal bilinear energy minus `|V|`:
`∑ i, ∑ j ∈ (univ.erase i).filter (M j i < 0), B i j * |M j i| =
  (∑ i, ∑ j ∈ (univ.erase i).filter (0 < M j i), B i j * M j i) + (∑ i, B i i * M i i) - |V|`. -/
theorem inv_nonneg_sign_balance_law [Fintype V] [DecidableEq V] {M B : Matrix V V ℝ}
    (hBM : B * M = 1) :
    (∑ i : V, ∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * |M j i|) =
      (∑ i : V, ∑ j ∈ (Finset.univ.erase i).filter (fun j => 0 < M j i), B i j * M j i) +
      (∑ i : V, B i i * M i i) - (Fintype.card V : ℝ) := by
  have htr := inv_trace_deficit_identity hBM
  have hsplit_row : ∀ i : V,
      ∑ j ∈ Finset.univ.erase i, B i j * M j i =
        (∑ j ∈ (Finset.univ.erase i).filter (fun j => 0 < M j i), B i j * M j i) -
        (∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * |M j i|) := by
    intro i
    let E := Finset.univ.erase i
    have h1 := (Finset.sum_filter_add_sum_filter_not E (fun j => 0 < M j i)
      (fun j => B i j * M j i)).symm
    have h2 : ∑ j ∈ E.filter (fun j => ¬ 0 < M j i), B i j * M j i =
        -(∑ j ∈ E.filter (fun j => M j i < 0), B i j * |M j i|) := by
      have hsub : E.filter (fun j => M j i < 0) ⊆ E.filter (fun j => ¬ 0 < M j i) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, not_lt.mpr (le_of_lt hj.2)⟩
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro j hj
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hj
        have hle : M j i ≤ 0 := not_lt.mp hj.1.2
        have hge : 0 ≤ M j i := not_lt.mp fun hlt => hj.2 ⟨hj.1.1, hlt⟩
        have h0 : M j i = 0 := le_antisymm hle hge
        simp [h0]
      · intro j hj
        have hneg : M j i < 0 := (Finset.mem_filter.mp hj).2
        rw [abs_of_neg hneg]
        ring
    linarith
  have htot : ∑ i : V, ∑ j ∈ Finset.univ.erase i, B i j * M j i =
      (∑ i : V, ∑ j ∈ (Finset.univ.erase i).filter (fun j => 0 < M j i), B i j * M j i) -
      (∑ i : V, ∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * |M j i|) := by
    simp_rw [hsplit_row, Finset.sum_sub_distrib]
  linarith

/-- Equivalent `max 0` positive/negative part form of `inv_nonneg_sign_balance_law`. -/
theorem inv_nonneg_posPart_negPart_balance_law [Fintype V] [DecidableEq V] {M B : Matrix V V ℝ}
    (hBM : B * M = 1) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, B i j * max 0 (-M j i)) =
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, B i j * max 0 (M j i)) +
      (∑ i : V, B i i * M i i) - (Fintype.card V : ℝ) := by
  have htr := inv_trace_deficit_identity hBM
  have hsplit : ∀ i : V,
      ∑ j ∈ Finset.univ.erase i, B i j * M j i =
        (∑ j ∈ Finset.univ.erase i, B i j * max 0 (M j i)) -
        (∑ j ∈ Finset.univ.erase i, B i j * max 0 (-M j i)) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_total 0 (M j i) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]; ring
  have htot : ∑ i : V, ∑ j ∈ Finset.univ.erase i, B i j * M j i =
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, B i j * max 0 (M j i)) -
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, B i j * max 0 (-M j i)) := by
    simp_rw [hsplit, Finset.sum_sub_distrib]
  linarith

/-- **General Non-$Z$ Positive Off-Diagonal Trace-Energy Bound:**
if `B * M = 1`, `B ≥ 0`, and every off-diagonal entry of `M` is bounded below by `-c` (`0 ≤ c`,
`∀ i ≠ j, -c ≤ M i j`), then the positive off-diagonal bilinear energy is bounded above by:
`∑ i, ∑ j ∈ (univ.erase i).filter (0 < M j i), B i j * M j i ≤
  c * (∑ i, (B *ᵥ 1) i - B.trace) + |V| - ∑ i, B i i * M i i`. -/
theorem inv_nonneg_pos_offdiag_deficit_bound [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℝ} {c : ℝ} (hc : 0 ≤ c) (hBM : B * M = 1) (hB : IsNonneg B)
    (hlow : ∀ i j : V, i ≠ j → -c ≤ M i j) :
    (∑ i : V, ∑ j ∈ (Finset.univ.erase i).filter (fun j => 0 < M j i), B i j * M j i) ≤
      c * ((∑ i : V, (B *ᵥ fun _ => 1) i) - B.trace) + (Fintype.card V : ℝ) -
        ∑ i : V, B i i * M i i := by
  have hbal := inv_nonneg_sign_balance_law hBM
  have hneg_le :
      (∑ i : V, ∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * |M j i|) ≤
      c * ((∑ i : V, (B *ᵥ fun _ => 1) i) - B.trace) := by
    have hrow : ∀ i : V,
        (∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * |M j i|) ≤
        c * ((B *ᵥ fun _ => 1) i - B i i) := by
      intro i
      have h1 : (∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * |M j i|) ≤
          ∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * c := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hB i j)
        have hj' := Finset.mem_filter.mp hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj'.1).1
        rw [abs_of_neg hj'.2]
        linarith [hlow j i hne]
      have h2 : ∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * c ≤
          ∑ j ∈ Finset.univ.erase i, B i j * c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
          mul_nonneg (hB i j) hc
      have h3 : ∑ j ∈ Finset.univ.erase i, B i j * c = c * ((B *ᵥ fun _ => 1) i - B i i) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        simp only [Matrix.mulVec, dotProduct, mul_one]
        have := Finset.add_sum_erase Finset.univ (fun j => B i j) (Finset.mem_univ i)
        linarith
      linarith
    calc ∑ i : V, ∑ j ∈ (Finset.univ.erase i).filter (fun j => M j i < 0), B i j * |M j i|
        ≤ ∑ i : V, c * ((B *ᵥ fun _ => 1) i - B i i) := Finset.sum_le_sum fun i _ => hrow i
      _ = c * ((∑ i : V, (B *ᵥ fun _ => 1) i) - B.trace) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]; rfl
  linarith

/-! ### Diagonal Positivity & Row/Column Energy Bounds -/

/-- **Row-Sum Energy Upper Bound:** if `B * M = 1`, `B ≥ 0`, and `M *ᵥ 1 ≥ r • 1` with `0 < r`,
then `(B *ᵥ 1) i ≤ r⁻¹`, `∑ i, (B *ᵥ 1) i ≤ |V| / r`, and `B.trace ≤ |V| / r`. -/
theorem inv_nonneg_row_sum_upper_bound [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℝ} {r : ℝ} (hr : 0 < r) (hBM : B * M = 1) (hB : IsNonneg B)
    (hrow : ∀ i : V, r ≤ (M *ᵥ fun _ => 1) i) :
    (∀ i : V, (B *ᵥ fun _ => 1) i ≤ r⁻¹) ∧
    (∑ i : V, (B *ᵥ fun _ => 1) i ≤ (Fintype.card V : ℝ) / r) ∧
    B.trace ≤ (Fintype.card V : ℝ) / r := by
  have hpt : ∀ i : V, (B *ᵥ fun _ => 1) i ≤ r⁻¹ := fun i => by
    have h1 : r * (B *ᵥ fun _ => 1) i ≤ (B *ᵥ (M *ᵥ fun _ => 1)) i := by
      have hle : ∀ j : V, (r • fun _ : V => (1 : ℝ)) j ≤ (M *ᵥ fun _ => 1) j := fun j => by
        simpa using hrow j
      have hmono := hB.mulVec_mono hle i
      simpa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using hmono
    rw [Matrix.mulVec_mulVec, hBM, Matrix.one_mulVec] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hr))
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), one_mul, mul_one] at h2
    exact h2
  have hsum : ∑ i : V, (B *ᵥ fun _ => 1) i ≤ (Fintype.card V : ℝ) / r := by
    calc ∑ i : V, (B *ᵥ fun _ => 1) i
        ≤ ∑ _i : V, r⁻¹ := Finset.sum_le_sum fun i _ => hpt i
      _ = (Fintype.card V : ℝ) / r := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have htr : B.trace ≤ ∑ i : V, (B *ᵥ fun _ => 1) i := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.diag, Matrix.mulVec, dotProduct, mul_one]
    exact Finset.single_le_sum (fun j _ => hB i j) (Finset.mem_univ i)
  exact ⟨hpt, hsum, htr.trans hsum⟩

/-- **Row-Sum Energy Lower Bound:** if `B * M = 1`, `B ≥ 0`, and `(M *ᵥ 1) i ≤ R` (`0 < R`),
then `R⁻¹ ≤ (B *ᵥ 1) i` and `|V| / R ≤ ∑ i, (B *ᵥ 1) i`. -/
theorem inv_nonneg_row_sum_lower_bound [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℝ} {R : ℝ} (hR : 0 < R) (hBM : B * M = 1) (hB : IsNonneg B)
    (hrow : ∀ i : V, (M *ᵥ fun _ => 1) i ≤ R) :
    (∀ i : V, R⁻¹ ≤ (B *ᵥ fun _ => 1) i) ∧
    (Fintype.card V : ℝ) / R ≤ ∑ i : V, (B *ᵥ fun _ => 1) i := by
  have hpt : ∀ i : V, R⁻¹ ≤ (B *ᵥ fun _ => 1) i := fun i => by
    have h1 : (B *ᵥ (M *ᵥ fun _ => 1)) i ≤ R * (B *ᵥ fun _ => 1) i := by
      have hle : ∀ j : V, (M *ᵥ fun _ => 1) j ≤ (R • fun _ : V => (1 : ℝ)) j := fun j => by
        simpa using hrow j
      have hmono := hB.mulVec_mono hle i
      simpa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using hmono
    rw [Matrix.mulVec_mulVec, hBM, Matrix.one_mulVec] at h1
    exact (inv_le_iff_one_le_mul₀' hR).mpr h1
  have hsum : (Fintype.card V : ℝ) / R ≤ ∑ i : V, (B *ᵥ fun _ => 1) i := by
    calc (Fintype.card V : ℝ) / R
        = ∑ _i : V, R⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ i : V, (B *ᵥ fun _ => 1) i := Finset.sum_le_sum fun i _ => hpt i
  exact ⟨hpt, hsum⟩

/-- **Column-Sum Energy Upper Bound:** dual to `inv_nonneg_row_sum_upper_bound` via transpose. -/
theorem inv_nonneg_col_sum_upper_bound [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℝ} {c : ℝ} (hc : 0 < c) (hMB : M * B = 1) (hB : IsNonneg B)
    (hcol : ∀ j : V, c ≤ (Mᵀ *ᵥ fun _ => 1) j) :
    (∀ j : V, (Bᵀ *ᵥ fun _ => 1) j ≤ c⁻¹) ∧
    (∑ i : V, (B *ᵥ fun _ => 1) i ≤ (Fintype.card V : ℝ) / c) ∧
    B.trace ≤ (Fintype.card V : ℝ) / c := by
  have hBtMt : Bᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMB, Matrix.transpose_one]
  obtain ⟨hpt, hsumT, htrT⟩ := inv_nonneg_row_sum_upper_bound hc hBtMt
    ((SpectralPerron.isNonneg_transpose_iff B).mpr hB) hcol
  have hswap : ∑ i : V, (B *ᵥ fun _ => 1) i = ∑ j : V, (Bᵀ *ᵥ fun _ => 1) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    exact Finset.sum_comm
  exact ⟨hpt, hswap ▸ hsumT, by simpa [Matrix.trace_transpose] using htrT⟩

/-- **Column-Sum Energy Lower Bound:** dual to `inv_nonneg_row_sum_lower_bound` via transpose. -/
theorem inv_nonneg_col_sum_lower_bound [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℝ} {C : ℝ} (hC : 0 < C) (hMB : M * B = 1) (hB : IsNonneg B)
    (hcol : ∀ j : V, (Mᵀ *ᵥ fun _ => 1) j ≤ C) :
    (∀ j : V, C⁻¹ ≤ (Bᵀ *ᵥ fun _ => 1) j) ∧
    (Fintype.card V : ℝ) / C ≤ ∑ i : V, (B *ᵥ fun _ => 1) i := by
  have hBtMt : Bᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMB, Matrix.transpose_one]
  obtain ⟨hpt, hsumT⟩ := inv_nonneg_row_sum_lower_bound hC hBtMt
    ((SpectralPerron.isNonneg_transpose_iff B).mpr hB) hcol
  have hswap : ∑ i : V, (B *ᵥ fun _ => 1) i = ∑ j : V, (Bᵀ *ᵥ fun _ => 1) j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    exact Finset.sum_comm
  exact ⟨hpt, hswap ▸ hsumT⟩

/-- **General Non-$Z$ Coordinatewise Diagonal Bounds:**
for ANY matrices `M, B` with `B * M = 1` and `B ≥ 0`:
1. If off-diagonal entries of column `i` satisfy `M j i ≤ U`, then
   `1 - U * (B *ᵥ 1) i ≤ B i i * (M i i - U)`;
2. If off-diagonal entries of column `i` satisfy `-L ≤ M j i`, then
   `B i i * (M i i + L) ≤ 1 + L * (B *ᵥ 1) i`;
3. In particular, if `∀ j ≠ i, M j i ≤ 0`, then `1 ≤ B i i * M i i`, `0 < M i i`, `0 < B i i`,
   and `(M i i)⁻¹ ≤ B i i`. -/
theorem inv_nonneg_diag_bounds [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℝ} (hBM : B * M = 1) (hB : IsNonneg B) (i : V) :
    (∀ U : ℝ, (∀ j : V, j ≠ i → M j i ≤ U) →
      1 - U * (B *ᵥ fun _ => 1) i ≤ B i i * (M i i - U)) ∧
    (∀ L : ℝ, (∀ j : V, j ≠ i → -L ≤ M j i) →
      B i i * (M i i + L) ≤ 1 + L * (B *ᵥ fun _ => 1) i) ∧
    ((∀ j : V, j ≠ i → M j i ≤ 0) →
      0 < M i i ∧ 0 < B i i ∧ (M i i)⁻¹ ≤ B i i) := by
  have hdiag : B i i * M i i + ∑ j ∈ Finset.univ.erase i, B i j * M j i = 1 := by
    have h1 := congrFun (congrFun hBM i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rwa [← Finset.add_sum_erase Finset.univ (fun j => B i j * M j i) (Finset.mem_univ i)] at h1
  have hrow_split : ∑ j ∈ Finset.univ.erase i, B i j = (B *ᵥ fun _ => 1) i - B i i := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    have := Finset.add_sum_erase Finset.univ (fun j => B i j) (Finset.mem_univ i)
    linarith
  refine ⟨fun U hU => ?_, fun L hL => ?_, fun hnp => ?_⟩
  · have hsum_le : ∑ j ∈ Finset.univ.erase i, B i j * M j i ≤ U * ((B *ᵥ fun _ => 1) i - B i i) := by
      calc ∑ j ∈ Finset.univ.erase i, B i j * M j i
          ≤ ∑ j ∈ Finset.univ.erase i, B i j * U :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (hU j (Finset.mem_erase.mp hj).1) (hB i j)
        _ = U * ((B *ᵥ fun _ => 1) i - B i i) := by rw [← Finset.sum_mul, hrow_split, mul_comm]
    linarith
  · have hsum_ge : (-L) * ((B *ᵥ fun _ => 1) i - B i i) ≤ ∑ j ∈ Finset.univ.erase i, B i j * M j i := by
      calc (-L) * ((B *ᵥ fun _ => 1) i - B i i)
          = ∑ j ∈ Finset.univ.erase i, B i j * (-L) := by rw [← Finset.sum_mul, hrow_split, mul_comm]
        _ ≤ ∑ j ∈ Finset.univ.erase i, B i j * M j i :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (hL j (Finset.mem_erase.mp hj).1) (hB i j)
    linarith
  · have hsum_np : ∑ j ∈ Finset.univ.erase i, B i j * M j i ≤ 0 :=
      Finset.sum_nonpos fun j hj =>
        mul_nonpos_of_nonneg_of_nonpos (hB i j) (hnp j (Finset.mem_erase.mp hj).1)
    have hprod : 1 ≤ B i i * M i i := by linarith
    have hBpos : 0 < B i i := by
      refine lt_of_le_of_ne (hB i i) (Ne.symm fun h0 => ?_)
      rw [h0, zero_mul] at hprod; linarith
    have hMpos : 0 < M i i := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hprod) (le_of_lt hBpos)
    exact ⟨hMpos, hBpos, (inv_le_iff_one_le_mul₀ hMpos).mpr hprod⟩

/-- **Primal–Dual Bilinear Energy Identity & Sandwich:**
for ANY matrices `M, B` with `M * B = 1`, `B * M = 1`, and `B ≥ 0`:
- `(Bᵀ *ᵥ 1) ⬝ᵥ (M *ᵥ (B *ᵥ 1)) = ∑ i, ∑ j, B i j`;
- For ANY vectors `a, b : V → ℝ`, `(Bᵀ *ᵥ b) ⬝ᵥ (M *ᵥ (B *ᵥ a)) = b ⬝ᵥ (B *ᵥ a)`;
- If `0 < r ≤ (M *ᵥ 1) i ≤ R` for all `i`, then `|V| / R ≤ (Bᵀ *ᵥ 1) ⬝ᵥ (M *ᵥ (B *ᵥ 1)) ≤ |V| / r`. -/
theorem inv_nonneg_primal_dual_bilinear_energy [Fintype V] [DecidableEq V]
    {M B : Matrix V V ℝ} (hMB : M * B = 1) (hBM : B * M = 1) (hB : IsNonneg B) :
    ((Bᵀ *ᵥ fun _ => 1) ⬝ᵥ (M *ᵥ (B *ᵥ fun _ => 1)) = ∑ i : V, ∑ j : V, B i j) ∧
    (∀ a b : V → ℝ, (Bᵀ *ᵥ b) ⬝ᵥ (M *ᵥ (B *ᵥ a)) = b ⬝ᵥ (B *ᵥ a)) ∧
    (∀ r R : ℝ, 0 < r → 0 < R →
      (∀ i : V, r ≤ (M *ᵥ fun _ => 1) i) → (∀ i : V, (M *ᵥ fun _ => 1) i ≤ R) →
      (Fintype.card V : ℝ) / R ≤ (Bᵀ *ᵥ fun _ => 1) ⬝ᵥ (M *ᵥ (B *ᵥ fun _ => 1)) ∧
      (Bᵀ *ᵥ fun _ => 1) ⬝ᵥ (M *ᵥ (B *ᵥ fun _ => 1)) ≤ (Fintype.card V : ℝ) / r) := by
  have h1 : (Bᵀ *ᵥ fun _ => 1) ⬝ᵥ (M *ᵥ (B *ᵥ fun _ => 1)) = ∑ i : V, ∑ j : V, B i j := by
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_one]
    exact Finset.sum_comm
  have h2 : ∀ a b : V → ℝ, (Bᵀ *ᵥ b) ⬝ᵥ (M *ᵥ (B *ᵥ a)) = b ⬝ᵥ (B *ᵥ a) := fun a b => by
    rw [Matrix.mulVec_mulVec, hMB, Matrix.one_mulVec, SpectralGap.dotProduct_mulVec_transpose]
  refine ⟨h1, h2, fun r R hr hR hlo hhi => ?_⟩
  rw [h1]
  have hsum_eq : ∑ i : V, ∑ j : V, B i j = ∑ i : V, (B *ᵥ fun _ => 1) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsum_eq]
  exact ⟨(inv_nonneg_row_sum_lower_bound hR hBM hB hhi).2,
    (inv_nonneg_row_sum_upper_bound hr hBM hB hlo).2.1⟩

/-! ### Schur-Compressed Non-$Z$ Witness Theorems -/

/-- **Schur-Compressed Non-$Z$ Witness Theorem (Master Compression Engine):**
eliminating ANY invertible principal block `F : Finset V` from ANY inverse-positive (not
necessarily $Z$!) matrix `M : Matrix V V ℝ` yields a compressed matrix `C = schurCompElim M F`
on `Fᶜ` obeying simultaneously:
1. `IsInvNonneg C` and `C⁻¹ = principalSub M⁻¹ Fᶜ`;
2. `HasStrictPosWitness C` with strictly positive primal/dual solutions `u_C = C⁻¹ *ᵥ 1 > 0`,
   `v_C = (C⁻¹)ᵀ *ᵥ 1 > 0`, `∑ u_C = ∑ v_C`, `C *ᵥ u_C = 1`, `Cᵀ *ᵥ v_C = 1`;
3. Exact compressed trace-deficit identity and positive-vs.-negative sign-balance law on `C`;
4. Preservation of strict off-diagonal positivity and strict diagonal positivity of the inverse;
5. Monotone energy and trace compression `∑ i, (C⁻¹ *ᵥ 1) i ≤ ∑ i, (M⁻¹ *ᵥ 1) i` and
   `C⁻¹.trace ≤ M⁻¹.trace`;
6. Strict dimension reduction `Fintype.card {i : V // i ∈ Fᶜ} < Fintype.card V` whenever
   `F.Nonempty`. -/
theorem schur_compressed_nonZ_witness [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : IsInvNonneg M) (F : Finset V)
    (hF : IsUnit (principalSub M F).det) :
    let C := schurCompElim M F
    let BC := C⁻¹
    let uC : {i : V // i ∈ Fᶜ} → ℝ := BC *ᵥ fun _ => 1
    let vC : {i : V // i ∈ Fᶜ} → ℝ := BCᵀ *ᵥ fun _ => 1
    IsInvNonneg C ∧
    BC = principalSub M⁻¹ Fᶜ ∧
    HasStrictPosWitness C ∧
    ((∀ i, 0 < uC i) ∧ (∀ i, 0 < vC i) ∧ (∑ i, uC i = ∑ i, vC i) ∧
      (C *ᵥ uC = fun _ => 1) ∧ (Cᵀ *ᵥ vC = fun _ => 1)) ∧
    ((∑ i, BC i i * C i i) + ∑ i, ∑ j ∈ Finset.univ.erase i, BC i j * C j i = (Fᶜ.card : ℝ)) ∧
    ((∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => C j i < 0), BC i j * |C j i|) =
      (∑ i, ∑ j ∈ (Finset.univ.erase i).filter (fun j => 0 < C j i), BC i j * C j i) +
      (∑ i, BC i i * C i i) - (Fᶜ.card : ℝ)) ∧
    ((∀ i j : V, i ≠ j → 0 < M⁻¹ i j) → ∀ i j, i ≠ j → 0 < BC i j) ∧
    ((∀ i : V, 0 < M⁻¹ i i) → ∀ i, 0 < BC i i) ∧
    (∑ i, uC i ≤ ∑ i : V, (M⁻¹ *ᵥ fun _ => 1) i) ∧
    (BC.trace ≤ M⁻¹.trace) ∧
    (F.Nonempty → Fintype.card {i : V // i ∈ Fᶜ} < Fintype.card V) := by
  intro C BC uC vC
  have hC_inv : IsInvNonneg C := schurCompElim_inv_nonneg hM F hF
  have hBC_eq : BC = principalSub M⁻¹ Fᶜ :=
    (inv_principal_compl_eq_schurCompElim_inv M F hM.1 hF).2.symm
  have hCB : C * BC = 1 := Matrix.mul_nonsing_inv C hC_inv.1
  have hBC : BC * C = 1 := Matrix.nonsing_inv_mul C hC_inv.1
  have hcard_eq : (Fintype.card {i : V // i ∈ Fᶜ} : ℝ) = (Fᶜ.card : ℝ) := by
    exact_mod_cast Fintype.card_coe Fᶜ
  refine ⟨hC_inv, hBC_eq,
    SignedSupport.hasStrictPosWitness_of_inv_nonneg hC_inv.1 hC_inv.2,
    SignedSupport.inv_nonneg_primal_dual_eq hCB hBC hC_inv.2,
    hcard_eq ▸ inv_trace_deficit_identity hBC,
    hcard_eq ▸ inv_nonneg_sign_balance_law hBC,
    fun hoff => schurCompElim_inv_strict_offdiag_pos hM.1 F hF hoff,
    fun hdiag => schurCompElim_inv_strict_diag_pos hM.1 F hF hdiag,
    ?_, ?_, ?_⟩
  · -- Energy compression: `∑_{i ∈ Fᶜ} ∑_{j ∈ Fᶜ} M⁻¹ i j ≤ ∑_{i ∈ V} ∑_{j ∈ V} M⁻¹ i j`
    have h1 : ∑ i : {x : V // x ∈ Fᶜ}, uC i = ∑ i ∈ Fᶜ, ∑ j ∈ Fᶜ, M⁻¹ i j := by
      simp only [uC, Matrix.mulVec, dotProduct, mul_one, hBC_eq, SignedSupport.principalSub_apply]
      have hinner : ∀ i : {x : V // x ∈ Fᶜ},
          ∑ j : {x : V // x ∈ Fᶜ}, M⁻¹ i.1 j.1 = ∑ j ∈ Fᶜ, M⁻¹ i.1 j := fun i => by
        rw [Finset.univ_eq_attach, Finset.sum_attach Fᶜ (fun j => M⁻¹ i.1 j)]
      simp_rw [hinner]
      rw [Finset.univ_eq_attach, Finset.sum_attach Fᶜ (fun i => ∑ j ∈ Fᶜ, M⁻¹ i j)]
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, mul_one]
    calc ∑ i ∈ Fᶜ, ∑ j ∈ Fᶜ, M⁻¹ i j
        ≤ ∑ i ∈ Fᶜ, ∑ j : V, M⁻¹ i j :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fᶜ) fun j _ _ => hM.2 i j
      _ ≤ ∑ i : V, ∑ j : V, M⁻¹ i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fᶜ)
            fun i _ _ => Finset.sum_nonneg fun j _ => hM.2 i j
  · -- Trace compression: `∑_{i ∈ Fᶜ} M⁻¹ i i ≤ ∑_{i ∈ V} M⁻¹ i i`
    have htr_eq : BC.trace = ∑ i ∈ Fᶜ, M⁻¹ i i := by
      simp only [Matrix.trace, Matrix.diag, hBC_eq, SignedSupport.principalSub_apply]
      rw [Finset.univ_eq_attach, Finset.sum_attach Fᶜ (fun i => M⁻¹ i i)]
    rw [htr_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Fᶜ) fun i _ _ => hM.2 i i
  · -- Strict cardinality reduction when `F.Nonempty`
    intro hFne
    rw [Fintype.card_coe, Finset.card_compl]
    have hpos : 0 < F.card := hFne.card_pos
    have hle : F.card ≤ Fintype.card V := Finset.card_le_univ F
    omega

/-- **Schur-Compressed Minimal-Support Witness Theorem:**
direct bridge from `DATG.Core.SignedSupport.IsMinimalPosSupport`: eliminating any invertible
principal block `F` from a minimal-positive-support matrix `M` produces an inverse-positive
Schur complement `schurCompElim M F` satisfying all compressed witness, primal–dual, and
trace-deficit laws. -/
theorem schur_compressed_minimal_support_witness [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hmin : IsMinimalPosSupport M) (F : Finset V)
    (hF : IsUnit (principalSub M F).det) :
    let C := schurCompElim M F
    IsInvNonneg C ∧
    C⁻¹ = principalSub M⁻¹ Fᶜ ∧
    HasStrictPosWitness C ∧
    ((∑ i, C⁻¹ i i * C i i) + ∑ i, ∑ j ∈ Finset.univ.erase i, C⁻¹ i j * C j i = (Fᶜ.card : ℝ)) ∧
    (F.Nonempty → Fintype.card {i : V // i ∈ Fᶜ} < Fintype.card V) := by
  have hM : IsInvNonneg M := SignedSupport.minimal_pos_support_inv_nonneg hmin
  have h := schur_compressed_nonZ_witness hM F hF
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- **Modular Rank-One Shift Schur Compression Corollary:**
coupling `DATG.Core.SignedSupport.strict_offdiag_pos_of_mod_q` with Banachiewicz Schur closure:
for ANY integer matrix `A : Matrix V V ℤ` and integer `q ≥ 2`, if the real cast
`M = (1 + q • A - allOnes).map (Int.cast : ℤ → ℝ)` is inverse-positive and `principalSub M F`
is invertible, then the Schur complement `C = schurCompElim M F` is inverse-positive AND every
off-diagonal entry of `C⁻¹` is strictly positive (`∀ i ≠ j, 0 < C⁻¹ i j`). -/
theorem schur_compressed_rankOne_shift_strict_offdiag_pos [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {q : ℤ} (hq : 2 ≤ q)
    (hM : IsInvNonneg (((1 : Matrix V V ℤ) + q • A - allOnes).map (Int.cast : ℤ → ℝ)))
    (F : Finset V)
    (hF : IsUnit (principalSub (((1 : Matrix V V ℤ) + q • A - allOnes).map (Int.cast : ℤ → ℝ)) F).det) :
    let M : Matrix V V ℝ := ((1 : Matrix V V ℤ) + q • A - allOnes).map (Int.cast : ℤ → ℝ)
    let C := schurCompElim M F
    IsInvNonneg C ∧ ∀ i j : {x : V // x ∈ Fᶜ}, i ≠ j → 0 < C⁻¹ i j := by
  let M : Matrix V V ℝ := ((1 : Matrix V V ℤ) + q • A - allOnes).map (Int.cast : ℤ → ℝ)
  have hoff : ∀ i j : V, i ≠ j → 0 < M⁻¹ i j := fun i j hij =>
    SignedSupport.strict_offdiag_pos_of_mod_q A hq hM.1 hM.2 hij
  exact ⟨schurCompElim_inv_nonneg hM F hF,
    schurCompElim_inv_strict_offdiag_pos hM.1 F hF hoff⟩

end TraceDeficitAndCompression

/-! ## Section 5: Bordered Schur Elimination at Singular Pivots & Exact Rank-One Regular Splitting Threshold -/

section BorderedSchurAndRankOneSplitting

variable {V : Type*}

private lemma mat_mul_eq_one_comm_local {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hu]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hu]

/-- **Exact Bordered Schur Elimination at Singular Pivots (Pure Matrix Theorem):**
For ANY finite real matrix `M : Matrix V V ℝ`, vectors `u₀ v₀ : V → ℝ`, rank-one perturbation
`N = M - u₀ ⊗ v₀`, and index subset `F : Finset V` with invertible principal block `M_{F,F}`:
1. `det(N_{F,F}) = det(M_{F,F}) * d_F`, where `d_F = 1 - v₀_F ⬝ᵥ (M_{F,F}⁻¹ *ᵥ u₀_F)`;
2. Whenever `N` is invertible with `B = N⁻¹`, `u = B *ᵥ u₀`, `v = Bᵀ *ᵥ v₀`, `T = v₀ ⬝ᵥ u`,
   the bordered operator `[[D_blk, -a], [-bᵀ, d_F]]` on `Fᶜ ⊕ Unit` has exact two-sided inverse
   `[[B_{K,K}, u_K], [v_Kᵀ, 1 + T]]` unconditionally (even when `d_F = 0`!), yielding:
   - `B_{K,K} *ᵥ a = d_F • u_K`, `B_{K,K}ᵀ *ᵥ b = d_F • v_K`,
     `v_K ⬝ᵥ a = d_F * (1 + T) - 1`, `b ⬝ᵥ u_K = d_F * (1 + T) - 1`;
   - When `d_F ≠ 0`: `N_{F,F}` is invertible, `schurCompElim N F = D_blk - d_F⁻¹ • (a ⊗ b)`,
     and `B_{K,K} = (schurCompElim N F)⁻¹`;
   - When `d_F = 0`: `a` and `b` span the exact 1-dimensional right and left nullspaces of `B_{K,K}`
     with `v_K ⬝ᵥ a = -1` and `b ⬝ᵥ u_K = -1`. -/
theorem bordered_schur_inv [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (u₀ v₀ : V → ℝ) (F : Finset V)
    (hMFF_unit : IsUnit (principalSub M F).det) :
    let N := M - Matrix.vecMulVec u₀ v₀
    let K := Fᶜ
    let M_FF := principalSub M F
    let C := M_FF⁻¹
    let L := blockSub M K F
    let R := blockSub M F K
    let D_blk := schurCompElim M F
    let u₀_F : {x : V // x ∈ F} → ℝ := fun i => u₀ i.1
    let u₀_K : {x : V // x ∈ K} → ℝ := fun i => u₀ i.1
    let v₀_F : {x : V // x ∈ F} → ℝ := fun i => v₀ i.1
    let v₀_K : {x : V // x ∈ K} → ℝ := fun i => v₀ i.1
    let a : {x : V // x ∈ K} → ℝ := u₀_K - L *ᵥ (C *ᵥ u₀_F)
    let b : {x : V // x ∈ K} → ℝ := v₀_K - Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)
    let d_F : ℝ := 1 - dotProduct v₀_F (C *ᵥ u₀_F)
    (principalSub N F).det = M_FF.det * d_F ∧
    (IsUnit N.det →
      let B := N⁻¹
      let u := B *ᵥ u₀
      let v := Bᵀ *ᵥ v₀
      let T := dotProduct v₀ u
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
  intro N K M_FF C L R D_blk u₀_F u₀_K v₀_F v₀_K a b d_F
  have hCM : C * M_FF = 1 := Matrix.nonsing_inv_mul M_FF hMFF_unit
  have hMC : M_FF * C = 1 := Matrix.mul_nonsing_inv M_FF hMFF_unit
  -- Determinant identity: `det(N_FF) = det(M_FF) * d_F` via `Matrix.det_fromBlocks₁₁ / ₂₂`
  have hdet_NF : (principalSub N F).det = M_FF.det * d_F := by
    let colU : Matrix {x : V // x ∈ F} Unit ℝ := Matrix.of fun i _ => u₀_F i
    let rowV : Matrix Unit {x : V // x ∈ F} ℝ := Matrix.of fun _ j => v₀_F j
    have hMFF_u : IsUnit M_FF := (Matrix.isUnit_iff_isUnit_det _).mpr hMFF_unit
    obtain ⟨iM⟩ := hMFF_u.nonempty_invertible
    let : Invertible M_FF := iM
    let : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
    have hinv_eq : ⅟M_FF = C := invOf_eq_nonsing_inv M_FF
    have h1 := Matrix.det_fromBlocks₁₁ M_FF (-colU) (-rowV) (1 : Matrix Unit Unit ℝ)
    have h2 := Matrix.det_fromBlocks₂₂ M_FF (-colU) (-rowV) (1 : Matrix Unit Unit ℝ)
    have hN_eq : M_FF - (-colU) * ⅟(1 : Matrix Unit Unit ℝ) * (-rowV) = principalSub N F := by
      ext i j
      simp [M_FF, colU, rowV, u₀_F, v₀_F, principalSub, N, Matrix.vecMulVec_apply,
        Matrix.mul_apply]
    have hdF_eq : ((1 : Matrix Unit Unit ℝ) - (-rowV) * ⅟M_FF * (-colU)).det = d_F := by
      rw [Matrix.det_unique, hinv_eq]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.neg_apply,
        rowV, colU, Matrix.of_apply, d_F, dotProduct, Matrix.mulVec]
      congr 1
      calc ∑ x : {y : V // y ∈ F}, (∑ y : {z : V // z ∈ F}, -v₀_F y * C y x) * -u₀_F x
          = ∑ x : {y : V // y ∈ F}, ∑ y : {z : V // z ∈ F}, v₀_F y * (C y x * u₀_F x) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ y : {z : V // z ∈ F}, ∑ x : {y : V // y ∈ F}, v₀_F y * (C y x * u₀_F x) :=
              Finset.sum_comm
        _ = ∑ y : {z : V // z ∈ F}, v₀_F y * ∑ x : {y : V // y ∈ F}, C y x * u₀_F x :=
              Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    rw [hN_eq, Matrix.det_one, one_mul] at h2
    rw [hdF_eq] at h1
    exact h2.symm.trans h1
  refine ⟨hdet_NF, ?_⟩
  intro hN_unit B u v T B_KK u_K v_K borderedOp borderedInv
  have hNB : N * B = 1 := Matrix.mul_nonsing_inv N hN_unit
  -- Global identities: `M * B = 1 + u₀ ⊗ v`, `M *ᵥ u = (1 + T) • u₀`
  have hMB : M * B = 1 + Matrix.vecMulVec u₀ v := by
    have hsub : M * B - Matrix.vecMulVec u₀ v₀ * B = 1 := by
      rw [← Matrix.sub_mul]; exact hNB
    have huvB : Matrix.vecMulVec u₀ v₀ * B = Matrix.vecMulVec u₀ v := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, v, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [huvB] at hsub
    exact eq_add_of_sub_eq hsub
  have hMu : M *ᵥ u = (1 + T) • u₀ := by
    have hNu : N *ᵥ u = u₀ := by
      dsimp only [u]; rw [Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
    ext i
    have h1 : (M *ᵥ u) i - (Matrix.vecMulVec u₀ v₀ *ᵥ u) i = u₀ i := by
      have hi := congrFun hNu i
      simpa [N, Matrix.sub_mulVec] using hi
    have h2 : (Matrix.vecMulVec u₀ v₀ *ᵥ u) i = u₀ i * T := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul]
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
  -- Block decompositions of `M * B = 1 + u₀ ⊗ v` and `M *ᵥ u = (1 + T) • u₀`
  let B_FK : Matrix {x : V // x ∈ F} {x : V // x ∈ K} ℝ := blockSub B F K
  let u_F : {x : V // x ∈ F} → ℝ := fun i => u i.1
  have hF_B : R * B_KK + M_FF * B_FK = Matrix.vecMulVec u₀_F v_K := by
    ext i j
    have hij := congrFun (congrFun hMB i.1) j.1
    have hne : i.1 ≠ j.1 := fun h => (Finset.mem_compl.1 j.2) (h ▸ i.2)
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add,
      Matrix.vecMulVec_apply, Matrix.mul_apply] at hij ⊢
    rw [hsum_split] at hij
    exact hij
  have hBFK_eq : B_FK = C * Matrix.vecMulVec u₀_F v_K - C * R * B_KK := by
    have h1 : C * (R * B_KK + M_FF * B_FK) = C * Matrix.vecMulVec u₀_F v_K :=
      congrArg (C * ·) hF_B
    rw [Matrix.mul_add, ← Matrix.mul_assoc C M_FF B_FK, hCM, Matrix.one_mul,
      ← Matrix.mul_assoc C R B_KK] at h1
    exact eq_sub_of_add_eq' h1
  have hK_B : principalSub M K * B_KK + L * B_FK = 1 + Matrix.vecMulVec u₀_K v_K := by
    ext i j
    have hij := congrFun (congrFun hMB i.1) j.1
    simp only [Matrix.add_apply, Matrix.one_apply, Subtype.ext_iff, Matrix.vecMulVec_apply,
      Matrix.mul_apply] at hij ⊢
    rw [hsum_split] at hij
    exact hij
  -- Block `(1,1)` of `borderedOp * borderedInv = 1`
  have hblk11 : D_blk * B_KK - Matrix.vecMulVec a v_K = 1 := by
    have h1 := hK_B
    rw [hBFK_eq, Matrix.mul_sub, ← Matrix.mul_assoc L (C * R) B_KK, ← Matrix.mul_assoc L C R,
      ← Matrix.mul_assoc L C (Matrix.vecMulVec u₀_F v_K)] at h1
    have hsub : D_blk * B_KK = principalSub M K * B_KK - L * C * R * B_KK := by
      dsimp only [D_blk, schurCompElim, L, R, C, M_FF, K]
      rw [Matrix.sub_mul]
    have hLCv : (L * C) * Matrix.vecMulVec u₀_F v_K =
        Matrix.vecMulVec (L *ᵥ (C *ᵥ u₀_F)) v_K := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
    have ha_vec : Matrix.vecMulVec u₀_K v_K -
        Matrix.vecMulVec (L *ᵥ (C *ᵥ u₀_F)) v_K = Matrix.vecMulVec a v_K := by
      ext i j; simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, a, Pi.sub_apply]; ring
    ext i j
    have hij := congrFun (congrFun h1 i) j
    have hs := congrFun (congrFun hsub i) j
    have hlc := congrFun (congrFun hLCv i) j
    have hav := congrFun (congrFun ha_vec i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij hs hav ⊢
    linarith
  -- `F`-row and `K`-row of `M *ᵥ u = (1 + T) • u₀`
  have hF_u : R *ᵥ u_K + M_FF *ᵥ u_F = (1 + T) • u₀_F := by
    ext i
    have hi := congrFun hMu i.1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hsum_split] at hi
    exact hi
  have huF_eq : u_F = (1 + T) • (C *ᵥ u₀_F) - C *ᵥ (R *ᵥ u_K) := by
    have hCMu : C *ᵥ (M_FF *ᵥ u_F) = u_F := by
      rw [Matrix.mulVec_mulVec, hCM, Matrix.one_mulVec]
    have h1 := congrArg (C *ᵥ ·) hF_u
    rw [Matrix.mulVec_add, hCMu, Matrix.mulVec_smul] at h1
    exact eq_sub_of_add_eq' h1
  have hK_u : principalSub M K *ᵥ u_K + L *ᵥ u_F = (1 + T) • u₀_K := by
    ext i
    have hi := congrFun hMu i.1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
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
  -- Helper: `v₀_F ⬝ᵥ (C *ᵥ (R *ᵥ w)) = (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) ⬝ᵥ w`
  have hdot_CR : ∀ w : {x : V // x ∈ K} → ℝ,
      dotProduct v₀_F (C *ᵥ (R *ᵥ w)) = dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) w := fun w => by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : ∀ j : {x : V // x ∈ F},
        ∑ i : {x : V // x ∈ F}, ∑ k : {x : V // x ∈ K}, v₀_F i * (C i j * (R j k * w k)) =
        ∑ k : {x : V // x ∈ K}, ∑ i : {x : V // x ∈ F}, v₀_F i * (C i j * (R j k * w k)) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by ring
  -- Block `(2,1)` of `borderedOp * borderedInv = 1`: `B_KKᵀ *ᵥ b = d_F • v_K`
  have hblk21 : B_KKᵀ *ᵥ b = d_F • v_K := by
    ext j
    have hvj : v_K j = dotProduct v₀_K (fun i => B_KK i j) + dotProduct v₀_F (fun i => B_FK i j) := by
      have h1 : v_K j = ∑ x : V, v₀ x * B x j.1 := by
        simp only [v_K, v, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [h1, hsum_split]; rfl
    have hsum_BFK : dotProduct v₀_F (fun i => B_FK i j) =
        (1 - d_F) * v_K j - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) (fun i => B_KK i j) := by
      have hcol : (fun i => B_FK i j) =
          v_K j • (C *ᵥ u₀_F) - C *ᵥ (R *ᵥ (fun i => B_KK i j)) := by
        ext i
        have hij := congrFun (congrFun hBFK_eq i) j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hij ⊢
        rw [hij]
        have h1 : ∑ x : {y : V // y ∈ F}, C i x * (u₀_F x * v_K j) =
            v_K j * ∑ x, C i x * u₀_F x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have h2 : ∑ x : {y : V // y ∈ K}, (∑ z : {y : V // y ∈ F}, C i z * R z x) * B_KK x j =
            ∑ z : {y : V // y ∈ F}, C i z * ∑ x : {y : V // y ∈ K}, R z x * B_KK x j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [h1, h2]
      calc dotProduct v₀_F (fun i => B_FK i j)
          = ∑ i : {x : V // x ∈ F}, v₀_F i *
              (v_K j * (C *ᵥ u₀_F) i - (C *ᵥ (R *ᵥ (fun k => B_KK k j))) i) := by
              refine Finset.sum_congr rfl fun i _ => congrArg (v₀_F i * ·) (congrFun hcol i)
        _ = v_K j * dotProduct v₀_F (C *ᵥ u₀_F) -
              dotProduct v₀_F (C *ᵥ (R *ᵥ (fun k => B_KK k j))) := by
              simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (1 - d_F) * v_K j - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) (fun k => B_KK k j) := by
              rw [hdot_CR]; dsimp only [d_F]; ring
    have hBtb : (B_KKᵀ *ᵥ b) j = dotProduct v₀_K (fun i => B_KK i j) -
        dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) (fun i => B_KK i j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, b, Pi.sub_apply, mul_sub,
        Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  -- Block `(2,2)` of `borderedOp * borderedInv = 1`: `b ⬝ᵥ u_K = d_F * (1 + T) - 1`
  have hblk22 : dotProduct b u_K = d_F * (1 + T) - 1 := by
    have hT_split : T = dotProduct v₀_K u_K + dotProduct v₀_F u_F := by
      change ∑ x : V, v₀ x * u x = _
      exact hsum_split (fun x => v₀ x * u x)
    have hsum_uF : dotProduct v₀_F u_F =
        (1 + T) * (1 - d_F) - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) u_K := by
      calc dotProduct v₀_F u_F
          = ∑ i : {x : V // x ∈ F}, v₀_F i * ((1 + T) * (C *ᵥ u₀_F) i - (C *ᵥ (R *ᵥ u_K)) i) :=
              Finset.sum_congr rfl fun i _ => congrArg (v₀_F i * ·) (congrFun huF_eq i)
        _ = (1 + T) * dotProduct v₀_F (C *ᵥ u₀_F) - dotProduct v₀_F (C *ᵥ (R *ᵥ u_K)) := by
              simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (1 + T) * (1 - d_F) - dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) u_K := by
              rw [hdot_CR]; dsimp only [d_F]; ring
    have hbu : dotProduct b u_K = dotProduct v₀_K u_K -
        dotProduct (Rᵀ *ᵥ (Cᵀ *ᵥ v₀_F)) u_K := by
      simp only [dotProduct, b, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    linarith
  -- Assemble `borderedOp * borderedInv = 1` and deduce `borderedInv * borderedOp = 1`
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
  have hInvOp : borderedInv * borderedOp = 1 := mat_mul_eq_one_comm_local hOpInv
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
  · -- Singular branch `d_F = 0`: exact nullity-1 right and left nullspaces
    intro hdF0
    have hBa0 : B_KK *ᵥ a = 0 := by rw [hBKK_a, hdF0, zero_smul]
    have hBb0 : B_KKᵀ *ᵥ b = 0 := by rw [hblk21, hdF0, zero_smul]
    have hva1 : dotProduct v_K a = -1 := by rw [hvK_a, hdF0]; ring
    have hbu1 : dotProduct b u_K = -1 := by rw [hblk22, hdF0]; ring
    refine ⟨hBa0, hBb0, hva1, hbu1, ?_, ?_⟩
    · intro h hh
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
    · intro h hh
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

/-- **Exact Rank-One Regular Splitting Threshold (Pure Inverse-Positive Matrix Theorem):**
For ANY inverse-positive real matrix `N : Matrix V V ℝ` on `|V| ≥ 2` indices (`IsInvNonneg N`),
let `B = N⁻¹`, `u = B *ᵥ 1`, `v = Bᵀ *ᵥ 1`, `T = ∑ u`, `c = min_{i,j} B i j / (u i * v j)`,
and `t* = c / (1 - T * c)`. Then:
1. `0 < u i`, `0 < v i`, `0 < T`, `0 ≤ c`, `T * c < 1`, and `0 ≤ t*`;
2. For EVERY `t ≥ 0`, `N = (N + t • J) - (t • J)` is a regular splitting (`IsRegularSplitting`)
   IF AND ONLY IF `t ≤ t*`;
3. Whenever `0 ≤ t ≤ t*`, `(N + t • J)⁻¹ = B - (t / (1 + t * T)) • (u ⊗ v)` and
   `perronRoot ((N + t • J)⁻¹ * (t • J)) = (t * T) / (1 + t * T) < 1`. -/
theorem rankOne_regular_splitting_iff [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {N : Matrix V V ℝ} (hN : IsInvNonneg N) :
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
    (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ 0 < T ∧ 0 ≤ c ∧ T * c < 1 ∧ 0 ≤ tStar ∧
    (∀ t : ℝ, 0 ≤ t →
      (IsRegularSplitting N (N + t • allOnes) (t • allOnes) ↔ t ≤ tStar)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ tStar →
      (N + t • allOnes)⁻¹ = B - (t / (1 + t * T)) • Matrix.vecMulVec u v ∧
      perronRoot ((N + t • allOnes)⁻¹ * (t • allOnes)) = (t * T) / (1 + t * T) ∧
      perronRoot ((N + t • allOnes)⁻¹ * (t • allOnes)) < 1) := by
  intro B u v T hVne c tStar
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
  -- `T * c < 1` (equality forces rank-1 `B = c • (u ⊗ v)`, impossible on `|V| ≥ 2`)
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
      simp only [Matrix.mul_apply, SignedSupport.allOnes_apply, one_mul, Matrix.vecMulVec_apply, v,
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
      simp only [Matrix.mul_apply, SignedSupport.allOnes_apply, one_mul, Matrix.vecMulVec_apply,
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
        fun i j => by simp [SignedSupport.allOnes_apply, ht]⟩
  refine ⟨hu_pos, hv_pos, hT_pos, hc_nn, hTc_lt1, htStar_nn, hiff, ?_⟩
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
        ext k; simp [Matrix.mulVec, dotProduct, SignedSupport.allOnes_apply, T]
      rw [hallu]
      simp only [Matrix.mulVec, dotProduct, u, mul_one]
      rw [← Finset.sum_mul]
    rw [hBa]; ring
  have hρH : perronRoot (B * (t • allOnes)) = t * T :=
    (SpectralPerron.eigenvalue_eq_perronRoot_of_pos_eigenvector hH_nn hu_pos hH_eig).symm
  have hρ_eq : perronRoot (Pt⁻¹ * (t • allOnes)) = (t * T) / (1 + t * T) := by
    rw [hratio.2, hρH]
  have hρ_lt1 : perronRoot (Pt⁻¹ * (t • allOnes)) < 1 := by
    rw [hρ_eq, div_lt_one h1t_pos]; linarith
  exact ⟨hPt_inv, hρ_eq, hρ_lt1⟩

/-- **Strict Upper Bound `t* < 1` for Nonnegative Shifted Matrices with `∑ (M i i)⁻¹ ≥ 1`:**
Under the hypotheses of `rankOne_regular_splitting_iff`, if `M := N + allOnes` is entrywise
nonnegative with strictly positive diagonal satisfying `1 ≤ ∑ i, (M i i)⁻¹` (in particular,
whenever `M` has all diagonal entries `1`), then the exact regular-splitting threshold satisfies
`t* < 1` strictly. -/
theorem rankOne_regular_splitting_tStar_lt_one [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {N : Matrix V V ℝ} (hN : IsInvNonneg N)
    (hM_nn : IsNonneg (N + (allOnes : Matrix V V ℝ)))
    (hM_diag_pos : ∀ i : V, (0 : ℝ) < (N + (allOnes : Matrix V V ℝ)) i i)
    (hM_inv_sum : (1 : ℝ) ≤ ∑ i : V, ((N + (allOnes : Matrix V V ℝ)) i i)⁻¹) :
    let B := N⁻¹
    let u := B *ᵥ (fun _ => (1 : ℝ))
    let v := Bᵀ *ᵥ (fun _ => (1 : ℝ))
    let T := ∑ i : V, u i
    let hVne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    let c : ℝ :=
      (Finset.univ : Finset (V × V)).inf'
        (@Finset.univ_nonempty (V × V) _ (inferInstance : Nonempty (V × V)))
        (fun p => B p.1 p.2 / (u p.1 * v p.2))
    c / (1 - T * c) < 1 := by
  intro B u v T hVne c
  obtain ⟨hu_pos, _, hT_pos, _, _, _, hiff, _⟩ := rankOne_regular_splitting_iff hn hN
  by_contra hge
  push Not at hge
  have hs1 : IsRegularSplitting N (N + (1 : ℝ) • allOnes) ((1 : ℝ) • allOnes) :=
    (hiff 1 zero_le_one).2 hge
  let M : Matrix V V ℝ := N + allOnes
  have hM_eq : N + (1 : ℝ) • allOnes = M := by simp [M]
  have hM_inv : IsInvNonneg M := hM_eq ▸ hs1.2.1
  have hM_left : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_inv.1
  have hM_right : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_inv.1
  have hMinv_diag : ∀ i j : V, i ≠ j → M⁻¹ i j = 0 := by
    intro i j hij
    have h0 := congrFun (congrFun hM_left i) j
    simp only [Matrix.mul_apply, Matrix.one_apply, hij, ↓reduceIte] at h0
    have hterm : M⁻¹ i j * M j j ≤ ∑ k : V, M⁻¹ i k * M k j :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hM_inv.2 i k) (hM_nn k j)) (Finset.mem_univ j)
    have hnn : 0 ≤ M⁻¹ i j := hM_inv.2 i j
    nlinarith [hM_diag_pos j]
  have hM_diag_zero : ∀ i j : V, i ≠ j → M i j = 0 := by
    intro i j hij
    have h1 : M⁻¹ j j * M j j = 1 := by
      have hii := congrFun (congrFun hM_left j) j
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hii
      rw [Finset.sum_eq_single j] at hii
      · exact hii
      · intro k _ hkj; rw [hMinv_diag j k hkj.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hMinv_jj_pos : 0 < M⁻¹ j j := by nlinarith [hM_diag_pos j]
    have h0 := congrFun (congrFun hM_right i) j
    simp only [Matrix.mul_apply, Matrix.one_apply, hij, ↓reduceIte] at h0
    rw [Finset.sum_eq_single j] at h0
    · exact (mul_eq_zero.1 h0).resolve_right (ne_of_gt hMinv_jj_pos)
    · intro k _ hkj; rw [hMinv_diag k j hkj, mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hNB : N * B = 1 := Matrix.mul_nonsing_inv N hN.1
  have hNu : N *ᵥ u = fun _ => (1 : ℝ) := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
  have hu_eq : ∀ i : V, u i = (1 + T) * (M i i)⁻¹ := by
    intro i
    have hi := congrFun hNu i
    have hN_eq : N = M - allOnes := by simp [M]
    rw [hN_eq, Matrix.sub_mulVec] at hi
    simp only [Pi.sub_apply] at hi
    have hMu : (M *ᵥ u) i = M i i * u i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i]
      · intro k _ hki; rw [hM_diag_zero i k hki.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hJu : (allOnes *ᵥ u) i = T := by
      simp [Matrix.mulVec, dotProduct, SignedSupport.allOnes_apply, T]
    rw [hMu, hJu] at hi
    have hMii_ne : M i i ≠ 0 := ne_of_gt (hM_diag_pos i)
    calc u i = (M i i * u i) * (M i i)⁻¹ := by field_simp [hMii_ne]
      _ = (1 + T) * (M i i)⁻¹ := by rw [show M i i * u i = 1 + T by linarith]
  have hsum_T : T = (1 + T) * ∑ i : V, (M i i)⁻¹ := by
    calc T = ∑ i : V, u i := rfl
      _ = ∑ i : V, (1 + T) * (M i i)⁻¹ := Finset.sum_congr rfl fun i _ => hu_eq i
      _ = (1 + T) * ∑ i : V, (M i i)⁻¹ := (Finset.mul_sum _ _ _).symm
  nlinarith

end BorderedSchurAndRankOneSplitting

end DATG.Core.SchurMonotonicity
