/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.SpectralPerron
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# DATG.Core.SignedSupport — Principal-Support Inverse-Positivity, Exact Matrix-Loss Contraction, & Weighted Shore Replacement-LP Duality

Sovereign, maximum-generality engine for arbitrary finite square real/integer matrices and
arbitrary finite nonnegative weight vectors:

1. **Principal-Support Minimality & Inverse-Positivity:**
   - Strict positive witnesses `HasStrictPosWitness L` (`w ≥ 0, L *ᵥ w > 0`), principal submatrices
     `principalSub L S`, and minimal positive supports `IsMinimalPosSupport L`.
   - Strict coordinate positivity of every witness (`minimal_support_witness_pos`), inverse
     monotonicity via boundary ray projection (`minimal_support_inverse_monotone`), invertibility
     and entrywise nonnegative inverse (`minimal_support_invertible_and_inv_nonneg`,
     `minimal_pos_support_inv_nonneg`), simultaneous strictly positive primal and dual solutions
     (`minimal_support_primal_dual_eq`), exact transpose invariance
     (`isMinimalPosSupport_transpose_iff`), and hereditary principal-submatrix equivalence
     (`exists_principal_inv_nonneg_iff_exists_principal_witness`).
2. **Bilateral Dominance Elimination & Modular Adjugate Strict Off-Diagonal Positivity:**
   - Column- and row-dominance elimination on minimal positive supports
     (`col_dominance_reduction_minimal_support`, `row_dominance_reduction_minimal_support`,
     `dominance_reduction_minimal_support`) and bilateral antichain exclusion for rank-one shifted
     nonnegative matrices (`bilateral_antichain_of_minimal_support`).
   - Exact determinant and adjugate of `1 - allOnes` (`det_one_sub_allOnes`,
     `adjugate_one_sub_allOnes`), modular adjugate congruence for `1 + q • A - allOnes`
     (`rankOne_shift_adjugate_mod`), and strict off-diagonal positivity of any entrywise
     nonnegative inverse when `2 ≤ q` (`strict_offdiag_pos_of_mod_q`).
3. **Exact Matrix-Loss Contraction, Geometric Inverse Series, & Entry-Critical Trace Bounds:**
   - Entrywise geometric inverse series for contractions `cwUpper K x < 1`
     (`geometric_series_inv_nonneg_of_cwUpper_lt_one`) and full four-way equivalence
     `HasStrictPosWitness (L - D) ↔ IsUnit (L - D).det ∧ 0 ≤ (L - D)⁻¹ ↔ (∃ z > 0, (B * D) *ᵥ z < z) ↔ perronRoot (B * D) < 1`
     (`exact_matrix_loss_iff_spectral_contraction`, `matrix_loss_iff_perron_lt_one`).
   - Exact rank-one / single-entry loss threshold `HasStrictPosWitness (L - t • single i j 1) ↔ t * B j i < 1`
     with explicit witness, explicit nonnegative separating row, and Sherman–Morrison inverse
     (`rankOne_loss_witness`, `rankOne_loss_separating_row`, `rankOne_loss_iff`,
     `rankOne_loss_sherman_morrison_inv`).
   - Entry-critical trace bound `∑ i, ∑ j, A i j ≤ q * (A * B).trace = n + ∑ (B *ᵥ 1) - tr B`
     and `2 n` specialization (`entry_critical_trace_bound`, `entry_critical_two_n_bound`).
4. **General Real Nonnegative LP Strong Duality & Weighted Shore Replacement Engine:**
   - General finite real covering–packing strong LP duality with optimal primal/dual attainment
     and complementary slackness via `DATG.Core.DPCG` minimax (`real_lp_covering_packing_duality`,
     `real_lp_complementary_slackness`).
   - Weighted shore replacement reduction (`shore_replacement_reduces_support`), exact replacement-LP
     strong duality (`shore_replacement_lp_duality`), minimal-support shore packing gap
     (`minimal_support_shore_packing_gt_outside_mass`), and column-domination cut obstruction
     (`minimal_support_no_column_dominated_cut`).
5. **Primal–Dual Separator & `ℓ₁` Norm Gap Bounds:**
   - Centered `ℓ₁` oscillation inequality (`centered_l1_dot_le`), exact primal–dual `ℓ₁` separator
     bounds (`separator_l1_gap_bound`, `separator_l1_gap_bound_unit`,
     `separator_l1_gap_bound_transpose`), and full minimax-coupled separator existence
     (`separator_l1_gap_of_nonpos_rowMin`).
-/

namespace DATG.Core.SignedSupport

open Matrix Finset
open scoped BigOperators Classical

/-! ## Section 1: Principal-Support Minimality, Inverse-Positivity & Primal–Dual Equations -/

section PrincipalSupport

variable {V : Type*}

/-- The all-ones square matrix `J` on `V`. -/
def allOnes {R : Type*} [One R] : Matrix V V R :=
  Matrix.of fun _ _ => 1

@[simp]
lemma allOnes_apply {R : Type*} [One R] (i j : V) :
    (allOnes (V := V) (R := R)) i j = 1 := rfl

lemma allOnes_transpose {R : Type*} [One R] :
    (allOnes (V := V) (R := R))ᵀ = allOnes := rfl

lemma allOnes_mulVec [Fintype V] {R : Type*} [Semiring R] (w : V → R) (i : V) :
    ((allOnes (V := V) (R := R)) *ᵥ w) i = ∑ j : V, w j := by
  simp [Matrix.mulVec, dotProduct, allOnes]

lemma sub_allOnes_mulVec [Fintype V] {R : Type*} [Ring R] (M : Matrix V V R) (w : V → R) (i : V) :
    ((M - allOnes) *ᵥ w) i = (M *ᵥ w) i - ∑ j : V, w j := by
  rw [Matrix.sub_mulVec, Pi.sub_apply, allOnes_mulVec]

/-- A finite square real matrix `L` has a strict positive witness if there exists a nonnegative
vector `w ≥ 0` with `L *ᵥ w > 0` strictly in every coordinate. -/
def HasStrictPosWitness [Fintype V] (L : Matrix V V ℝ) : Prop :=
  ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i, 0 < (L *ᵥ w) i

/-- Principal submatrix of `L` indexed by a finite subset `S : Finset V`. -/
def principalSub (L : Matrix V V ℝ) (S : Finset V) :
    Matrix {i : V // i ∈ S} {i : V // i ∈ S} ℝ :=
  L.submatrix Subtype.val Subtype.val

@[simp]
lemma principalSub_apply (L : Matrix V V ℝ) (S : Finset V) (i j : {x : V // x ∈ S}) :
    principalSub L S i j = L i.1 j.1 := rfl

lemma principalSub_transpose (L : Matrix V V ℝ) (S : Finset V) :
    principalSub Lᵀ S = (principalSub L S)ᵀ := rfl

lemma principalSub_sub (L₁ L₂ : Matrix V V ℝ) (S : Finset V) :
    principalSub (L₁ - L₂) S = principalSub L₁ S - principalSub L₂ S := rfl

lemma principalSub_allOnes (S : Finset V) :
    principalSub (allOnes (V := V) (R := ℝ)) S = allOnes := rfl

/-- A finite square real matrix `L` has minimal positive support if `L` has a strict positive
witness and no proper nonempty principal submatrix `principalSub L S` has one. -/
def IsMinimalPosSupport [Fintype V] (L : Matrix V V ℝ) : Prop :=
  HasStrictPosWitness L ∧
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ¬ HasStrictPosWitness (principalSub L S)

theorem hasStrictPosWitness_sub_allOnes_iff [Fintype V] (M : Matrix V V ℝ) :
    HasStrictPosWitness (M - allOnes) ↔
      ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ i, ∑ j : V, w j < (M *ᵥ w) i := by
  constructor
  · rintro ⟨w, hw0, hwpos⟩
    refine ⟨w, hw0, fun i => ?_⟩
    have h := hwpos i
    rw [sub_allOnes_mulVec] at h
    linarith
  · rintro ⟨w, hw0, hwgt⟩
    refine ⟨w, hw0, fun i => ?_⟩
    rw [sub_allOnes_mulVec]
    linarith [hwgt i]

/-- Reindexing invariance of `HasStrictPosWitness` along any bijection `e : V₁ ≃ V₂`. -/
theorem hasStrictPosWitness_reindex {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (L : Matrix V₂ V₂ ℝ) (e : V₁ ≃ V₂) :
    HasStrictPosWitness (L.submatrix e e) ↔ HasStrictPosWitness L := by
  constructor
  · rintro ⟨w, hw0, hwpos⟩
    refine ⟨fun j => w (e.symm j), fun j => hw0 (e.symm j), fun i => ?_⟩
    have h := hwpos (e.symm i)
    have heq : (L *ᵥ fun j => w (e.symm j)) i = ((L.submatrix e e) *ᵥ w) (e.symm i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply]
      exact (Equiv.sum_comp e (fun j => L i j * w (e.symm j))).symm.trans
        (Finset.sum_congr rfl fun j _ => by simp)
    rw [heq]
    exact h
  · rintro ⟨w, hw0, hwpos⟩
    refine ⟨fun j => w (e j), fun j => hw0 (e j), fun i => ?_⟩
    have heq : ((L.submatrix e e) *ᵥ fun j => w (e j)) i = (L *ᵥ w) (e i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun j => L (e i) j * w j)
    rw [heq]
    exact hwpos (e i)

/-- Reindexing invariance of invertibility with an entrywise nonnegative inverse. -/
theorem isUnit_det_and_inv_nonneg_reindex {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (L : Matrix V₂ V₂ ℝ) (e : V₁ ≃ V₂) :
    (IsUnit (L.submatrix e e).det ∧ ∀ i j, 0 ≤ (L.submatrix e e)⁻¹ i j) ↔
      (IsUnit L.det ∧ ∀ i j, 0 ≤ L⁻¹ i j) := by
  have hdet : (L.submatrix e e).det = L.det := Matrix.det_submatrix_equiv_self e L
  have hmul : ∀ B : Matrix V₂ V₂ ℝ,
      (L.submatrix e e) * (B.submatrix e e) = (L * B).submatrix e e := by
    intro B
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun k => L (e i) k * B k (e j))
  have hone : (1 : Matrix V₂ V₂ ℝ).submatrix e e = (1 : Matrix V₁ V₁ ℝ) := by
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  constructor
  · rintro ⟨hu, hnn⟩
    have huL : IsUnit L.det := hdet ▸ hu
    refine ⟨huL, fun i j => ?_⟩
    have hinv_eq : (L.submatrix e e)⁻¹ = (L⁻¹).submatrix e e := by
      have h1 : (L.submatrix e e) * ((L⁻¹).submatrix e e) = 1 := by
        rw [hmul, Matrix.mul_nonsing_inv L huL, hone]
      calc (L.submatrix e e)⁻¹
          = (L.submatrix e e)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (L.submatrix e e)⁻¹ * ((L.submatrix e e) * ((L⁻¹).submatrix e e)) := by rw [h1]
        _ = ((L.submatrix e e)⁻¹ * (L.submatrix e e)) * ((L⁻¹).submatrix e e) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = 1 * ((L⁻¹).submatrix e e) := by rw [Matrix.nonsing_inv_mul _ hu]
        _ = (L⁻¹).submatrix e e := Matrix.one_mul _
    have h := hnn (e.symm i) (e.symm j)
    rw [hinv_eq, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  · rintro ⟨huL, hnn⟩
    have hu : IsUnit (L.submatrix e e).det := hdet.symm ▸ huL
    refine ⟨hu, fun i j => ?_⟩
    have hinv_eq : (L.submatrix e e)⁻¹ = (L⁻¹).submatrix e e := by
      have h1 : (L.submatrix e e) * ((L⁻¹).submatrix e e) = 1 := by
        rw [hmul, Matrix.mul_nonsing_inv L huL, hone]
      calc (L.submatrix e e)⁻¹
          = (L.submatrix e e)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (L.submatrix e e)⁻¹ * ((L.submatrix e e) * ((L⁻¹).submatrix e e)) := by rw [h1]
        _ = ((L.submatrix e e)⁻¹ * (L.submatrix e e)) * ((L⁻¹).submatrix e e) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = 1 * ((L⁻¹).submatrix e e) := by rw [Matrix.nonsing_inv_mul _ hu]
        _ = (L⁻¹).submatrix e e := Matrix.one_mul _
    rw [hinv_eq, Matrix.submatrix_apply]
    exact hnn (e i) (e j)

/-- Every row of an entrywise nonnegative invertible matrix has a strictly positive entry
and strictly positive row sum. -/
theorem inv_nonneg_row_pos [Fintype V] [DecidableEq V] {L B : Matrix V V ℝ}
    (hBL : B * L = 1) (hB : ∀ i j, 0 ≤ B i j) (i : V) :
    (∃ j : V, 0 < B i j) ∧ 0 < (B *ᵥ fun _ => 1) i := by
  have hex : ∃ j : V, 0 < B i j := by
    by_contra hall
    push Not at hall
    have hrow0 : ∀ j : V, B i j = 0 := fun j => le_antisymm (hall j) (hB i j)
    have h1 := congrFun (congrFun hBL i) i
    simp [Matrix.mul_apply, hrow0] at h1
  refine ⟨hex, ?_⟩
  obtain ⟨j₀, hj₀⟩ := hex
  simpa [Matrix.mulVec, dotProduct] using
    Finset.sum_pos' (fun j _ => hB i j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩

/-- Every column of an entrywise nonnegative invertible matrix has a strictly positive entry
and strictly positive column sum. -/
theorem inv_nonneg_col_pos [Fintype V] [DecidableEq V] {L B : Matrix V V ℝ}
    (hLB : L * B = 1) (hB : ∀ i j, 0 ≤ B i j) (j : V) :
    (∃ i : V, 0 < B i j) ∧ 0 < (Bᵀ *ᵥ fun _ => 1) j := by
  have hBtLt : Bᵀ * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hLB, Matrix.transpose_one]
  exact inv_nonneg_row_pos hBtLt (fun a b => hB b a) j

/-- Simultaneous strictly positive primal and dual solutions for any invertible matrix with
entrywise nonnegative inverse. -/
theorem inv_nonneg_primal_dual_eq [Fintype V] [DecidableEq V] {L B : Matrix V V ℝ}
    (hLB : L * B = 1) (hBL : B * L = 1) (hB : ∀ i j, 0 ≤ B i j) :
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ (∑ i : V, u i = ∑ i : V, v i) ∧
      (L *ᵥ u = fun _ => 1) ∧ (Lᵀ *ᵥ v = fun _ => 1) := by
  refine ⟨fun i => (inv_nonneg_row_pos hBL hB i).2,
    fun j => (inv_nonneg_col_pos hLB hB j).2, ?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    exact Finset.sum_comm
  · rw [Matrix.mulVec_mulVec, hLB, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hBL, Matrix.transpose_one, Matrix.one_mulVec]

/-- Any invertible matrix with entrywise nonnegative inverse has a strict positive witness
`w = L⁻¹ *ᵥ 1`. -/
theorem hasStrictPosWitness_of_inv_nonneg [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hu : IsUnit L.det) (hnn : ∀ i j, 0 ≤ L⁻¹ i j) :
    HasStrictPosWitness L := by
  have hLB : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hu
  refine ⟨L⁻¹ *ᵥ fun _ => 1, fun i => Finset.sum_nonneg fun j _ => by simpa using hnn i j, fun i => ?_⟩
  rw [Matrix.mulVec_mulVec, hLB, Matrix.one_mulVec]
  norm_num

/-- Restricting any strict positive witness `w` to its positive support `S = {i | 0 < w i}`
yields a strict positive witness on `principalSub L S`. -/
theorem hasStrictPosWitness_principalSub_of_support [Fintype V] {L : Matrix V V ℝ}
    {w : V → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwpos : ∀ i, 0 < (L *ᵥ w) i) :
    HasStrictPosWitness (principalSub L (Finset.univ.filter fun i : V => 0 < w i)) := by
  let S : Finset V := Finset.univ.filter fun i : V => 0 < w i
  refine ⟨fun i => w i.1, fun i => hw0 i.1, fun i => ?_⟩
  have hsum : (principalSub L S *ᵥ fun j => w j.1) i = (L *ᵥ w) i.1 := by
    simp only [Matrix.mulVec, dotProduct, principalSub_apply]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => L i.1 j * w j)]
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    have hwj0 : w j = 0 := by
      have hnot : ¬ 0 < w j := fun hpos => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      exact le_antisymm (le_of_not_gt hnot) (hw0 j)
    simp [hwj0]
  rw [hsum]
  exact hwpos i.1

/-- **Strict Coordinate Positivity:** in any minimal positive support `L`, every nonnegative
witness `w ≥ 0` with `L *ᵥ w > 0` is strictly positive entrywise (`∀ i, 0 < w i`). -/
theorem minimal_support_witness_pos [Fintype V] {L : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport L) {w : V → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hwpos : ∀ i, 0 < (L *ᵥ w) i) :
    ∀ i : V, 0 < w i := by
  intro i₀
  let S : Finset V := Finset.univ.filter fun i : V => 0 < w i
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw_zero : ∀ j : V, w j = 0 := fun j => by
      have hnot : ¬ 0 < w j := fun hpos => by
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty j hmem
      exact le_antisymm (le_of_not_gt hnot) (hw0 j)
    have h0 := hwpos i₀
    simp [Matrix.mulVec, dotProduct, hw_zero] at h0
  have hSw : HasStrictPosWitness (principalSub L S) :=
    hasStrictPosWitness_principalSub_of_support hw0 hwpos
  have hS_univ : S = Finset.univ := by
    by_contra hne
    exact hmin.2 S hS_ne hne hSw
  have hmem : i₀ ∈ S := by rw [hS_univ]; exact Finset.mem_univ i₀
  exact (Finset.mem_filter.mp hmem).2

/-- **Inverse-Monotonicity Theorem:** if `L` has minimal positive support, then for EVERY
vector `h : V → ℝ`, `L *ᵥ h ≥ 0` implies `h ≥ 0` entrywise. -/
theorem minimal_support_inverse_monotone [Fintype V] {L : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport L) {h : V → ℝ} (hLh : ∀ i, 0 ≤ (L *ᵥ h) i) :
    ∀ i : V, 0 ≤ h i := by
  by_contra hnot
  push Not at hnot
  let N : Finset V := Finset.univ.filter fun i : V => h i < 0
  have hN_ne : N.Nonempty := by
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨w, hw0, hwpos⟩ := hmin.1
  have hw_strict : ∀ i, 0 < w i := minimal_support_witness_pos hmin hw0 hwpos
  let ratio : V → ℝ := fun i => w i / (-h i)
  obtain ⟨i₀, hi₀N, hi₀_min⟩ := N.exists_min_image ratio hN_ne
  have hi₀_neg : h i₀ < 0 := (Finset.mem_filter.mp hi₀N).2
  set t : ℝ := ratio i₀
  have ht_pos : 0 < t := div_pos (hw_strict i₀) (neg_pos.mpr hi₀_neg)
  let z : V → ℝ := fun i => w i + t * h i
  have hz0 : ∀ i, 0 ≤ z i := by
    intro i
    dsimp only [z]
    by_cases hiN : i ∈ N
    · have hi_neg : h i < 0 := (Finset.mem_filter.mp hiN).2
      have hle : t ≤ w i / (-h i) := hi₀_min i hiN
      have hmul : t * (-h i) ≤ w i := (le_div_iff₀ (neg_pos.mpr hi_neg)).mp hle
      linarith
    · have hi_nn : 0 ≤ h i := by
        by_contra hlt
        exact hiN (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hlt⟩)
      have := hw_strict i
      nlinarith
  have hzpos : ∀ i, 0 < (L *ᵥ z) i := by
    intro i
    have hlin : (L *ᵥ z) i = (L *ᵥ w) i + t * (L *ᵥ h) i := by
      have hz_eq : z = w + t • h := rfl
      rw [hz_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    have := hwpos i
    have := hLh i
    nlinarith
  have hzi₀_zero : z i₀ = 0 := by
    dsimp only [z, t, ratio]
    have hne : -h i₀ ≠ 0 := ne_of_gt (neg_pos.mpr hi₀_neg)
    have h1 : w i₀ / (-h i₀) * h i₀ = -(w i₀ / (-h i₀) * (-h i₀)) := by ring
    rw [h1, div_mul_cancel₀ _ hne]
    ring
  have hzi₀_pos : 0 < z i₀ := minimal_support_witness_pos hmin hz0 hzpos i₀
  linarith

/-- A matrix with minimal positive support has trivial right kernel. -/
theorem minimal_support_trivial_ker [Fintype V] {L : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport L) {h : V → ℝ} (hLh : L *ᵥ h = 0) :
    h = 0 := by
  have hge : ∀ i, 0 ≤ h i := minimal_support_inverse_monotone hmin fun i => by rw [hLh]; exact le_rfl
  have hneg : L *ᵥ (-h) = 0 := by rw [Matrix.mulVec_neg, hLh, neg_zero]
  have hle : ∀ i, 0 ≤ (-h) i := minimal_support_inverse_monotone hmin fun i => by
    rw [hneg]; exact le_rfl
  ext i
  simp only [Pi.zero_apply]
  have hle' : 0 ≤ -h i := hle i
  exact le_antisymm (by linarith) (hge i)

/-- **Core Inverse-Positivity Theorem:** every finite square real matrix `L` with minimal
positive support is invertible (`IsUnit L.det`) and its inverse `B = L⁻¹` is entrywise
nonnegative (`∀ i j, 0 ≤ B i j`). -/
theorem minimal_pos_support_inv_nonneg [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport L) :
    IsUnit L.det ∧ ∀ i j : V, 0 ≤ L⁻¹ i j := by
  have hdet_ne : L.det ≠ 0 := by
    intro hdet0
    obtain ⟨h, hne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hne (minimal_support_trivial_ker hmin hmul)
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨hu, fun i j => ?_⟩
  let col : V → ℝ := L⁻¹ *ᵥ Pi.single j (1 : ℝ)
  have hLcol : ∀ k : V, 0 ≤ (L *ᵥ col) k := by
    intro k
    dsimp only [col]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hu, Matrix.one_mulVec]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  have hnn := minimal_support_inverse_monotone hmin hLcol i
  have hcol_eq : col i = L⁻¹ i j := by
    simp [col]
  rwa [hcol_eq] at hnn

/-- Bundled invertible-inverse form of `minimal_pos_support_inv_nonneg`. -/
theorem minimal_support_invertible_and_inv_nonneg [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport L) :
    IsUnit L.det ∧ ∃ B : Matrix V V ℝ, L * B = 1 ∧ B * L = 1 ∧ ∀ i j : V, 0 ≤ B i j := by
  obtain ⟨hu, hnn⟩ := minimal_pos_support_inv_nonneg hmin
  exact ⟨hu, L⁻¹, Matrix.mul_nonsing_inv L hu, Matrix.nonsing_inv_mul L hu, hnn⟩

/-- **Simultaneous Primal & Dual Positive Equations:** in any minimal positive support `L`,
`u = L⁻¹ *ᵥ 1` and `v = (L⁻¹)ᵀ *ᵥ 1` are strictly positive with identical total mass and
satisfy `L *ᵥ u = 1` and `Lᵀ *ᵥ v = 1`. -/
theorem minimal_support_primal_dual_eq [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport L) :
    let B : Matrix V V ℝ := L⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ (∑ i : V, u i = ∑ i : V, v i) ∧
      (L *ᵥ u = fun _ => 1) ∧ (Lᵀ *ᵥ v = fun _ => 1) := by
  obtain ⟨hu, hnn⟩ := minimal_pos_support_inv_nonneg hmin
  exact inv_nonneg_primal_dual_eq (Matrix.mul_nonsing_inv L hu) (Matrix.nonsing_inv_mul L hu) hnn

/-- Rank-one shifted specialization: for `L = M - allOnes` with minimal positive support,
`u = L⁻¹ *ᵥ 1 > 0` and `v = (L⁻¹)ᵀ *ᵥ 1 > 0` share common total mass `T` and satisfy
`M *ᵥ u = (T + 1) • 1` and `Mᵀ *ᵥ v = (T + 1) • 1`. -/
theorem minimal_support_sub_allOnes_primal_dual_eq [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport (M - allOnes)) :
    let B : Matrix V V ℝ := (M - allOnes)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ (∑ i : V, u i = ∑ i : V, v i) ∧
      (∀ i, (M *ᵥ u) i = (∑ j : V, u j) + 1) ∧
      (∀ i, (Mᵀ *ᵥ v) i = (∑ j : V, v j) + 1) := by
  obtain ⟨hu_pos, hv_pos, hsum, hLu, hLtv⟩ := minimal_support_primal_dual_eq hmin
  refine ⟨hu_pos, hv_pos, hsum, fun i => ?_, fun i => ?_⟩
  · have hi := congrFun hLu i
    rw [sub_allOnes_mulVec] at hi
    linarith
  · have hi := congrFun hLtv i
    rw [Matrix.transpose_sub, allOnes_transpose, sub_allOnes_mulVec] at hi
    linarith

/-- Nested principal submatrix bijection: `principalSub (principalSub L S) T` is reindex-equivalent
to `principalSub L S'` where `S' = T.map Subtype.val`. -/
private def nestedPrincipalEquiv {S : Finset V} (T : Finset {i : V // i ∈ S}) :
    {x : {i : V // i ∈ S} // x ∈ T} ≃
      {i : V // i ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩} where
  toFun x := ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨⟨y.1, by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp y.2
        exact ha ▸ a.2⟩,
      by
        obtain ⟨a, haT, ha⟩ := Finset.mem_map.mp y.2
        have heq : (⟨y.1, ha ▸ a.2⟩ : {i : V // i ∈ S}) = a := Subtype.ext ha.symm
        simpa [heq] using haT⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl

private lemma principalSub_nested_eq (L : Matrix V V ℝ) {S : Finset V}
    (T : Finset {i : V // i ∈ S}) :
    principalSub (principalSub L S) T =
      (principalSub L (T.map ⟨Subtype.val, Subtype.val_injective⟩)).submatrix
        (nestedPrincipalEquiv T) (nestedPrincipalEquiv T) := by
  ext i j
  rfl

/-- Every matrix on a nonempty finite type with a strict positive witness contains a nonempty
principal submatrix with minimal positive support. -/
theorem exists_minimalPosSupport_of_hasStrictPosWitness [Fintype V] [Nonempty V]
    {L : Matrix V V ℝ} (hw : HasStrictPosWitness L) :
    ∃ S : Finset V, S.Nonempty ∧ IsMinimalPosSupport (principalSub L S) := by
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset V, S.Nonempty ∧ S.card = k ∧ HasStrictPosWitness (principalSub L S)
  have hex : ∃ k : ℕ, P k := by
    refine ⟨Fintype.card V, Finset.univ, Finset.univ_nonempty, Finset.card_univ, ?_⟩
    let e : {i : V // i ∈ (Finset.univ : Finset V)} ≃ V :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsub : principalSub L Finset.univ = L.submatrix e e := rfl
    rw [hsub, hasStrictPosWitness_reindex]
    exact hw
  let k₀ : ℕ := Nat.find hex
  obtain ⟨S, hSne, hScard, hSw⟩ := Nat.find_spec hex
  refine ⟨S, hSne, hSw, fun T hTne hTuniv hTw => ?_⟩
  let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS'ne : S'.Nonempty := hTne.map
  have hS'lt : S'.card < k₀ := by
    dsimp only [k₀]
    rw [← hScard, Finset.card_map]
    have hlt : T.card < Fintype.card {i : V // i ∈ S} := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTuniv⟩)
    simpa [Fintype.card_coe] using hlt
  have hS'w : HasStrictPosWitness (principalSub L S') := by
    rw [principalSub_nested_eq, hasStrictPosWitness_reindex] at hTw
    exact hTw
  exact Nat.find_min hex hS'lt ⟨S', hS'ne, rfl, hS'w⟩

/-- If `L` has a strict positive witness on a nonempty finite type, then some nonempty principal
submatrix of `L` is invertible with entrywise nonnegative inverse. -/
theorem exists_principal_inv_nonneg_of_hasStrictPosWitness [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Matrix V V ℝ} (hw : HasStrictPosWitness L) :
    ∃ S : Finset V, S.Nonempty ∧
      IsUnit (principalSub L S).det ∧ ∀ i j, 0 ≤ (principalSub L S)⁻¹ i j := by
  obtain ⟨S, hSne, hmin⟩ := exists_minimalPosSupport_of_hasStrictPosWitness hw
  obtain ⟨hu, hnn⟩ := minimal_pos_support_inv_nonneg hmin
  exact ⟨S, hSne, hu, hnn⟩

/-- **Principal-Submatrix Inverse-Positivity Equivalence:** a matrix `L` has a nonempty principal
submatrix with a strict positive witness if and only if it has a nonempty principal submatrix
that is invertible with entrywise nonnegative inverse. -/
theorem exists_principal_inv_nonneg_iff_exists_principal_witness [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) :
    (∃ S : Finset V, S.Nonempty ∧
      IsUnit (principalSub L S).det ∧ ∀ i j, 0 ≤ (principalSub L S)⁻¹ i j) ↔
    (∃ S : Finset V, S.Nonempty ∧ HasStrictPosWitness (principalSub L S)) := by
  constructor
  · rintro ⟨S, hSne, hu, hnn⟩
    exact ⟨S, hSne, hasStrictPosWitness_of_inv_nonneg hu hnn⟩
  · rintro ⟨S, hSne, hw⟩
    have : Nonempty {i : V // i ∈ S} := hSne.to_subtype
    obtain ⟨T, hTne, hu, hnn⟩ := exists_principal_inv_nonneg_of_hasStrictPosWitness hw
    let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨S', hTne.map, ?_⟩
    have hboth : IsUnit (principalSub (principalSub L S) T).det ∧
        ∀ i j, 0 ≤ (principalSub (principalSub L S) T)⁻¹ i j := ⟨hu, hnn⟩
    rw [principalSub_nested_eq, isUnit_det_and_inv_nonneg_reindex] at hboth
    exact hboth

/-- **Hereditary-Family Equivalence:** for any class `P` of finite square real matrices closed
under taking nonempty principal submatrices, `P` contains a matrix with a strict positive witness
if and only if `P` contains an invertible matrix with entrywise nonnegative inverse. -/
theorem exists_hereditary_inv_nonneg_iff_hasStrictPosWitness
    (P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop)
    (hclosed : ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
      (e : Fin S.card ≃ {i : Fin n // i ∈ S}),
      S.Nonempty → P n L → P S.card ((principalSub L S).submatrix e e)) :
    (∃ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ), 0 < n ∧ P n L ∧ HasStrictPosWitness L) ↔
    (∃ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ), 0 < n ∧ P n L ∧
      IsUnit L.det ∧ ∀ i j, 0 ≤ L⁻¹ i j) := by
  constructor
  · rintro ⟨n, L, hn, hP, hw⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    obtain ⟨S, hSne, hu, hnn⟩ := exists_principal_inv_nonneg_of_hasStrictPosWitness hw
    let e : Fin S.card ≃ {i : Fin n // i ∈ S} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    refine ⟨S.card, (principalSub L S).submatrix e e, hSne.card_pos,
      hclosed n L S e hSne hP, ?_⟩
    exact (isUnit_det_and_inv_nonneg_reindex (principalSub L S) e).mpr ⟨hu, hnn⟩
  · rintro ⟨n, L, hn, hP, hu, hnn⟩
    exact ⟨n, L, hn, hP, hasStrictPosWitness_of_inv_nonneg hu hnn⟩

/-- **Transpose Symmetry of Minimal Positive Supports:** `Lᵀ` has minimal positive support if and
only if `L` has minimal positive support. -/
theorem isMinimalPosSupport_transpose_iff [Fintype V] [DecidableEq V] (L : Matrix V V ℝ) :
    IsMinimalPosSupport Lᵀ ↔ IsMinimalPosSupport L := by
  have hfwd : ∀ M : Matrix V V ℝ, IsMinimalPosSupport M → IsMinimalPosSupport Mᵀ := by
    intro M hmin
    obtain ⟨hu, hnn⟩ := minimal_pos_support_inv_nonneg hmin
    have huT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hu
    have hnnT : ∀ i j, 0 ≤ (Mᵀ)⁻¹ i j := by
      have hinvT : (Mᵀ)⁻¹ = (M⁻¹)ᵀ := by
        have h1 : Mᵀ * (M⁻¹)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hu, Matrix.transpose_one]
        calc (Mᵀ)⁻¹ = (Mᵀ)⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (Mᵀ)⁻¹ * (Mᵀ * (M⁻¹)ᵀ) := by rw [h1]
          _ = ((Mᵀ)⁻¹ * Mᵀ) * (M⁻¹)ᵀ := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * (M⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ huT]
          _ = (M⁻¹)ᵀ := Matrix.one_mul _
      intro i j
      rw [hinvT, Matrix.transpose_apply]
      exact hnn j i
    refine ⟨hasStrictPosWitness_of_inv_nonneg huT hnnT, fun S hSne hSuniv hSw => ?_⟩
    have : Nonempty {i : V // i ∈ S} := hSne.to_subtype
    obtain ⟨T, hTne, huTsub, hnnTsub⟩ := exists_principal_inv_nonneg_of_hasStrictPosWitness hSw
    let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'ne : S'.Nonempty := hTne.map
    have hS'sub : S' ⊆ S := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.2
    have hS'univ : S' ≠ Finset.univ := fun h =>
      hSuniv (Finset.eq_univ_iff_forall.mpr fun x => hS'sub (h ▸ Finset.mem_univ x))
    have hS'inv : IsUnit (principalSub Mᵀ S').det ∧ ∀ i j, 0 ≤ (principalSub Mᵀ S')⁻¹ i j := by
      have hboth : IsUnit (principalSub (principalSub Mᵀ S) T).det ∧
          ∀ i j, 0 ≤ (principalSub (principalSub Mᵀ S) T)⁻¹ i j := ⟨huTsub, hnnTsub⟩
      rw [principalSub_nested_eq, isUnit_det_and_inv_nonneg_reindex] at hboth
      exact hboth
    have hMsub_u : IsUnit (principalSub M S').det := by
      simpa [principalSub_transpose, Matrix.det_transpose] using hS'inv.1
    have hMsub_nn : ∀ i j, 0 ≤ (principalSub M S')⁻¹ i j := by
      have hinvS : (principalSub M S')⁻¹ = ((principalSub Mᵀ S')⁻¹)ᵀ := by
        have h1 : principalSub M S' * ((principalSub Mᵀ S')⁻¹)ᵀ = 1 := by
          have hT : (principalSub Mᵀ S')⁻¹ * principalSub Mᵀ S' = 1 :=
            Matrix.nonsing_inv_mul _ hS'inv.1
          calc principalSub M S' * ((principalSub Mᵀ S')⁻¹)ᵀ
              = ((principalSub Mᵀ S')⁻¹ * principalSub Mᵀ S')ᵀ := by
                  rw [Matrix.transpose_mul, principalSub_transpose, Matrix.transpose_transpose]
            _ = 1 := by rw [hT, Matrix.transpose_one]
        calc (principalSub M S')⁻¹
            = (principalSub M S')⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (principalSub M S')⁻¹ * (principalSub M S' * ((principalSub Mᵀ S')⁻¹)ᵀ) := by
                rw [h1]
          _ = ((principalSub M S')⁻¹ * principalSub M S') * ((principalSub Mᵀ S')⁻¹)ᵀ :=
                (Matrix.mul_assoc _ _ _).symm
          _ = 1 * ((principalSub Mᵀ S')⁻¹)ᵀ := by rw [Matrix.nonsing_inv_mul _ hMsub_u]
          _ = ((principalSub Mᵀ S')⁻¹)ᵀ := Matrix.one_mul _
      intro i j
      rw [hinvS, Matrix.transpose_apply]
      exact hS'inv.2 j i
    exact hmin.2 S' hS'ne hS'univ (hasStrictPosWitness_of_inv_nonneg hMsub_u hMsub_nn)
  exact ⟨fun h => by simpa [Matrix.transpose_transpose] using hfwd Lᵀ h, hfwd L⟩

end PrincipalSupport

/-! ## Section 2: Bilateral Dominance Elimination & Modular Adjugate Strict Positivity -/

section DominanceAndModularAdjugate

variable {V : Type*}

/-- **Column-Dominance Elimination:** if column `y` dominates column `x` (`x ≠ y`) on every row
`i ≠ x`, then shifting mass from `x` to `y` preserves strict positivity on `V \ {x}`, so `L`
cannot have minimal positive support. -/
theorem col_dominance_reduction_minimal_support [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    {x y : V} (hxy : x ≠ y) (hdom : ∀ i : V, i ≠ x → L i x ≤ L i y) :
    ¬ IsMinimalPosSupport L := by
  intro hmin
  obtain ⟨w, hw0, hwpos⟩ := hmin.1
  let S : Finset V := Finset.univ.erase x
  have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hSne : S.Nonempty := ⟨y, hyS⟩
  have hSuniv : S ≠ Finset.univ := fun heq => by
    have hmem : x ∈ S := heq ▸ Finset.mem_univ x
    exact (Finset.mem_erase.mp hmem).1 rfl
  refine hmin.2 S hSne hSuniv ?_
  let wS : {i : V // i ∈ S} → ℝ := fun i => if i.1 = y then w y + w x else w i.1
  refine ⟨wS, fun i => ?_, fun i => ?_⟩
  · dsimp only [wS]
    split_ifs
    · exact add_nonneg (hw0 y) (hw0 x)
    · exact hw0 i.1
  · have hix : i.1 ≠ x := (Finset.mem_erase.mp i.2).1
    have hsum : (principalSub L S *ᵥ wS) i =
        (L *ᵥ w) i.1 + (L i.1 y - L i.1 x) * w x := by
      simp only [Matrix.mulVec, dotProduct, principalSub_apply]
      rw [Finset.univ_eq_attach, Finset.sum_attach S
        (fun j => L i.1 j * (if j = y then w y + w x else w j))]
      have hsplit : ∑ j ∈ S, L i.1 j * (if j = y then w y + w x else w j) =
          (∑ j ∈ S, L i.1 j * w j) + L i.1 y * w x := by
        have hrewrite : ∀ j ∈ S,
            L i.1 j * (if j = y then w y + w x else w j) =
              L i.1 j * w j + (if j = y then L i.1 y * w x else 0) := by
          intro j _
          split_ifs with hj
          · subst hj; ring
          · ring
        rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib,
          Finset.sum_ite_eq' S y (fun _ => L i.1 y * w x)]
        simp only [hyS, ↓reduceIte]
      have hfull : ∑ j : V, L i.1 j * w j = (∑ j ∈ S, L i.1 j * w j) + L i.1 x * w x := by
        rw [← Finset.sum_erase_add Finset.univ (fun j => L i.1 j * w j) (Finset.mem_univ x)]
      linarith
    rw [hsum]
    have hgain : 0 ≤ (L i.1 y - L i.1 x) * w x :=
      mul_nonneg (sub_nonneg.mpr (hdom i.1 hix)) (hw0 x)
    linarith [hwpos i.1]

/-- **Row-Dominance Elimination:** dual to `col_dominance_reduction_minimal_support` via
`isMinimalPosSupport_transpose_iff`. -/
theorem row_dominance_reduction_minimal_support [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    {x y : V} (hxy : x ≠ y) (hdom : ∀ j : V, j ≠ x → L x j ≤ L y j) :
    ¬ IsMinimalPosSupport L := by
  intro hmin
  exact col_dominance_reduction_minimal_support (L := Lᵀ) hxy hdom
    ((isMinimalPosSupport_transpose_iff L).mpr hmin)

/-- **Bilateral Dominance Exclusion:** in any minimal positive support `L`, no column dominates
another off its index and no row dominates another off its index. -/
theorem dominance_reduction_minimal_support [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport L) {x y : V} (hxy : x ≠ y) :
    (∃ i : V, i ≠ x ∧ L i y < L i x) ∧ (∃ j : V, j ≠ x ∧ L y j < L x j) := by
  constructor
  · by_contra hall
    push Not at hall
    exact col_dominance_reduction_minimal_support hxy hall hmin
  · by_contra hall
    push Not at hall
    exact row_dominance_reduction_minimal_support hxy hall hmin

/-- **Bilateral Antichain Corollary:** for any zero-diagonal nonnegative matrix `A` and `q ≥ 0`,
if `L = 1 + q • A - allOnes` has minimal positive support, then both the columns and the rows
of `A` are pairwise incomparable (form inclusion antichains when `A` is `{0, 1}`-valued). -/
theorem bilateral_antichain_of_minimal_support [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    {q : ℝ} (hq : 0 ≤ q) (hdiag : ∀ i, A i i = 0)
    (hmin : IsMinimalPosSupport ((1 : Matrix V V ℝ) + q • A - allOnes))
    {x y : V} (hxy : x ≠ y) :
    (∃ i : V, A i y < A i x) ∧ (∃ j : V, A y j < A x j) := by
  obtain ⟨⟨i, hix, hcol⟩, ⟨j, hjx, hrow⟩⟩ := dominance_reduction_minimal_support hmin hxy
  constructor
  · refine ⟨i, ?_⟩
    by_cases hiy : i = y
    · subst hiy
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        allOnes_apply, smul_eq_mul, ↓reduceIte, hdiag i, mul_zero, add_zero, sub_self,
        hxy.symm, zero_add] at hcol
      have hpos : 0 < q * A i x := by linarith
      have hAx : 0 < A i x := pos_of_mul_pos_right hpos hq
      rw [hdiag i]
      exact hAx
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        allOnes_apply, smul_eq_mul, hiy, hix, ↓reduceIte, zero_add] at hcol
      have hmul : q * A i y < q * A i x := by linarith
      exact lt_of_mul_lt_mul_left hmul hq
  · refine ⟨j, ?_⟩
    by_cases hjy : j = y
    · subst hjy
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        allOnes_apply, smul_eq_mul, ↓reduceIte, hdiag j, mul_zero, add_zero, sub_self,
        hxy, zero_add] at hrow
      have hpos : 0 < q * A x j := by linarith
      have hAx : 0 < A x j := pos_of_mul_pos_right hpos hq
      rw [hdiag j]
      exact hAx
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        allOnes_apply, smul_eq_mul, Ne.symm hjy, Ne.symm hjx, ↓reduceIte,
        zero_add] at hrow
      have hmul : q * A y j < q * A x j := by linarith
      exact lt_of_mul_lt_mul_left hmul hq

/-- Exact determinant of `1 - allOnes` over any commutative ring `R`: `det (I - J) = 1 - |V|`. -/
theorem det_one_sub_allOnes [Fintype V] [DecidableEq V] {R : Type*} [CommRing R] :
    ((1 : Matrix V V R) - allOnes).det = 1 - (Fintype.card V : R) := by
  let U : Matrix V (Fin 1) R := Matrix.of fun _ _ => (-1 : R)
  let W : Matrix (Fin 1) V R := Matrix.of fun _ _ => (1 : R)
  have hUW : (1 : Matrix V V R) - allOnes = 1 + U * W := by
    ext i j
    simp [U, W, Matrix.mul_apply, allOnes, sub_eq_add_neg]
  rw [hUW, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp [U, W, Matrix.mul_apply, sub_eq_add_neg]

/-- Exact adjugate of `1 - allOnes` over `ℤ`: `adj (I - J) = (1 - |V|) • I + J`, whose
diagonal entries are `2 - |V|` and off-diagonal entries are `1`. -/
theorem adjugate_one_sub_allOnes [Fintype V] [DecidableEq V] :
    ((1 : Matrix V V ℤ) - allOnes).adjugate =
      (1 - (Fintype.card V : ℤ)) • (1 : Matrix V V ℤ) + allOnes := by
  let M : Matrix V V ℤ := (1 : Matrix V V ℤ) - allOnes
  let K : Matrix V V ℤ := (1 - (Fintype.card V : ℤ)) • (1 : Matrix V V ℤ) + allOnes
  have hdet : M.det = 1 - (Fintype.card V : ℤ) := det_one_sub_allOnes
  by_cases hcard : Fintype.card V ≤ 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have h1 : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨i, fun y => Subsingleton.elim y i⟩
    have hadj : M.adjugate i i = 1 := by
      rw [Matrix.adjugate_apply]
      have hupd : M.updateRow i (Pi.single i (1 : ℤ)) = (1 : Matrix V V ℤ) := by
        ext a b
        have ha : a = i := Subsingleton.elim a i
        have hb : b = i := Subsingleton.elim b i
        subst ha hb
        simp
      rw [hupd, Matrix.det_one]
    change M.adjugate i i = K i i
    rw [hadj]
    simp [K, h1]
  · have hdet_ne : M.det ≠ 0 := by
      rw [hdet]
      omega
    have hMK : M * K = M.det • (1 : Matrix V V ℤ) := by
      ext i j
      simp only [M, K, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, allOnes_apply, smul_eq_mul, hdet]
      have hsum : ∑ k : V, ((if i = k then (1 : ℤ) else 0) - 1) *
          ((1 - (Fintype.card V : ℤ)) * (if k = j then 1 else 0) + 1) =
          (if i = j then 1 - (Fintype.card V : ℤ) else 0) := by
        have hexp : ∀ k : V,
            ((if i = k then (1 : ℤ) else 0) - 1) *
              ((1 - (Fintype.card V : ℤ)) * (if k = j then 1 else 0) + 1) =
            (if i = k then (1 - (Fintype.card V : ℤ)) * (if k = j then 1 else 0) else 0) +
            (if i = k then (1 : ℤ) else 0) -
            (1 - (Fintype.card V : ℤ)) * (if k = j then 1 else 0) - 1 := by
          intro k
          split_ifs <;> ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : ∑ k : V, (if i = k then (1 - (Fintype.card V : ℤ)) * (if k = j then (1 : ℤ) else 0) else 0) =
            (1 - (Fintype.card V : ℤ)) * (if i = j then 1 else 0) := by
          rw [Finset.sum_ite_eq Finset.univ i]
          simp
        have h2 : ∑ k : V, (if i = k then (1 : ℤ) else 0) = 1 := by
          rw [Finset.sum_ite_eq Finset.univ i]
          simp
        have h3 : ∑ k : V, (1 - (Fintype.card V : ℤ)) * (if k = j then (1 : ℤ) else 0) =
            1 - (Fintype.card V : ℤ) := by
          rw [← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ j]
          simp
        have h4 : ∑ _k : V, (1 : ℤ) = (Fintype.card V : ℤ) := by simp
        rw [h1, h2, h3, h4]
        split_ifs <;> ring
      rw [hsum]
      split_ifs <;> ring
    have hmul_eq : M.det • M.adjugate = M.det • K := by
      calc M.det • M.adjugate
          = (M.adjugate * M) * M.adjugate := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = M.adjugate * (M * M.adjugate) := Matrix.mul_assoc _ _ _
        _ = M.adjugate * (M * K) := by rw [Matrix.mul_adjugate, hMK]
        _ = (M.adjugate * M) * K := (Matrix.mul_assoc _ _ _).symm
        _ = M.det • K := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    have hij := congrFun (congrFun hmul_eq i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    exact mul_left_cancel₀ hdet_ne hij

/-- **Modular Adjugate Congruence:** for every integer matrix `A`, integer `q`, and
`N = 1 + q • A - allOnes`, `N.adjugate ≡ (1 - |V|) • I + J (mod q)`. In particular,
`N.adjugate i j ≡ 2 - |V| [ZMOD q]` on the diagonal and `N.adjugate i j ≡ 1 [ZMOD q]`
off the diagonal. -/
theorem rankOne_shift_adjugate_mod [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (q : ℤ) (i j : V) :
    ((1 : Matrix V V ℤ) + q • A - allOnes).adjugate i j ≡
      (if i = j then 2 - (Fintype.card V : ℤ) else 1) [ZMOD q] := by
  let N : Matrix V V ℤ := (1 : Matrix V V ℤ) + q • A - allOnes
  let M : Matrix V V ℤ := (1 : Matrix V V ℤ) - allOnes
  let φ : ℤ →+* ZMod q.natAbs := Int.castRingHom (ZMod q.natAbs)
  have hNM_map : N.map φ = M.map φ := by
    ext a b
    simp only [N, M, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_add, map_mul]
    have hq0 : φ q = 0 := by
      change (q : ZMod q.natAbs) = 0
      exact ZMod.intCast_zmod_eq_zero_iff_dvd q q.natAbs |>.mpr (Int.natAbs_dvd.mpr dvd_rfl)
    rw [hq0, zero_mul, add_zero]
  have hadj_map : N.adjugate.map φ = M.adjugate.map φ := by
    change φ.mapMatrix N.adjugate = φ.mapMatrix M.adjugate
    rw [RingHom.map_adjugate, RingHom.map_adjugate]
    exact congrArg Matrix.adjugate hNM_map
  have hij_zmod : (N.adjugate i j : ZMod q.natAbs) = (M.adjugate i j : ZMod q.natAbs) :=
    congrFun (congrFun hadj_map i) j
  have hmod_nat : N.adjugate i j ≡ M.adjugate i j [ZMOD (q.natAbs : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp hij_zmod
  have hmod : N.adjugate i j ≡ M.adjugate i j [ZMOD q] := by
    rw [Int.modEq_iff_dvd] at hmod_nat ⊢
    exact Int.natAbs_dvd.mp hmod_nat
  have hMij : M.adjugate i j = if i = j then 2 - (Fintype.card V : ℤ) else 1 := by
    rw [adjugate_one_sub_allOnes]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes_apply, smul_eq_mul]
    split_ifs <;> ring
  rwa [hMij] at hmod

/-- **Strict Off-Diagonal Inverse Positivity:** for any integer matrix `A` and `2 ≤ q`, if the
real cast `N_R` of `1 + q • A - allOnes` is invertible with entrywise nonnegative inverse
`N_R⁻¹ ≥ 0`, then every off-diagonal entry of `N_R⁻¹` is STRICTLY positive (`0 < N_R⁻¹ i j`). -/
theorem strict_offdiag_pos_of_mod_q [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {q : ℤ} (hq : 2 ≤ q)
    (hu : IsUnit (((1 : Matrix V V ℤ) + q • A - allOnes).map (Int.cast : ℤ → ℝ)).det)
    (hnn : ∀ i j : V, 0 ≤ (((1 : Matrix V V ℤ) + q • A - allOnes).map (Int.cast : ℤ → ℝ))⁻¹ i j)
    {i j : V} (hij : i ≠ j) :
    0 < (((1 : Matrix V V ℤ) + q • A - allOnes).map (Int.cast : ℤ → ℝ))⁻¹ i j := by
  let N : Matrix V V ℤ := (1 : Matrix V V ℤ) + q • A - allOnes
  let NR : Matrix V V ℝ := N.map (Int.cast : ℤ → ℝ)
  refine lt_of_le_of_ne (hnn i j) (Ne.symm fun hzero => ?_)
  have hdet_ne : NR.det ≠ 0 := isUnit_iff_ne_zero.mp hu
  have hinv_formula : NR⁻¹ = (NR.det)⁻¹ • NR.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hadjR_zero : NR.adjugate i j = 0 := by
    have hij_eq := congrFun (congrFun hinv_formula i) j
    rw [hzero, Matrix.smul_apply, smul_eq_mul] at hij_eq
    rcases mul_eq_zero.mp hij_eq.symm with hinv0 | hadj0
    · exact absurd (inv_eq_zero.mp hinv0) hdet_ne
    · exact hadj0
  have hadj_cast : NR.adjugate = N.adjugate.map (Int.cast : ℤ → ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix N).adjugate = (Int.castRingHom ℝ).mapMatrix N.adjugate
    exact (RingHom.map_adjugate (Int.castRingHom ℝ) N).symm
  have hadjZ_zero : N.adjugate i j = 0 := by
    rw [hadj_cast, Matrix.map_apply] at hadjR_zero
    exact Int.cast_eq_zero.mp hadjR_zero
  have hmod := rankOne_shift_adjugate_mod A q i j
  rw [hadjZ_zero] at hmod
  simp only [hij, ↓reduceIte] at hmod
  rw [Int.modEq_iff_dvd, sub_zero] at hmod
  have hle : q ≤ 1 := Int.le_of_dvd zero_lt_one hmod
  omega

end DominanceAndModularAdjugate

/-! ## Section 3: Exact Matrix-Loss Contraction, Geometric Inverse Series, & Entry-Critical Trace Bound -/

section MatrixLossContraction

variable {V : Type*}

/-- Power comparison bound: for nonnegative `K` and strictly positive `x > 0` with `cwUpper K x ≤ r`,
`(K ^ k) *ᵥ x ≤ r ^ k • x` entrywise for all `k`. -/
private lemma pow_mulVec_le_of_cwUpper [Fintype V] [DecidableEq V] [Nonempty V]
    {K : Matrix V V ℝ} (hK : SpectralPerron.IsNonneg K)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) (k : ℕ) (i : V) :
    ((K ^ k) *ᵥ x) i ≤ (SpectralPerron.cwUpper K x) ^ k * x i := by
  set r : ℝ := SpectralPerron.cwUpper K x
  have hr_nn : 0 ≤ r := SpectralPerron.cwUpper_nonneg hK hx
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hstep : (K *ᵥ ((K ^ k) *ᵥ x)) i ≤ (K *ᵥ (r ^ k • x)) i :=
      hK.mulVec_mono (fun j => ih j) i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hstep
    have hKx : (K *ᵥ x) i ≤ r * x i := SpectralPerron.mulVec_le_cwUpper_mul K hx i
    have hpow_nn : 0 ≤ r ^ k := pow_nonneg hr_nn k
    calc (K *ᵥ ((K ^ k) *ᵥ x)) i
        ≤ r ^ k * (K *ᵥ x) i := hstep
      _ ≤ r ^ k * (r * x i) := mul_le_mul_of_nonneg_left hKx hpow_nn
      _ = r ^ (k + 1) * x i := by rw [pow_succ']; ring

/-- **Geometric Inverse Series for Strict Contractions:** if `K ≥ 0` and `x > 0` satisfies
`cwUpper K x < 1`, then `∑' k, (K ^ k) i j` converges entrywise to a nonnegative matrix `Q`
satisfying `(1 - K) * Q = 1` and `Q * (1 - K) = 1`. -/
theorem geometric_series_inv_nonneg_of_cwUpper_lt_one [Fintype V] [DecidableEq V] [Nonempty V]
    {K : Matrix V V ℝ} (hK : SpectralPerron.IsNonneg K)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) (hlt : SpectralPerron.cwUpper K x < 1) :
    (∀ i j : V, Summable fun k : ℕ => (K ^ k) i j) ∧
    let Q : Matrix V V ℝ := Matrix.of fun i j => ∑' k : ℕ, (K ^ k) i j
    (∀ i j : V, 0 ≤ Q i j) ∧ (1 - K) * Q = 1 ∧ Q * (1 - K) = 1 := by
  set r : ℝ := SpectralPerron.cwUpper K x
  have hr0 : 0 ≤ r := SpectralPerron.cwUpper_nonneg hK hx
  let xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  let xmax : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  have hxmin_pos : 0 < xmin := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    change 0 < Finset.univ.inf' Finset.univ_nonempty x
    rw [hi₀]; exact hx i₀
  have hbound : ∀ (i j : V) (k : ℕ), (K ^ k) i j ≤ (xmax / xmin) * r ^ k := by
    intro i j k
    let ej : V → ℝ := Pi.single j (1 : ℝ)
    have hsingle : ∀ m : V, ej m ≤ (xmin⁻¹ • x) m := by
      intro m
      simp only [ej, Pi.smul_apply, smul_eq_mul]
      have hm : xmin ≤ x m := Finset.inf'_le x (Finset.mem_univ m)
      have h1 : 1 ≤ xmin⁻¹ * x m := by
        rw [← inv_mul_cancel₀ (ne_of_gt hxmin_pos)]
        exact mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (le_of_lt hxmin_pos))
      by_cases hmj : m = j
      · subst hmj; simpa using h1
      · simp only [Pi.single_eq_of_ne hmj]
        exact le_trans zero_le_one h1
    have h1 : (K ^ k) i j = ((K ^ k) *ᵥ ej) i := by
      simp [ej]
    have h2 : ((K ^ k) *ᵥ ej) i ≤ ((K ^ k) *ᵥ (xmin⁻¹ • x)) i :=
      (hK.pow k).mulVec_mono hsingle i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : ((K ^ k) *ᵥ x) i ≤ r ^ k * x i := pow_mulVec_le_of_cwUpper hK hx k i
    have h4 : x i ≤ xmax := Finset.le_sup' x (Finset.mem_univ i)
    have hpow_nn : 0 ≤ r ^ k := pow_nonneg hr0 k
    calc (K ^ k) i j
        ≤ xmin⁻¹ * ((K ^ k) *ᵥ x) i := h1 ▸ h2
      _ ≤ xmin⁻¹ * (r ^ k * x i) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (le_of_lt hxmin_pos))
      _ ≤ xmin⁻¹ * (r ^ k * xmax) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hpow_nn)
            (inv_nonneg.mpr (le_of_lt hxmin_pos))
      _ = (xmax / xmin) * r ^ k := by ring
  have hsum : ∀ i j : V, Summable fun k : ℕ => (K ^ k) i j := fun i j =>
    Summable.of_nonneg_of_le (fun k => hK.pow k i j) (hbound i j)
      ((summable_geometric_of_lt_one hr0 hlt).mul_left (xmax / xmin))
  let Q : Matrix V V ℝ := Matrix.of fun i j => ∑' k : ℕ, (K ^ k) i j
  have hQnn : ∀ i j : V, 0 ≤ Q i j := fun i j => tsum_nonneg fun k => hK.pow k i j
  have hleft : (1 - K) * Q = 1 := by
    ext i j
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    have hKQ : (K * Q) i j = ∑' k : ℕ, (K ^ (k + 1)) i j := by
      have hterm : HasSum (fun k : ℕ => ∑ m : V, K i m * (K ^ k) m j)
          (∑ m : V, K i m * Q m j) :=
        hasSum_sum fun m _ => ((hsum m j).hasSum).mul_left (K i m)
      have hshift : (fun k : ℕ => ∑ m : V, K i m * (K ^ k) m j) =
          (fun k : ℕ => (K ^ (k + 1)) i j) := by
        funext k
        rw [pow_succ', Matrix.mul_apply]
      rw [hshift] at hterm
      exact hterm.tsum_eq.symm
    have hsplit : Q i j = (K ^ 0) i j + ∑' k : ℕ, (K ^ (k + 1)) i j :=
      (hsum i j).tsum_eq_zero_add
    rw [pow_zero] at hsplit
    rw [hKQ]
    linarith
  have hright : Q * (1 - K) = 1 := by
    ext i j
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    have hQK : (Q * K) i j = ∑' k : ℕ, (K ^ (k + 1)) i j := by
      have hterm : HasSum (fun k : ℕ => ∑ m : V, (K ^ k) i m * K m j)
          (∑ m : V, Q i m * K m j) :=
        hasSum_sum fun m _ => ((hsum i m).hasSum).mul_right (K m j)
      have hshift : (fun k : ℕ => ∑ m : V, (K ^ k) i m * K m j) =
          (fun k : ℕ => (K ^ (k + 1)) i j) := by
        funext k
        rw [pow_succ, Matrix.mul_apply]
      rw [hshift] at hterm
      exact hterm.tsum_eq.symm
    have hsplit : Q i j = (K ^ 0) i j + ∑' k : ℕ, (K ^ (k + 1)) i j :=
      (hsum i j).tsum_eq_zero_add
    rw [pow_zero] at hsplit
    rw [hQK]
    linarith
  exact ⟨hsum, hQnn, hleft, hright⟩

/-- If `L` has inverse `B ≥ 0`, `D ≥ 0`, and `perronRoot (B * D) < 1`, then `L - D` is invertible
with entrywise nonnegative inverse `(L - D)⁻¹ = (∑' k, (B * D)^k) * B ≥ 0`. -/
theorem matrix_loss_inv_nonneg_of_perron_lt_one [Fintype V] [DecidableEq V] [Nonempty V]
    {L B D : Matrix V V ℝ} (hLB : L * B = 1) (hBL : B * L = 1)
    (hB : ∀ i j, 0 ≤ B i j) (hD : ∀ i j, 0 ≤ D i j)
    (hρ : SpectralPerron.perronRoot (B * D) < 1) :
    IsUnit (L - D).det ∧ ∀ i j : V, 0 ≤ (L - D)⁻¹ i j := by
  have hK : SpectralPerron.IsNonneg (B * D) :=
    SpectralPerron.IsNonneg.mul hB hD
  have hne : {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = SpectralPerron.cwUpper (B * D) x}.Nonempty :=
    ⟨SpectralPerron.cwUpper (B * D) (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩
  obtain ⟨r, ⟨x, hx, rfl⟩, hrlt⟩ := exists_lt_of_csInf_lt hne hρ
  obtain ⟨_, hQnn, hQleft, hQright⟩ := geometric_series_inv_nonneg_of_cwUpper_lt_one hK hx hrlt
  let Q : Matrix V V ℝ := Matrix.of fun i j => ∑' k : ℕ, ((B * D) ^ k) i j
  let S : Matrix V V ℝ := Q * B
  have hLD_S : (L - D) * S = 1 := by
    have hfact : L - D = L * (1 - B * D) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hLB, Matrix.one_mul]
    calc (L - D) * S
        = L * (1 - B * D) * (Q * B) := by rw [hfact]
      _ = L * ((1 - B * D) * Q) * B := by simp only [Matrix.mul_assoc]
      _ = L * 1 * B := by rw [hQleft]
      _ = L * B := by rw [Matrix.mul_one]
      _ = 1 := hLB
  have hS_LD : S * (L - D) = 1 := by
    calc S * (L - D)
        = Q * (B * (L - D)) := Matrix.mul_assoc _ _ _
      _ = Q * (1 - B * D) := by rw [Matrix.mul_sub, hBL]
      _ = 1 := hQright
  have hu : IsUnit (L - D).det := by
    have hdet1 : (L - D).det * S.det = 1 := by
      rw [← Matrix.det_mul, hLD_S, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet1)
  have hinv_eq : (L - D)⁻¹ = S := by
    calc (L - D)⁻¹ = (L - D)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (L - D)⁻¹ * ((L - D) * S) := by rw [hLD_S]
      _ = ((L - D)⁻¹ * (L - D)) * S := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * S := by rw [Matrix.nonsing_inv_mul _ hu]
      _ = S := Matrix.one_mul _
  refine ⟨hu, fun i j => ?_⟩
  rw [hinv_eq]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (hQnn i m) (hB m j)

/-- **Exact Matrix-Loss Contraction Law (Four-Way Equivalence):** for any invertible `L` with
inverse `B ≥ 0` and any nonnegative perturbation `D ≥ 0`, the following four properties are
equivalent:
1. `HasStrictPosWitness (L - D)`;
2. `L - D` is invertible with entrywise nonnegative inverse `(L - D)⁻¹ ≥ 0`;
3. There exists `z > 0` strictly contracted by `B * D` (`(B * D) *ᵥ z < z`);
4. `SpectralPerron.perronRoot (B * D) < 1`. -/
theorem exact_matrix_loss_iff_spectral_contraction [Fintype V] [DecidableEq V] [Nonempty V]
    {L B D : Matrix V V ℝ} (hLB : L * B = 1) (hBL : B * L = 1)
    (hB : ∀ i j, 0 ≤ B i j) (hD : ∀ i j, 0 ≤ D i j) :
    (HasStrictPosWitness (L - D) ↔ IsUnit (L - D).det ∧ ∀ i j, 0 ≤ (L - D)⁻¹ i j) ∧
    (HasStrictPosWitness (L - D) ↔
      ∃ z : V → ℝ, (∀ i, 0 < z i) ∧ ∀ i, ((B * D) *ᵥ z) i < z i) ∧
    (HasStrictPosWitness (L - D) ↔ SpectralPerron.perronRoot (B * D) < 1) := by
  have hK : SpectralPerron.IsNonneg (B * D) := SpectralPerron.IsNonneg.mul hB hD
  have h13 : HasStrictPosWitness (L - D) →
      ∃ z : V → ℝ, (∀ i, 0 < z i) ∧ ∀ i, ((B * D) *ᵥ z) i < z i := by
    rintro ⟨z, hz0, hzpos⟩
    let y : V → ℝ := (L - D) *ᵥ z
    have hBy_pos : ∀ i, 0 < (B *ᵥ y) i := fun i => by
      obtain ⟨j₀, hj₀⟩ := (inv_nonneg_row_pos hBL hB i).1
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hB i j) (le_of_lt (hzpos j)))
        ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hzpos j₀)⟩
    have hBy_eq : B *ᵥ y = z - (B * D) *ᵥ z := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hBL, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hlt : ∀ i, ((B * D) *ᵥ z) i < z i := fun i => by
      have hi := hBy_pos i
      rw [hBy_eq, Pi.sub_apply] at hi
      linarith
    have hz_pos : ∀ i, 0 < z i := fun i =>
      lt_of_le_of_lt (hK.mulVec_nonneg hz0 i) (hlt i)
    exact ⟨z, hz_pos, hlt⟩
  have h34 : (∃ z : V → ℝ, (∀ i, 0 < z i) ∧ ∀ i, ((B * D) *ᵥ z) i < z i) →
      SpectralPerron.perronRoot (B * D) < 1 := by
    rintro ⟨z, hzpos, hlt⟩
    have hcw : SpectralPerron.cwUpper (B * D) z < 1 := by
      rw [SpectralPerron.cwUpper, Finset.sup'_lt_iff]
      intro i _
      exact (div_lt_one (hzpos i)).mpr (hlt i)
    exact lt_of_le_of_lt (SpectralPerron.perronRoot_le_cwUpper hK hzpos) hcw
  have h42 : SpectralPerron.perronRoot (B * D) < 1 →
      IsUnit (L - D).det ∧ ∀ i j, 0 ≤ (L - D)⁻¹ i j :=
    matrix_loss_inv_nonneg_of_perron_lt_one hLB hBL hB hD
  have h21 : (IsUnit (L - D).det ∧ ∀ i j, 0 ≤ (L - D)⁻¹ i j) → HasStrictPosWitness (L - D) :=
    fun ⟨hu, hnn⟩ => hasStrictPosWitness_of_inv_nonneg hu hnn
  exact ⟨⟨fun h => h42 (h34 (h13 h)), h21⟩,
    ⟨h13, fun h => h21 (h42 (h34 h))⟩,
    ⟨fun h => h34 (h13 h), fun h => h21 (h42 h)⟩⟩

/-- **Exact Matrix-Loss Spectral Threshold:** `HasStrictPosWitness (L - D) ↔ perronRoot (B * D) < 1`. -/
theorem matrix_loss_iff_perron_lt_one [Fintype V] [DecidableEq V] [Nonempty V]
    {L B D : Matrix V V ℝ} (hLB : L * B = 1) (hBL : B * L = 1)
    (hB : ∀ i j, 0 ≤ B i j) (hD : ∀ i j, 0 ≤ D i j) :
    HasStrictPosWitness (L - D) ↔ SpectralPerron.perronRoot (B * D) < 1 :=
  (exact_matrix_loss_iff_spectral_contraction hLB hBL hB hD).2.2

/-- Explicit witness for rank-one / single-entry loss `D = t • Matrix.single i₀ j₀ 1`
when `t * B j₀ i₀ < 1`. -/
theorem rankOne_loss_witness [Fintype V] [DecidableEq V] {L B : Matrix V V ℝ}
    (hLB : L * B = 1) (hBL : B * L = 1) (hB : ∀ i j, 0 ≤ B i j)
    (i₀ j₀ : V) {t : ℝ} (ht : 0 ≤ t) (hlt : t * B j₀ i₀ < 1) :
    let u : V → ℝ := B *ᵥ fun _ => 1
    let c : ℝ := t * u j₀ / (1 - t * B j₀ i₀)
    let z : V → ℝ := fun k => u k + c * B k i₀
    (∀ k, 0 < z k) ∧ (L - t • Matrix.single i₀ j₀ (1 : ℝ)) *ᵥ z = fun _ => 1 := by
  let u : V → ℝ := B *ᵥ fun _ => 1
  let c : ℝ := t * u j₀ / (1 - t * B j₀ i₀)
  let z : V → ℝ := fun k => u k + c * B k i₀
  have hu_pos : ∀ k, 0 < u k := fun k => (inv_nonneg_row_pos hBL hB k).2
  have hden_pos : 0 < 1 - t * B j₀ i₀ := sub_pos.mpr hlt
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg ht (le_of_lt (hu_pos j₀))) (le_of_lt hden_pos)
  refine ⟨fun k => by have := hu_pos k; have := hB k i₀; nlinarith, ?_⟩
  ext k
  have hLz : (L *ᵥ z) k = 1 + c * (if k = i₀ then 1 else 0) := by
    have hdecomp : z = u + c • (B *ᵥ Pi.single i₀ (1 : ℝ)) := by
      ext m
      simp [z]
    rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hLu : (L *ᵥ u) k = 1 := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hLB, Matrix.one_mulVec]
    have hLBi : (L *ᵥ (B *ᵥ Pi.single i₀ (1 : ℝ))) k = if k = i₀ then 1 else 0 := by
      rw [Matrix.mulVec_mulVec, hLB, Matrix.one_mulVec, Pi.single_apply]
    rw [hLu, hLBi]
  have hDz : ((t • Matrix.single i₀ j₀ (1 : ℝ)) *ᵥ z) k = if k = i₀ then c else 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hk : k = i₀
    · rw [hk]
      have hsingle : ∑ m : V, t * (if i₀ = i₀ ∧ j₀ = m then (1 : ℝ) else 0) * z m = t * z j₀ := by
        rw [Finset.sum_eq_single j₀ (fun m _ hm => by simp [Ne.symm hm])
          (fun h => absurd (Finset.mem_univ j₀) h)]
        simp
      rw [hsingle]
      simp only [↓reduceIte]
      dsimp only [z, c]
      have hne : 1 - t * B j₀ i₀ ≠ 0 := ne_of_gt hden_pos
      field_simp [hne]
      ring
    · simp only [hk, ↓reduceIte]
      exact Finset.sum_eq_zero fun m _ => by simp [Ne.symm hk]
  rw [Matrix.sub_mulVec, Pi.sub_apply, hLz, hDz]
  split_ifs <;> ring

/-- Explicit nonnegative nonzero separating row `r = e_{j₀}ᵀ B` when `1 ≤ t * B j₀ i₀`. -/
theorem rankOne_loss_separating_row [Fintype V] [DecidableEq V] {L B : Matrix V V ℝ}
    (hBL : B * L = 1) (hB : ∀ i j, 0 ≤ B i j)
    (i₀ j₀ : V) {t : ℝ} (hge : 1 ≤ t * B j₀ i₀) :
    let r : V → ℝ := fun k => B j₀ k
    (∀ k, 0 ≤ r k) ∧ (∃ k, 0 < r k) ∧
      (∀ m, ((L - t • Matrix.single i₀ j₀ (1 : ℝ))ᵀ *ᵥ r) m ≤ 0) ∧
      ¬ HasStrictPosWitness (L - t • Matrix.single i₀ j₀ (1 : ℝ)) := by
  let r : V → ℝ := fun k => B j₀ k
  have hr_nn : ∀ k, 0 ≤ r k := fun k => hB j₀ k
  have hr_pos : ∃ k, 0 < r k := (inv_nonneg_row_pos hBL hB j₀).1
  have hsep : ∀ m, ((L - t • Matrix.single i₀ j₀ (1 : ℝ))ᵀ *ᵥ r) m ≤ 0 := by
    intro m
    have hcalc : ((L - t • Matrix.single i₀ j₀ (1 : ℝ))ᵀ *ᵥ r) m =
        if j₀ = m then 1 - t * B j₀ i₀ else 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, r]
      have h1 : ∑ k : V, (L k m - t * (if i₀ = k ∧ j₀ = m then (1 : ℝ) else 0)) * B j₀ k =
          (B * L) j₀ m - ∑ k : V, t * (if i₀ = k ∧ j₀ = m then (1 : ℝ) else 0) * B j₀ k := by
        simp only [sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply]
        congr 1
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [h1, hBL, Matrix.one_apply]
      by_cases hm : j₀ = m
      · rw [← hm]
        simp
      · simp [hm]
    rw [hcalc]
    split_ifs <;> linarith
  refine ⟨hr_nn, hr_pos, hsep, ?_⟩
  rintro ⟨z, hz0, hzpos⟩
  obtain ⟨k₀, hk₀⟩ := hr_pos
  have hpos_sum : 0 < ∑ k : V, r k * ((L - t • Matrix.single i₀ j₀ (1 : ℝ)) *ᵥ z) k :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hr_nn k) (le_of_lt (hzpos k)))
      ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (hzpos k₀)⟩
  have hswap : ∑ k : V, r k * ((L - t • Matrix.single i₀ j₀ (1 : ℝ)) *ᵥ z) k =
      ∑ m : V, ((L - t • Matrix.single i₀ j₀ (1 : ℝ))ᵀ *ᵥ r) m * z m := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have hnonpos : ∑ m : V, ((L - t • Matrix.single i₀ j₀ (1 : ℝ))ᵀ *ᵥ r) m * z m ≤ 0 :=
    Finset.sum_nonpos fun m _ => mul_nonpos_of_nonpos_of_nonneg (hsep m) (hz0 m)
  linarith

/-- **Exact Rank-One / Single-Entry Loss Threshold:** for invertible `L` with inverse `B ≥ 0`
and any `t ≥ 0`, `HasStrictPosWitness (L - t • Matrix.single i₀ j₀ 1) ↔ t * B j₀ i₀ < 1`. -/
theorem rankOne_loss_iff [Fintype V] [DecidableEq V] {L B : Matrix V V ℝ}
    (hLB : L * B = 1) (hBL : B * L = 1) (hB : ∀ i j, 0 ≤ B i j)
    (i₀ j₀ : V) {t : ℝ} (ht : 0 ≤ t) :
    HasStrictPosWitness (L - t • Matrix.single i₀ j₀ (1 : ℝ)) ↔ t * B j₀ i₀ < 1 := by
  constructor
  · intro hw
    by_contra hnot
    exact (rankOne_loss_separating_row hBL hB i₀ j₀ (le_of_not_gt hnot)).2.2.2 hw
  · intro hlt
    obtain ⟨hzpos, hLz⟩ := rankOne_loss_witness hLB hBL hB i₀ j₀ ht hlt
    exact ⟨_, fun k => le_of_lt (hzpos k), fun k => by rw [hLz]; norm_num⟩

/-- **Explicit Sherman–Morrison Inverse for Rank-One Loss:** when `t ≥ 0` and `t * B j₀ i₀ < 1`,
`S a b = B a b + (t / (1 - t * B j₀ i₀)) * B a i₀ * B j₀ b` is the exact entrywise nonnegative
two-sided inverse of `L - t • Matrix.single i₀ j₀ 1`. -/
theorem rankOne_loss_sherman_morrison_inv [Fintype V] [DecidableEq V] {L B : Matrix V V ℝ}
    (hLB : L * B = 1) (hBL : B * L = 1) (hB : ∀ i j, 0 ≤ B i j)
    (i₀ j₀ : V) {t : ℝ} (ht : 0 ≤ t) (hlt : t * B j₀ i₀ < 1) :
    let α : ℝ := t / (1 - t * B j₀ i₀)
    let S : Matrix V V ℝ := Matrix.of fun a b => B a b + α * B a i₀ * B j₀ b
    (∀ a b, 0 ≤ S a b) ∧
      (L - t • Matrix.single i₀ j₀ (1 : ℝ)) * S = 1 ∧
      S * (L - t • Matrix.single i₀ j₀ (1 : ℝ)) = 1 := by
  let α : ℝ := t / (1 - t * B j₀ i₀)
  let S : Matrix V V ℝ := Matrix.of fun a b => B a b + α * B a i₀ * B j₀ b
  have hden : 0 < 1 - t * B j₀ i₀ := sub_pos.mpr hlt
  have hα_nn : 0 ≤ α := div_nonneg ht (le_of_lt hden)
  have hα_id : α - t - t * α * B j₀ i₀ = 0 := by
    dsimp only [α]
    have hne : 1 - t * B j₀ i₀ ≠ 0 := ne_of_gt hden
    field_simp [hne]
    ring
  refine ⟨fun a b => add_nonneg (hB a b) (mul_nonneg (mul_nonneg hα_nn (hB a i₀)) (hB j₀ b)), ?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, Matrix.of_apply]
    have h1 : ∑ k : V, (L a k - t * (if i₀ = a ∧ j₀ = k then (1 : ℝ) else 0)) *
        (B k b + α * B k i₀ * B j₀ b) =
        (L * B) a b + α * (L * B) a i₀ * B j₀ b -
        (if i₀ = a then t * (B j₀ b + α * B j₀ i₀ * B j₀ b) else 0) := by
      have hexp : ∀ k : V, (L a k - t * (if i₀ = a ∧ j₀ = k then (1 : ℝ) else 0)) *
          (B k b + α * B k i₀ * B j₀ b) =
          L a k * B k b + α * (L a k * B k i₀) * B j₀ b -
          t * (if i₀ = a ∧ j₀ = k then (1 : ℝ) else 0) * (B k b + α * B k i₀ * B j₀ b) := by
        intro k; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hterm2 : ∑ k : V, α * (L a k * B k i₀) * B j₀ b = α * (L * B) a i₀ * B j₀ b := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.mul_apply]
      have hterm3 : ∑ k : V, t * (if i₀ = a ∧ j₀ = k then (1 : ℝ) else 0) *
          (B k b + α * B k i₀ * B j₀ b) =
          if i₀ = a then t * (B j₀ b + α * B j₀ i₀ * B j₀ b) else 0 := by
        by_cases ha : i₀ = a
        · simp only [ha, ↓reduceIte]
          rw [Finset.sum_eq_single j₀ (fun k _ hk => by simp [Ne.symm hk])
            (fun h => absurd (Finset.mem_univ j₀) h)]
          simp
        · simp only [ha, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ => by simp
      rw [hterm2, hterm3]
      rfl
    rw [h1, hLB, Matrix.one_apply, Matrix.one_apply]
    by_cases ha : a = i₀
    · rw [ha]
      simp only [↓reduceIte, mul_one]
      have hcancel : α * B j₀ b - t * (B j₀ b + α * B j₀ i₀ * B j₀ b) = 0 := by
        calc α * B j₀ b - t * (B j₀ b + α * B j₀ i₀ * B j₀ b)
            = (α - t - t * α * B j₀ i₀) * B j₀ b := by ring
          _ = 0 * B j₀ b := by rw [hα_id]
          _ = 0 := zero_mul _
      linarith
    · have ha' : i₀ ≠ a := Ne.symm ha
      simp [ha, ha']
  · ext a b
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, Matrix.of_apply]
    have h1 : ∑ k : V, (B a k + α * B a i₀ * B j₀ k) *
        (L k b - t * (if i₀ = k ∧ j₀ = b then (1 : ℝ) else 0)) =
        (B * L) a b + α * B a i₀ * (B * L) j₀ b -
        (if j₀ = b then t * (B a i₀ + α * B a i₀ * B j₀ i₀) else 0) := by
      have hexp : ∀ k : V, (B a k + α * B a i₀ * B j₀ k) *
          (L k b - t * (if i₀ = k ∧ j₀ = b then (1 : ℝ) else 0)) =
          B a k * L k b + α * B a i₀ * (B j₀ k * L k b) -
          (B a k + α * B a i₀ * B j₀ k) * (t * (if i₀ = k ∧ j₀ = b then (1 : ℝ) else 0)) := by
        intro k; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hterm2 : ∑ k : V, α * B a i₀ * (B j₀ k * L k b) = α * B a i₀ * (B * L) j₀ b := by
        rw [← Finset.mul_sum, Matrix.mul_apply]
      have hterm3 : ∑ k : V, (B a k + α * B a i₀ * B j₀ k) *
          (t * (if i₀ = k ∧ j₀ = b then (1 : ℝ) else 0)) =
          if j₀ = b then t * (B a i₀ + α * B a i₀ * B j₀ i₀) else 0 := by
        by_cases hb : j₀ = b
        · simp only [hb, ↓reduceIte]
          rw [Finset.sum_eq_single i₀ (fun k _ hk => by simp [Ne.symm hk])
            (fun h => absurd (Finset.mem_univ i₀) h)]
          simp; ring
        · simp only [hb, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ => by simp
      rw [hterm2, hterm3]
      rfl
    rw [h1, hBL, Matrix.one_apply, Matrix.one_apply]
    by_cases hb : j₀ = b
    · rw [← hb]
      simp only [↓reduceIte, mul_one]
      have hcancel : α * B a i₀ - t * (B a i₀ + α * B a i₀ * B j₀ i₀) = 0 := by
        calc α * B a i₀ - t * (B a i₀ + α * B a i₀ * B j₀ i₀)
            = (α - t - t * α * B j₀ i₀) * B a i₀ := by ring
          _ = 0 * B a i₀ := by rw [hα_id]
          _ = 0 := zero_mul _
      linarith
    · simp [hb]

/-- Exact trace identity for `L = 1 + q • A - allOnes` with right inverse `B`:
`q * tr (A * B) = |V| + ∑ i, (B *ᵥ 1) i - tr B`. -/
theorem rankOne_shift_trace_identity [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} {q : ℝ}
    (hLB : ((1 : Matrix V V ℝ) + q • A - allOnes) * B = 1) :
    q * (A * B).trace =
      (Fintype.card V : ℝ) + (∑ i : V, (B *ᵥ fun _ => 1) i) - B.trace := by
  have htr := congrArg Matrix.trace hLB
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one] at htr
  have hallB : (allOnes * B).trace = ∑ i : V, (B *ᵥ fun _ => 1) i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, allOnes_apply, one_mul,
      Matrix.mulVec, dotProduct, mul_one]
    exact Finset.sum_comm
  rw [hallB] at htr
  linarith

/-- **Entry-Critical Trace Bound:** if `L = 1 + q • A - allOnes` (`q ≥ 0`, `A ∈ {0, 1}^{V × V}`)
has entrywise nonnegative inverse `B` and is entry-critical on `A` (deleting any `1`-entry of `A`
destroys `HasStrictPosWitness`), then
`∑ i, ∑ j, A i j ≤ q * (A * B).trace = |V| + (∑ i, (B *ᵥ 1) i) - B.trace`. -/
theorem entry_critical_trace_bound [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hbin : ∀ i j : V, A i j = 0 ∨ A i j = 1)
    (hLB : ((1 : Matrix V V ℝ) + q • A - allOnes) * B = 1)
    (hBL : B * ((1 : Matrix V V ℝ) + q • A - allOnes) = 1)
    (hB : ∀ i j, 0 ≤ B i j)
    (hcrit : ∀ i j : V, A i j = 1 →
      ¬ HasStrictPosWitness (((1 : Matrix V V ℝ) + q • A - allOnes) - q • Matrix.single i j (1 : ℝ))) :
    (∑ i : V, ∑ j : V, A i j ≤ q * (A * B).trace) ∧
      q * (A * B).trace = (Fintype.card V : ℝ) + (∑ i : V, (B *ᵥ fun _ => 1) i) - B.trace := by
  refine ⟨?_, rankOne_shift_trace_identity hLB⟩
  have htr_expand : q * (A * B).trace = ∑ i : V, ∑ j : V, A i j * (q * B j i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htr_expand]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rcases hbin i j with h0 | h1
  · rw [h0, zero_mul]
  · have hge : 1 ≤ q * B j i := by
      have hiff := rankOne_loss_iff hLB hBL hB i j hq
      have hnotlt : ¬ q * B j i < 1 := fun hlt => hcrit i j h1 (hiff.mpr hlt)
      exact le_of_not_gt hnotlt
    rw [h1, one_mul]
    exact hge

/-- **Entry-Critical `2 n` Bound:** under the hypotheses of `entry_critical_trace_bound`, if
either `L *ᵥ 1 ≥ 1` or `Lᵀ *ᵥ 1 ≥ 1`, then `∑ i, ∑ j, A i j ≤ 2 * |V|`. -/
theorem entry_critical_two_n_bound [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hbin : ∀ i j : V, A i j = 0 ∨ A i j = 1)
    (hLB : ((1 : Matrix V V ℝ) + q • A - allOnes) * B = 1)
    (hBL : B * ((1 : Matrix V V ℝ) + q • A - allOnes) = 1)
    (hB : ∀ i j, 0 ≤ B i j)
    (hcrit : ∀ i j : V, A i j = 1 →
      ¬ HasStrictPosWitness (((1 : Matrix V V ℝ) + q • A - allOnes) - q • Matrix.single i j (1 : ℝ)))
    (hge1 : (∀ i : V, 1 ≤ (((1 : Matrix V V ℝ) + q • A - allOnes) *ᵥ fun _ => 1) i) ∨
      (∀ i : V, 1 ≤ (((1 : Matrix V V ℝ) + q • A - allOnes)ᵀ *ᵥ fun _ => 1) i)) :
    ∑ i : V, ∑ j : V, A i j ≤ 2 * (Fintype.card V : ℝ) := by
  let L : Matrix V V ℝ := (1 : Matrix V V ℝ) + q • A - allOnes
  obtain ⟨hle, hid⟩ := entry_critical_trace_bound hq hbin hLB hBL hB hcrit
  have htr_nn : 0 ≤ B.trace := Finset.sum_nonneg fun i _ => hB i i
  have hsum_le : ∑ i : V, (B *ᵥ fun _ => 1) i ≤ (Fintype.card V : ℝ) := by
    rcases hge1 with hrow | hcol
    · have hBle : ∀ i : V, (B *ᵥ fun _ => 1) i ≤ 1 := fun i => by
        have h1 : (B *ᵥ fun _ => 1) i ≤ (B *ᵥ (L *ᵥ fun _ => 1)) i :=
          SpectralPerron.IsNonneg.mulVec_mono hB hrow i
        rw [Matrix.mulVec_mulVec, hBL, Matrix.one_mulVec] at h1
        exact h1
      calc ∑ i : V, (B *ᵥ fun _ => 1) i
          ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ => hBle i
        _ = (Fintype.card V : ℝ) := by simp
    · have hBtle : ∀ i : V, (Bᵀ *ᵥ fun _ => 1) i ≤ 1 := fun i => by
        have h1 : (Bᵀ *ᵥ fun _ => 1) i ≤ (Bᵀ *ᵥ (Lᵀ *ᵥ fun _ => 1)) i :=
          SpectralPerron.IsNonneg.mulVec_mono (fun a b => hB b a) hcol i
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLB, Matrix.transpose_one,
          Matrix.one_mulVec] at h1
        exact h1
      have hswap : ∑ i : V, (B *ᵥ fun _ => 1) i = ∑ i : V, (Bᵀ *ᵥ fun _ => 1) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ i : V, (Bᵀ *ᵥ fun _ => 1) i
          ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ => hBtle i
        _ = (Fintype.card V : ℝ) := by simp
  linarith

end MatrixLossContraction

/-! ## Section 4: General Real Nonnegative LP Strong Duality & Weighted Shore Replacement Engine -/

section RealLPAndShoreReplacement

/-- Real covering feasibility: `z ≥ 0` and `A *ᵥ z ≥ b`. -/
def IsRealCover {R C : Type*} [Fintype C] (A : Matrix R C ℝ) (b : R → ℝ) (z : C → ℝ) : Prop :=
  (∀ j : C, 0 ≤ z j) ∧ ∀ r : R, b r ≤ ∑ j : C, A r j * z j

/-- Real packing feasibility: `lam ≥ 0` and `Aᵀ *ᵥ lam ≤ c`. -/
def IsRealPack {R C : Type*} [Fintype R] (A : Matrix R C ℝ) (c : C → ℝ) (lam : R → ℝ) : Prop :=
  (∀ r : R, 0 ≤ lam r) ∧ ∀ j : C, ∑ r : R, A r j * lam r ≤ c j

/-- Weak duality for arbitrary real nonnegative covering–packing LPs. -/
theorem real_lp_weak_duality {R C : Type*} [Fintype R] [Fintype C]
    {A : Matrix R C ℝ} {b : R → ℝ} {c : C → ℝ} {z : C → ℝ} {lam : R → ℝ}
    (hz : IsRealCover A b z) (hlam : IsRealPack A c lam) :
    ∑ r : R, b r * lam r ≤ ∑ j : C, c j * z j := by
  calc ∑ r : R, b r * lam r
      ≤ ∑ r : R, (∑ j : C, A r j * z j) * lam r :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hz.2 r) (hlam.1 r)
    _ = ∑ j : C, (∑ r : R, A r j * lam r) * z j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ∑ j : C, c j * z j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlam.2 j) (hz.1 j)

/-- Complementary slackness for optimal real covering–packing pairs. -/
theorem real_lp_complementary_slackness {R C : Type*} [Fintype R] [Fintype C]
    {A : Matrix R C ℝ} {b : R → ℝ} {c : C → ℝ} {z : C → ℝ} {lam : R → ℝ}
    (hz : IsRealCover A b z) (hlam : IsRealPack A c lam)
    (heq : ∑ r : R, b r * lam r = ∑ j : C, c j * z j) :
    (∀ r : R, 0 < lam r → ∑ j : C, A r j * z j = b r) ∧
      (∀ j : C, 0 < z j → ∑ r : R, A r j * lam r = c j) := by
  have h1 : ∑ r : R, b r * lam r ≤ ∑ r : R, (∑ j : C, A r j * z j) * lam r :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hz.2 r) (hlam.1 r)
  have hswap : ∑ r : R, (∑ j : C, A r j * z j) * lam r =
      ∑ j : C, (∑ r : R, A r j * lam r) * z j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
  have h2 : ∑ j : C, (∑ r : R, A r j * lam r) * z j ≤ ∑ j : C, c j * z j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlam.2 j) (hz.1 j)
  constructor
  · intro r hr
    have hsum0 : ∑ r' : R, ((∑ j : C, A r' j * z j) - b r') * lam r' = 0 := by
      have hsplit : ∑ r' : R, ((∑ j : C, A r' j * z j) - b r') * lam r' =
          (∑ r' : R, (∑ j : C, A r' j * z j) * lam r') - ∑ r' : R, b r' * lam r' := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ r' ∈ (Finset.univ : Finset R),
        0 ≤ ((∑ j : C, A r' j * z j) - b r') * lam r' := fun r' _ =>
      mul_nonneg (sub_nonneg.mpr (hz.2 r')) (hlam.1 r')
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hterm with hdiff | h0 <;> linarith
  · intro j hj
    have hsum0 : ∑ j' : C, (c j' - ∑ r : R, A r j' * lam r) * z j' = 0 := by
      have hsplit : ∑ j' : C, (c j' - ∑ r : R, A r j' * lam r) * z j' =
          (∑ j' : C, c j' * z j') - ∑ j' : C, (∑ r : R, A r j' * lam r) * z j' := by
        simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ j' ∈ (Finset.univ : Finset C),
        0 ≤ (c j' - ∑ r : R, A r j' * lam r) * z j' := fun j' _ =>
      mul_nonneg (sub_nonneg.mpr (hlam.2 j')) (hz.1 j')
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with hdiff | h0 <;> linarith

/-- **General Real Nonnegative Covering–Packing Strong LP Duality (with Attainment):**
for any finite nonnegative matrix `A : Matrix R C ℝ`, nonnegative demand vector `b ≥ 0`,
strictly positive cost vector `c > 0`, and covering feasibility `∀ r, 0 < b r → ∃ j, 0 < A r j`,
there exist an optimal primal cover `z*` and an optimal dual packing `lam*` achieving exact
strong duality `∑ j, c j * z* j = ∑ r, b r * lam* r`, and the primal infimum equals the dual
supremum. -/
theorem real_lp_covering_packing_duality {R C : Type*} [Fintype R] [Fintype C]
    {A : Matrix R C ℝ} (hA : ∀ r j, 0 ≤ A r j)
    {b : R → ℝ} (hb : ∀ r, 0 ≤ b r)
    {c : C → ℝ} (hc : ∀ j, 0 < c j)
    (hfeas : ∀ r : R, 0 < b r → ∃ j : C, 0 < A r j) :
    (∃ (zStar : C → ℝ) (lamStar : R → ℝ),
      IsRealCover A b zStar ∧ IsRealPack A c lamStar ∧
      ∑ j : C, c j * zStar j = ∑ r : R, b r * lamStar r) ∧
    sInf {s : ℝ | ∃ z : C → ℝ, IsRealCover A b z ∧ s = ∑ j : C, c j * z j} =
      sSup {s : ℝ | ∃ lam : R → ℝ, IsRealPack A c lam ∧ s = ∑ r : R, b r * lam r} := by
  have hex_pair : ∃ (zStar : C → ℝ) (lamStar : R → ℝ),
      IsRealCover A b zStar ∧ IsRealPack A c lamStar ∧
      ∑ j : C, c j * zStar j = ∑ r : R, b r * lamStar r := by
    by_cases hpos_ex : ∃ r : R, 0 < b r
    · obtain ⟨r₀, hr₀⟩ := hpos_ex
      obtain ⟨j₀, _⟩ := hfeas r₀ hr₀
      let Rpos := {r : R // 0 < b r}
      have : Nonempty Rpos := ⟨⟨r₀, hr₀⟩⟩
      have : Nonempty C := ⟨j₀⟩
      let A' : Rpos → C → ℝ := fun r j => A r.1 j / (b r.1 * c j)
      have hrow_pos : ∀ r : Rpos, 0 < ∑ j : C, A' r j := fun r => by
        obtain ⟨j₁, hj₁⟩ := hfeas r.1 r.2
        exact Finset.sum_pos'
          (fun j _ => div_nonneg (hA r.1 j) (mul_nonneg (le_of_lt r.2) (le_of_lt (hc j))))
          ⟨j₁, Finset.mem_univ j₁, div_pos hj₁ (mul_pos r.2 (hc j₁))⟩
      obtain ⟨x₀, y₀, hsaddle⟩ := DPCG.exists_saddle_point A'
      set v : ℝ := DPCG.rowMin A' x₀
      have hv_pos : 0 < v := by
        have hkap : 0 < DPCG.kappa A' := DPCG.kappa_pos_of_row_pos hrow_pos
        have hle : DPCG.kappa A' ≤ v := by
          rw [hsaddle]
          exact DPCG.rowMin_le_colMax A' DPCG.Simplex.uniform y₀
        exact lt_of_lt_of_le hkap hle
      have hsub_gen : ∀ (g : Rpos → ℝ),
          ∑ r : R, (if hr : 0 < b r then g ⟨r, hr⟩ else 0) = ∑ r : Rpos, g r := by
        intro g
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun r : R => 0 < b r))]
        · refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨r, hr⟩ _ => ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, rfl⟩)
            (fun r hr => by simp [(Finset.mem_filter.mp hr).2])
        · intro r _ hr
          have hnot : ¬ 0 < b r := fun hpos => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpos⟩)
          simp [hnot]
      let zStar : C → ℝ := fun j => v⁻¹ * x₀ j / c j
      let lamStar : R → ℝ := fun r => if hr : 0 < b r then v⁻¹ * y₀ ⟨r, hr⟩ / b r else 0
      refine ⟨zStar, lamStar, ?_, ?_, ?_⟩
      · refine ⟨fun j => div_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (x₀.nonneg j))
            (le_of_lt (hc j)), fun r => ?_⟩
        by_cases hr : 0 < b r
        · have hle : v ≤ DPCG.matVec A' x₀ ⟨r, hr⟩ := DPCG.rowMin_le A' x₀ ⟨r, hr⟩
          have hmv : DPCG.matVec A' x₀ ⟨r, hr⟩ = (b r)⁻¹ * v * ∑ j : C, A r j * zStar j := by
            simp only [DPCG.matVec, A', zStar, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hbr : b r ≠ 0 := ne_of_gt hr
            have hcj : c j ≠ 0 := ne_of_gt (hc j)
            have hv0 : v ≠ 0 := ne_of_gt hv_pos
            field_simp [hbr, hcj, hv0]
          rw [hmv] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (le_of_lt hr) (inv_nonneg.mpr (le_of_lt hv_pos)))
          have hL : b r * v⁻¹ * v = b r := by field_simp [ne_of_gt hv_pos]
          have hR : b r * v⁻¹ * ((b r)⁻¹ * v * ∑ j : C, A r j * zStar j) =
              ∑ j : C, A r j * zStar j := by
            field_simp [ne_of_gt hr, ne_of_gt hv_pos]
          linarith
        · have hb0 : b r = 0 := le_antisymm (le_of_not_gt hr) (hb r)
          rw [hb0]
          exact Finset.sum_nonneg fun j _ =>
            mul_nonneg (hA r j) (div_nonneg
              (mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (x₀.nonneg j)) (le_of_lt (hc j)))
      · refine ⟨fun r => ?_, fun j => ?_⟩
        · dsimp only [lamStar]
          split_ifs with hr
          · exact div_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (y₀.nonneg ⟨r, hr⟩))
              (le_of_lt hr)
          · exact le_rfl
        · have hcol_le : DPCG.matTVec A' y₀ j ≤ v := by
            rw [hsaddle]; exact DPCG.le_colMax A' y₀ j
          have hsum_eq : ∑ r : R, A r j * lamStar r = c j * v⁻¹ * DPCG.matTVec A' y₀ j := by
            have hrew : ∑ r : R, A r j * lamStar r =
                ∑ r : R, if hr : 0 < b r then A r j * (v⁻¹ * y₀ ⟨r, hr⟩ / b r) else 0 :=
              Finset.sum_congr rfl fun r _ => by dsimp only [lamStar]; split_ifs <;> simp
            rw [hrew, hsub_gen (fun r : Rpos => A r.1 j * (v⁻¹ * y₀ r / b r.1))]
            simp only [DPCG.matTVec, A', Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hbr : b r.1 ≠ 0 := ne_of_gt r.2
            have hcj : c j ≠ 0 := ne_of_gt (hc j)
            have hv0 : v ≠ 0 := ne_of_gt hv_pos
            field_simp [hbr, hcj, hv0]
          rw [hsum_eq]
          have hmul := mul_le_mul_of_nonneg_left hcol_le
            (mul_nonneg (le_of_lt (hc j)) (inv_nonneg.mpr (le_of_lt hv_pos)))
          have hR : c j * v⁻¹ * v = c j := by field_simp [ne_of_gt hv_pos]
          linarith
      · have hL : ∑ j : C, c j * zStar j = v⁻¹ := by
          have hterm : ∀ j : C, c j * zStar j = v⁻¹ * x₀ j := fun j => by
            dsimp only [zStar]
            field_simp [ne_of_gt (hc j)]
          simp_rw [hterm, ← Finset.mul_sum, x₀.sum_eq_one, mul_one]
        have hR : ∑ r : R, b r * lamStar r = v⁻¹ := by
          have hrew : ∑ r : R, b r * lamStar r =
              ∑ r : R, if hr : 0 < b r then v⁻¹ * y₀ ⟨r, hr⟩ else 0 :=
            Finset.sum_congr rfl fun r _ => by
              dsimp only [lamStar]
              split_ifs with hr
              · field_simp [ne_of_gt hr]
              · simp
          rw [hrew, hsub_gen (fun r : Rpos => v⁻¹ * y₀ r), ← Finset.mul_sum, y₀.sum_eq_one, mul_one]
        rw [hL, hR]
    · push Not at hpos_ex
      have hb0 : ∀ r : R, b r = 0 := fun r => le_antisymm (hpos_ex r) (hb r)
      refine ⟨fun _ => 0, fun _ => 0, ⟨fun _ => le_rfl, fun r => by simp [hb0 r]⟩,
        ⟨fun _ => le_rfl, fun j => by simpa using le_of_lt (hc j)⟩, by simp⟩
  obtain ⟨zStar, lamStar, hzStar, hlamStar, hval_eq⟩ := hex_pair
  refine ⟨⟨zStar, lamStar, hzStar, hlamStar, hval_eq⟩, ?_⟩
  let S_cov : Set ℝ := {s : ℝ | ∃ z : C → ℝ, IsRealCover A b z ∧ s = ∑ j : C, c j * z j}
  let S_pak : Set ℝ := {s : ℝ | ∃ lam : R → ℝ, IsRealPack A c lam ∧ s = ∑ r : R, b r * lam r}
  have hScov_ne : S_cov.Nonempty := ⟨∑ j : C, c j * zStar j, zStar, hzStar, rfl⟩
  have hSpak_ne : S_pak.Nonempty := ⟨∑ r : R, b r * lamStar r, lamStar, hlamStar, rfl⟩
  have hScov_bdd : BddBelow S_cov :=
    ⟨∑ r : R, b r * lamStar r, by rintro _ ⟨z, hz, rfl⟩; exact real_lp_weak_duality hz hlamStar⟩
  have hSpak_bdd : BddAbove S_pak :=
    ⟨∑ j : C, c j * zStar j, by rintro _ ⟨lam, hlam, rfl⟩; exact real_lp_weak_duality hzStar hlam⟩
  have hinf_eq : sInf S_cov = ∑ j : C, c j * zStar j := by
    apply le_antisymm
    · exact csInf_le hScov_bdd ⟨zStar, hzStar, rfl⟩
    · refine le_csInf hScov_ne ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hval_eq]
      exact real_lp_weak_duality hz hlamStar
  have hsup_eq : sSup S_pak = ∑ r : R, b r * lamStar r := by
    apply le_antisymm
    · refine csSup_le hSpak_ne ?_
      rintro _ ⟨lam, hlam, rfl⟩
      rw [← hval_eq]
      exact real_lp_weak_duality hzStar hlam
    · exact le_csSup hSpak_bdd ⟨lamStar, hlamStar, rfl⟩
  rw [hinf_eq, hsup_eq, hval_eq]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasible shore replacement vector `z` on `K`: nonnegative on `K` and satisfying
`M_{KK} z ≥ M_{KF} w_F` (where `F = Kᶜ`). -/
def IsReplacement (M : Matrix V V ℝ) (K : Finset V) (w z : V → ℝ) : Prop :=
  (∀ i ∈ K, 0 ≤ z i) ∧ ∀ i ∈ K, ∑ j ∈ Kᶜ, M i j * w j ≤ ∑ j ∈ K, M i j * z j

/-- Feasible dual packing vector `lam` on `K`: nonnegative on `K` and satisfying
`M_{KK}ᵀ lam ≤ 1`. -/
def IsShoreDualPacking (M : Matrix V V ℝ) (K : Finset V) (lam : V → ℝ) : Prop :=
  (∀ i ∈ K, 0 ≤ lam i) ∧ ∀ j ∈ K, ∑ i ∈ K, M i j * lam i ≤ 1

/-- Minimum shore replacement cost `inf {∑_{i ∈ K} z i : IsReplacement M K w z}`. -/
noncomputable def minReplacementCost (M : Matrix V V ℝ) (K : Finset V) (w : V → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ z : V → ℝ, IsReplacement M K w z ∧ s = ∑ i ∈ K, z i}

/-- Maximum shore dual packing value `sup {∑_{i ∈ K} lam i * (M_{KF} w_F)_i : IsShoreDualPacking M K lam}`. -/
noncomputable def maxShorePackingVal (M : Matrix V V ℝ) (K : Finset V) (w : V → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ lam : V → ℝ, IsShoreDualPacking M K lam ∧
    s = ∑ i ∈ K, lam i * ∑ j ∈ Kᶜ, M i j * w j}

/-- **Shore Replacement Reduction:** if `w ≥ 0` satisfies `M *ᵥ w > (∑ v, w v) • 1` and
`z` is a feasible replacement on `K` with `∑_{i ∈ K} z i ≤ ∑_{j ∈ Kᶜ} w j`, then
`w' = w|_K + z|_K` is nonnegative and strictly satisfies
`(principalSub M K *ᵥ w') i > ∑_{j ∈ K} w' j` for every `i ∈ K`, so
`HasStrictPosWitness (principalSub (M - allOnes) K)`. -/
theorem shore_replacement_reduces_support {M : Matrix V V ℝ} {K : Finset V} {w z : V → ℝ}
    (hw0 : ∀ i : V, 0 ≤ w i) (hwgt : ∀ i : V, ∑ j : V, w j < (M *ᵥ w) i)
    (hz : IsReplacement M K w z) (hcost : ∑ i ∈ K, z i ≤ ∑ j ∈ Kᶜ, w j) :
    let w' : {i : V // i ∈ K} → ℝ := fun i => w i.1 + z i.1
    (∀ i, 0 ≤ w' i) ∧
      (∀ i, ∑ j : {j : V // j ∈ K}, w' j < (principalSub M K *ᵥ w') i) ∧
      HasStrictPosWitness (principalSub (M - allOnes) K) := by
  let w' : {i : V // i ∈ K} → ℝ := fun i => w i.1 + z i.1
  have hw'0 : ∀ i, 0 ≤ w' i := fun i => add_nonneg (hw0 i.1) (hz.1 i.1 i.2)
  have hsum_w' : ∑ j : {j : V // j ∈ K}, w' j ≤ ∑ j : V, w j := by
    have h1 : ∑ j : {j : V // j ∈ K}, w' j = (∑ j ∈ K, w j) + ∑ j ∈ K, z j := by
      dsimp only [w']
      rw [Finset.univ_eq_attach, Finset.sum_attach K (fun j => w j + z j), Finset.sum_add_distrib]
    have h2 : ∑ j : V, w j = (∑ j ∈ K, w j) + ∑ j ∈ Kᶜ, w j :=
      (Finset.sum_add_sum_compl K w).symm
    linarith
  have hstrict : ∀ i : {i : V // i ∈ K},
      ∑ j : {j : V // j ∈ K}, w' j < (principalSub M K *ᵥ w') i := by
    intro i
    have hmv : (principalSub M K *ᵥ w') i =
        (∑ j ∈ K, M i.1 j * w j) + ∑ j ∈ K, M i.1 j * z j := by
      simp only [Matrix.mulVec, dotProduct, principalSub_apply, w']
      rw [Finset.univ_eq_attach, Finset.sum_attach K (fun j => M i.1 j * (w j + z j))]
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hMfull : (M *ᵥ w) i.1 =
        (∑ j ∈ K, M i.1 j * w j) + ∑ j ∈ Kᶜ, M i.1 j * w j := by
      simp only [Matrix.mulVec, dotProduct]
      exact (Finset.sum_add_sum_compl K (fun j => M i.1 j * w j)).symm
    have hrep := hz.2 i.1 i.2
    linarith [hwgt i.1]
  refine ⟨hw'0, hstrict, ?_⟩
  rw [principalSub_sub, principalSub_allOnes, hasStrictPosWitness_sub_allOnes_iff]
  exact ⟨w', hw'0, hstrict⟩

/-- **Exact Shore Replacement-LP Strong Duality (Core Engine #23):**
for any nonnegative matrix `M ≥ 0` with strictly positive diagonal on `K` (`∀ i ∈ K, 0 < M i i`)
and any `w` nonnegative on `Kᶜ`, there exist an optimal replacement `z*` and an optimal dual
packing `lam*` achieving exact equality, and `minReplacementCost M K w = maxShorePackingVal M K w`. -/
theorem shore_replacement_lp_duality {M : Matrix V V ℝ} {K : Finset V} {w : V → ℝ}
    (hM : ∀ i j : V, 0 ≤ M i j) (hdiag : ∀ i ∈ K, 0 < M i i)
    (hwF : ∀ j ∈ Kᶜ, 0 ≤ w j) :
    (∃ (zStar lamStar : V → ℝ),
      IsReplacement M K w zStar ∧ IsShoreDualPacking M K lamStar ∧
      ∑ i ∈ K, zStar i = ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j) ∧
    minReplacementCost M K w = maxShorePackingVal M K w := by
  let A : Matrix {i : V // i ∈ K} {i : V // i ∈ K} ℝ := principalSub M K
  let b : {i : V // i ∈ K} → ℝ := fun i => ∑ j ∈ Kᶜ, M i.1 j * w j
  let c : {i : V // i ∈ K} → ℝ := fun _ => 1
  have hA_nn : ∀ r j, 0 ≤ A r j := fun r j => hM r.1 j.1
  have hb_nn : ∀ r, 0 ≤ b r := fun r =>
    Finset.sum_nonneg fun j hj => mul_nonneg (hM r.1 j) (hwF j hj)
  have hc_pos : ∀ j, 0 < c j := fun _ => zero_lt_one
  have hfeas : ∀ r : {i : V // i ∈ K}, 0 < b r → ∃ j : {i : V // i ∈ K}, 0 < A r j :=
    fun r _ => ⟨r, hdiag r.1 r.2⟩
  obtain ⟨⟨zSub, lamSub, hzSub, hlamSub, heqSub⟩, _⟩ :=
    real_lp_covering_packing_duality hA_nn hb_nn hc_pos hfeas
  let zStar : V → ℝ := fun i => if hi : i ∈ K then zSub ⟨i, hi⟩ else 0
  let lamStar : V → ℝ := fun i => if hi : i ∈ K then lamSub ⟨i, hi⟩ else 0
  have hzStar : IsReplacement M K w zStar := by
    refine ⟨fun i hi => by simpa [zStar, hi] using hzSub.1 ⟨i, hi⟩, fun i hi => ?_⟩
    have h1 := hzSub.2 ⟨i, hi⟩
    have hsum : ∑ j : {j : V // j ∈ K}, A ⟨i, hi⟩ j * zSub j = ∑ j ∈ K, M i j * zStar j := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach K (fun j => M i j * zStar j)]
      refine Finset.sum_congr rfl fun j _ => by simp [A, zStar, j.2]
    rwa [hsum] at h1
  have hlamStar : IsShoreDualPacking M K lamStar := by
    refine ⟨fun i hi => by simpa [lamStar, hi] using hlamSub.1 ⟨i, hi⟩, fun j hj => ?_⟩
    have h1 := hlamSub.2 ⟨j, hj⟩
    have hsum : ∑ i : {i : V // i ∈ K}, A i ⟨j, hj⟩ * lamSub i = ∑ i ∈ K, M i j * lamStar i := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach K (fun i => M i j * lamStar i)]
      refine Finset.sum_congr rfl fun i _ => by simp [A, lamStar, i.2]
    rwa [hsum] at h1
  have hval_eq : ∑ i ∈ K, zStar i = ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j := by
    have hL : ∑ i ∈ K, zStar i = ∑ j : {j : V // j ∈ K}, c j * zSub j := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach K zStar]
      refine Finset.sum_congr rfl fun j _ => by simp [c, zStar, j.2]
    have hR : ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j =
        ∑ r : {i : V // i ∈ K}, b r * lamSub r := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach K (fun i => lamStar i * ∑ j ∈ Kᶜ, M i j * w j)]
      refine Finset.sum_congr rfl fun r _ => by simp [b, lamStar, r.2, mul_comm]
    rw [hL, hR, heqSub]
  have hweak : ∀ z lam : V → ℝ, IsReplacement M K w z → IsShoreDualPacking M K lam →
      ∑ i ∈ K, lam i * (∑ j ∈ Kᶜ, M i j * w j) ≤ ∑ i ∈ K, z i := by
    intro z lam hz hlam
    calc ∑ i ∈ K, lam i * (∑ j ∈ Kᶜ, M i j * w j)
        ≤ ∑ i ∈ K, lam i * (∑ j ∈ K, M i j * z j) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hz.2 i hi) (hlam.1 i hi)
      _ = ∑ j ∈ K, (∑ i ∈ K, M i j * lam i) * z j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j ∈ K, 1 * z j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlam.2 j hj) (hz.1 j hj)
      _ = ∑ j ∈ K, z j := by simp
  refine ⟨⟨zStar, lamStar, hzStar, hlamStar, hval_eq⟩, ?_⟩
  let S_rep : Set ℝ := {s : ℝ | ∃ z : V → ℝ, IsReplacement M K w z ∧ s = ∑ i ∈ K, z i}
  let S_pak : Set ℝ := {s : ℝ | ∃ lam : V → ℝ, IsShoreDualPacking M K lam ∧
    s = ∑ i ∈ K, lam i * ∑ j ∈ Kᶜ, M i j * w j}
  have hSrep_ne : S_rep.Nonempty := ⟨∑ i ∈ K, zStar i, zStar, hzStar, rfl⟩
  have hSpak_ne : S_pak.Nonempty :=
    ⟨∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j, lamStar, hlamStar, rfl⟩
  have hSrep_bdd : BddBelow S_rep :=
    ⟨∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j,
      by rintro _ ⟨z, hz, rfl⟩; exact hweak z lamStar hz hlamStar⟩
  have hSpak_bdd : BddAbove S_pak :=
    ⟨∑ i ∈ K, zStar i, by rintro _ ⟨lam, hlam, rfl⟩; exact hweak zStar lam hzStar hlam⟩
  have hinf : minReplacementCost M K w = ∑ i ∈ K, zStar i := by
    apply le_antisymm
    · exact csInf_le hSrep_bdd ⟨zStar, hzStar, rfl⟩
    · refine le_csInf hSrep_ne ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [hval_eq]
      exact hweak z lamStar hz hlamStar
  have hsup : maxShorePackingVal M K w = ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j := by
    apply le_antisymm
    · refine csSup_le hSpak_ne ?_
      rintro _ ⟨lam, hlam, rfl⟩
      rw [← hval_eq]
      exact hweak zStar lam hzStar hlam
    · exact le_csSup hSpak_bdd ⟨lamStar, hlamStar, rfl⟩
  rw [hinf, hsup, hval_eq]

/-- **Minimal-Support Reducible-Cut Obstruction:** if `M - allOnes` has minimal positive support
(with `M ≥ 0` and strictly positive diagonal) and `w ≥ 0` is any witness `M *ᵥ w > (∑ w) • 1`,
then for EVERY nonempty proper shore `K`, both the minimum replacement cost and the maximum
dual packing value strictly exceed the outside mass `∑ j ∈ Kᶜ, w j`. -/
theorem minimal_support_shore_packing_gt_outside_mass {M : Matrix V V ℝ}
    (hM : ∀ i j : V, 0 ≤ M i j) (hdiag : ∀ i : V, 0 < M i i)
    (hmin : IsMinimalPosSupport (M - allOnes))
    {w : V → ℝ} (hw0 : ∀ i : V, 0 ≤ w i) (hwgt : ∀ i : V, ∑ j : V, w j < (M *ᵥ w) i)
    {K : Finset V} (hKne : K.Nonempty) (hKuniv : K ≠ Finset.univ) :
    ∑ j ∈ Kᶜ, w j < minReplacementCost M K w ∧
    ∑ j ∈ Kᶜ, w j < maxShorePackingVal M K w ∧
    ∃ lam : V → ℝ, IsShoreDualPacking M K lam ∧
      ∑ j ∈ Kᶜ, w j < ∑ i ∈ K, lam i * ∑ j ∈ Kᶜ, M i j * w j := by
  obtain ⟨⟨zStar, lamStar, hzStar, hlamStar, hval_eq⟩, hdual_eq⟩ :=
    shore_replacement_lp_duality hM (fun i _ => hdiag i) (fun j _ => hw0 j)
  have hgt_z : ∑ j ∈ Kᶜ, w j < ∑ i ∈ K, zStar i := by
    by_contra hle
    have hred := (shore_replacement_reduces_support hw0 hwgt hzStar (le_of_not_gt hle)).2.2
    exact hmin.2 K hKne hKuniv hred
  have hmax_ge : ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j ≤ maxShorePackingVal M K w := by
    refine le_csSup ⟨∑ i ∈ K, zStar i, ?_⟩ ⟨lamStar, hlamStar, rfl⟩
    rintro _ ⟨lam, hlam, rfl⟩
    calc ∑ i ∈ K, lam i * ∑ j ∈ Kᶜ, M i j * w j
        ≤ ∑ i ∈ K, lam i * ∑ j ∈ K, M i j * zStar j :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hzStar.2 i hi) (hlam.1 i hi)
      _ = ∑ j ∈ K, (∑ i ∈ K, M i j * lam i) * zStar j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j ∈ K, 1 * zStar j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlam.2 j hj) (hzStar.1 j hj)
      _ = ∑ j ∈ K, zStar j := by simp
  have hgt_max : ∑ j ∈ Kᶜ, w j < maxShorePackingVal M K w := by linarith
  exact ⟨hdual_eq.symm ▸ hgt_max, hgt_max, lamStar, hlamStar, by linarith⟩

/-- **Column-Dominated Cut Obstruction:** in any minimal positive support of `M - allOnes`,
for every nonempty proper shore `K`, there exists an outside column `j ∈ Kᶜ` that is NOT
dominated on `K` by any single column `k ∈ K`. -/
theorem minimal_support_no_column_dominated_cut {M : Matrix V V ℝ}
    (hmin : IsMinimalPosSupport (M - allOnes))
    {K : Finset V} (hKne : K.Nonempty) (hKuniv : K ≠ Finset.univ) :
    ∃ j ∈ Kᶜ, ∀ k ∈ K, ∃ i ∈ K, M i k < M i j := by
  by_contra hall
  push Not at hall
  obtain ⟨w, hw0, hwgt⟩ := (hasStrictPosWitness_sub_allOnes_iff M).mp hmin.1
  have hdom : ∀ j : V, j ∈ Kᶜ → ∃ k : V, k ∈ K ∧ ∀ i ∈ K, M i j ≤ M i k := hall
  choose π hπ_mem hπ_le using hdom
  let z : V → ℝ := fun k => ∑ j ∈ Kᶜ, if h : j ∈ Kᶜ then (if π j h = k then w j else 0) else 0
  have hz_rep : IsReplacement M K w z := by
    refine ⟨fun k _ => Finset.sum_nonneg fun j hj => by
      simp only [hj, ↓reduceDIte]
      split_ifs
      · exact hw0 j
      · exact le_rfl, fun i hi => ?_⟩
    have hsum : ∑ k ∈ K, M i k * z k =
        ∑ j ∈ Kᶜ, if h : j ∈ Kᶜ then M i (π j h) * w j else 0 := by
      simp_rw [z, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hj, ↓reduceDIte]
      have hterm : ∑ k ∈ K, M i k * (if π j hj = k then w j else 0) =
          ∑ k ∈ K, if π j hj = k then M i k * w j else 0 :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hterm, Finset.sum_ite_eq K (π j hj) (fun k => M i k * w j)]
      simp only [hπ_mem j hj, ↓reduceIte]
    rw [hsum]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [hj, ↓reduceDIte]
    exact mul_le_mul_of_nonneg_right (hπ_le j hj i hi) (hw0 j)
  have hz_cost : ∑ k ∈ K, z k ≤ ∑ j ∈ Kᶜ, w j := by
    have heq : ∑ k ∈ K, z k = ∑ j ∈ Kᶜ, w j := by
      dsimp only [z]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hj, ↓reduceDIte, Finset.sum_ite_eq K (π j hj) (fun _ => w j), hπ_mem j hj,
        ↓reduceIte]
    exact le_of_eq heq
  exact hmin.2 K hKne hKuniv (shore_replacement_reduces_support hw0 hwgt hz_rep hz_cost).2.2

end RealLPAndShoreReplacement

/-! ## Section 5: General Primal–Dual Separator & `ℓ₁` Norm Gap Bounds -/

section PrimalDualSeparator

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Centered `ℓ₁` Oscillation Inequality:** for any zero-sum vector `d` (`∑ i, d i = 0`) and
any vector `β : V → ℝ` on a nonempty finite type,
`∑ i, d i * β i ≤ ((max_i β i - min_i β i) / 2) * ∑ i, |d i|`. -/
theorem centered_l1_dot_le (d β : V → ℝ) (hd : ∑ i : V, d i = 0) :
    ∑ i : V, d i * β i ≤
      ((Finset.univ.sup' Finset.univ_nonempty β - Finset.univ.inf' Finset.univ_nonempty β) / 2) *
        ∑ i : V, |d i| := by
  set Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty β
  set Mmin : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  set μ : ℝ := (Mmax + Mmin) / 2
  have hshift : ∑ i : V, d i * β i = ∑ i : V, d i * (β i - μ) := by
    have h0 : ∑ i : V, d i * μ = 0 := by rw [← Finset.sum_mul, hd, zero_mul]
    have hsub : ∑ i : V, d i * (β i - μ) = (∑ i : V, d i * β i) - ∑ i : V, d i * μ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hdev : ∀ i : V, |β i - μ| ≤ (Mmax - Mmin) / 2 := fun i => by
    have hhi : β i ≤ Mmax := Finset.le_sup' β (Finset.mem_univ i)
    have hlo : Mmin ≤ β i := Finset.inf'_le β (Finset.mem_univ i)
    rw [abs_le]
    constructor <;> dsimp only [μ] <;> linarith
  rw [hshift, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc d i * (β i - μ)
      ≤ |d i * (β i - μ)| := le_abs_self _
    _ = |d i| * |β i - μ| := abs_mul _ _
    _ ≤ |d i| * ((Mmax - Mmin) / 2) := mul_le_mul_of_nonneg_left (hdev i) (abs_nonneg _)
    _ = ((Mmax - Mmin) / 2) * |d i| := mul_comm _ _

/-- **General Primal–Dual Separator `ℓ₁` Gap Bound:**
if `L *ᵥ u = 1`, `Lᵀ *ᵥ v = 1`, `u ≥ 0`, `∑ u = ∑ v`, `∑ x = 1`, `a ≥ 0`, `b > 0`, and
`(a • (Lᵀ *ᵥ x) + b • (L *ᵥ x)) ≤ 0`, then
`a + b ≤ b * ((max_i (L *ᵥ x) i - min_i (L *ᵥ x) i) / 2) * ∑ i, |v i - u i|`,
equivalently `(a + b) / b ≤ ((max_i (L *ᵥ x) i - min_i (L *ᵥ x) i) / 2) * ∑ i, |v i - u i|`. -/
theorem separator_l1_gap_bound (L : Matrix V V ℝ) {u v x : V → ℝ} {a b : ℝ}
    (hu_eq : L *ᵥ u = fun _ => 1) (hv_eq : Lᵀ *ᵥ v = fun _ => 1)
    (hu_nn : ∀ i : V, 0 ≤ u i) (hsum_uv : ∑ i : V, u i = ∑ i : V, v i)
    (hx_sum : ∑ i : V, x i = 1) (hb : 0 < b)
    (hsep : ∀ i : V, a * (Lᵀ *ᵥ x) i + b * (L *ᵥ x) i ≤ 0) :
    let β : V → ℝ := L *ᵥ x
    let osc : ℝ := (Finset.univ.sup' Finset.univ_nonempty β -
      Finset.univ.inf' Finset.univ_nonempty β) / 2
    a + b ≤ b * osc * ∑ i : V, |v i - u i| ∧
      (a + b) / b ≤ osc * ∑ i : V, |v i - u i| := by
  let β : V → ℝ := L *ᵥ x
  have hvβ : ∑ i : V, v i * β i = 1 := by
    have hswap : ∑ i : V, v i * (L *ᵥ x) i = ∑ j : V, (Lᵀ *ᵥ v) j * x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hswap, hv_eq]
    simpa using hx_sum
  have huLtx : ∑ i : V, u i * (Lᵀ *ᵥ x) i = 1 := by
    have hswap : ∑ i : V, u i * (Lᵀ *ᵥ x) i = ∑ j : V, (L *ᵥ u) j * x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hswap, hu_eq]
    simpa using hx_sum
  have hpair : ∑ i : V, u i * (a * (Lᵀ *ᵥ x) i + b * β i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hu_nn i) (hsep i)
  have hpair_exp : ∑ i : V, u i * (a * (Lᵀ *ᵥ x) i + b * β i) =
      a * (∑ i : V, u i * (Lᵀ *ᵥ x) i) + b * (∑ i : V, u i * β i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  have hub_le : b * ∑ i : V, u i * β i ≤ -a := by
    rw [hpair_exp, huLtx, mul_one] at hpair
    linarith
  have hdiff_ge : a + b ≤ b * ∑ i : V, (v i - u i) * β i := by
    have hsplit : ∑ i : V, (v i - u i) * β i = (∑ i : V, v i * β i) - ∑ i : V, u i * β i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hvβ]
    linarith
  have hzero_sum : ∑ i : V, (v i - u i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_uv, sub_self]
  have hosc := centered_l1_dot_le (fun i => v i - u i) β hzero_sum
  have hmain : a + b ≤ b * (((Finset.univ.sup' Finset.univ_nonempty β -
      Finset.univ.inf' Finset.univ_nonempty β) / 2) * ∑ i : V, |v i - u i|) :=
    hdiff_ge.trans (mul_le_mul_of_nonneg_left hosc (le_of_lt hb))
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ hb]
  linarith

/-- Normalized (`b = 1`) form of `separator_l1_gap_bound`:
if `(a • (Lᵀ *ᵥ x) + L *ᵥ x) ≤ 0`, then
`a + 1 ≤ ((max_i (L *ᵥ x) i - min_i (L *ᵥ x) i) / 2) * ∑ i, |v i - u i|`. -/
theorem separator_l1_gap_bound_unit (L : Matrix V V ℝ) {u v x : V → ℝ} {a : ℝ}
    (hu_eq : L *ᵥ u = fun _ => 1) (hv_eq : Lᵀ *ᵥ v = fun _ => 1)
    (hu_nn : ∀ i : V, 0 ≤ u i) (hsum_uv : ∑ i : V, u i = ∑ i : V, v i)
    (hx_sum : ∑ i : V, x i = 1)
    (hsep : ∀ i : V, a * (Lᵀ *ᵥ x) i + (L *ᵥ x) i ≤ 0) :
    let β : V → ℝ := L *ᵥ x
    a + 1 ≤ ((Finset.univ.sup' Finset.univ_nonempty β -
      Finset.univ.inf' Finset.univ_nonempty β) / 2) * ∑ i : V, |v i - u i| := by
  have h := (separator_l1_gap_bound L hu_eq hv_eq hu_nn hsum_uv hx_sum zero_lt_one
    (fun i => by simpa using hsep i)).1
  simpa using h

/-- Dual (transpose) primal–dual separator `ℓ₁` gap bound using `v ≥ 0` and `a > 0`:
`a + b ≤ a * ((max_i (Lᵀ *ᵥ x) i - min_i (Lᵀ *ᵥ x) i) / 2) * ∑ i, |v i - u i|`. -/
theorem separator_l1_gap_bound_transpose (L : Matrix V V ℝ) {u v x : V → ℝ} {a b : ℝ}
    (hu_eq : L *ᵥ u = fun _ => 1) (hv_eq : Lᵀ *ᵥ v = fun _ => 1)
    (hv_nn : ∀ i : V, 0 ≤ v i) (hsum_uv : ∑ i : V, u i = ∑ i : V, v i)
    (hx_sum : ∑ i : V, x i = 1) (ha : 0 < a)
    (hsep : ∀ i : V, a * (Lᵀ *ᵥ x) i + b * (L *ᵥ x) i ≤ 0) :
    let γ : V → ℝ := Lᵀ *ᵥ x
    let osc : ℝ := (Finset.univ.sup' Finset.univ_nonempty γ -
      Finset.univ.inf' Finset.univ_nonempty γ) / 2
    a + b ≤ a * osc * ∑ i : V, |v i - u i| := by
  have h := (separator_l1_gap_bound Lᵀ hv_eq (by simpa [Matrix.transpose_transpose] using hu_eq)
    hv_nn hsum_uv.symm hx_sum ha (fun i => by
      simpa [Matrix.transpose_transpose, add_comm] using hsep i)).1
  have habs : ∑ i : V, |u i - v i| = ∑ i : V, |v i - u i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm (u i) (v i)
  rw [habs] at h
  linarith

/-- **Minimax-Coupled Primal–Dual Separator Theorem:**
if `L *ᵥ u = 1`, `Lᵀ *ᵥ v = 1`, `u ≥ 0`, `∑ u = ∑ v`, `b > 0`, and for every probability vector
`y : DPCG.Simplex V` the linear combination `P = a • L + b • Lᵀ` has a nonpositive coordinate
`∃ i, (P *ᵥ y) i ≤ 0`, then finite minimax supplies a probability vector `x : DPCG.Simplex V`
satisfying `(a • Lᵀ + b • L) *ᵥ x ≤ 0` and the exact `ℓ₁` separation bound
`a + b ≤ b * ((max_i (L *ᵥ x) i - min_i (L *ᵥ x) i) / 2) * ∑ i, |v i - u i|`. -/
theorem separator_l1_gap_of_nonpos_rowMin (L : Matrix V V ℝ) {u v : V → ℝ} {a b : ℝ}
    (hu_eq : L *ᵥ u = fun _ => 1) (hv_eq : Lᵀ *ᵥ v = fun _ => 1)
    (hu_nn : ∀ i : V, 0 ≤ u i) (hsum_uv : ∑ i : V, u i = ∑ i : V, v i) (hb : 0 < b)
    (hgame : ∀ y : DPCG.Simplex V, ∃ i : V, a * (L *ᵥ y) i + b * (Lᵀ *ᵥ y) i ≤ 0) :
    ∃ x : DPCG.Simplex V,
      (∀ i : V, a * (Lᵀ *ᵥ x) i + b * (L *ᵥ x) i ≤ 0) ∧
      let β : V → ℝ := L *ᵥ x
      a + b ≤ b * ((Finset.univ.sup' Finset.univ_nonempty β -
        Finset.univ.inf' Finset.univ_nonempty β) / 2) * ∑ i : V, |v i - u i| := by
  let P : V → V → ℝ := fun i j => a * L i j + b * L j i
  obtain ⟨y₀, x, hsaddle⟩ := DPCG.exists_saddle_point P
  have hcol_le : DPCG.colMax P x ≤ 0 := by
    rw [← hsaddle]
    obtain ⟨i₀, hi₀⟩ := hgame y₀
    have hmv : DPCG.matVec P y₀ i₀ = a * (L *ᵥ y₀) i₀ + b * (Lᵀ *ᵥ y₀) i₀ := by
      simp only [DPCG.matVec, P, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    exact le_trans (DPCG.rowMin_le P y₀ i₀) (hmv ▸ hi₀)
  have hsep : ∀ j : V, a * (Lᵀ *ᵥ x) j + b * (L *ᵥ x) j ≤ 0 := by
    intro j
    have hle := le_trans (DPCG.le_colMax P x j) hcol_le
    have hmt : DPCG.matTVec P x j = a * (Lᵀ *ᵥ x) j + b * (L *ᵥ x) j := by
      simp only [DPCG.matTVec, P, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    linarith
  exact ⟨x, hsep, (separator_l1_gap_bound L hu_eq hv_eq hu_nn hsum_uv x.sum_eq_one hb hsep).1⟩

end PrimalDualSeparator

end DATG.Core.SignedSupport
