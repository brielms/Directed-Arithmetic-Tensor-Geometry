/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SpectralPerron
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic

/-!
# DATG.Core.SpectralGap — Spectral Graph Theory, Expansion, & Non-Normal Singular-Value Inequalities

Maximum-generality spectral graph theory, expansion, and non-normal singular-value inequality
engine for Directed Arithmetic Tensor Geometry (DATG) — zero conjecture-specific specializations:

1. **Symmetric Spectral Bounds, Rayleigh Quotients, & Weyl Monotonicity:**
   - Eigenbasis decomposition helpers over `Matrix V V ℝ`, Cauchy–Schwarz, extreme eigenvalues
     `maxEig` / `minEig`, spectral norm `maxAbsEig`, and `singularVal1`.
   - Rayleigh quotient sandwich (`rayleigh_le_maxEig`, `minEig_le_rayleigh`), attainment by unit
     eigenvectors, orthogonal-complement bilinear bounds (`bilinear_bound_on_perp`,
     `bilinear_bound_on_perp_of_rayleigh`, `bilinear_bound_on_perp_of_eigenvalues`), Weyl extreme
     eigenvalue monotonicity and perturbation (`maxEig_add_le`, `minEig_add_ge`), and Frobenius
     upper bounds on operator and spectral norms (`spectralNorm_sq_le_frobenius_sq`).
2. **Hoffman's Ratio Bound (1970) & Spectral Chromatic / Independence Bounds:**
   - Degree-weighted normalized-adjacency Hoffman bound (`weighted_hoffman_bound`), regular
     Hoffman ratio bound (`hoffman_ratio_bound`, `hoffman_ratio_bound_digraph`), and Hoffman's
     chromatic lower bound (`hoffman_chromatic_bound`, `weighted_hoffman_chromatic_bound`,
     `hoffman_chromatic_bound_digraph`).
3. **Expander Mixing Lemma (Symmetric & Non-Normal SVD) & Non-Normal Spectral Inequalities:**
   - Centered matrix deflation `deflate` and second singular value `secondSingularVal`.
   - Symmetric Alon–Chung (1988) Expander Mixing Lemma (`expander_mixing_lemma`) and full
     non-normal directed singular-value Expander Mixing Lemma (`directed_expander_mixing_svd`,
     `directed_expander_mixing_svd_matrix`).
   - Non-normal directed zero-arc pair bound (`directed_spectral_no_arcs_bound`) and independent-set
     bound (`directed_spectral_indep_bound`).
   - Sharp second-singular-value lower bound (`second_singular_value_lower_bound`), Hermitization /
     numerical-radius bound (`symmetrized_spectral_le_singular`, `numerical_radius_le_singularVal1`),
     and real/complex eigenvalue dominance (`eig_abs_le_sigma1`, `complex_eig_norm_le_sigma1`,
     `perronRoot_le_singularVal1`).
4. **Discrete Laplacian, Algebraic Connectivity, & Two-Sided Cheeger Inequalities:**
   - Combinatorial Laplacian `laplacian` and normalized Laplacian `normLap` for arbitrary symmetric
     nonnegative weight matrices `W`, quadratic-form sum-of-squares identity
     (`laplacian_quadForm_eq_half_sum_sq`), PSD and normalized `[0, 2]` spectrum.
   - Shift-based Fiedler vector existence and Courant–Fischer characterization of `lambda2Perp`.
   - Algebraic connectivity positivity iff support-graph connectivity (`lambda2_pos_iff_connected`,
     `normAlgConn_pos_iff_connected`).
   - Full two-sided undirected Cheeger inequality (`cheeger_lower_bound`, `cheeger_upper_bound`)
     with exact `√(2 * λ₂)` constant via weighted-median truncation and sweep-cut Cauchy–Schwarz.
   - Chung's (2005) directed Laplacian `chungDirLap`, circulation conductance
     `chungDirConductance`, full two-sided directed Cheeger inequality (`chung_directed_cheeger`),
     and direct Perron–Frobenius bridge (`exists_stationary_chung_directed_cheeger`).
5. **Complex Schur Unitary Triangularization & Non-Normal Regular Schur Decomposition:**
   - Self-contained complex Schur unitary triangularization (`exists_unitary_schur_upperTriangular`).
   - Largest singular value bound for nonnegative `d`-regular matrices
     (`adjMatrix_singularVal1_le_deg`).
   - Non-normal regular `{0, 1}` Schur decomposition (`nonnormal_regular_schur_decomp`) yielding
     exact power-trace identities, the Schur–Frobenius bound `∑ ‖λ_i‖² ≤ d(|V| - d)`, and both
     second-singular-value (`‖λ_i‖ ≤ σ₂`) and spectral-disk (`‖λ_i‖ ≤ d`) bounds.
-/

namespace DATG.Core.SpectralGap

open Matrix Finset
open scoped BigOperators Classical

/-! ## Section 1: Symmetric Spectral Bounds, Rayleigh Quotients, & Weyl Monotonicity -/

section VectorAndFrobenius

variable {V : Type*} [Fintype V]

/-- All-ones vector on `V`. -/
def oneVec (V : Type*) : V → ℝ := fun _ => 1

/-- Indicator vector of a finite subset `S : Finset V`. -/
def indVec [DecidableEq V] (S : Finset V) : V → ℝ := fun v => if v ∈ S then 1 else 0

/-- All-ones square matrix `J` on `V`. -/
def allOnesMat (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ => 1

/-- Squared Frobenius norm `∑ i, ∑ j, (A i j)^2` of a real square matrix. -/
noncomputable def frobSq (A : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, (A i j) ^ 2

lemma frobSq_eq_tracialSOS (A : Matrix V V ℝ) :
    frobSq A = TracialSOS.frobSq (A.map Complex.ofReal) := by
  rw [frobSq, TracialSOS.frobSq_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_ofReal, sq]

lemma frobSq_eq_trace_transpose_mul (A : Matrix V V ℝ) :
    frobSq A = (Aᵀ * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma frobSq_nonneg (A : Matrix V V ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dotProduct_self_eq_sum_sq (x : V → ℝ) : x ⬝ᵥ x = ∑ i : V, (x i) ^ 2 := by
  simp only [dotProduct, sq]

lemma dotProduct_self_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dotProduct_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dotProduct_self_eq_zero_iff (x : V → ℝ) : x ⬝ᵥ x = 0 ↔ x = 0 := by
  rw [dotProduct_self_eq_sum_sq]
  constructor
  · intro h
    funext i
    have hi : (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp

lemma dotProduct_self_pos_iff (x : V → ℝ) : 0 < x ⬝ᵥ x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · intro ⟨_, hne⟩ hx
    exact hne (by rw [hx]; simp)
  · intro hne
    exact ⟨dotProduct_self_nonneg x, fun h => hne ((dotProduct_self_eq_zero_iff x).mp h.symm)⟩

lemma dotProduct_sq_le (x y : V → ℝ) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma abs_dotProduct_le (x y : V → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hsq : |x ⬝ᵥ y| ^ 2 ≤ (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (dotProduct_self_nonneg x),
      Real.sq_sqrt (dotProduct_self_nonneg y)]
    exact dotProduct_sq_le x y
  have hrhs : 0 ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (x ⬝ᵥ y)]

lemma dotProduct_mulVec_transpose (A : Matrix V V ℝ) (x y : V → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma dotProduct_mulVec_comm_of_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (x y : V → ℝ) : x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [dotProduct_mulVec_transpose, hAt, dotProduct_comm]

lemma dotProduct_oneVec (x : V → ℝ) : x ⬝ᵥ oneVec V = ∑ i : V, x i := by
  simp [dotProduct, oneVec]

lemma oneVec_dotProduct (x : V → ℝ) : oneVec V ⬝ᵥ x = ∑ i : V, x i := by
  simp [dotProduct, oneVec]

lemma oneVec_dotProduct_self : oneVec V ⬝ᵥ oneVec V = (Fintype.card V : ℝ) := by
  simp [dotProduct, oneVec]

lemma indVec_dotProduct_self [DecidableEq V] (S : Finset V) :
    indVec S ⬝ᵥ indVec S = (S.card : ℝ) := by
  simp only [dotProduct, indVec]
  calc ∑ i : V, (if i ∈ S then (1 : ℝ) else 0) * (if i ∈ S then 1 else 0)
      = ∑ i : V, if i ∈ S then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    _ = (S.card : ℝ) := by simp

lemma indVec_dotProduct_oneVec [DecidableEq V] (S : Finset V) :
    indVec S ⬝ᵥ oneVec V = (S.card : ℝ) := by
  simp only [dotProduct, indVec, oneVec, mul_one, Finset.sum_ite, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]

lemma indVec_quadForm_eq_sum [DecidableEq V] (A : Matrix V V ℝ) (S T : Finset V) :
    indVec S ⬝ᵥ (A *ᵥ indVec T) = ∑ u ∈ S, ∑ v ∈ T, A u v := by
  simp only [dotProduct, Matrix.mulVec, indVec]
  have h1 : ∀ u : V,
      (if u ∈ S then (1 : ℝ) else 0) * ∑ v : V, A u v * (if v ∈ T then (1 : ℝ) else 0) =
        if u ∈ S then ∑ v ∈ T, A u v else 0 := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte, one_mul]
      have hite : ∀ v : V, A u v * (if v ∈ T then (1 : ℝ) else 0) =
          if v ∈ T then A u v else 0 := fun v => by split_ifs <;> ring
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v : V => v ∈ T) = T := by
        ext v; simp
      rw [hf]
    · simp [hu]
  simp_rw [h1, ← Finset.sum_filter]
  have hfs : Finset.univ.filter (fun u : V => u ∈ S) = S := by ext u; simp
  rw [hfs]

lemma centered_indVec_orth [DecidableEq V] [Nonempty V] (S : Finset V) :
    (indVec S - ((S.card : ℝ) / (Fintype.card V : ℝ)) • oneVec V) ⬝ᵥ oneVec V = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, indVec_dotProduct_oneVec, oneVec_dotProduct_self]
  field_simp [hn]
  ring

lemma centered_indVec_normSq [DecidableEq V] [Nonempty V] (S : Finset V) :
    (indVec S - ((S.card : ℝ) / (Fintype.card V : ℝ)) • oneVec V) ⬝ᵥ
      (indVec S - ((S.card : ℝ) / (Fintype.card V : ℝ)) • oneVec V) =
      (S.card : ℝ) * (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, indVec_dotProduct_self, indVec_dotProduct_oneVec,
    dotProduct_comm (oneVec V) (indVec S), indVec_dotProduct_oneVec, oneVec_dotProduct_self]
  simp only [smul_eq_mul]
  field_simp [hn]
  ring

lemma isHermitian_transpose_mul_self (A : Matrix V V ℝ) : (Aᵀ * A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma posSemidef_transpose_mul_self (A : Matrix V V ℝ) : (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_transpose_mul_self A) fun x => ?_
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
  simpa [star_trivial] using dotProduct_self_nonneg (A *ᵥ x)

omit [Fintype V] in
lemma vecMulVec_isHermitian (u : V → ℝ) : (Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, star_trivial, Matrix.vecMulVec_apply, mul_comm]

lemma vecMulVec_mulVec (u x : V → ℝ) :
    Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

end VectorAndFrobenius

section SymmetricSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma isHermitian_neg {A : Matrix V V ℝ} (hA : A.IsHermitian) : (-A).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun hA.eq i) j
  simpa [Matrix.conjTranspose_apply, star_trivial] using congrArg Neg.neg h

omit [Fintype V] [DecidableEq V] in
lemma isHermitian_add {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).IsHermitian := by
  ext i j
  have ha := congr_fun (congr_fun hA.eq i) j
  have hb := congr_fun (congr_fun hB.eq i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply] at ha hb ⊢
  linarith

omit [Fintype V] [DecidableEq V] in
lemma isHermitian_sub {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A - B).IsHermitian := by
  ext i j
  have ha := congr_fun (congr_fun hA.eq i) j
  have hb := congr_fun (congr_fun hB.eq i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply] at ha hb ⊢
  linarith

omit [Fintype V] [DecidableEq V] in
lemma isHermitian_smul (c : ℝ) {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  ext i j
  have ha := congr_fun (congr_fun hA.eq i) j
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul] at ha ⊢
  rw [ha]

lemma spectral_eq_real {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix V V ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix V V ℝ)ᴴ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
  simpa [Function.comp_def] using h

/-- Coordinates of `x` in the orthonormal eigenbasis of a real symmetric matrix `A`. -/
noncomputable def eigCoords {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) : V → ℝ :=
  (hA.eigenvectorUnitary : Matrix V V ℝ)ᴴ *ᵥ x

/-- The `k`-th orthonormal eigenvector column of a real symmetric matrix `A`. -/
noncomputable def eigVec {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) : V → ℝ :=
  fun i => (hA.eigenvectorUnitary : Matrix V V ℝ) i k

lemma mulVec_eigVec {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    A *ᵥ eigVec hA k = hA.eigenvalues k • eigVec hA k := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hcol : A * U = U * Matrix.diagonal hA.eigenvalues := by
    calc A * U = U * Matrix.diagonal hA.eigenvalues * (Uᴴ * U) := by
          conv_lhs => rw [spectral_eq_real hA]
          simp only [U, Matrix.mul_assoc]
      _ = U * Matrix.diagonal hA.eigenvalues := by rw [hUU, Matrix.mul_one]
  ext i
  have h1 := congr_fun (congr_fun hcol i) k
  rw [Matrix.mul_diagonal] at h1
  simpa [eigVec, U, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h1

lemma dotProduct_eigVec {A : Matrix V V ℝ} (hA : A.IsHermitian) (k l : V) :
    eigVec hA k ⬝ᵥ eigVec hA l = if k = l then 1 else 0 := by
  have h := congr_fun (congr_fun (Unitary.coe_star_mul_self hA.eigenvectorUnitary) k) l
  simpa [eigVec, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, star_trivial,
    Matrix.one_apply] using h

lemma dotProduct_eq_sum_eigCoords {A : Matrix V V ℝ} (hA : A.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ y = ∑ k : V, eigCoords hA x k * eigCoords hA y k := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hxt : eigCoords hA x = x ᵥ* U := by
    ext k
    simp only [eigCoords, U, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      star_trivial]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : x ⬝ᵥ y = eigCoords hA x ⬝ᵥ eigCoords hA y := by
    calc x ⬝ᵥ y = x ⬝ᵥ ((U * Uᴴ) *ᵥ y) := by rw [hUU, Matrix.one_mulVec]
      _ = x ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ y)) := by rw [← Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (U *ᵥ eigCoords hA y) := rfl
      _ = (x ᵥ* U) ⬝ᵥ eigCoords hA y := by rw [Matrix.dotProduct_mulVec]
      _ = eigCoords hA x ⬝ᵥ eigCoords hA y := by rw [hxt]
  simpa [dotProduct] using h1

lemma sum_sq_eigCoords {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    ∑ k : V, (eigCoords hA x k) ^ 2 = x ⬝ᵥ x := by
  rw [dotProduct_eq_sum_eigCoords hA x x]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma bilinear_eq_sum_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = ∑ k : V, hA.eigenvalues k * eigCoords hA x k * eigCoords hA y k := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hxt : eigCoords hA x = x ᵥ* U := by
    ext k
    simp only [eigCoords, U, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
      star_trivial]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : x ⬝ᵥ (A *ᵥ y) = eigCoords hA x ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ eigCoords hA y) := by
    calc x ⬝ᵥ (A *ᵥ y)
        = x ⬝ᵥ ((U * (Matrix.diagonal hA.eigenvalues * Uᴴ)) *ᵥ y) := by
            conv_lhs => rw [spectral_eq_real hA]
            rw [Matrix.mul_assoc]
      _ = x ⬝ᵥ (U *ᵥ ((Matrix.diagonal hA.eigenvalues * Uᴴ) *ᵥ y)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ (Uᴴ *ᵥ y))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (x ᵥ* U) ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ eigCoords hA y) := by
            rw [Matrix.dotProduct_mulVec]; rfl
      _ = eigCoords hA x ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ eigCoords hA y) := by rw [hxt]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma quadForm_eq_sum_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ k : V, hA.eigenvalues k * (eigCoords hA x k) ^ 2 := by
  rw [bilinear_eq_sum_eigenvalues hA x x]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma trace_eq_sum_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.trace = ∑ k : V, hA.eigenvalues k := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  conv_lhs => rw [spectral_eq_real hA]
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]

lemma frobSq_eq_sum_eigenvalues_sq {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    frobSq A = ∑ k : V, (hA.eigenvalues k) ^ 2 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [frobSq_eq_trace_transpose_mul, hAt]
  conv_lhs => rw [spectral_eq_real hA]
  have hsq : (U * Matrix.diagonal hA.eigenvalues * Uᴴ) * (U * Matrix.diagonal hA.eigenvalues * Uᴴ) =
      U * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) * Uᴴ := by
    calc (U * Matrix.diagonal hA.eigenvalues * Uᴴ) * (U * Matrix.diagonal hA.eigenvalues * Uᴴ)
        = U * Matrix.diagonal hA.eigenvalues * (Uᴴ * U) * (Matrix.diagonal hA.eigenvalues * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) * Uᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Largest eigenvalue `λ_max(A)` of a real symmetric matrix on a nonempty finite index set. -/
noncomputable def maxEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

/-- Smallest eigenvalue `λ_min(A)` of a real symmetric matrix on a nonempty finite index set. -/
noncomputable def minEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

/-- Spectral radius / operator 2-norm `max_k |λ_k(A)|` of a real symmetric matrix. -/
noncomputable def maxAbsEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k => |hA.eigenvalues k|)

/-- Largest singular value `σ₁(A) = √λ_max(Aᵀ A)` of any real square matrix. -/
noncomputable def singularVal1 [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  Real.sqrt (maxEig (isHermitian_transpose_mul_self A))

lemma eigenvalue_le_maxEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    hA.eigenvalues k ≤ maxEig hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ k)

lemma minEig_le_eigenvalue [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    minEig hA ≤ hA.eigenvalues k :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ k)

lemma abs_eigenvalue_le_maxAbsEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    |hA.eigenvalues k| ≤ maxAbsEig hA :=
  Finset.le_sup' (fun j => |hA.eigenvalues j|) (Finset.mem_univ k)

lemma maxAbsEig_nonneg [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    0 ≤ maxAbsEig hA :=
  (abs_nonneg _).trans (abs_eigenvalue_le_maxAbsEig hA (Classical.arbitrary V))

lemma maxEig_transpose_mul_self_nonneg [Nonempty V] (A : Matrix V V ℝ) :
    0 ≤ maxEig (isHermitian_transpose_mul_self A) :=
  ((posSemidef_transpose_mul_self A).eigenvalues_nonneg (Classical.arbitrary V)).trans
    (eigenvalue_le_maxEig (isHermitian_transpose_mul_self A) (Classical.arbitrary V))

lemma singularVal1_nonneg [Nonempty V] (A : Matrix V V ℝ) : 0 ≤ singularVal1 A :=
  Real.sqrt_nonneg _

lemma singularVal1_sq [Nonempty V] (A : Matrix V V ℝ) :
    (singularVal1 A) ^ 2 = maxEig (isHermitian_transpose_mul_self A) :=
  Real.sq_sqrt (maxEig_transpose_mul_self_nonneg A)

/-- **Rayleigh Quotient Upper Bound:** `x ⬝ᵥ (A *ᵥ x) ≤ λ_max(A) * (x ⬝ᵥ x)`. -/
theorem rayleigh_le_maxEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ maxEig hA * (x ⬝ᵥ x) :=
  SpectralPerron.rayleigh_le_max_eigenvalue_of_isHermitian hA x

/-- **Rayleigh Quotient Lower Bound:** `λ_min(A) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)`. -/
theorem minEig_le_rayleigh [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    minEig hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [quadForm_eq_sum_eigenvalues hA x, ← sum_sq_eigCoords hA x, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (minEig_le_eigenvalue hA k) (sq_nonneg _)

lemma abs_quadForm_le_maxAbsEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ maxAbsEig hA * (x ⬝ᵥ x) := by
  rw [quadForm_eq_sum_eigenvalues hA x, ← sum_sq_eigCoords hA x, Finset.mul_sum]
  calc |∑ k : V, hA.eigenvalues k * (eigCoords hA x k) ^ 2|
      ≤ ∑ k : V, |hA.eigenvalues k * (eigCoords hA x k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : V, |hA.eigenvalues k| * (eigCoords hA x k) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (eigCoords hA x k))]
    _ ≤ ∑ k : V, maxAbsEig hA * (eigCoords hA x k) ^ 2 :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (abs_eigenvalue_le_maxAbsEig hA k) (sq_nonneg _)

lemma exists_rayleigh_eq_maxEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ A *ᵥ x = maxEig hA • x ∧ x ⬝ᵥ (A *ᵥ x) = maxEig hA := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  refine ⟨eigVec hA k, by simpa using dotProduct_eigVec hA k k, ?_, ?_⟩
  · rw [mulVec_eigVec hA k, maxEig, hk]
  · rw [mulVec_eigVec hA k, dotProduct_smul, smul_eq_mul,
      show eigVec hA k ⬝ᵥ eigVec hA k = 1 by simpa using dotProduct_eigVec hA k k, mul_one,
      maxEig, hk]

lemma exists_rayleigh_eq_minEig [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ A *ᵥ x = minEig hA • x ∧ x ⬝ᵥ (A *ᵥ x) = minEig hA := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  refine ⟨eigVec hA k, by simpa using dotProduct_eigVec hA k k, ?_, ?_⟩
  · rw [mulVec_eigVec hA k, minEig, hk]
  · rw [mulVec_eigVec hA k, dotProduct_smul, smul_eq_mul,
      show eigVec hA k ⬝ᵥ eigVec hA k = 1 by simpa using dotProduct_eigVec hA k k, mul_one,
      minEig, hk]

lemma maxEig_le_iff [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    maxEig hA ≤ c ↔ ∀ x : V → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  constructor
  · intro h x
    exact (rayleigh_le_maxEig hA x).trans (mul_le_mul_of_nonneg_right h (dotProduct_self_nonneg x))
  · intro h
    obtain ⟨x, hx1, _, hxeq⟩ := exists_rayleigh_eq_maxEig hA
    have := h x
    rw [hx1, mul_one, hxeq] at this
    exact this

lemma le_minEig_iff [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    c ≤ minEig hA ↔ ∀ x : V → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  constructor
  · intro h x
    exact (mul_le_mul_of_nonneg_right h (dotProduct_self_nonneg x)).trans (minEig_le_rayleigh hA x)
  · intro h
    obtain ⟨x, hx1, _, hxeq⟩ := exists_rayleigh_eq_minEig hA
    have := h x
    rw [hx1, mul_one, hxeq] at this
    exact this

lemma maxEig_eq_of_eq [Nonempty V] {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (heq : A = B) : maxEig hA = maxEig hB := by
  subst heq
  apply le_antisymm
  · rw [maxEig_le_iff]; exact rayleigh_le_maxEig hB
  · rw [maxEig_le_iff]; exact rayleigh_le_maxEig hA

lemma minEig_eq_of_eq [Nonempty V] {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (heq : A = B) : minEig hA = minEig hB := by
  subst heq
  apply le_antisymm
  · rw [le_minEig_iff]; exact minEig_le_rayleigh hA
  · rw [le_minEig_iff]; exact minEig_le_rayleigh hB

lemma maxEig_neg [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    maxEig (isHermitian_neg hA) = -minEig hA := by
  apply le_antisymm
  · rw [maxEig_le_iff]
    intro x
    have := minEig_le_rayleigh hA x
    rw [Matrix.neg_mulVec, dotProduct_neg]
    linarith
  · obtain ⟨x, hx1, _, hxeq⟩ := exists_rayleigh_eq_minEig hA
    have h := rayleigh_le_maxEig (isHermitian_neg hA) x
    rw [Matrix.neg_mulVec, dotProduct_neg, hx1, mul_one, hxeq] at h
    linarith

lemma minEig_neg [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    minEig (isHermitian_neg hA) = -maxEig hA := by
  apply le_antisymm
  · obtain ⟨x, hx1, _, hxeq⟩ := exists_rayleigh_eq_maxEig hA
    have h := minEig_le_rayleigh (isHermitian_neg hA) x
    rw [Matrix.neg_mulVec, dotProduct_neg, hx1, mul_one, hxeq] at h
    linarith
  · rw [le_minEig_iff]
    intro x
    have := rayleigh_le_maxEig hA x
    rw [Matrix.neg_mulVec, dotProduct_neg]
    linarith

/-- Rank-1 deflated matrix `A - (α / (u ⬝ᵥ u)) • u uᵀ` annihilating an eigenvector `u`. -/
noncomputable def deflate (A : Matrix V V ℝ) (u : V → ℝ) (α : ℝ) : Matrix V V ℝ :=
  A - (α / (u ⬝ᵥ u)) • Matrix.vecMulVec u u

omit [DecidableEq V] in
lemma deflate_isHermitian {A : Matrix V V ℝ} (hA : A.IsHermitian) (u : V → ℝ) (α : ℝ) :
    (deflate A u α).IsHermitian :=
  isHermitian_sub hA (isHermitian_smul _ (vecMulVec_isHermitian u))

omit [DecidableEq V] in
lemma deflate_mulVec_self (A : Matrix V V ℝ) {u : V → ℝ} {α : ℝ}
    (hu : 0 < u ⬝ᵥ u) (hAu : A *ᵥ u = α • u) :
    deflate A u α *ᵥ u = 0 := by
  rw [deflate, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, hAu, smul_smul,
    div_mul_cancel₀ _ (ne_of_gt hu), sub_self]

omit [DecidableEq V] in
lemma deflate_mulVec_of_orth (A : Matrix V V ℝ) {u x : V → ℝ} (α : ℝ) (hx : x ⬝ᵥ u = 0) :
    deflate A u α *ᵥ x = A *ᵥ x := by
  rw [deflate, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_comm u x, hx,
    zero_smul, smul_zero, sub_zero]

omit [DecidableEq V] in
lemma transpose_deflate_mulVec_self (A : Matrix V V ℝ) {u : V → ℝ} {α : ℝ}
    (hu : 0 < u ⬝ᵥ u) (hAtu : Aᵀ *ᵥ u = α • u) :
    (deflate A u α)ᵀ *ᵥ u = 0 := by
  have ht : (deflate A u α)ᵀ = deflate Aᵀ u α := by
    ext i j
    simp [deflate, Matrix.vecMulVec_apply, mul_comm]
  rw [ht]
  exact deflate_mulVec_self Aᵀ hu hAtu

omit [DecidableEq V] in
/-- Polarization bilinear bound on a subspace orthogonal to `u` from a Rayleigh bound. -/
theorem bilinear_bound_on_perp_of_rayleigh {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {u : V → ℝ} {μ : ℝ}
    (hray : ∀ z : V → ℝ, z ⬝ᵥ u = 0 → |z ⬝ᵥ (A *ᵥ z)| ≤ μ * (z ⬝ᵥ z))
    {x y : V → ℝ} (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ μ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  set a : ℝ := Real.sqrt (x ⬝ᵥ x)
  set b : ℝ := Real.sqrt (y ⬝ᵥ y)
  by_cases ha0 : a = 0
  · have hx0 : x = 0 := by
      have : x ⬝ᵥ x = 0 := by
        have := congrArg (· ^ 2) ha0
        simpa [a, Real.sq_sqrt (dotProduct_self_nonneg x)] using this
      exact (dotProduct_self_eq_zero_iff x).mp this
    simp [hx0, ha0]
  by_cases hb0 : b = 0
  · have hy0 : y = 0 := by
      have : y ⬝ᵥ y = 0 := by
        have := congrArg (· ^ 2) hb0
        simpa [b, Real.sq_sqrt (dotProduct_self_nonneg y)] using this
      exact (dotProduct_self_eq_zero_iff y).mp this
    simp [hy0, hb0]
  have ha_pos : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
  let x' : V → ℝ := a⁻¹ • x
  let y' : V → ℝ := b⁻¹ • y
  have hx'_norm : x' ⬝ᵥ x' = 1 := by
    simp only [x', smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← Real.sq_sqrt (dotProduct_self_nonneg x)]
    change a⁻¹ * (a⁻¹ * a ^ 2) = 1
    field_simp [ha0]
  have hy'_norm : y' ⬝ᵥ y' = 1 := by
    simp only [y', smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← Real.sq_sqrt (dotProduct_self_nonneg y)]
    change b⁻¹ * (b⁻¹ * b ^ 2) = 1
    field_simp [hb0]
  have hadd_orth : (x' + y') ⬝ᵥ u = 0 := by
    simp [x', y', add_dotProduct, smul_dotProduct, hx, hy]
  have hsub_orth : (x' - y') ⬝ᵥ u = 0 := by
    simp [x', y', sub_dotProduct, smul_dotProduct, hx, hy]
  have hpol : 4 * (x' ⬝ᵥ (A *ᵥ y')) =
      (x' + y') ⬝ᵥ (A *ᵥ (x' + y')) - (x' - y') ⬝ᵥ (A *ᵥ (x' - y')) := by
    have hcomm : y' ⬝ᵥ (A *ᵥ x') = x' ⬝ᵥ (A *ᵥ y') := dotProduct_mulVec_comm_of_isHermitian hA y' x'
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub, hcomm]
    ring
  have hpar : (x' + y') ⬝ᵥ (x' + y') + (x' - y') ⬝ᵥ (x' - y') = 4 := by
    have hcomm : y' ⬝ᵥ x' = x' ⬝ᵥ y' := dotProduct_comm y' x'
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, hcomm,
      hx'_norm, hy'_norm]
    ring
  have h1 := hray (x' + y') hadd_orth
  have h2 := hray (x' - y') hsub_orth
  have h4 : 4 * |x' ⬝ᵥ (A *ᵥ y')| ≤ 4 * μ := by
    have htri : |4 * (x' ⬝ᵥ (A *ᵥ y'))| ≤
        |(x' + y') ⬝ᵥ (A *ᵥ (x' + y'))| + |(x' - y') ⬝ᵥ (A *ᵥ (x' - y'))| := by
      rw [hpol]; exact abs_sub _ _
    have habs4 : |4 * (x' ⬝ᵥ (A *ᵥ y'))| = 4 * |x' ⬝ᵥ (A *ᵥ y')| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hμsum : μ * ((x' + y') ⬝ᵥ (x' + y')) + μ * ((x' - y') ⬝ᵥ (x' - y')) = 4 * μ := by
      rw [← mul_add, hpar]; ring
    linarith
  have hunit : |x' ⬝ᵥ (A *ᵥ y')| ≤ μ := by linarith
  have hscale : x' ⬝ᵥ (A *ᵥ y') = (a * b)⁻¹ * (x ⬝ᵥ (A *ᵥ y)) := by
    simp only [x', y', Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [ha0, hb0]
  rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha_pos hb_pos))] at hunit
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have := mul_le_mul_of_nonneg_left hunit (le_of_lt hab_pos)
  have hcancel : a * b * ((a * b)⁻¹ * |x ⬝ᵥ (A *ᵥ y)|) = |x ⬝ᵥ (A *ᵥ y)| := by
    field_simp [ha0, hb0]
  rw [hcancel] at this
  linarith

/-- **Orthogonal-Complement Bilinear Bound:** if `A` is real symmetric with eigenvector `u`
(`u ⬝ᵥ u > 0`) and every eigenvalue of `A` on `u⊥` has `|λ| ≤ μ` (`μ ≥ 0`), then
`|x ⬝ᵥ (A *ᵥ y)| ≤ μ * √(x ⬝ᵥ x) * √(y ⬝ᵥ y)` for all `x, y ⊥ u`. -/
theorem bilinear_bound_on_perp {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {u : V → ℝ} {α μ : ℝ} (hu : 0 < u ⬝ᵥ u) (hAu : A *ᵥ u = α • u) (hμ : 0 ≤ μ)
    (heig : ∀ (lam : ℝ) (z : V → ℝ), z ≠ 0 → z ⬝ᵥ u = 0 → A *ᵥ z = lam • z → |lam| ≤ μ)
    {x y : V → ℝ} (hx : x ⬝ᵥ u = 0) (hy : y ⬝ᵥ u = 0) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ μ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  let B : Matrix V V ℝ := deflate A u α
  have hB : B.IsHermitian := deflate_isHermitian hA u α
  have hray : ∀ z : V → ℝ, z ⬝ᵥ u = 0 → |z ⬝ᵥ (A *ᵥ z)| ≤ μ * (z ⬝ᵥ z) := by
    intro z hz
    rw [← deflate_mulVec_of_orth A α hz, quadForm_eq_sum_eigenvalues hB z,
      ← sum_sq_eigCoords hB z, Finset.mul_sum]
    calc |∑ k : V, hB.eigenvalues k * (eigCoords hB z k) ^ 2|
        ≤ ∑ k : V, |hB.eigenvalues k * (eigCoords hB z k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : V, |hB.eigenvalues k| * (eigCoords hB z k) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (eigCoords hB z k))]
      _ ≤ ∑ k : V, μ * (eigCoords hB z k) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          by_cases h0 : hB.eigenvalues k = 0
          · simp [h0, hμ]
          · let ek := eigVec hB k
            have hek_ne : ek ≠ 0 := by
              intro hzero
              have h1 : ek ⬝ᵥ ek = 1 := by simpa using dotProduct_eigVec hB k k
              rw [hzero] at h1
              simp at h1
            have hBek : B *ᵥ ek = hB.eigenvalues k • ek := mulVec_eigVec hB k
            have horth : ek ⬝ᵥ u = 0 := by
              have h1 : hB.eigenvalues k * (ek ⬝ᵥ u) = 0 := by
                calc hB.eigenvalues k * (ek ⬝ᵥ u)
                    = u ⬝ᵥ (hB.eigenvalues k • ek) := by
                        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
                  _ = u ⬝ᵥ (B *ᵥ ek) := by rw [← hBek]
                  _ = ek ⬝ᵥ (B *ᵥ u) := dotProduct_mulVec_comm_of_isHermitian hB u ek
                  _ = 0 := by rw [deflate_mulVec_self A hu hAu, dotProduct_zero]
              exact (mul_eq_zero.mp h1).resolve_left h0
            have hAek : A *ᵥ ek = hB.eigenvalues k • ek := by
              rwa [← deflate_mulVec_of_orth A α horth]
            exact heig (hB.eigenvalues k) ek hek_ne horth hAek
  exact bilinear_bound_on_perp_of_rayleigh hA hray hx hy

/-- Eigenbasis-indexed version of `bilinear_bound_on_perp`: if `∀ k ≠ k₀, |λ_k| ≤ μ`, then
`|x ⬝ᵥ (A *ᵥ y)| ≤ μ * √(x ⬝ᵥ x) * √(y ⬝ᵥ y)` for all `x, y ⊥ eigVec hA k₀`. -/
theorem bilinear_bound_on_perp_of_eigenvalues {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (k₀ : V) {μ : ℝ} (hμ : ∀ k : V, k ≠ k₀ → |hA.eigenvalues k| ≤ μ)
    {x y : V → ℝ} (hx : x ⬝ᵥ eigVec hA k₀ = 0) (hy : y ⬝ᵥ eigVec hA k₀ = 0) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ μ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hx0 : eigCoords hA x k₀ = 0 := by
    have h := hx
    simp only [eigCoords, eigVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      star_trivial] at h ⊢
    convert h using 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hy0 : eigCoords hA y k₀ = 0 := by
    have h := hy
    simp only [eigCoords, eigVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      star_trivial] at h ⊢
    convert h using 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [bilinear_eq_sum_eigenvalues hA x y]
  have h1 : |∑ k : V, hA.eigenvalues k * eigCoords hA x k * eigCoords hA y k| ≤
      ∑ k : V, μ * |eigCoords hA x k| * |eigCoords hA y k| := by
    calc |∑ k : V, hA.eigenvalues k * eigCoords hA x k * eigCoords hA y k|
        ≤ ∑ k : V, |hA.eigenvalues k * eigCoords hA x k * eigCoords hA y k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : V, μ * |eigCoords hA x k| * |eigCoords hA y k| := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k = k₀
          · subst hk; simp [hx0, hy0]
          · rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hμ k hk) (abs_nonneg _)) (abs_nonneg _)
  have hcs : (∑ k : V, |eigCoords hA x k| * |eigCoords hA y k|) ^ 2 ≤
      (∑ k : V, (eigCoords hA x k) ^ 2) * (∑ k : V, (eigCoords hA y k) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k => |eigCoords hA x k|) (fun k => |eigCoords hA y k|)
    simpa [sq_abs] using h
  rw [sum_sq_eigCoords hA x, sum_sq_eigCoords hA y] at hcs
  have hsum_le : ∑ k : V, |eigCoords hA x k| * |eigCoords hA y k| ≤
      Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
    have hlhs : 0 ≤ ∑ k : V, |eigCoords hA x k| * |eigCoords hA y k| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hrhs : 0 ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (∑ k : V, |eigCoords hA x k| * |eigCoords hA y k|) ^ 2 ≤
        (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg x), Real.sq_sqrt (dotProduct_self_nonneg y)]
      exact hcs
    nlinarith
  calc |∑ k : V, hA.eigenvalues k * eigCoords hA x k * eigCoords hA y k|
      ≤ ∑ k : V, μ * |eigCoords hA x k| * |eigCoords hA y k| := h1
    _ = μ * ∑ k : V, |eigCoords hA x k| * |eigCoords hA y k| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ μ * (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) := by
        by_cases hμ0 : 0 ≤ μ
        · exact mul_le_mul_of_nonneg_left hsum_le hμ0
        · by_cases hne : ∃ k : V, k ≠ k₀
          · exfalso
            obtain ⟨k, hk⟩ := hne
            linarith [hμ k hk, abs_nonneg (hA.eigenvalues k)]
          · push Not at hne
            have hsum0 : ∑ k : V, |eigCoords hA x k| * |eigCoords hA y k| = 0 :=
              Finset.sum_eq_zero fun k _ => by rw [hne k]; simp [hx0]
            rw [hsum0, mul_zero]
            have hxe : x = 0 := by
              have h0 : x ⬝ᵥ x = 0 := by
                rw [← sum_sq_eigCoords hA x]
                exact Finset.sum_eq_zero fun k _ => by rw [hne k]; simp [hx0]
              exact (dotProduct_self_eq_zero_iff x).mp h0
            simp [hxe]
    _ = μ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by ring

/-- **Weyl's Upper Extreme Eigenvalue Subadditivity:** `λ_max(A + B) ≤ λ_max(A) + λ_max(B)`. -/
theorem maxEig_add_le [Nonempty V] {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    maxEig (isHermitian_add hA hB) ≤ maxEig hA + maxEig hB := by
  rw [maxEig_le_iff]
  intro x
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith [rayleigh_le_maxEig hA x, rayleigh_le_maxEig hB x]

/-- **Weyl's Lower Extreme Eigenvalue Superadditivity:** `λ_min(A) + λ_min(B) ≤ λ_min(A + B)`. -/
theorem minEig_add_ge [Nonempty V] {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    minEig hA + minEig hB ≤ minEig (isHermitian_add hA hB) := by
  rw [le_minEig_iff]
  intro x
  rw [Matrix.add_mulVec, dotProduct_add]
  linarith [minEig_le_rayleigh hA x, minEig_le_rayleigh hB x]

/-- **Weyl's Companion Upper Bound:** `λ_max(A) + λ_min(B) ≤ λ_max(A + B)`. -/
theorem maxEig_add_minEig_le_maxEig_add [Nonempty V] {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    maxEig hA + minEig hB ≤ maxEig (isHermitian_add hA hB) := by
  obtain ⟨x, hx1, _, hxeq⟩ := exists_rayleigh_eq_maxEig hA
  have h1 := rayleigh_le_maxEig (isHermitian_add hA hB) x
  have h2 := minEig_le_rayleigh hB x
  rw [Matrix.add_mulVec, dotProduct_add, hxeq] at h1
  rw [hx1, mul_one] at h1 h2
  linarith

/-- **Weyl's Companion Lower Bound:** `λ_min(A + B) ≤ λ_min(A) + λ_max(B)`. -/
theorem minEig_add_le_minEig_add_maxEig [Nonempty V] {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    minEig (isHermitian_add hA hB) ≤ minEig hA + maxEig hB := by
  obtain ⟨x, hx1, _, hxeq⟩ := exists_rayleigh_eq_minEig hA
  have h1 := minEig_le_rayleigh (isHermitian_add hA hB) x
  have h2 := rayleigh_le_maxEig hB x
  rw [Matrix.add_mulVec, dotProduct_add, hxeq] at h1
  rw [hx1, mul_one] at h1 h2
  linarith

/-- **Weyl Extreme Eigenvalue Lipschitz Bound:** `|λ_max(A) - λ_max(B)| ≤ ‖A - B‖₂`. -/
theorem abs_maxEig_sub_le [Nonempty V] {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |maxEig hA - maxEig hB| ≤ maxAbsEig (isHermitian_sub hA hB) := by
  have h1 : maxEig hA ≤ maxEig hB + maxEig (isHermitian_sub hA hB) := by
    have heq : B + (A - B) = A := by abel
    have := maxEig_add_le hB (isHermitian_sub hA hB)
    rwa [maxEig_eq_of_eq (isHermitian_add hB (isHermitian_sub hA hB)) hA heq] at this
  have h2 : maxEig hB ≤ maxEig hA + maxEig (isHermitian_sub hB hA) := by
    have heq : A + (B - A) = B := by abel
    have := maxEig_add_le hA (isHermitian_sub hB hA)
    rwa [maxEig_eq_of_eq (isHermitian_add hA (isHermitian_sub hB hA)) hB heq] at this
  have h3 : maxEig (isHermitian_sub hA hB) ≤ maxAbsEig (isHermitian_sub hA hB) := by
    rw [maxEig_le_iff]
    intro x
    exact (le_abs_self _).trans (abs_quadForm_le_maxAbsEig (isHermitian_sub hA hB) x)
  have h4 : maxEig (isHermitian_sub hB hA) ≤ maxAbsEig (isHermitian_sub hA hB) := by
    rw [maxEig_le_iff]
    intro x
    have hneg : B - A = -(A - B) := by abel
    rw [hneg, Matrix.neg_mulVec, dotProduct_neg]
    exact (neg_le_abs _).trans (abs_quadForm_le_maxAbsEig (isHermitian_sub hA hB) x)
  rw [abs_le]
  constructor <;> linarith

lemma mulVec_normSq_le_singularVal1_sq [Nonempty V] (A : Matrix V V ℝ) (x : V → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (singularVal1 A) ^ 2 * (x ⬝ᵥ x) := by
  rw [singularVal1_sq]
  have h := rayleigh_le_maxEig (isHermitian_transpose_mul_self A) x
  rwa [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose] at h

lemma mulVec_norm_le_singularVal1 [Nonempty V] (A : Matrix V V ℝ) (x : V → ℝ) :
    Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤ singularVal1 A * Real.sqrt (x ⬝ᵥ x) := by
  have hsq : (Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) ^ 2 ≤
      (singularVal1 A * Real.sqrt (x ⬝ᵥ x)) ^ 2 := by
    rw [Real.sq_sqrt (dotProduct_self_nonneg _), mul_pow,
      Real.sq_sqrt (dotProduct_self_nonneg _)]
    exact mulVec_normSq_le_singularVal1_sq A x
  have hrhs : 0 ≤ singularVal1 A * Real.sqrt (x ⬝ᵥ x) :=
    mul_nonneg (singularVal1_nonneg A) (Real.sqrt_nonneg _)
  nlinarith [Real.sqrt_nonneg ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))]

lemma abs_bilinear_le_singularVal1 [Nonempty V] (A : Matrix V V ℝ) (x y : V → ℝ) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ singularVal1 A * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  calc |x ⬝ᵥ (A *ᵥ y)|
      ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt ((A *ᵥ y) ⬝ᵥ (A *ᵥ y)) := abs_dotProduct_le x (A *ᵥ y)
    _ ≤ Real.sqrt (x ⬝ᵥ x) * (singularVal1 A * Real.sqrt (y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left (mulVec_norm_le_singularVal1 A y) (Real.sqrt_nonneg _)
    _ = singularVal1 A * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by ring

/-- **Operator-Norm Bound from Frobenius Norm:** `σ₁(A)² = λ_max(Aᵀ A) ≤ ‖A‖_F²`. -/
theorem spectralNorm_sq_le_frobenius_sq [Nonempty V] (A : Matrix V V ℝ) :
    (singularVal1 A) ^ 2 ≤ frobSq A := by
  rw [singularVal1_sq, frobSq_eq_trace_transpose_mul,
    trace_eq_sum_eigenvalues (isHermitian_transpose_mul_self A)]
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (isHermitian_transpose_mul_self A).eigenvalues
  change Finset.univ.sup' Finset.univ_nonempty
    (isHermitian_transpose_mul_self A).eigenvalues ≤ _
  rw [hk]
  have hnn : ∀ j : V, 0 ≤ (isHermitian_transpose_mul_self A).eigenvalues j :=
    (posSemidef_transpose_mul_self A).eigenvalues_nonneg
  exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)

/-- Symmetric spectral-norm Frobenius bound: `(max_k |λ_k(A)|)² ≤ ‖A‖_F²`. -/
theorem maxAbsEig_sq_le_frobenius_sq [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (maxAbsEig hA) ^ 2 ≤ frobSq A := by
  rw [frobSq_eq_sum_eigenvalues_sq hA]
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |hA.eigenvalues j|)
  change (Finset.univ.sup' Finset.univ_nonempty fun j => |hA.eigenvalues j|) ^ 2 ≤ _
  rw [hk, sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)

lemma singularVal1_eq_maxAbsEig_of_isHermitian [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) : singularVal1 A = maxAbsEig hA := by
  have hsq : (singularVal1 A) ^ 2 = (maxAbsEig hA) ^ 2 := by
    apply le_antisymm
    · rw [singularVal1_sq, maxEig_le_iff]
      intro x
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
      have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
      have hquad : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) =
          ∑ k : V, (hA.eigenvalues k) ^ 2 * (eigCoords hA x k) ^ 2 := by
        rw [dotProduct_mulVec_transpose, hAt, Matrix.mulVec_mulVec]
        let U : Matrix V V ℝ := hA.eigenvectorUnitary
        have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
        have hAsq : A * A = U * Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) * Uᴴ := by
          conv_lhs => rw [spectral_eq_real hA]
          calc (U * Matrix.diagonal hA.eigenvalues * Uᴴ) *
                (U * Matrix.diagonal hA.eigenvalues * Uᴴ)
              = U * Matrix.diagonal hA.eigenvalues * (Uᴴ * U) *
                  (Matrix.diagonal hA.eigenvalues * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) * Uᴴ := by
                  rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) * Uᴴ := by
                  rw [Matrix.diagonal_mul_diagonal]
                  simp only [sq]
        have hxt : eigCoords hA x = x ᵥ* U := by
          ext k
          simp only [eigCoords, U, Matrix.mulVec, Matrix.vecMul, dotProduct,
            Matrix.conjTranspose_apply, star_trivial]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [dotProduct_comm]
        calc x ⬝ᵥ ((A * A) *ᵥ x)
            = x ⬝ᵥ ((U * (Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) * Uᴴ)) *ᵥ x) := by
                rw [hAsq, Matrix.mul_assoc]
          _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) *ᵥ (Uᴴ *ᵥ x))) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (x ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) *ᵥ eigCoords hA x) := by
                rw [Matrix.dotProduct_mulVec]; rfl
          _ = eigCoords hA x ⬝ᵥ
                (Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) *ᵥ eigCoords hA x) := by rw [hxt]
          _ = ∑ k : V, (hA.eigenvalues k) ^ 2 * (eigCoords hA x k) ^ 2 := by
                simp only [dotProduct, Matrix.mulVec_diagonal]
                refine Finset.sum_congr rfl fun k _ => by ring
      rw [hquad, ← sum_sq_eigCoords hA x, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hA.eigenvalues k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue_le_maxAbsEig hA k) 2
    · obtain ⟨k, _, hk⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |hA.eigenvalues j|)
      have hmax : maxAbsEig hA = |hA.eigenvalues k| := hk
      have hek_norm : eigVec hA k ⬝ᵥ eigVec hA k = 1 := by simpa using dotProduct_eigVec hA k k
      have h := mulVec_normSq_le_singularVal1_sq A (eigVec hA k)
      rw [mulVec_eigVec hA k, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hek_norm] at h
      rw [hmax, sq_abs]
      linarith
  nlinarith [singularVal1_nonneg A, maxAbsEig_nonneg hA]

end SymmetricSpectrum

/-! ## Section 2: Hoffman's Ratio Bound (1970) & Spectral Chromatic / Independence Bounds -/

section HoffmanBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted degree `∑ u, W v u` of vertex `v` for a weight matrix `W`. -/
noncomputable def wdeg (W : Matrix V V ℝ) (v : V) : ℝ := ∑ u : V, W v u

/-- Weighted volume `∑ v ∈ S, wdeg W v` of a vertex subset `S`. -/
noncomputable def vol (W : Matrix V V ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, wdeg W v

/-- Normalized adjacency matrix `D⁻¹/² W D⁻¹/²` of a weight matrix `W`. -/
noncomputable def normAdj (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => (Real.sqrt (wdeg W u))⁻¹ * W u v * (Real.sqrt (wdeg W v))⁻¹

omit [DecidableEq V] in
lemma normAdj_isHermitian {W : Matrix V V ℝ} (hW : W.IsHermitian) :
    (normAdj W).IsHermitian := by
  ext u v
  have h := congr_fun (congr_fun hW.eq u) v
  simp only [Matrix.conjTranspose_apply, star_trivial, normAdj, Matrix.of_apply] at h ⊢
  rw [h]; ring

omit [DecidableEq V] in
lemma normAdj_mulVec_sqrtDeg {W : Matrix V V ℝ} (hdeg : ∀ v : V, 0 < wdeg W v) :
    normAdj W *ᵥ (fun v => Real.sqrt (wdeg W v)) = fun v => Real.sqrt (wdeg W v) := by
  ext u
  have hsu : Real.sqrt (wdeg W u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdeg u))
  simp only [Matrix.mulVec, dotProduct, normAdj, Matrix.of_apply]
  calc ∑ v : V, (Real.sqrt (wdeg W u))⁻¹ * W u v * (Real.sqrt (wdeg W v))⁻¹ *
        Real.sqrt (wdeg W v)
      = (Real.sqrt (wdeg W u))⁻¹ * ∑ v : V, W u v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hsv : Real.sqrt (wdeg W v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdeg v))
          field_simp [hsv]
    _ = (Real.sqrt (wdeg W u))⁻¹ * (Real.sqrt (wdeg W u) * Real.sqrt (wdeg W u)) := by
          rw [Real.mul_self_sqrt (le_of_lt (hdeg u))]; rfl
    _ = Real.sqrt (wdeg W u) := by field_simp [hsu]

/-- **Generalized Degree-Weighted Hoffman Bound:** for any symmetric weight matrix `W` with
strictly positive weighted degrees `wdeg W v > 0` and smallest normalized-adjacency eigenvalue
`μ_min < 0`, every independent set `S` (`∀ u ∈ S, ∀ v ∈ S, W u v = 0`) satisfies
`vol W S ≤ vol W univ * (-μ_min) / (1 - μ_min)`. -/
theorem weighted_hoffman_bound [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hdeg : ∀ v : V, 0 < wdeg W v)
    (hμ_neg : minEig (normAdj_isHermitian hW) < 0)
    {S : Finset V} (hS : ∀ u ∈ S, ∀ v ∈ S, W u v = 0) :
    vol W S ≤ vol W Finset.univ * (-minEig (normAdj_isHermitian hW)) /
      (1 - minEig (normAdj_isHermitian hW)) := by
  set μ : ℝ := minEig (normAdj_isHermitian hW)
  set Vtot : ℝ := vol W Finset.univ
  set VS : ℝ := vol W S
  have hVtot_pos : 0 < Vtot := Finset.sum_pos (fun v _ => hdeg v) Finset.univ_nonempty
  have hVS_nn : 0 ≤ VS := Finset.sum_nonneg fun v _ => le_of_lt (hdeg v)
  have hdenom_pos : 0 < 1 - μ := by linarith
  let d : V → ℝ := fun v => Real.sqrt (wdeg W v)
  let s : V → ℝ := fun v => if v ∈ S then d v else 0
  let x : V → ℝ := s - (VS / Vtot) • d
  have hdd : d ⬝ᵥ d = Vtot := by
    simp only [dotProduct, d, Vtot, vol]
    exact Finset.sum_congr rfl fun v _ => Real.mul_self_sqrt (le_of_lt (hdeg v))
  have hss : s ⬝ᵥ s = VS := by
    simp only [dotProduct, s, d, VS, vol]
    calc ∑ v : V, (if v ∈ S then Real.sqrt (wdeg W v) else 0) *
          (if v ∈ S then Real.sqrt (wdeg W v) else 0)
        = ∑ v : V, if v ∈ S then wdeg W v else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs
            · exact Real.mul_self_sqrt (le_of_lt (hdeg v))
            · ring
      _ = ∑ v ∈ S, wdeg W v := by
            rw [← Finset.sum_filter]
            have : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext v; simp
            rw [this]
  have hsd : s ⬝ᵥ d = VS := by
    simp only [dotProduct, s, d, VS, vol]
    calc ∑ v : V, (if v ∈ S then Real.sqrt (wdeg W v) else 0) * Real.sqrt (wdeg W v)
        = ∑ v : V, if v ∈ S then wdeg W v else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs
            · exact Real.mul_self_sqrt (le_of_lt (hdeg v))
            · ring
      _ = ∑ v ∈ S, wdeg W v := by
            rw [← Finset.sum_filter]
            have : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext v; simp
            rw [this]
  have hMd : normAdj W *ᵥ d = d := normAdj_mulVec_sqrtDeg hdeg
  have hsMs : s ⬝ᵥ (normAdj W *ᵥ s) = 0 := by
    simp only [dotProduct, Matrix.mulVec, s, normAdj, Matrix.of_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      have hinner : ∑ v : V, (Real.sqrt (wdeg W u))⁻¹ * W u v * (Real.sqrt (wdeg W v))⁻¹ *
          (if v ∈ S then d v else 0) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          by_cases hv : v ∈ S
          · simp [hv, hS u hu v hv]
          · simp [hv]
      rw [hinner, mul_zero]
    · simp [hu]
  have hxx : x ⬝ᵥ x = VS - VS ^ 2 / Vtot := by
    simp only [x, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hss, hsd, dotProduct_comm d s, hdd]
    field_simp [ne_of_gt hVtot_pos]
    ring
  have hxMx : x ⬝ᵥ (normAdj W *ᵥ x) = -(VS ^ 2 / Vtot) := by
    have hcomm : d ⬝ᵥ (normAdj W *ᵥ s) = VS := by
      rw [dotProduct_mulVec_comm_of_isHermitian (normAdj_isHermitian hW) d s, hMd, hsd]
    simp only [x, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsMs, hMd, hsd, hdd, hcomm]
    field_simp [ne_of_gt hVtot_pos]
    ring
  have hray : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (normAdj W *ᵥ x) := minEig_le_rayleigh (normAdj_isHermitian hW) x
  rw [hxx, hxMx] at hray
  have hmul : μ * (VS * Vtot - VS ^ 2) ≤ -(VS ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hray (le_of_lt hVtot_pos)
    have h1 : (VS - VS ^ 2 / Vtot) * Vtot = VS * Vtot - VS ^ 2 := by
      field_simp [ne_of_gt hVtot_pos]
    have h2 : -(VS ^ 2 / Vtot) * Vtot = -(VS ^ 2) := by
      field_simp [ne_of_gt hVtot_pos]
    have h3 : μ * (VS - VS ^ 2 / Vtot) * Vtot = μ * (VS * Vtot - VS ^ 2) := by
      rw [mul_assoc, h1]
    linarith
  rw [le_div_iff₀ hdenom_pos]
  by_cases h0 : VS = 0
  · rw [h0, zero_mul]
    exact mul_nonneg (le_of_lt hVtot_pos) (by linarith)
  · have hpos : 0 < VS := lt_of_le_of_ne hVS_nn (Ne.symm h0)
    have hfac : VS * (VS * (1 - μ) - Vtot * (-μ)) ≤ 0 := by linarith
    have : VS * (1 - μ) - Vtot * (-μ) ≤ 0 := nonpos_of_mul_nonpos_right hfac hpos
    linarith

/-- **Hoffman's Ratio Bound (1970):** for any `d`-regular real symmetric matrix `A` (`d > 0`)
on `n` vertices with smallest eigenvalue `λ_min < 0`, every independent set `S` satisfies
`|S| ≤ n * (-λ_min) / (d - λ_min)`. -/
theorem hoffman_ratio_bound [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {d : ℝ} (hd : 0 < d) (hreg : ∀ v : V, ∑ u : V, A v u = d)
    (hlam_neg : minEig hA < 0)
    {S : Finset V} (hS : ∀ u ∈ S, ∀ v ∈ S, A u v = 0) :
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) * (-minEig hA) / (d - minEig hA) := by
  have hdeg : ∀ v : V, wdeg A v = d := hreg
  have hdeg_pos : ∀ v : V, 0 < wdeg A v := fun v => by rw [hdeg v]; exact hd
  have hnorm_eq : normAdj A = d⁻¹ • A := by
    ext u v
    simp only [normAdj, Matrix.of_apply, hdeg u, hdeg v, Matrix.smul_apply, smul_eq_mul]
    have hsd : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
    have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (le_of_lt hd)
    calc (Real.sqrt d)⁻¹ * A u v * (Real.sqrt d)⁻¹
        = ((Real.sqrt d) * (Real.sqrt d))⁻¹ * A u v := by ring
      _ = d⁻¹ * A u v := by rw [hsq]
  have hμ_eq : minEig (normAdj_isHermitian hA) = minEig hA / d := by
    apply le_antisymm
    · obtain ⟨x, hx1, _, hxeq⟩ := exists_rayleigh_eq_minEig hA
      have h := minEig_le_rayleigh (normAdj_isHermitian hA) x
      rw [show x ⬝ᵥ (normAdj A *ᵥ x) = x ⬝ᵥ ((d⁻¹ • A) *ᵥ x) by rw [hnorm_eq],
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hx1, mul_one, hxeq] at h
      simpa [div_eq_inv_mul] using h
    · rw [le_minEig_iff]
      intro x
      rw [hnorm_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h := minEig_le_rayleigh hA x
      have := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hd))
      simpa [div_eq_inv_mul, mul_assoc] using this
  have hμ_neg : minEig (normAdj_isHermitian hA) < 0 := by
    rw [hμ_eq]; exact div_neg_of_neg_of_pos hlam_neg hd
  have hwh := weighted_hoffman_bound hA hdeg_pos hμ_neg hS
  have hvolS : vol A S = (S.card : ℝ) * d := by
    simp [vol, hdeg, Finset.sum_const, nsmul_eq_mul]
  have hvolV : vol A Finset.univ = (Fintype.card V : ℝ) * d := by
    simp [vol, hdeg, Finset.sum_const, nsmul_eq_mul]
  rw [hvolS, hvolV, hμ_eq] at hwh
  have hne : d - minEig hA ≠ 0 := by linarith
  have h1 : (Fintype.card V : ℝ) * d * (-(minEig hA / d)) / (1 - minEig hA / d) =
      ((Fintype.card V : ℝ) * (-minEig hA) / (d - minEig hA)) * d := by
    field_simp [ne_of_gt hd, hne]
  rw [h1] at hwh
  exact le_of_mul_le_mul_right hwh hd

/-- Degree-weighted Hoffman chromatic lower bound: every proper `c`-coloring yields
`1 + 1 / (-μ_min) ≤ c`. -/
theorem weighted_hoffman_chromatic_bound [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hdeg : ∀ v : V, 0 < wdeg W v)
    (hμ_neg : minEig (normAdj_isHermitian hW) < 0)
    {c : ℕ} (col : V → Fin c) (hprop : ∀ u v : V, col u = col v → W u v = 0) :
    1 + 1 / (-minEig (normAdj_isHermitian hW)) ≤ (c : ℝ) := by
  set μ : ℝ := minEig (normAdj_isHermitian hW)
  set Vtot : ℝ := vol W Finset.univ
  have hVtot_pos : 0 < Vtot := Finset.sum_pos (fun v _ => hdeg v) Finset.univ_nonempty
  have hpart : Vtot = ∑ i : Fin c, vol W (Finset.univ.filter fun v => col v = i) := by
    simp only [Vtot, vol]
    symm
    calc ∑ i : Fin c, ∑ v ∈ Finset.univ.filter (fun v => col v = i), wdeg W v
        = ∑ i : Fin c, ∑ v : V, if col v = i then wdeg W v else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      _ = ∑ v : V, ∑ i : Fin c, if col v = i then wdeg W v else 0 := Finset.sum_comm
      _ = ∑ v : V, wdeg W v := by refine Finset.sum_congr rfl fun v _ => by simp
  have hbound : Vtot ≤ (c : ℝ) * (Vtot * (-μ) / (1 - μ)) := by
    conv_lhs => rw [hpart]
    calc ∑ i : Fin c, vol W (Finset.univ.filter fun v => col v = i)
        ≤ ∑ _i : Fin c, Vtot * (-μ) / (1 - μ) := by
            refine Finset.sum_le_sum fun i _ => weighted_hoffman_bound hW hdeg hμ_neg ?_
            intro u hu v hv
            exact hprop u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      _ = (c : ℝ) * (Vtot * (-μ) / (1 - μ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : Vtot * (1 - μ) ≤ (c : ℝ) * Vtot * (-μ) := by
    have hdenom : 0 < 1 - μ := by linarith
    have := mul_le_mul_of_nonneg_right hbound (le_of_lt hdenom)
    have hcancel : (c : ℝ) * (Vtot * (-μ) / (1 - μ)) * (1 - μ) = (c : ℝ) * Vtot * (-μ) := by
      field_simp [ne_of_gt hdenom]
    linarith
  have hcancelV : 1 - μ ≤ (c : ℝ) * (-μ) := by
    nlinarith
  have hneg_pos : 0 < -μ := by linarith
  have hrew : 1 + 1 / (-μ) = (1 - μ) / (-μ) := by
    have hμ0 : μ ≠ 0 := ne_of_lt hμ_neg
    field_simp [hμ0]
    ring
  rw [hrew, div_le_iff₀ hneg_pos]
  exact hcancelV

/-- **Hoffman's Chromatic Lower Bound (1970):** every proper `c`-coloring of a `d`-regular
real symmetric matrix (`d > 0`, `λ_min < 0`) satisfies `1 + d / (-λ_min) ≤ c`. -/
theorem hoffman_chromatic_bound [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {d : ℝ} (hd : 0 < d) (hreg : ∀ v : V, ∑ u : V, A v u = d)
    (hlam_neg : minEig hA < 0)
    {c : ℕ} (col : V → Fin c) (hprop : ∀ u v : V, col u = col v → A u v = 0) :
    1 + d / (-minEig hA) ≤ (c : ℝ) := by
  set lm : ℝ := minEig hA
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hpart : n = ∑ i : Fin c, ((Finset.univ.filter fun v => col v = i).card : ℝ) := by
    have hnat : Fintype.card V = ∑ i : Fin c, (Finset.univ.filter fun v => col v = i).card := by
      simpa [Finset.card_univ] using
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
          (f := col) (fun v _ => Finset.mem_univ _))
    change (Fintype.card V : ℝ) = ∑ i : Fin c, ((Finset.univ.filter fun v => col v = i).card : ℝ)
    rw [hnat, Nat.cast_sum]
  have hbound : n ≤ (c : ℝ) * (n * (-lm) / (d - lm)) := by
    conv_lhs => rw [hpart]
    calc ∑ i : Fin c, ((Finset.univ.filter fun v => col v = i).card : ℝ)
        ≤ ∑ _i : Fin c, n * (-lm) / (d - lm) := by
            refine Finset.sum_le_sum fun i _ => hoffman_ratio_bound hA hd hreg hlam_neg ?_
            intro u hu v hv
            exact hprop u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      _ = (c : ℝ) * (n * (-lm) / (d - lm)) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdenom : 0 < d - lm := by linarith
  have hmul : n * (d - lm) ≤ (c : ℝ) * n * (-lm) := by
    have := mul_le_mul_of_nonneg_right hbound (le_of_lt hdenom)
    have hcancel : (c : ℝ) * (n * (-lm) / (d - lm)) * (d - lm) = (c : ℝ) * n * (-lm) := by
      field_simp [ne_of_gt hdenom]
    linarith
  have hcancelN : d - lm ≤ (c : ℝ) * (-lm) := by nlinarith
  have hneg_pos : 0 < -lm := by linarith
  have hrew : 1 + d / (-lm) = (d - lm) / (-lm) := by
    have hlm0 : lm ≠ 0 := ne_of_lt hlam_neg
    field_simp [hlm0]
    ring
  rw [hrew, div_le_iff₀ hneg_pos]
  exact hcancelN

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_isHermitian_of_sym (D : Coverage.Digraph V)
    (hsym : ∀ u v : V, D.adj u v ↔ D.adj v u) :
    (SpectralPerron.adjMatrix D).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, SpectralPerron.adjMatrix]
  rw [hsym v u]

omit [DecidableEq V] in
lemma adjMatrix_row_sum (D : Coverage.Digraph V) (v : V) :
    ∑ u : V, SpectralPerron.adjMatrix D v u = ((D.outN {v}).card : ℝ) := by
  have hfilt : D.outN {v} = Finset.univ.filter (fun u => D.adj v u) := by
    ext u; simp [Coverage.Digraph.mem_outN]
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => by
    simp only [SpectralPerron.adjMatrix]
    split_ifs <;> simp

omit [DecidableEq V] in
lemma adjMatrix_col_sum (D : Coverage.Digraph V) (v : V) :
    ∑ u : V, SpectralPerron.adjMatrix D u v = ((D.inN {v}).card : ℝ) := by
  have hfilt : D.inN {v} = Finset.univ.filter (fun u => D.adj u v) := by
    ext u; simp [Coverage.Digraph.mem_inN]
  rw [hfilt, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => by
    simp only [SpectralPerron.adjMatrix]
    split_ifs <;> simp

/-- Digraph form of Hoffman's ratio bound for symmetric `d`-regular digraphs. -/
theorem hoffman_ratio_bound_digraph [Nonempty V] (D : Coverage.Digraph V)
    (hsym : ∀ u v : V, D.adj u v ↔ D.adj v u)
    {d : ℕ} (hd : 0 < d) (hreg : ∀ v : V, (D.outN {v}).card = d)
    (hlam_neg : minEig (adjMatrix_isHermitian_of_sym D hsym) < 0)
    {S : Finset V} (hS : D.IsIndep S) :
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) * (-minEig (adjMatrix_isHermitian_of_sym D hsym)) /
      ((d : ℝ) - minEig (adjMatrix_isHermitian_of_sym D hsym)) :=
  hoffman_ratio_bound (adjMatrix_isHermitian_of_sym D hsym) (Nat.cast_pos.mpr hd)
    (fun v => by rw [adjMatrix_row_sum, hreg v]) hlam_neg
    (fun u hu v hv => by simp [SpectralPerron.adjMatrix, hS u hu v hv])

/-- Digraph form of Hoffman's chromatic lower bound for symmetric `d`-regular digraphs. -/
theorem hoffman_chromatic_bound_digraph [Nonempty V] (D : Coverage.Digraph V)
    (hsym : ∀ u v : V, D.adj u v ↔ D.adj v u)
    {d : ℕ} (hd : 0 < d) (hreg : ∀ v : V, (D.outN {v}).card = d)
    (hlam_neg : minEig (adjMatrix_isHermitian_of_sym D hsym) < 0)
    {c : ℕ} (col : V → Fin c) (hprop : ∀ u v : V, D.adj u v → col u ≠ col v) :
    1 + (d : ℝ) / (-minEig (adjMatrix_isHermitian_of_sym D hsym)) ≤ (c : ℝ) :=
  hoffman_chromatic_bound (adjMatrix_isHermitian_of_sym D hsym) (Nat.cast_pos.mpr hd)
    (fun v => by rw [adjMatrix_row_sum, hreg v]) hlam_neg col
    (fun u v hcol => by
      simp only [SpectralPerron.adjMatrix]
      split_ifs with hadj
      · exact False.elim (hprop u v hadj hcol)
      · rfl)

end HoffmanBounds

/-! ## Section 3: Expander Mixing Lemma (Symmetric & Non-Normal SVD) & Non-Normal Inequalities -/

section ExpanderMixingAndSVD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Second singular value `σ₂(A, d) := σ₁(A - (d / n) J)` of a `d`-regular matrix (equal to the
operator 2-norm on `1⊥` for any matrix whose row and column sums equal `d`). -/
noncomputable def secondSingularVal [Nonempty V] (A : Matrix V V ℝ) (d : ℝ) : ℝ :=
  singularVal1 (deflate A (oneVec V) d)

lemma secondSingularVal_nonneg [Nonempty V] (A : Matrix V V ℝ) (d : ℝ) :
    0 ≤ secondSingularVal A d :=
  singularVal1_nonneg _

omit [DecidableEq V] in
lemma deflate_oneVec_eq (A : Matrix V V ℝ) (d : ℝ) :
    deflate A (oneVec V) d = A - (d / (Fintype.card V : ℝ)) • allOnesMat V := by
  ext i j
  simp [deflate, oneVec_dotProduct_self, Matrix.vecMulVec_apply, oneVec, allOnesMat]

lemma centered_quadForm_eq_sub [Nonempty V] (A : Matrix V V ℝ) {d : ℝ}
    (hrow : ∀ i : V, ∑ j : V, A i j = d) (hcol : ∀ j : V, ∑ i : V, A i j = d)
    (S T : Finset V) :
    (indVec S - ((S.card : ℝ) / (Fintype.card V : ℝ)) • oneVec V) ⬝ᵥ
      (deflate A (oneVec V) d *ᵥ
        (indVec T - ((T.card : ℝ) / (Fintype.card V : ℝ)) • oneVec V)) =
      (∑ u ∈ S, ∑ v ∈ T, A u v) -
        d / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1_pos : 0 < oneVec V ⬝ᵥ oneVec V := by rwa [oneVec_dotProduct_self]
  have hA1 : A *ᵥ oneVec V = d • oneVec V := by
    ext i; simp [Matrix.mulVec, dotProduct, oneVec, hrow i]
  have hAt1 : Aᵀ *ᵥ oneVec V = d • oneVec V := by
    ext j; simp [Matrix.mulVec, dotProduct, oneVec, hcol j]
  let B := deflate A (oneVec V) d
  have hB1 : B *ᵥ oneVec V = 0 := deflate_mulVec_self A h1_pos hA1
  have hBt1 : Bᵀ *ᵥ oneVec V = 0 := transpose_deflate_mulVec_self A h1_pos hAt1
  have h1By : oneVec V ⬝ᵥ (B *ᵥ indVec T) = 0 := by
    rw [dotProduct_mulVec_transpose, hBt1, zero_dotProduct]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hB1, smul_zero, sub_zero,
    sub_dotProduct, smul_dotProduct, h1By, smul_zero, sub_zero]
  change indVec S ⬝ᵥ (deflate A (oneVec V) d *ᵥ indVec T) = _
  rw [deflate_oneVec_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, indVec_quadForm_eq_sum]
  have hJ : indVec S ⬝ᵥ (allOnesMat V *ᵥ indVec T) = (S.card : ℝ) * (T.card : ℝ) := by
    rw [indVec_quadForm_eq_sum]
    simp [allOnesMat, Finset.sum_const, nsmul_eq_mul]
  rw [hJ]
  ring

/-- **Non-Normal Directed Expander Mixing Lemma (Matrix SVD Form):** for ANY real matrix `A`
(not assumed symmetric or normal!) with all row sums and column sums equal to `d`, for all
subsets `S, T ⊆ V`:
`|e(S, T) - (d / n) |S| |T|| ≤ σ₂(A, d) * √(|S| |T| (1 - |S|/n) (1 - |T|/n))`. -/
theorem directed_expander_mixing_svd_matrix [Nonempty V] (A : Matrix V V ℝ) {d : ℝ}
    (hrow : ∀ i : V, ∑ j : V, A i j = d) (hcol : ∀ j : V, ∑ i : V, A i j = d)
    (S T : Finset V) :
    |(∑ u ∈ S, ∑ v ∈ T, A u v) -
        d / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ)| ≤
      secondSingularVal A d *
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
          (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
          (1 - (T.card : ℝ) / (Fintype.card V : ℝ))) := by
  let x := indVec S - ((S.card : ℝ) / (Fintype.card V : ℝ)) • oneVec V
  let y := indVec T - ((T.card : ℝ) / (Fintype.card V : ℝ)) • oneVec V
  have hbil := abs_bilinear_le_singularVal1 (deflate A (oneVec V) d) x y
  rw [centered_quadForm_eq_sub A hrow hcol S T, centered_indVec_normSq S,
    centered_indVec_normSq T] at hbil
  have hs_nn : 0 ≤ (S.card : ℝ) * (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) := by
    rw [← centered_indVec_normSq S]; exact dotProduct_self_nonneg x
  have ht_nn : 0 ≤ (T.card : ℝ) * (1 - (T.card : ℝ) / (Fintype.card V : ℝ)) := by
    rw [← centered_indVec_normSq T]; exact dotProduct_self_nonneg y
  rw [mul_assoc (singularVal1 (deflate A (oneVec V) d)), ← Real.sqrt_mul hs_nn] at hbil
  have hprod : (S.card : ℝ) * (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
      ((T.card : ℝ) * (1 - (T.card : ℝ) / (Fintype.card V : ℝ))) =
      (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
        (1 - (T.card : ℝ) / (Fintype.card V : ℝ)) := by ring
  rw [hprod] at hbil
  simpa only [mul_assoc, secondSingularVal] using hbil

/-- **Symmetric Expander Mixing Lemma (Alon–Chung 1988):** for any `d`-regular real symmetric
matrix `A` with second-largest absolute eigenvalue `λ = maxAbsEig (deflate A oneVec d)` on `1⊥`,
for all `S, T ⊆ V`:
`|e(S, T) - (d / n) |S| |T|| ≤ λ * √(|S| |T| (1 - |S|/n) (1 - |T|/n)) ≤ λ * √(|S| |T|)`. -/
theorem expander_mixing_lemma [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {d : ℝ}
    (hreg : ∀ i : V, ∑ j : V, A i j = d) (S T : Finset V) :
    let lam := maxAbsEig (deflate_isHermitian hA (oneVec V) d)
    |(∑ u ∈ S, ∑ v ∈ T, A u v) -
        d / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ)| ≤
      lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
        (1 - (T.card : ℝ) / (Fintype.card V : ℝ))) ∧
      lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
        (1 - (T.card : ℝ) / (Fintype.card V : ℝ))) ≤
      lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  have hcol : ∀ j : V, ∑ i : V, A i j = d := fun j => by
    calc ∑ i : V, A i j = ∑ i : V, A j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := congr_fun (congr_fun hA.eq i) j
          simpa [Matrix.conjTranspose_apply, star_trivial] using h.symm
      _ = d := hreg j
  have hsvd := directed_expander_mixing_svd_matrix A hreg hcol S T
  have heq : secondSingularVal A d = maxAbsEig (deflate_isHermitian hA (oneVec V) d) :=
    singularVal1_eq_maxAbsEig_of_isHermitian (deflate_isHermitian hA (oneVec V) d)
  rw [heq] at hsvd
  refine ⟨hsvd, ?_⟩
  apply mul_le_mul_of_nonneg_left _ (maxAbsEig_nonneg _)
  apply Real.sqrt_le_sqrt
  have h1S : 0 ≤ 1 - (S.card : ℝ) / (Fintype.card V : ℝ) := by
    have hle : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ S
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have : (S.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 := (div_le_one hn).mpr hle
    linarith
  have h1T : 0 ≤ 1 - (T.card : ℝ) / (Fintype.card V : ℝ) := by
    have hle : (T.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ T
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have : (T.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 := (div_le_one hn).mpr hle
    linarith
  have h1S_le : 1 - (S.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
    have : 0 ≤ (S.card : ℝ) / (Fintype.card V : ℝ) := by positivity
    linarith
  have h1T_le : 1 - (T.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
    have : 0 ≤ (T.card : ℝ) / (Fintype.card V : ℝ) := by positivity
    linarith
  have hprod_le : (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
      (1 - (T.card : ℝ) / (Fintype.card V : ℝ)) ≤ 1 := by nlinarith
  have hst_nn : 0 ≤ (S.card : ℝ) * (T.card : ℝ) := by positivity
  nlinarith

/-- Number of directed arcs from `S` to `T` in a loopless digraph `D`. -/
noncomputable def arcCount (D : Coverage.Digraph V) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p => D.adj p.1 p.2).card

omit [Fintype V] [DecidableEq V] in
lemma sum_adjMatrix_eq_arcCount (D : Coverage.Digraph V) (S T : Finset V) :
    ∑ u ∈ S, ∑ v ∈ T, SpectralPerron.adjMatrix D u v = (arcCount D S T : ℝ) := by
  rw [arcCount, Finset.card_filter, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => by
    simp only [SpectralPerron.adjMatrix]
    split_ifs <;> simp

/-- **Non-Normal Directed Expander Mixing Lemma (`Coverage.Digraph V`):** for ANY `d`-regular
digraph `D` (all out-degrees and in-degrees equal to `d`, NOT assumed symmetric or normal!),
for all subsets `S, T ⊆ V`:
`|e⁺(S, T) - (d / n) |S| |T|| ≤ σ₂(A_D, d) * √(|S| |T| (1 - |S|/n) (1 - |T|/n))`. -/
theorem directed_expander_mixing_svd [Nonempty V] (D : Coverage.Digraph V) {d : ℕ}
    (hout : ∀ v : V, (D.outN {v}).card = d) (hin : ∀ v : V, (D.inN {v}).card = d)
    (S T : Finset V) :
    |(arcCount D S T : ℝ) -
        (d : ℝ) / (Fintype.card V : ℝ) * (S.card : ℝ) * (T.card : ℝ)| ≤
      secondSingularVal (SpectralPerron.adjMatrix D) (d : ℝ) *
        Real.sqrt ((S.card : ℝ) * (T.card : ℝ) *
          (1 - (S.card : ℝ) / (Fintype.card V : ℝ)) *
          (1 - (T.card : ℝ) / (Fintype.card V : ℝ))) := by
  rw [← sum_adjMatrix_eq_arcCount]
  exact directed_expander_mixing_svd_matrix (SpectralPerron.adjMatrix D)
    (fun v => by rw [adjMatrix_row_sum, hout v])
    (fun v => by rw [adjMatrix_col_sum, hin v]) S T

/-- Matrix form of the zero-arc pair bound: if `e(S, T) = 0` for a `d`-regular matrix `A`, then
`d² |S| |T| ≤ σ₂(A, d)² (n - |S|) (n - |T|)`. -/
theorem directed_spectral_no_arcs_bound_matrix [Nonempty V] (A : Matrix V V ℝ) {d : ℝ}
    (hrow : ∀ i : V, ∑ j : V, A i j = d) (hcol : ∀ j : V, ∑ i : V, A i j = d)
    {S T : Finset V} (hzero : ∑ u ∈ S, ∑ v ∈ T, A u v = 0) :
    d ^ 2 * (S.card : ℝ) * (T.card : ℝ) ≤
      (secondSingularVal A d) ^ 2 *
        ((Fintype.card V : ℝ) - (S.card : ℝ)) *
        ((Fintype.card V : ℝ) - (T.card : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := (S.card : ℝ)
  set t : ℝ := (T.card : ℝ)
  set σ : ℝ := secondSingularVal A d
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have ht_nn : 0 ≤ t := Nat.cast_nonneg _
  have hs_le : s ≤ n := Nat.cast_le.mpr (Finset.card_le_univ S)
  have ht_le : t ≤ n := Nat.cast_le.mpr (Finset.card_le_univ T)
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero, zero_mul]
    have h1 : 0 ≤ n - 0 := by linarith
    have h2 : 0 ≤ n - t := by linarith
    positivity
  by_cases ht0 : t = 0
  · rw [ht0, mul_zero]
    have h1 : 0 ≤ n - s := by linarith
    have h2 : 0 ≤ n - 0 := by linarith
    positivity
  have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
  have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
  have he := directed_expander_mixing_svd_matrix A hrow hcol S T
  rw [hzero, zero_sub, abs_neg] at he
  change |d / n * s * t| ≤ σ * Real.sqrt (s * t * (1 - s / n) * (1 - t / n)) at he
  have hrad_nn : 0 ≤ s * t * (1 - s / n) * (1 - t / n) := by
    have h1 : 0 ≤ 1 - s / n := by
      have : s / n ≤ 1 := (div_le_one hn_pos).mpr hs_le; linarith
    have h2 : 0 ≤ 1 - t / n := by
      have : t / n ≤ 1 := (div_le_one hn_pos).mpr ht_le; linarith
    positivity
  have hsq : (d / n * s * t) ^ 2 ≤ (σ * Real.sqrt (s * t * (1 - s / n) * (1 - t / n))) ^ 2 := by
    have h1 : |d / n * s * t| ^ 2 ≤ (σ * Real.sqrt (s * t * (1 - s / n) * (1 - t / n))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) he 2
    rwa [sq_abs] at h1
  rw [mul_pow σ, Real.sq_sqrt hrad_nn] at hsq
  have hmul : (d / n * s * t) ^ 2 * n ^ 2 ≤
      σ ^ 2 * (s * t * (1 - s / n) * (1 - t / n)) * n ^ 2 :=
    mul_le_mul_of_nonneg_right hsq (sq_nonneg n)
  have hlhs : (d / n * s * t) ^ 2 * n ^ 2 = (s * t) * (d ^ 2 * s * t) := by
    field_simp [ne_of_gt hn_pos]
  have hrhs : σ ^ 2 * (s * t * (1 - s / n) * (1 - t / n)) * n ^ 2 =
      (s * t) * (σ ^ 2 * (n - s) * (n - t)) := by
    field_simp [ne_of_gt hn_pos]
  rw [hlhs, hrhs] at hmul
  exact le_of_mul_le_mul_left hmul (mul_pos hs_pos ht_pos)

/-- **Non-Normal Directed Disjoint-Pair Bound:** if `e⁺(S, T) = 0` in a `d`-regular digraph `D`,
then `d² |S| |T| ≤ σ₂(A_D, d)² (n - |S|) (n - |T|)`. -/
theorem directed_spectral_no_arcs_bound [Nonempty V] (D : Coverage.Digraph V) {d : ℕ}
    (hout : ∀ v : V, (D.outN {v}).card = d) (hin : ∀ v : V, (D.inN {v}).card = d)
    {S T : Finset V} (hzero : arcCount D S T = 0) :
    (d : ℝ) ^ 2 * (S.card : ℝ) * (T.card : ℝ) ≤
      (secondSingularVal (SpectralPerron.adjMatrix D) (d : ℝ)) ^ 2 *
        ((Fintype.card V : ℝ) - (S.card : ℝ)) *
        ((Fintype.card V : ℝ) - (T.card : ℝ)) :=
  directed_spectral_no_arcs_bound_matrix (SpectralPerron.adjMatrix D)
    (fun v => by rw [adjMatrix_row_sum, hout v])
    (fun v => by rw [adjMatrix_col_sum, hin v])
    (by rw [sum_adjMatrix_eq_arcCount, hzero, Nat.cast_zero])

/-- Matrix form of the non-normal directed independent-set bound:
`|S| ≤ n * σ₂(A, d) / (d + σ₂(A, d))`. -/
theorem directed_spectral_indep_bound_matrix [Nonempty V] (A : Matrix V V ℝ) {d : ℝ}
    (hrow : ∀ i : V, ∑ j : V, A i j = d) (hcol : ∀ j : V, ∑ i : V, A i j = d)
    (hpos : 0 < d + secondSingularVal A d)
    {S : Finset V} (hS : ∀ u ∈ S, ∀ v ∈ S, A u v = 0) :
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) * secondSingularVal A d /
      (d + secondSingularVal A d) := by
  have hzero : ∑ u ∈ S, ∑ v ∈ S, A u v = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => hS u hu v hv
  have h := directed_spectral_no_arcs_bound_matrix A hrow hcol hzero
  set n : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := (S.card : ℝ)
  set σ : ℝ := secondSingularVal A d
  have hs_le : s ≤ n := Nat.cast_le.mpr (Finset.card_le_univ S)
  have hσ_nn : 0 ≤ σ := secondSingularVal_nonneg A d
  have hsq : (d * s) ^ 2 ≤ (σ * (n - s)) ^ 2 := by nlinarith
  have hlin : d * s ≤ σ * (n - s) := by
    have hrhs : 0 ≤ σ * (n - s) := mul_nonneg hσ_nn (sub_nonneg.mpr hs_le)
    nlinarith
  rw [le_div_iff₀ hpos]
  linarith

/-- **Non-Normal Directed Independent-Set Bound:** every independent set `S` in a `d`-regular
digraph (`d > 0`) satisfies `|S| ≤ n * σ₂(A_D, d) / (d + σ₂(A_D, d))`. -/
theorem directed_spectral_indep_bound [Nonempty V] (D : Coverage.Digraph V) {d : ℕ} (hd : 0 < d)
    (hout : ∀ v : V, (D.outN {v}).card = d) (hin : ∀ v : V, (D.inN {v}).card = d)
    {S : Finset V} (hS : D.IsIndep S) :
    (S.card : ℝ) ≤ (Fintype.card V : ℝ) *
      secondSingularVal (SpectralPerron.adjMatrix D) (d : ℝ) /
      ((d : ℝ) + secondSingularVal (SpectralPerron.adjMatrix D) (d : ℝ)) :=
  directed_spectral_indep_bound_matrix (SpectralPerron.adjMatrix D)
    (fun v => by rw [adjMatrix_row_sum, hout v])
    (fun v => by rw [adjMatrix_col_sum, hin v])
    (by
      have h1 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have h2 := secondSingularVal_nonneg (SpectralPerron.adjMatrix D) (d : ℝ)
      linarith)
    (fun u hu v hv => by simp [SpectralPerron.adjMatrix, hS u hu v hv])

/-- **Sharp Second-Singular-Value Lower Bound:** for any `d`-regular `{0, 1}` matrix `A` on
`n ≥ 2` vertices, `d * (n - d) / (n - 1) ≤ σ₂(A, d)²` (from `Tr(Bᵀ B) = d n - d²`). -/
theorem second_singular_value_lower_bound [Nonempty V] (A : Matrix V V ℝ)
    (hcard : 2 ≤ Fintype.card V)
    (h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1)
    {d : ℝ} (hrow : ∀ i : V, ∑ j : V, A i j = d) :
    d * ((Fintype.card V : ℝ) - d) / ((Fintype.card V : ℝ) - 1) ≤
      (secondSingularVal A d) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn1_pos : 0 < n - 1 := by
    have : (2 : ℝ) ≤ n := by
      change ((2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ)
      exact Nat.cast_le.mpr hcard
    linarith
  let B := deflate A (oneVec V) d
  have hB1 : B *ᵥ oneVec V = 0 := by
    refine deflate_mulVec_self A (by rwa [oneVec_dotProduct_self]) ?_
    ext i; simp [Matrix.mulVec, dotProduct, oneVec, hrow i]
  have hfrob : frobSq B = d * (n - d) := by
    rw [show B = A - (d / n) • allOnesMat V from deflate_oneVec_eq A d]
    unfold frobSq
    have hsq_A : ∀ i j : V, (A i j) ^ 2 = A i j := fun i j => by
      rcases h01 i j with h | h <;> simp [h]
    have hexpand : ∀ i j : V,
        ((A - (d / n) • allOnesMat V) i j) ^ 2 =
          A i j - 2 * (d / n) * A i j + (d / n) ^ 2 := fun i j => by
      simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply, smul_eq_mul,
        mul_one]
      have h := hsq_A i j
      nlinarith
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hn_pos]
    ring
  have hBTB := isHermitian_transpose_mul_self B
  have hBTB_nn : ∀ k : V, 0 ≤ hBTB.eigenvalues k :=
    (posSemidef_transpose_mul_self B).eigenvalues_nonneg
  have hex_zero : ∃ k₀ : V, hBTB.eigenvalues k₀ = 0 := by
    have hquad0 : oneVec V ⬝ᵥ ((Bᵀ * B) *ᵥ oneVec V) = 0 := by
      rw [← Matrix.mulVec_mulVec, hB1, Matrix.mulVec_zero, dotProduct_zero]
    rw [quadForm_eq_sum_eigenvalues hBTB (oneVec V)] at hquad0
    have hsum_pos : 0 < ∑ k : V, (eigCoords hBTB (oneVec V) k) ^ 2 := by
      rw [sum_sq_eigCoords hBTB (oneVec V), oneVec_dotProduct_self]; exact hn_pos
    by_contra hall
    push Not at hall
    have hpos : ∃ k : V, 0 < (eigCoords hBTB (oneVec V) k) ^ 2 := by
      by_contra hno
      push Not at hno
      have := Finset.sum_nonpos (s := Finset.univ) fun k _ => hno k
      linarith
    obtain ⟨k, hk⟩ := hpos
    have hlam_pos : 0 < hBTB.eigenvalues k := lt_of_le_of_ne (hBTB_nn k) (Ne.symm (hall k))
    have hgt : 0 < ∑ j : V, hBTB.eigenvalues j * (eigCoords hBTB (oneVec V) j) ^ 2 :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hBTB_nn j) (sq_nonneg _))
        ⟨k, Finset.mem_univ k, mul_pos hlam_pos hk⟩
    linarith
  obtain ⟨k₀, hk₀⟩ := hex_zero
  have htr_le : (Bᵀ * B).trace ≤ (n - 1) * maxEig hBTB := by
    rw [trace_eq_sum_eigenvalues hBTB]
    have hsplit : ∑ k : V, hBTB.eigenvalues k =
        ∑ k ∈ Finset.univ.erase k₀, hBTB.eigenvalues k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀, zero_add]
    rw [hsplit]
    calc ∑ k ∈ Finset.univ.erase k₀, hBTB.eigenvalues k
        ≤ ∑ _k ∈ Finset.univ.erase k₀, maxEig hBTB :=
          Finset.sum_le_sum fun k _ => eigenvalue_le_maxEig hBTB k
      _ = ((Finset.univ.erase k₀).card : ℝ) * maxEig hBTB := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (n - 1) * maxEig hBTB := by
          congr 1
          rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
            Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [← frobSq_eq_trace_transpose_mul, hfrob] at htr_le
  rw [secondSingularVal, singularVal1_sq, div_le_iff₀ hn1_pos]
  linarith

/-- Digraph form of the sharp second-singular-value lower bound. -/
theorem second_singular_value_lower_bound_digraph [Nonempty V] (D : Coverage.Digraph V)
    (hcard : 2 ≤ Fintype.card V) {d : ℕ} (hout : ∀ v : V, (D.outN {v}).card = d) :
    (d : ℝ) * ((Fintype.card V : ℝ) - (d : ℝ)) / ((Fintype.card V : ℝ) - 1) ≤
      (secondSingularVal (SpectralPerron.adjMatrix D) (d : ℝ)) ^ 2 :=
  second_singular_value_lower_bound (SpectralPerron.adjMatrix D) hcard
    (fun i j => by simp only [SpectralPerron.adjMatrix]; split_ifs <;> simp)
    (fun v => by rw [adjMatrix_row_sum, hout v])

/-- **Numerical Radius Bound:** `|x ⬝ᵥ (A *ᵥ x)| ≤ σ₁(A) * (x ⬝ᵥ x)` for every real matrix `A`
and vector `x` (so `max_{‖x‖=1} |⟨x, A x⟩| ≤ σ₁(A)`). -/
theorem numerical_radius_le_singularVal1 [Nonempty V] (A : Matrix V V ℝ) (x : V → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ singularVal1 A * (x ⬝ᵥ x) := by
  have h := abs_bilinear_le_singularVal1 A x x
  rw [mul_assoc, Real.mul_self_sqrt (dotProduct_self_nonneg x)] at h
  exact h

/-- **Hermitization Spectral Bound:** `λ_max((A + Aᵀ)/2) ≤ σ₁(A)` and
`max_k |λ_k((A + Aᵀ)/2)| ≤ σ₁(A)` for every real square matrix `A`. -/
theorem symmetrized_spectral_le_singular [Nonempty V] (A : Matrix V V ℝ) :
    maxEig (SpectralPerron.symPart_isHermitian A) ≤ singularVal1 A ∧
      maxAbsEig (SpectralPerron.symPart_isHermitian A) ≤ singularVal1 A := by
  have hmax_abs : maxAbsEig (SpectralPerron.symPart_isHermitian A) ≤ singularVal1 A := by
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => |(SpectralPerron.symPart_isHermitian A).eigenvalues j|)
    change Finset.univ.sup' Finset.univ_nonempty
      (fun j => |(SpectralPerron.symPart_isHermitian A).eigenvalues j|) ≤ singularVal1 A
    rw [hk]
    let ek := eigVec (SpectralPerron.symPart_isHermitian A) k
    have hek1 : ek ⬝ᵥ ek = 1 := by
      simpa using dotProduct_eigVec (SpectralPerron.symPart_isHermitian A) k k
    have hq : ek ⬝ᵥ (A *ᵥ ek) = (SpectralPerron.symPart_isHermitian A).eigenvalues k := by
      rw [SpectralPerron.dotProduct_mulVec_eq_symPart,
        mulVec_eigVec (SpectralPerron.symPart_isHermitian A) k,
        dotProduct_smul, smul_eq_mul, hek1, mul_one]
    have h := numerical_radius_le_singularVal1 A ek
    rwa [hq, hek1, mul_one] at h
  refine ⟨?_, hmax_abs⟩
  rw [maxEig_le_iff]
  intro x
  rw [← SpectralPerron.dotProduct_mulVec_eq_symPart]
  exact (le_abs_self _).trans (numerical_radius_le_singularVal1 A x)

/-- **Real Eigenvalue vs. Singular Value:** every real eigenvalue `λ` of `A` satisfies
`|λ| ≤ σ₁(A)`. -/
theorem eig_abs_le_sigma1 [Nonempty V] (A : Matrix V V ℝ) {lam : ℝ} {z : V → ℝ}
    (hz : z ≠ 0) (heig : A *ᵥ z = lam • z) :
    |lam| ≤ singularVal1 A := by
  have hz_pos : 0 < z ⬝ᵥ z := (dotProduct_self_pos_iff z).mpr hz
  have h := mulVec_normSq_le_singularVal1_sq A z
  rw [heig, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hsq : |lam| ^ 2 ≤ (singularVal1 A) ^ 2 := by
    rw [sq_abs]; nlinarith
  nlinarith [abs_nonneg lam, singularVal1_nonneg A]

/-- **Complex Eigenvalue vs. Singular Value:** every complex eigenvalue `λ` of any real matrix `A`
satisfies `‖λ‖ ≤ σ₁(A)`. -/
theorem complex_eig_norm_le_sigma1 [Nonempty V] (A : Matrix V V ℝ) {lam : ℂ} {z : V → ℂ}
    (hz : z ≠ 0) (heig : (A.map Complex.ofReal) *ᵥ z = lam • z) :
    ‖lam‖ ≤ singularVal1 A := by
  let x : V → ℝ := fun i => (z i).re
  let y : V → ℝ := fun i => (z i).im
  have hre_mv : ∀ i : V, (((A.map Complex.ofReal) *ᵥ z) i).re = (A *ᵥ x) i := by
    intro i
    simp [Matrix.mulVec, dotProduct, x, Complex.re_sum]
  have him_mv : ∀ i : V, (((A.map Complex.ofReal) *ᵥ z) i).im = (A *ᵥ y) i := by
    intro i
    simp [Matrix.mulVec, dotProduct, y, Complex.im_sum]
  have hlhs : ∑ i : V, Complex.normSq (((A.map Complex.ofReal) *ᵥ z) i) =
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) + (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
    rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_apply, hre_mv i, him_mv i]; ring
  have hrhs : ∑ i : V, Complex.normSq ((lam • z) i) =
      Complex.normSq lam * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      x, y]
    ring
  have hnorm_eq : Complex.normSq lam * (x ⬝ᵥ x + y ⬝ᵥ y) =
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) + (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
    rw [← hrhs, ← heig, hlhs]
  have hbound : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) + (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤
      (singularVal1 A) ^ 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    linarith [mulVec_normSq_le_singularVal1_sq A x, mulVec_normSq_le_singularVal1_sq A y]
  have hxy_pos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    have hne : ∃ i : V, z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨i, hi⟩ := hne
    have hns : 0 < Complex.normSq (z i) := Complex.normSq_pos.mpr hi
    have hsum : x ⬝ᵥ x + y ⬝ᵥ y = ∑ j : V, Complex.normSq (z j) := by
      rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [Complex.normSq_apply, x, y, sq]
    rw [hsum]
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ i, hns⟩
  have hsq : ‖lam‖ ^ 2 ≤ (singularVal1 A) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    nlinarith
  nlinarith [norm_nonneg lam, singularVal1_nonneg A]

/-- **Perron–Frobenius ↔ Singular-Value Bridge:** for every irreducible nonnegative matrix `A`,
`perronRoot A ≤ σ₁(A)`. -/
theorem perronRoot_le_singularVal1 [Nonempty V] {A : Matrix V V ℝ}
    (hA : SpectralPerron.IsIrreducible A) :
    SpectralPerron.perronRoot A ≤ singularVal1 A :=
  (SpectralPerron.perronRoot_le_max_eigenvalue_symPart hA).trans
    (symmetrized_spectral_le_singular A).1

end ExpanderMixingAndSVD

/-! ## Section 4: Discrete Laplacian, Algebraic Connectivity, & Two-Sided Cheeger Inequalities -/

section LaplacianAndCheeger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial graph Laplacian `L = D - W` of a weight matrix `W`. -/
noncomputable def laplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (wdeg W) - W

/-- Normalized graph Laplacian `ℒ = I - D⁻¹/² W D⁻¹/²` of a weight matrix `W`. -/
noncomputable def normLap (W : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - normAdj W

/-- Cut weight `∑ u ∈ S, ∑ v ∈ T, W u v` between vertex subsets `S, T`. -/
noncomputable def cutWeight (W : Matrix V V ℝ) (S T : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, W u v

/-- Square-root degree vector `v ↦ √(wdeg W v)`. -/
noncomputable def dSqrt (W : Matrix V V ℝ) : V → ℝ :=
  fun v => Real.sqrt (wdeg W v)

/-- Nonempty proper subsets `{S ⊆ V | S ≠ ∅ ∧ S ≠ univ}`. -/
def properNonemptySubsets (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.filter fun S => S.Nonempty ∧ S ≠ Finset.univ

lemma properNonemptySubsets_nonempty (hcard : 2 ≤ Fintype.card V) :
    (properNonemptySubsets V).Nonempty := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨{u}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty u, ?_⟩⟩
  intro heq
  have hv : v ∈ ({u} : Finset V) := by rw [heq]; exact Finset.mem_univ v
  exact huv (Finset.mem_singleton.mp hv).symm

/-- Second-smallest Rayleigh quotient `λ₂(M)` on the orthogonal complement `u⊥`. -/
noncomputable def lambda2Perp (M : Matrix V V ℝ) (u : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ x ⬝ᵥ u = 0 ∧ r = (x ⬝ᵥ (M *ᵥ x)) / (x ⬝ᵥ x)}

/-- Algebraic connectivity `λ₂(L)` of the combinatorial Laplacian `L = D - W`. -/
noncomputable def algConn (W : Matrix V V ℝ) : ℝ :=
  lambda2Perp (laplacian W) (oneVec V)

/-- Normalized algebraic connectivity `λ₂(ℒ)` of the normalized Laplacian `ℒ = I - D⁻¹/² W D⁻¹/²`. -/
noncomputable def normAlgConn (W : Matrix V V ℝ) : ℝ :=
  lambda2Perp (normLap W) (dSqrt W)

/-- Cheeger conductance `h(W) = min_{∅ ≠ S ⊂neq V} W(S, Sᶜ) / min(vol(S), vol(Sᶜ))`. -/
noncomputable def cheegerConst (W : Matrix V V ℝ) : ℝ :=
  if h : (properNonemptySubsets V).Nonempty then
    (properNonemptySubsets V).inf' h fun S =>
      cutWeight W S Sᶜ / min (vol W S) (vol W Sᶜ)
  else 0

lemma laplacian_isHermitian {W : Matrix V V ℝ} (hW : W.IsHermitian) :
    (laplacian W).IsHermitian := by
  have hd : (Matrix.diagonal (wdeg W)).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  exact isHermitian_sub hd hW

lemma normLap_isHermitian {W : Matrix V V ℝ} (hW : W.IsHermitian) :
    (normLap W).IsHermitian := by
  have h1 : (1 : Matrix V V ℝ).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply, eq_comm]
  exact isHermitian_sub h1 (normAdj_isHermitian hW)

lemma laplacian_mulVec_oneVec (W : Matrix V V ℝ) :
    laplacian W *ᵥ oneVec V = 0 := by
  rw [laplacian, Matrix.sub_mulVec]
  ext u
  simp [Matrix.mulVec, dotProduct, oneVec, Matrix.diagonal_apply]
  rw [wdeg, sub_self]

lemma normLap_mulVec_dSqrt {W : Matrix V V ℝ} (hdeg : ∀ v : V, 0 < wdeg W v) :
    normLap W *ᵥ dSqrt W = 0 := by
  rw [normLap, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h := normAdj_mulVec_sqrtDeg hdeg
  change normAdj W *ᵥ dSqrt W = dSqrt W at h
  rw [h, sub_self]

/-- **Laplacian Quadratic Form Identity:**
`x ⬝ᵥ (L *ᵥ x) = (1 / 2) * ∑ u, ∑ v, W u v * (x u - x v)²` for every symmetric `W`. -/
theorem laplacian_quadForm_eq_half_sum_sq {W : Matrix V V ℝ} (hW : W.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (laplacian W *ᵥ x) = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 := by
  have hsym : ∀ u v : V, W u v = W v u := fun u v => by
    have h := congr_fun (congr_fun hW.eq u) v
    simpa [Matrix.conjTranspose_apply, star_trivial] using h.symm
  have hcol : ∀ v : V, ∑ u : V, W u v = wdeg W v := fun v => by
    unfold wdeg
    exact Finset.sum_congr rfl fun u _ => hsym u v
  have hlhs : x ⬝ᵥ (laplacian W *ᵥ x) =
      (∑ u : V, wdeg W u * (x u) ^ 2) - ∑ u : V, ∑ v : V, W u v * x u * x v := by
    rw [laplacian, Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    · simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun u _ => by ring
    · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hrhs : ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 =
      2 * (∑ u : V, wdeg W u * (x u) ^ 2) - 2 * ∑ u : V, ∑ v : V, W u v * x u * x v := by
    have hexp : ∀ u v : V,
        W u v * (x u - x v) ^ 2 =
          W u v * (x u) ^ 2 + W u v * (x v) ^ 2 - 2 * (W u v * x u * x v) := fun u v => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ u : V, ∑ v : V, W u v * (x u) ^ 2 = ∑ u : V, wdeg W u * (x u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]; rfl
    have hB : ∑ u : V, ∑ v : V, W u v * (x v) ^ 2 = ∑ v : V, wdeg W v * (x v) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul, hcol v]
    rw [hA, hB]
    ring
  rw [hlhs, hrhs]
  ring

lemma laplacian_quadForm_nonneg {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (laplacian W *ᵥ x) := by
  rw [laplacian_quadForm_eq_half_sum_sq hW x]
  have h : 0 ≤ ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hnn u v) (sq_nonneg _)
  linarith

lemma normLap_quadForm_eq_laplacian {W : Matrix V V ℝ} (hdeg : ∀ v : V, 0 < wdeg W v)
    (y : V → ℝ) :
    y ⬝ᵥ (normLap W *ᵥ y) =
      (fun v => y v / dSqrt W v) ⬝ᵥ (laplacian W *ᵥ (fun v => y v / dSqrt W v)) := by
  let x : V → ℝ := fun v => y v / dSqrt W v
  have hsu : ∀ u : V, dSqrt W u ≠ 0 := fun u => ne_of_gt (Real.sqrt_pos.mpr (hdeg u))
  have hsq : ∀ u : V, wdeg W u * (x u) ^ 2 = (y u) ^ 2 := fun u => by
    simp only [x, dSqrt, div_pow, Real.sq_sqrt (le_of_lt (hdeg u))]
    field_simp [ne_of_gt (hdeg u)]
  rw [normLap, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
    laplacian, Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  · simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := hsq u
    change y u * y u = (y u / dSqrt W u) * (wdeg W u * (y u / dSqrt W u))
    linarith [sq (y u), sq (x u)]
  · simp only [dotProduct, Matrix.mulVec, normAdj, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [dSqrt]
    field_simp [hsu u, hsu v]

lemma normLap_quadForm_eq_half_sum_sq {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hdeg : ∀ v : V, 0 < wdeg W v) (y : V → ℝ) :
    y ⬝ᵥ (normLap W *ᵥ y) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        W u v * (y u / dSqrt W u - y v / dSqrt W v) ^ 2 := by
  rw [normLap_quadForm_eq_laplacian hdeg y, laplacian_quadForm_eq_half_sum_sq hW]

lemma normLap_quadForm_nonneg {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (hdeg : ∀ v : V, 0 < wdeg W v) (y : V → ℝ) :
    0 ≤ y ⬝ᵥ (normLap W *ᵥ y) := by
  rw [normLap_quadForm_eq_laplacian hdeg y]
  exact laplacian_quadForm_nonneg hW hnn _

lemma normLap_quadForm_le_two_mul {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (hdeg : ∀ v : V, 0 < wdeg W v) (y : V → ℝ) :
    y ⬝ᵥ (normLap W *ᵥ y) ≤ 2 * (y ⬝ᵥ y) := by
  rw [normLap_quadForm_eq_half_sum_sq hW hdeg y]
  let x : V → ℝ := fun v => y v / dSqrt W v
  have hsym : ∀ u v : V, W u v = W v u := fun u v => by
    have h := congr_fun (congr_fun hW.eq u) v
    simpa [Matrix.conjTranspose_apply, star_trivial] using h.symm
  have hcol : ∀ v : V, ∑ u : V, W u v = wdeg W v := fun v => by
    unfold wdeg; exact Finset.sum_congr rfl fun u _ => hsym u v
  have hstep : ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 ≤
      ∑ u : V, ∑ v : V, W u v * (2 * (x u) ^ 2 + 2 * (x v) ^ 2) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x u + x v)]) (hnn u v)
  have heq : ∑ u : V, ∑ v : V, W u v * (2 * (x u) ^ 2 + 2 * (x v) ^ 2) =
      4 * ∑ u : V, wdeg W u * (x u) ^ 2 := by
    have hsplit : ∀ u v : V, W u v * (2 * (x u) ^ 2 + 2 * (x v) ^ 2) =
        2 * (W u v * (x u) ^ 2) + 2 * (W u v * (x v) ^ 2) := fun u v => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ u : V, ∑ v : V, W u v * (x u) ^ 2 = ∑ u : V, wdeg W u * (x u) ^ 2 :=
      Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]; rfl
    have hB : ∑ u : V, ∑ v : V, W u v * (x v) ^ 2 = ∑ v : V, wdeg W v * (x v) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul, hcol v]
    rw [hA, hB]; ring
  have hnorm : ∑ u : V, wdeg W u * (x u) ^ 2 = y ⬝ᵥ y := by
    rw [dotProduct_self_eq_sum_sq]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [x, dSqrt, div_pow, Real.sq_sqrt (le_of_lt (hdeg u))]
    field_simp [ne_of_gt (hdeg u)]
  change (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 ≤ 2 * (y ⬝ᵥ y)
  linarith [hstep, heq, hnorm]

/-- **Fiedler Vector Existence & Shift Characterization of `lambda2Perp`:** for any real symmetric
matrix `M` on `|V| ≥ 2` with `M *ᵥ u = 0` (`u ⬝ᵥ u > 0`), `lambda2Perp M u` is attained by a unit
eigenvector `f ⊥ u` of `M` (and satisfies `λ₂ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)` for all `x ⊥ u`). -/
theorem exists_fiedler_vec [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) {u : V → ℝ} (hu : 0 < u ⬝ᵥ u) (hMu : M *ᵥ u = 0) :
    ∃ f : V → ℝ, f ⬝ᵥ f = 1 ∧ f ⬝ᵥ u = 0 ∧
      M *ᵥ f = lambda2Perp M u • f ∧
      (∀ x : V → ℝ, x ⬝ᵥ u = 0 → lambda2Perp M u * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) := by
  let c : ℝ := maxEig hM + 1
  let S : Matrix V V ℝ := M + (c / (u ⬝ᵥ u)) • Matrix.vecMulVec u u
  have hS : S.IsHermitian := isHermitian_add hM (isHermitian_smul _ (vecMulVec_isHermitian u))
  have hSu : S *ᵥ u = c • u := by
    rw [Matrix.add_mulVec, hMu, zero_add, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul,
      div_mul_cancel₀ _ (ne_of_gt hu)]
  have hSorth : ∀ x : V → ℝ, x ⬝ᵥ u = 0 → S *ᵥ x = M *ᵥ x := fun x hx => by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_comm u x, hx,
      zero_smul, smul_zero, add_zero]
  -- Existence of a nonzero vector orthogonal to `u` (since `|V| ≥ 2`)
  have hex_orth : ∃ z : V → ℝ, z ≠ 0 ∧ z ⬝ᵥ u = 0 := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    by_cases hua : u a = 0
    · refine ⟨fun v => if v = a then 1 else 0, ?_, by simp [dotProduct, hua]⟩
      intro h0
      have := congr_fun h0 a
      simp at this
    · refine ⟨fun v => if v = a then u b else if v = b then -u a else 0, ?_, ?_⟩
      · intro h0
        have hb := congr_fun h0 b
        simp [hab.symm] at hb
        exact hua hb
      · simp only [dotProduct]
        have : ∑ v : V, (if v = a then u b else if v = b then -u a else 0) * u v =
            u b * u a + (-u a) * u b := by
          have ha : ∀ v : V, (if v = a then u b else if v = b then -u a else 0) * u v =
              (if v = a then u b * u a else 0) + (if v = b then -u a * u b else 0) := by
            intro v
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          simp_rw [ha, Finset.sum_add_distrib]
          simp
        rw [this]; ring
  have hmin_lt_c : minEig hS < c := by
    obtain ⟨z, hz_ne, hz_orth⟩ := hex_orth
    have hz_pos : 0 < z ⬝ᵥ z := (dotProduct_self_pos_iff z).mpr hz_ne
    have h1 := minEig_le_rayleigh hS z
    rw [hSorth z hz_orth] at h1
    have h2 := rayleigh_le_maxEig hM z
    have h3 : maxEig hM * (z ⬝ᵥ z) < c * (z ⬝ᵥ z) := by
      have : maxEig hM < c := by simp [c]
      exact mul_lt_mul_of_pos_right this hz_pos
    nlinarith
  obtain ⟨f, hf1, hSf, hfq⟩ := exists_rayleigh_eq_minEig hS
  have hf_orth : f ⬝ᵥ u = 0 := by
    have h1 : minEig hS * (f ⬝ᵥ u) = c * (f ⬝ᵥ u) := by
      calc minEig hS * (f ⬝ᵥ u)
          = u ⬝ᵥ (minEig hS • f) := by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
        _ = u ⬝ᵥ (S *ᵥ f) := by rw [← hSf]
        _ = f ⬝ᵥ (S *ᵥ u) := dotProduct_mulVec_comm_of_isHermitian hS u f
        _ = c * (f ⬝ᵥ u) := by rw [hSu, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hne : minEig hS - c ≠ 0 := by linarith
    have : (minEig hS - c) * (f ⬝ᵥ u) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  have hMf : M *ᵥ f = minEig hS • f := by rwa [← hSorth f hf_orth]
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0] at hf1; simp at hf1
  have hray_ge : ∀ x : V → ℝ, x ⬝ᵥ u = 0 → minEig hS * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
    intro x hx
    rw [← hSorth x hx]
    exact minEig_le_rayleigh hS x
  have hlam_eq : lambda2Perp M u = minEig hS := by
    apply le_antisymm
    · apply csInf_le
      · refine ⟨minEig hS, ?_⟩
        rintro r ⟨x, hx_ne, hx_orth, rfl⟩
        exact (le_div_iff₀ ((dotProduct_self_pos_iff x).mpr hx_ne)).mpr (hray_ge x hx_orth)
      · refine ⟨f, hf_ne, hf_orth, ?_⟩
        rw [hMf, dotProduct_smul, smul_eq_mul, hf1, mul_one, div_one]
    · apply le_csInf
      · refine ⟨minEig hS, f, hf_ne, hf_orth, ?_⟩
        rw [hMf, dotProduct_smul, smul_eq_mul, hf1, mul_one, div_one]
      · rintro r ⟨x, hx_ne, hx_orth, rfl⟩
        exact (le_div_iff₀ ((dotProduct_self_pos_iff x).mpr hx_ne)).mpr (hray_ge x hx_orth)
  rw [hlam_eq]
  exact ⟨f, hf1, hf_orth, hMf, hray_ge⟩

lemma lambda2Perp_mul_le [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) {u : V → ℝ} (hu : 0 < u ⬝ᵥ u) (hMu : M *ᵥ u = 0)
    {x : V → ℝ} (hx : x ⬝ᵥ u = 0) :
    lambda2Perp M u * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  obtain ⟨_, _, _, _, hray⟩ := exists_fiedler_vec hM hcard hu hMu
  exact hray x hx

lemma normAlgConn_mul_le_dirichlet [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) (hdeg : ∀ v : V, 0 < wdeg W v)
    {x : V → ℝ} (horth : ∑ v : V, wdeg W v * x v = 0) :
    normAlgConn W * (∑ v : V, wdeg W v * (x v) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 := by
  let y : V → ℝ := fun v => x v * dSqrt W v
  have hd_pos : 0 < dSqrt W ⬝ᵥ dSqrt W := by
    simp only [dotProduct, dSqrt]
    refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
    rw [Real.mul_self_sqrt (le_of_lt (hdeg v))]
    exact hdeg v
  have hy_orth : y ⬝ᵥ dSqrt W = 0 := by
    simp only [dotProduct, y, dSqrt]
    calc ∑ v : V, x v * Real.sqrt (wdeg W v) * Real.sqrt (wdeg W v)
        = ∑ v : V, wdeg W v * x v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [mul_assoc, Real.mul_self_sqrt (le_of_lt (hdeg v)), mul_comm]
      _ = 0 := horth
  have h := lambda2Perp_mul_le (normLap_isHermitian hW) hcard hd_pos
    (normLap_mulVec_dSqrt hdeg) hy_orth
  have hyy : y ⬝ᵥ y = ∑ v : V, wdeg W v * (x v) ^ 2 := by
    simp only [dotProduct, y, dSqrt]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsq := Real.mul_self_sqrt (le_of_lt (hdeg v))
    nlinarith
  have hyLy : y ⬝ᵥ (normLap W *ᵥ y) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 := by
    rw [normLap_quadForm_eq_half_sum_sq hW hdeg y]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hsu : dSqrt W u ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdeg u))
    have hsv : dSqrt W v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdeg v))
    simp only [y]
    rw [mul_div_cancel_right₀ _ hsu, mul_div_cancel_right₀ _ hsv]
  rwa [hyy, hyLy] at h

/-- **Algebraic Connectivity Positivity iff Connectivity:** for any symmetric nonnegative weight
matrix `W` on `|V| ≥ 2`, `λ₂(L) > 0` iff the positive-weight support graph is connected. -/
theorem lambda2_pos_iff_connected [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (hcard : 2 ≤ Fintype.card V) :
    0 < algConn W ↔
      ∀ u v : V, Relation.ReflTransGen (fun a b => 0 < W a b) u v := by
  have h1_pos : 0 < oneVec V ⬝ᵥ oneVec V := by
    rw [oneVec_dotProduct_self]; exact Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hpos u v
    let S : Finset V := Finset.univ.filter fun w =>
      Relation.ReflTransGen (fun a b => 0 < W a b) u w
    by_contra hnr
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hvSc : v ∈ Sᶜ := by
      simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnr
    have hcross : ∀ a ∈ S, ∀ b ∈ Sᶜ, W a b = 0 := by
      intro a ha b hb
      by_contra hne
      have hwpos : 0 < W a b := lt_of_le_of_ne (hnn a b) (Ne.symm hne)
      have hreach : Relation.ReflTransGen (fun x y => 0 < W x y) u b :=
        (Finset.mem_filter.mp ha).2.tail hwpos
      exact (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hreach⟩)
    have hsym : ∀ a b : V, W a b = W b a := fun a b => by
      have h := congr_fun (congr_fun hW.eq a) b
      simpa [Matrix.conjTranspose_apply, star_trivial] using h.symm
    let x : V → ℝ := fun w => if w ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ)
    have hx_orth : x ⬝ᵥ oneVec V = 0 := by
      simp only [dotProduct, oneVec, mul_one, x]
      calc ∑ w : V, (if w ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ))
          = (∑ w ∈ S, (if w ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ))) +
              (∑ w ∈ Sᶜ, (if w ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ))) := by
              rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        _ = (∑ _w ∈ S, (Sᶜ.card : ℝ)) + ∑ _w ∈ Sᶜ, (-(S.card : ℝ)) := by
              congr 1
              · exact Finset.sum_congr rfl fun w hw => by simp [hw]
              · exact Finset.sum_congr rfl fun w hw => by simp [Finset.mem_compl.mp hw]
        _ = 0 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hx_pos : 0 < x ⬝ᵥ x := by
      rw [dotProduct_self_eq_sum_sq]
      have hSc_pos : (0 : ℝ) < (Sᶜ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hvSc⟩)
      refine Finset.sum_pos' (fun w _ => sq_nonneg _) ⟨u, Finset.mem_univ u, ?_⟩
      simp only [x, huS, ↓reduceIte]
      exact sq_pos_of_pos hSc_pos
    have hq0 : x ⬝ᵥ (laplacian W *ᵥ x) = 0 := by
      rw [laplacian_quadForm_eq_half_sum_sq hW x]
      have hsum0 : ∑ a : V, ∑ b : V, W a b * (x a - x b) ^ 2 = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases ha : a ∈ S
          · by_cases hb : b ∈ S
            · simp [x, ha, hb]
            · simp [hcross a ha b (Finset.mem_compl.mpr hb)]
          · by_cases hb : b ∈ S
            · have h0 : W a b = 0 := by
                rw [hsym a b]; exact hcross b hb a (Finset.mem_compl.mpr ha)
              simp [h0]
            · simp [x, ha, hb]
      rw [hsum0, mul_zero]
    have hle := lambda2Perp_mul_le (laplacian_isHermitian hW) hcard h1_pos
      (laplacian_mulVec_oneVec W) hx_orth
    change algConn W * (x ⬝ᵥ x) ≤ x ⬝ᵥ (laplacian W *ᵥ x) at hle
    rw [hq0] at hle
    nlinarith
  · intro hconn
    obtain ⟨f, hf1, hf_orth, hLf, _⟩ :=
      exists_fiedler_vec (laplacian_isHermitian hW) hcard h1_pos (laplacian_mulVec_oneVec W)
    have hlam_eq : algConn W = f ⬝ᵥ (laplacian W *ᵥ f) := by
      change lambda2Perp (laplacian W) (oneVec V) = _
      rw [hLf, dotProduct_smul, smul_eq_mul, hf1, mul_one]
    have hlam_nn : 0 ≤ algConn W := by
      rw [hlam_eq]; exact laplacian_quadForm_nonneg hW hnn f
    refine lt_of_le_of_ne hlam_nn fun hzero => ?_
    have hsum0 : ∑ a : V, ∑ b : V, W a b * (f a - f b) ^ 2 = 0 := by
      have h := hlam_eq.symm
      rw [← hzero, laplacian_quadForm_eq_half_sum_sq hW f] at h
      linarith
    have hconst_edge : ∀ a b : V, 0 < W a b → f a = f b := by
      intro a b hpos
      have ha : ∑ b' : V, W a b' * (f a - f b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
          Finset.sum_nonneg fun b' _ => mul_nonneg (hnn a' b') (sq_nonneg _)).mp hsum0 a
          (Finset.mem_univ a)
      have hab : W a b * (f a - f b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
          mul_nonneg (hnn a b') (sq_nonneg _)).mp ha b (Finset.mem_univ b)
      have hsq : (f a - f b) ^ 2 = 0 := (mul_eq_zero.mp hab).resolve_left (ne_of_gt hpos)
      linarith [sq_eq_zero_iff.mp hsq]
    let v₀ : V := Classical.arbitrary V
    have hconst : ∀ v : V, f v = f v₀ := by
      intro v
      have hrt : Relation.ReflTransGen (fun a b => 0 < W a b) v₀ v := hconn v₀ v
      induction hrt with
      | refl => rfl
      | tail _ hstep ih => exact (hconst_edge _ _ hstep).symm.trans ih
    have hsum_f : ∑ v : V, f v = 0 := by simpa [dotProduct_oneVec] using hf_orth
    have hf0_eq : f v₀ = 0 := by
      have : (Fintype.card V : ℝ) * f v₀ = 0 := by
        calc (Fintype.card V : ℝ) * f v₀ = ∑ _v : V, f v₀ := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ v : V, f v := Finset.sum_congr rfl fun v _ => (hconst v).symm
          _ = 0 := hsum_f
      have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact (mul_eq_zero.mp this).resolve_left hn
    have hf_zero : f = 0 := funext fun v => by rw [hconst v, hf0_eq]; rfl
    rw [hf_zero] at hf1
    simp at hf1

/-- Normalized algebraic connectivity positivity iff support-graph connectivity. -/
theorem normAlgConn_pos_iff_connected [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (hdeg : ∀ v : V, 0 < wdeg W v)
    (hcard : 2 ≤ Fintype.card V) :
    0 < normAlgConn W ↔
      ∀ u v : V, Relation.ReflTransGen (fun a b => 0 < W a b) u v := by
  have hd_pos : 0 < dSqrt W ⬝ᵥ dSqrt W := by
    simp only [dotProduct, dSqrt]
    refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
    rw [Real.mul_self_sqrt (le_of_lt (hdeg v))]; exact hdeg v
  constructor
  · intro hpos u v
    let S : Finset V := Finset.univ.filter fun w =>
      Relation.ReflTransGen (fun a b => 0 < W a b) u w
    by_contra hnr
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hvSc : v ∈ Sᶜ := by
      simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnr
    have hcross : ∀ a ∈ S, ∀ b ∈ Sᶜ, W a b = 0 := by
      intro a ha b hb
      by_contra hne
      have hwpos : 0 < W a b := lt_of_le_of_ne (hnn a b) (Ne.symm hne)
      exact (Finset.mem_compl.mp hb)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp ha).2.tail hwpos⟩)
    have hsym : ∀ a b : V, W a b = W b a := fun a b => by
      have h := congr_fun (congr_fun hW.eq a) b
      simpa [Matrix.conjTranspose_apply, star_trivial] using h.symm
    let x : V → ℝ := fun w => if w ∈ S then vol W Sᶜ else -vol W S
    have hVS_pos : 0 < vol W S := Finset.sum_pos (fun w _ => hdeg w) ⟨u, huS⟩
    have hVSc_pos : 0 < vol W Sᶜ := Finset.sum_pos (fun w _ => hdeg w) ⟨v, hvSc⟩
    have horth : ∑ w : V, wdeg W w * x w = 0 := by
      have hsplit : ∑ w : V, wdeg W w * x w =
          (∑ w ∈ S, wdeg W w * vol W Sᶜ) + ∑ w ∈ Sᶜ, wdeg W w * (-vol W S) := by
        calc ∑ w : V, wdeg W w * x w
            = ∑ w ∈ S ∪ Sᶜ, wdeg W w * x w := by rw [Finset.union_compl]
          _ = (∑ w ∈ S, wdeg W w * x w) + ∑ w ∈ Sᶜ, wdeg W w * x w :=
              Finset.sum_union disjoint_compl_right
          _ = (∑ w ∈ S, wdeg W w * vol W Sᶜ) + ∑ w ∈ Sᶜ, wdeg W w * (-vol W S) := by
              congr 1
              · exact Finset.sum_congr rfl fun w hw => by simp [x, hw]
              · exact Finset.sum_congr rfl fun w hw => by simp [x, Finset.mem_compl.mp hw]
      rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul]
      change vol W S * vol W Sᶜ + vol W Sᶜ * (-vol W S) = 0
      ring
    have hden_pos : 0 < ∑ w : V, wdeg W w * (x w) ^ 2 :=
      Finset.sum_pos' (fun w _ => mul_nonneg (le_of_lt (hdeg w)) (sq_nonneg _))
        ⟨u, Finset.mem_univ u, by simp [x, huS]; exact mul_pos (hdeg u) (sq_pos_of_pos hVSc_pos)⟩
    have hdir0 : (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, W a b * (x a - x b) ^ 2 = 0 := by
      have hsum0 : ∑ a : V, ∑ b : V, W a b * (x a - x b) ^ 2 = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases ha : a ∈ S
          · by_cases hb : b ∈ S
            · simp [x, ha, hb]
            · simp [hcross a ha b (Finset.mem_compl.mpr hb)]
          · by_cases hb : b ∈ S
            · have h0 : W a b = 0 := by
                rw [hsym a b]; exact hcross b hb a (Finset.mem_compl.mpr ha)
              simp [h0]
            · simp [x, ha, hb]
      rw [hsum0, mul_zero]
    have hle := normAlgConn_mul_le_dirichlet hW hcard hdeg horth
    rw [hdir0] at hle
    nlinarith
  · intro hconn
    obtain ⟨f, hf1, hf_orth, hLf, _⟩ :=
      exists_fiedler_vec (normLap_isHermitian hW) hcard hd_pos (normLap_mulVec_dSqrt hdeg)
    have hlam_eq : normAlgConn W = f ⬝ᵥ (normLap W *ᵥ f) := by
      change lambda2Perp (normLap W) (dSqrt W) = _
      rw [hLf, dotProduct_smul, smul_eq_mul, hf1, mul_one]
    have hlam_nn : 0 ≤ normAlgConn W := by
      rw [hlam_eq]; exact normLap_quadForm_nonneg hW hnn hdeg f
    refine lt_of_le_of_ne hlam_nn fun hzero => ?_
    let x : V → ℝ := fun v => f v / dSqrt W v
    have hsum0 : ∑ a : V, ∑ b : V, W a b * (x a - x b) ^ 2 = 0 := by
      have h := hlam_eq.symm
      rw [← hzero, normLap_quadForm_eq_half_sum_sq hW hdeg f] at h
      linarith
    have hconst_edge : ∀ a b : V, 0 < W a b → x a = x b := by
      intro a b hpos
      have ha : ∑ b' : V, W a b' * (x a - x b') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
          Finset.sum_nonneg fun b' _ => mul_nonneg (hnn a' b') (sq_nonneg _)).mp hsum0 a
          (Finset.mem_univ a)
      have hab : W a b * (x a - x b) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ =>
          mul_nonneg (hnn a b') (sq_nonneg _)).mp ha b (Finset.mem_univ b)
      have hsq : (x a - x b) ^ 2 = 0 := (mul_eq_zero.mp hab).resolve_left (ne_of_gt hpos)
      linarith [sq_eq_zero_iff.mp hsq]
    let v₀ : V := Classical.arbitrary V
    have hconst : ∀ v : V, x v = x v₀ := by
      intro v
      have hrt : Relation.ReflTransGen (fun a b => 0 < W a b) v₀ v := hconn v₀ v
      induction hrt with
      | refl => rfl
      | tail _ hstep ih => exact (hconst_edge _ _ hstep).symm.trans ih
    have horth : ∑ v : V, wdeg W v * x v = 0 := by
      have h1 : f ⬝ᵥ dSqrt W = 0 := hf_orth
      rw [← h1]
      simp only [dotProduct, x, dSqrt]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hsv : Real.sqrt (wdeg W v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdeg v))
      have hsq2 : Real.sqrt (wdeg W v) ^ 2 = wdeg W v := Real.sq_sqrt (le_of_lt (hdeg v))
      field_simp [hsv]
      rw [hsq2, mul_comm]
    have hx0 : x v₀ = 0 := by
      have hvol_pos : 0 < vol W Finset.univ := Finset.sum_pos (fun v _ => hdeg v) Finset.univ_nonempty
      have : vol W Finset.univ * x v₀ = 0 := by
        calc vol W Finset.univ * x v₀ = ∑ v : V, wdeg W v * x v₀ := by
              simp [vol, Finset.sum_mul]
          _ = ∑ v : V, wdeg W v * x v := Finset.sum_congr rfl fun v _ => by rw [hconst v]
          _ = 0 := horth
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hvol_pos)
    have hf_zero : f = 0 := by
      funext v
      have hsu : dSqrt W v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdeg v))
      have : f v / dSqrt W v = 0 := by rw [← hx0]; exact hconst v
      exact (div_eq_zero_iff.mp this).resolve_right hsu
    rw [hf_zero] at hf1
    simp at hf1

/-- **Easy Cheeger Inequality (Lower Bound):** for any symmetric nonnegative weight matrix `W`
with strictly positive weighted degrees on `|V| ≥ 2`, `λ₂(ℒ) / 2 ≤ h(W)`. -/
theorem cheeger_lower_bound [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (hdeg : ∀ v : V, 0 < wdeg W v)
    (hcard : 2 ≤ Fintype.card V) :
    normAlgConn W / 2 ≤ cheegerConst W := by
  have hne := properNonemptySubsets_nonempty hcard
  unfold cheegerConst
  simp only [hne, ↓reduceDIte, Finset.le_inf'_iff]
  intro S hS_mem
  have hS := (Finset.mem_filter.mp hS_mem).2
  have hSc_ne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    exact hS.2 (by simpa [Finset.compl_eq_empty_iff] using heq)
  set a : ℝ := vol W S
  set b : ℝ := vol W Sᶜ
  have ha_pos : 0 < a := Finset.sum_pos (fun v _ => hdeg v) hS.1
  have hb_pos : 0 < b := Finset.sum_pos (fun v _ => hdeg v) hSc_ne
  have hmin_pos : 0 < min a b := lt_min ha_pos hb_pos
  have hsym : ∀ u v : V, W u v = W v u := fun u v => by
    have h := congr_fun (congr_fun hW.eq u) v
    simpa [Matrix.conjTranspose_apply, star_trivial] using h.symm
  let x : V → ℝ := fun v => if v ∈ S then b else -a
  have horth : ∑ v : V, wdeg W v * x v = 0 := by
    have hsplit : ∑ v : V, wdeg W v * x v =
        (∑ v ∈ S, wdeg W v * b) + ∑ v ∈ Sᶜ, wdeg W v * (-a) := by
      calc ∑ v : V, wdeg W v * x v
          = ∑ v ∈ S ∪ Sᶜ, wdeg W v * x v := by rw [Finset.union_compl]
        _ = (∑ v ∈ S, wdeg W v * x v) + ∑ v ∈ Sᶜ, wdeg W v * x v :=
            Finset.sum_union disjoint_compl_right
        _ = (∑ v ∈ S, wdeg W v * b) + ∑ v ∈ Sᶜ, wdeg W v * (-a) := by
            congr 1
            · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
            · exact Finset.sum_congr rfl fun v hv => by simp [x, Finset.mem_compl.mp hv]
    rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul]
    change a * b + b * (-a) = 0; ring
  have hden : ∑ v : V, wdeg W v * (x v) ^ 2 = a * b * (a + b) := by
    have hsplit : ∑ v : V, wdeg W v * (x v) ^ 2 =
        (∑ v ∈ S, wdeg W v * b ^ 2) + ∑ v ∈ Sᶜ, wdeg W v * (-a) ^ 2 := by
      calc ∑ v : V, wdeg W v * (x v) ^ 2
          = ∑ v ∈ S ∪ Sᶜ, wdeg W v * (x v) ^ 2 := by rw [Finset.union_compl]
        _ = (∑ v ∈ S, wdeg W v * (x v) ^ 2) + ∑ v ∈ Sᶜ, wdeg W v * (x v) ^ 2 :=
            Finset.sum_union disjoint_compl_right
        _ = (∑ v ∈ S, wdeg W v * b ^ 2) + ∑ v ∈ Sᶜ, wdeg W v * (-a) ^ 2 := by
            congr 1
            · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
            · exact Finset.sum_congr rfl fun v hv => by simp [x, Finset.mem_compl.mp hv]
    rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul]
    change a * b ^ 2 + b * (-a) ^ 2 = a * b * (a + b); ring
  have hnum : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 =
      cutWeight W S Sᶜ * (a + b) ^ 2 := by
    have hsplit_out : ∀ g : V → ℝ, ∑ u : V, g u = (∑ u ∈ S, g u) + ∑ u ∈ Sᶜ, g u := fun g => by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hpart1 : ∑ u ∈ S, ∑ v : V, W u v * (x u - x v) ^ 2 = cutWeight W S Sᶜ * (a + b) ^ 2 := by
      unfold cutWeight
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hsplit_out]
      have hSS : ∑ v ∈ S, W u v * (x u - x v) ^ 2 = 0 :=
        Finset.sum_eq_zero fun v hv => by simp [x, hu, hv]
      have hSSc : ∑ v ∈ Sᶜ, W u v * (x u - x v) ^ 2 = (∑ v ∈ Sᶜ, W u v) * (a + b) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv' : v ∉ S := Finset.mem_compl.mp hv
        simp only [x, hu, hv', ↓reduceIte]; ring
      rw [hSS, zero_add, hSSc]
    have hpart2 : ∑ u ∈ Sᶜ, ∑ v : V, W u v * (x u - x v) ^ 2 = cutWeight W S Sᶜ * (a + b) ^ 2 := by
      have hcut_sym : cutWeight W Sᶜ S = cutWeight W S Sᶜ := by
        unfold cutWeight
        calc ∑ u ∈ Sᶜ, ∑ v ∈ S, W u v
            = ∑ v ∈ S, ∑ u ∈ Sᶜ, W u v := Finset.sum_comm
          _ = ∑ v ∈ S, ∑ u ∈ Sᶜ, W v u :=
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hsym u v
      rw [← hcut_sym]
      unfold cutWeight
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : u ∉ S := Finset.mem_compl.mp hu
      rw [hsplit_out]
      have hScSc : ∑ v ∈ Sᶜ, W u v * (x u - x v) ^ 2 = 0 :=
        Finset.sum_eq_zero fun v hv => by
          have hv' : v ∉ S := Finset.mem_compl.mp hv
          simp [x, hu', hv']
      have hScS : ∑ v ∈ S, W u v * (x u - x v) ^ 2 = (∑ v ∈ S, W u v) * (a + b) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [x, hu', hv, ↓reduceIte]; ring
      rw [hScSc, add_zero, hScS]
    rw [hsplit_out, hpart1, hpart2]; ring
  have hle := normAlgConn_mul_le_dirichlet hW hcard hdeg horth
  rw [hden, hnum] at hle
  have hcancel : normAlgConn W * (a * b) ≤ cutWeight W S Sᶜ * (a + b) := by
    nlinarith
  have hlam_nn : 0 ≤ normAlgConn W := by
    obtain ⟨f, hf1, _, hLf, _⟩ :=
      exists_fiedler_vec (normLap_isHermitian hW) hcard
        (by
          simp only [dotProduct, dSqrt]
          refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
          rw [Real.mul_self_sqrt (le_of_lt (hdeg v))]; exact hdeg v)
        (normLap_mulVec_dSqrt hdeg)
    have hq : normAlgConn W = f ⬝ᵥ (normLap W *ᵥ f) := by
      change lambda2Perp (normLap W) (dSqrt W) = _
      rw [hLf, dotProduct_smul, smul_eq_mul, hf1, mul_one]
    rw [hq]; exact normLap_quadForm_nonneg hW hnn hdeg f
  have hmin_bound : min a b * (a + b) ≤ 2 * (a * b) := by
    by_cases hab : a ≤ b
    · rw [min_eq_left hab]; nlinarith
    · rw [min_eq_right (le_of_not_ge hab)]; nlinarith
  have hstep : normAlgConn W / 2 * min a b * (a + b) ≤ cutWeight W S Sᶜ * (a + b) := by
    nlinarith
  have hfin : normAlgConn W / 2 * min a b ≤ cutWeight W S Sᶜ := by nlinarith
  exact (le_div_iff₀ hmin_pos).mpr hfin

omit [DecidableEq V] in
private lemma exists_weighted_median [Nonempty V] (d x : V → ℝ) (hd : ∀ v : V, 0 < d v) :
    ∃ m : ℝ,
      ∑ v ∈ Finset.univ.filter (fun v => m < x v), d v ≤ (∑ v : V, d v) / 2 ∧
      ∑ v ∈ Finset.univ.filter (fun v => x v < m), d v ≤ (∑ v : V, d v) / 2 := by
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  let e₀ : V ≃ Fin n := Fintype.equivFin V
  let g : Fin n → ℝ := fun i => -(x (e₀.symm i))
  let σ : Equiv.Perm (Fin n) := Tuple.sort g
  let e : Fin n ≃ V := (σ.trans e₀.symm)
  have hanti : ∀ i j : Fin n, i ≤ j → x (e j) ≤ x (e i) := by
    intro i j hij
    have h := Tuple.monotone_sort g hij
    change -(x (e₀.symm (σ i))) ≤ -(x (e₀.symm (σ j))) at h
    have : x (e j) = x (e₀.symm (σ j)) := rfl
    have : x (e i) = x (e₀.symm (σ i)) := rfl
    linarith
  let P : ℕ → ℝ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k), d (e i)
  have htot : ∑ i : Fin n, d (e i) = ∑ v : V, d v := Equiv.sum_comp e d
  have hex : ∃ k : ℕ, k < n ∧ (∑ v : V, d v) / 2 ≤ P k := by
    refine ⟨n - 1, by omega, ?_⟩
    have hf : Finset.univ.filter (fun i : Fin n => i.val ≤ n - 1) = Finset.univ := by
      ext i; simp; omega
    have hP : P (n - 1) = ∑ v : V, d v := by simp [P, hf, htot]
    have hpos : 0 < ∑ v : V, d v := Finset.sum_pos (fun v _ => hd v) Finset.univ_nonempty
    linarith
  let k₀ : ℕ := Nat.find hex
  have hk₀_lt : k₀ < n := (Nat.find_spec hex).1
  have hk₀_ge : (∑ v : V, d v) / 2 ≤ P k₀ := (Nat.find_spec hex).2
  let m : ℝ := x (e ⟨k₀, hk₀_lt⟩)
  refine ⟨m, ?_, ?_⟩
  · have hrew : ∑ v ∈ Finset.univ.filter (fun v => m < x v), d v =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < x (e i)), d (e i) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e]
    rw [hrew]
    have hsub : Finset.univ.filter (fun i : Fin n => m < x (e i)) ⊆
        Finset.univ.filter (fun i : Fin n => i.val < k₀) := by
      intro i hi
      have hlt : m < x (e i) := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      have hle : (⟨k₀, hk₀_lt⟩ : Fin n) ≤ i := Nat.le_of_not_lt hge
      linarith [hanti ⟨k₀, hk₀_lt⟩ i hle]
    have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => m < x (e i)), d (e i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k₀), d (e i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_of_lt (hd (e i))
    by_cases hk0 : k₀ = 0
    · have hempty : Finset.univ.filter (fun i : Fin n => i.val < k₀) = ∅ := by
        ext i; simp [hk0]
      rw [hempty, Finset.sum_empty] at hle1
      have hpos : 0 < ∑ v : V, d v := Finset.sum_pos (fun v _ => hd v) Finset.univ_nonempty
      linarith
    · have hkm1_lt : k₀ - 1 < k₀ := by omega
      have hnot : ¬ (k₀ - 1 < n ∧ (∑ v : V, d v) / 2 ≤ P (k₀ - 1)) := Nat.find_min hex hkm1_lt
      have hP_lt : P (k₀ - 1) < (∑ v : V, d v) / 2 := by
        by_contra hge; exact hnot ⟨by omega, le_of_not_gt hge⟩
      have hf : Finset.univ.filter (fun i : Fin n => i.val < k₀) =
          Finset.univ.filter (fun i : Fin n => i.val ≤ k₀ - 1) := by
        ext i; simp; omega
      rw [hf] at hle1
      exact hle1.trans (le_of_lt hP_lt)
  · have hrew : ∑ v ∈ Finset.univ.filter (fun v => x v < m), d v =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => x (e i) < m), d (e i) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp e]
    rw [hrew]
    have hsub : Finset.univ.filter (fun i : Fin n => x (e i) < m) ⊆
        Finset.univ.filter (fun i : Fin n => k₀ < i.val) := by
      intro i hi
      have hlt : x (e i) < m := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      have hle : i ≤ (⟨k₀, hk₀_lt⟩ : Fin n) := Nat.le_of_not_lt hge
      linarith [hanti i ⟨k₀, hk₀_lt⟩ hle]
    have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => x (e i) < m), d (e i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₀ < i.val), d (e i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => le_of_lt (hd (e i))
    have hcomp : P k₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₀ < i.val), d (e i) =
        ∑ v : V, d v := by
      rw [← htot]
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.val ≤ k₀))
          (Finset.univ.filter (fun i : Fin n => k₀ < i.val)) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
      have hunion : Finset.univ.filter (fun i : Fin n => i.val ≤ k₀) ∪
          Finset.univ.filter (fun i : Fin n => k₀ < i.val) = Finset.univ := by
        ext i; simp; omega
      rw [← Finset.sum_union hdisj, hunion]
    linarith

private lemma sweep_cut_cheeger [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (hdeg : ∀ v : V, 0 < wdeg W v)
    (hcard : 2 ≤ Fintype.card V)
    {h : V → ℝ} (hh_nn : ∀ v : V, 0 ≤ h v)
    (hvol_le : vol W (Finset.univ.filter fun v => 0 < h v) ≤ vol W Finset.univ / 2)
    (hD_pos : 0 < ∑ v : V, wdeg W v * (h v) ^ 2)
    {μ : ℝ} (hμ_nn : 0 ≤ μ)
    (hdir_le : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (h u - h v) ^ 2 ≤
      μ * ∑ v : V, wdeg W v * (h v) ^ 2) :
    cheegerConst W ≤ Real.sqrt (2 * μ) := by
  have hne := properNonemptySubsets_nonempty hcard
  have hsym : ∀ u v : V, W u v = W v u := fun u v => by
    have he := congr_fun (congr_fun hW.eq u) v
    simpa [Matrix.conjTranspose_apply, star_trivial] using he.symm
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  let e₀ : V ≃ Fin n := Fintype.equivFin V
  let g : Fin n → ℝ := fun i => -(h (e₀.symm i))
  let σ : Equiv.Perm (Fin n) := Tuple.sort g
  let e : Fin n ≃ V := σ.trans e₀.symm
  have hanti : ∀ i j : Fin n, i ≤ j → h (e j) ≤ h (e i) := by
    intro i j hij
    have hm := Tuple.monotone_sort g hij
    change -(h (e₀.symm (σ i))) ≤ -(h (e₀.symm (σ j))) at hm
    have : h (e j) = h (e₀.symm (σ j)) := rfl
    have : h (e i) = h (e₀.symm (σ i)) := rfl
    linarith
  let t : ℕ → ℝ := fun k => if hk : k < n then (h (e ⟨k, hk⟩)) ^ 2 else 0
  have hstep_nn : ∀ k : ℕ, k < n → 0 ≤ t k - t (k + 1) := by
    intro k hk
    simp only [t, hk, ↓reduceDIte]
    by_cases hk1 : k + 1 < n
    · simp only [hk1, ↓reduceDIte]
      have hle := hanti ⟨k, hk⟩ ⟨k + 1, hk1⟩ (Nat.le_succ k)
      have hnn1 := hh_nn (e ⟨k + 1, hk1⟩)
      have hnn2 := hh_nn (e ⟨k, hk⟩)
      nlinarith
    · simp only [hk1, ↓reduceDIte, sub_zero]
      exact sq_nonneg _
  have htelescope : ∀ a b : ℕ, a ≤ b → ∑ k ∈ Finset.Ico a b, (t k - t (k + 1)) = t a - t b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab, ih]
      ring
  let Sk : ℕ → Finset V := fun k =>
    (Finset.univ.filter fun i : Fin n => i.val ≤ k).image e
  have hmem_Sk : ∀ k : ℕ, ∀ i : Fin n, e i ∈ Sk k ↔ i.val ≤ k := by
    intro k i
    simp only [Sk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hje⟩
      rwa [e.injective hje] at hj
    · intro hi; exact ⟨i, hi, rfl⟩
  -- Check `cheegerConst W * vol W (Sk k) ≤ cutWeight W (Sk k) (Sk k)ᶜ` whenever `t k - t (k+1) > 0`
  have hcut_ge : ∀ k : ℕ, k < n →
      cheegerConst W * ((t k - t (k + 1)) * vol W (Sk k)) ≤
        (t k - t (k + 1)) * cutWeight W (Sk k) (Sk k)ᶜ := by
    intro k hk
    by_cases hdt : t k - t (k + 1) = 0
    · simp [hdt]
    · have hdt_pos : 0 < t k - t (k + 1) := lt_of_le_of_ne (hstep_nn k hk) (Ne.symm hdt)
      have ht_pos : 0 < t k := by
        have ht1_nn : 0 ≤ t (k + 1) := by
          simp only [t]; split_ifs
          · exact sq_nonneg _
          · exact le_rfl
        linarith
      have hh_pos_k : 0 < h (e ⟨k, hk⟩) := by
        simp only [t, hk, ↓reduceDIte] at ht_pos
        have := hh_nn (e ⟨k, hk⟩)
        nlinarith
      have hSk_sub : Sk k ⊆ Finset.univ.filter (fun v => 0 < h v) := by
        intro v hv
        have hi : e.symm v ∈ Finset.univ.filter (fun i : Fin n => i.val ≤ k) := by
          have := (hmem_Sk k (e.symm v)).mp (by simpa using hv)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
        have hle_k : e.symm v ≤ ⟨k, hk⟩ := (Finset.mem_filter.mp hi).2
        have hge : h (e ⟨k, hk⟩) ≤ h v := by simpa using hanti (e.symm v) ⟨k, hk⟩ hle_k
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_of_lt_of_le hh_pos_k hge⟩
      have hSk_vol_le : vol W (Sk k) ≤ vol W Finset.univ / 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hSk_sub fun v _ _ => le_of_lt (hdeg v)).trans hvol_le
      have hSk_ne : (Sk k).Nonempty := ⟨e ⟨k, hk⟩, (hmem_Sk k ⟨k, hk⟩).mpr le_rfl⟩
      have hvol_tot_pos : 0 < vol W Finset.univ :=
        Finset.sum_pos (fun v _ => hdeg v) Finset.univ_nonempty
      have hSk_ne_univ : Sk k ≠ Finset.univ := by
        intro heq; rw [heq] at hSk_vol_le; linarith
      have hSk_mem : Sk k ∈ properNonemptySubsets V :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSk_ne, hSk_ne_univ⟩
      have hcheeg_le : cheegerConst W ≤ cutWeight W (Sk k) (Sk k)ᶜ / vol W (Sk k) := by
        have hinf : cheegerConst W ≤
            cutWeight W (Sk k) (Sk k)ᶜ / min (vol W (Sk k)) (vol W (Sk k)ᶜ) := by
          unfold cheegerConst
          simp only [hne, ↓reduceDIte]
          exact Finset.inf'_le _ hSk_mem
        have hcomp : vol W (Sk k) + vol W (Sk k)ᶜ = vol W Finset.univ := by
          unfold vol; rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        have hmin_eq : min (vol W (Sk k)) (vol W (Sk k)ᶜ) = vol W (Sk k) :=
          min_eq_left (by linarith)
        rwa [hmin_eq] at hinf
      have hvol_Sk_pos : 0 < vol W (Sk k) := Finset.sum_pos (fun v _ => hdeg v) hSk_ne
      have hmul := (le_div_iff₀ hvol_Sk_pos).mp hcheeg_le
      nlinarith
  -- Identity 1: `∑_{k < n} (t k - t (k+1)) * vol W (Sk k) = ∑ v, wdeg W v * (h v)^2`
  have hden_id : ∑ k ∈ Finset.range n, (t k - t (k + 1)) * vol W (Sk k) =
      ∑ v : V, wdeg W v * (h v) ^ 2 := by
    have hvol_eq : ∀ k : ℕ, vol W (Sk k) =
        ∑ i : Fin n, if i.val ≤ k then wdeg W (e i) else 0 := by
      intro k
      unfold vol
      have hlhs : ∑ v ∈ Sk k, wdeg W v = ∑ v : V, if v ∈ Sk k then wdeg W v else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext v; simp
      rw [hlhs, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => by simp [hmem_Sk k i]
    simp_rw [hvol_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp e (fun v => wdeg W v * (h v) ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfilt : ∑ k ∈ Finset.range n,
        (t k - t (k + 1)) * (if i.val ≤ k then wdeg W (e i) else 0) =
        (∑ k ∈ Finset.Ico i.val n, (t k - t (k + 1))) * wdeg W (e i) := by
      rw [Finset.sum_mul]
      have h1 : ∀ k : ℕ, (t k - t (k + 1)) * (if i.val ≤ k then wdeg W (e i) else 0) =
          if i.val ≤ k then (t k - t (k + 1)) * wdeg W (e i) else 0 := fun k => by
        split_ifs <;> ring
      simp_rw [h1, ← Finset.sum_filter]
      congr 1; ext k; simp [Finset.mem_Ico, Finset.mem_range]; omega
    rw [hfilt, htelescope i.val n (Nat.le_of_lt i.isLt)]
    simp only [t, i.isLt, ↓reduceDIte, lt_self_iff_false, sub_zero]
    ring
  -- Identity 2: `∑_{k < n} (t k - t (k+1)) * cutWeight W (Sk k) (Sk k)ᶜ = (1/2) * ∑ u, ∑ v, W u v * |(h u)^2 - (h v)^2|`
  have hnum_id : ∑ k ∈ Finset.range n, (t k - t (k + 1)) * cutWeight W (Sk k) (Sk k)ᶜ =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
    have hcut_eq : ∀ k : ℕ, cutWeight W (Sk k) (Sk k)ᶜ =
        ∑ i : Fin n, ∑ j : Fin n, if i.val ≤ k ∧ k < j.val then W (e i) (e j) else 0 := by
      intro k
      have h1 : cutWeight W (Sk k) (Sk k)ᶜ =
          ∑ u : V, ∑ v : V, if u ∈ Sk k ∧ v ∉ Sk k then W u v else 0 := by
        unfold cutWeight
        calc ∑ u ∈ Sk k, ∑ v ∈ (Sk k)ᶜ, W u v
            = ∑ u ∈ Sk k, ∑ v : V, if v ∉ Sk k then W u v else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← Finset.sum_filter]
                congr 1; ext v; simp
          _ = ∑ u : V, if u ∈ Sk k then ∑ v : V, (if v ∉ Sk k then W u v else 0) else 0 := by
                rw [← Finset.sum_filter]
                congr 1; ext u; simp
          _ = ∑ u : V, ∑ v : V, if u ∈ Sk k ∧ v ∉ Sk k then W u v else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : u ∈ Sk k <;> simp [hu]
      rw [h1, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hmem_Sk k i, hmem_Sk k j, not_le]
    simp_rw [hcut_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap2 : ∑ i : Fin n, ∑ k ∈ Finset.range n, ∑ j : Fin n,
        (t k - t (k + 1)) * (if i.val ≤ k ∧ k < j.val then W (e i) (e j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          (if i.val < j.val then W (e i) (e j) * (t i.val - t j.val) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte]
        have h1 : ∀ k : ℕ, (t k - t (k + 1)) *
            (if i.val ≤ k ∧ k < j.val then W (e i) (e j) else 0) =
            if i.val ≤ k ∧ k < j.val then (t k - t (k + 1)) * W (e i) (e j) else 0 := fun k => by
          split_ifs <;> ring
        simp_rw [h1, ← Finset.sum_filter]
        have hf : (Finset.range n).filter (fun k => i.val ≤ k ∧ k < j.val) =
            Finset.Ico i.val j.val := by
          ext k; simp [Finset.mem_range, Finset.mem_Ico]; omega
        rw [hf, ← Finset.sum_mul, htelescope i.val j.val (Nat.le_of_lt hij)]
        ring
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : ¬ (i.val ≤ k ∧ k < j.val) := by omega
        simp [this]
    rw [hswap2]
    have hdouble : 2 * ∑ i : Fin n, ∑ j : Fin n,
        (if i.val < j.val then W (e i) (e j) * (t i.val - t j.val) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, W (e i) (e j) * |(h (e i)) ^ 2 - (h (e j)) ^ 2| := by
      have hflip : ∑ i : Fin n, ∑ j : Fin n,
          (if i.val < j.val then W (e i) (e j) * (t i.val - t j.val) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
            (if j.val < i.val then W (e i) (e j) * (t j.val - t i.val) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsym (e j) (e i)]
      have hadd := congrArg (fun z => (∑ i : Fin n, ∑ j : Fin n,
        if i.val < j.val then W (e i) (e j) * (t i.val - t j.val) else 0) + z) hflip
      simp only [two_mul]
      rw [hadd, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [t, i.isLt, j.isLt, ↓reduceDIte]
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hnot : ¬ (j.val < i.val) := by omega
        simp only [hlt, hnot, ↓reduceIte, add_zero]
        have hle := hanti i j (Nat.le_of_lt hlt)
        have hsq : (h (e j)) ^ 2 ≤ (h (e i)) ^ 2 :=
          pow_le_pow_left₀ (hh_nn _) hle 2
        rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
      · have hij_eq : i = j := Fin.ext heq
        simp [hij_eq]
      · have hnot : ¬ (i.val < j.val) := by omega
        simp only [hnot, hgt, ↓reduceIte, zero_add]
        have hle := hanti j i (Nat.le_of_lt hgt)
        have hsq : (h (e i)) ^ 2 ≤ (h (e j)) ^ 2 :=
          pow_le_pow_left₀ (hh_nn _) hle 2
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq)]
    have hrhs_eq : ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| =
        ∑ i : Fin n, ∑ j : Fin n, W (e i) (e j) * |(h (e i)) ^ 2 - (h (e j)) ^ 2| := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp e]
    have h2 : ∑ u : V, ∑ v : V, (1 / 2 : ℝ) * (W u v * |(h u) ^ 2 - (h v) ^ 2|) =
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
      simp_rw [← Finset.mul_sum]
    rw [h2, hrhs_eq, ← hdouble]
    ring
  -- Combine sweep-cut sum
  have hsum_cut : cheegerConst W * (∑ v : V, wdeg W v * (h v) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
    rw [← hden_id, ← hnum_id, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => hcut_ge k (Finset.mem_range.mp hk)
  -- Cauchy–Schwarz on `∑ u, ∑ v, W u v * |h u - h v| * (h u + h v)`
  have hcs : (∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2|) ^ 2 ≤
      (∑ u : V, ∑ v : V, W u v * (h u - h v) ^ 2) *
      (∑ u : V, ∑ v : V, W u v * (h u + h v) ^ 2) := by
    let f₁ : V × V → ℝ := fun p => Real.sqrt (W p.1 p.2) * |h p.1 - h p.2|
    let f₂ : V × V → ℝ := fun p => Real.sqrt (W p.1 p.2) * (h p.1 + h p.2)
    have hprod_eq : ∑ p : V × V, f₁ p * f₂ p =
        ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2| := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hsq : Real.sqrt (W u v) * Real.sqrt (W u v) = W u v := Real.mul_self_sqrt (hnn u v)
      have habs : |(h u) ^ 2 - (h v) ^ 2| = |h u - h v| * (h u + h v) := by
        have hfac : (h u) ^ 2 - (h v) ^ 2 = (h u - h v) * (h u + h v) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hh_nn u) (hh_nn v))]
      simp only [f₁, f₂]
      rw [habs]
      calc Real.sqrt (W u v) * |h u - h v| * (Real.sqrt (W u v) * (h u + h v))
          = (Real.sqrt (W u v) * Real.sqrt (W u v)) * (|h u - h v| * (h u + h v)) := by ring
        _ = W u v * (|h u - h v| * (h u + h v)) := by rw [hsq]
    have hf₁ : ∑ p : V × V, (f₁ p) ^ 2 = ∑ u : V, ∑ v : V, W u v * (h u - h v) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [f₁, mul_pow, Real.sq_sqrt (hnn u v), sq_abs]
    have hf₂ : ∑ p : V × V, (f₂ p) ^ 2 = ∑ u : V, ∑ v : V, W u v * (h u + h v) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp only [f₂, mul_pow, Real.sq_sqrt (hnn u v)]
    rw [← hprod_eq, ← hf₁, ← hf₂]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f₁ f₂
  -- Bound second factor: `(1 / 2) * ∑ u, ∑ v, W u v * (h u + h v)^2 ≤ 2 * ∑ v, wdeg W v * (h v)^2`
  have hplus_le : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (h u + h v) ^ 2 ≤
      2 * ∑ v : V, wdeg W v * (h v) ^ 2 := by
    have hstep : ∑ u : V, ∑ v : V, W u v * (h u + h v) ^ 2 ≤
        ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (h u - h v)]) (hnn u v)
    have hcol : ∀ v : V, ∑ u : V, W u v = wdeg W v := fun v => by
      unfold wdeg; exact Finset.sum_congr rfl fun u _ => hsym u v
    have heq : ∑ u : V, ∑ v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
        4 * ∑ v : V, wdeg W v * (h v) ^ 2 := by
      have hsplit : ∀ u v : V, W u v * (2 * (h u) ^ 2 + 2 * (h v) ^ 2) =
          2 * (W u v * (h u) ^ 2) + 2 * (W u v * (h v) ^ 2) := fun u v => by ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hA : ∑ u : V, ∑ v : V, W u v * (h u) ^ 2 = ∑ u : V, wdeg W u * (h u) ^ 2 :=
        Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_mul]; rfl
      have hB : ∑ u : V, ∑ v : V, W u v * (h v) ^ 2 = ∑ v : V, wdeg W v * (h v) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul, hcol v]
      rw [hA, hB]; ring
    linarith [hstep, heq]
  set D : ℝ := ∑ v : V, wdeg W v * (h v) ^ 2
  have hcheeg_nn : 0 ≤ cheegerConst W := by
    unfold cheegerConst
    simp only [hne, ↓reduceDIte]
    rw [Finset.le_inf'_iff]
    intro S hS_mem
    have hS := (Finset.mem_filter.mp hS_mem).2
    have hSc_ne : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro heq; exact hS.2 (by simpa [Finset.compl_eq_empty_iff] using heq)
    have hnum_nn : 0 ≤ cutWeight W S Sᶜ :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hnn u v
    have hmin_nn : 0 ≤ min (vol W S) (vol W Sᶜ) :=
      le_min (Finset.sum_nonneg fun v _ => le_of_lt (hdeg v))
        (Finset.sum_nonneg fun v _ => le_of_lt (hdeg v))
    exact div_nonneg hnum_nn hmin_nn
  have hsq_final : (cheegerConst W) ^ 2 * D ^ 2 ≤ (2 * μ) * D ^ 2 := by
    have h1 : (cheegerConst W * D) ^ 2 ≤
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2|) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hcheeg_nn (le_of_lt hD_pos)) hsum_cut 2
    have h2 : ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2|) ^ 2 ≤
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (h u - h v) ^ 2) *
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (h u + h v) ^ 2) := by
      have : ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2|) ^ 2 =
          (1 / 4 : ℝ) * (∑ u : V, ∑ v : V, W u v * |(h u) ^ 2 - (h v) ^ 2|) ^ 2 := by ring
      rw [this]
      linarith [hcs]
    have h3 : ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (h u - h v) ^ 2) *
        ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (h u + h v) ^ 2) ≤
        (μ * D) * (2 * D) :=
      mul_le_mul hdir_le hplus_le
        (by
          have : 0 ≤ ∑ u : V, ∑ v : V, W u v * (h u + h v) ^ 2 :=
            Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
              mul_nonneg (hnn u v) (sq_nonneg _)
          linarith)
        (mul_nonneg hμ_nn (le_of_lt hD_pos))
    nlinarith
  have hcheeg_sq : (cheegerConst W) ^ 2 ≤ 2 * μ := by
    have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
    exact le_of_mul_le_mul_right hsq_final hD2_pos
  have hsqrt_sq : (Real.sqrt (2 * μ)) ^ 2 = 2 * μ := Real.sq_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg (2 * μ)]

/-- **Hard Cheeger Inequality (Upper Bound):** for any symmetric nonnegative weight matrix `W`
with strictly positive weighted degrees on `|V| ≥ 2`, `h(W) ≤ √(2 * λ₂(ℒ))`. -/
theorem cheeger_upper_bound [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hnn : ∀ u v : V, 0 ≤ W u v) (hdeg : ∀ v : V, 0 < wdeg W v)
    (hcard : 2 ≤ Fintype.card V) :
    cheegerConst W ≤ Real.sqrt (2 * normAlgConn W) := by
  have hd_pos : 0 < dSqrt W ⬝ᵥ dSqrt W := by
    simp only [dotProduct, dSqrt]
    refine Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty
    rw [Real.mul_self_sqrt (le_of_lt (hdeg v))]; exact hdeg v
  obtain ⟨f, hf1, hf_orth, hLf, _⟩ :=
    exists_fiedler_vec (normLap_isHermitian hW) hcard hd_pos (normLap_mulVec_dSqrt hdeg)
  set μ : ℝ := normAlgConn W
  have hμ_eq : μ = f ⬝ᵥ (normLap W *ᵥ f) := by
    change lambda2Perp (normLap W) (dSqrt W) = _
    rw [hLf, dotProduct_smul, smul_eq_mul, hf1, mul_one]
  have hμ_nn : 0 ≤ μ := by
    rw [hμ_eq]; exact normLap_quadForm_nonneg hW hnn hdeg f
  let x : V → ℝ := fun v => f v / dSqrt W v
  have hx_orth : ∑ v : V, wdeg W v * x v = 0 := by
    rw [← hf_orth]
    simp only [dotProduct, x, dSqrt]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsv : Real.sqrt (wdeg W v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdeg v))
    have hsq2 : Real.sqrt (wdeg W v) ^ 2 = wdeg W v := Real.sq_sqrt (le_of_lt (hdeg v))
    field_simp [hsv]
    rw [hsq2, mul_comm]
  have hx_norm : ∑ v : V, wdeg W v * (x v) ^ 2 = 1 := by
    rw [← hf1, dotProduct_self_eq_sum_sq]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [x, dSqrt, div_pow, Real.sq_sqrt (le_of_lt (hdeg v))]
    field_simp [ne_of_gt (hdeg v)]
  have hx_dir : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 = μ := by
    rw [hμ_eq, normLap_quadForm_eq_half_sum_sq hW hdeg f]
  obtain ⟨m, hm_gt, hm_lt⟩ := exists_weighted_median (wdeg W) x hdeg
  let g : V → ℝ := fun v => x v - m
  let gp : V → ℝ := fun v => max (g v) 0
  let gm : V → ℝ := fun v => max (-g v) 0
  have hgp_nn : ∀ v : V, 0 ≤ gp v := fun v => le_max_right _ _
  have hgm_nn : ∀ v : V, 0 ≤ gm v := fun v => le_max_right _ _
  have hg_sq_split : ∀ v : V, (g v) ^ 2 = (gp v) ^ 2 + (gm v) ^ 2 := fun v => by
    simp only [gp, gm]
    by_cases h : 0 ≤ g v
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hdiff_split : ∀ u v : V, (gp u - gp v) ^ 2 + (gm u - gm v) ^ 2 ≤ (g u - g v) ^ 2 := by
    intro u v
    simp only [gp, gm]
    by_cases hu : 0 ≤ g u <;> by_cases hv : 0 ≤ g v
    · rw [max_eq_left hu, max_eq_left hv, max_eq_right (by linarith),
        max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_left hu, max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith), max_eq_left hv, max_eq_left (by linarith),
        max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith)]; nlinarith
  have hg_var : ∑ v : V, wdeg W v * (x v) ^ 2 ≤ ∑ v : V, wdeg W v * (g v) ^ 2 := by
    have hexp : ∑ v : V, wdeg W v * (g v) ^ 2 =
        (∑ v : V, wdeg W v * (x v) ^ 2) - 2 * m * (∑ v : V, wdeg W v * x v) +
        m ^ 2 * vol W Finset.univ := by
      unfold vol
      have h1 : ∀ v : V, wdeg W v * (g v) ^ 2 =
          wdeg W v * (x v) ^ 2 - 2 * m * (wdeg W v * x v) + m ^ 2 * wdeg W v := fun v => by
        simp only [g]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hx_orth, mul_zero, sub_zero]
    have hnn_term : 0 ≤ m ^ 2 * vol W Finset.univ :=
      mul_nonneg (sq_nonneg m) (Finset.sum_nonneg fun v _ => le_of_lt (hdeg v))
    linarith
  set Np : ℝ := (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (gp u - gp v) ^ 2
  set Nm : ℝ := (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (gm u - gm v) ^ 2
  set Dp : ℝ := ∑ v : V, wdeg W v * (gp v) ^ 2
  set Dm : ℝ := ∑ v : V, wdeg W v * (gm v) ^ 2
  have hD_sum : Dp + Dm = ∑ v : V, wdeg W v * (g v) ^ 2 := by
    simp only [Dp, Dm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← mul_add, hg_sq_split v]
  have hN_sum : Np + Nm ≤ μ * (Dp + Dm) := by
    have h1 : Np + Nm ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, W u v * (g u - g v) ^ 2 := by
      simp only [Np, Nm, ← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (hdiff_split u v) (hnn u v)
    have h2 : ∑ u : V, ∑ v : V, W u v * (g u - g v) ^ 2 =
        ∑ u : V, ∑ v : V, W u v * (x u - x v) ^ 2 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by simp only [g]; ring
    rw [h2] at h1
    rw [hx_dir] at h1
    rw [hD_sum]
    have h3 : μ * 1 ≤ μ * ∑ v : V, wdeg W v * (g v) ^ 2 :=
      mul_le_mul_of_nonneg_left (hx_norm ▸ hg_var) hμ_nn
    linarith
  have hD_sum_pos : 0 < Dp + Dm := by linarith [hx_norm, hg_var, hD_sum]
  have hDp_nn : 0 ≤ Dp := Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (hdeg v)) (sq_nonneg _)
  have hDm_nn : 0 ≤ Dm := Finset.sum_nonneg fun v _ => mul_nonneg (le_of_lt (hdeg v)) (sq_nonneg _)
  have hNp_nn : 0 ≤ Np :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hnn u v) (sq_nonneg _))
  have hNm_nn : 0 ≤ Nm :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (hnn u v) (sq_nonneg _))
  have hvol_gp : vol W (Finset.univ.filter fun v => 0 < gp v) ≤ vol W Finset.univ / 2 := by
    have hf : (Finset.univ.filter fun v => 0 < gp v) = (Finset.univ.filter fun v => m < x v) := by
      ext v; simp [gp, g]
    rw [hf]; exact hm_gt
  have hvol_gm : vol W (Finset.univ.filter fun v => 0 < gm v) ≤ vol W Finset.univ / 2 := by
    have hf : (Finset.univ.filter fun v => 0 < gm v) = (Finset.univ.filter fun v => x v < m) := by
      ext v; simp [gm, g]
    rw [hf]; exact hm_lt
  by_cases hgood_p : 0 < Dp ∧ Np ≤ μ * Dp
  · exact sweep_cut_cheeger hW hnn hdeg hcard hgp_nn hvol_gp hgood_p.1 hμ_nn hgood_p.2
  · have hgood_m : 0 < Dm ∧ Nm ≤ μ * Dm := by
      by_cases hDp0 : Dp = 0
      · have hDm_pos : 0 < Dm := by linarith
        exact ⟨hDm_pos, by nlinarith⟩
      · have hDp_pos : 0 < Dp := lt_of_le_of_ne hDp_nn (Ne.symm hDp0)
        have hNp_gt : μ * Dp < Np := by
          by_contra hle; exact hgood_p ⟨hDp_pos, le_of_not_gt hle⟩
        have hNm_lt : Nm < μ * Dm := by linarith
        have hDm_pos : 0 < Dm := by
          by_contra hle
          have hDm0 : Dm = 0 := le_antisymm (le_of_not_gt hle) hDm_nn
          rw [hDm0, mul_zero] at hNm_lt
          linarith
        exact ⟨hDm_pos, le_of_lt hNm_lt⟩
    exact sweep_cut_cheeger hW hnn hdeg hcard hgm_nn hvol_gm hgood_m.1 hμ_nn hgood_m.2

/-! ### Chung's Directed Laplacian & Two-Sided Directed Cheeger Inequality (2005) -/

/-- Circulation matrix `F u v = π u * P u v` of a Markov transition matrix `P` and measure `π`. -/
def circulationMat (P : Matrix V V ℝ) (π : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => π u * P u v

/-- Symmetrized circulation weight matrix `W_dir u v = (π u * P u v + π v * P v u) / 2`. -/
noncomputable def symCirculationMat (P : Matrix V V ℝ) (π : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v => (π u * P u v + π v * P v u) / 2

/-- Chung's (2005) symmetrized directed Laplacian
`ℒ_dir = I - (Π¹/² P Π⁻¹/² + Π⁻¹/² Pᵀ Π¹/²) / 2`. -/
noncomputable def chungDirLap (P : Matrix V V ℝ) (π : V → ℝ) : Matrix V V ℝ :=
  1 - (1 / 2 : ℝ) • Matrix.of fun u v =>
    Real.sqrt (π u) * P u v * (Real.sqrt (π v))⁻¹ +
    (Real.sqrt (π u))⁻¹ * P v u * Real.sqrt (π v)

/-- Directed algebraic connectivity `λ₂(ℒ_dir)` on `(Π¹/² 1)⊥`. -/
noncomputable def chungDirAlgConn (P : Matrix V V ℝ) (π : V → ℝ) : ℝ :=
  lambda2Perp (chungDirLap P π) (fun v => Real.sqrt (π v))

/-- Chung's (2005) directed conductance
`h_dir(P, π) = min_{∅ ≠ S ⊂neq V} F(S, Sᶜ) / min(π(S), π(Sᶜ))` where `F u v = π u * P u v`. -/
noncomputable def chungDirConductance (P : Matrix V V ℝ) (π : V → ℝ) : ℝ :=
  if h : (properNonemptySubsets V).Nonempty then
    (properNonemptySubsets V).inf' h fun S =>
      cutWeight (circulationMat P π) S Sᶜ / min (∑ v ∈ S, π v) (∑ v ∈ Sᶜ, π v)
  else 0

omit [Fintype V] [DecidableEq V] in
lemma symCirculationMat_isHermitian (P : Matrix V V ℝ) (π : V → ℝ) :
    (symCirculationMat P π).IsHermitian := by
  ext u v
  simp [Matrix.conjTranspose_apply, star_trivial, symCirculationMat, add_comm]

omit [Fintype V] [DecidableEq V] in
lemma symCirculationMat_nonneg {P : Matrix V V ℝ} {π : V → ℝ}
    (hPnn : ∀ u v : V, 0 ≤ P u v) (hπ_pos : ∀ v : V, 0 < π v) (u v : V) :
    0 ≤ symCirculationMat P π u v := by
  simp only [symCirculationMat, Matrix.of_apply]
  have := mul_nonneg (le_of_lt (hπ_pos u)) (hPnn u v)
  have := mul_nonneg (le_of_lt (hπ_pos v)) (hPnn v u)
  linarith

omit [DecidableEq V] in
lemma wdeg_symCirculationMat {P : Matrix V V ℝ} {π : V → ℝ}
    (hrow : ∀ u : V, ∑ v : V, P u v = 1) (hstat : Pᵀ *ᵥ π = π) (v : V) :
    wdeg (symCirculationMat P π) v = π v := by
  unfold wdeg symCirculationMat
  simp only [Matrix.of_apply, add_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    hrow v, mul_one]
  have hcol : ∑ u : V, π u * P u v = π v := by
    have := congr_fun hstat v
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
  rw [hcol]
  ring

lemma chungDirLap_eq_normLap {P : Matrix V V ℝ} {π : V → ℝ}
    (hrow : ∀ u : V, ∑ v : V, P u v = 1) (hstat : Pᵀ *ᵥ π = π)
    (hπ_pos : ∀ v : V, 0 < π v) :
    chungDirLap P π = normLap (symCirculationMat P π) := by
  ext u v
  have hdu : wdeg (symCirculationMat P π) u = π u := wdeg_symCirculationMat hrow hstat u
  have hdv : wdeg (symCirculationMat P π) v = π v := wdeg_symCirculationMat hrow hstat v
  have hsu : Real.sqrt (π u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hπ_pos u))
  have hsv : Real.sqrt (π v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hπ_pos v))
  have hsqu : Real.sqrt (π u) * Real.sqrt (π u) = π u := Real.mul_self_sqrt (le_of_lt (hπ_pos u))
  have hsqv : Real.sqrt (π v) * Real.sqrt (π v) = π v := Real.mul_self_sqrt (le_of_lt (hπ_pos v))
  simp only [chungDirLap, normLap, normAdj, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, hdu, hdv]
  congr 1
  simp only [symCirculationMat, Matrix.of_apply]
  calc (1 / 2 : ℝ) * (Real.sqrt (π u) * P u v * (Real.sqrt (π v))⁻¹ +
        (Real.sqrt (π u))⁻¹ * P v u * Real.sqrt (π v))
      = (Real.sqrt (π u))⁻¹ * ((Real.sqrt (π u) * Real.sqrt (π u)) * P u v +
          (Real.sqrt (π v) * Real.sqrt (π v)) * P v u) / 2 * (Real.sqrt (π v))⁻¹ := by
          field_simp [hsu, hsv]
    _ = (Real.sqrt (π u))⁻¹ * ((π u * P u v + π v * P v u) / 2) * (Real.sqrt (π v))⁻¹ := by
          rw [hsqu, hsqv]; ring

lemma cutWeight_symCirculationMat_eq {P : Matrix V V ℝ} {π : V → ℝ}
    (hrow : ∀ u : V, ∑ v : V, P u v = 1) (hstat : Pᵀ *ᵥ π = π) (S : Finset V) :
    cutWeight (symCirculationMat P π) S Sᶜ = cutWeight (circulationMat P π) S Sᶜ := by
  let F := circulationMat P π
  have hcirc : cutWeight F Sᶜ S = cutWeight F S Sᶜ := by
    have hsum_row : cutWeight F S S + cutWeight F S Sᶜ = ∑ u ∈ S, π u := by
      unfold cutWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      simp [F, circulationMat, ← Finset.mul_sum, hrow u]
    have hsum_col : cutWeight F S S + cutWeight F Sᶜ S = ∑ v ∈ S, π v := by
      unfold cutWeight
      calc (∑ u ∈ S, ∑ v ∈ S, F u v) + (∑ u ∈ Sᶜ, ∑ v ∈ S, F u v)
          = (∑ v ∈ S, ∑ u ∈ S, F u v) + (∑ v ∈ S, ∑ u ∈ Sᶜ, F u v) := by
              congr 1
              · exact Finset.sum_comm
              · exact Finset.sum_comm
        _ = ∑ v ∈ S, ((∑ u ∈ S, F u v) + ∑ u ∈ Sᶜ, F u v) := (Finset.sum_add_distrib).symm
        _ = ∑ v ∈ S, ∑ u : V, F u v :=
              Finset.sum_congr rfl fun v _ => by
                rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        _ = ∑ v ∈ S, π v :=
              Finset.sum_congr rfl fun v _ => by
                have hcol := congr_fun hstat v
                simpa [F, circulationMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                  mul_comm] using hcol
    linarith
  have hsplit : cutWeight (symCirculationMat P π) S Sᶜ =
      (cutWeight F S Sᶜ + cutWeight F Sᶜ S) / 2 := by
    unfold cutWeight symCirculationMat
    simp only [Matrix.of_apply, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    rfl
  rw [hsplit, hcirc]
  ring

lemma chungDirConductance_eq_cheegerConst {P : Matrix V V ℝ} {π : V → ℝ}
    (hrow : ∀ u : V, ∑ v : V, P u v = 1) (hstat : Pᵀ *ᵥ π = π) :
    chungDirConductance P π = cheegerConst (symCirculationMat P π) := by
  unfold chungDirConductance cheegerConst
  split_ifs with h
  · refine Finset.inf'_congr h rfl fun S _ => ?_
    rw [cutWeight_symCirculationMat_eq hrow hstat S]
    have hvol : ∀ T : Finset V, vol (symCirculationMat P π) T = ∑ v ∈ T, π v := fun T => by
      unfold vol; exact Finset.sum_congr rfl fun v _ => wdeg_symCirculationMat hrow hstat v
    rw [hvol S, hvol Sᶜ]
  · rfl

/-- **Chung's Directed Cheeger Inequality (2005, Two-Sided):** for any row-stochastic matrix `P`
with strictly positive stationary vector `π > 0` (`Pᵀ *ᵥ π = π`) on `|V| ≥ 2`:
`λ₂(ℒ_dir) / 2 ≤ h_dir(P, π) ≤ √(2 * λ₂(ℒ_dir))`. -/
theorem chung_directed_cheeger [Nonempty V] {P : Matrix V V ℝ} {π : V → ℝ}
    (hPnn : ∀ u v : V, 0 ≤ P u v) (hrow : ∀ u : V, ∑ v : V, P u v = 1)
    (hπ_pos : ∀ v : V, 0 < π v) (hstat : Pᵀ *ᵥ π = π)
    (hcard : 2 ≤ Fintype.card V) :
    chungDirAlgConn P π / 2 ≤ chungDirConductance P π ∧
      chungDirConductance P π ≤ Real.sqrt (2 * chungDirAlgConn P π) := by
  let W := symCirculationMat P π
  have hW : W.IsHermitian := symCirculationMat_isHermitian P π
  have hWnn : ∀ u v : V, 0 ≤ W u v := symCirculationMat_nonneg hPnn hπ_pos
  have hdeg_eq : ∀ v : V, wdeg W v = π v := wdeg_symCirculationMat hrow hstat
  have hdeg_pos : ∀ v : V, 0 < wdeg W v := fun v => by rw [hdeg_eq v]; exact hπ_pos v
  have hlap_eq : chungDirLap P π = normLap W := chungDirLap_eq_normLap hrow hstat hπ_pos
  have hcond_eq : chungDirConductance P π = cheegerConst W :=
    chungDirConductance_eq_cheegerConst hrow hstat
  have hd_eq : dSqrt W = fun v => Real.sqrt (π v) := funext fun v => by simp [dSqrt, hdeg_eq v]
  have halg_eq : chungDirAlgConn P π = normAlgConn W := by
    simp only [chungDirAlgConn, normAlgConn, hlap_eq, hd_eq]
  rw [halg_eq, hcond_eq]
  exact ⟨cheeger_lower_bound hW hWnn hdeg_pos hcard, cheeger_upper_bound hW hWnn hdeg_pos hcard⟩

/-- **Perron–Frobenius ↔ Chung Directed Cheeger Bridge:** every irreducible row-stochastic matrix
`P` on `|V| ≥ 2` admits a strictly positive normalized stationary distribution `π > 0`
(`∑ v, π v = 1`, `Pᵀ *ᵥ π = π`) satisfying the two-sided directed Cheeger inequality. -/
theorem exists_stationary_chung_directed_cheeger [Nonempty V] {P : Matrix V V ℝ}
    (hIrr : SpectralPerron.IsIrreducible P) (hrow : ∀ u : V, ∑ v : V, P u v = 1)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ π : V → ℝ, (∀ v : V, 0 < π v) ∧ (∑ v : V, π v = 1) ∧ Pᵀ *ᵥ π = π ∧
      chungDirAlgConn P π / 2 ≤ chungDirConductance P π ∧
      chungDirConductance P π ≤ Real.sqrt (2 * chungDirAlgConn P π) := by
  have hP1 : P *ᵥ oneVec V = (1 : ℝ) • oneVec V := by
    ext u; simp [Matrix.mulVec, dotProduct, oneVec, hrow u]
  have hρ : SpectralPerron.perronRoot P = 1 :=
    (SpectralPerron.eigenvalue_eq_perronRoot_of_pos_eigenvector hIrr.1 (fun _ => zero_lt_one)
      hP1).symm
  obtain ⟨_, π, _, _, hπ_pos, hπ_sum, _, _, hPπ⟩ :=
    SpectralPerron.perron_frobenius_exists_right_and_left hIrr
  rw [hρ, one_smul] at hPπ
  exact ⟨π, hπ_pos, hπ_sum, hPπ, chung_directed_cheeger hIrr.1 hrow hπ_pos hPπ hcard⟩

end LaplacianAndCheeger

/-! ## Section 5: Complex Schur Unitary Triangularization & Non-Normal Regular Schur Decomposition -/

section ComplexSchur

/-- Complex Frobenius norm squared `∑ i, ∑ j, ‖M i j‖^2`. -/
private noncomputable def cfrobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2

private lemma cfrobSq_eq_trace_re {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    cfrobSq M = ((Mᴴ * M).trace).re := by
  simp only [cfrobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.sq_norm, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma cfrobSq_unitary_conj {n : ℕ} (U M : Matrix (Fin n) (Fin n) ℂ)
    (_hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    cfrobSq (Uᴴ * M * U) = cfrobSq M := by
  rw [cfrobSq_eq_trace_re, cfrobSq_eq_trace_re]
  congr 1
  have h1 : (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) = Uᴴ * (Mᴴ * M) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [show U * (Uᴴ * (M * U)) = (U * Uᴴ) * (M * U) by simp [Matrix.mul_assoc], hU2, Matrix.one_mul]
  rw [h1, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]

private lemma upperTri_pow_diag {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j : Fin n, j < i → T i j = 0) :
    ∀ k : ℕ, (∀ i j : Fin n, j < i → (T ^ k) i j = 0) ∧
      (∀ i : Fin n, (T ^ k) i i = (T i i) ^ k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun i j h => ?_, fun i => by simp⟩
    simp [ne_of_gt h]
  | succ k ih =>
    rcases ih with ⟨hlow, hdiag⟩
    rw [pow_succ]
    refine ⟨fun i j hji => ?_, fun i => ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hir : r < i
      · rw [hlow i r hir, zero_mul]
      · have hjr : j < r := lt_of_lt_of_le hji (le_of_not_gt hir)
        rw [hT r j hjr, mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hdiag i, pow_succ]
      · intro r _ hri
        rcases lt_or_gt_of_ne hri with hlt | hgt
        · rw [hlow i r hlt, zero_mul]
        · rw [hT r i hgt, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Complete a unit vector `u₀ : EuclideanSpace ℂ (Fin (n + 1))` to a unitary matrix whose 0-th
column is `u₀`. -/
private lemma exists_unitary_first_col {n : ℕ} (u₀ : EuclideanSpace ℂ (Fin (n + 1)))
    (hu₀ : ‖u₀‖ = 1) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ i : Fin (n + 1), W i 0 = u₀ i := by
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin (n + 1))) := (Submodule.span ℂ {u₀})ᗮ
  have hu_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀; norm_num at hu₀
  have hdim_span : Module.finrank ℂ (Submodule.span ℂ {u₀}) = 1 :=
    finrank_span_singleton hu_ne
  have hdim_S : Module.finrank ℂ S = n := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {u₀})
    have hE : Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
    rw [hdim_span, hE] at hadd
    change 1 + Module.finrank ℂ S = n + 1 at hadd
    omega
  let bS : OrthonormalBasis (Fin n) ℂ S :=
    (stdOrthonormalBasis ℂ S).reindex (Fintype.equivFinOfCardEq (by simp [hdim_S]))
  let cols : Fin (n + 1) → EuclideanSpace ℂ (Fin (n + 1)) :=
    Fin.cases u₀ (fun j => (bS j).1)
  have horth : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [cols, Fin.cases_zero, ite_true]
      rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
    · simp only [cols, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j').symm, ite_false]
      have hmem : (bS j').1 ∈ S := (bS j').2
      exact inner_eq_zero_symm.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem)
    · simp only [cols, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero i', ite_false]
      have hmem : (bS i').1 ∈ S := (bS i').2
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
    · simp only [cols, Fin.cases_succ, Fin.succ_inj]
      have h := orthonormal_iff_ite.mp bS.orthonormal i' j'
      simpa [Submodule.coe_inner] using h
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => cols j i
  have hW1 : Wᴴ * W = 1 := by
    ext i j
    have h := orthonormal_iff_ite.mp horth i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, W, Matrix.of_apply]
    simpa [dotProduct, mul_comm] using h
  have hW2 : W * Wᴴ = 1 := mul_eq_one_comm.mp hW1
  exact ⟨W, hW1, hW2, fun i => rfl⟩

/-- **Self-Contained Complex Schur Unitary Triangularization:**
For every `M : Matrix (Fin n) (Fin n) ℂ`, there exists a unitary matrix `U` such that
`Uᴴ * M * U` is upper triangular (`∀ i j, j < i → (Uᴴ * M * U) i j = 0`). -/
theorem exists_unitary_schur_upperTriangular :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
      ∃ U : Matrix (Fin n) (Fin n) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        ∀ i j : Fin n, j < i → (Uᴴ * M * U) i j = 0
  | 0, _ => ⟨1, by simp, by simp, fun i => Fin.elim0 i⟩
  | n + 1, M => by
    let f : Module.End ℂ (EuclideanSpace ℂ (Fin (n + 1))) := Matrix.toEuclideanLin M
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u₀ : EuclideanSpace ℂ (Fin (n + 1)) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu₀_norm : ‖u₀‖ = 1 := by
      simp only [u₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le)]
      exact inv_mul_cancel₀ hv_norm_pos.ne'
    have hu₀_eig : M *ᵥ (u₀.ofLp) = μ • (u₀.ofLp) := by
      have hv_eq : f v = μ • v := by
        rw [Module.End.genEigenspace_one] at hv_eig
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hv_eig)
      have hv_mv : M *ᵥ v.ofLp = μ • v.ofLp := congr_arg WithLp.ofLp hv_eq
      change M *ᵥ (((‖v‖⁻¹ : ℝ) : ℂ) • v.ofLp) = μ • (((‖v‖⁻¹ : ℝ) : ℂ) • v.ofLp)
      rw [Matrix.mulVec_smul, hv_mv, smul_comm]
    obtain ⟨W, hW1, hW2, hWcol0⟩ := exists_unitary_first_col u₀ hu₀_norm
    let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Wᴴ * M * W
    have hN_col0 : ∀ i : Fin (n + 1), N i 0 = if i = 0 then μ else 0 := by
      intro i
      have hMW0 : (M * W) *ᵥ Pi.single 0 1 = μ • (W *ᵥ Pi.single 0 1) := by
        have hcol : W *ᵥ Pi.single 0 1 = u₀.ofLp := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hWcol0 r]
        rw [← Matrix.mulVec_mulVec, hcol, hu₀_eig]
      have hN0 : N *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
        calc (Wᴴ * M * W) *ᵥ Pi.single 0 1
            = Wᴴ *ᵥ ((M * W) *ᵥ Pi.single 0 1) := by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = Wᴴ *ᵥ (μ • (W *ᵥ Pi.single 0 1)) := by rw [hMW0]
          _ = μ • ((Wᴴ * W) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
          _ = μ • Pi.single 0 1 := by rw [hW1, Matrix.one_mulVec]
      have := congr_fun hN0 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    let M' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => N i.succ j.succ
    obtain ⟨U', hU'1, hU'2, hT'⟩ := exists_unitary_schur_upperTriangular M'
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hV1 : Vᴴ * V = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [V, Matrix.conjTranspose_apply]
      · simp [V, Matrix.conjTranspose_apply, (Fin.succ_ne_zero j').symm]
      · simp [V, Matrix.conjTranspose_apply, Fin.succ_ne_zero i']
      · simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          mul_zero, zero_add, Fin.succ_inj]
        have := congr_fun (congr_fun hU'1 i') j'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have hV2 : V * Vᴴ = 1 := mul_eq_one_comm.mp hV1
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := W * V
    have hU1 : Uᴴ * U = 1 := by
      calc (W * V)ᴴ * (W * V) = Vᴴ * (Wᴴ * W) * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW1, Matrix.mul_one, hV1]
    have hU2 : U * Uᴴ = 1 := mul_eq_one_comm.mp hU1
    have hUMU : Uᴴ * M * U = Vᴴ * N * V := by
      simp only [U, N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    refine ⟨U, hU1, hU2, fun i j hji => ?_⟩
    rw [hUMU]
    have hVN_col0 : ∀ r : Fin (n + 1), (Vᴴ * N) r 0 = if r = 0 then μ else 0 := by
      intro r
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp [V, Matrix.conjTranspose_apply, hN_col0]
      · simp [V, Matrix.conjTranspose_apply, hN_col0, Fin.succ_ne_zero r']
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun i' => ?_) i hji
    refine Fin.cases ?_ (fun j' => ?_) j
    · intro _
      simp [V, hVN_col0, Fin.succ_ne_zero i']
    · intro hji'
      have hsub : j' < i' := Fin.succ_lt_succ_iff.mp hji'
      have hzero_term : (Vᴴ * N) i'.succ 0 * V 0 j'.succ = 0 := by simp [V]
      rw [hzero_term, zero_add]
      have hblk : ∑ r : Fin n, (Vᴴ * N) i'.succ r.succ * V r.succ j'.succ =
          (U'ᴴ * M' * U') i' j' := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : (Vᴴ * N) i'.succ r.succ = (U'ᴴ * M') i' r := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
          simp [V, M', Matrix.conjTranspose_apply]
        simp [h1, V]
      rw [hblk]
      exact hT' i' j' hsub

/-- **Largest Singular Value of a `d`-Regular Nonnegative Matrix:** `σ₁(A) ≤ d` by Cauchy–Schwarz. -/
theorem adjMatrix_singularVal1_le_deg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hnn : ∀ i j : V, 0 ≤ A i j)
    (hrow : ∀ i : V, ∑ j : V, A i j = d)
    (hcol : ∀ j : V, ∑ i : V, A i j = d) :
    singularVal1 A ≤ d := by
  have hsq : (singularVal1 A) ^ 2 ≤ d ^ 2 := by
    rw [singularVal1_sq, maxEig_le_iff]
    intro x
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose,
      dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq]
    have hrow_cs : ∀ i : V, ((A *ᵥ x) i) ^ 2 ≤ d * ∑ j : V, A i j * (x j) ^ 2 := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => Real.sqrt (A i j)) (fun j => Real.sqrt (A i j) * x j)
      have h1 : ∑ j : V, Real.sqrt (A i j) * (Real.sqrt (A i j) * x j) = (A *ᵥ x) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hnn i j)]
      have h2 : ∑ j : V, (Real.sqrt (A i j)) ^ 2 = d := by
        rw [← hrow i]
        exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hnn i j)
      have h3 : ∑ j : V, (Real.sqrt (A i j) * x j) ^ 2 = ∑ j : V, A i j * (x j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hnn i j)]
      rwa [h1, h2, h3] at h
    calc ∑ i : V, ((A *ᵥ x) i) ^ 2
        ≤ ∑ i : V, d * ∑ j : V, A i j * (x j) ^ 2 := Finset.sum_le_sum fun i _ => hrow_cs i
      _ = d * ∑ j : V, (∑ i : V, A i j) * (x j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = d ^ 2 * ∑ j : V, (x j) ^ 2 := by
          simp_rw [hcol, ← Finset.mul_sum]; ring
  nlinarith [singularVal1_nonneg A, hd]

/-- **Non-Normal Schur Decomposition for Any `d`-Regular `{0, 1}` Matrix:**
For ANY (not necessarily normal!) `d`-regular `{0, 1}` matrix `A` on a nonempty finite set `V`,
there exist complex non-Perron eigenvalues `lam : Fin (|V| - 1) → ℂ` satisfying:
1. `∀ k ≥ 1, ((A.map Complex.ofReal) ^ k).trace = (d : ℂ) ^ k + ∑ i, (lam i) ^ k`;
2. `∑ i, ‖lam i‖ ^ 2 ≤ d * (|V| - d)` (Schur–Frobenius inequality);
3. `∀ i, ‖lam i‖ ≤ secondSingularVal A d` (non-normal SVD bound);
4. `∀ i, ‖lam i‖ ≤ d` (spectral disk bound). -/
theorem nonnormal_regular_schur_decomp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h01 : ∀ i j : V, A i j = 0 ∨ A i j = 1)
    (hrow : ∀ i : V, ∑ j : V, A i j = d)
    (hcol : ∀ j : V, ∑ i : V, A i j = d) :
    ∃ lam : Fin (Fintype.card V - 1) → ℂ,
      (∀ k : ℕ, 1 ≤ k →
        ((A.map Complex.ofReal) ^ k).trace = (d : ℂ) ^ k + ∑ i, (lam i) ^ k) ∧
      (∑ i, ‖lam i‖ ^ 2 ≤ d * ((Fintype.card V : ℝ) - d)) ∧
      (∀ i, ‖lam i‖ ≤ secondSingularVal A d) ∧
      (∀ i, ‖lam i‖ ≤ d) := by
  set n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let m := n - 1
  have hm1 : m + 1 = n := by omega
  let e : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq (by omega : Fintype.card V = m + 1)).symm
  let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.reindex e.symm e.symm
  let B : Matrix V V ℝ := deflate A (oneVec V) d
  let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := B.reindex e.symm e.symm
  have hA'_row : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), A' i j = d := fun i => by
    change ∑ j : Fin (m + 1), A (e i) (e j) = d
    rw [Equiv.sum_comp e (fun v => A (e i) v)]; exact hrow (e i)
  have hA'_col : ∀ j : Fin (m + 1), ∑ i : Fin (m + 1), A' i j = d := fun j => by
    change ∑ i : Fin (m + 1), A (e i) (e j) = d
    rw [Equiv.sum_comp e (fun u => A u (e j))]; exact hcol (e j)
  let u₀ : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun _ : Fin (m + 1) => ((Real.sqrt (n : ℝ))⁻¹ : ℂ))
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u₀, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcast : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hm1
      rw [hcast, mul_inv_cancel₀ hn_pos.ne']
    nlinarith [norm_nonneg u₀]
  obtain ⟨W, hW1, hW2, hWcol0⟩ := exists_unitary_first_col u₀ hu₀_norm
  have hW_e0 : W *ᵥ Pi.single 0 1 = u₀.ofLp := by
    ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hWcol0 r]
  let AC : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := A'.map Complex.ofReal
  let BC : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := B'.map Complex.ofReal
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Wᴴ * AC * W
  have hAC_u0 : AC *ᵥ u₀.ofLp = (d : ℂ) • u₀.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, AC, Matrix.map_apply, u₀, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hA'_row i]
  have hACh_u0 : ACᴴ *ᵥ u₀.ofLp = (d : ℂ) • u₀.ofLp := by
    ext j
    simp only [Matrix.mulVec, dotProduct, AC, Matrix.conjTranspose_apply, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal, u₀, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hA'_col j]
  have hN_col0 : ∀ i : Fin (m + 1), N i 0 = if i = 0 then (d : ℂ) else 0 := by
    intro i
    have h1 : N *ᵥ Pi.single 0 1 = (d : ℂ) • Pi.single 0 1 := by
      calc (Wᴴ * AC * W) *ᵥ Pi.single 0 1
          = Wᴴ *ᵥ (AC *ᵥ (W *ᵥ Pi.single 0 1)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = Wᴴ *ᵥ ((d : ℂ) • u₀.ofLp) := by rw [hW_e0, hAC_u0]
        _ = (d : ℂ) • ((Wᴴ * W) *ᵥ Pi.single 0 1) := by
              rw [← hW_e0, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (d : ℂ) • Pi.single 0 1 := by rw [hW1, Matrix.one_mulVec]
    have := congr_fun h1 i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hN_row0 : ∀ j : Fin (m + 1), N 0 j = if j = 0 then (d : ℂ) else 0 := by
    intro j
    have h1 : Nᴴ *ᵥ Pi.single 0 1 = (d : ℂ) • Pi.single 0 1 := by
      calc (Wᴴ * AC * W)ᴴ *ᵥ Pi.single 0 1
          = Wᴴ *ᵥ (ACᴴ *ᵥ (W *ᵥ Pi.single 0 1)) := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = Wᴴ *ᵥ ((d : ℂ) • u₀.ofLp) := by rw [hW_e0, hACh_u0]
        _ = (d : ℂ) • ((Wᴴ * W) *ᵥ Pi.single 0 1) := by
              rw [← hW_e0, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (d : ℂ) • Pi.single 0 1 := by rw [hW1, Matrix.one_mulVec]
    have h2 := congr_arg star (congr_fun h1 j)
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Pi.smul_apply, smul_eq_mul, star_star] at h2
    rw [h2]; by_cases hj : j = 0 <;> simp [hj, Complex.conj_ofReal]
  let M' : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => N i.succ j.succ
  have hWBW : ∀ i j : Fin (m + 1),
      (Wᴴ * BC * W) i j =
        Fin.cases (0 : ℂ) (fun i' => Fin.cases (0 : ℂ) (fun j' => M' i' j') j) i := by
    have hJ : BC = AC - ((d / (n : ℝ) : ℝ) : ℂ) •
        Matrix.vecMulVec (fun _ : Fin (m + 1) => (1 : ℂ)) (fun _ : Fin (m + 1) => (1 : ℂ)) := by
      ext i j
      simp only [BC, AC, B', A', B, deflate_oneVec_eq, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, allOnesMat, Matrix.of_apply,
        smul_eq_mul, mul_one, Matrix.vecMulVec_apply]
      push_cast; rfl
    have hW1' : Wᴴ *ᵥ (fun _ : Fin (m + 1) => (1 : ℂ)) =
        (Real.sqrt (n : ℝ) : ℂ) • Pi.single 0 1 := by
      have hone : (fun _ : Fin (m + 1) => (1 : ℂ)) = (Real.sqrt (n : ℝ) : ℂ) • u₀.ofLp := by
        ext r; simp only [u₀, Pi.smul_apply, smul_eq_mul]
        have hs : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hn_pos).ne'
        symm; exact mul_inv_cancel₀ hs
      rw [hone, ← hW_e0, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hW1, Matrix.one_mulVec]
    have hWJW : Wᴴ * Matrix.vecMulVec (fun _ : Fin (m + 1) => (1 : ℂ))
        (fun _ : Fin (m + 1) => (1 : ℂ)) * W =
        (n : ℂ) • Matrix.vecMulVec (Pi.single 0 (1 : ℂ)) (Pi.single 0 (1 : ℂ)) := by
      ext i j
      have hl : (Wᴴ * Matrix.vecMulVec (fun _ : Fin (m + 1) => (1 : ℂ))
          (fun _ : Fin (m + 1) => (1 : ℂ)) * W) i j =
          (Wᴴ *ᵥ (fun _ : Fin (m + 1) => (1 : ℂ))) i *
            star ((Wᴴ *ᵥ (fun _ : Fin (m + 1) => (1 : ℂ))) j) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, mul_one, Finset.sum_mul, Finset.mul_sum,
          star_sum, star_star]
      rw [hl, hW1']
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.single_apply, Complex.star_def]
      have hsq : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = (n : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hn_pos.le
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, hsq]
    have hmat : Wᴴ * BC * W = N - (d : ℂ) • Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
      rw [hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWJW, smul_smul]
      have hdn : ((d / (n : ℝ) : ℝ) : ℂ) * (n : ℂ) = (d : ℂ) := by
        push_cast; field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast hn_pos.ne']
      rw [hdn]
    intro i j
    rw [hmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [hN_col0]
    · simp [hN_row0]
    · simp [hN_col0, Fin.succ_ne_zero i']
    · simp [M', Fin.succ_ne_zero i', Fin.succ_ne_zero j']
  obtain ⟨U', hU'1, hU'2, hT'⟩ := exists_unitary_schur_upperTriangular M'
  let T' : Matrix (Fin m) (Fin m) ℂ := U'ᴴ * M' * U'
  let lam : Fin m → ℂ := fun i => T' i i
  let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
  have hP1 : Pᴴ * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [P, Matrix.conjTranspose_apply]
    · simp [P, Matrix.conjTranspose_apply, (Fin.succ_ne_zero j').symm]
    · simp [P, Matrix.conjTranspose_apply, Fin.succ_ne_zero i']
    · simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        mul_zero, zero_add, Fin.succ_inj]
      have := congr_fun (congr_fun hU'1 i') j'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  have hP2 : P * Pᴴ = 1 := mul_eq_one_comm.mp hP1
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := W * P
  have hQ1 : Qᴴ * Q = 1 := by
    calc (W * P)ᴴ * (W * P) = Pᴴ * (Wᴴ * W) * P := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW1, Matrix.mul_one, hP1]
  have hQ2 : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ1
  let TA : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qᴴ * AC * Q
  have hTA_eq : ∀ i j : Fin (m + 1),
      TA i j = Fin.cases (Fin.cases (d : ℂ) (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => T' i' j') j) i := by
    intro i j
    have h1 : TA = Pᴴ * N * P := by simp only [TA, Q, N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hN_row0]
    · simp only [P, Fin.cases_zero, Fin.cases_succ, mul_zero, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.conjTranspose_apply, Matrix.of_apply, zero_add,
        star_one, star_zero, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun r _ => by simp [hN_row0, Fin.succ_ne_zero r]
    · simp only [P, Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_zero, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun r _ => by simp [hN_col0, Fin.succ_ne_zero r]
    · have h0 : (Pᴴ * N) i'.succ 0 * P 0 j'.succ = 0 := by simp [P]
      rw [h0, zero_add]
      change ∑ r : Fin m, (Pᴴ * N) i'.succ r.succ * U' r j' = (U'ᴴ * M' * U') i' j'
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
      simp [P, M', Matrix.conjTranspose_apply]
  have hTB_eq : ∀ i j : Fin (m + 1),
      (Qᴴ * BC * Q) i j = Fin.cases (0 : ℂ)
        (fun i' => Fin.cases (0 : ℂ) (fun j' => T' i' j') j) i := by
    intro i j
    have h1 : Qᴴ * BC * Q = Pᴴ * (Wᴴ * BC * W) * P := by
      simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hWBW]
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hWBW]
    · simp [P, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ, hWBW]
    · have h0 : (Pᴴ * (Wᴴ * BC * W)) i'.succ 0 * P 0 j'.succ = 0 := by simp [P]
      rw [h0, zero_add]
      change ∑ r : Fin m, (Pᴴ * (Wᴴ * BC * W)) i'.succ r.succ * U' r j' = (U'ᴴ * M' * U') i' j'
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
      simp [P, hWBW, M', Matrix.mul_apply, Matrix.conjTranspose_apply]
  -- 1. Power-trace identity.
  have htrace : ∀ k : ℕ, 1 ≤ k →
      ((A.map Complex.ofReal) ^ k).trace = (d : ℂ) ^ k + ∑ i : Fin m, (lam i) ^ k := by
    intro k _
    have hTA_ut : ∀ i j : Fin (m + 1), j < i → TA i j = 0 := fun i j hji => by
      rw [hTA_eq]
      refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun i' => ?_) i hji
      refine Fin.cases (fun _ => rfl) (fun j' h => hT' i' j' (Fin.succ_lt_succ_iff.mp h)) j
    have hpow_conj : ∀ l : ℕ, TA ^ l = Qᴴ * (AC ^ l) * Q := by
      intro l
      induction l with
      | zero => simp [hQ1]
      | succ l ih =>
        rw [pow_succ, pow_succ, ih]
        simp only [TA, Matrix.mul_assoc]
        rw [show Q * (Qᴴ * (AC * Q)) = (Q * Qᴴ) * (AC * Q) by simp [Matrix.mul_assoc],
          hQ2, Matrix.one_mul]
    have htr_reidx : ((A.map Complex.ofReal) ^ k).trace = (AC ^ k).trace := by
      have hAC_re : AC = (A.map Complex.ofReal).reindex e.symm e.symm := rfl
      have hpow_re : ∀ l : ℕ, AC ^ l = ((A.map Complex.ofReal) ^ l).reindex e.symm e.symm := by
        intro l
        rw [hAC_re]
        induction l with
        | zero => ext i j; simp [Matrix.one_apply]
        | succ l ih =>
          rw [pow_succ, pow_succ, ih]
          ext i j
          simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
          exact Equiv.sum_comp e
            (fun x => ((A.map Complex.ofReal) ^ l) (e i) x * (A.map Complex.ofReal) x (e j))
      rw [hpow_re k]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      exact (Equiv.sum_comp e (fun x => ((A.map Complex.ofReal) ^ k) x x)).symm
    rw [htr_reidx, show (AC ^ k).trace = (TA ^ k).trace by
      rw [hpow_conj k, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul]]
    simp only [Matrix.trace, Matrix.diag_apply]
    have hd_pow := (upperTri_pow_diag TA hTA_ut k).2
    simp_rw [hd_pow, Fin.sum_univ_succ]
    simp [hTA_eq, lam]
  -- 2. Schur–Frobenius inequality.
  have hfrob : ∑ i : Fin m, ‖lam i‖ ^ 2 ≤ d * ((n : ℝ) - d) := by
    let TB : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Qᴴ * BC * Q
    have hdiag_le : ∀ i : Fin m, ‖lam i‖ ^ 2 ≤ ∑ j : Fin (m + 1), ‖TB i.succ j‖ ^ 2 := by
      intro i
      have hdiag : ‖lam i‖ ^ 2 = ‖TB i.succ i.succ‖ ^ 2 := by simp [TB, hTB_eq, lam]
      rw [hdiag]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖TB i.succ j‖) (Finset.mem_univ i.succ)
    have h1 : ∑ i : Fin m, ‖lam i‖ ^ 2 ≤ cfrobSq TB := by
      unfold cfrobSq
      rw [Fin.sum_univ_succ]
      exact (Finset.sum_le_sum fun i _ => hdiag_le i).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _))
    have h2 : cfrobSq TB = cfrobSq BC := cfrobSq_unitary_conj Q BC hQ1 hQ2
    have h3 : cfrobSq BC = frobSq B := by
      unfold cfrobSq frobSq
      change ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖(B (e i) (e j) : ℂ)‖ ^ 2 = _
      simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      calc ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B (e i) (e j) ^ 2
          = ∑ i : Fin (m + 1), ∑ v : V, B (e i) v ^ 2 :=
              Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun v : V => B (e i) v ^ 2)
        _ = ∑ u : V, ∑ v : V, B u v ^ 2 :=
              Equiv.sum_comp e (fun u : V => ∑ v : V, B u v ^ 2)
    have h4 : frobSq B = d * ((n : ℝ) - d) := by
      change frobSq (deflate A (oneVec V) d) = _
      rw [deflate_oneVec_eq]
      unfold frobSq
      have hsqA : ∀ i j : V, (A i j) ^ 2 = A i j := fun i j => by
        rcases h01 i j with h | h <;> simp [h]
      have hexp : ∀ i j : V,
          ((A - (d / (n : ℝ)) • allOnesMat V) i j) ^ 2 =
            A i j - 2 * (d / (n : ℝ)) * A i j + (d / (n : ℝ)) ^ 2 := fun i j => by
        change (A i j - (d / (n : ℝ)) * 1) ^ 2 = _
        nlinarith [hsqA i j]
      have hrow_sum : ∀ i : V, ∑ j : V, ((A - (d / (n : ℝ)) • allOnesMat V) i j) ^ 2 =
          d - 2 * (d / (n : ℝ)) * d + (n : ℝ) * (d / (n : ℝ)) ^ 2 := fun i => by
        rw [Finset.sum_congr rfl fun j _ => hexp i j,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow i]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      rw [Finset.sum_congr rfl fun i _ => hrow_sum i]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']; ring
    linarith only [h1, h2, h3, h4]
  -- 3 & 4. Every `lam i` is a complex eigenvalue of both `B` and `A`.
  have heig_B : ∀ i : Fin m, ∃ z : V → ℂ, z ≠ 0 ∧ (B.map Complex.ofReal) *ᵥ z = lam i • z := by
    intro i
    have hdet : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
      have hut : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).BlockTriangular id := by
        intro a b hab
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hba : b < a := hab
        have hTab : T' a b = 0 := hT' a b hba
        simp [hTab, ne_of_gt hba]
      rw [Matrix.det_of_isUpperTriangular hut]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [lam])
    obtain ⟨y, hy_ne, hy_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hT'y : T' *ᵥ y = lam i • y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy_eq
      exact hy_eq
    let yext : Fin (m + 1) → ℂ := Fin.cases 0 y
    have hyext_ne : yext ≠ 0 := by
      intro h0; apply hy_ne; funext j; exact congr_fun h0 j.succ
    let z' : Fin (m + 1) → ℂ := Q *ᵥ yext
    have hz'_ne : z' ≠ 0 := by
      intro h0; apply hyext_ne
      calc yext = (Qᴴ * Q) *ᵥ yext := by rw [hQ1, Matrix.one_mulVec]
        _ = Qᴴ *ᵥ z' := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hTB_yext : (Qᴴ * BC * Q) *ᵥ yext = lam i • yext := by
      ext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp [hTB_eq, yext]
      · simp only [hTB_eq, yext, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add,
          Pi.smul_apply, smul_eq_mul]
        exact congr_fun hT'y r'
    have hBC_z' : BC *ᵥ z' = lam i • z' := by
      calc BC *ᵥ (Q *ᵥ yext)
          = (Q * Qᴴ) *ᵥ (BC *ᵥ (Q *ᵥ yext)) := by rw [hQ2, Matrix.one_mulVec]
        _ = Q *ᵥ ((Qᴴ * BC * Q) *ᵥ yext) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = Q *ᵥ (lam i • yext) := by rw [hTB_yext]
        _ = lam i • z' := Matrix.mulVec_smul _ _ _
    let z : V → ℂ := fun v => z' (e.symm v)
    refine ⟨z, fun h0 => hz'_ne (funext fun r => by simpa [z] using congr_fun h0 (e r)), ?_⟩
    ext v
    have h1 := congr_fun hBC_z' (e.symm v)
    simp only [Matrix.mulVec, dotProduct, BC, B', Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [← h1]
    simpa [z, Equiv.apply_symm_apply] using
      (Equiv.sum_comp e (fun u : V => ((B v u : ℝ) : ℂ) * z u)).symm
  have hsigma2 : ∀ i : Fin m, ‖lam i‖ ≤ secondSingularVal A d := by
    intro i
    obtain ⟨z, hz_ne, hz_eig⟩ := heig_B i
    exact complex_eig_norm_le_sigma1 B hz_ne hz_eig
  have hdisk : ∀ i : Fin m, ‖lam i‖ ≤ d := by
    intro i
    have hdet : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
      have hut : (T' - lam i • (1 : Matrix (Fin m) (Fin m) ℂ)).BlockTriangular id := by
        intro a b hab
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hba : b < a := hab
        have hTab : T' a b = 0 := hT' a b hba
        simp [hTab, ne_of_gt hba]
      rw [Matrix.det_of_isUpperTriangular hut]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [lam])
    obtain ⟨y, hy_ne, hy_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hT'y : T' *ᵥ y = lam i • y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy_eq
      exact hy_eq
    let yext : Fin (m + 1) → ℂ := Fin.cases 0 y
    have hyext_ne : yext ≠ 0 := by
      intro h0; apply hy_ne; funext j; exact congr_fun h0 j.succ
    let z' : Fin (m + 1) → ℂ := Q *ᵥ yext
    have hz'_ne : z' ≠ 0 := by
      intro h0; apply hyext_ne
      calc yext = (Qᴴ * Q) *ᵥ yext := by rw [hQ1, Matrix.one_mulVec]
        _ = Qᴴ *ᵥ z' := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hTA_yext : TA *ᵥ yext = lam i • yext := by
      ext r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp [hTA_eq, yext]
      · simp only [hTA_eq, yext, Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add,
          Pi.smul_apply, smul_eq_mul]
        exact congr_fun hT'y r'
    have hAC_z' : AC *ᵥ z' = lam i • z' := by
      calc AC *ᵥ (Q *ᵥ yext)
          = (Q * Qᴴ) *ᵥ (AC *ᵥ (Q *ᵥ yext)) := by rw [hQ2, Matrix.one_mulVec]
        _ = Q *ᵥ (TA *ᵥ yext) := by
              simp only [TA, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = Q *ᵥ (lam i • yext) := by rw [hTA_yext]
        _ = lam i • z' := Matrix.mulVec_smul _ _ _
    let z : V → ℂ := fun v => z' (e.symm v)
    have hz_ne : z ≠ 0 := fun h0 => hz'_ne (funext fun r => by simpa [z] using congr_fun h0 (e r))
    have hz_eig : (A.map Complex.ofReal) *ᵥ z = lam i • z := by
      ext v
      have h1 := congr_fun hAC_z' (e.symm v)
      simp only [Matrix.mulVec, dotProduct, AC, A', Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [← h1]
      simpa [z, Equiv.apply_symm_apply] using
        (Equiv.sum_comp e (fun u : V => ((A v u : ℝ) : ℂ) * z u)).symm
    have hnnA : ∀ u v : V, 0 ≤ A u v := fun u v => by rcases h01 u v with h | h <;> linarith
    exact (complex_eig_norm_le_sigma1 A hz_ne hz_eig).trans
      (adjMatrix_singularVal1_le_deg A hd hnnA hrow hcol)
  exact ⟨lam, htrace, hfrob, hsigma2, hdisk⟩

end ComplexSchur

end DATG.Core.SpectralGap
