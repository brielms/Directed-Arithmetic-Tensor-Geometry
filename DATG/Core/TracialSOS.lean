/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# DATG.Core.TracialSOS — Block-Compression Tracial SOS, Grassmann-Angle Loewner Bounds & Directed Freiman Shell Cloning

Self-contained Lean 4.35 engine for:
1. **Block-Matrix Compression Functional `Esym` & Exact Symmetric Cancellation** (`Neon #1 Prop 1.1`):
   exact cancellation of `ρ, C₁, C_q`, subspace dimension law (`subspace_dim_Esym_nonpos`),
   and 4-line operator-convex trace-dominance closure (`Esym_nonpos_of_operator_convex_trace_dom`).
2. **Exact Rank-2 Grassmann-Angle Loewner Inequality & `dim W ≤ 2` Closure** (`Neon #1 Thm 1.2`):
   `2 I_W - (e₁ e₁* + e₂ e₂* + u u*) ⪰ 0` (`rank2_grassmann_loewner`) and unconditional
   `Esym^(f)(B|_W) ≤ 0` for all `dim W ≤ 2` and convex `f ≥ 0` (`rank2_Esym_nonpos`),
   ruling out Carbon #5's Grassmann obstruction `Z*`.
3. **Unconditional Cubic PSD (`x³`) & Indefinite-Hermitian Quartic (`x⁴`) Tracial SOS**
   (`Neon #1 Thm 1.4` & `Neon #10 Thm 2.1`):
   exact rational tracial SOS for `Esym_cubic_psd_nonpos`, exact 5-block rational Frobenius-SOS
   identity for arbitrary indefinite Hermitian `B` (`Esym_quartic_hermitian_nonpos`), and exact
   block-diagonal equality rigidity (`Esym_quartic_eq_zero_iff`).
4. **Exact Block-Diagonal `FENCHEL-EXACT` Convex Splitting** (`Neon #10 Thm 2.2`):
   explicit PSD splitting `(W_j, W)` with exact nonnegative Frobenius variance defect identity
   (`fenchel_exact_block_diagonal`) and unbounded-spread `(x)_+²` closure on block-diagonal `B[U]`.
5. **Group-Free Directed Freiman Absorbing-Tube & Target-Shell Cloning**
   (`Neon #2 Thm 1.1` & `Neon #10 Thm 1.1`):
   exact final-shell degree-loss cancellation `≥ d - |E(x_a)| - |E(x_b)|`
   (`absorbing_tube_degree_loss`) and partial twin-cloning lift (`target_shell_cloning_lift`)
   doubling the linear-in-`d` Freiman regime toward the sharp `d / 2` barrier.
-/

namespace DATG.Core.TracialSOS

open Matrix Finset
open scoped BigOperators ComplexOrder

/-! ## Section 1: Frobenius Squared Norm, Matrix Positivity, & Spectral Jensen -/

section FrobeniusAndMatrix

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Squared Frobenius norm `‖X‖_F² = Re tr(Xᴴ X)` for complex matrices. -/
noncomputable def frobSq (X : Matrix m n ℂ) : ℝ :=
  ((Xᴴ * X).trace).re

lemma frobSq_eq_sum (X : Matrix m n ℂ) :
    frobSq X = ∑ i : m, ∑ j : n, Complex.normSq (X i j) := by
  unfold frobSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma frobSq_nonneg (X : Matrix m n ℂ) : 0 ≤ frobSq X := by
  rw [frobSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma frobSq_eq_zero_iff (X : Matrix m n ℂ) : frobSq X = 0 ↔ X = 0 := by
  rw [frobSq_eq_sum]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : n, Complex.normSq (X i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).mp h i (Finset.mem_univ i)
    have hij : Complex.normSq (X i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hi j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl
    simp

lemma frobSq_zero : frobSq (0 : Matrix m n ℂ) = 0 := by
  simp [frobSq]

lemma frobSq_neg (X : Matrix m n ℂ) : frobSq (-X) = frobSq X := by
  simp [frobSq]

lemma frobSq_conjTranspose (X : Matrix m n ℂ) : frobSq Xᴴ = frobSq X := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.normSq_conj]

/-- Real Frobenius inner product `Re tr(Xᴴ Y)`. -/
noncomputable def frobInner (X Y : Matrix m n ℂ) : ℝ :=
  ((Xᴴ * Y).trace).re

lemma frobInner_comm (X Y : Matrix m n ℂ) : frobInner X Y = frobInner Y X := by
  unfold frobInner
  have h : (Yᴴ * X).trace = star ((Xᴴ * Y).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

lemma frobInner_self (X : Matrix m n ℂ) : frobInner X X = frobSq X := rfl

lemma frobInner_add_left (X₁ X₂ Y : Matrix m n ℂ) :
    frobInner (X₁ + X₂) Y = frobInner X₁ Y + frobInner X₂ Y := by
  simp [frobInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

lemma frobInner_add_right (X Y₁ Y₂ : Matrix m n ℂ) :
    frobInner X (Y₁ + Y₂) = frobInner X Y₁ + frobInner X Y₂ := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

lemma frobInner_sub_left (X₁ X₂ Y : Matrix m n ℂ) :
    frobInner (X₁ - X₂) Y = frobInner X₁ Y - frobInner X₂ Y := by
  simp [frobInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

lemma frobInner_sub_right (X Y₁ Y₂ : Matrix m n ℂ) :
    frobInner X (Y₁ - Y₂) = frobInner X Y₁ - frobInner X Y₂ := by
  simp [frobInner, Matrix.mul_sub, Matrix.trace_sub]

lemma frobInner_smul_left (c : ℝ) (X Y : Matrix m n ℂ) :
    frobInner ((c : ℂ) • X) Y = c * frobInner X Y := by
  simp [frobInner, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]

lemma frobInner_smul_right (c : ℝ) (X Y : Matrix m n ℂ) :
    frobInner X ((c : ℂ) • Y) = c * frobInner X Y := by
  simp [frobInner, Matrix.mul_smul, Matrix.trace_smul]

lemma frobInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) (Y : Matrix m n ℂ) :
    frobInner (∑ i ∈ s, f i) Y = ∑ i ∈ s, frobInner (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left, ih]

lemma frobInner_sum_right {ι : Type*} (s : Finset ι) (X : Matrix m n ℂ) (f : ι → Matrix m n ℂ) :
    frobInner X (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right, ih]

lemma frobSq_add (X Y : Matrix m n ℂ) :
    frobSq (X + Y) = frobSq X + frobSq Y + 2 * frobInner X Y := by
  rw [← frobInner_self, frobInner_add_left, frobInner_add_right, frobInner_add_right,
    frobInner_self, frobInner_self, frobInner_comm Y X]
  ring

lemma frobSq_sub (X Y : Matrix m n ℂ) :
    frobSq (X - Y) = frobSq X + frobSq Y - 2 * frobInner X Y := by
  rw [← frobInner_self, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
    frobInner_self, frobInner_self, frobInner_comm Y X]
  ring

lemma frobSq_smul_real (c : ℝ) (X : Matrix m n ℂ) :
    frobSq ((c : ℂ) • X) = c ^ 2 * frobSq X := by
  rw [← frobInner_self, frobInner_smul_left, frobInner_smul_right, frobInner_self]
  ring

lemma frobSq_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    frobSq (∑ i ∈ s, f i) = ∑ i ∈ s, ∑ j ∈ s, frobInner (f i) (f j) := by
  rw [← frobInner_self, frobInner_sum_left]
  refine Finset.sum_congr rfl fun i _ => frobInner_sum_right s (f i) f

/-- Exact convex-combination variance identity in Frobenius norm. -/
lemma frobSq_convexComb_variance (α : ℝ) (X Y : Matrix m n ℂ) :
    frobSq ((α : ℂ) • X + ((1 - α : ℝ) : ℂ) • Y) =
      α * frobSq X + (1 - α) * frobSq Y - α * (1 - α) * frobSq (X - Y) := by
  rw [frobSq_add, frobSq_smul_real, frobSq_smul_real, frobInner_smul_left, frobInner_smul_right,
    frobSq_sub]
  ring

/-- Exact pairwise-difference variance identity for a finite family of complex matrices. -/
lemma frobSq_pairwise_diff_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, frobSq (f i - f j) =
      2 * (s.card : ℝ) * ∑ i ∈ s, frobSq (f i) - 2 * frobSq (∑ i ∈ s, f i) := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, frobSq (f i - f j) =
      ∑ i ∈ s, ∑ j ∈ s, (frobSq (f i) + frobSq (f j) - 2 * frobInner (f i) (f j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => frobSq_sub (f i) (f j)
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hA : ∑ i ∈ s, ∑ _j ∈ s, frobSq (f i) = (s.card : ℝ) * ∑ i ∈ s, frobSq (f i) := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hB : ∑ _i ∈ s, ∑ j ∈ s, frobSq (f j) = (s.card : ℝ) * ∑ j ∈ s, frobSq (f j) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hA, hB, ← frobSq_sum]
  ring

/-- Half of the double sum over all pairs equals the sum over strictly ordered pairs `i < j`. -/
lemma sum_lt_eq_half_sum_sq {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → Matrix m n ℂ) :
    2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun k => i < k), frobSq (f i - f j) =
      ∑ i ∈ s, ∑ j ∈ s, frobSq (f i - f j) := by
  have hsplit : ∀ i ∈ s,
      ∑ j ∈ s, frobSq (f i - f j) =
        ∑ j ∈ s.filter (fun k => i < k), frobSq (f i - f j) +
        ∑ j ∈ s.filter (fun k => k < i), frobSq (f i - f j) := by
    intro i hi
    have hdisj : Disjoint (s.filter (fun k => i < k)) (s.filter (fun k => k < i)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact lt_asymm h1 h2
    have hzero : frobSq (f i - f i) = 0 := by simp [frobSq_zero]
    rw [← Finset.sum_union hdisj]
    have hsub : s = insert i (s.filter (fun k => i < k) ∪ s.filter (fun k => k < i)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy i x with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hx, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hx, hgt⟩)
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
    have hnotmem : i ∉ (s.filter (fun k => i < k) ∪ s.filter (fun k => k < i)) := by
      simp
    conv_lhs => rw [hsub, Finset.sum_insert hnotmem, hzero, zero_add]
  have hsum : ∑ i ∈ s, ∑ j ∈ s, frobSq (f i - f j) =
      (∑ i ∈ s, ∑ j ∈ s.filter (fun k => i < k), frobSq (f i - f j)) +
      (∑ i ∈ s, ∑ j ∈ s.filter (fun k => k < i), frobSq (f i - f j)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit
  have hswap : ∑ i ∈ s, ∑ j ∈ s.filter (fun k => k < i), frobSq (f i - f j) =
      ∑ j ∈ s, ∑ i ∈ s.filter (fun k => j < k), frobSq (f j - f i) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [← frobSq_neg, neg_sub]
    · rfl
  rw [hsum, hswap]
  ring

/-- Nonnegative real scalar multiple of a positive semidefinite complex matrix is PSD. -/
lemma posSemidef_smul_real {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ((c : ℂ) • A).PosSemidef := by
  have hHerm : ((c : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hA.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hc0 : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  exact mul_nonneg hc0 (hA.dotProduct_mulVec_nonneg x)

/-- Every complex PSD matrix `A` admits a Hermitian square root `R` with `R * R = A`. -/
lemma exists_hermitian_sq_eq [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix n n ℂ, R.IsHermitian ∧ R * R = A := by
  let U : Matrix n n ℂ := hA.1.eigenvectorUnitary
  let d : n → ℂ := fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)
  refine ⟨U * Matrix.diagonal d * Uᴴ, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    have hd : star d = d := by
      funext i
      simp [d]
    rw [hd, Matrix.mul_assoc]
  · have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    calc
      (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
          = U * Matrix.diagonal d * (Uᴴ * U) * (Matrix.diagonal d * Uᴴ) := by
              simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᴴ := by
              rw [hUU, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * Uᴴ := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              congr 1
              funext i
              simp only [d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
      _ = A := by
              have hspec := hA.1.spectral_theorem
              rw [Unitary.conjStarAlgAut_apply] at hspec
              exact hspec.symm

/-- For PSD `P` and Hermitian `H`, `Re tr(P H²) ≥ 0`. -/
lemma trace_re_posSemidef_mul_sq_nonneg [DecidableEq n] {P H : Matrix n n ℂ}
    (hP : P.PosSemidef) (hH : H.IsHermitian) :
    0 ≤ ((P * H * H).trace).re := by
  obtain ⟨R, hR, hRsq⟩ := exists_hermitian_sq_eq hP
  have htr : (P * H * H).trace = ((R * H)ᴴ * (R * H)).trace := by
    rw [← hRsq, Matrix.conjTranspose_mul, hH.eq, hR.eq]
    calc
      (R * R * H * H).trace = (H * (R * R * H)).trace := by
        rw [Matrix.trace_mul_comm]
      _ = (H * R * (R * H)).trace := by
        simp [Matrix.mul_assoc]
  rw [htr]
  exact frobSq_nonneg (R * H)

/-- Exact `2 × 2` Hermitian PSD criterion via nonnegative diagonal entries and determinant. -/
lemma posSemidef_fin2_of_det_nonneg {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : M.IsHermitian)
    (h00 : 0 ≤ (M 0 0).re) (h11 : 0 ≤ (M 1 1).re)
    (hdet : Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
  have hM00 : M 0 0 = ((M 0 0).re : ℂ) := (hH.coe_re_apply_self 0).symm
  have hM11 : M 1 1 = ((M 1 1).re : ℂ) := (hH.coe_re_apply_self 1).symm
  have hM10 : M 1 0 = star (M 0 1) := by
    have := congr_fun (congr_fun hH.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have him : (star x ⬝ᵥ M *ᵥ x).im = 0 := hH.im_star_dotProduct_mulVec_self x
  have hre : 0 ≤ (star x ⬝ᵥ M *ᵥ x).re := by
    have hexpand : (star x ⬝ᵥ M *ᵥ x).re =
        (M 0 0).re * Complex.normSq (x 0) + (M 1 1).re * Complex.normSq (x 1) +
        2 * ((star (x 0) * M 0 1 * x 1).re) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
      rw [hM00, hM11, hM10]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply]
      ring
    rw [hexpand]
    by_cases h0 : (M 0 0).re = 0
    · have h01_zero : M 0 1 = 0 := by
        have hle : Complex.normSq (M 0 1) ≤ 0 := by simpa [h0] using hdet
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      rw [h0, h01_zero]
      simp only [zero_mul, mul_zero, zero_add, add_zero, Complex.zero_re]
      exact mul_nonneg h11 (Complex.normSq_nonneg (x 1))
    · have h0pos : 0 < (M 0 0).re := lt_of_le_of_ne h00 (Ne.symm h0)
      have hsq : 0 ≤ Complex.normSq (((M 0 0).re : ℂ) * x 0 + M 0 1 * x 1) :=
        Complex.normSq_nonneg _
      have hkey : (M 0 0).re * ((M 0 0).re * Complex.normSq (x 0) +
          (M 1 1).re * Complex.normSq (x 1) + 2 * (star (x 0) * M 0 1 * x 1).re) =
          Complex.normSq (((M 0 0).re : ℂ) * x 0 + M 0 1 * x 1) +
          ((M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1)) * Complex.normSq (x 1) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      have hprod : 0 ≤ (M 0 0).re * ((M 0 0).re * Complex.normSq (x 0) +
          (M 1 1).re * Complex.normSq (x 1) + 2 * (star (x 0) * M 0 1 * x 1).re) := by
        rw [hkey]
        exact add_nonneg hsq (mul_nonneg (sub_nonneg.mpr hdet) (Complex.normSq_nonneg _))
      exact nonneg_of_mul_nonneg_right hprod h0pos
  exact (Complex.le_def).mpr ⟨hre, him.symm⟩

/-- Spectral functional calculus `f(H) = U diag(f(λ_k)) Uᴴ` for Hermitian `H`. -/
noncomputable def hermFunc [DecidableEq n] (f : ℝ → ℝ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun k => ((f (hH.eigenvalues k) : ℝ) : ℂ)) *
    (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ

lemma hermFunc_isHermitian [DecidableEq n] (f : ℝ → ℝ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : (hermFunc f hH).IsHermitian := by
  unfold hermFunc
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
  have hd : star (fun k => ((f (hH.eigenvalues k) : ℝ) : ℂ)) =
      fun k => ((f (hH.eigenvalues k) : ℝ) : ℂ) := by
    funext k
    simp
  rw [hd, Matrix.mul_assoc]

lemma hermFunc_posSemidef [DecidableEq n] {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : (hermFunc f hH).PosSemidef := by
  unfold hermFunc
  have hdiag : (Matrix.diagonal (fun k => ((f (hH.eigenvalues k) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    exact_mod_cast hf (hH.eigenvalues k)
  simpa [Matrix.mul_assoc] using
    hdiag.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix n n ℂ)

lemma trace_re_hermFunc [DecidableEq n] (f : ℝ → ℝ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) :
    ((hermFunc f hH).trace).re = ∑ k : n, f (hH.eigenvalues k) := by
  unfold hermFunc
  have hUU : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp

lemma quadForm_re_hermFunc [DecidableEq n] (f : ℝ → ℝ) {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (hermFunc f hH *ᵥ x)).re =
      ∑ k : n, Complex.normSq (((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ x) k) *
        f (hH.eigenvalues k) := by
  unfold hermFunc
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  let y : n → ℂ := Uᴴ *ᵥ x
  let D : Matrix n n ℂ := Matrix.diagonal (fun k => ((f (hH.eigenvalues k) : ℝ) : ℂ))
  have hstar : star y = star x ᵥ* U := by
    ext k
    simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : star x ⬝ᵥ ((U * D * Uᴴ) *ᵥ x) = star y ⬝ᵥ (D *ᵥ y) := by
    calc
      star x ⬝ᵥ ((U * D * Uᴴ) *ᵥ x)
          = star x ⬝ᵥ (U *ᵥ (D *ᵥ (Uᴴ *ᵥ x))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star x ᵥ* U) ⬝ᵥ (D *ᵥ y) := by
              rw [Matrix.dotProduct_mulVec]
      _ = star y ⬝ᵥ (D *ᵥ y) := by rw [hstar]
  change (star x ⬝ᵥ ((U * D * Uᴴ) *ᵥ x)).re = _
  rw [h1]
  simp only [D, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma quadForm_re_hermitian [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (x : n → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).re =
      ∑ k : n, Complex.normSq (((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ x) k) *
        hH.eigenvalues k := by
  have hHid : hermFunc id hH = H := by
    unfold hermFunc
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    simpa [Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hspec.symm
  simpa [hHid] using quadForm_re_hermFunc id hH x

lemma sum_normSq_eigenvectorUnitary [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (x : n → ℂ) :
    ∑ k : n, Complex.normSq (((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ x) k) =
      ∑ i : n, Complex.normSq (x i) := by
  have h1 := quadForm_re_hermFunc (fun _ => (1 : ℝ)) hH x
  have hU : hermFunc (fun _ => (1 : ℝ)) hH = 1 := by
    unfold hermFunc
    have : Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) = (1 : Matrix n n ℂ) := by
      simp [Matrix.diagonal_one]
    rw [this, Matrix.mul_one]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  rw [hU, Matrix.one_mulVec] at h1
  simp only [mul_one] at h1
  rw [← h1]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- Spectral Jensen inequality for unit vectors and convex `f : ℝ → ℝ`. -/
lemma jensen_unitVec_hermFunc [DecidableEq n] {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {x : n → ℂ}
    (hx : ∑ i : n, Complex.normSq (x i) = 1) :
    f ((star x ⬝ᵥ (H *ᵥ x)).re) ≤ (star x ⬝ᵥ (hermFunc f hH *ᵥ x)).re := by
  rw [quadForm_re_hermitian hH x, quadForm_re_hermFunc f hH x]
  let w : n → ℝ := fun k => Complex.normSq (((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *ᵥ x) k)
  have hw0 : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ => Complex.normSq_nonneg _
  have hw1 : ∑ k ∈ Finset.univ, w k = 1 := by
    rw [sum_normSq_eigenvectorUnitary hH x, hx]
  have hmem : ∀ k ∈ Finset.univ, hH.eigenvalues k ∈ (Set.univ : Set ℝ) := fun _ _ => trivial
  simpa [w, smul_eq_mul] using hf.map_sum_le hw0 hw1 hmem

/-- Principal submatrix compression `B[S]` on a finite subset `S : Finset n`. -/
def submat (B : Matrix n n ℂ) (S : Finset n) : Matrix S S ℂ :=
  B.submatrix Subtype.val Subtype.val

omit [Fintype n] in
lemma submat_isHermitian {B : Matrix n n ℂ} (hB : B.IsHermitian) (S : Finset n) :
    (submat B S).IsHermitian := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have := congr_fun (congr_fun hB.eq i) j
  simpa [submat, Matrix.conjTranspose_apply] using this

omit [Fintype n] in
lemma submat_posSemidef {B : Matrix n n ℂ} (hB : B.PosSemidef) (S : Finset n) :
    (submat B S).PosSemidef :=
  hB.submatrix Subtype.val

/-- Coordinate orthogonal projection matrix `P_S` onto `S : Finset n`. -/
def projMat [DecidableEq n] (S : Finset n) : Matrix n n ℂ :=
  Matrix.diagonal (fun x => if x ∈ S then (1 : ℂ) else 0)

omit [Fintype n] in
lemma projMat_isHermitian [DecidableEq n] (S : Finset n) : (projMat S).IsHermitian := by
  ext i j
  simp only [projMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 <;> simp_all

lemma projMat_mul_self [DecidableEq n] (S : Finset n) : projMat S * projMat S = projMat S := by
  rw [projMat, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

omit [Fintype n] in
lemma projMat_posSemidef [DecidableEq n] (S : Finset n) : (projMat S).PosSemidef := by
  rw [projMat, Matrix.posSemidef_diagonal_iff]
  intro x
  split_ifs <;> simp

/-- Power trace functional `Φ_pow k B S = tr(B[S]^k)`. -/
noncomputable def Phi_pow [DecidableEq n] (k : ℕ) (B : Matrix n n ℂ) (S : Finset n) : ℂ :=
  ((submat B S) ^ k).trace

/-- Real part of the power trace functional `Re tr(B[S]^k)`. -/
noncomputable def Phi_pow_re [DecidableEq n] (k : ℕ) (B : Matrix n n ℂ) (S : Finset n) : ℝ :=
  (Phi_pow k B S).re

/-- Spectral convex trace functional `Φ_f(B; S) = tr(f(B[S]))` for Hermitian `B`. -/
noncomputable def Phi_func [DecidableEq n] (f : ℝ → ℝ) {B : Matrix n n ℂ}
    (hB : B.IsHermitian) (S : Finset n) : ℝ :=
  ∑ k : S, f ((submat_isHermitian hB S).eigenvalues k)

omit [Fintype n] in
/-- Scalar-Jensen pinching inequality (`Neon #1 (0.1)`):
    for any convex `f : ℝ → ℝ`, Hermitian `B`, and `X ⊆ K`,
    `Φ_f(B; X) ≤ Re tr(P_X f(B[K]))`. -/
theorem trace_hermFunc_submat_le_proj [DecidableEq n] {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {B : Matrix n n ℂ} (hB : B.IsHermitian) {X K : Finset n} (hXK : X ⊆ K) :
    Phi_func f hB X ≤
      ∑ x : X, (hermFunc f (submat_isHermitian hB K) ⟨x.1, hXK x.2⟩ ⟨x.1, hXK x.2⟩).re := by
  let hBX := submat_isHermitian hB X
  let hBK := submat_isHermitian hB K
  let U : Matrix X X ℂ := hBX.eigenvectorUnitary
  -- Extend each eigenvector column `m` of `B[X]` by zero to `K`.
  let v : X → (K → ℂ) := fun m z => if hz : z.1 ∈ X then U ⟨z.1, hz⟩ m else 0
  have hv_norm : ∀ m : X, ∑ z : K, Complex.normSq (v m z) = 1 := by
    intro m
    have hsum' : ∑ z : K, Complex.normSq (v m z) = ∑ y : X, Complex.normSq (U y m) := by
      have h1 : ∑ z : K, Complex.normSq (v m z) =
          ∑ z ∈ Finset.univ.filter (fun z : K => z.1 ∈ X), Complex.normSq (v m z) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hz
        · rfl
        · simp [v, hz]
      rw [h1]
      refine Finset.sum_nbij' (fun z => if hz : z.1 ∈ X then ⟨z.1, hz⟩ else m)
        (fun y => ⟨y.1, hXK y.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y _; simp [y.2]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        ext; simp [hz]
      · intro y _; simp [y.2]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [v, hz]
    rw [hsum']
    have hUU : (Uᴴ * U) m m = 1 := by
      have h : Uᴴ * U = 1 := Unitary.coe_star_mul_self hBX.eigenvectorUnitary
      rw [h]
      simp
    have hre := congr_arg Complex.re hUU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hv_quad : ∀ m : X,
      (star (v m) ⬝ᵥ (submat B K *ᵥ v m)).re = hBX.eigenvalues m := by
    intro m
    have hdot : star (v m) ⬝ᵥ (submat B K *ᵥ v m) =
        star (fun y : X => U y m) ⬝ᵥ (submat B X *ᵥ (fun y : X => U y m)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      have houter : ∀ f : K → ℂ, (∀ z : K, z.1 ∉ X → f z = 0) →
          ∑ z : K, f z = ∑ y : X, f ⟨y.1, hXK y.2⟩ := by
        intro f hf0
        have h1 : ∑ z : K, f z = ∑ z ∈ Finset.univ.filter (fun z : K => z.1 ∈ X), f z := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun z _ => by split_ifs with hz; rfl; exact hf0 z hz
        rw [h1]
        refine Finset.sum_nbij' (fun z => if hz : z.1 ∈ X then ⟨z.1, hz⟩ else m)
          (fun y => ⟨y.1, hXK y.2⟩) (fun _ _ => Finset.mem_univ _)
          (fun y _ => by simp [y.2])
          (fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            ext; simp [hz])
          (fun y _ => by simp [y.2])
          (fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
            congr 1; ext; simp [hz])
      rw [houter _ (fun z hz => by simp [v, hz])]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      simp only [v, y₁.2, dite_true]
      congr 1
      rw [houter _ (fun z hz => by simp [hz])]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      simp [y₂.2, submat]
    rw [hdot]
    have hmul : submat B X *ᵥ (fun y : X => U y m) =
        ((hBX.eigenvalues m : ℝ) : ℂ) • (fun y : X => U y m) := by
      have hspec := hBX.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
      have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hBX.eigenvectorUnitary
      have hcol : submat B X * U = U * Matrix.diagonal (RCLike.ofReal ∘ hBX.eigenvalues) := by
        calc
          submat B X * U = U * Matrix.diagonal (RCLike.ofReal ∘ hBX.eigenvalues) * (Uᴴ * U) := by
            conv_lhs => rw [hspec]
            simp only [U, Matrix.mul_assoc]
          _ = U * Matrix.diagonal (RCLike.ofReal ∘ hBX.eigenvalues) := by rw [hUU, Matrix.mul_one]
      ext y
      have h1 := congr_fun (congr_fun hcol y) m
      rw [Matrix.mul_diagonal] at h1
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, RCLike.ofReal_eq_complex_ofReal,
        mul_comm] using h1
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hnorm1 : star (fun y : X => U y m) ⬝ᵥ (fun y : X => U y m) = 1 := by
      have h := congr_fun (congr_fun (Unitary.coe_star_mul_self hBX.eigenvectorUnitary) m) m
      simpa [U, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply] using h
    rw [hnorm1, mul_one, Complex.ofReal_re]
  have hstep : ∀ m : X,
      f (hBX.eigenvalues m) ≤ (star (v m) ⬝ᵥ (hermFunc f hBK *ᵥ v m)).re := by
    intro m
    rw [← hv_quad m]
    exact jensen_unitVec_hermFunc hf hBK (hv_norm m)
  calc
    Phi_func f hB X = ∑ m : X, f (hBX.eigenvalues m) := rfl
    _ ≤ ∑ m : X, (star (v m) ⬝ᵥ (hermFunc f hBK *ᵥ v m)).re :=
        Finset.sum_le_sum fun m _ => hstep m
    _ = ∑ x : X, (hermFunc f hBK ⟨x.1, hXK x.2⟩ ⟨x.1, hXK x.2⟩).re := by
        let F : Matrix X X ℂ := (hermFunc f hBK).submatrix
          (fun y : X => ⟨y.1, hXK y.2⟩) (fun y : X => ⟨y.1, hXK y.2⟩)
        have hsum_eq : ∑ m : X, star (v m) ⬝ᵥ (hermFunc f hBK *ᵥ v m) =
            (Uᴴ * F * U).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          have houter : ∀ g : K → ℂ, (∀ z : K, z.1 ∉ X → g z = 0) →
              ∑ z : K, g z = ∑ y : X, g ⟨y.1, hXK y.2⟩ := by
            intro g hg0
            have h1 : ∑ z : K, g z = ∑ z ∈ Finset.univ.filter (fun z : K => z.1 ∈ X), g z := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun z _ => by split_ifs with hz; rfl; exact hg0 z hz
            rw [h1]
            refine Finset.sum_nbij' (fun z => if hz : z.1 ∈ X then ⟨z.1, hz⟩ else m)
              (fun y => ⟨y.1, hXK y.2⟩) (fun _ _ => Finset.mem_univ _)
              (fun y _ => by simp [y.2])
              (fun z hz => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
                ext; simp [hz])
              (fun y _ => by simp [y.2])
              (fun z hz => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
                congr 1; ext; simp [hz])
          rw [houter _ (fun z hz => by simp [v, hz])]
          calc
            ∑ y₁ : X, star (v m ⟨y₁.1, hXK y₁.2⟩) *
                ∑ z : K, hermFunc f hBK ⟨y₁.1, hXK y₁.2⟩ z * v m z
                = ∑ y₁ : X, star (U y₁ m) * ∑ y₂ : X, F y₁ y₂ * U y₂ m := by
                    refine Finset.sum_congr rfl fun y₁ _ => ?_
                    simp only [v, y₁.2, dite_true]
                    congr 1
                    rw [houter _ (fun z hz => by simp [hz])]
                    refine Finset.sum_congr rfl fun y₂ _ => ?_
                    simp [y₂.2, F]
            _ = ∑ y₂ : X, (∑ y₁ : X, star (U y₁ m) * F y₁ y₂) * U y₂ m := by
                    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                    exact Finset.sum_comm
        rw [← Complex.re_sum, hsum_eq, Matrix.trace_mul_cycle]
        have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hBX.eigenvectorUnitary
        rw [hUU, Matrix.one_mul, Matrix.trace, Complex.re_sum]
        rfl

/-- Helper: trace of `P_S A P_S` raised to power `k ≥ 1` equals `Phi_pow k A S`. -/
lemma Phi_pow_eq_trace_proj_pow [DecidableEq n] {k : ℕ} (hk : 1 ≤ k)
    (A : Matrix n n ℂ) (S : Finset n) :
    Phi_pow k A S = ((projMat S * A * projMat S) ^ k).trace := by
  have hpow : ∀ m : ℕ, 1 ≤ m → ∀ x y : n,
      ((projMat S * A * projMat S) ^ m) x y =
        if hx : x ∈ S then if hy : y ∈ S then ((submat A S) ^ m) ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro x y
      cases m with
      | zero =>
        rw [pow_one, pow_one]
        simp only [Matrix.mul_apply, projMat, Matrix.diagonal_apply, submat, Matrix.submatrix_apply]
        by_cases hx : x ∈ S
        · by_cases hy : y ∈ S
          · simp [hx, hy]
          · simp [hx, hy]
        · simp [hx]
      | succ m' =>
        rw [pow_succ (projMat S * A * projMat S) (m' + 1),
          pow_succ (submat A S) (m' + 1), Matrix.mul_apply]
        by_cases hx : x ∈ S
        · by_cases hy : y ∈ S
          · simp only [hx, hy, dite_true]
            have h1 : ∀ z : n,
                ((projMat S * A * projMat S) ^ (m' + 1)) x z * (projMat S * A * projMat S) z y =
                  if hz : z ∈ S then
                    ((submat A S) ^ (m' + 1)) ⟨x, hx⟩ ⟨z, hz⟩ * submat A S ⟨z, hz⟩ ⟨y, hy⟩
                  else 0 := by
              intro z
              rw [ih (Nat.succ_pos _) x z]
              simp only [hx, dite_true, Matrix.mul_apply, projMat, Matrix.diagonal_apply, submat,
                Matrix.submatrix_apply]
              by_cases hz : z ∈ S
              · simp [hz, hy]
              · simp [hz]
            simp_rw [h1]
            rw [Matrix.mul_apply]
            have hfilt : ∑ z : n,
                (if hz : z ∈ S then ((submat A S) ^ (m' + 1)) ⟨x, hx⟩ ⟨z, hz⟩ *
                    submat A S ⟨z, hz⟩ ⟨y, hy⟩ else 0) =
                ∑ z : S, ((submat A S) ^ (m' + 1)) ⟨x, hx⟩ z * submat A S z ⟨y, hy⟩ := by
              have hsub : ∑ z : n, (if hz : z ∈ S then
                  ((submat A S) ^ (m' + 1)) ⟨x, hx⟩ ⟨z, hz⟩ * submat A S ⟨z, hz⟩ ⟨y, hy⟩ else 0) =
                  ∑ z ∈ Finset.univ.filter (· ∈ S),
                    (if hz : z ∈ S then ((submat A S) ^ (m' + 1)) ⟨x, hx⟩ ⟨z, hz⟩ *
                      submat A S ⟨z, hz⟩ ⟨y, hy⟩ else 0) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun z _ => ?_
                split_ifs <;> rfl
              rw [hsub]
              refine Finset.sum_nbij' (fun z => if hz : z ∈ S then ⟨z, hz⟩ else ⟨x, hx⟩)
                Subtype.val (fun _ _ => Finset.mem_univ _)
                (fun z _ => by simp [z.2])
                (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz; simp [hz])
                (fun z _ => by simp [z.2])
                (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz; simp [hz])
            exact hfilt
          · simp only [hx, hy, dite_true, dite_false]
            refine Finset.sum_eq_zero fun z _ => ?_
            simp [Matrix.mul_apply, projMat, Matrix.diagonal_apply, hy]
        · simp only [hx, dite_false]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [ih (Nat.succ_pos _) x z]
          simp [hx]
  unfold Phi_pow
  simp only [Matrix.trace, Matrix.diag]
  have hdiag : ∀ x : n, ((projMat S * A * projMat S) ^ k) x x =
      if hx : x ∈ S then ((submat A S) ^ k) ⟨x, hx⟩ ⟨x, hx⟩ else 0 := by
    intro x
    rw [hpow k hk x x]
    split_ifs <;> rfl
  simp_rw [hdiag]
  symm
  have hsub : ∑ x : n, (if hx : x ∈ S then ((submat A S) ^ k) ⟨x, hx⟩ ⟨x, hx⟩ else 0) =
      ∑ x ∈ Finset.univ.filter (· ∈ S),
        (if hx : x ∈ S then ((submat A S) ^ k) ⟨x, hx⟩ ⟨x, hx⟩ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [hsub]
  by_cases hS : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hS
    refine Finset.sum_nbij' (fun x => if hx : x ∈ S then ⟨x, hx⟩ else ⟨x0, hx0⟩)
      Subtype.val (fun _ _ => Finset.mem_univ _)
      (fun x _ => by simp [x.2])
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [hx])
      (fun x _ => by simp [x.2])
      (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; simp [hx])
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

end FrobeniusAndMatrix

/-! ## Section 2: Block-Matrix Compression Functional `Esym` & Exact Symmetric Cancellation -/

section CompressionFunctional

/-- Block coordinate index for `ℋ_U ⊕ ℋ_Y`, where `ℋ_U = ⨁_{i ∈ Fin (q+1)} ℂ^a`. -/
abbrev BlockIdx (q a : ℕ) (Y : Type*) := (Fin (q + 1) × Fin a) ⊕ Y

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The `U`-coordinates inside `BlockIdx q a Y`. -/
def setU (q a : ℕ) (Y : Type*) [Fintype Y] : Finset (BlockIdx q a Y) :=
  Finset.univ.filter fun x => x.isLeft = true

/-- The `Y`-coordinates inside `BlockIdx q a Y`. -/
def setY (q a : ℕ) (Y : Type*) [Fintype Y] : Finset (BlockIdx q a Y) :=
  Finset.univ.filter fun x => x.isRight = true

/-- All coordinates `U ∪ Y`. -/
def setUY (q a : ℕ) (Y : Type*) [Fintype Y] : Finset (BlockIdx q a Y) :=
  Finset.univ

/-- Single block `{i}` inside `U`. -/
def setBlock (q a : ℕ) (Y : Type*) [Fintype Y] (i : Fin (q + 1)) : Finset (BlockIdx q a Y) :=
  Finset.univ.filter fun x => (match x with | Sum.inl (k, _) => decide (k = i) | Sum.inr _ => false) = true

/-- Local block `{i} ∪ Y`. -/
def setLocal (q a : ℕ) (Y : Type*) [Fintype Y] (i : Fin (q + 1)) : Finset (BlockIdx q a Y) :=
  Finset.univ.filter fun x => (match x with | Sum.inl (k, _) => decide (k = i) | Sum.inr _ => true) = true

/-- Complement-minus-`j` block `E_j = (U \ {j}) ∪ Y`. -/
def setEj (q a : ℕ) (Y : Type*) [Fintype Y] (j : Fin (q + 1)) : Finset (BlockIdx q a Y) :=
  Finset.univ.filter fun x => (match x with | Sum.inl (k, _) => decide (k ≠ j) | Sum.inr _ => true) = true

/-- Cyclic successor `(i + 1) mod (q + 1)` on `Fin (q + 1)`. -/
def nextIdx {q : ℕ} (i : Fin (q + 1)) : Fin (q + 1) :=
  ⟨(i.val + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩

/-- Cyclic predecessor `(i + q) mod (q + 1)` on `Fin (q + 1)`. -/
def prevIdx {q : ℕ} (i : Fin (q + 1)) : Fin (q + 1) :=
  ⟨(i.val + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩

lemma nextIdx_prevIdx {q : ℕ} (i : Fin (q + 1)) : nextIdx (prevIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi : i.val < q + 1 := i.isLt
  have hmod : ((i.val + q) % (q + 1) + 1) % (q + 1) = (i.val + (q + 1)) % (q + 1) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma prevIdx_nextIdx {q : ℕ} (i : Fin (q + 1)) : prevIdx (nextIdx i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi : i.val < q + 1 := i.isLt
  have hmod : ((i.val + 1) % (q + 1) + q) % (q + 1) = (i.val + (q + 1)) % (q + 1) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
  rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- The cyclic shift equivalence `i ↦ (i + 1) mod (q + 1)` on `Fin (q + 1)`. -/
def nextEquiv (q : ℕ) : Fin (q + 1) ≃ Fin (q + 1) where
  toFun := nextIdx
  invFun := prevIdx
  left_inv := prevIdx_nextIdx
  right_inv := nextIdx_prevIdx

/-- Shifted local block `L̂_i = {(i + 1) mod (q + 1)} ∪ Y`. -/
def setLhat (q a : ℕ) (Y : Type*) [Fintype Y] (i : Fin (q + 1)) : Finset (BlockIdx q a Y) :=
  setLocal q a Y (nextIdx i)

/-- Canonical symmetric compression functional (`Neon #1 (1.1)`):
    `Esym(Φ) = (q/(q+1)) ∑_i Φ({i} ∪ Y) - (1/(q+1)) ∑_j Φ(E_j) - (q - 1)(Φ(U ∪ Y) - Φ(U))`. -/
noncomputable def Esym (q a : ℕ) (Φ : Finset (BlockIdx q a Y) → ℝ) : ℝ :=
  ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), Φ (setLocal q a Y i)
  - (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), Φ (setEj q a Y j)
  - ((q : ℝ) - 1) * (Φ (setUY q a Y) - Φ (setU q a Y))

/-- Power-trace specialization `Esym^(x^k)(B)` (real part). -/
noncomputable def Esym_pow (q a k : ℕ) (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) : ℝ :=
  Esym q a (Phi_pow_re k B)

/-- Spectral convex-function specialization `Esym^(f)(B)` for Hermitian `B`. -/
noncomputable def Esym_func (q a : ℕ) (f : ℝ → ℝ)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) : ℝ :=
  Esym q a (Phi_func f hB)

/-! ### Exact Symmetric Cancellation (`Neon #1 Prop 1.1`) -/

/-- `ρ_q = (-1 / q)^q`. -/
noncomputable def rho (q : ℕ) : ℝ := (-(1 / (q : ℝ))) ^ q

/-- `C₁(q) = 1 - (q + 2) ρ_q`. -/
noncomputable def C1 (q : ℕ) : ℝ := 1 - ((q : ℝ) + 2) * rho q

/-- `C_q = (2q + 1 - q ρ_q) / q`. -/
noncomputable def Cq (q : ℕ) : ℝ := (2 * (q : ℝ) + 1 - (q : ℝ) * rho q) / (q : ℝ)

lemma abs_rho_le_one {q : ℕ} (hq : 1 ≤ q) : |rho q| ≤ 1 := by
  unfold rho
  rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hinv : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq1 (by linarith)
  exact pow_le_one₀ (by positivity) hinv

lemma Cq_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Cq q := by
  unfold Cq
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hrho : rho q ≤ 1 := (abs_le.mp (abs_rho_le_one (by omega))).2
  have hnum : 0 < 2 * (q : ℝ) + 1 - (q : ℝ) * rho q := by nlinarith
  exact div_pos hnum hqpos

omit [DecidableEq Y] in
/-- **Exact Symmetric Cancellation (`Neon #1 Prop 1.1(1)`):**
    Uniformly averaging `Ĥ_i - R_*` over `i ∈ Fin (q + 1)` and adding `(1 / C_q) D`
    cancels `ρ, C₁, C_q` identically, yielding `Esym(Φ) - δ`. -/
theorem symmetric_cancellation_identity {q a : ℕ} (hq : 2 ≤ q)
    (Φ : Finset (BlockIdx q a Y) → ℝ) (M1 : ℝ) :
    let S_val := Φ (setUY q a Y)
    let d_val := Φ (setU q a Y)
    let t_val := S_val - d_val
    let delta := M1 - d_val
    let D_val := ((q : ℝ) + rho q) * (d_val - t_val) - C1 q * delta
    let H_hat := fun i : Fin (q + 1) => (q : ℝ) * Φ (setLhat q a Y i) - Φ (setEj q a Y i)
    let R_star := ((q : ℝ) - 1) * t_val + delta + D_val / Cq q
    (1 / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), (H_hat i - R_star) + (1 / Cq q) * D_val =
      Esym q a Φ - delta := by
  intro S_val d_val t_val delta D_val H_hat R_star
  have hg : ((q : ℝ) + 1) ≠ 0 := by positivity
  have hCq : Cq q ≠ 0 := ne_of_gt (Cq_pos hq)
  have hshift : ∑ i : Fin (q + 1), Φ (setLhat q a Y i) =
      ∑ i : Fin (q + 1), Φ (setLocal q a Y i) :=
    Equiv.sum_comp (nextEquiv q) (fun i => Φ (setLocal q a Y i))
  simp only [H_hat, R_star, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hshift, Esym, t_val, S_val, d_val]
  push_cast
  field_simp [hg, hCq]
  ring

omit [DecidableEq Y] in
/-- Immediate breach exclusion from `symmetric_cancellation_identity`:
    if `Esym(Φ) ≤ 0` and `δ ≥ 0`, no strict breach (`D > 0` and `∀ i, Ĥ_i > R_*`) can exist. -/
theorem no_strict_breach_of_Esym_nonpos {q a : ℕ} (hq : 2 ≤ q)
    (Φ : Finset (BlockIdx q a Y) → ℝ) (M1 : ℝ)
    (hdelta : 0 ≤ M1 - Φ (setU q a Y))
    (hEsym : Esym q a Φ ≤ 0) :
    let S_val := Φ (setUY q a Y)
    let d_val := Φ (setU q a Y)
    let t_val := S_val - d_val
    let delta := M1 - d_val
    let D_val := ((q : ℝ) + rho q) * (d_val - t_val) - C1 q * delta
    let H_hat := fun i : Fin (q + 1) => (q : ℝ) * Φ (setLhat q a Y i) - Φ (setEj q a Y i)
    let R_star := ((q : ℝ) - 1) * t_val + delta + D_val / Cq q
    ¬ (0 < D_val ∧ ∀ i : Fin (q + 1), R_star < H_hat i) := by
  intro S_val d_val t_val delta D_val H_hat R_star ⟨hD, hH⟩
  have hid := symmetric_cancellation_identity hq Φ M1
  have hCq : 0 < Cq q := Cq_pos hq
  have hsum_pos : 0 < ∑ i : Fin (q + 1), (H_hat i - R_star) :=
    Finset.sum_pos (fun i _ => sub_pos.mpr (hH i)) Finset.univ_nonempty
  have hterm1 : 0 < (1 / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), (H_hat i - R_star) :=
    mul_pos (by positivity) hsum_pos
  have hterm2 : 0 < (1 / Cq q) * D_val := mul_pos (div_pos one_pos hCq) hD
  linarith

/-- Exact diagnosis of Carbon #5's 63-subset Grassmann obstruction `Z*` at `q = 3`
    (`Neon #1 Prop 1.1(2)`). -/
theorem Zstar_diagnosis_q3 :
    let aStar : ℝ := 2355 / 3942
    let bStar : ℝ := 2116 / 3942
    let EsymZ : ℝ := (3 / 4) * (4 * aStar) - (1 / 4) * (4 * aStar) - 2 * (1 - bStar)
    let deltaZ : ℝ := aStar - bStar
    EsymZ = 529 / 1971 ∧ EsymZ - deltaZ = 91 / 438 := by
  norm_num

/-! ### Universal Subspace Dimension Law (`Neon #1 Thm 1.2(1)`) -/

/-- Coordinate subspace `ℋ_S ⊆ (ι → ℂ)` of vectors supported on `S : Finset ι`. -/
def coordSubspace {ι : Type*} (S : Finset ι) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ x, x ∉ S → v x = 0}
  add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha x hx => by simp [ha x hx]

/-- Real-valued intersection dimension `d(S) = dim_ℂ(W ∩ ℋ_S)`. -/
noncomputable def subspaceDim (q a : ℕ) (W : Submodule ℂ (BlockIdx q a Y → ℂ))
    (S : Finset (BlockIdx q a Y)) : ℝ :=
  (Module.finrank ℂ ↥(W ⊓ coordSubspace S) : ℝ)

lemma coordSubspace_mono {ι : Type*} {S₁ S₂ : Finset ι} (h : S₁ ⊆ S₂) :
    coordSubspace S₁ ≤ coordSubspace S₂ :=
  fun _ hv x hx => hv x (fun hx1 => hx (h hx1))

omit [DecidableEq Y] in
lemma subspaceDim_U_add_Y_le (q a : ℕ) (W : Submodule ℂ (BlockIdx q a Y → ℂ)) :
    subspaceDim q a W (setU q a Y) + subspaceDim q a W (setY q a Y) ≤
      subspaceDim q a W (setUY q a Y) := by
  unfold subspaceDim
  norm_cast
  have hdisj : Disjoint (W ⊓ coordSubspace (setU q a Y)) (W ⊓ coordSubspace (setY q a Y)) := by
    rw [Submodule.disjoint_def]
    intro v hvU hvY
    ext x
    cases x with
    | inl p =>
      exact hvY.2 (Sum.inl p) (by simp [setY])
    | inr y =>
      exact hvU.2 (Sum.inr y) (by simp [setU])
  have hle : (W ⊓ coordSubspace (setU q a Y)) ⊔ (W ⊓ coordSubspace (setY q a Y)) ≤
      W ⊓ coordSubspace (setUY q a Y) := by
    refine sup_le ?_ ?_
    · exact inf_le_inf_left W (coordSubspace_mono (Finset.subset_univ _))
    · exact inf_le_inf_left W (coordSubspace_mono (Finset.subset_univ _))
  calc
    Module.finrank ℂ ↥(W ⊓ coordSubspace (setU q a Y)) +
        Module.finrank ℂ ↥(W ⊓ coordSubspace (setY q a Y))
        = Module.finrank ℂ ↥((W ⊓ coordSubspace (setU q a Y)) ⊔
            (W ⊓ coordSubspace (setY q a Y))) := by
            rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero]
    _ ≤ Module.finrank ℂ ↥(W ⊓ coordSubspace (setUY q a Y)) :=
        Submodule.finrank_mono hle

/-- Coordinate projection `π_U : (BlockIdx q a Y → ℂ) →ₗ[ℂ] (Fin (q + 1) × Fin a → ℂ)`. -/
def projULin (q a : ℕ) (Y : Type*) :
    (BlockIdx q a Y → ℂ) →ₗ[ℂ] (Fin (q + 1) × Fin a → ℂ) where
  toFun v p := v (Sum.inl p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq Y] in
/-- Helper: `finrank(W ∩ ℋ_S) = finrank(π_U(W ∩ ℋ_S)) + finrank(W ∩ ℋ_Y)` whenever `setY ⊆ S`. -/
lemma finrank_inf_eq_map_projU_add_Y (q a : ℕ) (W : Submodule ℂ (BlockIdx q a Y → ℂ))
    {S : Finset (BlockIdx q a Y)} (hYS : setY q a Y ⊆ S) :
    Module.finrank ℂ ↥(W ⊓ coordSubspace S) =
      Module.finrank ℂ ↥(Submodule.map (projULin q a Y) (W ⊓ coordSubspace S)) +
      Module.finrank ℂ ↥(W ⊓ coordSubspace (setY q a Y)) := by
  let V := W ⊓ coordSubspace S
  let f : ↥V →ₗ[ℂ] (Fin (q + 1) × Fin a → ℂ) := (projULin q a Y).domRestrict V
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = Submodule.map (projULin q a Y) V := by
    ext x
    simp [f, Submodule.mem_map]
  have hker : Module.finrank ℂ ↥(LinearMap.ker f) =
      Module.finrank ℂ ↥(W ⊓ coordSubspace (setY q a Y)) := by
    let e : ↥(LinearMap.ker f) ≃ₗ[ℂ] ↥(W ⊓ coordSubspace (setY q a Y)) :=
      { toFun := fun v => ⟨v.1.1, v.1.2.1, fun x hx => by
          cases x with
          | inl p =>
            have h0 : projULin q a Y v.1.1 = 0 := v.2
            exact congr_fun h0 p
          | inr y =>
            exact False.elim (hx (by simp [setY]))⟩
        invFun := fun v => ⟨⟨v.1, v.2.1, coordSubspace_mono hYS v.2.2⟩, by
          ext p
          exact v.2.2 (Sum.inl p) (by simp [setY])⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [← hrn, hrange, hker]

omit [DecidableEq Y] in
/-- Local block-quotient superadditivity (`Neon #1 Thm 1.2(1)`):
    `∑_{i ≠ j} (d({i} ∪ Y) - d(Y)) ≤ d(E_j) - d(Y)`. -/
lemma subspaceDim_Ej_ge (q a : ℕ) (W : Submodule ℂ (BlockIdx q a Y → ℂ)) (j : Fin (q + 1)) :
    ∑ i ∈ Finset.univ.erase j,
      (subspaceDim q a W (setLocal q a Y i) - subspaceDim q a W (setY q a Y)) ≤
    subspaceDim q a W (setEj q a Y j) - subspaceDim q a W (setY q a Y) := by
  let M : Fin (q + 1) → Submodule ℂ (Fin (q + 1) × Fin a → ℂ) :=
    fun i => Submodule.map (projULin q a Y) (W ⊓ coordSubspace (setLocal q a Y i))
  let ME : Submodule ℂ (Fin (q + 1) × Fin a → ℂ) :=
    Submodule.map (projULin q a Y) (W ⊓ coordSubspace (setEj q a Y j))
  have hY_local : ∀ i, setY q a Y ⊆ setLocal q a Y i := by
    intro i x hx
    cases x with
    | inl _ => simp [setY] at hx
    | inr _ => simp [setLocal]
  have hY_Ej : setY q a Y ⊆ setEj q a Y j := by
    intro x hx
    cases x with
    | inl _ => simp [setY] at hx
    | inr _ => simp [setEj]
  have hM_supp : ∀ i (v : Fin (q + 1) × Fin a → ℂ), v ∈ M i → ∀ k α, k ≠ i → v (k, α) = 0 := by
    intro i v hv k α hki
    rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
    exact hw.2 (Sum.inl (k, α)) (by simp [setLocal, hki])
  have hM_le_ME : ∀ i ∈ Finset.univ.erase j, M i ≤ ME := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    refine Submodule.map_mono (inf_le_inf_left W (coordSubspace_mono ?_))
    intro x hx
    cases x with
    | inl p =>
      simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
      simp [setEj, hx, hij]
    | inr _ => simp [setEj]
  -- By induction on `s`, `∑ i ∈ s, finrank (M i) = finrank (s.sup M)`.
  have hzero_sup : ∀ (b : Fin (q + 1)) (s : Finset (Fin (q + 1))), b ∉ s →
      ∀ w ∈ s.sup M, ∀ α, w (b, α) = 0 := by
    intro b s
    induction s using Finset.induction_on with
    | empty =>
      intro _ w hw α
      simp only [Finset.sup_empty, Submodule.mem_bot] at hw
      subst hw; rfl
    | insert c s' hc ihs' =>
      intro hb w hw α
      have hbc : b ≠ c := fun h => hb (h ▸ Finset.mem_insert_self c s')
      have hb' : b ∉ s' := fun h => hb (Finset.mem_insert_of_mem h)
      rw [Finset.sup_insert, Submodule.mem_sup] at hw
      rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      simp [hM_supp c w₁ hw₁ b α hbc, ihs' hb' w₂ hw₂ α]
  have hsum_sup : ∀ s : Finset (Fin (q + 1)),
      ∑ i ∈ s, Module.finrank ℂ ↥(M i) = Module.finrank ℂ ↥(s.sup M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sup_insert, ih]
      have hdisj : Disjoint (M b) (s.sup M) := by
        rw [Submodule.disjoint_def]
        intro v hvb hvs
        ext ⟨k, α⟩
        by_cases hkb : k = b
        · subst hkb; exact hzero_sup k s hb v hvs α
        · exact hM_supp b v hvb k α hkb
      rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero]
  have hnat : ∑ i ∈ Finset.univ.erase j, Module.finrank ℂ ↥(M i) ≤ Module.finrank ℂ ↥ME := by
    rw [hsum_sup]
    exact Submodule.finrank_mono (Finset.sup_le hM_le_ME)
  have hdiff_local : ∀ i,
      subspaceDim q a W (setLocal q a Y i) - subspaceDim q a W (setY q a Y) =
        (Module.finrank ℂ ↥(M i) : ℝ) := by
    intro i
    unfold subspaceDim
    rw [finrank_inf_eq_map_projU_add_Y q a W (hY_local i)]
    push_cast
    ring
  have hdiff_Ej :
      subspaceDim q a W (setEj q a Y j) - subspaceDim q a W (setY q a Y) =
        (Module.finrank ℂ ↥ME : ℝ) := by
    unfold subspaceDim
    rw [finrank_inf_eq_map_projU_add_Y q a W hY_Ej]
    push_cast
    ring
  rw [hdiff_Ej]
  calc
    ∑ i ∈ Finset.univ.erase j,
        (subspaceDim q a W (setLocal q a Y i) - subspaceDim q a W (setY q a Y))
        = ∑ i ∈ Finset.univ.erase j, (Module.finrank ℂ ↥(M i) : ℝ) :=
          Finset.sum_congr rfl fun i _ => hdiff_local i
    _ ≤ (Module.finrank ℂ ↥ME : ℝ) := by exact_mod_cast hnat

omit [DecidableEq Y] in
/-- **Universal Subspace Dimension Law (`Neon #1 Thm 1.2(1)`):**
    For all `q ≥ 1` (in particular all `q ≥ 2`), every block size `a`, and every complex subspace
    `W ⊆ ℋ_U ⊕ ℋ_Y`, `Esym(d) ≤ 0`. -/
theorem subspace_dim_Esym_nonpos {q a : ℕ} (hq : 1 ≤ q)
    (W : Submodule ℂ (BlockIdx q a Y → ℂ)) :
    Esym q a (subspaceDim q a W) ≤ 0 := by
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hsum_j : ∑ j : Fin (q + 1),
      ∑ i ∈ Finset.univ.erase j,
        (subspaceDim q a W (setLocal q a Y i) - subspaceDim q a W (setY q a Y)) ≤
      ∑ j : Fin (q + 1),
        (subspaceDim q a W (setEj q a Y j) - subspaceDim q a W (setY q a Y)) :=
    Finset.sum_le_sum fun j _ => subspaceDim_Ej_ge q a W j
  -- Evaluate the LHS double sum: each `i` appears `q` times!
  have hdouble : ∀ f : Fin (q + 1) → ℝ,
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = (q : ℝ) * ∑ i : Fin (q + 1), f i := by
    intro f
    have h1 : ∀ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = (∑ i : Fin (q + 1), f i) - f j := by
      intro j
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hdouble] at hsum_j
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_j
  push_cast at hsum_j
  have hUY := subspaceDim_U_add_Y_le q a W
  unfold Esym
  have hdiv : ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), subspaceDim q a W (setLocal q a Y i) -
      (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), subspaceDim q a W (setEj q a Y j) ≤
      ((q : ℝ) - 1) * subspaceDim q a W (setY q a Y) := by
    rw [show ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i, subspaceDim q a W (setLocal q a Y i) -
        (1 / ((q : ℝ) + 1)) * ∑ j, subspaceDim q a W (setEj q a Y j) =
        ((q : ℝ) * ∑ i, subspaceDim q a W (setLocal q a Y i) -
          ∑ j, subspaceDim q a W (setEj q a Y j)) / ((q : ℝ) + 1) by ring]
    rw [div_le_iff₀ hgpos]
    linarith
  nlinarith

/-! ### 4-Line Operator-Convex Closure (`Neon #1 Prop 1.1(3)`) -/

/-- **4-Line Operator-Convex Closure (`Neon #1 Prop 1.1(3)`):**
    For any convex `f : ℝ → ℝ`, Hermitian `B` on `ℋ_U ⊕ ℋ_Y`, and `q ≥ 1`, if the shared-core
    operator-convex trace dominance `Re tr(P_Y f(B[E_j])) ≤ Φ_f(B; U ∪ Y) - Φ_f(B; U)` holds
    for every `j ∈ Fin (q + 1)`, then `Esym^(f)(B) ≤ 0` unconditionally. -/
theorem Esym_nonpos_of_operator_convex_trace_dom {q a : ℕ} (hq : 1 ≤ q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hdom : ∀ j : Fin (q + 1),
      ∑ y : Y,
        (hermFunc f (submat_isHermitian hB (setEj q a Y j))
          ⟨Sum.inr y, by simp [setEj]⟩ ⟨Sum.inr y, by simp [setEj]⟩).re ≤
      Phi_func f hB (setUY q a Y) - Phi_func f hB (setU q a Y)) :
    Esym_func q a f hB ≤ 0 := by
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hj_bound : ∀ j : Fin (q + 1),
      ∑ i ∈ Finset.univ.erase j, Phi_func f hB (setLocal q a Y i) ≤
      Phi_func f hB (setEj q a Y j) +
      ((q : ℝ) - 1) * (Phi_func f hB (setUY q a Y) - Phi_func f hB (setU q a Y)) := by
    intro j
    let hEj := submat_isHermitian hB (setEj q a Y j)
    let F := hermFunc f hEj
    let tr_i : Fin (q + 1) → ℝ := fun i =>
      if hij : i ≠ j then
        ∑ α : Fin a, (F ⟨Sum.inl (i, α), by simp [setEj, hij]⟩
          ⟨Sum.inl (i, α), by simp [setEj, hij]⟩).re
      else 0
    let tr_Y : ℝ :=
      ∑ y : Y, (F ⟨Sum.inr y, by simp [setEj]⟩ ⟨Sum.inr y, by simp [setEj]⟩).re
    -- Step 1: By scalar Jensen (`trace_hermFunc_submat_le_proj`), for each `i ≠ j`,
    -- `Φ_f(B; {i} ∪ Y) ≤ tr_i i + tr_Y`.
    have hlocal_le : ∀ i ∈ Finset.univ.erase j,
        Phi_func f hB (setLocal q a Y i) ≤ tr_i i + tr_Y := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hsub : setLocal q a Y i ⊆ setEj q a Y j := by
        intro x hx
        cases x with
        | inl p =>
          simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
          simp [setEj, hx, hij]
        | inr _ => simp [setEj]
      have hjens := trace_hermFunc_submat_le_proj hf hB hsub
      refine hjens.trans_eq ?_
      -- Partition `setLocal q a Y i` into `(Fin a)` and `Y`.
      let e : (Fin a ⊕ Y) ≃ ↥(setLocal q a Y i) :=
        { toFun := fun s => match s with
            | Sum.inl α => ⟨Sum.inl (i, α), by simp [setLocal]⟩
            | Sum.inr y => ⟨Sum.inr y, by simp [setLocal]⟩
          invFun := fun x => match x with
            | ⟨Sum.inl (_, α), _⟩ => Sum.inl α
            | ⟨Sum.inr y, _⟩ => Sum.inr y
          left_inv := fun s => by cases s <;> rfl
          right_inv := fun x => by
            rcases x with ⟨x, hx⟩
            cases x with
            | inl p =>
              rcases p with ⟨k, α⟩
              simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx
              subst hx; rfl
            | inr y => rfl }
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp [e, tr_i, tr_Y, hij, F]
    -- Step 2: Partition of identity on `E_j`: `∑_{i ≠ j} tr_i i + tr_Y = Φ_f(B; E_j)`.
    have hpart : (∑ i ∈ Finset.univ.erase j, tr_i i) + tr_Y = Phi_func f hB (setEj q a Y j) := by
      have htrF : Phi_func f hB (setEj q a Y j) = ∑ x : ↥(setEj q a Y j), (F x x).re := by
        unfold Phi_func
        rw [← trace_re_hermFunc f hEj]
        simp [F, Matrix.trace, Matrix.diag, Complex.re_sum]
      rw [htrF]
      let eEj : (({i : Fin (q + 1) // i ≠ j} × Fin a) ⊕ Y) ≃ ↥(setEj q a Y j) :=
        { toFun := fun s => match s with
            | Sum.inl (⟨i, hi⟩, α) => ⟨Sum.inl (i, α), by simp [setEj, hi]⟩
            | Sum.inr y => ⟨Sum.inr y, by simp [setEj]⟩
          invFun := fun x => match x with
            | ⟨Sum.inl (i, α), hx⟩ =>
                Sum.inl (⟨i, by simpa [setEj] using hx⟩, α)
            | ⟨Sum.inr y, _⟩ => Sum.inr y
          left_inv := fun s => by
            cases s with
            | inl p => rcases p with ⟨⟨i, hi⟩, α⟩; rfl
            | inr y => rfl
          right_inv := fun x => by
            rcases x with ⟨x, hx⟩
            cases x with
            | inl p => rfl
            | inr y => rfl }
      rw [← Equiv.sum_comp eEj, Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      have hne_ex : ∃ i0 : Fin (q + 1), i0 ≠ j := by
        have hcard : 1 < Fintype.card (Fin (q + 1)) := by simp; omega
        obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card hcard
        by_cases hxj : x = j
        · exact ⟨y, fun hyj => hxy (hxj.trans hyj.symm)⟩
        · exact ⟨x, hxj⟩
      obtain ⟨i0, hi0⟩ := hne_ex
      refine Finset.sum_nbij'
        (fun i => if hi : i ≠ j then ⟨i, hi⟩ else ⟨i0, hi0⟩)
        Subtype.val
        (fun _ _ => Finset.mem_univ _)
        (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
        (fun i hi => by simp [Finset.ne_of_mem_erase hi])
        (fun i _ => by simp [i.2])
        (fun i hi => by
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp [tr_i, hij, eEj])
    -- Step 3: Combine.
    have hsum := Finset.sum_le_sum hlocal_le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    have hdomj : tr_Y ≤ Phi_func f hB (setUY q a Y) - Phi_func f hB (setU q a Y) := hdom j
    nlinarith
  -- Average over `j ∈ Fin (q + 1)`.
  have havg := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj_bound j
  have hdouble : ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, Phi_func f hB (setLocal q a Y i) =
      (q : ℝ) * ∑ i : Fin (q + 1), Phi_func f hB (setLocal q a Y i) := by
    have h1 : ∀ j : Fin (q + 1),
        ∑ i ∈ Finset.univ.erase j, Phi_func f hB (setLocal q a Y i) =
        (∑ i : Fin (q + 1), Phi_func f hB (setLocal q a Y i)) -
          Phi_func f hB (setLocal q a Y j) :=
      fun j => Finset.sum_erase_eq_sub (Finset.mem_univ j)
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  rw [hdouble, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at havg
  push_cast at havg
  unfold Esym_func Esym
  have hdiv : ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i, Phi_func f hB (setLocal q a Y i) -
      (1 / ((q : ℝ) + 1)) * ∑ j, Phi_func f hB (setEj q a Y j) ≤
      ((q : ℝ) - 1) * (Phi_func f hB (setUY q a Y) - Phi_func f hB (setU q a Y)) := by
    rw [show ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i, Phi_func f hB (setLocal q a Y i) -
        (1 / ((q : ℝ) + 1)) * ∑ j, Phi_func f hB (setEj q a Y j) =
        ((q : ℝ) * ∑ i, Phi_func f hB (setLocal q a Y i) -
          ∑ j, Phi_func f hB (setEj q a Y j)) / ((q : ℝ) + 1) by ring]
    rw [div_le_iff₀ hgpos]
    linarith
  linarith

end CompressionFunctional

/-! ## Section 3: Exact Rank-2 Grassmann-Angle Loewner Inequality & `dim W ≤ 2` Closure (`Neon #1 Thm 1.2`) -/

section Rank2Grassmann

/-- Standard Hermitian inner product `⟨x, y⟩ = ∑_p conj(x_p) y_p` on `ι → ℂ`. -/
def vdot {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ :=
  star x ⬝ᵥ y

/-- Squared Euclidean norm `‖x‖² = ∑_p |x_p|²` on `ι → ℂ`. -/
def vnormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ :=
  ∑ p : ι, Complex.normSq (x p)

lemma vdot_self_eq_vnormSq {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    vdot x x = (vnormSq x : ℂ) := by
  simp only [vdot, vnormSq, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma vnormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ vnormSq x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma vnormSq_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℂ) : vnormSq x = 0 ↔ x = 0 := by
  unfold vnormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  constructor
  · intro h
    ext p
    exact Complex.normSq_eq_zero.mp (h p (Finset.mem_univ p))
  · rintro rfl p _
    simp

lemma vdot_conj_symm {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    star (vdot x y) = vdot y x := by
  simp only [vdot, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun p _ => mul_comm _ _

lemma vdot_add_left {ι : Type*} [Fintype ι] (x₁ x₂ y : ι → ℂ) :
    vdot (x₁ + x₂) y = vdot x₁ y + vdot x₂ y := by
  simp [vdot, add_dotProduct]

lemma vdot_add_right {ι : Type*} [Fintype ι] (x y₁ y₂ : ι → ℂ) :
    vdot x (y₁ + y₂) = vdot x y₁ + vdot x y₂ := by
  simp [vdot, dotProduct_add]

lemma vdot_sub_left {ι : Type*} [Fintype ι] (x₁ x₂ y : ι → ℂ) :
    vdot (x₁ - x₂) y = vdot x₁ y - vdot x₂ y := by
  simp [vdot, sub_dotProduct]

lemma vdot_sub_right {ι : Type*} [Fintype ι] (x y₁ y₂ : ι → ℂ) :
    vdot x (y₁ - y₂) = vdot x y₁ - vdot x y₂ := by
  simp [vdot, dotProduct_sub]

lemma vdot_smul_left {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    vdot (c • x) y = star c * vdot x y := by
  simp [vdot, star_smul, smul_dotProduct]

lemma vdot_smul_right {ι : Type*} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    vdot x (c • y) = c * vdot x y := by
  simp [vdot, dotProduct_smul]

lemma vdot_sum_left {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℂ) (y : ι → ℂ) :
    vdot (∑ m ∈ s, f m) y = ∑ m ∈ s, vdot (f m) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vdot]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vdot_add_left, ih]

lemma vdot_sum_right {ι κ : Type*} [Fintype ι] (s : Finset κ) (x : ι → ℂ) (f : κ → ι → ℂ) :
    vdot x (∑ m ∈ s, f m) = ∑ m ∈ s, vdot x (f m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vdot]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vdot_add_right, ih]

lemma vnormSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (x : ι → ℂ) :
    vnormSq (c • x) = Complex.normSq c * vnormSq x := by
  unfold vnormSq
  simp [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

/-- Bessel's inequality for any finite orthonormal family in `ι → ℂ`. -/
lemma bessel_ineq_orthonormal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {w : κ → (ι → ℂ)} (hw : ∀ i j, vdot (w i) (w j) = if i = j then 1 else 0)
    (y : ι → ℂ) :
    ∑ m : κ, Complex.normSq (vdot (w m) y) ≤ vnormSq y := by
  let c : κ → ℂ := fun m => vdot (w m) y
  let p : ι → ℂ := ∑ m : κ, c m • w m
  let r : ι → ℂ := y - p
  have hr_nonneg : 0 ≤ vnormSq r := vnormSq_nonneg r
  have hvp : vdot p y = ∑ m : κ, (Complex.normSq (c m) : ℂ) := by
    rw [vdot_sum_left]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [vdot_smul_left, show vdot (w m) y = c m from rfl, Complex.star_def, mul_comm,
      Complex.mul_conj]
  have hpp : vdot p p = ∑ m : κ, (Complex.normSq (c m) : ℂ) := by
    rw [vdot_sum_left]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [vdot_sum_right]
    have hterm : ∀ k : κ, vdot (c m • w m) (c k • w k) =
        if k = m then (Complex.normSq (c m) : ℂ) else 0 := by
      intro k
      rw [vdot_smul_left, vdot_smul_right, hw m k]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte, mul_one, Complex.star_def]
        rw [mul_comm, Complex.mul_conj]
      · have hmk : m ≠ k := Ne.symm hkm
        simp [hkm, hmk]
    simp_rw [hterm]
    simp
  have hyp : vdot y p = ∑ m : κ, (Complex.normSq (c m) : ℂ) := by
    rw [← vdot_conj_symm p y, hvp, star_sum]
    refine Finset.sum_congr rfl fun m _ => by simp
  have hrr : vdot r r = (vnormSq y : ℂ) - ∑ m : κ, (Complex.normSq (c m) : ℂ) := by
    change vdot (y - p) (y - p) = _
    rw [vdot_sub_left, vdot_sub_right, vdot_sub_right, vdot_self_eq_vnormSq, hyp, hvp, hpp]
    ring
  have hre := congr_arg Complex.re hrr
  rw [vdot_self_eq_vnormSq, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re,
    Complex.re_sum] at hre
  simp only [Complex.ofReal_re] at hre
  linarith

/-- Cauchy-Schwarz inequality `|⟨x, y⟩|² ≤ ‖x‖² ‖y‖²` for unit `x`. -/
lemma normSq_vdot_le_of_unit {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : vnormSq x = 1)
    (y : ι → ℂ) : Complex.normSq (vdot x y) ≤ vnormSq y := by
  have hw : ∀ i j : Fin 1, vdot ((fun _ : Fin 1 => x) i) ((fun _ : Fin 1 => x) j) =
      if i = j then 1 else 0 := by
    intro i j
    fin_cases i; fin_cases j
    simp [vdot_self_eq_vnormSq, hx]
  simpa using bessel_ineq_orthonormal (w := fun _ : Fin 1 => x) hw y

/-- Exact Grassmann spectral invariants (`Neon #1 (1.6)`). -/
theorem rank2_grassmann_invariants {a₁ a₂ r : ℝ}
    (_ha : a₁ ^ 2 + a₂ ^ 2 = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    let n1sq := r ^ 2 * a₁ ^ 2 + a₂ ^ 2
    let n2sq := r ^ 2 * a₂ ^ 2 + a₁ ^ 2
    let C := r ^ 2 * a₁ ^ 2 / n1sq + r ^ 2 * a₂ ^ 2 / n2sq
    let E12sq := (1 - r ^ 2) ^ 2 * a₁ ^ 2 * a₂ ^ 2 / (n1sq * n2sq)
    1 - C = (1 - r ^ 4) * a₁ ^ 2 * a₂ ^ 2 / (n1sq * n2sq) ∧
    0 ≤ 1 - C ∧
    (r < 1 → (1 - C) / E12sq = (1 + r ^ 2) / (1 - r ^ 2) ∧ 1 ≤ (1 - C) / E12sq) := by
  intro n1sq n2sq C E12sq
  have ha1sq : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha₁
  have ha2sq : 0 < a₂ ^ 2 := sq_pos_of_ne_zero ha₂
  have hn1 : 0 < n1sq := by dsimp [n1sq]; positivity
  have hn2 : 0 < n2sq := by dsimp [n2sq]; positivity
  have h1C : 1 - C = (1 - r ^ 4) * a₁ ^ 2 * a₂ ^ 2 / (n1sq * n2sq) := by
    dsimp only [C, n1sq, n2sq]
    field_simp [ne_of_gt hn1, ne_of_gt hn2]
    ring
  have h1C_nonneg : 0 ≤ 1 - C := by
    rw [h1C]
    have hr4 : r ^ 4 ≤ 1 := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      nlinarith
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr4) (sq_nonneg a₁)) (sq_nonneg a₂))
      (mul_nonneg (le_of_lt hn1) (le_of_lt hn2))
  refine ⟨h1C, h1C_nonneg, fun hrlt => ?_⟩
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hEpos : 0 < E12sq := by
    dsimp only [E12sq]
    exact div_pos (by positivity) (mul_pos hn1 hn2)
  have hratio : (1 - C) / E12sq = (1 + r ^ 2) / (1 - r ^ 2) := by
    rw [h1C]
    dsimp only [E12sq]
    field_simp [ne_of_gt hn1, ne_of_gt hn2, ne_of_gt h1mr2, ne_of_gt ha1sq, ne_of_gt ha2sq]
    ring
  refine ⟨hratio, ?_⟩
  rw [hratio, le_div_iff₀ h1mr2]
  nlinarith

/-- **Exact `2 × 2` Rank-2 Grassmann-Angle Loewner Matrix Inequality (`Neon #1 Thm 1.2(2)`):**
    In the orthonormal basis `(u, w)` of `W`, the Hermitian matrix
    `M = 2 I₂ - (e₁ e₁* + e₂ e₂* + u u*)` has `tr(M) = 1`, `det(M) ≥ 0`, and `M ⪰ 0`. -/
theorem rank2_grassmann_loewner_matrix {a₁ a₂ r : ℝ}
    (ha : a₁ ^ 2 + a₂ ^ 2 = 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    let n1 := Real.sqrt (r ^ 2 * a₁ ^ 2 + a₂ ^ 2)
    let n2 := Real.sqrt (r ^ 2 * a₂ ^ 2 + a₁ ^ 2)
    let u_vec : Fin 2 → ℂ := ![(1 : ℂ), 0]
    let e1_vec : Fin 2 → ℂ := ![((r * a₁ / n1 : ℝ) : ℂ), ((a₂ / n1 : ℝ) : ℂ)]
    let e2_vec : Fin 2 → ℂ := ![((-r * a₂ / n2 : ℝ) : ℂ), ((a₁ / n2 : ℝ) : ℂ)]
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Matrix.vecMulVec e1_vec (star e1_vec) +
         Matrix.vecMulVec e2_vec (star e2_vec) +
         Matrix.vecMulVec u_vec (star u_vec))
    M.trace = 1 ∧ 0 ≤ M.det.re ∧ M.PosSemidef := by
  intro n1 n2 u_vec e1_vec e2_vec M
  have ha1sq : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha₁
  have ha2sq : 0 < a₂ ^ 2 := sq_pos_of_ne_zero ha₂
  have hn1sq_pos : 0 < r ^ 2 * a₁ ^ 2 + a₂ ^ 2 := by positivity
  have hn2sq_pos : 0 < r ^ 2 * a₂ ^ 2 + a₁ ^ 2 := by positivity
  have hn1_sq : n1 ^ 2 = r ^ 2 * a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (le_of_lt hn1sq_pos)
  have hn2_sq : n2 ^ 2 = r ^ 2 * a₂ ^ 2 + a₁ ^ 2 := Real.sq_sqrt (le_of_lt hn2sq_pos)
  have hn1_ne : n1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1sq_pos)
  have hn2_ne : n2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn2sq_pos)
  let n1sq := r ^ 2 * a₁ ^ 2 + a₂ ^ 2
  let n2sq := r ^ 2 * a₂ ^ 2 + a₁ ^ 2
  let C := r ^ 2 * a₁ ^ 2 / n1sq + r ^ 2 * a₂ ^ 2 / n2sq
  let off := -r * (1 - r ^ 2) * a₁ * a₂ * (a₁ ^ 2 - a₂ ^ 2) / (n1sq * n2sq)
  have hM00 : M 0 0 = ((1 - C : ℝ) : ℂ) := by
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.vecMulVec_apply, u_vec, e1_vec, e2_vec, Fin.isValue, Matrix.cons_val_zero,
      Pi.star_apply, smul_eq_mul, mul_one, star_one]
    simp only [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    dsimp only [C, n1sq, n2sq]
    rw [← hn1_sq, ← hn2_sq]
    field_simp [hn1_ne, hn2_ne]
    ring
  have hM11 : M 1 1 = (C : ℂ) := by
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.vecMulVec_apply, u_vec, e1_vec, e2_vec, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.star_apply, smul_eq_mul, mul_one, star_zero, mul_zero, add_zero]
    simp only [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    dsimp only [C, n1sq, n2sq]
    rw [← hn1_sq, ← hn2_sq]
    field_simp [hn1_ne, hn2_ne]
    rw [hn1_sq, hn2_sq]
    ring
  have hM01 : M 0 1 = (off : ℂ) := by
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hone, smul_zero,
      Matrix.vecMulVec_apply, u_vec, e1_vec, e2_vec, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_zero, mul_zero, add_zero]
    simp only [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    dsimp only [off, n1sq, n2sq]
    rw [← hn1_sq, ← hn2_sq]
    field_simp [hn1_ne, hn2_ne]
    rw [hn1_sq, hn2_sq]
    ring
  have hM10 : M 1 0 = (off : ℂ) := by
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hone, smul_zero,
      Matrix.vecMulVec_apply, u_vec, e1_vec, e2_vec, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, zero_mul, add_zero]
    simp only [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    dsimp only [off, n1sq, n2sq]
    rw [← hn1_sq, ← hn2_sq]
    field_simp [hn1_ne, hn2_ne]
    rw [hn1_sq, hn2_sq]
    ring
  have hHerm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hM00, hM11, hM01, hM10]
  have htr : M.trace = 1 := by
    rw [Matrix.trace_fin_two, hM00, hM11]
    norm_cast
    ring
  have h00_nonneg : 0 ≤ (M 0 0).re := by
    rw [hM00, Complex.ofReal_re]
    exact (rank2_grassmann_invariants ha hr0 hr1 ha₁ ha₂).2.1
  have h11_nonneg : 0 ≤ (M 1 1).re := by
    rw [hM11, Complex.ofReal_re]
    dsimp only [C, n1sq, n2sq]
    positivity
  have hdet_eq : (1 - C) * C - off ^ 2 =
      (r ^ 2 * (1 - r ^ 2) * a₁ ^ 2 * a₂ ^ 2) / (n1sq ^ 2 * n2sq ^ 2) *
        ((1 + r ^ 2) * (a₁ ^ 2 * n2sq + a₂ ^ 2 * n1sq) - (1 - r ^ 2) * (a₁ ^ 2 - a₂ ^ 2) ^ 2) := by
    dsimp only [C, off, n1sq, n2sq]
    field_simp [ne_of_gt hn1sq_pos, ne_of_gt hn2sq_pos]
    ring
  have hdet_nonneg : 0 ≤ (1 - C) * C - off ^ 2 := by
    rw [hdet_eq]
    have h1 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have h2 : (a₁ ^ 2 - a₂ ^ 2) ^ 2 ≤ a₁ ^ 2 * n2sq + a₂ ^ 2 * n1sq := by
      dsimp only [n1sq, n2sq]
      nlinarith [sq_nonneg (r * a₁ * a₂)]
    have h3 : 0 ≤ (1 + r ^ 2) * (a₁ ^ 2 * n2sq + a₂ ^ 2 * n1sq) -
        (1 - r ^ 2) * (a₁ ^ 2 - a₂ ^ 2) ^ 2 := by nlinarith
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) h3
  have hMdet : M.det.re = (1 - C) * C - off ^ 2 := by
    rw [Matrix.det_fin_two, hM00, hM11, hM01, hM10]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    ring
  have hdet_le : Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
    rw [hM01, hM00, hM11, Complex.normSq_ofReal, Complex.ofReal_re, Complex.ofReal_re]
    linarith
  refine ⟨htr, by rw [hMdet]; exact hdet_nonneg,
    posSemidef_fin2_of_det_nonneg hHerm h00_nonneg h11_nonneg hdet_le⟩

/-- Orthonormal pair in a 2-dimensional complex subspace `W` expands every vector in `W`. -/
lemma orthonormal_pair_expand {ι : Type*} [Fintype ι]
    {W : Submodule ℂ (ι → ℂ)} (hW : Module.finrank ℂ ↥W = 2)
    {u w : ι → ℂ} (huW : u ∈ W) (hwW : w ∈ W)
    (hu1 : vnormSq u = 1) (hw1 : vnormSq w = 1) (huw : vdot u w = 0)
    {v : ι → ℂ} (hvW : v ∈ W) :
    v = vdot u v • u + vdot w v • w := by
  let r : ι → ℂ := v - (vdot u v • u + vdot w v • w)
  have hrW : r ∈ W := W.sub_mem hvW (W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hwW))
  have hru : vdot u r = 0 := by
    simp [r, vdot_sub_right, vdot_add_right, vdot_smul_right, vdot_self_eq_vnormSq, hu1, huw]
  have hrw : vdot w r = 0 := by
    have hwu : vdot w u = 0 := by rw [← vdot_conj_symm u w, huw, star_zero]
    simp [r, vdot_sub_right, vdot_add_right, vdot_smul_right, vdot_self_eq_vnormSq, hw1, hwu]
  by_contra hne
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
  have hr_pos : vnormSq r ≠ 0 := mt (vnormSq_eq_zero_iff r).mp hr_ne
  -- `{u, w, r}` would be 3 linearly independent vectors in `W`, contradicting `finrank W = 2`.
  let f : Fin 3 → ↥W := ![⟨u, huW⟩, ⟨w, hwW⟩, ⟨r, hrW⟩]
  have hlin : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hval : g 0 • u + g 1 • w + g 2 • r = 0 := by
      have := congr_arg Subtype.val hg
      simpa [f, Fin.sum_univ_three, add_assoc] using this
    have hg0 : g 0 = 0 := by
      have h := congr_arg (vdot u) hval
      rw [vdot_add_right, vdot_add_right, vdot_smul_right, vdot_smul_right, vdot_smul_right,
        vdot_self_eq_vnormSq, hu1, huw, hru, show vdot u 0 = 0 by simp [vdot]] at h
      simpa using h
    have hg1 : g 1 = 0 := by
      have hwu : vdot w u = 0 := by rw [← vdot_conj_symm u w, huw, star_zero]
      have h := congr_arg (vdot w) hval
      rw [vdot_add_right, vdot_add_right, vdot_smul_right, vdot_smul_right, vdot_smul_right,
        vdot_self_eq_vnormSq, hw1, hwu, hrw, show vdot w 0 = 0 by simp [vdot]] at h
      simpa using h
    have hg2 : g 2 = 0 := by
      have hur : vdot r u = 0 := by rw [← vdot_conj_symm u r, hru, star_zero]
      have hwr : vdot r w = 0 := by rw [← vdot_conj_symm w r, hrw, star_zero]
      have h := congr_arg (vdot r) hval
      rw [vdot_add_right, vdot_add_right, vdot_smul_right, vdot_smul_right, vdot_smul_right,
        vdot_self_eq_vnormSq, hur, hwr, show vdot r 0 = 0 by simp [vdot]] at h
      simp only [mul_zero, zero_add] at h
      rcases mul_eq_zero.mp h with h2 | hnr
      · exact h2
      · exfalso; exact hr_pos (by exact_mod_cast hnr)
    intro i; fin_cases i <;> assumption
  have hle := hlin.fintype_card_le_finrank
  simp [hW] at hle

/-- Existence of a unit orthogonal complement vector `w ∈ W` to a unit vector `u ∈ W` when `dim W = 2`. -/
lemma exists_unit_orth_in_dim2 {ι : Type*} [Fintype ι]
    {W : Submodule ℂ (ι → ℂ)} (hW : Module.finrank ℂ ↥W = 2)
    {u : ι → ℂ} (huW : u ∈ W) (hu1 : vnormSq u = 1) :
    ∃ w ∈ W, vnormSq w = 1 ∧ vdot u w = 0 := by
  have hu_ne : u ≠ 0 := by
    intro h; subst h; simp [vnormSq] at hu1
  have hspan_lt : Submodule.span ℂ ({⟨u, huW⟩} : Set ↥W) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hfr : Module.finrank ℂ ↥W ≤ 1 := by
      have h1 : Module.finrank ℂ ↥(⊤ : Submodule ℂ ↥W) = Module.finrank ℂ ↥W := finrank_top ℂ ↥W
      rw [← h1, ← htop]
      exact (finrank_span_singleton
        (show (⟨u, huW⟩ : ↥W) ≠ 0 from fun h => hu_ne (congr_arg Subtype.val h))).le
    omega
  obtain ⟨⟨v0, hv0W⟩, -, hv0_not⟩ := IsConcreteLE.exists_of_lt hspan_lt
  let w' : ι → ℂ := v0 - vdot u v0 • u
  have hw'W : w' ∈ W := W.sub_mem hv0W (W.smul_mem _ huW)
  have hw'_ne : w' ≠ 0 := by
    intro h0
    have hv0_eq : v0 = vdot u v0 • u := sub_eq_zero.mp h0
    apply hv0_not
    rw [Submodule.mem_span_singleton]
    exact ⟨vdot u v0, Subtype.ext hv0_eq.symm⟩
  have hw'_pos : 0 < vnormSq w' :=
    lt_of_le_of_ne (vnormSq_nonneg w') (Ne.symm (mt (vnormSq_eq_zero_iff w').mp hw'_ne))
  let s : ℝ := Real.sqrt (vnormSq w')
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hw'_pos
  let w : ι → ℂ := ((s⁻¹ : ℝ) : ℂ) • w'
  refine ⟨w, W.smul_mem _ hw'W, ?_, ?_⟩
  · rw [vnormSq_smul, Complex.normSq_ofReal]
    have hssq : s ^ 2 = vnormSq w' := Real.sq_sqrt (le_of_lt hw'_pos)
    rw [← hssq]
    field_simp [ne_of_gt hs_pos]
  · dsimp only [w, w']
    rw [vdot_smul_right, vdot_sub_right, vdot_smul_right, vdot_self_eq_vnormSq, hu1]
    simp

/-- **Full Geometric Rank-2 Grassmann-Angle Loewner Inequality (`Neon #1 Thm 1.2(2)`):**
    For arbitrary `q ≥ 2`, block dimension `a ≥ 1`, core `Y`, and any 2-plane `W ⊆ ℋ_U ⊕ ℋ_Y`
    with `W ∩ ℋ_Y = {0}`, unit `u ∈ W ∩ ℋ_U`, and unit `e₁ ∈ W ∩ ℋ_{{i₁}∪Y}`, `e₂ ∈ W ∩ ℋ_{{i₂}∪Y}`
    (`i₁ ≠ i₂`), the exact Loewner inequality `e₁ e₁* + e₂ e₂* + u u* ⪯ 2 I_W` holds on `W`
    (expressed both as a coordinate-free quadratic bound and as a `2 × 2` PSD operator matrix in
    any orthonormal basis of `W`). -/
theorem rank2_grassmann_loewner {q a : ℕ} {Y : Type*} [Fintype Y]
    {W : Submodule ℂ (BlockIdx q a Y → ℂ)}
    (hW : Module.finrank ℂ ↥W = 2)
    (hWY : W ⊓ coordSubspace (setY q a Y) = ⊥)
    {i₁ i₂ : Fin (q + 1)} (hi : i₁ ≠ i₂)
    {u e₁ e₂ : BlockIdx q a Y → ℂ}
    (huW : u ∈ W) (huU : u ∈ coordSubspace (setU q a Y)) (hu1 : vnormSq u = 1)
    (he1W : e₁ ∈ W) (he1S : e₁ ∈ coordSubspace (setLocal q a Y i₁)) (he1_1 : vnormSq e₁ = 1)
    (he2W : e₂ ∈ W) (he2S : e₂ ∈ coordSubspace (setLocal q a Y i₂)) (he2_1 : vnormSq e₂ = 1) :
    (∀ v ∈ W,
      Complex.normSq (vdot e₁ v) + Complex.normSq (vdot e₂ v) + Complex.normSq (vdot u v) ≤
        2 * vnormSq v) ∧
    (∀ (b : Fin 2 → (BlockIdx q a Y → ℂ)),
      (∀ m, b m ∈ W) →
      (∀ m₁ m₂, vdot (b m₁) (b m₂) = if m₁ = m₂ then 1 else 0) →
      let pe1 : Fin 2 → ℂ := fun m => vdot (b m) e₁
      let pe2 : Fin 2 → ℂ := fun m => vdot (b m) e₂
      let pu : Fin 2 → ℂ := fun m => vdot (b m) u
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Matrix.vecMulVec pe1 (star pe1) + Matrix.vecMulVec pe2 (star pe2) +
          Matrix.vecMulVec pu (star pu))).PosSemidef) := by
  have hquad : ∀ v ∈ W,
      Complex.normSq (vdot e₁ v) + Complex.normSq (vdot e₂ v) + Complex.normSq (vdot u v) ≤
        2 * vnormSq v := by
    intro v hvW
    obtain ⟨w, hwW, hw1, huw⟩ := exists_unit_orth_in_dim2 hW huW hu1
    have hwu : vdot w u = 0 := by rw [← vdot_conj_symm u w, huw, star_zero]
    -- Helper: block norm of `u` outside `i₁` or `i₂`.
    have huY : ∀ y : Y, u (Sum.inr y) = 0 := fun y => huU (Sum.inr y) (by simp [setU])
    by_cases hcase1 : ∀ k : Fin (q + 1), ∀ α : Fin a, k ≠ i₁ → u (Sum.inl (k, α)) = 0
    · -- Degenerate boundary: `u ∈ ℋ_{i₁}`, so `u ⊥ e₂`!
      have hue2 : vdot u e₂ = 0 := by
        simp only [vdot, dotProduct, Pi.star_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hL : ∑ k : Fin (q + 1), ∑ α : Fin a,
            star (u (Sum.inl (k, α))) * e₂ (Sum.inl (k, α)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun α _ => ?_
          by_cases hk : k = i₁
          · subst hk
            have he2_0 : e₂ (Sum.inl (k, α)) = 0 :=
              he2S (Sum.inl (k, α)) (by simp [setLocal, hi])
            simp [he2_0]
          · simp [hcase1 k α hk]
        have hR : ∑ y : Y, star (u (Sum.inr y)) * e₂ (Sum.inr y) = 0 := by
          refine Finset.sum_eq_zero fun y _ => by simp [huY y]
        rw [hL, hR, add_zero]
      have hpar : Complex.normSq (vdot u v) + Complex.normSq (vdot e₂ v) ≤ vnormSq v := by
        have hw' : ∀ m₁ m₂ : Fin 2, vdot (![u, e₂] m₁) (![u, e₂] m₂) =
            if m₁ = m₂ then 1 else 0 := by
          intro m₁ m₂
          fin_cases m₁ <;> fin_cases m₂
          · simp [vdot_self_eq_vnormSq, hu1]
          · simp [hue2]
          · simp [← vdot_conj_symm u e₂, hue2]
          · simp [vdot_self_eq_vnormSq, he2_1]
        simpa [Fin.sum_univ_two] using bessel_ineq_orthonormal hw' v
      have hcs : Complex.normSq (vdot e₁ v) ≤ vnormSq v := normSq_vdot_le_of_unit he1_1 v
      linarith
    · by_cases hcase2 : ∀ k : Fin (q + 1), ∀ α : Fin a, k ≠ i₂ → u (Sum.inl (k, α)) = 0
      · -- Symmetric degenerate boundary: `u ∈ ℋ_{i₂}`, so `u ⊥ e₁`!
        have hue1 : vdot u e₁ = 0 := by
          simp only [vdot, dotProduct, Pi.star_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
          have hL : ∑ k : Fin (q + 1), ∑ α : Fin a,
              star (u (Sum.inl (k, α))) * e₁ (Sum.inl (k, α)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun α _ => ?_
            by_cases hk : k = i₂
            · subst hk
              have he1_0 : e₁ (Sum.inl (k, α)) = 0 :=
                he1S (Sum.inl (k, α)) (by simp [setLocal, Ne.symm hi])
              simp [he1_0]
            · simp [hcase2 k α hk]
          have hR : ∑ y : Y, star (u (Sum.inr y)) * e₁ (Sum.inr y) = 0 := by
            refine Finset.sum_eq_zero fun y _ => by simp [huY y]
          rw [hL, hR, add_zero]
        have hpar : Complex.normSq (vdot u v) + Complex.normSq (vdot e₁ v) ≤ vnormSq v := by
          have hw' : ∀ m₁ m₂ : Fin 2, vdot (![u, e₁] m₁) (![u, e₁] m₂) =
              if m₁ = m₂ then 1 else 0 := by
            intro m₁ m₂
            fin_cases m₁ <;> fin_cases m₂
            · simp [vdot_self_eq_vnormSq, hu1]
            · simp [hue1]
            · simp [← vdot_conj_symm u e₁, hue1]
            · simp [vdot_self_eq_vnormSq, he1_1]
          simpa [Fin.sum_univ_two] using bessel_ineq_orthonormal hw' v
        have hcs : Complex.normSq (vdot e₂ v) ≤ vnormSq v := normSq_vdot_le_of_unit he2_1 v
        linarith
      · -- Generic case: `u ∉ ℋ_{i₁}` and `u ∉ ℋ_{i₂}`.
        let α₁ : ℂ := vdot u e₁
        let β₁ : ℂ := vdot w e₁
        let α₂ : ℂ := vdot u e₂
        let β₂ : ℂ := vdot w e₂
        have he1_exp : e₁ = α₁ • u + β₁ • w :=
          orthonormal_pair_expand hW huW hwW hu1 hw1 huw he1W
        have he2_exp : e₂ = α₂ • u + β₂ • w :=
          orthonormal_pair_expand hW huW hwW hu1 hw1 huw he2W
        have hβ1_ne : β₁ ≠ 0 := by
          intro h0
          have he1_eq : e₁ = α₁ • u := by simpa [h0] using he1_exp
          have hα1_ne : α₁ ≠ 0 := by
            intro hα; rw [hα, zero_smul] at he1_eq
            have : vnormSq e₁ = 0 := by rw [he1_eq]; simp [vnormSq]
            linarith
          apply hcase1
          intro k α hki1
          have h1 : e₁ (Sum.inl (k, α)) = 0 := he1S (Sum.inl (k, α)) (by simp [setLocal, hki1])
          rw [he1_eq, Pi.smul_apply, smul_eq_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_left hα1_ne
        have hβ2_ne : β₂ ≠ 0 := by
          intro h0
          have he2_eq : e₂ = α₂ • u := by simpa [h0] using he2_exp
          have hα2_ne : α₂ ≠ 0 := by
            intro hα; rw [hα, zero_smul] at he2_eq
            have : vnormSq e₂ = 0 := by rw [he2_eq]; simp [vnormSq]
            linarith
          apply hcase2
          intro k α hki2
          have h2 : e₂ (Sum.inl (k, α)) = 0 := he2S (Sum.inl (k, α)) (by simp [setLocal, hki2])
          rw [he2_eq, Pi.smul_apply, smul_eq_mul] at h2
          exact (mul_eq_zero.mp h2).resolve_left hα2_ne
        have hdet_ne : α₁ * β₂ - α₂ * β₁ ≠ 0 := by
          intro hdet
          have hcomb : β₂ • e₁ - β₁ • e₂ = 0 := by
            rw [he1_exp, he2_exp]
            ext p
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply]
            linear_combination (u p) * hdet
          have he1_eq : e₁ = (β₁ / β₂) • e₂ := by
            have h1 : β₂ • e₁ = β₁ • e₂ := sub_eq_zero.mp hcomb
            calc
              e₁ = β₂⁻¹ • (β₂ • e₁) := by rw [inv_smul_smul₀ hβ2_ne]
              _ = β₂⁻¹ • (β₁ • e₂) := by rw [h1]
              _ = (β₁ / β₂) • e₂ := by rw [smul_smul, div_eq_inv_mul]
          have he1Y : e₁ ∈ W ⊓ coordSubspace (setY q a Y) := by
            refine ⟨he1W, fun p hp => ?_⟩
            cases p with
            | inr y => exact False.elim (hp (by simp [setY]))
            | inl ka =>
              rcases ka with ⟨k, α⟩
              by_cases hk : k = i₁
              · subst hk
                rw [he1_eq, Pi.smul_apply, smul_eq_mul]
                have h2 : e₂ (Sum.inl (k, α)) = 0 := he2S (Sum.inl (k, α)) (by simp [setLocal, hi])
                rw [h2, mul_zero]
              · exact he1S (Sum.inl (k, α)) (by simp [setLocal, hk])
          rw [hWY, Submodule.mem_bot] at he1Y
          have : vnormSq e₁ = 0 := by rw [he1Y]; simp [vnormSq]
          linarith
        -- Support localization: for `k ∉ {i₁, i₂}`, `u (inl (k, α)) = 0` and `w (inl (k, α)) = 0`.
        have hsupp_uw : ∀ k : Fin (q + 1), ∀ α : Fin a, k ≠ i₁ → k ≠ i₂ →
            u (Sum.inl (k, α)) = 0 ∧ w (Sum.inl (k, α)) = 0 := by
          intro k α hk1 hk2
          have h1 : α₁ * u (Sum.inl (k, α)) + β₁ * w (Sum.inl (k, α)) = 0 := by
            have := congr_fun he1_exp (Sum.inl (k, α))
            have h0 := he1S (Sum.inl (k, α)) (by simp [setLocal, hk1])
            simpa [h0] using this.symm
          have h2 : α₂ * u (Sum.inl (k, α)) + β₂ * w (Sum.inl (k, α)) = 0 := by
            have := congr_fun he2_exp (Sum.inl (k, α))
            have h0 := he2S (Sum.inl (k, α)) (by simp [setLocal, hk2])
            simpa [h0] using this.symm
          have hu0 : (α₁ * β₂ - α₂ * β₁) * u (Sum.inl (k, α)) = 0 := by
            linear_combination β₂ * h1 - β₁ * h2
          have hw0 : (α₁ * β₂ - α₂ * β₁) * w (Sum.inl (k, α)) = 0 := by
            linear_combination α₁ * h2 - α₂ * h1
          exact ⟨(mul_eq_zero.mp hu0).resolve_left hdet_ne,
            (mul_eq_zero.mp hw0).resolve_left hdet_ne⟩
        -- Define block norms `a₁, a₂` of `u` on `i₁, i₂`.
        let s1 : ℝ := ∑ α : Fin a, Complex.normSq (u (Sum.inl (i₁, α)))
        let s2 : ℝ := ∑ α : Fin a, Complex.normSq (u (Sum.inl (i₂, α)))
        have hs1_nonneg : 0 ≤ s1 := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        have hs2_nonneg : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
        have hs1_add_s2 : s1 + s2 = 1 := by
          rw [← hu1]
          unfold vnormSq
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
          have hY0 : ∑ y : Y, Complex.normSq (u (Sum.inr y)) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [huY y]
          rw [hY0, add_zero]
          have honly : ∑ k : Fin (q + 1), ∑ α : Fin a, Complex.normSq (u (Sum.inl (k, α))) =
              ∑ k ∈ ({i₁, i₂} : Finset (Fin (q + 1))),
                ∑ α : Fin a, Complex.normSq (u (Sum.inl (k, α))) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact Finset.sum_eq_zero fun α _ => by simp [(hsupp_uw k α hk.1 hk.2).1]
          rw [honly, Finset.sum_pair hi]
        have hs1_pos : 0 < s1 := by
          by_contra hle
          push Not at hle
          have hs1_0 : s1 = 0 := le_antisymm hle hs1_nonneg
          apply hcase2
          intro k α hk2
          by_cases hk1 : k = i₁
          · subst hk1
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
              hs1_0 α (Finset.mem_univ α)
            exact Complex.normSq_eq_zero.mp this
          · exact (hsupp_uw k α hk1 hk2).1
        have hs2_pos : 0 < s2 := by
          by_contra hle
          push Not at hle
          have hs2_0 : s2 = 0 := le_antisymm hle hs2_nonneg
          apply hcase1
          intro k α hk1
          by_cases hk2 : k = i₂
          · subst hk2
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
              hs2_0 α (Finset.mem_univ α)
            exact Complex.normSq_eq_zero.mp this
          · exact (hsupp_uw k α hk1 hk2).1
        let a₁ : ℝ := Real.sqrt s1
        let a₂ : ℝ := Real.sqrt s2
        have ha1_sq : a₁ ^ 2 = s1 := Real.sq_sqrt hs1_nonneg
        have ha2_sq : a₂ ^ 2 = s2 := Real.sq_sqrt hs2_nonneg
        have ha1_ne : a₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs1_pos)
        have ha2_ne : a₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs2_pos)
        have ha_sum : a₁ ^ 2 + a₂ ^ 2 = 1 := by rw [ha1_sq, ha2_sq, hs1_add_s2]
        -- Proportional components of `w` on `i₁` and `i₂`.
        let γ₁ : ℂ := -α₂ / β₂
        let γ₂ : ℂ := -α₁ / β₁
        have hw_i1 : ∀ α : Fin a, w (Sum.inl (i₁, α)) = γ₁ * u (Sum.inl (i₁, α)) := by
          intro α
          have h2 : α₂ * u (Sum.inl (i₁, α)) + β₂ * w (Sum.inl (i₁, α)) = 0 := by
            have := congr_fun he2_exp (Sum.inl (i₁, α))
            have h0 := he2S (Sum.inl (i₁, α)) (by simp [setLocal, hi])
            simpa [h0] using this.symm
          dsimp only [γ₁]
          field_simp [hβ2_ne]
          linear_combination h2
        have hw_i2 : ∀ α : Fin a, w (Sum.inl (i₂, α)) = γ₂ * u (Sum.inl (i₂, α)) := by
          intro α
          have h1 : α₁ * u (Sum.inl (i₂, α)) + β₁ * w (Sum.inl (i₂, α)) = 0 := by
            have := congr_fun he1_exp (Sum.inl (i₂, α))
            have h0 := he1S (Sum.inl (i₂, α)) (by simp [setLocal, Ne.symm hi])
            simpa [h0] using this.symm
          dsimp only [γ₂]
          field_simp [hβ1_ne]
          linear_combination h1
        -- Orthogonality `⟨u, w⟩ = 0` yields `γ₁ s1 + γ₂ s2 = 0`.
        have horth_eq : γ₁ * (s1 : ℂ) + γ₂ * (s2 : ℂ) = 0 := by
          have h := huw
          simp only [vdot, dotProduct, Pi.star_apply, Fintype.sum_sum_type,
            Fintype.sum_prod_type] at h
          have hY0 : ∑ y : Y, star (u (Sum.inr y)) * w (Sum.inr y) = 0 :=
            Finset.sum_eq_zero fun y _ => by simp [huY y]
          rw [hY0, add_zero] at h
          have honly : ∑ k : Fin (q + 1), ∑ α : Fin a,
              star (u (Sum.inl (k, α))) * w (Sum.inl (k, α)) =
              ∑ k ∈ ({i₁, i₂} : Finset (Fin (q + 1))),
                ∑ α : Fin a, star (u (Sum.inl (k, α))) * w (Sum.inl (k, α)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact Finset.sum_eq_zero fun α _ => by simp [(hsupp_uw k α hk.1 hk.2).1]
          rw [honly, Finset.sum_pair hi] at h
          have h1 : ∑ α : Fin a, star (u (Sum.inl (i₁, α))) * w (Sum.inl (i₁, α)) = γ₁ * (s1 : ℂ) := by
            simp_rw [hw_i1, ← mul_assoc, mul_comm (star _) γ₁, mul_assoc, ← Finset.mul_sum]
            congr 1
            simp only [s1, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          have h2 : ∑ α : Fin a, star (u (Sum.inl (i₂, α))) * w (Sum.inl (i₂, α)) = γ₂ * (s2 : ℂ) := by
            simp_rw [hw_i2, ← mul_assoc, mul_comm (star _) γ₂, mul_assoc, ← Finset.mul_sum]
            congr 1
            simp only [s2, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [h1, h2] at h
          exact h
        -- Parameterize `lam := γ₂ * a₂ / a₁`, `r := ‖lam‖ ∈ [0, 1]`.
        let lam : ℂ := γ₂ * ((a₂ / a₁ : ℝ) : ℂ)
        let r : ℝ := ‖lam‖
        have hr0 : 0 ≤ r := norm_nonneg lam
        have hγ2_eq : γ₂ = lam * ((a₁ / a₂ : ℝ) : ℂ) := by
          dsimp only [lam]
          push_cast
          field_simp [ha1_ne, ha2_ne]
        have hγ1_eq : γ₁ = -lam * ((a₂ / a₁ : ℝ) : ℂ) := by
          have hs1_c : (s1 : ℂ) = (a₁ : ℂ) ^ 2 := by exact_mod_cast ha1_sq.symm
          have hs2_c : (s2 : ℂ) = (a₂ : ℂ) ^ 2 := by exact_mod_cast ha2_sq.symm
          have ha1_c : (a₁ : ℂ) ≠ 0 := by exact_mod_cast ha1_ne
          have ha2_c : (a₂ : ℂ) ≠ 0 := by exact_mod_cast ha2_ne
          rw [hs1_c, hs2_c, hγ2_eq] at horth_eq
          push_cast at horth_eq ⊢
          have h1 : lam * ((a₁ : ℂ) / (a₂ : ℂ)) * (a₂ : ℂ) ^ 2 = lam * (a₁ : ℂ) * (a₂ : ℂ) := by
            field_simp [ha2_c]
          rw [h1] at horth_eq
          have hmul : (a₁ : ℂ) * (γ₁ * (a₁ : ℂ) + lam * (a₂ : ℂ)) = 0 := by
            linear_combination horth_eq
          have h0 : γ₁ * (a₁ : ℂ) + lam * (a₂ : ℂ) = 0 :=
            (mul_eq_zero.mp hmul).resolve_left ha1_c
          field_simp [ha1_c]
          linear_combination h0
        have hr_sq_le : r ^ 2 ≤ 1 := by
          have hw_norm := hw1
          unfold vnormSq at hw_norm
          rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hw_norm
          have hY_nonneg : 0 ≤ ∑ y : Y, Complex.normSq (w (Sum.inr y)) :=
            Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
          have honly : ∑ k : Fin (q + 1), ∑ α : Fin a, Complex.normSq (w (Sum.inl (k, α))) =
              ∑ k ∈ ({i₁, i₂} : Finset (Fin (q + 1))),
                ∑ α : Fin a, Complex.normSq (w (Sum.inl (k, α))) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact Finset.sum_eq_zero fun α _ => by simp [(hsupp_uw k α hk.1 hk.2).2]
          rw [honly, Finset.sum_pair hi] at hw_norm
          have h1 : ∑ α : Fin a, Complex.normSq (w (Sum.inl (i₁, α))) = r ^ 2 * a₂ ^ 2 := by
            simp_rw [hw_i1, map_mul, ← Finset.mul_sum]
            change Complex.normSq γ₁ * s1 = r ^ 2 * a₂ ^ 2
            rw [hγ1_eq, map_mul, Complex.normSq_neg, Complex.normSq_ofReal,
              Complex.normSq_eq_norm_sq, ← ha1_sq]
            change r ^ 2 * (a₂ / a₁ * (a₂ / a₁)) * a₁ ^ 2 = r ^ 2 * a₂ ^ 2
            field_simp [ha1_ne]
          have h2 : ∑ α : Fin a, Complex.normSq (w (Sum.inl (i₂, α))) = r ^ 2 * a₁ ^ 2 := by
            simp_rw [hw_i2, map_mul, ← Finset.mul_sum]
            change Complex.normSq γ₂ * s2 = r ^ 2 * a₁ ^ 2
            rw [hγ2_eq, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← ha2_sq]
            change r ^ 2 * (a₁ / a₂ * (a₁ / a₂)) * a₂ ^ 2 = r ^ 2 * a₁ ^ 2
            field_simp [ha2_ne]
          rw [h1, h2] at hw_norm
          nlinarith
        have hr1 : r ≤ 1 := by nlinarith
        -- Choose phase `ζ` with `‖ζ‖ = 1` and `lam = -r * ζ`.
        let ζ : ℂ := if hr : r = 0 then 1 else -lam / (r : ℂ)
        have hζ_norm : Complex.normSq ζ = 1 := by
          by_cases hr : r = 0
          · simp [ζ, hr]
          · simp only [ζ, hr, ↓reduceDIte]
            rw [Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal,
              Complex.normSq_eq_norm_sq]
            change r ^ 2 / (r * r) = 1
            field_simp [hr]
        have hlam_eq : lam = -((r : ℂ) * ζ) := by
          by_cases hr : r = 0
          · have hlam0 : lam = 0 := norm_eq_zero.mp hr
            simp [hlam0, hr]
          · have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
            simp only [ζ, hr, ↓reduceDIte]
            field_simp [hrc]
        -- Rotate `w` to `w̃ = star ζ • w` (still unit and orthogonal to `u`).
        let wtilde : BlockIdx q a Y → ℂ := star ζ • w
        have hwtW : wtilde ∈ W := W.smul_mem _ hwW
        have hwt1 : vnormSq wtilde = 1 := by
          rw [vnormSq_smul, Complex.star_def, Complex.normSq_conj, hζ_norm, hw1, mul_one]
        have huwt : vdot u wtilde = 0 := by
          rw [vdot_smul_right, huw, mul_zero]
        have hw_from_wt : w = ζ • wtilde := by
          simp only [wtilde, smul_smul]
          have hmul : ζ * star ζ = 1 := by
            rw [Complex.star_def, Complex.mul_conj, hζ_norm, Complex.ofReal_one]
          rw [hmul, one_smul]
        -- Express `v`, `e₁`, `e₂` in the orthonormal basis `(u, wtilde)`.
        have hv_exp : v = vdot u v • u + vdot wtilde v • wtilde :=
          orthonormal_pair_expand hW huW hwtW hu1 hwt1 huwt hvW
        let n1 : ℝ := Real.sqrt (r ^ 2 * a₁ ^ 2 + a₂ ^ 2)
        let n2 : ℝ := Real.sqrt (r ^ 2 * a₂ ^ 2 + a₁ ^ 2)
        have hn1_pos : 0 < r ^ 2 * a₁ ^ 2 + a₂ ^ 2 := by positivity
        have hn2_pos : 0 < r ^ 2 * a₂ ^ 2 + a₁ ^ 2 := by positivity
        have hn1_sq : n1 ^ 2 = r ^ 2 * a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (le_of_lt hn1_pos)
        have hn2_sq : n2 ^ 2 = r ^ 2 * a₂ ^ 2 + a₁ ^ 2 := Real.sq_sqrt (le_of_lt hn2_pos)
        have hn1_ne : n1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn1_pos)
        have hn2_ne : n2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn2_pos)
        let u_vec : Fin 2 → ℂ := ![(1 : ℂ), 0]
        let e1_vec : Fin 2 → ℂ := ![((r * a₁ / n1 : ℝ) : ℂ), ((a₂ / n1 : ℝ) : ℂ)]
        let e2_vec : Fin 2 → ℂ := ![((-r * a₂ / n2 : ℝ) : ℂ), ((a₁ / n2 : ℝ) : ℂ)]
        let z : Fin 2 → ℂ := ![vdot u v, vdot wtilde v]
        -- Check `e₁ = c₁ • ((r * a₁) • u + a₂ • wtilde)` with `c₁ = β₁ * ζ / a₂`.
        have he1_prop : e₁ = (β₁ * ζ / (a₂ : ℂ)) • (((r * a₁ : ℝ) : ℂ) • u + (a₂ : ℂ) • wtilde) := by
          have ha2_c : (a₂ : ℂ) ≠ 0 := by exact_mod_cast ha2_ne
          have hα1_eq : α₁ = -β₁ * γ₂ := by
            dsimp only [γ₂]; field_simp [hβ1_ne]
          rw [he1_exp, hw_from_wt, hα1_eq, hγ2_eq, hlam_eq]
          ext p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          field_simp [ha2_c]
        have he2_prop : e₂ = (β₂ * ζ / (a₁ : ℂ)) • (((-r * a₂ : ℝ) : ℂ) • u + (a₁ : ℂ) • wtilde) := by
          have ha1_c : (a₁ : ℂ) ≠ 0 := by exact_mod_cast ha1_ne
          have hα2_eq : α₂ = -β₂ * γ₁ := by
            dsimp only [γ₁]; field_simp [hβ2_ne]
          rw [he2_exp, hw_from_wt, hα2_eq, hγ1_eq, hlam_eq]
          ext p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          push_cast
          field_simp [ha1_c]
        -- Helper: norm squared of linear combination `c • u + d • wtilde`.
        have hlin_normSq : ∀ c d : ℂ,
            vnormSq (c • u + d • wtilde) = Complex.normSq c + Complex.normSq d := by
          intro c d
          have h := vdot_self_eq_vnormSq (c • u + d • wtilde)
          have hwtu : vdot wtilde u = 0 := by rw [← vdot_conj_symm u wtilde, huwt, star_zero]
          have hdot : vdot (c • u + d • wtilde) (c • u + d • wtilde) =
              ((Complex.normSq c + Complex.normSq d : ℝ) : ℂ) := by
            rw [vdot_add_left, vdot_add_right, vdot_add_right]
            simp only [vdot_smul_left, vdot_smul_right, huwt, hwtu, mul_zero, add_zero, zero_add]
            rw [vdot_self_eq_vnormSq, vdot_self_eq_vnormSq, hu1, hwt1]
            simp only [Complex.ofReal_one, mul_one, Complex.ofReal_add, Complex.star_def]
            rw [Complex.mul_conj, Complex.mul_conj]
          have hre := congr_arg Complex.re (h.symm.trans hdot)
          simpa using hre
        have hc1_norm : Complex.normSq (β₁ * ζ / (a₂ : ℂ)) = 1 / n1 ^ 2 := by
          have h1 := he1_1
          rw [he1_prop, vnormSq_smul, hlin_normSq, Complex.normSq_ofReal, Complex.normSq_ofReal] at h1
          have hsum : r * a₁ * (r * a₁) + a₂ * a₂ = n1 ^ 2 := by rw [hn1_sq]; ring
          rw [hsum] at h1
          have hn1sq_ne : n1 ^ 2 ≠ 0 := pow_ne_zero 2 hn1_ne
          field_simp [hn1sq_ne]
          linarith
        have hc2_norm : Complex.normSq (β₂ * ζ / (a₁ : ℂ)) = 1 / n2 ^ 2 := by
          have h2 := he2_1
          rw [he2_prop, vnormSq_smul, hlin_normSq, Complex.normSq_ofReal, Complex.normSq_ofReal] at h2
          have hsum : -r * a₂ * (-r * a₂) + a₁ * a₁ = n2 ^ 2 := by rw [hn2_sq]; ring
          rw [hsum] at h2
          have hn2sq_ne : n2 ^ 2 ≠ 0 := pow_ne_zero 2 hn2_ne
          field_simp [hn2sq_ne]
          linarith
        -- Compute the 3 inner-product norm squares in coordinates `z`.
        have hdot_u : Complex.normSq (vdot u v) = Complex.normSq (star u_vec ⬝ᵥ z) := by
          simp [u_vec, z, dotProduct, Fin.sum_univ_two]
        have hdot_e1 : Complex.normSq (vdot e₁ v) = Complex.normSq (star e1_vec ⬝ᵥ z) := by
          rw [he1_prop, vdot_smul_left, vdot_add_left, vdot_smul_left, vdot_smul_left,
            map_mul, Complex.star_def, Complex.normSq_conj, hc1_norm]
          have hvec : star e1_vec ⬝ᵥ z =
              ((n1⁻¹ : ℝ) : ℂ) * (((r * a₁ : ℝ) : ℂ) * vdot u v + (a₂ : ℂ) * vdot wtilde v) := by
            simp only [e1_vec, z, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
            push_cast
            ring
          rw [hvec, map_mul, Complex.normSq_ofReal]
          simp only [Complex.conj_ofReal]
          field_simp [hn1_ne]
        have hdot_e2 : Complex.normSq (vdot e₂ v) = Complex.normSq (star e2_vec ⬝ᵥ z) := by
          rw [he2_prop, vdot_smul_left, vdot_add_left, vdot_smul_left, vdot_smul_left,
            map_mul, Complex.star_def, Complex.normSq_conj, hc2_norm]
          have hvec : star e2_vec ⬝ᵥ z =
              ((n2⁻¹ : ℝ) : ℂ) * (((-r * a₂ : ℝ) : ℂ) * vdot u v + (a₁ : ℂ) * vdot wtilde v) := by
            simp only [e2_vec, z, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
            push_cast
            ring
          rw [hvec, map_mul, Complex.normSq_ofReal]
          simp only [Complex.conj_ofReal]
          field_simp [hn2_ne]
        have hv_norm : vnormSq v = Complex.normSq (z 0) + Complex.normSq (z 1) := by
          conv_lhs => rw [hv_exp]
          simpa [z] using hlin_normSq (vdot u v) (vdot wtilde v)
        -- Apply the exact `2 × 2` Loewner PSD matrix theorem!
        have hMpsd := (rank2_grassmann_loewner_matrix ha_sum hr0 hr1 ha1_ne ha2_ne).2.2
        have hpsd_z := hMpsd.re_dotProduct_nonneg z
        have hquad_M : (star z ⬝ᵥ
            (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
              (Matrix.vecMulVec e1_vec (star e1_vec) +
               Matrix.vecMulVec e2_vec (star e2_vec) +
               Matrix.vecMulVec u_vec (star u_vec))) *ᵥ z)).re =
            2 * (Complex.normSq (z 0) + Complex.normSq (z 1)) -
            (Complex.normSq (star e1_vec ⬝ᵥ z) + Complex.normSq (star e2_vec ⬝ᵥ z) +
              Complex.normSq (star u_vec ⬝ᵥ z)) := by
          have hvecMul : ∀ x : Fin 2 → ℂ,
              (star z ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ z)).re =
                Complex.normSq (star x ⬝ᵥ z) := by
            intro x
            have h1 : star z ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ z) =
                (star z ⬝ᵥ x) * (star x ⬝ᵥ z) := by
              simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
              ring
            have hconj : star z ⬝ᵥ x = star (star x ⬝ᵥ z) := by
              simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul',
                star_star]
              ring
            rw [h1, hconj, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          have hI : (star z ⬝ᵥ (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ z)).re =
              2 * (Complex.normSq (z 0) + Complex.normSq (z 1)) := by
            simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
              Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def]
            have : (starRingEnd ℂ) (z 0) * (2 * z 0) + (starRingEnd ℂ) (z 1) * (2 * z 1) =
                2 * (z 0 * (starRingEnd ℂ) (z 0) + z 1 * (starRingEnd ℂ) (z 1)) := by ring
            rw [this, Complex.mul_conj, Complex.mul_conj]
            norm_cast
          simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
            Complex.sub_re, Complex.add_re, hI, hvecMul]
        rw [RCLike.re_eq_complex_re, hquad_M] at hpsd_z
        rw [hdot_e1, hdot_e2, hdot_u, hv_norm]
        linarith
  refine ⟨hquad, fun b hbW hbon => ?_⟩
  intro pe1 pe2 pu
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Matrix.vecMulVec pe1 (star pe1) + Matrix.vecMulVec pe2 (star pe2) +
        Matrix.vecMulVec pu (star pu))
  have hHerm : M.IsHermitian := by
    have hrank1 : ∀ x : Fin 2 → ℂ, (Matrix.vecMulVec x (star x)).IsHermitian := by
      intro x
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have h2I : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    exact h2I.sub (((hrank1 pe1).add (hrank1 pe2)).add (hrank1 pu))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z => ?_
  have him : (star z ⬝ᵥ M *ᵥ z).im = 0 := hHerm.im_star_dotProduct_mulVec_self z
  let v : BlockIdx q a Y → ℂ := z 0 • b 0 + z 1 • b 1
  have hvW : v ∈ W := W.add_mem (W.smul_mem _ (hbW 0)) (W.smul_mem _ (hbW 1))
  have hv_norm : vnormSq v = Complex.normSq (z 0) + Complex.normSq (z 1) := by
    have h := vdot_self_eq_vnormSq v
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hdot : vdot v v = ((Complex.normSq (z 0) + Complex.normSq (z 1) : ℝ) : ℂ) := by
      dsimp only [v]
      rw [vdot_add_left, vdot_add_right, vdot_add_right]
      simp only [vdot_smul_left, vdot_smul_right, hbon, ↓reduceIte, h01, h10, mul_one, mul_zero,
        add_zero, zero_add, Complex.ofReal_add, Complex.star_def]
      rw [Complex.mul_conj, Complex.mul_conj]
    have hre := congr_arg Complex.re (h.symm.trans hdot)
    simpa using hre
  have hproj : ∀ x ∈ W, star (fun m => vdot (b m) x) ⬝ᵥ z = vdot x v := by
    intro x hxW
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hx_exp : x = vdot (b 0) x • b 0 + vdot (b 1) x • b 1 :=
      orthonormal_pair_expand hW (hbW 0) (hbW 1)
        (by have := congr_arg Complex.re ((vdot_self_eq_vnormSq (b 0)).symm.trans (hbon 0 0)); simpa using this)
        (by have := congr_arg Complex.re ((vdot_self_eq_vnormSq (b 1)).symm.trans (hbon 1 1)); simpa using this)
        (by simpa [h01] using hbon 0 1) hxW
    conv_rhs => rw [hx_exp]
    dsimp only [v]
    rw [vdot_add_left, vdot_add_right, vdot_add_right]
    simp only [vdot_smul_left, vdot_smul_right, hbon, ↓reduceIte, h01, h10, mul_one, mul_zero,
      add_zero, zero_add, dotProduct, Fin.sum_univ_two, Pi.star_apply]
    ring
  have hquad_M : (star z ⬝ᵥ M *ᵥ z).re =
      2 * vnormSq v -
      (Complex.normSq (vdot e₁ v) + Complex.normSq (vdot e₂ v) + Complex.normSq (vdot u v)) := by
    have hvecMul : ∀ x : Fin 2 → ℂ,
        (star z ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ z)).re = Complex.normSq (star x ⬝ᵥ z) := by
      intro x
      have h1 : star z ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ z) =
          (star z ⬝ᵥ x) * (star x ⬝ᵥ z) := by
        simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
        ring
      have hconj : star z ⬝ᵥ x = star (star x ⬝ᵥ z) := by
        simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul', star_star]
        ring
      rw [h1, hconj, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have hI : (star z ⬝ᵥ (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ z)).re =
        2 * (Complex.normSq (z 0) + Complex.normSq (z 1)) := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
        Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def]
      have : (starRingEnd ℂ) (z 0) * (2 * z 0) + (starRingEnd ℂ) (z 1) * (2 * z 1) =
          2 * (z 0 * (starRingEnd ℂ) (z 0) + z 1 * (starRingEnd ℂ) (z 1)) := by ring
      rw [this, Complex.mul_conj, Complex.mul_conj]
      norm_cast
    dsimp only [M]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Complex.sub_re, Complex.add_re, hI, hvecMul]
    rw [← hv_norm, hproj e₁ he1W, hproj e₂ he2W, hproj u huW]
  have hre : 0 ≤ (star z ⬝ᵥ M *ᵥ z).re := by
    rw [hquad_M]
    linarith [hquad v hvW]
  exact (Complex.le_def).mpr ⟨hre, him.symm⟩

/-! ### Negative-Penalty Subspace Compression Functional & Complete `dim W ≤ 2` Closure -/

/-- Canonical orthonormal basis of a submodule `V ⊆ (ι → ℂ)` extracted via `EuclideanSpace`. -/
noncomputable def subBasis {ι : Type*} [Fintype ι] (V : Submodule ℂ (ι → ℂ)) :
    Fin (Module.finrank ℂ ↥V) → (ι → ℂ) :=
  let eL : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let eV : Submodule ℂ (EuclideanSpace ℂ ι) := V.map eL.symm.toLinearMap
  let hfr : Module.finrank ℂ ↥eV = Module.finrank ℂ ↥V :=
    (eL.symm.submoduleMap V).symm.finrank_eq
  let b := stdOrthonormalBasis ℂ ↥eV
  fun m => (b (Fin.cast hfr.symm m)).1.ofLp

lemma subBasis_mem {ι : Type*} [Fintype ι] (V : Submodule ℂ (ι → ℂ))
    (m : Fin (Module.finrank ℂ ↥V)) : subBasis V m ∈ V := by
  dsimp only [subBasis]
  let eL : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let eV : Submodule ℂ (EuclideanSpace ℂ ι) := V.map eL.symm.toLinearMap
  let hfr : Module.finrank ℂ ↥eV = Module.finrank ℂ ↥V :=
    (eL.symm.submoduleMap V).symm.finrank_eq
  have hm := (stdOrthonormalBasis ℂ ↥eV (Fin.cast hfr.symm m)).2
  rcases Submodule.mem_map.mp hm with ⟨v, hv, hveq⟩
  change ((stdOrthonormalBasis ℂ ↥eV (Fin.cast hfr.symm m)).1).ofLp ∈ V
  rw [← hveq]
  exact hv

lemma subBasis_orthonormal {ι : Type*} [Fintype ι] (V : Submodule ℂ (ι → ℂ))
    (m₁ m₂ : Fin (Module.finrank ℂ ↥V)) :
    vdot (subBasis V m₁) (subBasis V m₂) = if m₁ = m₂ then 1 else 0 := by
  unfold subBasis
  set eL : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  set eV : Submodule ℂ (EuclideanSpace ℂ ι) := V.map eL.symm.toLinearMap
  set hfr : Module.finrank ℂ ↥eV = Module.finrank ℂ ↥V :=
    (eL.symm.submoduleMap V).symm.finrank_eq
  set b := stdOrthonormalBasis ℂ ↥eV
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  have h1 := horth (Fin.cast hfr.symm m₁) (Fin.cast hfr.symm m₂)
  have hinner : @inner ℂ ↥eV _ (b (Fin.cast hfr.symm m₁)) (b (Fin.cast hfr.symm m₂)) =
      vdot (b (Fin.cast hfr.symm m₁)).1.ofLp (b (Fin.cast hfr.symm m₂)).1.ofLp := by
    change @inner ℂ (EuclideanSpace ℂ ι) _ (b (Fin.cast hfr.symm m₁)).1
      (b (Fin.cast hfr.symm m₂)).1 = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner] at h1
  convert h1 using 1
  simp [Fin.ext_iff]

lemma subBasis_repr {ι : Type*} [Fintype ι] (V : Submodule ℂ (ι → ℂ))
    {x : ι → ℂ} (hx : x ∈ V) :
    x = ∑ m : Fin (Module.finrank ℂ ↥V), vdot (subBasis V m) x • subBasis V m := by
  let eL : EuclideanSpace ℂ ι ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ (ι → ℂ)
  let eV : Submodule ℂ (EuclideanSpace ℂ ι) := V.map eL.symm.toLinearMap
  let hfr : Module.finrank ℂ ↥eV = Module.finrank ℂ ↥V :=
    (eL.symm.submoduleMap V).symm.finrank_eq
  let b := stdOrthonormalBasis ℂ ↥eV
  let ex : ↥eV := ⟨eL.symm x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have hrep := b.sum_repr' ex
  have hval := congr_arg (fun z : ↥eV => z.1.ofLp) hrep
  have heq : ∑ k : Fin (Module.finrank ℂ ↥eV),
      (@inner ℂ ↥eV _ (b k) ex • (b k)).1.ofLp =
      ∑ m : Fin (Module.finrank ℂ ↥V), vdot (subBasis V m) x • subBasis V m := by
    let eCast : Fin (Module.finrank ℂ ↥V) ≃ Fin (Module.finrank ℂ ↥eV) :=
      finCongr hfr.symm
    rw [← Equiv.sum_comp eCast]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hinner : @inner ℂ ↥eV _ (b (eCast m)) ex = vdot (subBasis V m) x := by
      change @inner ℂ (EuclideanSpace ℂ ι) _ (b (eCast m)).1 (eL.symm x) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [← hinner]
    rfl
  have hmap_sum : (∑ k : Fin (Module.finrank ℂ ↥eV), @inner ℂ ↥eV _ (b k) ex • b k).1.ofLp =
      ∑ k : Fin (Module.finrank ℂ ↥eV), (@inner ℂ ↥eV _ (b k) ex • b k).1.ofLp := by
    simp
  rw [hmap_sum, heq] at hval
  exact hval.symm

/-- Compression matrix `B|_V` of `B` onto the canonical orthonormal basis of `V`. -/
noncomputable def subspaceMat {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ)
    (V : Submodule ℂ (ι → ℂ)) :
    Matrix (Fin (Module.finrank ℂ ↥V)) (Fin (Module.finrank ℂ ↥V)) ℂ :=
  fun i j => vdot (subBasis V i) (B *ᵥ subBasis V j)

lemma subspaceMat_isHermitian {ι : Type*} [Fintype ι] {B : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (V : Submodule ℂ (ι → ℂ)) :
    (subspaceMat B V).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, subspaceMat]
  rw [vdot_conj_symm]
  unfold vdot
  have hstar : star (B *ᵥ subBasis V i) = star (subBasis V i) ᵥ* B := by
    ext p
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun r _ => ?_
    have hBij : star (B p r) = B r p := by
      have := congr_fun (congr_fun hB.eq r) p
      simpa [Matrix.conjTranspose_apply] using this
    rw [hBij, mul_comm]
  rw [hstar, Matrix.dotProduct_mulVec]

/-- Subspace spectral trace `F(V) = tr_V f(B|_V)` for Hermitian `B` and `f : ℝ → ℝ`. -/
noncomputable def subspaceTrace {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (V : Submodule ℂ (ι → ℂ)) : ℝ :=
  ∑ k : Fin (Module.finrank ℂ ↥V), f ((subspaceMat_isHermitian hB V).eigenvalues k)

/-- Negative-penalty subspace compression functional `F(W, B, f; S) = tr_{W ∩ ℋ_S} f(B|_{W ∩ ℋ_S})`. -/
noncomputable def subspacePhi {q a : ℕ} {Y : Type*} [Fintype Y] (f : ℝ → ℝ)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (W : Submodule ℂ (BlockIdx q a Y → ℂ)) (S : Finset (BlockIdx q a Y)) : ℝ :=
  subspaceTrace f hB (W ⊓ coordSubspace S)

/-- Eigenvector `k` of `B|_V` lifted back to `V ⊆ (ι → ℂ)`. -/
noncomputable def subEvec {ι : Type*} [Fintype ι] {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (V : Submodule ℂ (ι → ℂ)) (k : Fin (Module.finrank ℂ ↥V)) : ι → ℂ :=
  let U := (subspaceMat_isHermitian hB V).eigenvectorUnitary
  ∑ m : Fin (Module.finrank ℂ ↥V), (U : Matrix _ _ ℂ) m k • subBasis V m

lemma subEvec_mem {ι : Type*} [Fintype ι] {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (V : Submodule ℂ (ι → ℂ)) (k : Fin (Module.finrank ℂ ↥V)) :
    subEvec hB V k ∈ V :=
  V.sum_mem fun m _ => V.smul_mem _ (subBasis_mem V m)

lemma subEvec_orthonormal {ι : Type*} [Fintype ι] {B : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (V : Submodule ℂ (ι → ℂ)) (k₁ k₂ : Fin (Module.finrank ℂ ↥V)) :
    vdot (subEvec hB V k₁) (subEvec hB V k₂) = if k₁ = k₂ then 1 else 0 := by
  let hMV := subspaceMat_isHermitian hB V
  let U : Matrix (Fin (Module.finrank ℂ ↥V)) (Fin (Module.finrank ℂ ↥V)) ℂ :=
    (hMV.eigenvectorUnitary : Matrix _ _ ℂ)
  change vdot (∑ m₁, U m₁ k₁ • subBasis V m₁) (∑ m₂, U m₂ k₂ • subBasis V m₂) = _
  rw [vdot_sum_left]
  have h1 : ∀ m₁, vdot (U m₁ k₁ • subBasis V m₁) (∑ m₂, U m₂ k₂ • subBasis V m₂) =
      star (U m₁ k₁) * U m₁ k₂ := by
    intro m₁
    rw [vdot_sum_right]
    have hterm : ∀ m₂, vdot (U m₁ k₁ • subBasis V m₁) (U m₂ k₂ • subBasis V m₂) =
        if m₂ = m₁ then star (U m₁ k₁) * U m₁ k₂ else 0 := by
      intro m₂
      rw [vdot_smul_left, vdot_smul_right, subBasis_orthonormal V m₁ m₂]
      by_cases h : m₂ = m₁
      · subst h; simp
      · have h' : m₁ ≠ m₂ := Ne.symm h
        simp [h, h']
    simp_rw [hterm]
    simp
  simp_rw [h1]
  have hUU : (Uᴴ * U) k₁ k₂ = if k₁ = k₂ then 1 else 0 := by
    have h : Uᴴ * U = 1 := Unitary.coe_star_mul_self hMV.eigenvectorUnitary
    rw [h, Matrix.one_apply]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hUU

/-- Spectral Jensen on a subspace `V`: for any unit vector `x ∈ V`,
    `f(Re ⟨x, Bx⟩) ≤ ∑_k |⟨e_k, x⟩|² f(λ_k)`. -/
lemma subspace_jensen_unit {ι : Type*} [Fintype ι] {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (V : Submodule ℂ (ι → ℂ))
    {x : ι → ℂ} (hxV : x ∈ V) (hx1 : vnormSq x = 1) :
    f ((vdot x (B *ᵥ x)).re) ≤
      ∑ k : Fin (Module.finrank ℂ ↥V),
        Complex.normSq (vdot (subEvec hB V k) x) *
          f ((subspaceMat_isHermitian hB V).eigenvalues k) := by
  let c : Fin (Module.finrank ℂ ↥V) → ℂ := fun m => vdot (subBasis V m) x
  have hx_rep : x = ∑ m, c m • subBasis V m := subBasis_repr V hxV
  have hc_norm : ∑ m, Complex.normSq (c m) = 1 := by
    have h1 := vdot_self_eq_vnormSq x
    have h2 : vdot x x = ∑ m, (Complex.normSq (c m) : ℂ) := by
      conv_lhs => rw [hx_rep]
      rw [vdot_sum_left]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [vdot_sum_right]
      have hterm : ∀ m₂, vdot (c m₁ • subBasis V m₁) (c m₂ • subBasis V m₂) =
          if m₂ = m₁ then (Complex.normSq (c m₁) : ℂ) else 0 := by
        intro m₂
        rw [vdot_smul_left, vdot_smul_right, subBasis_orthonormal V m₁ m₂]
        by_cases h : m₂ = m₁
        · subst h; simp only [↓reduceIte, mul_one, Complex.star_def]; rw [mul_comm, Complex.mul_conj]
        · simp [h, Ne.symm h]
      simp_rw [hterm]; simp
    have hre := congr_arg Complex.re (h1.symm.trans h2)
    rw [hx1, Complex.ofReal_re, Complex.re_sum] at hre
    simpa using hre.symm
  have hquad_eq : vdot x (B *ᵥ x) = star c ⬝ᵥ (subspaceMat B V *ᵥ c) := by
    conv_lhs => rw [hx_rep]
    have hBx : B *ᵥ (∑ m, c m • subBasis V m) = ∑ m, c m • (B *ᵥ subBasis V m) := by
      ext p
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [Finset.sum_comm]
    rw [hBx, vdot_sum_left]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [vdot_sum_right]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [vdot_smul_left, vdot_smul_right]
    simp only [subspaceMat]
    ring
  have hU_coord : ∀ k, (((subspaceMat_isHermitian hB V).eigenvectorUnitary : Matrix _ _ ℂ)ᴴ *ᵥ c) k =
      vdot (subEvec hB V k) x := by
    intro k
    unfold subEvec
    rw [vdot_sum_left]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [vdot_smul_left]
  rw [hquad_eq]
  have hj := jensen_unitVec_hermFunc hf (subspaceMat_isHermitian hB V) hc_norm
  rw [quadForm_re_hermFunc f (subspaceMat_isHermitian hB V) c] at hj
  simpa [hU_coord] using hj

lemma subspaceTrace_bot {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    subspaceTrace f hB (⊥ : Submodule ℂ (ι → ℂ)) = 0 := by
  unfold subspaceTrace
  have h0 : Module.finrank ℂ ↥(⊥ : Submodule ℂ (ι → ℂ)) = 0 := finrank_bot ℂ _
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := k.isLt
  omega

lemma subspaceTrace_finrank_one {ι : Type*} [Fintype ι] (f : ℝ → ℝ)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {V : Submodule ℂ (ι → ℂ)}
    (hV : Module.finrank ℂ ↥V = 1) {u : ι → ℂ} (huV : u ∈ V) (hu1 : vnormSq u = 1) :
    subspaceTrace f hB V = f ((vdot u (B *ᵥ u)).re) := by
  let hM := subspaceMat_isHermitian hB V
  let i0 : Fin (Module.finrank ℂ ↥V) := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin (Module.finrank ℂ ↥V))) = {i0} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, i0]
    omega
  unfold subspaceTrace
  rw [huniv, Finset.sum_singleton]
  -- For a `1 × 1` Hermitian matrix, its sole eigenvalue equals its `(0, 0)` entry's real part.
  have heig : hM.eigenvalues i0 = (subspaceMat B V i0 i0).re := by
    have htr := hM.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag_apply, huniv, Finset.sum_singleton] at htr
    have hre := congr_arg Complex.re htr
    simpa [RCLike.ofReal_eq_complex_ofReal] using hre.symm
  -- Since `dim V = 1`, `u = c • subBasis V i0` with `|c|² = 1`.
  have hu_rep := subBasis_repr V huV
  rw [huniv, Finset.sum_singleton] at hu_rep
  let c : ℂ := vdot (subBasis V i0) u
  have hc_norm : Complex.normSq c = 1 := by
    have h1 := hu1
    rw [hu_rep, vnormSq_smul] at h1
    have hb1 : vnormSq (subBasis V i0) = 1 := by
      have := congr_arg Complex.re
        ((vdot_self_eq_vnormSq (subBasis V i0)).symm.trans (subBasis_orthonormal V i0 i0))
      simpa using this
    rw [hb1, mul_one] at h1
    exact h1
  have hquad : vdot u (B *ᵥ u) = subspaceMat B V i0 i0 := by
    conv_lhs => rw [hu_rep]
    have hBu : B *ᵥ (c • subBasis V i0) = c • (B *ᵥ subBasis V i0) := Matrix.mulVec_smul B c _
    rw [hBu, vdot_smul_left, vdot_smul_right, ← mul_assoc, Complex.star_def,
      mul_comm (starRingEnd ℂ c) c, Complex.mul_conj, hc_norm, Complex.ofReal_one, one_mul]
    rfl
  rw [heig, hquad]

lemma subspaceTrace_nonneg {ι : Type*} [Fintype ι] {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (V : Submodule ℂ (ι → ℂ)) :
    0 ≤ subspaceTrace f hB V :=
  Finset.sum_nonneg fun _ _ => hf0 _

/-- Orthogonal pinching inequality on subspaces: if `V₁, V₂ ≤ V` are orthogonal (`V₁ ⊥ V₂`),
    then `F(V₁) + F(V₂) ≤ F(V)` for every nonnegative convex `f`. -/
lemma subspaceTrace_orth_pinch {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ t, 0 ≤ f t)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {V₁ V₂ V : Submodule ℂ (ι → ℂ)}
    (h1 : V₁ ≤ V) (h2 : V₂ ≤ V) (horth : ∀ x ∈ V₁, ∀ y ∈ V₂, vdot x y = 0) :
    subspaceTrace f hB V₁ + subspaceTrace f hB V₂ ≤ subspaceTrace f hB V := by
  -- For each eigenvector `e₁ m` of `B|_{V₁}`, `f(λ₁ m) = f(Re ⟨e₁ m, B e₁ m⟩) ≤ ∑_k |⟨e_k, e₁ m⟩|² f(λ_k)`.
  have heig_quad : ∀ (U : Submodule ℂ (ι → ℂ)) (m : Fin (Module.finrank ℂ ↥U)),
      (vdot (subEvec hB U m) (B *ᵥ subEvec hB U m)).re =
        (subspaceMat_isHermitian hB U).eigenvalues m := by
    intro U m
    let hMU := subspaceMat_isHermitian hB U
    let P : Matrix (Fin (Module.finrank ℂ ↥U)) (Fin (Module.finrank ℂ ↥U)) ℂ :=
      (hMU.eigenvectorUnitary : Matrix _ _ ℂ)
    have h1 : vdot (subEvec hB U m) (B *ᵥ subEvec hB U m) =
        star (fun i => P i m) ⬝ᵥ (subspaceMat B U *ᵥ (fun i => P i m)) := by
      unfold subEvec
      have hBx : B *ᵥ (∑ j, P j m • subBasis U j) = ∑ j, P j m • (B *ᵥ subBasis U j) := by
        ext p
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
        rw [Finset.sum_comm]
      rw [hBx, vdot_sum_left]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [vdot_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [vdot_smul_left, vdot_smul_right]
      simp only [subspaceMat]
      ring
    rw [h1]
    have hspec := hMU.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    have hPP : Pᴴ * P = 1 := Unitary.coe_star_mul_self hMU.eigenvectorUnitary
    have hcol : subspaceMat B U * P = P * Matrix.diagonal (RCLike.ofReal ∘ hMU.eigenvalues) := by
      calc
        subspaceMat B U * P = P * Matrix.diagonal (RCLike.ofReal ∘ hMU.eigenvalues) * (Pᴴ * P) := by
          conv_lhs => rw [hspec]
          simp only [P, Matrix.mul_assoc]
        _ = P * Matrix.diagonal (RCLike.ofReal ∘ hMU.eigenvalues) := by rw [hPP, Matrix.mul_one]
    have hmul : subspaceMat B U *ᵥ (fun i => P i m) =
        ((hMU.eigenvalues m : ℝ) : ℂ) • (fun i => P i m) := by
      ext i
      have hi := congr_fun (congr_fun hcol i) m
      rw [Matrix.mul_diagonal] at hi
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, RCLike.ofReal_eq_complex_ofReal,
        mul_comm] using hi
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hnorm1 : star (fun i => P i m) ⬝ᵥ (fun i => P i m) = 1 := by
      have h := congr_fun (congr_fun hPP m) m
      simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply] using h
    rw [hnorm1, mul_one, Complex.ofReal_re]
  have hle1 : subspaceTrace f hB V₁ ≤
      ∑ m : Fin (Module.finrank ℂ ↥V₁), ∑ k : Fin (Module.finrank ℂ ↥V),
        Complex.normSq (vdot (subEvec hB V k) (subEvec hB V₁ m)) *
          f ((subspaceMat_isHermitian hB V).eigenvalues k) := by
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← heig_quad V₁ m]
    have hunit : vnormSq (subEvec hB V₁ m) = 1 := by
      have := congr_arg Complex.re
        ((vdot_self_eq_vnormSq (subEvec hB V₁ m)).symm.trans (subEvec_orthonormal hB V₁ m m))
      simpa using this
    exact subspace_jensen_unit hf hB V (h1 (subEvec_mem hB V₁ m)) hunit
  have hle2 : subspaceTrace f hB V₂ ≤
      ∑ m : Fin (Module.finrank ℂ ↥V₂), ∑ k : Fin (Module.finrank ℂ ↥V),
        Complex.normSq (vdot (subEvec hB V k) (subEvec hB V₂ m)) *
          f ((subspaceMat_isHermitian hB V).eigenvalues k) := by
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← heig_quad V₂ m]
    have hunit : vnormSq (subEvec hB V₂ m) = 1 := by
      have := congr_arg Complex.re
        ((vdot_self_eq_vnormSq (subEvec hB V₂ m)).symm.trans (subEvec_orthonormal hB V₂ m m))
      simpa using this
    exact subspace_jensen_unit hf hB V (h2 (subEvec_mem hB V₂ m)) hunit
  -- Combine the orthonormal families `subEvec V₁` and `subEvec V₂` via Bessel's inequality!
  let Wfam : (Fin (Module.finrank ℂ ↥V₁) ⊕ Fin (Module.finrank ℂ ↥V₂)) → (ι → ℂ) :=
    Sum.elim (subEvec hB V₁) (subEvec hB V₂)
  have hWfam_on : ∀ a b, vdot (Wfam a) (Wfam b) = if a = b then 1 else 0 := by
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simpa [Wfam] using subEvec_orthonormal hB V₁ i j
      | inr j =>
        simp only [Wfam, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        exact horth _ (subEvec_mem hB V₁ i) _ (subEvec_mem hB V₂ j)
    | inr i =>
      cases b with
      | inl j =>
        simp only [Wfam, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        rw [← vdot_conj_symm, horth _ (subEvec_mem hB V₁ j) _ (subEvec_mem hB V₂ i), star_zero]
      | inr j => simpa [Wfam] using subEvec_orthonormal hB V₂ i j
  have hsum_le :
      (∑ m : Fin (Module.finrank ℂ ↥V₁), ∑ k : Fin (Module.finrank ℂ ↥V),
        Complex.normSq (vdot (subEvec hB V k) (subEvec hB V₁ m)) *
          f ((subspaceMat_isHermitian hB V).eigenvalues k)) +
      (∑ m : Fin (Module.finrank ℂ ↥V₂), ∑ k : Fin (Module.finrank ℂ ↥V),
        Complex.normSq (vdot (subEvec hB V k) (subEvec hB V₂ m)) *
          f ((subspaceMat_isHermitian hB V).eigenvalues k)) ≤
      subspaceTrace f hB V := by
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    have hbess := bessel_ineq_orthonormal hWfam_on (subEvec hB V k)
    rw [Fintype.sum_sum_type] at hbess
    have hsym1 : ∀ m, Complex.normSq (vdot (subEvec hB V k) (subEvec hB V₁ m)) =
        Complex.normSq (vdot (subEvec hB V₁ m) (subEvec hB V k)) := by
      intro m
      rw [← vdot_conj_symm (subEvec hB V₁ m) (subEvec hB V k), Complex.star_def,
        Complex.normSq_conj]
    have hsym2 : ∀ m, Complex.normSq (vdot (subEvec hB V k) (subEvec hB V₂ m)) =
        Complex.normSq (vdot (subEvec hB V₂ m) (subEvec hB V k)) := by
      intro m
      rw [← vdot_conj_symm (subEvec hB V₂ m) (subEvec hB V k), Complex.star_def,
        Complex.normSq_conj]
    simp_rw [hsym1, hsym2]
    have hnormk : vnormSq (subEvec hB V k) = 1 := by
      have := congr_arg Complex.re
        ((vdot_self_eq_vnormSq (subEvec hB V k)).symm.trans (subEvec_orthonormal hB V k k))
      simpa using this
    rw [hnormk] at hbess
    calc
      ((∑ m, Complex.normSq (vdot (subEvec hB V₁ m) (subEvec hB V k))) +
       (∑ m, Complex.normSq (vdot (subEvec hB V₂ m) (subEvec hB V k)))) *
          f ((subspaceMat_isHermitian hB V).eigenvalues k)
          ≤ 1 * f ((subspaceMat_isHermitian hB V).eigenvalues k) :=
        mul_le_mul_of_nonneg_right hbess (hf0 _)
      _ = f ((subspaceMat_isHermitian hB V).eigenvalues k) := one_mul _
  linarith

lemma subspaceTrace_mono {ι : Type*} [Fintype ι] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ t, 0 ≤ f t)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {V₁ V₂ : Submodule ℂ (ι → ℂ)}
    (h12 : V₁ ≤ V₂) :
    subspaceTrace f hB V₁ ≤ subspaceTrace f hB V₂ := by
  have h := subspaceTrace_orth_pinch hf hf0 hB h12 bot_le
    (fun _ _ _ hy => by rw [Submodule.mem_bot] at hy; subst hy; simp [vdot])
  rw [subspaceTrace_bot] at h
  linarith

/-- **Complete `dim W ≤ 2` Closure Killing Carbon #5's `Z*` (`Neon #1 Thm 1.2(3)`):**
    For every `q ≥ 2`, arbitrary block dimension `a ≥ 1`, finite core `Y`, complex Hermitian `B`,
    every subspace `W ⊆ ℋ_U ⊕ ℋ_Y` with `dim_ℂ W ≤ 2`, and every nonnegative convex `f : ℝ → ℝ`,
    `Esym^(f)(B|_W) ≤ 0` unconditionally. -/
theorem rank2_Esym_nonpos {q a : ℕ} {Y : Type*} [Fintype Y] (hq : 2 ≤ q)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ t, 0 ≤ f t)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    {W : Submodule ℂ (BlockIdx q a Y → ℂ)} (hW : Module.finrank ℂ ↥W ≤ 2) :
    Esym q a (subspacePhi f hB W) ≤ 0 := by
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hW_UY : W ⊓ coordSubspace (setUY q a Y) = W := by
    ext v
    simp [coordSubspace, setUY]
  -- Helper: `W_U` and `W_Y` are orthogonal!
  have horth_UY : ∀ x ∈ W ⊓ coordSubspace (setU q a Y),
      ∀ y ∈ W ⊓ coordSubspace (setY q a Y), vdot x y = 0 := by
    intro x hx y hy
    simp only [vdot, dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    cases p with
    | inl ka => simp [hy.2 (Sum.inl ka) (by simp [setY])]
    | inr y0 => simp [hx.2 (Sum.inr y0) (by simp [setU])]
  have hUY_pinch : subspacePhi f hB W (setU q a Y) + subspacePhi f hB W (setY q a Y) ≤
      subspacePhi f hB W (setUY q a Y) := by
    unfold subspacePhi
    rw [hW_UY]
    exact subspaceTrace_orth_pinch hf hf0 hB inf_le_left inf_le_left horth_UY
  have hU_le_UY : subspacePhi f hB W (setU q a Y) ≤ subspacePhi f hB W (setUY q a Y) := by
    unfold subspacePhi
    rw [hW_UY]
    exact subspaceTrace_mono hf hf0 hB inf_le_left
  -- Case split on `dim W ∈ {0, 1, 2}`.
  have hcases : Module.finrank ℂ ↥W = 0 ∨ Module.finrank ℂ ↥W = 1 ∨ Module.finrank ℂ ↥W = 2 := by
    omega
  rcases hcases with hW0 | hW1 | hW2
  · -- Case A0: `dim W = 0`, so `W = ⊥`.
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
    have hall0 : ∀ S, subspacePhi f hB W S = 0 := by
      intro S
      unfold subspacePhi
      rw [hWbot, bot_inf_eq, subspaceTrace_bot]
    unfold Esym
    simp [hall0]
  · -- Case A1: `dim W = 1`: `W = span(v)`, so `F(S) = f(⟨v, Bv⟩) * d(S)` and `Esym(d) ≤ 0`!
    have hv_ex : ∃ v ∈ W, vnormSq v = 1 := by
      have hne : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hW1; omega
      obtain ⟨v0, hv0W, hv0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hpos : 0 < vnormSq v0 :=
        lt_of_le_of_ne (vnormSq_nonneg v0) (Ne.symm (mt (vnormSq_eq_zero_iff v0).mp hv0ne))
      let s : ℝ := Real.sqrt (vnormSq v0)
      have hspos : 0 < s := Real.sqrt_pos.mpr hpos
      refine ⟨((s⁻¹ : ℝ) : ℂ) • v0, W.smul_mem _ hv0W, ?_⟩
      rw [vnormSq_smul, Complex.normSq_ofReal]
      have hssq : s ^ 2 = vnormSq v0 := Real.sq_sqrt (le_of_lt hpos)
      rw [← hssq]
      field_simp [ne_of_gt hspos]
    obtain ⟨v, hvW, hv1⟩ := hv_ex
    let c : ℝ := f ((vdot v (B *ᵥ v)).re)
    have hc0 : 0 ≤ c := hf0 _
    have hF_eq : ∀ S, subspacePhi f hB W S = c * subspaceDim q a W S := by
      intro S
      have hle : Module.finrank ℂ ↥(W ⊓ coordSubspace S) ≤ 1 := by
        calc
          Module.finrank ℂ ↥(W ⊓ coordSubspace S) ≤ Module.finrank ℂ ↥W :=
            Submodule.finrank_mono inf_le_left
          _ = 1 := hW1
      have h01 : Module.finrank ℂ ↥(W ⊓ coordSubspace S) = 0 ∨
          Module.finrank ℂ ↥(W ⊓ coordSubspace S) = 1 := by omega
      rcases h01 with h0 | h1
      · have hbot : W ⊓ coordSubspace S = ⊥ := Submodule.finrank_eq_zero.mp h0
        unfold subspacePhi subspaceDim
        rw [hbot, subspaceTrace_bot, finrank_bot]
        simp
      · have heq : W ⊓ coordSubspace S = W :=
          Submodule.eq_of_le_of_finrank_eq inf_le_left (h1.trans hW1.symm)
        unfold subspacePhi subspaceDim
        rw [heq, hW1, subspaceTrace_finrank_one f hB hW1 hvW hv1]
        simp [c]
    have hEsym_eq : Esym q a (subspacePhi f hB W) = c * Esym q a (subspaceDim q a W) := by
      unfold Esym
      simp_rw [hF_eq, ← Finset.mul_sum]
      ring
    rw [hEsym_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hc0 (subspace_dim_Esym_nonpos (by omega) W)
  · -- Case B & C: `dim W = 2`.
    let WY := W ⊓ coordSubspace (setY q a Y)
    have hWY_le : Module.finrank ℂ ↥WY ≤ 2 :=
      (Submodule.finrank_mono inf_le_left).trans_eq hW2
    have hWY_cases : Module.finrank ℂ ↥WY = 2 ∨ Module.finrank ℂ ↥WY = 1 ∨
        Module.finrank ℂ ↥WY = 0 := by omega
    rcases hWY_cases with hWY2 | hWY1 | hWY0
    · -- Case B2: `dim W_Y = 2`, so `W = W_Y ⊆ ℋ_Y`.
      have hW_eq_WY : W = WY := (Submodule.eq_of_le_of_finrank_eq inf_le_left (hWY2.trans hW2.symm)).symm
      have hWY_sub : ∀ S, setY q a Y ⊆ S → W ⊓ coordSubspace S = W := by
        intro S hYS
        refine le_antisymm inf_le_left (le_inf le_rfl ?_)
        rw [hW_eq_WY]
        exact inf_le_right.trans (coordSubspace_mono hYS)
      have hY_local : ∀ i, setY q a Y ⊆ setLocal q a Y i := fun i x hx => by
        cases x with | inl _ => simp [setY] at hx | inr _ => simp [setLocal]
      have hY_Ej : ∀ j, setY q a Y ⊆ setEj q a Y j := fun j x hx => by
        cases x with | inl _ => simp [setY] at hx | inr _ => simp [setEj]
      have hWU_bot : W ⊓ coordSubspace (setU q a Y) = ⊥ := by
        rw [hW_eq_WY, eq_bot_iff]
        intro x hx
        ext p
        cases p with
        | inl ka => exact hx.1.2 (Sum.inl ka) (by simp [setY])
        | inr y => exact hx.2 (Sum.inr y) (by simp [setU])
      unfold Esym subspacePhi
      simp_rw [hWY_sub _ (hY_local _), hWY_sub _ (hY_Ej _), hW_UY, hWU_bot, subspaceTrace_bot]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
      push_cast
      have hval : ((q : ℝ) / ((q : ℝ) + 1)) * (((q : ℝ) + 1) * subspaceTrace f hB W) -
          (1 / ((q : ℝ) + 1)) * (((q : ℝ) + 1) * subspaceTrace f hB W) -
          ((q : ℝ) - 1) * subspaceTrace f hB W = 0 := by
        field_simp [ne_of_gt hgpos]; ring
      linarith
    · -- Case B1: `dim W_Y = 1`.
      -- At most one `i` can have `W_{{i}∪Y} = W` (since `∑ (d({i}∪Y) - 1) ≤ d(U∪Y) - 1 = 1`!).
      have hY_local : ∀ i, setY q a Y ⊆ setLocal q a Y i := fun i x hx => by
        cases x with | inl _ => simp [setY] at hx | inr _ => simp [setLocal]
      have hY_Ej : ∀ j, setY q a Y ⊆ setEj q a Y j := fun j x hx => by
        cases x with | inl _ => simp [setY] at hx | inr _ => simp [setEj]
      have hloc_dich : ∀ i, W ⊓ coordSubspace (setLocal q a Y i) = WY ∨
          W ⊓ coordSubspace (setLocal q a Y i) = W := by
        intro i
        have hlo : Module.finrank ℂ ↥WY ≤ Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) :=
          Submodule.finrank_mono (inf_le_inf_left W (coordSubspace_mono (hY_local i)))
        have hhi : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) ≤ Module.finrank ℂ ↥W :=
          Submodule.finrank_mono inf_le_left
        have h12 : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) = 1 ∨
            Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) = 2 := by omega
        rcases h12 with h1 | h2
        · left
          exact (Submodule.eq_of_le_of_finrank_eq
            (inf_le_inf_left W (coordSubspace_mono (hY_local i))) (hWY1.trans h1.symm)).symm
        · right
          exact Submodule.eq_of_le_of_finrank_eq inf_le_left (h2.trans hW2.symm)
      by_cases hex : ∃ i0 : Fin (q + 1), W ⊓ coordSubspace (setLocal q a Y i0) = W
      · obtain ⟨i0, hi0⟩ := hex
        -- Uniqueness of `i0`: if `i ≠ i0` also had `W_{{i}∪Y} = W`, then `W ⊆ ℋ_{{i}∪Y} ∩ ℋ_{{i0}∪Y} = ℋ_Y`,
        -- contradicting `dim W_Y = 1 < 2 = dim W`!
        have huniq : ∀ i : Fin (q + 1), i ≠ i0 → W ⊓ coordSubspace (setLocal q a Y i) = WY := by
          intro i hii0
          rcases hloc_dich i with hWY_eq | hW_eq
          · exact hWY_eq
          · exfalso
            have hW_le_WY : W ≤ WY := by
              refine le_inf le_rfl (fun v hv p hp => ?_)
              cases p with
              | inr y => exact False.elim (hp (by simp [setY]))
              | inl ka =>
                rcases ka with ⟨k, α⟩
                by_cases hk : k = i0
                · subst hk
                  have hv_i : v ∈ coordSubspace (setLocal q a Y i) := (hW_eq ▸ hv).2
                  exact hv_i (Sum.inl (k, α)) (by simp [setLocal, Ne.symm hii0])
                · have hv_i0 : v ∈ coordSubspace (setLocal q a Y i0) := (hi0 ▸ hv).2
                  exact hv_i0 (Sum.inl (k, α)) (by simp [setLocal, hk])
            have := Submodule.finrank_mono hW_le_WY
            omega
        have hEj_ne : ∀ j : Fin (q + 1), j ≠ i0 → W ⊓ coordSubspace (setEj q a Y j) = W := by
          intro j hji0
          refine le_antisymm inf_le_left (le_inf le_rfl ?_)
          have hsub : setLocal q a Y i0 ⊆ setEj q a Y j := fun x hx => by
            cases x with
            | inl ka =>
              simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_true_eq] at hx
              simp [setEj, hx, Ne.symm hji0]
            | inr _ => simp [setEj]
          intro v hv
          exact coordSubspace_mono hsub ((hi0 ▸ hv).2)
        have hEj_i0 : subspacePhi f hB W (setY q a Y) ≤ subspacePhi f hB W (setEj q a Y i0) :=
          subspaceTrace_mono hf hf0 hB (inf_le_inf_left W (coordSubspace_mono (hY_Ej i0)))
        have hsum_loc : ∑ i : Fin (q + 1), subspacePhi f hB W (setLocal q a Y i) =
            subspaceTrace f hB W + (q : ℝ) * subspaceTrace f hB WY := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hrest : ∑ i ∈ Finset.univ.erase i0, subspacePhi f hB W (setLocal q a Y i) =
              ∑ _i ∈ Finset.univ.erase i0, subspaceTrace f hB WY :=
            Finset.sum_congr rfl fun i hi => by
              unfold subspacePhi; rw [huniq i (Finset.ne_of_mem_erase hi)]
          rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          unfold subspacePhi
          rw [hi0]
        have hsum_Ej : (q : ℝ) * subspaceTrace f hB W + subspaceTrace f hB WY ≤
            ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hrest : ∑ j ∈ Finset.univ.erase i0, subspacePhi f hB W (setEj q a Y j) =
              ∑ _j ∈ Finset.univ.erase i0, subspaceTrace f hB W :=
            Finset.sum_congr rfl fun j hj => by
              unfold subspacePhi; rw [hEj_ne j (Finset.ne_of_mem_erase hj)]
          rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          have hEj_i0' : subspaceTrace f hB WY ≤ subspacePhi f hB W (setEj q a Y i0) := hEj_i0
          linarith [hEj_i0']
        unfold Esym
        rw [hsum_loc]
        have hUY_eq : subspacePhi f hB W (setUY q a Y) = subspaceTrace f hB W := by
          unfold subspacePhi; rw [hW_UY]
        have h1 : ((q : ℝ) / ((q : ℝ) + 1)) * (subspaceTrace f hB W + (q : ℝ) * subspaceTrace f hB WY) -
            (1 / ((q : ℝ) + 1)) * ((q : ℝ) * subspaceTrace f hB W + subspaceTrace f hB WY) =
            ((q : ℝ) - 1) * subspaceTrace f hB WY := by
          field_simp [ne_of_gt hgpos]; ring
        have h2 : (1 / ((q : ℝ) + 1)) * ((q : ℝ) * subspaceTrace f hB W + subspaceTrace f hB WY) ≤
            (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) :=
          mul_le_mul_of_nonneg_left hsum_Ej (by positivity)
        have h3 : subspaceTrace f hB WY ≤
            subspacePhi f hB W (setUY q a Y) - subspacePhi f hB W (setU q a Y) := by
          change subspacePhi f hB W (setY q a Y) ≤ _; linarith [hUY_pinch]
        have h4 : ((q : ℝ) - 1) * subspaceTrace f hB WY ≤
            ((q : ℝ) - 1) * (subspacePhi f hB W (setUY q a Y) - subspacePhi f hB W (setU q a Y)) :=
          mul_le_mul_of_nonneg_left h3 hq1
        linarith only [h1, h2, h4]
      · -- No `i` has `W_{{i}∪Y} = W`, so every `W_{{i}∪Y} = WY`.
        push Not at hex
        have hall_WY : ∀ i : Fin (q + 1), W ⊓ coordSubspace (setLocal q a Y i) = WY := fun i =>
          (hloc_dich i).resolve_right (hex i)
        have hEj_ge : ∀ j : Fin (q + 1), subspaceTrace f hB WY ≤ subspacePhi f hB W (setEj q a Y j) :=
          fun j => subspaceTrace_mono hf hf0 hB (inf_le_inf_left W (coordSubspace_mono (hY_Ej j)))
        have hsum_loc : ∑ i : Fin (q + 1), subspacePhi f hB W (setLocal q a Y i) =
            ((q : ℝ) + 1) * subspaceTrace f hB WY := by
          have : ∀ i, subspacePhi f hB W (setLocal q a Y i) = subspaceTrace f hB WY := fun i => by
            unfold subspacePhi; rw [hall_WY i]
          simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
        have hsum_Ej : ((q : ℝ) + 1) * subspaceTrace f hB WY ≤
            ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) := by
          calc
            ((q : ℝ) + 1) * subspaceTrace f hB WY
                = ∑ _j : Fin (q + 1), subspaceTrace f hB WY := by
                    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) :=
                    Finset.sum_le_sum fun j _ => hEj_ge j
        unfold Esym
        rw [hsum_loc]
        have h1 : ((q : ℝ) / ((q : ℝ) + 1)) * (((q : ℝ) + 1) * subspaceTrace f hB WY) -
            (1 / ((q : ℝ) + 1)) * (((q : ℝ) + 1) * subspaceTrace f hB WY) =
            ((q : ℝ) - 1) * subspaceTrace f hB WY := by
          field_simp [ne_of_gt hgpos]
        have h2 : (1 / ((q : ℝ) + 1)) * (((q : ℝ) + 1) * subspaceTrace f hB WY) ≤
            (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) :=
          mul_le_mul_of_nonneg_left hsum_Ej (by positivity)
        have h3 : subspaceTrace f hB WY ≤
            subspacePhi f hB W (setUY q a Y) - subspacePhi f hB W (setU q a Y) := by
          change subspacePhi f hB W (setY q a Y) ≤ _; linarith [hUY_pinch]
        have h4 : ((q : ℝ) - 1) * subspaceTrace f hB WY ≤
            ((q : ℝ) - 1) * (subspacePhi f hB W (setUY q a Y) - subspacePhi f hB W (setU q a Y)) :=
          mul_le_mul_of_nonneg_left h3 hq1
        linarith only [h1, h2, h4]
    · -- Case C: `dim W = 2` and `W_Y = ⊥`!
      have hWY_bot : WY = ⊥ := Submodule.finrank_eq_zero.mp hWY0
      -- Let `S_pos := {i : Fin (q + 1) | W ⊓ H_{{i}∪Y} ≠ ⊥}`.
      let Spos : Finset (Fin (q + 1)) :=
        Finset.univ.filter fun i => W ⊓ coordSubspace (setLocal q a Y i) ≠ ⊥
      -- Bound `∑ i, finrank(W ⊓ H_{{i}∪Y}) ≤ 2` using `projULin`!
      have hsum_dim_le2 : ∑ i : Fin (q + 1),
          Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) ≤ 2 := by
        -- From `subspaceDim_Ej_ge`? Even better: `∑_{i ∈ univ} finrank(M i) ≤ finrank(map projULin W) ≤ 2`!
        let M : Fin (q + 1) → Submodule ℂ (Fin (q + 1) × Fin a → ℂ) :=
          fun i => Submodule.map (projULin q a Y) (W ⊓ coordSubspace (setLocal q a Y i))
        have hY_local : ∀ i, setY q a Y ⊆ setLocal q a Y i := fun i x hx => by
          cases x with | inl _ => simp [setY] at hx | inr _ => simp [setLocal]
        have hfr_eq : ∀ i, Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) =
            Module.finrank ℂ ↥(M i) := by
          intro i
          rw [finrank_inf_eq_map_projU_add_Y q a W (hY_local i)]
          change Module.finrank ℂ ↥(M i) + Module.finrank ℂ ↥WY = Module.finrank ℂ ↥(M i)
          rw [hWY0, add_zero]
        have hM_supp : ∀ i (v : Fin (q + 1) × Fin a → ℂ), v ∈ M i → ∀ k α, k ≠ i → v (k, α) = 0 := by
          intro i v hv k α hki
          rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
          exact hw.2 (Sum.inl (k, α)) (by simp [setLocal, hki])
        have hzero_sup : ∀ (b : Fin (q + 1)) (s : Finset (Fin (q + 1))), b ∉ s →
            ∀ w ∈ s.sup M, ∀ α, w (b, α) = 0 := by
          intro b s
          induction s using Finset.induction_on with
          | empty =>
            intro _ w hw α
            simp only [Finset.sup_empty, Submodule.mem_bot] at hw; subst hw; rfl
          | insert c s' _ ihs' =>
            intro hb w hw α
            have hbc : b ≠ c := fun h => hb (h ▸ Finset.mem_insert_self c s')
            have hb' : b ∉ s' := fun h => hb (Finset.mem_insert_of_mem h)
            rw [Finset.sup_insert, Submodule.mem_sup] at hw
            rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
            simp [hM_supp c w₁ hw₁ b α hbc, ihs' hb' w₂ hw₂ α]
        have hsum_sup : ∀ s : Finset (Fin (q + 1)),
            ∑ i ∈ s, Module.finrank ℂ ↥(M i) = Module.finrank ℂ ↥(s.sup M) := by
          intro s
          induction s using Finset.induction_on with
          | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
          | insert b s hb ih =>
            rw [Finset.sum_insert hb, Finset.sup_insert, ih]
            have hdisj : Disjoint (M b) (s.sup M) := by
              rw [Submodule.disjoint_def]
              intro v hvb hvs
              ext ⟨k, α⟩
              by_cases hkb : k = b
              · subst hkb; exact hzero_sup k s hb v hvs α
              · exact hM_supp b v hvb k α hkb
            rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero]
        simp_rw [hfr_eq]
        rw [hsum_sup]
        have hle_map : Finset.univ.sup M ≤ Submodule.map (projULin q a Y) W :=
          Finset.sup_le fun i _ => Submodule.map_mono inf_le_left
        have hmap_le : Module.finrank ℂ ↥(Submodule.map (projULin q a Y) W) ≤ 2 := by
          have hrn := finrank_inf_eq_map_projU_add_Y q a W (Finset.subset_univ (setY q a Y))
          change Module.finrank ℂ ↥(W ⊓ coordSubspace (setUY q a Y)) =
            Module.finrank ℂ ↥(Submodule.map (projULin q a Y) (W ⊓ coordSubspace (setUY q a Y))) +
            Module.finrank ℂ ↥WY at hrn
          rw [hW_UY, hW2, hWY0, add_zero] at hrn
          omega
        exact (Submodule.finrank_mono hle_map).trans hmap_le
      have hcard_le2 : Spos.card ≤ 2 := by
        have hge : Spos.card ≤ ∑ i ∈ Spos,
            Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) := by
          calc
            Spos.card = ∑ _i ∈ Spos, 1 := by simp
            _ ≤ ∑ i ∈ Spos, Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hne : W ⊓ coordSubspace (setLocal q a Y i) ≠ ⊥ := by
                simpa [Spos] using hi
              have hpos : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)) ≠ 0 :=
                mt Submodule.finrank_eq_zero.mp hne
              omega
        exact hge.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ Spos)).trans hsum_dim_le2)
      -- Split on `Spos.card ≤ 1` vs `Spos.card = 2`!
      by_cases hcard1 : Spos.card ≤ 1
      · -- At most one `i0` has nonzero `W ⊓ H_{{i0}∪Y}`.
        by_cases hcard0 : Spos.card = 0
        · have hall0 : ∀ i, subspacePhi f hB W (setLocal q a Y i) = 0 := by
            intro i
            have hi : i ∉ Spos := by rw [Finset.card_eq_zero.mp hcard0]; simp
            have hbot : W ⊓ coordSubspace (setLocal q a Y i) = ⊥ := by
              by_contra hne; exact hi (by simp [Spos, hne])
            unfold subspacePhi; rw [hbot, subspaceTrace_bot]
          have hEj0 : ∀ j, 0 ≤ subspacePhi f hB W (setEj q a Y j) := fun j =>
            subspaceTrace_nonneg hf0 hB _
          unfold Esym
          simp_rw [hall0]
          simp only [Finset.sum_const_zero, mul_zero]
          have hsumEj : 0 ≤ ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) :=
            Finset.sum_nonneg fun j _ => hEj0 j
          have h1 : 0 ≤ (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) :=
            mul_nonneg (by positivity) hsumEj
          have h2 : 0 ≤ ((q : ℝ) - 1) * (subspacePhi f hB W (setUY q a Y) - subspacePhi f hB W (setU q a Y)) :=
            mul_nonneg hq1 (sub_nonneg.mpr hU_le_UY)
          linarith only [h1, h2]
        · have hcard_eq1 : Spos.card = 1 := by omega
          obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp hcard_eq1
          have hother0 : ∀ i, i ≠ i0 → subspacePhi f hB W (setLocal q a Y i) = 0 := by
            intro i hii0
            have hi : i ∉ Spos := by rw [hi0_eq]; simp [hii0]
            have hbot : W ⊓ coordSubspace (setLocal q a Y i) = ⊥ := by
              by_contra hne; exact hi (by simp [Spos, hne])
            unfold subspacePhi; rw [hbot, subspaceTrace_bot]
          have hsum_loc : ∑ i : Fin (q + 1), subspacePhi f hB W (setLocal q a Y i) =
              subspacePhi f hB W (setLocal q a Y i0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hrest : ∑ i ∈ Finset.univ.erase i0, subspacePhi f hB W (setLocal q a Y i) = 0 :=
              Finset.sum_eq_zero fun i hi => hother0 i (Finset.ne_of_mem_erase hi)
            rw [hrest, add_zero]
          have hEj_ge : ∀ j, j ≠ i0 →
              subspacePhi f hB W (setLocal q a Y i0) ≤ subspacePhi f hB W (setEj q a Y j) := by
            intro j hji0
            have hsub : setLocal q a Y i0 ⊆ setEj q a Y j := fun x hx => by
              cases x with
              | inl ka =>
                simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq] at hx
                simp [setEj, hx, Ne.symm hji0]
              | inr _ => simp [setEj]
            exact subspaceTrace_mono hf hf0 hB (inf_le_inf_left W (coordSubspace_mono hsub))
          have hsum_Ej : (q : ℝ) * subspacePhi f hB W (setLocal q a Y i0) ≤
              ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have h0 : 0 ≤ subspacePhi f hB W (setEj q a Y i0) := subspaceTrace_nonneg hf0 hB _
            have hrest : (q : ℝ) * subspacePhi f hB W (setLocal q a Y i0) ≤
                ∑ j ∈ Finset.univ.erase i0, subspacePhi f hB W (setEj q a Y j) := by
              calc
                (q : ℝ) * subspacePhi f hB W (setLocal q a Y i0)
                    = ∑ _j ∈ Finset.univ.erase i0, subspacePhi f hB W (setLocal q a Y i0) := by
                        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
                _ ≤ ∑ j ∈ Finset.univ.erase i0, subspacePhi f hB W (setEj q a Y j) :=
                        Finset.sum_le_sum fun j hj => hEj_ge j (Finset.ne_of_mem_erase hj)
            linarith
          unfold Esym
          rw [hsum_loc]
          have hterm : ((q : ℝ) / ((q : ℝ) + 1)) * subspacePhi f hB W (setLocal q a Y i0) ≤
              (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) := by
            rw [show ((q : ℝ) / ((q : ℝ) + 1)) * subspacePhi f hB W (setLocal q a Y i0) =
                (1 / ((q : ℝ) + 1)) * ((q : ℝ) * subspacePhi f hB W (setLocal q a Y i0)) by ring]
            exact mul_le_mul_of_nonneg_left hsum_Ej (by positivity)
          have h2 : 0 ≤ ((q : ℝ) - 1) * (subspacePhi f hB W (setUY q a Y) - subspacePhi f hB W (setU q a Y)) :=
            mul_nonneg hq1 (sub_nonneg.mpr hU_le_UY)
          linarith only [hterm, h2]
      · -- Exact 2-block case (`Spos = {i₁, i₂}` with `i₁ ≠ i₂`, each of dimension 1)!
        have hcard_eq2 : Spos.card = 2 := by omega
        obtain ⟨i₁, i₂, hi12, hSpos_eq⟩ := Finset.card_eq_two.mp hcard_eq2
        have hdim_i1 : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₁)) = 1 := by
          have hi1_mem : i₁ ∈ Spos := by rw [hSpos_eq]; simp
          have hi2_mem : i₂ ∈ Spos := by rw [hSpos_eq]; simp
          have h1pos : 1 ≤ Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₁)) := by
            have hne : W ⊓ coordSubspace (setLocal q a Y i₁) ≠ ⊥ := by simpa [Spos] using hi1_mem
            have : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₁)) ≠ 0 :=
              mt Submodule.finrank_eq_zero.mp hne
            omega
          have h2pos : 1 ≤ Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₂)) := by
            have hne : W ⊓ coordSubspace (setLocal q a Y i₂) ≠ ⊥ := by simpa [Spos] using hi2_mem
            have : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₂)) ≠ 0 :=
              mt Submodule.finrank_eq_zero.mp hne
            omega
          have hpair : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₁)) +
              Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₂)) ≤ 2 := by
            have hsub := Finset.sum_le_sum_of_subset (f := fun i =>
              Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)))
              (Finset.subset_univ ({i₁, i₂} : Finset (Fin (q + 1))))
            rw [Finset.sum_pair hi12] at hsub
            exact hsub.trans hsum_dim_le2
          omega
        have hdim_i2 : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₂)) = 1 := by
          have hi2_mem : i₂ ∈ Spos := by rw [hSpos_eq]; simp
          have h2pos : 1 ≤ Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₂)) := by
            have hne : W ⊓ coordSubspace (setLocal q a Y i₂) ≠ ⊥ := by simpa [Spos] using hi2_mem
            have : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₂)) ≠ 0 :=
              mt Submodule.finrank_eq_zero.mp hne
            omega
          have hpair : Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₁)) +
              Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i₂)) ≤ 2 := by
            have hsub := Finset.sum_le_sum_of_subset (f := fun i =>
              Module.finrank ℂ ↥(W ⊓ coordSubspace (setLocal q a Y i)))
              (Finset.subset_univ ({i₁, i₂} : Finset (Fin (q + 1))))
            rw [Finset.sum_pair hi12] at hsub
            exact hsub.trans hsum_dim_le2
          omega
        -- Pick unit vectors `e₁ ∈ W ∩ H_{{i₁}∪Y}` and `e₂ ∈ W ∩ H_{{i₂}∪Y}`.
        have hex_unit : ∀ (V : Submodule ℂ (BlockIdx q a Y → ℂ)), Module.finrank ℂ ↥V = 1 →
            ∃ e ∈ V, vnormSq e = 1 := by
          intro V hV1
          have hne : V ≠ ⊥ := fun h => by rw [h, finrank_bot] at hV1; omega
          obtain ⟨v0, hv0V, hv0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          have hpos : 0 < vnormSq v0 :=
            lt_of_le_of_ne (vnormSq_nonneg v0) (Ne.symm (mt (vnormSq_eq_zero_iff v0).mp hv0ne))
          let s : ℝ := Real.sqrt (vnormSq v0)
          have hspos : 0 < s := Real.sqrt_pos.mpr hpos
          refine ⟨((s⁻¹ : ℝ) : ℂ) • v0, V.smul_mem _ hv0V, ?_⟩
          rw [vnormSq_smul, Complex.normSq_ofReal]
          have hssq : s ^ 2 = vnormSq v0 := Real.sq_sqrt (le_of_lt hpos)
          rw [← hssq]
          field_simp [ne_of_gt hspos]
        obtain ⟨e₁, he1_mem, he1_1⟩ := hex_unit _ hdim_i1
        obtain ⟨e₂, he2_mem, he2_1⟩ := hex_unit _ hdim_i2
        -- Notice `W_{{i₁}∪Y} ⊓ W_{{i₂}∪Y} ≤ W_Y = ⊥`, so `W_{{i₁}∪Y} ⊔ W_{{i₂}∪Y} = W`!
        have hdisj12 : Disjoint (W ⊓ coordSubspace (setLocal q a Y i₁))
            (W ⊓ coordSubspace (setLocal q a Y i₂)) := by
          rw [Submodule.disjoint_def]
          intro x hx1 hx2
          have hxY : x ∈ WY := by
            refine ⟨hx1.1, fun p hp => ?_⟩
            cases p with
            | inr y => exact False.elim (hp (by simp [setY]))
            | inl ka =>
              rcases ka with ⟨k, α⟩
              by_cases hk : k = i₁
              · subst hk; exact hx2.2 (Sum.inl (k, α)) (by simp [setLocal, hi12])
              · exact hx1.2 (Sum.inl (k, α)) (by simp [setLocal, hk])
          rwa [hWY_bot, Submodule.mem_bot] at hxY
        have hsup_eq_W : (W ⊓ coordSubspace (setLocal q a Y i₁)) ⊔
            (W ⊓ coordSubspace (setLocal q a Y i₂)) = W := by
          refine Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left) ?_
          have hfr := Submodule.finrank_sup_add_finrank_inf_eq
            (W ⊓ coordSubspace (setLocal q a Y i₁)) (W ⊓ coordSubspace (setLocal q a Y i₂))
          rw [hdisj12.eq_bot, finrank_bot, add_zero, hdim_i1, hdim_i2] at hfr
          omega
        -- Therefore `W ⊓ H_{E_j} = W` for every `j ∉ {i₁, i₂}` (`q - 1` indices),
        -- `W ⊓ H_{E_{i₁}} ≥ W_{{i₂}∪Y}`, and `W ⊓ H_{E_{i₂}} ≥ W_{{i₁}∪Y}`!
        have hEj_other : ∀ j : Fin (q + 1), j ≠ i₁ → j ≠ i₂ →
            W ⊓ coordSubspace (setEj q a Y j) = W := by
          intro j hj1 hj2
          refine le_antisymm inf_le_left ?_
          conv_lhs => rw [← hsup_eq_W]
          refine sup_le ?_ ?_
          · exact inf_le_inf_left W (coordSubspace_mono (fun x hx => by
              cases x with
              | inl ka =>
                simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq] at hx
                simp [setEj, hx, Ne.symm hj1]
              | inr _ => simp [setEj]))
          · exact inf_le_inf_left W (coordSubspace_mono (fun x hx => by
              cases x with
              | inl ka =>
                simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq] at hx
                simp [setEj, hx, Ne.symm hj2]
              | inr _ => simp [setEj]))
        have hEj_i1 : subspacePhi f hB W (setLocal q a Y i₂) ≤
            subspacePhi f hB W (setEj q a Y i₁) :=
          subspaceTrace_mono hf hf0 hB (inf_le_inf_left W (coordSubspace_mono (fun x hx => by
            cases x with
            | inl ka =>
              simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_true_eq] at hx
              simp [setEj, hx, Ne.symm hi12]
            | inr _ => simp [setEj])))
        have hEj_i2 : subspacePhi f hB W (setLocal q a Y i₁) ≤
            subspacePhi f hB W (setEj q a Y i₂) :=
          subspaceTrace_mono hf hf0 hB (inf_le_inf_left W (coordSubspace_mono (fun x hx => by
            cases x with
            | inl ka =>
              simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and,
                decide_eq_true_eq] at hx
              simp [setEj, hx, hi12]
            | inr _ => simp [setEj])))
        have hsum_loc : ∑ i : Fin (q + 1), subspacePhi f hB W (setLocal q a Y i) =
            subspacePhi f hB W (setLocal q a Y i₁) + subspacePhi f hB W (setLocal q a Y i₂) := by
          have hsub : ∑ i : Fin (q + 1), subspacePhi f hB W (setLocal q a Y i) =
              ∑ i ∈ Spos, subspacePhi f hB W (setLocal q a Y i) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Spos) fun i _ hi => ?_
            have hbot : W ⊓ coordSubspace (setLocal q a Y i) = ⊥ := by
              by_contra hne; exact hi (by simp [Spos, hne])
            unfold subspacePhi; rw [hbot, subspaceTrace_bot]
          rw [hsub, hSpos_eq, Finset.sum_pair hi12]
        have hsum_Ej : subspacePhi f hB W (setLocal q a Y i₁) +
            subspacePhi f hB W (setLocal q a Y i₂) +
            ((q : ℝ) - 1) * subspaceTrace f hB W ≤
            ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) := by
          have hpair_sub : ({i₁, i₂} : Finset (Fin (q + 1))) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hpair_sub, Finset.sum_pair hi12]
          have hsdiff : ∑ j ∈ Finset.univ \ {i₁, i₂}, subspacePhi f hB W (setEj q a Y j) =
              ((q : ℝ) - 1) * subspaceTrace f hB W := by
            have h1 : ∑ j ∈ Finset.univ \ {i₁, i₂}, subspacePhi f hB W (setEj q a Y j) =
                ∑ _j ∈ Finset.univ \ {i₁, i₂}, subspaceTrace f hB W :=
              Finset.sum_congr rfl fun j hj => by
                simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or] at hj
                unfold subspacePhi; rw [hEj_other j hj.1 hj.2]
            rw [h1, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              Fintype.card_fin, Finset.card_pair hi12, nsmul_eq_mul]
            have hcard_cast : (((q + 1) - 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              have hq' : 1 ≤ q := by omega
              rw [show q + 1 - 2 = q - 1 by omega, Nat.cast_sub hq']
              norm_num
            rw [hcard_cast]
          rw [hsdiff]
          linarith [hEj_i1, hEj_i2]
        -- Reduction (`Neon #1 (1.8)`):
        -- `Esym ≤ ((q - 1) / (q + 1)) * (F(e₁) + F(e₂) - F(W)) - (q - 1) * (F(W) - F(W_U))`.
        have hred : Esym q a (subspacePhi f hB W) ≤
            (((q : ℝ) - 1) / ((q : ℝ) + 1)) *
              (subspacePhi f hB W (setLocal q a Y i₁) +
               subspacePhi f hB W (setLocal q a Y i₂) - subspaceTrace f hB W) -
            ((q : ℝ) - 1) * (subspaceTrace f hB W - subspacePhi f hB W (setU q a Y)) := by
          unfold Esym
          rw [hsum_loc]
          have hUY_eq : subspacePhi f hB W (setUY q a Y) = subspaceTrace f hB W := by
            unfold subspacePhi; rw [hW_UY]
          rw [hUY_eq]
          have hEj_mul : (1 / ((q : ℝ) + 1)) *
              (subspacePhi f hB W (setLocal q a Y i₁) +
               subspacePhi f hB W (setLocal q a Y i₂) +
               ((q : ℝ) - 1) * subspaceTrace f hB W) ≤
              (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), subspacePhi f hB W (setEj q a Y j) :=
            mul_le_mul_of_nonneg_left hsum_Ej (by positivity)
          have halg : ((q : ℝ) / ((q : ℝ) + 1)) *
                (subspacePhi f hB W (setLocal q a Y i₁) + subspacePhi f hB W (setLocal q a Y i₂)) -
              (1 / ((q : ℝ) + 1)) *
                (subspacePhi f hB W (setLocal q a Y i₁) + subspacePhi f hB W (setLocal q a Y i₂) +
                  ((q : ℝ) - 1) * subspaceTrace f hB W) =
              (((q : ℝ) - 1) / ((q : ℝ) + 1)) *
                (subspacePhi f hB W (setLocal q a Y i₁) + subspacePhi f hB W (setLocal q a Y i₂) -
                  subspaceTrace f hB W) := by
            field_simp [ne_of_gt hgpos]; ring
          linarith
        -- Final split on `dim W_U ∈ {0, 1, 2}`!
        let WU := W ⊓ coordSubspace (setU q a Y)
        have hWU_le : Module.finrank ℂ ↥WU ≤ 2 :=
          (Submodule.finrank_mono inf_le_left).trans_eq hW2
        have hWU_cases : Module.finrank ℂ ↥WU = 0 ∨ Module.finrank ℂ ↥WU = 1 ∨
            Module.finrank ℂ ↥WU = 2 := by omega
        rcases hWU_cases with hWU0 | hWU1 | hWU2
        · -- `dim W_U = 0`: `F(W_U) = 0`, and `F(e₁), F(e₂) ≤ F(W)`.
          have hWU_bot : WU = ⊥ := Submodule.finrank_eq_zero.mp hWU0
          have hFU0 : subspacePhi f hB W (setU q a Y) = 0 := by
            unfold subspacePhi; rw [show W ⊓ coordSubspace (setU q a Y) = WU from rfl, hWU_bot,
              subspaceTrace_bot]
          have hFe1 : subspacePhi f hB W (setLocal q a Y i₁) ≤ subspaceTrace f hB W :=
            subspaceTrace_mono hf hf0 hB inf_le_left
          have hFe2 : subspacePhi f hB W (setLocal q a Y i₂) ≤ subspaceTrace f hB W :=
            subspaceTrace_mono hf hf0 hB inf_le_left
          have hFW0 : 0 ≤ subspaceTrace f hB W := subspaceTrace_nonneg hf0 hB W
          have hfrac : ((q : ℝ) - 1) / ((q : ℝ) + 1) ≤ (q : ℝ) - 1 := by
            rw [div_le_iff₀ hgpos]; nlinarith
          rw [hFU0, sub_zero] at hred
          have hstep : (((q : ℝ) - 1) / ((q : ℝ) + 1)) *
              (subspacePhi f hB W (setLocal q a Y i₁) +
                subspacePhi f hB W (setLocal q a Y i₂) - subspaceTrace f hB W) ≤
              (((q : ℝ) - 1) / ((q : ℝ) + 1)) * subspaceTrace f hB W :=
            mul_le_mul_of_nonneg_left (by linarith only [hFe1, hFe2]) (by positivity)
          have hstep2 : (((q : ℝ) - 1) / ((q : ℝ) + 1)) * subspaceTrace f hB W ≤
              ((q : ℝ) - 1) * subspaceTrace f hB W :=
            mul_le_mul_of_nonneg_right hfrac hFW0
          linarith only [hred, hstep, hstep2]
        · -- `dim W_U = 1`: THE HEART OF THE PROOF — APPLY `rank2_grassmann_loewner`!
          obtain ⟨u, hu_mem, hu1⟩ := hex_unit WU hWU1
          have hloew := (rank2_grassmann_loewner hW2 hWY_bot hi12
            hu_mem.1 hu_mem.2 hu1 he1_mem.1 he1_mem.2 he1_1 he2_mem.1 he2_mem.2 he2_1).1
          have hFe1_eq : subspacePhi f hB W (setLocal q a Y i₁) = f ((vdot e₁ (B *ᵥ e₁)).re) :=
            subspaceTrace_finrank_one f hB hdim_i1 he1_mem he1_1
          have hFe2_eq : subspacePhi f hB W (setLocal q a Y i₂) = f ((vdot e₂ (B *ᵥ e₂)).re) :=
            subspaceTrace_finrank_one f hB hdim_i2 he2_mem he2_1
          have hFu_eq : subspacePhi f hB W (setU q a Y) = f ((vdot u (B *ᵥ u)).re) :=
            subspaceTrace_finrank_one f hB hWU1 hu_mem hu1
          have hj1 := subspace_jensen_unit hf hB W he1_mem.1 he1_1
          have hj2 := subspace_jensen_unit hf hB W he2_mem.1 he2_1
          have hju := subspace_jensen_unit hf hB W hu_mem.1 hu1
          have hsum3 : subspacePhi f hB W (setLocal q a Y i₁) +
              subspacePhi f hB W (setLocal q a Y i₂) +
              subspacePhi f hB W (setU q a Y) ≤ 2 * subspaceTrace f hB W := by
            rw [hFe1_eq, hFe2_eq, hFu_eq]
            calc
              f ((vdot e₁ (B *ᵥ e₁)).re) + f ((vdot e₂ (B *ᵥ e₂)).re) + f ((vdot u (B *ᵥ u)).re)
                  ≤ (∑ k : Fin (Module.finrank ℂ ↥W),
                        Complex.normSq (vdot (subEvec hB W k) e₁) *
                          f ((subspaceMat_isHermitian hB W).eigenvalues k)) +
                    (∑ k : Fin (Module.finrank ℂ ↥W),
                        Complex.normSq (vdot (subEvec hB W k) e₂) *
                          f ((subspaceMat_isHermitian hB W).eigenvalues k)) +
                    (∑ k : Fin (Module.finrank ℂ ↥W),
                        Complex.normSq (vdot (subEvec hB W k) u) *
                          f ((subspaceMat_isHermitian hB W).eigenvalues k)) := by linarith
              _ = ∑ k : Fin (Module.finrank ℂ ↥W),
                    (Complex.normSq (vdot e₁ (subEvec hB W k)) +
                     Complex.normSq (vdot e₂ (subEvec hB W k)) +
                     Complex.normSq (vdot u (subEvec hB W k))) *
                      f ((subspaceMat_isHermitian hB W).eigenvalues k) := by
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    have hs : ∀ x : BlockIdx q a Y → ℂ,
                        Complex.normSq (vdot (subEvec hB W k) x) =
                          Complex.normSq (vdot x (subEvec hB W k)) := fun x => by
                      rw [← vdot_conj_symm x (subEvec hB W k), Complex.star_def,
                        Complex.normSq_conj]
                    rw [hs e₁, hs e₂, hs u]
                    ring
              _ ≤ ∑ k : Fin (Module.finrank ℂ ↥W),
                    2 * f ((subspaceMat_isHermitian hB W).eigenvalues k) := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    have hvk1 : vnormSq (subEvec hB W k) = 1 := by
                      have := congr_arg Complex.re
                        ((vdot_self_eq_vnormSq (subEvec hB W k)).symm.trans
                          (subEvec_orthonormal hB W k k))
                      simpa using this
                    have hlk := hloew (subEvec hB W k) (subEvec_mem hB W k)
                    rw [hvk1, mul_one] at hlk
                    exact mul_le_mul_of_nonneg_right hlk (hf0 _)
              _ = 2 * subspaceTrace f hB W := by
                    rw [← Finset.mul_sum]; rfl
          -- Now `F(e₁) + F(e₂) - F(W) ≤ F(W) - F(u)`, and `(q-1)/(q+1) ≤ q - 1`!
          have hdiff_nonneg : 0 ≤ subspaceTrace f hB W - subspacePhi f hB W (setU q a Y) := by
            have : subspacePhi f hB W (setU q a Y) ≤ subspaceTrace f hB W :=
              subspaceTrace_mono hf hf0 hB inf_le_left
            linarith
          have hstep : (((q : ℝ) - 1) / ((q : ℝ) + 1)) *
              (subspacePhi f hB W (setLocal q a Y i₁) +
                subspacePhi f hB W (setLocal q a Y i₂) - subspaceTrace f hB W) ≤
              (((q : ℝ) - 1) / ((q : ℝ) + 1)) *
                (subspaceTrace f hB W - subspacePhi f hB W (setU q a Y)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsum3]) (by positivity)
          have hfrac : ((q : ℝ) - 1) / ((q : ℝ) + 1) ≤ (q : ℝ) - 1 := by
            rw [div_le_iff₀ hgpos]; nlinarith only [hq1, hgpos]
          have hstep2 : (((q : ℝ) - 1) / ((q : ℝ) + 1)) *
              (subspaceTrace f hB W - subspacePhi f hB W (setU q a Y)) ≤
              ((q : ℝ) - 1) * (subspaceTrace f hB W - subspacePhi f hB W (setU q a Y)) :=
            mul_le_mul_of_nonneg_right hfrac hdiff_nonneg
          linarith only [hred, hstep, hstep2]
        · -- `dim W_U = 2`: `W ⊆ ℋ_U`, so `W_{{i₁}∪Y} ⊥ W_{{i₂}∪Y}`, giving `F(e₁) + F(e₂) ≤ F(W)`!
          have hW_eq_WU : W = WU :=
            (Submodule.eq_of_le_of_finrank_eq inf_le_left (hWU2.trans hW2.symm)).symm
          have horth12 : ∀ x ∈ W ⊓ coordSubspace (setLocal q a Y i₁),
              ∀ y ∈ W ⊓ coordSubspace (setLocal q a Y i₂), vdot x y = 0 := by
            intro x hx y hy
            have hxU : x ∈ coordSubspace (setU q a Y) := (hW_eq_WU ▸ hx.1).2
            simp only [vdot, dotProduct, Pi.star_apply]
            refine Finset.sum_eq_zero fun p _ => ?_
            cases p with
            | inr y0 => simp [hxU (Sum.inr y0) (by simp [setU])]
            | inl ka =>
              rcases ka with ⟨k, α⟩
              by_cases hk : k = i₁
              · subst hk; simp [hy.2 (Sum.inl (k, α)) (by simp [setLocal, hi12])]
              · simp [hx.2 (Sum.inl (k, α)) (by simp [setLocal, hk])]
          have hpinch12 : subspacePhi f hB W (setLocal q a Y i₁) +
              subspacePhi f hB W (setLocal q a Y i₂) ≤ subspaceTrace f hB W :=
            subspaceTrace_orth_pinch hf hf0 hB inf_le_left inf_le_left horth12
          have hFU_eq : subspacePhi f hB W (setU q a Y) = subspaceTrace f hB W := by
            unfold subspacePhi
            rw [show W ⊓ coordSubspace (setU q a Y) = W from hW_eq_WU.symm]
          rw [hFU_eq, sub_self, mul_zero, sub_zero] at hred
          have hnonpos : (((q : ℝ) - 1) / ((q : ℝ) + 1)) *
              (subspacePhi f hB W (setLocal q a Y i₁) +
                subspacePhi f hB W (setLocal q a Y i₂) - subspaceTrace f hB W) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          linarith

end Rank2Grassmann

/-! ## Section 4: Unconditional Cubic PSD (`x³`) & Indefinite-Hermitian Quartic (`x⁴`) Tracial SOS -/

section CubicAndQuarticSOS

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-! ### Part 4A: Unconditional Cubic PSD Tracial SOS (`Neon #1 Thm 1.4`) -/

private lemma trace_add_cube {n : Type*} [Fintype n] [DecidableEq n] (X Z : Matrix n n ℂ) :
    ((X + Z) ^ 3).trace =
      (X ^ 3).trace + 3 * (X * X * Z).trace + 3 * (X * Z * Z).trace + (Z ^ 3).trace := by
  have h3 : (X + Z) ^ 3 =
      X ^ 3 + X * X * Z + X * Z * X + Z * X * X + X * Z * Z + Z * X * Z + Z * Z * X + Z ^ 3 := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
    abel
  rw [h3]
  simp only [Matrix.trace_add]
  have h1 : (X * Z * X).trace = (X * X * Z).trace := Matrix.trace_mul_cycle X Z X
  have h2 : (Z * X * X).trace = (X * X * Z).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  have h3' : (Z * X * Z).trace = (X * Z * Z).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  have h4 : (Z * Z * X).trace = (X * Z * Z).trace := Matrix.trace_mul_cycle Z Z X
  rw [h1, h2, h3', h4]
  ring

private lemma trace_sub_cube {n : Type*} [Fintype n] [DecidableEq n] (X Z : Matrix n n ℂ) :
    ((X - Z) ^ 3).trace =
      (X ^ 3).trace - 3 * (X * X * Z).trace + 3 * (X * Z * Z).trace - (Z ^ 3).trace := by
  have h := trace_add_cube X (-Z)
  rw [show X + -Z = X - Z from (sub_eq_add_neg X Z).symm] at h
  rw [h]
  have h1 : (X * X * -Z).trace = -(X * X * Z).trace := by simp [Matrix.trace_neg]
  have h2 : (X * -Z * -Z).trace = (X * Z * Z).trace := by simp
  have h3 : ((-Z) ^ 3).trace = -(Z ^ 3).trace := by
    rw [show (-Z) ^ 3 = -(Z ^ 3) by simp [pow_succ], Matrix.trace_neg]
  rw [h1, h2, h3]
  ring

private lemma trace_mul_add_smul_sq {n : Type*} [Fintype n] (P X Z : Matrix n n ℂ) (c : ℂ) :
    (P * (X + c • Z) * (X + c • Z)).trace =
      (P * X * X).trace + c * ((P * X * Z).trace + (P * Z * X).trace) +
      c ^ 2 * (P * Z * Z).trace := by
  have hexp : P * (X + c • Z) * (X + c • Z) =
      P * X * X + c • (P * X * Z) + c • (P * Z * X) + (c ^ 2) • (P * Z * Z) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_smul, pow_two, Matrix.mul_assoc]
    abel
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

private lemma projMat_setU_eq_sum (q a : ℕ) (Y : Type*) [Fintype Y] [DecidableEq Y] :
    projMat (setU q a Y) = ∑ i : Fin (q + 1), projMat (setBlock q a Y i) := by
  ext x y
  simp only [projMat, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    cases x with
    | inl p =>
      rcases p with ⟨k, α⟩
      simp only [setU, setBlock, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isLeft_inl,
        decide_eq_true_eq]
      symm
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro h; exact False.elim (h (Finset.mem_univ k))
    | inr y0 =>
      simp [setU, setBlock]
  · simp [hxy]

private lemma projMat_setLocal_eq_add (q a : ℕ) (Y : Type*) [Fintype Y] [DecidableEq Y]
    (i : Fin (q + 1)) :
    projMat (setLocal q a Y i) = projMat (setBlock q a Y i) + projMat (setY q a Y) := by
  ext x y
  simp only [projMat, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    cases x with
    | inl p => rcases p with ⟨k, α⟩; by_cases hk : k = i <;> simp [setLocal, setBlock, setY, hk]
    | inr y0 => simp [setLocal, setBlock, setY]
  · simp [hxy]

private lemma projMat_setEj_eq (q a : ℕ) (Y : Type*) [Fintype Y] [DecidableEq Y]
    (j : Fin (q + 1)) :
    projMat (setEj q a Y j) = (projMat (setU q a Y) - projMat (setBlock q a Y j)) + projMat (setY q a Y) := by
  ext x y
  simp only [projMat, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    cases x with
    | inl p => rcases p with ⟨k, α⟩; by_cases hk : k = j <;> simp [setEj, setU, setBlock, setY, hk]
    | inr y0 => simp [setEj, setU, setBlock, setY]
  · simp [hxy]

private lemma projMat_setUY_eq (q a : ℕ) (Y : Type*) [Fintype Y] [DecidableEq Y] :
    projMat (setUY q a Y) = projMat (setU q a Y) + projMat (setY q a Y) := by
  ext x y
  simp only [projMat, Matrix.add_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    cases x with
    | inl _ => simp [setUY, setU, setY]
    | inr _ => simp [setUY, setU, setY]
  · simp [hxy]

private lemma Phi_pow_cube_eq_trace_RPR {n : Type*} [Fintype n] [DecidableEq n]
    {A R : Matrix n n ℂ} (hRsq : R * R = A) (S : Finset n) :
    Phi_pow 3 A S = ((R * projMat S * R) ^ 3).trace := by
  rw [Phi_pow_eq_trace_proj_pow (by decide) A S, ← hRsq]
  let P := projMat S
  have hPP : P * P = P := projMat_mul_self S
  have hL : (P * (R * R) * P) ^ 3 = P * (R * (R * P * R) * (R * P * R) * R * P) := by
    calc
      (P * (R * R) * P) ^ 3
          = (P * R * R * P) * (P * R * R * P) * (P * R * R * P) := by
              simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
      _ = P * R * R * (P * P) * R * R * (P * P) * R * R * P := by
              simp only [Matrix.mul_assoc]
      _ = P * (R * (R * P * R) * (R * P * R) * R * P) := by
              rw [hPP]; simp only [Matrix.mul_assoc]
  have hcyc : (P * (R * (R * P * R) * (R * P * R) * R * P)).trace =
      ((R * P * R) ^ 3).trace := by
    calc
      (P * (R * (R * P * R) * (R * P * R) * R * P)).trace
          = ((R * (R * P * R) * (R * P * R) * R * P) * P).trace := Matrix.trace_mul_comm _ _
      _ = (R * ((R * P * R) * (R * P * R) * R * P)).trace := by
            have : R * (R * P * R) * (R * P * R) * R * P * P =
                R * ((R * P * R) * (R * P * R) * R * P) := by
              simp only [Matrix.mul_assoc, hPP]
            rw [this]
      _ = (((R * P * R) * (R * P * R) * R * P) * R).trace := Matrix.trace_mul_comm _ _
      _ = ((R * P * R) ^ 3).trace := by
            congr 1
            simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  rw [hL, hcyc]

/-- **Exact Cubic PSD Tracial SOS Master Identity (`Neon #1 Thm 1.4` eq. (1.12)):**
    For every `q ≥ 2`, block dimension `a`, finite core `Y`, and PSD matrix `A = R² ⪰ 0`,
    with `T_i = R P_i R`, `T_Y = R P_Y R`, `T_U = ∑ T_i`, `S_i = T_U - T_i`,
    `Esym^(x³)(A)` equals an exact 4-term negative rational tracial sum of squares. -/
theorem Esym_cubic_psd_identity {q a : ℕ} (hq : 2 ≤ q)
    {A R : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hRsq : R * R = A) :
    let g : ℝ := (q : ℝ) + 1
    let T : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
      fun i => R * projMat (setBlock q a Y i) * R
    let TY : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := R * projMat (setY q a Y) * R
    let TU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := R * projMat (setU q a Y) * R
    let S : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun i => TU - T i
    Esym_pow q a 3 A =
      -3 * ((q : ℝ) - 1) * ((4 * (q : ℝ) ^ 2 + 5 * (q : ℝ) + 4) / (4 * g ^ 2)) *
          ((TU * TY * TY).trace).re
      - 3 * ((q : ℝ) - 1) * ((TY * TU * TU).trace).re
      - (9 * (2 * (q : ℝ) - 1) / (4 * g ^ 3)) *
          ∑ i : Fin (q + 1),
            ((S i * (TY + ((2 * g / 3 : ℝ) : ℂ) • T i) *
              (TY + ((2 * g / 3 : ℝ) : ℂ) • T i)).trace).re
      - (9 * (q : ℝ) ^ 2 * ((q : ℝ) - 2) / (4 * g ^ 3)) *
          ∑ i : Fin (q + 1),
            ((T i * (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i) *
              (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i)).trace).re := by
  intro g T TY TU S
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hgpos : (0 : ℝ) < g := by dsimp [g]; positivity
  have hTU_sum : TU = ∑ i : Fin (q + 1), T i := by
    dsimp only [TU, T]
    rw [projMat_setU_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  have hsum_S : ∑ i : Fin (q + 1), S i = ((q : ℝ) : ℂ) • TU := by
    dsimp only [S]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hTU_sum]
    ext x y
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one, Complex.ofReal_natCast]
    ring
  -- Express each of the four `Phi_pow_re 3 A` terms using `T, TY, TU, S`.
  have hPhi_loc : ∀ i : Fin (q + 1),
      Phi_pow_re 3 A (setLocal q a Y i) = (((T i + TY) ^ 3).trace).re := by
    intro i
    unfold Phi_pow_re
    rw [Phi_pow_cube_eq_trace_RPR hRsq, projMat_setLocal_eq_add, Matrix.mul_add, Matrix.add_mul]
  have hPhi_Ej : ∀ j : Fin (q + 1),
      Phi_pow_re 3 A (setEj q a Y j) = (((S j + TY) ^ 3).trace).re := by
    intro j
    unfold Phi_pow_re
    rw [Phi_pow_cube_eq_trace_RPR hRsq, projMat_setEj_eq, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul]
  have hPhi_UY : Phi_pow_re 3 A (setUY q a Y) = (((TU + TY) ^ 3).trace).re := by
    unfold Phi_pow_re
    rw [Phi_pow_cube_eq_trace_RPR hRsq, projMat_setUY_eq, Matrix.mul_add, Matrix.add_mul]
  have hPhi_U : Phi_pow_re 3 A (setU q a Y) = ((TU ^ 3).trace).re := by
    unfold Phi_pow_re
    rw [Phi_pow_cube_eq_trace_RPR hRsq]
  -- Introduce the 7 real basis scalars.
  let cTY3 : ℝ := ((TY ^ 3).trace).re
  let cUYY : ℝ := ((TU * TY * TY).trace).re
  let cYUU : ℝ := ((TY * TU * TU).trace).re
  let cYTi2 : ℝ := ∑ i : Fin (q + 1), ((TY * T i * T i).trace).re
  let cTU3 : ℝ := ((TU ^ 3).trace).re
  let cUTi2 : ℝ := ∑ i : Fin (q + 1), ((TU * T i * T i).trace).re
  let cTi3 : ℝ := ∑ i : Fin (q + 1), ((T i ^ 3).trace).re
  -- Compute every trace sum in terms of these 7 scalars!
  have hsum_loc : ∑ i : Fin (q + 1), Phi_pow_re 3 A (setLocal q a Y i) =
      cTi3 + 3 * cYTi2 + 3 * cUYY + g * cTY3 := by
    simp_rw [hPhi_loc, trace_add_cube, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ i : Fin (q + 1), ((T i * T i * TY).trace).re = cYTi2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.trace_mul_cycle (T i) (T i) TY]
    have h2 : ∑ i : Fin (q + 1), ((T i * TY * TY).trace).re = cUYY := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← hTU_sum]
    rw [h1, h2]
    push_cast [g]; ring
  have hsum_Ej : ∑ j : Fin (q + 1), Phi_pow_re 3 A (setEj q a Y j) =
      ((q : ℝ) - 2) * cTU3 + 3 * cUTi2 - cTi3 +
      3 * ((q : ℝ) - 1) * cYUU + 3 * cYTi2 + 3 * (q : ℝ) * cUYY + g * cTY3 := by
    simp_rw [hPhi_Ej, trace_add_cube, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hS3 : ∑ j : Fin (q + 1), ((S j ^ 3).trace).re =
        ((q : ℝ) - 2) * cTU3 + 3 * cUTi2 - cTi3 := by
      have hterm : ∀ j, ((S j ^ 3).trace).re =
          cTU3 - 3 * ((TU * TU * T j).trace).re + 3 * ((TU * T j * T j).trace).re -
          ((T j ^ 3).trace).re := by
        intro j
        change (((TU - T j) ^ 3).trace).re = _
        rw [trace_sub_cube]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero, cTU3]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hUUT : ∑ j : Fin (q + 1), ((TU * TU * T j).trace).re = cTU3 := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← hTU_sum]
        dsimp only [cTU3]
        have hTU3 : TU * TU * TU = TU ^ 3 := by rw [pow_succ, pow_succ, pow_one]
        rw [hTU3]
      rw [hUUT]
      push_cast; ring
    have hS2Y : ∑ j : Fin (q + 1), ((S j * S j * TY).trace).re =
        ((q : ℝ) - 1) * cYUU + cYTi2 := by
      have hterm : ∀ j, ((S j * S j * TY).trace).re =
          cYUU - ((TY * TU * T j).trace).re - ((TY * T j * TU).trace).re +
            ((TY * T j * T j).trace).re := by
        intro j
        have h1 : (S j * S j * TY).trace = (TY * S j * S j).trace :=
          Matrix.trace_mul_cycle (S j) (S j) TY
        have h2 : TY * (TU - T j) * (TU - T j) =
            TY * TU * TU - TY * TU * T j - TY * T j * TU + TY * T j * T j := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        rw [h1]
        change (TY * (TU - T j) * (TU - T j)).trace.re = _
        rw [h2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
        simp only [Complex.add_re, Complex.sub_re, cYUU]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : ∑ j : Fin (q + 1), ((TY * TU * T j).trace).re = cYUU := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← hTU_sum]
      have h2 : ∑ j : Fin (q + 1), ((TY * T j * TU).trace).re = cYUU := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← hTU_sum]
      rw [h1, h2]
      push_cast; ring
    have hSY2 : ∑ j : Fin (q + 1), ((S j * TY * TY).trace).re = (q : ℝ) * cUYY := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, hsum_S,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul]
      simp [cUYY]
    rw [hS3, hS2Y, hSY2]
    push_cast [g]; ring
  have hUY_sub_U : Phi_pow_re 3 A (setUY q a Y) - Phi_pow_re 3 A (setU q a Y) =
      3 * cYUU + 3 * cUYY + cTY3 := by
    rw [hPhi_UY, hPhi_U, trace_add_cube]
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
    have h1 : (TU * TU * TY).trace = (TY * TU * TU).trace := Matrix.trace_mul_cycle TU TU TY
    rw [h1]
    dsimp only [cYUU, cUYY, cTY3]
    ring
  -- Now expand the two RHS SOS sums in the exact same 7 basis scalars!
  have hRHS1 : ∑ i : Fin (q + 1),
      ((S i * (TY + ((2 * g / 3 : ℝ) : ℂ) • T i) *
        (TY + ((2 * g / 3 : ℝ) : ℂ) • T i)).trace).re =
      (q : ℝ) * cUYY + (4 * g / 3) * (cYUU - cYTi2) + (4 * g ^ 2 / 9) * (cUTi2 - cTi3) := by
    let c : ℝ := 2 * g / 3
    have hterm : ∀ i : Fin (q + 1),
        ((S i * (TY + (c : ℂ) • T i) * (TY + (c : ℂ) • T i)).trace).re =
        ((S i * TY * TY).trace).re +
        c * (((S i * TY * T i).trace).re + ((S i * T i * TY).trace).re) +
        c ^ 2 * ((S i * T i * T i).trace).re := by
      intro i
      rw [trace_mul_add_smul_sq, ← Complex.ofReal_pow]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    change ∑ i : Fin (q + 1), ((S i * (TY + (c : ℂ) • T i) * (TY + (c : ℂ) • T i)).trace).re = _
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ i : Fin (q + 1), ((S i * TY * TY).trace).re = (q : ℝ) * cUYY := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, hsum_S,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul]
      simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, cUYY]
    have hB1 : ∑ i : Fin (q + 1), ((S i * TY * T i).trace).re = cYUU - cYTi2 := by
      have hi : ∀ i, ((S i * TY * T i).trace).re =
          ((TY * T i * TU).trace).re - ((TY * T i * T i).trace).re := by
        intro i
        have h1 : (S i * TY * T i).trace = (TY * T i * S i).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
        rw [h1]
        change (TY * T i * (TU - T i)).trace.re = _
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      simp_rw [hi, Finset.sum_sub_distrib]
      have hU : ∑ i : Fin (q + 1), ((TY * T i * TU).trace).re = cYUU := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← hTU_sum]
      rw [hU]
    have hB2 : ∑ i : Fin (q + 1), ((S i * T i * TY).trace).re = cYUU - cYTi2 := by
      have hi : ∀ i, ((S i * T i * TY).trace).re =
          ((TY * TU * T i).trace).re - ((TY * T i * T i).trace).re := by
        intro i
        have h1 : (S i * T i * TY).trace = (TY * S i * T i).trace :=
          Matrix.trace_mul_cycle (S i) (T i) TY
        rw [h1]
        change (TY * (TU - T i) * T i).trace.re = _
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      simp_rw [hi, Finset.sum_sub_distrib]
      have hU : ∑ i : Fin (q + 1), ((TY * TU * T i).trace).re = cYUU := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← hTU_sum]
      rw [hU]
    have hC : ∑ i : Fin (q + 1), ((S i * T i * T i).trace).re = cUTi2 - cTi3 := by
      have hi : ∀ i, ((S i * T i * T i).trace).re =
          ((TU * T i * T i).trace).re - ((T i ^ 3).trace).re := by
        intro i
        change ((TU - T i) * T i * T i).trace.re = _
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
        have hT3 : T i * T i * T i = T i ^ 3 := by rw [pow_succ, pow_succ, pow_one]
        rw [hT3]
      simp_rw [hi, Finset.sum_sub_distrib]
      rfl
    rw [hA, hB1, hB2, hC]
    dsimp only [c]
    ring
  have hRHS2 : ∑ i : Fin (q + 1),
      ((T i * (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i) *
        (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i)).trace).re =
      cUYY + (4 * g / (3 * (q : ℝ))) * (cYUU - cYTi2) +
      (4 * g ^ 2 / (9 * (q : ℝ) ^ 2)) * (cTU3 - 2 * cUTi2 + cTi3) := by
    let c : ℝ := 2 * g / (3 * (q : ℝ))
    have hterm : ∀ i : Fin (q + 1),
        ((T i * (TY + (c : ℂ) • S i) * (TY + (c : ℂ) • S i)).trace).re =
        ((T i * TY * TY).trace).re +
        c * (((T i * TY * S i).trace).re + ((T i * S i * TY).trace).re) +
        c ^ 2 * ((T i * S i * S i).trace).re := by
      intro i
      rw [trace_mul_add_smul_sq, ← Complex.ofReal_pow]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    change ∑ i : Fin (q + 1), ((T i * (TY + (c : ℂ) • S i) * (TY + (c : ℂ) • S i)).trace).re = _
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ i : Fin (q + 1), ((T i * TY * TY).trace).re = cUYY := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← hTU_sum]
    have hB1 : ∑ i : Fin (q + 1), ((T i * TY * S i).trace).re = cYUU - cYTi2 := by
      have hi : ∀ i, ((T i * TY * S i).trace).re =
          ((TY * TU * T i).trace).re - ((TY * T i * T i).trace).re := by
        intro i
        have h1 : (T i * TY * S i).trace = (TY * S i * T i).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
        rw [h1]
        change (TY * (TU - T i) * T i).trace.re = _
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      simp_rw [hi, Finset.sum_sub_distrib]
      have hU : ∑ i : Fin (q + 1), ((TY * TU * T i).trace).re = cYUU := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, ← hTU_sum]
      rw [hU]
    have hB2 : ∑ i : Fin (q + 1), ((T i * S i * TY).trace).re = cYUU - cYTi2 := by
      have hi : ∀ i, ((T i * S i * TY).trace).re =
          ((TY * T i * TU).trace).re - ((TY * T i * T i).trace).re := by
        intro i
        have h1 : (T i * S i * TY).trace = (TY * T i * S i).trace :=
          Matrix.trace_mul_cycle (T i) (S i) TY
        rw [h1]
        change (TY * T i * (TU - T i)).trace.re = _
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      simp_rw [hi, Finset.sum_sub_distrib]
      have hU : ∑ i : Fin (q + 1), ((TY * T i * TU).trace).re = cYUU := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← hTU_sum]
      rw [hU]
    have hC : ∑ i : Fin (q + 1), ((T i * S i * S i).trace).re = cTU3 - 2 * cUTi2 + cTi3 := by
      have hi : ∀ i, ((T i * S i * S i).trace).re =
          ((T i * TU * TU).trace).re - 2 * ((TU * T i * T i).trace).re + ((T i ^ 3).trace).re := by
        intro i
        have hexp : T i * (TU - T i) * (TU - T i) =
            T i * TU * TU - T i * TU * T i - T i * T i * TU + T i ^ 3 := by
          have hT3 : T i * T i * T i = T i ^ 3 := by rw [pow_succ, pow_succ, pow_one]
          rw [← hT3]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          abel
        change (T i * (TU - T i) * (TU - T i)).trace.re = _
        rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
        have hc1 : (T i * TU * T i).trace = (TU * T i * T i).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
        have hc2 : (T i * T i * TU).trace = (TU * T i * T i).trace :=
          Matrix.trace_mul_cycle (T i) (T i) TU
        rw [hc1, hc2]
        simp only [Complex.add_re, Complex.sub_re]
        ring
      simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hU : ∑ i : Fin (q + 1), ((T i * TU * TU).trace).re = cTU3 := by
        rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← hTU_sum]
        dsimp only [cTU3]
        have hTU3 : TU * TU * TU = TU ^ 3 := by rw [pow_succ, pow_succ, pow_one]
        rw [hTU3]
      rw [hU]
    rw [hA, hB1, hB2, hC]
    dsimp only [c]
    ring
  -- Combine LHS and RHS: pure rational identity in `q`!
  unfold Esym_pow Esym
  rw [hsum_loc, hsum_Ej, hUY_sub_U, hRHS1, hRHS2]
  change ((q : ℝ) / g) * _ - (1 / g) * _ - _ = _
  dsimp only [cUYY, cYUU]
  field_simp [ne_of_gt hgpos, ne_of_gt hqpos]
  dsimp only [g]
  ring

/-- **Unconditional Cubic PSD Tracial SOS Theorem (`Neon #1 Thm 1.4`):**
    For EVERY `q ≥ 2`, arbitrary block dimension `a`, finite core `Y`, and EVERY complex
    Hermitian PSD matrix `A ⪰ 0` on `ℋ_U ⊕ ℋ_Y`, `Esym^(x³)(A) ≤ 0` unconditionally. -/
theorem Esym_cubic_psd_nonpos {q a : ℕ} (hq : 2 ≤ q)
    {A : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hA : A.PosSemidef) :
    Esym_pow q a 3 A ≤ 0 := by
  obtain ⟨R, hR, hRsq⟩ := exists_hermitian_sq_eq hA
  rw [Esym_cubic_psd_identity hq hRsq]
  let g : ℝ := (q : ℝ) + 1
  let T : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
    fun i => R * projMat (setBlock q a Y i) * R
  let TY : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := R * projMat (setY q a Y) * R
  let TU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := R * projMat (setU q a Y) * R
  let S : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun i => TU - T i
  have hRPR_psd : ∀ P : Finset (BlockIdx q a Y), (R * projMat P * R).PosSemidef := by
    intro P
    have hEq : R * projMat P * R = (projMat P * R)ᴴ * (projMat P * R) := by
      calc
        R * projMat P * R = R * (projMat P * projMat P) * R := by rw [projMat_mul_self]
        _ = (projMat P * R)ᴴ * (projMat P * R) := by
          rw [Matrix.conjTranspose_mul, (projMat_isHermitian P).eq, hR.eq]
          simp only [Matrix.mul_assoc]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hT_psd : ∀ i, (T i).PosSemidef := fun i => hRPR_psd (setBlock q a Y i)
  have hTY_psd : TY.PosSemidef := hRPR_psd (setY q a Y)
  have hTU_psd : TU.PosSemidef := hRPR_psd (setU q a Y)
  have hS_psd : ∀ i, (S i).PosSemidef := by
    intro i
    have hEq : S i = ∑ k ∈ Finset.univ.erase i, T k := by
      have hTU_sum : TU = ∑ k : Fin (q + 1), T k := by
        dsimp only [TU, T]; rw [projMat_setU_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
      dsimp only [S]
      rw [hTU_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    rw [hEq]
    exact Matrix.posSemidef_sum _ fun k _ => hT_psd k
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hgpos : (0 : ℝ) < g := by dsimp [g]; linarith
  have h1 : 0 ≤ ((TU * TY * TY).trace).re :=
    trace_re_posSemidef_mul_sq_nonneg hTU_psd hTY_psd.isHermitian
  have h2 : 0 ≤ ((TY * TU * TU).trace).re :=
    trace_re_posSemidef_mul_sq_nonneg hTY_psd hTU_psd.isHermitian
  have h3 : 0 ≤ ∑ i : Fin (q + 1),
      ((S i * (TY + ((2 * g / 3 : ℝ) : ℂ) • T i) *
        (TY + ((2 * g / 3 : ℝ) : ℂ) • T i)).trace).re := by
    refine Finset.sum_nonneg fun i _ => trace_re_posSemidef_mul_sq_nonneg (hS_psd i) ?_
    exact hTY_psd.isHermitian.add
      (posSemidef_smul_real (by positivity) (hT_psd i)).isHermitian
  have h4 : 0 ≤ ∑ i : Fin (q + 1),
      ((T i * (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i) *
        (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i)).trace).re := by
    refine Finset.sum_nonneg fun i _ => trace_re_posSemidef_mul_sq_nonneg (hT_psd i) ?_
    exact hTY_psd.isHermitian.add
      (posSemidef_smul_real (by positivity) (hS_psd i)).isHermitian
  have hc1 : 0 ≤ 3 * ((q : ℝ) - 1) * ((4 * (q : ℝ) ^ 2 + 5 * (q : ℝ) + 4) / (4 * g ^ 2)) :=
    mul_nonneg (by linarith) (div_nonneg (by nlinarith) (by positivity))
  have hc2 : 0 ≤ 3 * ((q : ℝ) - 1) := by linarith
  have hc3 : 0 ≤ 9 * (2 * (q : ℝ) - 1) / (4 * g ^ 3) := div_nonneg (by linarith) (by positivity)
  have hc4 : 0 ≤ 9 * (q : ℝ) ^ 2 * ((q : ℝ) - 2) / (4 * g ^ 3) :=
    div_nonneg (by nlinarith) (by positivity)
  have ht1 : 0 ≤ 3 * ((q : ℝ) - 1) * ((4 * (q : ℝ) ^ 2 + 5 * (q : ℝ) + 4) / (4 * g ^ 2)) *
      ((TU * TY * TY).trace).re := mul_nonneg hc1 h1
  have ht2 : 0 ≤ 3 * ((q : ℝ) - 1) * ((TY * TU * TU).trace).re := mul_nonneg hc2 h2
  have ht3 : 0 ≤ (9 * (2 * (q : ℝ) - 1) / (4 * g ^ 3)) *
      ∑ i : Fin (q + 1), ((S i * (TY + ((2 * g / 3 : ℝ) : ℂ) • T i) *
        (TY + ((2 * g / 3 : ℝ) : ℂ) • T i)).trace).re := mul_nonneg hc3 h3
  have ht4 : 0 ≤ (9 * (q : ℝ) ^ 2 * ((q : ℝ) - 2) / (4 * g ^ 3)) *
      ∑ i : Fin (q + 1), ((T i * (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i) *
        (TY + ((2 * g / (3 * (q : ℝ)) : ℝ) : ℂ) • S i)).trace).re := mul_nonneg hc4 h4
  linarith only [ht1, ht2, ht3, ht4]

/-! ### Part 4B: Unconditional Indefinite-Hermitian Quartic (`x⁴`) Tracial SOS (`Neon #10 Thm 2.1`) -/

/-- `(i, k)` block `B_{ik} ∈ ℂ^{a × a}` of a block matrix on `ℋ_U ⊕ ℋ_Y`. -/
def blkUU {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (i k : Fin (q + 1)) : Matrix (Fin a) (Fin a) ℂ :=
  fun α β => B (Sum.inl (i, α)) (Sum.inl (k, β))

/-- `(i, Y)` block `B_{iY} ∈ ℂ^{a × |Y|}`. -/
def blkUY {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (i : Fin (q + 1)) : Matrix (Fin a) Y ℂ :=
  fun α y => B (Sum.inl (i, α)) (Sum.inr y)

/-- `(Y, k)` block `B_{Yk} ∈ ℂ^{|Y| × a}`. -/
def blkYU {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (k : Fin (q + 1)) : Matrix Y (Fin a) ℂ :=
  fun y β => B (Sum.inr y) (Sum.inl (k, β))

/-- `(Y, Y)` block `B_{YY} ∈ ℂ^{|Y| × |Y|}`. -/
def blkYY {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) : Matrix Y Y ℂ :=
  fun y₁ y₂ => B (Sum.inr y₁) (Sum.inr y₂)

/-- Predicate stating that `B` is completely block-diagonal: `B = ⨁_i B_{ii} ⊕ B_{YY}`. -/
def IsBlockDiagonal {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) : Prop :=
  (∀ i k : Fin (q + 1), i ≠ k → blkUU B i k = 0) ∧
  (∀ i : Fin (q + 1), blkUY B i = 0)

/-- The `(i, k)` block of `B[I]²` for a block subset `I : Finset (Fin (q + 1))`. -/
def blkSqU {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (I : Finset (Fin (q + 1))) (i k : Fin (q + 1)) : Matrix (Fin a) (Fin a) ℂ :=
  ∑ r ∈ I, blkUU B i r * blkUU B r k

/-- `U_i = B_{ii} B_{iY}` (`Neon #10 (2.2)`). -/
def quarticU {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (i : Fin (q + 1)) : Matrix (Fin a) Y ℂ :=
  blkUU B i i * blkUY B i

/-- `V_i = B_{iY} B_{YY}` (`Neon #10 (2.2)`). -/
def quarticV {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (i : Fin (q + 1)) : Matrix (Fin a) Y ℂ :=
  blkUY B i * blkYY B

/-- `W_{i, k} = B_{ik} B_{kY}` (`Neon #10 (2.2)`). -/
def quarticW {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (i k : Fin (q + 1)) : Matrix (Fin a) Y ℂ :=
  blkUU B i k * blkUY B k

/-- `S_i = ∑_{k ≠ i} W_{i, k}` (`Neon #10 (2.2)`). -/
def quarticS {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (i : Fin (q + 1)) : Matrix (Fin a) Y ℂ :=
  ∑ k ∈ Finset.univ.erase i, quarticW B i k

/-- Unified block subset `I ∪ Y ⊆ BlockIdx q a Y` for `I : Finset (Fin (q + 1))`. -/
def setIUY (q a : ℕ) (Y : Type*) [Fintype Y] (I : Finset (Fin (q + 1))) :
    Finset (BlockIdx q a Y) :=
  Finset.univ.filter fun x =>
    (match x with | Sum.inl (k, _) => decide (k ∈ I) | Sum.inr _ => true) = true

omit [Fintype Y] [DecidableEq Y] in
lemma blkUU_conjTranspose {q a : ℕ} {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ}
    (hB : B.IsHermitian) (i k : Fin (q + 1)) :
    (blkUU B i k)ᴴ = blkUU B k i := by
  ext α β
  have := congr_fun (congr_fun hB.eq (Sum.inl (k, α))) (Sum.inl (i, β))
  simpa [blkUU, Matrix.conjTranspose_apply] using this

omit [Fintype Y] [DecidableEq Y] in
lemma blkUY_conjTranspose {q a : ℕ} {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ}
    (hB : B.IsHermitian) (i : Fin (q + 1)) :
    (blkUY B i)ᴴ = blkYU B i := by
  ext y α
  have := congr_fun (congr_fun hB.eq (Sum.inr y)) (Sum.inl (i, α))
  simpa [blkUY, blkYU, Matrix.conjTranspose_apply] using this

omit [Fintype Y] [DecidableEq Y] in
lemma blkYU_conjTranspose {q a : ℕ} {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ}
    (hB : B.IsHermitian) (i : Fin (q + 1)) :
    (blkYU B i)ᴴ = blkUY B i := by
  rw [← blkUY_conjTranspose hB i, Matrix.conjTranspose_conjTranspose]

omit [Fintype Y] [DecidableEq Y] in
lemma blkYY_isHermitian {q a : ℕ} {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ}
    (hB : B.IsHermitian) : (blkYY B).IsHermitian := by
  ext y₁ y₂
  have := congr_fun (congr_fun hB.eq (Sum.inr y₁)) (Sum.inr y₂)
  simpa [blkYY, Matrix.conjTranspose_apply] using this

private lemma Phi_pow_four_eq_frobSq_sq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (S : Finset n) :
    Phi_pow_re 4 B S = frobSq ((submat B S) ^ 2) := by
  unfold Phi_pow_re Phi_pow frobSq
  have hS : (submat B S).IsHermitian := submat_isHermitian hB S
  have hsqH : ((submat B S) ^ 2)ᴴ = (submat B S) ^ 2 := by
    rw [pow_two, Matrix.conjTranspose_mul, hS.eq]
  rw [hsqH, show (submat B S) ^ 4 = (submat B S) ^ 2 * (submat B S) ^ 2 by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]]

omit [DecidableEq Y] in
private lemma setIUY_singleton (q a : ℕ) (i : Fin (q + 1)) :
    setIUY q a Y {i} = setLocal q a Y i := by
  ext x
  cases x with
  | inl ka => simp [setIUY, setLocal]
  | inr y => simp [setIUY, setLocal]

omit [DecidableEq Y] in
private lemma setIUY_erase (q a : ℕ) (j : Fin (q + 1)) :
    setIUY q a Y (Finset.univ.erase j) = setEj q a Y j := by
  ext x
  cases x with
  | inl ka => simp [setIUY, setEj]
  | inr y => simp [setIUY, setEj]

omit [DecidableEq Y] in
private lemma setIUY_univ (q a : ℕ) :
    setIUY q a Y Finset.univ = setUY q a Y := by
  ext x
  cases x with
  | inl ka => simp [setIUY, setUY]
  | inr y => simp [setIUY, setUY]

/-- Unified exact quartic block expansion for `Phi_pow_re 4 B (I ∪ Y)` on any Hermitian `B`. -/
private lemma Phi_pow_four_setIUY {q a : ℕ}
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (I : Finset (Fin (q + 1))) :
    Phi_pow_re 4 B (setIUY q a Y I) =
      (∑ i ∈ I, ∑ k ∈ I, frobSq (blkSqU B I i k))
      + frobSq (blkYY B * blkYY B)
      + 2 * ∑ i ∈ I, frobSq (quarticV B i)
      + 2 * ∑ i ∈ I, frobSq (blkYU B i * blkUY B i)
      + 2 * ∑ i ∈ I, ∑ k ∈ I.erase i, frobSq (blkUY B i * blkYU B k)
      + 2 * ∑ i ∈ I, frobSq (quarticU B i + quarticV B i + ∑ k ∈ I.erase i, quarticW B i k)
      + 2 * ∑ r ∈ I, frobSq (quarticU B r + ∑ i ∈ I.erase r, quarticW B r i) := by
  rw [Phi_pow_four_eq_frobSq_sq hB, frobSq_eq_sum]
  -- Reindex `setIUY q a Y I` via `(I × Fin a) ⊕ Y`.
  let e : ((↥I × Fin a) ⊕ Y) ≃ ↥(setIUY q a Y I) :=
    { toFun := fun s => match s with
        | Sum.inl (⟨i, hi⟩, α) => ⟨Sum.inl (i, α), by simp [setIUY, hi]⟩
        | Sum.inr y => ⟨Sum.inr y, by simp [setIUY]⟩
      invFun := fun x => match x with
        | ⟨Sum.inl (i, α), hx⟩ =>
            Sum.inl (⟨i, by simpa [setIUY] using hx⟩, α)
        | ⟨Sum.inr y, _⟩ => Sum.inr y
      left_inv := fun s => by cases s with | inl p => rcases p with ⟨⟨i, hi⟩, α⟩; rfl | inr y => rfl
      right_inv := fun x => by rcases x with ⟨x, hx⟩; cases x with | inl p => rfl | inr y => rfl }
  -- Compute every entry of `(submat B (setIUY q a Y I)) ^ 2` through `e`.
  have hsq_apply : ∀ s₁ s₂ : (↥I × Fin a) ⊕ Y,
      ((submat B (setIUY q a Y I)) ^ 2) (e s₁) (e s₂) =
        (∑ r : ↥I, ∑ γ : Fin a, B (e s₁).1 (Sum.inl (r.1, γ)) * B (Sum.inl (r.1, γ)) (e s₂).1) +
        (∑ y : Y, B (e s₁).1 (Sum.inr y) * B (Sum.inr y) (e s₂).1) := by
    intro s₁ s₂
    rw [pow_two, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hUU_entry : ∀ (i k : ↥I) (α β : Fin a),
      ((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inl (i, α))) (e (Sum.inl (k, β))) =
        (blkSqU B I i.1 k.1 + blkUY B i.1 * blkYU B k.1) α β := by
    intro i k α β
    rw [hsq_apply]
    simp only [e, Equiv.coe_fn_mk, Matrix.add_apply, blkSqU, Matrix.sum_apply, Matrix.mul_apply,
      blkUU, blkUY, blkYU]
    congr 1
    rw [← Finset.sum_coe_sort I]
  have hUY_entry : ∀ (i : ↥I) (α : Fin a) (y : Y),
      ((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inl (i, α))) (e (Sum.inr y)) =
        (quarticU B i.1 + quarticV B i.1 + ∑ k ∈ I.erase i.1, quarticW B i.1 k) α y := by
    intro i α y
    rw [hsq_apply]
    have hsplit : ∑ r : ↥I, ∑ γ : Fin a,
        B (Sum.inl (i.1, α)) (Sum.inl (r.1, γ)) * B (Sum.inl (r.1, γ)) (Sum.inr y) =
        (quarticU B i.1) α y + (∑ k ∈ I.erase i.1, quarticW B i.1 k) α y := by
      rw [Finset.sum_coe_sort I (f := fun r =>
        ∑ γ : Fin a, B (Sum.inl (i.1, α)) (Sum.inl (r, γ)) * B (Sum.inl (r, γ)) (Sum.inr y))]
      rw [← Finset.add_sum_erase _ _ i.2]
      simp [quarticU, quarticW, Matrix.sum_apply, Matrix.mul_apply, blkUU, blkUY]
    simp only [e, Equiv.coe_fn_mk, hsplit, Matrix.add_apply, quarticV, Matrix.mul_apply,
      blkUY, blkYY]
    ring
  have hYU_entry : ∀ (y : Y) (k : ↥I) (β : Fin a),
      ((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inr y)) (e (Sum.inl (k, β))) =
        star (((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inl (k, β))) (e (Sum.inr y))) := by
    intro y k β
    have hsqH : ((submat B (setIUY q a Y I)) ^ 2).IsHermitian := by
      rw [Matrix.IsHermitian, pow_two, Matrix.conjTranspose_mul, (submat_isHermitian hB _).eq]
    have := congr_fun (congr_fun hsqH.eq (e (Sum.inr y))) (e (Sum.inl (k, β)))
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hYY_entry : ∀ (y₁ y₂ : Y),
      ((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inr y₁)) (e (Sum.inr y₂)) =
        (blkYY B * blkYY B + ∑ i ∈ I, blkYU B i * blkUY B i) y₁ y₂ := by
    intro y₁ y₂
    rw [hsq_apply]
    simp only [e, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
      blkYU, blkUY, blkYY]
    rw [add_comm]
    congr 1
    rw [← Finset.sum_coe_sort I]
  -- Split the double sum over `setIUY` into the 4 quadrants via `e`.
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_prod_type]
  -- Quadrant (U, U):
  have hQ_UU :
      (∑ i : ↥I, ∑ α : Fin a, ∑ k : ↥I, ∑ β : Fin a,
        Complex.normSq (((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inl (i, α))) (e (Sum.inl (k, β))))) =
      (∑ i ∈ I, ∑ k ∈ I, frobSq (blkSqU B I i k))
      + (∑ i ∈ I, frobSq (blkYU B i * blkUY B i))
      + (∑ i ∈ I, ∑ k ∈ I.erase i, frobSq (blkUY B i * blkYU B k))
      + 2 * ∑ r ∈ I, frobSq (quarticU B r + ∑ i ∈ I.erase r, quarticW B r i) := by
    have h1 : (∑ i : ↥I, ∑ α : Fin a, ∑ k : ↥I, ∑ β : Fin a,
        Complex.normSq (((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inl (i, α))) (e (Sum.inl (k, β))))) =
        ∑ i ∈ I, ∑ k ∈ I, frobSq (blkSqU B I i k + blkUY B i * blkYU B k) := by
      rw [← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [frobSq_eq_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hUU_entry i k α β]
    rw [h1]
    have h2 : ∑ i ∈ I, ∑ k ∈ I, frobSq (blkSqU B I i k + blkUY B i * blkYU B k) =
        (∑ i ∈ I, ∑ k ∈ I, frobSq (blkSqU B I i k)) +
        (∑ i ∈ I, ∑ k ∈ I, frobSq (blkUY B i * blkYU B k)) +
        2 * ∑ i ∈ I, ∑ k ∈ I, frobInner (blkSqU B I i k) (blkUY B i * blkYU B k) := by
      simp_rw [frobSq_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h2]
    have hdiag_split : ∑ i ∈ I, ∑ k ∈ I, frobSq (blkUY B i * blkYU B k) =
        (∑ i ∈ I, frobSq (blkYU B i * blkUY B i)) +
        (∑ i ∈ I, ∑ k ∈ I.erase i, frobSq (blkUY B i * blkYU B k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase _ _ hi]
      congr 1
      unfold frobSq
      rw [Matrix.conjTranspose_mul, blkYU_conjTranspose hB i, blkUY_conjTranspose hB i,
        Matrix.conjTranspose_mul, blkUY_conjTranspose hB i, blkYU_conjTranspose hB i]
      congr 1
      calc
        (blkUY B i * blkYU B i * (blkUY B i * blkYU B i)).trace
            = (blkUY B i * (blkYU B i * (blkUY B i * blkYU B i))).trace := by
                simp only [Matrix.mul_assoc]
        _ = ((blkYU B i * (blkUY B i * blkYU B i)) * blkUY B i).trace :=
                Matrix.trace_mul_comm _ _
        _ = (blkYU B i * blkUY B i * (blkYU B i * blkUY B i)).trace := by
                simp only [Matrix.mul_assoc]
    -- The miracle cross-term identity:
    -- `∑_{i ∈ I} ∑_{k ∈ I} frobInner (blkSqU B I i k) (blkUY B i * blkYU B k)`
    -- `= ∑_{r ∈ I} frobSq (quarticU B r + ∑_{i ∈ I.erase r} quarticW B r i)`!
    have hcross : ∑ i ∈ I, ∑ k ∈ I, frobInner (blkSqU B I i k) (blkUY B i * blkYU B k) =
        ∑ r ∈ I, frobSq (quarticU B r + ∑ i ∈ I.erase r, quarticW B r i) := by
      have hterm : ∀ i ∈ I, ∀ k ∈ I,
          frobInner (blkSqU B I i k) (blkUY B i * blkYU B k) =
            ∑ r ∈ I, frobInner (blkUU B r k * blkUY B k) (blkUU B r i * blkUY B i) := by
        intro i _ k _
        unfold blkSqU
        rw [frobInner_sum_left]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold frobInner
        congr 1
        rw [Matrix.conjTranspose_mul, blkUU_conjTranspose hB r k, blkUU_conjTranspose hB i r,
          Matrix.conjTranspose_mul, blkUY_conjTranspose hB k, blkUU_conjTranspose hB r k]
        calc
          (blkUU B k r * blkUU B r i * (blkUY B i * blkYU B k)).trace
              = (blkYU B k * (blkUU B k r * blkUU B r i * blkUY B i)).trace := by
                  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          _ = (blkYU B k * blkUU B k r * (blkUU B r i * blkUY B i)).trace := by
                  simp only [Matrix.mul_assoc]
      calc
        ∑ i ∈ I, ∑ k ∈ I, frobInner (blkSqU B I i k) (blkUY B i * blkYU B k)
            = ∑ i ∈ I, ∑ k ∈ I, ∑ r ∈ I,
                frobInner (blkUU B r k * blkUY B k) (blkUU B r i * blkUY B i) :=
              Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => hterm i hi k hk
        _ = ∑ r ∈ I, ∑ k ∈ I, ∑ i ∈ I,
              frobInner (blkUU B r k * blkUY B k) (blkUU B r i * blkUY B i) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ r ∈ I, frobSq (∑ i ∈ I, blkUU B r i * blkUY B i) := by
              refine Finset.sum_congr rfl fun r _ => (frobSq_sum I (fun i => blkUU B r i * blkUY B i)).symm
        _ = ∑ r ∈ I, frobSq (quarticU B r + ∑ i ∈ I.erase r, quarticW B r i) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              rw [← Finset.add_sum_erase _ _ hr]
              rfl
    rw [hdiag_split, hcross]
    ring
  -- Quadrants (U, Y) and (Y, U):
  have hQ_UY :
      (∑ i : ↥I, ∑ α : Fin a, ∑ y : Y,
        Complex.normSq (((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inl (i, α))) (e (Sum.inr y)))) =
      ∑ i ∈ I, frobSq (quarticU B i + quarticV B i + ∑ k ∈ I.erase i, quarticW B i k) := by
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobSq_eq_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hUY_entry i α y]
  have hQ_YU :
      (∑ y : Y, ∑ k : ↥I, ∑ β : Fin a,
        Complex.normSq (((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inr y)) (e (Sum.inl (k, β))))) =
      ∑ i ∈ I, frobSq (quarticU B i + quarticV B i + ∑ k ∈ I.erase i, quarticW B i k) := by
    rw [Finset.sum_comm, ← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, frobSq_eq_sum]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hYU_entry y k β, Complex.star_def, Complex.normSq_conj, hUY_entry k β y]
  -- Quadrant (Y, Y):
  have hQ_YY :
      (∑ y₁ : Y, ∑ y₂ : Y,
        Complex.normSq (((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inr y₁)) (e (Sum.inr y₂)))) =
      frobSq (blkYY B * blkYY B)
      + 2 * ∑ i ∈ I, frobSq (quarticV B i)
      + (∑ i ∈ I, frobSq (blkYU B i * blkUY B i))
      + (∑ i ∈ I, ∑ k ∈ I.erase i, frobSq (blkUY B i * blkYU B k)) := by
    have h1 : (∑ y₁ : Y, ∑ y₂ : Y,
        Complex.normSq (((submat B (setIUY q a Y I)) ^ 2) (e (Sum.inr y₁)) (e (Sum.inr y₂)))) =
        frobSq (blkYY B * blkYY B + ∑ i ∈ I, blkYU B i * blkUY B i) := by
      rw [frobSq_eq_sum]
      refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      rw [hYY_entry y₁ y₂]
    rw [h1, frobSq_add, frobInner_sum_right, frobSq_sum]
    have hV : ∀ i ∈ I, frobInner (blkYY B * blkYY B) (blkYU B i * blkUY B i) =
        frobSq (quarticV B i) := by
      intro i _
      unfold frobInner frobSq quarticV
      congr 1
      rw [Matrix.conjTranspose_mul, (blkYY_isHermitian hB).eq, Matrix.conjTranspose_mul,
        (blkYY_isHermitian hB).eq, blkUY_conjTranspose hB i]
      rw [Matrix.mul_assoc (blkYY B), Matrix.trace_mul_comm (blkYY B)]
      simp only [Matrix.mul_assoc]
    have hQ : ∑ i ∈ I, ∑ k ∈ I, frobInner (blkYU B i * blkUY B i) (blkYU B k * blkUY B k) =
        (∑ i ∈ I, frobSq (blkYU B i * blkUY B i)) +
        (∑ i ∈ I, ∑ k ∈ I.erase i, frobSq (blkUY B i * blkYU B k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase _ _ hi]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold frobInner frobSq
      congr 1
      rw [Matrix.conjTranspose_mul, blkUY_conjTranspose hB i, blkYU_conjTranspose hB i,
        Matrix.conjTranspose_mul, blkYU_conjTranspose hB k, blkUY_conjTranspose hB i]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl hV, hQ]
    ring
  rw [hQ_UU, hQ_UY, hQ_YU, hQ_YY]
  ring

private lemma Phi_pow_four_setU {q a : ℕ}
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) :
    Phi_pow_re 4 B (setU q a Y) =
      ∑ i : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkSqU B Finset.univ i k) := by
  rw [Phi_pow_four_eq_frobSq_sq hB, frobSq_eq_sum]
  let e : (Fin (q + 1) × Fin a) ≃ ↥(setU q a Y) :=
    { toFun := fun p => ⟨Sum.inl p, by simp [setU]⟩
      invFun := fun x => match x with
        | ⟨Sum.inl p, _⟩ => p
        | ⟨Sum.inr _, hx⟩ => False.elim (by simp [setU] at hx)
      left_inv := fun _ => rfl
      right_inv := fun x => by rcases x with ⟨x, hx⟩; cases x with | inl _ => rfl | inr _ => simp [setU] at hx }
  rw [← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frobSq_eq_sum]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  congr 1
  rw [pow_two, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [e, blkSqU, Matrix.sum_apply, Matrix.mul_apply, blkUU, submat]

omit [DecidableEq Y] in
/-- Shared algebraic lemma for the two degree-2 Frobenius sums in `-Esym^(x⁴)`. -/
private lemma weighted_deg2_frobSq {q a : ℕ} (hq : 2 ≤ q)
    (X : Fin (q + 1) → Matrix (Fin a) Y ℂ)
    (W : Fin (q + 1) → Fin (q + 1) → Matrix (Fin a) Y ℂ) :
    -((q : ℝ) / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), frobSq (X i)
    + (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j,
        frobSq (X i + ((∑ k ∈ Finset.univ.erase i, W i k) - W i j))
    + ((q : ℝ) - 1) * ∑ i : Fin (q + 1),
        frobSq (X i + ∑ k ∈ Finset.univ.erase i, W i k) =
    ∑ i : Fin (q + 1),
      (((q : ℝ) - 1) * frobSq (X i)
       + ((q : ℝ) + 2) * ((q : ℝ) - 1) / ((q : ℝ) + 1) *
           (2 * frobInner (X i) (∑ k ∈ Finset.univ.erase i, W i k))
       + ((q : ℝ) - 1 + ((q : ℝ) - 2) / ((q : ℝ) + 1)) *
           frobSq (∑ k ∈ Finset.univ.erase i, W i k)
       + (1 / ((q : ℝ) + 1)) * ∑ j ∈ Finset.univ.erase i, frobSq (W i j)) := by
  let g : ℝ := (q : ℝ) + 1
  let S : Fin (q + 1) → Matrix (Fin a) Y ℂ := fun i => ∑ k ∈ Finset.univ.erase i, W i k
  change -((q : ℝ) / g) * ∑ i : Fin (q + 1), frobSq (X i)
    + (1 / g) * ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, frobSq (X i + (S i - W i j))
    + ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (X i + S i) =
    ∑ i : Fin (q + 1),
      (((q : ℝ) - 1) * frobSq (X i)
       + ((q : ℝ) + 2) * ((q : ℝ) - 1) / g * (2 * frobInner (X i) (S i))
       + ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) * frobSq (S i)
       + (1 / g) * ∑ j ∈ Finset.univ.erase i, frobSq (W i j))
  have hgpos : (0 : ℝ) < g := by dsimp [g]; positivity
  -- Swap the `(j, i)` double sum over `i ≠ j` to `(i, j)` over `j ≠ i`.
  have hswap : ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, frobSq (X i + (S i - W i j)) =
      ∑ i : Fin (q + 1), ∑ j ∈ Finset.univ.erase i, frobSq (X i + (S i - W i j)) := by
    have herase_filter : ∀ a : Fin (q + 1),
        Finset.univ.erase a = Finset.univ.filter (fun b : Fin (q + 1) => b ≠ a) := fun a => by
      ext b; simp [Finset.mem_erase, Finset.mem_filter]
    simp_rw [herase_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hswap]
  have hinner : ∀ i : Fin (q + 1),
      ∑ j ∈ Finset.univ.erase i, frobSq (X i + (S i - W i j)) =
        (q : ℝ) * frobSq (X i) +
        ((q : ℝ) - 1) * (2 * frobInner (X i) (S i)) +
        ((q : ℝ) - 2) * frobSq (S i) +
        ∑ j ∈ Finset.univ.erase i, frobSq (W i j) := by
    intro i
    have hterm : ∀ j ∈ Finset.univ.erase i,
        frobSq (X i + (S i - W i j)) =
          frobSq (X i) + frobSq (S i) + frobSq (W i j) +
          2 * frobInner (X i) (S i) - 2 * frobInner (X i) (W i j) -
          2 * frobInner (S i) (W i j) := by
      intro j _
      rw [frobSq_add, frobSq_sub, frobInner_sub_right]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← frobInner_sum_right, ← frobInner_sum_right]
    have hSdef : ∑ k ∈ Finset.univ.erase i, W i k = S i := rfl
    rw [hSdef, frobInner_self]
    ring
  simp_rw [hinner, frobSq_add]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have _ := hq
  field_simp [ne_of_gt hgpos]
  dsimp only [g]
  ring

/-- **Exact Indefinite-Hermitian Quartic (`x⁴`) 5-Block Rational Frobenius-SOS Master Identity
    (`Neon #10 Thm 2.1` eq. (2.3)):**
    Holds identically for EVERY complex Hermitian matrix `B = Bᴴ` (arbitrary signature, arbitrary
    rank, ZERO PSD hypothesis!) and every `q ≥ 2`, `a ≥ 1`, finite `Y`. -/
theorem Esym_quartic_hermitian_sos_identity {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) :
    -Esym_pow q a 4 B =
      (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1),
        (∑ i ∈ Finset.univ.erase j,
           frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
         ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkSqU B (Finset.univ.erase j) i k))
      + (2 * ((q : ℝ) - 1) / ((q : ℝ) + 1)) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
            frobSq (blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k))
      + 2 * ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i)
      + (2 * ((q : ℝ) - 2) * ((q : ℝ) - 1) / ((q : ℝ) + 1)) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k)
      + ∑ i : Fin (q + 1),
          (4 * ((q : ℝ) - 1) *
             frobSq (quarticU B i + ((1 / 2 : ℝ) : ℂ) • quarticV B i + quarticS B i)
           + 3 * ((q : ℝ) - 1) *
             frobSq (quarticV B i + ((2 / (3 * ((q : ℝ) + 1)) : ℝ) : ℂ) • quarticS B i)
           + (4 * ((q : ℝ) - 1) * (3 * (q : ℝ) ^ 2 - (q : ℝ) - 3) /
                (3 * (q : ℝ) * ((q : ℝ) + 1) ^ 2)) *
               frobSq (quarticS B i))
      + (4 / ((q : ℝ) * ((q : ℝ) + 1))) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
            ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
              frobSq (quarticW B i k - quarticW B i k') := by
  let g : ℝ := (q : ℝ) + 1
  change -Esym_pow q a 4 B =
      (1 / g) * ∑ j : Fin (q + 1),
        (∑ i ∈ Finset.univ.erase j,
           frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
         ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkSqU B (Finset.univ.erase j) i k))
      + (2 * ((q : ℝ) - 1) / g) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
            frobSq (blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k))
      + 2 * ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i)
      + (2 * ((q : ℝ) - 2) * ((q : ℝ) - 1) / g) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k)
      + ∑ i : Fin (q + 1),
          (4 * ((q : ℝ) - 1) *
             frobSq (quarticU B i + ((1 / 2 : ℝ) : ℂ) • quarticV B i + quarticS B i)
           + 3 * ((q : ℝ) - 1) *
             frobSq (quarticV B i + ((2 / (3 * g) : ℝ) : ℂ) • quarticS B i)
           + (4 * ((q : ℝ) - 1) * (3 * (q : ℝ) ^ 2 - (q : ℝ) - 3) / (3 * (q : ℝ) * g ^ 2)) *
               frobSq (quarticS B i))
      + (4 / ((q : ℝ) * g)) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
            ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
              frobSq (quarticW B i k - quarticW B i k')
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hgpos : (0 : ℝ) < g := by dsimp [g]; positivity
  -- Rewrite all 4 terms of `-Esym_pow q a 4 B` using `Phi_pow_four_setIUY` and `Phi_pow_four_setU`.
  have hloc : ∀ i : Fin (q + 1),
      Phi_pow_re 4 B (setLocal q a Y i) =
        frobSq (blkUU B i i * blkUU B i i)
        + frobSq (blkYY B * blkYY B)
        + 2 * frobSq (quarticV B i)
        + 2 * frobSq (blkYU B i * blkUY B i)
        + 2 * frobSq (quarticU B i + quarticV B i)
        + 2 * frobSq (quarticU B i) := by
    intro i
    rw [← setIUY_singleton, Phi_pow_four_setIUY hB {i}]
    simp [blkSqU]
  have hEj : ∀ j : Fin (q + 1),
      Phi_pow_re 4 B (setEj q a Y j) =
        (∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j,
           frobSq (blkSqU B (Finset.univ.erase j) i k))
        + frobSq (blkYY B * blkYY B)
        + 2 * ∑ i ∈ Finset.univ.erase j, frobSq (quarticV B i)
        + 2 * ∑ i ∈ Finset.univ.erase j, frobSq (blkYU B i * blkUY B i)
        + 2 * ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
            frobSq (blkUY B i * blkYU B k)
        + 2 * ∑ i ∈ Finset.univ.erase j,
            frobSq (quarticU B i + quarticV B i + (quarticS B i - quarticW B i j))
        + 2 * ∑ r ∈ Finset.univ.erase j,
            frobSq (quarticU B r + (quarticS B r - quarticW B r j)) := by
    intro j
    rw [← setIUY_erase, Phi_pow_four_setIUY hB (Finset.univ.erase j)]
    have herase : ∀ i ∈ Finset.univ.erase j,
        ∑ k ∈ (Finset.univ.erase j).erase i, quarticW B i k = quarticS B i - quarticW B i j := by
      intro i hi
      have hji : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ j⟩
      rw [Finset.erase_right_comm, Finset.sum_erase_eq_sub hji]
      rfl
    have hsum1 : ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + quarticV B i + ∑ k ∈ (Finset.univ.erase j).erase i, quarticW B i k) =
        ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + quarticV B i + (quarticS B i - quarticW B i j)) :=
      Finset.sum_congr rfl fun i hi => by rw [herase i hi]
    have hsum2 : ∑ r ∈ Finset.univ.erase j,
          frobSq (quarticU B r + ∑ i ∈ (Finset.univ.erase j).erase r, quarticW B r i) =
        ∑ r ∈ Finset.univ.erase j,
          frobSq (quarticU B r + (quarticS B r - quarticW B r j)) :=
      Finset.sum_congr rfl fun r hr => by rw [herase r hr]
    rw [hsum1, hsum2]
  have hUY_sub_U : Phi_pow_re 4 B (setUY q a Y) - Phi_pow_re 4 B (setU q a Y) =
      frobSq (blkYY B * blkYY B)
      + 2 * ∑ i : Fin (q + 1), frobSq (quarticV B i)
      + 2 * ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i)
      + 2 * ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k)
      + 2 * ∑ i : Fin (q + 1), frobSq (quarticU B i + quarticV B i + quarticS B i)
      + 2 * ∑ r : Fin (q + 1), frobSq (quarticU B r + quarticS B r) := by
    rw [← setIUY_univ, Phi_pow_four_setIUY hB Finset.univ, Phi_pow_four_setU hB]
    dsimp only [quarticS]
    ring
  -- Helper 1: single-sum multiplicity `∑_j ∑_{i ≠ j} f i = q * ∑_i f i`.
  have hmult1 : ∀ f : Fin (q + 1) → ℝ,
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = (q : ℝ) * ∑ i : Fin (q + 1), f i := by
    intro f
    have h1 : ∀ j, ∑ i ∈ Finset.univ.erase j, f i = (∑ i, f i) - f j := fun j =>
      Finset.sum_erase_eq_sub (Finset.mem_univ j)
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  -- Helper 2: off-diagonal double-sum multiplicity `∑_j ∑_{i ≠ j} ∑_{k ∉ {i, j}} f i k = (q - 1) ∑_i ∑_{k ≠ i} f i k`.
  have hmult2 : ∀ f : Fin (q + 1) → Fin (q + 1) → ℝ,
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i, f i k =
        ((q : ℝ) - 1) * ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, f i k := by
    intro f
    have hinner : ∀ j : Fin (q + 1),
        ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i, f i k =
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, if j = i ∨ j = k then 0 else f i k := by
      intro j
      have herase_filter : ∀ (s : Finset (Fin (q + 1))) (a : Fin (q + 1)),
          s.erase a = s.filter (fun b => b ≠ a) := fun s a => by
        ext b; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      have h1 : ∀ i ∈ Finset.univ.erase j,
          ∑ k ∈ (Finset.univ.erase j).erase i, f i k =
          ∑ k ∈ Finset.univ.erase i, if j = i ∨ j = k then 0 else f i k := by
        intro i hi
        have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
        rw [Finset.erase_right_comm, herase_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by
          by_cases hjk : j = k
          · simp [hjk]
          · simp [hji, hjk, Ne.symm hjk]
      rw [Finset.sum_congr rfl h1, herase_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hcnt : ∑ j : Fin (q + 1), (if j = i ∨ j = k then (0 : ℝ) else f i k) =
        ∑ _j ∈ Finset.univ \ ({i, k} : Finset (Fin (q + 1))), f i k := by
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _)]
      have hite : ∑ j : Fin (q + 1), (if j = i ∨ j = k then (0 : ℝ) else f i k) =
          (∑ j : Fin (q + 1), f i k) - ∑ j ∈ ({i, k} : Finset (Fin (q + 1))), f i k := by
        rw [Finset.sum_pair (Ne.symm hki)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
        rw [← Finset.add_sum_erase _ _ hk_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase i).erase k,
            (if j = i ∨ j = k then (0 : ℝ) else f i k) =
            ∑ _j ∈ (Finset.univ.erase i).erase k, f i k := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : j ≠ k := Finset.ne_of_mem_erase hj
          have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          simp [hji, hjk]
        rw [hrest]
        simp only [true_or, ↓reduceIte, or_true, zero_add]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hk_mem]
        ring
      rw [hite]
    rw [hcnt, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, Finset.card_pair (Ne.symm hki), nsmul_eq_mul]
    have hcard : (((q + 1) - 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      have hq1 : 1 ≤ q := by omega
      rw [show q + 1 - 2 = q - 1 by omega, Nat.cast_sub hq1]; norm_num
    rw [hcard]
  -- Helper 3: `deg_0` exact expansion.
  have hdeg0 :
      -((q : ℝ) / g) * ∑ i : Fin (q + 1), frobSq (blkUU B i i * blkUU B i i) +
      (1 / g) * ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j,
        frobSq (blkSqU B (Finset.univ.erase j) i k) =
      (1 / g) * ∑ j : Fin (q + 1),
        (∑ i ∈ Finset.univ.erase j,
           frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
         ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkSqU B (Finset.univ.erase j) i k))
      + (2 * ((q : ℝ) - 1) / g) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUU B i i * blkUU B i k) := by
    have hsplit_j : ∀ j : Fin (q + 1),
        ∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j,
          frobSq (blkSqU B (Finset.univ.erase j) i k) =
        (∑ i ∈ Finset.univ.erase j, frobSq (blkUU B i i * blkUU B i i)) +
        (2 * ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkUU B i i * blkUU B i k)) +
        (∑ i ∈ Finset.univ.erase j,
           frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ)) +
        (∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkSqU B (Finset.univ.erase j) i k)) := by
      intro j
      have hinner : ∀ i ∈ Finset.univ.erase j,
          ∑ k ∈ Finset.univ.erase j, frobSq (blkSqU B (Finset.univ.erase j) i k) =
            frobSq (blkUU B i i * blkUU B i i) +
            2 * (∑ k ∈ (Finset.univ.erase j).erase i, frobSq (blkUU B i i * blkUU B i k)) +
            frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
            ∑ k ∈ (Finset.univ.erase j).erase i, frobSq (blkSqU B (Finset.univ.erase j) i k) := by
        intro i hi
        rw [← Finset.add_sum_erase _ _ hi]
        have hdiag : blkSqU B (Finset.univ.erase j) i i =
            blkUU B i i * blkUU B i i +
            ∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ := by
          unfold blkSqU
          rw [← Finset.add_sum_erase _ _ hi]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by rw [blkUU_conjTranspose hB i k]
        rw [hdiag, frobSq_add, frobInner_sum_right]
        have hcross : ∀ k ∈ (Finset.univ.erase j).erase i,
            frobInner (blkUU B i i * blkUU B i i) (blkUU B i k * (blkUU B i k)ᴴ) =
              frobSq (blkUU B i i * blkUU B i k) := by
          intro k _
          unfold frobInner frobSq
          congr 1
          rw [Matrix.conjTranspose_mul, blkUU_conjTranspose hB i i, Matrix.conjTranspose_mul,
            blkUU_conjTranspose hB i i]
          calc
            (blkUU B i i * blkUU B i i * (blkUU B i k * (blkUU B i k)ᴴ)).trace
                = ((blkUU B i k)ᴴ * (blkUU B i i * blkUU B i i * blkUU B i k)).trace := by
                    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
            _ = ((blkUU B i k)ᴴ * blkUU B i i * (blkUU B i i * blkUU B i k)).trace := by
                    simp only [Matrix.mul_assoc]
        rw [Finset.sum_congr rfl hcross]
        ring
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hsplit_j, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmult1 (fun i => frobSq (blkUU B i i * blkUU B i i)),
      hmult2 (fun i k => frobSq (blkUU B i i * blkUU B i k))]
    ring
  -- Helper 4: cross-degree inner-product cyclicity.
  have hcross_deg : ∀ i k : Fin (q + 1),
      frobInner (blkUU B i i * blkUU B i k) (blkUY B i * blkYU B k) =
        frobInner (quarticU B i) (quarticW B i k) := by
    intro i k
    rw [frobInner_comm (quarticU B i)]
    unfold frobInner quarticU quarticW
    congr 1
    rw [Matrix.conjTranspose_mul, blkUU_conjTranspose hB i k, blkUU_conjTranspose hB i i,
      Matrix.conjTranspose_mul, blkUY_conjTranspose hB k, blkUU_conjTranspose hB i k]
    calc
      (blkUU B k i * blkUU B i i * (blkUY B i * blkYU B k)).trace
          = (blkYU B k * (blkUU B k i * blkUU B i i * blkUY B i)).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (blkYU B k * blkUU B k i * (blkUU B i i * blkUY B i)).trace := by
              simp only [Matrix.mul_assoc]
  -- Helper 5: expand the completed squares on the RHS.
  have hsq_cross :
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
        frobSq (blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k)) =
      (∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUU B i i * blkUU B i k)) +
      4 * (∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k)) +
      4 * ∑ i : Fin (q + 1), frobInner (quarticU B i) (quarticS B i) := by
    have hterm : ∀ i : Fin (q + 1), ∀ k ∈ Finset.univ.erase i,
        frobSq (blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k)) =
          frobSq (blkUU B i i * blkUU B i k) +
          4 * frobSq (blkUY B i * blkYU B k) +
          4 * frobInner (quarticU B i) (quarticW B i k) := by
      intro i k _
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, frobSq_add, frobSq_smul_real, frobInner_smul_right, hcross_deg]
      ring
    simp_rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (hterm i)),
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← frobInner_sum_right]
    rfl
  -- Helper 6: pairwise variance split on `quarticW B i k`.
  have hvar_W : ∀ i : Fin (q + 1),
      (4 / g) * ∑ k ∈ Finset.univ.erase i, frobSq (quarticW B i k) =
        (4 / ((q : ℝ) * g)) * frobSq (quarticS B i) +
        (4 / ((q : ℝ) * g)) *
          ∑ k ∈ Finset.univ.erase i,
            ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
              frobSq (quarticW B i k - quarticW B i k') := by
    intro i
    have h1 := sum_lt_eq_half_sum_sq (Finset.univ.erase i) (quarticW B i)
    have h2 := frobSq_pairwise_diff_sum (Finset.univ.erase i) (quarticW B i)
    have hcard : ((Finset.univ.erase i).card : ℝ) = (q : ℝ) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    rw [hcard] at h2
    change 2 * _ = _ at h1
    have hrel : ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
          frobSq (quarticW B i k - quarticW B i k') =
        (q : ℝ) * ∑ k ∈ Finset.univ.erase i, frobSq (quarticW B i k) - frobSq (quarticS B i) := by
      dsimp only [quarticS]
      linarith only [h1, h2]
    rw [hrel]
    field_simp [ne_of_gt hqpos, ne_of_gt hgpos]
    ring
  -- Helper 7: exact `3 × 3` LDLᵀ quadratic identity on `(U_i, V_i, S_i)`.
  have hLDL : ∀ i : Fin (q + 1),
      4 * ((q : ℝ) - 1) *
        frobSq (quarticU B i + ((1 / 2 : ℝ) : ℂ) • quarticV B i + quarticS B i)
      + 3 * ((q : ℝ) - 1) *
        frobSq (quarticV B i + ((2 / (3 * g) : ℝ) : ℂ) • quarticS B i)
      + (4 * ((q : ℝ) - 1) * (3 * (q : ℝ) ^ 2 - (q : ℝ) - 3) / (3 * (q : ℝ) * g ^ 2)) *
          frobSq (quarticS B i) =
      4 * ((q : ℝ) - 1) * frobSq (quarticU B i)
      + 4 * ((q : ℝ) - 1) * frobSq (quarticV B i)
      + 4 * ((q : ℝ) - 1) * frobInner (quarticU B i) (quarticV B i)
      + 8 * ((q : ℝ) - 1) * frobInner (quarticU B i) (quarticS B i)
      + (4 * ((q : ℝ) + 2) * ((q : ℝ) - 1) / g) * frobInner (quarticV B i) (quarticS B i)
      + (4 * ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) + 4 / ((q : ℝ) * g)) * frobSq (quarticS B i) := by
    intro i
    rw [frobSq_add, frobSq_add, frobSq_add, frobSq_smul_real, frobSq_smul_real,
      frobInner_add_left, frobInner_smul_left, frobInner_smul_right, frobInner_smul_right]
    field_simp [ne_of_gt hqpos, ne_of_gt hgpos]
    dsimp only [g]
    ring
  -- Now assemble the full identity!
  unfold Esym_pow Esym
  rw [hsq_cross, Finset.sum_congr rfl (fun i _ => hLDL i)]
  simp_rw [hloc, hEj]
  rw [hUY_sub_U]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  -- Apply `weighted_deg2_frobSq` to `U + V` and to `U`!
  have hwUV := weighted_deg2_frobSq hq (fun i => quarticU B i + quarticV B i) (quarticW B)
  have hwU := weighted_deg2_frobSq hq (quarticU B) (quarticW B)
  -- Simplify multiplicities of `V`, `Q_YU`, `B_iY B_Yk`, `B_YY^2`.
  have hmV := hmult1 (fun i => frobSq (quarticV B i))
  have hmQ := hmult1 (fun i => frobSq (blkYU B i * blkUY B i))
  have hmBY := hmult2 (fun i k => frobSq (blkUY B i * blkYU B k))
  have hsum_var : (4 / ((q : ℝ) * g)) *
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
          frobSq (quarticW B i k - quarticW B i k') =
      (4 / g) * (∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (quarticW B i k)) -
      (4 / ((q : ℝ) * g)) * ∑ i : Fin (q + 1), frobSq (quarticS B i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by linarith only [hvar_W i]
  rw [hsum_var]
  -- Expand `frobSq (U + V)` and `frobInner (U + V) S` inside `hwUV`.
  have hUV_exp : ∑ i : Fin (q + 1),
      (((q : ℝ) - 1) * frobSq (quarticU B i + quarticV B i)
       + ((q : ℝ) + 2) * ((q : ℝ) - 1) / g * (2 * frobInner (quarticU B i + quarticV B i) (quarticS B i))
       + ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) * frobSq (quarticS B i)
       + (1 / g) * ∑ j ∈ Finset.univ.erase i, frobSq (quarticW B i j)) =
      ∑ i : Fin (q + 1),
      (((q : ℝ) - 1) * (frobSq (quarticU B i) + frobSq (quarticV B i) +
          2 * frobInner (quarticU B i) (quarticV B i))
       + ((q : ℝ) + 2) * ((q : ℝ) - 1) / g *
          (2 * frobInner (quarticU B i) (quarticS B i) + 2 * frobInner (quarticV B i) (quarticS B i))
       + ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) * frobSq (quarticS B i)
       + (1 / g) * ∑ j ∈ Finset.univ.erase i, frobSq (quarticW B i j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobSq_add, frobInner_add_left]
    ring
  -- Name the scalar sums to close by a pure rational identity!
  set sU2 := ∑ i : Fin (q + 1), frobSq (quarticU B i)
  set sV2 := ∑ i : Fin (q + 1), frobSq (quarticV B i)
  set sS2 := ∑ i : Fin (q + 1), frobSq (quarticS B i)
  set sUV := ∑ i : Fin (q + 1), frobInner (quarticU B i) (quarticV B i)
  set sUS := ∑ i : Fin (q + 1), frobInner (quarticU B i) (quarticS B i)
  set sVS := ∑ i : Fin (q + 1), frobInner (quarticV B i) (quarticS B i)
  set sW2 := ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (quarticW B i k)
  set sQYU := ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i)
  set sBY := ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k)
  set sBB := ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUU B i i * blkUU B i k)
  set sYY := frobSq (blkYY B * blkYY B)
  have hwUV_s :
      -((q : ℝ) / g) * ∑ i : Fin (q + 1), frobSq (quarticU B i + quarticV B i)
      + (1 / g) * ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + quarticV B i + (quarticS B i - quarticW B i j))
      + ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (quarticU B i + quarticV B i + quarticS B i) =
      ((q : ℝ) - 1) * (sU2 + sV2 + 2 * sUV)
      + ((q : ℝ) + 2) * ((q : ℝ) - 1) / g * (2 * sUS + 2 * sVS)
      + ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) * sS2
      + (1 / g) * sW2 := by
    have h := hwUV
    change -((q : ℝ) / g) * ∑ i : Fin (q + 1), frobSq (quarticU B i + quarticV B i)
      + (1 / g) * ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + quarticV B i + (quarticS B i - quarticW B i j))
      + ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (quarticU B i + quarticV B i + quarticS B i) =
      ∑ i : Fin (q + 1),
        (((q : ℝ) - 1) * frobSq (quarticU B i + quarticV B i)
         + ((q : ℝ) + 2) * ((q : ℝ) - 1) / g * (2 * frobInner (quarticU B i + quarticV B i) (quarticS B i))
         + ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) * frobSq (quarticS B i)
         + (1 / g) * ∑ j ∈ Finset.univ.erase i, frobSq (quarticW B i j)) at h
    rw [h, hUV_exp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, sU2, sV2, sUV, sUS, sVS, sS2, sW2]
  have hwU_s :
      -((q : ℝ) / g) * sU2
      + (1 / g) * ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + (quarticS B i - quarticW B i j))
      + ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (quarticU B i + quarticS B i) =
      ((q : ℝ) - 1) * sU2
      + ((q : ℝ) + 2) * ((q : ℝ) - 1) / g * (2 * sUS)
      + ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) * sS2
      + (1 / g) * sW2 := by
    have h := hwU
    change -((q : ℝ) / g) * sU2
      + (1 / g) * ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + (quarticS B i - quarticW B i j))
      + ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (quarticU B i + quarticS B i) =
      ∑ i : Fin (q + 1),
        (((q : ℝ) - 1) * frobSq (quarticU B i)
         + ((q : ℝ) + 2) * ((q : ℝ) - 1) / g * (2 * frobInner (quarticU B i) (quarticS B i))
         + ((q : ℝ) - 1 + ((q : ℝ) - 2) / g) * frobSq (quarticS B i)
         + (1 / g) * ∑ j ∈ Finset.univ.erase i, frobSq (quarticW B i j)) at h
    rw [h]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sU2, sUS, sS2, sW2]
  rw [hmV, hmQ, hmBY]
  have hLHS_rearr :
      -((q : ℝ) / g *
          (∑ x : Fin (q + 1), frobSq (blkUU B x x * blkUU B x x) + ((q + 1 : ℕ) : ℝ) * sYY +
            2 * sV2 + 2 * sQYU + 2 * ∑ i, frobSq (quarticU B i + quarticV B i) + 2 * sU2) -
        1 / g *
          (∑ x : Fin (q + 1), ∑ i ∈ Finset.univ.erase x, ∑ k ∈ Finset.univ.erase x,
              frobSq (blkSqU B (Finset.univ.erase x) i k) + ((q + 1 : ℕ) : ℝ) * sYY +
            2 * ((q : ℝ) * sV2) + 2 * ((q : ℝ) * sQYU) + 2 * (((q : ℝ) - 1) * sBY) +
            2 * ∑ j, ∑ i ∈ Finset.univ.erase j,
              frobSq (quarticU B i + quarticV B i + (quarticS B i - quarticW B i j)) +
            2 * ∑ j, ∑ r ∈ Finset.univ.erase j,
              frobSq (quarticU B r + (quarticS B r - quarticW B r j))) -
        ((q : ℝ) - 1) *
          (sYY + 2 * sV2 + 2 * sQYU + 2 * sBY +
            2 * ∑ i, frobSq (quarticU B i + quarticV B i + quarticS B i) +
            2 * ∑ r, frobSq (quarticU B r + quarticS B r))) =
      (-((q : ℝ) / g) * ∑ i, frobSq (blkUU B i i * blkUU B i i) +
        1 / g * ∑ j, ∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase j,
          frobSq (blkSqU B (Finset.univ.erase j) i k)) +
      2 * (-((q : ℝ) / g) * ∑ i, frobSq (quarticU B i + quarticV B i) +
        1 / g * ∑ j, ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + quarticV B i + (quarticS B i - quarticW B i j)) +
        ((q : ℝ) - 1) * ∑ i, frobSq (quarticU B i + quarticV B i + quarticS B i)) +
      2 * (-((q : ℝ) / g) * sU2 +
        1 / g * ∑ j, ∑ i ∈ Finset.univ.erase j,
          frobSq (quarticU B i + (quarticS B i - quarticW B i j)) +
        ((q : ℝ) - 1) * ∑ i, frobSq (quarticU B i + quarticS B i)) +
      (-((q : ℝ) / g) * ((q : ℝ) + 1) + 1 / g * ((q : ℝ) + 1) + ((q : ℝ) - 1)) * sYY +
      2 * ((q : ℝ) - 1) * sV2 + 2 * ((q : ℝ) - 1) * sQYU +
      (2 * ((q : ℝ) - 1) / g + 2 * ((q : ℝ) - 1)) * sBY := by
    push_cast; ring
  change -((q : ℝ) / g * _ - 1 / g * _ - _) = _
  rw [hLHS_rearr, hdeg0, hwUV_s, hwU_s]
  simp only [Finset.sum_add_distrib]
  dsimp only [g]
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hg_ne : (q : ℝ) + 1 ≠ 0 := ne_of_gt hgpos
  field_simp [hq_ne, hg_ne]
  ring

/-- **UNCONDITIONAL INDEFINITE-HERMITIAN QUARTIC (`x⁴`) TRACIAL SOS THEOREM (`Neon #10 Thm 2.1`):**
    For EVERY complex Hermitian matrix `B = Bᴴ` (arbitrary signature, arbitrary rank, ZERO PSD
    assumption!), every `q ≥ 2`, arbitrary block dimension `a`, and finite core `Y`,
    `Esym^(x⁴)(B) ≤ 0` unconditionally. -/
theorem Esym_quartic_hermitian_nonpos {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) :
    Esym_pow q a 4 B ≤ 0 := by
  have hid := Esym_quartic_hermitian_sos_identity hq hB
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hpoly : (0 : ℝ) < 3 * (q : ℝ) ^ 2 - (q : ℝ) - 3 := by nlinarith
  have ht1 : 0 ≤ (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1),
      (∑ i ∈ Finset.univ.erase j,
         frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
       ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
         frobSq (blkSqU B (Finset.univ.erase j) i k)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg
      (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _))
  have ht2 : 0 ≤ (2 * ((q : ℝ) - 1) / ((q : ℝ) + 1)) *
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
        frobSq (blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k)) :=
    mul_nonneg (div_nonneg (by linarith) (le_of_lt hgpos))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have ht3 : 0 ≤ 2 * ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have ht4 : 0 ≤ (2 * ((q : ℝ) - 2) * ((q : ℝ) - 1) / ((q : ℝ) + 1)) *
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k) :=
    mul_nonneg (div_nonneg (by nlinarith) (le_of_lt hgpos))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have ht5 : 0 ≤ ∑ i : Fin (q + 1),
      (4 * ((q : ℝ) - 1) *
         frobSq (quarticU B i + ((1 / 2 : ℝ) : ℂ) • quarticV B i + quarticS B i)
       + 3 * ((q : ℝ) - 1) *
         frobSq (quarticV B i + ((2 / (3 * ((q : ℝ) + 1)) : ℝ) : ℂ) • quarticS B i)
       + (4 * ((q : ℝ) - 1) * (3 * (q : ℝ) ^ 2 - (q : ℝ) - 3) /
            (3 * (q : ℝ) * ((q : ℝ) + 1) ^ 2)) *
           frobSq (quarticS B i)) := by
    refine Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (by linarith) (frobSq_nonneg _)
    · exact mul_nonneg (by linarith) (frobSq_nonneg _)
    · exact mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (frobSq_nonneg _)
  have ht6 : 0 ≤ (4 / ((q : ℝ) * ((q : ℝ) + 1))) *
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
          frobSq (quarticW B i k - quarticW B i k') :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  linarith only [hid, ht1, ht2, ht3, ht4, ht5, ht6]

/-- **Exact Quartic Equality Rigidity (`Neon #10 Thm 2.1`):**
    For every `q ≥ 2` and every complex Hermitian matrix `B = Bᴴ`,
    `Esym^(x⁴)(B) = 0 ↔ B` is completely block-diagonal (`B = ⨁_i B_{ii} ⊕ B_{YY}`). -/
theorem Esym_quartic_eq_zero_iff {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) :
    Esym_pow q a 4 B = 0 ↔ IsBlockDiagonal B := by
  have hid := Esym_quartic_hermitian_sos_identity hq hB
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hpoly : (0 : ℝ) < 3 * (q : ℝ) ^ 2 - (q : ℝ) - 3 := by nlinarith
  constructor
  · intro hzero
    -- Every nonnegative block on the RHS of `hid` must vanish!
    have ht1 : 0 ≤ (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1),
        (∑ i ∈ Finset.univ.erase j,
           frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
         ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkSqU B (Finset.univ.erase j) i k)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _))
    have ht2 : 0 ≤ (2 * ((q : ℝ) - 1) / ((q : ℝ) + 1)) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
          frobSq (blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k)) :=
      mul_nonneg (div_nonneg (by linarith) (le_of_lt hgpos))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    have ht3 : 0 ≤ 2 * ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    have ht4 : 0 ≤ (2 * ((q : ℝ) - 2) * ((q : ℝ) - 1) / ((q : ℝ) + 1)) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k) :=
      mul_nonneg (div_nonneg (by nlinarith) (le_of_lt hgpos))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    have ht5 : 0 ≤ ∑ i : Fin (q + 1),
        (4 * ((q : ℝ) - 1) *
           frobSq (quarticU B i + ((1 / 2 : ℝ) : ℂ) • quarticV B i + quarticS B i)
         + 3 * ((q : ℝ) - 1) *
           frobSq (quarticV B i + ((2 / (3 * ((q : ℝ) + 1)) : ℝ) : ℂ) • quarticS B i)
         + (4 * ((q : ℝ) - 1) * (3 * (q : ℝ) ^ 2 - (q : ℝ) - 3) /
              (3 * (q : ℝ) * ((q : ℝ) + 1) ^ 2)) *
             frobSq (quarticS B i)) := by
      refine Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg ?_ ?_) ?_
      · exact mul_nonneg (by linarith) (frobSq_nonneg _)
      · exact mul_nonneg (by linarith) (frobSq_nonneg _)
      · exact mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (frobSq_nonneg _)
    have ht6 : 0 ≤ (4 / ((q : ℝ) * ((q : ℝ) + 1))) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
          ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
            frobSq (quarticW B i k - quarticW B i k') :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    have ht1_0 : ∑ j : Fin (q + 1),
        (∑ i ∈ Finset.univ.erase j,
           frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
         ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkSqU B (Finset.univ.erase j) i k)) = 0 := by
      have hprod0 : (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1),
          (∑ i ∈ Finset.univ.erase j,
             frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
           ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
             frobSq (blkSqU B (Finset.univ.erase j) i k)) = 0 := by
        linarith only [hid, hzero, ht1, ht2, ht3, ht4, ht5, ht6]
      exact (mul_eq_zero.mp hprod0).resolve_left (by positivity)
    have ht3_0 : ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i) = 0 := by
      have hprod0 : 2 * ((q : ℝ) - 1) * ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i) = 0 := by
        linarith only [hid, hzero, ht1, ht2, ht3, ht4, ht5, ht6]
      exact (mul_eq_zero.mp hprod0).resolve_left (by linarith)
    constructor
    · -- Off-diagonal `B_{ik} = 0` for all `i ≠ k`: pick `j ∉ {i, k}` (exists since `q + 1 ≥ 3`).
      intro i k hik
      have hex_j : ∃ j : Fin (q + 1), j ≠ i ∧ j ≠ k := by
        have hlt : ({i, k} : Finset (Fin (q + 1))).card < (Finset.univ : Finset (Fin (q + 1))).card := by
          rw [Finset.card_pair hik, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact ⟨j, hj.1, hj.2⟩
      obtain ⟨j, hji, hjk⟩ := hex_j
      have hj_term :
          (∑ i' ∈ Finset.univ.erase j,
             frobSq (∑ k' ∈ (Finset.univ.erase j).erase i', blkUU B i' k' * (blkUU B i' k')ᴴ) +
           ∑ i' ∈ Finset.univ.erase j, ∑ k' ∈ (Finset.univ.erase j).erase i',
             frobSq (blkSqU B (Finset.univ.erase j) i' k')) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => add_nonneg
          (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)).mp
          ht1_0 j (Finset.mem_univ j)
      have hsum_i0 : ∑ i' ∈ Finset.univ.erase j,
          frobSq (∑ k' ∈ (Finset.univ.erase j).erase i', blkUU B i' k' * (blkUU B i' k')ᴴ) = 0 := by
        have hnonneg1 : 0 ≤ ∑ i' ∈ Finset.univ.erase j,
            frobSq (∑ k' ∈ (Finset.univ.erase j).erase i', blkUU B i' k' * (blkUU B i' k')ᴴ) :=
          Finset.sum_nonneg fun _ _ => frobSq_nonneg _
        have hnonneg2 : 0 ≤ ∑ i' ∈ Finset.univ.erase j, ∑ k' ∈ (Finset.univ.erase j).erase i',
            frobSq (blkSqU B (Finset.univ.erase j) i' k') :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _
        linarith only [hj_term, hnonneg1, hnonneg2]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩
      have hmat0 : ∑ k' ∈ (Finset.univ.erase j).erase i, blkUU B i k' * (blkUU B i k')ᴴ = 0 :=
        (frobSq_eq_zero_iff _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobSq_nonneg _).mp hsum_i0 i hi_mem)
      have htr0 : ∑ k' ∈ (Finset.univ.erase j).erase i, frobSq (blkUU B i k') = 0 := by
        have h1 := congr_arg (fun M : Matrix (Fin a) (Fin a) ℂ => (M.trace).re) hmat0
        rw [Matrix.trace_sum, Complex.re_sum, Matrix.trace_zero, Complex.zero_re] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [← frobSq_conjTranspose]
        unfold frobSq
        rw [Matrix.conjTranspose_conjTranspose]
      have hk_mem : k ∈ (Finset.univ.erase j).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩⟩
      exact (frobSq_eq_zero_iff _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobSq_nonneg _).mp htr0 k hk_mem)
    · -- Off-diagonal `B_{iY} = 0` for all `i`: `B_{Yi} B_{iY} = 0 → frobSq B_{iY} = 0 → B_{iY} = 0`.
      intro i
      have hQ0 : blkYU B i * blkUY B i = 0 :=
        (frobSq_eq_zero_iff _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobSq_nonneg _).mp ht3_0 i (Finset.mem_univ i))
      have hf0 : frobSq (blkUY B i) = 0 := by
        unfold frobSq
        rw [blkUY_conjTranspose hB i, hQ0, Matrix.trace_zero, Complex.zero_re]
      exact (frobSq_eq_zero_iff _).mp hf0
  · -- Reverse direction: block-diagonal `B` makes every single term on the RHS of `hid` vanish!
    rintro ⟨hUU, hUY⟩
    have hYU : ∀ k, blkYU B k = 0 := fun k => by
      rw [← blkUY_conjTranspose hB k, hUY k, Matrix.conjTranspose_zero]
    have hU0 : ∀ i, quarticU B i = 0 := fun i => by simp [quarticU, hUY i]
    have hV0 : ∀ i, quarticV B i = 0 := fun i => by simp [quarticV, hUY i]
    have hW0 : ∀ i k, quarticW B i k = 0 := fun i k => by simp [quarticW, hUY k]
    have hS0 : ∀ i, quarticS B i = 0 := fun i => by simp [quarticS, hW0]
    have hblkSq0 : ∀ j, ∀ i ∈ Finset.univ.erase j, ∀ k ∈ (Finset.univ.erase j).erase i,
        blkSqU B (Finset.univ.erase j) i k = 0 := by
      intro j i _ k hk
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      unfold blkSqU
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hri : i = r
      · subst hri; rw [hUU i k (Ne.symm hki), Matrix.mul_zero]
      · rw [hUU i r hri, Matrix.zero_mul]
    have hsumQ0 : ∀ j, ∀ i ∈ Finset.univ.erase j,
        ∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ = 0 := by
      intro j i _
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [hUU i k (Finset.ne_of_mem_erase hk).symm, Matrix.zero_mul]
    have hcross0 : ∀ i, ∀ k ∈ Finset.univ.erase i,
        blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k) = 0 := by
      intro i k hk
      rw [hUU i k (Finset.ne_of_mem_erase hk).symm, hUY i, Matrix.mul_zero, Matrix.zero_mul,
        smul_zero, add_zero]
    have h1 : ∑ j : Fin (q + 1),
        (∑ i ∈ Finset.univ.erase j,
           frobSq (∑ k ∈ (Finset.univ.erase j).erase i, blkUU B i k * (blkUU B i k)ᴴ) +
         ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
           frobSq (blkSqU B (Finset.univ.erase j) i k)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [Finset.sum_eq_zero (fun i hi => by rw [hsumQ0 j i hi, frobSq_zero]),
          Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero fun k hk => by
            rw [hblkSq0 j i hi k hk, frobSq_zero]), add_zero]
    have h2 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
        frobSq (blkUU B i i * blkUU B i k + (2 : ℂ) • (blkUY B i * blkYU B k)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk => by rw [hcross0 i k hk, frobSq_zero]
    have h3 : ∑ i : Fin (q + 1), frobSq (blkYU B i * blkUY B i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hUY i, Matrix.mul_zero, frobSq_zero]
    have h4 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i, frobSq (blkUY B i * blkYU B k) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
        rw [hUY i, Matrix.zero_mul, frobSq_zero]
    have h5 : ∑ i : Fin (q + 1),
        (4 * ((q : ℝ) - 1) *
           frobSq (quarticU B i + ((1 / 2 : ℝ) : ℂ) • quarticV B i + quarticS B i)
         + 3 * ((q : ℝ) - 1) *
           frobSq (quarticV B i + ((2 / (3 * ((q : ℝ) + 1)) : ℝ) : ℂ) • quarticS B i)
         + (4 * ((q : ℝ) - 1) * (3 * (q : ℝ) ^ 2 - (q : ℝ) - 3) /
              (3 * (q : ℝ) * ((q : ℝ) + 1) ^ 2)) *
             frobSq (quarticS B i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hU0 i, hV0 i, hS0 i, frobSq_zero]
    have h6 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).filter (fun m => k < m),
          frobSq (quarticW B i k - quarticW B i k') = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun k' _ => by simp [hW0, frobSq_zero]
    rw [h1, h2, h3, h4, h5, h6] at hid
    linarith only [hid]

end CubicAndQuarticSOS

/-! ## Section 5: Exact Block-Diagonal `FENCHEL-EXACT` Convex Splitting (`Neon #10 Thm 2.2`) -/

section FenchelExact

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Matrix `M` is supported on coordinate subset `S`: all entries outside `S × S` vanish. -/
def SupportedOn {ι : Type*} (M : Matrix ι ι ℂ) (S : Finset ι) : Prop :=
  ∀ x y : ι, (x ∉ S ∨ y ∉ S) → M x y = 0

/-- Block-diagonal sum `Z_U = ⨁_i U_i`. -/
def fenchelZU {q a : ℕ}
    (U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) :
    Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
  ∑ i : Fin (q + 1), U i

/-- Explicit PSD convex-splitting witness `W_j = ∑_{i ≠ j} ((1/q) Z_i + ((q-1)/q) U_i)`
    (`Neon #10 (2.6)`). -/
noncomputable def fenchelWj {q a : ℕ}
    (Z U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (j : Fin (q + 1)) : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
  ∑ i ∈ Finset.univ.erase j,
    (Complex.ofReal (1 / (q : ℝ)) • Z i + Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • U i)

/-- Explicit global PSD convex-splitting witness `W = ∑_i ((1/(q+1)) Z_i + (q/(q+1)) U_i)`
    (`Neon #10 (2.6)`). -/
noncomputable def fenchelW {q a : ℕ}
    (Z U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) :
    Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
  ∑ i : Fin (q + 1),
    (Complex.ofReal (1 / ((q : ℝ) + 1)) • Z i + Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) • U i)

omit [DecidableEq Y] in
/-- Blockwise Frobenius decomposition for any block matrix on `ℋ_U ⊕ ℋ_Y`. -/
lemma frobSq_block_decomp {q a : ℕ} (M : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) :
    frobSq M =
      (∑ i : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU M i k))
      + (∑ i : Fin (q + 1), frobSq (blkUY M i))
      + (∑ k : Fin (q + 1), frobSq (blkYU M k))
      + frobSq (blkYY M) := by
  rw [frobSq_eq_sum]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin (q + 1), ∑ α : Fin a, ∑ k : Fin (q + 1), ∑ β : Fin a,
      Complex.normSq (M (Sum.inl (i, α)) (Sum.inl (k, β)))) =
      ∑ i : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU M i k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (frobSq_eq_sum (blkUU M i k)).symm
  have h2 : (∑ i : Fin (q + 1), ∑ α : Fin a, ∑ y : Y,
      Complex.normSq (M (Sum.inl (i, α)) (Sum.inr y))) =
      ∑ i : Fin (q + 1), frobSq (blkUY M i) :=
    Finset.sum_congr rfl fun i _ => (frobSq_eq_sum (blkUY M i)).symm
  have h3 : (∑ y : Y, ∑ k : Fin (q + 1), ∑ β : Fin a,
      Complex.normSq (M (Sum.inr y) (Sum.inl (k, β)))) =
      ∑ k : Fin (q + 1), frobSq (blkYU M k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (frobSq_eq_sum (blkYU M k)).symm
  have h4 : (∑ y₁ : Y, ∑ y₂ : Y, Complex.normSq (M (Sum.inr y₁) (Sum.inr y₂))) =
      frobSq (blkYY M) := (frobSq_eq_sum (blkYY M)).symm
  rw [h1, h2, h3, h4]
  ring

omit [DecidableEq Y] in
private lemma frobSq_fenchelWj {q a : ℕ}
    (Z U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_herm : ∀ i, (Z i).IsHermitian)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hU_herm : ∀ i, (U i).IsHermitian)
    (hU_supp : ∀ i, SupportedOn (U i) (setBlock q a Y i))
    (j : Fin (q + 1)) :
    frobSq (fenchelWj Z U j) =
      (∑ i ∈ Finset.univ.erase j,
         frobSq (Complex.ofReal (1 / (q : ℝ)) • blkUU (Z i) i i +
           Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • blkUU (U i) i i))
      + 2 * (1 / (q : ℝ)) ^ 2 * (∑ i ∈ Finset.univ.erase j, frobSq (blkUY (Z i) i))
      + (1 / (q : ℝ)) ^ 2 * frobSq ((∑ i : Fin (q + 1), blkYY (Z i)) - blkYY (Z j)) := by
  have hWj_herm : (fenchelWj Z U j).IsHermitian := by
    unfold fenchelWj Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, (hZ_herm i).eq, (hU_herm i).eq]
  have hZ_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (Z i) r k = 0 := fun i r k hrk => by
    ext α β; exact hZ_supp i (Sum.inl (r, α)) (Sum.inl (k, β)) (hrk.imp (fun h => by simp [setLocal, h]) (fun h => by simp [setLocal, h]))
  have hZ_UY_0 : ∀ i r, r ≠ i → blkUY (Z i) r = 0 := fun i r hri => by
    ext α y; exact hZ_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inl (by simp [setLocal, hri]))
  have hU_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (U i) r k = 0 := fun i r k hrk => by
    ext α β; exact hU_supp i (Sum.inl (r, α)) (Sum.inl (k, β)) (hrk.imp (fun h => by simp [setBlock, h]) (fun h => by simp [setBlock, h]))
  have hU_UY_0 : ∀ i r, blkUY (U i) r = 0 := fun i r => by
    ext α y; exact hU_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inr (by simp [setBlock]))
  have hU_YY_0 : ∀ i, blkYY (U i) = 0 := fun i => by
    ext y₁ y₂; exact hU_supp i (Sum.inr y₁) (Sum.inr y₂) (Or.inl (by simp [setBlock]))
  rw [frobSq_block_decomp (fenchelWj Z U j)]
  have hblkUU : ∀ r k, blkUU (fenchelWj Z U j) r k =
      if r = k ∧ r ≠ j then
        Complex.ofReal (1 / (q : ℝ)) • blkUU (Z r) r r +
          Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • blkUU (U r) r r
      else 0 := by
    intro r k; ext α β
    simp only [blkUU, fenchelWj, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases h : r = k ∧ r ≠ j
    · rcases h with ⟨rfl, hrj⟩
      have hr_mem : r ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩
      rw [Finset.sum_eq_single r]
      · simp [blkUU, hrj]
      · intro i _ hir
        have h1 := congr_fun (congr_fun (hZ_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
        have h2 := congr_fun (congr_fun (hU_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
        simp only [blkUU, Matrix.zero_apply] at h1 h2; rw [h1, h2]; simp
      · intro hm; exact False.elim (hm hr_mem)
    · simp only [h, ↓reduceIte, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hor : r ≠ i ∨ k ≠ i := by
        by_contra hboth; push Not at hboth; rcases hboth with ⟨rfl, rfl⟩; exact h ⟨rfl, hij⟩
      have h1 := congr_fun (congr_fun (hZ_UU_0 i r k hor) α) β
      have h2 := congr_fun (congr_fun (hU_UU_0 i r k hor) α) β
      simp only [blkUU, Matrix.zero_apply] at h1 h2; rw [h1, h2]; simp
  have hblkUY : ∀ r, blkUY (fenchelWj Z U j) r =
      if r ≠ j then Complex.ofReal (1 / (q : ℝ)) • blkUY (Z r) r else 0 := by
    intro r; ext α y
    simp only [blkUY, fenchelWj, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases hrj : r ≠ j
    · have hr_mem : r ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩
      rw [Finset.sum_eq_single r]
      · have h2 := congr_fun (congr_fun (hU_UY_0 r r) α) y
        simp only [blkUY, Matrix.zero_apply] at h2; rw [h2]; simp [blkUY, hrj]
      · intro i _ hir
        have h1 := congr_fun (congr_fun (hZ_UY_0 i r (Ne.symm hir)) α) y
        have h2 := congr_fun (congr_fun (hU_UY_0 i r) α) y
        simp only [blkUY, Matrix.zero_apply] at h1 h2; rw [h1, h2]; simp
      · intro hm; exact False.elim (hm hr_mem)
    · simp only [hrj, ↓reduceIte, Matrix.zero_apply]
      push Not at hrj; subst hrj
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 := congr_fun (congr_fun (hZ_UY_0 i r (Finset.ne_of_mem_erase hi).symm) α) y
      have h2 := congr_fun (congr_fun (hU_UY_0 i r) α) y
      simp only [blkUY, Matrix.zero_apply] at h1 h2; rw [h1, h2]; simp
  have hblkYY : blkYY (fenchelWj Z U j) =
      Complex.ofReal (1 / (q : ℝ)) • ((∑ i : Fin (q + 1), blkYY (Z i)) - blkYY (Z j)) := by
    ext y₁ y₂
    simp only [blkYY, fenchelWj, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul]
    have hterm : ∀ i ∈ Finset.univ.erase j,
        Complex.ofReal (1 / (q : ℝ)) * Z i (Sum.inr y₁) (Sum.inr y₂) +
          Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) * U i (Sum.inr y₁) (Sum.inr y₂) =
        Complex.ofReal (1 / (q : ℝ)) * blkYY (Z i) y₁ y₂ := fun i _ => by
      have h0 := congr_fun (congr_fun (hU_YY_0 i) y₁) y₂
      simp only [blkYY, Matrix.zero_apply] at h0; rw [h0]; simp [blkYY]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    rfl
  have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (fenchelWj Z U j) r k) =
      ∑ i ∈ Finset.univ.erase j,
        frobSq (Complex.ofReal (1 / (q : ℝ)) • blkUU (Z i) i i +
          Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • blkUU (U i) i i) := by
    have h1 : ∀ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (fenchelWj Z U j) r k) =
        if r ≠ j then frobSq (Complex.ofReal (1 / (q : ℝ)) • blkUU (Z r) r r +
          Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • blkUU (U r) r r) else 0 := by
      intro r
      rw [Finset.sum_eq_single r]
      · by_cases hrj : r ≠ j <;> simp [hblkUU, hrj, frobSq_zero]
      · intro k _ hkr; rw [hblkUU r k]; simp [hkr.symm, frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    simp_rw [h1]
    rw [← Finset.sum_filter]
    have heq : Finset.univ.filter (fun r : Fin (q + 1) => r ≠ j) = Finset.univ.erase j := by
      ext r; simp [Finset.mem_erase, Finset.mem_filter]
    rw [heq]
  have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (fenchelWj Z U j) r) =
      (1 / (q : ℝ)) ^ 2 * ∑ i ∈ Finset.univ.erase j, frobSq (blkUY (Z i) i) := by
    have h1 : ∀ r : Fin (q + 1), frobSq (blkUY (fenchelWj Z U j) r) =
        if r ≠ j then (1 / (q : ℝ)) ^ 2 * frobSq (blkUY (Z r) r) else 0 := by
      intro r; rw [hblkUY r]
      split_ifs
      · exact frobSq_smul_real (1 / (q : ℝ)) (blkUY (Z r) r)
      · exact frobSq_zero
    simp_rw [h1]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have heq : Finset.univ.filter (fun r : Fin (q + 1) => r ≠ j) = Finset.univ.erase j := by
      ext r; simp [Finset.mem_erase, Finset.mem_filter]
    rw [heq]
  have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (fenchelWj Z U j) r) =
      ∑ r : Fin (q + 1), frobSq (blkUY (fenchelWj Z U j) r) :=
    Finset.sum_congr rfl fun r _ => by rw [← blkUY_conjTranspose hWj_herm r, frobSq_conjTranspose]
  rw [hUU, hYU, hUY, hblkYY, frobSq_smul_real]
  ring

omit [DecidableEq Y] in
private lemma frobSq_fenchelW {q a : ℕ}
    (Z U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_herm : ∀ i, (Z i).IsHermitian)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hU_herm : ∀ i, (U i).IsHermitian)
    (hU_supp : ∀ i, SupportedOn (U i) (setBlock q a Y i)) :
    frobSq (fenchelW Z U) =
      (∑ i : Fin (q + 1),
         frobSq (Complex.ofReal (1 / ((q : ℝ) + 1)) • blkUU (Z i) i i +
           Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) • blkUU (U i) i i))
      + 2 * (1 / ((q : ℝ) + 1)) ^ 2 * (∑ i : Fin (q + 1), frobSq (blkUY (Z i) i))
      + (1 / ((q : ℝ) + 1)) ^ 2 * frobSq (∑ i : Fin (q + 1), blkYY (Z i)) := by
  have hW_herm : (fenchelW Z U).IsHermitian := by
    unfold fenchelW Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, (hZ_herm i).eq, (hU_herm i).eq]
  have hZ_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (Z i) r k = 0 := fun i r k hrk => by
    ext α β; exact hZ_supp i (Sum.inl (r, α)) (Sum.inl (k, β)) (hrk.imp (fun h => by simp [setLocal, h]) (fun h => by simp [setLocal, h]))
  have hZ_UY_0 : ∀ i r, r ≠ i → blkUY (Z i) r = 0 := fun i r hri => by
    ext α y; exact hZ_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inl (by simp [setLocal, hri]))
  have hU_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (U i) r k = 0 := fun i r k hrk => by
    ext α β; exact hU_supp i (Sum.inl (r, α)) (Sum.inl (k, β)) (hrk.imp (fun h => by simp [setBlock, h]) (fun h => by simp [setBlock, h]))
  have hU_UY_0 : ∀ i r, blkUY (U i) r = 0 := fun i r => by
    ext α y; exact hU_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inr (by simp [setBlock]))
  have hU_YY_0 : ∀ i, blkYY (U i) = 0 := fun i => by
    ext y₁ y₂; exact hU_supp i (Sum.inr y₁) (Sum.inr y₂) (Or.inl (by simp [setBlock]))
  rw [frobSq_block_decomp (fenchelW Z U)]
  have hblkUU : ∀ r k, blkUU (fenchelW Z U) r k =
      if r = k then
        Complex.ofReal (1 / ((q : ℝ) + 1)) • blkUU (Z r) r r +
          Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) • blkUU (U r) r r
      else 0 := by
    intro r k; ext α β
    simp only [blkUU, fenchelW, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply]
    by_cases hrk : r = k
    · subst hrk
      rw [Finset.sum_eq_single r]
      · simp [blkUU]
      · intro i _ hir
        have h1 := congr_fun (congr_fun (hZ_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
        have h2 := congr_fun (congr_fun (hU_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
        simp only [blkUU, Matrix.zero_apply] at h1 h2; rw [h1, h2]; simp
      · intro hm; exact False.elim (hm (Finset.mem_univ r))
    · simp only [hrk, ↓reduceIte, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hor : r ≠ i ∨ k ≠ i := by
        by_contra hboth; push Not at hboth; rcases hboth with ⟨rfl, rfl⟩; exact hrk rfl
      have h1 := congr_fun (congr_fun (hZ_UU_0 i r k hor) α) β
      have h2 := congr_fun (congr_fun (hU_UU_0 i r k hor) α) β
      simp only [blkUU, Matrix.zero_apply] at h1 h2; rw [h1, h2]; simp
  have hblkUY : ∀ r, blkUY (fenchelW Z U) r = Complex.ofReal (1 / ((q : ℝ) + 1)) • blkUY (Z r) r := by
    intro r; ext α y
    simp only [blkUY, fenchelW, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply]
    rw [Finset.sum_eq_single r]
    · have h2 := congr_fun (congr_fun (hU_UY_0 r r) α) y
      simp only [blkUY, Matrix.zero_apply] at h2; rw [h2]; simp
    · intro i _ hir
      have h1 := congr_fun (congr_fun (hZ_UY_0 i r (Ne.symm hir)) α) y
      have h2 := congr_fun (congr_fun (hU_UY_0 i r) α) y
      simp only [blkUY, Matrix.zero_apply] at h1 h2; rw [h1, h2]; simp
    · intro hm; exact False.elim (hm (Finset.mem_univ r))
  have hblkYY : blkYY (fenchelW Z U) =
      Complex.ofReal (1 / ((q : ℝ) + 1)) • (∑ i : Fin (q + 1), blkYY (Z i)) := by
    ext y₁ y₂
    simp only [blkYY, fenchelW, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ i : Fin (q + 1),
        Complex.ofReal (1 / ((q : ℝ) + 1)) * Z i (Sum.inr y₁) (Sum.inr y₂) +
          Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) * U i (Sum.inr y₁) (Sum.inr y₂) =
        Complex.ofReal (1 / ((q : ℝ) + 1)) * blkYY (Z i) y₁ y₂ := fun i => by
      have h0 := congr_fun (congr_fun (hU_YY_0 i) y₁) y₂
      simp only [blkYY, Matrix.zero_apply] at h0; rw [h0]; simp [blkYY]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    rfl
  have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (fenchelW Z U) r k) =
      ∑ i : Fin (q + 1),
        frobSq (Complex.ofReal (1 / ((q : ℝ) + 1)) • blkUU (Z i) i i +
          Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) • blkUU (U i) i i) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp [hblkUU]
    · intro k _ hkr; rw [hblkUU r k]; simp [hkr.symm, frobSq_zero]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (fenchelW Z U) r) =
      (1 / ((q : ℝ) + 1)) ^ 2 * ∑ i : Fin (q + 1), frobSq (blkUY (Z i) i) := by
    simp_rw [hblkUY, frobSq_smul_real, ← Finset.mul_sum]
  have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (fenchelW Z U) r) =
      ∑ r : Fin (q + 1), frobSq (blkUY (fenchelW Z U) r) :=
    Finset.sum_congr rfl fun r _ => by rw [← blkUY_conjTranspose hW_herm r, frobSq_conjTranspose]
  rw [hUU, hYU, hUY, hblkYY, frobSq_smul_real]
  ring

omit [DecidableEq Y] in
/-- **Unconditional Block-Diagonal-Core `FENCHEL-EXACT` Convex Splitting Theorem
    (`Neon #10 Thm 2.2` eqs. (2.6)–(2.7)):**
    For every `q ≥ 2`, block dimension `a`, finite core `Y`, every tuple of complex PSD matrices
    `Z_i ⪰ 0` supported on `{i} ∪ Y` (`i ∈ Fin (q+1)`), and every block-diagonal PSD matrix
    `Z_U = ⨁_i U_i ⪰ 0` (`U_i ⪰ 0` supported on `{i}`):
    1. Every `W_j` (`j ∈ Fin (q+1)`) and `W` are manifestly PSD (`PosSemidef`).
    2. Every `W_j` is supported on `E_j = (U \ {j}) ∪ Y`.
    3. Exact linear balance: `∑_j W_j + (q² - 1) W = q ∑_i Z_i + (q² - 1) Z_U`.
    4. Exact nonnegative Frobenius variance defect identity (`Neon #10 (2.7)`):
       `(q ∑_i ‖Z_i‖_F² + (q² - 1) ‖Z_U‖_F²) - (∑_j ‖W_j‖_F² + (q² - 1) ‖W‖_F²)`
       `= ((q³ - 1) / (q (q + 1))) * (∑_i (‖A_i - U_i‖_F² + 2 ‖B_i‖_F²) + (1/q) ∑_{i < k} ‖C_i - C_k‖_F²)`.
    5. `FENCHEL-EXACT` Frobenius inequality:
       `∑_j ‖W_j‖_F² + (q² - 1) ‖W‖_F² ≤ q ∑_i ‖Z_i‖_F² + (q² - 1) ‖Z_U‖_F²`. -/
theorem fenchel_exact_block_diagonal {q a : ℕ} (hq : 2 ≤ q)
    (Z U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hU_psd : ∀ i, (U i).PosSemidef)
    (hU_supp : ∀ i, SupportedOn (U i) (setBlock q a Y i)) :
    (∀ j, (fenchelWj Z U j).PosSemidef) ∧
    (fenchelW Z U).PosSemidef ∧
    (∀ j, SupportedOn (fenchelWj Z U j) (setEj q a Y j)) ∧
    (∑ j : Fin (q + 1), fenchelWj Z U j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • fenchelW Z U =
      ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
      ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • fenchelZU U) ∧
    (((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelZU U)) -
     (∑ j : Fin (q + 1), frobSq (fenchelWj Z U j) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelW Z U)) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        ((∑ i : Fin (q + 1),
            (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i))) +
         (1 / (q : ℝ)) *
            ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
              frobSq (blkYY (Z i) - blkYY (Z k)))) ∧
    (∑ j : Fin (q + 1), frobSq (fenchelWj Z U j) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelW Z U) ≤
      (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelZU U)) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  -- (1) PSD of `W_j` and `W`.
  have hWj_psd : ∀ j, (fenchelWj Z U j).PosSemidef := fun j =>
    Matrix.posSemidef_sum _ fun i _ =>
      (posSemidef_smul_real (by positivity) (hZ_psd i)).add
        (posSemidef_smul_real (div_nonneg (by linarith) (le_of_lt hqpos)) (hU_psd i))
  have hW_psd : (fenchelW Z U).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ =>
      (posSemidef_smul_real (by positivity) (hZ_psd i)).add
        (posSemidef_smul_real (by positivity) (hU_psd i))
  -- (2) Support of `W_j` on `E_j`.
  have hWj_supp : ∀ j, SupportedOn (fenchelWj Z U j) (setEj q a Y j) := by
    intro j x y hxy
    unfold fenchelWj
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hloc_sub : setLocal q a Y i ⊆ setEj q a Y j := fun z hz => by
      cases z with
      | inl ka =>
        simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hz
        simp [setEj, hz, hij]
      | inr _ => simp [setEj]
    have hblk_sub : setBlock q a Y i ⊆ setEj q a Y j := fun z hz => by
      cases z with
      | inl ka =>
        simp only [setBlock, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hz
        simp [setEj, hz, hij]
      | inr _ => simp [setBlock] at hz
    have hZ0 : Z i x y = 0 := hZ_supp i x y (hxy.imp (fun hx h => hx (hloc_sub h)) (fun hy h => hy (hloc_sub h)))
    have hU0 : U i x y = 0 := hU_supp i x y (hxy.imp (fun hx h => hx (hblk_sub h)) (fun hy h => hy (hblk_sub h)))
    rw [hZ0, hU0]; ring
  -- (3) Exact linear balance.
  have hlin : ∑ j : Fin (q + 1), fenchelWj Z U j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • fenchelW Z U =
      ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
      ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • fenchelZU U := by
    have hsum_erase_mat : ∀ f : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ,
        ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = ((q : ℝ) : ℂ) • ∑ i : Fin (q + 1), f i := by
      intro f
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : ∀ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i x y = (∑ i, f i x y) - f j x y :=
        fun j => Finset.sum_erase_eq_sub (Finset.mem_univ j)
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Complex.ofReal_natCast]
      ring
    unfold fenchelWj fenchelW fenchelZU
    rw [hsum_erase_mat]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hqc : ((q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
    have hgc : ((q : ℝ) : ℂ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hgpos
    push_cast
    field_simp [hqc, hgc]
    ring
  -- (4) Exact Frobenius variance defect identity!
  let A : Fin (q + 1) → Matrix (Fin a) (Fin a) ℂ := fun i => blkUU (Z i) i i
  let B : Fin (q + 1) → Matrix (Fin a) Y ℂ := fun i => blkUY (Z i) i
  let C : Fin (q + 1) → Matrix Y Y ℂ := fun i => blkYY (Z i)
  let Ub : Fin (q + 1) → Matrix (Fin a) (Fin a) ℂ := fun i => blkUU (U i) i i
  let SY : Matrix Y Y ℂ := ∑ i : Fin (q + 1), C i
  -- Block formulas for `Z i` and `U i`.
  have hZ_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (Z i) r k = 0 := by
    intro i r k hrk
    ext α β
    exact hZ_supp i (Sum.inl (r, α)) (Sum.inl (k, β)) (by
      rcases hrk with h | h
      · left; simp [setLocal, h]
      · right; simp [setLocal, h])
  have hZ_UY_0 : ∀ i r, r ≠ i → blkUY (Z i) r = 0 := by
    intro i r hri
    ext α y
    exact hZ_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inl (by simp [setLocal, hri]))
  have hZ_YU_0 : ∀ i r, r ≠ i → blkYU (Z i) r = 0 := by
    intro i r hri
    ext y α
    exact hZ_supp i (Sum.inr y) (Sum.inl (r, α)) (Or.inr (by simp [setLocal, hri]))
  have hU_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (U i) r k = 0 := by
    intro i r k hrk
    ext α β
    exact hU_supp i (Sum.inl (r, α)) (Sum.inl (k, β)) (by
      rcases hrk with h | h
      · left; simp [setBlock, h]
      · right; simp [setBlock, h])
  have hU_UY_0 : ∀ i r, blkUY (U i) r = 0 := by
    intro i r; ext α y; exact hU_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inr (by simp [setBlock]))
  have hU_YU_0 : ∀ i r, blkYU (U i) r = 0 := by
    intro i r; ext y α; exact hU_supp i (Sum.inr y) (Sum.inl (r, α)) (Or.inl (by simp [setBlock]))
  have hU_YY_0 : ∀ i, blkYY (U i) = 0 := by
    intro i; ext y₁ y₂; exact hU_supp i (Sum.inr y₁) (Sum.inr y₂) (Or.inl (by simp [setBlock]))
  -- Frobenius norm of `Z i`:
  have hfrob_Z : ∀ i, frobSq (Z i) = frobSq (A i) + 2 * frobSq (B i) + frobSq (C i) := by
    intro i
    rw [frobSq_block_decomp (Z i)]
    have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (Z i) r k) = frobSq (A i) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · intro k _ hki; rw [hZ_UU_0 i i k (Or.inr hki), frobSq_zero]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      · intro r _ hri
        exact Finset.sum_eq_zero fun k _ => by rw [hZ_UU_0 i r k (Or.inl hri), frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (Z i) r) = frobSq (B i) := by
      rw [Finset.sum_eq_single i]
      · intro r _ hri; rw [hZ_UY_0 i r hri, frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (Z i) r) = frobSq (B i) := by
      rw [Finset.sum_eq_single i]
      · rw [← blkUY_conjTranspose (hZ_psd i).isHermitian i, frobSq_conjTranspose]
      · intro r _ hri; rw [hZ_YU_0 i r hri, frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    rw [hUU, hUY, hYU]; ring
  -- Frobenius norm of `Z_U`:
  have hfrob_ZU : frobSq (fenchelZU U) = ∑ i : Fin (q + 1), frobSq (Ub i) := by
    rw [frobSq_block_decomp (fenchelZU U)]
    have hblkUU : ∀ r k, blkUU (fenchelZU U) r k = if r = k then Ub r else 0 := by
      intro r k
      ext α β
      simp only [blkUU, fenchelZU, Matrix.sum_apply]
      by_cases hrk : r = k
      · subst hrk
        rw [Finset.sum_eq_single r]
        · simp [Ub, blkUU]
        · intro i _ hir; exact congr_fun (congr_fun (hU_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
        · intro h; exact False.elim (h (Finset.mem_univ r))
      · simp only [hrk, ↓reduceIte, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hir : r = i
        · subst hir; exact congr_fun (congr_fun (hU_UU_0 r r k (Or.inr (Ne.symm hrk))) α) β
        · exact congr_fun (congr_fun (hU_UU_0 i r k (Or.inl hir)) α) β
    have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (fenchelZU U) r k) =
        ∑ i : Fin (q + 1), frobSq (Ub i) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp [hblkUU]
      · intro k _ hkr; rw [hblkUU r k]; simp [hkr.symm, frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (fenchelZU U) r) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have : blkUY (fenchelZU U) r = 0 := by
          ext α y; simp only [blkUY, fenchelZU, Matrix.sum_apply, Matrix.zero_apply]
          exact Finset.sum_eq_zero fun i _ => congr_fun (congr_fun (hU_UY_0 i r) α) y
        rw [this, frobSq_zero]
    have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (fenchelZU U) r) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have : blkYU (fenchelZU U) r = 0 := by
          ext y α; simp only [blkYU, fenchelZU, Matrix.sum_apply, Matrix.zero_apply]
          exact Finset.sum_eq_zero fun i _ => congr_fun (congr_fun (hU_YU_0 i r) y) α
        rw [this, frobSq_zero]
    have hYY : frobSq (blkYY (fenchelZU U)) = 0 := by
      have : blkYY (fenchelZU U) = 0 := by
        ext y₁ y₂; simp only [blkYY, fenchelZU, Matrix.sum_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun i _ => congr_fun (congr_fun (hU_YY_0 i) y₁) y₂
      rw [this, frobSq_zero]
    rw [hUU, hUY, hYU, hYY]; ring
  -- Frobenius norm of `W_j` and `W` via helper lemmas:
  have hfrob_Wj : ∀ j, frobSq (fenchelWj Z U j) =
      (∑ i ∈ Finset.univ.erase j,
         frobSq (Complex.ofReal (1 / (q : ℝ)) • A i +
           Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • Ub i))
      + 2 * (1 / (q : ℝ)) ^ 2 * (∑ i ∈ Finset.univ.erase j, frobSq (B i))
      + (1 / (q : ℝ)) ^ 2 * frobSq (SY - C j) := fun j =>
    frobSq_fenchelWj Z U (fun i => (hZ_psd i).isHermitian) hZ_supp
      (fun i => (hU_psd i).isHermitian) hU_supp j
  have hfrob_W : frobSq (fenchelW Z U) =
      (∑ i : Fin (q + 1),
         frobSq (Complex.ofReal (1 / ((q : ℝ) + 1)) • A i +
           Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) • Ub i))
      + 2 * (1 / ((q : ℝ) + 1)) ^ 2 * (∑ i : Fin (q + 1), frobSq (B i))
      + (1 / ((q : ℝ) + 1)) ^ 2 * frobSq SY :=
    frobSq_fenchelW Z U (fun i => (hZ_psd i).isHermitian) hZ_supp
      (fun i => (hU_psd i).isHermitian) hU_supp
  -- Variance identities on `(i, i)` and `(Y, Y)` blocks!
  have hmult1 : ∀ f : Fin (q + 1) → ℝ,
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = (q : ℝ) * ∑ i : Fin (q + 1), f i := by
    intro f
    have h1 : ∀ j, ∑ i ∈ Finset.univ.erase j, f i = (∑ i, f i) - f j := fun j =>
      Finset.sum_erase_eq_sub (Finset.mem_univ j)
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  have hvar_ii_1 : ∀ i,
      frobSq (Complex.ofReal (1 / (q : ℝ)) • A i +
        Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • Ub i) =
      (1 / (q : ℝ)) * frobSq (A i) + (1 - 1 / (q : ℝ)) * frobSq (Ub i) -
      (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) * frobSq (A i - Ub i) := by
    intro i
    have hcoef : (((q : ℝ) - 1) / (q : ℝ)) = 1 - 1 / (q : ℝ) := by
      field_simp [ne_of_gt hqpos]
    rw [hcoef]
    exact frobSq_convexComb_variance (1 / (q : ℝ)) (A i) (Ub i)
  have hvar_ii_2 : ∀ i,
      frobSq (Complex.ofReal (1 / ((q : ℝ) + 1)) • A i +
        Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) • Ub i) =
      (1 / ((q : ℝ) + 1)) * frobSq (A i) + (1 - 1 / ((q : ℝ) + 1)) * frobSq (Ub i) -
      (1 / ((q : ℝ) + 1)) * (1 - 1 / ((q : ℝ) + 1)) * frobSq (A i - Ub i) := by
    intro i
    have hcoef : ((q : ℝ) / ((q : ℝ) + 1)) = 1 - 1 / ((q : ℝ) + 1) := by
      field_simp [ne_of_gt hgpos]; ring
    rw [hcoef]
    exact frobSq_convexComb_variance (1 / ((q : ℝ) + 1)) (A i) (Ub i)
  have hvar_YY_sum : ∑ j : Fin (q + 1), frobSq (SY - C j) =
      ((q : ℝ) - 1) * frobSq SY + ∑ j : Fin (q + 1), frobSq (C j) := by
    simp_rw [frobSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← frobInner_sum_right]
    change (((q + 1 : ℕ) : ℝ) * frobSq SY + ∑ j, frobSq (C j)) - 2 * frobInner SY SY = _
    rw [frobInner_self]
    push_cast; ring
  have hSY_var : frobSq SY =
      ((q : ℝ) + 1) * (∑ i : Fin (q + 1), frobSq (C i)) -
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m), frobSq (C i - C k) := by
    have h1 := sum_lt_eq_half_sum_sq (Finset.univ : Finset (Fin (q + 1))) C
    have h2 := frobSq_pairwise_diff_sum (Finset.univ : Finset (Fin (q + 1))) C
    rw [Finset.card_univ, Fintype.card_fin] at h2
    push_cast at h2
    change 2 * _ = _ at h1
    dsimp only [SY]
    linarith only [h1, h2]
  have hdefect_id :
      ((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelZU U)) -
      (∑ j : Fin (q + 1), frobSq (fenchelWj Z U j) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelW Z U)) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        ((∑ i : Fin (q + 1),
            (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i))) +
         (1 / (q : ℝ)) *
            ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
              frobSq (blkYY (Z i) - blkYY (Z k))) := by
    simp_rw [hfrob_Z, hfrob_Wj]
    rw [hfrob_ZU, hfrob_W]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmult1 (fun i => frobSq (Complex.ofReal (1 / (q : ℝ)) • A i +
          Complex.ofReal (((q : ℝ) - 1) / (q : ℝ)) • Ub i)),
      hmult1 (fun i => frobSq (B i)), hvar_YY_sum, hSY_var]
    simp_rw [hvar_ii_1, hvar_ii_2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    set sA := ∑ i : Fin (q + 1), frobSq (A i)
    set sUb := ∑ i : Fin (q + 1), frobSq (Ub i)
    set sB := ∑ i : Fin (q + 1), frobSq (B i)
    set sC := ∑ i : Fin (q + 1), frobSq (C i)
    set sAU := ∑ i : Fin (q + 1), frobSq (A i - Ub i)
    set sCC := ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m), frobSq (C i - C k)
    change ((q : ℝ) * (sA + 2 * sB + sC) + ((q : ℝ) ^ 2 - 1) * sUb) -
      (((q : ℝ) * (1 / (q : ℝ) * sA + (1 - 1 / (q : ℝ)) * sUb -
          1 / (q : ℝ) * (1 - 1 / (q : ℝ)) * sAU) +
        2 * (1 / (q : ℝ)) ^ 2 * ((q : ℝ) * sB) +
        (1 / (q : ℝ)) ^ 2 * (((q : ℝ) - 1) * (((q : ℝ) + 1) * sC - sCC) + sC)) +
       ((q : ℝ) ^ 2 - 1) *
         ((1 / ((q : ℝ) + 1) * sA + (1 - 1 / ((q : ℝ) + 1)) * sUb -
            1 / ((q : ℝ) + 1) * (1 - 1 / ((q : ℝ) + 1)) * sAU) +
          2 * (1 / ((q : ℝ) + 1)) ^ 2 * sB +
          (1 / ((q : ℝ) + 1)) ^ 2 * (((q : ℝ) + 1) * sC - sCC))) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) * ((sAU + 2 * sB) + 1 / (q : ℝ) * sCC)
    field_simp [ne_of_gt hqpos, ne_of_gt hgpos]
    ring
  have hdefect_nonneg : 0 ≤
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        ((∑ i : Fin (q + 1),
            (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i))) +
         (1 / (q : ℝ)) *
            ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
              frobSq (blkYY (Z i) - blkYY (Z k))) := by
    have hcoef : 0 ≤ ((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1)) :=
      div_nonneg (by nlinarith) (by positivity)
    have hsum1 : 0 ≤ ∑ i : Fin (q + 1),
        (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i)) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (frobSq_nonneg _) (mul_nonneg (by norm_num) (frobSq_nonneg _))
    have hsum2 : 0 ≤ (1 / (q : ℝ)) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
          frobSq (blkYY (Z i) - blkYY (Z k)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    exact mul_nonneg hcoef (add_nonneg hsum1 hsum2)
  exact ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdefect_id, by linarith only [hdefect_id, hdefect_nonneg]⟩

/-! ### Corollary 2.2.1: Unbounded-Spread Second-Order Hinge `(x)_+²` Closure via Fenchel Duality -/

/-- Second-order hinge `(x)_+² = (max x 0)²`. -/
def posPartSq (x : ℝ) : ℝ := (max x 0) ^ 2

/-- Zero-extension of `M : Matrix S S ℂ` to `Matrix n n ℂ`. -/
def extZero {n : Type*} [DecidableEq n] (S : Finset n) (M : Matrix S S ℂ) : Matrix n n ℂ :=
  fun x y => if hx : x ∈ S then if hy : y ∈ S then M ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

lemma extZero_supportedOn {n : Type*} [DecidableEq n] (S : Finset n) (M : Matrix S S ℂ) :
    SupportedOn (extZero S M) S := by
  intro x y hxy
  unfold extZero
  rcases hxy with hx | hy
  · simp [hx]
  · by_cases hx : x ∈ S <;> simp [hx, hy]

lemma extZero_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (S : Finset n)
    {M : Matrix S S ℂ} (hM : M.PosSemidef) :
    (extZero S M).PosSemidef := by
  have hHerm : (extZero S M).IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    unfold extZero
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · simp only [hx, hy, dite_true]
        have := congr_fun (congr_fun hM.isHermitian.eq ⟨x, hx⟩) ⟨y, hy⟩
        simpa [Matrix.conjTranspose_apply] using this
      · simp [hx, hy]
    · by_cases hy : y ∈ S <;> simp [hx, hy]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
  let vS : S → ℂ := fun x => v x.1
  have hdot : star v ⬝ᵥ (extZero S M *ᵥ v) = star vS ⬝ᵥ (M *ᵥ vS) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, extZero]
    have houter : ∀ g : n → ℂ, (∀ x : n, x ∉ S → g x = 0) →
        ∑ x : n, g x = ∑ x : S, g x.1 := by
      intro g hg0
      have h1 : ∑ x : n, g x = ∑ x ∈ S, g x := by
        symm; exact Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hg0 x hx)
      rw [h1, ← Finset.sum_coe_sort S]
    rw [houter _ (fun x hx => by simp [hx])]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [houter _ (fun y hy => by simp [x.2, hy])]
    refine Finset.sum_congr rfl fun y _ => by simp [x.2, y.2, vS]
  rw [hdot]
  exact hM.dotProduct_mulVec_nonneg vS

/-- Fenchel-Rockafellar weak duality for `(x)_+²`: for any Hermitian `B` and any PSD `W`
    supported on `S`, `Re tr(B W) - (1/2) ‖W‖_F² ≤ (1/2) Φ_{(x)_+²}(B; S)`. -/
lemma fenchel_weak_le_posPartSq {n : Type*} [Fintype n] [DecidableEq n]
    {B W : Matrix n n ℂ} (hB : B.IsHermitian) {S : Finset n}
    (hW : W.PosSemidef) (hW_supp : SupportedOn W S) :
    ((B * W).trace).re - (1 / 2 : ℝ) * frobSq W ≤ (1 / 2 : ℝ) * Phi_func posPartSq hB S := by
  let hBS := submat_isHermitian hB S
  let WS : Matrix S S ℂ := submat W S
  let U : Matrix S S ℂ := (hBS.eigenvectorUnitary : Matrix S S ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hBS.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hBS.eigenvectorUnitary
  let Ym : Matrix S S ℂ := Uᴴ * WS * U
  have hYm_psd : Ym.PosSemidef := by
    simpa [Ym, Matrix.mul_assoc] using (submat_posSemidef hW S).conjTranspose_mul_mul_same U
  have htrBW : ((B * W).trace).re = ∑ k : S, hBS.eigenvalues k * (Ym k k).re := by
    have htr1 : (B * W).trace = (submat B S * WS).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have houter : ∀ g : n → ℂ, (∀ x : n, x ∉ S → g x = 0) → ∑ x : n, g x = ∑ x : S, g x.1 := by
        intro g hg0
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hg0 x hx), ← Finset.sum_coe_sort S]
      rw [houter _ (fun x hx => Finset.sum_eq_zero fun y _ => by rw [hW_supp y x (Or.inr hx), mul_zero])]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [houter _ (fun y hy => by rw [hW_supp y x.1 (Or.inl hy), mul_zero])]
      rfl
    have hspec := hBS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
    have htr2 : (submat B S * WS).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues) * Ym).trace := by
      have h1 : (submat B S * WS).trace =
          (U * Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues) * Uᴴ * WS).trace :=
        congr_arg (fun M => (M * WS).trace) hspec
      rw [h1, Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U,
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ WS U]
    rw [htr1, htr2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hfrobW : ∑ k : S, ((Ym k k).re) ^ 2 ≤ frobSq W := by
    have hf1 : frobSq W = frobSq WS := by
      rw [frobSq_eq_sum, frobSq_eq_sum]
      have houter : ∀ g : n → ℝ, (∀ x : n, x ∉ S → g x = 0) → ∑ x : n, g x = ∑ x : S, g x.1 := by
        intro g hg0
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hg0 x hx), ← Finset.sum_coe_sort S]
      rw [houter _ (fun x hx => Finset.sum_eq_zero fun y _ => by rw [hW_supp x y (Or.inl hx), map_zero])]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [houter _ (fun y hy => by rw [hW_supp x.1 y (Or.inr hy), map_zero])]
      rfl
    have hf2 : frobSq Ym = frobSq WS := by
      unfold frobSq
      congr 1
      dsimp only [Ym]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h1 : (Uᴴ * (WSᴴ * U)) * (Uᴴ * WS * U) = (Uᴴ * WSᴴ) * ((U * Uᴴ) * (WS * U)) := by
        simp only [Matrix.mul_assoc]
      rw [h1, hUU', Matrix.one_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ U,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [hf1, ← hf2, frobSq_eq_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hdiag : ((Ym k k).re) ^ 2 ≤ Complex.normSq (Ym k k) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (Ym k k).im]
    exact hdiag.trans (Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k))
  have hpoint : ∀ k : S,
      hBS.eigenvalues k * (Ym k k).re - (1 / 2 : ℝ) * ((Ym k k).re) ^ 2 ≤
        (1 / 2 : ℝ) * posPartSq (hBS.eigenvalues k) := by
    intro k
    have hd0 : 0 ≤ (Ym k k).re := (Complex.le_def.mp hYm_psd.diag_nonneg).1
    unfold posPartSq
    by_cases hl : 0 ≤ hBS.eigenvalues k
    · rw [max_eq_left hl]
      nlinarith [sq_nonneg (hBS.eigenvalues k - (Ym k k).re)]
    · push Not at hl
      rw [max_eq_right (le_of_lt hl)]
      nlinarith [sq_nonneg (Ym k k).re]
  rw [htrBW]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpoint k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold Phi_func
  linarith only [hsum, hfrobW]

/-- Exact Fenchel attainment at `Z_S = extZero S ((B[S])_+)`. -/
lemma fenchel_attains_posPartSq {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (S : Finset n) :
    let Z : Matrix n n ℂ := extZero S (hermFunc (fun x => max x 0) (submat_isHermitian hB S))
    Z.PosSemidef ∧ SupportedOn Z S ∧
    ((B * Z).trace).re - (1 / 2 : ℝ) * frobSq Z = (1 / 2 : ℝ) * Phi_func posPartSq hB S := by
  intro Z
  let hBS := submat_isHermitian hB S
  let ZS : Matrix S S ℂ := hermFunc (fun x => max x 0) hBS
  have hZS_psd : ZS.PosSemidef := hermFunc_posSemidef (fun x => le_max_right x 0) hBS
  have hZ_psd : Z.PosSemidef := extZero_posSemidef S hZS_psd
  have hZ_supp : SupportedOn Z S := extZero_supportedOn S ZS
  let U : Matrix S S ℂ := (hBS.eigenvectorUnitary : Matrix S S ℂ)
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hBS.eigenvectorUnitary
  have hspec := hBS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
  have htrBZ : ((B * Z).trace).re = Phi_func posPartSq hB S := by
    have htr1 : (B * Z).trace = (submat B S * ZS).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have houter : ∀ g : n → ℂ, (∀ x : n, x ∉ S → g x = 0) → ∑ x : n, g x = ∑ x : S, g x.1 := by
        intro g hg0
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hg0 x hx), ← Finset.sum_coe_sort S]
      rw [houter _ (fun x hx => Finset.sum_eq_zero fun y _ => by rw [hZ_supp y x (Or.inr hx), mul_zero])]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [houter _ (fun y hy => by rw [hZ_supp y x.1 (Or.inl hy), mul_zero])]
      refine Finset.sum_congr rfl fun y _ => by simp [Z, ZS, extZero, x.2, y.2, submat]
    have htr2 : (submat B S * ZS).trace =
        ∑ k : S, ((hBS.eigenvalues k * max (hBS.eigenvalues k) 0 : ℝ) : ℂ) := by
      dsimp only [ZS, hermFunc]
      calc
        (submat B S * (U * Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ)) * Uᴴ)).trace
            = (U * Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues) * (Uᴴ * U) *
                Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ)) * Uᴴ).trace := by
                  conv_lhs => arg 1; arg 1; rw [hspec]
                  simp only [U, Matrix.mul_assoc]
        _ = (Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues) *
              Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ))).trace := by
                  rw [hUU, Matrix.mul_one, Matrix.trace_mul_comm _ Uᴴ,
                    ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul]
        _ = ∑ k : S, ((hBS.eigenvalues k * max (hBS.eigenvalues k) 0 : ℝ) : ℂ) := by
                  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
                  refine Finset.sum_congr rfl fun k _ => by simp [Function.comp_apply]
    rw [htr1, htr2, Complex.re_sum]
    unfold Phi_func posPartSq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_re]
    by_cases hl : 0 ≤ hBS.eigenvalues k
    · rw [max_eq_left hl]; ring
    · push Not at hl; rw [max_eq_right (le_of_lt hl)]; ring
  have hfrobZ : frobSq Z = Phi_func posPartSq hB S := by
    have hf1 : frobSq Z = frobSq ZS := by
      rw [frobSq_eq_sum, frobSq_eq_sum]
      have houter : ∀ g : n → ℝ, (∀ x : n, x ∉ S → g x = 0) → ∑ x : n, g x = ∑ x : S, g x.1 := by
        intro g hg0
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hg0 x hx), ← Finset.sum_coe_sort S]
      rw [houter _ (fun x hx => Finset.sum_eq_zero fun y _ => by rw [hZ_supp x y (Or.inl hx), map_zero])]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [houter _ (fun y hy => by rw [hZ_supp x.1 y (Or.inr hy), map_zero])]
      refine Finset.sum_congr rfl fun y _ => by simp [Z, ZS, extZero, x.2, y.2]
    rw [hf1]
    unfold frobSq
    rw [hZS_psd.isHermitian.eq]
    have hsq : (ZS * ZS).trace = ∑ k : S, ((posPartSq (hBS.eigenvalues k) : ℝ) : ℂ) := by
      dsimp only [ZS, hermFunc]
      calc
        (U * Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ)) * Uᴴ)).trace
            = (U * Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ)) * Uᴴ).trace := by
                  simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ)) *
              Matrix.diagonal (fun k => ((max (hBS.eigenvalues k) 0 : ℝ) : ℂ))).trace := by
                  rw [hUU, Matrix.mul_one, Matrix.trace_mul_comm _ Uᴴ,
                    ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul]
        _ = ∑ k : S, ((posPartSq (hBS.eigenvalues k) : ℝ) : ℂ) := by
                  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
                  refine Finset.sum_congr rfl fun k _ => by
                    simp [posPartSq, pow_two]
    rw [hsq, Complex.re_sum]
    unfold Phi_func
    refine Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  refine ⟨hZ_psd, hZ_supp, ?_⟩
  rw [htrBZ, hfrobZ]
  ring

/-- **Corollary 2.2.1(2) (`Neon #10`):**
    For EVERY complex Hermitian matrix `B` with `B[U] ⪯ 0` (allowing arbitrary dense
    off-diagonal `B_{UU} ⪯ 0`, arbitrary `B_{UY}, B_{YY}`, unbounded spectral spread!),
    `Esym^((x)_+²)(B) ≤ 0` unconditionally. -/
theorem Esym_posPartSq_nonpos_of_negSemidef_U {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hBU_neg : (-submat B (setU q a Y)).PosSemidef) :
    Esym_func q a posPartSq hB ≤ 0 := by
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  let Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
    fun i => extZero (setLocal q a Y i)
      (hermFunc (fun x => max x 0) (submat_isHermitian hB (setLocal q a Y i)))
  let U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun _ => 0
  have hZ_att := fun i => fenchel_attains_posPartSq hB (setLocal q a Y i)
  have hfe := fenchel_exact_block_diagonal hq Z U
    (fun i => (hZ_att i).1) (fun i => (hZ_att i).2.1)
    (fun _ => Matrix.PosSemidef.zero) (fun _ _ _ _ => rfl)
  rcases hfe with ⟨hWj_psd, hW_psd, hWj_supp, hlin, _, hfrob_le⟩
  have hPhiU0 : Phi_func posPartSq hB (setU q a Y) = 0 := by
    unfold Phi_func posPartSq
    refine Finset.sum_eq_zero fun k _ => ?_
    have heig_le : (submat_isHermitian hB (setU q a Y)).eigenvalues k ≤ 0 := by
      let hBU := submat_isHermitian hB (setU q a Y)
      let Umat : Matrix ↥(setU q a Y) ↥(setU q a Y) ℂ :=
        (hBU.eigenvectorUnitary : Matrix ↥(setU q a Y) ↥(setU q a Y) ℂ)
      let ek : ↥(setU q a Y) → ℂ := fun x => Umat x k
      have hquad := hBU_neg.re_dotProduct_nonneg ek
      have hneg : (star ek ⬝ᵥ (submat B (setU q a Y) *ᵥ ek)).re ≤ 0 := by
        simpa [Matrix.neg_mulVec, dotProduct_neg, RCLike.re_eq_complex_re] using hquad
      rw [quadForm_re_hermitian hBU] at hneg
      have hU_col : ∀ m, (Umatᴴ *ᵥ ek) m = if m = k then 1 else 0 := by
        intro m
        have h := congr_fun (congr_fun (Unitary.coe_star_mul_self hBU.eigenvectorUnitary) m) k
        simpa [Umat, ek, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] using h
      simp_rw [show (hBU.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ *ᵥ ek = Umatᴴ *ᵥ ek from rfl, hU_col] at hneg
      have hsum_k : ∑ m : ↥(setU q a Y),
          Complex.normSq (if m = k then (1 : ℂ) else 0) * hBU.eigenvalues m = hBU.eigenvalues k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [hmk]
        · intro h; exact False.elim (h (Finset.mem_univ k))
      rw [hsum_k] at hneg
      exact hneg
    rw [max_eq_right heig_le]; norm_num
  have hZU0 : fenchelZU U = 0 := by simp [fenchelZU, U]
  -- Pair linear balance `hlin` with `B` and apply weak duality to `W_j` and `W`!
  have htr_bal : ∑ j : Fin (q + 1), ((B * fenchelWj Z U j).trace).re +
      ((q : ℝ) ^ 2 - 1) * ((B * fenchelW Z U).trace).re =
      (q : ℝ) * ∑ i : Fin (q + 1), ((B * Z i).trace).re := by
    have hmul := congr_arg (fun M => ((B * M).trace).re) hlin
    simp only [hZU0, smul_zero, add_zero, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, Complex.add_re, Complex.re_sum,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hmul
    exact hmul
  have hweak_j : ∀ j, ((B * fenchelWj Z U j).trace).re - (1 / 2 : ℝ) * frobSq (fenchelWj Z U j) ≤
      (1 / 2 : ℝ) * Phi_func posPartSq hB (setEj q a Y j) := fun j =>
    fenchel_weak_le_posPartSq hB (hWj_psd j) (hWj_supp j)
  have hweak_W : ((B * fenchelW Z U).trace).re - (1 / 2 : ℝ) * frobSq (fenchelW Z U) ≤
      (1 / 2 : ℝ) * Phi_func posPartSq hB (setUY q a Y) :=
    fenchel_weak_le_posPartSq hB hW_psd (fun _ _ h => by simp [setUY] at h)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2m1 : 0 ≤ (q : ℝ) ^ 2 - 1 := by nlinarith
  have hsum_att : (q : ℝ) * ∑ i : Fin (q + 1), (((B * Z i).trace).re - (1 / 2 : ℝ) * frobSq (Z i)) =
      (q : ℝ) * ((1 / 2 : ℝ) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [(hZ_att i).2.2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_att
  have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hweak_j j
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_j
  have hW_scaled : ((q : ℝ) ^ 2 - 1) * (((B * fenchelW Z U).trace).re - (1 / 2 : ℝ) * frobSq (fenchelW Z U)) ≤
      ((q : ℝ) ^ 2 - 1) * ((1 / 2 : ℝ) * Phi_func posPartSq hB (setUY q a Y)) :=
    mul_le_mul_of_nonneg_left hweak_W hq2m1
  rw [hZU0, frobSq_zero, mul_zero, add_zero] at hfrob_le
  have hcore : (q : ℝ) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i) ≤
      ∑ j : Fin (q + 1), Phi_func posPartSq hB (setEj q a Y j) +
      ((q : ℝ) ^ 2 - 1) * Phi_func posPartSq hB (setUY q a Y) := by
    linarith only [htr_bal, hsum_att, hsum_j, hW_scaled, hfrob_le]
  unfold Esym_func Esym
  rw [hPhiU0, sub_zero]
  have hdiv : ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i) -
      (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), Phi_func posPartSq hB (setEj q a Y j) -
      ((q : ℝ) - 1) * Phi_func posPartSq hB (setUY q a Y) =
      ((q : ℝ) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i) -
       ∑ j : Fin (q + 1), Phi_func posPartSq hB (setEj q a Y j) -
       ((q : ℝ) ^ 2 - 1) * Phi_func posPartSq hB (setUY q a Y)) / ((q : ℝ) + 1) := by
    field_simp [ne_of_gt hgpos]; ring
  rw [hdiv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hcore]) (le_of_lt hgpos)

/-- **Corollary 2.2.1(1) (`Neon #10`):**
    For EVERY complex Hermitian matrix `B` whose `U`-block is block-diagonal
    (`∀ i ≠ k, B_{ik} = 0`), allowing arbitrary `B_{ii}` (indefinite!), arbitrary `B_{UY}, B_{YY}`,
    and unbounded spectral spread, `Esym^((x)_+²)(B) ≤ 0` unconditionally. -/
theorem Esym_posPartSq_nonpos_of_blockDiagonal {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hBD : ∀ i k : Fin (q + 1), i ≠ k → blkUU B i k = 0) :
    Esym_func q a posPartSq hB ≤ 0 := by
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  let Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
    fun i => extZero (setLocal q a Y i)
      (hermFunc (fun x => max x 0) (submat_isHermitian hB (setLocal q a Y i)))
  let U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
    fun i => extZero (setBlock q a Y i)
      (hermFunc (fun x => max x 0) (submat_isHermitian hB (setBlock q a Y i)))
  have hZ_att := fun i => fenchel_attains_posPartSq hB (setLocal q a Y i)
  have hU_att := fun i => fenchel_attains_posPartSq hB (setBlock q a Y i)
  have hfe := fenchel_exact_block_diagonal hq Z U
    (fun i => (hZ_att i).1) (fun i => (hZ_att i).2.1)
    (fun i => (hU_att i).1) (fun i => (hU_att i).2.1)
  rcases hfe with ⟨hWj_psd, hW_psd, hWj_supp, hlin, _, hfrob_le⟩
  -- Key step: `Phi_func posPartSq hB (setU) ≤ ∑ i, Phi_func posPartSq hB (setBlock i)` via
  -- diagonal pinching of the Fenchel maximizer `W_U = (B[U])_+` (zero eigenvalue matching needed!).
  have hPhiU_le : Phi_func posPartSq hB (setU q a Y) ≤
      ∑ i : Fin (q + 1), Phi_func posPartSq hB (setBlock q a Y i) := by
    let WU := extZero (setU q a Y) (hermFunc (fun x => max x 0) (submat_isHermitian hB (setU q a Y)))
    have hWU_att := fenchel_attains_posPartSq hB (setU q a Y)
    rcases hWU_att with ⟨hWU_psd, hWU_supp, hWU_eq⟩
    change SupportedOn WU (setU q a Y) at hWU_supp
    let Wi : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
      fun i => extZero (setBlock q a Y i) (submat WU (setBlock q a Y i))
    have hWi_psd : ∀ i, (Wi i).PosSemidef := fun i =>
      extZero_posSemidef _ (submat_posSemidef hWU_psd _)
    have hWi_supp : ∀ i, SupportedOn (Wi i) (setBlock q a Y i) := fun i =>
      extZero_supportedOn _ _
    have htr_split : ((B * WU).trace).re = ∑ i : Fin (q + 1), ((B * Wi i).trace).re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hY0 : ∑ y : Y, ∑ z : BlockIdx q a Y, B (Sum.inr y) z * WU z (Sum.inr y) = 0 :=
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
          rw [hWU_supp z (Sum.inr y) (Or.inr (by simp [setU])), mul_zero]
      rw [hY0, add_zero]
      have hR_Y0 : ∀ i : Fin (q + 1),
          ∑ y : Y, ∑ z : BlockIdx q a Y, B (Sum.inr y) z * Wi i z (Sum.inr y) = 0 := fun i =>
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
          rw [hWi_supp i z (Sum.inr y) (Or.inr (by simp [setBlock])), mul_zero]
      have hRHS : ∑ x : BlockIdx q a Y, ∑ i : Fin (q + 1), ∑ z : BlockIdx q a Y, B x z * Wi i z x =
          ∑ i : Fin (q + 1), ∑ α : Fin a, ∑ β : Fin a,
            B (Sum.inl (i, α)) (Sum.inl (i, β)) * WU (Sum.inl (i, β)) (Sum.inl (i, α)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_sum_type, hR_Y0 i, add_zero, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun α _ => ?_
          rw [Fintype.sum_sum_type]
          have hzY : ∑ y : Y, B (Sum.inl (i, α)) (Sum.inr y) * Wi i (Sum.inr y) (Sum.inl (i, α)) = 0 :=
            Finset.sum_eq_zero fun y _ => by rw [hWi_supp i _ _ (Or.inl (by simp [setBlock])), mul_zero]
          rw [hzY, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun β _ => ?_
            simp [Wi, extZero, submat, setBlock]
          · intro k _ hki
            exact Finset.sum_eq_zero fun β _ => by
              rw [hWi_supp i _ _ (Or.inl (by simp [setBlock, hki])), mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        · intro k _ hki
          exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun z _ => by
            rw [hWi_supp i _ _ (Or.inr (by simp [setBlock, hki])), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      rw [hRHS]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
      rw [Fintype.sum_sum_type]
      have hzY : ∑ y : Y, B (Sum.inl (i, α)) (Sum.inr y) * WU (Sum.inr y) (Sum.inl (i, α)) = 0 :=
        Finset.sum_eq_zero fun y _ => by rw [hWU_supp _ _ (Or.inl (by simp [setU])), mul_zero]
      rw [hzY, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · intro k _ hki
        exact Finset.sum_eq_zero fun β _ => by
          have h0 := congr_fun (congr_fun (hBD i k (Ne.symm hki)) α) β
          simp only [blkUU, Matrix.zero_apply] at h0
          rw [h0, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    have hfrob_split : ∑ i : Fin (q + 1), frobSq (Wi i) ≤ frobSq WU := by
      have hWi_eq : ∀ i, frobSq (Wi i) = frobSq (blkUU WU i i) := by
        intro i
        rw [frobSq_block_decomp (Wi i)]
        have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (Wi i) r k) =
            frobSq (blkUU WU i i) := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · congr 1; ext α β; simp [Wi, blkUU, extZero, submat, setBlock]
            · intro k _ hki
              have : blkUU (Wi i) i k = 0 := by ext α β; exact hWi_supp i _ _ (Or.inr (by simp [setBlock, hki]))
              rw [this, frobSq_zero]
            · intro h; exact False.elim (h (Finset.mem_univ i))
          · intro r _ hri
            exact Finset.sum_eq_zero fun k _ => by
              have : blkUU (Wi i) r k = 0 := by ext α β; exact hWi_supp i _ _ (Or.inl (by simp [setBlock, hri]))
              rw [this, frobSq_zero]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (Wi i) r) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have : blkUY (Wi i) r = 0 := by ext α y; exact hWi_supp i _ _ (Or.inr (by simp [setBlock]))
            rw [this, frobSq_zero]
        have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (Wi i) r) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have : blkYU (Wi i) r = 0 := by ext y α; exact hWi_supp i _ _ (Or.inl (by simp [setBlock]))
            rw [this, frobSq_zero]
        have hYY : frobSq (blkYY (Wi i)) = 0 := by
          have : blkYY (Wi i) = 0 := by ext y₁ y₂; exact hWi_supp i _ _ (Or.inl (by simp [setBlock]))
          rw [this, frobSq_zero]
        rw [hUU, hUY, hYU, hYY]; ring
      simp_rw [hWi_eq]
      rw [frobSq_block_decomp WU]
      have hdiag : ∑ i : Fin (q + 1), frobSq (blkUU WU i i) ≤
          ∑ i : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU WU i k) :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun _ _ => frobSq_nonneg _) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ i : Fin (q + 1), frobSq (blkUY WU i) := Finset.sum_nonneg fun _ _ => frobSq_nonneg _
      have h3 : 0 ≤ ∑ k : Fin (q + 1), frobSq (blkYU WU k) := Finset.sum_nonneg fun _ _ => frobSq_nonneg _
      have h4 : 0 ≤ frobSq (blkYY WU) := frobSq_nonneg _
      linarith only [hdiag, h2, h3, h4]
    have hweak_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      fenchel_weak_le_posPartSq hB (hWi_psd i) (hWi_supp i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hweak_i
    linarith only [hWU_eq, htr_split, hfrob_split, hweak_i]
  -- Pair linear balance `hlin` with `B` and apply weak duality to `W_j`, `W`, plus exact
  -- Frobenius additivity `frobSq (fenchelZU U) = ∑ i, frobSq (U i)`.
  have htr_bal : ∑ j : Fin (q + 1), ((B * fenchelWj Z U j).trace).re +
      ((q : ℝ) ^ 2 - 1) * ((B * fenchelW Z U).trace).re =
      (q : ℝ) * ∑ i : Fin (q + 1), ((B * Z i).trace).re +
      ((q : ℝ) ^ 2 - 1) * ∑ i : Fin (q + 1), ((B * U i).trace).re := by
    have hmul := congr_arg (fun M => ((B * M).trace).re) hlin
    simp only [fenchelZU, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, Complex.add_re, Complex.re_sum,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hmul
    exact hmul
  have hfrob_ZU : frobSq (fenchelZU U) = ∑ i : Fin (q + 1), frobSq (U i) := by
    rw [frobSq_block_decomp (fenchelZU U)]
    have hUi_supp : ∀ i, SupportedOn (U i) (setBlock q a Y i) := fun i => (hU_att i).2.1
    have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (fenchelZU U) r k) =
        ∑ i : Fin (q + 1), frobSq (blkUU (U i) i i) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · congr 1; ext α β
        simp only [blkUU, fenchelZU, Matrix.sum_apply]
        rw [Finset.sum_eq_single r]
        · intro i _ hir; exact hUi_supp i _ _ (Or.inl (by simp [setBlock, Ne.symm hir]))
        · intro h; exact False.elim (h (Finset.mem_univ r))
      · intro k _ hkr
        have : blkUU (fenchelZU U) r k = 0 := by
          ext α β; simp only [blkUU, fenchelZU, Matrix.sum_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hir : r = i
          · subst hir; exact hUi_supp r _ _ (Or.inr (by simp [setBlock, hkr]))
          · exact hUi_supp i _ _ (Or.inl (by simp [setBlock, hir]))
        rw [this, frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ r))
    have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (fenchelZU U) r) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have : blkUY (fenchelZU U) r = 0 := by
          ext α y; simp only [blkUY, fenchelZU, Matrix.sum_apply, Matrix.zero_apply]
          exact Finset.sum_eq_zero fun i _ => hUi_supp i _ _ (Or.inr (by simp [setBlock]))
        rw [this, frobSq_zero]
    have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (fenchelZU U) r) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have : blkYU (fenchelZU U) r = 0 := by
          ext y α; simp only [blkYU, fenchelZU, Matrix.sum_apply, Matrix.zero_apply]
          exact Finset.sum_eq_zero fun i _ => hUi_supp i _ _ (Or.inl (by simp [setBlock]))
        rw [this, frobSq_zero]
    have hYY : frobSq (blkYY (fenchelZU U)) = 0 := by
      have : blkYY (fenchelZU U) = 0 := by
        ext y₁ y₂; simp only [blkYY, fenchelZU, Matrix.sum_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun i _ => hUi_supp i _ _ (Or.inl (by simp [setBlock]))
      rw [this, frobSq_zero]
    have hUi_eq : ∀ i, frobSq (U i) = frobSq (blkUU (U i) i i) := by
      intro i; rw [frobSq_block_decomp (U i)]
      have h1 : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (U i) r k) =
          frobSq (blkUU (U i) i i) := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · intro k _ hki
            have : blkUU (U i) i k = 0 := by ext α β; exact hUi_supp i _ _ (Or.inr (by simp [setBlock, hki]))
            rw [this, frobSq_zero]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        · intro r _ hri
          exact Finset.sum_eq_zero fun k _ => by
            have : blkUU (U i) r k = 0 := by ext α β; exact hUi_supp i _ _ (Or.inl (by simp [setBlock, hri]))
            rw [this, frobSq_zero]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      have h2 : ∑ r : Fin (q + 1), frobSq (blkUY (U i) r) = 0 := Finset.sum_eq_zero fun r _ => by
        have : blkUY (U i) r = 0 := by ext α y; exact hUi_supp i _ _ (Or.inr (by simp [setBlock]))
        rw [this, frobSq_zero]
      have h3 : ∑ r : Fin (q + 1), frobSq (blkYU (U i) r) = 0 := Finset.sum_eq_zero fun r _ => by
        have : blkYU (U i) r = 0 := by ext y α; exact hUi_supp i _ _ (Or.inl (by simp [setBlock]))
        rw [this, frobSq_zero]
      have h4 : frobSq (blkYY (U i)) = 0 := by
        have : blkYY (U i) = 0 := by ext y₁ y₂; exact hUi_supp i _ _ (Or.inl (by simp [setBlock]))
        rw [this, frobSq_zero]
      rw [h1, h2, h3, h4]; ring
    rw [hUU, hUY, hYU, hYY]
    simp_rw [hUi_eq]; ring
  have hweak_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    fenchel_weak_le_posPartSq hB (hWj_psd j) (hWj_supp j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hweak_j
  have hweak_W : ((B * fenchelW Z U).trace).re - (1 / 2 : ℝ) * frobSq (fenchelW Z U) ≤
      (1 / 2 : ℝ) * Phi_func posPartSq hB (setUY q a Y) :=
    fenchel_weak_le_posPartSq hB hW_psd (fun _ _ h => by simp [setUY] at h)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2m1 : 0 ≤ (q : ℝ) ^ 2 - 1 := by nlinarith
  have hW_scaled := mul_le_mul_of_nonneg_left hweak_W hq2m1
  have hsum_Z : (q : ℝ) * ∑ i : Fin (q + 1), (((B * Z i).trace).re - (1 / 2 : ℝ) * frobSq (Z i)) =
      (q : ℝ) * ((1 / 2 : ℝ) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [(hZ_att i).2.2]
  have hsum_U : ((q : ℝ) ^ 2 - 1) * ∑ i : Fin (q + 1), (((B * U i).trace).re - (1 / 2 : ℝ) * frobSq (U i)) =
      ((q : ℝ) ^ 2 - 1) * ((1 / 2 : ℝ) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setBlock q a Y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [(hU_att i).2.2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_Z hsum_U
  rw [hfrob_ZU] at hfrob_le
  have hPhiU_scaled := mul_le_mul_of_nonneg_left hPhiU_le hq2m1
  have hcore : (q : ℝ) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i) +
      ((q : ℝ) ^ 2 - 1) * Phi_func posPartSq hB (setU q a Y) ≤
      ∑ j : Fin (q + 1), Phi_func posPartSq hB (setEj q a Y j) +
      ((q : ℝ) ^ 2 - 1) * Phi_func posPartSq hB (setUY q a Y) := by
    linarith only [htr_bal, hsum_Z, hsum_U, hweak_j, hW_scaled, hfrob_le, hPhiU_scaled]
  unfold Esym_func Esym
  have hdiv : ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i) -
      (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), Phi_func posPartSq hB (setEj q a Y j) -
      ((q : ℝ) - 1) * (Phi_func posPartSq hB (setUY q a Y) - Phi_func posPartSq hB (setU q a Y)) =
      ((q : ℝ) * ∑ i : Fin (q + 1), Phi_func posPartSq hB (setLocal q a Y i) +
       ((q : ℝ) ^ 2 - 1) * Phi_func posPartSq hB (setU q a Y) -
       ∑ j : Fin (q + 1), Phi_func posPartSq hB (setEj q a Y j) -
       ((q : ℝ) ^ 2 - 1) * Phi_func posPartSq hB (setUY q a Y)) / ((q : ℝ) + 1) := by
    field_simp [ne_of_gt hgpos]; ring
  rw [hdiv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hcore]) (le_of_lt hgpos)

end FenchelExact

/-! ## Section 6: Group-Free Directed Freiman Absorbing-Tube & Target-Shell Cloning (`Neon #2 Thm 1.1` & `Neon #10 Thm 1.1`) -/

section DirectedFreimanCloning

/-- A finite simple loopless directed graph on vertex type `V`. -/
structure Digraph (V : Type*) where
  /-- Directed arc relation `u → v`. -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

variable {V : Type*}

/-- Induced subdigraph on a finite vertex subset `U : Finset V`. -/
def induce (D : Digraph V) (U : Finset V) : Digraph ↥U where
  adj u v := D.adj u.1 v.1
  loopless v := D.loopless v.1

/-- Directed walk of exact length `k` from `u` to `w` in `D`. -/
inductive Walk (D : Digraph V) : ℕ → V → V → Prop
  | nil (v : V) : Walk D 0 v v
  | cons {k : ℕ} {u v w : V} : D.adj u v → Walk D k v w → Walk D (k + 1) u w

/-- Directed walk of exact length `k` staying entirely inside `S : Finset V`. -/
inductive WalkIn (D : Digraph V) (S : Finset V) : ℕ → V → V → Prop
  | nil {v : V} : v ∈ S → WalkIn D S 0 v v
  | cons {k : ℕ} {u v w : V} : u ∈ S → D.adj u v → WalkIn D S k v w → WalkIn D S (k + 1) u w

/-- `QFree(q)`: no directed closed walk of length in `{1, ..., q}`. -/
def QFree (D : Digraph V) (q : ℕ) : Prop :=
  ∀ v : V, ∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ D.Walk k v v

/-- Acyclicity of the induced subdigraph `D[S]`: no positive-length closed walk inside `S`. -/
def IsAcyclicOn (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ k : ℕ, 1 ≤ k → ¬ D.WalkIn S k v v

lemma walkIn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) {k : ℕ} {u w : V}
    (hw : D.WalkIn S₁ k u w) : D.WalkIn S₂ k u w := by
  induction hw with
  | nil hv => exact WalkIn.nil (h hv)
  | cons hu hadj _ ih => exact WalkIn.cons (h hu) hadj ih

lemma isAcyclicOn_subset {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (hAc : D.IsAcyclicOn S₂) : D.IsAcyclicOn S₁ :=
  fun v hv k hk hw => hAc v (h hv) k hk (walkIn_mono h hw)

lemma walk_trans {D : Digraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h1 : D.Walk k₁ u v) (h2 : D.Walk k₂ v w) : D.Walk (k₁ + k₂) u w := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hadj _ ih =>
    rw [Nat.succ_add]
    exact Walk.cons hadj (ih h2)

/-- Every finite nonempty acyclic subset `S` contains a sink `y ∈ S` (`∀ z ∈ S, ¬ y → z`). -/
lemma exists_sink_of_acyclicOn {D : Digraph V} {S : Finset V}
    (hne : S.Nonempty) (hAc : D.IsAcyclicOn S) :
    ∃ y ∈ S, ∀ z ∈ S, ¬ D.adj y z := by
  classical
  by_contra hno
  push Not at hno
  -- Every `v : ↥S` has an out-neighbor `f v : ↥S`.
  have hex : ∀ v : ↥S, ∃ w : ↥S, D.adj v.1 w.1 := by
    intro v
    obtain ⟨w, hwS, hadj⟩ := hno v.1 v.2
    exact ⟨⟨w, hwS⟩, hadj⟩
  choose f hf using hex
  obtain ⟨v0, hv0⟩ := hne
  let orbit : ℕ → ↥S := fun k => f^[k] ⟨v0, hv0⟩
  have horbit_walk : ∀ m k : ℕ, D.WalkIn S m (orbit k).1 (orbit (k + m)).1 := by
    intro m
    induction m with
    | zero => intro k; exact WalkIn.nil (orbit k).2
    | succ m ih =>
      intro k
      have hstep : orbit (k + 1) = f (orbit k) := by
        dsimp only [orbit]; rw [Function.iterate_succ_apply']
      have hadj : D.adj (orbit k).1 (orbit (k + 1)).1 := by
        rw [hstep]; exact hf (orbit k)
      have hrest : D.WalkIn S m (orbit (k + 1)).1 (orbit (k + (m + 1))).1 := by
        rw [show k + (m + 1) = (k + 1) + m by omega]
        exact ih (k + 1)
      exact WalkIn.cons (orbit k).2 hadj hrest
  have hcard : Fintype.card ↥S < Fintype.card (Fin (S.card + 1)) := by
    simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (S.card + 1) => orbit k.val) hcard
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact Or.inl h
    · exact False.elim (hij (Fin.ext h))
    · exact Or.inr h
  rcases hlt_or with hlt | hlt
  · have hw := horbit_walk (j.val - i.val) i.val
    rw [Nat.add_sub_cancel' (le_of_lt hlt), ← heq] at hw
    exact hAc (orbit i.val).1 (orbit i.val).2 (j.val - i.val) (by omega) hw
  · have hw := horbit_walk (i.val - j.val) j.val
    rw [Nat.add_sub_cancel' (le_of_lt hlt), heq] at hw
    exact hAc (orbit j.val).1 (orbit j.val).2 (i.val - j.val) (by omega) hw

section FiniteOps

variable [Fintype V] [DecidableEq V]

/-- Open out-neighborhood `O_D(x)`. -/
noncomputable def outN (D : Digraph V) (x : V) : Finset V :=
  by classical exact Finset.univ.filter fun y => D.adj x y

/-- Out-degree `d_D^+(x) = |O_D(x)|`. -/
noncomputable def outDeg (D : Digraph V) (x : V) : ℕ :=
  (D.outN x).card

/-- Internal out-neighborhood `O_{D[U]}(x) = O_D(x) ∩ U`. -/
noncomputable def outNIn (D : Digraph V) (U : Finset V) (x : V) : Finset V :=
  D.outN x ∩ U

/-- Internal out-degree `d_{D[U]}^+(x) = |O_D(x) ∩ U|`. -/
noncomputable def outDegIn (D : Digraph V) (U : Finset V) (x : V) : ℕ :=
  (D.outNIn U x).card

/-- Open `k`-step reach ball `H_k^D(x) = {y | ∃ 1 ≤ m ≤ k, Walk m x y}`. -/
noncomputable def reachBall (D : Digraph V) (k : ℕ) (x : V) : Finset V :=
  by classical exact Finset.univ.filter fun y => ∃ m, 1 ≤ m ∧ m ≤ k ∧ D.Walk m x y

/-- 2-step excess set `E(x, fx) = H_2(x) \ (O_x ∪ O_{fx})` relative to a sink `fx ∈ O_x`. -/
noncomputable def excessSet (D : Digraph V) (x fx : V) : Finset V :=
  D.reachBall 2 x \ (D.outN x ∪ D.outN fx)

omit [DecidableEq V] in
lemma mem_outN {D : Digraph V} {x y : V} : y ∈ D.outN x ↔ D.adj x y := by
  classical simp [outN]

omit [DecidableEq V] in
lemma mem_reachBall {D : Digraph V} {k : ℕ} {x y : V} :
    y ∈ D.reachBall k x ↔ ∃ m, 1 ≤ m ∧ m ≤ k ∧ D.Walk m x y := by
  classical simp [reachBall]

omit [DecidableEq V] in
lemma outN_subset_reachBall_two (D : Digraph V) (x : V) :
    D.outN x ⊆ D.reachBall 2 x := by
  intro y hy
  rw [mem_reachBall]
  exact ⟨1, le_rfl, by decide, Walk.cons (mem_outN.mp hy) (Walk.nil y)⟩

omit [DecidableEq V] in
lemma outN_next_subset_reachBall_two {D : Digraph V} {x u : V} (hu : u ∈ D.outN x) :
    D.outN u ⊆ D.reachBall 2 x := by
  intro z hz
  rw [mem_reachBall]
  exact ⟨2, by decide, le_rfl,
    Walk.cons (mem_outN.mp hu) (Walk.cons (mem_outN.mp hz) (Walk.nil z))⟩

lemma outN_subset_partition {D : Digraph V} {x fx u : V} (hu : u ∈ D.outN x) :
    D.outN u ⊆ D.outN x ∪ D.outN fx ∪ D.excessSet x fx := by
  intro z hz
  have hz2 : z ∈ D.reachBall 2 x := outN_next_subset_reachBall_two hu hz
  by_cases h1 : z ∈ D.outN x ∪ D.outN fx
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz2, h1⟩)

lemma card_reachBall_two_eq {D : Digraph V} {x fx : V}
    (hfx : fx ∈ D.outN x) (hsink : ∀ z ∈ D.outN x, ¬ D.adj fx z) :
    (D.reachBall 2 x).card = (D.outN x).card + (D.outN fx).card + (D.excessSet x fx).card := by
  have hsub : D.outN x ∪ D.outN fx ⊆ D.reachBall 2 x :=
    Finset.union_subset (outN_subset_reachBall_two D x) (outN_next_subset_reachBall_two hfx)
  have hdisj : Disjoint (D.outN x) (D.outN fx) := by
    rw [Finset.disjoint_left]
    intro z hzx hzfx
    exact hsink z hzx (mem_outN.mp hzfx)
  have hunion : (D.outN x ∪ D.outN fx) ∪ D.excessSet x fx = D.reachBall 2 x :=
    Finset.union_sdiff_of_subset hsub
  have hdisj2 : Disjoint (D.outN x ∪ D.outN fx) (D.excessSet x fx) := Finset.disjoint_sdiff
  rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj]

/-- **Absorbing-Tube Exact Cancellation Theorem (`Neon #2 Thm 1.1(1)`):**
    Along a minimal collision gap `r = b - a` of an acyclic-first-layer sink-chain orbit
    `x_0 → x_1 → ... → x_L → x_{L+1}` (`1 ≤ L ≤ q - 1`) in a `d`-out-regular `QFree(q)` digraph,
    the sink-chain tube `U = ⋃_{s=a}^b O(x_s)` satisfies:
    1. `2 ≤ r ∧ r ≤ L`;
    2. `x_a ∉ U`;
    3. `|U| = (r + 1) d - |O(x_a) ∩ O(x_b)| ≤ (r + 1) d - 1`;
    4. Every interior vertex `u ∈ O(x_s)` (`a ≤ s < b`) keeps internal outdegree
       `d_{D[U]}^+(u) ≥ d - |E(x_s, x_{s+1})|`;
    5. Every final-shell vertex `u ∈ O(x_b)` keeps internal outdegree
       `d_{D[U]}^+(u) ≥ d - |E(x_a, x_{a+1})| - |E(x_b, x_{b+1})|` (exact cancellation!). -/
theorem absorbing_tube_degree_loss {q d L a b : ℕ} (D : Digraph V)
    (hQ : D.QFree q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, D.outDeg v = d)
    (x : ℕ → V)
    (hAc : ∀ s ≤ L, D.IsAcyclicOn (D.outN (x s)))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ D.outN (x s))
    (hsink : ∀ s ≤ L, ∀ z ∈ D.outN (x s), ¬ D.adj (x (s + 1)) z)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (D.outN (x a) ∩ D.outN (x b)).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (D.outN (x a') ∩ D.outN (x b')).Nonempty → b - a ≤ b' - a') :
    let r := b - a
    let U := (Finset.Icc a b).biUnion fun s => D.outN (x s)
    2 ≤ r ∧ r ≤ L ∧ x a ∉ U ∧
    U.card = (r + 1) * d - (D.outN (x a) ∩ D.outN (x b)).card ∧
    U.card ≤ (r + 1) * d - 1 ∧
    (∀ s, a ≤ s → s < b → ∀ u ∈ D.outN (x s),
      d ≤ D.outDegIn U u + (D.excessSet (x s) (x (s + 1))).card) ∧
    (∀ u ∈ D.outN (x b),
      d ≤ D.outDegIn U u + (D.excessSet (x a) (x (a + 1))).card +
        (D.excessSet (x b) (x (b + 1))).card) := by
  intro r U
  -- 1. `2 ≤ r` because consecutive shells are disjoint (`x_{s+1}` is a sink of `O_{x_s}`).
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have heq : b = a + 1 := by omega
    subst heq
    obtain ⟨w, hw⟩ := hcoll
    rw [Finset.mem_inter] at hw
    exact hsink a (by omega) w hw.1 (mem_outN.mp hw.2)
  have hrL : r ≤ L := by omega
  -- 2. `x a ∉ U` by `QFree(q)`: every `u ∈ O(x_s)` (`a ≤ s ≤ b`) is reached from `x a` in `s - a + 1 ≤ q` steps.
  have hwalk_orbit : ∀ m : ℕ, ∀ s : ℕ, s + m ≤ L + 1 → D.Walk m (x s) (x (s + m)) := by
    intro m
    induction m with
    | zero => intro s _; exact Walk.nil (x s)
    | succ m ih =>
      intro s hs
      have h1 : D.adj (x s) (x (s + 1)) := mem_outN.mp (hstep s (by omega))
      have h2 : D.Walk m (x (s + 1)) (x (s + (m + 1))) := by
        rw [show s + (m + 1) = (s + 1) + m by omega]
        exact ih (s + 1) (by omega)
      exact Walk.cons h1 h2
  have hxa_not : x a ∉ U := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨s, hsIcc, hxs⟩
    rw [Finset.mem_Icc] at hsIcc
    have hw1 : D.Walk (s - a) (x a) (x s) := by
      have := hwalk_orbit (s - a) a (by omega)
      rwa [Nat.add_sub_cancel' hsIcc.1] at this
    have hw2 : D.Walk 1 (x s) (x a) := Walk.cons (mem_outN.mp hxs) (Walk.nil (x a))
    have hw := walk_trans hw1 hw2
    exact hQ (x a) (s - a + 1) (by omega) (by omega) hw
  -- 3. Exact cardinality of `U`: shells `a, ..., b-1` are pairwise disjoint, and `O(x_b)` meets them ONLY in `O(x_a) ∩ O(x_b)`.
  have hdisj_lt : ∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b → ¬ (s₁ = a ∧ s₂ = b) →
      Disjoint (D.outN (x s₁)) (D.outN (x s₂)) := by
    intro s₁ s₂ hs1 h12 hs2 hnot
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hge := hmin s₁ s₂ h12 (by omega) (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  let Uprev : Finset V := (Finset.Ico a b).biUnion fun s => D.outN (x s)
  have hU_eq : U = Uprev ∪ D.outN (x b) := by
    ext v
    simp only [U, Uprev, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨s, ⟨hsa, hsb⟩, hv⟩
      by_cases h : s = b
      · subst h; exact Or.inr hv
      · exact Or.inl ⟨s, ⟨hsa, by omega⟩, hv⟩
    · rintro (⟨s, ⟨hsa, hsb⟩, hv⟩ | hv)
      · exact ⟨s, ⟨hsa, by omega⟩, hv⟩
      · exact ⟨b, ⟨by omega, le_rfl⟩, hv⟩
  have hUprev_card : Uprev.card = r * d := by
    have hpw : Set.PairwiseDisjoint (Finset.Ico a b : Set ℕ) (fun s => D.outN (x s)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      simp only [Finset.mem_coe, Finset.mem_Ico] at hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj_lt s₁ s₂ hs₁.1 hlt (by omega) (by omega)
      · exact (hdisj_lt s₂ s₁ hs₂.1 hgt (by omega) (by omega)).symm
    rw [Finset.card_biUnion hpw]
    have hconst : ∀ s ∈ Finset.Ico a b, (D.outN (x s)).card = d := fun s _ => hreg (x s)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hinter_eq : Uprev ∩ D.outN (x b) = D.outN (x a) ∩ D.outN (x b) := by
    ext v
    simp only [Uprev, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨s, ⟨hsa, hsb⟩, hvs⟩, hvb⟩
      by_cases h : s = a
      · subst h; exact ⟨hvs, hvb⟩
      · exfalso
        have hdisj := hdisj_lt s b hsa hsb le_rfl (fun hc => h hc.1)
        exact Finset.disjoint_left.mp hdisj hvs hvb
    · rintro ⟨hva, hvb⟩
      exact ⟨⟨a, ⟨le_rfl, hab⟩, hva⟩, hvb⟩
  have hU_card : U.card = (r + 1) * d - (D.outN (x a) ∩ D.outN (x b)).card := by
    have h1 := Finset.card_union_add_card_inter Uprev (D.outN (x b))
    rw [← hU_eq, hinter_eq, hUprev_card, show (D.outN (x b)).card = d from hreg (x b)] at h1
    have hadd : r * d + d = (r + 1) * d := by ring
    omega
  have hW_pos : 1 ≤ (D.outN (x a) ∩ D.outN (x b)).card := Finset.card_pos.mpr hcoll
  have hU_card_le : U.card ≤ (r + 1) * d - 1 := by omega
  -- 4. Interior shells (`a ≤ s < b`): `O(u) \ U ⊆ E(x_s, x_{s+1})`.
  have hint_deg : ∀ s, a ≤ s → s < b → ∀ u ∈ D.outN (x s),
      d ≤ D.outDegIn U u + (D.excessSet (x s) (x (s + 1))).card := by
    intro s hsa hsb u hu
    have hsub : D.outN u \ U ⊆ D.excessSet (x s) (x (s + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_partition (fx := x (s + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzs | hzs1) | hze
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hsa, by omega⟩, hzs⟩)
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzs1⟩)
      · exact hze
    have hpart_card := Finset.card_sdiff_add_card_inter (D.outN u) U
    have hle := Finset.card_le_card hsub
    have hdeg_u : (D.outN u).card = d := hreg u
    change d ≤ (D.outN u ∩ U).card + (D.excessSet (x s) (x (s + 1))).card
    omega
  -- 5. Final shell (`O(x_b)`): EXACT SET-PARTITION CANCELLATION (`Neon #2 Thm 1.1(1)`)!
  have hfinal_deg : ∀ u ∈ D.outN (x b),
      d ≤ D.outDegIn U u + (D.excessSet (x a) (x (a + 1))).card +
        (D.excessSet (x b) (x (b + 1))).card := by
    let W := D.outN (x a) ∩ D.outN (x b)
    let Z := (D.outN (x (b + 1)) ∪ D.excessSet (x b) (x (b + 1))) \ U
    have hW_ac : D.IsAcyclicOn W := isAcyclicOn_subset Finset.inter_subset_left (hAc a (by omega))
    obtain ⟨y, hyW, hysink⟩ := exists_sink_of_acyclicOn hcoll hW_ac
    have hya : y ∈ D.outN (x a) := (Finset.mem_inter.mp hyW).1
    have hyb : y ∈ D.outN (x b) := (Finset.mem_inter.mp hyW).2
    let Aset := D.outN y ∩ D.outN (x (b + 1)) ∩ U
    let Cin := D.outN y ∩ D.excessSet (x b) (x (b + 1)) ∩ U
    have hAC_disj : Disjoint Aset Cin := by
      rw [Finset.disjoint_left]
      intro z hzA hzC
      have h1 : z ∈ D.outN (x (b + 1)) := (Finset.mem_inter.mp (Finset.mem_inter.mp hzA).1).2
      have h2 : z ∈ D.excessSet (x b) (x (b + 1)) := (Finset.mem_inter.mp (Finset.mem_inter.mp hzC).1).2
      rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at h2
      exact h2.2 (Or.inr h1)
    -- Every `z ∈ O_y \ (Aset ∪ Cin)` lies in `E(x_a, x_{a+1})`!
    have hy_sub : D.outN y \ (Aset ∪ Cin) ⊆ D.excessSet (x a) (x (a + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hz
      have hpa := outN_subset_partition (fx := x (a + 1)) hya hz.1
      have hpb := outN_subset_partition (fx := x (b + 1)) hyb hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpa hpb
      by_cases hzb : z ∈ D.outN (x b)
      · rcases hpa with (hza | hza1) | hzea
        · exfalso; exact hysink z (Finset.mem_inter.mpr ⟨hza, hzb⟩) (mem_outN.mp hz.1)
        · exfalso
          have hdisj := hdisj_lt (a + 1) b (by omega) (by omega) le_rfl (by omega)
          exact Finset.disjoint_left.mp hdisj hza1 hzb
        · exact hzea
      · have hnotU : z ∉ U := by
          intro hzU
          rcases hpb with (hzb' | hzb1) | hzeb
          · exact hzb hzb'
          · exact hz.2.1 (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz.1, hzb1⟩, hzU⟩)
          · exact hz.2.2 (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz.1, hzeb⟩, hzU⟩)
        rcases hpa with (hza | hza1) | hzea
        · exfalso; exact hnotU (Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hza⟩)
        · exfalso; exact hnotU (Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hza1⟩)
        · exact hzea
    have hy_card : d ≤ Aset.card + Cin.card + (D.excessSet (x a) (x (a + 1))).card := by
      have h1 : (D.outN y).card ≤ (D.outN y \ (Aset ∪ Cin)).card + (Aset ∪ Cin).card := by
        have := Finset.card_sdiff_add_card_inter (D.outN y) (Aset ∪ Cin)
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.outN y) (s₂ := Aset ∪ Cin))
        omega
      have h2 := Finset.card_le_card hy_sub
      have h3 := Finset.card_union_of_disjoint hAC_disj
      have hdy : (D.outN y).card = d := hreg y
      omega
    -- Exact cancellation bounding `Z.card ≤ |E(x_a)| + |E(x_b)|`!
    have hZ_card : Z.card ≤ (D.excessSet (x a) (x (a + 1))).card +
        (D.excessSet (x b) (x (b + 1))).card := by
      have hOE_disj : Disjoint (D.outN (x (b + 1))) (D.excessSet (x b) (x (b + 1))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at hz2
        exact hz2.2 (Or.inr hz1)
      have hZ_split : Z = (D.outN (x (b + 1)) \ U) ∪ (D.excessSet (x b) (x (b + 1)) \ U) :=
        Finset.union_sdiff_distrib _ _ _
      have hZ_disj : Disjoint (D.outN (x (b + 1)) \ U) (D.excessSet (x b) (x (b + 1)) \ U) :=
        hOE_disj.mono Finset.sdiff_subset Finset.sdiff_subset
      have h1 := Finset.card_sdiff_add_card_inter (D.outN (x (b + 1))) U
      have h2 := Finset.card_sdiff_add_card_inter (D.excessSet (x b) (x (b + 1))) U
      have hA_le : Aset.card ≤ (D.outN (x (b + 1)) ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hC_le : Cin.card ≤ (D.excessSet (x b) (x (b + 1)) ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hdb1 : (D.outN (x (b + 1))).card = d := hreg (x (b + 1))
      rw [hZ_split, Finset.card_union_of_disjoint hZ_disj]
      omega
    intro u hu
    have hu_sub : D.outN u \ U ⊆ Z := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_partition (fx := x (b + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzb | hzb1) | hzeb
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hzb⟩)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzb1, hz.2⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hzeb, hz.2⟩
    have hpart_card := Finset.card_sdiff_add_card_inter (D.outN u) U
    have hle := Finset.card_le_card hu_sub
    have hdu : (D.outN u).card = d := hreg u
    change d ≤ (D.outN u ∩ U).card + (D.excessSet (x a) (x (a + 1))).card +
      (D.excessSet (x b) (x (b + 1))).card
    omega
  exact ⟨hr2, hrL, hxa_not, hU_card, hU_card_le, hint_deg, hfinal_deg⟩

/-! ### Target-Shell Cloning (`Neon #10 Thm 1.1`) -/

/-- Vertex type of the partial twin blow-up replacing each vertex in `S` by `c + 1` independent
    twins and each vertex outside `S` by a singleton. -/
abbrev CloneVert (V : Type*) [DecidableEq V] (S : Finset V) (c : ℕ) :=
  Σ v : V, Fin (if v ∈ S then c + 1 else 1)

/-- Partial twin blow-up `G^(c)` on `S`: complete joins `I_u ⇒ I_v` iff `u →_G v`, edgeless fibers. -/
def partialClone (G : Digraph V) (S : Finset V) (c : ℕ) :
    Digraph (CloneVert V S c) where
  adj x y := G.adj x.1 y.1
  loopless x := G.loopless x.1

lemma partialClone_card (S : Finset V) (c : ℕ) :
    Fintype.card (CloneVert V S c) = Fintype.card V + c * S.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : ∀ v : V, (if v ∈ S then c + 1 else 1) = 1 + (if v ∈ S then c else 0) := by
    intro v; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
  rw [hfilt, mul_comm]

omit [Fintype V] in
lemma partialClone_qFree {G : Digraph V} {S : Finset V} {c q : ℕ} (hQ : G.QFree q) :
    (partialClone G S c).QFree q := by
  have hproj : ∀ {k : ℕ} {x y : CloneVert V S c},
      (partialClone G S c).Walk k x y → G.Walk k x.1 y.1 := by
    intro k x y hw
    induction hw with
    | nil v => exact Walk.nil v.1
    | cons hadj _ ih => exact Walk.cons hadj ih
  intro x k hk1 hkq hw
  exact hQ x.1 k hk1 hkq (hproj hw)

lemma partialClone_acyclic_first_layers {G : Digraph V} {S : Finset V} {c : ℕ}
    (hAc : ∀ v : V, G.IsAcyclicOn (G.outN v)) :
    ∀ x : CloneVert V S c,
      (partialClone G S c).IsAcyclicOn ((partialClone G S c).outN x) := by
  intro x
  have hmem : ∀ {y : CloneVert V S c}, y ∈ (partialClone G S c).outN x → y.1 ∈ G.outN x.1 :=
    fun hy => mem_outN.mpr ((mem_outN (D := partialClone G S c)).mp hy)
  have hproj : ∀ {k : ℕ} {u w : CloneVert V S c},
      (partialClone G S c).WalkIn ((partialClone G S c).outN x) k u w →
      G.WalkIn (G.outN x.1) k u.1 w.1 := by
    intro k u w hw
    induction hw with
    | nil hv => exact WalkIn.nil (hmem hv)
    | cons hu hadj _ ih => exact WalkIn.cons (hmem hu) hadj ih
  intro y hy k hk hw
  exact hAc x.1 y.1 (hmem hy) k hk (hproj hw)

lemma partialClone_outDeg (G : Digraph V) (S : Finset V) (c : ℕ) (x : CloneVert V S c) :
    (partialClone G S c).outDeg x = G.outDeg x.1 + c * (G.outN x.1 ∩ S).card := by
  unfold outDeg
  have hcard : ((partialClone G S c).outN x).card =
      ∑ v ∈ G.outN x.1, (if v ∈ S then c + 1 else 1) := by
    have heq : (partialClone G S c).outN x =
        (G.outN x.1).sigma (fun v => (Finset.univ : Finset (Fin (if v ∈ S then c + 1 else 1)))) := by
      ext y
      simp only [mem_outN, Finset.mem_sigma, Finset.mem_univ, and_true]
      rfl
    rw [heq, Finset.card_sigma]
    simp
  rw [hcard]
  have h1 : ∀ v : V, (if v ∈ S then c + 1 else 1) = 1 + (if v ∈ S then c else 0) := by
    intro v; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : (G.outN x.1).filter (· ∈ S) = G.outN x.1 ∩ S := by ext v; simp
  rw [hfilt, mul_comm]

/-- **Target-Shell Cloning Theorem (`Neon #10 Thm 1.1(1)`):**
    Cloning every vertex of `S = H_2(x_b) ∩ U` inside the absorbing tube `G = D[U]` into `c + 1`
    independent twins yields a `QFree(q)` acyclic-first-layer digraph `G^(c)` of exact order
    `|U| + c |S| ≤ (r + 1 + 2 c) d + c t - 1` lifting minimum outdegree from `d - 2 t` all the way
    to `min(d - t, (c + 1)(d - 2 t))`! -/
theorem target_shell_cloning_lift {q d t L a b c : ℕ} (D : Digraph V)
    (hQ : D.QFree q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, D.outDeg v = d)
    (x : ℕ → V)
    (hAc_all : ∀ v : V, D.IsAcyclicOn (D.outN v))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ D.outN (x s))
    (hsink : ∀ s ≤ L, ∀ z ∈ D.outN (x s), ¬ D.adj (x (s + 1)) z)
    (hexcess : ∀ s ≤ L, (D.excessSet (x s) (x (s + 1))).card ≤ t)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (D.outN (x a) ∩ D.outN (x b)).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (D.outN (x a') ∩ D.outN (x b')).Nonempty → b - a ≤ b' - a') :
    let U : Finset V := (Finset.Icc a b).biUnion fun s => D.outN (x s)
    let G : Digraph ↥U := D.induce U
    let S : Finset ↥U := Finset.univ.filter fun u : ↥U => u.1 ∈ D.reachBall 2 (x b)
    let Gc : Digraph (CloneVert ↥U S c) := partialClone G S c
    Gc.QFree q ∧
    (∀ v : CloneVert ↥U S c, Gc.IsAcyclicOn (Gc.outN v)) ∧
    Fintype.card (CloneVert ↥U S c) = U.card + c * S.card ∧
    Fintype.card (CloneVert ↥U S c) ≤ (b - a + 1 + 2 * c) * d + c * t - 1 ∧
    (∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ Gc.outDeg v) := by
  intro U G S Gc
  have htube := absorbing_tube_degree_loss D hQ hL hreg x (fun s _ => hAc_all (x s))
    hstep hsink hab hbL hcoll hmin
  rcases htube with ⟨hr2, hrL, hxa_not, hU_card, hU_card_le, hint_deg, hfinal_deg⟩
  -- 1. `G` is `QFree(q)` with acyclic first layers.
  have hG_qFree : G.QFree q := by
    have hproj : ∀ {k : ℕ} {u w : ↥U}, G.Walk k u w → D.Walk k u.1 w.1 := by
      intro k u w hw
      induction hw with
      | nil v => exact Walk.nil v.1
      | cons hadj _ ih => exact Walk.cons hadj ih
    intro u k hk1 hkq hw
    exact hQ u.1 k hk1 hkq (hproj hw)
  have hG_ac : ∀ u : ↥U, G.IsAcyclicOn (G.outN u) := by
    intro u
    have hmem : ∀ {v : ↥U}, v ∈ G.outN u → v.1 ∈ D.outN u.1 :=
      fun hv => mem_outN.mpr ((mem_outN (D := G)).mp hv)
    have hproj : ∀ {k : ℕ} {v w : ↥U}, G.WalkIn (G.outN u) k v w →
        D.WalkIn (D.outN u.1) k v.1 w.1 := by
      intro k v w hw
      induction hw with
      | nil hv => exact WalkIn.nil (hmem hv)
      | cons hv hadj _ ih => exact WalkIn.cons (hmem hv) hadj ih
    intro v hv k hk hw
    exact hAc_all u.1 v.1 (hmem hv) k hk (hproj hw)
  -- 2. Relate `G.outDeg u` to `D.outDegIn U u.1`.
  have hG_outDeg : ∀ u : ↥U, G.outDeg u = D.outDegIn U u.1 := by
    intro u
    unfold outDeg outDegIn outNIn
    refine Finset.card_nbij Subtype.val ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, mem_outN] at hw ⊢
      exact ⟨hw, w.2⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, mem_outN] at hw
      exact ⟨⟨w, hw.2⟩, by simp only [Finset.mem_coe, mem_outN]; exact hw.1, rfl⟩
  -- 3. Bound `S.card ≤ 2 * d + t`.
  have hS_le : S.card ≤ 2 * d + t := by
    have h1 : S.card ≤ (D.reachBall 2 (x b)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
    have h2 := card_reachBall_two_eq (hstep b hbL) (hsink b hbL)
    have hdb : (D.outN (x b)).card = d := hreg (x b)
    have hdb1 : (D.outN (x (b + 1))).card = d := hreg (x (b + 1))
    have heb : (D.excessSet (x b) (x (b + 1))).card ≤ t := hexcess b hbL
    omega
  -- 4. Cardinality of `Gc`.
  have hGc_card : Fintype.card (CloneVert ↥U S c) = U.card + c * S.card := by
    rw [partialClone_card, Fintype.card_coe]
  have hGc_card_le : Fintype.card (CloneVert ↥U S c) ≤ (b - a + 1 + 2 * c) * d + c * t - 1 := by
    rw [hGc_card]
    have hmul : c * S.card ≤ c * (2 * d + t) := Nat.mul_le_mul_left c hS_le
    have hU_le : U.card ≤ (b - a + 1) * d - 1 := hU_card_le
    have hstep1 : U.card + c * S.card ≤ ((b - a + 1) * d - 1) + c * (2 * d + t) :=
      Nat.add_le_add hU_le hmul
    have hpos : 1 ≤ (b - a + 1) * d := by
      have hUpos : 1 ≤ ((Finset.Icc a b).biUnion fun s => D.outN (x s)).card := by
        obtain ⟨w, hw⟩ := hcoll
        exact Finset.card_pos.mpr ⟨w, Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          (Finset.mem_inter.mp hw).1⟩⟩
      omega
    have heq : (b - a + 1) * d + c * (2 * d + t) = (b - a + 1 + 2 * c) * d + c * t := by ring
    omega
  -- 5. Minimum outdegree lift!
  have hGc_deg : ∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ Gc.outDeg v := by
    intro v
    rw [partialClone_outDeg, hG_outDeg]
    have hvU : v.1.1 ∈ U := v.1.2
    rw [Finset.mem_biUnion] at hvU
    rcases hvU with ⟨s, hsIcc, hvs⟩
    rw [Finset.mem_Icc] at hsIcc
    by_cases hsb : s < b
    · -- Interior shell `O(x_s)`: outdegree `≥ d - t` already without cloning!
      have hdeg : d ≤ D.outDegIn U v.1.1 + (D.excessSet (x s) (x (s + 1))).card :=
        hint_deg s hsIcc.1 hsb v.1.1 hvs
      have hes : (D.excessSet (x s) (x (s + 1))).card ≤ t := hexcess s (by omega)
      have h1 : d - t ≤ D.outDegIn U v.1.1 := by omega
      exact (min_le_left _ _).trans (h1.trans (Nat.le_add_right _ _))
    · -- Final shell `O(x_b)`: EVERY out-neighbor of `v.1` in `G` lands inside `S = H_2(x_b) ∩ U`,
      -- multiplying its outdegree by `c + 1`!
      have heq : s = b := by omega
      subst s
      have hsubS : G.outN v.1 ⊆ S := by
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        exact outN_next_subset_reachBall_two hvs (mem_outN.mpr ((mem_outN (D := G)).mp hw))
      have hinter : (G.outN v.1 ∩ S).card = D.outDegIn U v.1.1 := by
        rw [Finset.inter_eq_left.mpr hsubS]
        exact hG_outDeg v.1
      rw [hinter]
      have hdeg : d ≤ D.outDegIn U v.1.1 +
          (D.excessSet (x a) (x (a + 1))).card + (D.excessSet (x b) (x (b + 1))).card :=
        hfinal_deg v.1.1 hvs
      have hea : (D.excessSet (x a) (x (a + 1))).card ≤ t := hexcess a (by omega)
      have heb : (D.excessSet (x b) (x (b + 1))).card ≤ t := hexcess b hbL
      have h1 : d - 2 * t ≤ D.outDegIn U v.1.1 := by omega
      have hmul : (c + 1) * (d - 2 * t) ≤ D.outDegIn U v.1.1 + c * D.outDegIn U v.1.1 := by
        have : D.outDegIn U v.1.1 + c * D.outDegIn U v.1.1 = (c + 1) * D.outDegIn U v.1.1 := by ring
        rw [this]
        exact Nat.mul_le_mul_left (c + 1) h1
      exact (min_le_right _ _).trans hmul
  exact ⟨partialClone_qFree hG_qFree, partialClone_acyclic_first_layers hG_ac,
    hGc_card, hGc_card_le, hGc_deg⟩

/-- **Target-Shell Cloning Threshold Corollary (`Neon #10 Thm 1.1(2)`):**
    Given any order constant `aq > 0` satisfying `|V(H)| ≥ aq * q * δ^+(H) + 1` on `QFree(q)`
    acyclic-first-layer digraphs (e.g. `aq = 1 - O(q^{-1/2})`), whenever `c : ℕ` satisfies
    `t ≤ (c / (2c + 1)) d` and `t ≤ ((aq q - ⌈q/2⌉ - 2c) / (aq q + c)) d`, no minimal collision
    gap `r ≤ ⌈q/2⌉ - 1` can occur — doubling the linear-in-`d` Freiman regime toward `d / 2`. -/
theorem target_shell_cloning_threshold {q d t c r n_Gc : ℕ} {aq : ℝ}
    (hd : 2 * t < d)
    (haq_pos : 0 < aq * (q : ℝ) + (c : ℝ))
    (ht1 : (t : ℝ) ≤ (c : ℝ) / (2 * (c : ℝ) + 1) * (d : ℝ))
    (ht2 : (t : ℝ) ≤ (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) /
        (aq * (q : ℝ) + (c : ℝ)) * (d : ℝ))
    (hcard_le : n_Gc ≤ (r + 1 + 2 * c) * d + c * t - 1)
    (horder : aq * (q : ℝ) * (min (d - t) ((c + 1) * (d - 2 * t)) : ℕ) + 1 ≤ (n_Gc : ℝ)) :
    (q + 1) / 2 ≤ r := by
  have h2c1 : (0 : ℝ) < 2 * (c : ℝ) + 1 := by positivity
  -- From `ht1`: `(d - t) ≤ (c + 1) * (d - 2 * t)` in `ℕ`, so `min = d - t`!
  have hmin_eq : min (d - t) ((c + 1) * (d - 2 * t)) = d - t := by
    apply min_eq_left
    have hreal : ((d : ℝ) - (t : ℝ)) ≤ ((c : ℝ) + 1) * ((d : ℝ) - 2 * (t : ℝ)) := by
      have h1 : (t : ℝ) * (2 * (c : ℝ) + 1) ≤ (c : ℝ) * (d : ℝ) := by
        have := (le_div_iff₀ h2c1).mp (by
          calc (t : ℝ) / (d : ℝ) ≤ (c : ℝ) / (2 * (c : ℝ) + 1) := by
                have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
                rw [div_le_iff₀ hdpos]; exact ht1)
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        rw [div_mul_eq_mul_div, div_le_iff₀ hdpos] at this
        linarith
      linarith
    have hcast1 : (((d - t : ℕ) : ℝ)) = (d : ℝ) - (t : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((((c + 1) * (d - 2 * t) : ℕ) : ℝ)) = ((c : ℝ) + 1) * ((d : ℝ) - 2 * (t : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    exact_mod_cast (by linarith only [hreal, hcast1, hcast2] :
      ((d - t : ℕ) : ℝ) ≤ (((c + 1) * (d - 2 * t) : ℕ) : ℝ))
  rw [hmin_eq] at horder
  have hcast_dt : ((d - t : ℕ) : ℝ) = (d : ℝ) - (t : ℝ) := by rw [Nat.cast_sub (by omega)]
  rw [hcast_dt] at horder
  have hpos_rhs : 1 ≤ (r + 1 + 2 * c) * d + c * t := by
    have : 1 ≤ d := by omega
    nlinarith
  have hcard_real : (n_Gc : ℝ) ≤ (((r : ℝ) + 1 + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) - 1 := by
    have hle : (n_Gc : ℝ) ≤ (((r + 1 + 2 * c) * d + c * t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [Nat.cast_sub hpos_rhs] at hle
    push_cast at hle
    linarith
  -- By contradiction, if `r + 1 ≤ (q + 1) / 2`, we beat `ht2` by `+2 > 0`!
  by_contra hlt
  push Not at hlt
  have hr1_le : (r : ℝ) + 1 ≤ (((q + 1) / 2 : ℕ) : ℝ) := by
    have : r + 1 ≤ (q + 1) / 2 := by omega
    exact_mod_cast this
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hbound : (((r : ℝ) + 1 + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) ≤
      (((((q + 1) / 2 : ℕ) : ℝ) + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) := by
    nlinarith
  have hht2_mul : (t : ℝ) * (aq * (q : ℝ) + (c : ℝ)) ≤
      (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) * (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right ht2 (le_of_lt haq_pos)
    have hsimp : (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) /
        (aq * (q : ℝ) + (c : ℝ)) * (d : ℝ) * (aq * (q : ℝ) + (c : ℝ)) =
        (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) * (d : ℝ) := by
      field_simp [ne_of_gt haq_pos]
    linarith only [hmul, hsimp]
  linarith only [horder, hcard_real, hbound, hht2_mul]

end FiniteOps

end Digraph

end DirectedFreimanCloning

end DATG.Core.TracialSOS
