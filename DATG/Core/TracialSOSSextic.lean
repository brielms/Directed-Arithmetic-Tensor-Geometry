/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.TracialSOS

/-!
# DATG.Core.TracialSOSSextic — Zero-Diagonal Indefinite Sextic (`x⁶`) Complex Frobenius-SOS, Exact Block Fenchel Splitting & `x⁴ + x⁶` Trace Cone

Pure, maximum-generality Hermitian/PSD operator inequality engine extending `DATG.Core.TracialSOS`
(arbitrary `q ≥ 2`, arbitrary block dimension `a`, arbitrary finite core `Y`, arbitrary complex
Hermitian `B = Bᴴ` — pure finite-dimensional complex matrix analysis):

1. **All-`q` Zero-Diagonal Indefinite Sextic (`x⁶`) Complex Frobenius-SOS:**
   - `IsZeroBlockDiag B`: `B_{ii} = 0` for all `i : Fin (q + 1)` and `B_{YY} = 0` (arbitrary dense
     complex off-diagonal `B_{ik}`, `B_{iY}`, arbitrary indefinite signature, zero PSD hypothesis).
   - `Esym_sextic_zeroDiag_sos_identity`: exact 5-term pure noncommutative complex Frobenius-SOS
     identity for `-Esym_pow q a 6 B`.
   - `Esym_sextic_zeroDiag_nonpos`: unconditional `Esym_pow q a 6 B ≤ 0` for all `q ≥ 2`.
   - `Esym_sextic_zeroDiag_eq_zero_iff`: exact equality rigidity `Esym_pow q a 6 B = 0 ↔ B = 0`.
2. **Exact Complex Off-Diagonal Block Fenchel Splitting Identities:**
   - `fenchel_exact_loewner_extractable`: exact master Frobenius defect identity for dense
     off-diagonal `Z_U = ⨁_i U_i + R ⪰ 0`, yielding unconditional closure on the Loewner-dominant
     (`Z_U ⪰ ⨁_i A_i`), bounded-core-ratio, and rank-1 sectors (`fenchel_exact_loewner_dominant`,
     `fenchel_exact_bounded_ratio`, `fenchel_exact_rankOne_bounded_ratio`).
   - `fenchel_exact_schur_decoupled`: exact `(Y, Y)`-only master Frobenius defect identity
     cancelling 100% of arbitrary unbounded dense off-diagonal `Z_U ⪰ 0`, yielding unconditional
     closure on the zero-coupling (`B_i = 0`), empty-core (`IsEmpty Y`), and pairwise-`Y`-orthogonal
     Schur-decoupled sectors (`fenchel_exact_zero_coupling`, `fenchel_exact_empty_core`,
     `fenchel_exact_schur_orthogonal_sector`, plus the explicit PSD Schur factorization
     `schur_decomp_of_isUnit_diag`).
3. **Positive Cone of `x⁴ + x⁶` Zero-Block-Diagonal Trace Inequalities (Uniform & Unequal Blocks):**
   - `Esym_quartic_sextic_cone_nonpos`, `Esym_quartic_sextic_cone_eq_zero_iff`, spectral polynomial
     identification `Esym_func_quartic_sextic_cone`, and unequal-block-dimension zero-padding
     extension (`Esym_varBlock_quartic_sextic_cone_nonpos`,
     `Esym_varBlock_quartic_sextic_cone_eq_zero_iff`).
-/

namespace DATG.Core.TracialSOSSextic

open Matrix Finset DATG.Core.TracialSOS
open scoped BigOperators ComplexOrder

/-! ## Section 1: Auxiliary Frobenius & Block-Matrix Identities -/

section Helpers

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Exact Frobenius Cauchy–Schwarz inequality: `(Re tr(Xᴴ Y))² ≤ ‖X‖_F² ‖Y‖_F²`. -/
lemma frobInner_sq_le (X Y : Matrix m n ℂ) :
    (frobInner X Y) ^ 2 ≤ frobSq X * frobSq Y := by
  by_cases hX : frobSq X = 0
  · have hX0 : X = 0 := (frobSq_eq_zero_iff X).mp hX
    subst hX0
    simp [frobInner, frobSq_zero]
  · have hXpos : 0 < frobSq X := lt_of_le_of_ne (frobSq_nonneg X) (Ne.symm hX)
    let t : ℝ := frobInner X Y / frobSq X
    have hnonneg : 0 ≤ frobSq ((t : ℂ) • X - Y) := frobSq_nonneg _
    rw [frobSq_sub, frobSq_smul_real, frobInner_smul_left] at hnonneg
    have hkey : t ^ 2 * frobSq X + frobSq Y - 2 * (t * frobInner X Y) =
        (frobSq X * frobSq Y - (frobInner X Y) ^ 2) / frobSq X := by
      dsimp only [t]
      field_simp [ne_of_gt hXpos]
      ring
    rw [hkey] at hnonneg
    have hnum : 0 ≤ frobSq X * frobSq Y - (frobInner X Y) ^ 2 :=
      (div_nonneg_iff.mp hnonneg).elim (fun h => h.1) (fun h => by linarith)
    linarith

/-- Square-root form of Frobenius Cauchy–Schwarz: `Re tr(Xᴴ Y) ≤ ‖X‖_F ‖Y‖_F`. -/
lemma frobInner_le_sqrt_mul_sqrt (X Y : Matrix m n ℂ) :
    frobInner X Y ≤ Real.sqrt (frobSq X) * Real.sqrt (frobSq Y) := by
  have h1 : (frobInner X Y) ^ 2 ≤ (Real.sqrt (frobSq X) * Real.sqrt (frobSq Y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (frobSq_nonneg X), Real.sq_sqrt (frobSq_nonneg Y)]
    exact frobInner_sq_le X Y
  have hnn : 0 ≤ Real.sqrt (frobSq X) * Real.sqrt (frobSq Y) := by positivity
  nlinarith [sq_abs (frobInner X Y), le_abs_self (frobInner X Y)]

/-- Frobenius norm of a `2 × 2` block matrix splits into the sum of its four block norms. -/
lemma frobSq_fromBlocks (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ) :
    frobSq (Matrix.fromBlocks A B C D) =
      frobSq A + frobSq B + frobSq C + frobSq D := by
  rw [frobSq_eq_sum, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, ← frobSq_eq_sum]
  ring

/-- Entrywise real-part sum formula for the Frobenius inner product. -/
lemma frobInner_eq_sum (X₁ X₂ : Matrix m n ℂ) :
    frobInner X₁ X₂ = ∑ x : m, ∑ y : n, (star (X₁ x y) * X₂ x y).re := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]

/-- Reindexing a matrix by an equivalence preserves its squared Frobenius norm. -/
lemma frobSq_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℂ) :
    frobSq (M.submatrix e e) = frobSq M := by
  rw [frobSq_eq_sum, frobSq_eq_sum]
  simp only [Matrix.submatrix_apply]
  rw [Equiv.sum_comp e (fun i => ∑ j, Complex.normSq (M i (e j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp e (fun j => Complex.normSq (M i j))

/-- Reindexing a matrix by an equivalence commutes with matrix powers. -/
lemma submatrix_equiv_pow {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β ℂ) (k : ℕ) :
    (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e (fun r => (M ^ k) (e i) r * M r (e j))

/-- For any Hermitian matrix `B`, `Phi_pow_re 6 B S = frobSq ((submat B S) ^ 3)`. -/
lemma Phi_pow_six_eq_frobSq_cube {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (S : Finset ι) :
    Phi_pow_re 6 B S = frobSq ((submat B S) ^ 3) := by
  unfold Phi_pow_re Phi_pow frobSq
  have hS : (submat B S).IsHermitian := submat_isHermitian hB S
  have hcubeH : ((submat B S) ^ 3)ᴴ = (submat B S) ^ 3 := by
    rw [show (submat B S) ^ 3 = submat B S * submat B S * submat B S by
      simp only [pow_succ, pow_zero, Matrix.one_mul]]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq, Matrix.mul_assoc]
  rw [hcubeH, show (submat B S) ^ 6 = (submat B S) ^ 3 * (submat B S) ^ 3 by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]]

/-- Elementary Hermitian nilpotency lemma: if `H = Hᴴ` and `H ^ 3 = 0`, then `H = 0`. -/
lemma eq_zero_of_hermitian_cube_eq_zero [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (h3 : H ^ 3 = 0) : H = 0 := by
  have hH2H : (H * H)ᴴ = H * H := by
    rw [Matrix.conjTranspose_mul, hH.eq]
  have h2sq : (H * H)ᴴ * (H * H) = 0 := by
    rw [hH2H]
    calc
      H * H * (H * H) = H ^ 3 * H := by
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h3, Matrix.zero_mul]
  have h2 : H * H = 0 := by
    apply (frobSq_eq_zero_iff (H * H)).mp
    unfold frobSq
    rw [h2sq, Matrix.trace_zero, Complex.zero_re]
  apply (frobSq_eq_zero_iff H).mp
  unfold frobSq
  rw [hH.eq, h2, Matrix.trace_zero, Complex.zero_re]

/-- Exact `2 × 2` zero-bottom-right Hermitian block-cubing identity:
    for `M = fromBlocks A X Xᴴ 0` with `A = Aᴴ`,
    `‖M³‖_F² = ‖A³‖_F² + 6‖A²X‖_F² + ‖XᴴAX‖_F² + ‖AXXᴴ + XXᴴA‖_F² + 4‖AXXᴴ‖_F² + 2 Re tr((XᴴX)³)`. -/
theorem frobSq_fromBlocks_zeroBR_cube [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (X : Matrix m n ℂ) :
    let M : Matrix (m ⊕ n) (m ⊕ n) ℂ := Matrix.fromBlocks A X Xᴴ 0
    let G : Matrix n n ℂ := Xᴴ * X
    frobSq (M ^ 3) =
      frobSq (A ^ 3)
      + (6 * frobSq (A ^ 2 * X)
         + frobSq (Xᴴ * A * X)
         + frobSq (A * X * Xᴴ + X * Xᴴ * A)
         + 4 * frobSq (A * X * Xᴴ))
      + 2 * ((G ^ 3).trace).re := by
  intro M G
  have hM2 : M ^ 2 = Matrix.fromBlocks (A * A + X * Xᴴ) (A * X) (Xᴴ * A) (Xᴴ * X) := by
    rw [pow_two]
    dsimp only [M]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hM3 : M ^ 3 = Matrix.fromBlocks
      (A ^ 3 + (A * X * Xᴴ + X * Xᴴ * A))
      (A ^ 2 * X + X * G)
      (Xᴴ * A ^ 2 + G * Xᴴ)
      (Xᴴ * A * X) := by
    rw [show M ^ 3 = M ^ 2 * M by simp only [pow_succ, pow_zero, Matrix.one_mul]]
    rw [hM2]
    dsimp only [M, G]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.add_mul, show A ^ 3 = A * A * A by simp only [pow_succ, pow_zero, Matrix.one_mul]]
      simp only [Matrix.mul_assoc]
      abel
    · rw [Matrix.add_mul, Matrix.mul_zero, add_zero, pow_two]
      simp only [Matrix.mul_assoc]
    · simp only [pow_two, Matrix.mul_assoc]
    · simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  rw [hM3, frobSq_fromBlocks]
  -- Symmetry of off-diagonal `(2,1)` and `(1,2)` blocks:
  have h21_eq : Xᴴ * A ^ 2 + G * Xᴴ = (A ^ 2 * X + X * G)ᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      pow_two, Matrix.conjTranspose_mul, hA.eq]
    have hGH : Gᴴ = G := by
      dsimp only [G]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hGH]
  have hfrob21 : frobSq (Xᴴ * A ^ 2 + G * Xᴴ) = frobSq (A ^ 2 * X + X * G) := by
    rw [h21_eq, frobSq_conjTranspose]
  -- Cross term 1: `frobInner (A ^ 3) (A * X * Xᴴ + X * Xᴴ * A) = 2 * frobSq (A ^ 2 * X)`.
  have hA3H : (A ^ 3)ᴴ = A ^ 3 := by
    rw [show A ^ 3 = A * A * A by simp only [pow_succ, pow_zero, Matrix.one_mul]]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hA2H : (A ^ 2)ᴴ = A ^ 2 := by
    rw [pow_two, Matrix.conjTranspose_mul, hA.eq]
  have hcross1a : frobInner (A ^ 3) (A * X * Xᴴ) = frobSq (A ^ 2 * X) := by
    unfold frobInner frobSq
    rw [hA3H, Matrix.conjTranspose_mul, hA2H]
    congr 1
    calc
      (A ^ 3 * (A * X * Xᴴ)).trace = (A ^ 2 * (A ^ 2 * X) * Xᴴ).trace := by
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
      _ = (Xᴴ * (A ^ 2 * (A ^ 2 * X))).trace := Matrix.trace_mul_comm _ _
      _ = (Xᴴ * A ^ 2 * (A ^ 2 * X)).trace := by simp only [Matrix.mul_assoc]
  have hcross1b : frobInner (A ^ 3) (X * Xᴴ * A) = frobSq (A ^ 2 * X) := by
    unfold frobInner frobSq
    rw [hA3H, Matrix.conjTranspose_mul, hA2H]
    congr 1
    calc
      (A ^ 3 * (X * Xᴴ * A)).trace = (A ^ 3 * (X * Xᴴ) * A).trace := by
        simp only [Matrix.mul_assoc]
      _ = (A * (A ^ 3 * (X * Xᴴ))).trace := Matrix.trace_mul_comm _ _
      _ = (A ^ 2 * (A ^ 2 * X) * Xᴴ).trace := by
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
      _ = (Xᴴ * (A ^ 2 * (A ^ 2 * X))).trace := Matrix.trace_mul_comm _ _
      _ = (Xᴴ * A ^ 2 * (A ^ 2 * X)).trace := by simp only [Matrix.mul_assoc]
  have hcross1 : frobInner (A ^ 3) (A * X * Xᴴ + X * Xᴴ * A) = 2 * frobSq (A ^ 2 * X) := by
    rw [frobInner_add_right, hcross1a, hcross1b]
    ring
  -- Cross term 2: `frobInner (A ^ 2 * X) (X * G) = frobSq (A * X * Xᴴ)`.
  have hcross2 : frobInner (A ^ 2 * X) (X * G) = frobSq (A * X * Xᴴ) := by
    unfold frobInner frobSq
    rw [Matrix.conjTranspose_mul, hA2H, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq]
    dsimp only [G]
    congr 1
    calc
      (Xᴴ * A ^ 2 * (X * (Xᴴ * X))).trace
          = (Xᴴ * (A * A * X * Xᴴ * X)).trace := by
              simp only [pow_two, Matrix.mul_assoc]
      _ = (A * A * X * Xᴴ * X * Xᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (A * (A * X * Xᴴ * X * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * X * Xᴴ * X * Xᴴ * A).trace := Matrix.trace_mul_comm _ _
      _ = (X * Xᴴ * A * (A * X * Xᴴ)).trace := by
              have hcyc : (A * X * Xᴴ * (X * Xᴴ * A)).trace =
                  (X * Xᴴ * A * (A * X * Xᴴ)).trace := Matrix.trace_mul_comm _ _
              simpa only [Matrix.mul_assoc] using hcyc
      _ = (X * (Xᴴ * A) * (A * X * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
  -- Degree-6 term: `frobSq (X * G) = ((G ^ 3).trace).re`.
  have hdeg6 : frobSq (X * G) = ((G ^ 3).trace).re := by
    unfold frobSq
    have hGH : Gᴴ = G := by
      dsimp only [G]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_mul, hGH]
    congr 2
    calc
      G * Xᴴ * (X * G) = G * (Xᴴ * X) * G := by simp only [Matrix.mul_assoc]
      _ = G ^ 3 := by
        dsimp only [G]
        simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  rw [hfrob21, frobSq_add (A ^ 3), frobSq_add (A ^ 2 * X), hcross1, hcross2, hdeg6]
  ring

end Helpers

/-! ## Section 2: All-`q` Zero-Diagonal Indefinite Sextic (`x⁶`) Frobenius-SOS -/

section ZeroDiagSextic

variable {Y : Type*}

/-- Zero-block-diagonal condition on `ℋ_U ⊕ ℋ_Y`: `B_{ii} = 0` for all `i` and `B_{YY} = 0`. -/
def IsZeroBlockDiag {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) : Prop :=
  (∀ i : Fin (q + 1), blkUU B i i = 0) ∧ blkYY B = 0

/-- Principal submatrix `B[I]` on a block subset `I : Finset (Fin (q + 1))`. -/
def subU {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (I : Finset (Fin (q + 1))) : Matrix (↥I × Fin a) (↥I × Fin a) ℂ :=
  fun p r => B (Sum.inl (p.1.1, p.2)) (Sum.inl (r.1.1, r.2))

/-- Coupling block `B_{I, Y}` for a block subset `I : Finset (Fin (q + 1))`. -/
def subUY {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (I : Finset (Fin (q + 1))) : Matrix (↥I × Fin a) Y ℂ :=
  fun p y => B (Sum.inl (p.1.1, p.2)) (Sum.inr y)

/-- Gram block `M_i = B_{Yi} B_{iY} = B_{iY}ᴴ B_{iY} ⪰ 0` on `ℋ_Y`. -/
def gramBlock {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (i : Fin (q + 1)) : Matrix Y Y ℂ :=
  blkYU B i * blkUY B i

/-- Sum of Gram blocks `M_I = ∑_{i ∈ I} M_i` on `ℋ_Y`. -/
def gramSum {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (I : Finset (Fin (q + 1))) : Matrix Y Y ℂ :=
  ∑ i ∈ I, gramBlock B i

/-- Manifestly nonnegative degree-2+4 Frobenius functional `Φ(I)` for block subset `I`. -/
noncomputable def sexticPhi [Fintype Y] {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (I : Finset (Fin (q + 1))) : ℝ :=
  let A := subU B I
  let X := subUY B I
  6 * frobSq (A ^ 2 * X)
  + frobSq (Xᴴ * A * X)
  + frobSq (A * X * Xᴴ + X * Xᴴ * A)
  + 4 * frobSq (A * X * Xᴴ)

lemma sexticPhi_nonneg [Fintype Y] {q a : ℕ} (B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (I : Finset (Fin (q + 1))) : 0 ≤ sexticPhi B I := by
  unfold sexticPhi
  have h1 := frobSq_nonneg (subU B I ^ 2 * subUY B I)
  have h2 := frobSq_nonneg ((subUY B I)ᴴ * subU B I * subUY B I)
  have h3 := frobSq_nonneg (subU B I * subUY B I * (subUY B I)ᴴ + subUY B I * (subUY B I)ᴴ * subU B I)
  have h4 := frobSq_nonneg (subU B I * subUY B I * (subUY B I)ᴴ)
  linarith

private lemma setIUY_singleton_eq [Fintype Y] (q a : ℕ) (i : Fin (q + 1)) :
    setIUY q a Y {i} = setLocal q a Y i := by
  ext x
  cases x with
  | inl ka => simp [setIUY, setLocal]
  | inr y => simp [setIUY, setLocal]

private lemma setIUY_erase_eq [Fintype Y] (q a : ℕ) (j : Fin (q + 1)) :
    setIUY q a Y (Finset.univ.erase j) = setEj q a Y j := by
  ext x
  cases x with
  | inl ka => simp [setIUY, setEj]
  | inr y => simp [setIUY, setEj]

private lemma setIUY_univ_eq [Fintype Y] (q a : ℕ) :
    setIUY q a Y Finset.univ = setUY q a Y := by
  ext x
  cases x with
  | inl ka => simp [setIUY, setUY]
  | inr y => simp [setIUY, setUY]

lemma subU_isHermitian {q a : ℕ} {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ}
    (hB : B.IsHermitian) (I : Finset (Fin (q + 1))) : (subU B I).IsHermitian := by
  ext p r
  have := congr_fun (congr_fun hB.eq (Sum.inl (p.1.1, p.2))) (Sum.inl (r.1.1, r.2))
  simpa [subU, Matrix.conjTranspose_apply] using this

lemma gramBlock_isHermitian {q a : ℕ} {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ}
    (hB : B.IsHermitian) (i : Fin (q + 1)) : (gramBlock B i).IsHermitian := by
  rw [Matrix.IsHermitian, gramBlock, Matrix.conjTranspose_mul,
    blkUY_conjTranspose hB i, blkYU_conjTranspose hB i]

lemma gramSum_isHermitian {q a : ℕ} {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ}
    (hB : B.IsHermitian) (I : Finset (Fin (q + 1))) : (gramSum B I).IsHermitian := by
  rw [Matrix.IsHermitian, gramSum, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (gramBlock_isHermitian hB i).eq

lemma subUY_conjTranspose_mul_self {q a : ℕ}
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (I : Finset (Fin (q + 1))) :
    (subUY B I)ᴴ * subUY B I = gramSum B I := by
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subUY, gramSum, gramBlock,
    Matrix.sum_apply, blkYU, blkUY]
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  have h := congr_fun (congr_fun hB.eq (Sum.inr y₁)) (Sum.inl (i.1, α))
  simp only [Matrix.conjTranspose_apply] at h
  rw [h]

/-- Unified exact sextic expansion on `I ∪ Y` whenever `B_{YY} = 0`. -/
lemma Phi_pow_six_setIUY_of_blkYY_zero [Fintype Y] [DecidableEq Y] {q a : ℕ}
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hYY : blkYY B = 0) (I : Finset (Fin (q + 1))) :
    Phi_pow_re 6 B (setIUY q a Y I) =
      frobSq ((subU B I) ^ 3) + sexticPhi B I + 2 * (((gramSum B I) ^ 3).trace).re := by
  rw [Phi_pow_six_eq_frobSq_cube hB]
  let e : ((↥I × Fin a) ⊕ Y) ≃ ↥(setIUY q a Y I) :=
    { toFun := fun s => match s with
        | Sum.inl (⟨i, hi⟩, α) => ⟨Sum.inl (i, α), by simp [setIUY, hi]⟩
        | Sum.inr y => ⟨Sum.inr y, by simp [setIUY]⟩
      invFun := fun x => match x with
        | ⟨Sum.inl (i, α), hx⟩ => Sum.inl (⟨i, by simpa [setIUY] using hx⟩, α)
        | ⟨Sum.inr y, _⟩ => Sum.inr y
      left_inv := fun s => by cases s with | inl p => rcases p with ⟨⟨i, hi⟩, α⟩; rfl | inr y => rfl
      right_inv := fun x => by rcases x with ⟨x, hx⟩; cases x with | inl p => rfl | inr y => rfl }
  have hsub_eq : (submat B (setIUY q a Y I)).submatrix e e =
      Matrix.fromBlocks (subU B I) (subUY B I) (subUY B I)ᴴ 0 := by
    ext s₁ s₂
    cases s₁ with
    | inl p =>
      cases s₂ with
      | inl r => rfl
      | inr y => rfl
    | inr y₁ =>
      cases s₂ with
      | inl r =>
        simp only [Matrix.submatrix_apply, submat, e, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, subUY]
        have h := congr_fun (congr_fun hB.eq (Sum.inr y₁)) (Sum.inl (r.1.1, r.2))
        simpa [Matrix.conjTranspose_apply] using h.symm
      | inr y₂ =>
        have h0 := congr_fun (congr_fun hYY y₁) y₂
        simpa [Matrix.submatrix_apply, submat, e, blkYY] using h0
  rw [← frobSq_submatrix_equiv e, ← submatrix_equiv_pow e, hsub_eq]
  have hid := frobSq_fromBlocks_zeroBR_cube (subU_isHermitian hB I) (subUY B I)
  dsimp only at hid
  rw [hid, subUY_conjTranspose_mul_self hB I]
  rfl

/-- Exact sextic value on `setU`: `Phi_pow_re 6 B setU = ‖subU B univ ^ 3‖_F²`. -/
lemma Phi_pow_six_setU [Fintype Y] [DecidableEq Y] {q a : ℕ}
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) :
    Phi_pow_re 6 B (setU q a Y) = frobSq ((subU B Finset.univ) ^ 3) := by
  rw [Phi_pow_six_eq_frobSq_cube hB]
  let e : (↥(Finset.univ : Finset (Fin (q + 1))) × Fin a) ≃ ↥(setU q a Y) :=
    { toFun := fun p => ⟨Sum.inl (p.1.1, p.2), by simp [setU]⟩
      invFun := fun x => match x with
        | ⟨Sum.inl (i, α), _⟩ => (⟨i, Finset.mem_univ i⟩, α)
        | ⟨Sum.inr _, hx⟩ => False.elim (by simp [setU] at hx)
      left_inv := fun p => by rcases p with ⟨⟨i, hi⟩, α⟩; rfl
      right_inv := fun x => by
        rcases x with ⟨x, hx⟩
        cases x with
        | inl p => rfl
        | inr _ => exact False.elim (by simp [setU] at hx) }
  have hsub_eq : (submat B (setU q a Y)).submatrix e e = subU B Finset.univ := by
    ext p r
    rfl
  rw [← frobSq_submatrix_equiv e, ← submatrix_equiv_pow e, hsub_eq]

/-- Pure degree-6 Gram-cubic Frobenius-SOS identity on any block subset `S : Finset (Fin (q + 1))`. -/
lemma gramSum_cube_sub_sum_eq_frobSq [Fintype Y] [DecidableEq Y] {q a : ℕ}
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (S : Finset (Fin (q + 1))) :
    (((gramSum B S) ^ 3).trace).re - ∑ i ∈ S, (((gramBlock B i) ^ 3).trace).re =
      (∑ i ∈ S, frobSq (blkUY B i * (gramSum B S - gramBlock B i)))
      + 2 * ∑ i ∈ S, ∑ k ∈ S.erase i, frobSq (blkUY B k * gramBlock B i) := by
  let M : Fin (q + 1) → Matrix Y Y ℂ := gramBlock B
  let MS : Matrix Y Y ℂ := gramSum B S
  have hMS_H : MS.IsHermitian := gramSum_isHermitian hB S
  have hM_H : ∀ i, (M i).IsHermitian := gramBlock_isHermitian hB
  -- Step 1: `frobSq (blkUY B k * M i) = Re tr(M i ^ 2 * M k)`.
  have hfrob_kMi : ∀ i k : Fin (q + 1),
      frobSq (blkUY B k * M i) = ((M i * M i * M k).trace).re := by
    intro i k
    unfold frobSq
    rw [Matrix.conjTranspose_mul, (hM_H i).eq, blkUY_conjTranspose hB k]
    congr 1
    calc
      (M i * blkYU B k * (blkUY B k * M i)).trace
          = (M i * (M k * M i)).trace := by simp only [M, gramBlock, Matrix.mul_assoc]
      _ = (M k * M i * M i).trace := Matrix.trace_mul_comm _ _
      _ = (M i * M i * M k).trace := by
            have := Matrix.trace_mul_comm (M k) (M i * M i)
            simpa only [Matrix.mul_assoc] using this
  -- Step 2: `frobSq (blkUY B i * (MS - M i)) = Re tr(M i * MS^2) - 2 Re tr(M i^2 * MS) + Re tr(M i^3)`.
  have hfrob_diff : ∀ i : Fin (q + 1),
      frobSq (blkUY B i * (MS - M i)) =
        ((M i * (MS * MS)).trace).re
        - 2 * ((M i * M i * MS).trace).re
        + (((M i) ^ 3).trace).re := by
    intro i
    unfold frobSq
    have hsubH : (MS - M i)ᴴ = MS - M i := by
      rw [Matrix.conjTranspose_sub, hMS_H.eq, (hM_H i).eq]
    rw [Matrix.conjTranspose_mul, hsubH, blkUY_conjTranspose hB i]
    have htr : ((MS - M i) * blkYU B i * (blkUY B i * (MS - M i))).trace =
        (M i * (MS * MS)).trace - 2 * (M i * M i * MS).trace + ((M i) ^ 3).trace := by
      have h1 : ((MS - M i) * blkYU B i * (blkUY B i * (MS - M i))).trace =
          (M i * (MS - M i) * (MS - M i)).trace := by
        calc
          ((MS - M i) * blkYU B i * (blkUY B i * (MS - M i))).trace
              = ((MS - M i) * (M i * (MS - M i))).trace := by
                  simp only [M, gramBlock, Matrix.mul_assoc]
          _ = (M i * (MS - M i) * (MS - M i)).trace := Matrix.trace_mul_comm _ _
      rw [h1]
      have hexp : M i * (MS - M i) * (MS - M i) =
          M i * (MS * MS) - M i * MS * M i - M i * M i * MS + (M i) ^ 3 := by
        rw [show (M i) ^ 3 = M i * M i * M i by simp only [pow_succ, pow_zero, Matrix.one_mul]]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        abel
      rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
      have hcyc : (M i * MS * M i).trace = (M i * M i * MS).trace := by
        calc
          (M i * MS * M i).trace = (M i * (M i * MS)).trace := Matrix.trace_mul_comm _ _
          _ = (M i * M i * MS).trace := by simp only [Matrix.mul_assoc]
      rw [hcyc]
      ring
    rw [htr]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
  -- Step 3: Sum over `i ∈ S`.
  have hsum1 : ∑ i ∈ S, ((M i * (MS * MS)).trace).re = (((MS) ^ 3).trace).re := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
    congr 2
    change MS * (MS * MS) = MS ^ 3
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have hsum2 : ∑ i ∈ S, ((M i * M i * MS).trace).re =
      (∑ i ∈ S, (((M i) ^ 3).trace).re) +
      ∑ i ∈ S, ∑ k ∈ S.erase i, ((M i * M i * M k).trace).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsplit : MS = M i + ∑ k ∈ S.erase i, M k :=
      (Finset.add_sum_erase S M hi).symm
    conv_lhs => rw [hsplit]
    rw [Matrix.mul_add, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_sum,
      Complex.add_re, Complex.re_sum]
    congr 1
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  change ((MS ^ 3).trace).re - ∑ i ∈ S, (((M i) ^ 3).trace).re =
    (∑ i ∈ S, frobSq (blkUY B i * (MS - M i)))
    + 2 * ∑ i ∈ S, ∑ k ∈ S.erase i, frobSq (blkUY B k * M i)
  simp_rw [hfrob_diff, hfrob_kMi]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2]
  ring

/-- Global degree-6 norm identity: `∑_i ‖B_{iY} M_U‖_F² = Re tr(M_U³)`. -/
lemma sum_frobSq_blkUY_mul_gramSum [Fintype Y] [DecidableEq Y] {q a : ℕ}
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) :
    ∑ i : Fin (q + 1), frobSq (blkUY B i * gramSum B Finset.univ) =
      (((gramSum B Finset.univ) ^ 3).trace).re := by
  let MU := gramSum B Finset.univ
  have hMU_H : MU.IsHermitian := gramSum_isHermitian hB Finset.univ
  have hterm : ∀ i : Fin (q + 1),
      frobSq (blkUY B i * MU) = ((gramBlock B i * (MU * MU)).trace).re := by
    intro i
    unfold frobSq
    rw [Matrix.conjTranspose_mul, hMU_H.eq, blkUY_conjTranspose hB i]
    congr 1
    calc
      (MU * blkYU B i * (blkUY B i * MU)).trace
          = (MU * (gramBlock B i * MU)).trace := by simp only [gramBlock, Matrix.mul_assoc]
      _ = (gramBlock B i * MU * MU).trace := Matrix.trace_mul_comm _ _
      _ = (gramBlock B i * (MU * MU)).trace := by simp only [Matrix.mul_assoc]
  change ∑ i : Fin (q + 1), frobSq (blkUY B i * MU) = ((MU ^ 3).trace).re
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
  congr 2
  change MU * (MU * MU) = MU ^ 3
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]

/-- **5-Term Pure Noncommutative Complex Frobenius-SOS Master Identity for Zero-Diagonal
    Indefinite Sextic `x⁶`:**
    For ALL `q ≥ 2`, arbitrary `a : ℕ`, finite `Y`, and EVERY zero-block-diagonal complex
    Hermitian matrix `B = Bᴴ` (arbitrary signature, zero PSD assumption!), `-Esym^(x⁶)(B)`
    equals an exact 5-term manifestly nonnegative Frobenius-SOS. -/
theorem Esym_sextic_zeroDiag_sos_identity [Fintype Y] [DecidableEq Y] {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hZD : IsZeroBlockDiag B) :
    let g : ℝ := (q : ℝ) + 1;
    let MU : Matrix Y Y ℂ := gramSum B Finset.univ;
    -Esym_pow q a 6 B =
      (1 / g) * (∑ j : Fin (q + 1), frobSq ((subU B (Finset.univ.erase j)) ^ 3))
      + (1 / g) * (∑ j : Fin (q + 1), sexticPhi B (Finset.univ.erase j))
      + ((q : ℝ) - 1) * sexticPhi B Finset.univ
      + (2 / g) * (∑ j : Fin (q + 1),
          ((∑ i ∈ Finset.univ.erase j,
              frobSq (blkUY B i * (gramSum B (Finset.univ.erase j) - gramBlock B i)))
           + 2 * (∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
              frobSq (blkUY B k * gramBlock B i))))
      + 2 * ((q : ℝ) - 1) * (∑ i : Fin (q + 1), frobSq (blkUY B i * MU)) := by
  intro g MU
  have _ : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- (1) Single-block `Phi_6({i} ∪ Y) = 2 Re tr(M_i^3)` since `B_{ii} = 0` and `B_{YY} = 0`!
  have hPhi_loc : ∀ i : Fin (q + 1),
      Phi_pow_re 6 B (setLocal q a Y i) = 2 * (((gramBlock B i) ^ 3).trace).re := by
    intro i
    rw [← setIUY_singleton_eq q a i, Phi_pow_six_setIUY_of_blkYY_zero hB hZD.2]
    have hsubU0 : subU B {i} = 0 := by
      ext p r
      have hp : p.1.1 = i := Finset.mem_singleton.mp p.1.2
      have hr : r.1.1 = i := Finset.mem_singleton.mp r.1.2
      have h0 := congr_fun (congr_fun (hZD.1 i) p.2) r.2
      simpa [subU, blkUU, hp, hr] using h0
    have hphi0 : sexticPhi B {i} = 0 := by
      simp [sexticPhi, hsubU0, frobSq_zero]
    have hpow0 : (subU B {i}) ^ 3 = 0 := by rw [hsubU0]; simp
    have hgram : gramSum B {i} = gramBlock B i := by simp [gramSum]
    rw [hpow0, frobSq_zero, hphi0, hgram]
    ring
  -- (2) `Phi_6(E_j)` via `setIUY (univ.erase j)`.
  have hPhi_Ej : ∀ j : Fin (q + 1),
      Phi_pow_re 6 B (setEj q a Y j) =
        frobSq ((subU B (Finset.univ.erase j)) ^ 3)
        + sexticPhi B (Finset.univ.erase j)
        + 2 * (((gramSum B (Finset.univ.erase j)) ^ 3).trace).re := fun j => by
    rw [← setIUY_erase_eq q a j, Phi_pow_six_setIUY_of_blkYY_zero hB hZD.2]
  -- (3) `Phi_6(U ∪ Y) - Phi_6(U) = sexticPhi B univ + 2 Re tr(M_U^3)`.
  have hPhi_diff : Phi_pow_re 6 B (setUY q a Y) - Phi_pow_re 6 B (setU q a Y) =
      sexticPhi B Finset.univ + 2 * ((MU ^ 3).trace).re := by
    rw [← setIUY_univ_eq q a, Phi_pow_six_setIUY_of_blkYY_zero hB hZD.2, Phi_pow_six_setU hB]
    dsimp only [MU]
    ring
  -- (4) Multiplicity identity: `q * ∑_i f i = ∑_j ∑_{i ≠ j} f i`.
  have hmult : ∀ f : Fin (q + 1) → ℝ,
      (q : ℝ) * ∑ i : Fin (q + 1), f i = ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i := by
    intro f
    have h1 : ∀ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = (∑ i, f i) - f j := fun j =>
      Finset.sum_erase_eq_sub (Finset.mem_univ j)
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  -- (5) Substitute into `-Esym_pow q a 6 B` and apply the Gram-cubic SOS identities!
  unfold Esym_pow Esym
  simp_rw [hPhi_loc, hPhi_Ej]
  rw [hPhi_diff, sum_frobSq_blkUY_mul_gramSum hB]
  have hgram_j : ∀ j : Fin (q + 1),
      (((gramSum B (Finset.univ.erase j)) ^ 3).trace).re -
        ∑ i ∈ Finset.univ.erase j, (((gramBlock B i) ^ 3).trace).re =
      (∑ i ∈ Finset.univ.erase j,
          frobSq (blkUY B i * (gramSum B (Finset.univ.erase j) - gramBlock B i)))
      + 2 * (∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
          frobSq (blkUY B k * gramBlock B i)) :=
    fun j => gramSum_cube_sub_sum_eq_frobSq hB (Finset.univ.erase j)
  have hsum_gram :
      (∑ j : Fin (q + 1), (((gramSum B (Finset.univ.erase j)) ^ 3).trace).re) -
        (q : ℝ) * ∑ i : Fin (q + 1), (((gramBlock B i) ^ 3).trace).re =
      ∑ j : Fin (q + 1),
        ((∑ i ∈ Finset.univ.erase j,
            frobSq (blkUY B i * (gramSum B (Finset.univ.erase j) - gramBlock B i)))
         + 2 * (∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
            frobSq (blkUY B k * gramBlock B i))) := by
    rw [hmult (fun i => (((gramBlock B i) ^ 3).trace).re), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hgram_j j
  rw [← hsum_gram]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [g, MU]
  ring

/-- **Unconditional Zero-Diagonal Indefinite Sextic (`x⁶`) Nonpositivity:**
    For ALL `q ≥ 2`, arbitrary `a`, finite `Y`, and EVERY zero-block-diagonal complex Hermitian
    matrix `B = Bᴴ` (arbitrary indefinite signature, zero PSD assumption!), `Esym^(x⁶)(B) ≤ 0`. -/
theorem Esym_sextic_zeroDiag_nonpos [Fintype Y] [DecidableEq Y] {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hZD : IsZeroBlockDiag B) :
    Esym_pow q a 6 B ≤ 0 := by
  have hid := Esym_sextic_zeroDiag_sos_identity hq hB hZD
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have ht1 : 0 ≤ (1 / ((q : ℝ) + 1)) *
      ∑ j : Fin (q + 1), frobSq ((subU B (Finset.univ.erase j)) ^ 3) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have ht2 : 0 ≤ (1 / ((q : ℝ) + 1)) *
      ∑ j : Fin (q + 1), sexticPhi B (Finset.univ.erase j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sexticPhi_nonneg B _)
  have ht3 : 0 ≤ ((q : ℝ) - 1) * sexticPhi B Finset.univ :=
    mul_nonneg (by linarith) (sexticPhi_nonneg B _)
  have ht4 : 0 ≤ (2 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1),
      ((∑ i ∈ Finset.univ.erase j,
          frobSq (blkUY B i * (gramSum B (Finset.univ.erase j) - gramBlock B i)))
       + 2 * ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
          frobSq (blkUY B k * gramBlock B i)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg
      (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)))
  have ht5 : 0 ≤ 2 * ((q : ℝ) - 1) *
      ∑ i : Fin (q + 1), frobSq (blkUY B i * gramSum B Finset.univ) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  dsimp only at hid
  linarith only [hid, ht1, ht2, ht3, ht4, ht5]

/-- **Exact Zero-Diagonal Sextic Equality Rigidity:**
    For ALL `q ≥ 2`, arbitrary `a`, finite `Y`, and EVERY zero-block-diagonal complex Hermitian
    matrix `B = Bᴴ`, `Esym^(x⁶)(B) = 0 ↔ B = 0`. -/
theorem Esym_sextic_zeroDiag_eq_zero_iff [Fintype Y] [DecidableEq Y] {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hZD : IsZeroBlockDiag B) :
    Esym_pow q a 6 B = 0 ↔ B = 0 := by
  constructor
  · intro hzero
    have hid := Esym_sextic_zeroDiag_sos_identity hq hB hZD
    dsimp only at hid
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have ht1 : 0 ≤ (1 / ((q : ℝ) + 1)) *
        ∑ j : Fin (q + 1), frobSq ((subU B (Finset.univ.erase j)) ^ 3) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    have ht2 : 0 ≤ (1 / ((q : ℝ) + 1)) *
        ∑ j : Fin (q + 1), sexticPhi B (Finset.univ.erase j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sexticPhi_nonneg B _)
    have ht3 : 0 ≤ ((q : ℝ) - 1) * sexticPhi B Finset.univ :=
      mul_nonneg (by linarith) (sexticPhi_nonneg B _)
    have ht4 : 0 ≤ (2 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1),
        ((∑ i ∈ Finset.univ.erase j,
            frobSq (blkUY B i * (gramSum B (Finset.univ.erase j) - gramBlock B i)))
         + 2 * ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.univ.erase j).erase i,
            frobSq (blkUY B k * gramBlock B i)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
        (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)))
    have ht5 : 0 ≤ 2 * ((q : ℝ) - 1) *
        ∑ i : Fin (q + 1), frobSq (blkUY B i * gramSum B Finset.univ) :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
    -- Vanishing of Term 1 forces `subU B (univ.erase j) = 0` for every `j`.
    have ht1_zero : ∑ j : Fin (q + 1), frobSq ((subU B (Finset.univ.erase j)) ^ 3) = 0 := by
      have hprod : (1 / ((q : ℝ) + 1)) *
          ∑ j : Fin (q + 1), frobSq ((subU B (Finset.univ.erase j)) ^ 3) = 0 := by
        linarith only [hid, hzero, ht1, ht2, ht3, ht4, ht5]
      exact (mul_eq_zero.mp hprod).resolve_left (by positivity)
    have hsubU_zero : ∀ j : Fin (q + 1), subU B (Finset.univ.erase j) = 0 := fun j =>
      eq_zero_of_hermitian_cube_eq_zero (subU_isHermitian hB _)
        ((frobSq_eq_zero_iff _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobSq_nonneg _).mp ht1_zero j
            (Finset.mem_univ j)))
    -- Vanishing of Term 5 forces `M_U = 0`, hence `blkUY B i = 0` for every `i`.
    have ht5_zero : ∑ i : Fin (q + 1), frobSq (blkUY B i * gramSum B Finset.univ) = 0 := by
      have hprod : 2 * ((q : ℝ) - 1) *
          ∑ i : Fin (q + 1), frobSq (blkUY B i * gramSum B Finset.univ) = 0 := by
        linarith only [hid, hzero, ht1, ht2, ht3, ht4, ht5]
      exact (mul_eq_zero.mp hprod).resolve_left (by linarith)
    have hBiMU_zero : ∀ i : Fin (q + 1), blkUY B i * gramSum B Finset.univ = 0 := fun i =>
      (frobSq_eq_zero_iff _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobSq_nonneg _).mp ht5_zero i
          (Finset.mem_univ i))
    have hMU_sq : gramSum B Finset.univ * gramSum B Finset.univ = 0 := by
      calc
        gramSum B Finset.univ * gramSum B Finset.univ
            = ∑ i : Fin (q + 1), blkYU B i * (blkUY B i * gramSum B Finset.univ) := by
                simp only [gramSum, gramBlock, Matrix.sum_mul, Matrix.mul_assoc]
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hBiMU_zero i, Matrix.mul_zero]
    have hMU_zero : gramSum B Finset.univ = 0 := by
      apply (frobSq_eq_zero_iff _).mp
      unfold frobSq
      rw [(gramSum_isHermitian hB Finset.univ).eq, hMU_sq, Matrix.trace_zero, Complex.zero_re]
    have hsum_frobUY : ∑ i : Fin (q + 1), frobSq (blkUY B i) = 0 := by
      have htr := congr_arg (fun M : Matrix Y Y ℂ => (M.trace).re) hMU_zero
      rw [Matrix.trace_zero, Complex.zero_re] at htr
      rw [← htr]
      simp only [gramSum, gramBlock, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold frobSq
      rw [blkUY_conjTranspose hB i]
    have hUY_zero : ∀ i : Fin (q + 1), blkUY B i = 0 := fun i =>
      (frobSq_eq_zero_iff _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobSq_nonneg _).mp hsum_frobUY i
          (Finset.mem_univ i))
    have hYU_zero : ∀ i : Fin (q + 1), blkYU B i = 0 := fun i => by
      rw [← blkUY_conjTranspose hB i, hUY_zero i, Matrix.conjTranspose_zero]
    -- Every entry of `B` vanishes!
    ext x y
    cases x with
    | inl p =>
      rcases p with ⟨i, α⟩
      cases y with
      | inl r =>
        rcases r with ⟨k, β⟩
        by_cases hik : i = k
        · subst hik
          exact congr_fun (congr_fun (hZD.1 i) α) β
        · have hlt : ({i, k} : Finset (Fin (q + 1))).card <
              (Finset.univ : Finset (Fin (q + 1))).card := by
            rw [Finset.card_pair hik, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj.1, Finset.mem_univ i⟩
          have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj.2, Finset.mem_univ k⟩
          have h0 := congr_fun (congr_fun (hsubU_zero j) (⟨i, hi_mem⟩, α)) (⟨k, hk_mem⟩, β)
          simpa [subU] using h0
      | inr y0 =>
        exact congr_fun (congr_fun (hUY_zero i) α) y0
    | inr y1 =>
      cases y with
      | inl r =>
        rcases r with ⟨k, β⟩
        exact congr_fun (congr_fun (hYU_zero k) y1) β
      | inr y2 =>
        exact congr_fun (congr_fun hZD.2 y1) y2
  · rintro rfl
    have hzeroS : ∀ S : Finset (BlockIdx q a Y), Phi_pow_re 6 (0 : Matrix _ _ ℂ) S = 0 := fun S => by
      have hsub0 : submat (0 : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) S = 0 := rfl
      unfold Phi_pow_re Phi_pow
      rw [hsub0, zero_pow (by norm_num), Matrix.trace_zero, Complex.zero_re]
    unfold Esym_pow Esym
    simp [hzeroS]

end ZeroDiagSextic

/-! ## Section 3: Exact Complex Off-Diagonal Block Fenchel Splitting Identities -/

section OffDiagonalFenchelExact

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Exact pairwise inner-product polarization identity matching `frobSq_pairwise_diff_sum`. -/
lemma sum_lt_frobInner_diff {ι m n : Type*} [LinearOrder ι] [Fintype m] [Fintype n]
    (s : Finset ι) (f g : ι → Matrix m n ℂ) :
    ∑ i ∈ s, ∑ k ∈ s.filter (fun r => i < r), frobInner (f i - f k) (g i - g k) =
      (s.card : ℝ) * (∑ i ∈ s, frobInner (f i) (g i)) -
        frobInner (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  have hdouble : ∑ i ∈ s, ∑ k ∈ s, frobInner (f i - f k) (g i - g k) =
      2 * (s.card : ℝ) * (∑ i ∈ s, frobInner (f i) (g i)) -
        2 * frobInner (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
    have h1 : ∀ i ∈ s, ∀ k ∈ s,
        frobInner (f i - f k) (g i - g k) =
          frobInner (f i) (g i) + frobInner (f k) (g k)
          - frobInner (f i) (g k) - frobInner (f k) (g i) := by
      intro i _ k _
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right]
      ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => h1 i hi k hk]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ i ∈ s, ∑ _k ∈ s, frobInner (f i) (g i) =
        (s.card : ℝ) * ∑ i ∈ s, frobInner (f i) (g i) := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hB : ∑ _i ∈ s, ∑ k ∈ s, frobInner (f k) (g k) =
        (s.card : ℝ) * ∑ k ∈ s, frobInner (f k) (g k) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hC : ∑ i ∈ s, ∑ k ∈ s, frobInner (f i) (g k) =
        frobInner (∑ i ∈ s, f i) (∑ k ∈ s, g k) := by
      rw [frobInner_sum_left]
      exact Finset.sum_congr rfl fun i _ => (frobInner_sum_right s (f i) g).symm
    have hD : ∑ i ∈ s, ∑ k ∈ s, frobInner (f k) (g i) =
        frobInner (∑ i ∈ s, f i) (∑ k ∈ s, g k) := by
      rw [Finset.sum_comm, hC]
    rw [hA, hB, hC, hD]
    ring
  have hhalf : 2 * ∑ i ∈ s, ∑ k ∈ s.filter (fun r => i < r), frobInner (f i - f k) (g i - g k) =
      ∑ i ∈ s, ∑ k ∈ s, frobInner (f i - f k) (g i - g k) := by
    have hsplit : ∀ i ∈ s,
        ∑ k ∈ s, frobInner (f i - f k) (g i - g k) =
          (∑ k ∈ s.filter (fun r => i < r), frobInner (f i - f k) (g i - g k)) +
          (∑ k ∈ s.filter (fun r => r < i), frobInner (f i - f k) (g i - g k)) := by
      intro i hi
      have hdisj : Disjoint (s.filter (fun r => i < r)) (s.filter (fun r => r < i)) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; exact lt_asymm h1 h2
      have hzero : frobInner (f i - f i) (g i - g i) = 0 := by simp [frobInner]
      rw [← Finset.sum_union hdisj]
      have hsub : s = insert i (s.filter (fun r => i < r) ∪ s.filter (fun r => r < i)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          rcases lt_trichotomy i x with hlt | rfl | hgt
          · exact Or.inr (Or.inl ⟨hx, hlt⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx, hgt⟩)
        · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
      have hnotmem : i ∉ (s.filter (fun r => i < r) ∪ s.filter (fun r => r < i)) := by simp
      conv_lhs => rw [hsub, Finset.sum_insert hnotmem, hzero, zero_add]
    have hsum : ∑ i ∈ s, ∑ k ∈ s, frobInner (f i - f k) (g i - g k) =
        (∑ i ∈ s, ∑ k ∈ s.filter (fun r => i < r), frobInner (f i - f k) (g i - g k)) +
        (∑ i ∈ s, ∑ k ∈ s.filter (fun r => r < i), frobInner (f i - f k) (g i - g k)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit
    have hswap : ∑ i ∈ s, ∑ k ∈ s.filter (fun r => r < i), frobInner (f i - f k) (g i - g k) =
        ∑ k ∈ s, ∑ i ∈ s.filter (fun r => k < r), frobInner (f k - f i) (g k - g i) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · have hneg : frobInner (f i - f k) (g i - g k) = frobInner (f k - f i) (g k - g i) := by
          unfold frobInner
          rw [show f i - f k = -(f k - f i) by abel, show g i - g k = -(g k - g i) by abel,
            Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        exact hneg
      · rfl
    rw [hsum, hswap]
    ring
  linarith only [hdouble, hhalf]

/-- Half of the off-diagonal sum of `frobInner (f i) (f k)` equals the strictly ordered sum `i < k`. -/
lemma frobSq_sum_eq_diag_add_two_lt {ι m n : Type*} [LinearOrder ι] [Fintype m] [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℂ) :
    frobSq (∑ i ∈ s, f i) =
      (∑ i ∈ s, frobSq (f i)) +
      2 * ∑ i ∈ s, ∑ k ∈ s.filter (fun r => i < r), frobInner (f i) (f k) := by
  rw [frobSq_sum]
  have hsplit : ∀ i ∈ s,
      ∑ k ∈ s, frobInner (f i) (f k) =
        frobSq (f i)
        + (∑ k ∈ s.filter (fun r => i < r), frobInner (f i) (f k))
        + (∑ k ∈ s.filter (fun r => r < i), frobInner (f i) (f k)) := by
    intro i hi
    have hdisj : Disjoint (s.filter (fun r => i < r)) (s.filter (fun r => r < i)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; exact lt_asymm h1 h2
    have hsub : s = insert i (s.filter (fun r => i < r) ∪ s.filter (fun r => r < i)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy i x with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨hx, hlt⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hx, hgt⟩)
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩) <;> assumption
    have hnotmem : i ∉ (s.filter (fun r => i < r) ∪ s.filter (fun r => r < i)) := by simp
    conv_lhs => rw [hsub, Finset.sum_insert hnotmem, Finset.sum_union hdisj, frobInner_self]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap : ∑ i ∈ s, ∑ k ∈ s.filter (fun r => r < i), frobInner (f i) (f k) =
      ∑ k ∈ s, ∑ i ∈ s.filter (fun r => k < r), frobInner (f k) (f i) := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact frobInner_comm (f i) (f k)
    · rfl
  rw [hswap]
  ring

omit [DecidableEq Y] in
/-- Blockwise Frobenius inner-product decomposition for two matrices on `ℋ_U ⊕ ℋ_Y`. -/
lemma frobInner_block_decomp {q a : ℕ}
    (M N : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) :
    frobInner M N =
      (∑ i : Fin (q + 1), ∑ k : Fin (q + 1), frobInner (blkUU M i k) (blkUU N i k))
      + (∑ i : Fin (q + 1), frobInner (blkUY M i) (blkUY N i))
      + (∑ k : Fin (q + 1), frobInner (blkYU M k) (blkYU N k))
      + frobInner (blkYY M) (blkYY N) := by
  rw [frobInner_eq_sum, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin (q + 1), ∑ α : Fin a, ∑ k : Fin (q + 1), ∑ β : Fin a,
      (star (M (Sum.inl (i, α)) (Sum.inl (k, β))) * N (Sum.inl (i, α)) (Sum.inl (k, β))).re) =
      ∑ i : Fin (q + 1), ∑ k : Fin (q + 1), frobInner (blkUU M i k) (blkUU N i k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (frobInner_eq_sum (blkUU M i k) (blkUU N i k)).symm
  have h2 : (∑ i : Fin (q + 1), ∑ α : Fin a, ∑ y : Y,
      (star (M (Sum.inl (i, α)) (Sum.inr y)) * N (Sum.inl (i, α)) (Sum.inr y)).re) =
      ∑ i : Fin (q + 1), frobInner (blkUY M i) (blkUY N i) :=
    Finset.sum_congr rfl fun i _ => (frobInner_eq_sum (blkUY M i) (blkUY N i)).symm
  have h3 : (∑ y : Y, ∑ k : Fin (q + 1), ∑ β : Fin a,
      (star (M (Sum.inr y) (Sum.inl (k, β))) * N (Sum.inr y) (Sum.inl (k, β))).re) =
      ∑ k : Fin (q + 1), frobInner (blkYU M k) (blkYU N k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (frobInner_eq_sum (blkYU M k) (blkYU N k)).symm
  have h4 : (∑ y₁ : Y, ∑ y₂ : Y, (star (M (Sum.inr y₁) (Sum.inr y₂)) * N (Sum.inr y₁) (Sum.inr y₂)).re) =
      frobInner (blkYY M) (blkYY N) := (frobInner_eq_sum (blkYY M) (blkYY N)).symm
  rw [h1, h2, h3, h4]
  ring

/-! ### Part 3A: Loewner-Extractable Off-Diagonal Block Fenchel Splitting -/

/-- Global PSD witness `W = fenchelW Z U + R` for Loewner-extractable `Z_U = ⨁_i U_i + R`. -/
noncomputable def fenchelWLoewner {q a : ℕ}
    (Z U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (R : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) :
    Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
  fenchelW Z U + R

omit [DecidableEq Y] in
/-- **Loewner-Extractable Off-Diagonal Block Fenchel Splitting Master Identity:**
    For EVERY `q ≥ 2`, arbitrary `a`, finite `Y`, PSD `Z_i` supported on `{i} ∪ Y`,
    block-diagonal lower bound `D = ⨁_i U_i ⪰ 0`, and ARBITRARY dense complex off-diagonal PSD
    residual `R ⪰ 0` supported on `U` (`Z_U = D + R`):
    1. `W_j` and `W = fenchelW Z U + R` are manifestly PSD; `W_j` is supported on `E_j`.
    2. Exact linear balance: `∑_j W_j + (q² - 1) W = q ∑_i Z_i + (q² - 1) (D + R)`.
    3. Exact Frobenius defect identity (3.6):
       `(q ∑_i ‖Z_i‖_F² + (q² - 1) ‖D + R‖_F²) - (∑_j ‖W_j‖_F² + (q² - 1) ‖W‖_F²)`
       `= ((q³ - 1) / (q (q + 1))) * (∑_i (‖A_i - U_i‖_F² + 2 ‖B_i‖_F²) + (1/q) ∑_{i < k} ‖C_i - C_k‖_F²)`
       `  - 2 (q - 1) ∑_i ⟨A_i - U_i, R_{ii}⟩`. -/
theorem fenchel_exact_loewner_extractable {q a : ℕ} (hq : 2 ≤ q)
    (Z U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (R : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hU_psd : ∀ i, (U i).PosSemidef)
    (hU_supp : ∀ i, SupportedOn (U i) (setBlock q a Y i))
    (hR_psd : R.PosSemidef)
    (hR_supp : SupportedOn R (setU q a Y)) :
    let ZU := fenchelZU U + R
    let W := fenchelWLoewner Z U R
    (∀ j, (fenchelWj Z U j).PosSemidef) ∧
    W.PosSemidef ∧
    (∀ j, SupportedOn (fenchelWj Z U j) (setEj q a Y j)) ∧
    (∑ j : Fin (q + 1), fenchelWj Z U j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
      ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
      ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
    (((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) -
     (∑ j : Fin (q + 1), frobSq (fenchelWj Z U j) + ((q : ℝ) ^ 2 - 1) * frobSq W) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        ((∑ i : Fin (q + 1),
            (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i))) +
         (1 / (q : ℝ)) *
            ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
              frobSq (blkYY (Z i) - blkYY (Z k)))
      - 2 * ((q : ℝ) - 1) *
          ∑ i : Fin (q + 1), frobInner (blkUU (Z i) i i - blkUU (U i) i i) (blkUU R i i)) := by
  intro ZU W
  obtain ⟨hWj_psd, hW0_psd, hWj_supp, hlin0, hdef0, _⟩ :=
    fenchel_exact_block_diagonal hq Z U hZ_psd hZ_supp hU_psd hU_supp
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hW_psd : W.PosSemidef := hW0_psd.add hR_psd
  have hlin : ∑ j : Fin (q + 1), fenchelWj Z U j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
      ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
      ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU := by
    dsimp only [W, fenchelWLoewner, ZU]
    rw [smul_add, smul_add, ← add_assoc, hlin0, add_assoc]
  -- Compute `frobInner (fenchelW Z U - fenchelZU U) R`: only `(i, i)` blocks survive!
  have hZ_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (Z i) r k = 0 := fun i r k hrk => by
    ext α β
    exact hZ_supp i (Sum.inl (r, α)) (Sum.inl (k, β))
      (hrk.imp (fun h => by simp [setLocal, h]) (fun h => by simp [setLocal, h]))
  have hU_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (U i) r k = 0 := fun i r k hrk => by
    ext α β
    exact hU_supp i (Sum.inl (r, α)) (Sum.inl (k, β))
      (hrk.imp (fun h => by simp [setBlock, h]) (fun h => by simp [setBlock, h]))
  have hR_UY_0 : ∀ i, blkUY R i = 0 := fun i => by
    ext α y; exact hR_supp (Sum.inl (i, α)) (Sum.inr y) (Or.inr (by simp [setU]))
  have hR_YU_0 : ∀ k, blkYU R k = 0 := fun k => by
    ext y β; exact hR_supp (Sum.inr y) (Sum.inl (k, β)) (Or.inl (by simp [setU]))
  have hR_YY_0 : blkYY R = 0 := by
    ext y₁ y₂; exact hR_supp (Sum.inr y₁) (Sum.inr y₂) (Or.inl (by simp [setU]))
  have hdiff_blkUU : ∀ r k : Fin (q + 1),
      blkUU (fenchelW Z U - fenchelZU U) r k =
        if r = k then
          Complex.ofReal (1 / ((q : ℝ) + 1)) • (blkUU (Z r) r r - blkUU (U r) r r)
        else 0 := by
    intro r k
    ext α β
    simp only [blkUU, fenchelW, fenchelZU, Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hrk : r = k
    · subst hrk
      simp only [↓reduceIte, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, blkUU]
      rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
      · have hgc : ((q : ℝ) : ℂ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hgpos
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add]
        field_simp [hgc]
        ring
      · intro i _ hir; exact congr_fun (congr_fun (hU_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
      · intro h; exact False.elim (h (Finset.mem_univ r))
      · intro i _ hir
        have h1 := congr_fun (congr_fun (hZ_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
        have h2 := congr_fun (congr_fun (hU_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
        simp only [blkUU, Matrix.zero_apply] at h1 h2
        rw [h1, h2]; ring
      · intro h; exact False.elim (h (Finset.mem_univ r))
    · simp only [hrk, ↓reduceIte, Matrix.zero_apply]
      have hs1 : ∑ i : Fin (q + 1),
          (Complex.ofReal (1 / ((q : ℝ) + 1)) * Z i (Sum.inl (r, α)) (Sum.inl (k, β)) +
            Complex.ofReal ((q : ℝ) / ((q : ℝ) + 1)) * U i (Sum.inl (r, α)) (Sum.inl (k, β))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hor : r ≠ i ∨ k ≠ i := by
            by_contra hboth; push Not at hboth; rcases hboth with ⟨rfl, rfl⟩; exact hrk rfl
          have h1 := congr_fun (congr_fun (hZ_UU_0 i r k hor) α) β
          have h2 := congr_fun (congr_fun (hU_UU_0 i r k hor) α) β
          simp only [blkUU, Matrix.zero_apply] at h1 h2
          rw [h1, h2]; ring
      have hs2 : ∑ i : Fin (q + 1), U i (Sum.inl (r, α)) (Sum.inl (k, β)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hor : r ≠ i ∨ k ≠ i := by
            by_contra hboth; push Not at hboth; rcases hboth with ⟨rfl, rfl⟩; exact hrk rfl
          exact congr_fun (congr_fun (hU_UU_0 i r k hor) α) β
      rw [hs1, hs2, sub_zero]
  have hinner_diff :
      frobInner (fenchelW Z U) R - frobInner (fenchelZU U) R =
        (1 / ((q : ℝ) + 1)) *
          ∑ i : Fin (q + 1), frobInner (blkUU (Z i) i i - blkUU (U i) i i) (blkUU R i i) := by
    rw [← frobInner_sub_left, frobInner_block_decomp]
    simp only [hR_UY_0, hR_YU_0, hR_YY_0, frobInner, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, Finset.sum_const_zero, add_zero]
    change ∑ r : Fin (q + 1), ∑ k : Fin (q + 1),
        frobInner (blkUU (fenchelW Z U - fenchelZU U) r k) (blkUU R r k) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [hdiff_blkUU r r]
      simp only [↓reduceIte]
      exact frobInner_smul_left (1 / ((q : ℝ) + 1)) _ _
    · intro k _ hkr
      rw [hdiff_blkUU r k]
      simp [hkr.symm, frobInner]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  have hdef :
      ((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) -
      (∑ j : Fin (q + 1), frobSq (fenchelWj Z U j) + ((q : ℝ) ^ 2 - 1) * frobSq W) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        ((∑ i : Fin (q + 1),
            (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i))) +
         (1 / (q : ℝ)) *
            ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
              frobSq (blkYY (Z i) - blkYY (Z k)))
      - 2 * ((q : ℝ) - 1) *
          ∑ i : Fin (q + 1), frobInner (blkUU (Z i) i i - blkUU (U i) i i) (blkUU R i i) := by
    dsimp only [ZU, W, fenchelWLoewner]
    rw [frobSq_add (fenchelZU U) R, frobSq_add (fenchelW Z U) R]
    have hstep :
        ((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) +
            ((q : ℝ) ^ 2 - 1) * (frobSq (fenchelZU U) + frobSq R + 2 * frobInner (fenchelZU U) R)) -
        (∑ j : Fin (q + 1), frobSq (fenchelWj Z U j) +
            ((q : ℝ) ^ 2 - 1) * (frobSq (fenchelW Z U) + frobSq R + 2 * frobInner (fenchelW Z U) R)) =
        (((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelZU U)) -
         (∑ j : Fin (q + 1), frobSq (fenchelWj Z U j) + ((q : ℝ) ^ 2 - 1) * frobSq (fenchelW Z U)))
        - 2 * ((q : ℝ) ^ 2 - 1) * (frobInner (fenchelW Z U) R - frobInner (fenchelZU U) R) := by
      ring
    rw [hstep, hdef0, hinner_diff]
    have hg_ne : (q : ℝ) + 1 ≠ 0 := ne_of_gt hgpos
    have hcoeff : 2 * ((q : ℝ) ^ 2 - 1) * (1 / ((q : ℝ) + 1)) = 2 * ((q : ℝ) - 1) := by
      field_simp [hg_ne]
      ring
    linarith [show 2 * ((q : ℝ) ^ 2 - 1) *
        ((1 / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1),
          frobInner (blkUU (Z i) i i - blkUU (U i) i i) (blkUU R i i)) =
        2 * ((q : ℝ) - 1) * ∑ i : Fin (q + 1),
          frobInner (blkUU (Z i) i i - blkUU (U i) i i) (blkUU R i i) by
      rw [← mul_assoc, hcoeff]]
  exact ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdef⟩

/-- Block-diagonal extraction `diagBlockU Z i` supported on `setBlock q a Y i`. -/
def diagBlockU {q a : ℕ}
    (Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) (i : Fin (q + 1)) :
    Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
  extZero (setBlock q a Y i) (submat (Z i) (setBlock q a Y i))

/-- **Loewner-Dominant Off-Diagonal Block Fenchel Splitting Corollary:**
    For EVERY arbitrary dense complex off-diagonal `Z_U ⪰ ⨁_i A_i` (supported on `U`),
    setting `U_i = A_i` kills the cross-term identically and certifies exact block Fenchel splitting unconditionally! -/
theorem fenchel_exact_loewner_dominant {q a : ℕ} (hq : 2 ≤ q)
    (Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hZU_supp : SupportedOn ZU (setU q a Y))
    (hdom : (ZU - fenchelZU (diagBlockU Z)).PosSemidef) :
    ∃ (Wj : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
      (W : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ),
      (∀ j, (Wj j).PosSemidef) ∧
      W.PosSemidef ∧
      (∀ j, SupportedOn (Wj j) (setEj q a Y j)) ∧
      (∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
        ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
        ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
      (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W ≤
        (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) := by
  let U := diagBlockU Z
  let R := ZU - fenchelZU U
  have hU_psd : ∀ i, (U i).PosSemidef := fun i =>
    extZero_posSemidef (setBlock q a Y i) (submat_posSemidef (hZ_psd i) (setBlock q a Y i))
  have hU_supp : ∀ i, SupportedOn (U i) (setBlock q a Y i) := fun i =>
    extZero_supportedOn (setBlock q a Y i) _
  have hR_supp : SupportedOn R (setU q a Y) := by
    intro x y hxy
    simp only [R, fenchelZU, Matrix.sub_apply, Matrix.sum_apply]
    rw [hZU_supp x y hxy, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub : setBlock q a Y i ⊆ setU q a Y := fun z hz => by
      cases z with
      | inl _ => simp [setU]
      | inr _ => simp [setBlock] at hz
    exact hU_supp i x y (hxy.imp (fun hx h => hx (hsub h)) (fun hy h => hy (hsub h)))
  have hZU_eq : fenchelZU U + R = ZU := by dsimp only [R]; abel
  obtain ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdef⟩ :=
    fenchel_exact_loewner_extractable hq Z U R hZ_psd hZ_supp hU_psd hU_supp hdom hR_supp
  rw [hZU_eq] at hlin hdef
  have hAU0 : ∀ i, blkUU (Z i) i i - blkUU (U i) i i = 0 := fun i => by
    have heq : blkUU (U i) i i = blkUU (Z i) i i := by
      ext α β; simp [U, diagBlockU, blkUU, extZero, submat, setBlock]
    rw [heq, sub_self]
  have hcross0 : ∑ i : Fin (q + 1),
      frobInner (blkUU (Z i) i i - blkUU (U i) i i) (blkUU R i i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hAU0 i]; simp [frobInner]
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdef_nn : 0 ≤ (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
      ((∑ i : Fin (q + 1),
          (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i))) +
       (1 / (q : ℝ)) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
            frobSq (blkYY (Z i) - blkYY (Z k))) := by
    refine mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun _ _ => add_nonneg (frobSq_nonneg _) (mul_nonneg (by norm_num) (frobSq_nonneg _))
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  rw [hcross0, mul_zero, sub_zero] at hdef
  exact ⟨fenchelWj Z U, fenchelWLoewner Z U R, hWj_psd, hW_psd, hWj_supp, hlin,
    by linarith only [hdef, hdef_nn]⟩

omit [DecidableEq Y] in
/-- **Bounded Core Ratio Off-Diagonal Block Fenchel Splitting Corollary (Including Arbitrary Rank-1 / Dense `Z_U ⪰ 0`):**
    For EVERY arbitrary dense complex off-diagonal `Z_U ⪰ 0` supported on `U` satisfying
    `‖(Z_U)_{ii}‖_F ≤ ((q² + q + 1) / (2 q (q + 1))) ‖A_i‖_F` for all `i`, choosing `D = 0, R = Z_U`
    certifies exact block Fenchel splitting unconditionally! -/
theorem fenchel_exact_bounded_ratio {q a : ℕ} (hq : 2 ≤ q)
    (Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hZU_psd : ZU.PosSemidef)
    (hZU_supp : SupportedOn ZU (setU q a Y))
    (hratio : ∀ i : Fin (q + 1),
      Real.sqrt (frobSq (blkUU ZU i i)) ≤
        (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) *
          Real.sqrt (frobSq (blkUU (Z i) i i))) :
    ∃ (Wj : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
      (W : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ),
      (∀ j, (Wj j).PosSemidef) ∧
      W.PosSemidef ∧
      (∀ j, SupportedOn (Wj j) (setEj q a Y j)) ∧
      (∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
        ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
        ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
      (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W ≤
        (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) := by
  let U : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun _ => 0
  have hZU_eq : fenchelZU U + ZU = ZU := by simp [fenchelZU, U]
  obtain ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdef⟩ :=
    fenchel_exact_loewner_extractable hq Z U ZU hZ_psd hZ_supp
      (fun _ => Matrix.PosSemidef.zero) (fun _ _ _ _ => rfl) hZU_psd hZU_supp
  rw [hZU_eq] at hlin hdef
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hcross_le : 2 * ((q : ℝ) - 1) *
      ∑ i : Fin (q + 1), frobInner (blkUU (Z i) i i - blkUU (U i) i i) (blkUU ZU i i) ≤
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        ∑ i : Fin (q + 1), frobSq (blkUU (Z i) i i - blkUU (U i) i i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hU0 : blkUU (U i) i i = 0 := rfl
    rw [hU0, sub_zero]
    have hcs := frobInner_le_sqrt_mul_sqrt (blkUU (Z i) i i) (blkUU ZU i i)
    have hmul := mul_le_mul_of_nonneg_left (hratio i) (Real.sqrt_nonneg (frobSq (blkUU (Z i) i i)))
    have hsq : Real.sqrt (frobSq (blkUU (Z i) i i)) *
        ((((q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) *
          Real.sqrt (frobSq (blkUU (Z i) i i))) =
        (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) *
          frobSq (blkUU (Z i) i i) := by
      rw [mul_left_comm, Real.mul_self_sqrt (frobSq_nonneg (blkUU (Z i) i i))]
    have hstep1 : frobInner (blkUU (Z i) i i) (blkUU ZU i i) ≤
        (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) *
          frobSq (blkUU (Z i) i i) := hcs.trans (hmul.trans_eq hsq)
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ 2 * ((q : ℝ) - 1) by linarith)
    have halg : 2 * ((q : ℝ) - 1) *
        ((((q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) *
          frobSq (blkUU (Z i) i i)) =
        (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) * frobSq (blkUU (Z i) i i) := by
      field_simp [ne_of_gt hqpos, ne_of_gt hgpos]
      ring
    linarith only [hstep2, halg]
  have hrest_nn : 0 ≤ (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
      ((∑ i : Fin (q + 1), 2 * frobSq (blkUY (Z i) i)) +
       (1 / (q : ℝ)) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
            frobSq (blkYY (Z i) - blkYY (Z k))) := by
    refine mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (frobSq_nonneg _)
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have hsplit : (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
      ((∑ i : Fin (q + 1),
          (frobSq (blkUU (Z i) i i - blkUU (U i) i i) + 2 * frobSq (blkUY (Z i) i))) +
       (1 / (q : ℝ)) *
          ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
            frobSq (blkYY (Z i) - blkYY (Z k))) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        (∑ i : Fin (q + 1), frobSq (blkUU (Z i) i i - blkUU (U i) i i)) +
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) * ((q : ℝ) + 1))) *
        ((∑ i : Fin (q + 1), 2 * frobSq (blkUY (Z i) i)) +
         (1 / (q : ℝ)) *
            ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
              frobSq (blkYY (Z i) - blkYY (Z k))) := by
    rw [Finset.sum_add_distrib]
    ring
  exact ⟨fenchelWj Z U, fenchelWLoewner Z U ZU, hWj_psd, hW_psd, hWj_supp, hlin,
    by linarith only [hdef, hsplit, hcross_le, hrest_nn]⟩

omit [DecidableEq Y] in
/-- **Rank-1 Specialization of Corollary 3.2(1b):**
    For any rank-1 PSD matrix `Z_U = u uᴴ` supported on `U` whose block energy
    `‖u_i‖² ≤ ((q² + q + 1) / (2 q (q + 1))) ‖A_i‖_F` for all `i`, exact block Fenchel splitting holds unconditionally! -/
theorem fenchel_exact_rankOne_bounded_ratio {q a : ℕ} (hq : 2 ≤ q)
    (Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (u : BlockIdx q a Y → ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hu_supp : ∀ y : Y, u (Sum.inr y) = 0)
    (hratio : ∀ i : Fin (q + 1),
      (∑ α : Fin a, Complex.normSq (u (Sum.inl (i, α)))) ≤
        (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) *
          Real.sqrt (frobSq (blkUU (Z i) i i))) :
    let ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := Matrix.vecMulVec u (star u)
    ∃ (Wj : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
      (W : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ),
      (∀ j, (Wj j).PosSemidef) ∧
      W.PosSemidef ∧
      (∀ j, SupportedOn (Wj j) (setEj q a Y j)) ∧
      (∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
        ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
        ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
      (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W ≤
        (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) := by
  intro ZU
  have hZU_psd : ZU.PosSemidef := by
    have hHerm : ZU.IsHermitian := by
      ext x y
      simp [ZU, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
    have hval : star v ⬝ᵥ (ZU *ᵥ v) = star (star u ⬝ᵥ v) * (star u ⬝ᵥ v) := by
      simp only [ZU, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hval]
    exact star_mul_self_nonneg (star u ⬝ᵥ v)
  have hZU_supp : SupportedOn ZU (setU q a Y) := by
    intro x y hxy
    rcases hxy with hx | hy
    · cases x with
      | inl _ => simp [setU] at hx
      | inr y0 => simp [ZU, Matrix.vecMulVec_apply, hu_supp y0]
    · cases y with
      | inl _ => simp [setU] at hy
      | inr y0 => simp [ZU, Matrix.vecMulVec_apply, hu_supp y0]
  have hratio' : ∀ i : Fin (q + 1),
      Real.sqrt (frobSq (blkUU ZU i i)) ≤
        (((q : ℝ) ^ 2 + (q : ℝ) + 1) / (2 * (q : ℝ) * ((q : ℝ) + 1))) *
          Real.sqrt (frobSq (blkUU (Z i) i i)) := by
    intro i
    have hfrob_ui : frobSq (blkUU ZU i i) =
        (∑ α : Fin a, Complex.normSq (u (Sum.inl (i, α)))) ^ 2 := by
      rw [frobSq_eq_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp [ZU, blkUU, Matrix.vecMulVec_apply, map_mul, Complex.normSq_conj]
    rw [hfrob_ui, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
    exact hratio i
  exact fenchel_exact_bounded_ratio hq Z ZU hZ_psd hZ_supp hZU_psd hZU_supp hratio'

/-! ### Part 3B: Schur-Decoupled Off-Diagonal Block Fenchel Splitting -/

/-- Schur-decoupled local witness `W_j = ∑_{i ≠ j} (Z_i^schur + (1/q) S_i^full)`. -/
noncomputable def fenchelSchurWj {q a : ℕ}
    (Zsch Sres : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (j : Fin (q + 1)) : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
  ∑ i ∈ Finset.univ.erase j, (Zsch i + Complex.ofReal (1 / (q : ℝ)) • Sres i)

/-- Schur-decoupled global witness `W = Z_U + (1/(q+1)) ∑_i S_i^full`. -/
noncomputable def fenchelSchurW {q a : ℕ}
    (Sres : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) :
    Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
  ZU + Complex.ofReal (1 / ((q : ℝ) + 1)) • ∑ i : Fin (q + 1), Sres i

omit [DecidableEq Y] in
/-- **Schur-Decoupled Off-Diagonal Block Fenchel Splitting Master Identity:**
    For EVERY `q ≥ 2`, arbitrary `a`, finite `Y`, ANY PSD decomposition `Z_i = Zsch_i + Sres_i`
    (with `Zsch_i ⪰ 0` supported on `{i} ∪ Y` and `Sres_i ⪰ 0` supported on `Y`), and EVERY
    **arbitrary unbounded dense complex off-diagonal PSD matrix `Z_U ⪰ 0`** supported on `U`:
    1. `W_j` and `W` are manifestly PSD; `W_j` is supported on `E_j`.
    2. Exact linear balance: `∑_j W_j + (q² - 1) W = q ∑_i Z_i + (q² - 1) Z_U`.
    3. **100% cancellation of arbitrary dense `Z_U`**, leaving the exact `(Y, Y)`-only defect (3.8):
       `RHS - LHS = ((q³ - 1) / (q² (q + 1))) ∑_{i < k} ‖S_i - S_k‖_F²`
       `  + (2 (q - 1) / q) ∑_{i < k} ⟨P_i - P_k, S_i - S_k⟩ - 2 (q - 1) ∑_{i < k} ⟨P_i, P_k⟩`,
       where `P_i = blkYY (Zsch i)` and `S_i = blkYY (Sres i)`. -/
theorem fenchel_exact_schur_decoupled {q a : ℕ} (hq : 2 ≤ q)
    (Zsch Sres : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZsch_psd : ∀ i, (Zsch i).PosSemidef)
    (hZsch_supp : ∀ i, SupportedOn (Zsch i) (setLocal q a Y i))
    (hSres_psd : ∀ i, (Sres i).PosSemidef)
    (hSres_supp : ∀ i, SupportedOn (Sres i) (setY q a Y))
    (hZU_psd : ZU.PosSemidef)
    (hZU_supp : SupportedOn ZU (setU q a Y)) :
    let Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun i => Zsch i + Sres i
    let Wj := fenchelSchurWj Zsch Sres
    let W := fenchelSchurW Sres ZU
    let P : Fin (q + 1) → Matrix Y Y ℂ := fun i => blkYY (Zsch i)
    let S : Fin (q + 1) → Matrix Y Y ℂ := fun i => blkYY (Sres i)
    (∀ j, (Wj j).PosSemidef) ∧
    W.PosSemidef ∧
    (∀ j, SupportedOn (Wj j) (setEj q a Y j)) ∧
    (∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
      ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
      ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
    (((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) -
     (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) ^ 2 * ((q : ℝ) + 1))) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m), frobSq (S i - S k)
      + (2 * ((q : ℝ) - 1) / (q : ℝ)) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
          frobInner (P i - P k) (S i - S k)
      - 2 * ((q : ℝ) - 1) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
          frobInner (P i) (P k)) := by
  intro Z Wj W P S
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hgpos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  -- (1) Manifest PSD of `Wj` and `W`.
  have hWj_psd : ∀ j, (Wj j).PosSemidef := fun j =>
    Matrix.posSemidef_sum _ fun i _ =>
      (hZsch_psd i).add (posSemidef_smul_real (by positivity) (hSres_psd i))
  have hW_psd : W.PosSemidef :=
    hZU_psd.add (posSemidef_smul_real (by positivity) (Matrix.posSemidef_sum _ fun i _ => hSres_psd i))
  -- (2) Support of `Wj j` on `setEj j`.
  have hWj_supp : ∀ j, SupportedOn (Wj j) (setEj q a Y j) := by
    intro j x y hxy
    simp only [Wj, fenchelSchurWj, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hloc_sub : setLocal q a Y i ⊆ setEj q a Y j := fun z hz => by
      cases z with
      | inl ka =>
        simp only [setLocal, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hz
        simp [setEj, hz, hij]
      | inr _ => simp [setEj]
    have hY_sub : setY q a Y ⊆ setEj q a Y j := fun z hz => by
      cases z with
      | inl _ => simp [setY] at hz
      | inr _ => simp [setEj]
    have h1 := hZsch_supp i x y (hxy.imp (fun hx h => hx (hloc_sub h)) (fun hy h => hy (hloc_sub h)))
    have h2 := hSres_supp i x y (hxy.imp (fun hx h => hx (hY_sub h)) (fun hy h => hy (hY_sub h)))
    rw [h1, h2]; ring
  -- (3) Exact linear balance.
  have hlin : ∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
      ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
      ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU := by
    have hsum_erase : ∀ f : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ,
        ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = ((q : ℝ) : ℂ) • ∑ i : Fin (q + 1), f i := by
      intro f
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : ∀ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i x y = (∑ i, f i x y) - f j x y :=
        fun j => Finset.sum_erase_eq_sub (Finset.mem_univ j)
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Complex.ofReal_natCast]
      ring
    dsimp only [Wj, fenchelSchurWj, W, fenchelSchurW, Z]
    rw [hsum_erase]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hqc : ((q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hqpos
    have hgc : ((q : ℝ) : ℂ) + 1 ≠ 0 := by exact_mod_cast ne_of_gt hgpos
    push_cast
    field_simp [hqc, hgc]
    ring
  -- (4) Exact blockwise Frobenius expansion!
  let A : Fin (q + 1) → Matrix (Fin a) (Fin a) ℂ := fun i => blkUU (Zsch i) i i
  let B : Fin (q + 1) → Matrix (Fin a) Y ℂ := fun i => blkUY (Zsch i) i
  let SP : Matrix Y Y ℂ := ∑ i : Fin (q + 1), P i
  let SS : Matrix Y Y ℂ := ∑ i : Fin (q + 1), S i
  have hZsch_UU_0 : ∀ i r k, (r ≠ i ∨ k ≠ i) → blkUU (Zsch i) r k = 0 := fun i r k hrk => by
    ext α β
    exact hZsch_supp i (Sum.inl (r, α)) (Sum.inl (k, β))
      (hrk.imp (fun h => by simp [setLocal, h]) (fun h => by simp [setLocal, h]))
  have hZsch_UY_0 : ∀ i r, r ≠ i → blkUY (Zsch i) r = 0 := fun i r hri => by
    ext α y; exact hZsch_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inl (by simp [setLocal, hri]))
  have hSres_UU_0 : ∀ i r k, blkUU (Sres i) r k = 0 := fun i r k => by
    ext α β; exact hSres_supp i (Sum.inl (r, α)) (Sum.inl (k, β)) (Or.inl (by simp [setY]))
  have hSres_UY_0 : ∀ i r, blkUY (Sres i) r = 0 := fun i r => by
    ext α y; exact hSres_supp i (Sum.inl (r, α)) (Sum.inr y) (Or.inl (by simp [setY]))
  have hZU_UY_0 : ∀ r, blkUY ZU r = 0 := fun r => by
    ext α y; exact hZU_supp (Sum.inl (r, α)) (Sum.inr y) (Or.inr (by simp [setU]))
  have hZU_YU_0 : ∀ k, blkYU ZU k = 0 := fun k => by
    ext y β; exact hZU_supp (Sum.inr y) (Sum.inl (k, β)) (Or.inl (by simp [setU]))
  have hZU_YY_0 : blkYY ZU = 0 := by
    ext y₁ y₂; exact hZU_supp (Sum.inr y₁) (Sum.inr y₂) (Or.inl (by simp [setU]))
  have hZ_herm : ∀ i, (Z i).IsHermitian := fun i =>
    (hZsch_psd i).isHermitian.add (hSres_psd i).isHermitian
  -- Frobenius norm of `Z i`:
  have hfrob_Z : ∀ i, frobSq (Z i) = frobSq (A i) + 2 * frobSq (B i) + frobSq (P i + S i) := by
    intro i
    rw [frobSq_block_decomp (Z i)]
    have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (Z i) r k) = frobSq (A i) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · congr 1; ext α β; simp [Z, A, blkUU, show Sres i (Sum.inl (i, α)) (Sum.inl (i, β)) = 0 from
            congr_fun (congr_fun (hSres_UU_0 i i i) α) β]
        · intro k _ hki
          have : blkUU (Z i) i k = 0 := by
            ext α β
            have h1 := congr_fun (congr_fun (hZsch_UU_0 i i k (Or.inr hki)) α) β
            have h2 := congr_fun (congr_fun (hSres_UU_0 i i k) α) β
            simp only [Z, blkUU, Matrix.add_apply, Matrix.zero_apply] at h1 h2 ⊢
            rw [h1, h2, add_zero]
          rw [this, frobSq_zero]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      · intro r _ hri
        exact Finset.sum_eq_zero fun k _ => by
          have : blkUU (Z i) r k = 0 := by
            ext α β
            have h1 := congr_fun (congr_fun (hZsch_UU_0 i r k (Or.inl hri)) α) β
            have h2 := congr_fun (congr_fun (hSres_UU_0 i r k) α) β
            simp only [Z, blkUU, Matrix.add_apply, Matrix.zero_apply] at h1 h2 ⊢
            rw [h1, h2, add_zero]
          rw [this, frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (Z i) r) = frobSq (B i) := by
      rw [Finset.sum_eq_single i]
      · congr 1; ext α y; simp [Z, B, blkUY, show Sres i (Sum.inl (i, α)) (Sum.inr y) = 0 from
          congr_fun (congr_fun (hSres_UY_0 i i) α) y]
      · intro r _ hri
        have : blkUY (Z i) r = 0 := by
          ext α y
          have h1 := congr_fun (congr_fun (hZsch_UY_0 i r hri) α) y
          have h2 := congr_fun (congr_fun (hSres_UY_0 i r) α) y
          simp only [Z, blkUY, Matrix.add_apply, Matrix.zero_apply] at h1 h2 ⊢
          rw [h1, h2, add_zero]
        rw [this, frobSq_zero]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (Z i) r) = ∑ r : Fin (q + 1), frobSq (blkUY (Z i) r) :=
      Finset.sum_congr rfl fun r _ => by rw [← blkUY_conjTranspose (hZ_herm i) r, frobSq_conjTranspose]
    have hYY : blkYY (Z i) = P i + S i := rfl
    rw [hUU, hYU, hUY, hYY]
    ring
  -- Frobenius norm of `Wj j`:
  have hfrob_Wj : ∀ j, frobSq (Wj j) =
      (∑ i ∈ Finset.univ.erase j, frobSq (A i))
      + 2 * (∑ i ∈ Finset.univ.erase j, frobSq (B i))
      + frobSq ((SP - P j) + Complex.ofReal (1 / (q : ℝ)) • (SS - S j)) := by
    intro j
    rw [frobSq_block_decomp (Wj j)]
    have hblkUU : ∀ r k, blkUU (Wj j) r k = if r = k ∧ r ≠ j then A r else 0 := by
      intro r k; ext α β
      simp only [Wj, fenchelSchurWj, blkUU, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases h : r = k ∧ r ≠ j
      · rcases h with ⟨rfl, hrj⟩
        have hr_mem : r ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩
        rw [Finset.sum_eq_single r]
        · have h2 := congr_fun (congr_fun (hSres_UU_0 r r r) α) β
          simp only [blkUU, Matrix.zero_apply] at h2
          simp [A, blkUU, hrj, h2]
        · intro i _ hir
          have h1 := congr_fun (congr_fun (hZsch_UU_0 i r r (Or.inl (Ne.symm hir))) α) β
          have h2 := congr_fun (congr_fun (hSres_UU_0 i r r) α) β
          simp only [blkUU, Matrix.zero_apply] at h1 h2; rw [h1, h2]; ring
        · intro hm; exact False.elim (hm hr_mem)
      · simp only [h, ↓reduceIte, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hor : r ≠ i ∨ k ≠ i := by
          by_contra hboth; push Not at hboth; rcases hboth with ⟨rfl, rfl⟩; exact h ⟨rfl, hij⟩
        have h1 := congr_fun (congr_fun (hZsch_UU_0 i r k hor) α) β
        have h2 := congr_fun (congr_fun (hSres_UU_0 i r k) α) β
        simp only [blkUU, Matrix.zero_apply] at h1 h2; rw [h1, h2]; ring
    have hblkUY : ∀ r, blkUY (Wj j) r = if r ≠ j then B r else 0 := by
      intro r; ext α y
      simp only [Wj, fenchelSchurWj, blkUY, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      by_cases hrj : r ≠ j
      · have hr_mem : r ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩
        rw [Finset.sum_eq_single r]
        · have h2 := congr_fun (congr_fun (hSres_UY_0 r r) α) y
          simp only [blkUY, Matrix.zero_apply] at h2
          simp [B, blkUY, hrj, h2]
        · intro i _ hir
          have h1 := congr_fun (congr_fun (hZsch_UY_0 i r (Ne.symm hir)) α) y
          have h2 := congr_fun (congr_fun (hSres_UY_0 i r) α) y
          simp only [blkUY, Matrix.zero_apply] at h1 h2; rw [h1, h2]; ring
        · intro hm; exact False.elim (hm hr_mem)
      · simp only [hrj, ↓reduceIte, Matrix.zero_apply]
        push Not at hrj; subst hrj
        refine Finset.sum_eq_zero fun i hi => ?_
        have h1 := congr_fun (congr_fun (hZsch_UY_0 i r (Finset.ne_of_mem_erase hi).symm) α) y
        have h2 := congr_fun (congr_fun (hSres_UY_0 i r) α) y
        simp only [blkUY, Matrix.zero_apply] at h1 h2; rw [h1, h2]; ring
    have hblkYY : blkYY (Wj j) = (SP - P j) + Complex.ofReal (1 / (q : ℝ)) • (SS - S j) := by
      ext y₁ y₂
      simp only [Wj, fenchelSchurWj, SP, SS, P, S, blkYY, Matrix.sum_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    have hUU : ∑ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (Wj j) r k) =
        ∑ i ∈ Finset.univ.erase j, frobSq (A i) := by
      have h1 : ∀ r : Fin (q + 1), ∑ k : Fin (q + 1), frobSq (blkUU (Wj j) r k) =
          if r ≠ j then frobSq (A r) else 0 := fun r => by
        rw [Finset.sum_eq_single r]
        · by_cases hrj : r ≠ j <;> simp [hblkUU, hrj, frobSq_zero]
        · intro k _ hkr; rw [hblkUU r k]; simp [hkr.symm, frobSq_zero]
        · intro h; exact False.elim (h (Finset.mem_univ r))
      simp_rw [h1]
      rw [← Finset.sum_filter]
      have heq : Finset.univ.filter (fun r : Fin (q + 1) => r ≠ j) = Finset.univ.erase j := by
        ext r; simp [Finset.mem_erase, Finset.mem_filter]
      rw [heq]
    have hUY : ∑ r : Fin (q + 1), frobSq (blkUY (Wj j) r) =
        ∑ i ∈ Finset.univ.erase j, frobSq (B i) := by
      have h1 : ∀ r : Fin (q + 1), frobSq (blkUY (Wj j) r) = if r ≠ j then frobSq (B r) else 0 :=
        fun r => by rw [hblkUY r]; split_ifs; rfl; exact frobSq_zero
      simp_rw [h1]
      rw [← Finset.sum_filter]
      have heq : Finset.univ.filter (fun r : Fin (q + 1) => r ≠ j) = Finset.univ.erase j := by
        ext r; simp [Finset.mem_erase, Finset.mem_filter]
      rw [heq]
    have hYU : ∑ r : Fin (q + 1), frobSq (blkYU (Wj j) r) = ∑ r : Fin (q + 1), frobSq (blkUY (Wj j) r) :=
      Finset.sum_congr rfl fun r _ => by
        rw [← blkUY_conjTranspose (hWj_psd j).isHermitian r, frobSq_conjTranspose]
    rw [hUU, hYU, hUY, hblkYY]
    ring
  -- Frobenius norm of `W`: `frobSq W = frobSq ZU + (1/(q+1))^2 * frobSq SS`!
  have hfrob_W : frobSq W = frobSq ZU + (1 / ((q : ℝ) + 1)) ^ 2 * frobSq SS := by
    rw [frobSq_block_decomp W, frobSq_block_decomp ZU]
    have hUU : ∀ r k, blkUU W r k = blkUU ZU r k := fun r k => by
      ext α β
      simp only [W, fenchelSchurW, blkUU, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_zero fun i _ =>
        show Sres i (Sum.inl (r, α)) (Sum.inl (k, β)) = 0 from
          congr_fun (congr_fun (hSres_UU_0 i r k) α) β]
      ring
    have hUY : ∀ r, blkUY W r = 0 := fun r => by
      ext α y
      simp only [W, fenchelSchurW, blkUY, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, Matrix.zero_apply]
      rw [show ZU (Sum.inl (r, α)) (Sum.inr y) = 0 from congr_fun (congr_fun (hZU_UY_0 r) α) y,
        Finset.sum_eq_zero fun i _ =>
          show Sres i (Sum.inl (r, α)) (Sum.inr y) = 0 from
            congr_fun (congr_fun (hSres_UY_0 i r) α) y]
      ring
    have hYU : ∀ k, blkYU W k = 0 := fun k => by
      rw [← blkUY_conjTranspose hW_psd.isHermitian k, hUY k, Matrix.conjTranspose_zero]
    have hYY : blkYY W = Complex.ofReal (1 / ((q : ℝ) + 1)) • SS := by
      ext y₁ y₂
      simp only [W, fenchelSchurW, SS, S, blkYY, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul]
      rw [show ZU (Sum.inr y₁) (Sum.inr y₂) = 0 from congr_fun (congr_fun hZU_YY_0 y₁) y₂, zero_add]
    simp only [hUU, hUY, hYU, hZU_UY_0, hZU_YU_0, hZU_YY_0, hYY, frobSq_zero,
      Finset.sum_const_zero, add_zero, frobSq_smul_real]
  -- Pure `(Y, Y)` algebra finishing (3.8)!
  have hmult : ∀ f : Fin (q + 1) → ℝ,
      ∑ j : Fin (q + 1), ∑ i ∈ Finset.univ.erase j, f i = (q : ℝ) * ∑ i : Fin (q + 1), f i := by
    intro f
    have h1 : ∀ j, ∑ i ∈ Finset.univ.erase j, f i = (∑ i, f i) - f j := fun j =>
      Finset.sum_erase_eq_sub (Finset.mem_univ j)
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; ring
  have hvarP : ∑ j : Fin (q + 1), frobSq (SP - P j) =
      ((q : ℝ) - 1) * frobSq SP + ∑ i : Fin (q + 1), frobSq (P i) := by
    simp_rw [frobSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← frobInner_sum_right]
    change (((q + 1 : ℕ) : ℝ) * frobSq SP + ∑ j, frobSq (P j)) - 2 * frobInner SP SP = _
    rw [frobInner_self]; push_cast; ring
  have hvarS : ∑ j : Fin (q + 1), frobSq (SS - S j) =
      ((q : ℝ) - 1) * frobSq SS + ∑ i : Fin (q + 1), frobSq (S i) := by
    simp_rw [frobSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← frobInner_sum_right]
    change (((q + 1 : ℕ) : ℝ) * frobSq SS + ∑ j, frobSq (S j)) - 2 * frobInner SS SS = _
    rw [frobInner_self]; push_cast; ring
  have hvarPS : ∑ j : Fin (q + 1), frobInner (SP - P j) (SS - S j) =
      ((q : ℝ) - 1) * frobInner SP SS + ∑ i : Fin (q + 1), frobInner (P i) (S i) := by
    have hterm : ∀ j, frobInner (SP - P j) (SS - S j) =
        frobInner SP SS - frobInner SP (S j) - frobInner (P j) SS + frobInner (P j) (S j) := fun j => by
      rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← frobInner_sum_right, ← frobInner_sum_left]
    change (((q + 1 : ℕ) : ℝ) * frobInner SP SS - frobInner SP SS - frobInner SP SS) + _ = _
    push_cast; ring
  have hSS_var : frobSq SS =
      ((q : ℝ) + 1) * (∑ i : Fin (q + 1), frobSq (S i)) -
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m), frobSq (S i - S k) := by
    have h1 := sum_lt_eq_half_sum_sq (Finset.univ : Finset (Fin (q + 1))) S
    have h2 := frobSq_pairwise_diff_sum (Finset.univ : Finset (Fin (q + 1))) S
    rw [Finset.card_univ, Fintype.card_fin] at h2
    push_cast at h2
    dsimp only [SS]
    linarith only [h1, h2]
  have hPS_var : frobInner SP SS =
      ((q : ℝ) + 1) * (∑ i : Fin (q + 1), frobInner (P i) (S i)) -
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
        frobInner (P i - P k) (S i - S k) := by
    have h := sum_lt_frobInner_diff (Finset.univ : Finset (Fin (q + 1))) P S
    rw [Finset.card_univ, Fintype.card_fin] at h
    push_cast at h
    dsimp only [SP, SS]
    linarith only [h]
  have hSP_eq : frobSq SP =
      (∑ i : Fin (q + 1), frobSq (P i)) +
      2 * ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m), frobInner (P i) (P k) :=
    frobSq_sum_eq_diag_add_two_lt Finset.univ P
  have hdef :
      ((q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) -
      (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W) =
      (((q : ℝ) ^ 3 - 1) / ((q : ℝ) ^ 2 * ((q : ℝ) + 1))) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m), frobSq (S i - S k)
      + (2 * ((q : ℝ) - 1) / (q : ℝ)) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
          frobInner (P i - P k) (S i - S k)
      - 2 * ((q : ℝ) - 1) *
        ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
          frobInner (P i) (P k) := by
    simp_rw [hfrob_Z, hfrob_Wj, frobSq_add, frobSq_smul_real, frobInner_smul_right]
    rw [hfrob_W]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmult (fun i => frobSq (A i)), hmult (fun i => frobSq (B i)),
      hvarP, hvarS, hvarPS, hSS_var, hPS_var, hSP_eq]
    field_simp [ne_of_gt hqpos, ne_of_gt hgpos]
    ring
  exact ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdef⟩

/-- **Zero-Coupling Unbounded Off-Diagonal Block Fenchel Splitting Corollary:**
    Whenever `B_i = blkUY (Z i) i = 0` for all `i`, exact block Fenchel splitting holds unconditionally for EVERY
    arbitrary unbounded dense complex off-diagonal `Z_U ⪰ 0` supported on `U`, with exact defect
    `((q³ - 1) / (q² (q + 1))) ∑_{i < k} ‖C_i - C_k‖_F² ≥ 0`. -/
theorem fenchel_exact_zero_coupling {q a : ℕ} (hq : 2 ≤ q)
    (Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hB0 : ∀ i, blkUY (Z i) i = 0)
    (hZU_psd : ZU.PosSemidef)
    (hZU_supp : SupportedOn ZU (setU q a Y)) :
    ∃ (Wj : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
      (W : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ),
      (∀ j, (Wj j).PosSemidef) ∧
      W.PosSemidef ∧
      (∀ j, SupportedOn (Wj j) (setEj q a Y j)) ∧
      (∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
        ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
        ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
      (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W ≤
        (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) := by
  let Zsch : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
    fun i => extZero (setBlock q a Y i) (submat (Z i) (setBlock q a Y i))
  let Sres : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ :=
    fun i => extZero (setY q a Y) (submat (Z i) (setY q a Y))
  have hZsch_psd : ∀ i, (Zsch i).PosSemidef := fun i =>
    extZero_posSemidef _ (submat_posSemidef (hZ_psd i) _)
  have hZsch_supp : ∀ i, SupportedOn (Zsch i) (setLocal q a Y i) := fun i x y hxy => by
    have hsub : setBlock q a Y i ⊆ setLocal q a Y i := fun z hz => by
      cases z with
      | inl ka =>
        simp only [setBlock, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hz
        simp [setLocal, hz]
      | inr _ => simp [setBlock] at hz
    exact extZero_supportedOn (setBlock q a Y i) _ x y
      (hxy.imp (fun hx h => hx (hsub h)) (fun hy h => hy (hsub h)))
  have hSres_psd : ∀ i, (Sres i).PosSemidef := fun i =>
    extZero_posSemidef _ (submat_posSemidef (hZ_psd i) _)
  have hSres_supp : ∀ i, SupportedOn (Sres i) (setY q a Y) := fun i =>
    extZero_supportedOn (setY q a Y) _
  have hZ_eq : ∀ i, Zsch i + Sres i = Z i := by
    intro i
    ext x y
    cases x with
    | inl p =>
      rcases p with ⟨r, α⟩
      cases y with
      | inl t =>
        rcases t with ⟨k, β⟩
        by_cases hri : r = i
        · subst hri
          by_cases hki : k = r
          · subst hki; simp [Zsch, Sres, extZero, submat, setBlock, setY]
          · simp [Zsch, Sres, extZero, setBlock, setY, hki]
            exact (hZ_supp r _ _ (Or.inr (by simp [setLocal, hki]))).symm
        · simp [Zsch, Sres, extZero, setBlock, setY, hri]
          exact (hZ_supp i _ _ (Or.inl (by simp [setLocal, hri]))).symm
      | inr y0 =>
        have h0 : (Zsch i + Sres i) (Sum.inl (r, α)) (Sum.inr y0) = 0 := by
          simp [Zsch, Sres, extZero, setBlock, setY]
        rw [h0]
        by_cases hri : r = i
        · subst hri
          exact (congr_fun (congr_fun (hB0 r) α) y0).symm
        · exact (hZ_supp i (Sum.inl (r, α)) (Sum.inr y0) (Or.inl (by simp [setLocal, hri]))).symm
    | inr y1 =>
      cases y with
      | inl t =>
        rcases t with ⟨k, β⟩
        have h0 : (Zsch i + Sres i) (Sum.inr y1) (Sum.inl (k, β)) = 0 := by
          simp [Zsch, Sres, extZero, setBlock, setY]
        rw [h0]
        by_cases hki : k = i
        · subst hki
          have hYU0 : blkYU (Z k) k = 0 := by
            rw [← blkUY_conjTranspose (hZ_psd k).isHermitian k, hB0 k, Matrix.conjTranspose_zero]
          exact (congr_fun (congr_fun hYU0 y1) β).symm
        · exact (hZ_supp i (Sum.inr y1) (Sum.inl (k, β)) (Or.inr (by simp [setLocal, hki]))).symm
      | inr y2 =>
        simp [Zsch, Sres, extZero, submat, setBlock, setY]
  have hP0 : ∀ i, blkYY (Zsch i) = 0 := fun i => by
    ext y₁ y₂; simp [Zsch, blkYY, extZero, setBlock]
  obtain ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdef⟩ :=
    fenchel_exact_schur_decoupled hq Zsch Sres ZU hZsch_psd hZsch_supp hSres_psd hSres_supp
      hZU_psd hZU_supp
  simp_rw [hZ_eq, hP0] at hlin hdef
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1_nn : 0 ≤ (((q : ℝ) ^ 3 - 1) / ((q : ℝ) ^ 2 * ((q : ℝ) + 1))) *
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
        frobSq (blkYY (Sres i) - blkYY (Sres k)) :=
    mul_nonneg (div_nonneg (by nlinarith) (by positivity))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have h2_0 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
      frobInner ((0 : Matrix Y Y ℂ) - 0) (blkYY (Sres i) - blkYY (Sres k)) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [frobInner]
  have h3_0 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
      frobInner (0 : Matrix Y Y ℂ) 0 = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [frobInner]
  rw [h2_0, h3_0, mul_zero, mul_zero, add_zero, sub_zero] at hdef
  exact ⟨fenchelSchurWj Zsch Sres, fenchelSchurW Sres ZU, hWj_psd, hW_psd, hWj_supp, hlin,
    by linarith only [hdef, h1_nn]⟩

omit [DecidableEq Y] in
/-- **Empty-Core Exact Equality Corollary (`|Y| = 0`):**
    When `IsEmpty Y`, exact block Fenchel splitting achieves exact Frobenius equality `LHS = RHS` for EVERY
    arbitrary unbounded dense complex off-diagonal `Z_U ⪰ 0`! -/
theorem fenchel_exact_empty_core {q a : ℕ} (hq : 2 ≤ q) [IsEmpty Y]
    (Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hZU_psd : ZU.PosSemidef)
    (hZU_supp : SupportedOn ZU (setU q a Y)) :
    let Sres : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun _ => 0
    (∀ j, (fenchelSchurWj Z Sres j).PosSemidef) ∧
    (fenchelSchurW Sres ZU).PosSemidef ∧
    (∀ j, SupportedOn (fenchelSchurWj Z Sres j) (setEj q a Y j)) ∧
    (∑ j : Fin (q + 1), fenchelSchurWj Z Sres j +
        ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • fenchelSchurW Sres ZU =
      ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
      ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
    (∑ j : Fin (q + 1), frobSq (fenchelSchurWj Z Sres j) +
        ((q : ℝ) ^ 2 - 1) * frobSq (fenchelSchurW Sres ZU) =
      (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) := by
  intro Sres
  obtain ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdef⟩ :=
    fenchel_exact_schur_decoupled hq Z Sres ZU hZ_psd hZ_supp
      (fun _ => Matrix.PosSemidef.zero) (fun _ _ _ _ => rfl) hZU_psd hZU_supp
  have hY0 : ∀ M : Matrix Y Y ℂ, M = 0 := fun M => by ext y; exact isEmptyElim y
  have hS0 : ∀ i, blkYY (Sres i) = 0 := fun i => hY0 _
  have hP0 : ∀ i, blkYY (Z i) = 0 := fun i => hY0 _
  have hZS : ∀ i, Z i + Sres i = Z i := fun i => add_zero (Z i)
  simp_rw [hZS] at hlin hdef
  simp_rw [hS0, hP0] at hdef
  have hz1 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
      frobSq ((0 : Matrix Y Y ℂ) - 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [frobSq_zero]
  have hz2 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
      frobInner ((0 : Matrix Y Y ℂ) - 0) ((0 : Matrix Y Y ℂ) - 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [frobInner]
  have hz3 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
      frobInner (0 : Matrix Y Y ℂ) 0 = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [frobInner]
  rw [hz1, hz2, hz3] at hdef
  exact ⟨hWj_psd, hW_psd, hWj_supp, hlin, by linarith only [hdef]⟩

omit [DecidableEq Y] in
/-- **Pairwise-`Y`-Orthogonal Schur-Decoupled Sector Corollary:**
    Whenever the Schur projections `P_i = blkYY (Zsch i)` are pairwise Frobenius-orthogonal
    (`∀ i < k, frobInner (P_i) (P_k) = 0`, in particular whenever `P_i * P_k = 0`) AND the Schur
    residuals satisfy `∀ i < k, 0 ≤ frobInner (P_i - P_k) (S_i - S_k)` (in particular whenever
    `S_i = S_k` are balanced!), exact block Fenchel splitting holds unconditionally for EVERY arbitrary
    unbounded dense complex off-diagonal `Z_U ⪰ 0`! -/
theorem fenchel_exact_schur_orthogonal_sector {q a : ℕ} (hq : 2 ≤ q)
    (Zsch Sres : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZsch_psd : ∀ i, (Zsch i).PosSemidef)
    (hZsch_supp : ∀ i, SupportedOn (Zsch i) (setLocal q a Y i))
    (hSres_psd : ∀ i, (Sres i).PosSemidef)
    (hSres_supp : ∀ i, SupportedOn (Sres i) (setY q a Y))
    (hZU_psd : ZU.PosSemidef)
    (hZU_supp : SupportedOn ZU (setU q a Y))
    (horth : ∀ i k : Fin (q + 1), i < k → frobInner (blkYY (Zsch i)) (blkYY (Zsch k)) = 0)
    (hmon : ∀ i k : Fin (q + 1), i < k →
      0 ≤ frobInner (blkYY (Zsch i) - blkYY (Zsch k)) (blkYY (Sres i) - blkYY (Sres k))) :
    let Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun i => Zsch i + Sres i
    ∃ (Wj : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
      (W : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ),
      (∀ j, (Wj j).PosSemidef) ∧
      W.PosSemidef ∧
      (∀ j, SupportedOn (Wj j) (setEj q a Y j)) ∧
      (∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
        ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
        ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
      (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W ≤
        (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) := by
  intro Z
  obtain ⟨hWj_psd, hW_psd, hWj_supp, hlin, hdef⟩ :=
    fenchel_exact_schur_decoupled hq Zsch Sres ZU hZsch_psd hZsch_supp hSres_psd hSres_supp
      hZU_psd hZU_supp
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1_nn : 0 ≤ (((q : ℝ) ^ 3 - 1) / ((q : ℝ) ^ 2 * ((q : ℝ) + 1))) *
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
        frobSq (blkYY (Sres i) - blkYY (Sres k)) :=
    mul_nonneg (div_nonneg (by nlinarith) (by positivity))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _)
  have h2_nn : 0 ≤ (2 * ((q : ℝ) - 1) / (q : ℝ)) *
      ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
        frobInner (blkYY (Zsch i) - blkYY (Zsch k)) (blkYY (Sres i) - blkYY (Sres k)) :=
    mul_nonneg (div_nonneg (by linarith) (by positivity))
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k hk =>
        hmon i k (Finset.mem_filter.mp hk).2)
  have h3_0 : ∑ i : Fin (q + 1), ∑ k ∈ Finset.univ.filter (fun m => i < m),
      frobInner (blkYY (Zsch i)) (blkYY (Zsch k)) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k hk =>
      horth i k (Finset.mem_filter.mp hk).2
  rw [h3_0, mul_zero, sub_zero] at hdef
  exact ⟨fenchelSchurWj Zsch Sres, fenchelSchurW Sres ZU, hWj_psd, hW_psd, hWj_supp, hlin,
    by linarith only [hdef, h1_nn, h2_nn]⟩

omit [DecidableEq Y] in
/-- **Explicit PSD Schur Factorization Lemma (`Z_i = Z_i^schur + (0 ⊕ S_i)`):**
    Given ANY PSD matrix `Zi ⪰ 0` supported on `{i} ∪ Y` whose `U`-block `A_i = blkUU Zi i i`
    satisfies `A_i * L = blkUY Zi i` (e.g., `L = A_i⁻¹ * B_i` whenever `A_i` is invertible /
    positive definite!), the Schur projection `P = Lᴴ A_i L` defines an exact PSD splitting
    `Zi = Zsch + Sres` with `Zsch ⪰ 0` supported on `{i} ∪ Y`, `Sres ⪰ 0` supported on `Y`,
    and `blkYY Zsch = Lᴴ A_i L`. -/
theorem schur_decomp_of_factor {q a : ℕ}
    (i : Fin (q + 1)) (Zi : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZi_psd : Zi.PosSemidef)
    (hZi_supp : SupportedOn Zi (setLocal q a Y i))
    (L : Matrix (Fin a) Y ℂ)
    (hL : blkUU Zi i i * L = blkUY Zi i) :
    ∃ (Zsch Sres : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ),
      Zsch.PosSemidef ∧
      SupportedOn Zsch (setLocal q a Y i) ∧
      Sres.PosSemidef ∧
      SupportedOn Sres (setY q a Y) ∧
      Zsch + Sres = Zi ∧
      blkYY Zsch = Lᴴ * blkUU Zi i i * L ∧
      blkYY Sres = blkYY Zi - Lᴴ * blkUU Zi i i * L := by
  let Ai : Matrix (Fin a) (Fin a) ℂ := blkUU Zi i i
  let Bi : Matrix (Fin a) Y ℂ := blkUY Zi i
  let Ci : Matrix Y Y ℂ := blkYY Zi
  let P : Matrix Y Y ℂ := Lᴴ * Ai * L
  let S : Matrix Y Y ℂ := Ci - P
  have hAi_psd : Ai.PosSemidef := by
    have hHerm : Ai.IsHermitian := by
      ext α β
      have := congr_fun (congr_fun hZi_psd.isHermitian.eq (Sum.inl (i, α))) (Sum.inl (i, β))
      simpa [Ai, blkUU, Matrix.conjTranspose_apply] using this
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
    let v : BlockIdx q a Y → ℂ := fun z =>
      match z with
      | Sum.inl (r, α) => if r = i then x α else 0
      | Sum.inr _ => 0
    have hdot : star x ⬝ᵥ (Ai *ᵥ x) = star v ⬝ᵥ (Zi *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Ai, blkUU]
      rw [Fintype.sum_sum_type]
      have hY0 : ∑ y : Y, star (0 : ℂ) * ∑ z : BlockIdx q a Y, Zi (Sum.inr y) z *
          (match z with | Sum.inl (r, α) => if r = i then x α else 0 | Sum.inr _ => 0) = 0 := by
        simp
      rw [hY0, add_zero, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun α _ => ?_
        simp only [↓reduceIte]
        congr 1
        rw [Fintype.sum_sum_type]
        have hY0' : ∑ y : Y, Zi (Sum.inl (i, α)) (Sum.inr y) * (0 : ℂ) = 0 := by simp
        rw [hY0', add_zero, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp
        · intro r _ hri; exact Finset.sum_eq_zero fun β _ => by simp [hri]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      · intro r _ hri; exact Finset.sum_eq_zero fun α _ => by simp [hri]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    rw [hdot]
    exact hZi_psd.dotProduct_mulVec_nonneg v
  -- Define `Zsch` as `[I_a; Lᴴ] * A_i * [I_a, L]` embedded on `{i} ∪ Y`, and `Sres` as `0 ⊕ S`.
  let M : Matrix (Fin a) (BlockIdx q a Y) ℂ := fun α z =>
    match z with
    | Sum.inl (r, β) => if r = i then (if α = β then 1 else 0) else 0
    | Sum.inr y => L α y
  let Zsch : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := Mᴴ * Ai * M
  let Sres : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ := fun z₁ z₂ =>
    match z₁, z₂ with
    | Sum.inr y₁, Sum.inr y₂ => S y₁ y₂
    | _, _ => 0
  have hZsch_psd : Zsch.PosSemidef := by
    simpa [Zsch, Matrix.mul_assoc] using hAi_psd.conjTranspose_mul_mul_same M
  have hZsch_apply : ∀ z₁ z₂, Zsch z₁ z₂ =
      ∑ γ : Fin a, (∑ δ : Fin a, star (M δ z₁) * Ai δ γ) * M γ z₂ := fun z₁ z₂ => by
    dsimp only [Zsch]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]
  have hZsch_entry : ∀ z₁ z₂, Zsch z₁ z₂ =
      match z₁, z₂ with
      | Sum.inl (r, α), Sum.inl (k, β) => if r = i ∧ k = i then Ai α β else 0
      | Sum.inl (r, α), Sum.inr y => if r = i then Bi α y else 0
      | Sum.inr y, Sum.inl (k, β) => if k = i then blkYU Zi i y β else 0
      | Sum.inr y₁, Sum.inr y₂ => P y₁ y₂ := by
    intro z₁ z₂
    rw [hZsch_apply]
    cases z₁ with
    | inl p1 =>
      rcases p1 with ⟨r, α⟩
      cases z₂ with
      | inl p2 =>
        rcases p2 with ⟨k, β⟩
        by_cases hr : r = i
        · subst hr
          by_cases hk : k = r
          · subst hk
            simp [M]
          · simp [M, hk]
        · simp [M, hr]
      | inr y =>
        by_cases hr : r = i
        · subst hr
          simp only [M, ↓reduceIte, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ]
          exact congr_fun (congr_fun hL α) y
        · simp [M, hr]
    | inr y₁ =>
      cases z₂ with
      | inl p2 =>
        rcases p2 with ⟨k, β⟩
        by_cases hk : k = i
        · subst hk
          simp only [M, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
          have hLstar : Lᴴ * Ai = blkYU Zi k := by
            have := congr_arg Matrix.conjTranspose hL
            rw [Matrix.conjTranspose_mul, hAi_psd.isHermitian.eq,
              blkUY_conjTranspose hZi_psd.isHermitian k] at this
            exact this
          exact congr_fun (congr_fun hLstar y₁) β
        · simp [M, hk]
      | inr y₂ =>
        dsimp only [M, P]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Matrix.mul_apply]
        simp_rw [Matrix.conjTranspose_apply]
  have hZsch_supp : SupportedOn Zsch (setLocal q a Y i) := by
    intro z₁ z₂ hz
    rw [hZsch_entry]
    cases z₁ with
    | inl p1 =>
      rcases p1 with ⟨r, α⟩
      cases z₂ with
      | inl p2 =>
        rcases p2 with ⟨k, β⟩
        rcases hz with h1 | h2
        · have hri : r ≠ i := by simpa [setLocal] using h1
          simp [hri]
        · have hki : k ≠ i := by simpa [setLocal] using h2
          simp [hki]
      | inr y =>
        rcases hz with h1 | h2
        · have hri : r ≠ i := by simpa [setLocal] using h1
          simp [hri]
        · simp [setLocal] at h2
    | inr y1 =>
      cases z₂ with
      | inl p2 =>
        rcases p2 with ⟨k, β⟩
        rcases hz with h1 | h2
        · simp [setLocal] at h1
        · have hki : k ≠ i := by simpa [setLocal] using h2
          simp [hki]
      | inr y2 =>
        rcases hz with h | h <;> simp [setLocal] at h
  -- Prove `S = C_i - Lᴴ A_i L ⪰ 0` by evaluating `Zi` on `v = (-L y, y)`!
  have hS_psd : S.PosSemidef := by
    have hHerm : S.IsHermitian := by
      have hPH : P.IsHermitian := by
        dsimp only [P]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hAi_psd.isHermitian.eq, ← Matrix.mul_assoc]
      exact (blkYY_isHermitian hZi_psd.isHermitian).sub hPH
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun y => ?_
    let u : Fin a → ℂ := -(L *ᵥ y)
    let v : BlockIdx q a Y → ℂ := fun z =>
      match z with
      | Sum.inl (r, α) => if r = i then u α else 0
      | Sum.inr y0 => y y0
    have hdot : star y ⬝ᵥ (S *ᵥ y) = star v ⬝ᵥ (Zi *ᵥ v) := by
      have hquad_v : star v ⬝ᵥ (Zi *ᵥ v) =
          star u ⬝ᵥ (Ai *ᵥ u)
          + star u ⬝ᵥ (Bi *ᵥ y)
          + star y ⬝ᵥ (blkYU Zi i *ᵥ u)
          + star y ⬝ᵥ (Ci *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Ai, Bi, Ci, blkUU, blkUY, blkYU, blkYY]
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · have hleft : ∑ α : Fin a, star (u α) *
              ∑ z : BlockIdx q a Y, Zi (Sum.inl (i, α)) z *
                (match z with | Sum.inl (r, β) => if r = i then u β else 0
                              | Sum.inr y0 => y y0) =
              (∑ α : Fin a, star (u α) * ∑ β : Fin a, Zi (Sum.inl (i, α)) (Sum.inl (i, β)) * u β) +
              (∑ α : Fin a, star (u α) * ∑ y0 : Y, Zi (Sum.inl (i, α)) (Sum.inr y0) * y y0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i]
            · simp [mul_add]
            · intro r _ hri; exact Finset.sum_eq_zero fun β _ => by simp [hri]
            · intro h; exact False.elim (h (Finset.mem_univ i))
          have hright : ∑ y1 : Y, star (y y1) *
              ∑ z : BlockIdx q a Y, Zi (Sum.inr y1) z *
                (match z with | Sum.inl (r, β) => if r = i then u β else 0
                              | Sum.inr y0 => y y0) =
              (∑ y1 : Y, star (y y1) * ∑ β : Fin a, Zi (Sum.inr y1) (Sum.inl (i, β)) * u β) +
              (∑ y1 : Y, star (y y1) * ∑ y0 : Y, Zi (Sum.inr y1) (Sum.inr y0) * y y0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun y1 _ => ?_
            rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i]
            · simp [mul_add]
            · intro r _ hri; exact Finset.sum_eq_zero fun β _ => by simp [hri]
            · intro h; exact False.elim (h (Finset.mem_univ i))
          simp only [↓reduceIte]
          rw [hleft, hright]
          ring
        · intro r _ hri; exact Finset.sum_eq_zero fun α _ => by simp [hri]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      rw [hquad_v]
      have hLstar : Lᴴ * Ai = blkYU Zi i := by
        have := congr_arg Matrix.conjTranspose hL
        rw [Matrix.conjTranspose_mul, hAi_psd.isHermitian.eq,
          blkUY_conjTranspose hZi_psd.isHermitian i] at this
        exact this
      have hst : star (L *ᵥ y) = star y ᵥ* Lᴴ := by
        ext α
        simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Matrix.conjTranspose_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun y0 _ => mul_comm _ _
      have h1 : star u ⬝ᵥ (Ai *ᵥ u) = star y ⬝ᵥ (P *ᵥ y) := by
        dsimp only [u, P]
        rw [star_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, hst,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h2 : star u ⬝ᵥ (Bi *ᵥ y) = -(star y ⬝ᵥ (P *ᵥ y)) := by
        dsimp only [u, Bi, P]
        rw [star_neg, neg_dotProduct, ← hL, ← Matrix.mulVec_mulVec, hst,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h3 : star y ⬝ᵥ (blkYU Zi i *ᵥ u) = -(star y ⬝ᵥ (P *ᵥ y)) := by
        dsimp only [u, P]
        rw [Matrix.mulVec_neg, dotProduct_neg, ← hLstar, Matrix.mulVec_mulVec]
      rw [h1, h2, h3]
      simp only [S, Matrix.sub_mulVec, dotProduct_sub]
      ring
    rw [hdot]
    exact hZi_psd.dotProduct_mulVec_nonneg v
  have hSres_psd : Sres.PosSemidef := by
    have hHerm : Sres.IsHermitian := by
      ext z₁ z₂
      rw [Matrix.conjTranspose_apply]
      cases z₁ <;> cases z₂
      · simp [Sres]
      · simp [Sres]
      · simp [Sres]
      · simpa [Sres, Matrix.conjTranspose_apply] using
          congr_fun (congr_fun hS_psd.isHermitian.eq _) _
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v => ?_
    have hdot : star v ⬝ᵥ (Sres *ᵥ v) = star (fun y => v (Sum.inr y)) ⬝ᵥ (S *ᵥ fun y => v (Sum.inr y)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Fintype.sum_sum_type]
      have hU0 : ∑ p : Fin (q + 1) × Fin a, star (v (Sum.inl p)) *
          ∑ z : BlockIdx q a Y, Sres (Sum.inl p) z * v z = 0 :=
        Finset.sum_eq_zero fun p _ => by
          have : ∑ z : BlockIdx q a Y, Sres (Sum.inl p) z * v z = 0 :=
            Finset.sum_eq_zero fun z _ => by cases z <;> simp [Sres]
          rw [this, mul_zero]
      rw [hU0, zero_add]
      refine Finset.sum_congr rfl fun y1 _ => ?_
      congr 1
      rw [Fintype.sum_sum_type]
      have hU0' : ∑ p : Fin (q + 1) × Fin a, Sres (Sum.inr y1) (Sum.inl p) * v (Sum.inl p) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [Sres]
      rw [hU0', zero_add]
    rw [hdot]
    exact hS_psd.dotProduct_mulVec_nonneg _
  have hSres_supp : SupportedOn Sres (setY q a Y) := by
    intro z₁ z₂ hz
    cases z₁ with
    | inl _ => simp [Sres]
    | inr y1 =>
      cases z₂ with
      | inl _ => simp [Sres]
      | inr y2 => rcases hz with h | h <;> simp [setY] at h
  have hsum_eq : Zsch + Sres = Zi := by
    ext z₁ z₂
    simp only [Matrix.add_apply, hZsch_entry]
    cases z₁ with
    | inl p1 =>
      rcases p1 with ⟨r, α⟩
      cases z₂ with
      | inl p2 =>
        rcases p2 with ⟨k, β⟩
        simp only [Sres, add_zero]
        by_cases h : r = i ∧ k = i
        · rcases h with ⟨rfl, rfl⟩; simp [Ai, blkUU]
        · simp only [h, ↓reduceIte]
          have hor : r ≠ i ∨ k ≠ i := by tauto
          exact (hZi_supp (Sum.inl (r, α)) (Sum.inl (k, β))
            (hor.imp (fun hr => by simp [setLocal, hr]) (fun hk => by simp [setLocal, hk]))).symm
      | inr y =>
        simp only [Sres, add_zero]
        by_cases hr : r = i
        · subst hr; simp [Bi, blkUY]
        · simp only [hr, ↓reduceIte]
          exact (hZi_supp (Sum.inl (r, α)) (Sum.inr y) (Or.inl (by simp [setLocal, hr]))).symm
    | inr y1 =>
      cases z₂ with
      | inl p2 =>
        rcases p2 with ⟨k, β⟩
        simp only [Sres, add_zero]
        by_cases hk : k = i
        · subst hk; simp [blkYU]
        · simp only [hk, ↓reduceIte]
          exact (hZi_supp (Sum.inr y1) (Sum.inl (k, β)) (Or.inr (by simp [setLocal, hk]))).symm
      | inr y2 =>
        simp [Sres, S, Ci, blkYY]
  have hblkP : blkYY Zsch = P := by
    ext y1 y2; simp [blkYY, hZsch_entry]
  have hblkS : blkYY Sres = S := rfl
  exact ⟨Zsch, Sres, hZsch_psd, hZsch_supp, hSres_psd, hSres_supp, hsum_eq, hblkP, hblkS⟩

omit [DecidableEq Y] in
/-- **Explicit Orthogonal-Coupling Schur Corollary:**
    If every `A_i = blkUU (Z i) i i` is invertible (e.g., positive definite), the couplings satisfy
    pairwise `Y`-orthogonality `B_i B_kᴴ = 0` (`∀ i ≠ k`), and the Schur residuals
    `S_i = C_i - B_iᴴ A_i⁻¹ B_i` satisfy `∀ i < k, 0 ≤ ⟨P_i - P_k, S_i - S_k⟩` (e.g. balanced
    `S_i = S_k`), then exact block Fenchel splitting holds unconditionally for EVERY arbitrary unbounded dense
    complex off-diagonal `Z_U ⪰ 0`! -/
theorem fenchel_exact_schur_isUnit_orthogonal {q a : ℕ} (hq : 2 ≤ q)
    (Z : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (ZU : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
    (hZ_psd : ∀ i, (Z i).PosSemidef)
    (hZ_supp : ∀ i, SupportedOn (Z i) (setLocal q a Y i))
    (hZU_psd : ZU.PosSemidef)
    (hZU_supp : SupportedOn ZU (setU q a Y))
    (hunit : ∀ i, IsUnit (blkUU (Z i) i i))
    (hBorth : ∀ i k : Fin (q + 1), i ≠ k → blkUY (Z i) i * (blkUY (Z k) k)ᴴ = 0)
    (hmon : ∀ i k : Fin (q + 1), i < k →
      let Pi := (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i
      let Pk := (blkUY (Z k) k)ᴴ * (blkUU (Z k) k k)⁻¹ * blkUY (Z k) k
      0 ≤ frobInner (Pi - Pk) ((blkYY (Z i) - Pi) - (blkYY (Z k) - Pk))) :
    ∃ (Wj : Fin (q + 1) → Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ)
      (W : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ),
      (∀ j, (Wj j).PosSemidef) ∧
      W.PosSemidef ∧
      (∀ j, SupportedOn (Wj j) (setEj q a Y j)) ∧
      (∑ j : Fin (q + 1), Wj j + ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • W =
        ((q : ℝ) : ℂ) • (∑ i : Fin (q + 1), Z i) +
        ((((q : ℝ) ^ 2 - 1 : ℝ)) : ℂ) • ZU) ∧
      (∑ j : Fin (q + 1), frobSq (Wj j) + ((q : ℝ) ^ 2 - 1) * frobSq W ≤
        (q : ℝ) * ∑ i : Fin (q + 1), frobSq (Z i) + ((q : ℝ) ^ 2 - 1) * frobSq ZU) := by
  have hAi_inv_mul : ∀ i, blkUU (Z i) i i * (blkUU (Z i) i i)⁻¹ = 1 := fun i =>
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (hunit i))
  have hAi_inv_H : ∀ i, ((blkUU (Z i) i i)⁻¹)ᴴ = (blkUU (Z i) i i)⁻¹ := by
    intro i
    have hAiH : (blkUU (Z i) i i)ᴴ = blkUU (Z i) i i := blkUU_conjTranspose (hZ_psd i).isHermitian i i
    rw [Matrix.conjTranspose_nonsing_inv, hAiH]
  have hdecomp : ∀ i, ∃ Zsch Sres : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ,
      Zsch.PosSemidef ∧ SupportedOn Zsch (setLocal q a Y i) ∧
      Sres.PosSemidef ∧ SupportedOn Sres (setY q a Y) ∧
      Zsch + Sres = Z i ∧
      blkYY Zsch = (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i ∧
      blkYY Sres = blkYY (Z i) - (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i := by
    intro i
    let Li : Matrix (Fin a) Y ℂ := (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i
    have hL : blkUU (Z i) i i * Li = blkUY (Z i) i := by
      dsimp only [Li]
      rw [← Matrix.mul_assoc, hAi_inv_mul i, Matrix.one_mul]
    obtain ⟨Zsch, Sres, h1, h2, h3, h4, h5, h6, h7⟩ :=
      schur_decomp_of_factor i (Z i) (hZ_psd i) (hZ_supp i) Li hL
    have hPeq : Liᴴ * blkUU (Z i) i i * Li =
        (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i := by
      dsimp only [Li]
      rw [Matrix.conjTranspose_mul, hAi_inv_H i]
      calc
        (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUU (Z i) i i *
            ((blkUU (Z i) i i)⁻¹ * blkUY (Z i) i)
            = (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ *
                (blkUU (Z i) i i * (blkUU (Z i) i i)⁻¹) * blkUY (Z i) i := by
                  simp only [Matrix.mul_assoc]
        _ = (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i := by
              rw [hAi_inv_mul i, Matrix.mul_one]
    rw [hPeq] at h6 h7
    exact ⟨Zsch, Sres, h1, h2, h3, h4, h5, h6, h7⟩
  choose Zsch Sres hZsch_psd hZsch_supp hSres_psd hSres_supp hsum hblkP hblkS using hdecomp
  have horth : ∀ i k : Fin (q + 1), i < k → frobInner (blkYY (Zsch i)) (blkYY (Zsch k)) = 0 := by
    intro i k hik
    unfold frobInner
    have hPH : (blkYY (Zsch i))ᴴ = blkYY (Zsch i) :=
      blkYY_isHermitian (hZsch_psd i).isHermitian
    rw [hPH, hblkP i, hblkP k]
    have hmul0 : ((blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i) *
        ((blkUY (Z k) k)ᴴ * (blkUU (Z k) k k)⁻¹ * blkUY (Z k) k) = 0 := by
      calc
        ((blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ * blkUY (Z i) i) *
            ((blkUY (Z k) k)ᴴ * (blkUU (Z k) k k)⁻¹ * blkUY (Z k) k)
            = (blkUY (Z i) i)ᴴ * (blkUU (Z i) i i)⁻¹ *
                (blkUY (Z i) i * (blkUY (Z k) k)ᴴ) *
                (blkUU (Z k) k k)⁻¹ * blkUY (Z k) k := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hBorth i k (ne_of_lt hik)]; simp
    rw [hmul0, Matrix.trace_zero, Complex.zero_re]
  have hmon' : ∀ i k : Fin (q + 1), i < k →
      0 ≤ frobInner (blkYY (Zsch i) - blkYY (Zsch k)) (blkYY (Sres i) - blkYY (Sres k)) := by
    intro i k hik
    rw [hblkP i, hblkP k, hblkS i, hblkS k]
    exact hmon i k hik
  have hres := fenchel_exact_schur_orthogonal_sector hq Zsch Sres ZU
    hZsch_psd hZsch_supp hSres_psd hSres_supp hZU_psd hZU_supp horth hmon'
  simp_rw [hsum] at hres
  exact hres

end OffDiagonalFenchelExact

/-! ## Section 4: Positive Cone of `x⁴ + x⁶` Zero-Block-Diagonal Trace Inequalities -/

section QuarticSexticCone

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- Spectral power-trace identification: for any Hermitian matrix `B`, any `S`, and any `k : ℕ`,
`Phi_func (fun x => x ^ k) hB S = Phi_pow_re k B S`. -/
theorem Phi_func_pow_eq_Phi_pow_re {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) {B : Matrix n n ℂ} (hB : B.IsHermitian) (S : Finset n) :
    Phi_func (fun x => x ^ k) hB S = Phi_pow_re k B S := by
  let hBS := submat_isHermitian hB S
  let U : Matrix S S ℂ := hBS.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hBS.eigenvectorUnitary
  have hspec : submat B S = U * Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues) * Uᴴ := by
    have h := hBS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    exact h
  have hpow : ∀ m : ℕ, (submat B S) ^ m =
      U * Matrix.diagonal (fun i : S => ((hBS.eigenvalues i ^ m : ℝ) : ℂ)) * Uᴴ := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      have hd1 : Matrix.diagonal (fun _ : S => (((1 : ℝ) : ℂ))) = (1 : Matrix S S ℂ) := by
        simp [Matrix.diagonal_one]
      have h1 : U * Matrix.diagonal (fun i : S => ((hBS.eigenvalues i ^ 0 : ℝ) : ℂ)) * Uᴴ =
          U * Uᴴ := by
        simp only [pow_zero, hd1, Matrix.mul_one]
      have hUUt : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hBS.eigenvectorUnitary
      rw [h1, hUUt]
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hspec]
      calc U * Matrix.diagonal (fun i : S => ((hBS.eigenvalues i ^ m : ℝ) : ℂ)) * Uᴴ *
              (U * Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues) * Uᴴ)
          = U * Matrix.diagonal (fun i : S => ((hBS.eigenvalues i ^ m : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i : S => ((hBS.eigenvalues i ^ m : ℝ) : ℂ)) *
              Matrix.diagonal (RCLike.ofReal ∘ hBS.eigenvalues)) * Uᴴ := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i : S => ((hBS.eigenvalues i ^ (m + 1) : ℝ) : ℂ)) * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext i
            simp [Function.comp_apply, pow_succ]
  unfold Phi_pow_re Phi_pow Phi_func
  rw [hpow k, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re]

omit [DecidableEq Y] in
/-- Linearity of `Esym` under nonnegative/real linear combinations of trace functionals. -/
lemma Esym_linear_comb {q a : ℕ} (α β : ℝ)
    (Φ₁ Φ₂ : Finset (BlockIdx q a Y) → ℝ) :
    Esym q a (fun S => α * Φ₁ S + β * Φ₂ S) = α * Esym q a Φ₁ + β * Esym q a Φ₂ := by
  unfold Esym
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Spectral polynomial identification: for any Hermitian `B` and `α, β : ℝ`,
`Esym_func q a (fun x => α * x ^ 4 + β * x ^ 6) hB = α * Esym_pow q a 4 B + β * Esym_pow q a 6 B`. -/
theorem Esym_func_quartic_sextic_eq {q a : ℕ} (α β : ℝ)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian) :
    Esym_func q a (fun x => α * x ^ 4 + β * x ^ 6) hB =
      α * Esym_pow q a 4 B + β * Esym_pow q a 6 B := by
  have hphi : Phi_func (fun x => α * x ^ 4 + β * x ^ 6) hB =
      fun S => α * Phi_pow_re 4 B S + β * Phi_pow_re 6 B S := by
    funext S
    unfold Phi_func
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Phi_func_pow_eq_Phi_pow_re 4 hB S, ← Phi_func_pow_eq_Phi_pow_re 6 hB S]
    rfl
  unfold Esym_func Esym_pow
  rw [hphi, Esym_linear_comb]

/-- **Positive Cone of `x⁴ + x⁶` Zero-Block-Diagonal Trace Inequalities:**
for ALL `q ≥ 2`, arbitrary block dimension `a`, finite core `Y`, EVERY zero-block-diagonal
complex Hermitian matrix `B = Bᴴ` (arbitrary indefinite signature), and ALL `α, β ≥ 0`,
`α * Esym^(x⁴)(B) + β * Esym^(x⁶)(B) ≤ 0`. -/
theorem Esym_quartic_sextic_cone_nonpos {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hZD : IsZeroBlockDiag B) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α * Esym_pow q a 4 B + β * Esym_pow q a 6 B ≤ 0 := by
  have h4 : Esym_pow q a 4 B ≤ 0 := Esym_quartic_hermitian_nonpos hq hB
  have h6 : Esym_pow q a 6 B ≤ 0 := Esym_sextic_zeroDiag_nonpos hq hB hZD
  nlinarith

/-- **Exact Rigidity of the `x⁴ + x⁶` Zero-Block-Diagonal Trace Cone:**
for ALL `q ≥ 2`, arbitrary `a`, finite `Y`, EVERY zero-block-diagonal complex Hermitian `B`,
and ALL `α, β ≥ 0` with `α + β > 0`,
`α * Esym^(x⁴)(B) + β * Esym^(x⁶)(B) = 0 ↔ B = 0`. -/
theorem Esym_quartic_sextic_cone_eq_zero_iff {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hZD : IsZeroBlockDiag B) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    α * Esym_pow q a 4 B + β * Esym_pow q a 6 B = 0 ↔ B = 0 := by
  have h4 : Esym_pow q a 4 B ≤ 0 := Esym_quartic_hermitian_nonpos hq hB
  have h6 : Esym_pow q a 6 B ≤ 0 := Esym_sextic_zeroDiag_nonpos hq hB hZD
  constructor
  · intro hzero
    have ha4 : α * Esym_pow q a 4 B = 0 := by nlinarith
    have hb6 : β * Esym_pow q a 6 B = 0 := by nlinarith
    by_cases hβpos : 0 < β
    · have h6z : Esym_pow q a 6 B = 0 := (mul_eq_zero.mp hb6).resolve_left (ne_of_gt hβpos)
      exact (Esym_sextic_zeroDiag_eq_zero_iff hq hB hZD).mp h6z
    · have hαpos : 0 < α := by linarith
      have h4z : Esym_pow q a 4 B = 0 := (mul_eq_zero.mp ha4).resolve_left (ne_of_gt hαpos)
      have hBD : IsBlockDiagonal B := (Esym_quartic_eq_zero_iff hq hB).mp h4z
      ext x y
      cases x with
      | inl p =>
        rcases p with ⟨i, r⟩
        cases y with
        | inl s =>
          rcases s with ⟨k, t⟩
          by_cases hik : i = k
          · subst hik
            exact congr_fun (congr_fun (hZD.1 i) r) t
          · exact congr_fun (congr_fun (hBD.1 i k hik) r) t
        | inr y0 =>
          exact congr_fun (congr_fun (hBD.2 i) r) y0
      | inr y1 =>
        cases y with
        | inl s =>
          rcases s with ⟨k, t⟩
          have hYU : blkYU B k = 0 := by
            rw [← blkUY_conjTranspose hB k, hBD.2 k, Matrix.conjTranspose_zero]
          exact congr_fun (congr_fun hYU y1) t
        | inr y2 =>
          exact congr_fun (congr_fun hZD.2 y1) y2
  · rintro rfl
    have h4z : Esym_pow q a 4 (0 : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) = 0 := by
      have hzeroS : ∀ S : Finset (BlockIdx q a Y), Phi_pow_re 4 (0 : Matrix _ _ ℂ) S = 0 := fun S => by
        unfold Phi_pow_re Phi_pow
        have hsub0 : submat (0 : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) S = 0 := rfl
        rw [hsub0, zero_pow (by norm_num), Matrix.trace_zero, Complex.zero_re]
      unfold Esym_pow Esym; simp [hzeroS]
    have h6z : Esym_pow q a 6 (0 : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ) = 0 :=
      (Esym_sextic_zeroDiag_eq_zero_iff hq Matrix.isHermitian_zero
        ⟨fun _ => rfl, rfl⟩).mpr rfl
    rw [h4z, h6z]; ring

/-- Spectral-functional form of the `x⁴ + x⁶` zero-block-diagonal trace cone and rigidity. -/
theorem Esym_func_quartic_sextic_cone {q a : ℕ} (hq : 2 ≤ q)
    {B : Matrix (BlockIdx q a Y) (BlockIdx q a Y) ℂ} (hB : B.IsHermitian)
    (hZD : IsZeroBlockDiag B) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    Esym_func q a (fun x => α * x ^ 4 + β * x ^ 6) hB ≤ 0 ∧
    (Esym_func q a (fun x => α * x ^ 4 + β * x ^ 6) hB = 0 ↔ B = 0) := by
  rw [Esym_func_quartic_sextic_eq α β hB]
  exact ⟨Esym_quartic_sextic_cone_nonpos hq hB hZD hα hβ,
    Esym_quartic_sextic_cone_eq_zero_iff hq hB hZD hα hβ hpos⟩

/-! ### Unequal Finite Block Sizes via Zero-Padding Compression Invariance -/

/-- General zero-padding of a complex matrix `B` along an embedding `ι : α ↪ β`. -/
noncomputable def padMatrix {α β : Type*} [Fintype α] [DecidableEq β]
    (ι : α ↪ β) (B : Matrix α α ℂ) : Matrix β β ℂ :=
  fun x y =>
    if hx : ∃ a : α, ι a = x then
      if hy : ∃ b : α, ι b = y then B hx.choose hy.choose else 0
    else 0

lemma padMatrix_apply_embed {α β : Type*} [Fintype α] [DecidableEq β]
    (ι : α ↪ β) (B : Matrix α α ℂ) (a b : α) :
    padMatrix ι B (ι a) (ι b) = B a b := by
  have hx : ∃ a' : α, ι a' = ι a := ⟨a, rfl⟩
  have hy : ∃ b' : α, ι b' = ι b := ⟨b, rfl⟩
  simp only [padMatrix, hx, hy, ↓reduceDIte]
  rw [ι.injective hx.choose_spec, ι.injective hy.choose_spec]

lemma padMatrix_apply_not_mem_range_left {α β : Type*} [Fintype α] [DecidableEq β]
    (ι : α ↪ β) (B : Matrix α α ℂ) {x : β} (hx : ¬ ∃ a : α, ι a = x) (y : β) :
    padMatrix ι B x y = 0 := by
  simp [padMatrix, hx]

lemma padMatrix_apply_not_mem_range_right {α β : Type*} [Fintype α] [DecidableEq β]
    (ι : α ↪ β) (B : Matrix α α ℂ) (x : β) {y : β} (hy : ¬ ∃ b : α, ι b = y) :
    padMatrix ι B x y = 0 := by
  simp [padMatrix, hy]

lemma padMatrix_isHermitian {α β : Type*} [Fintype α] [DecidableEq β]
    (ι : α ↪ β) {B : Matrix α α ℂ} (hB : B.IsHermitian) :
    (padMatrix ι B).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, padMatrix]
  by_cases hx : ∃ a : α, ι a = x <;> by_cases hy : ∃ b : α, ι b = y
  · simp only [hx, hy, ↓reduceDIte]
    have h := congr_fun (congr_fun hB.eq hx.choose) hy.choose
    simpa [Matrix.conjTranspose_apply] using h
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

lemma padMatrix_eq_zero_iff {α β : Type*} [Fintype α] [DecidableEq β]
    (ι : α ↪ β) (B : Matrix α α ℂ) :
    padMatrix ι B = 0 ↔ B = 0 := by
  constructor
  · intro h
    ext a b
    have h1 := congr_fun (congr_fun h (ι a)) (ι b)
    simpa [padMatrix_apply_embed] using h1
  · rintro rfl
    ext x y
    simp only [padMatrix, Matrix.zero_apply]
    split_ifs <;> rfl

/-- **Zero-Padding Compression Trace Invariance:**
if `T ⊆ β` contains `S.map ι` and contains no other points of `range ι`, then for EVERY `k ≥ 1`,
`Phi_pow k (padMatrix ι B) T = Phi_pow k B S`. -/
theorem Phi_pow_padMatrix_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (B : Matrix α α ℂ) {S : Finset α} {T : Finset β}
    (hsub : S.map ι ⊆ T)
    (honly : ∀ a : α, ι a ∈ T → a ∈ S) {k : ℕ} (hk : 1 ≤ k) :
    Phi_pow k (padMatrix ι B) T = Phi_pow k B S := by
  have hpow : ∀ m : ℕ, 1 ≤ m → ∀ x y : T,
      ((submat (padMatrix ι B) T) ^ m) x y =
        if hx : ∃ a : S, ι a.1 = x.1 then
          if hy : ∃ b : S, ι b.1 = y.1 then ((submat B S) ^ m) hx.choose hy.choose else 0
        else 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro x y
      cases m with
      | zero =>
        rw [pow_one, pow_one]
        by_cases hx : ∃ a : S, ι a.1 = x.1
        · by_cases hy : ∃ b : S, ι b.1 = y.1
          · simp only [hx, hy, ↓reduceDIte, submat, Matrix.submatrix_apply]
            let a := hx.choose
            let b := hy.choose
            have ha : x.1 = ι a.1 := hx.choose_spec.symm
            have hb : y.1 = ι b.1 := hy.choose_spec.symm
            change padMatrix ι B x.1 y.1 = B a.1 b.1
            rw [ha, hb, padMatrix_apply_embed]
          · simp only [hx, hy, ↓reduceDIte, submat, Matrix.submatrix_apply]
            have hny : ¬ ∃ b : α, ι b = y.1 := fun ⟨b, hb⟩ => hy ⟨⟨b, honly b (hb ▸ y.2)⟩, hb⟩
            exact padMatrix_apply_not_mem_range_right ι B x.1 hny
        · simp only [hx, ↓reduceDIte, submat, Matrix.submatrix_apply]
          have hnx : ¬ ∃ a : α, ι a = x.1 := fun ⟨a, ha⟩ => hx ⟨⟨a, honly a (ha ▸ x.2)⟩, ha⟩
          exact padMatrix_apply_not_mem_range_left ι B hnx y.1
      | succ m' =>
        rw [pow_succ (submat (padMatrix ι B) T) (m' + 1), Matrix.mul_apply]
        by_cases hx : ∃ a : S, ι a.1 = x.1
        · by_cases hy : ∃ b : S, ι b.1 = y.1
          · simp only [hx, hy, ↓reduceDIte]
            rw [pow_succ (submat B S) (m' + 1), Matrix.mul_apply]
            have hterm : ∀ z : T,
                ((submat (padMatrix ι B) T) ^ (m' + 1)) x z * submat (padMatrix ι B) T z y =
                  if hz : ∃ c : S, ι c.1 = z.1 then
                    ((submat B S) ^ (m' + 1)) hx.choose hz.choose * submat B S hz.choose hy.choose
                  else 0 := by
              intro z
              rw [ih (Nat.succ_pos _) x z]
              simp only [hx, ↓reduceDIte]
              by_cases hz : ∃ c : S, ι c.1 = z.1
              · simp only [hz, ↓reduceDIte, submat, Matrix.submatrix_apply]
                let c := hz.choose
                let b := hy.choose
                have hc : z.1 = ι c.1 := hz.choose_spec.symm
                have hb : y.1 = ι b.1 := hy.choose_spec.symm
                change ((submat B S) ^ (m' + 1)) hx.choose c * padMatrix ι B z.1 y.1 =
                  ((submat B S) ^ (m' + 1)) hx.choose c * B c.1 b.1
                rw [hc, hb, padMatrix_apply_embed]
              · simp only [hz, ↓reduceDIte, zero_mul]
            simp_rw [hterm]
            let embS : S ↪ T := ⟨fun c => ⟨ι c.1, hsub (Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩)⟩,
              fun c₁ c₂ h => Subtype.ext (ι.injective (congrArg Subtype.val h))⟩
            have hsum : ∑ z : T,
                (if hz : ∃ c : S, ι c.1 = z.1 then
                  ((submat B S) ^ (m' + 1)) hx.choose hz.choose * submat B S hz.choose hy.choose
                else 0) =
                ∑ z ∈ Finset.univ.map embS,
                  (if hz : ∃ c : S, ι c.1 = z.1 then
                    ((submat B S) ^ (m' + 1)) hx.choose hz.choose * submat B S hz.choose hy.choose
                  else 0) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun z _ hnot => ?_
              split_ifs with hz
              · exfalso
                obtain ⟨c, hc⟩ := hz
                exact hnot (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, Subtype.ext hc⟩)
              · rfl
            rw [hsum, Finset.sum_map]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hzc : ∃ c' : S, ι c'.1 = (embS c).1 := ⟨c, rfl⟩
            simp only [hzc, ↓reduceDIte]
            have hceq : hzc.choose = c := Subtype.ext (ι.injective hzc.choose_spec)
            rw [hceq]
          · simp only [hx, hy, ↓reduceDIte]
            refine Finset.sum_eq_zero fun z _ => ?_
            have hny : ¬ ∃ b : α, ι b = y.1 := fun ⟨b, hb⟩ => hy ⟨⟨b, honly b (hb ▸ y.2)⟩, hb⟩
            have h0 : submat (padMatrix ι B) T z y = 0 :=
              padMatrix_apply_not_mem_range_right ι B z.1 hny
            rw [h0, mul_zero]
        · simp only [hx, ↓reduceDIte]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [ih (Nat.succ_pos _) x z]
          simp [hx]
  unfold Phi_pow
  simp only [Matrix.trace, Matrix.diag_apply]
  have hdiag : ∀ x : T, ((submat (padMatrix ι B) T) ^ k) x x =
      if hx : ∃ a : S, ι a.1 = x.1 then ((submat B S) ^ k) hx.choose hx.choose else 0 := by
    intro x
    rw [hpow k hk x x]
    split_ifs <;> rfl
  simp_rw [hdiag]
  let embS : S ↪ T := ⟨fun c => ⟨ι c.1, hsub (Finset.mem_map.mpr ⟨c.1, c.2, rfl⟩)⟩,
    fun c₁ c₂ h => Subtype.ext (ι.injective (congrArg Subtype.val h))⟩
  have hsum : ∑ x : T,
      (if hx : ∃ a : S, ι a.1 = x.1 then ((submat B S) ^ k) hx.choose hx.choose else 0) =
      ∑ x ∈ Finset.univ.map embS,
        (if hx : ∃ a : S, ι a.1 = x.1 then ((submat B S) ^ k) hx.choose hx.choose else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
    split_ifs with hx
    · exfalso
      obtain ⟨c, hc⟩ := hx
      exact hnot (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, Subtype.ext hc⟩)
    · rfl
  rw [hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hxc : ∃ a : S, ι a.1 = (embS c).1 := ⟨c, rfl⟩
  simp only [hxc, ↓reduceDIte]
  have hceq : hxc.choose = c := Subtype.ext (ι.injective hxc.choose_spec)
  rw [hceq]

/-- Coordinate index for unequal finite distinguished block sizes `dims : Fin (q + 1) → ℕ` plus core `Y`. -/
abbrev VarBlockIdx (q : ℕ) (dims : Fin (q + 1) → ℕ) (Y : Type*) :=
  (Σ i : Fin (q + 1), Fin (dims i)) ⊕ Y

/-- Coordinate subsets for `VarBlockIdx q dims Y`. -/
def varSetU (q : ℕ) (dims : Fin (q + 1) → ℕ) (Y : Type*) [Fintype Y] :
    Finset (VarBlockIdx q dims Y) :=
  Finset.univ.filter fun x => x.isLeft = true

def varSetUY (q : ℕ) (dims : Fin (q + 1) → ℕ) (Y : Type*) [Fintype Y] :
    Finset (VarBlockIdx q dims Y) :=
  Finset.univ

def varSetLocal (q : ℕ) (dims : Fin (q + 1) → ℕ) (Y : Type*) [Fintype Y] (i : Fin (q + 1)) :
    Finset (VarBlockIdx q dims Y) :=
  Finset.univ.filter fun x => (match x with | Sum.inl ⟨k, _⟩ => decide (k = i) | Sum.inr _ => true) = true

def varSetEj (q : ℕ) (dims : Fin (q + 1) → ℕ) (Y : Type*) [Fintype Y] (j : Fin (q + 1)) :
    Finset (VarBlockIdx q dims Y) :=
  Finset.univ.filter fun x => (match x with | Sum.inl ⟨k, _⟩ => decide (k ≠ j) | Sum.inr _ => true) = true

/-- Symmetric compression power-trace functional for unequal block dimensions `dims : Fin (q + 1) → ℕ`. -/
noncomputable def Esym_varBlock_pow (q : ℕ) (dims : Fin (q + 1) → ℕ) (k : ℕ)
    (B : Matrix (VarBlockIdx q dims Y) (VarBlockIdx q dims Y) ℂ) : ℝ :=
  ((q : ℝ) / ((q : ℝ) + 1)) * ∑ i : Fin (q + 1), Phi_pow_re k B (varSetLocal q dims Y i)
  - (1 / ((q : ℝ) + 1)) * ∑ j : Fin (q + 1), Phi_pow_re k B (varSetEj q dims Y j)
  - ((q : ℝ) - 1) * (Phi_pow_re k B (varSetUY q dims Y) - Phi_pow_re k B (varSetU q dims Y))

/-- Zero-block-diagonal condition for unequal block dimensions `dims : Fin (q + 1) → ℕ`. -/
def IsZeroVarBlockDiag {q : ℕ} {dims : Fin (q + 1) → ℕ}
    (B : Matrix (VarBlockIdx q dims Y) (VarBlockIdx q dims Y) ℂ) : Prop :=
  (∀ (i : Fin (q + 1)) (α β : Fin (dims i)), B (Sum.inl ⟨i, α⟩) (Sum.inl ⟨i, β⟩) = 0) ∧
  (∀ y₁ y₂ : Y, B (Sum.inr y₁) (Sum.inr y₂) = 0)

/-- Canonical embedding of unequal-dimension blocks `VarBlockIdx q dims Y` into uniform blocks
`BlockIdx q (Finset.univ.sup dims) Y`. -/
def varBlockEmbed (q : ℕ) (dims : Fin (q + 1) → ℕ) (Y : Type*) :
    VarBlockIdx q dims Y ↪ BlockIdx q (Finset.univ.sup dims) Y where
  toFun
    | Sum.inl ⟨i, α⟩ =>
        Sum.inl (i, ⟨α.val, lt_of_lt_of_le α.isLt (Finset.le_sup (f := dims) (Finset.mem_univ i))⟩)
    | Sum.inr y => Sum.inr y
  inj' := by
    intro x₁ x₂ h
    cases x₁ with
    | inl p₁ =>
      rcases p₁ with ⟨i₁, α₁⟩
      cases x₂ with
      | inl p₂ =>
        rcases p₂ with ⟨i₂, α₂⟩
        have hpair := Sum.inl.inj h
        have hi : i₁ = i₂ := congrArg Prod.fst hpair
        subst hi
        have hα : α₁.val = α₂.val := congrArg (fun p => p.2.val) hpair
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hα)))
      | inr _ => cases h
    | inr y₁ =>
      cases x₂ with
      | inl _ => cases h
      | inr y₂ => exact congrArg Sum.inr (Sum.inr.inj h)

/-- Exact zero-padding invariance of `Esym_varBlock_pow` for every exponent `k ≥ 1`. -/
theorem Esym_varBlock_pow_eq_pad {q : ℕ} {dims : Fin (q + 1) → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (B : Matrix (VarBlockIdx q dims Y) (VarBlockIdx q dims Y) ℂ) :
    Esym_varBlock_pow q dims k B =
      Esym_pow q (Finset.univ.sup dims) k (padMatrix (varBlockEmbed q dims Y) B) := by
  let a := Finset.univ.sup dims
  let ι := varBlockEmbed q dims Y
  have hι_inl : ∀ (r : Fin (q + 1)) (α : Fin (dims r)),
      ι (Sum.inl ⟨r, α⟩) =
        Sum.inl (r, ⟨α.val, lt_of_lt_of_le α.isLt (Finset.le_sup (f := dims) (Finset.mem_univ r))⟩) :=
    fun _ _ => rfl
  have hι_inr : ∀ y : Y, ι (Sum.inr y) = Sum.inr y := fun _ => rfl
  have hloc : ∀ i : Fin (q + 1),
      Phi_pow_re k (padMatrix ι B) (setLocal q a Y i) = Phi_pow_re k B (varSetLocal q dims Y i) := by
    intro i
    unfold Phi_pow_re
    congr 1
    refine Phi_pow_padMatrix_eq ι B ?_ ?_ hk
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      cases z with
      | inl p => rcases p with ⟨r, α⟩; rw [hι_inl]; simpa [varSetLocal, setLocal] using hz
      | inr y => rw [hι_inr]; simp [setLocal]
    · intro z hz
      cases z with
      | inl p => rcases p with ⟨r, α⟩; rw [hι_inl] at hz; simpa [varSetLocal, setLocal] using hz
      | inr y => simp [varSetLocal]
  have hEj : ∀ j : Fin (q + 1),
      Phi_pow_re k (padMatrix ι B) (setEj q a Y j) = Phi_pow_re k B (varSetEj q dims Y j) := by
    intro j
    unfold Phi_pow_re
    congr 1
    refine Phi_pow_padMatrix_eq ι B ?_ ?_ hk
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      cases z with
      | inl p => rcases p with ⟨r, α⟩; rw [hι_inl]; simpa [varSetEj, setEj] using hz
      | inr y => rw [hι_inr]; simp [setEj]
    · intro z hz
      cases z with
      | inl p => rcases p with ⟨r, α⟩; rw [hι_inl] at hz; simpa [varSetEj, setEj] using hz
      | inr y => simp [varSetEj]
  have hUY : Phi_pow_re k (padMatrix ι B) (setUY q a Y) = Phi_pow_re k B (varSetUY q dims Y) := by
    unfold Phi_pow_re
    congr 1
    refine Phi_pow_padMatrix_eq ι B (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) hk
  have hU : Phi_pow_re k (padMatrix ι B) (setU q a Y) = Phi_pow_re k B (varSetU q dims Y) := by
    unfold Phi_pow_re
    congr 1
    refine Phi_pow_padMatrix_eq ι B ?_ ?_ hk
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      cases z with
      | inl p => rcases p with ⟨r, α⟩; rw [hι_inl]; simp [setU]
      | inr y => simp [varSetU] at hz
    · intro z hz
      cases z with
      | inl p => simp [varSetU]
      | inr y => rw [hι_inr] at hz; simp [setU] at hz
  change Esym_varBlock_pow q dims k B = Esym_pow q a k (padMatrix ι B)
  unfold Esym_varBlock_pow Esym_pow Esym
  simp_rw [hloc, hEj, hUY, hU]

lemma padMatrix_varBlock_isZeroBlockDiag {q : ℕ} {dims : Fin (q + 1) → ℕ}
    {B : Matrix (VarBlockIdx q dims Y) (VarBlockIdx q dims Y) ℂ}
    (hZD : IsZeroVarBlockDiag B) :
    IsZeroBlockDiag (padMatrix (varBlockEmbed q dims Y) B) := by
  constructor
  · intro i
    ext α β
    simp only [blkUU, Matrix.zero_apply]
    by_cases hα : α.val < dims i
    · by_cases hβ : β.val < dims i
      · have he1 : varBlockEmbed q dims Y (Sum.inl ⟨i, ⟨α.val, hα⟩⟩) = Sum.inl (i, α) := rfl
        have he2 : varBlockEmbed q dims Y (Sum.inl ⟨i, ⟨β.val, hβ⟩⟩) = Sum.inl (i, β) := rfl
        rw [← he1, ← he2, padMatrix_apply_embed]
        exact hZD.1 i ⟨α.val, hα⟩ ⟨β.val, hβ⟩
      · refine padMatrix_apply_not_mem_range_right _ B _ ?_
        rintro ⟨z, hz⟩
        cases z with
        | inl p =>
          rcases p with ⟨k, γ⟩
          have hpair := Sum.inl.inj hz
          have hi : k = i := congrArg Prod.fst hpair
          subst hi
          have hv : γ.val = β.val := congrArg (fun q => q.2.val) hpair
          exact hβ (hv ▸ γ.isLt)
        | inr _ => cases hz
    · refine padMatrix_apply_not_mem_range_left _ B ?_ _
      rintro ⟨z, hz⟩
      cases z with
      | inl p =>
        rcases p with ⟨k, γ⟩
        have hpair := Sum.inl.inj hz
        have hi : k = i := congrArg Prod.fst hpair
        subst hi
        have hv : γ.val = α.val := congrArg (fun q => q.2.val) hpair
        exact hα (hv ▸ γ.isLt)
      | inr _ => cases hz
  · ext y₁ y₂
    have he1 : varBlockEmbed q dims Y (Sum.inr y₁) = Sum.inr y₁ := rfl
    have he2 : varBlockEmbed q dims Y (Sum.inr y₂) = Sum.inr y₂ := rfl
    simp only [blkYY, Matrix.zero_apply]
    rw [← he1, ← he2, padMatrix_apply_embed]
    exact hZD.2 y₁ y₂

/-- **Unequal-Block-Size Cone of `x⁴ + x⁶` Zero-Block-Diagonal Trace Inequalities:**
for ALL `q ≥ 2`, arbitrary finite block dimensions `dims : Fin (q + 1) → ℕ`, finite core `Y`,
EVERY zero-block-diagonal complex Hermitian matrix `B = Bᴴ`, and ALL `α, β ≥ 0`,
`α * Esym_varBlock^(x⁴)(B) + β * Esym_varBlock^(x⁶)(B) ≤ 0`. -/
theorem Esym_varBlock_quartic_sextic_cone_nonpos {q : ℕ} (hq : 2 ≤ q)
    {dims : Fin (q + 1) → ℕ}
    {B : Matrix (VarBlockIdx q dims Y) (VarBlockIdx q dims Y) ℂ}
    (hB : B.IsHermitian) (hZD : IsZeroVarBlockDiag B)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    α * Esym_varBlock_pow q dims 4 B + β * Esym_varBlock_pow q dims 6 B ≤ 0 := by
  rw [Esym_varBlock_pow_eq_pad (by norm_num : 1 ≤ 4) B,
    Esym_varBlock_pow_eq_pad (by norm_num : 1 ≤ 6) B]
  exact Esym_quartic_sextic_cone_nonpos hq (padMatrix_isHermitian _ hB)
    (padMatrix_varBlock_isZeroBlockDiag hZD) hα hβ

/-- **Unequal-Block-Size Exact Rigidity of the `x⁴ + x⁶` Zero-Block-Diagonal Trace Cone:**
for ALL `q ≥ 2`, arbitrary `dims : Fin (q + 1) → ℕ`, finite `Y`, zero-block-diagonal Hermitian `B`,
and ALL `α, β ≥ 0` with `α + β > 0`,
`α * Esym_varBlock^(x⁴)(B) + β * Esym_varBlock^(x⁶)(B) = 0 ↔ B = 0`. -/
theorem Esym_varBlock_quartic_sextic_cone_eq_zero_iff {q : ℕ} (hq : 2 ≤ q)
    {dims : Fin (q + 1) → ℕ}
    {B : Matrix (VarBlockIdx q dims Y) (VarBlockIdx q dims Y) ℂ}
    (hB : B.IsHermitian) (hZD : IsZeroVarBlockDiag B)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    α * Esym_varBlock_pow q dims 4 B + β * Esym_varBlock_pow q dims 6 B = 0 ↔ B = 0 := by
  rw [Esym_varBlock_pow_eq_pad (by norm_num : 1 ≤ 4) B,
    Esym_varBlock_pow_eq_pad (by norm_num : 1 ≤ 6) B,
    Esym_quartic_sextic_cone_eq_zero_iff hq (padMatrix_isHermitian _ hB)
      (padMatrix_varBlock_isZeroBlockDiag hZD) hα hβ hpos,
    padMatrix_eq_zero_iff]

end QuarticSexticCone

end DATG.Core.TracialSOSSextic
