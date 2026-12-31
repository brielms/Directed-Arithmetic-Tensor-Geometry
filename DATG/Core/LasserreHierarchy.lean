/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.LovaszTheta
import DATG.Core.FlagSOS
import Mathlib.Tactic

/-!
# DATG.Core.LasserreHierarchy — Boolean-Hypercube Lasserre/SOS Hierarchy & Symmetry-Reduced Flag-SOS

Sovereign, maximum-generality higher-order moment-SDP, sum-of-squares (SOS), and finite-group
invariant PSD engine built over `DATG.Core.LovaszTheta` and `DATG.Core.FlagSOS`:

## Scholarly Attribution
- **Jean B. Lasserre (2001)**, *Global optimization with polynomials and the problem of moments*,
  SIAM J. Optim. 11(3):796–817 — moment and localizing PSD hierarchy and SOS duality.
- **Monique Laurent (2003)**, *A comparison of the Sherali–Adams, Lovász–Schrijver, and Lasserre
  relaxations for 0–1 programming*, Math. Oper. Res. 28(3):470–496 — Boolean-hypercube moment
  matrices, exact convergence at level `α(G)` for stable-set relaxations, and level-1 connection
  to Lovász's `ϑ` and Schrijver's `ϑ'`.
- **Karin Gatermann & Pablo A. Parrilo (2004)**, *Symmetry groups, semidefinite programs, and sums
  of squares*, J. Pure Appl. Algebra 192(1–3):95–128 — Reynolds averaging and block-diagonalization
  of invariant SOS Gram matrices.
- **Christine Bachoc, Dion Gijswijt, Alexander Schrijver & Frank Vallentin (2012)**, *Invariant
  semidefinite programs*, Handbook on Semidefinite, Conic and Polynomial Optimization — finite-group
  invariant PSD reduction and centralizer block structure.
- **Alexander A. Razborov (2007)**, *Flag algebras*, J. Symbolic Logic 72(4):1239–1282 — finite
  flag-algebra density inequalities and PSD quadratic forms.
- **László Lovász (1979)** and **Alexander Schrijver (1979)** — level-1 graph theta functions.

## Architecture
1. **Multilinear Boolean Algebra & Discrete Positivstellensatz (Section 1):**
   - Multilinear polynomials `BoolPoly V := Finset V → ℝ` with idempotent multiplication
     `x^S * x^T = x^(S ∪ T)`, degree predicate `HasDegLE`, exact Boolean evaluation `boolEval`,
     and Möbius inversion uniqueness `boolEval_eq_zero_iff`.
   - Exact Lagrange indicator basis `lagrangeInd A` (`∏_{v ∈ A} x_v * ∏_{v ∉ A} (1 - x_v)`),
     orthogonality, idempotence, partition of unity, exact interpolation
     `boolean_lagrange_interpolant`, and exact level-`|V|` **Discrete Positivstellensatz**
     `discrete_positivstellensatz_exact` (zero compactness or Archimedean hypotheses required).
2. **Lasserre Level-`t` Moment & Localizing Matrices, Duality & Hierarchy (Section 2):**
   - Moment matrix `momentMatrix t y` and localizing matrix `localizingMatrix t d g y`,
     moment–polynomial pairing `momentEval`, and exact quadratic-form identities.
   - Soundness for true probability distributions (`true_dist_momentMatrix_posSemidef`,
     `true_dist_localizingMatrix_posSemidef`, `true_dist_lasserre_feasible`).
   - Weak SOS–moment duality (`lasserre_weak_sos_duality`, `lasserre_localizing_weak_duality`)
     and unconditional **Strong SOS–Moment Duality** at every level `t ≥ 1`
     (`lasserre_strong_sos_duality`) via geometric Hahn–Banach separation on a compact trace-1
     PSD spectrahedron.
   - Independent-set Lasserre hierarchy `lasserreIndepOpt G t` and nonnegative refinement
     `lasserreNNIndepOpt G t`: monotonicity (`lasserreIndepOpt_antitone`,
     `lasserreNNIndepOpt_antitone`), exact convergence at `α(G)` and `|V|`
     (`lasserreIndepOpt_exact_at_alpha`, `lasserreIndepOpt_exact_at_card`,
     `is_distMoments_of_lasserre_at_alpha` — Laurent 2003), exact level-1 bridges to
     `DATG.Core.LovaszTheta` (`lasserreIndepOpt_one_eq_lovaszTheta`,
     `lasserreNNIndepOpt_one_eq_schrijverTheta`), and strict level-2 separation on `C₅`
     (`lasserre_C5_strict_level2_separation`: `2 = α(C₅) = las(C₅, 2) < √5 = ϑ(C₅) = las(C₅, 1)`).
3. **Finite-Group Reynolds PSD Averaging, Block-Diagonalization & `FlagSOS` Bridge (Section 3):**
   - Orthogonal-representation Reynolds averaging `reynoldsAvgRep` (and exact-field variant
     `reynoldsAvgRepK` over any ordered field `K`, plus permutation-action specialization
     `reynoldsAvg`): PSD preservation, trace preservation, group invariance, commutation,
     idempotence, and invariant Frobenius/trace inner-product preservation.
   - Weighted orthogonal block-diagonalization (`posSemidef_of_orthogonal_blocks`,
     `isPSDMatrix_of_orthogonal_blocks`) and spectral centralizer vanishing
     (`block_zero_of_distinct_eigenvalues`).
   - Direct bridges to `DATG.Core.FlagSOS`: `invariant_sos_reduction` (symmetrizing invariant
     `FlagBlock` Gram matrices), `BlockDecompBlock`, and `flagSOS_of_invariant_block_psd`
     (zero-square-root exact-rational block-LDLᵀ certificate assembly into `FlagSOSCert K M`),
     demonstrated concretely on a `ℤ/2ℤ`-invariant `Goodman`-type 1-type block.
-/

namespace DATG.Core.LasserreHierarchy

open Matrix Finset
open scoped BigOperators Classical

/-! ## Section 0: Auxiliary Matrix PSD & Compact Spectrahedron Helpers -/

section AuxPSD

variable {ι : Type*} [Fintype ι]

/-- Bridge between Mathlib's `Matrix.PosSemidef` over `ℝ` and `FlagSOS.IsPSDMatrix`. -/
lemma posSemidef_iff_isHermitian_and_isPSDMatrix (M : Matrix ι ι ℝ) :
    M.PosSemidef ↔ M.IsHermitian ∧ FlagSOS.IsPSDMatrix M := by
  rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
  constructor
  · rintro ⟨hH, hq⟩
    exact ⟨hH, fun x => by simpa [FlagSOS.quadForm_eq_dotProduct] using hq x⟩
  · rintro ⟨hH, hq⟩
    exact ⟨hH, fun x => by simpa [FlagSOS.quadForm_eq_dotProduct] using hq x⟩

/-- Off-diagonal Cauchy–Schwarz bound `(M i j)^2 ≤ M i i * M j j` for every real PSD matrix `M`. -/
lemma entry_sq_le_diag_mul [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (i j : ι) :
    (M i j) ^ 2 ≤ M i i * M j j := by
  have hq := (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg M).mp hM |>.2
  have hsym : M j i = M i j := LovaszTheta.isHermitian_symm hM.isHermitian i j
  have heval : ∀ a b : ℝ,
      0 ≤ a ^ 2 * M i i + 2 * a * b * M i j + b ^ 2 * M j j := by
    intro a b
    have h := hq (a • Pi.single i (1 : ℝ) + b • Pi.single j 1)
    have hcalc : (a • Pi.single i (1 : ℝ) + b • Pi.single j 1) ⬝ᵥ
        (M *ᵥ (a • Pi.single i 1 + b • Pi.single j 1)) =
        a ^ 2 * M i i + 2 * a * b * M i j + b ^ 2 * M j j := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have h11 : Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h22 : Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h12 : Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have h21 : Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i 1) = M j i := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [h11, h22, h12, h21, hsym]; ring
    linarith
  have hii : 0 ≤ M i i := LovaszTheta.posSemidef_diag_nonneg hM i
  have hjj : 0 ≤ M j j := LovaszTheta.posSemidef_diag_nonneg hM j
  by_cases hjj0 : M j j = 0
  · have hzero : M i j = 0 := by
      by_contra hne
      have hpos : 0 < (M i j) ^ 2 := sq_pos_of_ne_zero hne
      have h := heval 1 (-(M i i + 1) / (2 * M i j))
      rw [hjj0] at h
      have hsimp : (1 : ℝ) ^ 2 * M i i + 2 * 1 * (-(M i i + 1) / (2 * M i j)) * M i j +
          (-(M i i + 1) / (2 * M i j)) ^ 2 * 0 = -1 := by
        field_simp [hne]; ring
      linarith
    rw [hzero, hjj0]; norm_num
  · have hjj_pos : 0 < M j j := lt_of_le_of_ne hjj (Ne.symm hjj0)
    have h := heval (M j j) (-M i j)
    have hfac : (M j j) ^ 2 * M i i + 2 * M j j * (-M i j) * M i j + (-M i j) ^ 2 * M j j =
        M j j * (M i i * M j j - (M i j) ^ 2) := by ring
    nlinarith

/-- If a diagonal entry `M i i` of a real PSD matrix is `0`, its entire row vanishes. -/
lemma entry_eq_zero_of_diag_eq_zero [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {i : ι} (hi : M i i = 0) (j : ι) : M i j = 0 := by
  have h := entry_sq_le_diag_mul hM i j
  rw [hi, zero_mul] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

/-- Sum of a finite family of real PSD matrices is PSD. -/
lemma posSemidef_sum {α : Type*} (s : Finset α) {M : α → Matrix ι ι ℝ}
    (hM : ∀ a ∈ s, (M a).PosSemidef) : (∑ a ∈ s, M a).PosSemidef := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
    exact ⟨Matrix.isHermitian_zero, fun _ => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact LovaszTheta.posSemidef_add (hM a (Finset.mem_insert_self a s))
      (ih fun b hb => hM b (Finset.mem_insert_of_mem hb))

/-- Congruence `Lᵀ * M * L` preserves `Matrix.PosSemidef` over `ℝ`. -/
lemma posSemidef_conj {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ} (hM : M.PosSemidef)
    (L : Matrix κ ι ℝ) : (Lᵀ * M * L).PosSemidef := by
  rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg] at hM ⊢
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ a : κ, (∑ b : κ, L b j * M b a) * L a i
        = ∑ a : κ, ∑ b : κ, L b j * M b a * L a i :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ = ∑ b : κ, ∑ a : κ, L b j * M b a * L a i := Finset.sum_comm
      _ = ∑ b : κ, (∑ a : κ, L a i * M a b) * L b j := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [LovaszTheta.isHermitian_symm hM.1 a b]; ring
  · have hq := FlagSOS.quadForm_congruence L M x
    rw [FlagSOS.quadForm_eq_dotProduct, FlagSOS.quadForm_eq_dotProduct] at hq
    rw [hq]; exact hM.2 (L *ᵥ x)

/-- Congruence `L * M * Lᵀ` preserves `Matrix.PosSemidef` over `ℝ`. -/
lemma posSemidef_conj_right {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ} (hM : M.PosSemidef)
    (L : Matrix ι κ ℝ) : (L * M * Lᵀ).PosSemidef := by
  simpa [Matrix.transpose_transpose] using posSemidef_conj hM Lᵀ

/-- Principal submatrix of a real PSD matrix is PSD. -/
lemma posSemidef_submatrix {κ : Type*} [Fintype κ] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (f : κ → ι) : (M.submatrix f f).PosSemidef := by
  rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨?_, fun x => ?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, star_trivial, Matrix.submatrix_apply,
      LovaszTheta.isHermitian_symm hM.isHermitian (f a) (f b)]
  · let y : ι → ℝ := fun i => ∑ a : κ, if f a = i then x a else 0
    have hrew : x ⬝ᵥ (M.submatrix f f *ᵥ x) = y ⬝ᵥ (M *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, y]
      have hlhs : ∑ a : κ, x a * ∑ b : κ, M (f a) (f b) * x b =
          ∑ a : κ, ∑ b : κ, x a * M (f a) (f b) * x b :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      have hrhs : ∑ i : ι, (∑ a : κ, if f a = i then x a else 0) *
            ∑ j : ι, M i j * (∑ b : κ, if f b = j then x b else 0) =
          ∑ a : κ, ∑ b : κ, x a * M (f a) (f b) * x b := by
        calc ∑ i : ι, (∑ a : κ, if f a = i then x a else 0) *
                ∑ j : ι, M i j * (∑ b : κ, if f b = j then x b else 0)
            = ∑ i : ι, ∑ a : κ, ∑ j : ι, ∑ b : κ,
                (if f a = i then x a else 0) * (M i j * (if f b = j then x b else 0)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
          _ = ∑ a : κ, ∑ i : ι, ∑ b : κ, ∑ j : ι,
                (if f a = i then x a else 0) * (M i j * (if f b = j then x b else 0)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_comm
          _ = ∑ a : κ, ∑ b : κ, ∑ i : ι, ∑ j : ι,
                (if f a = i then x a else 0) * (M i j * (if f b = j then x b else 0)) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ a : κ, ∑ b : κ, x a * M (f a) (f b) * x b := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_eq_single (f a)]
                · rw [Finset.sum_eq_single (f b)]
                  · simp; ring
                  · intro j _ hj; simp [Ne.symm hj]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · intro i _ hi; simp [Ne.symm hi]
                · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hlhs, hrhs]
    rw [hrew]
    exact (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg M).mp hM |>.2 y

/-- Convert a flattened entry function `ι × ι → ℝ` to a square matrix `Matrix ι ι ℝ`. -/
private def flatToMat (b : ι × ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => b (i, j)

/-- Compact convex spectrahedron of real trace-1 PSD matrices in `ι × ι → ℝ`. -/
private def psdTraceOneSet (ι : Type*) [Fintype ι] : Set (ι × ι → ℝ) :=
  {b | (flatToMat b).PosSemidef ∧ (flatToMat b).trace = 1}

private lemma convex_psdTraceOneSet (ι : Type*) [Fintype ι] : Convex ℝ (psdTraceOneSet ι) := by
  intro b₁ hb₁ b₂ hb₂ α β hα hβ hαβ
  have hmat : flatToMat (α • b₁ + β • b₂) = α • flatToMat b₁ + β • flatToMat b₂ := by
    ext i j; simp [flatToMat]
  refine ⟨?_, ?_⟩
  · rw [hmat]
    exact LovaszTheta.posSemidef_add (LovaszTheta.posSemidef_smul hα hb₁.1)
      (LovaszTheta.posSemidef_smul hβ hb₂.1)
  · rw [hmat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hb₁.2, hb₂.2,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, hαβ]

private lemma isClosed_psdTraceOneSet (ι : Type*) [Fintype ι] : IsClosed (psdTraceOneSet ι) := by
  have hsym : IsClosed {b : ι × ι → ℝ | (flatToMat b).IsHermitian} := by
    have heq : {b : ι × ι → ℝ | (flatToMat b).IsHermitian} =
        ⋂ p : ι × ι, {b : ι × ι → ℝ | b (p.2, p.1) = b (p.1, p.2)} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h p => LovaszTheta.isHermitian_symm h p.1 p.2,
        fun h => by ext i j; simpa [flatToMat, Matrix.conjTranspose_apply, star_trivial] using h (i, j)⟩
    rw [heq]
    exact isClosed_iInter fun p => isClosed_eq (continuous_apply (p.2, p.1)) (continuous_apply (p.1, p.2))
  have hquad : IsClosed {b : ι × ι → ℝ | ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (flatToMat b *ᵥ x)} := by
    have heq : {b : ι × ι → ℝ | ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (flatToMat b *ᵥ x)} =
        ⋂ x : ι → ℝ, {b : ι × ι → ℝ | 0 ≤ ∑ i : ι, ∑ j : ι, x i * (b (i, j) * x j)} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, dotProduct, Matrix.mulVec, flatToMat,
        Matrix.of_apply, Finset.mul_sum]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply (i, j)).mul continuous_const))
  have htr : IsClosed {b : ι × ι → ℝ | (flatToMat b).trace = 1} := by
    have heq : {b : ι × ι → ℝ | (flatToMat b).trace = 1} =
        {b : ι × ι → ℝ | ∑ i : ι, b (i, i) = 1} := by
      ext b; simp [Matrix.trace, Matrix.diag, flatToMat]
    rw [heq]
    exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply (i, i)) continuous_const
  have hset : psdTraceOneSet ι =
      ({b : ι × ι → ℝ | (flatToMat b).IsHermitian} ∩
       {b : ι × ι → ℝ | ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (flatToMat b *ᵥ x)}) ∩
      {b : ι × ι → ℝ | (flatToMat b).trace = 1} := by
    ext b
    simp only [psdTraceOneSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
      LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
  rw [hset]
  exact (hsym.inter hquad).inter htr

private lemma isCompact_psdTraceOneSet (ι : Type*) [Fintype ι] :
    IsCompact (psdTraceOneSet ι) := by
  have hsub : psdTraceOneSet ι ⊆ Metric.closedBall (0 : ι × ι → ℝ) 1 := by
    intro b hb
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro ⟨i, j⟩
    have hdiag_le : ∀ k : ι, (flatToMat b) k k ≤ 1 := fun k => by
      have hle : (flatToMat b) k k ≤ ∑ m : ι, (flatToMat b) m m :=
        Finset.single_le_sum (fun m _ => LovaszTheta.posSemidef_diag_nonneg hb.1 m)
          (Finset.mem_univ k)
      have htr : ∑ m : ι, (flatToMat b) m m = 1 := hb.2
      linarith
    have h1 := LovaszTheta.two_mul_abs_entry_le_diag_add hb.1 i j
    have h2 : |b (i, j)| ≤ 1 := by
      dsimp only [flatToMat, Matrix.of_apply] at h1 hdiag_le
      linarith [hdiag_le i, hdiag_le j]
    simpa [Real.norm_eq_abs] using h2
  exact (isCompact_closedBall (0 : ι × ι → ℝ) 1).of_isClosed_subset
    (isClosed_psdTraceOneSet ι) hsub

end AuxPSD

/-! ## Section 1: Multilinear Boolean Algebra & Discrete Positivstellensatz

Attributed to **Jean B. Lasserre (2001)** and **Monique Laurent (2003)**. On the finite Boolean
hypercube `{0, 1}^V`, idempotence `x_v^2 = x_v` reduces every polynomial uniquely to a multilinear
combination `BoolPoly V := Finset V → ℝ` of squarefree monomials `x^S = ∏_{v ∈ S} x_v`, with
idempotent multiplication `x^S * x^T = x^(S ∪ T)`. The Lagrange indicator basis gives a short,
self-contained exact discrete Positivstellensatz requiring zero compactness machinery. -/

section MultilinearBooleanAlgebra

/-- Multilinear polynomial over `ℝ` on `{0, 1}^V`, mapping each subset `S : Finset V` to the
coefficient of the squarefree monomial `x^S = ∏_{v ∈ S} x_v`. -/
abbrev BoolPoly (V : Type*) := Finset V → ℝ

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The squarefree monomial `x^S = ∏_{v ∈ S} x_v`. -/
def monomial (S : Finset V) : BoolPoly V :=
  fun T => if T = S then 1 else 0

/-- Degree bound predicate: `p` has no nonzero coefficient on monomials of size `> d`. -/
def HasDegLE (d : ℕ) (p : BoolPoly V) : Prop :=
  ∀ S : Finset V, d < S.card → p S = 0

/-- Exact degree of a multilinear polynomial `p : BoolPoly V`. -/
noncomputable def boolPolyDeg (p : BoolPoly V) : ℕ :=
  (Finset.univ.filter fun S : Finset V => p S ≠ 0).sup Finset.card

omit [DecidableEq V] in
lemma boolPolyDeg_le_iff (d : ℕ) (p : BoolPoly V) :
    boolPolyDeg p ≤ d ↔ HasDegLE d p := by
  unfold boolPolyDeg HasDegLE
  rw [Finset.sup_le_iff]
  constructor
  · intro h S hS
    by_contra hne
    have := h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)
    omega
  · intro h S hS
    have hne := (Finset.mem_filter.mp hS).2
    by_contra hgt
    exact hne (h S (by omega))

/-- Evaluation of a multilinear polynomial `p` at the Boolean indicator `1_A ∈ {0, 1}^V`. -/
def boolEval (p : BoolPoly V) (A : Finset V) : ℝ :=
  ∑ S : Finset V, if S ⊆ A then p S else 0

/-- Equivalence between subset-containment evaluation and product evaluation `∏_{v ∈ S} 1_A(v)`. -/
lemma boolEval_eq_prod_eval (p : BoolPoly V) (A : Finset V) :
    boolEval p A = ∑ S : Finset V, p S * ∏ v ∈ S, (if v ∈ A then (1 : ℝ) else 0) := by
  unfold boolEval
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hSA : S ⊆ A
  · simp only [hSA, ↓reduceIte]
    have hprod : ∏ v ∈ S, (if v ∈ A then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun v hv => by simp [hSA hv]
    rw [hprod, mul_one]
  · simp only [hSA, ↓reduceIte]
    obtain ⟨v, hvS, hvA⟩ := Finset.not_subset.mp hSA
    have hprod : ∏ w ∈ S, (if w ∈ A then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hvS (by simp [hvA])
    rw [hprod, mul_zero]

lemma boolEval_zero (A : Finset V) : boolEval (0 : BoolPoly V) A = 0 := by
  simp [boolEval]

lemma boolEval_add (p q : BoolPoly V) (A : Finset V) :
    boolEval (p + q) A = boolEval p A + boolEval q A := by
  simp only [boolEval, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

lemma boolEval_sub (p q : BoolPoly V) (A : Finset V) :
    boolEval (p - q) A = boolEval p A - boolEval q A := by
  simp only [boolEval, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

lemma boolEval_smul (c : ℝ) (p : BoolPoly V) (A : Finset V) :
    boolEval (c • p) A = c * boolEval p A := by
  simp only [boolEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

lemma boolEval_sum {α : Type*} (s : Finset α) (f : α → BoolPoly V) (A : Finset V) :
    boolEval (∑ a ∈ s, f a) A = ∑ a ∈ s, boolEval (f a) A := by
  induction s using Finset.induction_on with
  | empty => simp [boolEval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, boolEval_add, ih]

lemma boolEval_monomial (S A : Finset V) :
    boolEval (monomial S) A = if S ⊆ A then 1 else 0 := by
  unfold boolEval monomial
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT; split_ifs <;> simp
  · intro h; exact (h (Finset.mem_univ S)).elim

lemma boolEval_one (A : Finset V) : boolEval (monomial (∅ : Finset V)) A = 1 := by
  simp [boolEval_monomial]

/-- Idempotent multiplication in `ℝ[x_v : v ∈ V] / ⟨x_v^2 - x_v⟩`, where `x^S * x^T = x^(S ∪ T)`. -/
def boolMul (p q : BoolPoly V) : BoolPoly V :=
  fun U => ∑ S : Finset V, ∑ T : Finset V, if S ∪ T = U then p S * q T else 0

/-- Evaluation is a ring homomorphism for `boolMul`. -/
theorem boolEval_boolMul (p q : BoolPoly V) (A : Finset V) :
    boolEval (boolMul p q) A = boolEval p A * boolEval q A := by
  unfold boolEval boolMul
  calc ∑ U : Finset V,
          (if U ⊆ A then ∑ S : Finset V, ∑ T : Finset V, if S ∪ T = U then p S * q T else 0 else 0)
      = ∑ U : Finset V, ∑ S : Finset V, ∑ T : Finset V,
          if U ⊆ A ∧ S ∪ T = U then p S * q T else 0 := by
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases hUA : U ⊆ A
          · simp [hUA]
          · simp [hUA]
    _ = ∑ S : Finset V, ∑ T : Finset V, ∑ U : Finset V,
          if U ⊆ A ∧ S ∪ T = U then p S * q T else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ = ∑ S : Finset V, ∑ T : Finset V,
          (if S ⊆ A then p S else 0) * (if T ⊆ A then q T else 0) := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.sum_eq_single (S ∪ T)]
          · by_cases hS : S ⊆ A <;> by_cases hT : T ⊆ A <;>
              simp [Finset.union_subset_iff, hS, hT]
          · intro U _ hU; simp [Ne.symm hU]
          · intro h; exact (h (Finset.mem_univ _)).elim
    _ = (∑ S : Finset V, if S ⊆ A then p S else 0) *
          (∑ T : Finset V, if T ⊆ A then q T else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm

lemma boolEval_boolMul_self (p : BoolPoly V) (A : Finset V) :
    boolEval (boolMul p p) A = (boolEval p A) ^ 2 := by
  rw [boolEval_boolMul, sq]

lemma hasDegLE_boolMul {d₁ d₂ : ℕ} {p q : BoolPoly V} (hp : HasDegLE d₁ p) (hq : HasDegLE d₂ q) :
    HasDegLE (d₁ + d₂) (boolMul p q) := by
  intro U hU
  unfold boolMul
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
  by_cases hST : S ∪ T = U
  · simp only [hST, ↓reduceIte]
    have hcard : U.card ≤ S.card + T.card := by
      rw [← hST]; exact Finset.card_union_le S T
    by_cases h1 : d₁ < S.card
    · simp [hp S h1]
    · simp [hq T (by omega)]
  · simp [hST]

omit [Fintype V] [DecidableEq V] in
lemma hasDegLE_add {d : ℕ} {p q : BoolPoly V} (hp : HasDegLE d p) (hq : HasDegLE d q) :
    HasDegLE d (p + q) := fun S hS => by simp [hp S hS, hq S hS]

omit [Fintype V] [DecidableEq V] in
lemma hasDegLE_smul {d : ℕ} (c : ℝ) {p : BoolPoly V} (hp : HasDegLE d p) :
    HasDegLE d (c • p) := fun S hS => by simp [hp S hS]

omit [DecidableEq V] in
lemma hasDegLE_card (p : BoolPoly V) : HasDegLE (Fintype.card V) p := fun S hS =>
  absurd (Finset.card_le_univ S) (not_le_of_gt hS)

omit [Fintype V] in
/-- Alternating binomial sum over the powerset of `S`: `∑_{T ⊆ S} (-1)^|T| = δ_{S, ∅}`. -/
lemma sum_powerset_neg_one_pow (S : Finset V) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))
    rw [Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
        have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congr_arg (fun s => s.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
    have hneg : ∑ T ∈ S.powerset, (-1 : ℝ) ^ (insert a T).card =
        -∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hna : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem hna, pow_succ]; ring
    rw [hneg, add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a S)]

/-- Boolean-lattice Möbius orthogonality:
`∑_{A ⊆ S ⊆ B} (-1)^{|S| - |A|} = δ_{A, B}`. -/
lemma sum_interval_neg_one_pow (A B : Finset V) :
    ∑ S : Finset V, (if A ⊆ S ∧ S ⊆ B then (-1 : ℝ) ^ (S.card - A.card) else 0) =
      if A = B then 1 else 0 := by
  by_cases hAB : A ⊆ B
  · have hbij : ∑ S : Finset V, (if A ⊆ S ∧ S ⊆ B then (-1 : ℝ) ^ (S.card - A.card) else 0) =
        ∑ T ∈ (B \ A).powerset, (-1 : ℝ) ^ T.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => S \ A) ?_ ?_ ?_ ?_
      · intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨_, hSB⟩
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSB (Finset.Subset.refl A))
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : A ⊆ S₁ := (Finset.mem_filter.mp hS₁).2.1
        have h2 : A ⊆ S₂ := (Finset.mem_filter.mp hS₂).2.1
        have := congr_arg (fun T => T ∪ A) heq
        simpa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using this
      · intro T hT
        have hTBA : T ⊆ B \ A := Finset.mem_powerset.mp hT
        have hdisj : Disjoint T A :=
          Disjoint.mono_left hTBA Finset.sdiff_disjoint
        refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.subset_union_right,
          Finset.union_subset (hTBA.trans Finset.sdiff_subset) hAB⟩,
          Finset.union_sdiff_cancel_right hdisj⟩
      · intro S hS
        have h1 : A ⊆ S := (Finset.mem_filter.mp hS).2.1
        rw [Finset.card_sdiff_of_subset h1]
    rw [hbij, sum_powerset_neg_one_pow]
    have heq_iff : B \ A = ∅ ↔ A = B := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hBA => Finset.Subset.antisymm hAB hBA, fun h => h ▸ Finset.Subset.refl A⟩
    simp [heq_iff]
  · have hne : A ≠ B := fun h => hAB (h ▸ Finset.Subset.refl A)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun S _ => ?_
    split_ifs with h
    · exact absurd (h.1.trans h.2) hAB
    · rfl

omit [Fintype V] in
/-- Exact alternating-sum union identity:
`∑_{J₁, J₂ ⊆ U, J₁ ∪ J₂ = U} (-1)^{|J₁| + |J₂|} = (-1)^|U|`. -/
lemma sum_union_neg_one_pow (U : Finset V) :
    ∑ J₁ ∈ U.powerset, ∑ J₂ ∈ U.powerset,
      (if J₁ ∪ J₂ = U then (-1 : ℝ) ^ (J₁.card + J₂.card) else 0) = (-1 : ℝ) ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    have hdisj : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))
    have hinj : Set.InjOn (insert a) (U.powerset : Set (Finset V)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
      have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
      have := congr_arg (fun s => s.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hterm_00 : ∑ J₁ ∈ U.powerset, ∑ J₂ ∈ (insert a U).powerset,
        (if J₁ ∪ J₂ = insert a U then (-1 : ℝ) ^ (J₁.card + J₂.card) else 0) =
        -∑ J₁ ∈ U.powerset, ∑ J₂ ∈ U.powerset,
          (if J₁ ∪ J₂ = U then (-1 : ℝ) ^ (J₁.card + J₂.card) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J₁ hJ₁ => ?_
      have h1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hleft : ∑ J₂ ∈ U.powerset,
          (if J₁ ∪ J₂ = insert a U then (-1 : ℝ) ^ (J₁.card + J₂.card) else 0) = 0 :=
        Finset.sum_eq_zero fun J₂ hJ₂ => by
          have h2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
          have hne : J₁ ∪ J₂ ≠ insert a U := fun heq => by
            have := heq ▸ Finset.mem_insert_self a U
            simp [h1, h2] at this
          simp [hne]
      rw [hleft, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J₂ hJ₂ => ?_
      have h2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
      have heq_iff : J₁ ∪ insert a J₂ = insert a U ↔ J₁ ∪ J₂ = U := by
        constructor
        · intro heq
          have := congr_arg (fun s => s.erase a) heq
          simpa [Finset.union_insert, Finset.erase_insert (by simp [h1, h2] : a ∉ J₁ ∪ J₂),
            Finset.erase_insert ha] using this
        · intro heq
          rw [Finset.union_insert, heq]
      simp only [heq_iff, Finset.card_insert_of_notMem h2]
      split_ifs
      · rw [← Nat.add_assoc, pow_succ]; ring
      · ring
    have hterm_10 : ∑ J₁ ∈ U.powerset, ∑ J₂ ∈ (insert a U).powerset,
        (if insert a J₁ ∪ J₂ = insert a U then (-1 : ℝ) ^ ((insert a J₁).card + J₂.card) else 0) = 0 := by
      refine Finset.sum_eq_zero fun J₁ hJ₁ => ?_
      have h1 : a ∉ J₁ := fun h => ha (Finset.mem_powerset.mp hJ₁ h)
      rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hsum_pair : ∑ J₂ ∈ U.powerset,
          (if insert a J₁ ∪ J₂ = insert a U then (-1 : ℝ) ^ ((insert a J₁).card + J₂.card) else 0) +
          ∑ J₂ ∈ U.powerset,
          (if insert a J₁ ∪ insert a J₂ = insert a U then
            (-1 : ℝ) ^ ((insert a J₁).card + (insert a J₂).card) else 0) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun J₂ hJ₂ => ?_
        have h2 : a ∉ J₂ := fun h => ha (Finset.mem_powerset.mp hJ₂ h)
        have hiff1 : insert a J₁ ∪ J₂ = insert a U ↔ J₁ ∪ J₂ = U := by
          constructor
          · intro heq
            have := congr_arg (fun s => s.erase a) heq
            simpa [Finset.insert_union, Finset.erase_insert (by simp [h1, h2] : a ∉ J₁ ∪ J₂),
              Finset.erase_insert ha] using this
          · intro heq; rw [Finset.insert_union, heq]
        have hiff2 : insert a J₁ ∪ insert a J₂ = insert a U ↔ J₁ ∪ J₂ = U := by
          have : insert a J₁ ∪ insert a J₂ = insert a (J₁ ∪ J₂) := by ext x; simp
          rw [this]
          constructor
          · intro heq
            have := congr_arg (fun s => s.erase a) heq
            simpa [Finset.erase_insert (by simp [h1, h2] : a ∉ J₁ ∪ J₂),
              Finset.erase_insert ha] using this
          · intro heq; rw [heq]
        simp only [hiff1, hiff2, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
        split_ifs
        · rw [show J₁.card + 1 + (J₂.card + 1) = (J₁.card + 1 + J₂.card) + 1 by omega, pow_succ]
          ring
        · ring
      exact hsum_pair
    have hgoal : (∑ J₁ ∈ U.powerset, ∑ J₂ ∈ (insert a U).powerset,
          if J₁ ∪ J₂ = insert a U then (-1 : ℝ) ^ (J₁.card + J₂.card) else 0) +
        (∑ J₁ ∈ U.powerset, ∑ J₂ ∈ (insert a U).powerset,
          if insert a J₁ ∪ J₂ = insert a U then (-1 : ℝ) ^ ((insert a J₁).card + J₂.card) else 0) =
        (-1 : ℝ) ^ (insert a U).card := by
      rw [hterm_00, hterm_10, add_zero, ih, Finset.card_insert_of_notMem ha, pow_succ]
      ring
    simpa [Finset.powerset_insert] using hgoal

/-- Alternating cardinality sum over subsets:
`∑_{I ⊆ J} (-1)^{|J| - |I|} * |I| = δ_{|J|, 1}`. -/
lemma sum_powerset_neg_one_pow_mul_card (J : Finset V) :
    ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card - I.card) * (I.card : ℝ) =
      if J.card = 1 then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    have hdisj : Disjoint J.powerset (J.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))
    have hinj : Set.InjOn (insert a) (J.powerset : Set (Finset V)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
      have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
      have := congr_arg (fun s => s.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha]
    have h1 : ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card + 1 - I.card) * (I.card : ℝ) =
        -∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card - I.card) * (I.card : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hle : I.card ≤ J.card := Finset.card_le_card (Finset.mem_powerset.mp hI)
      rw [show J.card + 1 - I.card = (J.card - I.card) + 1 by omega, pow_succ]; ring
    have h2 : ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card + 1 - (insert a I).card) * ((insert a I).card : ℝ) =
        (∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card - I.card) * (I.card : ℝ)) +
          ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card - I.card) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hna : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
      rw [Finset.card_insert_of_notMem hna, Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]; ring
    have hpow : ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card - I.card) = if J = ∅ then 1 else 0 := by
      have h := sum_interval_neg_one_pow (∅ : Finset V) J
      have heq : ∑ S : Finset V, (if (∅ : Finset V) ⊆ S ∧ S ⊆ J then (-1 : ℝ) ^ (S.card - 0) else 0) =
          ∑ I ∈ J.powerset, (-1 : ℝ) ^ I.card := by
        rw [← Finset.sum_filter]
        congr 1; ext S; simp
      simp only [Finset.card_empty] at h
      rw [heq] at h
      have hrev : ∑ I ∈ J.powerset, (-1 : ℝ) ^ (J.card - I.card) =
          (-1 : ℝ) ^ J.card * ∑ I ∈ J.powerset, (-1 : ℝ) ^ I.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI => ?_
        have hle : I.card ≤ J.card := Finset.card_le_card (Finset.mem_powerset.mp hI)
        have heq_p : (-1 : ℝ) ^ J.card * (-1 : ℝ) ^ I.card = (-1 : ℝ) ^ (J.card - I.card) := by
          rw [← pow_add]
          have : J.card + I.card = (J.card - I.card) + 2 * I.card := by omega
          rw [this, pow_add, pow_mul]; norm_num
        exact heq_p.symm
      rw [hrev, sum_powerset_neg_one_pow]
      by_cases hJ : J = ∅
      · simp [hJ]
      · simp [hJ]
    rw [h1, h2, hpow]
    have hcard_eq : J.card + 1 = 1 ↔ J = ∅ := by
      constructor
      · intro hc; exact Finset.card_eq_zero.mp (by omega)
      · rintro rfl; simp
    simp

/-- **Boolean-Lattice Möbius Inversion:** every multilinear polynomial is uniquely recovered from
its values on `{0, 1}^V`. -/
theorem mobius_boolPoly (p : BoolPoly V) (S : Finset V) :
    p S = ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * boolEval p A := by
  unfold boolEval
  symm
  calc ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) * ∑ T : Finset V, (if T ⊆ A then p T else 0)
      = ∑ A : Finset V, ∑ T : Finset V,
          (if T ⊆ A ∧ A ⊆ S then (-1 : ℝ) ^ (A.card - T.card) else 0) *
            ((-1 : ℝ) ^ (S.card - T.card) * p T) := by
          rw [show ∑ A ∈ S.powerset, (-1 : ℝ) ^ (S.card - A.card) *
                ∑ T : Finset V, (if T ⊆ A then p T else 0) =
              ∑ A : Finset V, if A ∈ S.powerset then (-1 : ℝ) ^ (S.card - A.card) *
                ∑ T : Finset V, (if T ⊆ A then p T else 0) else 0 from by
            rw [← Finset.sum_filter]
            congr 1; ext A; simp,
            show ∑ A : Finset V,
              (if A ∈ S.powerset then (-1 : ℝ) ^ (S.card - A.card) *
                ∑ T : Finset V, (if T ⊆ A then p T else 0) else 0) =
              ∑ A : Finset V, ∑ T : Finset V,
                if T ⊆ A ∧ A ⊆ S then (-1 : ℝ) ^ (S.card - A.card) * p T else 0 from
            Finset.sum_congr rfl fun A _ => by
              by_cases hAS : A ⊆ S
              · simp only [Finset.mem_powerset, hAS, ↓reduceIte, Finset.mul_sum, and_true]
                refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
              · simp [Finset.mem_powerset, hAS]]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun T _ => ?_
          by_cases h : T ⊆ A ∧ A ⊆ S
          · rw [ite_eq_left h, ite_eq_left h]
            have h1 : T.card ≤ A.card := Finset.card_le_card h.1
            have h2 : A.card ≤ S.card := Finset.card_le_card h.2
            have hpow : (-1 : ℝ) ^ (A.card - T.card) * (-1 : ℝ) ^ (S.card - T.card) =
                (-1 : ℝ) ^ (S.card - A.card) := by
              rw [← pow_add]
              have : A.card - T.card + (S.card - T.card) = (S.card - A.card) + 2 * (A.card - T.card) := by
                omega
              rw [this, pow_add, pow_mul]; norm_num
            calc (-1 : ℝ) ^ (S.card - A.card) * p T
                = ((-1 : ℝ) ^ (A.card - T.card) * (-1 : ℝ) ^ (S.card - T.card)) * p T := by rw [hpow]
              _ = (-1 : ℝ) ^ (A.card - T.card) * ((-1 : ℝ) ^ (S.card - T.card) * p T) := by ring
          · simp [h]
    _ = ∑ T : Finset V, (∑ A : Finset V, if T ⊆ A ∧ A ⊆ S then (-1 : ℝ) ^ (A.card - T.card) else 0) *
          ((-1 : ℝ) ^ (S.card - T.card) * p T) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => (Finset.sum_mul _ _ _).symm
    _ = p S := by
          simp_rw [sum_interval_neg_one_pow]
          rw [Finset.sum_eq_single S]
          · simp
          · intro T _ hT; simp [hT]
          · intro h; exact (h (Finset.mem_univ S)).elim

/-- Exact uniqueness of multilinear polynomials from their evaluations on `{0, 1}^V`. -/
theorem boolEval_eq_zero_iff (p : BoolPoly V) :
    (∀ A : Finset V, boolEval p A = 0) ↔ p = 0 := by
  constructor
  · intro h
    funext S
    rw [mobius_boolPoly p S]
    exact Finset.sum_eq_zero fun A _ => by simp [h A]
  · rintro rfl A; exact boolEval_zero A

/-- Two multilinear polynomials are equal iff they agree on all `A : Finset V`. -/
theorem boolPoly_ext_eval {p q : BoolPoly V} (h : ∀ A : Finset V, boolEval p A = boolEval q A) :
    p = q := by
  have hz : p - q = 0 := (boolEval_eq_zero_iff (p - q)).mp fun A => by
    rw [boolEval_sub, h A, sub_self]
  exact sub_eq_zero.mp hz

lemma boolMul_comm (p q : BoolPoly V) : boolMul p q = boolMul q p :=
  boolPoly_ext_eval fun A => by rw [boolEval_boolMul, boolEval_boolMul, mul_comm]

lemma boolMul_assoc (p q r : BoolPoly V) :
    boolMul (boolMul p q) r = boolMul p (boolMul q r) :=
  boolPoly_ext_eval fun A => by simp only [boolEval_boolMul, mul_assoc]

lemma boolMul_one (p : BoolPoly V) : boolMul p (monomial ∅) = p :=
  boolPoly_ext_eval fun A => by rw [boolEval_boolMul, boolEval_one, mul_one]

lemma one_boolMul (p : BoolPoly V) : boolMul (monomial ∅) p = p := by
  rw [boolMul_comm, boolMul_one]

lemma boolMul_smul_left (c : ℝ) (p q : BoolPoly V) :
    boolMul (c • p) q = c • boolMul p q :=
  boolPoly_ext_eval fun A => by simp only [boolEval_boolMul, boolEval_smul, mul_assoc]

lemma boolMul_smul_right (c : ℝ) (p q : BoolPoly V) :
    boolMul p (c • q) = c • boolMul p q := by
  rw [boolMul_comm, boolMul_smul_left, boolMul_comm]

/-- The **Lagrange indicator basis polynomial**
`L_A(x) = ∏_{v ∈ A} x_v * ∏_{v ∉ A} (1 - x_v)` in the multilinear basis. -/
def lagrangeInd (A : Finset V) : BoolPoly V :=
  fun S => if A ⊆ S then (-1 : ℝ) ^ (S.card - A.card) else 0

/-- Exact evaluation of `lagrangeInd A`: `1` at `B = A` and `0` everywhere else. -/
theorem boolEval_lagrangeInd (A B : Finset V) :
    boolEval (lagrangeInd A) B = if A = B then 1 else 0 := by
  unfold boolEval lagrangeInd
  calc ∑ S : Finset V, (if S ⊆ B then if A ⊆ S then (-1 : ℝ) ^ (S.card - A.card) else 0 else 0)
      = ∑ S : Finset V, (if A ⊆ S ∧ S ⊆ B then (-1 : ℝ) ^ (S.card - A.card) else 0) :=
          Finset.sum_congr rfl fun S _ => by
            by_cases h1 : S ⊆ B <;> by_cases h2 : A ⊆ S <;> simp [h1, h2]
    _ = if A = B then 1 else 0 := sum_interval_neg_one_pow A B

/-- Explicit product form: `L_A(1_B) = (∏_{v ∈ A} 1_B(v)) * (∏_{v ∈ Aᶜ} (1 - 1_B(v)))`. -/
theorem boolEval_lagrangeInd_eq_prod (A B : Finset V) :
    boolEval (lagrangeInd A) B =
      (∏ v ∈ A, if v ∈ B then (1 : ℝ) else 0) * (∏ v ∈ Aᶜ, (1 - if v ∈ B then (1 : ℝ) else 0)) := by
  rw [boolEval_lagrangeInd]
  by_cases hAB : A = B
  · subst hAB
    rw [ite_eq_left rfl]
    have h1 : ∏ v ∈ A, (if v ∈ A then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun v hv => by simp [hv]
    have h2 : ∏ v ∈ Aᶜ, (1 - if v ∈ A then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun v hv => by simp [Finset.mem_compl.mp hv]
    rw [h1, h2, mul_one]
  · rw [ite_eq_right hAB]
    by_cases hsub : A ⊆ B
    · have hnot : ¬ B ⊆ A := fun hBA => hAB (Finset.Subset.antisymm hsub hBA)
      obtain ⟨v, hvB, hvA⟩ := Finset.not_subset.mp hnot
      have h2 : ∏ w ∈ Aᶜ, (1 - if w ∈ B then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hvA) (by simp [hvB])
      rw [h2, mul_zero]
    · obtain ⟨v, hvA, hvB⟩ := Finset.not_subset.mp hsub
      have h1 : ∏ w ∈ A, (if w ∈ B then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hvA (by simp [hvB])
      rw [h1, zero_mul]

/-- Orthogonality of the Lagrange indicator basis: `L_A * L_B = δ_{AB} L_A`. -/
theorem lagrangeInd_boolMul (A B : Finset V) :
    boolMul (lagrangeInd A) (lagrangeInd B) = if A = B then lagrangeInd A else 0 :=
  boolPoly_ext_eval fun C => by
    rw [boolEval_boolMul, boolEval_lagrangeInd, boolEval_lagrangeInd]
    by_cases hAB : A = B
    · subst hAB; simp [boolEval_lagrangeInd]
    · simp only [hAB, ↓reduceIte, boolEval_zero]
      by_cases hAC : A = C
      · subst hAC; simp [Ne.symm hAB]
      · simp [hAC]

/-- Idempotence of Lagrange indicators: `L_A^2 = L_A`. -/
theorem lagrangeInd_sq (A : Finset V) :
    boolMul (lagrangeInd A) (lagrangeInd A) = lagrangeInd A := by
  simp [lagrangeInd_boolMul]

/-- Partition of unity: `∑_{A ⊆ V} L_A = 1`. -/
theorem sum_lagrangeInd_eq_one :
    ∑ A : Finset V, lagrangeInd A = monomial ∅ :=
  boolPoly_ext_eval fun B => by
    rw [boolEval_sum, boolEval_one]
    simp_rw [boolEval_lagrangeInd]
    rw [Finset.sum_eq_single B]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact (h (Finset.mem_univ B)).elim

/-- Exact **Boolean Lagrange Interpolant** for any function `f : Finset V → ℝ`. -/
def lagrangeInterpolant (f : Finset V → ℝ) : BoolPoly V :=
  ∑ A : Finset V, f A • lagrangeInd A

/-- **Boolean Lagrange Interpolation Theorem:** `lagrangeInterpolant f` is the unique
multilinear polynomial agreeing with `f` on `{0, 1}^V`. -/
theorem boolean_lagrange_interpolant (f : Finset V → ℝ) :
    (∀ B : Finset V, boolEval (lagrangeInterpolant f) B = f B) ∧
    (∀ q : BoolPoly V, (∀ B : Finset V, boolEval q B = f B) → q = lagrangeInterpolant f) := by
  have heval : ∀ B : Finset V, boolEval (lagrangeInterpolant f) B = f B := fun B => by
    unfold lagrangeInterpolant
    rw [boolEval_sum]
    simp_rw [boolEval_smul, boolEval_lagrangeInd]
    rw [Finset.sum_eq_single B]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact (h (Finset.mem_univ B)).elim
  exact ⟨heval, fun q hq => boolPoly_ext_eval fun B => (hq B).trans (heval B).symm⟩

/-- A multilinear polynomial is a degree-`2t` **Boolean sum of squares (SOS)** if it equals
`∑_{i < r} q_i^2` with each `q_i` of degree `≤ t`. -/
def IsBoolSOS (t : ℕ) (p : BoolPoly V) : Prop :=
  ∃ (r : ℕ) (q : Fin r → BoolPoly V),
    (∀ i : Fin r, HasDegLE t (q i)) ∧ p = ∑ i : Fin r, boolMul (q i) (q i)

/-- A multilinear polynomial is a degree-`2t` Boolean SOS on a subset `K ⊆ {0, 1}^V`. -/
def IsBoolSOSOn (K : Set (Finset V)) (t : ℕ) (p : BoolPoly V) : Prop :=
  ∃ (r : ℕ) (q : Fin r → BoolPoly V),
    (∀ i : Fin r, HasDegLE t (q i)) ∧
    ∀ A ∈ K, boolEval p A = boolEval (∑ i : Fin r, boolMul (q i) (q i)) A

/-- **Discrete Positivstellensatz (Exact Finite Hypercube Form):**
for every finite subset `K : Finset (Finset V)` and every `f : Finset V → ℝ` nonnegative on `K`,
the exact Lagrange expansion `∑_{A ∈ K} f(A) L_A` equals the explicit SOS `∑_{A ∈ K} (√f(A) L_A)^2`.
Zero compactness or Archimedean conditions are needed. -/
theorem discrete_positivstellensatz_exact (K : Finset (Finset V)) {f : Finset V → ℝ}
    (hf : ∀ A ∈ K, 0 ≤ f A) :
    ∑ A ∈ K, f A • lagrangeInd A =
      ∑ A ∈ K, boolMul (Real.sqrt (f A) • lagrangeInd A) (Real.sqrt (f A) • lagrangeInd A) := by
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [boolMul_smul_left, boolMul_smul_right, smul_smul, Real.mul_self_sqrt (hf A hA),
    lagrangeInd_sq]

/-- Global Discrete Positivstellensatz: every `f ≥ 0` on all of `{0, 1}^V` is represented by an
exact level-`|V|` Boolean SOS polynomial. -/
theorem discrete_positivstellensatz_global {f : Finset V → ℝ} (hf : ∀ A : Finset V, 0 ≤ f A) :
    (∀ A : Finset V, boolEval (lagrangeInterpolant f) A = f A) ∧
      IsBoolSOS (Fintype.card V) (lagrangeInterpolant f) := by
  refine ⟨(boolean_lagrange_interpolant f).1, ?_⟩
  let e : Finset V ≃ Fin (Fintype.card (Finset V)) := Fintype.equivFin (Finset V)
  refine ⟨Fintype.card (Finset V), fun i => Real.sqrt (f (e.symm i)) • lagrangeInd (e.symm i),
    fun i => hasDegLE_card _, ?_⟩
  rw [show lagrangeInterpolant f = ∑ A ∈ Finset.univ, f A • lagrangeInd A from rfl,
    discrete_positivstellensatz_exact Finset.univ (fun A _ => hf A)]
  exact (Equiv.sum_comp e.symm (fun A =>
    boolMul (Real.sqrt (f A) • lagrangeInd A) (Real.sqrt (f A) • lagrangeInd A))).symm

/-- Restricted-domain Discrete Positivstellensatz: every `f` nonnegative on `K : Finset (Finset V)`
admits an exact level-`|V|` SOS certificate agreeing with `f` everywhere on `K`. -/
theorem discrete_positivstellensatz_on (K : Finset (Finset V)) {f : Finset V → ℝ}
    (hf : ∀ A ∈ K, 0 ≤ f A) :
    IsBoolSOSOn (K : Set (Finset V)) (Fintype.card V) (lagrangeInterpolant f) := by
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  refine ⟨Fintype.card K, fun i => Real.sqrt (f (e.symm i).1) • lagrangeInd (e.symm i).1,
    fun i => hasDegLE_card _, fun A hA => ?_⟩
  rw [(boolean_lagrange_interpolant f).1 A]
  have hrhs : ∑ i : Fin (Fintype.card K),
        boolMul (Real.sqrt (f (e.symm i).1) • lagrangeInd (e.symm i).1)
          (Real.sqrt (f (e.symm i).1) • lagrangeInd (e.symm i).1) =
      ∑ B ∈ K, f B • lagrangeInd B := by
    rw [Equiv.sum_comp e.symm (fun B : K =>
        boolMul (Real.sqrt (f B.1) • lagrangeInd B.1) (Real.sqrt (f B.1) • lagrangeInd B.1)),
      Finset.sum_coe_sort K (fun B =>
        boolMul (Real.sqrt (f B) • lagrangeInd B) (Real.sqrt (f B) • lagrangeInd B)),
      ← discrete_positivstellensatz_exact K hf]
  rw [hrhs, boolEval_sum]
  simp_rw [boolEval_smul, boolEval_lagrangeInd]
  rw [Finset.sum_eq_single A]
  · simp
  · intro B _ hB; simp [hB]
  · intro h; exact absurd hA h

end MultilinearBooleanAlgebra

/-! ## Section 2: Lasserre Level-`t` Moment & Localizing Matrices, Duality & Hierarchy

Attributed to **Jean B. Lasserre (2001)**, **Monique Laurent (2003)**, **László Lovász (1979)**,
and **Alexander Schrijver (1979)**. -/

section LasserreMomentHierarchy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subsets of `V` of cardinality at most `t`, indexing the level-`t` Lasserre moment matrix. -/
abbrev TruncSubsets (V : Type*) [Fintype V] (t : ℕ) := {S : Finset V // S.card ≤ t}

/-- Canonical pairing `L_y(p) = ∑_S p(S) * y(S)` between a moment vector `y` and a multilinear
polynomial `p : BoolPoly V`. -/
def momentEval (y : Finset V → ℝ) (p : BoolPoly V) : ℝ :=
  ∑ S : Finset V, p S * y S

omit [DecidableEq V] in
lemma momentEval_zero (y : Finset V → ℝ) : momentEval y 0 = 0 := by
  simp [momentEval]

omit [DecidableEq V] in
lemma momentEval_add (y : Finset V → ℝ) (p q : BoolPoly V) :
    momentEval y (p + q) = momentEval y p + momentEval y q := by
  simp only [momentEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [DecidableEq V] in
lemma momentEval_sub (y : Finset V → ℝ) (p q : BoolPoly V) :
    momentEval y (p - q) = momentEval y p - momentEval y q := by
  simp only [momentEval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq V] in
lemma momentEval_smul (y : Finset V → ℝ) (c : ℝ) (p : BoolPoly V) :
    momentEval y (c • p) = c * momentEval y p := by
  simp only [momentEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq V] in
lemma momentEval_sum {α : Type*} (y : Finset V → ℝ) (s : Finset α) (f : α → BoolPoly V) :
    momentEval y (∑ a ∈ s, f a) = ∑ a ∈ s, momentEval y (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [momentEval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, momentEval_add, ih]

lemma momentEval_monomial (y : Finset V → ℝ) (S : Finset V) :
    momentEval y (monomial S) = y S := by
  unfold momentEval monomial
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT; simp [hT]
  · intro h; exact (h (Finset.mem_univ S)).elim

/-- **Lasserre Level-`t` Moment Matrix** `M_t(y)_{I, J} := y(I ∪ J)` for `|I|, |J| ≤ t`. -/
def momentMatrix (t : ℕ) (y : Finset V → ℝ) :
    Matrix (TruncSubsets V t) (TruncSubsets V t) ℝ :=
  Matrix.of fun I J => y (I.1 ∪ J.1)

lemma momentMatrix_isHermitian (t : ℕ) (y : Finset V → ℝ) :
    (momentMatrix t y).IsHermitian := by
  ext I J
  simp [momentMatrix, Matrix.conjTranspose_apply, star_trivial, Finset.union_comm]

/-- **Lasserre Localizing Matrix** `M_{t - d}(g * y)_{I, J} := ∑_S g(S) * y(I ∪ J ∪ S)` for
`|I|, |J| ≤ t - d`. -/
def localizingMatrix (t d : ℕ) (g : BoolPoly V) (y : Finset V → ℝ) :
    Matrix (TruncSubsets V (t - d)) (TruncSubsets V (t - d)) ℝ :=
  Matrix.of fun I J => ∑ S : Finset V, g S * y (I.1 ∪ J.1 ∪ S)

lemma localizingMatrix_isHermitian (t d : ℕ) (g : BoolPoly V) (y : Finset V → ℝ) :
    (localizingMatrix t d g y).IsHermitian := by
  ext I J
  simp [localizingMatrix, Matrix.conjTranspose_apply, star_trivial, Finset.union_comm]

/-- Lift a coefficient vector `c : TruncSubsets V t → ℝ` to a `BoolPoly V` of degree `≤ t`. -/
def liftTruncPoly {t : ℕ} (c : TruncSubsets V t → ℝ) : BoolPoly V :=
  fun S => if h : S.card ≤ t then c ⟨S, h⟩ else 0

omit [DecidableEq V] in
lemma hasDegLE_liftTruncPoly {t : ℕ} (c : TruncSubsets V t → ℝ) :
    HasDegLE t (liftTruncPoly c) := fun S hS => by
  simp [liftTruncPoly, not_le_of_gt hS]

/-- Restrict a degree-`≤ t` polynomial to its `TruncSubsets V t` coefficient vector. -/
def truncVec {t : ℕ} (p : BoolPoly V) : TruncSubsets V t → ℝ :=
  fun I => p I.1

omit [DecidableEq V] in
lemma liftTruncPoly_truncVec {t : ℕ} {p : BoolPoly V} (hp : HasDegLE t p) :
    liftTruncPoly (truncVec (t := t) p) = p := by
  funext S
  unfold liftTruncPoly truncVec
  by_cases h : S.card ≤ t
  · simp [h]
  · simp [h, hp S (lt_of_not_ge h)]

/-- Exact quadratic-form identity for the Lasserre moment matrix:
`cᵀ M_t(y) c = L_y(p_c^2)`. -/
theorem quadForm_momentMatrix_eq_momentEval {t : ℕ} (y : Finset V → ℝ)
    (c : TruncSubsets V t → ℝ) :
    c ⬝ᵥ (momentMatrix t y *ᵥ c) =
      momentEval y (boolMul (liftTruncPoly c) (liftTruncPoly c)) := by
  unfold momentEval boolMul
  have hrhs : ∑ U : Finset V,
        (∑ S : Finset V, ∑ T : Finset V,
          if S ∪ T = U then liftTruncPoly c S * liftTruncPoly c T else 0) * y U =
      ∑ S : Finset V, ∑ T : Finset V, liftTruncPoly c S * liftTruncPoly c T * y (S ∪ T) := by
    calc ∑ U : Finset V,
            (∑ S : Finset V, ∑ T : Finset V,
              if S ∪ T = U then liftTruncPoly c S * liftTruncPoly c T else 0) * y U
        = ∑ U : Finset V, ∑ S : Finset V, ∑ T : Finset V,
            if S ∪ T = U then liftTruncPoly c S * liftTruncPoly c T * y U else 0 := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      _ = ∑ S : Finset V, ∑ T : Finset V, ∑ U : Finset V,
            if S ∪ T = U then liftTruncPoly c S * liftTruncPoly c T * y U else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ = ∑ S : Finset V, ∑ T : Finset V, liftTruncPoly c S * liftTruncPoly c T * y (S ∪ T) := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.sum_eq_single (S ∪ T)]
            · simp
            · intro U _ hU; simp [Ne.symm hU]
            · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hrhs]
  have hfilter : ∀ f : Finset V → ℝ,
      (∀ S, ¬ S.card ≤ t → f S = 0) → ∑ S : Finset V, f S = ∑ I : TruncSubsets V t, f I.1 := by
    intro f hf
    rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset V => S.card ≤ t)
      (fun S => by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : S.card ≤ t <;> simp [h, hf S]
  rw [hfilter _ (fun S hS => by simp [liftTruncPoly, hS])]
  calc c ⬝ᵥ (momentMatrix t y *ᵥ c)
      = ∑ I : TruncSubsets V t, ∑ J : TruncSubsets V t, c I * c J * y (I.1 ∪ J.1) := by
          simp only [dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun J _ => by ring
    _ = ∑ I : TruncSubsets V t, ∑ T : Finset V,
          liftTruncPoly c I.1 * liftTruncPoly c T * y (I.1 ∪ T) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [hfilter _ (fun T hT => by simp [liftTruncPoly, hT])]
          refine Finset.sum_congr rfl fun J _ => by simp [liftTruncPoly, I.2, J.2]

/-- Exact quadratic-form identity for the Lasserre localizing matrix:
`cᵀ M_{t - d}(g * y) c = L_y(g * p_c^2)`. -/
theorem quadForm_localizingMatrix_eq_momentEval {t d : ℕ} (g : BoolPoly V) (y : Finset V → ℝ)
    (c : TruncSubsets V (t - d) → ℝ) :
    c ⬝ᵥ (localizingMatrix t d g y *ᵥ c) =
      momentEval y (boolMul g (boolMul (liftTruncPoly c) (liftTruncPoly c))) := by
  let p := liftTruncPoly c
  have h1 : momentEval y (boolMul g (boolMul p p)) =
      ∑ S : Finset V, ∑ A : Finset V, ∑ B : Finset V,
        g S * (p A * p B) * y (A ∪ B ∪ S) := by
    unfold momentEval boolMul
    calc ∑ U : Finset V,
            (∑ S : Finset V, ∑ W : Finset V,
              if S ∪ W = U then g S *
                (∑ A : Finset V, ∑ B : Finset V, if A ∪ B = W then p A * p B else 0)
              else 0) * y U
        = ∑ S : Finset V, ∑ W : Finset V, ∑ A : Finset V, ∑ B : Finset V,
            ∑ U : Finset V,
              if S ∪ W = U ∧ A ∪ B = W then g S * (p A * p B) * y U else 0 := by
            calc _ = ∑ U : Finset V, ∑ S : Finset V, ∑ W : Finset V, ∑ A : Finset V, ∑ B : Finset V,
                      if S ∪ W = U ∧ A ∪ B = W then g S * (p A * p B) * y U else 0 := by
                    refine Finset.sum_congr rfl fun U _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun S _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun W _ => ?_
                    by_cases hSW : S ∪ W = U
                    · simp only [hSW, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun A _ => ?_
                      refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
                    · simp [hSW]
              _ = ∑ S : Finset V, ∑ U : Finset V, ∑ W : Finset V, ∑ A : Finset V, ∑ B : Finset V,
                    if S ∪ W = U ∧ A ∪ B = W then g S * (p A * p B) * y U else 0 :=
                    Finset.sum_comm
              _ = ∑ S : Finset V, ∑ W : Finset V, ∑ U : Finset V, ∑ A : Finset V, ∑ B : Finset V,
                    if S ∪ W = U ∧ A ∪ B = W then g S * (p A * p B) * y U else 0 :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ S : Finset V, ∑ W : Finset V, ∑ A : Finset V, ∑ B : Finset V, ∑ U : Finset V,
                    if S ∪ W = U ∧ A ∪ B = W then g S * (p A * p B) * y U else 0 :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ S : Finset V, ∑ A : Finset V, ∑ B : Finset V,
            g S * (p A * p B) * y (A ∪ B ∪ S) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            have hswap : ∑ W : Finset V, ∑ A : Finset V, ∑ B : Finset V, ∑ U : Finset V,
                (if S ∪ W = U ∧ A ∪ B = W then g S * (p A * p B) * y U else 0) =
                ∑ A : Finset V, ∑ B : Finset V, ∑ W : Finset V, ∑ U : Finset V,
                (if S ∪ W = U ∧ A ∪ B = W then g S * (p A * p B) * y U else 0) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.sum_eq_single (A ∪ B)]
            · rw [Finset.sum_eq_single (S ∪ (A ∪ B))]
              · simp [Finset.union_comm]
              · intro U _ hU; simp [Ne.symm hU]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro W _ hW
              refine Finset.sum_eq_zero fun U _ => by simp [Ne.symm hW]
            · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1]
  have hfilter : ∀ f : Finset V → ℝ,
      (∀ S, ¬ S.card ≤ t - d → f S = 0) →
      ∑ S : Finset V, f S = ∑ I : TruncSubsets V (t - d), f I.1 := by
    intro f hf
    rw [← Finset.sum_subtype (Finset.univ.filter fun S : Finset V => S.card ≤ t - d)
      (fun S => by simp) f, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : S.card ≤ t - d <;> simp [h, hf S]
  have hswap : ∑ S : Finset V, ∑ A : Finset V, ∑ B : Finset V,
        g S * (p A * p B) * y (A ∪ B ∪ S) =
      ∑ A : Finset V, ∑ B : Finset V, ∑ S : Finset V, g S * (p A * p B) * y (A ∪ B ∪ S) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap, hfilter _ (fun A hA => by simp [p, liftTruncPoly, hA])]
  calc c ⬝ᵥ (localizingMatrix t d g y *ᵥ c)
      = ∑ I : TruncSubsets V (t - d), ∑ J : TruncSubsets V (t - d),
          ∑ S : Finset V, g S * (c I * c J) * y (I.1 ∪ J.1 ∪ S) := by
          simp only [dotProduct, Matrix.mulVec, localizingMatrix, Matrix.of_apply]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ I : TruncSubsets V (t - d), ∑ B : Finset V,
          ∑ S : Finset V, g S * (p I.1 * p B) * y (I.1 ∪ B ∪ S) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [hfilter _ (fun B hB => by simp [p, liftTruncPoly, hB])]
          refine Finset.sum_congr rfl fun J _ =>
            Finset.sum_congr rfl fun S _ => by simp [p, liftTruncPoly, I.2, J.2]

/-- Moment vector induced by a weighting `w : Finset V → ℝ` on `{0, 1}^V`:
`y(S) = ∑_{A ⊇ S} w(A)`. -/
def distMoments (w : Finset V → ℝ) : Finset V → ℝ :=
  fun S => ∑ A : Finset V, if S ⊆ A then w A else 0

lemma momentEval_distMoments (w : Finset V → ℝ) (p : BoolPoly V) :
    momentEval (distMoments w) p = ∑ A : Finset V, w A * boolEval p A := by
  unfold momentEval distMoments boolEval
  calc ∑ S : Finset V, p S * ∑ A : Finset V, (if S ⊆ A then w A else 0)
      = ∑ S : Finset V, ∑ A : Finset V, if S ⊆ A then p S * w A else 0 :=
          Finset.sum_congr rfl fun S _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
    _ = ∑ A : Finset V, ∑ S : Finset V, if S ⊆ A then p S * w A else 0 := Finset.sum_comm
    _ = ∑ A : Finset V, w A * ∑ S : Finset V, (if S ⊆ A then p S else 0) :=
          Finset.sum_congr rfl fun A _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

lemma distMoments_empty {w : Finset V → ℝ} (hsum : ∑ A : Finset V, w A = 1) :
    distMoments w ∅ = 1 := by
  simpa [distMoments] using hsum

lemma distMoments_nonneg {w : Finset V → ℝ} (hw : ∀ A : Finset V, 0 ≤ w A) (S : Finset V) :
    0 ≤ distMoments w S :=
  Finset.sum_nonneg fun A _ => by split_ifs <;> [exact hw A; exact le_rfl]

/-- **Soundness of Moment Matrices:** every nonnegative distribution over `{0, 1}^V` yields a PSD
Lasserre moment matrix at ALL levels `t : ℕ`. -/
theorem true_dist_momentMatrix_posSemidef (t : ℕ) {w : Finset V → ℝ}
    (hw : ∀ A : Finset V, 0 ≤ w A) :
    (momentMatrix t (distMoments w)).PosSemidef := by
  rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨momentMatrix_isHermitian t _, fun c => ?_⟩
  rw [quadForm_momentMatrix_eq_momentEval, momentEval_distMoments]
  refine Finset.sum_nonneg fun A _ => ?_
  rw [boolEval_boolMul_self]
  exact mul_nonneg (hw A) (sq_nonneg _)

/-- **Soundness of Localizing Matrices:** if `g ≥ 0` on the support of `w ≥ 0`, then
`localizingMatrix t d g (distMoments w)` is PSD at ALL levels `t, d : ℕ`. -/
theorem true_dist_localizingMatrix_posSemidef (t d : ℕ) {g : BoolPoly V} {w : Finset V → ℝ}
    (hw : ∀ A : Finset V, 0 ≤ w A) (hg : ∀ A : Finset V, 0 < w A → 0 ≤ boolEval g A) :
    (localizingMatrix t d g (distMoments w)).PosSemidef := by
  rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨localizingMatrix_isHermitian t d g _, fun c => ?_⟩
  rw [quadForm_localizingMatrix_eq_momentEval, momentEval_distMoments]
  refine Finset.sum_nonneg fun A _ => ?_
  rw [boolEval_boolMul, boolEval_boolMul_self]
  by_cases h0 : w A = 0
  · simp [h0]
  · have hpos : 0 < w A := lt_of_le_of_ne (hw A) (Ne.symm h0)
    exact mul_nonneg (hw A) (mul_nonneg (hg A hpos) (sq_nonneg _))

/-- **Weak SOS–Moment Duality (General Moment & Localizing Form):**
if `y` satisfies `y ∅ = 1`, `M_t(y) ⪰ 0`, and `M_{t - d_j}(g_j * y) ⪰ 0`, and `c - f` decomposes as
a degree-`2t` SOS plus localizing terms `s_j * g_j` (with `s_j` degree-`2(t - d_j)` SOS) modulo a
set of vanishing moments `y S = 0`, then `L_y(f) ≤ c`. -/
theorem lasserre_localizing_weak_duality {t m : ℕ} {y : Finset V → ℝ} {f : BoolPoly V} {c : ℝ}
    {d : Fin m → ℕ} {g s : Fin m → BoolPoly V} {q_r : ℕ} {q : Fin q_r → BoolPoly V}
    (hy0 : y ∅ = 1) (hM : (momentMatrix t y).PosSemidef)
    (hL : ∀ j : Fin m, (localizingMatrix t (d j) (g j) y).PosSemidef)
    (hq : ∀ i : Fin q_r, HasDegLE t (q i))
    (hs : ∀ j : Fin m, IsBoolSOS (t - d j) (s j))
    (hvanish : ∀ S : Finset V,
      ((c • monomial (∅ : Finset V) - f) - ((∑ i : Fin q_r, boolMul (q i) (q i)) +
        ∑ j : Fin m, boolMul (g j) (s j))) S * y S = 0) :
    momentEval y f ≤ c := by
  have hdiff0 : momentEval y (c • monomial ∅ - f) =
      (∑ i : Fin q_r, momentEval y (boolMul (q i) (q i))) +
        ∑ j : Fin m, momentEval y (boolMul (g j) (s j)) := by
    have hz : momentEval y ((c • monomial ∅ - f) -
        ((∑ i : Fin q_r, boolMul (q i) (q i)) + ∑ j : Fin m, boolMul (g j) (s j))) = 0 :=
      Finset.sum_eq_zero fun S _ => hvanish S
    rw [momentEval_sub, momentEval_add, momentEval_sum, momentEval_sum] at hz
    linarith
  have hsq_nn : 0 ≤ ∑ i : Fin q_r, momentEval y (boolMul (q i) (q i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h := (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg _).mp hM |>.2
      (truncVec (t := t) (q i))
    rwa [quadForm_momentMatrix_eq_momentEval, liftTruncPoly_truncVec (hq i)] at h
  have hloc_nn : 0 ≤ ∑ j : Fin m, momentEval y (boolMul (g j) (s j)) := by
    refine Finset.sum_nonneg fun j _ => ?_
    obtain ⟨rj, r, hrdeg, hreq⟩ := hs j
    rw [hreq]
    have hdist : boolMul (g j) (∑ a : Fin rj, boolMul (r a) (r a)) =
        ∑ a : Fin rj, boolMul (g j) (boolMul (r a) (r a)) :=
      boolPoly_ext_eval fun A => by simp [boolEval_boolMul, boolEval_sum, Finset.mul_sum]
    rw [hdist, momentEval_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    have h := (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg _).mp (hL j) |>.2
      (truncVec (t := t - d j) (r a))
    rwa [quadForm_localizingMatrix_eq_momentEval, liftTruncPoly_truncVec (hrdeg a)] at h
  have hlhs : momentEval y (c • monomial ∅ - f) = c - momentEval y f := by
    rw [momentEval_sub, momentEval_smul, momentEval_monomial, hy0, mul_one]
  linarith

/-- Weak SOS–moment duality without localizing constraints. -/
theorem lasserre_weak_sos_duality {t : ℕ} {y : Finset V → ℝ} {f : BoolPoly V} {c : ℝ}
    {q_r : ℕ} {q : Fin q_r → BoolPoly V}
    (hy0 : y ∅ = 1) (hM : (momentMatrix t y).PosSemidef)
    (hq : ∀ i : Fin q_r, HasDegLE t (q i))
    (hvanish : ∀ S : Finset V,
      ((c • monomial (∅ : Finset V) - f) - ∑ i : Fin q_r, boolMul (q i) (q i)) S * y S = 0) :
    momentEval y f ≤ c := by
  exact lasserre_localizing_weak_duality (m := 0) (d := Fin.elim0) (g := Fin.elim0) (s := Fin.elim0)
    hy0 hM (fun j => j.elim0) hq (fun j => j.elim0)
    (fun S => by simpa using hvanish S)

/-! ### Independent-Set Lasserre Hierarchy & Laurent (2003) Exactness -/

/-- Independent-set predicate for a finite vertex subset `S : Finset V`. -/
def IsIndepFinset (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

omit [Fintype V] [DecidableEq V] in
lemma isIndepFinset_empty (G : SimpleGraph V) : IsIndepFinset G ∅ := fun _ h => by simp at h

omit [Fintype V] [DecidableEq V] in
lemma isIndepFinset_singleton (G : SimpleGraph V) (v : V) : IsIndepFinset G {v} := by
  intro u hu w hw hadj
  simp only [Finset.mem_singleton] at hu hw
  subst hu; subst hw
  exact G.loopless.irrefl w hadj

omit [Fintype V] [DecidableEq V] in
lemma isIndepFinset_subset {G : SimpleGraph V} {S T : Finset V} (hST : S ⊆ T)
    (hT : IsIndepFinset G T) : IsIndepFinset G S :=
  fun u hu v hv => hT u (hST hu) v (hST hv)

omit [DecidableEq V] in
lemma isIndepFinset_card_le_indepNum (G : SimpleGraph V) {S : Finset V}
    (hS : IsIndepFinset G S) : S.card ≤ IndependentSets.indepNum G :=
  IndependentSets.card_le_indepNum hS

/-- Level-`t` Lasserre relaxation feasibility for the independent-set problem on `G`:
`y ∅ = 1`, `y {u, v} = 0` on every edge `{u, v}` of `G`, and `M_t(y) ⪰ 0`. -/
def IsLasserreIndepFeasible (G : SimpleGraph V) (t : ℕ) (y : Finset V → ℝ) : Prop :=
  y ∅ = 1 ∧ (∀ u v : V, G.Adj u v → y {u, v} = 0) ∧ (momentMatrix t y).PosSemidef

/-- Level-`t` Lasserre feasibility strengthened with entrywise nonnegativity `y S ≥ 0` on all
moments of order `≤ 2t` (level-1 yields Schrijver's `ϑ'(G)`). -/
def IsLasserreNNIndepFeasible (G : SimpleGraph V) (t : ℕ) (y : Finset V → ℝ) : Prop :=
  IsLasserreIndepFeasible G t y ∧ ∀ S : Finset V, S.card ≤ 2 * t → 0 ≤ y S

/-- **Level-`t` Lasserre Independent-Set Optimum** `las(G, t)`. -/
noncomputable def lasserreIndepOpt (G : SimpleGraph V) (t : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreIndepFeasible G t y ∧ s = ∑ v : V, y {v}}

/-- **Level-`t` Nonnegative Lasserre Independent-Set Optimum** `las_+(G, t)`. -/
noncomputable def lasserreNNIndepOpt (G : SimpleGraph V) (t : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreNNIndepFeasible G t y ∧ s = ∑ v : V, y {v}}

/-- Linear objective polynomial `∑_{v ∈ V} x_v`. -/
def linObjPoly (V : Type*) [Fintype V] [DecidableEq V] : BoolPoly V :=
  ∑ v : V, monomial {v}

lemma momentEval_linObjPoly (y : Finset V → ℝ) :
    momentEval y (linObjPoly V) = ∑ v : V, y {v} := by
  unfold linObjPoly
  rw [momentEval_sum]
  exact Finset.sum_congr rfl fun v _ => momentEval_monomial y {v}

lemma boolEval_linObjPoly (A : Finset V) :
    boolEval (linObjPoly V) A = (A.card : ℝ) := by
  unfold linObjPoly
  rw [boolEval_sum]
  simp_rw [boolEval_monomial, Finset.singleton_subset_iff]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun v : V => v ∈ A) = A := by ext v; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Automatic Ideal Propagation:** for `t ≥ 1`, `M_t(y) ⪰ 0` plus edge vanishing `y {u, v} = 0`
automatically forces `y S = 0` for EVERY non-independent subset `S` with `|S| ≤ 2 * t`. -/
theorem lasserre_zero_on_nonIndep {G : SimpleGraph V} {t : ℕ} {y : Finset V → ℝ}
    (ht : 1 ≤ t) (hy : IsLasserreIndepFeasible G t y)
    {S : Finset V} (hScard : S.card ≤ 2 * t) (hnot : ¬ IsIndepFinset G S) :
    y S = 0 := by
  unfold IsIndepFinset at hnot
  push Not at hnot
  obtain ⟨u, huS, v, hvS, hadj⟩ := hnot
  have huv : u ≠ v := G.ne_of_adj hadj
  let e : Finset V := {u, v}
  have he_sub : e ⊆ S := Finset.insert_subset huS (Finset.singleton_subset_iff.mpr hvS)
  have he_card : e.card = 2 := Finset.card_pair huv
  have hye : y e = 0 := hy.2.1 u v hadj
  by_cases ht1 : t = 1
  · have hle : S.card ≤ 2 := by omega
    have hEq : e = S := Finset.eq_of_subset_of_card_le he_sub (by omega)
    rw [← hEq]; exact hye
  · have ht2 : 2 ≤ t := by omega
    let R : Finset V := S \ e
    have hR_card : R.card = S.card - 2 := by rw [Finset.card_sdiff_of_subset he_sub, he_card]
    have htake_le : min (t - 2) R.card ≤ R.card := Nat.min_le_right _ _
    obtain ⟨R₁, hR₁_sub, hR₁_card⟩ := Finset.exists_subset_card_eq htake_le
    let I : Finset V := e ∪ R₁
    let J : Finset V := R \ R₁
    have hI_card : I.card ≤ t := by
      have hdisj : Disjoint e R₁ := Disjoint.mono_right hR₁_sub Finset.sdiff_disjoint.symm
      rw [Finset.card_union_of_disjoint hdisj, he_card, hR₁_card]
      omega
    have hJ_card : J.card ≤ t := by
      rw [Finset.card_sdiff_of_subset hR₁_sub, hR₁_card, hR_card]
      omega
    have hIJ : I ∪ J = S := by
      ext x
      simp only [I, J, R, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hx | hx) | ⟨hx, _⟩)
        · exact he_sub hx
        · exact (Finset.mem_sdiff.mp (hR₁_sub hx)).1
        · exact hx.1
      · intro hxS
        by_cases hxe : x ∈ e
        · exact Or.inl (Or.inl hxe)
        · by_cases hxR₁ : x ∈ R₁
          · exact Or.inl (Or.inr hxR₁)
          · exact Or.inr ⟨⟨hxS, hxe⟩, hxR₁⟩
    have he_le : e.card ≤ t := by omega
    have hdiag_e : momentMatrix t y ⟨e, he_le⟩ ⟨e, he_le⟩ = 0 := by
      simp [momentMatrix, hye]
    have hyI : y I = 0 := by
      have h0 := entry_eq_zero_of_diag_eq_zero hy.2.2 hdiag_e ⟨I, hI_card⟩
      have heI : e ∪ I = I := Finset.union_eq_right.mpr Finset.subset_union_left
      simpa [momentMatrix, heI] using h0
    have hdiag_I : momentMatrix t y ⟨I, hI_card⟩ ⟨I, hI_card⟩ = 0 := by
      simp [momentMatrix, hyI]
    have h0 := entry_eq_zero_of_diag_eq_zero hy.2.2 hdiag_I ⟨J, hJ_card⟩
    simpa [momentMatrix, hIJ] using h0

/-- For `t ≥ 1`, every feasible `y` satisfies `0 ≤ y S ≤ 1` for all `|S| ≤ t`. -/
lemma lasserre_entry_mem_Icc {G : SimpleGraph V} {t : ℕ} {y : Finset V → ℝ}
    (hy : IsLasserreIndepFeasible G t y) {S : Finset V} (hS : S.card ≤ t) :
    0 ≤ y S ∧ y S ≤ 1 := by
  have hdiag : 0 ≤ y S := by
    have h := LovaszTheta.posSemidef_diag_nonneg hy.2.2 ⟨S, hS⟩
    simpa [momentMatrix] using h
  have hcs := entry_sq_le_diag_mul hy.2.2 ⟨∅, Nat.zero_le t⟩ ⟨S, hS⟩
  simp only [momentMatrix, Matrix.of_apply, Finset.empty_union, Finset.union_self, hy.1,
    one_mul] at hcs
  exact ⟨hdiag, by nlinarith⟩

/-- **Soundness for True Distributions on Independent Sets:** every probability distribution
supported on independent sets of `G` yields a feasible point for both `las(G, t)` and `las_+(G, t)`
at every level `t : ℕ`. -/
theorem true_dist_lasserre_feasible (G : SimpleGraph V) (t : ℕ) {w : Finset V → ℝ}
    (hw_nn : ∀ A : Finset V, 0 ≤ w A) (hw_sum : ∑ A : Finset V, w A = 1)
    (hw_supp : ∀ A : Finset V, ¬ IsIndepFinset G A → w A = 0) :
    IsLasserreNNIndepFeasible G t (distMoments w) := by
  refine ⟨⟨distMoments_empty hw_sum, fun u v hadj => ?_,
    true_dist_momentMatrix_posSemidef t hw_nn⟩, fun S _ => distMoments_nonneg hw_nn S⟩
  unfold distMoments
  refine Finset.sum_eq_zero fun A _ => ?_
  by_cases hsub : ({u, v} : Finset V) ⊆ A
  · simp only [hsub, ↓reduceIte]
    exact hw_supp A fun hind =>
      hind u (hsub (by simp)) v (hsub (by simp)) hadj
  · simp [hsub]

lemma lasserreIndepOpt_bddAbove (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    BddAbove {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreIndepFeasible G t y ∧ s = ∑ v : V, y {v}} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  calc ∑ v : V, y {v} ≤ ∑ _v : V, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => (lasserre_entry_mem_Icc hy (by simpa using ht)).2
    _ = (Fintype.card V : ℝ) := by simp

lemma lasserreNNIndepOpt_bddAbove (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    BddAbove {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreNNIndepFeasible G t y ∧ s = ∑ v : V, y {v}} := by
  obtain ⟨M, hM⟩ := lasserreIndepOpt_bddAbove G ht
  exact ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM ⟨y, hy.1, rfl⟩⟩

lemma lasserreNNIndepOpt_nonempty (G : SimpleGraph V) (t : ℕ) :
    {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreNNIndepFeasible G t y ∧ s = ∑ v : V, y {v}}.Nonempty := by
  let w : Finset V → ℝ := fun A => if A = ∅ then 1 else 0
  have hw_nn : ∀ A : Finset V, 0 ≤ w A := fun A => by dsimp only [w]; split_ifs <;> norm_num
  have hw_sum : ∑ A : Finset V, w A = 1 := by simp [w]
  have hw_supp : ∀ A : Finset V, ¬ IsIndepFinset G A → w A = 0 := fun A hnot => by
    have hne : A ≠ ∅ := fun h => hnot (h ▸ isIndepFinset_empty G)
    simp [w, hne]
  exact ⟨_, distMoments w, true_dist_lasserre_feasible G t hw_nn hw_sum hw_supp, rfl⟩

lemma lasserreIndepOpt_nonempty (G : SimpleGraph V) (t : ℕ) :
    {s : ℝ | ∃ y : Finset V → ℝ, IsLasserreIndepFeasible G t y ∧ s = ∑ v : V, y {v}}.Nonempty := by
  obtain ⟨s, y, hy, rfl⟩ := lasserreNNIndepOpt_nonempty G t
  exact ⟨_, y, hy.1, rfl⟩

/-- **Lower Bound:** `α(G) ≤ las_+(G, t)` for every level `t ≥ 1`. -/
theorem indepNum_le_lasserreNNIndepOpt (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    (IndependentSets.indepNum G : ℝ) ≤ lasserreNNIndepOpt G t := by
  obtain ⟨I, hI, hcard⟩ := IndependentSets.exists_maxIndep G
  let w : Finset V → ℝ := fun A => if A = I then 1 else 0
  have hw_nn : ∀ A, 0 ≤ w A := fun A => by dsimp only [w]; split_ifs <;> norm_num
  have hw_sum : ∑ A : Finset V, w A = 1 := by simp [w]
  have hw_supp : ∀ A, ¬ IsIndepFinset G A → w A = 0 := fun A hnot => by
    have hne : A ≠ I := fun h => hnot (h ▸ hI)
    simp [w, hne]
  have hfeas := true_dist_lasserre_feasible G t hw_nn hw_sum hw_supp
  have hobj : ∑ v : V, distMoments w {v} = (IndependentSets.indepNum G : ℝ) := by
    rw [← momentEval_linObjPoly, momentEval_distMoments]
    simp_rw [w, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single I]
    · simp [boolEval_linObjPoly, hcard]
    · intro A _ hA; simp [hA]
    · intro h; exact (h (Finset.mem_univ I)).elim
  exact le_csSup (lasserreNNIndepOpt_bddAbove G ht) ⟨distMoments w, hfeas, hobj.symm⟩

/-- For every level `t ≥ 1`, `las_+(G, t) ≤ las(G, t)`. -/
theorem lasserreNNIndepOpt_le_lasserreIndepOpt (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    lasserreNNIndepOpt G t ≤ lasserreIndepOpt G t :=
  csSup_le (lasserreNNIndepOpt_nonempty G t) (by
    rintro _ ⟨y, hy, rfl⟩
    exact le_csSup (lasserreIndepOpt_bddAbove G ht) ⟨y, hy.1, rfl⟩)

/-- Feasibility is monotone decreasing in the hierarchy level: level `t₂` implies level `t₁`. -/
lemma isLasserreIndepFeasible_mono {G : SimpleGraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {y : Finset V → ℝ} (hy : IsLasserreIndepFeasible G t₂ y) :
    IsLasserreIndepFeasible G t₁ y := by
  refine ⟨hy.1, hy.2.1, ?_⟩
  have hsub := posSemidef_submatrix hy.2.2 (fun I : TruncSubsets V t₁ => ⟨I.1, I.2.trans hle⟩)
  have heq : (momentMatrix t₂ y).submatrix
      (fun I : TruncSubsets V t₁ => ⟨I.1, I.2.trans hle⟩)
      (fun I : TruncSubsets V t₁ => ⟨I.1, I.2.trans hle⟩) = momentMatrix t₁ y := by
    ext I J; rfl
  rwa [heq] at hsub

/-- **Monotonicity of the Lasserre Hierarchy (Laurent 2003):**
for `1 ≤ t₁ ≤ t₂`, `las(G, t₂) ≤ las(G, t₁)`. -/
theorem lasserreIndepOpt_antitone (G : SimpleGraph V) {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    (hle : t₁ ≤ t₂) :
    lasserreIndepOpt G t₂ ≤ lasserreIndepOpt G t₁ :=
  csSup_le (lasserreIndepOpt_nonempty G t₂) (by
    rintro _ ⟨y, hy, rfl⟩
    exact le_csSup (lasserreIndepOpt_bddAbove G ht₁) ⟨y, isLasserreIndepFeasible_mono hle hy, rfl⟩)

/-- One-step monotonicity: `las(G, t + 1) ≤ las(G, t)` for all `t ≥ 1`. -/
theorem lasserreIndepOpt_succ_le (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    lasserreIndepOpt G (t + 1) ≤ lasserreIndepOpt G t :=
  lasserreIndepOpt_antitone G ht (Nat.le_succ t)

/-- Monotonicity of the nonnegative Lasserre hierarchy: for `1 ≤ t₁ ≤ t₂`,
`las_+(G, t₂) ≤ las_+(G, t₁)`. -/
theorem lasserreNNIndepOpt_antitone (G : SimpleGraph V) {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁)
    (hle : t₁ ≤ t₂) :
    lasserreNNIndepOpt G t₂ ≤ lasserreNNIndepOpt G t₁ :=
  csSup_le (lasserreNNIndepOpt_nonempty G t₂) (by
    rintro _ ⟨y, hy, rfl⟩
    exact le_csSup (lasserreNNIndepOpt_bddAbove G ht₁)
      ⟨y, ⟨isLasserreIndepFeasible_mono hle hy.1, fun S hS => hy.2 S (by omega)⟩, rfl⟩)

/-! ### Exact Convergence at Level `α(G)` and `|V|` (Laurent 2003) -/

/-- Truncated independent-set indicator polynomial
`q_I(x) = ∑_{I ⊆ J, J ∈ Indep(G)} (-1)^{|J| - |I|} x^J`, whose degree is at most `α(G)`! -/
noncomputable def indepTruncInd (G : SimpleGraph V) (I : Finset V) : BoolPoly V :=
  fun J => if I ⊆ J ∧ IsIndepFinset G J then (-1 : ℝ) ^ (J.card - I.card) else 0

lemma hasDegLE_indepTruncInd (G : SimpleGraph V) (I : Finset V) :
    HasDegLE (IndependentSets.indepNum G) (indepTruncInd G I) := by
  intro J hJ
  unfold indepTruncInd
  split_ifs with h
  · exact absurd (isIndepFinset_card_le_indepNum G h.2) (not_le_of_gt hJ)
  · rfl

/-- Exact pairing identity: for any `y` feasible at level `t ≥ max 1 α(G)`,
`L_y(q_I^2) = ∑_{I ⊆ J, J ∈ Indep(G)} (-1)^{|J| - |I|} * y(J)`. -/
lemma momentEval_indepTruncInd_sq {G : SimpleGraph V} {t : ℕ} {y : Finset V → ℝ}
    (ht : 1 ≤ t) (hα : IndependentSets.indepNum G ≤ t)
    (hy : IsLasserreIndepFeasible G t y) (I : Finset V) :
    momentEval y (boolMul (indepTruncInd G I) (indepTruncInd G I)) =
      ∑ J : Finset V,
        if I ⊆ J ∧ IsIndepFinset G J then (-1 : ℝ) ^ (J.card - I.card) * y J else 0 := by
  unfold momentEval boolMul
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hUind : IsIndepFinset G U
  · by_cases hIU : I ⊆ U
    · simp only [hIU, hUind, and_self, ↓reduceIte]
      have hcoeff : ∑ J₁ : Finset V, ∑ J₂ : Finset V,
            (if J₁ ∪ J₂ = U then indepTruncInd G I J₁ * indepTruncInd G I J₂ else 0) =
          (-1 : ℝ) ^ (U.card - I.card) := by
        have hrew : ∑ J₁ : Finset V, ∑ J₂ : Finset V,
              (if J₁ ∪ J₂ = U then indepTruncInd G I J₁ * indepTruncInd G I J₂ else 0) =
            ∑ R₁ ∈ (U \ I).powerset, ∑ R₂ ∈ (U \ I).powerset,
              if R₁ ∪ R₂ = U \ I then (-1 : ℝ) ^ (R₁.card + R₂.card) else 0 := by
          have hfilt : ∑ J₁ : Finset V, ∑ J₂ : Finset V,
                (if J₁ ∪ J₂ = U then indepTruncInd G I J₁ * indepTruncInd G I J₂ else 0) =
              ∑ J₁ ∈ (Finset.univ.filter fun J => I ⊆ J ∧ J ⊆ U),
                ∑ J₂ ∈ (Finset.univ.filter fun J => I ⊆ J ∧ J ⊆ U),
                  if J₁ ∪ J₂ = U then (-1 : ℝ) ^ ((J₁.card - I.card) + (J₂.card - I.card)) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun J₁ _ => ?_
            by_cases h1 : I ⊆ J₁ ∧ J₁ ⊆ U
            · rw [ite_eq_left h1, Finset.sum_filter]
              refine Finset.sum_congr rfl fun J₂ _ => ?_
              by_cases h2 : I ⊆ J₂ ∧ J₂ ⊆ U
              · rw [ite_eq_left h2]
                have h1i : IsIndepFinset G J₁ := isIndepFinset_subset h1.2 hUind
                have h2i : IsIndepFinset G J₂ := isIndepFinset_subset h2.2 hUind
                simp only [indepTruncInd, h1.1, h1i, h2.1, h2i, and_self, ↓reduceIte, pow_add]
              · rw [ite_eq_right h2]
                split_ifs with hu
                · have hJ₂U : J₂ ⊆ U := hu ▸ Finset.subset_union_right
                  have hnotI : ¬ I ⊆ J₂ := fun hI => h2 ⟨hI, hJ₂U⟩
                  simp [indepTruncInd, hnotI]
                · rfl
            · rw [ite_eq_right h1]
              refine Finset.sum_eq_zero fun J₂ _ => ?_
              split_ifs with hu
              · have hJ₁U : J₁ ⊆ U := hu ▸ Finset.subset_union_left
                have hnotI : ¬ I ⊆ J₁ := fun hI => h1 ⟨hI, hJ₁U⟩
                simp [indepTruncInd, hnotI]
              · rfl
          rw [hfilt]
          refine Finset.sum_bij (fun J₁ _ => J₁ \ I) ?_ ?_ ?_ ?_
          · intro J₁ hJ₁
            exact Finset.mem_powerset.mpr
              (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hJ₁).2.2 (Finset.Subset.refl I))
          · intro J₁ hJ₁ J₁' hJ₁' heq
            have h1 := (Finset.mem_filter.mp hJ₁).2.1
            have h2 := (Finset.mem_filter.mp hJ₁').2.1
            have := congr_arg (fun s => s ∪ I) heq
            simpa [Finset.sdiff_union_of_subset h1, Finset.sdiff_union_of_subset h2] using this
          · intro R₁ hR₁
            have hsub : R₁ ⊆ U \ I := Finset.mem_powerset.mp hR₁
            exact ⟨R₁ ∪ I, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.subset_union_right,
              Finset.union_subset (hsub.trans Finset.sdiff_subset) hIU⟩,
              Finset.union_sdiff_cancel_right (Disjoint.mono_left hsub Finset.sdiff_disjoint)⟩
          · intro J₁ hJ₁
            have h1 : I ⊆ J₁ := (Finset.mem_filter.mp hJ₁).2.1
            refine Finset.sum_bij (fun J₂ _ => J₂ \ I) ?_ ?_ ?_ ?_
            · intro J₂ hJ₂
              exact Finset.mem_powerset.mpr
                (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hJ₂).2.2 (Finset.Subset.refl I))
            · intro J₂ hJ₂ J₂' hJ₂' heq
              have h2 := (Finset.mem_filter.mp hJ₂).2.1
              have h2' := (Finset.mem_filter.mp hJ₂').2.1
              have := congr_arg (fun s => s ∪ I) heq
              simpa [Finset.sdiff_union_of_subset h2, Finset.sdiff_union_of_subset h2'] using this
            · intro R₂ hR₂
              have hsub : R₂ ⊆ U \ I := Finset.mem_powerset.mp hR₂
              exact ⟨R₂ ∪ I, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.subset_union_right,
                Finset.union_subset (hsub.trans Finset.sdiff_subset) hIU⟩,
                Finset.union_sdiff_cancel_right (Disjoint.mono_left hsub Finset.sdiff_disjoint)⟩
            · intro J₂ hJ₂
              have h2 : I ⊆ J₂ := (Finset.mem_filter.mp hJ₂).2.1
              have heq_u : J₁ ∪ J₂ = U ↔ (J₁ \ I) ∪ (J₂ \ I) = U \ I := by
                constructor
                · intro h; rw [← Finset.union_sdiff_distrib, h]
                · intro h
                  rw [← Finset.union_sdiff_distrib] at h
                  have := congr_arg (fun s => s ∪ I) h
                  simpa [Finset.sdiff_union_of_subset (h1.trans Finset.subset_union_left),
                    Finset.sdiff_union_of_subset hIU] using this
              simp only [heq_u, Finset.card_sdiff_of_subset h1, Finset.card_sdiff_of_subset h2]
        rw [hrew, sum_union_neg_one_pow, Finset.card_sdiff_of_subset hIU]
      rw [hcoeff]
    · simp only [hIU, false_and, ↓reduceIte]
      have hzero : ∑ J₁ : Finset V, ∑ J₂ : Finset V,
            (if J₁ ∪ J₂ = U then indepTruncInd G I J₁ * indepTruncInd G I J₂ else 0) = 0 :=
        Finset.sum_eq_zero fun J₁ _ => Finset.sum_eq_zero fun J₂ _ => by
          split_ifs with hu
          · have hnot : ¬ I ⊆ J₁ := fun h1 => hIU (h1.trans (hu ▸ Finset.subset_union_left))
            simp [indepTruncInd, hnot]
          · rfl
      rw [hzero, zero_mul]
  · simp only [hUind, and_false, ↓reduceIte]
    by_cases hcard : U.card ≤ 2 * t
    · rw [lasserre_zero_on_nonIndep ht hy hcard hUind, mul_zero]
    · have hzero : ∑ J₁ : Finset V, ∑ J₂ : Finset V,
          (if J₁ ∪ J₂ = U then indepTruncInd G I J₁ * indepTruncInd G I J₂ else 0) = 0 :=
        Finset.sum_eq_zero fun J₁ _ => Finset.sum_eq_zero fun J₂ _ => by
          split_ifs with hu
          · have hle : U.card ≤ J₁.card + J₂.card := hu ▸ Finset.card_union_le J₁ J₂
            by_cases h1 : IndependentSets.indepNum G < J₁.card
            · simp [hasDegLE_indepTruncInd G I J₁ h1]
            · simp [hasDegLE_indepTruncInd G I J₂ (by omega)]
          · rfl
      rw [hzero, zero_mul]

/-- **Laurent's (2003) Exact Distribution Extraction at Level `α(G)`:**
for any graph `G` and any `t ≥ max 1 (α(G))`, every feasible `y` for `IsLasserreIndepFeasible G t`
is the exact moment vector `distMoments w` (on all subsets of size `≤ 2 * t`) of a true
probability distribution `w` supported on the independent sets of `G`! -/
theorem is_distMoments_of_lasserre_at_alpha {G : SimpleGraph V} {t : ℕ} {y : Finset V → ℝ}
    (ht : 1 ≤ t) (hα : IndependentSets.indepNum G ≤ t) (hy : IsLasserreIndepFeasible G t y) :
    ∃ w : Finset V → ℝ,
      (∀ A : Finset V, 0 ≤ w A) ∧
      (∑ A : Finset V, w A = 1) ∧
      (∀ A : Finset V, ¬ IsIndepFinset G A → w A = 0) ∧
      (∀ S : Finset V, S.card ≤ 2 * t → y S = distMoments w S) := by
  let w : Finset V → ℝ := fun I =>
    if IsIndepFinset G I then
      momentEval y (boolMul (indepTruncInd G I) (indepTruncInd G I))
    else 0
  have hw_nn : ∀ I : Finset V, 0 ≤ w I := fun I => by
    dsimp only [w]
    split_ifs
    · have h := (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg _).mp hy.2.2 |>.2
        (truncVec (t := t) (indepTruncInd G I))
      have hdeg : HasDegLE t (indepTruncInd G I) := fun S hS =>
        hasDegLE_indepTruncInd G I S (lt_of_le_of_lt hα hS)
      rwa [quadForm_momentMatrix_eq_momentEval, liftTruncPoly_truncVec hdeg] at h
    · exact le_rfl
  have hw_supp : ∀ I : Finset V, ¬ IsIndepFinset G I → w I = 0 := fun I hnot => by
    simp [w, hnot]
  have hw_dist : ∀ S : Finset V, IsIndepFinset G S → distMoments w S = y S := fun S hSind => by
    unfold distMoments
    have hrew : ∑ I : Finset V, (if S ⊆ I then w I else 0) =
        ∑ I : Finset V, ∑ J : Finset V,
          if S ⊆ I ∧ I ⊆ J ∧ IsIndepFinset G J then (-1 : ℝ) ^ (J.card - I.card) * y J else 0 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hSI : S ⊆ I
      · by_cases hIind : IsIndepFinset G I
        · simp only [hSI, w, hIind, ↓reduceIte, true_and,
            momentEval_indepTruncInd_sq ht hα hy I]
        · simp only [hSI, w, hIind, ↓reduceIte, true_and]
          symm
          refine Finset.sum_eq_zero fun J _ => ?_
          split_ifs with h
          · exact absurd (isIndepFinset_subset h.1 h.2) hIind
          · rfl
      · simp [hSI]
    rw [hrew, Finset.sum_comm]
    calc ∑ J : Finset V, ∑ I : Finset V,
            (if S ⊆ I ∧ I ⊆ J ∧ IsIndepFinset G J then (-1 : ℝ) ^ (J.card - I.card) * y J else 0)
        = ∑ J : Finset V,
            (∑ I : Finset V, if S ⊆ I ∧ I ⊆ J then (-1 : ℝ) ^ (I.card - S.card) else 0) *
              (if IsIndepFinset G J then (-1 : ℝ) ^ (J.card - S.card) * y J else 0) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun I _ => ?_
            by_cases hJind : IsIndepFinset G J
            · by_cases h : S ⊆ I ∧ I ⊆ J
              · simp only [h.1, h.2, hJind, and_self, ↓reduceIte]
                have h1 : S.card ≤ I.card := Finset.card_le_card h.1
                have h2 : I.card ≤ J.card := Finset.card_le_card h.2
                have hp : (-1 : ℝ) ^ (I.card - S.card) * (-1 : ℝ) ^ (J.card - S.card) =
                    (-1 : ℝ) ^ (J.card - I.card) := by
                  rw [← pow_add]
                  have : I.card - S.card + (J.card - S.card) =
                      (J.card - I.card) + 2 * (I.card - S.card) := by omega
                  rw [this, pow_add, pow_mul]; norm_num
                calc (-1 : ℝ) ^ (J.card - I.card) * y J
                    = ((-1 : ℝ) ^ (I.card - S.card) * (-1 : ℝ) ^ (J.card - S.card)) * y J := by
                        rw [hp]
                  _ = (-1 : ℝ) ^ (I.card - S.card) * ((-1 : ℝ) ^ (J.card - S.card) * y J) := by
                        ring
              · have h' : ¬ (S ⊆ I ∧ I ⊆ J ∧ IsIndepFinset G J) := fun hx => h ⟨hx.1, hx.2.1⟩
                simp [h, h']
            · simp [hJind]
      _ = y S := by
            simp_rw [sum_interval_neg_one_pow]
            rw [Finset.sum_eq_single S]
            · simp [hSind]
            · intro J _ hJ; simp [Ne.symm hJ]
            · intro h; exact (h (Finset.mem_univ S)).elim
  have hw_sum : ∑ I : Finset V, w I = 1 := by
    have h := hw_dist ∅ (isIndepFinset_empty G)
    rw [hy.1] at h
    simpa [distMoments] using h
  refine ⟨w, hw_nn, hw_sum, hw_supp, fun S hS => ?_⟩
  by_cases hSind : IsIndepFinset G S
  · exact (hw_dist S hSind).symm
  · rw [lasserre_zero_on_nonIndep ht hy hS hSind]
    symm
    exact Finset.sum_eq_zero fun A _ => by
      by_cases hSA : S ⊆ A
      · simp only [hSA, ↓reduceIte]
        exact hw_supp A fun hAind => hSind (isIndepFinset_subset hSA hAind)
      · simp [hSA]

/-- **Laurent's (2003) Exact Convergence Theorem at Level `α(G)`:**
for every finite graph `G` and every level `t ≥ max 1 (α(G))`,
`las(G, t) = α(G)` AND `las_+(G, t) = α(G)`. -/
theorem lasserreIndepOpt_exact_at_alpha (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) (hα : IndependentSets.indepNum G ≤ t) :
    lasserreIndepOpt G t = (IndependentSets.indepNum G : ℝ) := by
  apply le_antisymm _ ((indepNum_le_lasserreNNIndepOpt G ht).trans
    (lasserreNNIndepOpt_le_lasserreIndepOpt G ht))
  refine csSup_le (lasserreIndepOpt_nonempty G t) ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw_nn, hw_sum, hw_supp, hmom⟩ := is_distMoments_of_lasserre_at_alpha ht hα hy
  calc ∑ v : V, y {v}
      = ∑ v : V, distMoments w {v} :=
          Finset.sum_congr rfl fun v _ => hmom {v} (by simpa using (by omega : 1 ≤ 2 * t))
    _ = momentEval (distMoments w) (linObjPoly V) := (momentEval_linObjPoly _).symm
    _ = ∑ A : Finset V, w A * (A.card : ℝ) := by
          rw [momentEval_distMoments]
          exact Finset.sum_congr rfl fun A _ => by rw [boolEval_linObjPoly]
    _ ≤ ∑ A : Finset V, w A * (IndependentSets.indepNum G : ℝ) := by
          refine Finset.sum_le_sum fun A _ => ?_
          by_cases hAind : IsIndepFinset G A
          · exact mul_le_mul_of_nonneg_left
              (by exact_mod_cast isIndepFinset_card_le_indepNum G hAind) (hw_nn A)
          · simp [hw_supp A hAind]
    _ = (IndependentSets.indepNum G : ℝ) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Exact convergence of the nonnegative Lasserre hierarchy at level `t ≥ max 1 (α(G))`. -/
theorem lasserreNNIndepOpt_exact_at_alpha (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) (hα : IndependentSets.indepNum G ≤ t) :
    lasserreNNIndepOpt G t = (IndependentSets.indepNum G : ℝ) :=
  le_antisymm
    ((lasserreNNIndepOpt_le_lasserreIndepOpt G ht).trans
      (le_of_eq (lasserreIndepOpt_exact_at_alpha G ht hα)))
    (indepNum_le_lasserreNNIndepOpt G ht)

/-- **Exact Convergence at Level `max 1 |V|`:** `las(G, max 1 |V|) = α(G)`. -/
theorem lasserreIndepOpt_exact_at_card (G : SimpleGraph V) :
    lasserreIndepOpt G (max 1 (Fintype.card V)) = (IndependentSets.indepNum G : ℝ) := by
  refine lasserreIndepOpt_exact_at_alpha G (le_max_left _ _) ?_
  obtain ⟨I, _, hcard⟩ := IndependentSets.exists_maxIndep G
  exact (hcard ▸ Finset.card_le_univ I).trans (le_max_right _ _)

/-- Exact convergence of `las_+(G, max 1 |V|) = α(G)`. -/
theorem lasserreNNIndepOpt_exact_at_card (G : SimpleGraph V) :
    lasserreNNIndepOpt G (max 1 (Fintype.card V)) = (IndependentSets.indepNum G : ℝ) := by
  refine lasserreNNIndepOpt_exact_at_alpha G (le_max_left _ _) ?_
  obtain ⟨I, _, hcard⟩ := IndependentSets.exists_maxIndep G
  exact (hcard ▸ Finset.card_le_univ I).trans (le_max_right _ _)

/-! ### Strong SOS–Moment Duality at Every Level `t ≥ 1` -/

/-- Independent subsets of `V` of size at most `t` (Slater-feasible index set for strong duality). -/
abbrev IndepSubsets (G : SimpleGraph V) (t : ℕ) :=
  {S : Finset V // S.card ≤ t ∧ IsIndepFinset G S}

/-- **Strong Lasserre SOS–Moment Duality (Lasserre 2001, Laurent 2003):**
for every finite simple graph `G`, every level `t ≥ 1`, and every `c > las(G, t)`, there exists an
exact degree-`2t` Boolean SOS certificate `∑_{i < r} q_i^2` (`HasDegLE t (q_i)`) matching
`c - ∑_v x_v` coefficient-by-coefficient on every independent set `U` (and hence certifying
`c - |A| = ∑_i q_i(1_A)^2` on every independent set `A` of `G` and `las(G, t) ≤ c` by weak duality). -/
theorem lasserre_strong_sos_duality (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t)
    {c : ℝ} (hc : lasserreIndepOpt G t < c) :
    ∃ (r : ℕ) (q : Fin r → BoolPoly V),
      (∀ i : Fin r, HasDegLE t (q i)) ∧
      (∀ U : Finset V, IsIndepFinset G U →
        (c • monomial (∅ : Finset V) - linObjPoly V) U = (∑ i : Fin r, boolMul (q i) (q i)) U) ∧
      (∀ A : Finset V, IsIndepFinset G A →
        c - (A.card : ℝ) = ∑ i : Fin r, (boolEval (q i) A) ^ 2) := by
  let idx := IndepSubsets G t
  let e0 : idx := ⟨∅, Nat.zero_le t, isIndepFinset_empty G⟩
  let ev : V → idx := fun v => ⟨{v}, by simpa using ht, isIndepFinset_singleton G v⟩
  let K : Set (idx × idx → ℝ) := psdTraceOneSet idx
  let Φ : (idx × idx → ℝ) → (idx × idx → ℝ) × ℝ :=
    fun b => (b, (∑ v : V, b (e0, ev v)) - c * b (e0, e0))
  have hΦ_cont : Continuous Φ :=
    continuous_id.prodMk
      ((continuous_finsetSum _ fun v _ => continuous_apply (e0, ev v)).sub
        (continuous_const.mul (continuous_apply (e0, e0))))
  have hC_comp : IsCompact (Φ '' K) := (isCompact_psdTraceOneSet idx).image hΦ_cont
  have hC_conv : Convex ℝ (Φ '' K) := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ α β hα hβ hαβ
    refine ⟨α • b₁ + β • b₂, convex_psdTraceOneSet idx hb₁ hb₂ hα hβ hαβ, ?_⟩
    apply Prod.ext
    · rfl
    · simp only [Φ, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hs : ∑ v : V, (α * b₁ (e0, ev v) + β * b₂ (e0, ev v)) =
          α * (∑ v : V, b₁ (e0, ev v)) + β * (∑ v : V, b₂ (e0, ev v)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hs]; ring
  let D : Set ((idx × idx → ℝ) × ℝ) :=
    {z | (∀ I J I' J' : idx, I.1 ∪ J.1 = I'.1 ∪ J'.1 → z.1 (I, J) = z.1 (I', J')) ∧
         (∀ I J : idx, ¬ IsIndepFinset G (I.1 ∪ J.1) → z.1 (I, J) = 0) ∧
         0 ≤ z.2}
  have hD_closed : IsClosed D := by
    have h1 : IsClosed {z : (idx × idx → ℝ) × ℝ |
        ∀ I J I' J' : idx, I.1 ∪ J.1 = I'.1 ∪ J'.1 → z.1 (I, J) = z.1 (I', J')} := by
      have : {z : (idx × idx → ℝ) × ℝ |
          ∀ I J I' J' : idx, I.1 ∪ J.1 = I'.1 ∪ J'.1 → z.1 (I, J) = z.1 (I', J')} =
          ⋂ p : (idx × idx) × (idx × idx),
            {z | p.1.1.1 ∪ p.1.2.1 = p.2.1.1 ∪ p.2.2.1 → z.1 p.1 = z.1 p.2} := by
        ext z; simp [Prod.forall]
      rw [this]
      refine isClosed_iInter fun p => ?_
      by_cases h : p.1.1.1 ∪ p.1.2.1 = p.2.1.1 ∪ p.2.2.1
      · simpa [h] using isClosed_eq ((continuous_apply p.1).comp continuous_fst)
          ((continuous_apply p.2).comp continuous_fst)
      · simp [h]
    have h2 : IsClosed {z : (idx × idx → ℝ) × ℝ |
        ∀ I J : idx, ¬ IsIndepFinset G (I.1 ∪ J.1) → z.1 (I, J) = 0} := by
      have : {z : (idx × idx → ℝ) × ℝ |
          ∀ I J : idx, ¬ IsIndepFinset G (I.1 ∪ J.1) → z.1 (I, J) = 0} =
          ⋂ p : idx × idx, {z | ¬ IsIndepFinset G (p.1.1 ∪ p.2.1) → z.1 p = 0} := by
        ext z; simp [Prod.forall]
      rw [this]
      refine isClosed_iInter fun p => ?_
      by_cases h : ¬ IsIndepFinset G (p.1.1 ∪ p.2.1)
      · simpa [h] using isClosed_eq ((continuous_apply p).comp continuous_fst) continuous_const
      · simp [h]
    have h3 : IsClosed {z : (idx × idx → ℝ) × ℝ | 0 ≤ z.2} :=
      isClosed_le continuous_const continuous_snd
    exact h1.inter (h2.inter h3)
  have hD_conv : Convex ℝ D := by
    intro z₁ hz₁ z₂ hz₂ α β hα hβ _
    refine ⟨fun I J I' J' heq => by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hz₁.1 I J I' J' heq, hz₂.1 I J I' J' heq],
      fun I J hnot => by simp [hz₁.2.1 I J hnot, hz₂.2.1 I J hnot],
      by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [hz₁.2.2, hz₂.2.2]⟩
  have hdisj : Disjoint (Φ '' K) D := by
    rw [Set.disjoint_left]
    rintro _ ⟨b, hbK, rfl⟩ ⟨hhank, hni, hge0⟩
    have hb0_nn : 0 ≤ (flatToMat b) e0 e0 := LovaszTheta.posSemidef_diag_nonneg hbK.1 e0
    by_cases hb0 : b (e0, e0) = 0
    · have htr0 : (flatToMat b).trace = 0 := by
        refine Finset.sum_eq_zero fun I _ => ?_
        have hrow := entry_eq_zero_of_diag_eq_zero hbK.1 (show (flatToMat b) e0 e0 = 0 from hb0) I
        have heq := hhank e0 I I I (by simp [e0])
        exact heq.symm.trans hrow
      linarith [hbK.2]
    · have hb0_pos : 0 < b (e0, e0) := lt_of_le_of_ne hb0_nn (Ne.symm hb0)
      let y : Finset V → ℝ := fun S =>
        if h : ∃ p : idx × idx, p.1.1 ∪ p.2.1 = S then
          (b (e0, e0))⁻¹ * b (Classical.choose h)
        else 0
      have hy_val : ∀ I J : idx, y (I.1 ∪ J.1) = (b (e0, e0))⁻¹ * b (I, J) := fun I J => by
        have hex : ∃ p : idx × idx, p.1.1 ∪ p.2.1 = I.1 ∪ J.1 := ⟨(I, J), rfl⟩
        simp only [y, hex, ↓reduceDIte]
        congr 1
        exact hhank (Classical.choose hex).1 (Classical.choose hex).2 I J (Classical.choose_spec hex)
      have hy_feas : IsLasserreIndepFeasible G t y := by
        refine ⟨?_, ?_, ?_⟩
        · have h := hy_val e0 e0
          simpa [e0, inv_mul_cancel₀ (ne_of_gt hb0_pos)] using h
        · intro u v hadj
          let eu : idx := ev u
          let ev' : idx := ev v
          have huveq : eu.1 ∪ ev'.1 = ({u, v} : Finset V) := by ext x; simp [eu, ev', ev]
          have hnot : ¬ IsIndepFinset G (eu.1 ∪ ev'.1) := fun hi =>
            hi u (by simp [eu, ev]) v (by simp [ev', ev]) hadj
          dsimp only [Φ] at hni
          rw [← huveq, hy_val eu ev', hni eu ev' hnot, mul_zero]
        · rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
          refine ⟨momentMatrix_isHermitian t y, fun x => ?_⟩
          let x' : idx → ℝ := fun I => x ⟨I.1, I.2.1⟩
          have hrew : x ⬝ᵥ (momentMatrix t y *ᵥ x) =
              (b (e0, e0))⁻¹ * (x' ⬝ᵥ (flatToMat b *ᵥ x')) := by
            simp only [dotProduct, Matrix.mulVec, momentMatrix, flatToMat, Matrix.of_apply,
              Finset.mul_sum]
            have hzero_row : ∀ I J : TruncSubsets V t,
                ¬ (IsIndepFinset G I.1 ∧ IsIndepFinset G J.1) → y (I.1 ∪ J.1) = 0 := by
              intro I J hnot
              dsimp only [y]
              split_ifs with hex
              · have hni_u : ¬ IsIndepFinset G ((Classical.choose hex).1.1 ∪
                    (Classical.choose hex).2.1) := by
                  rw [Classical.choose_spec hex]
                  intro hu
                  exact hnot ⟨isIndepFinset_subset Finset.subset_union_left hu,
                    isIndepFinset_subset Finset.subset_union_right hu⟩
                dsimp only [Φ] at hni
                rw [hni _ _ hni_u, mul_zero]
              · rfl
            have hdrop : ∑ I : TruncSubsets V t, ∑ J : TruncSubsets V t,
                  x I * (y (I.1 ∪ J.1) * x J) =
                ∑ I : idx, ∑ J : idx, x' I * (y (I.1 ∪ J.1) * x' J) := by
              rw [← Finset.sum_subset (Finset.subset_univ
                (Finset.univ.filter fun I : TruncSubsets V t => IsIndepFinset G I.1))]
              · refine Finset.sum_bij (fun I hI => ⟨I.1, I.2, (Finset.mem_filter.mp hI).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Subtype.ext (congr_arg (fun s : idx => s.1) h))
                  (fun I _ => ⟨⟨I.1, I.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.2.2⟩,
                    Subtype.ext rfl⟩)
                  (fun I hI => by
                    rw [← Finset.sum_subset (Finset.subset_univ
                      (Finset.univ.filter fun J : TruncSubsets V t => IsIndepFinset G J.1))]
                    · exact Finset.sum_bij (fun J hJ => ⟨J.1, J.2, (Finset.mem_filter.mp hJ).2⟩)
                        (fun _ _ => Finset.mem_univ _)
                        (fun _ _ _ _ h => Subtype.ext (congr_arg (fun s : idx => s.1) h))
                        (fun J _ => ⟨⟨J.1, J.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2.2⟩,
                          Subtype.ext rfl⟩)
                        (fun _ _ => rfl)
                    · intro J _ hJ
                      have hniJ : ¬ IsIndepFinset G J.1 := by simpa using hJ
                      simp [hzero_row I J (fun h => hniJ h.2)])
              · intro I _ hI
                have hniI : ¬ IsIndepFinset G I.1 := by simpa using hI
                exact Finset.sum_eq_zero fun J _ => by simp [hzero_row I J (fun h => hniI h.1)]
            calc ∑ I : TruncSubsets V t, ∑ J : TruncSubsets V t, x I * (y (I.1 ∪ J.1) * x J)
                = ∑ I : idx, ∑ J : idx, x' I * (y (I.1 ∪ J.1) * x' J) := hdrop
              _ = ∑ I : idx, ∑ J : idx, (b (e0, e0))⁻¹ * (x' I * (b (I, J) * x' J)) :=
                    Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by
                      rw [hy_val I J]; ring
          rw [hrew]
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hb0_pos))
            ((LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg _).mp hbK.1 |>.2 x')
      have hobj_le : ∑ v : V, y {v} ≤ lasserreIndepOpt G t :=
        le_csSup (lasserreIndepOpt_bddAbove G ht) ⟨y, hy_feas, rfl⟩
      have hsum_eq : ∑ v : V, y {v} = (b (e0, e0))⁻¹ * ∑ v : V, b (e0, ev v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        have := hy_val e0 (ev v)
        simpa [e0, ev] using this
      rw [hsum_eq] at hobj_le
      dsimp only [Φ] at hge0
      have hlt_mul := mul_lt_mul_of_pos_left (lt_of_le_of_lt hobj_le hc) hb0_pos
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb0_pos), one_mul] at hlt_mul
      linarith
  obtain ⟨f, u, v, hfC, huv, hfD⟩ :=
    geometric_hahn_banach_compact_closed hC_conv hC_comp hD_conv hD_closed hdisj
  have hv_neg : v < 0 := by
    have h0 : ((0 : idx × idx → ℝ), (0 : ℝ)) ∈ D :=
      ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, le_rfl⟩
    have := hfD _ h0; change v < f 0 at this; rw [map_zero] at this; linarith
  have hu_neg : u < 0 := lt_trans huv hv_neg
  let Y : idx → idx → ℝ := fun I J => f (Pi.single (I, J) 1, 0)
  let β : ℝ := f (0, 1)
  have hf_decomp : ∀ z : (idx × idx → ℝ) × ℝ,
      f z = (∑ p : idx × idx, Y p.1 p.2 * z.1 p) + β * z.2 := by
    intro ⟨z1, z2⟩
    have hz : (z1, z2) =
        (∑ p : idx × idx, z1 p • (Pi.single p (1 : ℝ), (0 : ℝ))) +
          z2 • ((0 : idx × idx → ℝ), (1 : ℝ)) := by
      apply Prod.ext
      · ext q
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Finset.sum_apply, Pi.single_apply,
          mul_ite, mul_one]
        rw [Finset.sum_eq_single q]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ q)).elim
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, mul_zero,
          Finset.sum_const_zero, zero_add, mul_one]
    conv_lhs => rw [hz]
    rw [map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    congr 1
    · exact Finset.sum_congr rfl fun p _ => by dsimp only [Y]; ring
    · dsimp only [β]; ring
  -- Since the linear part of `D` is a subspace, `f(z, 0) = 0` for every Hankel-consistent `z`.
  have hY_sum_zero : ∀ U : Finset V, IsIndepFinset G U →
      ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y I J else 0) = 0 := by
    intro U hUind
    let zU : idx × idx → ℝ := fun p => if p.1.1 ∪ p.2.1 = U then 1 else 0
    have hmem : ∀ s : ℝ, (s • zU, (0 : ℝ)) ∈ D := fun s =>
      ⟨fun I J I' J' heq => by simp [zU, heq],
       fun I J hnot => by
         have hne : I.1 ∪ J.1 ≠ U := fun heq => hnot (heq ▸ hUind)
         simp [zU, hne],
       le_rfl⟩
    have hf_val : ∀ s : ℝ, f (s • zU, 0) =
        s * ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y I J else 0) := fun s => by
      rw [hf_decomp, mul_zero, add_zero, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => by simp only [zU, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    by_contra hne
    set S := ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y I J else 0)
    have hbad := hfD _ (hmem ((v - 1) / S))
    rw [hf_val, div_mul_cancel₀ _ hne] at hbad
    linarith
  -- Slater point: uniform distribution over all independent sets of `G`.
  let indepAll : Finset (Finset V) := Finset.univ.filter (fun A : Finset V => IsIndepFinset G A)
  have hindep_ne : indepAll.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isIndepFinset_empty G⟩⟩
  have hindep_pos : (0 : ℝ) < (indepAll.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hindep_ne)
  let w0 : Finset V → ℝ := fun A => if A ∈ indepAll then (indepAll.card : ℝ)⁻¹ else 0
  have hw0_nn : ∀ A, 0 ≤ w0 A := fun A => by
    dsimp only [w0]; split_ifs
    · exact inv_nonneg.mpr (le_of_lt hindep_pos)
    · exact le_rfl
  have hw0_sum : ∑ A : Finset V, w0 A = 1 := by
    simp only [w0, ← Finset.sum_filter, show Finset.univ.filter (fun A => A ∈ indepAll) = indepAll by
      ext A; simp, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hindep_pos)
  have hw0_supp : ∀ A, ¬ IsIndepFinset G A → w0 A = 0 := fun A hnot => by
    have : A ∉ indepAll := fun h => hnot (Finset.mem_filter.mp h).2
    simp [w0, this]
  let y0 := distMoments w0
  have hy0_feas : IsLasserreIndepFeasible G t y0 :=
    (true_dist_lasserre_feasible G t hw0_nn hw0_sum hw0_supp).1
  let b0_raw : idx × idx → ℝ := fun p => y0 (p.1.1 ∪ p.2.1)
  have htr0_pos : 0 < (flatToMat b0_raw).trace := by
    have hge : (flatToMat b0_raw) e0 e0 ≤ (flatToMat b0_raw).trace :=
      Finset.single_le_sum (fun I _ => LovaszTheta.posSemidef_diag_nonneg
        (posSemidef_submatrix hy0_feas.2.2 (fun I : idx => ⟨I.1, I.2.1⟩)) I) (Finset.mem_univ e0)
    have h1 : (flatToMat b0_raw) e0 e0 = 1 := by simp [flatToMat, b0_raw, e0, y0, distMoments_empty hw0_sum]
    linarith
  let b0 : idx × idx → ℝ := (flatToMat b0_raw).trace⁻¹ • b0_raw
  have hb0K : b0 ∈ K := by
    have hmat : flatToMat b0 = (flatToMat b0_raw).trace⁻¹ • flatToMat b0_raw := by
      ext I J; simp [flatToMat, b0]
    refine ⟨?_, ?_⟩
    · rw [hmat]
      exact LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt htr0_pos))
        (posSemidef_submatrix hy0_feas.2.2 (fun I : idx => ⟨I.1, I.2.1⟩))
    · rw [hmat, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ (ne_of_gt htr0_pos)]
  have hfb0_lin : f (b0, 0) = 0 := by
    rw [hf_decomp, mul_zero, add_zero, Fintype.sum_prod_type]
    have hpart : ∑ I : idx, ∑ J : idx, Y I J * b0 (I, J) =
        ∑ U ∈ indepAll, (flatToMat b0_raw).trace⁻¹ * y0 U *
          ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y I J else 0) := by
      have hterm : ∀ I J : idx, Y I J * b0 (I, J) =
          ∑ U ∈ indepAll, if I.1 ∪ J.1 = U then
            (flatToMat b0_raw).trace⁻¹ * y0 U * Y I J else 0 := fun I J => by
        by_cases hUind : IsIndepFinset G (I.1 ∪ J.1)
        · rw [Finset.sum_eq_single (I.1 ∪ J.1)]
          · simp [b0, b0_raw]; ring
          · intro U _ hU; simp [Ne.symm hU]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUind⟩) h
        · have hyz : y0 (I.1 ∪ J.1) = 0 :=
            Finset.sum_eq_zero fun A _ => by
              by_cases hsub : I.1 ∪ J.1 ⊆ A
              · simp [hsub, hw0_supp A (fun hA => hUind (isIndepFinset_subset hsub hA))]
              · simp [hsub]
          have h0 : b0 (I, J) = 0 := by simp [b0, b0_raw, hyz]
          rw [h0, mul_zero]
          symm
          refine Finset.sum_eq_zero fun U hU => ?_
          have hne : I.1 ∪ J.1 ≠ U := fun heq => hUind (heq ▸ (Finset.mem_filter.mp hU).2)
          simp [hne]
      simp_rw [hterm]
      calc ∑ I : idx, ∑ J : idx, ∑ U ∈ indepAll,
              (if I.1 ∪ J.1 = U then (flatToMat b0_raw).trace⁻¹ * y0 U * Y I J else 0)
          = ∑ U ∈ indepAll, ∑ I : idx, ∑ J : idx,
              (if I.1 ∪ J.1 = U then (flatToMat b0_raw).trace⁻¹ * y0 U * Y I J else 0) := by
              calc _ = ∑ I : idx, ∑ U ∈ indepAll, ∑ J : idx, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ U ∈ indepAll, ∑ I : idx, ∑ J : idx, _ := Finset.sum_comm
        _ = ∑ U ∈ indepAll, (flatToMat b0_raw).trace⁻¹ * y0 U *
              ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y I J else 0) := by
              refine Finset.sum_congr rfl fun U _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun I _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
    rw [hpart]
    exact Finset.sum_eq_zero fun U hU => by
      rw [hY_sum_zero U (Finset.mem_filter.mp hU).2, mul_zero]
  have hβ_pos : 0 < β := by
    have hfb0 := hfC _ ⟨b0, hb0K, rfl⟩
    have hsplit : f (Φ b0) = f (b0, 0) + β * ((∑ v : V, b0 (e0, ev v)) - c * b0 (e0, e0)) := by
      rw [hf_decomp, hf_decomp]; simp [Φ]
    rw [hsplit, hfb0_lin, zero_add] at hfb0
    have hobj0 : ∑ v : V, y0 {v} ≤ lasserreIndepOpt G t :=
      le_csSup (lasserreIndepOpt_bddAbove G ht) ⟨y0, hy0_feas, rfl⟩
    have hneg_snd : (∑ v : V, b0 (e0, ev v)) - c * b0 (e0, e0) < 0 := by
      have heq : (∑ v : V, b0 (e0, ev v)) - c * b0 (e0, e0) =
          (flatToMat b0_raw).trace⁻¹ * ((∑ v : V, y0 {v}) - c) := by
        simp only [b0, b0_raw, Pi.smul_apply, smul_eq_mul, e0, ev, Finset.empty_union,
          y0, distMoments_empty hw0_sum]
        rw [← Finset.mul_sum]; ring
      rw [heq]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr htr0_pos) (by linarith)
    nlinarith
  -- Construct the dual PSD Gram matrix `Q` on `idx = IndepSubsets G t`.
  let Omat : Matrix idx idx ℝ := Matrix.of fun I J =>
    (if I = e0 ∧ J = e0 then c else 0) -
    ∑ v : V, (if (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0) then (1 / 2 : ℝ) else 0)
  let W : Matrix idx idx ℝ := Matrix.of fun I J => (Y I J + Y J I) / 2
  let Q : Matrix idx idx ℝ := Omat - β⁻¹ • W
  have hQ_herm : Q.IsHermitian := by
    ext I J
    simp only [Q, Omat, W, Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    congr 1
    · congr 1
      · by_cases h : I = e0 ∧ J = e0
        · simp [h.1, h.2]
        · have h' : ¬ (J = e0 ∧ I = e0) := fun hx => h ⟨hx.2, hx.1⟩
          simp [h, h']
      · refine Finset.sum_congr rfl fun v _ => by simp [or_comm, and_comm]
    · ring
  have hQ_psd : Q.PosSemidef := by
    rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
    refine ⟨hQ_herm, fun x => ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxx_pos : 0 < x ⬝ᵥ x := (SpectralGap.dotProduct_self_pos_iff x).mpr hx0
      let bx : idx × idx → ℝ := fun p => (x ⬝ᵥ x)⁻¹ * (x p.1 * x p.2)
      have hbx_mat : flatToMat bx = (x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x := by
        ext I J; simp [flatToMat, bx, Matrix.vecMulVec_apply]
      have hbxK : bx ∈ K := by
        refine ⟨hbx_mat ▸ LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt hxx_pos))
          (LovaszTheta.posSemidef_vecMulVec x), ?_⟩
        rw [hbx_mat, Matrix.trace_smul, smul_eq_mul]
        have htr : (Matrix.vecMulVec x x).trace = x ⬝ᵥ x := rfl
        rw [htr, inv_mul_cancel₀ (ne_of_gt hxx_pos)]
      have hfbx := hfC _ ⟨bx, hbxK, rfl⟩
      rw [hf_decomp] at hfbx
      have hW_eq : ∑ p : idx × idx, Y p.1 p.2 * bx p =
          (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (W *ᵥ x)) := by
        rw [Fintype.sum_prod_type]
        have hswap : ∑ I : idx, ∑ J : idx, Y I J * bx (I, J) =
            ∑ I : idx, ∑ J : idx, Y J I * bx (I, J) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by
            simp [bx, mul_comm]
        have hsum : ∑ I : idx, ∑ J : idx, W I J * bx (I, J) =
            ∑ I : idx, ∑ J : idx, Y I J * bx (I, J) := by
          have h2 : 2 * ∑ I : idx, ∑ J : idx, W I J * bx (I, J) =
              (∑ I : idx, ∑ J : idx, Y I J * bx (I, J)) +
              (∑ I : idx, ∑ J : idx, Y J I * bx (I, J)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun J _ => by dsimp only [W, Matrix.of_apply]; ring
          linarith
        rw [← hsum]
        simp only [bx, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
      have hO_eq : c * bx (e0, e0) - ∑ v : V, bx (e0, ev v) =
          (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (Omat *ᵥ x)) := by
        have h1 : x ⬝ᵥ (Omat *ᵥ x) = c * (x e0 * x e0) - ∑ v : V, x e0 * x (ev v) := by
          simp only [Omat, dotProduct, Matrix.mulVec, Matrix.of_apply]
          have hsplit : ∑ I : idx, x I * ∑ J : idx,
                ((if I = e0 ∧ J = e0 then c else 0) -
                 ∑ v : V, if (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0) then (1 / 2 : ℝ) else 0) * x J =
              (∑ I : idx, ∑ J : idx, if I = e0 ∧ J = e0 then c * (x I * x J) else 0) -
              ∑ v : V, ∑ I : idx, ∑ J : idx,
                if (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0) then (1 / 2 : ℝ) * (x I * x J) else 0 := by
            calc ∑ I : idx, x I * ∑ J : idx,
                  ((if I = e0 ∧ J = e0 then c else 0) -
                   ∑ v : V, if (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0) then (1 / 2 : ℝ) else 0) * x J
                = ∑ I : idx, ∑ J : idx,
                    ((if I = e0 ∧ J = e0 then c * (x I * x J) else 0) -
                     ∑ v : V, if (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0) then (1 / 2 : ℝ) * (x I * x J) else 0) := by
                    refine Finset.sum_congr rfl fun I _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun J _ => ?_
                    rw [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
                    congr 1
                    · split_ifs <;> ring
                    · exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              _ = (∑ I : idx, ∑ J : idx, if I = e0 ∧ J = e0 then c * (x I * x J) else 0) -
                  ∑ I : idx, ∑ J : idx, ∑ v : V,
                    if (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0) then (1 / 2 : ℝ) * (x I * x J) else 0 := by
                    simp_rw [Finset.sum_sub_distrib]
              _ = _ := by
                    congr 1
                    calc ∑ I : idx, ∑ J : idx, ∑ v : V, _
                        = ∑ I : idx, ∑ v : V, ∑ J : idx, _ :=
                            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                      _ = ∑ v : V, ∑ I : idx, ∑ J : idx, _ := Finset.sum_comm
          rw [hsplit]
          congr 1
          · rw [Finset.sum_eq_single e0]
            · rw [Finset.sum_eq_single e0]
              · simp
              · intro J _ hJ; simp [hJ]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro I _ hI; exact Finset.sum_eq_zero fun J _ => by simp [hI]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · refine Finset.sum_congr rfl fun v _ => ?_
            have hne_ev : e0 ≠ ev v := fun h => by
              have := congr_arg (fun s : idx => s.1.card) h
              simp [e0, ev] at this
            have heq_ite : ∀ I J : idx,
                (if (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0) then (1 / 2 : ℝ) * (x I * x J) else 0) =
                (if I = e0 ∧ J = ev v then (1 / 2 : ℝ) * (x I * x J) else 0) +
                (if I = ev v ∧ J = e0 then (1 / 2 : ℝ) * (x I * x J) else 0) := fun I J => by
              by_cases h1 : I = e0 ∧ J = ev v
              · have h2 : ¬ (I = ev v ∧ J = e0) := fun hx => hne_ev (h1.1.symm.trans hx.1)
                rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
              · by_cases h2 : I = ev v ∧ J = e0
                · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
                · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2, add_zero]
            simp_rw [heq_ite, Finset.sum_add_distrib]
            have hA : ∑ I : idx, ∑ J : idx,
                (if I = e0 ∧ J = ev v then (1 / 2 : ℝ) * (x I * x J) else 0) =
                (1 / 2 : ℝ) * (x e0 * x (ev v)) := by
              rw [Finset.sum_eq_single e0]
              · rw [Finset.sum_eq_single (ev v)]
                · simp
                · intro J _ hJ; simp [hJ]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro I _ hI; exact Finset.sum_eq_zero fun J _ => by simp [hI]
              · intro h; exact (h (Finset.mem_univ _)).elim
            have hB : ∑ I : idx, ∑ J : idx,
                (if I = ev v ∧ J = e0 then (1 / 2 : ℝ) * (x I * x J) else 0) =
                (1 / 2 : ℝ) * (x (ev v) * x e0) := by
              rw [Finset.sum_eq_single (ev v)]
              · rw [Finset.sum_eq_single e0]
                · simp
                · intro J _ hJ; simp [hJ]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro I _ hI; exact Finset.sum_eq_zero fun J _ => by simp [hI]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [hA, hB]; ring
        rw [h1]; simp only [bx, ← Finset.mul_sum]; ring
      have hQ_eval : x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Omat *ᵥ x) - β⁻¹ * (x ⬝ᵥ (W *ᵥ x)) := by
        simp [Q, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      dsimp only [Φ] at hfbx
      have hneg : β * (x ⬝ᵥ x)⁻¹ * (-(x ⬝ᵥ (Q *ᵥ x))) < 0 := by
        have heq : β * (x ⬝ᵥ x)⁻¹ * (-(x ⬝ᵥ (Q *ᵥ x))) =
            (∑ p : idx × idx, Y p.1 p.2 * bx p) +
              β * ((∑ v : V, bx (e0, ev v)) - c * bx (e0, e0)) := by
          rw [hW_eq, hQ_eval]
          have hO' : (∑ v : V, bx (e0, ev v)) - c * bx (e0, e0) =
              -((x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (Omat *ᵥ x))) := by linarith [hO_eq]
          rw [hO']
          field_simp [ne_of_gt hβ_pos]
          ring
        linarith
      have hpos : 0 < β * (x ⬝ᵥ x)⁻¹ := mul_pos hβ_pos (inv_pos.mpr hxx_pos)
      nlinarith
  -- Extract exact Gram vectors of `Q` and lift them to degree-`≤ t` `BoolPoly V` polynomials.
  obtain ⟨w, hw⟩ := LovaszTheta.exists_gram_of_posSemidef hQ_psd
  let r := Fintype.card idx
  let q : Fin r → BoolPoly V := fun k S =>
    if h : S.card ≤ t ∧ IsIndepFinset G S then w ⟨S, h⟩ k else 0
  have hq_deg : ∀ k : Fin r, HasDegLE t (q k) := fun k S hS => by
    simp [q, not_le_of_gt hS]
  have hcoeff_eq : ∀ U : Finset V, IsIndepFinset G U →
      (c • monomial (∅ : Finset V) - linObjPoly V) U = (∑ k : Fin r, boolMul (q k) (q k)) U := by
    intro U hUind
    have hrhs : (∑ k : Fin r, boolMul (q k) (q k)) U =
        ∑ I : idx, ∑ J : idx, if I.1 ∪ J.1 = U then Q I J else 0 := by
      have hsum : (∑ k : Fin r, boolMul (q k) (q k)) U =
          ∑ k : Fin r, ∑ S : Finset V, ∑ T : Finset V,
            if S ∪ T = U then q k S * q k T else 0 := by
        simp [boolMul, Finset.sum_apply]
      rw [hsum]
      have hswap : ∑ k : Fin r, ∑ S : Finset V, ∑ T : Finset V,
            (if S ∪ T = U then q k S * q k T else 0) =
          ∑ S : Finset V, ∑ T : Finset V,
            if S ∪ T = U then ∑ k : Fin r, q k S * q k T else 0 := by
        calc _ = ∑ S : Finset V, ∑ k : Fin r, ∑ T : Finset V, _ := Finset.sum_comm
          _ = ∑ S : Finset V, ∑ T : Finset V, ∑ k : Fin r, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                split_ifs <;> simp
      rw [hswap]
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun S : Finset V => S.card ≤ t ∧ IsIndepFinset G S))]
      · refine Finset.sum_bij (fun S hS => ⟨S, (Finset.mem_filter.mp hS).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congr_arg Subtype.val h)
          (fun I _ => ⟨I.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.2⟩, rfl⟩)
          (fun S hS => ?_)
        have hS' : S.card ≤ t ∧ IsIndepFinset G S := (Finset.mem_filter.mp hS).2
        rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun T : Finset V => T.card ≤ t ∧ IsIndepFinset G T))]
        · refine Finset.sum_bij (fun T hT => ⟨T, (Finset.mem_filter.mp hT).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congr_arg Subtype.val h)
            (fun J _ => ⟨J.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩, rfl⟩)
            (fun T hT => ?_)
          have hT' : T.card ≤ t ∧ IsIndepFinset G T := (Finset.mem_filter.mp hT).2
          split_ifs
          · simp only [q, hS', hT']
            exact (hw ⟨S, hS'⟩ ⟨T, hT'⟩).symm
          · rfl
        · intro T _ hT
          have hnotT : ¬ (T.card ≤ t ∧ IsIndepFinset G T) := by simpa using hT
          simp [q, hnotT]
      · intro S _ hS
        have hnotS : ¬ (S.card ≤ t ∧ IsIndepFinset G S) := by simpa using hS
        exact Finset.sum_eq_zero fun T _ => by simp [q, hnotS]
    rw [hrhs]
    have hW_van : ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then W I J else 0) = 0 := by
      have h1 := hY_sum_zero U hUind
      have h2 : ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y J I else 0) = 0 := by
        rw [Finset.sum_comm]
        convert h1 using 1
        exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by
          rw [Finset.union_comm]
      have h3 : 2 * ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then W I J else 0) =
          (∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y I J else 0)) +
          (∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Y J I else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun J _ => by dsimp only [W, Matrix.of_apply]; split_ifs <;> ring
      linarith
    have hQ_sum : ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Q I J else 0) =
        ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Omat I J else 0) := by
      have : ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Q I J else 0) =
          (∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Omat I J else 0)) -
          β⁻¹ * ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then W I J else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun J _ => by
          simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring
      rw [this, hW_van, mul_zero, sub_zero]
    rw [hQ_sum]
    have hO_sum : ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Omat I J else 0) =
        (if U = ∅ then c else 0) - ∑ v : V, (if U = {v} then (1 : ℝ) else 0) := by
      have hsub : ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Omat I J else 0) =
          (∑ I : idx, ∑ J : idx, if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = e0 then c else 0) -
          ∑ v : V, ∑ I : idx, ∑ J : idx,
            if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0)) then (1 / 2 : ℝ) else 0 := by
        have hstep1 : ∀ I J : idx,
            (if I.1 ∪ J.1 = U then Omat I J else 0) =
              (if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = e0 then c else 0) -
              ∑ v : V, if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                then (1 / 2 : ℝ) else 0 := fun I J => by
          dsimp only [Omat, Matrix.of_apply]
          by_cases hu : I.1 ∪ J.1 = U
          · rw [ite_eq_left hu]
            congr 1
            · by_cases h0 : I = e0 ∧ J = e0
              · rw [ite_eq_left h0, ite_eq_left ⟨hu, h0⟩]
              · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.2)]
            · refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hv : (I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0)
              · rw [ite_eq_left hv, ite_eq_left ⟨hu, hv⟩]
              · rw [ite_eq_right hv, ite_eq_right (fun h => hv h.2)]
          · rw [ite_eq_right hu, ite_eq_right (fun h => hu h.1)]
            rw [Finset.sum_eq_zero fun v _ => ite_eq_right (fun h => hu h.1), sub_zero]
        have hstep2 : ∑ I : idx, ∑ J : idx,
            ((if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = e0 then c else 0) -
              ∑ v : V, if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                then (1 / 2 : ℝ) else 0) =
            (∑ I : idx, ∑ J : idx, if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = e0 then c else 0) -
            ∑ I : idx, ∑ J : idx, ∑ v : V,
              if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                then (1 / 2 : ℝ) else 0 := by
          simp_rw [Finset.sum_sub_distrib]
        have hstep3 : ∑ I : idx, ∑ J : idx, ∑ v : V,
            (if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
              then (1 / 2 : ℝ) else 0) =
            ∑ v : V, ∑ I : idx, ∑ J : idx,
              if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                then (1 / 2 : ℝ) else 0 := by
          calc ∑ I : idx, ∑ J : idx, ∑ v : V,
                (if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                  then (1 / 2 : ℝ) else 0)
              = ∑ I : idx, ∑ v : V, ∑ J : idx,
                  (if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                    then (1 / 2 : ℝ) else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ v : V, ∑ I : idx, ∑ J : idx,
                  (if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                    then (1 / 2 : ℝ) else 0) := Finset.sum_comm
        calc ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U then Omat I J else 0)
            = ∑ I : idx, ∑ J : idx,
                ((if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = e0 then c else 0) -
                  ∑ v : V, if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
                    then (1 / 2 : ℝ) else 0) :=
                Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => hstep1 I J
          _ = _ := by rw [hstep2, hstep3]
      have hterm0 : ∑ I : idx, ∑ J : idx, (if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = e0 then c else 0) =
          if U = ∅ then c else 0 := by
        rw [Finset.sum_eq_single e0]
        · rw [Finset.sum_eq_single e0]
          · have heu : e0.1 ∪ e0.1 = (∅ : Finset V) := Finset.empty_union ∅
            by_cases hU0 : U = ∅
            · rw [ite_eq_left ⟨heu.trans hU0.symm, rfl, rfl⟩, ite_eq_left hU0]
            · rw [ite_eq_right (fun h => hU0 (h.1.symm.trans heu)), ite_eq_right hU0]
          · intro J _ hJ; exact ite_eq_right (fun h => hJ h.2.2)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro I _ hI; exact Finset.sum_eq_zero fun J _ => ite_eq_right (fun h => hI h.2.1)
        · intro h; exact (h (Finset.mem_univ _)).elim
      have htermv : ∀ v : V, ∑ I : idx, ∑ J : idx,
          (if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0)) then (1 / 2 : ℝ) else 0) =
          if U = {v} then (1 : ℝ) else 0 := fun v => by
        have hne_ev : e0 ≠ ev v := fun h => by
          have := congr_arg (fun s : idx => s.1.card) h
          simp [e0, ev] at this
        have heq_ite : ∀ I J : idx,
            (if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0)) then (1 / 2 : ℝ) else 0) =
            (if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = ev v then (1 / 2 : ℝ) else 0) +
            (if I.1 ∪ J.1 = U ∧ I = ev v ∧ J = e0 then (1 / 2 : ℝ) else 0) := fun I J => by
          by_cases hU : I.1 ∪ J.1 = U
          · by_cases h1 : I = e0 ∧ J = ev v
            · have h2 : ¬ (I = ev v ∧ J = e0) := fun hx => hne_ev (h1.1.symm.trans hx.1)
              rw [ite_eq_left ⟨hU, Or.inl h1⟩, ite_eq_left ⟨hU, h1⟩,
                ite_eq_right (fun hx => h2 hx.2), add_zero]
            · by_cases h2 : I = ev v ∧ J = e0
              · rw [ite_eq_left ⟨hU, Or.inr h2⟩, ite_eq_right (fun hx => h1 hx.2),
                  ite_eq_left ⟨hU, h2⟩, zero_add]
              · rw [ite_eq_right (fun hx => hx.2.elim h1 h2),
                  ite_eq_right (fun hx => h1 hx.2),
                  ite_eq_right (fun hx => h2 hx.2), add_zero]
          · rw [ite_eq_right (fun hx => hU hx.1), ite_eq_right (fun hx => hU hx.1),
              ite_eq_right (fun hx => hU hx.1), add_zero]
        have hadd : ∑ I : idx, ∑ J : idx,
            (if I.1 ∪ J.1 = U ∧ ((I = e0 ∧ J = ev v) ∨ (I = ev v ∧ J = e0))
              then (1 / 2 : ℝ) else 0) =
            (∑ I : idx, ∑ J : idx, if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = ev v then (1 / 2 : ℝ) else 0) +
            (∑ I : idx, ∑ J : idx, if I.1 ∪ J.1 = U ∧ I = ev v ∧ J = e0 then (1 / 2 : ℝ) else 0) := by
          calc _ = ∑ I : idx, ∑ J : idx,
                    ((if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = ev v then (1 / 2 : ℝ) else 0) +
                     (if I.1 ∪ J.1 = U ∧ I = ev v ∧ J = e0 then (1 / 2 : ℝ) else 0)) :=
                    Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => heq_ite I J
            _ = _ := by simp_rw [Finset.sum_add_distrib]
        have hA : ∑ I : idx, ∑ J : idx,
            (if I.1 ∪ J.1 = U ∧ I = e0 ∧ J = ev v then (1 / 2 : ℝ) else 0) =
            if U = {v} then (1 / 2 : ℝ) else 0 := by
          rw [Finset.sum_eq_single e0]
          · rw [Finset.sum_eq_single (ev v)]
            · have heu : e0.1 ∪ (ev v).1 = {v} := Finset.empty_union {v}
              by_cases hUv : U = {v}
              · rw [ite_eq_left ⟨heu.trans hUv.symm, rfl, rfl⟩, ite_eq_left hUv]
              · rw [ite_eq_right (fun h => hUv (h.1.symm.trans heu)), ite_eq_right hUv]
            · intro J _ hJ; exact ite_eq_right (fun h => hJ h.2.2)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro I _ hI; exact Finset.sum_eq_zero fun J _ => ite_eq_right (fun h => hI h.2.1)
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hB : ∑ I : idx, ∑ J : idx,
            (if I.1 ∪ J.1 = U ∧ I = ev v ∧ J = e0 then (1 / 2 : ℝ) else 0) =
            if U = {v} then (1 / 2 : ℝ) else 0 := by
          rw [Finset.sum_eq_single (ev v)]
          · rw [Finset.sum_eq_single e0]
            · have heu : (ev v).1 ∪ e0.1 = {v} := Finset.union_empty {v}
              by_cases hUv : U = {v}
              · rw [ite_eq_left ⟨heu.trans hUv.symm, rfl, rfl⟩, ite_eq_left hUv]
              · rw [ite_eq_right (fun h => hUv (h.1.symm.trans heu)), ite_eq_right hUv]
            · intro J _ hJ; exact ite_eq_right (fun h => hJ h.2.2)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro I _ hI; exact Finset.sum_eq_zero fun J _ => ite_eq_right (fun h => hI h.2.1)
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hadd, hA, hB]
        by_cases hUv : U = {v}
        · rw [ite_eq_left hUv, ite_eq_left hUv]; norm_num
        · rw [ite_eq_right hUv, ite_eq_right hUv, add_zero]
      rw [hsub, hterm0, Finset.sum_congr rfl fun v _ => htermv v]
    have hlhs : (c • monomial (∅ : Finset V) - linObjPoly V) U =
        (if U = ∅ then c else 0) - ∑ v : V, (if U = {v} then (1 : ℝ) else 0) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, monomial, linObjPoly, Finset.sum_apply]
      congr 1
      by_cases hU0 : U = ∅
      · rw [ite_eq_left hU0, ite_eq_left hU0, mul_one]
      · rw [ite_eq_right hU0, ite_eq_right hU0, mul_zero]
    exact hlhs.trans hO_sum.symm
  refine ⟨r, q, hq_deg, hcoeff_eq, fun A hAind => ?_⟩
  have hev : boolEval (c • monomial ∅ - linObjPoly V) A =
      boolEval (∑ k : Fin r, boolMul (q k) (q k)) A := by
    unfold boolEval
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hUA : U ⊆ A
    · simp only [hUA, ↓reduceIte]
      exact hcoeff_eq U (isIndepFinset_subset hUA hAind)
    · simp [hUA]
  rw [boolEval_sub, boolEval_smul, boolEval_one, mul_one, boolEval_linObjPoly, boolEval_sum] at hev
  simp_rw [boolEval_boolMul_self] at hev
  exact hev

/-! ### Exact Level-1 Bridges to `LovaszTheta.lovaszTheta` & `LovaszTheta.schrijverTheta` -/

/-- Shared Hahn–Banach separation lemma proving both level-1 bridges simultaneously:
- `withNN = false` gives `lovaszTheta G ≤ lasserreIndepOpt G 1`,
- `withNN = true` gives `schrijverTheta G ≤ lasserreNNIndepOpt G 1`. -/
private lemma level1_dual_from_lasserre (G : SimpleGraph V) (withNN : Bool)
    {t : ℝ} (ht_gt1 : 1 < t)
    (_ht_bound : ∀ y : Finset V → ℝ,
      IsLasserreIndepFeasible G 1 y →
      (withNN = true → ∀ S : Finset V, S.card ≤ 2 → 0 ≤ y S) →
      ∑ v : V, y {v} ≤ t)
    (hstrict : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Finset V → ℝ,
      IsLasserreIndepFeasible G 1 y →
      (withNN = true → ∀ S : Finset V, S.card ≤ 2 → 0 ≤ y S) →
      ∑ v : V, y {v} ≤ t - ε) :
    if withNN = true then LovaszTheta.schrijverTheta G ≤ t else LovaszTheta.lovaszTheta G ≤ t := by
  by_cases hne : Nonempty V
  · obtain ⟨ε, hε, hstr⟩ := hstrict
    let K : Set (Option V × Option V → ℝ) := psdTraceOneSet (Option V)
    let Φ : (Option V × Option V → ℝ) → (Option V × Option V → ℝ) × ℝ :=
      fun b => (b, (∑ v : V, b (some v, some v)) - t * b (none, none))
    have hΦ_cont : Continuous Φ :=
      continuous_id.prodMk
        ((continuous_finsetSum _ fun v _ => continuous_apply (some v, some v)).sub
          (continuous_const.mul (continuous_apply (none, none))))
    have hC_comp : IsCompact (Φ '' K) := (isCompact_psdTraceOneSet (Option V)).image hΦ_cont
    have hC_conv : Convex ℝ (Φ '' K) := by
      rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ α β hα hβ hαβ
      refine ⟨α • b₁ + β • b₂, convex_psdTraceOneSet (Option V) hb₁ hb₂ hα hβ hαβ, ?_⟩
      apply Prod.ext
      · rfl
      · simp only [Φ, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hs : ∑ v : V, (α * b₁ (some v, some v) + β * b₂ (some v, some v)) =
            α * (∑ v : V, b₁ (some v, some v)) + β * (∑ v : V, b₂ (some v, some v)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hs]; ring
    let D : Set ((Option V × Option V → ℝ) × ℝ) :=
      {z | (∀ v : V, z.1 (none, some v) = z.1 (some v, some v)) ∧
           (∀ u v : V, G.Adj u v → z.1 (some u, some v) = 0) ∧
           (withNN = true → ∀ u v : V, ¬ G.Adj u v → 0 ≤ z.1 (some u, some v)) ∧
           0 ≤ z.2}
    have hD_closed : IsClosed D := by
      have h1 : IsClosed {z : (Option V × Option V → ℝ) × ℝ |
          ∀ v : V, z.1 (none, some v) = z.1 (some v, some v)} := by
        have : {z : (Option V × Option V → ℝ) × ℝ |
            ∀ v : V, z.1 (none, some v) = z.1 (some v, some v)} =
            ⋂ v : V, {z | z.1 (none, some v) = z.1 (some v, some v)} := by ext z; simp
        rw [this]
        exact isClosed_iInter fun v => isClosed_eq
          ((continuous_apply (none, some v)).comp continuous_fst)
          ((continuous_apply (some v, some v)).comp continuous_fst)
      have h2 : IsClosed {z : (Option V × Option V → ℝ) × ℝ |
          ∀ u v : V, G.Adj u v → z.1 (some u, some v) = 0} := by
        have : {z : (Option V × Option V → ℝ) × ℝ |
            ∀ u v : V, G.Adj u v → z.1 (some u, some v) = 0} =
            ⋂ p : V × V, {z | G.Adj p.1 p.2 → z.1 (some p.1, some p.2) = 0} := by
          ext z; simp [Prod.forall]
        rw [this]
        refine isClosed_iInter fun p => ?_
        by_cases h : G.Adj p.1 p.2
        · simpa [h] using isClosed_eq ((continuous_apply (some p.1, some p.2)).comp continuous_fst)
            continuous_const
        · simp [h]
      have h3 : IsClosed {z : (Option V × Option V → ℝ) × ℝ |
          withNN = true → ∀ u v : V, ¬ G.Adj u v → 0 ≤ z.1 (some u, some v)} := by
        by_cases hnn : withNN = true
        · have : {z : (Option V × Option V → ℝ) × ℝ |
              withNN = true → ∀ u v : V, ¬ G.Adj u v → 0 ≤ z.1 (some u, some v)} =
              ⋂ p : V × V, {z | ¬ G.Adj p.1 p.2 → 0 ≤ z.1 (some p.1, some p.2)} := by
            ext z; simp [hnn, Prod.forall]
          rw [this]
          refine isClosed_iInter fun p => ?_
          by_cases h : ¬ G.Adj p.1 p.2
          · simpa [h] using isClosed_le continuous_const
              ((continuous_apply (some p.1, some p.2)).comp continuous_fst)
          · simp [h]
        · simp [hnn]
      have h4 : IsClosed {z : (Option V × Option V → ℝ) × ℝ | 0 ≤ z.2} :=
        isClosed_le continuous_const continuous_snd
      exact h1.inter (h2.inter (h3.inter h4))
    have hD_conv : Convex ℝ D := by
      intro z₁ hz₁ z₂ hz₂ α β hα hβ _
      refine ⟨fun v => by
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hz₁.1 v, hz₂.1 v],
        fun u v hadj => by simp [hz₁.2.1 u v hadj, hz₂.2.1 u v hadj],
        fun hnn u v hnadj => by
          simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hz₁.2.2.1 hnn u v hnadj, hz₂.2.2.1 hnn u v hnadj],
        by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [hz₁.2.2.2, hz₂.2.2.2]⟩
    have hdisj : Disjoint (Φ '' K) D := by
      rw [Set.disjoint_left]
      rintro _ ⟨b, hbK, rfl⟩ ⟨heq_d, hedge, hnn, hge0⟩
      have hb0_nn : 0 ≤ b (none, none) := LovaszTheta.posSemidef_diag_nonneg hbK.1 none
      by_cases hb0 : b (none, none) = 0
      · have htr0 : (flatToMat b).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag, Fintype.sum_option, flatToMat, Matrix.of_apply, hb0,
            zero_add]
          refine Finset.sum_eq_zero fun v _ => ?_
          dsimp only [Φ] at heq_d
          rw [← heq_d v]
          exact entry_eq_zero_of_diag_eq_zero hbK.1 (show (flatToMat b) none none = 0 from hb0) (some v)
        linarith [hbK.2]
      · have hb0_pos : 0 < b (none, none) := lt_of_le_of_ne hb0_nn (Ne.symm hb0)
        let optToSub : Option V → TruncSubsets V 1
          | none => ⟨∅, Nat.zero_le 1⟩
          | some v => ⟨{v}, by simp⟩
        let subToOpt : TruncSubsets V 1 → Option V := fun I =>
          if h : I.1.Nonempty then some (Classical.choose h) else none
        have hleft : ∀ o : Option V, subToOpt (optToSub o) = o := fun o => by
          cases o with
          | none => simp [subToOpt, optToSub]
          | some v =>
            have hne' : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
            simp only [subToOpt, optToSub, hne', ↓reduceDIte]
            congr 1; exact Finset.mem_singleton.mp (Classical.choose_spec hne')
        have hright : ∀ I : TruncSubsets V 1, optToSub (subToOpt I) = I := fun I => by
          apply Subtype.ext
          dsimp only [subToOpt]
          by_cases hne' : I.1.Nonempty
          · rw [dite_eq_left hne']
            have hch : Classical.choose hne' ∈ I.1 := Classical.choose_spec hne'
            have hcard1 : I.1.card = 1 :=
              le_antisymm I.2 (Finset.one_le_card.mpr hne')
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
            have hcheq : Classical.choose hne' = w := Finset.mem_singleton.mp (hw ▸ hch)
            change ({Classical.choose hne'} : Finset V) = I.1
            rw [hcheq, hw]
          · rw [dite_eq_right hne']
            simp [optToSub, Finset.not_nonempty_iff_eq_empty.mp hne']
        let y : Finset V → ℝ := fun S =>
          if S = ∅ then 1
          else if h1 : S.card = 1 then
            let v := Classical.choose (Finset.card_pos.mp (by rw [h1]; decide : 0 < S.card))
            (b (none, none))⁻¹ * b (some v, some v)
          else if h2 : S.card = 2 then
            let u := (Finset.card_eq_two.mp h2).choose
            let v := (Finset.card_eq_two.mp h2).choose_spec.choose
            (b (none, none))⁻¹ * b (some u, some v)
          else 0
        have hy_sing : ∀ v : V, y {v} = (b (none, none))⁻¹ * b (some v, some v) := fun v => by
          have hne' : ({v} : Finset V) ≠ ∅ := Finset.singleton_ne_empty v
          have h1 : ({v} : Finset V).card = 1 := Finset.card_singleton v
          simp only [y, hne', h1, ↓reduceIte, ↓reduceDIte]
          have hch := Finset.mem_singleton.mp (Classical.choose_spec
            (Finset.card_pos.mp (by rw [h1]; decide : 0 < ({v} : Finset V).card)))
          rw [hch]
        have hy_pair : ∀ u v : V, y {u, v} = (b (none, none))⁻¹ * b (some u, some v) := fun u v => by
          by_cases huv : u = v
          · subst huv; simpa using hy_sing u
          · have h2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
            have hne' : ({u, v} : Finset V) ≠ ∅ := by intro h; simp [h] at h2
            have hne1 : ({u, v} : Finset V).card ≠ 1 := by omega
            simp only [y, hne', h2, ↓reduceIte, ↓reduceDIte]
            let a := (Finset.card_eq_two.mp h2).choose
            let c' := (Finset.card_eq_two.mp h2).choose_spec.choose
            have hac : ({u, v} : Finset V) = {a, c'} :=
              (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
            have hsym := LovaszTheta.isHermitian_symm hbK.1.isHermitian (some u) (some v)
            have hu_mem : u ∈ ({a, c'} : Finset V) := by rw [← hac]; simp
            have hv_mem : v ∈ ({a, c'} : Finset V) := by rw [← hac]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
            change (b (none, none))⁻¹ * b (some a, some c') = (b (none, none))⁻¹ * b (some u, some v)
            rcases hu_mem with hu' | hu' <;> rcases hv_mem with hv' | hv'
            · exact (huv (hu'.trans hv'.symm)).elim
            · rw [hu', hv']
            · rw [hu', hv']
              exact congr_arg _ (by
                simpa [flatToMat] using
                  LovaszTheta.isHermitian_symm hbK.1.isHermitian (some c') (some a))
            · exact (huv (hu'.trans hv'.symm)).elim
        have hy_feas : IsLasserreIndepFeasible G 1 y := by
          refine ⟨by simp [y], fun u v hadj => by
            dsimp only [Φ] at hedge
            rw [hy_pair, hedge u v hadj, mul_zero], ?_⟩
          have heq : momentMatrix 1 y =
              ((b (none, none))⁻¹ • flatToMat b).submatrix subToOpt subToOpt := by
            ext I J
            simp only [momentMatrix, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
              flatToMat, Matrix.of_apply]
            have hI := congr_arg Subtype.val (hright I)
            have hJ := congr_arg Subtype.val (hright J)
            dsimp only [Φ] at heq_d
            cases h1 : subToOpt I with
            | none =>
              have hIe : I.1 = ∅ := by rw [← hI, h1]
              cases h2 : subToOpt J with
              | none =>
                have hJe : J.1 = ∅ := by rw [← hJ, h2]
                simp [hIe, hJe, y, inv_mul_cancel₀ (ne_of_gt hb0_pos)]
              | some v =>
                have hJv : J.1 = {v} := by rw [← hJ, h2]
                rw [hIe, hJv, Finset.empty_union, hy_sing v, heq_d v]
            | some u =>
              have hIu : I.1 = {u} := by rw [← hI, h1]
              cases h2 : subToOpt J with
              | none =>
                have hJe : J.1 = ∅ := by rw [← hJ, h2]
                rw [hIu, hJe, Finset.union_empty, hy_sing u, ← heq_d u]
                exact congr_arg _ (by
                  simpa [flatToMat] using
                    LovaszTheta.isHermitian_symm hbK.1.isHermitian (some u) none)
              | some v =>
                have hJv : J.1 = {v} := by rw [← hJ, h2]
                rw [hIu, hJv]
                exact hy_pair u v
          rw [heq]
          exact posSemidef_submatrix
            (LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt hb0_pos)) hbK.1) subToOpt
        have hy_nn : withNN = true → ∀ S : Finset V, S.card ≤ 2 → 0 ≤ y S := by
          intro hnn_eq S hS
          by_cases h0 : S = ∅
          · simp [y, h0]
          · by_cases h1 : S.card = 1
            · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
              rw [hy_sing v]
              exact mul_nonneg (inv_nonneg.mpr (le_of_lt hb0_pos))
                (LovaszTheta.posSemidef_diag_nonneg hbK.1 (some v))
            · have h2 : S.card = 2 := by
                have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
              obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
              rw [hy_pair u v]
              by_cases hadj : G.Adj u v
              · dsimp only [Φ] at hedge; simp [hedge u v hadj]
              · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hb0_pos)) (hnn hnn_eq u v hadj)
        have hobj : ∑ v : V, y {v} ≤ t - ε := hstr y hy_feas hy_nn
        have hsum_eq : ∑ v : V, y {v} = (b (none, none))⁻¹ * ∑ v : V, b (some v, some v) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => hy_sing v
        rw [hsum_eq] at hobj
        dsimp only [Φ] at hge0
        have hge0' : 0 ≤ (∑ v : V, b (some v, some v)) - t * b (none, none) := hge0
        have hmul := mul_le_mul_of_nonneg_left hobj (le_of_lt hb0_pos)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hb0_pos), one_mul] at hmul
        have hε_pos : 0 < b (none, none) * ε := mul_pos hb0_pos hε
        linarith
    obtain ⟨f, u, v, hfC, huv, hfD⟩ :=
      geometric_hahn_banach_compact_closed hC_conv hC_comp hD_conv hD_closed hdisj
    have hv_neg : v < 0 := by
      have h0 : ((0 : Option V × Option V → ℝ), (0 : ℝ)) ∈ D :=
        ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => le_rfl, le_rfl⟩
      have := hfD _ h0; change v < f 0 at this; rw [map_zero] at this; linarith
    have hu_neg : u < 0 := lt_trans huv hv_neg
    let Y : Option V → Option V → ℝ := fun p q => f (Pi.single (p, q) 1, 0)
    let β : ℝ := f (0, 1)
    have hf_decomp : ∀ z : (Option V × Option V → ℝ) × ℝ,
        f z = (∑ p : Option V × Option V, Y p.1 p.2 * z.1 p) + β * z.2 := by
      intro ⟨z1, z2⟩
      have hz : (z1, z2) =
          (∑ p : Option V × Option V, z1 p • (Pi.single p (1 : ℝ), (0 : ℝ))) +
            z2 • ((0 : Option V × Option V → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · ext q
          simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Finset.sum_apply, Pi.single_apply,
            mul_ite, mul_one]
          simp
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, mul_zero,
            Finset.sum_const_zero, zero_add, mul_one]
      conv_lhs => rw [hz]
      rw [map_add, map_sum]
      simp only [map_smul, smul_eq_mul]
      congr 1
      · exact Finset.sum_congr rfl fun p _ => by dsimp only [Y]; ring
      · dsimp only [β]; ring
    have hcone_nn : ∀ z : Option V × Option V → ℝ, (z, (0 : ℝ)) ∈ D →
        0 ≤ ∑ p : Option V × Option V, Y p.1 p.2 * z p := by
      intro z hz
      by_contra hlt
      push Not at hlt
      set val := ∑ p : Option V × Option V, Y p.1 p.2 * z p
      let s : ℝ := (-v + 1) / (-val)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hsz : (s • z, (0 : ℝ)) ∈ D :=
        ⟨fun w => by
           have hw := hz.1 w; dsimp only at hw
           change s * z (none, some w) = s * z (some w, some w); rw [hw],
         fun a b h => by
           have hab := hz.2.1 a b h; dsimp only at hab
           change s * z (some a, some b) = 0; rw [hab, mul_zero],
         fun hnn a b h => mul_nonneg (le_of_lt hs_pos) (hz.2.2.1 hnn a b h), le_rfl⟩
      have hbad := hfD _ hsz
      rw [hf_decomp, mul_zero, add_zero] at hbad
      have hsval : ∑ p : Option V × Option V, Y p.1 p.2 * (s • z) p = s * val := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by simp; ring
      rw [hsval] at hbad
      have hcalc : s * val = v - 1 := by
        dsimp only [s]
        have : (-v + 1) / (-val) * val = -((-v + 1) / (-val) * (-val)) := by ring
        rw [this, div_mul_cancel₀ _ (by linarith)]; ring
      linarith
    have hY_free_zero : ∀ p q : Option V,
        ((p = none ∧ q = none) ∨ (∃ w : V, p = some w ∧ q = none)) → Y p q = 0 := by
      intro p q hpq
      have hpos : (Pi.single (p, q) (1 : ℝ), (0 : ℝ)) ∈ D := by
        refine ⟨fun w => ?_, fun a b _ => ?_, fun _ a b _ => ?_, le_rfl⟩
        · rcases hpq with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp
        · rcases hpq with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp
        · rcases hpq with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp
      have hneg : (Pi.single (p, q) (-1 : ℝ), (0 : ℝ)) ∈ D := by
        refine ⟨fun w => ?_, fun a b _ => ?_, fun _ a b _ => ?_, le_rfl⟩
        · rcases hpq with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp
        · rcases hpq with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp
        · rcases hpq with ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ <;> simp
      have h1 := hcone_nn _ hpos
      have h2 := hcone_nn _ hneg
      have hs1 : ∑ r : Option V × Option V,
          Y r.1 r.2 * (Pi.single (p, q) (1 : ℝ) : Option V × Option V → ℝ) r = Y p q := by
        rw [Finset.sum_eq_single (p, q)]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : ∑ r : Option V × Option V,
          Y r.1 r.2 * (Pi.single (p, q) (-1 : ℝ) : Option V × Option V → ℝ) r = -Y p q := by
        rw [Finset.sum_eq_single (p, q)]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      linarith
    have hY_none_none : Y none none = 0 := hY_free_zero none none (Or.inl ⟨rfl, rfl⟩)
    have hY_some_none : ∀ w : V, Y (some w) none = 0 := fun w =>
      hY_free_zero (some w) none (Or.inr ⟨w, rfl, rfl⟩)
    -- Diagonal coupling: `Y (none, some w) + Y (some w, some w) ≥ 0` (and `= 0` when `withNN = false`).
    have hY_diag_ge : ∀ w : V, 0 ≤ Y none (some w) + Y (some w) (some w) := by
      intro w
      let zw : Option V × Option V → ℝ :=
        Pi.single (none, some w) 1 + Pi.single (some w, some w) 1
      have hmem : (zw, (0 : ℝ)) ∈ D := by
        refine ⟨fun v' => ?_, fun a b hadj => ?_, fun _ a b _ => ?_, le_rfl⟩
        · dsimp only [zw]; by_cases h : v' = w <;> simp [h]
        · dsimp only [zw]
          have hne_ab : a ≠ b := G.ne_of_adj hadj
          by_cases ha : a = w <;> by_cases hb : b = w
          · exact (hne_ab (ha.trans hb.symm)).elim
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
        · dsimp only [zw]; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
      have h := hcone_nn zw hmem
      have hval : ∑ r : Option V × Option V, Y r.1 r.2 * zw r =
          Y none (some w) + Y (some w) (some w) := by
        simp only [zw, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single (none, some w), Finset.sum_eq_single (some w, some w)]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      linarith
    have hY_diag_eq : withNN = false → ∀ w : V, Y none (some w) + Y (some w) (some w) = 0 := by
      intro hf w
      have hge := hY_diag_ge w
      let zw : Option V × Option V → ℝ :=
        Pi.single (none, some w) (-1) + Pi.single (some w, some w) (-1)
      have hmem : (zw, (0 : ℝ)) ∈ D := by
        refine ⟨fun v' => ?_, fun a b hadj => ?_, fun hnn => by simp [hf] at hnn, le_rfl⟩
        · dsimp only [zw]; by_cases h : v' = w <;> simp [h]
        · dsimp only [zw]
          have hne_ab : a ≠ b := G.ne_of_adj hadj
          by_cases ha : a = w <;> by_cases hb : b = w
          · exact (hne_ab (ha.trans hb.symm)).elim
          · simp [ha, hb]
          · simp [ha, hb]
          · simp [ha, hb]
      have h := hcone_nn zw hmem
      have hval : ∑ r : Option V × Option V, Y r.1 r.2 * zw r =
          -(Y none (some w) + Y (some w) (some w)) := by
        simp only [zw, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single (none, some w), Finset.sum_eq_single (some w, some w)]
        · simp; ring
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      linarith
    have hY_nonedge_ge : withNN = true → ∀ a b : V, a ≠ b → ¬ G.Adj a b → 0 ≤ Y (some a) (some b) := by
      intro hnn a b hab hnadj
      have hmem : (Pi.single (some a, some b) (1 : ℝ), (0 : ℝ)) ∈ D := by
        refine ⟨fun v' => ?_, fun i j hij => ?_, fun _ i j _ => ?_, le_rfl⟩
        · have h1 : (none, some v') ≠ (some a, some b) := by intro h; cases h
          have h2 : (some v', some v') ≠ (some a, some b) := by
            intro h; cases h; exact hab rfl
          simp [Pi.single_eq_of_ne h2]
        · have : (some i, some j) ≠ (some a, some b) := fun h => by cases h; exact hnadj hij
          simp [Pi.single_eq_of_ne this]
        · simp only [Pi.single_apply]; split_ifs <;> norm_num
      have h := hcone_nn _ hmem
      rw [Finset.sum_eq_single (some a, some b)] at h
      · simpa using h
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hY_nonedge_eq : withNN = false → ∀ a b : V, a ≠ b → ¬ G.Adj a b → Y (some a) (some b) = 0 := by
      intro hf a b hab hnadj
      have hpos_m : (Pi.single (some a, some b) (1 : ℝ), (0 : ℝ)) ∈ D := by
        refine ⟨fun v' => ?_, fun i j hij => ?_, fun hnn => by simp [hf] at hnn, le_rfl⟩
        · have h1 : (none, some v') ≠ (some a, some b) := by intro h; cases h
          have h2 : (some v', some v') ≠ (some a, some b) := by intro h; cases h; exact hab rfl
          simp [Pi.single_eq_of_ne h2]
        · have : (some i, some j) ≠ (some a, some b) := fun h => by cases h; exact hnadj hij
          simp [Pi.single_eq_of_ne this]
      have hneg_m : (Pi.single (some a, some b) (-1 : ℝ), (0 : ℝ)) ∈ D := by
        refine ⟨fun v' => ?_, fun i j hij => ?_, fun hnn => by simp [hf] at hnn, le_rfl⟩
        · have h1 : (none, some v') ≠ (some a, some b) := by intro h; cases h
          have h2 : (some v', some v') ≠ (some a, some b) := by intro h; cases h; exact hab rfl
          simp [Pi.single_eq_of_ne h2]
        · have : (some i, some j) ≠ (some a, some b) := fun h => by cases h; exact hnadj hij
          simp [Pi.single_eq_of_ne this]
      have h1 := hcone_nn _ hpos_m
      have h2 := hcone_nn _ hneg_m
      rw [Finset.sum_eq_single (some a, some b)] at h1 h2
      · simp at h1 h2; linarith
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    -- Slater point: `M₀ = [[1, α 1ᵀ], [α 1, α I]]` with `α = 1 / (2 * |V|)` forces `β > 0`.
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let α : ℝ := (2 * (Fintype.card V : ℝ))⁻¹
    have hα_pos : 0 < α := by positivity
    let b0_raw : Option V × Option V → ℝ
      | (none, none) => 1
      | (none, some _) => α
      | (some _, none) => α
      | (some u, some v) => if u = v then α else 0
    have htr0 : (flatToMat b0_raw).trace = 3 / 2 := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_option, flatToMat, Matrix.of_apply, b0_raw,
        ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, α]
      field_simp [ne_of_gt hn_pos]; norm_num
    have hb0_psd : (flatToMat b0_raw).PosSemidef := by
      rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
      refine ⟨?_, fun x => ?_⟩
      · ext p q
        cases p <;> cases q <;>
          simp [flatToMat, b0_raw, Matrix.conjTranspose_apply, star_trivial, eq_comm]
      · have hrew : x ⬝ᵥ (flatToMat b0_raw *ᵥ x) =
            (x none + α * ∑ v : V, x (some v)) ^ 2 +
              α * (∑ v : V, (x (some v)) ^ 2 - α * (∑ v : V, x (some v)) ^ 2) := by
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, flatToMat, Matrix.of_apply,
            b0_raw, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
          have hs1 : ∑ v : V, x (some v) * (α * x none) = α * x none * ∑ v : V, x (some v) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
          have hs2 : ∑ v : V, x (some v) * (α * x (some v)) = α * ∑ v : V, (x (some v)) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
          have hs3 : ∑ v : V, x none * (α * x (some v)) = α * x none * ∑ v : V, x (some v) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
          have hs4 : ∑ v : V, α * x (some v) = α * ∑ v : V, x (some v) :=
            (Finset.mul_sum _ _ _).symm
          rw [hs1, hs2, hs3, hs4]; ring
        rw [hrew]
        have hcs : (∑ v : V, x (some v)) ^ 2 ≤
            (Fintype.card V : ℝ) * ∑ v : V, (x (some v)) ^ 2 := by
          have h := SpectralGap.dotProduct_sq_le (fun v : V => x (some v)) (SpectralGap.oneVec V)
          simpa [dotProduct, SpectralGap.oneVec, sq, mul_comm] using h
        have hnn_sc : 0 ≤ ∑ v : V, (x (some v)) ^ 2 - α * (∑ v : V, x (some v)) ^ 2 := by
          have hαn : α * (Fintype.card V : ℝ) = 1 / 2 := by
            dsimp only [α]; field_simp [ne_of_gt hn_pos]
          have h1 : α * (∑ v : V, x (some v)) ^ 2 ≤
              (1 / 2 : ℝ) * ∑ v : V, (x (some v)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hcs (le_of_lt hα_pos)
            nlinarith
          have hsum_nn : 0 ≤ ∑ v : V, (x (some v)) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
        nlinarith [sq_nonneg (x none + α * ∑ v : V, x (some v))]
    let b0 : Option V × Option V → ℝ := (2 / 3 : ℝ) • b0_raw
    have hb0K : b0 ∈ K := by
      have hm : flatToMat b0 = (2 / 3 : ℝ) • flatToMat b0_raw := by ext p q; simp [flatToMat, b0]
      exact ⟨hm ▸ LovaszTheta.posSemidef_smul (by norm_num) hb0_psd,
        by rw [hm, Matrix.trace_smul, smul_eq_mul, htr0]; norm_num⟩
    have hb0_D : (b0, (0 : ℝ)) ∈ D := by
      refine ⟨fun w => by simp [b0, b0_raw], fun a b hadj => by simp [b0, b0_raw, G.ne_of_adj hadj],
        fun _ a b _ => by simp only [b0, b0_raw, Pi.smul_apply, smul_eq_mul]; split_ifs <;> positivity,
        le_rfl⟩
    have hβ_pos : 0 < β := by
      have hfb0 := hfC _ ⟨b0, hb0K, rfl⟩
      have hsplit : f (Φ b0) = f (b0, 0) +
          β * ((∑ v : V, b0 (some v, some v)) - t * b0 (none, none)) := by
        rw [hf_decomp, hf_decomp]; simp [Φ]
      have hf0_nn : 0 ≤ f (b0, 0) := by
        rw [hf_decomp, mul_zero, add_zero]; exact hcone_nn b0 hb0_D
      have hneg_snd : (∑ v : V, b0 (some v, some v)) - t * b0 (none, none) < 0 := by
        have hval : (∑ v : V, b0 (some v, some v)) - t * b0 (none, none) =
            (2 / 3 : ℝ) * (1 / 2 - t) := by
          simp only [b0, b0_raw, Pi.smul_apply, smul_eq_mul, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, α]
          field_simp [ne_of_gt hn_pos]
        rw [hval]; linarith
      nlinarith
    -- Build the symmetric dual matrix `M_dual` from `-Y` and apply the AM-GM scaling `s_v = 2 / p_v`.
    let p : V → ℝ := fun v => Y none (some v)
    have hM_quad : ∀ (lam : ℝ) (x : V → ℝ),
        0 ≤ β * t * lam ^ 2 -
          lam * ∑ v : V, p v * x v +
          ∑ v : V, (-Y (some v) (some v) - β) * (x v) ^ 2 +
          ∑ u : V, ∑ v : V, (if u ≠ v then -((Y (some u) (some v) + Y (some v) (some u)) / 2) else 0) *
            (x u * x v) := by
      intro lam x
      let z : Option V → ℝ
        | none => lam
        | some v => x v
      by_cases hz0 : z = 0
      · have hlam : lam = 0 := congr_fun hz0 none
        have hx : ∀ v, x v = 0 := fun v => congr_fun hz0 (some v)
        simp [hlam, hx]
      · have hzz_pos : 0 < z ⬝ᵥ z := (SpectralGap.dotProduct_self_pos_iff z).mpr hz0
        let bz : Option V × Option V → ℝ := fun q => (z ⬝ᵥ z)⁻¹ * (z q.1 * z q.2)
        have hbz_mat : flatToMat bz = (z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z := by
          ext a b; simp [flatToMat, bz, Matrix.vecMulVec_apply]
        have hbzK : bz ∈ K := by
          refine ⟨hbz_mat ▸ LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt hzz_pos))
            (LovaszTheta.posSemidef_vecMulVec z), ?_⟩
          rw [hbz_mat, Matrix.trace_smul, smul_eq_mul]
          have htr : (Matrix.vecMulVec z z).trace = z ⬝ᵥ z := rfl
          rw [htr, inv_mul_cancel₀ (ne_of_gt hzz_pos)]
        have hfbz := hfC _ ⟨bz, hbzK, rfl⟩
        rw [hf_decomp] at hfbz
        have hmul := mul_lt_mul_of_pos_left (lt_trans hfbz hu_neg) hzz_pos
        rw [mul_zero] at hmul
        have hexp : (z ⬝ᵥ z) * ((∑ q : Option V × Option V, Y q.1 q.2 * bz q) +
            β * ((∑ v : V, bz (some v, some v)) - t * bz (none, none))) =
            -(β * t * lam ^ 2 -
              lam * ∑ v : V, p v * x v +
              ∑ v : V, (-Y (some v) (some v) - β) * (x v) ^ 2 +
              ∑ u : V, ∑ v : V,
                (if u ≠ v then -((Y (some u) (some v) + Y (some v) (some u)) / 2) else 0) *
                (x u * x v)) := by
          have hsum_q : (z ⬝ᵥ z) * ∑ q : Option V × Option V, Y q.1 q.2 * bz q =
              ∑ q : Option V × Option V, Y q.1 q.2 * (z q.1 * z q.2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
            simp only [bz]; field_simp [ne_of_gt hzz_pos]
          have hsum_s : (z ⬝ᵥ z) * ((∑ v : V, bz (some v, some v)) - t * bz (none, none)) =
              (∑ v : V, (x v) ^ 2) - t * lam ^ 2 := by
            have h1 : (z ⬝ᵥ z) * ∑ v : V, bz (some v, some v) = ∑ v : V, (x v) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
              have hne_zz : z ⬝ᵥ z ≠ 0 := ne_of_gt hzz_pos
              change (z ⬝ᵥ z) * ((z ⬝ᵥ z)⁻¹ * (x v * x v)) = (x v) ^ 2
              rw [← mul_assoc, mul_inv_cancel₀ hne_zz, one_mul, sq]
            have h2 : (z ⬝ᵥ z) * (t * bz (none, none)) = t * lam ^ 2 := by
              have hne_zz : z ⬝ᵥ z ≠ 0 := ne_of_gt hzz_pos
              change (z ⬝ᵥ z) * (t * ((z ⬝ᵥ z)⁻¹ * (lam * lam))) = t * lam ^ 2
              calc (z ⬝ᵥ z) * (t * ((z ⬝ᵥ z)⁻¹ * (lam * lam)))
                  = t * ((z ⬝ᵥ z) * (z ⬝ᵥ z)⁻¹) * lam ^ 2 := by ring
                _ = t * lam ^ 2 := by rw [mul_inv_cancel₀ hne_zz, mul_one]
            linarith
          have hq_exp : ∑ q : Option V × Option V, Y q.1 q.2 * (z q.1 * z q.2) =
              lam * ∑ v : V, p v * x v +
              ∑ v : V, Y (some v) (some v) * (x v) ^ 2 +
              ∑ u : V, ∑ v : V,
                (if u ≠ v then (Y (some u) (some v) + Y (some v) (some u)) / 2 else 0) *
                (x u * x v) := by
            rw [Fintype.sum_prod_type]
            simp only [Fintype.sum_option, z, hY_none_none, zero_mul, zero_add, hY_some_none]
            have h1 : ∑ v : V, Y none (some v) * (lam * x v) = lam * ∑ v : V, p v * x v := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by dsimp only [p]; ring
            have h2 : ∑ u : V, ∑ v : V, Y (some u) (some v) * (x u * x v) =
                (∑ v : V, Y (some v) (some v) * (x v) ^ 2) +
                ∑ u : V, ∑ v : V,
                  (if u ≠ v then Y (some u) (some v) else 0) * (x u * x v) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              have hsplit := Finset.add_sum_erase Finset.univ
                (fun v => Y (some u) (some v) * (x u * x v)) (Finset.mem_univ u)
              rw [← hsplit, ← sq]
              congr 1
              have hf : Finset.univ.filter (fun v : V => u ≠ v) = Finset.univ.erase u := by
                ext v; simp [ne_comm]
              rw [show ∑ v : V, (if u ≠ v then Y (some u) (some v) else 0) * (x u * x v) =
                  ∑ v ∈ Finset.univ.filter (fun v : V => u ≠ v),
                    Y (some u) (some v) * (x u * x v) from by
                rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring,
                hf]
            have hsym_off : ∑ u : V, ∑ v : V,
                  (if u ≠ v then Y (some u) (some v) else 0) * (x u * x v) =
                ∑ u : V, ∑ v : V,
                  (if u ≠ v then (Y (some u) (some v) + Y (some v) (some u)) / 2 else 0) *
                  (x u * x v) := by
              have hsw : ∑ u : V, ∑ v : V,
                    (if u ≠ v then Y (some u) (some v) else 0) * (x u * x v) =
                  ∑ u : V, ∑ v : V,
                    (if u ≠ v then Y (some v) (some u) else 0) * (x u * x v) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                  by_cases huv : u = v <;> simp [huv, ne_comm, mul_comm]
              have h2' : 2 * ∑ u : V, ∑ v : V,
                    (if u ≠ v then (Y (some u) (some v) + Y (some v) (some u)) / 2 else 0) *
                    (x u * x v) =
                  (∑ u : V, ∑ v : V, (if u ≠ v then Y (some u) (some v) else 0) * (x u * x v)) +
                  (∑ u : V, ∑ v : V, (if u ≠ v then Y (some v) (some u) else 0) * (x u * x v)) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              linarith
            rw [h1, h2, hsym_off]; ring
          have hneg1 : ∑ v : V, (-Y (some v) (some v) - β) * (x v) ^ 2 =
              -(∑ v : V, Y (some v) (some v) * (x v) ^ 2) - β * ∑ v : V, (x v) ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
          have hneg2 : ∑ u : V, ∑ v : V,
                (if u ≠ v then -((Y (some u) (some v) + Y (some v) (some u)) / 2) else 0) *
                (x u * x v) =
              -∑ u : V, ∑ v : V,
                (if u ≠ v then (Y (some u) (some v) + Y (some v) (some u)) / 2 else 0) *
                (x u * x v) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
          have hβs : z ⬝ᵥ z * (β * (∑ v : V, bz (some v, some v) - t * bz (none, none))) =
              β * ((∑ v : V, (x v) ^ 2) - t * lam ^ 2) := by
            rw [mul_left_comm, hsum_s]
          rw [mul_add, hsum_q, hβs, hq_exp, hneg1, hneg2]; ring
        dsimp only [Φ] at hmul
        linarith
    have hp_ge_β : ∀ v : V, β ≤ p v := by
      intro v
      have hdiag := hM_quad 0 (Pi.single v 1)
      have hs1 : ∑ w : V, (-Y (some w) (some w) - β) *
          ((Pi.single v (1 : ℝ) : V → ℝ) w) ^ 2 =
          -Y (some v) (some v) - β := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw; simp [Pi.single_eq_of_ne hw]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : ∑ a : V, ∑ b : V,
          (if a ≠ b then -((Y (some a) (some b) + Y (some b) (some a)) / 2) else 0) *
          ((Pi.single v (1 : ℝ) : V → ℝ) a * (Pi.single v (1 : ℝ) : V → ℝ) b) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          by_cases h : a ≠ b
          · by_cases ha : a = v
            · have hbv : b ≠ v := fun hb => h (ha.trans hb.symm)
              rw [Pi.single_eq_of_ne hbv, mul_zero, mul_zero]
            · rw [Pi.single_eq_of_ne ha, zero_mul, mul_zero]
          · simp [h]
      rw [hs1, hs2] at hdiag
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, add_zero] at hdiag
      linarith [hY_diag_ge v]
    have hp_pos : ∀ v : V, 0 < p v := fun v => lt_of_lt_of_le hβ_pos (hp_ge_β v)
    let s : V → ℝ := fun v => 2 * β / p v
    have hs_pos : ∀ v : V, 0 < s v := fun v => div_pos (by linarith) (hp_pos v)
    let E : Matrix V V ℝ := Matrix.of fun u v =>
      if u = v then -((Y none (some u) + Y (some u) (some u)) / β)
      else -((Y (some u) (some v) + Y (some v) (some u)) / (2 * β))
    let A : Matrix V V ℝ := Matrix.of fun u v => 1 - t * (s u * s v * E u v)
    have hA_herm : A.IsHermitian := by
      ext u v
      simp only [A, E, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      by_cases huv : u = v
      · subst huv; rfl
      · simp only [huv, Ne.symm huv, ↓reduceIte]; ring
    have hA_psd : (t • (1 : Matrix V V ℝ) - A).PosSemidef := by
      rw [LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg]
      refine ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul t Matrix.isHermitian_one)
        hA_herm, fun z => ?_⟩
      let x : V → ℝ := fun v => s v * z v
      have ht_pos : 0 < t := by linarith
      have hquad := hM_quad ((∑ v : V, z v) / t) x
      have hlin : ∑ v : V, p v * x v = 2 * β * ∑ v : V, z v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [x, s]
        field_simp [ne_of_gt (hp_pos v)]
      have hdiag_le : ∑ v : V, (p v - β) * (x v) ^ 2 ≤ β * ∑ v : V, (z v) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        have hamgm : (p v - β) * (s v) ^ 2 ≤ β := by
          dsimp only [s]
          have hp_ne : p v ≠ 0 := ne_of_gt (hp_pos v)
          have hp2_pos : 0 < (p v) ^ 2 := sq_pos_of_ne_zero hp_ne
          have hcalc : (p v - β) * (2 * β / p v) ^ 2 =
              β * (4 * β * (p v - β)) / (p v) ^ 2 := by field_simp [hp_ne]; ring
          rw [hcalc, div_le_iff₀ hp2_pos]
          nlinarith [sq_nonneg (p v - 2 * β)]
        dsimp only [x]
        have := mul_le_mul_of_nonneg_right hamgm (sq_nonneg (z v))
        linarith
      have hdiag_eq : ∑ v : V, (-Y (some v) (some v) - β) * (x v) ^ 2 =
          (∑ v : V, (p v - β) * (x v) ^ 2) + β * ∑ v : V, E v v * (s v * s v * (z v * z v)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [E, Matrix.of_apply, x, p]
        simp only [↓reduceIte]
        field_simp [ne_of_gt hβ_pos]; ring
      have hoff_eq : ∑ u : V, ∑ v : V,
            (if u ≠ v then -((Y (some u) (some v) + Y (some v) (some u)) / 2) else 0) *
            (x u * x v) =
          β * ∑ u : V, ∑ v : V,
            (if u ≠ v then E u v * (s u * s v * (z u * z v)) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · simp [huv]
        · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, E, Matrix.of_apply, x]
          field_simp [ne_of_gt hβ_pos]
      have hE_sum : (∑ v : V, E v v * (s v * s v * (z v * z v))) +
          (∑ u : V, ∑ v : V, (if u ≠ v then E u v * (s u * s v * (z u * z v)) else 0)) =
          ∑ u : V, ∑ v : V, s u * s v * E u v * (z u * z v) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun v => s u * s v * E u v * (z u * z v)) (Finset.mem_univ u)
        rw [← hsplit]
        congr 1
        · ring
        · have hf : Finset.univ.filter (fun v : V => u ≠ v) = Finset.univ.erase u := by
            ext v; simp [ne_comm]
          rw [show ∑ v : V, (if u ≠ v then E u v * (s u * s v * (z u * z v)) else 0) =
              ∑ v ∈ Finset.univ.filter (fun v : V => u ≠ v),
                s u * s v * E u v * (z u * z v) from by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring, hf]
      have hbound : 0 ≤ -(∑ v : V, z v) ^ 2 / t +
          ∑ v : V, (z v) ^ 2 + ∑ u : V, ∑ v : V, s u * s v * E u v * (z u * z v) := by
        rw [hlin, hdiag_eq, hoff_eq] at hquad
        have hlam_eq : β * t * ((∑ v : V, z v) / t) ^ 2 -
            (∑ v : V, z v) / t * (2 * β * ∑ v : V, z v) =
            β * (-(∑ v : V, z v) ^ 2 / t) := by
          field_simp [ne_of_gt ht_pos]; ring
        have hcomb : 0 ≤ β * (-(∑ v : V, z v) ^ 2 / t +
            ∑ v : V, (z v) ^ 2 + ∑ u : V, ∑ v : V, s u * s v * E u v * (z u * z v)) := by
          rw [← hE_sum]; linarith [hquad, hdiag_le, hlam_eq]
        exact nonneg_of_mul_nonneg_right hcomb hβ_pos
      have htarget : z ⬝ᵥ ((t • (1 : Matrix V V ℝ) - A) *ᵥ z) =
          t * (-(∑ v : V, z v) ^ 2 / t +
            ∑ v : V, (z v) ^ 2 + ∑ u : V, ∑ v : V, s u * s v * E u v * (z u * z v)) := by
        have hJ : (∑ v : V, z v) ^ 2 = ∑ u : V, ∑ v : V, z u * z v := by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
        have hA_quad : z ⬝ᵥ (A *ᵥ z) =
            (∑ u : V, ∑ v : V, z u * z v) -
              t * ∑ u : V, ∑ v : V, s u * s v * E u v * (z u * z v) := by
          simp only [A, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun v _ => by ring
        have hI_quad : z ⬝ᵥ ((t • (1 : Matrix V V ℝ)) *ᵥ z) = t * ∑ v : V, (z v) ^ 2 := by
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, sq, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [Matrix.sub_mulVec, dotProduct_sub, hI_quad, hA_quad, ← hJ]
        field_simp [ne_of_gt ht_pos]; ring
      rw [htarget]
      exact mul_nonneg (le_of_lt ht_pos) hbound
    split_ifs with hnn
    · have hfeas : LovaszTheta.IsSchrijverDualFeasible G t A := by
        refine ⟨hA_herm, fun u v hnadj => ?_, hA_psd⟩
        have hE_np : E u v ≤ 0 := by
          dsimp only [E, Matrix.of_apply]
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte]
            exact neg_nonpos.mpr (div_nonneg (hY_diag_ge u) (le_of_lt hβ_pos))
          · simp only [huv, ↓reduceIte]
            have h1 := hY_nonedge_ge hnn u v huv hnadj
            have h2 := hY_nonedge_ge hnn v u (Ne.symm huv) (fun h => hnadj h.symm)
            exact neg_nonpos.mpr (div_nonneg (add_nonneg h1 h2) (by linarith))
        dsimp only [A, Matrix.of_apply]
        have hmul_np : t * (s u * s v * E u v) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt (hs_pos u)) (le_of_lt (hs_pos v)))
              hE_np)
        linarith
      rw [LovaszTheta.schrijverTheta_strong_duality G]
      exact csInf_le (LovaszTheta.schrijverThetaDual_bddBelow G) ⟨A, hfeas⟩
    · have hf : withNN = false := Bool.eq_false_iff.mpr hnn
      have hfeas : LovaszTheta.IsDualFeasible G t A := by
        refine ⟨hA_herm, fun u v hnadj => ?_, hA_psd⟩
        have hE_z : E u v = 0 := by
          dsimp only [E, Matrix.of_apply]
          by_cases huv : u = v
          · subst huv; simp [hY_diag_eq hf u]
          · simp [huv, hY_nonedge_eq hf u v huv hnadj,
              hY_nonedge_eq hf v u (Ne.symm huv) (fun h => hnadj h.symm)]
        simp [A, hE_z]
      rw [LovaszTheta.lovaszTheta_eq_lovaszThetaDual G]
      exact csInf_le (LovaszTheta.lovaszThetaDual_bddBelow G) ⟨A, hfeas⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    split_ifs
    · rw [LovaszTheta.schrijverTheta_empty]; linarith
    · rw [LovaszTheta.lovaszTheta_empty]; linarith

/-- **Level-1 Upper Bridge to `LovaszTheta.lovaszTheta`:** `las(G, 1) ≤ ϑ(G)`. -/
theorem lasserreIndepOpt_one_le_lovaszTheta (G : SimpleGraph V) :
    lasserreIndepOpt G 1 ≤ LovaszTheta.lovaszTheta G := by
  rw [← LovaszTheta.lovaszThetaPrimal_eq_lovaszTheta G]
  refine csSup_le (lasserreIndepOpt_nonempty G 1) ?_
  rintro _ ⟨y, hy, rfl⟩
  set S : ℝ := ∑ v : V, y {v}
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ =>
    (lasserre_entry_mem_Icc hy (by simp)).1
  by_cases hS0 : S = 0
  · rw [hS0]
    by_cases hne : Nonempty V
    · exact le_trans zero_le_one (LovaszTheta.one_le_lovaszThetaPrimal G)
    · have : IsEmpty V := not_nonempty_iff.mp hne
      rw [LovaszTheta.lovaszThetaPrimal_empty]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let B : Matrix V V ℝ := Matrix.of fun u v => S⁻¹ * y {u, v}
    have hB_feas : LovaszTheta.IsPrimalFeasible G B := by
      refine ⟨?_, ?_, ?_⟩
      · have heq : B = S⁻¹ • (momentMatrix 1 y).submatrix
            (fun v : V => (⟨{v}, by simp⟩ : TruncSubsets V 1))
            (fun v : V => (⟨{v}, by simp⟩ : TruncSubsets V 1)) := by
          ext u v; simp [B, momentMatrix]
        rw [heq]
        exact LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt hS_pos))
          (posSemidef_submatrix hy.2.2 _)
      · simp only [Matrix.trace, Matrix.diag, B, Matrix.of_apply, Finset.pair_eq_singleton,
          ← Finset.mul_sum]
        exact inv_mul_cancel₀ (ne_of_gt hS_pos)
      · intro u v hadj; simp [B, hy.2.1 u v hadj]
    -- Schur complement of `y ∅ = 1` in `M_1(y)` gives `S^2 ≤ ∑_{u, v} y {u, v}`.
    have hschur : S ^ 2 ≤ ∑ u : V, ∑ v : V, y {u, v} := by
      let z : TruncSubsets V 1 → ℝ := fun I => if I.1 = ∅ then -S else 1
      have hq := (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg _).mp hy.2.2 |>.2 z
      have hsum_z : ∀ f : TruncSubsets V 1 → ℝ,
          ∑ I : TruncSubsets V 1, f I = f ⟨∅, Nat.zero_le 1⟩ + ∑ v : V, f ⟨{v}, by simp⟩ := by
        intro f
        let e : Option V ≃ TruncSubsets V 1 :=
          { toFun := fun o => match o with | none => ⟨∅, Nat.zero_le 1⟩ | some v => ⟨{v}, by simp⟩
            invFun := fun I => if h : I.1.Nonempty then some (Classical.choose h) else none
            left_inv := fun o => by
              cases o with
              | none => simp
              | some v =>
                have hne' : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
                simp only [hne', ↓reduceDIte]
                congr 1; exact Finset.mem_singleton.mp (Classical.choose_spec hne')
            right_inv := fun I => by
              apply Subtype.ext; dsimp only
              by_cases hne' : I.1.Nonempty
              · rw [dite_eq_left hne']
                have hch := Classical.choose_spec hne'
                have hc1 : I.1.card = 1 := le_antisymm I.2 (Finset.one_le_card.mpr hne')
                obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
                have hcheq : Classical.choose hne' = w := Finset.mem_singleton.mp (hw ▸ hch)
                change ({Classical.choose hne'} : Finset V) = I.1
                rw [hcheq, hw]
              · rw [dite_eq_right hne']
                simp [Finset.not_nonempty_iff_eq_empty.mp hne'] }
        rw [← Equiv.sum_comp e, Fintype.sum_option]
        rfl
      have heval : z ⬝ᵥ (momentMatrix 1 y *ᵥ z) =
          (∑ u : V, ∑ v : V, y {u, v}) - S ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply]
        rw [hsum_z]
        simp_rw [hsum_z]
        simp only [z, ↓reduceIte, Finset.singleton_ne_empty, Finset.empty_union,
          Finset.union_empty, hy.1, mul_one, mul_neg]
        have h2 : ∑ u : V, (-(y {u} * S) + ∑ v : V, y ({u} ∪ {v})) =
            -S ^ 2 + ∑ u : V, ∑ v : V, y {u, v} := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; change -(S * S) = -S ^ 2; ring
        have h3 : -S * (-(1 * S) + ∑ v : V, y {v}) = 0 := by
          change -S * (-(1 * S) + S) = 0; ring
        rw [h3, show ∑ u : V, (1 * (-(y {u} * S) + ∑ v : V, y ({u} ∪ {v}))) =
            ∑ u : V, (-(y {u} * S) + ∑ v : V, y ({u} ∪ {v})) from
          Finset.sum_congr rfl fun u _ => one_mul _, h2]
        ring
      linarith
    have hB_sum : S ≤ ∑ u : V, ∑ v : V, B u v := by
      have heq : ∑ u : V, ∑ v : V, B u v = S⁻¹ * ∑ u : V, ∑ v : V, y {u, v} := by
        simp only [B, Matrix.of_apply, Finset.mul_sum]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hschur (inv_nonneg.mpr (le_of_lt hS_pos))
      have hlhs : S⁻¹ * S ^ 2 = S := by field_simp [ne_of_gt hS_pos]
      linarith
    exact hB_sum.trans (le_csSup (LovaszTheta.lovaszThetaPrimal_bddAbove G) ⟨B, hB_feas, rfl⟩)

/-- **Level-1 Upper Bridge to `LovaszTheta.schrijverTheta`:** `las_+(G, 1) ≤ ϑ'(G)`. -/
theorem lasserreNNIndepOpt_one_le_schrijverTheta (G : SimpleGraph V) :
    lasserreNNIndepOpt G 1 ≤ LovaszTheta.schrijverTheta G := by
  refine csSup_le (lasserreNNIndepOpt_nonempty G 1) ?_
  rintro _ ⟨y, hy, rfl⟩
  set S : ℝ := ∑ v : V, y {v}
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ =>
    (lasserre_entry_mem_Icc hy.1 (by simp)).1
  by_cases hS0 : S = 0
  · rw [hS0]; exact LovaszTheta.schrijverTheta_nonneg G
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let B : Matrix V V ℝ := Matrix.of fun u v => S⁻¹ * y {u, v}
    have hB_feas : LovaszTheta.IsSchrijverFeasible G B := by
      refine ⟨⟨?_, ?_, ?_⟩, fun u v => ?_⟩
      · have heq : B = S⁻¹ • (momentMatrix 1 y).submatrix
            (fun v : V => (⟨{v}, by simp⟩ : TruncSubsets V 1))
            (fun v : V => (⟨{v}, by simp⟩ : TruncSubsets V 1)) := by
          ext u v; simp [B, momentMatrix]
        rw [heq]
        exact LovaszTheta.posSemidef_smul (inv_nonneg.mpr (le_of_lt hS_pos))
          (posSemidef_submatrix hy.1.2.2 _)
      · simp only [Matrix.trace, Matrix.diag, B, Matrix.of_apply, Finset.pair_eq_singleton,
          ← Finset.mul_sum]
        exact inv_mul_cancel₀ (ne_of_gt hS_pos)
      · intro u v hadj; simp [B, hy.1.2.1 u v hadj]
      · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos))
          (hy.2 {u, v} (by have := Finset.card_insert_le u ({v} : Finset V); simp at this; omega))
    have hschur : S ^ 2 ≤ ∑ u : V, ∑ v : V, y {u, v} := by
      let z : TruncSubsets V 1 → ℝ := fun I => if I.1 = ∅ then -S else 1
      have hq := (LovaszTheta.posSemidef_iff_dotProduct_mulVec_nonneg _).mp hy.1.2.2 |>.2 z
      have hsum_z : ∀ f : TruncSubsets V 1 → ℝ,
          ∑ I : TruncSubsets V 1, f I = f ⟨∅, Nat.zero_le 1⟩ + ∑ v : V, f ⟨{v}, by simp⟩ := by
        intro f
        let e : Option V ≃ TruncSubsets V 1 :=
          { toFun := fun o => match o with | none => ⟨∅, Nat.zero_le 1⟩ | some v => ⟨{v}, by simp⟩
            invFun := fun I => if h : I.1.Nonempty then some (Classical.choose h) else none
            left_inv := fun o => by
              cases o with
              | none => simp
              | some v =>
                have hne' : ({v} : Finset V).Nonempty := Finset.singleton_nonempty v
                simp only [hne', ↓reduceDIte]
                congr 1; exact Finset.mem_singleton.mp (Classical.choose_spec hne')
            right_inv := fun I => by
              apply Subtype.ext; dsimp only
              by_cases hne' : I.1.Nonempty
              · rw [dite_eq_left hne']
                have hch := Classical.choose_spec hne'
                have hc1 : I.1.card = 1 := le_antisymm I.2 (Finset.one_le_card.mpr hne')
                obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
                have hcheq : Classical.choose hne' = w := Finset.mem_singleton.mp (hw ▸ hch)
                change ({Classical.choose hne'} : Finset V) = I.1
                rw [hcheq, hw]
              · rw [dite_eq_right hne']
                simp [Finset.not_nonempty_iff_eq_empty.mp hne'] }
        rw [← Equiv.sum_comp e, Fintype.sum_option]
        rfl
      have heval : z ⬝ᵥ (momentMatrix 1 y *ᵥ z) =
          (∑ u : V, ∑ v : V, y {u, v}) - S ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, momentMatrix, Matrix.of_apply]
        rw [hsum_z]
        simp_rw [hsum_z]
        simp only [z, ↓reduceIte, Finset.singleton_ne_empty, Finset.empty_union,
          Finset.union_empty, hy.1.1, mul_one, mul_neg]
        have h2 : ∑ u : V, (-(y {u} * S) + ∑ v : V, y ({u} ∪ {v})) =
            -S ^ 2 + ∑ u : V, ∑ v : V, y {u, v} := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; change -(S * S) = -S ^ 2; ring
        have h3 : -S * (-(1 * S) + ∑ v : V, y {v}) = 0 := by
          change -S * (-(1 * S) + S) = 0; ring
        rw [h3, show ∑ u : V, (1 * (-(y {u} * S) + ∑ v : V, y ({u} ∪ {v}))) =
            ∑ u : V, (-(y {u} * S) + ∑ v : V, y ({u} ∪ {v})) from
          Finset.sum_congr rfl fun u _ => one_mul _, h2]
        ring
      linarith
    have hB_sum : S ≤ ∑ u : V, ∑ v : V, B u v := by
      have heq : ∑ u : V, ∑ v : V, B u v = S⁻¹ * ∑ u : V, ∑ v : V, y {u, v} := by
        simp only [B, Matrix.of_apply, Finset.mul_sum]
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hschur (inv_nonneg.mpr (le_of_lt hS_pos))
      have hlhs : S⁻¹ * S ^ 2 = S := by field_simp [ne_of_gt hS_pos]
      linarith
    exact hB_sum.trans (le_csSup (LovaszTheta.schrijverTheta_bddAbove G) ⟨B, hB_feas, rfl⟩)

/-- **Exact Level-1 Equivalence with Lovász's `ϑ(G)` (Laurent 2003):**
`las(G, 1) = LovaszTheta.lovaszTheta G` for every finite simple graph `G`. -/
theorem lasserreIndepOpt_one_eq_lovaszTheta (G : SimpleGraph V) :
    lasserreIndepOpt G 1 = LovaszTheta.lovaszTheta G := by
  apply le_antisymm (lasserreIndepOpt_one_le_lovaszTheta G)
  by_cases hne : Nonempty V
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : 1 ≤ lasserreIndepOpt G 1 := by
      have hv : Nonempty V := hne
      obtain ⟨v₀⟩ := hv
      have ha : 1 ≤ IndependentSets.indepNum G := by
        have := IndependentSets.card_le_indepNum (isIndepFinset_singleton G v₀)
        simpa using this
      exact le_trans (by exact_mod_cast ha)
        ((indepNum_le_lasserreNNIndepOpt G le_rfl).trans
          (lasserreNNIndepOpt_le_lasserreIndepOpt G le_rfl))
    have h := level1_dual_from_lasserre G false (t := lasserreIndepOpt G 1 + ε)
      (by linarith)
      (fun y hy _ => by
        have hle := le_csSup (lasserreIndepOpt_bddAbove G le_rfl) ⟨y, hy, rfl⟩
        change ∑ v : V, y {v} ≤ lasserreIndepOpt G 1 at hle
        linarith)
      ⟨ε, hε, fun y hy _ => by
        have hle := le_csSup (lasserreIndepOpt_bddAbove G le_rfl) ⟨y, hy, rfl⟩
        change ∑ v : V, y {v} ≤ lasserreIndepOpt G 1 at hle
        linarith⟩
    simpa using h
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [LovaszTheta.lovaszTheta_empty]
    obtain ⟨s, y, hy, rfl⟩ := lasserreIndepOpt_nonempty G 1
    exact le_csSup (lasserreIndepOpt_bddAbove G le_rfl) ⟨y, hy, by simp⟩

/-- **Exact Level-1 Equivalence with Schrijver's `ϑ'(G)` (Laurent 2003):**
`las_+(G, 1) = LovaszTheta.schrijverTheta G` for every finite simple graph `G`. -/
theorem lasserreNNIndepOpt_one_eq_schrijverTheta (G : SimpleGraph V) :
    lasserreNNIndepOpt G 1 = LovaszTheta.schrijverTheta G := by
  apply le_antisymm (lasserreNNIndepOpt_one_le_schrijverTheta G)
  by_cases hne : Nonempty V
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : 1 ≤ lasserreNNIndepOpt G 1 := by
      obtain ⟨v₀⟩ := hne
      have ha : 1 ≤ IndependentSets.indepNum G := by
        have := IndependentSets.card_le_indepNum (isIndepFinset_singleton G v₀)
        simpa using this
      exact le_trans (by exact_mod_cast ha) (indepNum_le_lasserreNNIndepOpt G le_rfl)
    have h := level1_dual_from_lasserre G true (t := lasserreNNIndepOpt G 1 + ε)
      (by linarith)
      (fun y hy hnn => by
        have hle := le_csSup (lasserreNNIndepOpt_bddAbove G le_rfl) ⟨y, ⟨hy, hnn rfl⟩, rfl⟩
        change ∑ v : V, y {v} ≤ lasserreNNIndepOpt G 1 at hle
        linarith)
      ⟨ε, hε, fun y hy hnn => by
        have hle := le_csSup (lasserreNNIndepOpt_bddAbove G le_rfl) ⟨y, ⟨hy, hnn rfl⟩, rfl⟩
        change ∑ v : V, y {v} ≤ lasserreNNIndepOpt G 1 at hle
        linarith⟩
    simpa using h
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [LovaszTheta.schrijverTheta_empty]
    obtain ⟨s, y, hy, rfl⟩ := lasserreNNIndepOpt_nonempty G 1
    exact le_csSup (lasserreNNIndepOpt_bddAbove G le_rfl) ⟨y, hy, by simp⟩

/-! ### Strict Level-2 Separation Witness on the Pentagon `C₅` -/

/-- Exact level-1 Lasserre value on `C₅`: `las(C₅, 1) = √5`. -/
theorem lasserreIndepOpt_C5_one :
    lasserreIndepOpt LovaszTheta.graphC5 1 = Real.sqrt 5 := by
  rw [lasserreIndepOpt_one_eq_lovaszTheta, LovaszTheta.lovaszTheta_C5_eq_sqrt_five]

/-- Exact level-2 Lasserre value on `C₅`: `las(C₅, 2) = 2 = α(C₅)`. -/
theorem lasserreIndepOpt_C5_two :
    lasserreIndepOpt LovaszTheta.graphC5 2 = 2 := by
  rw [lasserreIndepOpt_exact_at_alpha LovaszTheta.graphC5 (by decide)
    (by rw [LovaszTheta.indepNum_C5_eq_two]), LovaszTheta.indepNum_C5_eq_two]
  norm_num

/-- Exact level-1 nonnegative Lasserre value on `C₅`: `las_+(C₅, 1) = √5`. -/
theorem lasserreNNIndepOpt_C5_one :
    lasserreNNIndepOpt LovaszTheta.graphC5 1 = Real.sqrt 5 := by
  rw [lasserreNNIndepOpt_one_eq_schrijverTheta, LovaszTheta.schrijverTheta_C5_eq_sqrt_five]

/-- Exact level-2 nonnegative Lasserre value on `C₅`: `las_+(C₅, 2) = 2 = α(C₅)`. -/
theorem lasserreNNIndepOpt_C5_two :
    lasserreNNIndepOpt LovaszTheta.graphC5 2 = 2 := by
  rw [lasserreNNIndepOpt_exact_at_alpha LovaszTheta.graphC5 (by decide)
    (by rw [LovaszTheta.indepNum_C5_eq_two]), LovaszTheta.indepNum_C5_eq_two]
  norm_num

/-- **Strict Level-2 Separation Witness on `C₅`:**
`2 = α(C₅) = las(C₅, 2) = las_+(C₅, 2) < √5 = ϑ'(C₅) = ϑ(C₅) = las_+(C₅, 1) = las(C₅, 1)`. -/
theorem lasserre_C5_strict_level2_separation :
    (IndependentSets.indepNum LovaszTheta.graphC5 : ℝ) = lasserreIndepOpt LovaszTheta.graphC5 2 ∧
    lasserreIndepOpt LovaszTheta.graphC5 2 < lasserreIndepOpt LovaszTheta.graphC5 1 ∧
    lasserreIndepOpt LovaszTheta.graphC5 1 = LovaszTheta.lovaszTheta LovaszTheta.graphC5 ∧
    lasserreNNIndepOpt LovaszTheta.graphC5 2 < lasserreNNIndepOpt LovaszTheta.graphC5 1 ∧
    lasserreNNIndepOpt LovaszTheta.graphC5 1 = LovaszTheta.schrijverTheta LovaszTheta.graphC5 := by
  refine ⟨?_, ?_, lasserreIndepOpt_one_eq_lovaszTheta _, ?_,
    lasserreNNIndepOpt_one_eq_schrijverTheta _⟩
  · rw [LovaszTheta.indepNum_C5_eq_two, lasserreIndepOpt_C5_two]; norm_num
  · rw [lasserreIndepOpt_C5_two, lasserreIndepOpt_C5_one]
    have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  · rw [lasserreNNIndepOpt_C5_two, lasserreNNIndepOpt_C5_one]
    have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]

end LasserreMomentHierarchy

/-! ## Section 3: Finite-Group Reynolds PSD Averaging, Block-Diagonalization & `FlagSOS` Bridge

Attributed to **Karin Gatermann & Pablo A. Parrilo (2004)**, **Christine Bachoc, Dion Gijswijt,
Alexander Schrijver & Frank Vallentin (2012)**, and **Alexander A. Razborov (2007)**. -/

section SymmetryReductionAndFlagSOS

section ReynoldsOverField

variable {K G X : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Group G] [Fintype G] [Fintype X] [DecidableEq X]

/-- Predicate that `ρ : G → Matrix X X K` is an orthogonal matrix representation of `G`. -/
def IsOrthoGroupRep (ρ : G → Matrix X X K) : Prop :=
  (∀ g h : G, ρ (g * h) = ρ g * ρ h) ∧
  (∀ g : G, (ρ g)ᵀ * ρ g = 1) ∧
  (∀ g : G, ρ g * (ρ g)ᵀ = 1)

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype G] in
lemma IsOrthoGroupRep.transpose_eq_inv {ρ : G → Matrix X X K} (hρ : IsOrthoGroupRep ρ) (g : G) :
    (ρ g)ᵀ = ρ g⁻¹ := by
  have h1 : ρ 1 = 1 := by
    have hmul := congr_arg (fun M => M * (ρ 1)ᵀ) (hρ.1 1 1)
    simp only [one_mul, Matrix.mul_assoc, hρ.2.2 1, Matrix.mul_one] at hmul
    exact hmul.symm
  have hinv : ρ g * ρ g⁻¹ = 1 := by rw [← hρ.1, mul_inv_cancel, h1]
  calc (ρ g)ᵀ = (ρ g)ᵀ * (ρ g * ρ g⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = ((ρ g)ᵀ * ρ g) * ρ g⁻¹ := by rw [← Matrix.mul_assoc]
    _ = ρ g⁻¹ := by rw [hρ.2.1 g, Matrix.one_mul]

/-- **Reynolds Averaging Operator** over any ordered field `K` (e.g., `ℚ` or `ℝ`):
`reynoldsAvgRepK ρ M := (1 / |G|) ∑_{g ∈ G} ρ(g) M ρ(g)ᵀ`. -/
def reynoldsAvgRepK (ρ : G → Matrix X X K) (M : Matrix X X K) : Matrix X X K :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, ρ g * M * (ρ g)ᵀ

omit [Group G] [DecidableEq X] in
/-- Reynolds averaging preserves `FlagSOS.IsPSDMatrix` over any ordered field `K`. -/
theorem isPSDMatrix_reynoldsAvgRepK (ρ : G → Matrix X X K) {M : Matrix X X K}
    (hM : FlagSOS.IsPSDMatrix M) :
    FlagSOS.IsPSDMatrix (reynoldsAvgRepK ρ M) := by
  unfold reynoldsAvgRepK
  refine FlagSOS.psd_smul (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine FlagSOS.psd_sum Finset.univ fun g _ => ?_
  simpa [Matrix.transpose_transpose] using FlagSOS.congruence_isPSD (ρ g)ᵀ hM

omit [LinearOrder K] [IsStrictOrderedRing K] [Group G] [DecidableEq X] in
/-- Reynolds averaging preserves matrix symmetry (`Mᵀ = M`). -/
theorem isSymm_reynoldsAvgRepK (ρ : G → Matrix X X K) {M : Matrix X X K} (hM : M.IsSymm) :
    (reynoldsAvgRepK ρ M).IsSymm := by
  rw [Matrix.IsSymm, reynoldsAvgRepK, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM.eq,
    Matrix.mul_assoc]

/-- Reynolds averaging preserves matrix trace. -/
theorem trace_reynoldsAvgRepK {ρ : G → Matrix X X K} (hρ : IsOrthoGroupRep ρ)
    (M : Matrix X X K) :
    (reynoldsAvgRepK ρ M).trace = M.trace := by
  have hG_pos : (0 : K) < (Fintype.card G : K) := Nat.cast_pos.mpr Fintype.card_pos
  unfold reynoldsAvgRepK
  rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hterm : ∀ g : G, (ρ g * M * (ρ g)ᵀ).trace = M.trace := fun g => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hρ.2.1 g, Matrix.one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt hG_pos), one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Reynolds averaging produces a strictly `G`-invariant matrix. -/
theorem reynoldsAvgRepK_invariant {ρ : G → Matrix X X K} (hρ : IsOrthoGroupRep ρ)
    (M : Matrix X X K) (g : G) :
    ρ g * reynoldsAvgRepK ρ M * (ρ g)ᵀ = reynoldsAvgRepK ρ M := by
  unfold reynoldsAvgRepK
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ h : G, ρ g * (ρ h * M * (ρ h)ᵀ) * (ρ g)ᵀ =
      ρ (g * h) * M * (ρ (g * h))ᵀ := fun h => by
    rw [hρ.1 g h, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun k : G => ρ k * M * (ρ k)ᵀ)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Commutation form of `G`-invariance: `ρ(g) * R(M) = R(M) * ρ(g)`. -/
theorem reynoldsAvgRepK_comm {ρ : G → Matrix X X K} (hρ : IsOrthoGroupRep ρ)
    (M : Matrix X X K) (g : G) :
    ρ g * reynoldsAvgRepK ρ M = reynoldsAvgRepK ρ M * ρ g := by
  have h := reynoldsAvgRepK_invariant hρ M g
  calc ρ g * reynoldsAvgRepK ρ M
      = (ρ g * reynoldsAvgRepK ρ M) * ((ρ g)ᵀ * ρ g) := by rw [hρ.2.1 g, Matrix.mul_one]
    _ = (ρ g * reynoldsAvgRepK ρ M * (ρ g)ᵀ) * ρ g := by simp only [Matrix.mul_assoc]
    _ = reynoldsAvgRepK ρ M * ρ g := by rw [h]

omit [DecidableEq X] in
/-- A matrix invariant under `ρ` is a fixed point of Reynolds averaging. -/
theorem reynoldsAvgRepK_eq_self_of_invariant {ρ : G → Matrix X X K} {M : Matrix X X K}
    (hinv : ∀ g : G, ρ g * M * (ρ g)ᵀ = M) :
    reynoldsAvgRepK ρ M = M := by
  have hG_pos : (0 : K) < (Fintype.card G : K) := Nat.cast_pos.mpr Fintype.card_pos
  unfold reynoldsAvgRepK
  simp_rw [hinv]
  have hns : Fintype.card G • M = (Fintype.card G : K) • M := by
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [Finset.sum_const, Finset.card_univ, hns, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hG_pos), one_smul]

/-- Idempotence of Reynolds averaging: `R(R(M)) = R(M)`. -/
theorem reynoldsAvgRepK_idempotent {ρ : G → Matrix X X K} (hρ : IsOrthoGroupRep ρ)
    (M : Matrix X X K) :
    reynoldsAvgRepK ρ (reynoldsAvgRepK ρ M) = reynoldsAvgRepK ρ M :=
  reynoldsAvgRepK_eq_self_of_invariant (reynoldsAvgRepK_invariant hρ M)

/-- Trace inner product with any `G`-invariant matrix `C` is preserved by Reynolds averaging. -/
theorem trace_mul_reynoldsAvgRepK {ρ : G → Matrix X X K} (hρ : IsOrthoGroupRep ρ)
    {C : Matrix X X K} (hC : ∀ g : G, ρ g * C * (ρ g)ᵀ = C) (M : Matrix X X K) :
    (C * reynoldsAvgRepK ρ M).trace = (C * M).trace := by
  have hG_pos : (0 : K) < (Fintype.card G : K) := Nat.cast_pos.mpr Fintype.card_pos
  unfold reynoldsAvgRepK
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  have hterm : ∀ g : G, (C * (ρ g * M * (ρ g)ᵀ)).trace = (C * M).trace := fun g => by
    have hinv : (ρ g)ᵀ * C * ρ g = C := by
      have h := hC g⁻¹
      rw [← hρ.transpose_eq_inv g, Matrix.transpose_transpose] at h
      exact h
    calc (C * (ρ g * M * (ρ g)ᵀ)).trace
        = ((ρ g)ᵀ * (C * (ρ g * M))).trace := by
            rw [← Matrix.mul_assoc C (ρ g * M) (ρ g)ᵀ, Matrix.trace_mul_comm]
      _ = (((ρ g)ᵀ * C * ρ g) * M).trace := by simp only [Matrix.mul_assoc]
      _ = (C * M).trace := by rw [hinv]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (ne_of_gt hG_pos), one_mul]

/-- Entrywise Frobenius inner product with any symmetric `G`-invariant matrix `C` is preserved. -/
theorem frobInner_reynoldsAvgRepK {ρ : G → Matrix X X K} (hρ : IsOrthoGroupRep ρ)
    {C : Matrix X X K} (hCsym : C.IsSymm) (hC : ∀ g : G, ρ g * C * (ρ g)ᵀ = C)
    (M : Matrix X X K) :
    ∑ i : X, ∑ j : X, C i j * reynoldsAvgRepK ρ M i j = ∑ i : X, ∑ j : X, C i j * M i j := by
  have htr : ∀ A : Matrix X X K, ∑ i : X, ∑ j : X, C i j * A i j = (Cᵀ * A).trace := fun A => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hCt : ∀ g : G, ρ g * Cᵀ * (ρ g)ᵀ = Cᵀ := fun g => by
    rw [hCsym.eq]; exact hC g
  rw [htr, htr, trace_mul_reynoldsAvgRepK hρ hCt M]

/-- Permutation matrix associated with a group action `MulAction G X`. -/
def permMatK [MulAction G X] (g : G) : Matrix X X K :=
  Matrix.of fun i j => if g • j = i then 1 else 0

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype G] in
lemma permMatK_isOrthoGroupRep [MulAction G X] :
    IsOrthoGroupRep (permMatK (K := K) (G := G) (X := X)) := by
  refine ⟨fun g h => ?_, fun g => ?_, fun g => ?_⟩
  · ext i j
    simp only [permMatK, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (h • j)]
    · simp [mul_smul]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  · ext i j
    simp only [permMatK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (g • i)]
    · simp only [↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : g • j ≠ g • i := fun h => hij (MulAction.injective g h.symm)
        simp [hne, hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  · ext i j
    simp only [permMatK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (g⁻¹ • j)]
    · simp only [smul_inv_smul, ↓reduceIte, mul_one]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : g • k ≠ j := fun h => hk (by rw [← h, inv_smul_smul])
      simp [hne]
    · intro h'; exact (h' (Finset.mem_univ _)).elim

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype G] in
lemma permMatK_conj_apply [MulAction G X] (g : G) (M : Matrix X X K) (i j : X) :
    (permMatK (K := K) (G := G) (X := X) g * M * (permMatK (K := K) (G := G) (X := X) g)ᵀ) i j =
      M (g⁻¹ • i) (g⁻¹ • j) := by
  simp only [permMatK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (g⁻¹ • j)]
  · simp only [smul_inv_smul, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (g⁻¹ • i)]
    · simp
    · intro k _ hk
      have hne : g • k ≠ i := fun h => hk (by rw [← h, inv_smul_smul])
      simp [hne]
    · intro h'; exact (h' (Finset.mem_univ _)).elim
  · intro k _ hk
    have hne : g • k ≠ j := fun h => hk (by rw [← h, inv_smul_smul])
    simp [hne]
  · intro h'; exact (h' (Finset.mem_univ _)).elim

end ReynoldsOverField

section ReynoldsReal

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]

/-- **Real Orthogonal-Representation Reynolds Averaging Operator:**
`reynoldsAvgRep ρ M := (1 / |G|) ∑_{g ∈ G} ρ(g) M ρ(g)ᵀ`. -/
noncomputable def reynoldsAvgRep (ρ : G → Matrix X X ℝ) (M : Matrix X X ℝ) : Matrix X X ℝ :=
  reynoldsAvgRepK ρ M

/-- **Permutation-Action Reynolds Averaging Operator:**
`reynoldsAvg G M := (1 / |G|) ∑_{g ∈ G} P_g M P_gᵀ`. -/
noncomputable def reynoldsAvg (G : Type*) [Group G] [Fintype G] [MulAction G X]
    (M : Matrix X X ℝ) : Matrix X X ℝ :=
  reynoldsAvgRep (permMatK (K := ℝ) (G := G) (X := X)) M

lemma reynoldsAvg_apply [MulAction G X] (M : Matrix X X ℝ) (i j : X) :
    reynoldsAvg G M i j = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, M (g • i) (g • j) := by
  simp only [reynoldsAvg, reynoldsAvgRep, reynoldsAvgRepK, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  congr 1
  simp_rw [permMatK_conj_apply (K := ℝ)]
  exact Equiv.sum_comp (Equiv.inv G) (fun g : G => M (g • i) (g • j))

omit [Group G] [DecidableEq X] in
/-- Reynolds averaging preserves `Matrix.PosSemidef`. -/
theorem posSemidef_reynoldsAvgRep (ρ : G → Matrix X X ℝ) {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    (reynoldsAvgRep ρ M).PosSemidef :=
  LovaszTheta.posSemidef_smul (inv_nonneg.mpr (Nat.cast_nonneg _))
    (posSemidef_sum Finset.univ fun g _ => posSemidef_conj_right hM (ρ g))

/-- Permutation-action Reynolds averaging preserves `Matrix.PosSemidef`. -/
theorem posSemidef_reynoldsAvg [MulAction G X] {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    (reynoldsAvg G M).PosSemidef :=
  posSemidef_reynoldsAvgRep _ hM

/-- Trace preservation for real Reynolds averaging. -/
theorem trace_reynoldsAvgRep {ρ : G → Matrix X X ℝ} (hρ : IsOrthoGroupRep ρ) (M : Matrix X X ℝ) :
    (reynoldsAvgRep ρ M).trace = M.trace :=
  trace_reynoldsAvgRepK hρ M

/-- Group invariance for real Reynolds averaging. -/
theorem reynoldsAvgRep_invariant {ρ : G → Matrix X X ℝ} (hρ : IsOrthoGroupRep ρ)
    (M : Matrix X X ℝ) (g : G) :
    ρ g * reynoldsAvgRep ρ M * (ρ g)ᵀ = reynoldsAvgRep ρ M :=
  reynoldsAvgRepK_invariant hρ M g

/-- Frobenius inner-product preservation for real Reynolds averaging. -/
theorem frobInner_reynoldsAvgRep {ρ : G → Matrix X X ℝ} (hρ : IsOrthoGroupRep ρ)
    {C : Matrix X X ℝ} (hCsym : C.IsSymm) (hC : ∀ g : G, ρ g * C * (ρ g)ᵀ = C)
    (M : Matrix X X ℝ) :
    ∑ i : X, ∑ j : X, C i j * reynoldsAvgRep ρ M i j = ∑ i : X, ∑ j : X, C i j * M i j :=
  frobInner_reynoldsAvgRepK hρ hCsym hC M

/-- Trace preservation for permutation-action Reynolds averaging. -/
theorem trace_reynoldsAvg [MulAction G X] (M : Matrix X X ℝ) :
    (reynoldsAvg G M).trace = M.trace :=
  trace_reynoldsAvgRep permMatK_isOrthoGroupRep M

/-- Group invariance for permutation-action Reynolds averaging. -/
theorem reynoldsAvg_invariant [MulAction G X] (M : Matrix X X ℝ) (g : G) :
    permMatK g * reynoldsAvg G M * (permMatK g)ᵀ = reynoldsAvg G M :=
  reynoldsAvgRep_invariant permMatK_isOrthoGroupRep M g

/-- Entrywise invariance for permutation-action Reynolds averaging. -/
theorem reynoldsAvg_entry_invariant [MulAction G X] (M : Matrix X X ℝ) (g : G) (i j : X) :
    reynoldsAvg G M (g • i) (g • j) = reynoldsAvg G M i j := by
  have h := congr_fun (congr_fun (reynoldsAvg_invariant M g⁻¹) i) j
  rw [permMatK_conj_apply (K := ℝ), inv_inv] at h
  exact h

/-- Frobenius inner-product preservation for permutation-action Reynolds averaging. -/
theorem frobInner_reynoldsAvg [MulAction G X] {C : Matrix X X ℝ} (hCsym : C.IsSymm)
    (hC : ∀ g : G, ∀ i j : X, C (g • i) (g • j) = C i j) (M : Matrix X X ℝ) :
    ∑ i : X, ∑ j : X, C i j * reynoldsAvg G M i j = ∑ i : X, ∑ j : X, C i j * M i j :=
  frobInner_reynoldsAvgRep permMatK_isOrthoGroupRep hCsym
    (fun g => by ext i j; rw [permMatK_conj_apply, hC g⁻¹ i j]) M

/-- **Invariant SDP Reduction (Gatermann–Parrilo 2004, BGSV 2012):**
for any finite group `G` acting orthogonally via `ρ`, any `ρ`-invariant feasible cone `F`, and any
`ρ`-invariant objective `C`, every feasible PSD solution `M` yields a `G`-invariant feasible PSD
solution `M' = reynoldsAvgRep ρ M` with identical trace and identical objective value. -/
theorem invariant_sdp_reduction {ρ : G → Matrix X X ℝ} (hρ : IsOrthoGroupRep ρ)
    {F : Matrix X X ℝ → Prop} (hF_avg : ∀ M, F M → F (reynoldsAvgRep ρ M))
    {C : Matrix X X ℝ} (hCsym : C.IsSymm) (hC : ∀ g : G, ρ g * C * (ρ g)ᵀ = C)
    {M : Matrix X X ℝ} (hM_psd : M.PosSemidef) (hM_F : F M) :
    ∃ M' : Matrix X X ℝ,
      M'.PosSemidef ∧ F M' ∧
      (∀ g : G, ρ g * M' * (ρ g)ᵀ = M') ∧
      M'.trace = M.trace ∧
      ∑ i : X, ∑ j : X, C i j * M' i j = ∑ i : X, ∑ j : X, C i j * M i j :=
  ⟨reynoldsAvgRep ρ M, posSemidef_reynoldsAvgRep ρ hM_psd, hF_avg M hM_F,
    reynoldsAvgRep_invariant hρ M, trace_reynoldsAvgRep hρ M,
    frobInner_reynoldsAvgRep hρ hCsym hC M⟩

end ReynoldsReal

/-! ### Weighted Orthogonal Block-Diagonalization & Centralizer Vanishing -/

section BlockDiagonalization

/-- **Spectral Centralizer Vanishing Lemma:** if `T` is symmetric, commutes with `M`, and `Q k`
maps into the `λ k`-eigenspace of `T` with distinct eigenvalues `λ k ≠ λ l`, then the off-diagonal
block `(Q k)ᵀ * M * Q l` vanishes identically. -/
theorem block_zero_of_distinct_eigenvalues {R X κ : Type*} [CommRing R] [IsDomain R]
    {B : κ → Type*} [Fintype X] [∀ k, Fintype (B k)]
    {T M : Matrix X X R} (hTsym : T.IsSymm) (hcomm : T * M = M * T)
    {Q : ∀ k : κ, Matrix X (B k) R} {lam : κ → R}
    (heig : ∀ k : κ, T * Q k = lam k • Q k)
    {k l : κ} (hne : lam k ≠ lam l) :
    (Q k)ᵀ * M * Q l = 0 := by
  have h1 : lam k • ((Q k)ᵀ * M * Q l) = (Q k)ᵀ * T * M * Q l := by
    have hT : (Q k)ᵀ * T = lam k • (Q k)ᵀ := by
      have h := congr_arg Matrix.transpose (heig k)
      rw [Matrix.transpose_mul, Matrix.transpose_smul, hTsym.eq] at h
      exact h
    calc lam k • ((Q k)ᵀ * M * Q l)
        = (lam k • (Q k)ᵀ) * M * Q l := by simp [Matrix.smul_mul]
      _ = (Q k)ᵀ * T * M * Q l := by rw [← hT]
  have h2 : (Q k)ᵀ * M * T * Q l = lam l • ((Q k)ᵀ * M * Q l) := by
    calc (Q k)ᵀ * M * T * Q l
        = (Q k)ᵀ * M * (T * Q l) := by simp only [Matrix.mul_assoc]
      _ = (Q k)ᵀ * M * (lam l • Q l) := by rw [heig l]
      _ = lam l • ((Q k)ᵀ * M * Q l) := by simp [Matrix.mul_smul]
  have hsub : (lam k - lam l) • ((Q k)ᵀ * M * Q l) = 0 := by
    rw [sub_smul, h1, Matrix.mul_assoc (Q k)ᵀ T M, hcomm, ← Matrix.mul_assoc (Q k)ᵀ M T, h2,
      sub_self]
  ext a b
  have hent := congr_fun (congr_fun hsub a) b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hent
  exact (mul_eq_zero.mp hent).resolve_left (sub_ne_zero.mpr hne)

/-- Exact weighted block-reconstruction identity: if `∑ k, c k • (Q k * (Q k)ᵀ) = 1` and all
off-diagonal blocks `(Q k)ᵀ * M * Q l` vanish (`k ≠ l`), then
`M = ∑ k, (c k)^2 • (Q k * ((Q k)ᵀ * M * Q k) * (Q k)ᵀ)`. -/
theorem mat_eq_sum_weighted_blocks {R X κ : Type*} [CommRing R]
    {B : κ → Type*} [Fintype X] [Fintype κ] [∀ k, Fintype (B k)] [DecidableEq X]
    {Q : ∀ k : κ, Matrix X (B k) R} {c : κ → R}
    (hPart : ∑ k : κ, c k • (Q k * (Q k)ᵀ) = 1)
    {M : Matrix X X R}
    (hBlock : ∀ k l : κ, k ≠ l → (Q k)ᵀ * M * Q l = 0) :
    M = ∑ k : κ, (c k) ^ 2 • (Q k * ((Q k)ᵀ * M * Q k) * (Q k)ᵀ) := by
  calc M = 1 * M * 1 := by simp
    _ = (∑ k : κ, c k • (Q k * (Q k)ᵀ)) * M * (∑ l : κ, c l • (Q l * (Q l)ᵀ)) := by rw [hPart]
    _ = ∑ k : κ, ∑ l : κ, (c k * c l) • (Q k * ((Q k)ᵀ * M * Q l) * (Q l)ᵀ) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm]
    _ = ∑ k : κ, (c k) ^ 2 • (Q k * ((Q k)ᵀ * M * Q k) * (Q k)ᵀ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · rw [sq]
          · intro l _ hlk; simp [hBlock k l (Ne.symm hlk)]
          · intro h; exact (h (Finset.mem_univ k)).elim

/-- **Orthogonal Block-Diagonalization PSD Theorem (Ordered Commutative Ring Form):**
covers exact rational (`ℚ`) and real (`ℝ`) symmetry-reduced certificates with positive rational
weights `c k > 0` (avoiding irrational square-root normalizations). -/
theorem isPSDMatrix_of_orthogonal_blocks {R X κ : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {B : κ → Type*} [Fintype X] [Fintype κ] [∀ k, Fintype (B k)]
    [DecidableEq X] {Q : ∀ k : κ, Matrix X (B k) R} {c : κ → R}
    (hPart : ∑ k : κ, c k • (Q k * (Q k)ᵀ) = 1)
    {M : Matrix X X R}
    (hBlock : ∀ k l : κ, k ≠ l → (Q k)ᵀ * M * Q l = 0) :
    FlagSOS.IsPSDMatrix M ↔ ∀ k : κ, FlagSOS.IsPSDMatrix ((Q k)ᵀ * M * Q k) := by
  constructor
  · intro hM k
    exact FlagSOS.congruence_isPSD (Q k) hM
  · intro hblocks
    rw [mat_eq_sum_weighted_blocks hPart hBlock]
    refine FlagSOS.psd_sum Finset.univ fun k _ => ?_
    refine FlagSOS.psd_smul (sq_nonneg (c k)) ?_
    simpa [Matrix.transpose_transpose] using FlagSOS.congruence_isPSD (Q k)ᵀ (hblocks k)

/-- **Orthogonal Block-Diagonalization PSD Theorem (`Matrix.PosSemidef` Form):**
`M.PosSemidef ↔ ∀ k, ((Q k)ᵀ * M * Q k).PosSemidef`. -/
theorem posSemidef_of_orthogonal_blocks {X κ : Type*}
    {B : κ → Type*} [Fintype X] [Fintype κ] [∀ k, Fintype (B k)] [DecidableEq X]
    {Q : ∀ k : κ, Matrix X (B k) ℝ} {c : κ → ℝ}
    (hPart : ∑ k : κ, c k • (Q k * (Q k)ᵀ) = 1)
    {M : Matrix X X ℝ}
    (hBlock : ∀ k l : κ, k ≠ l → (Q k)ᵀ * M * Q l = 0) :
    M.PosSemidef ↔ ∀ k : κ, ((Q k)ᵀ * M * Q k).PosSemidef := by
  constructor
  · intro hM k
    exact posSemidef_conj hM (Q k)
  · intro hblocks
    rw [mat_eq_sum_weighted_blocks hPart hBlock]
    refine posSemidef_sum Finset.univ fun k _ => ?_
    exact LovaszTheta.posSemidef_smul (sq_nonneg (c k))
      (posSemidef_conj_right (hblocks k) (Q k))

end BlockDiagonalization

/-! ### Direct Bridges to `DATG.Core.FlagSOS` -/

section FlagSOSBridge

/-- **Symmetry-Reduced `FlagBlock` Gram Averaging (`invariant_sos_reduction`):**
given any finite group `G` acting orthogonally via `ρ` on the flag basis `Fin B.r` of a
`FlagSOS.FlagBlock K M` whose joint-extension coefficients are `ρ`-invariant, replacing `B.gramMat`
with its Reynolds average `reynoldsAvgRepK ρ B.gramMat` yields a `G`-invariant symmetric PSD
Gram matrix with the exact same `blockCoeff H` for every `M`-vertex digraph `H`. -/
theorem invariant_sos_reduction {K G : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Group G] [Fintype G] {M : ℕ} (B : FlagSOS.FlagBlock K M)
    {ρ : G → Matrix (Fin B.r) (Fin B.r) K} (hρ : IsOrthoGroupRep ρ)
    (hinv_joint : ∀ (H : FlagSOS.FinDigraph M) (g : G),
      let Jmat : Matrix (Fin B.r) (Fin B.r) K := Matrix.of fun i j =>
        ∑ J : FlagSOS.Flag (B.hk.trans (Nat.le_add_right B.m (B.m - B.k))) B.typeGraph,
          if FlagSOS.IsJointExt (B.basis i) (B.basis j) J then
            (FlagSOS.indDensity J.graph.toDigraph H.toDigraph : K)
          else 0
      ρ g * Jmat * (ρ g)ᵀ = Jmat) :
    let Qinv := reynoldsAvgRepK ρ B.gramMat
    FlagSOS.IsPSDMatrix Qinv ∧
    Qinv.IsSymm ∧
    (∀ g : G, ρ g * Qinv * (ρ g)ᵀ = Qinv) ∧
    (∀ H : FlagSOS.FinDigraph M,
      ∑ i : Fin B.r, ∑ j : Fin B.r,
        Qinv i j *
          (∑ J : FlagSOS.Flag (B.hk.trans (Nat.le_add_right B.m (B.m - B.k))) B.typeGraph,
            if FlagSOS.IsJointExt (B.basis i) (B.basis j) J then
              (FlagSOS.indDensity J.graph.toDigraph H.toDigraph : K)
            else 0) =
      B.blockCoeff H) := by
  have hQ_sym : B.gramMat.IsSymm := by
    rw [Matrix.IsSymm, FlagSOS.FlagBlock.gramMat, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  refine ⟨isPSDMatrix_reynoldsAvgRepK ρ B.gramMat_isPSD,
    isSymm_reynoldsAvgRepK ρ hQ_sym,
    reynoldsAvgRepK_invariant hρ B.gramMat,
    fun H => ?_⟩
  let Jmat : Matrix (Fin B.r) (Fin B.r) K := Matrix.of fun i j =>
    ∑ J : FlagSOS.Flag (B.hk.trans (Nat.le_add_right B.m (B.m - B.k))) B.typeGraph,
      if FlagSOS.IsJointExt (B.basis i) (B.basis j) J then
        (FlagSOS.indDensity J.graph.toDigraph H.toDigraph : K)
      else 0
  have hJt : ∀ g : G, ρ g * Jmatᵀ * (ρ g)ᵀ = Jmatᵀ := fun g => by
    have h := congr_arg Matrix.transpose (hinv_joint H g)
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using h
  have htr : ∀ A : Matrix (Fin B.r) (Fin B.r) K,
      ∑ i : Fin B.r, ∑ j : Fin B.r, A i j * Jmat i j = (Jmatᵀ * A).trace := fun A => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h := trace_mul_reynoldsAvgRepK hρ hJt B.gramMat
  rw [← htr, ← htr] at h
  simpa [FlagSOS.FlagBlock.blockCoeff, Jmat] using h

/-- **Symmetry-Reduced Block-Diagonal Flag-SOS Block Descriptor** over any ordered field `K`
(including exact rationals `ℚ` with zero square roots). Certifies PSDness of an invariant Gram
matrix `Q : Matrix (Fin r) (Fin r) K` via a weighted orthogonal decomposition
`∑ j, c j • (U j * (U j)ᵀ) = 1` with vanishing off-diagonal blocks and an LDLᵀ certificate on
each diagonal block. -/
structure BlockDecompBlock (K : Type*) [Field K] [LinearOrder K] (M : ℕ) where
  /-- Root type size `k`. -/
  k : ℕ
  /-- Basis flag size `m`. -/
  m : ℕ
  /-- Number of basis flags. -/
  r : ℕ
  /-- Constraint `k ≤ m`. -/
  hk : k ≤ m
  /-- Constraint `m + (m - k) ≤ M`. -/
  hM : m + (m - k) ≤ M
  /-- Root type digraph on `Fin k`. -/
  typeGraph : FlagSOS.FinDigraph k
  /-- Basis of rooted flags extending `typeGraph`. -/
  basis : Fin r → FlagSOS.Flag hk typeGraph
  /-- Target invariant Gram matrix on the flag basis. -/
  gram : Matrix (Fin r) (Fin r) K
  /-- Number of invariant / orthogonal blocks. -/
  nBlocks : ℕ
  /-- Dimension of each block subspace. -/
  bdim : Fin nBlocks → ℕ
  /-- LDLᵀ factor rank of each block. -/
  sdim : Fin nBlocks → ℕ
  /-- Intertwining block-basis matrices `U j : Matrix (Fin r) (Fin (bdim j)) K`. -/
  U : (j : Fin nBlocks) → Matrix (Fin r) (Fin (bdim j)) K
  /-- Positive/nonnegative block resolution weights `c j` (e.g., `1 / dim` over `ℚ`). -/
  c : Fin nBlocks → K
  /-- Resolution of identity: `∑ j, c j • (U j * (U j)ᵀ) = 1`. -/
  hPart : ∑ j : Fin nBlocks, c j • (U j * (U j)ᵀ) = 1
  /-- Off-diagonal block vanishing: `(U j)ᵀ * gram * U l = 0` for `j ≠ l`. -/
  hBlockZero : ∀ j l : Fin nBlocks, j ≠ l → (U j)ᵀ * gram * U l = 0
  /-- Block LDLᵀ factor matrix. -/
  blockFactor : (j : Fin nBlocks) → Matrix (Fin (sdim j)) (Fin (bdim j)) K
  /-- Block LDLᵀ diagonal weights. -/
  blockWeights : (j : Fin nBlocks) → Fin (sdim j) → K
  /-- Nonnegativity of every block diagonal weight. -/
  blockWeights_nonneg : ∀ (j : Fin nBlocks) (a : Fin (sdim j)), 0 ≤ blockWeights j a
  /-- Exact block LDLᵀ identity on each diagonal block. -/
  block_eq : ∀ j : Fin nBlocks,
    (U j)ᵀ * gram * U j =
      (blockFactor j)ᵀ * Matrix.diagonal (blockWeights j) * (blockFactor j)

/-- Exact entry expansion of `Lᵀ * diag(d) * L`. -/
private lemma ldl_entry_eq_aux {K α β : Type*} [Field K] [Fintype α] [DecidableEq α]
    (L : Matrix α β K) (d : α → K) (i j : β) :
    (Lᵀ * Matrix.diagonal d * L) i j = ∑ a : α, d a * L a i * L a j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hba => by simp [hba])
    (fun h => (h (Finset.mem_univ a)).elim)]
  simp only [ite_true]; ring

/-- Assemble a `BlockDecompBlock K M` directly into a standard `DATG.Core.FlagSOS.FlagBlock K M`
with identical Gram matrix (zero square roots required). -/
noncomputable def BlockDecompBlock.toFlagBlock {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (B : BlockDecompBlock K M) :
    FlagSOS.FlagBlock K M :=
  let s := Fintype.card (Σ j : Fin B.nBlocks, Fin (B.sdim j))
  let e : (Σ j : Fin B.nBlocks, Fin (B.sdim j)) ≃ Fin s := Fintype.equivFin _
  { k := B.k
    m := B.m
    r := B.r
    s := s
    hk := B.hk
    hM := B.hM
    typeGraph := B.typeGraph
    basis := B.basis
    factor := Matrix.of fun idx i =>
      let p := e.symm idx
      (B.blockFactor p.1 * (B.U p.1)ᵀ) p.2 i
    weights := fun idx =>
      let p := e.symm idx
      (B.c p.1) ^ 2 * B.blockWeights p.1 p.2
    weights_nonneg := fun _ =>
      mul_nonneg (sq_nonneg _) (B.blockWeights_nonneg _ _) }

/-- Exact Gram equality: `B.toFlagBlock.gramMat = B.gram`. -/
theorem BlockDecompBlock.toFlagBlock_gramMat {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (B : BlockDecompBlock K M) :
    B.toFlagBlock.gramMat = B.gram := by
  let s := Fintype.card (Σ j : Fin B.nBlocks, Fin (B.sdim j))
  let e : (Σ j : Fin B.nBlocks, Fin (B.sdim j)) ≃ Fin s := Fintype.equivFin _
  have hrecon := mat_eq_sum_weighted_blocks B.hPart B.hBlockZero
  rw [hrecon]
  refine Matrix.ext fun (i₁ i₂ : Fin B.r) => ?_
  have hL : B.toFlagBlock.gramMat i₁ i₂ =
      ∑ idx : Fin s,
        B.toFlagBlock.weights idx * B.toFlagBlock.factor idx i₁ * B.toFlagBlock.factor idx i₂ :=
    ldl_entry_eq_aux (α := Fin s) (β := Fin B.r) B.toFlagBlock.factor B.toFlagBlock.weights i₁ i₂
  have hrew : ∑ idx : Fin s,
        B.toFlagBlock.weights idx * B.toFlagBlock.factor idx i₁ * B.toFlagBlock.factor idx i₂ =
      ∑ p : Σ j : Fin B.nBlocks, Fin (B.sdim j),
        (B.c p.1) ^ 2 * B.blockWeights p.1 p.2 *
          (B.blockFactor p.1 * (B.U p.1)ᵀ) p.2 i₁ *
          (B.blockFactor p.1 * (B.U p.1)ᵀ) p.2 i₂ := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    change (B.c ((Fintype.equivFin _).symm (e p)).1) ^ 2 *
        B.blockWeights ((Fintype.equivFin _).symm (e p)).1 ((Fintype.equivFin _).symm (e p)).2 *
        (B.blockFactor ((Fintype.equivFin _).symm (e p)).1 *
          (B.U ((Fintype.equivFin _).symm (e p)).1)ᵀ) ((Fintype.equivFin _).symm (e p)).2 i₁ *
        (B.blockFactor ((Fintype.equivFin _).symm (e p)).1 *
          (B.U ((Fintype.equivFin _).symm (e p)).1)ᵀ) ((Fintype.equivFin _).symm (e p)).2 i₂ = _
    have hp : (Fintype.equivFin (Σ j : Fin B.nBlocks, Fin (B.sdim j))).symm (e p) = p :=
      Equiv.symm_apply_apply _ p
    rw [hp]
  calc B.toFlagBlock.gramMat i₁ i₂
      = ∑ p : Σ j : Fin B.nBlocks, Fin (B.sdim j),
          (B.c p.1) ^ 2 * B.blockWeights p.1 p.2 *
            (B.blockFactor p.1 * (B.U p.1)ᵀ) p.2 i₁ *
            (B.blockFactor p.1 * (B.U p.1)ᵀ) p.2 i₂ := hL.trans hrew
    _ = ∑ j : Fin B.nBlocks,
          ∑ a : Fin (B.sdim j),
            (B.c j) ^ 2 * B.blockWeights j a *
              (B.blockFactor j * (B.U j)ᵀ) a i₁ *
              (B.blockFactor j * (B.U j)ᵀ) a i₂ := Fintype.sum_sigma _
    _ = ∑ j : Fin B.nBlocks,
          (B.c j) ^ 2 * (B.U j * ((B.U j)ᵀ * B.gram * B.U j) * (B.U j)ᵀ) i₁ i₂ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [B.block_eq j]
        have hmat : B.U j * ((B.blockFactor j)ᵀ * Matrix.diagonal (B.blockWeights j) * B.blockFactor j) *
            (B.U j)ᵀ =
            (B.blockFactor j * (B.U j)ᵀ)ᵀ * Matrix.diagonal (B.blockWeights j) *
              (B.blockFactor j * (B.U j)ᵀ) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        have hblk : (B.U j * ((B.blockFactor j)ᵀ * Matrix.diagonal (B.blockWeights j) * B.blockFactor j) *
              (B.U j)ᵀ) i₁ i₂ =
            ∑ a : Fin (B.sdim j), B.blockWeights j a *
              (B.blockFactor j * (B.U j)ᵀ) a i₁ * (B.blockFactor j * (B.U j)ᵀ) a i₂ := by
          rw [hmat]
          exact ldl_entry_eq_aux (α := Fin (B.sdim j)) (β := Fin B.r)
            (B.blockFactor j * (B.U j)ᵀ) (B.blockWeights j) i₁ i₂
        rw [hblk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = (∑ j : Fin B.nBlocks, (B.c j) ^ 2 • (B.U j * ((B.U j)ᵀ * B.gram * B.U j) * (B.U j)ᵀ)) i₁ i₂ := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul]

/-- Exact `blockCoeff` equality between `B.toFlagBlock` and direct evaluation using `B.gram`. -/
lemma BlockDecompBlock.toFlagBlock_blockCoeff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (B : BlockDecompBlock K M) (H : FlagSOS.FinDigraph M) :
    B.toFlagBlock.blockCoeff H =
      ∑ i : Fin B.r, ∑ j : Fin B.r,
        B.gram i j *
          ∑ J : FlagSOS.Flag (B.hk.trans (Nat.le_add_right B.m (B.m - B.k))) B.typeGraph,
            if FlagSOS.IsJointExt (B.basis i) (B.basis j) J then
              (FlagSOS.indDensity J.graph.toDigraph H.toDigraph : K)
            else 0 := by
  unfold FlagSOS.FlagBlock.blockCoeff
  rw [B.toFlagBlock_gramMat]
  rfl

/-- Direct PSDness of the Gram matrix of any `BlockDecompBlock K M`. -/
theorem BlockDecompBlock.gram_isPSD {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (B : BlockDecompBlock K M) :
    FlagSOS.IsPSDMatrix B.gram := by
  rw [isPSDMatrix_of_orthogonal_blocks B.hPart B.hBlockZero]
  intro j
  rw [B.block_eq j]
  exact FlagSOS.ldl_isPSD (B.blockFactor j) (B.blockWeights_nonneg j)

/-- **Symmetry-Reduced Flag-SOS Certificate Checker (`flagSOS_of_invariant_block_psd`):**
given a hereditary theory predicate `theory`, linear target `target`, bound `gamma`, and a finite
list of block-diagonal LDLᵀ-certified blocks `blocks : List (BlockDecompBlock K M)` satisfying the
pointwise inequality on `theory`, produces a certified finite linear density lower bound on every
finite digraph `G` on `|V| ≥ M` vertices satisfying `theory` by compiling directly into
`DATG.Core.FlagSOS.FlagSOSCert` and `FlagSOS.flagSOS_linear_lower_bound`. -/
theorem flagSOS_of_invariant_block_psd {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ}
    (theory : FlagSOS.FinDigraph M → Prop)
    (target : FlagSOS.FinDigraph M → K)
    (gamma : K)
    (blocks : List (BlockDecompBlock K M))
    (hcert : ∀ H : FlagSOS.FinDigraph M, theory H →
      gamma + (blocks.map fun B => B.toFlagBlock.blockCoeff H).sum ≤ target H)
    {V : Type*} [Fintype V] (G : Coverage.Digraph V)
    (hG : FlagSOS.SatisfiesTheory theory G) (hMn : M ≤ Fintype.card V) :
    let cert : FlagSOS.FlagSOSCert K M :=
      { theory := theory
        target := target
        gamma := gamma
        blocks := blocks.map BlockDecompBlock.toFlagBlock
        cert_ge := fun H hH => by simpa [List.map_map, Function.comp_def] using hcert H hH }
    gamma - cert.explicitErrorConst / (Fintype.card V : K) ≤
      ∑ H : FlagSOS.FinDigraph M, target H * (FlagSOS.indDensity H.toDigraph G : K) := by
  intro cert
  exact FlagSOS.flagSOS_linear_lower_bound cert G hG hMn

/-- Concrete exact-rational `ℤ/2ℤ` block-diagonal decomposition of `FlagSOS.goodmanBlock`
(zero square roots: `U₀ = [1, 1]ᵀ`, `U₁ = [1, -1]ᵀ`, resolution weights `c₀ = c₁ = 1/2`),
verifying that the block-LDLᵀ bridge compiles identically to `FlagSOS.goodmanBlock`. -/
def goodmanBlockDecomp : BlockDecompBlock ℚ 3 where
  k := 1
  m := 2
  r := 2
  hk := by decide
  hM := by decide
  typeGraph := FlagSOS.singleFin
  basis := ![FlagSOS.edgeFlag, FlagSOS.nonEdgeFlag]
  gram := FlagSOS.goodmanBlock.gramMat
  nBlocks := 2
  bdim := ![1, 1]
  sdim := ![0, 1]
  U := fun j => match j with
    | ⟨0, _⟩ => ![![1], ![1]]
    | ⟨1, _⟩ => ![![1], ![-1]]
  c := ![1 / 2, 1 / 2]
  hPart := by
    let U0 : Matrix (Fin 2) (Fin 1) ℚ := ![![1], ![1]]
    let U1 : Matrix (Fin 2) (Fin 1) ℚ := ![![1], ![-1]]
    apply Matrix.ext
    intro i j
    rw [Fin.sum_univ_two]
    change ((1 / 2 : ℚ) • (U0 * U0ᵀ) + (1 / 2 : ℚ) • (U1 * U1ᵀ)) i j = (1 : Matrix (Fin 2) (Fin 2) ℚ) i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num [U0, U1]
  hBlockZero := by
    let gm : Matrix (Fin 2) (Fin 2) ℚ := FlagSOS.goodmanBlock.gramMat
    let gf : Matrix (Fin 1) (Fin 2) ℚ := ![![1, -1]]
    let gw : Fin 1 → ℚ := ![3 / 4]
    have hgood : ∀ x y : Fin 2, gm x y = if x = y then (3 / 4 : ℚ) else -(3 / 4 : ℚ) := by
      intro x y
      have h : (gfᵀ * Matrix.diagonal gw * gf) x y = ∑ a : Fin 1, gw a * gf a x * gf a y :=
        ldl_entry_eq_aux gf gw x y
      have heq : gm x y = (gfᵀ * Matrix.diagonal gw * gf) x y := rfl
      rw [heq, h, Fin.sum_univ_one]
      fin_cases x <;> fin_cases y <;> norm_num [gf, gw]
    let U0 : Matrix (Fin 2) (Fin 1) ℚ := ![![1], ![1]]
    let U1 : Matrix (Fin 2) (Fin 1) ℚ := ![![1], ![-1]]
    intro j l hjl
    apply Matrix.ext
    intro a b
    fin_cases j <;> fin_cases l <;> fin_cases a <;> fin_cases b
    · exact (hjl rfl).elim
    · change (U0ᵀ * gm * U1) 0 0 = 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hgood]
      norm_num [U0, U1]
    · change (U1ᵀ * gm * U0) 0 0 = 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hgood]
      norm_num [U0, U1]
    · exact (hjl rfl).elim
  blockFactor := fun j => match j with
    | ⟨0, _⟩ => Matrix.of fun a _ => a.elim0
    | ⟨1, _⟩ => ![![1]]
  blockWeights := fun j => match j with
    | ⟨0, _⟩ => fun a => a.elim0
    | ⟨1, _⟩ => ![3]
  blockWeights_nonneg := fun j a => by
    fin_cases j
    · exact a.elim0
    · fin_cases a; simp
  block_eq := fun j => by
    let gm : Matrix (Fin 2) (Fin 2) ℚ := FlagSOS.goodmanBlock.gramMat
    let gf : Matrix (Fin 1) (Fin 2) ℚ := ![![1, -1]]
    let gw : Fin 1 → ℚ := ![3 / 4]
    have hgood : ∀ x y : Fin 2, gm x y = if x = y then (3 / 4 : ℚ) else -(3 / 4 : ℚ) := by
      intro x y
      have h : (gfᵀ * Matrix.diagonal gw * gf) x y = ∑ a : Fin 1, gw a * gf a x * gf a y :=
        ldl_entry_eq_aux gf gw x y
      have heq : gm x y = (gfᵀ * Matrix.diagonal gw * gf) x y := rfl
      rw [heq, h, Fin.sum_univ_one]
      fin_cases x <;> fin_cases y <;> norm_num [gf, gw]
    let U0 : Matrix (Fin 2) (Fin 1) ℚ := ![![1], ![1]]
    let U1 : Matrix (Fin 2) (Fin 1) ℚ := ![![1], ![-1]]
    let F1 : Matrix (Fin 1) (Fin 1) ℚ := ![![1]]
    let W1 : Fin 1 → ℚ := ![3]
    apply Matrix.ext
    intro a b
    fin_cases j <;> fin_cases a <;> fin_cases b
    · let F0 : Matrix (Fin 0) (Fin 1) ℚ := Matrix.of fun r _ => r.elim0
      let W0 : Fin 0 → ℚ := fun r => r.elim0
      change (U0ᵀ * gm * U0) 0 0 = (F0ᵀ * Matrix.diagonal W0 * F0) 0 0
      rw [ldl_entry_eq_aux]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_zero,
        hgood]
      norm_num [U0]
    · change (U1ᵀ * gm * U1) 0 0 = (F1ᵀ * Matrix.diagonal W1 * F1) 0 0
      rw [ldl_entry_eq_aux]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        hgood]
      norm_num [U1, F1, W1]

/-- Sanity theorem: `goodmanBlockDecomp.toFlagBlock.gramMat = FlagSOS.goodmanBlock.gramMat`. -/
theorem goodmanBlockDecomp_gramMat_eq :
    goodmanBlockDecomp.toFlagBlock.gramMat = FlagSOS.goodmanBlock.gramMat :=
  goodmanBlockDecomp.toFlagBlock_gramMat

end FlagSOSBridge

end SymmetryReductionAndFlagSOS

end DATG.Core.LasserreHierarchy
