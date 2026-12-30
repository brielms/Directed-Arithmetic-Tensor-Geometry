/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SpectralGap
import DATG.Core.TracialSOS
import DATG.Core.IndependentSets
import DATG.Core.DPCG
import DATG.Core.TotalUnimodularity
import Mathlib.Tactic

/-!
# DATG.Core.LovaszTheta — Lovász `ϑ`-Function, SDP Strong Duality, & Sandwich Engine

Maximum-generality semidefinite programming (SDP) and orthonormal-representation engine on finite
simple graphs for Directed Arithmetic Tensor Geometry (DATG):

1. **Real PSD Matrix Toolkit & Gram Factorization (Section 1):**
   - Quadratic-form characterization of `Matrix.PosSemidef` over `ℝ`, exact spectral Gram
     factorization `exists_gram_of_posSemidef` (`B i j = w i ⬝ᵥ w j`), Frobenius trace-inner-product
     nonnegativity, entry bounds on trace-1 PSD matrices, and Kronecker product closure.
2. **Orthonormal Representations & Strong SDP Duality (Section 2):**
   - Orthonormal representations `IsOrthoRep G d u` and handle functional `lovaszTheta G`.
   - Primal PSD formulation `lovaszThetaPrimal G` and dual eigenvalue formulation `lovaszThetaDual G`.
   - Direct weak SDP duality (`lovaszThetaPrimal_le_lovaszTheta`, `lovaszTheta_le_lovaszThetaDual`)
     and self-contained **Strong SDP Duality** (`lovaszTheta_strong_duality`:
     `lovaszThetaPrimal G = lovaszTheta G ∧ lovaszTheta G = lovaszThetaDual G`) via geometric
     Hahn–Banach separation on the compact trace-1 PSD spectrahedron.
   - Isomorphism invariance (`lovaszTheta_congr`), edge antimonotonicity (`lovaszTheta_anti_mono`),
     and exact values on edgeless (`⊥`) and complete (`⊤`) graphs.
3. **Lovász Sandwich Theorem & Hypergraph Conflict-Graph Packing Bridge (Section 3):**
   - Fractional clique cover `fracCliqueCover` and integer clique cover `cliqueCover`.
   - Complete **Lovász Sandwich Theorem** (`lovasz_sandwich`:
     `α(G) ≤ ϑ(G) ≤ χ̄_f(G) ≤ χ̄(G)`).
   - **Hypergraph Conflict-Graph Bridge** (`hypergraph_nu_le_lovaszTheta_le_nuStar`):
     for any finite set system `cols : R → Finset E` with nonempty rows,
     `ν(cols) ≤ ϑ(conflictGraph cols) ≤ ν*(cols)`.
4. **Strong Product Multiplicativity, Complement Law, & Shannon Capacity (Section 4):**
   - Strong graph product `strongProd G H` (`G ⊠ H`) and `k`-th strong power `strongPow G k`.
   - Exact **Strong-Product Multiplicativity** (`lovaszTheta_strongProd`:
     `ϑ(G ⊠ H) = ϑ(G) * ϑ(H)`), power identity (`lovaszTheta_strongPow`), Shannon capacity bound
     (`indepNum_strongPow_le_lovaszTheta_pow`, `shannonCapacity_le_lovaszTheta`), complement product
     bound (`card_le_lovaszTheta_mul_compl`), self-complementary lower bound, and vertex-transitive
     complement equality (`lovaszTheta_mul_compl_eq_card_of_vertexTransitive`).
5. **Exact Pentagon Theorem & Strict SDP-over-LP Separation (Section 5):**
   - Explicit 3D Lovász umbrella `c5Umbrella` (`c5Umbrella_isOrthoRep`), exact pentagon capacity
     `lovaszTheta_C5_eq_sqrt_five` (`ϑ(C₅) = √5`), `shannonCapacity_C5_eq_sqrt_five`
     (`Θ(C₅) = √5`), `fracCliqueCover_C5_eq_five_halves` (`χ̄_f(C₅) = 5 / 2`), and strict
     sandwich separation `2 = α(C₅) < √5 = ϑ(C₅) < 5/2 = χ̄_f(C₅)`.
6. **Hoffman Spectral Bridge & Schrijver's `ϑ'(G)` (Section 6):**
   - General symmetric eigenvalue upper bound (`lovaszTheta_le_maxEig_of_dualMat`) and Lovász's
     **Hoffman Spectral Bound** for `d`-regular graphs (`lovaszTheta_le_hoffman_of_regular`:
     `ϑ(G) ≤ -n * λ_min / (d - λ_min)`).
   - **Schrijver's `ϑ'(G)`** (`schrijverTheta`, `schrijverThetaDual`): sandwich
     `α(G) ≤ ϑ'(G) ≤ ϑ(G)`, strong SDP duality (`schrijverTheta_strong_duality`), strong-product
     supermultiplicativity (`schrijverTheta_strongProd_supermul`), and exact `ϑ'(C₅) = √5`.
-/

namespace DATG.Core.LovaszTheta

open Matrix Finset
open scoped BigOperators Classical

/-! ## Section 1: Real PSD Matrix Toolkit & Gram Factorization -/

section RealPSDToolkit

variable {V : Type*} [Fintype V]

/-- Characterization of `Matrix.PosSemidef` over `ℝ` via real quadratic forms. -/
lemma posSemidef_iff_dotProduct_mulVec_nonneg (M : Matrix V V ℝ) :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  constructor
  · intro hM
    exact ⟨hM.isHermitian, fun x => by simpa [star_trivial] using hM.dotProduct_mulVec_nonneg x⟩
  · rintro ⟨hH, hq⟩
    exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x => by simpa [star_trivial] using hq x)

omit [Fintype V] in
/-- Real symmetric matrix entry symmetry from `IsHermitian`. -/
lemma isHermitian_symm {M : Matrix V V ℝ} (hM : M.IsHermitian) (i j : V) :
    M j i = M i j := by
  have h := congr_fun (congr_fun hM.eq i) j
  simpa [Matrix.conjTranspose_apply, star_trivial] using h

/-- Construct `PosSemidef` from an explicit Gram representation `M i j = w i ⬝ᵥ w j`. -/
lemma posSemidef_of_gram {d : ℕ} (w : V → Fin d → ℝ) :
    (Matrix.of fun i j : V => w i ⬝ᵥ w j).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, star_trivial, dotProduct_comm]
  · have hsum : x ⬝ᵥ ((Matrix.of fun i j : V => w i ⬝ᵥ w j) *ᵥ x) =
        ∑ k : Fin d, (∑ i : V, x i * w i k) ^ 2 := by
      calc x ⬝ᵥ ((Matrix.of fun i j : V => w i ⬝ᵥ w j) *ᵥ x)
          = ∑ i : V, ∑ j : V, ∑ k : Fin d, (x i * w i k) * (x j * w j k) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : V, ∑ k : Fin d, ∑ j : V, (x i * w i k) * (x j * w j k) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : Fin d, ∑ i : V, ∑ j : V, (x i * w i k) * (x j * w j k) := Finset.sum_comm
        _ = ∑ k : Fin d, (∑ i : V, x i * w i k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hsum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact spectral Gram factorization for real PSD matrices: every `M.PosSemidef` admits vectors
`w : V → Fin (Fintype.card V) → ℝ` such that `M i j = w i ⬝ᵥ w j`. -/
lemma exists_gram_of_posSemidef [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    ∃ w : V → Fin (Fintype.card V) → ℝ, ∀ i j : V, M i j = w i ⬝ᵥ w j := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let U : Matrix V V ℝ := hM.1.eigenvectorUnitary
  let w : V → Fin (Fintype.card V) → ℝ :=
    fun i k => Real.sqrt (hM.1.eigenvalues (e.symm k)) * U i (e.symm k)
  refine ⟨w, fun i j => ?_⟩
  have hspec := congr_fun (congr_fun (SpectralGap.spectral_eq_real hM.1) i) j
  rw [Matrix.mul_apply] at hspec
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial] at hspec
  rw [hspec]
  rw [dotProduct, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hnn : 0 ≤ hM.1.eigenvalues l := hM.eigenvalues_nonneg l
  simp only [w, Equiv.symm_apply_apply]
  calc U i l * hM.1.eigenvalues l * U j l
      = (Real.sqrt (hM.1.eigenvalues l) * Real.sqrt (hM.1.eigenvalues l)) * (U i l * U j l) := by
          rw [Real.mul_self_sqrt hnn]; ring
    _ = Real.sqrt (hM.1.eigenvalues l) * U i l * (Real.sqrt (hM.1.eigenvalues l) * U j l) := by
          ring

/-- Rank-1 outer product `u uᵀ` is PSD. -/
lemma posSemidef_vecMulVec (u : V → ℝ) : (Matrix.vecMulVec u u).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨SpectralGap.vecMulVec_isHermitian u, fun x => ?_⟩
  rw [SpectralGap.vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
  exact mul_self_nonneg (u ⬝ᵥ x)

/-- Nonnegative scalar multiple of a real PSD matrix is PSD. -/
lemma posSemidef_smul {c : ℝ} (hc : 0 ≤ c) {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    (c • M).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_nonneg] at hM ⊢
  refine ⟨SpectralGap.isHermitian_smul c hM.1, fun x => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (hM.2 x)

/-- Sum of two real PSD matrices is PSD. -/
lemma posSemidef_add {M N : Matrix V V ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (M + N).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_nonneg] at hM hN ⊢
  refine ⟨SpectralGap.isHermitian_add hM.1 hN.1, fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hM.2 x) (hN.2 x)

/-- The real identity matrix is PSD. -/
lemma posSemidef_one [DecidableEq V] : (1 : Matrix V V ℝ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨Matrix.isHermitian_one, fun x => ?_⟩
  rw [Matrix.one_mulVec]
  exact SpectralGap.dotProduct_self_nonneg x

/-- The all-ones matrix `J` is PSD. -/
lemma posSemidef_allOnesMat : (SpectralGap.allOnesMat V).PosSemidef := by
  have h : SpectralGap.allOnesMat V = Matrix.vecMulVec (SpectralGap.oneVec V) (SpectralGap.oneVec V) := by
    ext i j; simp [SpectralGap.allOnesMat, SpectralGap.oneVec, Matrix.vecMulVec_apply]
  rw [h]
  exact posSemidef_vecMulVec _

/-- Diagonal entries of a real PSD matrix are nonnegative. -/
lemma posSemidef_diag_nonneg [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosSemidef) (i : V) :
    0 ≤ M i i := by
  have h := (posSemidef_iff_dotProduct_mulVec_nonneg M).mp hM |>.2 (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- Entrywise bound `2 * |M i j| ≤ M i i + M j j` for every real PSD matrix `M`. -/
lemma two_mul_abs_entry_le_diag_add [DecidableEq V] {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (i j : V) : 2 * |M i j| ≤ M i i + M j j := by
  have hq := (posSemidef_iff_dotProduct_mulVec_nonneg M).mp hM |>.2
  have hsym : M j i = M i j := isHermitian_symm hM.isHermitian i j
  have hplus := hq (Pi.single i 1 + Pi.single j 1)
  have hminus := hq (Pi.single i 1 - Pi.single j 1)
  have heval : ∀ a b : ℝ,
      (a • Pi.single i (1 : ℝ) + b • Pi.single j 1) ⬝ᵥ
        (M *ᵥ (a • Pi.single i 1 + b • Pi.single j 1)) =
      a ^ 2 * M i i + 2 * a * b * M i j + b ^ 2 * M j j := by
    intro a b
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
    rw [h11, h22, h12, h21, hsym]
    ring
  have hp : 0 ≤ M i i + 2 * M i j + M j j := by
    have := heval 1 1
    simp only [one_smul, one_pow, one_mul, mul_one] at this
    linarith
  have hm : 0 ≤ M i i - 2 * M i j + M j j := by
    have := heval 1 (-1)
    have hsub : (1 : ℝ) • Pi.single i (1 : ℝ) + (-1 : ℝ) • Pi.single j 1 =
        Pi.single i 1 - Pi.single j 1 := by ext k; simp [sub_eq_add_neg]
    rw [hsub] at this
    linarith
  have habs : |M i j| ≤ (M i i + M j j) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Sum of all entries of a real PSD matrix is nonnegative (`1ᵀ M 1 ≥ 0`). -/
lemma sum_entries_nonneg_of_posSemidef {M : Matrix V V ℝ} (hM : M.PosSemidef) :
    0 ≤ ∑ i : V, ∑ j : V, M i j := by
  have h := (posSemidef_iff_dotProduct_mulVec_nonneg M).mp hM |>.2 (SpectralGap.oneVec V)
  simpa [dotProduct, Matrix.mulVec, SpectralGap.oneVec] using h

/-- Frobenius inner product of two real PSD matrices is nonnegative: `∑ i j, B i j * C i j ≥ 0`. -/
lemma frobInner_nonneg_of_posSemidef [DecidableEq V] {B C : Matrix V V ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) :
    0 ≤ ∑ i : V, ∑ j : V, B i j * C i j := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hB
  have hrew : ∑ i : V, ∑ j : V, B i j * C i j =
      ∑ k : Fin (Fintype.card V), (fun i => w i k) ⬝ᵥ (C *ᵥ fun j => w j k) := by
    simp only [hw, dotProduct, Matrix.mulVec]
    calc ∑ i : V, ∑ j : V, (∑ k : Fin (Fintype.card V), w i k * w j k) * C i j
        = ∑ i : V, ∑ j : V, ∑ k : Fin (Fintype.card V), w i k * (C i j * w j k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : V, ∑ k : Fin (Fintype.card V), ∑ j : V, w i k * (C i j * w j k) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin (Fintype.card V), ∑ i : V, ∑ j : V, w i k * (C i j * w j k) :=
            Finset.sum_comm
      _ = ∑ k : Fin (Fintype.card V), ∑ i : V, w i k * ∑ j : V, C i j * w j k := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  rw [hrew]
  exact Finset.sum_nonneg fun k _ =>
    (posSemidef_iff_dotProduct_mulVec_nonneg C).mp hC |>.2 (fun i => w i k)

/-- Kronecker product of two real PSD matrices is PSD. -/
lemma posSemidef_kronecker {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {B₁ : Matrix V V ℝ} {B₂ : Matrix W W ℝ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) :
    (Matrix.of fun p q : V × W => B₁ p.1 q.1 * B₂ p.2 q.2).PosSemidef := by
  obtain ⟨w₁, hw₁⟩ := exists_gram_of_posSemidef hB₁
  obtain ⟨w₂, hw₂⟩ := exists_gram_of_posSemidef hB₂
  let e : Fin (Fintype.card V) × Fin (Fintype.card W) ≃ Fin (Fintype.card V * Fintype.card W) :=
    finProdFinEquiv
  let w : V × W → Fin (Fintype.card V * Fintype.card W) → ℝ :=
    fun p k => w₁ p.1 (e.symm k).1 * w₂ p.2 (e.symm k).2
  have heq : (Matrix.of fun p q : V × W => B₁ p.1 q.1 * B₂ p.2 q.2) =
      Matrix.of fun p q : V × W => w p ⬝ᵥ w q := by
    ext p q
    simp only [Matrix.of_apply, hw₁, hw₂, dotProduct]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [w, Equiv.symm_apply_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  rw [heq]
  exact posSemidef_of_gram w

end RealPSDToolkit

/-! ## Section 2: Orthonormal Representations, Three Formulations of `ϑ(G)`, & Strong SDP Duality -/

section FormulationsAndDuality

variable {V : Type*} [Fintype V]

/-- An **orthonormal representation** of a simple graph `G` in `ℝ^d`: unit vectors `u v` for
each vertex `v : V` such that distinct non-adjacent vertices are orthogonal. -/
def IsOrthoRep (G : SimpleGraph V) (d : ℕ) (u : V → Fin d → ℝ) : Prop :=
  (∀ v : V, u v ⬝ᵥ u v = 1) ∧ ∀ x y : V, x ≠ y → ¬ G.Adj x y → u x ⬝ᵥ u y = 0

/-- Handle value `max_{v ∈ V} (c ⬝ᵥ u v)⁻²` (or `0` when `V` is empty) associated with an
orthonormal representation `u` and handle vector `c`. -/
noncomputable def orthoRepValue {d : ℕ} (u : V → Fin d → ℝ) (c : Fin d → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2}

/-- **Lovász `ϑ`-Function (Handle / Orthonormal-Representation Definition):**
`ϑ(G) = inf {t ≥ 0 | ∃ (d, u, c), IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v, 1 ≤ t * (c ⬝ᵥ u v)^2}`. -/
noncomputable def lovaszTheta (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
    IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2}

/-- Every orthonormal representation `(u, c)` with `∀ v, c ⬝ᵥ u v ≠ 0` upper-bounds `lovaszTheta G`
by its handle value `orthoRepValue u c`. -/
theorem lovaszTheta_le_orthoRepValue {G : SimpleGraph V} {d : ℕ}
    {u : V → Fin d → ℝ} {c : Fin d → ℝ}
    (hu : IsOrthoRep G d u) (hc : c ⬝ᵥ c = 1) (hne : ∀ v : V, c ⬝ᵥ u v ≠ 0) :
    lovaszTheta G ≤ orthoRepValue u c := by
  have hS_ne : {t : ℝ | 0 ≤ t ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2}.Nonempty := by
    by_cases hV : Nonempty V
    · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun v : V => ((c ⬝ᵥ u v) ^ 2)⁻¹)
      have hM_nn : 0 ≤ M := le_trans (inv_nonneg.mpr (sq_nonneg _))
        (Finset.le_sup' (fun v : V => ((c ⬝ᵥ u v) ^ 2)⁻¹) (Finset.mem_univ (Classical.arbitrary V)))
      refine ⟨M, hM_nn, fun v => ?_⟩
      have hpos : 0 < (c ⬝ᵥ u v) ^ 2 := sq_pos_of_ne_zero (hne v)
      have hle : ((c ⬝ᵥ u v) ^ 2)⁻¹ ≤ M :=
        Finset.le_sup' (fun w : V => ((c ⬝ᵥ u w) ^ 2)⁻¹) (Finset.mem_univ v)
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
      rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    · have hE : IsEmpty V := not_nonempty_iff.mp hV
      exact ⟨0, le_rfl, fun v => hE.elim v⟩
  refine le_csInf hS_ne ?_
  rintro t ⟨ht0, hb⟩
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, d, u, c, hu, hc, hb⟩

/-- Primal PSD feasibility for Lovász's SDP: `B ⪰ 0`, `tr(B) = 1`, and `B_{ij} = 0` on edges. -/
def IsPrimalFeasible (G : SimpleGraph V) (B : Matrix V V ℝ) : Prop :=
  B.PosSemidef ∧ B.trace = 1 ∧ ∀ i j : V, G.Adj i j → B i j = 0

/-- **Primal PSD Formulation of `ϑ(G)`:**
`sup {∑ i j, B i j | B ⪰ 0, tr(B) = 1, ∀ i j, G.Adj i j → B i j = 0}`. -/
noncomputable def lovaszThetaPrimal (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j}

/-- Dual SDP feasibility for Lovász's eigenvalue formulation: `A` symmetric, `A_{ij} = 1` on
all non-edges and diagonal, and `t I - A ⪰ 0`. -/
def IsDualFeasible [DecidableEq V] (G : SimpleGraph V) (t : ℝ) (A : Matrix V V ℝ) : Prop :=
  A.IsHermitian ∧ (∀ i j : V, ¬ G.Adj i j → A i j = 1) ∧ (t • (1 : Matrix V V ℝ) - A).PosSemidef

/-- **Dual Matrix-Eigenvalue Formulation of `ϑ(G)`:**
`inf {t | ∃ A, A.IsHermitian ∧ (∀ i j, ¬ G.Adj i j → A i j = 1) ∧ (t • I - A).PosSemidef}`. -/
noncomputable def lovaszThetaDual [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ A : Matrix V V ℝ, IsDualFeasible G t A}

/-- Standard-basis orthonormal representation witnessing `lovaszTheta G ≤ |V|`. -/
lemma card_mem_lovaszTheta_set (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2} := by
  by_cases hne : Nonempty V
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let u : V → Fin (Fintype.card V) → ℝ := fun v => Pi.single (e v) 1
    let c : Fin (Fintype.card V) → ℝ := fun _ => (Real.sqrt (Fintype.card V : ℝ))⁻¹
    refine ⟨le_of_lt hn_pos, Fintype.card V, u, c, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro v
      simp [u, dotProduct, Pi.single_apply]
    · intro x y hxy _
      have he : e x ≠ e y := fun h => hxy (e.injective h)
      simp only [u, dotProduct, Pi.single_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkx : k = e x
      · subst hkx; simp [he]
      · simp [hkx]
    · simp only [c, dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsq : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
      have hne0 : Real.sqrt (Fintype.card V : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      calc (Fintype.card V : ℝ) * ((Real.sqrt (Fintype.card V : ℝ))⁻¹ *
              (Real.sqrt (Fintype.card V : ℝ))⁻¹)
          = (Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ)) *
              ((Real.sqrt (Fintype.card V : ℝ))⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹) := by
              rw [hsq]
        _ = 1 := by field_simp [hne0]
    · intro v
      have hcu : c ⬝ᵥ u v = (Real.sqrt (Fintype.card V : ℝ))⁻¹ := by
        simp [c, u, dotProduct, Pi.single_apply]
      rw [hcu, inv_pow, Real.sq_sqrt (le_of_lt hn_pos), mul_inv_cancel₀ (ne_of_gt hn_pos)]
  · have hE : IsEmpty V := not_nonempty_iff.mp hne
    refine ⟨by simp, 1, fun v => hE.elim v, fun _ => 1,
      ⟨fun v => hE.elim v, fun x => hE.elim x⟩,
      by simp [dotProduct], fun v => hE.elim v⟩

omit [Fintype V] in
lemma lovaszTheta_set_bddBelow (G : SimpleGraph V) :
    BddBelow {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2} :=
  ⟨0, fun _ ht => ht.1⟩

lemma lovaszTheta_set_nonempty (G : SimpleGraph V) :
    {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
      IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2}.Nonempty :=
  ⟨_, card_mem_lovaszTheta_set G⟩

/-- Nonnegativity of `lovaszTheta G`. -/
theorem lovaszTheta_nonneg (G : SimpleGraph V) : 0 ≤ lovaszTheta G :=
  le_csInf (lovaszTheta_set_nonempty G) (fun _ ht => ht.1)

/-- Upper bound `lovaszTheta G ≤ |V|`. -/
theorem lovaszTheta_le_card (G : SimpleGraph V) : lovaszTheta G ≤ (Fintype.card V : ℝ) :=
  csInf_le (lovaszTheta_set_bddBelow G) (card_mem_lovaszTheta_set G)

/-- On an empty vertex set, `lovaszTheta G = 0`. -/
theorem lovaszTheta_empty [IsEmpty V] (G : SimpleGraph V) : lovaszTheta G = 0 := by
  apply le_antisymm _ (lovaszTheta_nonneg G)
  have h := lovaszTheta_le_card G
  simpa using h

/-- Lower bound `1 ≤ lovaszTheta G` on any nonempty finite graph. -/
theorem one_le_lovaszTheta [Nonempty V] (G : SimpleGraph V) : 1 ≤ lovaszTheta G := by
  refine le_csInf (lovaszTheta_set_nonempty G) ?_
  rintro t ⟨ht0, d, u, c, hu, hc, hbound⟩
  let v₀ : V := Classical.arbitrary V
  have hcs : (c ⬝ᵥ u v₀) ^ 2 ≤ 1 := by
    have h := SpectralGap.dotProduct_sq_le c (u v₀)
    rw [hc, hu.1 v₀, mul_one] at h
    exact h
  have h1 := hbound v₀
  nlinarith

/-- Strict positivity `0 < lovaszTheta G` on any nonempty finite graph. -/
theorem lovaszTheta_pos [Nonempty V] (G : SimpleGraph V) : 0 < lovaszTheta G :=
  lt_of_lt_of_le zero_lt_one (one_le_lovaszTheta G)

/-- Normalized identity matrix `(1 / |V|) • I` is always primal feasible on nonempty `V`. -/
lemma normId_isPrimalFeasible [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    IsPrimalFeasible G ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨posSemidef_smul (inv_nonneg.mpr (le_of_lt hn_pos)) posSemidef_one, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, Finset.sum_const, nsmul_eq_mul]
  · intro i j hadj
    simp [G.ne_of_adj hadj]

/-- **Pointwise Primal–Handle Weak Duality:**
for any primal feasible `B` and any orthonormal representation `(u, c)` of `G` with
`∀ v, 1 ≤ t * (c ⬝ᵥ u v)^2`, `∑ i j, B i j ≤ t`. -/
theorem primal_sum_le_handle_val {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : IsPrimalFeasible G B) {t : ℝ} (ht0 : 0 ≤ t)
    {d : ℕ} {u : V → Fin d → ℝ} {c : Fin d → ℝ}
    (hu : IsOrthoRep G d u) (hc : c ⬝ᵥ c = 1)
    (hbound : ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2) :
    ∑ i : V, ∑ j : V, B i j ≤ t := by
  classical
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hB.1
  let S : ℝ := ∑ i : V, ∑ j : V, B i j
  have hS_nn : 0 ≤ S := sum_entries_nonneg_of_posSemidef hB.1
  let W : Fin (Fintype.card V) → ℝ := fun k => ∑ i : V, w i k
  have hWW : W ⬝ᵥ W = S := by
    calc W ⬝ᵥ W = ∑ k : Fin (Fintype.card V), ∑ i : V, ∑ j : V, w i k * w j k := by
            simp only [W, dotProduct]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : V, ∑ k : Fin (Fintype.card V), ∑ j : V, w i k * w j k := Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, ∑ k : Fin (Fintype.card V), w i k * w j k :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = S := by simp only [S, hw, dotProduct]
  let z : V → (Fin (Fintype.card V) × Fin d) → ℝ := fun i p => w i p.1 * u i p.2
  have hzz : ∀ i j : V, z i ⬝ᵥ z j = if i = j then B i i else 0 := by
    intro i j
    have hprod : z i ⬝ᵥ z j = B i j * (u i ⬝ᵥ u j) := by
      simp only [z, dotProduct, hw, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hprod]
    by_cases hij : i = j
    · subst hij
      simp [hu.1 i]
    · simp only [hij, ↓reduceIte]
      by_cases hadj : G.Adj i j
      · simp [hB.2.2 i j hadj]
      · simp [hu.2 i j hij hadj]
  have hcu_ne : ∀ i : V, c ⬝ᵥ u i ≠ 0 := by
    intro i h0
    have h1 := hbound i
    rw [h0] at h1
    norm_num at h1
  have hinv_le : ∀ i : V, ((c ⬝ᵥ u i)⁻¹) ^ 2 ≤ t := by
    intro i
    have hsq_pos : 0 < (c ⬝ᵥ u i) ^ 2 := sq_pos_of_ne_zero (hcu_ne i)
    rw [inv_pow]
    exact (inv_le_iff_one_le_mul₀' hsq_pos).mpr (by linarith [hbound i])
  let Y : (Fin (Fintype.card V) × Fin d) → ℝ := fun p => W p.1 * c p.2
  let Z : (Fin (Fintype.card V) × Fin d) → ℝ := fun p => ∑ i : V, (c ⬝ᵥ u i)⁻¹ * z i p
  have hYY : Y ⬝ᵥ Y = S := by
    simp only [Y, dotProduct, Fintype.sum_prod_type]
    have h1 : ∑ k : Fin (Fintype.card V), ∑ l : Fin d, W k * c l * (W k * c l) =
        (W ⬝ᵥ W) * (c ⬝ᵥ c) := by
      simp only [dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, hWW, hc, mul_one]
  have hYZ : Y ⬝ᵥ Z = S := by
    have hstep : Y ⬝ᵥ Z = ∑ i : V, (c ⬝ᵥ u i)⁻¹ * (Y ⬝ᵥ z i) := by
      change ∑ p : Fin (Fintype.card V) × Fin d, Y p * ∑ i : V, (c ⬝ᵥ u i)⁻¹ * z i p = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ∑ p : Fin (Fintype.card V) × Fin d, Y p * ((c ⬝ᵥ u i)⁻¹ * z i p) =
        (c ⬝ᵥ u i)⁻¹ * ∑ p : Fin (Fintype.card V) × Fin d, Y p * z i p
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hYzi : ∀ i : V, Y ⬝ᵥ z i = (W ⬝ᵥ w i) * (c ⬝ᵥ u i) := by
      intro i
      simp only [Y, z, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hstep]
    calc ∑ i : V, (c ⬝ᵥ u i)⁻¹ * (Y ⬝ᵥ z i)
        = ∑ i : V, W ⬝ᵥ w i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hYzi i]
            field_simp [hcu_ne i]
      _ = W ⬝ᵥ W := by
            simp only [W, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = S := hWW
  have hZZ : Z ⬝ᵥ Z ≤ t := by
    have hexpand : Z ⬝ᵥ Z =
        ∑ i : V, ∑ j : V, (c ⬝ᵥ u i)⁻¹ * (c ⬝ᵥ u j)⁻¹ * (z i ⬝ᵥ z j) := by
      let α : V → ℝ := fun i => (c ⬝ᵥ u i)⁻¹
      calc Z ⬝ᵥ Z
          = ∑ p : Fin (Fintype.card V) × Fin d,
              ∑ i : V, ∑ j : V, α i * z i p * (α j * z j p) := by
              change ∑ p : Fin (Fintype.card V) × Fin d,
                (∑ i : V, α i * z i p) * (∑ j : V, α j * z j p) = _
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i : V, ∑ p : Fin (Fintype.card V) × Fin d,
              ∑ j : V, α i * z i p * (α j * z j p) := Finset.sum_comm
        _ = ∑ i : V, ∑ j : V, ∑ p : Fin (Fintype.card V) × Fin d,
              α i * z i p * (α j * z j p) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : V, ∑ j : V, α i * α j * (z i ⬝ᵥ z j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              change ∑ p, α i * z i p * (α j * z j p) = α i * α j * ∑ p, z i p * z j p
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
    rw [hexpand]
    have hdiag : ∑ i : V, ∑ j : V, (c ⬝ᵥ u i)⁻¹ * (c ⬝ᵥ u j)⁻¹ * (z i ⬝ᵥ z j) =
        ∑ i : V, ((c ⬝ᵥ u i)⁻¹) ^ 2 * B i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [hzz i i, sq]
      · intro j _ hji
        simp [hzz i j, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdiag]
    calc ∑ i : V, ((c ⬝ᵥ u i)⁻¹) ^ 2 * B i i
        ≤ ∑ i : V, t * B i i :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hinv_le i) (posSemidef_diag_nonneg hB.1 i)
      _ = t * B.trace := by rw [← Finset.mul_sum]; rfl
      _ = t := by rw [hB.2.1, mul_one]
  have hcs := SpectralGap.dotProduct_sq_le Y Z
  rw [hYZ, hYY] at hcs
  have hS2 : S ^ 2 ≤ S * t := hcs.trans (mul_le_mul_of_nonneg_left hZZ hS_nn)
  by_cases hS0 : S = 0
  · linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    nlinarith

lemma lovaszThetaPrimal_bddAbove (G : SimpleGraph V) :
    BddAbove {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j} := by
  obtain ⟨ht0, d, u, c, hu, hc, hb⟩ := card_mem_lovaszTheta_set G
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  exact primal_sum_le_handle_val hB ht0 hu hc hb

lemma lovaszThetaPrimal_nonempty [Nonempty V] (G : SimpleGraph V) :
    {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j}.Nonempty := by
  classical
  exact ⟨_, _, normId_isPrimalFeasible G, rfl⟩

lemma one_le_lovaszThetaPrimal [Nonempty V] (G : SimpleGraph V) : 1 ≤ lovaszThetaPrimal G := by
  classical
  have hmem : (1 : ℝ) ∈ {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧
      s = ∑ i : V, ∑ j : V, B i j} := by
    refine ⟨(Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ), normId_isPrimalFeasible G, ?_⟩
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact (mul_inv_cancel₀ (ne_of_gt hn_pos)).symm
  exact le_csSup (lovaszThetaPrimal_bddAbove G) hmem

lemma lovaszThetaPrimal_empty [IsEmpty V] (G : SimpleGraph V) : lovaszThetaPrimal G = 0 := by
  have hemp : {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro B ⟨hB, _⟩
    have htr : B.trace = 0 := by simp [Matrix.trace]
    linarith [hB.2.1]
  rw [lovaszThetaPrimal, hemp, Real.sSup_empty]

/-- **Weak SDP Duality (Primal `≤` Handle):** `lovaszThetaPrimal G ≤ lovaszTheta G`. -/
theorem lovaszThetaPrimal_le_lovaszTheta (G : SimpleGraph V) :
    lovaszThetaPrimal G ≤ lovaszTheta G := by
  by_cases hne : Nonempty V
  · refine csSup_le (lovaszThetaPrimal_nonempty G) ?_
    rintro _ ⟨B, hB, rfl⟩
    refine le_csInf (lovaszTheta_set_nonempty G) ?_
    rintro t ⟨ht0, d, u, c, hu, hc, hb⟩
    exact primal_sum_le_handle_val hB ht0 hu hc hb
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [lovaszThetaPrimal_empty, lovaszTheta_empty]

/-- **Pointwise Handle–Dual Weak Duality:**
every dual feasible `(t, A)` yields an orthonormal representation of `G` with handle value `≤ t`. -/
theorem lovaszTheta_le_dual_val [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    {t : ℝ} {A : Matrix V V ℝ} (hA : IsDualFeasible G t A) :
    lovaszTheta G ≤ t := by
  let v₀ : V := Classical.arbitrary V
  have ht_ge1 : 1 ≤ t := by
    have hd := posSemidef_diag_nonneg hA.2.2 v₀
    have hA0 : A v₀ v₀ = 1 := hA.2.1 v₀ v₀ (G.loopless.irrefl v₀)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
      hA0] at hd
    linarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hst_ne : Real.sqrt t ≠ 0 := ne_of_gt hst_pos
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hA.2.2
  let n := Fintype.card V
  let u : V → Fin (n + 1) → ℝ :=
    fun i => Fin.cons ((Real.sqrt t)⁻¹) (fun k => (Real.sqrt t)⁻¹ * w i k)
  let c : Fin (n + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  have hdot : ∀ i j : V, u i ⬝ᵥ u j = t⁻¹ * (1 + w i ⬝ᵥ w j) := by
    intro i j
    simp only [dotProduct, u, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hsum : ∑ k : Fin n, (Real.sqrt t)⁻¹ * w i k * ((Real.sqrt t)⁻¹ * w j k) =
        t⁻¹ * ∑ k : Fin n, w i k * w j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt ht_pos)]
      calc (Real.sqrt t)⁻¹ * w i k * ((Real.sqrt t)⁻¹ * w j k)
          = ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) * (w i k * w j k) := by ring
        _ = t⁻¹ * (w i k * w j k) := by rw [hsq]
    have h0 : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt ht_pos)]
    rw [h0, hsum]
    ring
  have hortho : IsOrthoRep G (n + 1) u := by
    refine ⟨fun i => ?_, fun i j hij hnadj => ?_⟩
    · rw [hdot i i]
      have hwi : w i ⬝ᵥ w i = t - 1 := by
        have h := (hw i i).symm
        have hAi : A i i = 1 := hA.2.1 i i (G.loopless.irrefl i)
        simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, hAi] using h
      rw [hwi]
      field_simp [ne_of_gt ht_pos]
      ring
    · rw [hdot i j]
      have hwij : w i ⬝ᵥ w j = -1 := by
        have h := (hw i j).symm
        have hAij : A i j = 1 := hA.2.1 i j hnadj
        simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, hAij] using h
      rw [hwij]
      ring
  have hc1 : c ⬝ᵥ c = 1 := by
    simp [c, dotProduct, Fin.sum_univ_succ]
  have hbound : ∀ i : V, 1 ≤ t * (c ⬝ᵥ u i) ^ 2 := by
    intro i
    have hcu : c ⬝ᵥ u i = (Real.sqrt t)⁻¹ := by
      simp [c, u, dotProduct, Fin.sum_univ_succ]
    rw [hcu, inv_pow, Real.sq_sqrt (le_of_lt ht_pos), mul_inv_cancel₀ (ne_of_gt ht_pos)]
  exact csInf_le (lovaszTheta_set_bddBelow G) ⟨le_of_lt ht_pos, n + 1, u, c, hortho, hc1, hbound⟩

/-- Dual feasible set is bounded below by `1` on nonempty `V`. -/
lemma lovaszThetaDual_bddBelow [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    BddBelow {t : ℝ | ∃ A : Matrix V V ℝ, IsDualFeasible G t A} := by
  refine ⟨1, ?_⟩
  rintro t ⟨A, hA⟩
  let v₀ : V := Classical.arbitrary V
  have hd := posSemidef_diag_nonneg hA.2.2 v₀
  have hA0 : A v₀ v₀ = 1 := hA.2.1 v₀ v₀ (G.loopless.irrefl v₀)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    hA0] at hd
  linarith

/-- Dual feasible set is always nonempty (witnessed by `A = J` and `t = |V|`). -/
lemma allOnes_isDualFeasible [DecidableEq V] (G : SimpleGraph V) :
    IsDualFeasible G (Fintype.card V : ℝ) (SpectralGap.allOnesMat V) := by
  refine ⟨posSemidef_allOnesMat.isHermitian, fun _ _ _ => rfl, ?_⟩
  rw [posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul _ Matrix.isHermitian_one)
      posSemidef_allOnesMat.isHermitian, fun x => ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have hJ : x ⬝ᵥ (SpectralGap.allOnesMat V *ᵥ x) = (x ⬝ᵥ SpectralGap.oneVec V) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, SpectralGap.allOnesMat, SpectralGap.oneVec,
      Matrix.of_apply, one_mul, mul_one, sq, ← Finset.sum_mul]
  rw [hJ]
  have hcs := SpectralGap.dotProduct_sq_le x (SpectralGap.oneVec V)
  rw [SpectralGap.oneVec_dotProduct_self] at hcs
  linarith

lemma lovaszThetaDual_nonempty [DecidableEq V] (G : SimpleGraph V) :
    {t : ℝ | ∃ A : Matrix V V ℝ, IsDualFeasible G t A}.Nonempty :=
  ⟨(Fintype.card V : ℝ), SpectralGap.allOnesMat V, allOnes_isDualFeasible G⟩

lemma lovaszThetaDual_empty [DecidableEq V] [IsEmpty V] (G : SimpleGraph V) :
    lovaszThetaDual G = 0 := by
  have huniv : {t : ℝ | ∃ A : Matrix V V ℝ, IsDualFeasible G t A} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨0, Matrix.isHermitian_zero, fun i => IsEmpty.elim ‹IsEmpty V› i, ?_⟩
    rw [posSemidef_iff_dotProduct_mulVec_nonneg]
    exact ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul _ Matrix.isHermitian_one)
      Matrix.isHermitian_zero, fun x => by simp [dotProduct]⟩
  rw [lovaszThetaDual, huniv]
  exact Real.sInf_of_not_bddBelow (by
    rintro ⟨b, hb⟩
    have := hb (Set.mem_univ (b - 1))
    linarith)

/-- **Weak SDP Duality (Handle `≤` Dual):** `lovaszTheta G ≤ lovaszThetaDual G`. -/
theorem lovaszTheta_le_lovaszThetaDual [DecidableEq V] (G : SimpleGraph V) :
    lovaszTheta G ≤ lovaszThetaDual G := by
  by_cases hne : Nonempty V
  · refine le_csInf (lovaszThetaDual_nonempty G) ?_
    rintro t ⟨A, hA⟩
    exact lovaszTheta_le_dual_val hA
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [lovaszTheta_empty, lovaszThetaDual_empty]

/-- **Pointwise Primal–Dual Weak Duality (2-line trace pairing):**
for every primal feasible `B` and dual feasible `(t, A)`, `∑ i j, B i j ≤ t`. -/
theorem primal_sum_le_dual_val [DecidableEq V] {G : SimpleGraph V} {B A : Matrix V V ℝ} {t : ℝ}
    (hB : IsPrimalFeasible G B) (hA : IsDualFeasible G t A) :
    ∑ i : V, ∑ j : V, B i j ≤ t := by
  have hnn := frobInner_nonneg_of_posSemidef hB.1 hA.2.2
  have hrew : ∑ i : V, ∑ j : V, B i j * (t • (1 : Matrix V V ℝ) - A) i j =
      t - ∑ i : V, ∑ j : V, B i j := by
    have h1 : ∑ i : V, ∑ j : V, B i j * (t • (1 : Matrix V V ℝ)) i j = t := by
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      calc ∑ i : V, B i i * t = t * B.trace := by
              simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = t := by rw [hB.2.1, mul_one]
    have h2 : ∑ i : V, ∑ j : V, B i j * A i j = ∑ i : V, ∑ j : V, B i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : G.Adj i j
      · simp [hB.2.2 i j hadj]
      · simp [hA.2.1 i j hadj]
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2]
  linarith

/-- **Weak SDP Duality (Primal `≤` Dual):** `lovaszThetaPrimal G ≤ lovaszThetaDual G`. -/
theorem lovaszThetaPrimal_le_lovaszThetaDual [DecidableEq V] (G : SimpleGraph V) :
    lovaszThetaPrimal G ≤ lovaszThetaDual G :=
  (lovaszThetaPrimal_le_lovaszTheta G).trans (lovaszTheta_le_lovaszThetaDual G)

/-! ### Self-Contained Strong SDP Duality via Compact Spectrahedron Separation -/

/-- Convert a flattened entry function `V × V → ℝ` to a square matrix `Matrix V V ℝ`. -/
private def flatToMat (b : V × V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => b (i, j)

/-- The compact convex spectrahedron of real trace-1 PSD matrices viewed in `V × V → ℝ`. -/
private def psdTraceOneSet (V : Type*) [Fintype V] : Set (V × V → ℝ) :=
  {b | (flatToMat b).PosSemidef ∧ (flatToMat b).trace = 1}

private lemma convex_psdTraceOneSet (V : Type*) [Fintype V] : Convex ℝ (psdTraceOneSet V) := by
  intro b₁ hb₁ b₂ hb₂ α β hα hβ hαβ
  have hmat : flatToMat (α • b₁ + β • b₂) = α • flatToMat b₁ + β • flatToMat b₂ := by
    ext i j; simp [flatToMat]
  refine ⟨?_, ?_⟩
  · rw [hmat]
    exact posSemidef_add (posSemidef_smul hα hb₁.1) (posSemidef_smul hβ hb₂.1)
  · rw [hmat, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hb₁.2, hb₂.2,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, hαβ]

private lemma isClosed_psdTraceOneSet (V : Type*) [Fintype V] :
    IsClosed (psdTraceOneSet V) := by
  have hsym : IsClosed {b : V × V → ℝ | (flatToMat b).IsHermitian} := by
    have : {b : V × V → ℝ | (flatToMat b).IsHermitian} =
        ⋂ p : V × V, {b : V × V → ℝ | b (p.2, p.1) = b (p.1, p.2)} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h p; exact isHermitian_symm h p.1 p.2
      · intro h; ext i j; simpa [flatToMat, Matrix.conjTranspose_apply, star_trivial] using h (i, j)
    rw [this]
    exact isClosed_iInter fun p => isClosed_eq (continuous_apply (p.2, p.1)) (continuous_apply (p.1, p.2))
  have hquad : IsClosed {b : V × V → ℝ | ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (flatToMat b *ᵥ x)} := by
    have : {b : V × V → ℝ | ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (flatToMat b *ᵥ x)} =
        ⋂ x : V → ℝ, {b : V × V → ℝ | 0 ≤ ∑ i : V, ∑ j : V, x i * (b (i, j) * x j)} := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, dotProduct, Matrix.mulVec, flatToMat,
        Matrix.of_apply, Finset.mul_sum]
    rw [this]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply (i, j)).mul continuous_const)
  have htr : IsClosed {b : V × V → ℝ | (flatToMat b).trace = 1} := by
    have : {b : V × V → ℝ | (flatToMat b).trace = 1} =
        {b : V × V → ℝ | ∑ i : V, b (i, i) = 1} := rfl
    rw [this]
    exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply (i, i)) continuous_const
  have heq : psdTraceOneSet V =
      ({b : V × V → ℝ | (flatToMat b).IsHermitian} ∩
       {b : V × V → ℝ | ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (flatToMat b *ᵥ x)}) ∩
      {b : V × V → ℝ | (flatToMat b).trace = 1} := by
    ext b
    simp only [psdTraceOneSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
      posSemidef_iff_dotProduct_mulVec_nonneg]
  rw [heq]
  exact (hsym.inter hquad).inter htr

private lemma isCompact_psdTraceOneSet (V : Type*) [Fintype V] [DecidableEq V] :
    IsCompact (psdTraceOneSet V) := by
  have hsub : psdTraceOneSet V ⊆ Set.univ.pi (fun _ : V × V => Set.Icc (-1 : ℝ) 1) := by
    intro b hb p _
    have hdiag_le : ∀ k : V, flatToMat b k k ≤ 1 := fun k => by
      have hle : flatToMat b k k ≤ ∑ l : V, flatToMat b l l :=
        Finset.single_le_sum (fun l _ => posSemidef_diag_nonneg hb.1 l) (Finset.mem_univ k)
      have htr : ∑ l : V, flatToMat b l l = 1 := hb.2
      linarith
    have habs : 2 * |flatToMat b p.1 p.2| ≤ flatToMat b p.1 p.1 + flatToMat b p.2 p.2 :=
      two_mul_abs_entry_le_diag_add hb.1 p.1 p.2
    have h1 : |b p| ≤ 1 := by
      have : |flatToMat b p.1 p.2| ≤ 1 := by linarith [hdiag_le p.1, hdiag_le p.2]
      simpa [flatToMat] using this
    exact abs_le.mp h1
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_psdTraceOneSet V) hsub

/-- **Strong SDP Duality (`Dual ≤ Primal`):** for every finite simple graph `G`,
`lovaszThetaDual G ≤ lovaszThetaPrimal G`.
Proved self-containedly via `geometric_hahn_banach_compact_closed` on the compact trace-1 PSD
spectrahedron, with Slater point `(1 / |V|) • I`. -/
theorem lovaszThetaDual_le_lovaszThetaPrimal [DecidableEq V] (G : SimpleGraph V) :
    lovaszThetaDual G ≤ lovaszThetaPrimal G := by
  by_cases hne : Nonempty V
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := lovaszThetaPrimal G + ε
    have ht_gt : lovaszThetaPrimal G < t := by linarith
    have ht_gt1 : 1 < t := lt_of_le_of_lt (one_le_lovaszThetaPrimal G) ht_gt
    -- Map the compact spectrahedron `K` to `(edge entries, ∑ B - t)`.
    let K : Set (V × V → ℝ) := psdTraceOneSet V
    let Φ : (V × V → ℝ) → (V × V → ℝ) × ℝ :=
      fun b => (fun p => if G.Adj p.1 p.2 then b p else 0, (∑ p : V × V, b p) - t)
    have hΦ_cont : Continuous Φ := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_pi fun p => by
          by_cases h : G.Adj p.1 p.2
          · simpa [h] using continuous_apply p
          · simpa [h] using (continuous_const : Continuous (fun _ : V × V → ℝ => (0 : ℝ)))
      · exact (continuous_finsetSum _ fun p _ => continuous_apply p).sub continuous_const
    have hC_comp : IsCompact (Φ '' K) := (isCompact_psdTraceOneSet V).image hΦ_cont
    have hC_conv : Convex ℝ (Φ '' K) := by
      rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ α β hα hβ hαβ
      refine ⟨α • b₁ + β • b₂, convex_psdTraceOneSet V hb₁ hb₂ hα hβ hαβ, ?_⟩
      apply Prod.ext
      · ext p
        simp only [Φ, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      · simp only [Φ, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ p : V × V, (α * b₁ p + β * b₂ p) =
            α * (∑ p : V × V, b₁ p) + β * (∑ p : V × V, b₂ p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum]
        calc α * (∑ p : V × V, b₁ p) + β * (∑ p : V × V, b₂ p) - t
            = α * (∑ p : V × V, b₁ p) + β * (∑ p : V × V, b₂ p) - (α + β) * t := by
                rw [hαβ, one_mul]
          _ = α * ((∑ p : V × V, b₁ p) - t) + β * ((∑ p : V × V, b₂ p) - t) := by ring
    let D : Set ((V × V → ℝ) × ℝ) := {z | z.1 = 0 ∧ 0 ≤ z.2}
    have hD_closed : IsClosed D :=
      (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd)
    have hD_conv : Convex ℝ D := by
      intro z₁ hz₁ z₂ hz₂ α β hα hβ _
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, hz₁.1, hz₂.1, smul_zero, add_zero]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith [hz₁.2, hz₂.2]
    have hdisj : Disjoint (Φ '' K) D := by
      rw [Set.disjoint_left]
      rintro _ ⟨b, hbK, rfl⟩ ⟨hzero, hge0⟩
      have hfeas : IsPrimalFeasible G (flatToMat b) := by
        refine ⟨hbK.1, hbK.2, fun i j hadj => ?_⟩
        have h0 := congr_fun hzero (i, j)
        simpa [Φ, hadj, flatToMat] using h0
      have hle : ∑ i : V, ∑ j : V, flatToMat b i j ≤ lovaszThetaPrimal G :=
        le_csSup (lovaszThetaPrimal_bddAbove G) ⟨flatToMat b, hfeas, rfl⟩
      have hsum_eq : ∑ p : V × V, b p = ∑ i : V, ∑ j : V, flatToMat b i j := by
        rw [Fintype.sum_prod_type]; rfl
      dsimp only [Φ] at hge0
      linarith
    -- Separate compact convex `Φ '' K` from closed convex `D`.
    obtain ⟨f, u, v, hfC, huv, hfD⟩ :=
      geometric_hahn_banach_compact_closed hC_conv hC_comp hD_conv hD_closed hdisj
    have hv_neg : v < 0 := by
      have h0 : ((0 : V × V → ℝ), (0 : ℝ)) ∈ D := ⟨rfl, le_rfl⟩
      have hfv := hfD _ h0
      have hf0 : f ((0 : V × V → ℝ), (0 : ℝ)) = 0 := map_zero f
      linarith
    have hu_neg : u < 0 := lt_trans huv hv_neg
    let Y : V → V → ℝ := fun i j => f (Pi.single (i, j) 1, 0)
    let β : ℝ := f (0, 1)
    have hf_decomp : ∀ z : (V × V → ℝ) × ℝ, f z = (∑ p : V × V, Y p.1 p.2 * z.1 p) + β * z.2 := by
      intro ⟨z1, z2⟩
      have hz : (z1, z2) =
          (∑ p : V × V, z1 p • (Pi.single p (1 : ℝ), (0 : ℝ))) + z2 • ((0 : V × V → ℝ), (1 : ℝ)) := by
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
      · refine Finset.sum_congr rfl fun p _ => by dsimp only [Y]; ring
      · dsimp only [β]; ring
    -- Slater point `b₀ = (1 / |V|) • I ∈ K` has `Φ b₀ = (0, 1 - t)`, forcing `β > 0`.
    let b₀ : V × V → ℝ := fun p => if p.1 = p.2 then (Fintype.card V : ℝ)⁻¹ else 0
    have hb₀_mat : flatToMat b₀ = (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ) := by
      ext i j; simp [flatToMat, b₀, Matrix.one_apply]
    have hb₀K : b₀ ∈ K := by
      have hfeas0 := normId_isPrimalFeasible G
      exact ⟨hb₀_mat ▸ hfeas0.1, hb₀_mat ▸ hfeas0.2.1⟩
    have hΦb₀ : Φ b₀ = (0, 1 - t) := by
      apply Prod.ext
      · ext p
        simp only [Φ, b₀, Pi.zero_apply]
        by_cases hadj : G.Adj p.1 p.2
        · simp [hadj, G.ne_of_adj hadj]
        · simp [hadj]
      · dsimp only [Φ]
        have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hsum0 : ∑ p : V × V, b₀ p = 1 := by
          rw [Fintype.sum_prod_type]
          simp only [b₀, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          exact mul_inv_cancel₀ (ne_of_gt hn_pos)
        rw [hsum0]
    have hβ_pos : 0 < β := by
      have hfb₀ : f (Φ b₀) < u := hfC _ ⟨b₀, hb₀K, rfl⟩
      rw [hΦb₀, hf_decomp] at hfb₀
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hfb₀
      nlinarith
    -- Construct the symmetric dual matrix `A`.
    let A : Matrix V V ℝ := Matrix.of fun i j =>
      if G.Adj i j then 1 + (Y i j + Y j i) / (2 * β) else 1
    have hA_feas : IsDualFeasible G t A := by
      refine ⟨?_, fun i j hnadj => by simp [A, hnadj], ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply]
        by_cases h : G.Adj i j
        · simp [h, h.symm, add_comm]
        · have h' : ¬ G.Adj j i := fun hji => h hji.symm
          simp [h, h']
      · rw [posSemidef_iff_dotProduct_mulVec_nonneg]
        refine ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul _ Matrix.isHermitian_one) ?_,
          fun x => ?_⟩
        · ext i j
          simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply]
          by_cases h : G.Adj i j
          · simp [h, h.symm, add_comm]
          · have h' : ¬ G.Adj j i := fun hji => h hji.symm
            simp [h, h']
        · by_cases hx0 : x = 0
          · subst hx0; simp
          · have hxx_pos : 0 < x ⬝ᵥ x := (SpectralGap.dotProduct_self_pos_iff x).mpr hx0
            let bx : V × V → ℝ := fun p => (x ⬝ᵥ x)⁻¹ * (x p.1 * x p.2)
            have hbx_mat : flatToMat bx = (x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x := by
              ext i j; simp [flatToMat, bx, Matrix.vecMulVec_apply]
            have hbxK : bx ∈ K := by
              refine ⟨?_, ?_⟩
              · rw [hbx_mat]
                exact posSemidef_smul (inv_nonneg.mpr (le_of_lt hxx_pos)) (posSemidef_vecMulVec x)
              · rw [hbx_mat, Matrix.trace_smul, smul_eq_mul]
                have htr : (Matrix.vecMulVec x x).trace = x ⬝ᵥ x := rfl
                rw [htr, inv_mul_cancel₀ (ne_of_gt hxx_pos)]
            have hfbx : f (Φ bx) < u := hfC _ ⟨bx, hbxK, rfl⟩
            rw [hf_decomp] at hfbx
            have hsym_sum : ∑ p : V × V, Y p.1 p.2 * (if G.Adj p.1 p.2 then bx p else 0) =
                ∑ i : V, ∑ j : V, (if G.Adj i j then (Y i j + Y j i) / 2 * bx (i, j) else 0) := by
              rw [Fintype.sum_prod_type]
              have hswap : ∑ i : V, ∑ j : V, Y i j * (if G.Adj i j then bx (i, j) else 0) =
                  ∑ i : V, ∑ j : V, Y j i * (if G.Adj i j then bx (i, j) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                have hbx_sym : bx (j, i) = bx (i, j) := by simp [bx, mul_comm]
                by_cases h : G.Adj i j
                · simp [h, h.symm, hbx_sym]
                · have h' : ¬ G.Adj j i := fun hji => h hji.symm
                  simp [h, h']
              have h2 : 2 * ∑ i : V, ∑ j : V, Y i j * (if G.Adj i j then bx (i, j) else 0) =
                  ∑ i : V, ∑ j : V, (if G.Adj i j then (Y i j + Y j i) * bx (i, j) else 0) := by
                have hadd : (∑ i : V, ∑ j : V, Y i j * (if G.Adj i j then bx (i, j) else 0)) +
                    (∑ i : V, ∑ j : V, Y j i * (if G.Adj i j then bx (i, j) else 0)) =
                    ∑ i : V, ∑ j : V, (if G.Adj i j then (Y i j + Y j i) * bx (i, j) else 0) := by
                  simp only [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  split_ifs <;> ring
                linarith
              have hdiv : ∑ i : V, ∑ j : V, (if G.Adj i j then (Y i j + Y j i) / 2 * bx (i, j) else 0) =
                  (∑ i : V, ∑ j : V, (if G.Adj i j then (Y i j + Y j i) * bx (i, j) else 0)) / 2 := by
                simp only [Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> ring
              linarith
            have hA_bx : β * (∑ i : V, ∑ j : V, A i j * bx (i, j) - t) < 0 := by
              have hrew : β * (∑ i : V, ∑ j : V, A i j * bx (i, j) - t) =
                  (∑ p : V × V, Y p.1 p.2 * (if G.Adj p.1 p.2 then bx p else 0)) +
                    β * ((∑ p : V × V, bx p) - t) := by
                rw [hsym_sum, Fintype.sum_prod_type]
                have hsplit : ∑ i : V, ∑ j : V, A i j * bx (i, j) =
                    (∑ i : V, ∑ j : V, bx (i, j)) +
                    ∑ i : V, ∑ j : V, (if G.Adj i j then (Y i j + Y j i) / (2 * β) * bx (i, j) else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [A, Matrix.of_apply]
                  split_ifs <;> ring
                rw [hsplit]
                have hmulβ : β * ∑ i : V, ∑ j : V,
                    (if G.Adj i j then (Y i j + Y j i) / (2 * β) * bx (i, j) else 0) =
                    ∑ i : V, ∑ j : V, (if G.Adj i j then (Y i j + Y j i) / 2 * bx (i, j) else 0) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  split_ifs
                  · field_simp [ne_of_gt hβ_pos]
                  · ring
                linarith
              dsimp only [Φ] at hfbx
              linarith
            have hlt : ∑ i : V, ∑ j : V, A i j * bx (i, j) < t := by
              have : ∑ i : V, ∑ j : V, A i j * bx (i, j) - t < 0 :=
                neg_of_mul_neg_right hA_bx (le_of_lt hβ_pos)
              linarith
            have hquad_eq : ∑ i : V, ∑ j : V, A i j * bx (i, j) =
                (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) := by
              simp only [bx, dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [hquad_eq] at hlt
            have hxAx : x ⬝ᵥ (A *ᵥ x) < t * (x ⬝ᵥ x) := by
              have := mul_lt_mul_of_pos_left hlt hxx_pos
              rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hxx_pos), one_mul] at this
              linarith
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
              dotProduct_smul, smul_eq_mul]
            linarith
    exact csInf_le (lovaszThetaDual_bddBelow G) ⟨A, hA_feas⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [lovaszThetaDual_empty, lovaszThetaPrimal_empty]

/-- **Lovász Strong SDP Duality Theorem:** the Primal PSD, Orthonormal-Handle, and Dual
Eigenvalue formulations of `ϑ(G)` are identically equal for every finite simple graph `G`. -/
theorem lovaszTheta_strong_duality [DecidableEq V] (G : SimpleGraph V) :
    lovaszThetaPrimal G = lovaszTheta G ∧ lovaszTheta G = lovaszThetaDual G := by
  have h1 := lovaszThetaPrimal_le_lovaszTheta G
  have h2 := lovaszTheta_le_lovaszThetaDual G
  have h3 := lovaszThetaDual_le_lovaszThetaPrimal G
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm h2 (h3.trans h1)⟩

theorem lovaszThetaPrimal_eq_lovaszTheta [DecidableEq V] (G : SimpleGraph V) :
    lovaszThetaPrimal G = lovaszTheta G :=
  (lovaszTheta_strong_duality G).1

theorem lovaszTheta_eq_lovaszThetaDual [DecidableEq V] (G : SimpleGraph V) :
    lovaszTheta G = lovaszThetaDual G :=
  (lovaszTheta_strong_duality G).2

/-! ### Structural Invariances & Extremal Graphs -/

omit [Fintype V] in
/-- Graph isomorphism invariance of `lovaszTheta`. -/
theorem lovaszTheta_congr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : lovaszTheta G = lovaszTheta H := by
  have hset :
      {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
        IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2} =
      {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : W → Fin d → ℝ) (c : Fin d → ℝ),
        IsOrthoRep H d u ∧ c ⬝ᵥ c = 1 ∧ ∀ w : W, 1 ≤ t * (c ⬝ᵥ u w) ^ 2} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht0, d, u, c, hu, hc, hb⟩
      refine ⟨ht0, d, fun w => u (e.symm w), c, ⟨fun w => hu.1 (e.symm w), fun x y hxy hnadj => ?_⟩,
        hc, fun w => hb (e.symm w)⟩
      exact hu.2 (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))
        (fun hadj => hnadj (e.symm.map_adj_iff.mp hadj))
    · rintro ⟨ht0, d, u, c, hu, hc, hb⟩
      refine ⟨ht0, d, fun v => u (e v), c, ⟨fun v => hu.1 (e v), fun x y hxy hnadj => ?_⟩,
        hc, fun v => hb (e v)⟩
      exact hu.2 (e x) (e y) (fun h => hxy (e.injective h))
        (fun hadj => hnadj (e.map_adj_iff.mp hadj))
  rw [lovaszTheta, lovaszTheta, hset]

/-- Antimonotonicity of `lovaszTheta`: adding edges cannot increase `ϑ(G)`. -/
theorem lovaszTheta_anti_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    lovaszTheta G₂ ≤ lovaszTheta G₁ := by
  refine le_csInf (lovaszTheta_set_nonempty G₁) ?_
  rintro t ⟨ht0, d, u, c, hu, hc, hb⟩
  refine csInf_le (lovaszTheta_set_bddBelow G₂) ⟨ht0, d, u, c, ⟨hu.1, fun x y hxy hnadj => ?_⟩, hc, hb⟩
  exact hu.2 x y hxy (fun hadj => hnadj (h hadj))

/-- On the edgeless graph `⊥`, `lovaszTheta ⊥ = |V|`. -/
theorem lovaszTheta_bot : lovaszTheta (⊥ : SimpleGraph V) = (Fintype.card V : ℝ) := by
  apply le_antisymm (lovaszTheta_le_card ⊥)
  by_cases hne : Nonempty V
  · classical
    rw [← lovaszThetaPrimal_eq_lovaszTheta]
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let B : Matrix V V ℝ := (Fintype.card V : ℝ)⁻¹ • SpectralGap.allOnesMat V
    have hB : IsPrimalFeasible (⊥ : SimpleGraph V) B := by
      refine ⟨posSemidef_smul (inv_nonneg.mpr (le_of_lt hn_pos)) posSemidef_allOnesMat, ?_,
        fun _ _ h => False.elim h⟩
      simp [B, Matrix.trace, Matrix.diag, SpectralGap.allOnesMat, Finset.sum_const, nsmul_eq_mul]
    have hsum : ∑ i : V, ∑ j : V, B i j = (Fintype.card V : ℝ) := by
      simp only [B, Matrix.smul_apply, smul_eq_mul, SpectralGap.allOnesMat, Matrix.of_apply,
        mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [ne_of_gt hn_pos]
    exact le_csSup (lovaszThetaPrimal_bddAbove ⊥) ⟨B, hB, hsum.symm⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [lovaszTheta_empty]

/-- On the complete graph `⊤` on nonempty `V`, `lovaszTheta ⊤ = 1`. -/
theorem lovaszTheta_top [Nonempty V] : lovaszTheta (⊤ : SimpleGraph V) = 1 := by
  apply le_antisymm _ (one_le_lovaszTheta ⊤)
  refine csInf_le (lovaszTheta_set_bddBelow ⊤)
    ⟨zero_le_one, 1, fun _ _ => 1, fun _ => 1, ⟨fun _ => by simp [dotProduct], fun x y hxy hnadj => ?_⟩,
      by simp [dotProduct], fun _ => by simp [dotProduct]⟩
  exact absurd hxy hnadj

end FormulationsAndDuality

/-! ## Section 3: Lovász Sandwich Theorem & Hypergraph Conflict-Graph Packing Bridge -/

section SandwichAndHypergraph

variable {V : Type*} [Fintype V]

/-- Predicate that `K : Finset V` is a clique of `G`. -/
def IsCliqueFinset (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v

/-- A fractional clique cover assigns nonnegative weights `y K ≥ 0` supported on cliques of `G`
such that every vertex `v` is covered to total weight at least `1`. -/
def IsFracCliqueCover [DecidableEq V] (G : SimpleGraph V) (y : Finset V → ℝ) : Prop :=
  (∀ K : Finset V, 0 ≤ y K) ∧
  (∀ K : Finset V, ¬ IsCliqueFinset G K → y K = 0) ∧
  (∀ v : V, 1 ≤ ∑ K : Finset V, if v ∈ K then y K else 0)

/-- **Fractional Clique Cover Number `χ̄_f(G)`:**
minimum total weight `∑ K, y K` of a fractional clique cover of `G`. -/
noncomputable def fracCliqueCover [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sInf {s : ℝ | ∃ y : Finset V → ℝ, IsFracCliqueCover G y ∧ s = ∑ K : Finset V, y K}

/-- **Integer Clique Cover Number `χ̄(G)`:**
minimum number `m` of cliques of `G` whose union covers `V`. -/
noncomputable def cliqueCover (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ C : Fin m → Finset V,
    (∀ r : Fin m, IsCliqueFinset G (C r)) ∧ ∀ v : V, ∃ r : Fin m, v ∈ C r}

/-- Singleton cliques form a valid fractional clique cover of weight `|V|`. -/
lemma singleton_isFracCliqueCover [DecidableEq V] (G : SimpleGraph V) :
    ∃ y : Finset V → ℝ, IsFracCliqueCover G y ∧ ∑ K : Finset V, y K = (Fintype.card V : ℝ) := by
  let y : Finset V → ℝ := fun K => if K.card = 1 then 1 else 0
  refine ⟨y, ⟨fun K => by dsimp only [y]; split_ifs <;> norm_num, fun K hnc => ?_, fun v => ?_⟩, ?_⟩
  · dsimp only [y]
    split_ifs with h1
    · exfalso; apply hnc
      intro u hu v hv huv
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv
    · rfl
  · have hle : (if v ∈ ({v} : Finset V) then y {v} else 0) ≤
        ∑ K : Finset V, if v ∈ K then y K else 0 :=
      Finset.single_le_sum (f := fun K : Finset V => if v ∈ K then y K else 0)
        (fun K _ => by dsimp only [y]; split_ifs <;> norm_num) (Finset.mem_univ ({v} : Finset V))
    simpa [y] using hle
  · have hfilt : Finset.univ.filter (fun K : Finset V => K.card = 1) =
        Finset.univ.image (fun v : V => ({v} : Finset V)) := by
      ext K
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h1; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩; simp
    calc ∑ K : Finset V, y K
        = ∑ K ∈ Finset.univ.filter (fun K : Finset V => K.card = 1), (1 : ℝ) := by
            rw [Finset.sum_filter]
      _ = ((Finset.univ.filter (fun K : Finset V => K.card = 1)).card : ℝ) := by simp
      _ = ((Finset.univ.image (fun v : V => ({v} : Finset V))).card : ℝ) := by rw [hfilt]
      _ = (Fintype.card V : ℝ) := by
            rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
              Finset.card_univ]

lemma fracCliqueCover_bddBelow [DecidableEq V] (G : SimpleGraph V) :
    BddBelow {s : ℝ | ∃ y : Finset V → ℝ, IsFracCliqueCover G y ∧ s = ∑ K : Finset V, y K} :=
  ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact Finset.sum_nonneg fun K _ => hy.1 K⟩

lemma fracCliqueCover_nonempty [DecidableEq V] (G : SimpleGraph V) :
    {s : ℝ | ∃ y : Finset V → ℝ, IsFracCliqueCover G y ∧ s = ∑ K : Finset V, y K}.Nonempty := by
  obtain ⟨y, hy, hsum⟩ := singleton_isFracCliqueCover G
  exact ⟨_, y, hy, hsum.symm⟩

/-- **Lower Sandwich Bound:** `α(G) ≤ ϑ(G)`. -/
theorem indepNum_le_lovaszTheta (G : SimpleGraph V) :
    (IndependentSets.indepNum G : ℝ) ≤ lovaszTheta G := by
  classical
  obtain ⟨I, hI, hcard⟩ := IndependentSets.exists_maxIndep G
  rw [← hcard]
  by_cases hI0 : I.card = 0
  · rw [hI0, Nat.cast_zero]; exact lovaszTheta_nonneg G
  · have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
    let ind : V → ℝ := SpectralGap.indVec I
    let B : Matrix V V ℝ := (I.card : ℝ)⁻¹ • Matrix.vecMulVec ind ind
    have hB : IsPrimalFeasible G B := by
      refine ⟨posSemidef_smul (inv_nonneg.mpr (le_of_lt hI_pos)) (posSemidef_vecMulVec ind), ?_, ?_⟩
      · simp only [B, Matrix.trace_smul, smul_eq_mul]
        have htr : (Matrix.vecMulVec ind ind).trace = (I.card : ℝ) := by
          simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using
            SpectralGap.indVec_dotProduct_self I
        rw [htr, inv_mul_cancel₀ (ne_of_gt hI_pos)]
      · intro u v hadj
        simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ind, SpectralGap.indVec]
        by_cases hu : u ∈ I
        · by_cases hv : v ∈ I
          · exact absurd hadj (hI u hu v hv)
          · simp [hv]
        · simp [hu]
    have hsum : ∑ i : V, ∑ j : V, B i j = (I.card : ℝ) := by
      simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ind, SpectralGap.indVec]
      have h1 : ∑ i : V, ∑ j : V, (I.card : ℝ)⁻¹ *
            ((if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then 1 else 0)) =
          (I.card : ℝ)⁻¹ * ((∑ i : V, if i ∈ I then (1 : ℝ) else 0) *
            (∑ j : V, if j ∈ I then (1 : ℝ) else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hcard_sum : (∑ i : V, if i ∈ I then (1 : ℝ) else 0) = (I.card : ℝ) := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun i : V => i ∈ I) = I := by ext i; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, hcard_sum]
      field_simp [ne_of_gt hI_pos]
    calc (I.card : ℝ)
        ≤ lovaszThetaPrimal G := le_csSup (lovaszThetaPrimal_bddAbove G) ⟨B, hB, hsum.symm⟩
      _ ≤ lovaszTheta G := lovaszThetaPrimal_le_lovaszTheta G

/-- **Pointwise Primal–Fractional Clique Cover Bound (Gram Cauchy–Schwarz):**
for any primal feasible `B` and fractional clique cover `y`, `∑ i j, B i j ≤ ∑ K, y K`. -/
theorem primal_sum_le_fracCliqueCover_sum [DecidableEq V] {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : IsPrimalFeasible G B) {y : Finset V → ℝ} (hy : IsFracCliqueCover G y) :
    ∑ i : V, ∑ j : V, B i j ≤ ∑ K : Finset V, y K := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hB.1
  let cov : V → ℝ := fun v => ∑ K : Finset V, if v ∈ K then y K else 0
  have hcov_ge1 : ∀ v : V, 1 ≤ cov v := hy.2.2
  have hcov_pos : ∀ v : V, 0 < cov v := fun v => lt_of_lt_of_le zero_lt_one (hcov_ge1 v)
  let W : Fin (Fintype.card V) → ℝ := fun p => ∑ i : V, w i p
  let z : Finset V → Fin (Fintype.card V) → ℝ := fun K p => ∑ i ∈ K, (cov i)⁻¹ * w i p
  have hW_eq : ∀ p : Fin (Fintype.card V), W p = ∑ K : Finset V, y K * z K p := by
    intro p
    have h1 : ∑ K : Finset V, y K * z K p =
        ∑ K : Finset V, ∑ i : V, if i ∈ K then y K * ((cov i)⁻¹ * w i p) else 0 := by
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [z, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : V => i ∈ K) = K := by ext i; simp
      rw [hf]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∑ K : Finset V, (if i ∈ K then y K * ((cov i)⁻¹ * w i p) else 0) =
        (∑ K : Finset V, if i ∈ K then y K else 0) * ((cov i)⁻¹ * w i p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
    rw [h2]
    change w i p = cov i * ((cov i)⁻¹ * w i p)
    field_simp [ne_of_gt (hcov_pos i)]
  have hWW : W ⬝ᵥ W = ∑ i : V, ∑ j : V, B i j := by
    calc W ⬝ᵥ W = ∑ p : Fin (Fintype.card V), ∑ i : V, ∑ j : V, w i p * w j p := by
            simp only [W, dotProduct]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : V, ∑ p : Fin (Fintype.card V), ∑ j : V, w i p * w j p := Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, ∑ p : Fin (Fintype.card V), w i p * w j p :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, B i j := by simp only [hw, dotProduct]
  -- Coordinatewise Cauchy–Schwarz: `(W p)^2 ≤ (∑ K, y K) * (∑ K, y K * (z K p)^2)`.
  have hcoord : ∀ p : Fin (Fintype.card V),
      (W p) ^ 2 ≤ (∑ K : Finset V, y K) * (∑ K : Finset V, y K * (z K p) ^ 2) := by
    intro p
    rw [hW_eq p]
    have hrew : ∑ K : Finset V, y K * z K p =
        ∑ K : Finset V, Real.sqrt (y K) * (Real.sqrt (y K) * z K p) := by
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hy.1 K)]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset V))
      (fun K => Real.sqrt (y K)) (fun K => Real.sqrt (y K) * z K p)
    have hsq1 : ∑ K : Finset V, (Real.sqrt (y K)) ^ 2 = ∑ K : Finset V, y K :=
      Finset.sum_congr rfl fun K _ => Real.sq_sqrt (hy.1 K)
    have hsq2 : ∑ K : Finset V, (Real.sqrt (y K) * z K p) ^ 2 =
        ∑ K : Finset V, y K * (z K p) ^ 2 :=
      Finset.sum_congr rfl fun K _ => by rw [mul_pow, Real.sq_sqrt (hy.1 K)]
    rwa [hsq1, hsq2] at hcs
  -- On every clique `K`, `{w i : i ∈ K}` are pairwise orthogonal, so `z K ⬝ᵥ z K = ∑ i ∈ K, (cov i)⁻² * B i i`.
  have hz_orth : ∀ K : Finset V,
      y K * (z K ⬝ᵥ z K) = y K * ∑ i ∈ K, ((cov i)⁻¹) ^ 2 * B i i := by
    intro K
    by_cases hcl : IsCliqueFinset G K
    · congr 1
      have hexp : z K ⬝ᵥ z K =
          ∑ i ∈ K, ∑ j ∈ K, (cov i)⁻¹ * (cov j)⁻¹ * B i j := by
        let γ : V → ℝ := fun i => (cov i)⁻¹
        calc z K ⬝ᵥ z K
            = ∑ p : Fin (Fintype.card V), ∑ i ∈ K, ∑ j ∈ K,
                γ i * w i p * (γ j * w j p) := by
                change ∑ p : Fin (Fintype.card V),
                  (∑ i ∈ K, γ i * w i p) * (∑ j ∈ K, γ j * w j p) = _
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ i ∈ K, ∑ p : Fin (Fintype.card V), ∑ j ∈ K,
                γ i * w i p * (γ j * w j p) := Finset.sum_comm
          _ = ∑ i ∈ K, ∑ j ∈ K, ∑ p : Fin (Fintype.card V),
                γ i * w i p * (γ j * w j p) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i ∈ K, ∑ j ∈ K, γ i * γ j * B i j := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hw i j]
                change ∑ p, γ i * w i p * (γ j * w j p) = γ i * γ j * ∑ p, w i p * w j p
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => by ring
      rw [hexp]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · ring
      · intro j hj hji
        have hadj : G.Adj i j := hcl i hi j hj (Ne.symm hji)
        simp [hB.2.2 i j hadj]
      · intro h; exact absurd hi h
    · simp [hy.2.1 K hcl]
  have hsum_z : ∑ K : Finset V, y K * (z K ⬝ᵥ z K) ≤ 1 := by
    calc ∑ K : Finset V, y K * (z K ⬝ᵥ z K)
        = ∑ K : Finset V, y K * ∑ i ∈ K, ((cov i)⁻¹) ^ 2 * B i i :=
            Finset.sum_congr rfl fun K _ => hz_orth K
      _ = ∑ K : Finset V, ∑ i : V, if i ∈ K then y K * (((cov i)⁻¹) ^ 2 * B i i) else 0 := by
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hf : Finset.univ.filter (fun i : V => i ∈ K) = K := by ext i; simp
            rw [hf]
      _ = ∑ i : V, (cov i) * (((cov i)⁻¹) ^ 2 * B i i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [cov]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
      _ = ∑ i : V, (cov i)⁻¹ * B i i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp [ne_of_gt (hcov_pos i)]
      _ ≤ ∑ i : V, 1 * B i i := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right ?_ (posSemidef_diag_nonneg hB.1 i)
            exact (inv_le_one_iff₀.mpr (Or.inr (hcov_ge1 i)))
      _ = B.trace := by simp [Matrix.trace, Matrix.diag]
      _ = 1 := hB.2.1
  have hsum_coord : W ⬝ᵥ W ≤ (∑ K : Finset V, y K) * ∑ K : Finset V, y K * (z K ⬝ᵥ z K) := by
    calc W ⬝ᵥ W = ∑ p : Fin (Fintype.card V), (W p) ^ 2 := SpectralGap.dotProduct_self_eq_sum_sq W
      _ ≤ ∑ p : Fin (Fintype.card V),
            (∑ K : Finset V, y K) * (∑ K : Finset V, y K * (z K p) ^ 2) :=
            Finset.sum_le_sum fun p _ => hcoord p
      _ = (∑ K : Finset V, y K) * ∑ p : Fin (Fintype.card V), ∑ K : Finset V, y K * (z K p) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (∑ K : Finset V, y K) * ∑ K : Finset V, y K * (z K ⬝ᵥ z K) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [← Finset.mul_sum, ← SpectralGap.dotProduct_self_eq_sum_sq]
  have hy_sum_nn : 0 ≤ ∑ K : Finset V, y K := Finset.sum_nonneg fun K _ => hy.1 K
  calc ∑ i : V, ∑ j : V, B i j
      = W ⬝ᵥ W := hWW.symm
    _ ≤ (∑ K : Finset V, y K) * ∑ K : Finset V, y K * (z K ⬝ᵥ z K) := hsum_coord
    _ ≤ (∑ K : Finset V, y K) * 1 := mul_le_mul_of_nonneg_left hsum_z hy_sum_nn
    _ = ∑ K : Finset V, y K := mul_one _

/-- **Upper Sandwich Bound (SDP tighter than LP):** `ϑ(G) ≤ χ̄_f(G)`. -/
theorem lovaszTheta_le_fracCliqueCover [DecidableEq V] (G : SimpleGraph V) :
    lovaszTheta G ≤ fracCliqueCover G := by
  rw [← lovaszThetaPrimal_eq_lovaszTheta]
  by_cases hne : Nonempty V
  · refine le_csInf (fracCliqueCover_nonempty G) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine csSup_le (lovaszThetaPrimal_nonempty G) ?_
    rintro _ ⟨B, hB, rfl⟩
    exact primal_sum_le_fracCliqueCover_sum hB hy
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [lovaszThetaPrimal_empty]
    exact le_csInf (fracCliqueCover_nonempty G)
      (by rintro _ ⟨y, hy, rfl⟩; exact Finset.sum_nonneg fun K _ => hy.1 K)

/-- Fractional clique cover is at most the integer clique cover number: `χ̄_f(G) ≤ χ̄(G)`. -/
theorem fracCliqueCover_le_cliqueCover [DecidableEq V] (G : SimpleGraph V) :
    fracCliqueCover G ≤ (cliqueCover G : ℝ) := by
  have hne_cov : {m : ℕ | ∃ C : Fin m → Finset V,
      (∀ r : Fin m, IsCliqueFinset G (C r)) ∧ ∀ v : V, ∃ r : Fin m, v ∈ C r}.Nonempty := by
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨Fintype.card V, fun r => {e.symm r}, fun r u hu v hv huv => ?_, fun v => ⟨e v, by simp⟩⟩
    simp only [Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  obtain ⟨C, hC_cl, hC_cov⟩ := Nat.sInf_mem hne_cov
  let m := cliqueCover G
  let y : Finset V → ℝ := fun K => ∑ r : Fin m, if C r = K then (1 : ℝ) else 0
  have hy : IsFracCliqueCover G y := by
    refine ⟨fun K => Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num, fun K hnc => ?_, fun v => ?_⟩
    · refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with heq
      · exact absurd (heq ▸ hC_cl r) hnc
      · rfl
    · obtain ⟨r₀, hr₀⟩ := hC_cov v
      have hterm : (1 : ℝ) ≤ y (C r₀) := by
        calc (1 : ℝ) = if C r₀ = C r₀ then (1 : ℝ) else 0 := by simp
          _ ≤ ∑ r : Fin m, if C r = C r₀ then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun r : Fin m => if C r = C r₀ then (1 : ℝ) else 0)
                  (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ r₀)
      have hle : (if v ∈ C r₀ then y (C r₀) else 0) ≤
          ∑ K : Finset V, if v ∈ K then y K else 0 :=
        Finset.single_le_sum (f := fun K : Finset V => if v ∈ K then y K else 0)
          (fun K _ => by
            split_ifs
            · exact Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
            · exact le_rfl) (Finset.mem_univ (C r₀))
      simp only [hr₀, ↓reduceIte] at hle
      linarith
  have hsum : ∑ K : Finset V, y K = (m : ℝ) := by
    dsimp only [y]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  exact csInf_le (fracCliqueCover_bddBelow G) ⟨y, hy, hsum.symm⟩

/-- **Integer Clique Cover Upper Bound:** `ϑ(G) ≤ χ̄(G)`. -/
theorem lovaszTheta_le_cliqueCover (G : SimpleGraph V) :
    lovaszTheta G ≤ (cliqueCover G : ℝ) := by
  classical
  exact (lovaszTheta_le_fracCliqueCover G).trans (fracCliqueCover_le_cliqueCover G)

/-- **Full Lovász Sandwich Theorem:**
`α(G) ≤ ϑ(G) ≤ χ̄_f(G) ≤ χ̄(G)` for every finite simple graph `G`. -/
theorem lovasz_sandwich [DecidableEq V] (G : SimpleGraph V) :
    (IndependentSets.indepNum G : ℝ) ≤ lovaszTheta G ∧
    lovaszTheta G ≤ fracCliqueCover G ∧
    fracCliqueCover G ≤ (cliqueCover G : ℝ) :=
  ⟨indepNum_le_lovaszTheta G, lovaszTheta_le_fracCliqueCover G, fracCliqueCover_le_cliqueCover G⟩

/-! ### Hypergraph Conflict-Graph Packing Bridge -/

section HypergraphBridge

variable {R E : Type*} [Fintype R] [Fintype E] [DecidableEq R] [DecidableEq E]

/-- **Conflict Graph** of a finite set system `cols : R → Finset E`: distinct rows `r₁ ≠ r₂` are
adjacent iff `cols r₁` and `cols r₂` intersect. -/
def conflictGraph (cols : R → Finset E) : SimpleGraph R where
  Adj r₁ r₂ := r₁ ≠ r₂ ∧ ¬ Disjoint (cols r₁) (cols r₂)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun hd => h hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `{0, 1}` incidence matrix of a finite set system `cols : R → Finset E`. -/
def incidenceMat (cols : R → Finset E) : R → E → ℝ :=
  fun r e => if e ∈ cols r then 1 else 0

/-- Integer packing number `ν(cols)`: maximum cardinality of a pairwise-disjoint family of rows. -/
noncomputable def hypergraphNu (cols : R → Finset E) : ℕ :=
  (Finset.univ.powerset.filter fun P : Finset R =>
    ∀ r₁ ∈ P, ∀ r₂ ∈ P, r₁ ≠ r₂ → Disjoint (cols r₁) (cols r₂)).sup Finset.card

omit [Fintype E] in
/-- Pairwise-disjoint hypergraph packings coincide identically with independent sets of the
conflict graph: `ν(cols) = α(conflictGraph cols)`. -/
theorem hypergraphNu_eq_indepNum_conflictGraph (cols : R → Finset E) :
    hypergraphNu cols = IndependentSets.indepNum (conflictGraph cols) := by
  unfold hypergraphNu IndependentSets.indepNum
  congr 1
  ext P
  simp [Finset.mem_filter, conflictGraph]

/-- Every fractional hypergraph transversal pushes forward along element-stars to a fractional
clique cover of `conflictGraph cols` of the same weight, giving
`χ̄_f(conflictGraph cols) ≤ τ*(incidenceMat cols)`. -/
theorem fracCliqueCover_conflictGraph_le_tauStar (cols : R → Finset E)
    (hcov_ne : {s : ℝ | ∃ x : E → ℝ, DPCG.IsCover (incidenceMat cols) x ∧ s = ∑ e : E, x e}.Nonempty) :
    fracCliqueCover (conflictGraph cols) ≤ DPCG.tauStar (incidenceMat cols) := by
  refine le_csInf hcov_ne ?_
  rintro _ ⟨x, hx, rfl⟩
  let star : E → Finset R := fun e => Finset.univ.filter fun r : R => e ∈ cols r
  have hstar_cl : ∀ e : E, IsCliqueFinset (conflictGraph cols) (star e) := by
    intro e r₁ hr₁ r₂ hr₂ hne
    refine ⟨hne, Finset.not_disjoint_iff.mpr ⟨e, ?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp hr₁).2
    · exact (Finset.mem_filter.mp hr₂).2
  let y : Finset R → ℝ := fun K => ∑ e : E, if star e = K then x e else 0
  have hy : IsFracCliqueCover (conflictGraph cols) y := by
    refine ⟨fun K => Finset.sum_nonneg fun e _ => by split_ifs; exact hx.1 e; exact le_rfl,
      fun K hnc => ?_, fun r => ?_⟩
    · refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with heq
      · exact absurd (heq ▸ hstar_cl e) hnc
      · rfl
    · have hrew : (∑ K : Finset R, if r ∈ K then y K else 0) =
          DPCG.matVec (incidenceMat cols) x r := by
        dsimp only [y, DPCG.matVec, incidenceMat]
        have h1 : ∑ K : Finset R, (if r ∈ K then ∑ e : E, (if star e = K then x e else 0) else 0) =
            ∑ K : Finset R, ∑ e : E, if r ∈ K ∧ star e = K then x e else 0 := by
          refine Finset.sum_congr rfl fun K _ => ?_
          by_cases hrK : r ∈ K
          · simp [hrK]
          · simp [hrK]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        have h2 : ∑ K : Finset R, (if r ∈ K ∧ star e = K then x e else 0) =
            if r ∈ star e then x e else 0 := by
          rw [Finset.sum_eq_single (star e)]
          · simp
          · intro K _ hKne; simp [Ne.symm hKne]
          · intro h; exact absurd (Finset.mem_univ (star e)) h
        rw [h2]
        simp [star]
      rw [hrew]
      exact hx.2 r
  have hsum : ∑ K : Finset R, y K = ∑ e : E, x e := by
    dsimp only [y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => by simp
  exact csInf_le (fracCliqueCover_bddBelow (conflictGraph cols)) ⟨y, hy, hsum.symm⟩

/-- **Hypergraph Conflict-Graph Packing Bridge:**
for every finite set system `cols : R → Finset E` with nonempty rows,
`ν(cols) ≤ ϑ(conflictGraph cols) ≤ ν*(cols)`. -/
theorem hypergraph_nu_le_lovaszTheta_le_nuStar (cols : R → Finset E)
    (hrow : ∀ r : R, (cols r).Nonempty) :
    (hypergraphNu cols : ℝ) ≤ lovaszTheta (conflictGraph cols) ∧
    lovaszTheta (conflictGraph cols) ≤ DPCG.nuStar (incidenceMat cols) := by
  refine ⟨?_, ?_⟩
  · rw [hypergraphNu_eq_indepNum_conflictGraph]
    exact indepNum_le_lovaszTheta (conflictGraph cols)
  · by_cases hR : Nonempty R
    · let r₀ : R := Classical.arbitrary R
      obtain ⟨e₀, _⟩ := hrow r₀
      have : Nonempty E := ⟨e₀⟩
      have hrow_pos : ∀ r : R, 0 < ∑ e : E, incidenceMat cols r e := by
        intro r
        obtain ⟨e, he⟩ := hrow r
        refine Finset.sum_pos' (fun e' _ => by dsimp only [incidenceMat]; split_ifs <;> norm_num)
          ⟨e, Finset.mem_univ e, by simp [incidenceMat, he]⟩
      have hcov_ne : {s : ℝ | ∃ x : E → ℝ, DPCG.IsCover (incidenceMat cols) x ∧
          s = ∑ e : E, x e}.Nonempty := by
        refine ⟨(Fintype.card E : ℝ), fun _ => 1, ⟨fun _ => zero_le_one, fun r => ?_⟩, by simp⟩
        obtain ⟨e, he⟩ := hrow r
        have hle := Finset.single_le_sum (f := fun e' : E => incidenceMat cols r e' * 1)
          (fun e' _ => by dsimp only [incidenceMat]; split_ifs <;> norm_num) (Finset.mem_univ e)
        simpa [DPCG.matVec, incidenceMat, he] using hle
      calc lovaszTheta (conflictGraph cols)
          ≤ fracCliqueCover (conflictGraph cols) := lovaszTheta_le_fracCliqueCover _
        _ ≤ DPCG.tauStar (incidenceMat cols) := fracCliqueCover_conflictGraph_le_tauStar cols hcov_ne
        _ = DPCG.nuStar (incidenceMat cols) := DPCG.tauStar_eq_nuStar hrow_pos
    · have hER : IsEmpty R := not_nonempty_iff.mp hR
      rw [lovaszTheta_empty]
      have hzero : (0 : ℝ) ∈ {s : ℝ | ∃ y : R → ℝ, DPCG.IsPack (incidenceMat cols) y ∧
          s = ∑ r : R, y r} :=
        ⟨fun _ => 0, ⟨fun r => hER.elim r, fun e => by simp [DPCG.matTVec]⟩, by simp⟩
      have hbdd : BddAbove {s : ℝ | ∃ y : R → ℝ, DPCG.IsPack (incidenceMat cols) y ∧
          s = ∑ r : R, y r} :=
        ⟨0, by rintro _ ⟨y, _, rfl⟩; simp⟩
      exact le_csSup hbdd hzero

end HypergraphBridge

end SandwichAndHypergraph

/-! ## Section 4: Strong Product Multiplicativity, Complement Law, & Shannon Capacity -/

section StrongProductAndShannon

variable {V W : Type*} [Fintype V] [Fintype W]

/-- **Strong Graph Product `G ⊠ H`:** distinct pairs `(v₁, w₁) ≠ (v₂, w₂)` are adjacent iff in
each coordinate they are equal or adjacent. -/
def strongProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1) ∧ (p.2 = q.2 ∨ H.Adj p.2 q.2)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, h1.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),
      h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **`k`-th Strong Power `G^{⊠ k}`** on `Fin k → V`. -/
def strongPow (G : SimpleGraph V) (k : ℕ) : SimpleGraph (Fin k → V) where
  Adj f g := f ≠ g ∧ ∀ r : Fin k, f r = g r ∨ G.Adj (f r) (g r)
  symm := ⟨fun _ _ ⟨hne, h⟩ =>
    ⟨hne.symm, fun r => (h r).elim (fun he => Or.inl he.symm) (fun ha => Or.inr ha.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Submultiplicativity of `ϑ` under Strong Product:** `ϑ(G ⊠ H) ≤ ϑ(G) * ϑ(H)`. -/
theorem lovaszTheta_strongProd_le (G : SimpleGraph V) (H : SimpleGraph W) :
    lovaszTheta (strongProd G H) ≤ lovaszTheta G * lovaszTheta H := by
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · -- First show `ϑ(G ⊠ H) ≤ t₁ * t₂` for every pair of feasible handles.
      have hpair : ∀ {t₁ t₂ : ℝ},
          t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
            IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2} →
          t₂ ∈ {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : W → Fin d → ℝ) (c : Fin d → ℝ),
            IsOrthoRep H d u ∧ c ⬝ᵥ c = 1 ∧ ∀ w : W, 1 ≤ t * (c ⬝ᵥ u w) ^ 2} →
          lovaszTheta (strongProd G H) ≤ t₁ * t₂ := by
        rintro t₁ t₂ ⟨ht₁, d₁, u₁, c₁, hu₁, hc₁, hb₁⟩ ⟨ht₂, d₂, u₂, c₂, hu₂, hc₂, hb₂⟩
        let e : Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂) := finProdFinEquiv
        let u : V × W → Fin (d₁ * d₂) → ℝ :=
          fun p k => u₁ p.1 (e.symm k).1 * u₂ p.2 (e.symm k).2
        let c : Fin (d₁ * d₂) → ℝ := fun k => c₁ (e.symm k).1 * c₂ (e.symm k).2
        have hdot_prod : ∀ (a₁ b₁ : Fin d₁ → ℝ) (a₂ b₂ : Fin d₂ → ℝ),
            (fun k => a₁ (e.symm k).1 * a₂ (e.symm k).2) ⬝ᵥ
              (fun k => b₁ (e.symm k).1 * b₂ (e.symm k).2) = (a₁ ⬝ᵥ b₁) * (a₂ ⬝ᵥ b₂) := by
          intro a₁ b₁ a₂ b₂
          simp only [dotProduct]
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => by ring
        have hortho : IsOrthoRep (strongProd G H) (d₁ * d₂) u := by
          refine ⟨fun p => ?_, fun p q hpq hnadj => ?_⟩
          · dsimp only [u]; rw [hdot_prod, hu₁.1 p.1, hu₂.1 p.2, mul_one]
          · dsimp only [u]; rw [hdot_prod]
            by_cases h1 : p.1 = q.1 ∨ G.Adj p.1 q.1
            · have h2 : ¬ (p.2 = q.2 ∨ H.Adj p.2 q.2) := fun h2 => hnadj ⟨hpq, h1, h2⟩
              push Not at h2
              rw [hu₂.2 p.2 q.2 h2.1 h2.2, mul_zero]
            · push Not at h1
              rw [hu₁.2 p.1 q.1 h1.1 h1.2, zero_mul]
        have hc : c ⬝ᵥ c = 1 := by
          dsimp only [c]; rw [hdot_prod, hc₁, hc₂, mul_one]
        have hb : ∀ p : V × W, 1 ≤ (t₁ * t₂) * (c ⬝ᵥ u p) ^ 2 := by
          intro p
          have hcu : c ⬝ᵥ u p = (c₁ ⬝ᵥ u₁ p.1) * (c₂ ⬝ᵥ u₂ p.2) := hdot_prod _ _ _ _
          rw [hcu, mul_pow]
          have h1 := hb₁ p.1
          have h2 := hb₂ p.2
          have hcalc : (t₁ * t₂) * ((c₁ ⬝ᵥ u₁ p.1) ^ 2 * (c₂ ⬝ᵥ u₂ p.2) ^ 2) =
              (t₁ * (c₁ ⬝ᵥ u₁ p.1) ^ 2) * (t₂ * (c₂ ⬝ᵥ u₂ p.2) ^ 2) := by ring
          rw [hcalc]
          nlinarith
        exact csInf_le (lovaszTheta_set_bddBelow _)
          ⟨mul_nonneg ht₁ ht₂, d₁ * d₂, u, c, hortho, hc, hb⟩
      have hH_pos : 0 < lovaszTheta H := lovaszTheta_pos H
      have hstep1 : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ (d : ℕ) (u : V → Fin d → ℝ) (c : Fin d → ℝ),
          IsOrthoRep G d u ∧ c ⬝ᵥ c = 1 ∧ ∀ v : V, 1 ≤ t * (c ⬝ᵥ u v) ^ 2},
          lovaszTheta (strongProd G H) / lovaszTheta H ≤ t₁ := by
        intro t₁ ht₁
        have ht₁_pos : 0 < t₁ := by
          have h1 : 1 ≤ lovaszTheta G := one_le_lovaszTheta G
          have hle : lovaszTheta G ≤ t₁ := csInf_le (lovaszTheta_set_bddBelow G) ht₁
          linarith
        have hle_H : lovaszTheta (strongProd G H) / t₁ ≤ lovaszTheta H := by
          refine le_csInf (lovaszTheta_set_nonempty H) fun t₂ ht₂ => ?_
          exact (div_le_iff₀ ht₁_pos).mpr (by linarith [hpair ht₁ ht₂])
        rw [div_le_iff₀ hH_pos]
        have := (div_le_iff₀ ht₁_pos).mp hle_H
        linarith
      have hfin := le_csInf (lovaszTheta_set_nonempty G) hstep1
      exact (div_le_iff₀ hH_pos).mp hfin
    · have hEW : IsEmpty W := not_nonempty_iff.mp hW
      have : IsEmpty (V × W) := ⟨fun p => hEW.elim p.2⟩
      rw [lovaszTheta_empty (strongProd G H), lovaszTheta_empty H, mul_zero]
  · have hEV : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (V × W) := ⟨fun p => hEV.elim p.1⟩
    rw [lovaszTheta_empty (strongProd G H), lovaszTheta_empty G, zero_mul]

/-- **Supermultiplicativity of `ϑ` under Strong Product:** `ϑ(G) * ϑ(H) ≤ ϑ(G ⊠ H)`. -/
theorem lovaszTheta_strongProd_ge (G : SimpleGraph V) (H : SimpleGraph W) :
    lovaszTheta G * lovaszTheta H ≤ lovaszTheta (strongProd G H) := by
  classical
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · rw [← lovaszThetaPrimal_eq_lovaszTheta G, ← lovaszThetaPrimal_eq_lovaszTheta H,
        ← lovaszThetaPrimal_eq_lovaszTheta (strongProd G H)]
      have hpair : ∀ {s₁ s₂ : ℝ},
          s₁ ∈ {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j} →
          s₂ ∈ {s : ℝ | ∃ B : Matrix W W ℝ, IsPrimalFeasible H B ∧ s = ∑ i : W, ∑ j : W, B i j} →
          s₁ * s₂ ≤ lovaszThetaPrimal (strongProd G H) := by
        rintro _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩
        let B : Matrix (V × W) (V × W) ℝ := Matrix.of fun p q => B₁ p.1 q.1 * B₂ p.2 q.2
        have hB : IsPrimalFeasible (strongProd G H) B := by
          refine ⟨posSemidef_kronecker hB₁.1 hB₂.1, ?_, ?_⟩
          · simp only [B, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
            have hfac : ∑ i : V, ∑ j : W, B₁ i i * B₂ j j = B₁.trace * B₂.trace := by
              simp only [Matrix.trace, Matrix.diag]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            rw [hfac, hB₁.2.1, hB₂.2.1, mul_one]
          · intro p q ⟨hpq, h1, h2⟩
            simp only [B, Matrix.of_apply]
            rcases h1 with heq1 | hadj1
            · rcases h2 with heq2 | hadj2
              · exact absurd (Prod.ext heq1 heq2) hpq
              · simp [hB₂.2.2 p.2 q.2 hadj2]
            · simp [hB₁.2.2 p.1 q.1 hadj1]
        have hsum : ∑ p : V × W, ∑ q : V × W, B p q =
            (∑ i₁ : V, ∑ j₁ : V, B₁ i₁ j₁) * (∑ i₂ : W, ∑ j₂ : W, B₂ i₂ j₂) := by
          calc ∑ p : V × W, ∑ q : V × W, B p q
              = ∑ i₁ : V, ∑ i₂ : W, ∑ j₁ : V, ∑ j₂ : W, B₁ i₁ j₁ * B₂ i₂ j₂ := by
                  simp only [B, Matrix.of_apply, Fintype.sum_prod_type]
            _ = ∑ i₁ : V, ∑ j₁ : V, ∑ i₂ : W, ∑ j₂ : W, B₁ i₁ j₁ * B₂ i₂ j₂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = (∑ i₁ : V, ∑ j₁ : V, B₁ i₁ j₁) * (∑ i₂ : W, ∑ j₂ : W, B₂ i₂ j₂) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i₁ _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i₂ _ => (Finset.mul_sum _ _ _).symm
        exact le_csSup (lovaszThetaPrimal_bddAbove (strongProd G H)) ⟨B, hB, hsum.symm⟩
      have hH_pos : 0 < lovaszThetaPrimal H := lt_of_lt_of_le zero_lt_one (one_le_lovaszThetaPrimal H)
      have hstep1 : ∀ s₁ ∈ {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧
          s = ∑ i : V, ∑ j : V, B i j},
          s₁ ≤ lovaszThetaPrimal (strongProd G H) / lovaszThetaPrimal H := by
        intro s₁ hs₁
        have hs₁_nn : 0 ≤ s₁ := by
          rcases hs₁ with ⟨B₁, hB₁, rfl⟩
          exact sum_entries_nonneg_of_posSemidef hB₁.1
        rw [le_div_iff₀ hH_pos]
        by_cases hs₁0 : s₁ = 0
        · rw [hs₁0, zero_mul]
          exact le_trans zero_le_one (one_le_lovaszThetaPrimal (strongProd G H))
        · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nn (Ne.symm hs₁0)
          have hle_H : lovaszThetaPrimal H ≤ lovaszThetaPrimal (strongProd G H) / s₁ := by
            refine csSup_le (lovaszThetaPrimal_nonempty H) fun s₂ hs₂ => ?_
            exact (le_div_iff₀ hs₁_pos).mpr (by linarith [hpair hs₁ hs₂])
          have := (le_div_iff₀ hs₁_pos).mp hle_H
          linarith
      have hfin := csSup_le (lovaszThetaPrimal_nonempty G) hstep1
      exact (le_div_iff₀ hH_pos).mp hfin
    · have hEW : IsEmpty W := not_nonempty_iff.mp hW
      have : IsEmpty (V × W) := ⟨fun p => hEW.elim p.2⟩
      rw [lovaszTheta_empty (strongProd G H), lovaszTheta_empty H, mul_zero]
  · have hEV : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (V × W) := ⟨fun p => hEV.elim p.1⟩
    rw [lovaszTheta_empty (strongProd G H), lovaszTheta_empty G, zero_mul]

/-- **Lovász Strong-Product Multiplicativity Theorem (1979):**
`ϑ(G ⊠ H) = ϑ(G) * ϑ(H)` for all finite simple graphs `G, H`. -/
theorem lovaszTheta_strongProd (G : SimpleGraph V) (H : SimpleGraph W) :
    lovaszTheta (strongProd G H) = lovaszTheta G * lovaszTheta H :=
  le_antisymm (lovaszTheta_strongProd_le G H) (lovaszTheta_strongProd_ge G H)

/-- Graph isomorphism `G ⊠ G^{⊠ k} ≃g G^{⊠ (k + 1)}` via `Fin.consEquiv`. -/
def strongProdStrongPowIso (G : SimpleGraph V) (k : ℕ) :
    strongProd G (strongPow G k) ≃g strongPow G (k + 1) where
  toEquiv := Fin.consEquiv (fun _ : Fin (k + 1) => V)
  map_rel_iff' := by
    intro ⟨a, f⟩ ⟨b, g⟩
    simp only [strongProd, strongPow, Fin.consEquiv_apply]
    constructor
    · rintro ⟨hne, hall⟩
      refine ⟨fun heq => hne (by cases heq; rfl), by simpa using hall 0, ?_⟩
      by_cases hfg : f = g
      · exact Or.inl hfg
      · exact Or.inr ⟨hfg, fun r => by simpa using hall r.succ⟩
    · rintro ⟨hne, h0, hrest⟩
      refine ⟨fun heq => hne (by
        have h1 : a = b := by simpa using congr_fun heq 0
        have h2 : f = g := by ext r; simpa using congr_fun heq r.succ
        exact Prod.ext h1 h2), fun r => ?_⟩
      cases r using Fin.cases with
      | zero => simpa using h0
      | succ i =>
        rcases hrest with rfl | ⟨_, hr⟩
        · exact Or.inl rfl
        · simpa using hr i

/-- Exact `k`-th strong-power identity: `ϑ(G^{⊠ k}) = ϑ(G)^k`. -/
theorem lovaszTheta_strongPow (G : SimpleGraph V) (k : ℕ) :
    lovaszTheta (strongPow G k) = (lovaszTheta G) ^ k := by
  induction k with
  | zero =>
    have : Nonempty (Fin 0 → V) := ⟨Fin.elim0⟩
    apply le_antisymm
    · calc lovaszTheta (strongPow G 0) ≤ (Fintype.card (Fin 0 → V) : ℝ) := lovaszTheta_le_card _
        _ = 1 := by simp
        _ = (lovaszTheta G) ^ 0 := by simp
    · simpa using one_le_lovaszTheta (strongPow G 0)
  | succ k ih =>
    rw [← lovaszTheta_congr (strongProdStrongPowIso G k), lovaszTheta_strongProd, ih, pow_succ']

/-- **Lovász Shannon-Capacity Power Bound:**
for every finite simple graph `G` and every `k : ℕ`, `α(G^{⊠ k}) ≤ ϑ(G)^k`. -/
theorem indepNum_strongPow_le_lovaszTheta_pow (G : SimpleGraph V) (k : ℕ) :
    (IndependentSets.indepNum (strongPow G k) : ℝ) ≤ (lovaszTheta G) ^ k := by
  rw [← lovaszTheta_strongPow G k]
  exact indepNum_le_lovaszTheta (strongPow G k)

/-- **Shannon Capacity `Θ(G)`:**
`sup_{k ≥ 1} (α(G^{⊠ k}))^{1 / k}`. -/
noncomputable def shannonCapacity (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ k : ℕ, 1 ≤ k ∧
    s = ((IndependentSets.indepNum (strongPow G k) : ℝ)) ^ ((k : ℝ)⁻¹)}

/-- Every `k`-th strong-power root lower-bounds Shannon capacity (`k ≥ 1`). -/
theorem indepNum_strongPow_rpow_le_shannonCapacity (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ((IndependentSets.indepNum (strongPow G k) : ℝ)) ^ ((k : ℝ)⁻¹) ≤ shannonCapacity G := by
  have hbdd : BddAbove {s : ℝ | ∃ m : ℕ, 1 ≤ m ∧
      s = ((IndependentSets.indepNum (strongPow G m) : ℝ)) ^ ((m : ℝ)⁻¹)} := by
    refine ⟨lovaszTheta G, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hpow := indepNum_strongPow_le_lovaszTheta_pow G m
    calc ((IndependentSets.indepNum (strongPow G m) : ℝ)) ^ ((m : ℝ)⁻¹)
        ≤ ((lovaszTheta G) ^ m) ^ ((m : ℝ)⁻¹) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (inv_nonneg.mpr (le_of_lt hm_pos))
      _ = ((lovaszTheta G) ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ = (lovaszTheta G) ^ ((m : ℝ) * (m : ℝ)⁻¹) := (Real.rpow_mul (lovaszTheta_nonneg G) _ _).symm
      _ = lovaszTheta G := by rw [mul_inv_cancel₀ (ne_of_gt hm_pos), Real.rpow_one]
  exact le_csSup hbdd ⟨k, hk, rfl⟩

/-- **Lower Bound on Shannon Capacity:** `α(G) ≤ Θ(G)`. -/
theorem indepNum_le_shannonCapacity (G : SimpleGraph V) :
    (IndependentSets.indepNum G : ℝ) ≤ shannonCapacity G := by
  have h1 := indepNum_strongPow_rpow_le_shannonCapacity G (k := 1) le_rfl
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at h1
  have hle : IndependentSets.indepNum G ≤ IndependentSets.indepNum (strongPow G 1) := by
    classical
    obtain ⟨I, hI, hcard⟩ := IndependentSets.exists_maxIndep G
    rw [← hcard]
    let emb : V → (Fin 1 → V) := fun v _ => v
    have hemb_inj : Function.Injective emb := fun u v h => congr_fun h 0
    have hcard' : (I.image emb).card = I.card := Finset.card_image_of_injective I hemb_inj
    rw [← hcard']
    refine IndependentSets.card_le_indepNum fun f hf g hg hadj => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
    rcases hadj with ⟨hne, hall⟩
    have huv : u ≠ v := fun h => hne (by subst h; rfl)
    rcases hall 0 with h | h
    · exact huv h
    · exact hI u hu v hv h
  exact le_trans (by exact_mod_cast hle) h1

/-- **Lovász Shannon Capacity Theorem (1979):** `Θ(G) ≤ ϑ(G)` for every finite simple graph `G`. -/
theorem shannonCapacity_le_lovaszTheta (G : SimpleGraph V) :
    shannonCapacity G ≤ lovaszTheta G := by
  have hne : {s : ℝ | ∃ m : ℕ, 1 ≤ m ∧
      s = ((IndependentSets.indepNum (strongPow G m) : ℝ)) ^ ((m : ℝ)⁻¹)}.Nonempty :=
    ⟨_, 1, le_rfl, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hpow := indepNum_strongPow_le_lovaszTheta_pow G m
  calc ((IndependentSets.indepNum (strongPow G m) : ℝ)) ^ ((m : ℝ)⁻¹)
      ≤ ((lovaszTheta G) ^ m) ^ ((m : ℝ)⁻¹) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (inv_nonneg.mpr (le_of_lt hm_pos))
    _ = ((lovaszTheta G) ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) := by rw [Real.rpow_natCast]
    _ = (lovaszTheta G) ^ ((m : ℝ) * (m : ℝ)⁻¹) := (Real.rpow_mul (lovaszTheta_nonneg G) _ _).symm
    _ = lovaszTheta G := by rw [mul_inv_cancel₀ (ne_of_gt hm_pos), Real.rpow_one]

/-- **Complement Product Lower Bound:** `|V| ≤ ϑ(G) * ϑ(Gᶜ)` for every finite simple graph `G`. -/
theorem card_le_lovaszTheta_mul_compl (G : SimpleGraph V) :
    (Fintype.card V : ℝ) ≤ lovaszTheta G * lovaszTheta Gᶜ := by
  classical
  let diag : Finset (V × V) := Finset.univ.image fun v : V => (v, v)
  have hcard : diag.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ]
  have hind : ∀ p ∈ diag, ∀ q ∈ diag, ¬ (strongProd G Gᶜ).Adj p q := by
    intro p hp q hq hadj
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    rcases hadj with ⟨hne, h1, h2⟩
    have huv : u ≠ v := fun h => hne (by subst h; rfl)
    rcases h1 with rfl | hG
    · exact huv rfl
    · rcases h2 with rfl | hGc
      · exact huv rfl
      · exact hGc.2 hG
  have hle_ind : Fintype.card V ≤ IndependentSets.indepNum (strongProd G Gᶜ) := by
    rw [← hcard]; exact IndependentSets.card_le_indepNum hind
  calc (Fintype.card V : ℝ)
      ≤ (IndependentSets.indepNum (strongProd G Gᶜ) : ℝ) := by exact_mod_cast hle_ind
    _ ≤ lovaszTheta (strongProd G Gᶜ) := indepNum_le_lovaszTheta _
    _ = lovaszTheta G * lovaszTheta Gᶜ := lovaszTheta_strongProd G Gᶜ

/-- **Self-Complementary Lower Bound:** if `G ≃g Gᶜ`, then `√|V| ≤ ϑ(G)`. -/
theorem sqrt_card_le_lovaszTheta_of_selfCompl {G : SimpleGraph V} (e : G ≃g Gᶜ) :
    Real.sqrt (Fintype.card V : ℝ) ≤ lovaszTheta G := by
  have hmul := card_le_lovaszTheta_mul_compl G
  rw [← lovaszTheta_congr e] at hmul
  have hsq : (Real.sqrt (Fintype.card V : ℝ)) ^ 2 ≤ (lovaszTheta G) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), sq]
    exact hmul
  nlinarith [Real.sqrt_nonneg (Fintype.card V : ℝ), lovaszTheta_nonneg G]

/-- A finite simple graph `G` is vertex-transitive if its automorphism group acts transitively
on `V`. -/
def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ σ : G ≃g G, σ u = v

/-- **Lovász Vertex-Transitive Complement Equality (1979):**
for every finite vertex-transitive simple graph `G`, `ϑ(G) * ϑ(Gᶜ) = |V|`. -/
theorem lovaszTheta_mul_compl_eq_card_of_vertexTransitive {G : SimpleGraph V}
    (htrans : IsVertexTransitive G) :
    lovaszTheta G * lovaszTheta Gᶜ = (Fintype.card V : ℝ) := by
  classical
  apply le_antisymm _ (card_le_lovaszTheta_mul_compl G)
  by_cases hne : Nonempty V
  · let n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    let AutG := {f : V ≃ V // ∀ x y : V, G.Adj (f x) (f y) ↔ G.Adj x y}
    let idAut : AutG := ⟨Equiv.refl V, fun _ _ => Iff.rfl⟩
    have : Nonempty AutG := ⟨idAut⟩
    have hAut_pos : (0 : ℝ) < (Fintype.card AutG : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [← lovaszThetaPrimal_eq_lovaszTheta G]
    have hGc_pos : 0 < lovaszTheta Gᶜ := lovaszTheta_pos Gᶜ
    have hstep : ∀ s ∈ {s : ℝ | ∃ B : Matrix V V ℝ, IsPrimalFeasible G B ∧
        s = ∑ i : V, ∑ j : V, B i j}, s ≤ n / lovaszTheta Gᶜ := by
      rintro s ⟨B, hB, rfl⟩
      rw [le_div_iff₀ hGc_pos]
      set s1 : ℝ := ∑ i : V, ∑ j : V, B i j
      have hs1_nn : 0 ≤ s1 := sum_entries_nonneg_of_posSemidef hB.1
      by_cases hs10 : s1 = 0
      · rw [hs10, zero_mul]
        exact le_of_lt hn_pos
      · have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_nn (Ne.symm hs10)
        -- Average `B` over `AutG` to obtain a vertex-transitive primal feasible matrix `Bavg`.
        let Bavg : Matrix V V ℝ := Matrix.of fun i j =>
          (Fintype.card AutG : ℝ)⁻¹ * ∑ f : AutG, B (f.1 i) (f.1 j)
        have hBavg_psd : Bavg.PosSemidef := by
          rw [posSemidef_iff_dotProduct_mulVec_nonneg]
          refine ⟨?_, fun x => ?_⟩
          · ext i j
            simp only [Bavg, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
            congr 1
            exact Finset.sum_congr rfl fun f _ => isHermitian_symm hB.1.isHermitian _ _
          · have hrew : x ⬝ᵥ (Bavg *ᵥ x) = (Fintype.card AutG : ℝ)⁻¹ *
                ∑ f : AutG, (fun a => x (f.1.symm a)) ⬝ᵥ (B *ᵥ fun a => x (f.1.symm a)) := by
              calc x ⬝ᵥ (Bavg *ᵥ x)
                  = ∑ i : V, ∑ j : V, ∑ f : AutG,
                      (Fintype.card AutG : ℝ)⁻¹ * (x i * (B (f.1 i) (f.1 j) * x j)) := by
                        simp only [Bavg, dotProduct, Matrix.mulVec, Matrix.of_apply]
                        refine Finset.sum_congr rfl fun i _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun f _ => by ring
                _ = ∑ i : V, ∑ f : AutG, ∑ j : V,
                      (Fintype.card AutG : ℝ)⁻¹ * (x i * (B (f.1 i) (f.1 j) * x j)) :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ f : AutG, ∑ i : V, ∑ j : V,
                      (Fintype.card AutG : ℝ)⁻¹ * (x i * (B (f.1 i) (f.1 j) * x j)) :=
                        Finset.sum_comm
                _ = (Fintype.card AutG : ℝ)⁻¹ *
                      ∑ f : AutG, ∑ i : V, ∑ j : V, x i * (B (f.1 i) (f.1 j) * x j) := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun f _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
                _ = (Fintype.card AutG : ℝ)⁻¹ *
                      ∑ f : AutG, (fun a => x (f.1.symm a)) ⬝ᵥ (B *ᵥ fun a => x (f.1.symm a)) := by
                        congr 1
                        refine Finset.sum_congr rfl fun f _ => ?_
                        simp only [dotProduct, Matrix.mulVec]
                        refine Fintype.sum_equiv f.1 _ _ fun i => ?_
                        rw [Finset.mul_sum]
                        refine Fintype.sum_equiv f.1 _ _ fun j => ?_
                        simp
            rw [hrew]
            exact mul_nonneg (inv_nonneg.mpr (le_of_lt hAut_pos))
              (Finset.sum_nonneg fun f _ =>
                (posSemidef_iff_dotProduct_mulVec_nonneg B).mp hB.1 |>.2 _)
        have hBavg_edge : ∀ i j : V, G.Adj i j → Bavg i j = 0 := by
          intro i j hadj
          simp only [Bavg, Matrix.of_apply]
          have h0 : ∑ f : AutG, B (f.1 i) (f.1 j) = 0 :=
            Finset.sum_eq_zero fun f _ => hB.2.2 (f.1 i) (f.1 j) ((f.2 i j).mpr hadj)
          rw [h0, mul_zero]
        -- Automorphism invariance of `Bavg` via right-translation bijection on `AutG`.
        have hBavg_aut : ∀ (g : AutG) (i j : V), Bavg (g.1 i) (g.1 j) = Bavg i j := by
          intro g i j
          simp only [Bavg, Matrix.of_apply]
          congr 1
          let Rmul : AutG ≃ AutG :=
            { toFun := fun f => ⟨g.1.trans f.1, fun x y => by simp [f.2, g.2]⟩
              invFun := fun f => ⟨g.1.symm.trans f.1, fun x y => by
                have h1 := f.2 (g.1.symm x) (g.1.symm y)
                have h2 := g.2 (g.1.symm x) (g.1.symm y)
                simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
                exact h1.trans h2.symm⟩
              left_inv := fun f => by ext x; simp
              right_inv := fun f => by ext x; simp }
          exact Fintype.sum_equiv Rmul _ _ fun f => by simp [Rmul]
        have hBavg_tr : Bavg.trace = 1 := by
          simp only [Matrix.trace, Matrix.diag, Bavg, Matrix.of_apply, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ f : AutG, ∑ i : V, B (f.1 i) (f.1 i) = 1 := fun f => by
            rw [Equiv.sum_comp f.1 (fun x => B x x)]
            exact hB.2.1
          simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ (ne_of_gt hAut_pos)
        have hBavg_sum : ∑ i : V, ∑ j : V, Bavg i j = s1 := by
          simp only [Bavg, Matrix.of_apply, ← Finset.mul_sum]
          calc (Fintype.card AutG : ℝ)⁻¹ * ∑ i : V, ∑ j : V, ∑ f : AutG, B (f.1 i) (f.1 j)
              = (Fintype.card AutG : ℝ)⁻¹ * ∑ i : V, ∑ f : AutG, ∑ j : V, B (f.1 i) (f.1 j) := by
                  congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = (Fintype.card AutG : ℝ)⁻¹ * ∑ f : AutG, ∑ i : V, ∑ j : V, B (f.1 i) (f.1 j) := by
                  congr 1; exact Finset.sum_comm
            _ = (Fintype.card AutG : ℝ)⁻¹ * ∑ _f : AutG, s1 := by
                  congr 1
                  refine Finset.sum_congr rfl fun f _ => ?_
                  rw [Equiv.sum_comp f.1 (fun x => ∑ j : V, B x (f.1 j))]
                  refine Finset.sum_congr rfl fun i _ =>
                    Equiv.sum_comp f.1 (fun y => B i y)
            _ = s1 := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  field_simp [ne_of_gt hAut_pos]
        -- Transitivity forces constant diagonal `1 / n` and constant row sums `s1 / n`.
        have hdiag_const : ∀ v : V, Bavg v v = n⁻¹ := by
          intro v
          have heq : ∀ u : V, Bavg u u = Bavg v v := by
            intro u
            obtain ⟨σ, hσ⟩ := htrans v u
            let g : AutG := ⟨σ.toEquiv, fun x y => σ.map_adj_iff⟩
            have := hBavg_aut g v v
            simpa [g, hσ] using this
          have hsum_d : ∑ u : V, Bavg u u = n * Bavg v v := by
            simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
          have htr : ∑ u : V, Bavg u u = 1 := hBavg_tr
          field_simp [ne_of_gt hn_pos] at hsum_d ⊢
          linarith
        have hrow_const : ∀ v : V, ∑ u : V, Bavg v u = s1 / n := by
          intro v
          have heq : ∀ w : V, ∑ u : V, Bavg w u = ∑ u : V, Bavg v u := by
            intro w
            obtain ⟨σ, hσ⟩ := htrans v w
            let g : AutG := ⟨σ.toEquiv, fun x y => σ.map_adj_iff⟩
            calc ∑ u : V, Bavg w u = ∑ u : V, Bavg w (g.1 u) :=
                    (Equiv.sum_comp g.1 (fun x => Bavg w x)).symm
              _ = ∑ u : V, Bavg (g.1 v) (g.1 u) := by simp [g, hσ]
              _ = ∑ u : V, Bavg v u := Finset.sum_congr rfl fun u _ => hBavg_aut g v u
          have hsum_r : ∑ w : V, ∑ u : V, Bavg w u = n * ∑ u : V, Bavg v u := by
            simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
          rw [eq_div_iff (ne_of_gt hn_pos)]
          linarith
        -- Factor `n • Bavg` into Gram vectors `w : V → Fin |V| → ℝ`: an orthonormal rep of `Gᶜ`!
        let M : Matrix V V ℝ := n • Bavg
        have hM_psd : M.PosSemidef := posSemidef_smul (le_of_lt hn_pos) hBavg_psd
        obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hM_psd
        have hortho_c : IsOrthoRep Gᶜ (Fintype.card V) w := by
          refine ⟨fun v => ?_, fun x y hxy hnadj => ?_⟩
          · rw [← hw v v]
            simp only [M, Matrix.smul_apply, smul_eq_mul, hdiag_const v]
            exact mul_inv_cancel₀ (ne_of_gt hn_pos)
          · rw [← hw x y]
            have hadj : G.Adj x y := by
              by_contra hna
              exact hnadj ⟨hxy, hna⟩
            simp [M, hBavg_edge x y hadj]
        let Wsum : Fin (Fintype.card V) → ℝ := fun k => ∑ u : V, w u k
        let c : Fin (Fintype.card V) → ℝ := fun k => (Real.sqrt (n * s1))⁻¹ * Wsum k
        have hns1_pos : 0 < n * s1 := mul_pos hn_pos hs1_pos
        have hc1 : c ⬝ᵥ c = 1 := by
          have hsum_w : Wsum ⬝ᵥ Wsum = n * s1 := by
            calc Wsum ⬝ᵥ Wsum
                = ∑ k : Fin (Fintype.card V), ∑ u : V, ∑ v : V, w u k * w v k := by
                    simp only [Wsum, dotProduct]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
              _ = ∑ u : V, ∑ k : Fin (Fintype.card V), ∑ v : V, w u k * w v k := Finset.sum_comm
              _ = ∑ u : V, ∑ v : V, ∑ k : Fin (Fintype.card V), w u k * w v k :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u : V, ∑ v : V, M u v :=
                    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (hw u v).symm
              _ = n * ∑ u : V, ∑ v : V, Bavg u v := by
                    simp only [M, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
              _ = n * s1 := by rw [hBavg_sum]
          have hsq : c ⬝ᵥ c = (n * s1)⁻¹ * (Wsum ⬝ᵥ Wsum) := by
            change ∑ k : Fin (Fintype.card V),
                ((Real.sqrt (n * s1))⁻¹ * Wsum k) * ((Real.sqrt (n * s1))⁻¹ * Wsum k) =
              (n * s1)⁻¹ * ∑ k : Fin (Fintype.card V), Wsum k * Wsum k
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hinv : (Real.sqrt (n * s1))⁻¹ * (Real.sqrt (n * s1))⁻¹ = (n * s1)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hns1_pos)]
            calc (Real.sqrt (n * s1))⁻¹ * Wsum k * ((Real.sqrt (n * s1))⁻¹ * Wsum k)
                = ((Real.sqrt (n * s1))⁻¹ * (Real.sqrt (n * s1))⁻¹) * (Wsum k * Wsum k) := by ring
              _ = (n * s1)⁻¹ * (Wsum k * Wsum k) := by rw [hinv]
          rw [hsq, hsum_w, inv_mul_cancel₀ (ne_of_gt hns1_pos)]
        have hbound_c : ∀ v : V, 1 ≤ (n / s1) * (c ⬝ᵥ w v) ^ 2 := by
          intro v
          have hcw : c ⬝ᵥ w v = (Real.sqrt (n * s1))⁻¹ * s1 := by
            have hdot : Wsum ⬝ᵥ w v = s1 := by
              calc Wsum ⬝ᵥ w v
                  = ∑ k : Fin (Fintype.card V), ∑ u : V, w u k * w v k := by
                      simp only [Wsum, dotProduct]
                      refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
                _ = ∑ u : V, ∑ k : Fin (Fintype.card V), w u k * w v k := Finset.sum_comm
                _ = ∑ u : V, M u v := Finset.sum_congr rfl fun u _ => (hw u v).symm
                _ = ∑ u : V, M v u :=
                      Finset.sum_congr rfl fun u _ => isHermitian_symm hM_psd.isHermitian v u
                _ = n * ∑ u : V, Bavg v u := by
                      simp only [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
                _ = n * (s1 / n) := by rw [hrow_const v]
                _ = s1 := mul_div_cancel₀ s1 (ne_of_gt hn_pos)
            calc c ⬝ᵥ w v
                = (Real.sqrt (n * s1))⁻¹ * (Wsum ⬝ᵥ w v) := by
                    change ∑ k, ((Real.sqrt (n * s1))⁻¹ * Wsum k) * w v k =
                      (Real.sqrt (n * s1))⁻¹ * ∑ k, Wsum k * w v k
                    conv_rhs => rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ => by ring
              _ = (Real.sqrt (n * s1))⁻¹ * s1 := by rw [hdot]
          rw [hcw, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hns1_pos)]
          have h1 : (n / s1) * ((n * s1)⁻¹ * s1 ^ 2) = 1 := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hs1_pos]
          linarith
        have hGc_le : lovaszTheta Gᶜ ≤ n / s1 :=
          csInf_le (lovaszTheta_set_bddBelow Gᶜ)
            ⟨div_nonneg (le_of_lt hn_pos) (le_of_lt hs1_pos), Fintype.card V, w, c, hortho_c,
              hc1, hbound_c⟩
        have := (le_div_iff₀ hs1_pos).mp hGc_le
        linarith
    have hfin := csSup_le (lovaszThetaPrimal_nonempty G) hstep
    exact (le_div_iff₀ hGc_pos).mp hfin
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [lovaszTheta_empty]

end StrongProductAndShannon

/-! ## Section 5: Exact Pentagon Theorem (`ϑ(C₅) = Θ(C₅) = √5 < 5/2 = χ̄_f(C₅)`) -/

section PentagonTheorem

/-- The canonical 5-cycle `C₅` on `Fin 5`. -/
def graphC5 : SimpleGraph (Fin 5) where
  Adj i j := (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

lemma graphC5_adj_iff (i j : Fin 5) :
    graphC5.Adj i j ↔ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := Iff.rfl

/-- Explicit algebraic 3D Lovász umbrella orthonormal representation of `C₅` in `ℝ³`
(zero trigonometry: pure nested square roots over `ℚ(√5)`). -/
noncomputable def c5Umbrella : Fin 5 → Fin 3 → ℝ :=
  let s5 := Real.sqrt 5
  let z := Real.sqrt (s5⁻¹)
  let r := Real.sqrt (1 - s5⁻¹)
  let c1 := (s5 - 1) / 4
  let s1 := Real.sqrt (10 + 2 * s5) / 4
  let c2 := (-s5 - 1) / 4
  let s2 := Real.sqrt (10 - 2 * s5) / 4
  fun k =>
    match k with
    | ⟨0, _⟩ => ![z, r * 1, 0]
    | ⟨1, _⟩ => ![z, r * c1, r * s1]
    | ⟨2, _⟩ => ![z, r * c2, r * s2]
    | ⟨3, _⟩ => ![z, r * c2, -(r * s2)]
    | ⟨4, _⟩ => ![z, r * c1, -(r * s1)]

/-- Canonical handle vector `e₀ = (1, 0, 0)` for the 3D Lovász umbrella of `C₅`. -/
def c5Handle : Fin 3 → ℝ := ![1, 0, 0]

/-- Lovász's explicit 3D umbrella is a valid orthonormal representation of `C₅`. -/
theorem c5Umbrella_isOrthoRep : IsOrthoRep graphC5 3 c5Umbrella := by
  set s5 : ℝ := Real.sqrt 5
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ge2 : 2 < s5 := by nlinarith
  have hs5_le3 : s5 < 3 := by nlinarith
  have hinv_nn : 0 ≤ s5⁻¹ := inv_nonneg.mpr (le_of_lt hs5_pos)
  have h1sub_nn : 0 ≤ 1 - s5⁻¹ := by
    have : s5⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr (by linarith))
    linarith
  have h10p_nn : 0 ≤ 10 + 2 * s5 := by linarith
  have h10m_nn : 0 ≤ 10 - 2 * s5 := by linarith
  set z : ℝ := Real.sqrt (s5⁻¹)
  set r : ℝ := Real.sqrt (1 - s5⁻¹)
  set c1 : ℝ := (s5 - 1) / 4
  set s1 : ℝ := Real.sqrt (10 + 2 * s5) / 4
  set c2 : ℝ := (-s5 - 1) / 4
  set s2 : ℝ := Real.sqrt (10 - 2 * s5) / 4
  have hz2 : z * z = s5⁻¹ := Real.mul_self_sqrt hinv_nn
  have hr2 : r * r = 1 - s5⁻¹ := Real.mul_self_sqrt h1sub_nn
  have hs1_sq : (Real.sqrt (10 + 2 * s5)) ^ 2 = 10 + 2 * s5 := Real.sq_sqrt h10p_nn
  have hs2_sq : (Real.sqrt (10 - 2 * s5)) ^ 2 = 10 - 2 * s5 := Real.sq_sqrt h10m_nn
  have hs12_prod : Real.sqrt (10 + 2 * s5) * Real.sqrt (10 - 2 * s5) = 4 * s5 := by
    rw [← Real.sqrt_mul h10p_nn]
    have hmul : (10 + 2 * s5) * (10 - 2 * s5) = (4 * s5) ^ 2 := by nlinarith [hs5_sq]
    rw [hmul, Real.sqrt_sq (by linarith)]
  have hunit1 : c1 * c1 + s1 * s1 = 1 := by
    dsimp only [c1, s1]
    have h1 : Real.sqrt (10 + 2 * s5) * Real.sqrt (10 + 2 * s5) = 10 + 2 * s5 :=
      Real.mul_self_sqrt h10p_nn
    nlinarith [hs5_sq, h1]
  have hunit2 : c2 * c2 + s2 * s2 = 1 := by
    dsimp only [c2, s2]
    have h2 : Real.sqrt (10 - 2 * s5) * Real.sqrt (10 - 2 * s5) = 10 - 2 * s5 :=
      Real.mul_self_sqrt h10m_nn
    nlinarith [hs5_sq, h2]
  have hnonadj_c2 : z * z + (r * r) * c2 = 0 := by
    rw [hz2, hr2]
    dsimp only [c2]
    have hmul : s5 * (s5⁻¹ + (1 - s5⁻¹) * ((-s5 - 1) / 4)) = 0 := by
      have hs5_ne : s5 ≠ 0 := ne_of_gt hs5_pos
      field_simp [hs5_ne]
      nlinarith [hs5_sq]
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hs5_pos)
  have hdot_c1_c1 : c1 * c1 - s1 * s1 = c2 := by
    dsimp only [c1, s1, c2]
    have h1 : Real.sqrt (10 + 2 * s5) * Real.sqrt (10 + 2 * s5) = 10 + 2 * s5 :=
      Real.mul_self_sqrt h10p_nn
    nlinarith [hs5_sq, h1]
  have hdot_c1_c2_neg : c1 * c2 - s1 * s2 = c2 := by
    dsimp only [c1, s1, c2, s2]
    nlinarith [hs5_sq, hs12_prod]
  have hdot_c2_c1_neg : c2 * c1 - s2 * s1 = c2 := by linarith [hdot_c1_c2_neg]
  have hdot3 : ∀ a b c a' b' c' : ℝ,
      (![a, b, c] : Fin 3 → ℝ) ⬝ᵥ ![a', b', c'] = a * a' + b * b' + c * c' := by
    intro a b c a' b' c'
    simp [dotProduct, Fin.sum_univ_three]
  have hc5_0 : c5Umbrella ⟨0, by decide⟩ = ![z, r * 1, 0] := rfl
  have hc5_1 : c5Umbrella ⟨1, by decide⟩ = ![z, r * c1, r * s1] := rfl
  have hc5_2 : c5Umbrella ⟨2, by decide⟩ = ![z, r * c2, r * s2] := rfl
  have hc5_3 : c5Umbrella ⟨3, by decide⟩ = ![z, r * c2, -(r * s2)] := rfl
  have hc5_4 : c5Umbrella ⟨4, by decide⟩ = ![z, r * c1, -(r * s1)] := rfl
  constructor
  · intro v
    fin_cases v <;> dsimp only
    · rw [hc5_0, hdot3, mul_one, mul_zero, add_zero, hz2, hr2]; ring
    · rw [hc5_1, hdot3]
      have : z * z + r * c1 * (r * c1) + r * s1 * (r * s1) =
          z * z + (r * r) * (c1 * c1 + s1 * s1) := by ring
      rw [this, hunit1, mul_one, hz2, hr2]; ring
    · rw [hc5_2, hdot3]
      have : z * z + r * c2 * (r * c2) + r * s2 * (r * s2) =
          z * z + (r * r) * (c2 * c2 + s2 * s2) := by ring
      rw [this, hunit2, mul_one, hz2, hr2]; ring
    · rw [hc5_3, hdot3]
      have : z * z + r * c2 * (r * c2) + -(r * s2) * -(r * s2) =
          z * z + (r * r) * (c2 * c2 + s2 * s2) := by ring
      rw [this, hunit2, mul_one, hz2, hr2]; ring
    · rw [hc5_4, hdot3]
      have : z * z + r * c1 * (r * c1) + -(r * s1) * -(r * s1) =
          z * z + (r * r) * (c1 * c1 + s1 * s1) := by ring
      rw [this, hunit1, mul_one, hz2, hr2]; ring
  · intro x y hxy hnadj
    fin_cases x <;> fin_cases y <;> dsimp only at hxy hnadj ⊢
    all_goals first
      | exact absurd rfl hxy
      | (exfalso; apply hnadj; rw [graphC5_adj_iff]; decide)
      | (simp only [hc5_0, hc5_1, hc5_2, hc5_3, hc5_4, hdot3];
         first
         | (have : z * z + r * 1 * (r * c2) + 0 * (r * s2) = z * z + r * r * c2 := by ring;
            rw [this, hnonadj_c2])
         | (have : z * z + r * 1 * (r * c2) + 0 * -(r * s2) = z * z + r * r * c2 := by ring;
            rw [this, hnonadj_c2])
         | (have : z * z + r * c2 * (r * 1) + r * s2 * 0 = z * z + r * r * c2 := by ring;
            rw [this, hnonadj_c2])
         | (have : z * z + r * c2 * (r * 1) + -(r * s2) * 0 = z * z + r * r * c2 := by ring;
            rw [this, hnonadj_c2])
         | (have : z * z + r * c1 * (r * c2) + r * s1 * -(r * s2) =
                z * z + r * r * (c1 * c2 - s1 * s2) := by ring;
            rw [this, hdot_c1_c2_neg, hnonadj_c2])
         | (have : z * z + r * c2 * (r * c1) + -(r * s2) * (r * s1) =
                z * z + r * r * (c2 * c1 - s2 * s1) := by ring;
            rw [this, hdot_c2_c1_neg, hnonadj_c2])
         | (have : z * z + r * c1 * (r * c1) + r * s1 * -(r * s1) =
                z * z + r * r * (c1 * c1 - s1 * s1) := by ring;
            rw [this, hdot_c1_c1, hnonadj_c2])
         | (have : z * z + r * c1 * (r * c1) + -(r * s1) * (r * s1) =
                z * z + r * r * (c1 * c1 - s1 * s1) := by ring;
            rw [this, hdot_c1_c1, hnonadj_c2])
         | (have : z * z + r * c2 * (r * c1) + r * s2 * -(r * s1) =
                z * z + r * r * (c2 * c1 - s2 * s1) := by ring;
            rw [this, hdot_c2_c1_neg, hnonadj_c2])
         | (have : z * z + r * c1 * (r * c2) + -(r * s1) * (r * s2) =
                z * z + r * r * (c1 * c2 - s1 * s2) := by ring;
            rw [this, hdot_c1_c2_neg, hnonadj_c2]))

/-- Upper bound `ϑ(C₅) ≤ √5` certified by Lovász's explicit 3D umbrella. -/
theorem lovaszTheta_C5_le_sqrt_five : lovaszTheta graphC5 ≤ Real.sqrt 5 := by
  have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  refine csInf_le (lovaszTheta_set_bddBelow graphC5)
    ⟨le_of_lt hs5_pos, 3, c5Umbrella, c5Handle, c5Umbrella_isOrthoRep, ?_, ?_⟩
  · simp [c5Handle, dotProduct, Fin.sum_univ_three]
  · intro v
    have hcu : c5Handle ⬝ᵥ c5Umbrella v = Real.sqrt ((Real.sqrt 5)⁻¹) := by
      fin_cases v <;> simp [c5Handle, c5Umbrella, dotProduct, Fin.sum_univ_three]
    rw [hcu, Real.sq_sqrt (inv_nonneg.mpr (le_of_lt hs5_pos)),
      mul_inv_cancel₀ (ne_of_gt hs5_pos)]

/-- Independent set of size `5` in `C₅ ⊠ C₅` witnessing `5 ≤ α(C₅^{⊠ 2})`. -/
theorem five_le_indepNum_strongPow_C5_two :
    5 ≤ IndependentSets.indepNum (strongPow graphC5 2) := by
  let f : Fin 5 → (Fin 2 → Fin 5) :=
    fun i => ![i, ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h0 := congr_fun hij 0
    simpa [f] using h0
  let I : Finset (Fin 2 → Fin 5) := Finset.univ.image f
  have hcard : I.card = 5 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hind : ∀ u ∈ I, ∀ v ∈ I, ¬ (strongPow graphC5 2).Adj u v := by
    intro u hu v hv hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    rcases hadj with ⟨hne, hall⟩
    have hij : i ≠ j := fun h => hne (by subst h; rfl)
    have h0 := hall 0
    have h1 := hall 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, graphC5_adj_iff] at h0 h1
    revert hij h0 h1
    fin_cases i <;> fin_cases j <;> decide
  calc 5 = I.card := hcard.symm
    _ ≤ IndependentSets.indepNum (strongPow graphC5 2) := IndependentSets.card_le_indepNum hind

/-- Lower bound `√5 ≤ ϑ(C₅)` from `5 ≤ α(C₅^{⊠ 2}) ≤ ϑ(C₅)²`. -/
theorem sqrt_five_le_lovaszTheta_C5 : Real.sqrt 5 ≤ lovaszTheta graphC5 := by
  have h5 : (5 : ℝ) ≤ (lovaszTheta graphC5) ^ 2 := by
    calc (5 : ℝ) ≤ (IndependentSets.indepNum (strongPow graphC5 2) : ℝ) := by
            exact_mod_cast five_le_indepNum_strongPow_C5_two
      _ ≤ (lovaszTheta graphC5) ^ 2 := indepNum_strongPow_le_lovaszTheta_pow graphC5 2
  have hsq : (Real.sqrt 5) ^ 2 ≤ (lovaszTheta graphC5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    exact h5
  nlinarith [Real.sqrt_nonneg 5, lovaszTheta_nonneg graphC5]

/-- **Lovász's Exact Pentagon Theorem (1979):** `ϑ(C₅) = √5`. -/
theorem lovaszTheta_C5_eq_sqrt_five : lovaszTheta graphC5 = Real.sqrt 5 :=
  le_antisymm lovaszTheta_C5_le_sqrt_five sqrt_five_le_lovaszTheta_C5

/-- **Lovász's Shannon Capacity of `C₅` Theorem (1979):** `Θ(C₅) = √5`. -/
theorem shannonCapacity_C5_eq_sqrt_five : shannonCapacity graphC5 = Real.sqrt 5 := by
  apply le_antisymm
  · exact (shannonCapacity_le_lovaszTheta graphC5).trans (le_of_eq lovaszTheta_C5_eq_sqrt_five)
  · have h2 := indepNum_strongPow_rpow_le_shannonCapacity graphC5 (k := 2) (by decide)
    have h5 : (5 : ℝ) ≤ (IndependentSets.indepNum (strongPow graphC5 2) : ℝ) := by
      exact_mod_cast five_le_indepNum_strongPow_C5_two
    have hsqrt : Real.sqrt 5 = (5 : ℝ) ^ ((2 : ℝ)⁻¹) := by
      rw [Real.sqrt_eq_rpow, one_div]
    calc Real.sqrt 5 = (5 : ℝ) ^ ((2 : ℝ)⁻¹) := hsqrt
      _ ≤ ((IndependentSets.indepNum (strongPow graphC5 2) : ℝ)) ^ ((2 : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by norm_num) h5 (by norm_num)
      _ ≤ shannonCapacity graphC5 := by simpa using h2

/-- Every clique of `C₅` has cardinality at most `2` (since `C₅` is triangle-free). -/
lemma graphC5_clique_card_le_two {K : Finset (Fin 5)} (hK : IsCliqueFinset graphC5 K) :
    K.card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ K.card := by omega
  obtain ⟨S, hSK, hScard⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
  have ha : a ∈ K := hSK (by simp)
  have hb : b ∈ K := hSK (by simp)
  have hc : c ∈ K := hSK (by simp)
  have h1 : graphC5.Adj a b := hK a ha b hb hab
  have h2 : graphC5.Adj a c := hK a ha c hc hac
  have h3' : graphC5.Adj b c := hK b hb c hc hbc
  simp only [graphC5_adj_iff] at h1 h2 h3'
  revert h1 h2 h3'
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- **Exact Fractional Clique Cover of `C₅`:** `χ̄_f(C₅) = 5 / 2`. -/
theorem fracCliqueCover_C5_eq_five_halves : fracCliqueCover graphC5 = 5 / 2 := by
  apply le_antisymm
  · let edges : Finset (Finset (Fin 5)) := {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}
    let y : Finset (Fin 5) → ℝ := fun K => if K ∈ edges then (1 / 2 : ℝ) else 0
    have hy : IsFracCliqueCover graphC5 y := by
      refine ⟨fun K => by dsimp only [y]; split_ifs <;> norm_num, fun K hnc => ?_, fun v => ?_⟩
      · dsimp only [y]
        split_ifs with hmem
        · exfalso; apply hnc
          simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
            intro u hu v hv huv <;>
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv <;>
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
            first | exact absurd rfl huv | simp [graphC5_adj_iff]
        · rfl
      · have hfilt : (∑ K : Finset (Fin 5), if v ∈ K then y K else 0) =
            ∑ K ∈ edges, if v ∈ K then (1 / 2 : ℝ) else 0 := by
          have hsub : ∀ K : Finset (Fin 5),
              (if v ∈ K then y K else 0) =
                if K ∈ edges then (if v ∈ K then (1 / 2 : ℝ) else 0) else 0 := fun K => by
            dsimp only [y]; split_ifs <;> rfl
          simp_rw [hsub]
          rw [← Finset.sum_filter]
          have : Finset.univ.filter (fun K : Finset (Fin 5) => K ∈ edges) = edges := by
            ext K; simp
          rw [this]
        rw [hfilt]
        have hval : ∑ K ∈ edges, (if v ∈ K then (1 / 2 : ℝ) else 0) = 1 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard2 : (edges.filter (fun K => v ∈ K)).card = 2 := by
            fin_cases v <;> decide
          rw [hcard2]; norm_num
        linarith
    have hsum : ∑ K : Finset (Fin 5), y K = 5 / 2 := by
      have hfilt : ∑ K : Finset (Fin 5), y K = ∑ _K ∈ edges, (1 / 2 : ℝ) := by
        dsimp only [y]
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun K : Finset (Fin 5) => K ∈ edges) = edges := by
          ext K; simp
        rw [this]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      have hcard : edges.card = 5 := by decide
      rw [hcard]; norm_num
    exact csInf_le (fracCliqueCover_bddBelow graphC5) ⟨y, hy, hsum.symm⟩
  · refine le_csInf (fracCliqueCover_nonempty graphC5) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hdouble : (5 : ℝ) ≤ 2 * ∑ K : Finset (Fin 5), y K := by
      calc (5 : ℝ) = ∑ _v : Fin 5, (1 : ℝ) := by simp
        _ ≤ ∑ v : Fin 5, ∑ K : Finset (Fin 5), if v ∈ K then y K else 0 :=
              Finset.sum_le_sum fun v _ => hy.2.2 v
        _ = ∑ K : Finset (Fin 5), ∑ v : Fin 5, if v ∈ K then y K else 0 := Finset.sum_comm
        _ = ∑ K : Finset (Fin 5), (K.card : ℝ) * y K := by
              refine Finset.sum_congr rfl fun K _ => ?_
              rw [← Finset.sum_filter]
              have : Finset.univ.filter (fun v : Fin 5 => v ∈ K) = K := by ext v; simp
              rw [this, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ K : Finset (Fin 5), 2 * y K := by
              refine Finset.sum_le_sum fun K _ => ?_
              by_cases hcl : IsCliqueFinset graphC5 K
              · have hle : (K.card : ℝ) ≤ 2 := by exact_mod_cast graphC5_clique_card_le_two hcl
                exact mul_le_mul_of_nonneg_right hle (hy.1 K)
              · simp [hy.2.1 K hcl]
        _ = 2 * ∑ K : Finset (Fin 5), y K := (Finset.mul_sum _ _ _).symm
    linarith

/-- Exact independence number `α(C₅) = 2`. -/
theorem indepNum_C5_eq_two : IndependentSets.indepNum graphC5 = 2 := by
  apply le_antisymm
  · obtain ⟨I, hI, hcard⟩ := IndependentSets.exists_maxIndep graphC5
    rw [← hcard]
    by_contra hgt
    have h3 : 3 ≤ I.card := by omega
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
    have h1 := hI a (hSI (by simp)) b (hSI (by simp))
    have h2 := hI a (hSI (by simp)) c (hSI (by simp))
    have h3' := hI b (hSI (by simp)) c (hSI (by simp))
    simp only [graphC5_adj_iff] at h1 h2 h3'
    revert hab hac hbc h1 h2 h3'
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · have h02 : ∀ u ∈ ({0, 2} : Finset (Fin 5)), ∀ v ∈ ({0, 2} : Finset (Fin 5)),
        ¬ graphC5.Adj u v := by
      intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, graphC5_adj_iff] at hu hv ⊢
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
    calc 2 = ({0, 2} : Finset (Fin 5)).card := by decide
      _ ≤ IndependentSets.indepNum graphC5 := IndependentSets.card_le_indepNum h02

/-- **Strict SDP-over-LP Separation on `C₅`:**
`ϑ(C₅) = √5 < 5 / 2 = χ̄_f(C₅)`. -/
theorem lovaszTheta_C5_lt_fracCliqueCover_C5 :
    lovaszTheta graphC5 < fracCliqueCover graphC5 := by
  rw [lovaszTheta_C5_eq_sqrt_five, fracCliqueCover_C5_eq_five_halves]
  have hsq : (Real.sqrt 5) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

/-- **Strict Three-Way Sandwich Separation on `C₅`:**
`2 = α(C₅) < √5 = ϑ(C₅) < 5/2 = χ̄_f(C₅)`. -/
theorem C5_strict_sandwich :
    (IndependentSets.indepNum graphC5 : ℝ) < lovaszTheta graphC5 ∧
    lovaszTheta graphC5 < fracCliqueCover graphC5 := by
  refine ⟨?_, lovaszTheta_C5_lt_fracCliqueCover_C5⟩
  rw [indepNum_C5_eq_two, lovaszTheta_C5_eq_sqrt_five]
  have hsq : ((2 : ℕ) : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

end PentagonTheorem

/-! ## Section 6: Hoffman Spectral Bridge & Schrijver's `ϑ'(G)` -/

section SpectralAndSchrijver

variable {V : Type*} [Fintype V]

/-- Real symmetric `{0, 1}` adjacency matrix of a `SimpleGraph V`. -/
noncomputable def simpleAdjMat (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

omit [Fintype V] in
lemma simpleAdjMat_isHermitian (G : SimpleGraph V) : (simpleAdjMat G).IsHermitian := by
  ext u v
  simp only [simpleAdjMat, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
    simp [h, h']

lemma simpleAdjMat_trace_zero (G : SimpleGraph V) : (simpleAdjMat G).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, simpleAdjMat]

/-- **General Symmetric Eigenvalue Upper Bound:**
for any real symmetric matrix `A` equal to `1` on all non-edges and diagonal of `G`,
`ϑ(G) ≤ λ_max(A)`. -/
theorem lovaszTheta_le_maxEig_of_dualMat [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hnon : ∀ i j : V, ¬ G.Adj i j → A i j = 1) :
    lovaszTheta G ≤ SpectralGap.maxEig hA := by
  have hfeas : IsDualFeasible G (SpectralGap.maxEig hA) A := by
    refine ⟨hA, hnon, ?_⟩
    rw [posSemidef_iff_dotProduct_mulVec_nonneg]
    refine ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul _ Matrix.isHermitian_one) hA,
      fun x => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    linarith [SpectralGap.rayleigh_le_maxEig hA x]
  exact lovaszTheta_le_dual_val hfeas

/-- For any `d`-regular graph (`d > 0`) on nonempty `V`, the smallest adjacency eigenvalue
is strictly negative (`λ_min(A_G) < 0`). -/
lemma minEig_simpleAdjMat_neg_of_regular [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {d : ℝ} (hd : 0 < d)
    (hreg : ∀ v : V, ∑ u : V, simpleAdjMat G v u = d) :
    SpectralGap.minEig (simpleAdjMat_isHermitian G) < 0 := by
  have hA := simpleAdjMat_isHermitian G
  have hmul : simpleAdjMat G *ᵥ SpectralGap.oneVec V = d • SpectralGap.oneVec V := by
    ext v
    simp only [Matrix.mulVec, dotProduct, SpectralGap.oneVec, mul_one, Pi.smul_apply, smul_eq_mul]
    exact hreg v
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_le_max : d ≤ SpectralGap.maxEig hA := by
    have hray := SpectralGap.rayleigh_le_maxEig hA (SpectralGap.oneVec V)
    rw [hmul, dotProduct_smul, smul_eq_mul, SpectralGap.oneVec_dotProduct_self] at hray
    nlinarith
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  have hk₀_pos : 0 < hA.eigenvalues k₀ := by
    have : SpectralGap.maxEig hA = hA.eigenvalues k₀ := hk₀
    linarith
  by_contra hge
  push Not at hge
  have hall_nn : ∀ k : V, 0 ≤ hA.eigenvalues k := fun k =>
    le_trans hge (SpectralGap.minEig_le_eigenvalue hA k)
  have hsum_pos : 0 < ∑ k : V, hA.eigenvalues k :=
    Finset.sum_pos' (fun k _ => hall_nn k) ⟨k₀, Finset.mem_univ k₀, hk₀_pos⟩
  have htr : ∑ k : V, hA.eigenvalues k = 0 := by
    rw [← SpectralGap.trace_eq_sum_eigenvalues hA, simpleAdjMat_trace_zero G]
  linarith

/-- **Lovász–Hoffman Spectral Bound (Real Regular Form):**
for any finite simple graph `G` whose adjacency matrix is `d`-regular (`d > 0`),
`ϑ(G) ≤ -|V| * λ_min(A_G) / (d - λ_min(A_G))`. -/
theorem lovaszTheta_le_hoffman_of_regular_real [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {d : ℝ} (hd : 0 < d)
    (hreg : ∀ v : V, ∑ u : V, simpleAdjMat G v u = d) :
    lovaszTheta G ≤ -(Fintype.card V : ℝ) * SpectralGap.minEig (simpleAdjMat_isHermitian G) /
      (d - SpectralGap.minEig (simpleAdjMat_isHermitian G)) := by
  have hA := simpleAdjMat_isHermitian G
  set n : ℝ := (Fintype.card V : ℝ)
  set lm : ℝ := SpectralGap.minEig hA
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hlm_neg : lm < 0 := minEig_simpleAdjMat_neg_of_regular hd hreg
  have hdenom_pos : 0 < d - lm := by linarith
  set t : ℝ := -n * lm / (d - lm)
  set c : ℝ := n / (d - lm)
  have hc_pos : 0 < c := div_pos hn_pos hdenom_pos
  let M : Matrix V V ℝ := SpectralGap.allOnesMat V - c • simpleAdjMat G
  have hM_herm : M.IsHermitian :=
    SpectralGap.isHermitian_sub posSemidef_allOnesMat.isHermitian (SpectralGap.isHermitian_smul c hA)
  have hM_non : ∀ i j : V, ¬ G.Adj i j → M i j = 1 := by
    intro i j hnadj
    simp [M, SpectralGap.allOnesMat, simpleAdjMat, hnadj]
  have hAdj_one : simpleAdjMat G *ᵥ SpectralGap.oneVec V = d • SpectralGap.oneVec V := by
    ext v
    simp only [Matrix.mulVec, dotProduct, SpectralGap.oneVec, mul_one, Pi.smul_apply, smul_eq_mul]
    exact hreg v
  have hJ_one : SpectralGap.allOnesMat V *ᵥ SpectralGap.oneVec V = n • SpectralGap.oneVec V := by
    ext v
    simp [Matrix.mulVec, dotProduct, SpectralGap.allOnesMat, SpectralGap.oneVec, n]
  have hM_one : M *ᵥ SpectralGap.oneVec V = t • SpectralGap.oneVec V := by
    rw [show M = SpectralGap.allOnesMat V - c • simpleAdjMat G from rfl,
      Matrix.sub_mulVec, Matrix.smul_mulVec, hJ_one, hAdj_one, smul_smul, ← sub_smul]
    congr 1
    dsimp only [t, c]
    field_simp [ne_of_gt hdenom_pos]
    ring
  have hM_feas : IsDualFeasible G t M := by
    refine ⟨hM_herm, hM_non, ?_⟩
    rw [posSemidef_iff_dotProduct_mulVec_nonneg]
    refine ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul t Matrix.isHermitian_one) hM_herm,
      fun x => ?_⟩
    let α : ℝ := (x ⬝ᵥ SpectralGap.oneVec V) / n
    let y : V → ℝ := x - α • SpectralGap.oneVec V
    have hy_orth : y ⬝ᵥ SpectralGap.oneVec V = 0 := by
      simp only [y, sub_dotProduct, smul_dotProduct, smul_eq_mul, SpectralGap.oneVec_dotProduct_self]
      change (x ⬝ᵥ SpectralGap.oneVec V) - α * n = 0
      dsimp only [α]
      field_simp [ne_of_gt hn_pos]
      ring
    have hx_decomp : x = y + α • SpectralGap.oneVec V := by
      ext v; simp [y]
    have hxx : x ⬝ᵥ x = y ⬝ᵥ y + α ^ 2 * n := by
      conv_lhs => rw [hx_decomp]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        hy_orth, dotProduct_comm (SpectralGap.oneVec V) y, hy_orth,
        SpectralGap.oneVec_dotProduct_self]
      change y ⬝ᵥ y + α * 0 + (α * 0 + α * (α * n)) = y ⬝ᵥ y + α ^ 2 * n
      ring
    have hJy : SpectralGap.allOnesMat V *ᵥ y = 0 := by
      ext v
      have hsum : ∑ u : V, y u = 0 := by simpa [SpectralGap.dotProduct_oneVec] using hy_orth
      simp [Matrix.mulVec, dotProduct, SpectralGap.allOnesMat, hsum]
    have hMy : M *ᵥ y = (-c) • (simpleAdjMat G *ᵥ y) := by
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, hJy, zero_sub, neg_smul]
    have hxMx : x ⬝ᵥ (M *ᵥ x) = -c * (y ⬝ᵥ (simpleAdjMat G *ᵥ y)) + α ^ 2 * t * n := by
      conv_lhs => rw [hx_decomp]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hM_one, add_dotProduct, dotProduct_add,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hy_orth, SpectralGap.oneVec_dotProduct_self]
      have horth2 : SpectralGap.oneVec V ⬝ᵥ (M *ᵥ y) = 0 := by
        rw [SpectralGap.dotProduct_mulVec_comm_of_isHermitian hM_herm, hM_one,
          dotProduct_smul, smul_eq_mul, hy_orth, mul_zero]
      rw [horth2, hMy, dotProduct_smul, smul_eq_mul]
      change (-c) * (y ⬝ᵥ (simpleAdjMat G *ᵥ y)) + α * (t * 0) + (α * 0 + α * (α * (t * n))) = _
      ring
    have hray := SpectralGap.minEig_le_rayleigh hA y
    have hmul_c : -c * (y ⬝ᵥ (simpleAdjMat G *ᵥ y)) ≤ t * (y ⬝ᵥ y) := by
      have h1 : c * (lm * (y ⬝ᵥ y)) ≤ c * (y ⬝ᵥ (simpleAdjMat G *ᵥ y)) :=
        mul_le_mul_of_nonneg_left hray (le_of_lt hc_pos)
      have h2 : -(c * (lm * (y ⬝ᵥ y))) = t * (y ⬝ᵥ y) := by
        dsimp only [c, t]; ring
      linarith
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hxMx, hxx]
    linarith
  exact lovaszTheta_le_dual_val hM_feas

/-- **Lovász–Hoffman Spectral Bound (Graph-Degree Regular Form):**
for every `d`-regular finite simple graph `G` (`0 < d`),
`ϑ(G) ≤ -|V| * λ_min(A_G) / (d - λ_min(A_G))`. -/
theorem lovaszTheta_le_hoffman_of_regular [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hreg : ∀ v : V, G.degree v = d) :
    lovaszTheta G ≤ -(Fintype.card V : ℝ) * SpectralGap.minEig (simpleAdjMat_isHermitian G) /
      ((d : ℝ) - SpectralGap.minEig (simpleAdjMat_isHermitian G)) := by
  refine lovaszTheta_le_hoffman_of_regular_real (Nat.cast_pos.mpr hd) fun v => ?_
  have hsum : ∑ u : V, simpleAdjMat G v u = (G.degree v : ℝ) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    simp only [simpleAdjMat, Matrix.of_apply]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun u : V => G.Adj v u) = G.neighborFinset v := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, hreg v]

/-! ### Schrijver's `ϑ'(G)` (1979) -/

/-- Primal feasibility for Schrijver's `ϑ'(G)`: PSD, trace `1`, zero on edges, AND entrywise
nonnegative (`B_{ij} ≥ 0`). -/
def IsSchrijverFeasible (G : SimpleGraph V) (B : Matrix V V ℝ) : Prop :=
  IsPrimalFeasible G B ∧ ∀ i j : V, 0 ≤ B i j

/-- **Schrijver's `ϑ'(G)` (1979):**
`sup {∑ i j, B i j | B ⪰ 0, tr(B) = 1, B_{ij} = 0 on edges, B_{ij} ≥ 0}`. -/
noncomputable def schrijverTheta (G : SimpleGraph V) : ℝ :=
  sSup {s : ℝ | ∃ B : Matrix V V ℝ, IsSchrijverFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j}

/-- Dual feasibility for Schrijver's `ϑ'(G)`: `A` symmetric, `A_{ij} ≥ 1` on non-edges and
diagonal, and `t I - A ⪰ 0`. -/
def IsSchrijverDualFeasible [DecidableEq V] (G : SimpleGraph V) (t : ℝ) (A : Matrix V V ℝ) : Prop :=
  A.IsHermitian ∧ (∀ i j : V, ¬ G.Adj i j → 1 ≤ A i j) ∧ (t • (1 : Matrix V V ℝ) - A).PosSemidef

/-- Dual SDP formulation of Schrijver's `ϑ'(G)`. -/
noncomputable def schrijverThetaDual [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sInf {t : ℝ | ∃ A : Matrix V V ℝ, IsSchrijverDualFeasible G t A}

lemma schrijverTheta_bddAbove (G : SimpleGraph V) :
    BddAbove {s : ℝ | ∃ B : Matrix V V ℝ, IsSchrijverFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j} := by
  obtain ⟨M, hM⟩ := lovaszThetaPrimal_bddAbove G
  exact ⟨M, by rintro _ ⟨B, hB, rfl⟩; exact hM ⟨B, hB.1, rfl⟩⟩

lemma normId_isSchrijverFeasible [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    IsSchrijverFeasible G ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ)) := by
  refine ⟨normId_isPrimalFeasible G, fun i j => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) zero_le_one
  · simp

lemma schrijverTheta_nonempty [Nonempty V] (G : SimpleGraph V) :
    {s : ℝ | ∃ B : Matrix V V ℝ, IsSchrijverFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j}.Nonempty := by
  classical
  exact ⟨_, _, normId_isSchrijverFeasible G, rfl⟩

lemma one_le_schrijverTheta [Nonempty V] (G : SimpleGraph V) : 1 ≤ schrijverTheta G := by
  classical
  have hmem : (1 : ℝ) ∈ {s : ℝ | ∃ B : Matrix V V ℝ, IsSchrijverFeasible G B ∧
      s = ∑ i : V, ∑ j : V, B i j} := by
    refine ⟨(Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ), normId_isSchrijverFeasible G, ?_⟩
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact (mul_inv_cancel₀ (ne_of_gt hn_pos)).symm
  exact le_csSup (schrijverTheta_bddAbove G) hmem

lemma schrijverTheta_empty [IsEmpty V] (G : SimpleGraph V) : schrijverTheta G = 0 := by
  have hemp : {s : ℝ | ∃ B : Matrix V V ℝ, IsSchrijverFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro B ⟨hB, _⟩
    have htr : B.trace = 0 := by simp [Matrix.trace]
    linarith [hB.1.2.1]
  rw [schrijverTheta, hemp, Real.sSup_empty]

lemma schrijverTheta_nonneg (G : SimpleGraph V) : 0 ≤ schrijverTheta G := by
  by_cases hne : Nonempty V
  · exact le_trans zero_le_one (one_le_schrijverTheta G)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [schrijverTheta_empty]

/-- **Lower Schrijver Sandwich Bound:** `α(G) ≤ ϑ'(G)`. -/
theorem indepNum_le_schrijverTheta (G : SimpleGraph V) :
    (IndependentSets.indepNum G : ℝ) ≤ schrijverTheta G := by
  classical
  obtain ⟨I, hI, hcard⟩ := IndependentSets.exists_maxIndep G
  rw [← hcard]
  by_cases hI0 : I.card = 0
  · rw [hI0, Nat.cast_zero]; exact schrijverTheta_nonneg G
  · have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
    let ind : V → ℝ := SpectralGap.indVec I
    let B : Matrix V V ℝ := (I.card : ℝ)⁻¹ • Matrix.vecMulVec ind ind
    have hB : IsSchrijverFeasible G B := by
      refine ⟨⟨posSemidef_smul (inv_nonneg.mpr (le_of_lt hI_pos)) (posSemidef_vecMulVec ind), ?_, ?_⟩,
        fun i j => ?_⟩
      · simp only [B, Matrix.trace_smul, smul_eq_mul]
        have htr : (Matrix.vecMulVec ind ind).trace = (I.card : ℝ) := by
          simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using
            SpectralGap.indVec_dotProduct_self I
        rw [htr, inv_mul_cancel₀ (ne_of_gt hI_pos)]
      · intro u v hadj
        simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ind, SpectralGap.indVec]
        by_cases hu : u ∈ I
        · by_cases hv : v ∈ I
          · exact absurd hadj (hI u hu v hv)
          · simp [hv]
        · simp [hu]
      · simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ind, SpectralGap.indVec]
        split_ifs <;> positivity
    have hsum : ∑ i : V, ∑ j : V, B i j = (I.card : ℝ) := by
      simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, ind, SpectralGap.indVec]
      have h1 : ∑ i : V, ∑ j : V, (I.card : ℝ)⁻¹ *
            ((if i ∈ I then (1 : ℝ) else 0) * (if j ∈ I then 1 else 0)) =
          (I.card : ℝ)⁻¹ * ((∑ i : V, if i ∈ I then (1 : ℝ) else 0) *
            (∑ j : V, if j ∈ I then (1 : ℝ) else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hcard_sum : (∑ i : V, if i ∈ I then (1 : ℝ) else 0) = (I.card : ℝ) := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun i : V => i ∈ I) = I := by ext i; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1, hcard_sum]
      field_simp [ne_of_gt hI_pos]
    exact le_csSup (schrijverTheta_bddAbove G) ⟨B, hB, hsum.symm⟩

/-- **Upper Schrijver Sandwich Bound:** `ϑ'(G) ≤ ϑ(G)`. -/
theorem schrijverTheta_le_lovaszTheta (G : SimpleGraph V) :
    schrijverTheta G ≤ lovaszTheta G := by
  by_cases hne : Nonempty V
  · calc schrijverTheta G ≤ lovaszThetaPrimal G := by
          refine csSup_le (schrijverTheta_nonempty G) ?_
          rintro _ ⟨B, hB, rfl⟩
          exact le_csSup (lovaszThetaPrimal_bddAbove G) ⟨B, hB.1, rfl⟩
      _ ≤ lovaszTheta G := lovaszThetaPrimal_le_lovaszTheta G
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [schrijverTheta_empty, lovaszTheta_empty]

/-- Pointwise weak duality for Schrijver's `ϑ'(G)`. -/
theorem schrijver_sum_le_dual_val [DecidableEq V] {G : SimpleGraph V} {B A : Matrix V V ℝ} {t : ℝ}
    (hB : IsSchrijverFeasible G B) (hA : IsSchrijverDualFeasible G t A) :
    ∑ i : V, ∑ j : V, B i j ≤ t := by
  have hnn := frobInner_nonneg_of_posSemidef hB.1.1 hA.2.2
  have h1 : ∑ i : V, ∑ j : V, B i j * (t • (1 : Matrix V V ℝ)) i j = t := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    calc ∑ i : V, B i i * t = t * B.trace := by
            simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = t := by rw [hB.1.2.1, mul_one]
  have h2 : ∑ i : V, ∑ j : V, B i j ≤ ∑ i : V, ∑ j : V, B i j * A i j := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hadj : G.Adj i j
    · simp [hB.1.2.2 i j hadj]
    · have hge := hA.2.1 i j hadj
      nlinarith [hB.2 i j]
  have hsub : ∑ i : V, ∑ j : V, B i j * (t • (1 : Matrix V V ℝ) - A) i j =
      t - ∑ i : V, ∑ j : V, B i j * A i j := by
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, h1]
  linarith

lemma schrijverThetaDual_bddBelow [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    BddBelow {t : ℝ | ∃ A : Matrix V V ℝ, IsSchrijverDualFeasible G t A} := by
  refine ⟨1, ?_⟩
  rintro t ⟨A, hA⟩
  let v₀ : V := Classical.arbitrary V
  have hd := posSemidef_diag_nonneg hA.2.2 v₀
  have hA0 : 1 ≤ A v₀ v₀ := hA.2.1 v₀ v₀ (G.loopless.irrefl v₀)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hd
  linarith

lemma schrijverThetaDual_nonempty [DecidableEq V] (G : SimpleGraph V) :
    {t : ℝ | ∃ A : Matrix V V ℝ, IsSchrijverDualFeasible G t A}.Nonempty := by
  obtain ⟨hH, hnon, hpsd⟩ := allOnes_isDualFeasible G
  exact ⟨(Fintype.card V : ℝ), SpectralGap.allOnesMat V, hH, fun i j h => le_of_eq (hnon i j h).symm, hpsd⟩

lemma schrijverThetaDual_empty [DecidableEq V] [IsEmpty V] (G : SimpleGraph V) :
    schrijverThetaDual G = 0 := by
  have huniv : {t : ℝ | ∃ A : Matrix V V ℝ, IsSchrijverDualFeasible G t A} = Set.univ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨0, Matrix.isHermitian_zero, fun i => IsEmpty.elim ‹IsEmpty V› i, ?_⟩
    rw [posSemidef_iff_dotProduct_mulVec_nonneg]
    exact ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul _ Matrix.isHermitian_one)
      Matrix.isHermitian_zero, fun x => by simp [dotProduct]⟩
  rw [schrijverThetaDual, huniv]
  exact Real.sInf_of_not_bddBelow (by rintro ⟨b, hb⟩; linarith [hb (Set.mem_univ (b - 1))])

/-- Weak duality for Schrijver's `ϑ'(G)`: `schrijverTheta G ≤ schrijverThetaDual G`. -/
theorem schrijverTheta_le_schrijverThetaDual [DecidableEq V] (G : SimpleGraph V) :
    schrijverTheta G ≤ schrijverThetaDual G := by
  by_cases hne : Nonempty V
  · refine csSup_le (schrijverTheta_nonempty G) ?_
    rintro _ ⟨B, hB, rfl⟩
    refine le_csInf (schrijverThetaDual_nonempty G) ?_
    rintro t ⟨A, hA⟩
    exact schrijver_sum_le_dual_val hB hA
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [schrijverTheta_empty, schrijverThetaDual_empty]

/-- **Strong SDP Duality for Schrijver's `ϑ'(G)`:** `schrijverTheta G = schrijverThetaDual G`. -/
theorem schrijverTheta_strong_duality [DecidableEq V] (G : SimpleGraph V) :
    schrijverTheta G = schrijverThetaDual G := by
  apply le_antisymm (schrijverTheta_le_schrijverThetaDual G)
  by_cases hne : Nonempty V
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := schrijverTheta G + ε
    have ht_gt : schrijverTheta G < t := by linarith
    have ht_gt1 : 1 < t := lt_of_le_of_lt (one_le_schrijverTheta G) ht_gt
    let K : Set (V × V → ℝ) := psdTraceOneSet V
    let Φ : (V × V → ℝ) → (V × V → ℝ) × ℝ := fun b => (b, (∑ p : V × V, b p) - t)
    have hΦ_cont : Continuous Φ :=
      continuous_id.prodMk ((continuous_finsetSum _ fun p _ => continuous_apply p).sub continuous_const)
    have hC_comp : IsCompact (Φ '' K) := (isCompact_psdTraceOneSet V).image hΦ_cont
    have hC_conv : Convex ℝ (Φ '' K) := by
      rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ α β hα hβ hαβ
      refine ⟨α • b₁ + β • b₂, convex_psdTraceOneSet V hb₁ hb₂ hα hβ hαβ, ?_⟩
      apply Prod.ext
      · rfl
      · simp only [Φ, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ p : V × V, (α * b₁ p + β * b₂ p) =
            α * (∑ p : V × V, b₁ p) + β * (∑ p : V × V, b₂ p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [hsum]
        calc α * (∑ p : V × V, b₁ p) + β * (∑ p : V × V, b₂ p) - t
            = α * (∑ p : V × V, b₁ p) + β * (∑ p : V × V, b₂ p) - (α + β) * t := by
                rw [hαβ, one_mul]
          _ = α * ((∑ p : V × V, b₁ p) - t) + β * ((∑ p : V × V, b₂ p) - t) := by ring
    let D : Set ((V × V → ℝ) × ℝ) :=
      {z | (∀ i j : V, G.Adj i j → z.1 (i, j) = 0) ∧
           (∀ i j : V, ¬ G.Adj i j → 0 ≤ z.1 (i, j)) ∧ 0 ≤ z.2}
    have hD_closed : IsClosed D := by
      have h1 : IsClosed {z : (V × V → ℝ) × ℝ | ∀ i j : V, G.Adj i j → z.1 (i, j) = 0} := by
        have : {z : (V × V → ℝ) × ℝ | ∀ i j : V, G.Adj i j → z.1 (i, j) = 0} =
            ⋂ p : V × V, {z : (V × V → ℝ) × ℝ | G.Adj p.1 p.2 → z.1 p = 0} := by
          ext z; simp [Prod.forall]
        rw [this]
        refine isClosed_iInter fun p => ?_
        by_cases h : G.Adj p.1 p.2
        · simpa [h] using isClosed_eq ((continuous_apply p).comp continuous_fst) continuous_const
        · simp [h]
      have h2 : IsClosed {z : (V × V → ℝ) × ℝ | ∀ i j : V, ¬ G.Adj i j → 0 ≤ z.1 (i, j)} := by
        have : {z : (V × V → ℝ) × ℝ | ∀ i j : V, ¬ G.Adj i j → 0 ≤ z.1 (i, j)} =
            ⋂ p : V × V, {z : (V × V → ℝ) × ℝ | ¬ G.Adj p.1 p.2 → 0 ≤ z.1 p} := by
          ext z; simp [Prod.forall]
        rw [this]
        refine isClosed_iInter fun p => ?_
        by_cases h : ¬ G.Adj p.1 p.2
        · simpa [h] using isClosed_le continuous_const ((continuous_apply p).comp continuous_fst)
        · simp [h]
      have h3 : IsClosed {z : (V × V → ℝ) × ℝ | 0 ≤ z.2} :=
        isClosed_le continuous_const continuous_snd
      have hDeq : D = {z : (V × V → ℝ) × ℝ | ∀ i j : V, G.Adj i j → z.1 (i, j) = 0} ∩
          ({z : (V × V → ℝ) × ℝ | ∀ i j : V, ¬ G.Adj i j → 0 ≤ z.1 (i, j)} ∩
           {z : (V × V → ℝ) × ℝ | 0 ≤ z.2}) := by
        ext z; rfl
      rw [hDeq]
      exact h1.inter (h2.inter h3)
    have hD_conv : Convex ℝ D := by
      intro z₁ hz₁ z₂ hz₂ α β hα hβ _
      refine ⟨fun i j hadj => ?_, fun i j hnadj => ?_, ?_⟩
      · simp [hz₁.1 i j hadj, hz₂.1 i j hadj]
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hz₁.2.1 i j hnadj, hz₂.2.1 i j hnadj]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith [hz₁.2.2, hz₂.2.2]
    have hdisj : Disjoint (Φ '' K) D := by
      rw [Set.disjoint_left]
      rintro _ ⟨b, hbK, rfl⟩ ⟨hedge, hnn, hge0⟩
      have hfeas : IsSchrijverFeasible G (flatToMat b) := by
        refine ⟨⟨hbK.1, hbK.2, fun i j hadj => hedge i j hadj⟩, fun i j => ?_⟩
        by_cases hadj : G.Adj i j
        · exact le_of_eq (hedge i j hadj).symm
        · exact hnn i j hadj
      have hle : ∑ i : V, ∑ j : V, flatToMat b i j ≤ schrijverTheta G :=
        le_csSup (schrijverTheta_bddAbove G) ⟨flatToMat b, hfeas, rfl⟩
      have hsum_eq : ∑ p : V × V, b p = ∑ i : V, ∑ j : V, flatToMat b i j := by
        rw [Fintype.sum_prod_type]; rfl
      dsimp only [Φ] at hge0
      linarith
    obtain ⟨f, u, v, hfC, huv, hfD⟩ :=
      geometric_hahn_banach_compact_closed hC_conv hC_comp hD_conv hD_closed hdisj
    have hv_neg : v < 0 := by
      have h0 : ((0 : V × V → ℝ), (0 : ℝ)) ∈ D := ⟨fun _ _ _ => rfl, fun _ _ _ => le_rfl, le_rfl⟩
      have hfv := hfD _ h0
      have hf0 : f ((0 : V × V → ℝ), (0 : ℝ)) = 0 := map_zero f
      linarith
    have hu_neg : u < 0 := lt_trans huv hv_neg
    let Y : V → V → ℝ := fun i j => f (Pi.single (i, j) 1, 0)
    let β : ℝ := f (0, 1)
    have hf_decomp : ∀ z : (V × V → ℝ) × ℝ, f z = (∑ p : V × V, Y p.1 p.2 * z.1 p) + β * z.2 := by
      intro ⟨z1, z2⟩
      have hz : (z1, z2) =
          (∑ p : V × V, z1 p • (Pi.single p (1 : ℝ), (0 : ℝ))) + z2 • ((0 : V × V → ℝ), (1 : ℝ)) := by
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
      · refine Finset.sum_congr rfl fun p _ => by dsimp only [Y]; ring
      · dsimp only [β]; ring
    -- Non-edge entries of `Y` must be `≥ 0` because rays `(s • e_{i,j}, 0)` lie in `D`.
    have hY_nn : ∀ i j : V, ¬ G.Adj i j → 0 ≤ Y i j := by
      intro i j hnadj
      by_contra hlt
      have hneg : Y i j < 0 := not_le.mp hlt
      let s : ℝ := (-v + 1) / (-Y i j)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      let z : (V × V → ℝ) × ℝ := (Pi.single (i, j) s, 0)
      have hzD : z ∈ D := by
        refine ⟨fun a b hab => ?_, fun a b _ => ?_, le_rfl⟩
        · dsimp only [z]
          have hne : (a, b) ≠ (i, j) := fun heq => by
            cases heq; exact hnadj hab
          simp [Pi.single_eq_of_ne hne]
        · dsimp only [z]
          by_cases heq : (a, b) = (i, j)
          · rw [heq]; simp [le_of_lt hs_pos]
          · simp [Pi.single_eq_of_ne heq]
      have hfz := hfD z hzD
      rw [hf_decomp] at hfz
      have hsum : ∑ p : V × V, Y p.1 p.2 * z.1 p = Y i j * s := by
        rw [Finset.sum_eq_single (i, j)]
        · simp [z]
        · intro p _ hp; simp [z, Pi.single_eq_of_ne hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hfz
      have hval : Y i j * s = v - 1 := by
        dsimp only [s]
        have : Y i j * ((-v + 1) / (-Y i j)) = -((-Y i j) * ((-v + 1) / (-Y i j))) := by ring
        rw [this, mul_div_cancel₀ _ (by linarith)]
        ring
      simp only [z, mul_zero, add_zero] at hfz
      linarith
    -- Slater point `b₀ = (1 / |V|) • I ∈ K` forces `β > 0`.
    let b₀ : V × V → ℝ := fun p => if p.1 = p.2 then (Fintype.card V : ℝ)⁻¹ else 0
    have hb₀_mat : flatToMat b₀ = (Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ) := by
      ext i j; simp [flatToMat, b₀, Matrix.one_apply]
    have hb₀K : b₀ ∈ K := by
      have hfeas0 := normId_isPrimalFeasible G
      exact ⟨hb₀_mat ▸ hfeas0.1, hb₀_mat ▸ hfeas0.2.1⟩
    have hβ_pos : 0 < β := by
      have hfb₀ : f (Φ b₀) < u := hfC _ ⟨b₀, hb₀K, rfl⟩
      rw [hf_decomp] at hfb₀
      have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hsum0 : ∑ p : V × V, b₀ p = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [b₀, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (ne_of_gt hn_pos)
      have hY0_nn : 0 ≤ ∑ p : V × V, Y p.1 p.2 * b₀ p := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          simp only [b₀, ↓reduceIte]
          exact mul_nonneg (hY_nn i i (G.loopless.irrefl i)) (inv_nonneg.mpr (le_of_lt hn_pos))
        · simp [b₀, hij]
      dsimp only [Φ] at hfb₀
      rw [hsum0] at hfb₀
      nlinarith
    -- Symmetrized dual matrix `A i j = 1 + (Y i j + Y j i) / (2 * β)`.
    let A : Matrix V V ℝ := Matrix.of fun i j => 1 + (Y i j + Y j i) / (2 * β)
    have hA_herm : A.IsHermitian := by
      ext i j; simp [A, Matrix.conjTranspose_apply, star_trivial, add_comm]
    have hA_feas : IsSchrijverDualFeasible G t A := by
      refine ⟨hA_herm, fun i j hnadj => ?_, ?_⟩
      · simp only [A, Matrix.of_apply]
        have h1 : 0 ≤ Y i j := hY_nn i j hnadj
        have h2 : 0 ≤ Y j i := hY_nn j i (fun hji => hnadj hji.symm)
        have hdiv : 0 ≤ (Y i j + Y j i) / (2 * β) := div_nonneg (add_nonneg h1 h2) (by linarith)
        linarith
      · rw [posSemidef_iff_dotProduct_mulVec_nonneg]
        refine ⟨SpectralGap.isHermitian_sub (SpectralGap.isHermitian_smul t Matrix.isHermitian_one)
          hA_herm, fun x => ?_⟩
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have hxx_pos : 0 < x ⬝ᵥ x := (SpectralGap.dotProduct_self_pos_iff x).mpr hx0
          let bx : V × V → ℝ := fun p => (x ⬝ᵥ x)⁻¹ * (x p.1 * x p.2)
          have hbx_mat : flatToMat bx = (x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x := by
            ext i j; simp [flatToMat, bx, Matrix.vecMulVec_apply]
          have hbxK : bx ∈ K := by
            refine ⟨?_, ?_⟩
            · rw [hbx_mat]
              exact posSemidef_smul (inv_nonneg.mpr (le_of_lt hxx_pos)) (posSemidef_vecMulVec x)
            · rw [hbx_mat, Matrix.trace_smul, smul_eq_mul]
              have htr : (Matrix.vecMulVec x x).trace = x ⬝ᵥ x := rfl
              rw [htr, inv_mul_cancel₀ (ne_of_gt hxx_pos)]
          have hfbx : f (Φ bx) < u := hfC _ ⟨bx, hbxK, rfl⟩
          rw [hf_decomp] at hfbx
          have hsym_sum : ∑ p : V × V, Y p.1 p.2 * bx p =
              ∑ i : V, ∑ j : V, (Y i j + Y j i) / 2 * bx (i, j) := by
            rw [Fintype.sum_prod_type]
            have hswap : ∑ i : V, ∑ j : V, Y i j * bx (i, j) =
                ∑ i : V, ∑ j : V, Y j i * bx (i, j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                simp [bx, mul_comm]
            have hadd : (∑ i : V, ∑ j : V, Y i j * bx (i, j)) +
                (∑ i : V, ∑ j : V, Y j i * bx (i, j)) =
                ∑ i : V, ∑ j : V, (Y i j + Y j i) * bx (i, j) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            have hdiv : ∑ i : V, ∑ j : V, (Y i j + Y j i) / 2 * bx (i, j) =
                (∑ i : V, ∑ j : V, (Y i j + Y j i) * bx (i, j)) / 2 := by
              simp only [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            linarith
          have hA_bx : β * (∑ i : V, ∑ j : V, A i j * bx (i, j) - t) < 0 := by
            have hrew : β * (∑ i : V, ∑ j : V, A i j * bx (i, j) - t) =
                (∑ p : V × V, Y p.1 p.2 * bx p) + β * ((∑ p : V × V, bx p) - t) := by
              rw [hsym_sum, Fintype.sum_prod_type]
              have hsplit : ∑ i : V, ∑ j : V, A i j * bx (i, j) =
                  (∑ i : V, ∑ j : V, bx (i, j)) +
                  ∑ i : V, ∑ j : V, (Y i j + Y j i) / (2 * β) * bx (i, j) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by simp only [A, Matrix.of_apply]; ring
              rw [hsplit]
              have hmulβ : β * ∑ i : V, ∑ j : V, (Y i j + Y j i) / (2 * β) * bx (i, j) =
                  ∑ i : V, ∑ j : V, (Y i j + Y j i) / 2 * bx (i, j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by field_simp [ne_of_gt hβ_pos]
              linarith
            dsimp only [Φ] at hfbx
            linarith
          have hlt : ∑ i : V, ∑ j : V, A i j * bx (i, j) < t := by
            have : ∑ i : V, ∑ j : V, A i j * bx (i, j) - t < 0 :=
              neg_of_mul_neg_right hA_bx (le_of_lt hβ_pos)
            linarith
          have hquad_eq : ∑ i : V, ∑ j : V, A i j * bx (i, j) =
              (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) := by
            simp only [bx, dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hquad_eq] at hlt
          have hxAx : x ⬝ᵥ (A *ᵥ x) < t * (x ⬝ᵥ x) := by
            have := mul_lt_mul_of_pos_left hlt hxx_pos
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hxx_pos), one_mul] at this
            linarith
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul]
          linarith
    exact csInf_le (schrijverThetaDual_bddBelow G) ⟨A, hA_feas⟩
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [schrijverThetaDual_empty, schrijverTheta_empty]

/-- **Strong-Product Supermultiplicativity of Schrijver's `ϑ'(G)`:**
`ϑ'(G) * ϑ'(H) ≤ ϑ'(G ⊠ H)`. -/
theorem schrijverTheta_strongProd_supermul {W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    schrijverTheta G * schrijverTheta H ≤ schrijverTheta (strongProd G H) := by
  classical
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · have hpair : ∀ {s₁ s₂ : ℝ},
          s₁ ∈ {s : ℝ | ∃ B : Matrix V V ℝ, IsSchrijverFeasible G B ∧ s = ∑ i : V, ∑ j : V, B i j} →
          s₂ ∈ {s : ℝ | ∃ B : Matrix W W ℝ, IsSchrijverFeasible H B ∧ s = ∑ i : W, ∑ j : W, B i j} →
          s₁ * s₂ ≤ schrijverTheta (strongProd G H) := by
        rintro _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩
        let B : Matrix (V × W) (V × W) ℝ := Matrix.of fun p q => B₁ p.1 q.1 * B₂ p.2 q.2
        have hB : IsSchrijverFeasible (strongProd G H) B := by
          refine ⟨⟨posSemidef_kronecker hB₁.1.1 hB₂.1.1, ?_, ?_⟩, fun p q =>
            mul_nonneg (hB₁.2 p.1 q.1) (hB₂.2 p.2 q.2)⟩
          · simp only [B, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
            have hfac : ∑ i : V, ∑ j : W, B₁ i i * B₂ j j = B₁.trace * B₂.trace := by
              simp only [Matrix.trace, Matrix.diag]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            rw [hfac, hB₁.1.2.1, hB₂.1.2.1, mul_one]
          · intro p q ⟨hpq, h1, h2⟩
            simp only [B, Matrix.of_apply]
            rcases h1 with heq1 | hadj1
            · rcases h2 with heq2 | hadj2
              · exact absurd (Prod.ext heq1 heq2) hpq
              · simp [hB₂.1.2.2 p.2 q.2 hadj2]
            · simp [hB₁.1.2.2 p.1 q.1 hadj1]
        have hsum : ∑ p : V × W, ∑ q : V × W, B p q =
            (∑ i₁ : V, ∑ j₁ : V, B₁ i₁ j₁) * (∑ i₂ : W, ∑ j₂ : W, B₂ i₂ j₂) := by
          calc ∑ p : V × W, ∑ q : V × W, B p q
              = ∑ i₁ : V, ∑ i₂ : W, ∑ j₁ : V, ∑ j₂ : W, B₁ i₁ j₁ * B₂ i₂ j₂ := by
                  simp only [B, Matrix.of_apply, Fintype.sum_prod_type]
            _ = ∑ i₁ : V, ∑ j₁ : V, ∑ i₂ : W, ∑ j₂ : W, B₁ i₁ j₁ * B₂ i₂ j₂ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = (∑ i₁ : V, ∑ j₁ : V, B₁ i₁ j₁) * (∑ i₂ : W, ∑ j₂ : W, B₂ i₂ j₂) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i₁ _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j₁ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i₂ _ => (Finset.mul_sum _ _ _).symm
        exact le_csSup (schrijverTheta_bddAbove (strongProd G H)) ⟨B, hB, hsum.symm⟩
      have hH_pos : 0 < schrijverTheta H := lt_of_lt_of_le zero_lt_one (one_le_schrijverTheta H)
      have hstep1 : ∀ s₁ ∈ {s : ℝ | ∃ B : Matrix V V ℝ, IsSchrijverFeasible G B ∧
          s = ∑ i : V, ∑ j : V, B i j},
          s₁ ≤ schrijverTheta (strongProd G H) / schrijverTheta H := by
        intro s₁ hs₁
        have hs₁_nn : 0 ≤ s₁ := by
          rcases hs₁ with ⟨B₁, hB₁, rfl⟩
          exact sum_entries_nonneg_of_posSemidef hB₁.1.1
        rw [le_div_iff₀ hH_pos]
        by_cases hs₁0 : s₁ = 0
        · rw [hs₁0, zero_mul]
          exact schrijverTheta_nonneg _
        · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_nn (Ne.symm hs₁0)
          have hle_H : schrijverTheta H ≤ schrijverTheta (strongProd G H) / s₁ := by
            refine csSup_le (schrijverTheta_nonempty H) fun s₂ hs₂ => ?_
            exact (le_div_iff₀ hs₁_pos).mpr (by linarith [hpair hs₁ hs₂])
          have := (le_div_iff₀ hs₁_pos).mp hle_H
          linarith
      have hfin := csSup_le (schrijverTheta_nonempty G) hstep1
      exact (le_div_iff₀ hH_pos).mp hfin
    · have hEW : IsEmpty W := not_nonempty_iff.mp hW
      have : IsEmpty (V × W) := ⟨fun p => hEW.elim p.2⟩
      rw [schrijverTheta_empty (strongProd G H), schrijverTheta_empty H, mul_zero]
  · have hEV : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty (V × W) := ⟨fun p => hEV.elim p.1⟩
    rw [schrijverTheta_empty (strongProd G H), schrijverTheta_empty G, zero_mul]

/-- Exact Schrijver value on `C₅`: `ϑ'(C₅) = √5`. -/
theorem schrijverTheta_C5_eq_sqrt_five : schrijverTheta graphC5 = Real.sqrt 5 := by
  apply le_antisymm
  · exact (schrijverTheta_le_lovaszTheta graphC5).trans (le_of_eq lovaszTheta_C5_eq_sqrt_five)
  · set s5 : ℝ := Real.sqrt 5
    have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
    have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_gt2 : 2 < s5 := by nlinarith
    have hs5_lt3 : s5 < 3 := by nlinarith
    -- Explicit optimal entrywise-nonnegative PSD matrix `B` for `C₅` with sum `√5`:
    -- `B = (1/5) I + ((√5 - 1)/10) A_{C₅ᶜ} = (√5/25) J + ((5-√5)/50) Qᵀ Q`.
    let A5 : Matrix (Fin 5) (Fin 5) ℝ := simpleAdjMat graphC5
    let J5 : Matrix (Fin 5) (Fin 5) ℝ := SpectralGap.allOnesMat (Fin 5)
    let Q : Matrix (Fin 5) (Fin 5) ℝ :=
      A5 - ((s5 - 1) / 2) • (1 : Matrix (Fin 5) (Fin 5) ℝ) - ((5 - s5) / 10) • J5
    let B : Matrix (Fin 5) (Fin 5) ℝ :=
      (s5 / 25) • J5 + ((5 - s5) / 50) • (Qᵀ * Q)
    -- Verify exact entries of `A5 * A5 + A5 - 1 = J5`.
    have hA5_sq : A5 * A5 = J5 - A5 + (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
      ext i j
      simp only [A5, J5, simpleAdjMat, SpectralGap.allOnesMat, Matrix.mul_apply, Matrix.of_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_five, graphC5_adj_iff]
      fin_cases i <;> fin_cases j <;> norm_num
    have hA5_J5 : A5 * J5 = (2 : ℝ) • J5 := by
      ext i j
      simp only [A5, J5, simpleAdjMat, SpectralGap.allOnesMat, Matrix.mul_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_five, graphC5_adj_iff]
      fin_cases i <;> fin_cases j <;> norm_num
    have hJ5_A5 : J5 * A5 = (2 : ℝ) • J5 := by
      ext i j
      simp only [A5, J5, simpleAdjMat, SpectralGap.allOnesMat, Matrix.mul_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_five, graphC5_adj_iff]
      fin_cases i <;> fin_cases j <;> norm_num
    have hJ5_sq : J5 * J5 = (5 : ℝ) • J5 := by
      ext i j
      simp only [J5, SpectralGap.allOnesMat, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_five]
      norm_num
    have hQ_sym : Qᵀ = Q := by
      have hA5_t : A5ᵀ = A5 := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (simpleAdjMat_isHermitian graphC5).eq
      have hJ5_t : J5ᵀ = J5 := by ext i j; rfl
      simp only [Q, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA5_t, hJ5_t]
    -- Compute `B` explicitly in `{1, A5, J5}` basis.
    have hB_closed : B = ((3 - s5) / 10) • (1 : Matrix (Fin 5) (Fin 5) ℝ) +
        ((s5 - 1) / 10) • (J5 - A5) := by
      have hQ_sq : Qᵀ * Q = ((5 - s5) / 2) • (1 : Matrix (Fin 5) (Fin 5) ℝ) -
          s5 • A5 + ((s5 - 1) / 2) • J5 := by
        rw [hQ_sym]
        dsimp only [Q]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, hA5_sq, hA5_J5, hJ5_A5, hJ5_sq]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination
          ((1 : Matrix (Fin 5) (Fin 5) ℝ) a b / 4 - J5 a b / 20) * hs5_sq
      dsimp only [B]
      rw [hQ_sq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination
        ((1 : Matrix (Fin 5) (Fin 5) ℝ) i j / 100 + A5 i j / 50 - J5 i j / 100) * hs5_sq
    have hB_feas : IsSchrijverFeasible graphC5 B := by
      refine ⟨⟨posSemidef_add (posSemidef_smul (by linarith) posSemidef_allOnesMat)
          (posSemidef_smul (by linarith) (SpectralGap.posSemidef_transpose_mul_self Q)), ?_, ?_⟩,
        fun i j => ?_⟩
      · rw [hB_closed]
        simp only [Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, J5, A5, SpectralGap.allOnesMat,
          simpleAdjMat, Matrix.of_apply, graphC5.loopless.irrefl, ↓reduceIte, sub_zero, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · intro i j hadj
        rw [hB_closed]
        have hne : i ≠ j := graphC5.ne_of_adj hadj
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_ne hne, J5, A5, SpectralGap.allOnesMat, simpleAdjMat, Matrix.of_apply,
          hadj, ↓reduceIte]
        ring
      · rw [hB_closed]
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply, J5, A5, SpectralGap.allOnesMat, simpleAdjMat, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, graphC5.loopless.irrefl]
          linarith
        · by_cases hadj : graphC5.Adj i j
          · simp only [hij, hadj, ↓reduceIte]
            linarith
          · simp only [hij, hadj, ↓reduceIte]
            linarith
    have hB_sum : ∑ i : Fin 5, ∑ j : Fin 5, B i j = s5 := by
      rw [hB_closed]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, J5, A5, SpectralGap.allOnesMat, simpleAdjMat, Matrix.of_apply,
        Fin.sum_univ_five, graphC5_adj_iff]
      norm_num
      ring
    exact le_csSup (schrijverTheta_bddAbove graphC5) ⟨B, hB_feas, hB_sum.symm⟩

end SpectralAndSchrijver

end DATG.Core.LovaszTheta
