import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# DATG.Core.DPCG — Directed Packing–Covering Games, Operads, and Weighted-Lorentzian Duality

Foundational minimax, packing–covering duality, operadic bypass-substitution, minimal-failure
primality, and weighted-Lorentzian = `ℓ_∞`–Burg minimax engine for Directed Arithmetic Tensor
Geometry (DATG).

## Contents
1. **Finite Probability Simplices (`Simplex`)**: compact convex probability simplices on finite
   types (`uniform`, `dirac`, `convexComb`, `isCompact_simplexSet`).
2. **Finite Directed Packing–Covering Games (`DPCG`) & Minimax**:
   - Weak minimax duality (`vPrimal_le_vDual`) and uniform-primal bound (`kappa_le_vPrimal`).
   - Self-contained Finite von Neumann Minimax Theorem (`vonNeumann_minimax`) via squared
     hinge-projection minimization over the compact simplex.
   - Complementary slackness and positive-equality rigidity (`positive_equality_rigidity`).
   - Exact reciprocal packing–covering duality (`tauStar_eq_inv_vPrimal`, `nuStar_eq_inv_vDual`,
     `tauStar_eq_nuStar`) and dominated-row invariance.
3. **Digraph Primitives & Canonical DPCG Instantiations**:
   `SimpleDigraph`, lexicographic substitution `lexSubst`, and canonical DPCG matrices for
   out-load games (`I + q A_D`), `t`-step quasi-kernels (membership, coverage, half-coverage),
   fractional dichromatic covers (`vecChiF`), dicut–dijoin packing, and directed triangles.
4. **Universal Support-Dependent Bypass Substitution (`HasBypassLifting`)**:
   Exact minimum-cardinality and coupled-polytope minimax composition laws, zero-bypass
   specialization, proof that all-`t` quasi-kernels satisfy Axiom `(OB)` with exact external
   bypass set `qkBypass`, and exact quasi-kernel coverage coupled-polytope composition.
5. **Minimal-Failure Strong-Connectivity & Primality Metatheorem**:
   Quotient-by-module isomorphism and reduction of minimal counterexamples to strongly connected
   module-prime digraphs under `(A1)+(A2)+(A3)`.
6. **Universal Weighted-Lorentzian = `ℓ_∞`–Burg Minimax & Burg–Thompson Projective Packing Iteration**:
   Gibbs inequality, weak and exact fixed-`w` strong weighted-Lorentzian = `ℓ_∞`–Burg duality,
   zero-gap global infimum, exact attainment at positive optimal duals, and soundness/monotone
   ascent of the Burg–Thompson projective packing operator.
7. **Finite-Group Equivariant Minimax Averaging & Transitive-Action Collapse**:
   Orbit-averaged simplex distributions, monotonicity of primal/dual objectives, existence of
   group-invariant minimax saddle points, and exact transitive-action reduction to uniform dual
   and maximum column mean.
8. **Projective-Incidence / `(v, k, λ)`-Design Independent-Set Bounds**:
   Pure double-counting and Cauchy–Schwarz upper bounds on independent sets in `(v, k, λ)`-regular
   incidence systems, yielding the sharp `(q² + q + 1, q + 1, 1)` projective-plane / Singer-type
   polynomial and square-root bounds `(|S| + q)² ≤ (q + 1)² q` and `|S| ≤ (q + 1) √q - q`.
-/

namespace DATG.Core.DPCG

open scoped BigOperators

/-! ### Section 1: Finite Probability Simplices & Compactness -/

/-- A probability distribution on a finite type `α`. -/
structure Simplex (α : Type*) [Fintype α] where
  /-- Coordinate weights. -/
  toFun : α → ℝ
  /-- Every weight is nonnegative. -/
  nonneg : ∀ a, 0 ≤ toFun a
  /-- Weights sum to `1`. -/
  sum_eq_one : ∑ a, toFun a = 1

namespace Simplex

variable {α : Type*} [Fintype α]

instance : CoeFun (Simplex α) (fun _ => α → ℝ) :=
  ⟨Simplex.toFun⟩

@[ext]
theorem ext {x y : Simplex α} (h : ∀ a, x a = y a) : x = y := by
  cases x
  cases y
  congr
  funext a
  exact h a

/-- Every coordinate of a simplex vector is at most `1`. -/
theorem le_one (x : Simplex α) (a : α) : x a ≤ 1 := by
  have hle : x a ≤ ∑ b : α, x b :=
    Finset.single_le_sum (fun b _ => x.nonneg b) (Finset.mem_univ a)
  linarith [x.sum_eq_one]

/-- Strictly positive simplex point (`x ∈ Δ°`). -/
def IsPos (x : Simplex α) : Prop :=
  ∀ a, 0 < x a

/-- Uniform probability distribution on a nonempty finite type. -/
noncomputable def uniform [Nonempty α] : Simplex α where
  toFun _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

@[simp]
theorem uniform_apply [Nonempty α] (a : α) : uniform a = (Fintype.card α : ℝ)⁻¹ :=
  rfl

theorem uniform_isPos [Nonempty α] : (uniform (α := α)).IsPos := by
  intro a
  simp only [uniform_apply, inv_pos, Nat.cast_pos]
  exact Fintype.card_pos

/-- Point-mass (Dirac) simplex vector at `a`. -/
def dirac [DecidableEq α] (a : α) : Simplex α where
  toFun b := if b = a then 1 else 0
  nonneg b := by split_ifs <;> norm_num
  sum_eq_one := by simp

@[simp]
theorem dirac_apply [DecidableEq α] (a b : α) :
    dirac a b = if b = a then 1 else 0 :=
  rfl

/-- Convex combination `(1 - t) • x + t • y` for `t ∈ [0, 1]`. -/
def convexComb (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : Simplex α) : Simplex α where
  toFun a := (1 - t) * x a + t * y a
  nonneg a := by
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith [x.nonneg a, y.nonneg a]
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      x.sum_eq_one, y.sum_eq_one]
    ring

@[simp]
theorem convexComb_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : Simplex α) (a : α) :
    convexComb t ht0 ht1 x y a = (1 - t) * x a + t * y a :=
  rfl

theorem convexComb_isPos_of_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (x : Simplex α) {y : Simplex α} (hy : y.IsPos) :
    (convexComb t (le_of_lt ht0) ht1 x y).IsPos := by
  intro a
  simp only [convexComb_apply]
  have h1 : 0 ≤ (1 - t) * x a := mul_nonneg (sub_nonneg.mpr ht1) (x.nonneg a)
  have h2 : 0 < t * y a := mul_pos ht0 (hy a)
  linarith

end Simplex

/-- The probability simplex viewed as a subset of `α → ℝ`. -/
def simplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

theorem Simplex.mem_simplexSet {α : Type*} [Fintype α] (x : Simplex α) :
    (x : α → ℝ) ∈ simplexSet α :=
  ⟨x.nonneg, x.sum_eq_one⟩

/-- Construct a `Simplex α` from membership in `simplexSet α`. -/
def Simplex.ofMemSimplexSet {α : Type*} [Fintype α] {x : α → ℝ} (hx : x ∈ simplexSet α) :
    Simplex α :=
  ⟨x, hx.1, hx.2⟩

theorem simplexSet_nonempty (α : Type*) [Fintype α] [Nonempty α] :
    (simplexSet α).Nonempty :=
  ⟨Simplex.uniform, Simplex.uniform.mem_simplexSet⟩

theorem isClosed_simplexSet (α : Type*) [Fintype α] :
    IsClosed (simplexSet α) := by
  have h1 : IsClosed {x : α → ℝ | ∀ a, 0 ≤ x a} := by
    have : {x : α → ℝ | ∀ a, 0 ≤ x a} = ⋂ a : α, {x : α → ℝ | 0 ≤ x a} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have h2 : IsClosed {x : α → ℝ | ∑ a : α, x a = 1} :=
    isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
  exact h1.inter h2

theorem simplexSet_subset_unitCube (α : Type*) [Fintype α] :
    simplexSet α ⊆ Set.univ.pi (fun _ : α => Set.Icc (0 : ℝ) 1) := by
  intro x hx a _
  refine ⟨hx.1 a, ?_⟩
  have hle : x a ≤ ∑ b : α, x b :=
    Finset.single_le_sum (fun b _ => hx.1 b) (Finset.mem_univ a)
  linarith [hx.2]

theorem isCompact_simplexSet (α : Type*) [Fintype α] :
    IsCompact (simplexSet α) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_simplexSet α) (simplexSet_subset_unitCube α)

/-! ### Section 2: Finite Directed Packing–Covering Games, Minimax & Duality -/

section MatrixOps

/-- Matrix–vector product `(M x)_r = ∑ a, M r a * x a`. -/
def matVec {R A : Type*} [Fintype A] (M : R → A → ℝ) (x : A → ℝ) (r : R) : ℝ :=
  ∑ a : A, M r a * x a

/-- Transpose matrix–vector product `(Mᵀ y)_a = ∑ r, M r a * y r`. -/
def matTVec {R A : Type*} [Fintype R] (M : R → A → ℝ) (y : R → ℝ) (a : A) : ℝ :=
  ∑ r : R, M r a * y r

/-- Fundamental bilinear pairing identity `⟨y, Mx⟩ = ⟨Mᵀ y, x⟩`. -/
theorem bilinear_swap {R A : Type*} [Fintype R] [Fintype A]
    (M : R → A → ℝ) (x : A → ℝ) (y : R → ℝ) :
    ∑ r : R, y r * matVec M x r = ∑ a : A, matTVec M y a * x a := by
  simp only [matVec, matTVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
  ring

theorem matVec_nonneg {R A : Type*} [Fintype A] {M : R → A → ℝ} {x : A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hx : ∀ a, 0 ≤ x a) (r : R) :
    0 ≤ matVec M x r :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hM r a) (hx a)

theorem matTVec_nonneg {R A : Type*} [Fintype R] {M : R → A → ℝ} {y : R → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hy : ∀ r, 0 ≤ y r) (a : A) :
    0 ≤ matTVec M y a :=
  Finset.sum_nonneg fun r _ => mul_nonneg (hM r a) (hy r)

theorem matVec_smul {R A : Type*} [Fintype A] (M : R → A → ℝ) (c : ℝ) (x : A → ℝ) (r : R) :
    matVec M (fun a => c * x a) r = c * matVec M x r := by
  simp only [matVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem matTVec_smul {R A : Type*} [Fintype R] (M : R → A → ℝ) (c : ℝ) (y : R → ℝ) (a : A) :
    matTVec M (fun r => c * y r) a = c * matTVec M y a := by
  simp only [matTVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

theorem matVec_dirac {R A : Type*} [Fintype A] [DecidableEq A]
    (M : R → A → ℝ) (a : A) (r : R) :
    matVec M (Simplex.dirac a) r = M r a := by
  simp [matVec, Simplex.dirac_apply]

theorem matVec_convexComb {R A : Type*} [Fintype A]
    (M : R → A → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x y : Simplex A) (r : R) :
    matVec M (Simplex.convexComb t ht0 ht1 x y) r =
      (1 - t) * matVec M x r + t * matVec M y r := by
  simp only [matVec, Simplex.convexComb_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring

theorem matTVec_convexComb {R A : Type*} [Fintype R]
    (M : R → A → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x y : Simplex R) (a : A) :
    matTVec M (Simplex.convexComb t ht0 ht1 x y) a =
      (1 - t) * matTVec M x a + t * matTVec M y a := by
  simp only [matTVec, Simplex.convexComb_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ => by ring

theorem continuous_matVec {R A : Type*} [Fintype A] (M : R → A → ℝ) (r : R) :
    Continuous (fun x : A → ℝ => matVec M x r) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a)

theorem continuous_matTVec {R A : Type*} [Fintype R] (M : R → A → ℝ) (a : A) :
    Continuous (fun y : R → ℝ => matTVec M y a) :=
  continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)

/-- Row-minimum functional `min_{r ∈ R} (Mx)_r`. -/
def rowMin {R A : Type*} [Fintype R] [Fintype A] [Nonempty R]
    (M : R → A → ℝ) (x : A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (matVec M x)

/-- Column-maximum functional `max_{a ∈ A} (Mᵀ y)_a`. -/
def colMax {R A : Type*} [Fintype R] [Fintype A] [Nonempty A]
    (M : R → A → ℝ) (y : R → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (matTVec M y)

theorem rowMin_le {R A : Type*} [Fintype R] [Fintype A] [Nonempty R]
    (M : R → A → ℝ) (x : A → ℝ) (r : R) :
    rowMin M x ≤ matVec M x r :=
  Finset.inf'_le (matVec M x) (Finset.mem_univ r)

theorem le_rowMin_iff {R A : Type*} [Fintype R] [Fintype A] [Nonempty R]
    (M : R → A → ℝ) (x : A → ℝ) (t : ℝ) :
    t ≤ rowMin M x ↔ ∀ r : R, t ≤ matVec M x r := by
  simp [rowMin, Finset.le_inf'_iff]

theorem le_colMax {R A : Type*} [Fintype R] [Fintype A] [Nonempty A]
    (M : R → A → ℝ) (y : R → ℝ) (a : A) :
    matTVec M y a ≤ colMax M y :=
  Finset.le_sup' (matTVec M y) (Finset.mem_univ a)

theorem colMax_le_iff {R A : Type*} [Fintype R] [Fintype A] [Nonempty A]
    (M : R → A → ℝ) (y : R → ℝ) (t : ℝ) :
    colMax M y ≤ t ↔ ∀ a : A, matTVec M y a ≤ t := by
  simp [colMax, Finset.sup'_le_iff]

theorem exists_rowMin_eq {R A : Type*} [Fintype R] [Fintype A] [Nonempty R]
    (M : R → A → ℝ) (x : A → ℝ) :
    ∃ r : R, matVec M x r = rowMin M x := by
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (matVec M x)
  exact ⟨r, hr.symm⟩

theorem exists_colMax_eq {R A : Type*} [Fintype R] [Fintype A] [Nonempty A]
    (M : R → A → ℝ) (y : R → ℝ) :
    ∃ a : A, matTVec M y a = colMax M y := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (matTVec M y)
  exact ⟨a, ha.symm⟩

theorem continuous_rowMin {R A : Type*} [Fintype R] [Fintype A] [Nonempty R]
    (M : R → A → ℝ) :
    Continuous (rowMin M) := by
  have h : rowMin M = Finset.univ.inf' Finset.univ_nonempty (fun r x => matVec M x r) := by
    ext x
    simp [rowMin]
  rw [h]
  exact Continuous.finset_inf' Finset.univ_nonempty fun r _ => continuous_matVec M r

theorem continuous_colMax {R A : Type*} [Fintype R] [Fintype A] [Nonempty A]
    (M : R → A → ℝ) :
    Continuous (colMax M) := by
  have h : colMax M = Finset.univ.sup' Finset.univ_nonempty (fun a y => matTVec M y a) := by
    ext y
    simp [colMax]
  rw [h]
  exact Continuous.finset_sup' Finset.univ_nonempty fun a _ => continuous_matTVec M a

end MatrixOps

section MinimaxEngine

variable {R A : Type*} [Fintype R] [Fintype A] [Nonempty R] [Nonempty A]

/-- Primal game value `max_{x ∈ Δ(A)} min_{r ∈ R} (Mx)_r`. -/
noncomputable def vPrimal (M : R → A → ℝ) : ℝ :=
  sSup (Set.range fun x : Simplex A => rowMin M x)

/-- Dual game value `min_{y ∈ Δ(R)} max_{a ∈ A} (Mᵀ y)_a`. -/
noncomputable def vDual (M : R → A → ℝ) : ℝ :=
  sInf (Set.range fun y : Simplex R => colMax M y)

/-- Uniform-primal extremal lower bound `κ(M) = rowMin M uniform`. -/
noncomputable def kappa (M : R → A → ℝ) : ℝ :=
  rowMin M Simplex.uniform

/-- Pointwise weak minimax inequality: for every `x ∈ Δ(A)` and `y ∈ Δ(R)`,
`rowMin M x ≤ colMax M y`. -/
theorem rowMin_le_colMax (M : R → A → ℝ) (x : Simplex A) (y : Simplex R) :
    rowMin M x ≤ colMax M y := by
  have h1 : rowMin M x = ∑ r : R, y r * rowMin M x := by
    rw [← Finset.sum_mul, y.sum_eq_one, one_mul]
  have h2 : ∑ r : R, y r * rowMin M x ≤ ∑ r : R, y r * matVec M x r :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (rowMin_le M x r) (y.nonneg r)
  have h3 : ∑ a : A, matTVec M y a * x a ≤ ∑ a : A, colMax M y * x a :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (le_colMax M y a) (x.nonneg a)
  have h4 : ∑ a : A, colMax M y * x a = colMax M y := by
    rw [← Finset.mul_sum, x.sum_eq_one, mul_one]
  linarith [bilinear_swap M x y]

/-- Primal optimal strategy exists by compactness of the finite simplex. -/
theorem exists_primal_optimal (M : R → A → ℝ) :
    ∃ x : Simplex A, ∀ x' : Simplex A, rowMin M x' ≤ rowMin M x := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_simplexSet A).exists_isMaxOn
    (simplexSet_nonempty A) (continuous_rowMin M).continuousOn
  exact ⟨Simplex.ofMemSimplexSet hx, fun x' => hmax x'.mem_simplexSet⟩

/-- Dual optimal strategy exists by compactness of the finite simplex. -/
theorem exists_dual_optimal (M : R → A → ℝ) :
    ∃ y : Simplex R, ∀ y' : Simplex R, colMax M y ≤ colMax M y' := by
  obtain ⟨y, hy, hmin⟩ := (isCompact_simplexSet R).exists_isMinOn
    (simplexSet_nonempty R) (continuous_colMax M).continuousOn
  exact ⟨Simplex.ofMemSimplexSet hy, fun y' => hmin y'.mem_simplexSet⟩

theorem bddAbove_rowMin_range (M : R → A → ℝ) :
    BddAbove (Set.range fun x : Simplex A => rowMin M x) := by
  refine ⟨colMax M Simplex.uniform, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact rowMin_le_colMax M x Simplex.uniform

theorem bddBelow_colMax_range (M : R → A → ℝ) :
    BddBelow (Set.range fun y : Simplex R => colMax M y) := by
  refine ⟨rowMin M Simplex.uniform, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact rowMin_le_colMax M Simplex.uniform y

theorem rowMin_le_vPrimal (M : R → A → ℝ) (x : Simplex A) :
    rowMin M x ≤ vPrimal M :=
  le_csSup (bddAbove_rowMin_range M) ⟨x, rfl⟩

theorem vDual_le_colMax (M : R → A → ℝ) (y : Simplex R) :
    vDual M ≤ colMax M y :=
  csInf_le (bddBelow_colMax_range M) ⟨y, rfl⟩

theorem exists_rowMin_eq_vPrimal (M : R → A → ℝ) :
    ∃ x : Simplex A, rowMin M x = vPrimal M := by
  obtain ⟨x, hx⟩ := exists_primal_optimal M
  refine ⟨x, le_antisymm (rowMin_le_vPrimal M x) ?_⟩
  refine csSup_le ⟨rowMin M x, ⟨x, rfl⟩⟩ ?_
  rintro _ ⟨x', rfl⟩
  exact hx x'

theorem exists_colMax_eq_vDual (M : R → A → ℝ) :
    ∃ y : Simplex R, colMax M y = vDual M := by
  obtain ⟨y, hy⟩ := exists_dual_optimal M
  refine ⟨y, le_antisymm ?_ (vDual_le_colMax M y)⟩
  refine le_csInf ⟨colMax M y, ⟨y, rfl⟩⟩ ?_
  rintro _ ⟨y', rfl⟩
  exact hy y'

/-- **Weak Minimax Duality:** `vPrimal M ≤ vDual M`. -/
theorem vPrimal_le_vDual (M : R → A → ℝ) : vPrimal M ≤ vDual M := by
  obtain ⟨x, hx⟩ := exists_rowMin_eq_vPrimal M
  obtain ⟨y, hy⟩ := exists_colMax_eq_vDual M
  rw [← hx, ← hy]
  exact rowMin_le_colMax M x y

/-- **Uniform-Primal Lower Bound:** `kappa M ≤ vPrimal M`. -/
theorem kappa_le_vPrimal (M : R → A → ℝ) : kappa M ≤ vPrimal M :=
  rowMin_le_vPrimal M Simplex.uniform

/-- Closed form for `kappa M` as `(1 / |A|) * min_r ∑_a M r a`. -/
theorem kappa_eq (M : R → A → ℝ) :
    kappa M = (Fintype.card A : ℝ)⁻¹ *
      Finset.univ.inf' Finset.univ_nonempty (fun r : R => ∑ a : A, M r a) := by
  have hinv : (0 : ℝ) ≤ (Fintype.card A : ℝ)⁻¹ := by positivity
  apply le_antisymm
  · rw [kappa]
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun r : R => ∑ a : A, M r a)
    rw [hr]
    have hle := rowMin_le M Simplex.uniform r
    have hmat : matVec M Simplex.uniform r = (Fintype.card A : ℝ)⁻¹ * ∑ a : A, M r a := by
      simp only [matVec, Simplex.uniform_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  · rw [kappa, le_rowMin_iff]
    intro r
    have hmat : matVec M Simplex.uniform r = (Fintype.card A : ℝ)⁻¹ * ∑ a : A, M r a := by
      simp only [matVec, Simplex.uniform_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hmat]
    exact mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun r' : R => ∑ a : A, M r' a) (Finset.mem_univ r)) hinv

theorem kappa_pos_of_row_pos {M : R → A → ℝ} (hrow : ∀ r, 0 < ∑ a : A, M r a) :
    0 < kappa M := by
  rw [kappa_eq]
  have hinv : (0 : ℝ) < (Fintype.card A : ℝ)⁻¹ := by
    rw [inv_pos, Nat.cast_pos]
    exact Fintype.card_pos
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun r : R => ∑ a : A, M r a)
  rw [hr]
  exact mul_pos hinv (hrow r)

theorem vPrimal_pos_of_row_pos {M : R → A → ℝ} (hrow : ∀ r, 0 < ∑ a : A, M r a) :
    0 < vPrimal M :=
  lt_of_lt_of_le (kappa_pos_of_row_pos hrow) (kappa_le_vPrimal M)

theorem vDual_pos_of_row_pos {M : R → A → ℝ} (hrow : ∀ r, 0 < ∑ a : A, M r a) :
    0 < vDual M :=
  lt_of_lt_of_le (vPrimal_pos_of_row_pos hrow) (vPrimal_le_vDual M)

/-- Elementary squared-hinge upper quadratic bound used in the self-contained
Euclidean-projection proof of von Neumann's Minimax Theorem. -/
private theorem sq_max_zero_add_le (w d t : ℝ) :
    (max 0 (w + t * d)) ^ 2 ≤ (max 0 w) ^ 2 + 2 * t * max 0 w * d + t ^ 2 * d ^ 2 := by
  by_cases hw : w ≤ 0
  · rw [max_eq_left hw]
    by_cases hwd : w + t * d ≤ 0
    · rw [max_eq_left hwd]; nlinarith
    · rw [max_eq_right (le_of_not_ge hwd)]
      have h1 : 0 ≤ w + t * d := le_of_not_ge hwd
      have h2 : w + t * d ≤ t * d := by linarith
      nlinarith
  · have hw' : 0 ≤ w := le_of_not_ge hw
    rw [max_eq_right hw']
    by_cases hwd : w + t * d ≤ 0
    · rw [max_eq_left hwd]; nlinarith
    · rw [max_eq_right (le_of_not_ge hwd)]; nlinarith

/-- Separating dual strategy strictly below any threshold `t > vPrimal M`
via minimizing the squared hinge loss `∑ r, (max 0 (t - (Mx)_r))^2` on `Δ(A)`. -/
theorem exists_colMax_lt_of_vPrimal_lt (M : R → A → ℝ) {t : ℝ} (ht : vPrimal M < t) :
    ∃ y : Simplex R, colMax M y < t := by
  classical
  let F : (A → ℝ) → ℝ := fun x => ∑ r : R, (max 0 (t - matVec M x r)) ^ 2
  have hFcont : Continuous F :=
    continuous_finsetSum _ fun r _ =>
      (continuous_const.max (continuous_const.sub (continuous_matVec M r))).pow 2
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_simplexSet A).exists_isMinOn
    (simplexSet_nonempty A) hFcont.continuousOn
  let x : Simplex A := Simplex.ofMemSimplexSet hx₀
  let u : R → ℝ := fun r => max 0 (t - matVec M x r)
  have hu_nonneg : ∀ r, 0 ≤ u r := fun r => le_max_left 0 _
  have hrow_lt : rowMin M x < t := lt_of_le_of_lt (rowMin_le_vPrimal M x) ht
  obtain ⟨r₀, hr₀⟩ := exists_rowMin_eq M x
  have hu_r0_pos : 0 < u r₀ := by
    have hlt : 0 < t - matVec M x r₀ := by linarith
    exact lt_of_lt_of_le hlt (le_max_right 0 _)
  have hS_pos : 0 < ∑ r : R, u r :=
    Finset.sum_pos' (fun r _ => hu_nonneg r) ⟨r₀, Finset.mem_univ r₀, hu_r0_pos⟩
  have hsq_pos : 0 < ∑ r : R, (u r) ^ 2 :=
    Finset.sum_pos' (fun r _ => sq_nonneg (u r)) ⟨r₀, Finset.mem_univ r₀, by positivity⟩
  have hgrad : ∀ a : A, ∑ r : R, u r * M r a ≤ ∑ r : R, u r * matVec M x r := by
    intro a
    let d : R → ℝ := fun r => matVec M x r - M r a
    have hlin : 0 ≤ ∑ r : R, u r * d r := by
      by_contra hneg
      have hneg' : ∑ r : R, u r * d r < 0 := lt_of_not_ge hneg
      set A_sum : ℝ := ∑ r : R, u r * d r
      set B_sum : ℝ := ∑ r : R, (d r) ^ 2
      have hB_nonneg : 0 ≤ B_sum := Finset.sum_nonneg fun r _ => sq_nonneg (d r)
      let lam : ℝ := min 1 ((-A_sum) / (1 + B_sum))
      have hlam_pos : 0 < lam := by
        apply lt_min zero_lt_one
        exact div_pos (neg_pos.mpr hneg') (by linarith)
      have hlam_le1 : lam ≤ 1 := min_le_left _ _
      have hlam_le2 : lam ≤ (-A_sum) / (1 + B_sum) := min_le_right _ _
      let xlam : Simplex A :=
        Simplex.convexComb lam (le_of_lt hlam_pos) hlam_le1 x (Simplex.dirac a)
      have hF_le : F x ≤ F xlam := hmin xlam.mem_simplexSet
      have hstep : F xlam ≤ F x + 2 * lam * A_sum + lam ^ 2 * B_sum := by
        have hsum_le : ∑ r : R, (max 0 (t - matVec M xlam r)) ^ 2 ≤
            ∑ r : R, ((u r) ^ 2 + 2 * lam * u r * d r + lam ^ 2 * (d r) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hval : t - matVec M xlam r = (t - matVec M x r) + lam * d r := by
            rw [matVec_convexComb, matVec_dirac]
            simp only [d]
            ring
          rw [hval]
          exact sq_max_zero_add_le (t - matVec M x r) (d r) lam
        calc F xlam
            ≤ ∑ r : R, ((u r) ^ 2 + 2 * lam * u r * d r + lam ^ 2 * (d r) ^ 2) := hsum_le
          _ = (∑ r : R, (u r) ^ 2) + (∑ r : R, 2 * lam * (u r * d r)) +
              (∑ r : R, lam ^ 2 * (d r) ^ 2) := by
                simp only [Finset.sum_add_distrib, mul_assoc]
          _ = F x + 2 * lam * A_sum + lam ^ 2 * B_sum := by
                simp only [← Finset.mul_sum, F, u, A_sum, B_sum]
      have hquad_neg : 2 * lam * A_sum + lam ^ 2 * B_sum < 0 := by
        have h1 : lam * (1 + B_sum) ≤ -A_sum := (le_div_iff₀ (by linarith)).mp hlam_le2
        have h2 : lam * B_sum < -A_sum := by nlinarith
        nlinarith
      linarith
    have hsplit : ∑ r : R, u r * d r =
        (∑ r : R, u r * matVec M x r) - ∑ r : R, u r * M r a := by
      simp only [d, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hrhs_lt : ∑ r : R, u r * matVec M x r < t * ∑ r : R, u r := by
    have hident : ∀ r : R, u r * matVec M x r = t * u r - (u r) ^ 2 := by
      intro r
      by_cases h : t - matVec M x r ≤ 0
      · simp [u, max_eq_left h]
      · have h' : 0 ≤ t - matVec M x r := le_of_not_ge h
        simp only [u, max_eq_right h']
        ring
    have hsum : ∑ r : R, u r * matVec M x r = t * (∑ r : R, u r) - ∑ r : R, (u r) ^ 2 := by
      simp only [hident, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  set S : ℝ := ∑ r : R, u r
  let y : Simplex R :=
    { toFun := fun r => u r / S
      nonneg := fun r => div_nonneg (hu_nonneg r) (le_of_lt hS_pos)
      sum_eq_one := by
        rw [← Finset.sum_div]
        exact div_self (ne_of_gt hS_pos) }
  refine ⟨y, ?_⟩
  obtain ⟨a, ha⟩ := exists_colMax_eq M y
  rw [← ha]
  have hcol : matTVec M y a = (∑ r : R, u r * M r a) / S := by
    simp only [matTVec, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by
      change M r a * (u r / S) = u r * M r a / S
      ring
  rw [hcol, div_lt_iff₀ hS_pos]
  calc ∑ r : R, u r * M r a
      ≤ ∑ r : R, u r * matVec M x r := hgrad a
    _ < t * S := hrhs_lt

/-- **Finite von Neumann Minimax Theorem:** for every finite real payoff matrix `M`,
`vPrimal M = vDual M`. -/
theorem vonNeumann_minimax (M : R → A → ℝ) : vPrimal M = vDual M := by
  apply le_antisymm (vPrimal_le_vDual M)
  by_contra hlt
  have hlt' : vPrimal M < vDual M := lt_of_not_ge hlt
  have ht1 : vPrimal M < (vPrimal M + vDual M) / 2 := by linarith
  have ht2 : (vPrimal M + vDual M) / 2 < vDual M := by linarith
  obtain ⟨y, hy⟩ := exists_colMax_lt_of_vPrimal_lt M ht1
  have hle : vDual M ≤ colMax M y := vDual_le_colMax M y
  linarith

/-- Existence of a minimax saddle-point pair `(x, y)` with `rowMin M x = colMax M y`. -/
theorem exists_saddle_point (M : R → A → ℝ) :
    ∃ (x : Simplex A) (y : Simplex R), rowMin M x = colMax M y := by
  obtain ⟨x, hx⟩ := exists_rowMin_eq_vPrimal M
  obtain ⟨y, hy⟩ := exists_colMax_eq_vDual M
  exact ⟨x, y, by rw [hx, hy, vonNeumann_minimax M]⟩

/-! #### Complementary Slackness & Positive-Equality Rigidity -/

/-- Row complementary slackness at a minimax saddle point `(x, y)`. -/
theorem complementary_slackness_row {M : R → A → ℝ} {x : Simplex A} {y : Simplex R}
    (heq : rowMin M x = colMax M y) (r : R) :
    y r * (matVec M x r - rowMin M x) = 0 := by
  have hnonneg : ∀ r' : R, 0 ≤ y r' * (matVec M x r' - rowMin M x) := fun r' =>
    mul_nonneg (y.nonneg r') (sub_nonneg.mpr (rowMin_le M x r'))
  have hsum_le : ∑ r' : R, y r' * (matVec M x r' - rowMin M x) ≤ 0 := by
    have h1 : ∑ r' : R, y r' * (matVec M x r' - rowMin M x) =
        (∑ r' : R, y r' * matVec M x r') - rowMin M x := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, y.sum_eq_one, one_mul]
    have h2 : ∑ a : A, matTVec M y a * x a ≤ colMax M y := by
      calc ∑ a : A, matTVec M y a * x a
          ≤ ∑ a : A, colMax M y * x a :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (le_colMax M y a) (x.nonneg a)
        _ = colMax M y := by rw [← Finset.mul_sum, x.sum_eq_one, mul_one]
    linarith [bilinear_swap M x y]
  have hsum_eq : ∑ r' : R, y r' * (matVec M x r' - rowMin M x) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun r' _ => hnonneg r')
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => hnonneg r')).mp hsum_eq r (Finset.mem_univ r)

/-- Column complementary slackness at a minimax saddle point `(x, y)`. -/
theorem complementary_slackness_col {M : R → A → ℝ} {x : Simplex A} {y : Simplex R}
    (heq : rowMin M x = colMax M y) (a : A) :
    (colMax M y - matTVec M y a) * x a = 0 := by
  have hnonneg : ∀ a' : A, 0 ≤ (colMax M y - matTVec M y a') * x a' := fun a' =>
    mul_nonneg (sub_nonneg.mpr (le_colMax M y a')) (x.nonneg a')
  have hsum_le : ∑ a' : A, (colMax M y - matTVec M y a') * x a' ≤ 0 := by
    have h1 : ∑ a' : A, (colMax M y - matTVec M y a') * x a' =
        colMax M y - ∑ a' : A, matTVec M y a' * x a' := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, x.sum_eq_one, mul_one]
    have h2 : rowMin M x ≤ ∑ r : R, y r * matVec M x r := by
      calc rowMin M x
          = ∑ r : R, y r * rowMin M x := by rw [← Finset.sum_mul, y.sum_eq_one, one_mul]
        _ ≤ ∑ r : R, y r * matVec M x r :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (rowMin_le M x r) (y.nonneg r)
    linarith [bilinear_swap M x y]
  have hsum_eq : ∑ a' : A, (colMax M y - matTVec M y a') * x a' = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun a' _ => hnonneg a')
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => hnonneg a')).mp hsum_eq a (Finset.mem_univ a)

theorem matVec_eq_rowMin_of_pos {M : R → A → ℝ} {x : Simplex A} {y : Simplex R}
    (heq : rowMin M x = colMax M y) {r : R} (hr : 0 < y r) :
    matVec M x r = rowMin M x := by
  have h := complementary_slackness_row heq r
  rcases mul_eq_zero.mp h with hy | hdiff
  · linarith
  · linarith

theorem matTVec_eq_colMax_of_pos {M : R → A → ℝ} {x : Simplex A} {y : Simplex R}
    (heq : rowMin M x = colMax M y) {a : A} (ha : 0 < x a) :
    matTVec M y a = colMax M y := by
  have h := complementary_slackness_col heq a
  rcases mul_eq_zero.mp h with hdiff | hx
  · linarith
  · linarith

/-- **Positive-Equality Rigidity:** if strictly positive strategies `x > 0` and `y > 0`
achieve minimax equality `rowMin M x = colMax M y`, then every row and column binds tightly. -/
theorem positive_equality_rigidity {M : R → A → ℝ} {x : Simplex A} {y : Simplex R}
    (hx : x.IsPos) (hy : y.IsPos) (heq : rowMin M x = colMax M y) :
    (∀ r : R, matVec M x r = rowMin M x) ∧ (∀ a : A, matTVec M y a = colMax M y) :=
  ⟨fun r => matVec_eq_rowMin_of_pos heq (hy r), fun a => matTVec_eq_colMax_of_pos heq (hx a)⟩

end MinimaxEngine

/-! #### Exact Reciprocal Packing–Covering Duality (`τ* = ν* = 1 / v`) -/

section PackingCovering

/-- Fractional covering feasibility: `x ≥ 0` and `Mx ≥ 1`. -/
def IsCover {R A : Type*} [Fintype A] (M : R → A → ℝ) (x : A → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧ (∀ r, 1 ≤ matVec M x r)

/-- Fractional packing feasibility: `y ≥ 0` and `Mᵀ y ≤ 1`. -/
def IsPack {R A : Type*} [Fintype R] (M : R → A → ℝ) (y : R → ℝ) : Prop :=
  (∀ r, 0 ≤ y r) ∧ (∀ a, matTVec M y a ≤ 1)

/-- Fractional covering value `τ*(M) = inf {∑ x : x ≥ 0, Mx ≥ 1}`. -/
noncomputable def tauStar {R A : Type*} [Fintype A] (M : R → A → ℝ) : ℝ :=
  sInf {s : ℝ | ∃ x : A → ℝ, IsCover M x ∧ s = ∑ a : A, x a}

/-- Fractional packing value `ν*(M) = sup {∑ y : y ≥ 0, Mᵀ y ≤ 1}`. -/
noncomputable def nuStar {R A : Type*} [Fintype R] (M : R → A → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ y : R → ℝ, IsPack M y ∧ s = ∑ r : R, y r}

/-- Weak packing–covering duality: every packing has mass at most every cover. -/
theorem weak_packing_covering_duality {R A : Type*} [Fintype R] [Fintype A]
    {M : R → A → ℝ} {x : A → ℝ} {y : R → ℝ}
    (hx : IsCover M x) (hy : IsPack M y) :
    ∑ r : R, y r ≤ ∑ a : A, x a := by
  have h1 : ∑ r : R, y r ≤ ∑ r : R, y r * matVec M x r :=
    Finset.sum_le_sum fun r _ => by
      have := mul_le_mul_of_nonneg_left (hx.2 r) (hy.1 r)
      linarith
  have h2 : ∑ a : A, matTVec M y a * x a ≤ ∑ a : A, x a :=
    Finset.sum_le_sum fun a _ => by
      have := mul_le_mul_of_nonneg_right (hy.2 a) (hx.1 a)
      linarith
  linarith [bilinear_swap M x y]

/-- Complementary slackness for an optimal packing–covering pair `(x, y)` with `∑ y = ∑ x`. -/
theorem packing_covering_complementary_slackness {R A : Type*} [Fintype R] [Fintype A]
    {M : R → A → ℝ} {x : A → ℝ} {y : R → ℝ}
    (hx : IsCover M x) (hy : IsPack M y) (heq : ∑ r : R, y r = ∑ a : A, x a) :
    (∀ r : R, 0 < y r → matVec M x r = 1) ∧ (∀ a : A, 0 < x a → matTVec M y a = 1) := by
  have h1 : ∑ r : R, y r ≤ ∑ r : R, y r * matVec M x r :=
    Finset.sum_le_sum fun r _ => by nlinarith [hy.1 r, hx.2 r]
  have h2 : ∑ a : A, matTVec M y a * x a ≤ ∑ a : A, x a :=
    Finset.sum_le_sum fun a _ => by nlinarith [hx.1 a, hy.2 a]
  have hswap := bilinear_swap M x y
  constructor
  · intro r hr
    have hsum0 : ∑ r' : R, y r' * (matVec M x r' - 1) = 0 := by
      have : ∑ r' : R, y r' * (matVec M x r' - 1) =
          (∑ r' : R, y r' * matVec M x r') - ∑ r' : R, y r' := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ r' ∈ (Finset.univ : Finset R), 0 ≤ y r' * (matVec M x r' - 1) :=
      fun r' _ => mul_nonneg (hy.1 r') (sub_nonneg.mpr (hx.2 r'))
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 r (Finset.mem_univ r)
    rcases mul_eq_zero.mp hterm with h0 | hdiff <;> linarith
  · intro a ha
    have hsum0 : ∑ a' : A, (1 - matTVec M y a') * x a' = 0 := by
      have : ∑ a' : A, (1 - matTVec M y a') * x a' =
          (∑ a' : A, x a') - ∑ a' : A, matTVec M y a' * x a' := by
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ a' ∈ (Finset.univ : Finset A), 0 ≤ (1 - matTVec M y a') * x a' :=
      fun a' _ => mul_nonneg (sub_nonneg.mpr (hy.2 a')) (hx.1 a')
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 a (Finset.mem_univ a)
    rcases mul_eq_zero.mp hterm with hdiff | h0 <;> linarith

variable {R A : Type*} [Fintype R] [Fintype A] [Nonempty R] [Nonempty A]

/-- **Exact Reciprocal Covering Duality:** `τ*(M) = (vPrimal M)⁻¹`. -/
theorem tauStar_eq_inv_vPrimal {M : R → A → ℝ}
    (hrow : ∀ r, 0 < ∑ a : A, M r a) :
    tauStar M = (vPrimal M)⁻¹ := by
  have hv_pos : 0 < vPrimal M := vPrimal_pos_of_row_pos hrow
  obtain ⟨x₀, hx₀⟩ := exists_rowMin_eq_vPrimal M
  let xCov : A → ℝ := fun a => (vPrimal M)⁻¹ * x₀ a
  have hxCov : IsCover M xCov := by
    refine ⟨fun a => mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (x₀.nonneg a), fun r => ?_⟩
    rw [matVec_smul]
    have hle : vPrimal M ≤ matVec M x₀ r := by rw [← hx₀]; exact rowMin_le M x₀ r
    calc (1 : ℝ) = (vPrimal M)⁻¹ * vPrimal M := (inv_mul_cancel₀ (ne_of_gt hv_pos)).symm
      _ ≤ (vPrimal M)⁻¹ * matVec M x₀ r :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hv_pos))
  have hxCov_sum : ∑ a : A, xCov a = (vPrimal M)⁻¹ := by
    simp only [xCov, ← Finset.mul_sum, x₀.sum_eq_one, mul_one]
  have hlb : ∀ s ∈ {s : ℝ | ∃ x : A → ℝ, IsCover M x ∧ s = ∑ a : A, x a},
      (vPrimal M)⁻¹ ≤ s := by
    rintro s ⟨x, hx, rfl⟩
    have hS_pos : 0 < ∑ a : A, x a := by
      by_contra hle
      have hle' : ∑ a : A, x a ≤ 0 := le_of_not_gt hle
      have hsum0 : ∑ a : A, x a = 0 :=
        le_antisymm hle' (Finset.sum_nonneg fun a _ => hx.1 a)
      have hx0 : ∀ a : A, x a = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hx.1 a').mp hsum0 a (Finset.mem_univ a)
      have hr0 := hx.2 (Classical.arbitrary R)
      simp [matVec, hx0] at hr0
      linarith
    set S : ℝ := ∑ a : A, x a
    let p : Simplex A :=
      { toFun := fun a => S⁻¹ * x a
        nonneg := fun a => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (hx.1 a)
        sum_eq_one := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hS_pos) }
    have hrow_ge : S⁻¹ ≤ rowMin M p := by
      rw [le_rowMin_iff]
      intro r
      have hp : matVec M p r = S⁻¹ * matVec M x r := matVec_smul M S⁻¹ x r
      rw [hp]
      calc S⁻¹ = S⁻¹ * 1 := (mul_one _).symm
        _ ≤ S⁻¹ * matVec M x r :=
          mul_le_mul_of_nonneg_left (hx.2 r) (inv_nonneg.mpr (le_of_lt hS_pos))
    have hv_ge : S⁻¹ ≤ vPrimal M := le_trans hrow_ge (rowMin_le_vPrimal M p)
    have h1 : 1 ≤ S * vPrimal M := by
      have := mul_le_mul_of_nonneg_left hv_ge (le_of_lt hS_pos)
      rwa [mul_inv_cancel₀ (ne_of_gt hS_pos)] at this
    exact (inv_le_iff_one_le_mul₀ hv_pos).mpr (by linarith)
  apply le_antisymm
  · exact csInf_le ⟨(vPrimal M)⁻¹, hlb⟩ ⟨xCov, hxCov, hxCov_sum.symm⟩
  · exact le_csInf ⟨(vPrimal M)⁻¹, ⟨xCov, hxCov, hxCov_sum.symm⟩⟩ hlb

/-- **Exact Reciprocal Packing Duality:** `ν*(M) = (vDual M)⁻¹`. -/
theorem nuStar_eq_inv_vDual {M : R → A → ℝ}
    (hrow : ∀ r, 0 < ∑ a : A, M r a) :
    nuStar M = (vDual M)⁻¹ := by
  have hv_pos : 0 < vDual M := vDual_pos_of_row_pos hrow
  obtain ⟨y₀, hy₀⟩ := exists_colMax_eq_vDual M
  let yPack : R → ℝ := fun r => (vDual M)⁻¹ * y₀ r
  have hyPack : IsPack M yPack := by
    refine ⟨fun r => mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (y₀.nonneg r), fun a => ?_⟩
    rw [matTVec_smul]
    have hle : matTVec M y₀ a ≤ vDual M := by rw [← hy₀]; exact le_colMax M y₀ a
    calc (vDual M)⁻¹ * matTVec M y₀ a
        ≤ (vDual M)⁻¹ * vDual M :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hv_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hv_pos)
  have hyPack_sum : ∑ r : R, yPack r = (vDual M)⁻¹ := by
    simp only [yPack, ← Finset.mul_sum, y₀.sum_eq_one, mul_one]
  have hub : ∀ s ∈ {s : ℝ | ∃ y : R → ℝ, IsPack M y ∧ s = ∑ r : R, y r},
      s ≤ (vDual M)⁻¹ := by
    rintro s ⟨y, hy, rfl⟩
    by_cases hS : ∑ r : R, y r ≤ 0
    · exact le_trans hS (inv_nonneg.mpr (le_of_lt hv_pos))
    · have hS_pos : 0 < ∑ r : R, y r := lt_of_not_ge hS
      set S : ℝ := ∑ r : R, y r
      let q : Simplex R :=
        { toFun := fun r => S⁻¹ * y r
          nonneg := fun r => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (hy.1 r)
          sum_eq_one := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt hS_pos) }
      have hcol_le : colMax M q ≤ S⁻¹ := by
        rw [colMax_le_iff]
        intro a
        have hq : matTVec M q a = S⁻¹ * matTVec M y a := matTVec_smul M S⁻¹ y a
        rw [hq]
        calc S⁻¹ * matTVec M y a ≤ S⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (hy.2 a) (inv_nonneg.mpr (le_of_lt hS_pos))
          _ = S⁻¹ := mul_one _
      have hv_le : vDual M ≤ S⁻¹ := le_trans (vDual_le_colMax M q) hcol_le
      have h1 : S * vDual M ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hv_le (le_of_lt hS_pos)
        rwa [mul_inv_cancel₀ (ne_of_gt hS_pos)] at this
      rw [← one_div, le_div_iff₀ hv_pos]
      exact h1
  apply le_antisymm
  · exact csSup_le ⟨(vDual M)⁻¹, ⟨yPack, hyPack, hyPack_sum.symm⟩⟩ hub
  · exact le_csSup ⟨(vDual M)⁻¹, hub⟩ ⟨yPack, hyPack, hyPack_sum.symm⟩

/-- **Exact Packing–Covering Minimax Duality:** `τ*(M) = ν*(M)`. -/
theorem tauStar_eq_nuStar {M : R → A → ℝ} (hrow : ∀ r, 0 < ∑ a : A, M r a) :
    tauStar M = nuStar M := by
  rw [tauStar_eq_inv_vPrimal hrow, nuStar_eq_inv_vDual hrow, vonNeumann_minimax M]

theorem tauStar_mul_vPrimal {M : R → A → ℝ} (hrow : ∀ r, 0 < ∑ a : A, M r a) :
    tauStar M * vPrimal M = 1 := by
  rw [tauStar_eq_inv_vPrimal hrow]
  exact inv_mul_cancel₀ (ne_of_gt (vPrimal_pos_of_row_pos hrow))

/-! #### Dominated-Row Reduction -/

omit [Nonempty A] in
/-- Restricting a nonnegative matrix to a dominating row subset `R₀` preserves `rowMin`. -/
theorem rowMin_restrict_of_dominated {M : R → A → ℝ} {R₀ : Finset R}
    [Nonempty {r : R // r ∈ R₀}]
    (hdom : ∀ r : R, ∃ r₀ ∈ R₀, ∀ a : A, M r₀ a ≤ M r a)
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) :
    rowMin (fun r : {r : R // r ∈ R₀} => M r.1) x = rowMin M x := by
  apply le_antisymm
  · rw [le_rowMin_iff]
    intro r
    obtain ⟨r₀, hr₀, hle⟩ := hdom r
    calc rowMin (fun r' : {r : R // r ∈ R₀} => M r'.1) x
        ≤ matVec (fun r' : {r : R // r ∈ R₀} => M r'.1) x ⟨r₀, hr₀⟩ :=
          rowMin_le (fun r' : {r : R // r ∈ R₀} => M r'.1) x ⟨r₀, hr₀⟩
      _ ≤ matVec M x r :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hle a) (hx a)
  · rw [le_rowMin_iff]
    intro r₀
    exact rowMin_le M x r₀.1

omit [Nonempty A] in
/-- Restricting to a dominating row subset preserves `vPrimal` (hence `vDual`). -/
theorem vPrimal_restrict_of_dominated {M : R → A → ℝ} {R₀ : Finset R}
    [Nonempty {r : R // r ∈ R₀}]
    (hdom : ∀ r : R, ∃ r₀ ∈ R₀, ∀ a : A, M r₀ a ≤ M r a) :
    vPrimal (fun r : {r : R // r ∈ R₀} => M r.1) = vPrimal M := by
  simp only [vPrimal]
  congr 1
  ext t
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (rowMin_restrict_of_dominated hdom x.nonneg).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rowMin_restrict_of_dominated hdom x.nonneg⟩

end PackingCovering

/-- Bundled Directed Packing–Covering Game with nonnegative payoff matrix and no zero rows. -/
structure DPCGGame (R A : Type*) [Fintype R] [Fintype A] [Nonempty R] [Nonempty A] where
  /-- Payoff matrix `M : R → A → ℝ`. -/
  payoff : R → A → ℝ
  /-- Entrywise nonnegativity. -/
  nonneg : ∀ r a, 0 ≤ payoff r a
  /-- No zero rows: every row sum is strictly positive. -/
  row_pos : ∀ r, 0 < ∑ a : A, payoff r a

namespace DPCGGame

variable {R A : Type*} [Fintype R] [Fintype A] [Nonempty R] [Nonempty A]

/-- Common minimax value `v(G)`. -/
noncomputable def val (G : DPCGGame R A) : ℝ := vPrimal G.payoff

theorem val_pos (G : DPCGGame R A) : 0 < G.val :=
  vPrimal_pos_of_row_pos G.row_pos

theorem val_eq_vDual (G : DPCGGame R A) : G.val = vDual G.payoff :=
  vonNeumann_minimax G.payoff

theorem kappa_le_val (G : DPCGGame R A) : kappa G.payoff ≤ G.val :=
  kappa_le_vPrimal G.payoff

theorem tauStar_eq_nuStar (G : DPCGGame R A) : tauStar G.payoff = nuStar G.payoff :=
  DATG.Core.DPCG.tauStar_eq_nuStar G.row_pos

theorem tauStar_eq_inv_val (G : DPCGGame R A) : tauStar G.payoff = (G.val)⁻¹ :=
  tauStar_eq_inv_vPrimal G.row_pos

end DPCGGame

/-! ### Section 3: Digraph Primitives & Five-Conjecture DPCG Instantiations -/

/-- A simple loopless directed graph on vertex type `V`. -/
structure SimpleDigraph (V : Type*) where
  /-- Directed adjacency predicate `u → v`. -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v, ¬ adj v v

namespace SimpleDigraph

variable {V : Type*}

/-- Directed walk of exact length `k` from `u` to `v`. -/
def ReachIn (D : SimpleDigraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, D.adj u w ∧ ReachIn D k w v

theorem reachIn_trans {D : SimpleDigraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h1 : D.ReachIn k₁ u v) (h2 : D.ReachIn k₂ v w) :
    D.ReachIn (k₁ + k₂) u w := by
  induction k₁ generalizing u with
  | zero =>
    subst h1
    simpa using h2
  | succ k ih =>
    obtain ⟨z, huz, hzv⟩ := h1
    rw [Nat.succ_add]
    exact ⟨z, huz, ih hzv⟩

/-- Directed reachability `u →* v`. -/
def Reachable (D : SimpleDigraph V) (u v : V) : Prop :=
  ∃ k : ℕ, D.ReachIn k u v

theorem reachable_refl (D : SimpleDigraph V) (v : V) : D.Reachable v v :=
  ⟨0, rfl⟩

theorem reachable_trans {D : SimpleDigraph V} {u v w : V}
    (h1 : D.Reachable u v) (h2 : D.Reachable v w) : D.Reachable u w := by
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  exact ⟨k₁ + k₂, reachIn_trans hk₁ hk₂⟩

/-- Existence of a directed closed walk of length `k`. -/
def HasCycleOfLen (D : SimpleDigraph V) (k : ℕ) : Prop :=
  ∃ v : V, D.ReachIn k v v

/-- `D ∈ QFree(q)`: no directed cycle of length `1 ≤ k ≤ q`. -/
def IsQFree (D : SimpleDigraph V) (q : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ D.HasCycleOfLen k

/-- Acyclicity (DAG): no directed cycle of any positive length. -/
def IsAcyclic (D : SimpleDigraph V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ¬ D.HasCycleOfLen k

/-- Sink-freeness: every vertex has at least one out-neighbor. -/
def IsSinkFree (D : SimpleDigraph V) : Prop :=
  ∀ v : V, ∃ w : V, D.adj v w

/-- Strong connectivity: every pair of vertices is mutually reachable. -/
def IsStronglyConnected (D : SimpleDigraph V) : Prop :=
  ∀ u v : V, D.Reachable u v

/-- Open out-neighborhood `O_D(v)`. -/
def outN [Fintype V] (D : SimpleDigraph V) [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter fun w => D.adj v w

/-- Open in-neighborhood `I_D(v)`. -/
def inN [Fintype V] (D : SimpleDigraph V) [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => D.adj u v

/-- Open in-neighborhood of a vertex set `I_D(S)`. -/
def inNSet [Fintype V] (D : SimpleDigraph V) [DecidableRel D.adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∃ v ∈ S, D.adj u v

/-- Closed in-neighborhood `B_D(S) = S ∪ I_D(S)`. -/
def closedIn [Fintype V] [DecidableEq V] (D : SimpleDigraph V) [DecidableRel D.adj]
    (S : Finset V) : Finset V :=
  S ∪ D.inNSet S

/-- Iterated closed in-neighborhood `B_D^t(S)`. -/
def closedInIter [Fintype V] [DecidableEq V] (D : SimpleDigraph V) [DecidableRel D.adj] :
    ℕ → Finset V → Finset V
  | 0, S => S
  | t + 1, S => D.closedIn (D.closedInIter t S)

@[simp]
theorem mem_outN [Fintype V] (D : SimpleDigraph V) [DecidableRel D.adj] {v w : V} :
    w ∈ D.outN v ↔ D.adj v w := by
  simp [outN]

@[simp]
theorem mem_inN [Fintype V] (D : SimpleDigraph V) [DecidableRel D.adj] {u v : V} :
    u ∈ D.inN v ↔ D.adj u v := by
  simp [inN]

@[simp]
theorem mem_inNSet [Fintype V] (D : SimpleDigraph V) [DecidableRel D.adj] {S : Finset V} {u : V} :
    u ∈ D.inNSet S ↔ ∃ v ∈ S, D.adj u v := by
  simp [inNSet]

@[simp]
theorem mem_closedIn [Fintype V] [DecidableEq V] (D : SimpleDigraph V) [DecidableRel D.adj]
    {S : Finset V} {u : V} :
    u ∈ D.closedIn S ↔ u ∈ S ∨ ∃ v ∈ S, D.adj u v := by
  simp [closedIn]

/-- Exact walk characterization of `B_D^t(S)`. -/
theorem mem_closedInIter_iff [Fintype V] [DecidableEq V] (D : SimpleDigraph V) [DecidableRel D.adj]
    (t : ℕ) (S : Finset V) (u : V) :
    u ∈ D.closedInIter t S ↔ ∃ k ≤ t, ∃ q ∈ S, D.ReachIn k u q := by
  induction t generalizing u with
  | zero =>
    simp [closedInIter, ReachIn]
  | succ t ih =>
    simp only [closedInIter, mem_closedIn, ih]
    constructor
    · rintro (⟨k, hkt, q, hq, hwalk⟩ | ⟨w, ⟨k, hkt, q, hq, hwalk⟩, huw⟩)
      · exact ⟨k, Nat.le_succ_of_le hkt, q, hq, hwalk⟩
      · exact ⟨k + 1, Nat.succ_le_succ hkt, q, hq, ⟨w, huw, hwalk⟩⟩
    · rintro ⟨k, hkt, q, hq, hwalk⟩
      cases k with
      | zero =>
        exact Or.inl ⟨0, Nat.zero_le t, q, hq, hwalk⟩
      | succ k' =>
        obtain ⟨w, huw, hwalk'⟩ := hwalk
        exact Or.inr ⟨w, ⟨k', Nat.le_of_succ_le_succ hkt, q, hq, hwalk'⟩, huw⟩

/-- Independent set in `D`. -/
def IsIndep (D : SimpleDigraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ D.adj u v

/-- Nonempty independent set `S ∈ I^+(D)`. -/
def IsNonemptyIndep (D : SimpleDigraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ D.IsIndep S

/-- Absorbing `t`-step quasi-kernel: independent set `Q` with `B_D^t(Q) = V`. -/
def IsQuasiKernel (D : SimpleDigraph V) (t : ℕ) (Q : Finset V) : Prop :=
  D.IsIndep Q ∧ ∀ v : V, ∃ k ≤ t, ∃ q ∈ Q, D.ReachIn k v q

theorem isQuasiKernel_iff_closedInIter [Fintype V] [DecidableEq V] (D : SimpleDigraph V)
    [DecidableRel D.adj] (t : ℕ) (Q : Finset V) :
    D.IsQuasiKernel t Q ↔ D.IsIndep Q ∧ D.closedInIter t Q = Finset.univ := by
  rw [IsQuasiKernel, Finset.eq_univ_iff_forall]
  constructor
  · rintro ⟨hind, habs⟩
    exact ⟨hind, fun v => (D.mem_closedInIter_iff t Q v).mpr (habs v)⟩
  · rintro ⟨hind, hcov⟩
    exact ⟨hind, fun v => (D.mem_closedInIter_iff t Q v).mp (hcov v)⟩

theorem isQuasiKernel_nonempty [Nonempty V] {D : SimpleDigraph V} {t : ℕ} {Q : Finset V}
    (hQ : D.IsQuasiKernel t Q) : Q.Nonempty := by
  obtain ⟨_, _, q, hq, _⟩ := hQ.2 (Classical.arbitrary V)
  exact ⟨q, hq⟩

/-- Induced subdigraph on a vertex finset `S`. -/
def induce (D : SimpleDigraph V) (S : Finset V) : SimpleDigraph {v : V // v ∈ S} where
  adj u v := D.adj u.1 v.1
  loopless u := D.loopless u.1

/-- Digraph isomorphism. -/
structure Iso {W : Type*} (D₁ : SimpleDigraph V) (D₂ : SimpleDigraph W) where
  /-- Underlying vertex bijection. -/
  toEquiv : V ≃ W
  /-- Adjacency preservation. -/
  map_adj' : ∀ u v, D₂.adj (toEquiv u) (toEquiv v) ↔ D₁.adj u v

/-- Inverse of a digraph isomorphism. -/
def Iso.symm {W : Type*} {D₁ : SimpleDigraph V} {D₂ : SimpleDigraph W} (e : D₁.Iso D₂) :
    D₂.Iso D₁ where
  toEquiv := e.toEquiv.symm
  map_adj' u v := by
    have h := e.map_adj' (e.toEquiv.symm u) (e.toEquiv.symm v)
    simpa using h.symm

/-- Composition of digraph isomorphisms. -/
def Iso.trans {W U : Type*} {D₁ : SimpleDigraph V} {D₂ : SimpleDigraph W} {D₃ : SimpleDigraph U}
    (e₁ : D₁.Iso D₂) (e₂ : D₂.Iso D₃) : D₁.Iso D₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj' u v := by
    simp only [Equiv.trans_apply]
    exact (e₂.map_adj' _ _).trans (e₁.map_adj' _ _)

/-- Heterogeneous lexicographic substitution `B[H_1, ..., H_k]` on `Σ i, V i`. -/
def lexSubst {I : Type*} [DecidableEq I] {V : I → Type*}
    (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i)) : SimpleDigraph (Σ i, V i) where
  adj x y := if h : x.1 = y.1 then (H y.1).adj (h ▸ x.2) y.2 else B.adj x.1 y.1
  loopless x := by simp [(H x.1).loopless x.2]

@[simp]
theorem lexSubst_adj_same {I : Type*} [DecidableEq I] {V : I → Type*}
    (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i)) (i : I) (u v : V i) :
    (lexSubst B H).adj ⟨i, u⟩ ⟨i, v⟩ ↔ (H i).adj u v := by
  simp [lexSubst]

theorem lexSubst_adj_ne {I : Type*} [DecidableEq I] {V : I → Type*}
    (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i)) {i j : I} (hij : i ≠ j)
    (u : V i) (v : V j) :
    (lexSubst B H).adj ⟨i, u⟩ ⟨j, v⟩ ↔ B.adj i j := by
  simp [lexSubst, hij]

/-- Empty digraph on `PUnit` (singleton `K₁`). -/
def singletonDigraph : SimpleDigraph PUnit where
  adj _ _ := False
  loopless _ := id

end SimpleDigraph

/-! #### Canonical Directed-Graph DPCG Instantiations -/

section CanonicalGames

/-- **1. Out-Load Game (`I + q A_D`):** payoff matrix `M_D = I + q A_D`. -/
def outLoadMatrix {V : Type*} [DecidableEq V] (D : SimpleDigraph V) [DecidableRel D.adj] (q : ℝ) :
    V → V → ℝ :=
  fun i j => (if i = j then 1 else 0) + q * (if D.adj i j then 1 else 0)

theorem outLoadMatrix_nonneg {V : Type*} [DecidableEq V] (D : SimpleDigraph V) [DecidableRel D.adj]
    {q : ℝ} (hq : 0 ≤ q) (i j : V) : 0 ≤ outLoadMatrix D q i j := by
  unfold outLoadMatrix
  split_ifs <;> linarith

theorem outLoadMatrix_row_pos {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleDigraph V)
    [DecidableRel D.adj] {q : ℝ} (hq : 0 ≤ q) (i : V) : 0 < ∑ j : V, outLoadMatrix D q i j := by
  have hle : outLoadMatrix D q i i ≤ ∑ j : V, outLoadMatrix D q i j :=
    Finset.single_le_sum (fun j _ => outLoadMatrix_nonneg D hq i j) (Finset.mem_univ i)
  have hdiag : outLoadMatrix D q i i = 1 := by simp [outLoadMatrix, D.loopless i]
  linarith

/-- Bundled out-load DPCG instance. -/
def outLoadGame {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [DecidableRel D.adj] {q : ℝ} (hq : 0 ≤ q) :
    DPCGGame V V where
  payoff := outLoadMatrix D q
  nonneg := outLoadMatrix_nonneg D hq
  row_pos := outLoadMatrix_row_pos D hq

/-- Weighted out-load minimax value `v_q(D)`. -/
noncomputable def vOutLoad {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [DecidableRel D.adj] (q : ℝ) : ℝ :=
  vPrimal (outLoadMatrix D q)

/-- **2. Quasi-Kernel Membership & Coverage Games:** family subtype `QK_t(D)`. -/
abbrev QKSet {V : Type*} (D : SimpleDigraph V) (t : ℕ) : Type _ :=
  {Q : Finset V // D.IsQuasiKernel t Q}

/-- Quasi-kernel membership matrix `M_{Q, v} = 1[v ∈ Q]`. -/
def qkMemMatrix {V : Type*} [DecidableEq V] (D : SimpleDigraph V) (t : ℕ) :
    QKSet D t → V → ℝ :=
  fun Q v => if v ∈ Q.1 then 1 else 0

theorem qkMemMatrix_nonneg {V : Type*} [DecidableEq V] (D : SimpleDigraph V) (t : ℕ)
    (Q : QKSet D t) (v : V) :
    0 ≤ qkMemMatrix D t Q v := by
  unfold qkMemMatrix
  split_ifs <;> norm_num

theorem qkMemMatrix_row_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) (t : ℕ) (Q : QKSet D t) :
    0 < ∑ v : V, qkMemMatrix D t Q v := by
  have hsum : ∑ v : V, qkMemMatrix D t Q v = (Q.1.card : ℝ) := by
    simp [qkMemMatrix]
  rw [hsum, Nat.cast_pos, Finset.card_pos]
  exact D.isQuasiKernel_nonempty Q.2

/-- Weighted quasi-kernel membership minimax value `v_{QK, t}(D)`. -/
noncomputable def vQK {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) (t : ℕ) [Fintype (QKSet D t)] [Nonempty (QKSet D t)] : ℝ :=
  vDual (qkMemMatrix D t)

/-- Quasi-kernel closed-neighborhood coverage matrix `M_{v, Q} = 1[v ∈ B^{t-1}(Q)]`. -/
def qkCovMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleDigraph V) [DecidableRel D.adj] (t : ℕ) : V → QKSet D t → ℝ :=
  fun v Q => if v ∈ D.closedInIter (t - 1) Q.1 then 1 else 0

/-- Quasi-kernel coverage minimax value `γ_{cov, t}(D)`. -/
noncomputable def gammaCov {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [DecidableRel D.adj] (t : ℕ)
    [Fintype (QKSet D t)] [Nonempty (QKSet D t)] : ℝ :=
  vPrimal (qkCovMatrix D t)

/-- Quasi-kernel half-self-credit renormalization coverage matrix `1[v ∈ I(Q)] + (1/2) 1[v ∈ Q]`. -/
noncomputable def qkHalfCovMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleDigraph V) [DecidableRel D.adj] : V → QKSet D 2 → ℝ :=
  fun v Q => (if v ∈ D.inNSet Q.1 then 1 else 0) + (1 / 2 : ℝ) * (if v ∈ Q.1 then 1 else 0)

/-- Half-self-credit renormalization fixed-point invariant `γ_{cov}^{(1/2)}(D)`. -/
noncomputable def gammaCovHalf {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [DecidableRel D.adj]
    [Fintype (QKSet D 2)] [Nonempty (QKSet D 2)] : ℝ :=
  vPrimal (qkHalfCovMatrix D)

/-- **3. Acyclic Vertex-Cover Game:** family of nonempty induced acyclic vertex subsets `A(D)`. -/
abbrev AcyclicSet {V : Type*} (D : SimpleDigraph V) : Type _ :=
  {U : Finset V // U.Nonempty ∧ (D.induce U).IsAcyclic}

theorem singleton_mem_acyclicSet {V : Type*} (D : SimpleDigraph V) (v : V) :
    ({v} : Finset V).Nonempty ∧ (D.induce ({v} : Finset V)).IsAcyclic := by
  refine ⟨Finset.singleton_nonempty v, fun k hk ⟨u, hwalk⟩ => ?_⟩
  cases k with
  | zero => omega
  | succ k' =>
    obtain ⟨w, huw, _⟩ := hwalk
    have hu : u.1 = v := Finset.mem_singleton.mp u.2
    have hw : w.1 = v := Finset.mem_singleton.mp w.2
    have hadj : D.adj v v := by
      have : D.adj u.1 w.1 := huw
      rwa [hu, hw] at this
    exact D.loopless v hadj

instance acyclicSet_nonempty {V : Type*} [Nonempty V] (D : SimpleDigraph V) :
    Nonempty (AcyclicSet D) :=
  let v := Classical.arbitrary V
  ⟨⟨{v}, singleton_mem_acyclicSet D v⟩⟩

/-- Acyclic-set incidence matrix `M_{v, U} = 1[v ∈ U]`. -/
def acyclicCoverMatrix {V : Type*} [DecidableEq V] (D : SimpleDigraph V) : V → AcyclicSet D → ℝ :=
  fun v U => if v ∈ U.1 then 1 else 0

theorem acyclicCoverMatrix_nonneg {V : Type*} [DecidableEq V] (D : SimpleDigraph V)
    (v : V) (U : AcyclicSet D) :
    0 ≤ acyclicCoverMatrix D v U := by
  unfold acyclicCoverMatrix
  split_ifs <;> norm_num

theorem acyclicCoverMatrix_row_pos {V : Type*} [DecidableEq V] (D : SimpleDigraph V)
    [Fintype (AcyclicSet D)] (v : V) :
    0 < ∑ U : AcyclicSet D, acyclicCoverMatrix D v U := by
  let Uv : AcyclicSet D := ⟨{v}, singleton_mem_acyclicSet D v⟩
  have hle : acyclicCoverMatrix D v Uv ≤ ∑ U : AcyclicSet D, acyclicCoverMatrix D v U :=
    Finset.single_le_sum (fun U _ => acyclicCoverMatrix_nonneg D v U) (Finset.mem_univ Uv)
  have h1 : acyclicCoverMatrix D v Uv = 1 := by simp [acyclicCoverMatrix, Uv]
  linarith

/-- Bundled acyclic-set covering DPCG instance. -/
def acyclicCoverGame {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [Fintype (AcyclicSet D)] :
    DPCGGame V (AcyclicSet D) where
  payoff := acyclicCoverMatrix D
  nonneg := acyclicCoverMatrix_nonneg D
  row_pos := acyclicCoverMatrix_row_pos D

/-- Fractional dichromatic number `vecChiF(D) = τ*(acyclicCoverMatrix D) = v(acyclicCoverMatrix D)⁻¹`. -/
noncomputable def vecChiF {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [Fintype (AcyclicSet D)] : ℝ :=
  tauStar (acyclicCoverMatrix D)

theorem vecChiF_eq_inv_vPrimal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [Fintype (AcyclicSet D)] :
    vecChiF D = (vPrimal (acyclicCoverMatrix D))⁻¹ :=
  tauStar_eq_inv_vPrimal (acyclicCoverMatrix_row_pos D)

theorem one_le_vecChiF {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleDigraph V) [Fintype (AcyclicSet D)] :
    1 ≤ vecChiF D := by
  rw [vecChiF_eq_inv_vPrimal]
  have hv_pos : 0 < vPrimal (acyclicCoverMatrix D) :=
    vPrimal_pos_of_row_pos (acyclicCoverMatrix_row_pos D)
  have hv_le : vPrimal (acyclicCoverMatrix D) ≤ 1 := by
    obtain ⟨x, hx⟩ := exists_rowMin_eq_vPrimal (acyclicCoverMatrix D)
    rw [← hx]
    calc rowMin (acyclicCoverMatrix D) x
        ≤ matVec (acyclicCoverMatrix D) x (Classical.arbitrary V) := rowMin_le _ _ _
      _ ≤ ∑ U : AcyclicSet D, 1 * x U :=
          Finset.sum_le_sum fun U _ => by
            apply mul_le_mul_of_nonneg_right _ (x.nonneg U)
            unfold acyclicCoverMatrix
            split_ifs <;> norm_num
      _ = 1 := by simp [x.sum_eq_one]
  exact (one_le_inv₀ hv_pos).mpr hv_le

/-- **4. Dicut–Dijoin Game:** arc subtype, dicuts, and dijoins. -/
abbrev Arc {V : Type*} (D : SimpleDigraph V) : Type _ :=
  {e : V × V // D.adj e.1 e.2}

/-- Arcs leaving a vertex subset `U`. -/
def dicutArcs {V : Type*} [DecidableEq V] (D : SimpleDigraph V) [Fintype (Arc D)]
    (U : Finset V) : Finset (Arc D) :=
  Finset.univ.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∉ U

/-- A directed cut (dicut): nonempty proper `U` with no incoming arcs and at least one outgoing
arc. -/
def IsDicut {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleDigraph V) [Fintype (Arc D)]
    (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ (∀ u ∈ U, ∀ v, v ∉ U → ¬ D.adj v u) ∧ (dicutArcs D U).Nonempty

/-- A dijoin: an arc subset intersecting every dicut. -/
def IsDijoin {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleDigraph V) [Fintype (Arc D)]
    (J : Finset (Arc D)) : Prop :=
  ∀ U : Finset V, IsDicut D U → (J ∩ dicutArcs D U).Nonempty

/-- Subtype of all dijoins of `D`. -/
abbrev DijoinSet {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleDigraph V)
    [Fintype (Arc D)] : Type _ :=
  {J : Finset (Arc D) // IsDijoin D J}

/-- Dijoin–arc incidence matrix `M_{J, e} = 1[e ∈ J]`. -/
def dijoinMatrix {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleDigraph V)
    [Fintype (Arc D)] : DijoinSet D → Arc D → ℝ :=
  fun J e => if e ∈ J.1 then 1 else 0

/-- Fractional dijoin packing value `ν_dj*(D)`. -/
noncomputable def nuDijoinStar {V : Type*} [Fintype V] [DecidableEq V] (D : SimpleDigraph V)
    [Fintype (Arc D)] [Nonempty (Arc D)] [Fintype (DijoinSet D)] [Nonempty (DijoinSet D)] : ℝ :=
  tauStar (dijoinMatrix D)

/-- **5. Directed-Triangle Packing–Covering Game:** directed 3-cycles. -/
def IsDirTriangle {V : Type*} [DecidableEq V] (D : SimpleDigraph V) (T : Finset (Arc D)) : Prop :=
  ∃ (a b c : V) (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a),
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    T = {⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, ⟨(c, a), hca⟩}

/-- Subtype of directed 3-cycles of `D`. -/
abbrev DirTriangle {V : Type*} [DecidableEq V] (D : SimpleDigraph V) : Type _ :=
  {T : Finset (Arc D) // IsDirTriangle D T}

/-- Directed-triangle–arc incidence matrix `M_{T, e} = 1[e ∈ T]`. -/
def dirTriangleMatrix {V : Type*} [DecidableEq V] (D : SimpleDigraph V) : DirTriangle D → Arc D → ℝ :=
  fun T e => if e ∈ T.1 then 1 else 0

theorem dirTriangleMatrix_nonneg {V : Type*} [DecidableEq V] (D : SimpleDigraph V)
    (T : DirTriangle D) (e : Arc D) :
    0 ≤ dirTriangleMatrix D T e := by
  unfold dirTriangleMatrix
  split_ifs <;> norm_num

theorem dirTriangleMatrix_row_pos {V : Type*} [DecidableEq V] (D : SimpleDigraph V) [Fintype (Arc D)]
    (T : DirTriangle D) :
    0 < ∑ e : Arc D, dirTriangleMatrix D T e := by
  obtain ⟨a, b, c, hab, hbc, hca, _, _, _, hT⟩ := T.2
  have hmem : (⟨(a, b), hab⟩ : Arc D) ∈ T.1 := by simp [hT]
  have hle : dirTriangleMatrix D T ⟨(a, b), hab⟩ ≤ ∑ e : Arc D, dirTriangleMatrix D T e :=
    Finset.single_le_sum (fun e _ => dirTriangleMatrix_nonneg D T e) (Finset.mem_univ _)
  have h1 : dirTriangleMatrix D T ⟨(a, b), hab⟩ = 1 := by simp [dirTriangleMatrix, hmem]
  linarith

/-- Fractional directed-triangle covering number `τ_△*(D)`. -/
noncomputable def tauTriangleStar {V : Type*} [DecidableEq V] (D : SimpleDigraph V)
    [Fintype (Arc D)] [Nonempty (Arc D)] [Fintype (DirTriangle D)] [Nonempty (DirTriangle D)] :
    ℝ :=
  tauStar (dirTriangleMatrix D)

/-- Fractional directed-triangle packing number `ν_△*(D)`. -/
noncomputable def nuTriangleStar {V : Type*} [DecidableEq V] (D : SimpleDigraph V)
    [Fintype (Arc D)] [Nonempty (Arc D)] [Fintype (DirTriangle D)] [Nonempty (DirTriangle D)] :
    ℝ :=
  nuStar (dirTriangleMatrix D)

/-- Fractional directed-triangle packing–covering equality `τ_△*(D) = ν_△*(D)`. -/
theorem tauTriangleStar_eq_nuTriangleStar {V : Type*} [DecidableEq V] (D : SimpleDigraph V)
    [Fintype (Arc D)] [Nonempty (Arc D)] [Fintype (DirTriangle D)] [Nonempty (DirTriangle D)] :
    tauTriangleStar D = nuTriangleStar D :=
  tauStar_eq_nuStar (dirTriangleMatrix_row_pos D)

end CanonicalGames

/-! ### Section 4: Universal Support-Dependent Bypass Substitution & All-`t` QK Axiom (OB) -/

section BypassOperad

/-- Base projection support `π(Q) = {i : Q ∩ V(H_i) ≠ ∅}`. -/
def projSupport {I : Type*} [DecidableEq I] {V : I → Type*}
    (Q : Finset (Σ i, V i)) : Finset I :=
  Q.image Sigma.fst

/-- Fiber slice `Q_i = {u ∈ V(H_i) : (i, u) ∈ Q}`. -/
def fiberSlice {I : Type*} [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Q : Finset (Σ i, V i)) (i : I) : Finset (V i) :=
  Finset.univ.filter fun u => (⟨i, u⟩ : Σ j, V j) ∈ Q

@[simp]
theorem mem_projSupport {I : Type*} [DecidableEq I] {V : I → Type*}
    {Q : Finset (Σ i, V i)} {i : I} :
    i ∈ projSupport Q ↔ ∃ u : V i, (⟨i, u⟩ : Σ j, V j) ∈ Q := by
  simp only [projSupport, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, u⟩, hmem, rfl⟩
    exact ⟨u, hmem⟩
  · rintro ⟨u, hmem⟩
    exact ⟨⟨i, u⟩, hmem, rfl⟩

@[simp]
theorem mem_fiberSlice {I : Type*} [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {Q : Finset (Σ i, V i)} {i : I} {u : V i} :
    u ∈ fiberSlice Q i ↔ (⟨i, u⟩ : Σ j, V j) ∈ Q := by
  simp [fiberSlice]

theorem fiberSlice_nonempty_iff {I : Type*} [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {Q : Finset (Σ i, V i)} {i : I} :
    (fiberSlice Q i).Nonempty ↔ i ∈ projSupport Q := by
  simp [Finset.Nonempty]

theorem sigma_projSupport_fiberSlice {I : Type*} [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Q : Finset (Σ i, V i)) :
    (projSupport Q).sigma (fiberSlice Q) = Q := by
  ext ⟨i, u⟩
  simp only [Finset.mem_sigma, mem_projSupport, mem_fiberSlice]
  exact ⟨fun h => h.2, fun h => ⟨⟨u, h⟩, h⟩⟩

theorem projSupport_sigma_of_nonempty {I : Type*} [DecidableEq I] {V : I → Type*}
    {A : Finset I} {f : ∀ i, Finset (V i)} (hf : ∀ i ∈ A, (f i).Nonempty) :
    projSupport (A.sigma f) = A := by
  ext i
  simp only [mem_projSupport, Finset.mem_sigma]
  constructor
  · rintro ⟨_, hi, _⟩
    exact hi
  · intro hi
    obtain ⟨u, hu⟩ := hf i hi
    exact ⟨u, hi, hu⟩

theorem fiberSlice_sigma {I : Type*} [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {A : Finset I} {f : ∀ i, Finset (V i)} {i : I} (hi : i ∈ A) :
    fiberSlice (A.sigma f) i = f i := by
  ext u
  simp [mem_fiberSlice, hi]

theorem card_eq_sum_fiberSlice {I : Type*} [DecidableEq I] {V : I → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Q : Finset (Σ i, V i)) :
    Q.card = ∑ i ∈ projSupport Q, (fiberSlice Q i).card := by
  conv_lhs => rw [← sigma_projSupport_fiberSlice Q]
  rw [Finset.card_sigma]

/-- **Axiom (OB) — Operadic Support-Dependent Bypass Lifting**. -/
structure HasBypassLifting {I : Type*} [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (S_D : Finset (Σ i, V i) → Prop)
    (S_B : Finset I → Prop)
    (S_H : ∀ i, Finset (V i) → Prop)
    (S_byp : ∀ i, Finset (V i) → Prop)
    (E_B : Finset I → Finset I) : Prop where
  /-- External bypass set is always a subset of the base support. -/
  bypass_sub : ∀ A, S_B A → E_B A ⊆ A
  /-- Strict internal family contains only nonempty sets. -/
  nonempty_H : ∀ i Q, S_H i Q → Q.Nonempty
  /-- Bypass internal family contains only nonempty sets. -/
  nonempty_byp : ∀ i Q, S_byp i Q → Q.Nonempty
  /-- Exact support-dependent lifting characterization. -/
  iff_lift : ∀ Q : Finset (Σ i, V i),
    S_D Q ↔
      S_B (projSupport Q) ∧
      (∀ i ∈ projSupport Q \ E_B (projSupport Q), S_H i (fiberSlice Q i)) ∧
      (∀ i ∈ E_B (projSupport Q), S_byp i (fiberSlice Q i))

theorem HasBypassLifting.sigma_mem {I : Type*} [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    {A : Finset I} (hA : S_B A) {f : ∀ i, Finset (V i)}
    (hfH : ∀ i ∈ A \ E_B A, S_H i (f i))
    (hfByp : ∀ i ∈ E_B A, S_byp i (f i)) :
    S_D (A.sigma f) := by
  have hne : ∀ i ∈ A, (f i).Nonempty := by
    intro i hi
    by_cases he : i ∈ E_B A
    · exact hOB.nonempty_byp i (f i) (hfByp i he)
    · exact hOB.nonempty_H i (f i) (hfH i (Finset.mem_sdiff.mpr ⟨hi, he⟩))
  have hproj : projSupport (A.sigma f) = A := projSupport_sigma_of_nonempty hne
  rw [hOB.iff_lift, hproj]
  refine ⟨hA, ?_, ?_⟩
  · intro i hi
    rw [fiberSlice_sigma (Finset.mem_sdiff.mp hi).1]
    exact hfH i hi
  · intro i hi
    rw [fiberSlice_sigma (hOB.bypass_sub A hA hi)]
    exact hfByp i hi

/-- Minimum of a `ℕ`-valued objective over a nonempty predicate on a finite type. -/
noncomputable def minOn {α : Type*} [Fintype α]
    (P : α → Prop) (h : ∃ a : α, P a) (f : α → ℕ) : ℕ :=
  letI := Classical.decPred P
  (Finset.univ.filter P).inf'
    (by
      obtain ⟨a, ha⟩ := h
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
    f

theorem minOn_le {α : Type*} [Fintype α] {P : α → Prop} (h : ∃ a : α, P a) (f : α → ℕ)
    {a : α} (ha : P a) : minOn P h f ≤ f a := by
  unfold minOn
  let _ := Classical.decPred P
  exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

theorem le_minOn_iff {α : Type*} [Fintype α] {P : α → Prop} (h : ∃ a : α, P a) (f : α → ℕ)
    (m : ℕ) : m ≤ minOn P h f ↔ ∀ a : α, P a → m ≤ f a := by
  unfold minOn
  let _ := Classical.decPred P
  simp [Finset.le_inf'_iff]

theorem exists_minOn_eq {α : Type*} [Fintype α] {P : α → Prop} (h : ∃ a : α, P a) (f : α → ℕ) :
    ∃ a : α, P a ∧ f a = minOn P h f := by
  unfold minOn
  let _ := Classical.decPred P
  have hne : (Finset.univ.filter P).Nonempty := by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨a, ha, hval⟩ := Finset.exists_mem_eq_inf' hne f
  exact ⟨a, (Finset.mem_filter.mp ha).2, hval.symm⟩

/-- Minimum cardinality of a nonempty family of finsets. -/
noncomputable def minCard {α : Type*} [Fintype α]
    (P : Finset α → Prop) (h : ∃ Q : Finset α, P Q) : ℕ :=
  minOn P h Finset.card

theorem minCard_le {α : Type*} [Fintype α] {P : Finset α → Prop}
    (h : ∃ Q : Finset α, P Q) {Q : Finset α} (hQ : P Q) :
    minCard P h ≤ Q.card :=
  minOn_le h Finset.card hQ

theorem exists_minCard_eq {α : Type*} [Fintype α] {P : Finset α → Prop}
    (h : ∃ Q : Finset α, P Q) :
    ∃ Q : Finset α, P Q ∧ Q.card = minCard P h :=
  exists_minOn_eq h Finset.card

/-- **Exact Minimum-Cardinality Substitution Law:**
for any family satisfying Axiom `(OB)`, the minimum cardinality over `D = B[H]` equals
`min_{A ∈ S_B} (∑_{i ∈ E_B(A)} minCard(S_byp i) + ∑_{i ∈ A \ E_B(A)} minCard(S_H i))`. -/
theorem bypass_minCard_eq {I : Type*} [Fintype I] [DecidableEq I]
    {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    (hB : ∃ A, S_B A) (hH : ∀ i, ∃ Q, S_H i Q) (hByp : ∀ i, ∃ Q, S_byp i Q) :
    ∃ hD : ∃ Q, S_D Q,
      minCard S_D hD =
        minOn S_B hB fun A =>
          (∑ i ∈ E_B A, minCard (S_byp i) (hByp i)) +
          (∑ i ∈ A \ E_B A, minCard (S_H i) (hH i)) := by
  have hD : ∃ Q, S_D Q := by
    obtain ⟨A, hA⟩ := hB
    let f : ∀ i, Finset (V i) := fun i =>
      if i ∈ E_B A then (hByp i).choose else (hH i).choose
    refine ⟨A.sigma f, hOB.sigma_mem hA ?_ ?_⟩
    · intro i hi
      simp only [f, (Finset.mem_sdiff.mp hi).2, ↓reduceIte]
      exact (hH i).choose_spec
    · intro i hi
      simp only [f, hi, ↓reduceIte]
      exact (hByp i).choose_spec
  refine ⟨hD, ?_⟩
  apply le_antisymm
  · rw [le_minOn_iff]
    intro A hA
    let f : ∀ i, Finset (V i) := fun i =>
      if i ∈ E_B A then (exists_minCard_eq (hByp i)).choose
      else (exists_minCard_eq (hH i)).choose
    have hQ : S_D (A.sigma f) := by
      refine hOB.sigma_mem hA ?_ ?_
      · intro i hi
        simp only [f, (Finset.mem_sdiff.mp hi).2, ↓reduceIte]
        exact (exists_minCard_eq (hH i)).choose_spec.1
      · intro i hi
        simp only [f, hi, ↓reduceIte]
        exact (exists_minCard_eq (hByp i)).choose_spec.1
    have hcard : (A.sigma f).card =
        (∑ i ∈ E_B A, minCard (S_byp i) (hByp i)) +
        (∑ i ∈ A \ E_B A, minCard (S_H i) (hH i)) := by
      rw [Finset.card_sigma, ← Finset.sum_sdiff (hOB.bypass_sub A hA), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [f, hi, ↓reduceIte]
        exact (exists_minCard_eq (hByp i)).choose_spec.2
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [f, (Finset.mem_sdiff.mp hi).2, ↓reduceIte]
        exact (exists_minCard_eq (hH i)).choose_spec.2
    rw [← hcard]
    exact minCard_le hD hQ
  · obtain ⟨Q, hQ, hQcard⟩ := exists_minCard_eq hD
    rw [← hQcard]
    obtain ⟨hA, hFH, hFByp⟩ := (hOB.iff_lift Q).mp hQ
    let A := projSupport Q
    calc minOn S_B hB
            (fun A' => (∑ i ∈ E_B A', minCard (S_byp i) (hByp i)) +
              (∑ i ∈ A' \ E_B A', minCard (S_H i) (hH i)))
        ≤ (∑ i ∈ E_B A, minCard (S_byp i) (hByp i)) +
          (∑ i ∈ A \ E_B A, minCard (S_H i) (hH i)) := minOn_le hB _ hA
      _ ≤ (∑ i ∈ E_B A, (fiberSlice Q i).card) +
          (∑ i ∈ A \ E_B A, (fiberSlice Q i).card) := by
          gcongr with i hi i hi
          · exact minCard_le (hByp i) (hFByp i hi)
          · exact minCard_le (hH i) (hFH i hi)
      _ = ∑ i ∈ A, (fiberSlice Q i).card := by
          rw [add_comm, Finset.sum_sdiff (hOB.bypass_sub A hA)]
      _ = Q.card := (card_eq_sum_fiberSlice Q).symm

/-! #### Coupled-Polytope Membership Minimax & Product-Lift Machinery -/

section CoupledPolytope

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Generic membership incidence matrix `M_{Q, x} = 1[x ∈ Q]` for a set family `S`. -/
def memMatrix {α : Type*} [DecidableEq α] (S : Finset α → Prop) :
    {Q : Finset α // S Q} → α → ℝ :=
  fun Q x => if x ∈ Q.1 then 1 else 0

/-- Marginal membership probability `Pr_{Q ∼ π}[u ∈ Q]`. -/
def memMarginal {α : Type*} [DecidableEq α] {S : Finset α → Prop}
    [Fintype {Q : Finset α // S Q}] (π : Simplex {Q : Finset α // S Q}) (u : α) : ℝ :=
  matTVec (memMatrix S) π u

/-- Non-bypass fiber activation probability `a_i(μ) = Pr_{A ∼ μ}[i ∈ A \ E_B(A)]`. -/
def aProb {S_B : Finset I → Prop} [Fintype {A : Finset I // S_B A}]
    (E_B : Finset I → Finset I) (μ : Simplex {A : Finset I // S_B A}) (i : I) : ℝ :=
  ∑ A : {A : Finset I // S_B A}, if i ∈ A.1 \ E_B A.1 then μ A else 0

/-- Bypass fiber activation probability `b_i(μ) = Pr_{A ∼ μ}[i ∈ E_B(A)]`. -/
def bProb {S_B : Finset I → Prop} [Fintype {A : Finset I // S_B A}]
    (E_B : Finset I → Finset I) (μ : Simplex {A : Finset I // S_B A}) (i : I) : ℝ :=
  ∑ A : {A : Finset I // S_B A}, if i ∈ E_B A.1 then μ A else 0

/-- Total fiber support activation probability `Pr_{A ∼ μ}[i ∈ A]`. -/
def supportProb {S_B : Finset I → Prop} [Fintype {A : Finset I // S_B A}]
    (μ : Simplex {A : Finset I // S_B A}) (i : I) : ℝ :=
  ∑ A : {A : Finset I // S_B A}, if i ∈ A.1 then μ A else 0

omit [Fintype I] in
theorem aProb_nonneg {S_B : Finset I → Prop} [Fintype {A : Finset I // S_B A}]
    (E_B : Finset I → Finset I) (μ : Simplex {A : Finset I // S_B A}) (i : I) :
    0 ≤ aProb E_B μ i :=
  Finset.sum_nonneg fun A _ => by split_ifs <;> [exact μ.nonneg A; exact le_refl 0]

omit [Fintype I] in
theorem bProb_nonneg {S_B : Finset I → Prop} [Fintype {A : Finset I // S_B A}]
    (E_B : Finset I → Finset I) (μ : Simplex {A : Finset I // S_B A}) (i : I) :
    0 ≤ bProb E_B μ i :=
  Finset.sum_nonneg fun A _ => by split_ifs <;> [exact μ.nonneg A; exact le_refl 0]

/-- Exact fiber-factorization bijection for fixed base support `A`. -/
private def fiberLiftEquiv {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    (A : {A : Finset I // S_B A}) :
    ((∀ i : {i // i ∈ A.1 \ E_B A.1}, {R : Finset (V i.1) // S_H i.1 R}) ×
     (∀ i : {i // i ∈ E_B A.1}, {R : Finset (V i.1) // S_byp i.1 R})) ≃
    {Q : {Q : Finset (Σ i, V i) // S_D Q} // projSupport Q.1 = A.1} where
  toFun fg :=
    let f : ∀ i : I, Finset (V i) := fun i =>
      if h : i ∈ E_B A.1 then (fg.2 ⟨i, h⟩).1
      else if h' : i ∈ A.1 \ E_B A.1 then (fg.1 ⟨i, h'⟩).1
      else ∅
    have hmem : S_D (A.1.sigma f) := by
      refine hOB.sigma_mem A.2 ?_ ?_
      · intro i hi
        have hnot : i ∉ E_B A.1 := (Finset.mem_sdiff.mp hi).2
        simp only [f, hnot, ↓reduceDIte, hi]
        exact (fg.1 ⟨i, hi⟩).2
      · intro i hi
        simp only [f, hi, ↓reduceDIte]
        exact (fg.2 ⟨i, hi⟩).2
    have hproj : projSupport (A.1.sigma f) = A.1 := by
      refine projSupport_sigma_of_nonempty fun i hi => ?_
      by_cases he : i ∈ E_B A.1
      · simp only [f, he, ↓reduceDIte]
        exact hOB.nonempty_byp i _ (fg.2 ⟨i, he⟩).2
      · have hs : i ∈ A.1 \ E_B A.1 := Finset.mem_sdiff.mpr ⟨hi, he⟩
        simp only [f, he, ↓reduceDIte, hs]
        exact hOB.nonempty_H i _ (fg.1 ⟨i, hs⟩).2
    ⟨⟨A.1.sigma f, hmem⟩, hproj⟩
  invFun Q :=
    let hQ := (hOB.iff_lift Q.1.1).mp Q.1.2
    (fun i => ⟨fiberSlice Q.1.1 i.1, hQ.2.1 i.1 (by rw [Q.2]; exact i.2)⟩,
     fun i => ⟨fiberSlice Q.1.1 i.1, hQ.2.2 i.1 (by rw [Q.2]; exact i.2)⟩)
  left_inv fg := by
    ext i u
    · have hiA : i.1 ∈ A.1 := (Finset.mem_sdiff.mp i.2).1
      have hnot : i.1 ∉ E_B A.1 := (Finset.mem_sdiff.mp i.2).2
      simp only [fiberSlice_sigma hiA, hnot, ↓reduceDIte, i.2]
    · have hiA : i.1 ∈ A.1 := hOB.bypass_sub A.1 A.2 i.2
      simp only [fiberSlice_sigma hiA, i.2, ↓reduceDIte]
  right_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    ext ⟨i, u⟩
    simp only [Finset.mem_sigma]
    constructor
    · rintro ⟨hiA, hu⟩
      by_cases he : i ∈ E_B A.1
      · simp only [he, ↓reduceDIte, mem_fiberSlice] at hu
        exact hu
      · have hs : i ∈ A.1 \ E_B A.1 := Finset.mem_sdiff.mpr ⟨hiA, he⟩
        simp only [he, ↓reduceDIte, hs, mem_fiberSlice] at hu
        exact hu
    · intro hu
      have hiA : i ∈ A.1 := by
        rw [← Q.2]
        exact mem_projSupport.mpr ⟨u, hu⟩
      refine ⟨hiA, ?_⟩
      by_cases he : i ∈ E_B A.1
      · simp only [he, ↓reduceDIte, mem_fiberSlice]
        exact hu
      · have hs : i ∈ A.1 \ E_B A.1 := Finset.mem_sdiff.mpr ⟨hiA, he⟩
        simp only [he, ↓reduceDIte, hs, mem_fiberSlice]
        exact hu

omit [Fintype I] in
/-- Master product-over-sum identity on fiber lifts with fixed base support `A`. -/
private theorem sum_fiberLift_prod {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    (A : {A : Finset I // S_B A})
    (fH : ∀ i, {R : Finset (V i) // S_H i R} → ℝ)
    (fByp : ∀ i, {R : Finset (V i) // S_byp i R} → ℝ) :
    ∑ Q : {Q : {Q : Finset (Σ i, V i) // S_D Q} // projSupport Q.1 = A.1},
      (∏ i : {i // i ∈ A.1 \ E_B A.1},
          fH i.1 ⟨fiberSlice Q.1.1 i.1,
            ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
      (∏ i : {i // i ∈ E_B A.1},
          fByp i.1 ⟨fiberSlice Q.1.1 i.1,
            ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)
    = (∏ i : {i // i ∈ A.1 \ E_B A.1}, ∑ R : {R : Finset (V i.1) // S_H i.1 R}, fH i.1 R) *
      (∏ i : {i // i ∈ E_B A.1}, ∑ R : {R : Finset (V i.1) // S_byp i.1 R}, fByp i.1 R) := by
  classical
  let e := fiberLiftEquiv hOB A
  rw [← Fintype.sum_equiv e
    (fun fg => (∏ i : {i // i ∈ A.1 \ E_B A.1}, fH i.1 (fg.1 i)) *
               (∏ i : {i // i ∈ E_B A.1}, fByp i.1 (fg.2 i)))
    (fun Q =>
      (∏ i : {i // i ∈ A.1 \ E_B A.1},
          fH i.1 ⟨fiberSlice Q.1.1 i.1,
            ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
      (∏ i : {i // i ∈ E_B A.1},
          fByp i.1 ⟨fiberSlice Q.1.1 i.1,
            ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩))]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Fintype.prod_sum, Fintype.prod_sum]
  · intro fg
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      apply Subtype.ext
      have hiA : i.1 ∈ A.1 := (Finset.mem_sdiff.mp i.2).1
      have hnot : i.1 ∉ E_B A.1 := (Finset.mem_sdiff.mp i.2).2
      change (fg.1 i).1 = fiberSlice (A.1.sigma _) i.1
      rw [fiberSlice_sigma hiA]
      simp [hnot, i.2]
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      apply Subtype.ext
      have hiA : i.1 ∈ A.1 := hOB.bypass_sub A.1 A.2 i.2
      change (fg.2 i).1 = fiberSlice (A.1.sigma _) i.1
      rw [fiberSlice_sigma hiA]
      simp [i.2]

omit [Fintype I] in
/-- Unfold helper rewriting `prodLiftLaw` along a known base projection `projSupport Q.1 = A.1`. -/
private theorem prodLiftWeight_eq_of_projSupport_eq
    {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    (μ : Simplex {A : Finset I // S_B A})
    (π : ∀ i, Simplex {R : Finset (V i) // S_H i R})
    (σ : ∀ i, Simplex {R : Finset (V i) // S_byp i R})
    (Q : {Q : Finset (Σ i, V i) // S_D Q}) (A : {A : Finset I // S_B A})
    (h : projSupport Q.1 = A.1) :
    (let hQ := (hOB.iff_lift Q.1).mp Q.2
     let A' : {A : Finset I // S_B A} := ⟨projSupport Q.1, hQ.1⟩
     μ A' *
       (∏ i : {i // i ∈ A'.1 \ E_B A'.1}, π i.1 ⟨fiberSlice Q.1 i.1, hQ.2.1 i.1 i.2⟩) *
       (∏ i : {i // i ∈ E_B A'.1}, σ i.1 ⟨fiberSlice Q.1 i.1, hQ.2.2 i.1 i.2⟩)) =
    μ A *
      ((∏ i : {i // i ∈ A.1 \ E_B A.1},
          π i.1 ⟨fiberSlice Q.1 i.1,
            ((hOB.iff_lift Q.1).mp Q.2).2.1 i.1 (by rw [h]; exact i.2)⟩) *
       (∏ i : {i // i ∈ E_B A.1},
          σ i.1 ⟨fiberSlice Q.1 i.1,
            ((hOB.iff_lift Q.1).mp Q.2).2.2 i.1 (by rw [h]; exact i.2)⟩)) := by
  rcases A with ⟨As, hAs⟩
  dsimp at h
  subst h
  simp only [mul_assoc]

/-- Construct the independent-sampling product law `ν ∈ Δ(S_D)` from `(μ, π, σ)`. -/
noncomputable def prodLiftLaw {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    (μ : Simplex {A : Finset I // S_B A})
    (π : ∀ i, Simplex {R : Finset (V i) // S_H i R})
    (σ : ∀ i, Simplex {R : Finset (V i) // S_byp i R}) :
    Simplex {Q : Finset (Σ i, V i) // S_D Q} where
  toFun Q :=
    let hQ := (hOB.iff_lift Q.1).mp Q.2
    let A : {A : Finset I // S_B A} := ⟨projSupport Q.1, hQ.1⟩
    μ A *
      (∏ i : {i // i ∈ A.1 \ E_B A.1}, π i.1 ⟨fiberSlice Q.1 i.1, hQ.2.1 i.1 i.2⟩) *
      (∏ i : {i // i ∈ E_B A.1}, σ i.1 ⟨fiberSlice Q.1 i.1, hQ.2.2 i.1 i.2⟩)
  nonneg Q := by
    apply mul_nonneg
    · apply mul_nonneg (μ.nonneg _)
      exact Finset.prod_nonneg fun i _ => (π i.1).nonneg _
    · exact Finset.prod_nonneg fun i _ => (σ i.1).nonneg _
  sum_eq_one := by
    classical
    let proj : {Q : Finset (Σ i, V i) // S_D Q} → {A : Finset I // S_B A} :=
      fun Q => ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
    rw [← Fintype.sum_fiberwise proj]
    have hterm : ∀ A : {A : Finset I // S_B A},
        (∑ Q : {Q : {Q : Finset (Σ i, V i) // S_D Q} // proj Q = A},
          let hQ := (hOB.iff_lift Q.1.1).mp Q.1.2
          let A' : {A : Finset I // S_B A} := ⟨projSupport Q.1.1, hQ.1⟩
          μ A' *
            (∏ i : {i // i ∈ A'.1 \ E_B A'.1}, π i.1 ⟨fiberSlice Q.1.1 i.1, hQ.2.1 i.1 i.2⟩) *
            (∏ i : {i // i ∈ E_B A'.1}, σ i.1 ⟨fiberSlice Q.1.1 i.1, hQ.2.2 i.1 i.2⟩)) =
        μ A := by
      intro A
      let eSub : {Q : {Q : Finset (Σ i, V i) // S_D Q} // proj Q = A} ≃
          {Q : {Q : Finset (Σ i, V i) // S_D Q} // projSupport Q.1 = A.1} :=
        Equiv.subtypeEquivRight fun Q => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      rw [Fintype.sum_equiv eSub _
        (fun Q => μ A *
          ((∏ i : {i // i ∈ A.1 \ E_B A.1},
              π i.1 ⟨fiberSlice Q.1.1 i.1,
                ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
           (∏ i : {i // i ∈ E_B A.1},
              σ i.1 ⟨fiberSlice Q.1.1 i.1,
                ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))]
      · rw [← Finset.mul_sum, sum_fiberLift_prod hOB A (fun i R => π i R) (fun i R => σ i R)]
        simp [Simplex.sum_eq_one]
      · intro Q
        exact prodLiftWeight_eq_of_projSupport_eq hOB μ π σ Q.1 A (congrArg Subtype.val Q.2)
    simp_rw [hterm]
    exact μ.sum_eq_one

omit [Fintype I] in
/-- General fiber expectation identity for `prodLiftLaw`: for any vertex fiber `i₀` and any
fiber test function `ψ : Finset (V i₀) → ℝ`, the expectation of `ψ(fiberSlice Q i₀)` over
`Q ∼ prodLiftLaw` supported on `i₀` splits cleanly into strict and bypass parts. -/
theorem prodLiftLaw_fiber_expectation {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    (μ : Simplex {A : Finset I // S_B A})
    (π : ∀ i, Simplex {R : Finset (V i) // S_H i R})
    (σ : ∀ i, Simplex {R : Finset (V i) // S_byp i R})
    (i₀ : I) (ψ : Finset (V i₀) → ℝ) :
    (∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
        if i₀ ∈ projSupport Q.1 then prodLiftLaw hOB μ π σ Q * ψ (fiberSlice Q.1 i₀) else 0) =
      aProb E_B μ i₀ * (∑ R : {R : Finset (V i₀) // S_H i₀ R}, π i₀ R * ψ R.1) +
      bProb E_B μ i₀ * (∑ R : {R : Finset (V i₀) // S_byp i₀ R}, σ i₀ R * ψ R.1) := by
  classical
  let proj : {Q : Finset (Σ i, V i) // S_D Q} → {A : Finset I // S_B A} :=
    fun Q => ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
  rw [← Fintype.sum_fiberwise proj]
  have hterm : ∀ A : {A : Finset I // S_B A},
      (∑ Q : {Q : {Q : Finset (Σ i, V i) // S_D Q} // proj Q = A},
        if i₀ ∈ projSupport Q.1.1 then
          prodLiftLaw hOB μ π σ Q.1 * ψ (fiberSlice Q.1.1 i₀)
        else 0) =
      (if i₀ ∈ A.1 \ E_B A.1 then μ A else 0) *
        (∑ R : {R : Finset (V i₀) // S_H i₀ R}, π i₀ R * ψ R.1) +
      (if i₀ ∈ E_B A.1 then μ A else 0) *
        (∑ R : {R : Finset (V i₀) // S_byp i₀ R}, σ i₀ R * ψ R.1) := by
    intro A
    let eSub : {Q : {Q : Finset (Σ i, V i) // S_D Q} // proj Q = A} ≃
        {Q : {Q : Finset (Σ i, V i) // S_D Q} // projSupport Q.1 = A.1} :=
      Equiv.subtypeEquivRight fun Q => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    by_cases hiA : i₀ ∈ A.1
    · by_cases hiE : i₀ ∈ E_B A.1
      · have hnotS : i₀ ∉ A.1 \ E_B A.1 := fun h => (Finset.mem_sdiff.mp h).2 hiE
        simp only [hiE, hnotS, ↓reduceIte, zero_mul, zero_add]
        let fByp : ∀ i, {R : Finset (V i) // S_byp i R} → ℝ := fun i R =>
          if h : i = i₀ then σ i R * ψ (h ▸ R.1) else σ i R
        rw [Fintype.sum_equiv eSub _
          (fun Q => μ A *
            ((∏ i : {i // i ∈ A.1 \ E_B A.1},
                π i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
             (∏ i : {i // i ∈ E_B A.1},
                fByp i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))]
        · rw [← Finset.mul_sum, sum_fiberLift_prod hOB A (fun i R => π i R) fByp]
          have hP1 : (∏ i : {i // i ∈ A.1 \ E_B A.1},
              ∑ R : {R : Finset (V i.1) // S_H i.1 R}, π i.1 R) = 1 :=
            Finset.prod_eq_one fun i _ => (π i.1).sum_eq_one
          have hP2 : (∏ i : {i // i ∈ E_B A.1},
              ∑ R : {R : Finset (V i.1) // S_byp i.1 R}, fByp i.1 R) =
              ∑ R : {R : Finset (V i₀) // S_byp i₀ R}, σ i₀ R * ψ R.1 := by
            rw [Finset.prod_eq_single (⟨i₀, hiE⟩ : {i // i ∈ E_B A.1})]
            · simp [fByp]
            · intro i _ hne
              have hne' : i.1 ≠ i₀ := fun h => hne (Subtype.ext h)
              simp only [fByp, hne', ↓reduceDIte]
              exact (σ i.1).sum_eq_one
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hP1, one_mul, hP2]
        · intro Q
          have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
          have hiQ : i₀ ∈ projSupport Q.1.1 := by rw [hproj]; exact hiA
          simp only [hiQ, ↓reduceIte]
          have hpw : prodLiftLaw hOB μ π σ Q.1 =
              μ A *
                ((∏ i : {i // i ∈ A.1 \ E_B A.1},
                    π i.1 ⟨fiberSlice Q.1.1 i.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩) *
                 (∏ i : {i // i ∈ E_B A.1},
                    σ i.1 ⟨fiberSlice Q.1.1 i.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩)) :=
            prodLiftWeight_eq_of_projSupport_eq hOB μ π σ Q.1 A hproj
          rw [hpw]
          have hprod :
              (∏ i : {i // i ∈ E_B A.1},
                  fByp i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩) =
              (∏ i : {i // i ∈ E_B A.1},
                  σ i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩) *
              ψ (fiberSlice Q.1.1 i₀) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i₀, hiE⟩ : {i // i ∈ E_B A.1})),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨i₀, hiE⟩ : {i // i ∈ E_B A.1}))]
            have hrest :
                (∏ x ∈ Finset.univ.erase (⟨i₀, hiE⟩ : {i // i ∈ E_B A.1}),
                    fByp x.1 ⟨fiberSlice Q.1.1 x.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 x.1 (by rw [hproj]; exact x.2)⟩) =
                (∏ x ∈ Finset.univ.erase (⟨i₀, hiE⟩ : {i // i ∈ E_B A.1}),
                    σ x.1 ⟨fiberSlice Q.1.1 x.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 x.1 (by rw [hproj]; exact x.2)⟩) := by
              refine Finset.prod_congr rfl fun x hx => ?_
              have hne : x.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              simp [fByp, hne]
            rw [hrest]
            simp only [fByp, ↓reduceDIte]
            ring
          simp only [eSub, Equiv.subtypeEquivRight_apply_coe]
          rw [hprod]
          ring
      · have hiS : i₀ ∈ A.1 \ E_B A.1 := Finset.mem_sdiff.mpr ⟨hiA, hiE⟩
        simp only [hiS, hiE, ↓reduceIte, zero_mul, add_zero]
        let fH : ∀ i, {R : Finset (V i) // S_H i R} → ℝ := fun i R =>
          if h : i = i₀ then π i R * ψ (h ▸ R.1) else π i R
        rw [Fintype.sum_equiv eSub _
          (fun Q => μ A *
            ((∏ i : {i // i ∈ A.1 \ E_B A.1},
                fH i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
             (∏ i : {i // i ∈ E_B A.1},
                σ i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))]
        · rw [← Finset.mul_sum, sum_fiberLift_prod hOB A fH (fun i R => σ i R)]
          have hP2 : (∏ i : {i // i ∈ E_B A.1},
              ∑ R : {R : Finset (V i.1) // S_byp i.1 R}, σ i.1 R) = 1 :=
            Finset.prod_eq_one fun i _ => (σ i.1).sum_eq_one
          have hP1 : (∏ i : {i // i ∈ A.1 \ E_B A.1},
              ∑ R : {R : Finset (V i.1) // S_H i.1 R}, fH i.1 R) =
              ∑ R : {R : Finset (V i₀) // S_H i₀ R}, π i₀ R * ψ R.1 := by
            rw [Finset.prod_eq_single (⟨i₀, hiS⟩ : {i // i ∈ A.1 \ E_B A.1})]
            · simp [fH]
            · intro i _ hne
              have hne' : i.1 ≠ i₀ := fun h => hne (Subtype.ext h)
              simp only [fH, hne', ↓reduceDIte]
              exact (π i.1).sum_eq_one
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hP1, hP2, mul_one]
        · intro Q
          have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
          have hiQ : i₀ ∈ projSupport Q.1.1 := by rw [hproj]; exact hiA
          simp only [hiQ, ↓reduceIte]
          have hpw : prodLiftLaw hOB μ π σ Q.1 =
              μ A *
                ((∏ i : {i // i ∈ A.1 \ E_B A.1},
                    π i.1 ⟨fiberSlice Q.1.1 i.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩) *
                 (∏ i : {i // i ∈ E_B A.1},
                    σ i.1 ⟨fiberSlice Q.1.1 i.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩)) :=
            prodLiftWeight_eq_of_projSupport_eq hOB μ π σ Q.1 A hproj
          rw [hpw]
          have hprod :
              (∏ i : {i // i ∈ A.1 \ E_B A.1},
                  fH i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩) =
              (∏ i : {i // i ∈ A.1 \ E_B A.1},
                  π i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩) *
              ψ (fiberSlice Q.1.1 i₀) := by
            rw [← Finset.mul_prod_erase _ _
                (Finset.mem_univ (⟨i₀, hiS⟩ : {i // i ∈ A.1 \ E_B A.1})),
              ← Finset.mul_prod_erase _ _
                (Finset.mem_univ (⟨i₀, hiS⟩ : {i // i ∈ A.1 \ E_B A.1}))]
            have hrest :
                (∏ x ∈ Finset.univ.erase (⟨i₀, hiS⟩ : {i // i ∈ A.1 \ E_B A.1}),
                    fH x.1 ⟨fiberSlice Q.1.1 x.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 x.1 (by rw [hproj]; exact x.2)⟩) =
                (∏ x ∈ Finset.univ.erase (⟨i₀, hiS⟩ : {i // i ∈ A.1 \ E_B A.1}),
                    π x.1 ⟨fiberSlice Q.1.1 x.1,
                      ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 x.1 (by rw [hproj]; exact x.2)⟩) := by
              refine Finset.prod_congr rfl fun x hx => ?_
              have hne : x.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              simp [fH, hne]
            rw [hrest]
            simp only [fH, ↓reduceDIte]
            ring
          simp only [eSub, Equiv.subtypeEquivRight_apply_coe]
          rw [hprod]
          ring
    · have hnotS : i₀ ∉ A.1 \ E_B A.1 := fun h => hiA (Finset.mem_sdiff.mp h).1
      have hnotE : i₀ ∉ E_B A.1 := fun h => hiA (hOB.bypass_sub A.1 A.2 h)
      simp only [hnotS, hnotE, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_eq_zero fun Q _ => ?_
      have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
      simp [hproj, hiA]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rfl

/-- Pushforward of `ν ∈ Δ(S_D)` to the base simplex `Δ(S_B)`. -/
def pushforwardBase {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}]
    (ν : Simplex {Q : Finset (Σ i, V i) // S_D Q}) :
    Simplex {A : Finset I // S_B A} where
  toFun A := ∑ Q : {Q : Finset (Σ i, V i) // S_D Q}, if projSupport Q.1 = A.1 then ν Q else 0
  nonneg A := Finset.sum_nonneg fun Q _ => by split_ifs <;> [exact ν.nonneg Q; exact le_refl 0]
  sum_eq_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ Q : {Q : Finset (Σ i, V i) // S_D Q},
        (∑ A : {A : Finset I // S_B A}, if projSupport Q.1 = A.1 then ν Q else 0) = ν Q := by
      intro Q
      let AQ : {A : Finset I // S_B A} := ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
      rw [Finset.sum_eq_single AQ]
      · simp [AQ]
      · intro A _ hne
        have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    exact ν.sum_eq_one

/-- Conditioning `ν ∈ Δ(S_D)` on fiber `i` being active without bypass yields `π_i ∈ Δ(S_H i)`. -/
noncomputable def condLawStrict {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}]
    [∀ i, Nonempty {R : Finset (V i) // S_H i R}]
    (ν : Simplex {Q : Finset (Σ i, V i) // S_D Q}) (i : I) :
    Simplex {R : Finset (V i) // S_H i R} :=
  let μ := pushforwardBase hOB ν
  let a := aProb E_B μ i
  if ha : a = 0 then Simplex.uniform
  else
    { toFun := fun R =>
        a⁻¹ * ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
          if i ∈ projSupport Q.1 \ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1 then ν Q else 0
      nonneg := fun R => by
        apply mul_nonneg (inv_nonneg.mpr (aProb_nonneg E_B μ i))
        exact Finset.sum_nonneg fun Q _ => by split_ifs <;> [exact ν.nonneg Q; exact le_refl 0]
      sum_eq_one := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hsum :
            (∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
              ∑ R : {R : Finset (V i) // S_H i R},
                if i ∈ projSupport Q.1 \ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
                then ν Q else 0) = a := by
          have hinner : ∀ Q : {Q : Finset (Σ i, V i) // S_D Q},
              (∑ R : {R : Finset (V i) // S_H i R},
                if i ∈ projSupport Q.1 \ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
                then ν Q else 0) =
              if i ∈ projSupport Q.1 \ E_B (projSupport Q.1) then ν Q else 0 := by
            intro Q
            by_cases hi : i ∈ projSupport Q.1 \ E_B (projSupport Q.1)
            · simp only [hi, true_and, ↓reduceIte]
              let RQ : {R : Finset (V i) // S_H i R} :=
                ⟨fiberSlice Q.1 i, ((hOB.iff_lift Q.1).mp Q.2).2.1 i hi⟩
              rw [Finset.sum_eq_single RQ]
              · simp [RQ]
              · intro R _ hne
                have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
                simp [hne']
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · simp [hi]
          simp_rw [hinner]
          simp only [a, aProb, μ, pushforwardBase]
          have hswap :
              (∑ A : {A : Finset I // S_B A},
                if i ∈ A.1 \ E_B A.1 then
                  ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
                    if projSupport Q.1 = A.1 then ν Q else 0
                else 0) =
              ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
                ∑ A : {A : Finset I // S_B A},
                  if i ∈ A.1 \ E_B A.1 ∧ projSupport Q.1 = A.1 then ν Q else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases h : i ∈ A.1 \ E_B A.1
            · simp [h]
            · simp [h]
          rw [hswap]
          refine Finset.sum_congr rfl fun Q _ => ?_
          let AQ : {A : Finset I // S_B A} := ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
          rw [Finset.sum_eq_single AQ]
          · simp [AQ]
          · intro A _ hne
            have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hsum]
        exact inv_mul_cancel₀ ha }

/-- Conditioning `ν ∈ Δ(S_D)` on fiber `i` being bypassed yields `σ_i ∈ Δ(S_byp i)`. -/
noncomputable def condLawBypass {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    [∀ i, Nonempty {R : Finset (V i) // S_byp i R}]
    (ν : Simplex {Q : Finset (Σ i, V i) // S_D Q}) (i : I) :
    Simplex {R : Finset (V i) // S_byp i R} :=
  let μ := pushforwardBase hOB ν
  let b := bProb E_B μ i
  if hb : b = 0 then Simplex.uniform
  else
    { toFun := fun R =>
        b⁻¹ * ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
          if i ∈ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1 then ν Q else 0
      nonneg := fun R => by
        apply mul_nonneg (inv_nonneg.mpr (bProb_nonneg E_B μ i))
        exact Finset.sum_nonneg fun Q _ => by split_ifs <;> [exact ν.nonneg Q; exact le_refl 0]
      sum_eq_one := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hsum :
            (∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
              ∑ R : {R : Finset (V i) // S_byp i R},
                if i ∈ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
                then ν Q else 0) = b := by
          have hinner : ∀ Q : {Q : Finset (Σ i, V i) // S_D Q},
              (∑ R : {R : Finset (V i) // S_byp i R},
                if i ∈ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
                then ν Q else 0) =
              if i ∈ E_B (projSupport Q.1) then ν Q else 0 := by
            intro Q
            by_cases hi : i ∈ E_B (projSupport Q.1)
            · simp only [hi, true_and, ↓reduceIte]
              let RQ : {R : Finset (V i) // S_byp i R} :=
                ⟨fiberSlice Q.1 i, ((hOB.iff_lift Q.1).mp Q.2).2.2 i hi⟩
              rw [Finset.sum_eq_single RQ]
              · simp [RQ]
              · intro R _ hne
                have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
                simp [hne']
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · simp [hi]
          simp_rw [hinner]
          simp only [b, bProb, μ, pushforwardBase]
          have hswap :
              (∑ A : {A : Finset I // S_B A},
                if i ∈ E_B A.1 then
                  ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
                    if projSupport Q.1 = A.1 then ν Q else 0
                else 0) =
              ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
                ∑ A : {A : Finset I // S_B A},
                  if i ∈ E_B A.1 ∧ projSupport Q.1 = A.1 then ν Q else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases h : i ∈ E_B A.1
            · simp [h]
            · simp [h]
          rw [hswap]
          refine Finset.sum_congr rfl fun Q _ => ?_
          let AQ : {A : Finset I // S_B A} := ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
          rw [Finset.sum_eq_single AQ]
          · simp [AQ]
          · intro A _ hne
            have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hsum]
        exact inv_mul_cancel₀ hb }

omit [Fintype I] in
/-- Law of total expectation for any fiber test `ψ : Finset (V i) → ℝ` under conditioning. -/
theorem condLaw_fiber_expectation {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}]
    [∀ i, Nonempty {R : Finset (V i) // S_H i R}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    [∀ i, Nonempty {R : Finset (V i) // S_byp i R}]
    (ν : Simplex {Q : Finset (Σ i, V i) // S_D Q}) (i : I) (ψ : Finset (V i) → ℝ) :
    (∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
        if i ∈ projSupport Q.1 then ν Q * ψ (fiberSlice Q.1 i) else 0) =
      aProb E_B (pushforwardBase hOB ν) i *
        (∑ R : {R : Finset (V i) // S_H i R}, condLawStrict hOB ν i R * ψ R.1) +
      bProb E_B (pushforwardBase hOB ν) i *
        (∑ R : {R : Finset (V i) // S_byp i R}, condLawBypass hOB ν i R * ψ R.1) := by
  let μ := pushforwardBase hOB ν
  have hpart1 :
      aProb E_B μ i *
        (∑ R : {R : Finset (V i) // S_H i R}, condLawStrict hOB ν i R * ψ R.1) =
      ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
        if i ∈ projSupport Q.1 \ E_B (projSupport Q.1) then ν Q * ψ (fiberSlice Q.1 i) else 0 := by
    by_cases ha : aProb E_B μ i = 0
    · rw [ha, zero_mul]
      symm
      have hzero : ∀ Q : {Q : Finset (Σ i, V i) // S_D Q},
          i ∈ projSupport Q.1 \ E_B (projSupport Q.1) → ν Q = 0 := by
        intro Q hi
        have hsum0 : (∑ A : {A : Finset I // S_B A}, if i ∈ A.1 \ E_B A.1 then μ A else 0) = 0 := ha
        let AQ : {A : Finset I // S_B A} := ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
        have hμ0 : μ AQ = 0 := by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun A _ => by
            split_ifs <;> [exact μ.nonneg A; exact le_refl 0]).mp hsum0 AQ (Finset.mem_univ AQ)
          simpa [AQ, hi] using hterm
        have hQ0 := (Finset.sum_eq_zero_iff_of_nonneg fun Q' _ => by
          split_ifs <;> [exact ν.nonneg Q'; exact le_refl 0]).mp hμ0 Q (Finset.mem_univ Q)
        simpa [AQ] using hQ0
      refine Finset.sum_eq_zero fun Q _ => ?_
      split_ifs with hi
      · rw [hzero Q hi, zero_mul]
      · rfl
    · have hcond : ∀ R : {R : Finset (V i) // S_H i R},
          condLawStrict hOB ν i R =
            (aProb E_B μ i)⁻¹ * ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
              if i ∈ projSupport Q.1 \ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
              then ν Q else 0 := fun R => by
        simp [condLawStrict, μ, ha]
      simp_rw [hcond, mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hi : i ∈ projSupport Q.1 \ E_B (projSupport Q.1)
      · simp only [hi, true_and, ↓reduceIte]
        let RQ : {R : Finset (V i) // S_H i R} :=
          ⟨fiberSlice Q.1 i, ((hOB.iff_lift Q.1).mp Q.2).2.1 i hi⟩
        rw [Finset.sum_eq_single RQ]
        · simp [RQ]
        · intro R _ hne
          have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp [hi]
  have hpart2 :
      bProb E_B μ i *
        (∑ R : {R : Finset (V i) // S_byp i R}, condLawBypass hOB ν i R * ψ R.1) =
      ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
        if i ∈ E_B (projSupport Q.1) then ν Q * ψ (fiberSlice Q.1 i) else 0 := by
    by_cases hb : bProb E_B μ i = 0
    · rw [hb, zero_mul]
      symm
      have hzero : ∀ Q : {Q : Finset (Σ i, V i) // S_D Q},
          i ∈ E_B (projSupport Q.1) → ν Q = 0 := by
        intro Q hi
        have hsum0 : (∑ A : {A : Finset I // S_B A}, if i ∈ E_B A.1 then μ A else 0) = 0 := hb
        let AQ : {A : Finset I // S_B A} := ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
        have hμ0 : μ AQ = 0 := by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun A _ => by
            split_ifs <;> [exact μ.nonneg A; exact le_refl 0]).mp hsum0 AQ (Finset.mem_univ AQ)
          simpa [AQ, hi] using hterm
        have hQ0 := (Finset.sum_eq_zero_iff_of_nonneg fun Q' _ => by
          split_ifs <;> [exact ν.nonneg Q'; exact le_refl 0]).mp hμ0 Q (Finset.mem_univ Q)
        simpa [AQ] using hQ0
      refine Finset.sum_eq_zero fun Q _ => ?_
      split_ifs with hi
      · rw [hzero Q hi, zero_mul]
      · rfl
    · have hcond : ∀ R : {R : Finset (V i) // S_byp i R},
          condLawBypass hOB ν i R =
            (bProb E_B μ i)⁻¹ * ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
              if i ∈ E_B (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1 then ν Q else 0 := fun R => by
        simp [condLawBypass, μ, hb]
      simp_rw [hcond, mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hi : i ∈ E_B (projSupport Q.1)
      · simp only [hi, true_and, ↓reduceIte]
        let RQ : {R : Finset (V i) // S_byp i R} :=
          ⟨fiberSlice Q.1 i, ((hOB.iff_lift Q.1).mp Q.2).2.2 i hi⟩
        rw [Finset.sum_eq_single RQ]
        · simp [RQ]
        · intro R _ hne
          have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp [hi]
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hsub := hOB.bypass_sub (projSupport Q.1) ((hOB.iff_lift Q.1).mp Q.2).1
  by_cases hiA : i ∈ projSupport Q.1
  · by_cases hiE : i ∈ E_B (projSupport Q.1)
    · have hnotS : i ∉ projSupport Q.1 \ E_B (projSupport Q.1) := fun h =>
        (Finset.mem_sdiff.mp h).2 hiE
      simp [hiA, hiE, hnotS]
    · have hiS : i ∈ projSupport Q.1 \ E_B (projSupport Q.1) := Finset.mem_sdiff.mpr ⟨hiA, hiE⟩
      simp [hiA, hiE, hiS]
  · have hnotS : i ∉ projSupport Q.1 \ E_B (projSupport Q.1) := fun h =>
      hiA (Finset.mem_sdiff.mp h).1
    have hnotE : i ∉ E_B (projSupport Q.1) := fun h => hiA (hsub h)
    simp [hiA, hnotS, hnotE]

/-- **Exact Coupled-Polytope Membership Minimax Law:**
for any family satisfying Axiom `(OB)`, `vDual (memMatrix S_D)` equals the coupled-polytope
minimax over base law `μ` and fiber laws `(π_i, σ_i)`. -/
theorem bypass_membership_minimax_eq [Nonempty (Σ i, V i)]
    {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}] [Nonempty {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}] [Nonempty {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}] [∀ i, Nonempty {R : Finset (V i) // S_H i R}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    [∀ i, Nonempty {R : Finset (V i) // S_byp i R}] :
    vDual (memMatrix S_D) =
      sInf {t : ℝ |
        ∃ (μ : Simplex {A : Finset I // S_B A})
          (π : ∀ i, Simplex {R : Finset (V i) // S_H i R})
          (σ : ∀ i, Simplex {R : Finset (V i) // S_byp i R}),
          t = Finset.univ.sup' Finset.univ_nonempty fun x : Σ i, V i =>
            aProb E_B μ x.1 * memMarginal (π x.1) x.2 +
            bProb E_B μ x.1 * memMarginal (σ x.1) x.2} := by
  have hset :
      (Set.range fun ν : Simplex {Q : Finset (Σ i, V i) // S_D Q} => colMax (memMatrix S_D) ν) =
      {t : ℝ |
        ∃ (μ : Simplex {A : Finset I // S_B A})
          (π : ∀ i, Simplex {R : Finset (V i) // S_H i R})
          (σ : ∀ i, Simplex {R : Finset (V i) // S_byp i R}),
          t = Finset.univ.sup' Finset.univ_nonempty fun x : Σ i, V i =>
            aProb E_B μ x.1 * memMarginal (π x.1) x.2 +
            bProb E_B μ x.1 * memMarginal (σ x.1) x.2} := by
    ext t
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ν, rfl⟩
      refine ⟨pushforwardBase hOB ν, condLawStrict hOB ν, condLawBypass hOB ν, ?_⟩
      simp only [colMax]
      congr 1
      funext ⟨i, u⟩
      have hψ := condLaw_fiber_expectation hOB ν i (fun R => if u ∈ R then (1 : ℝ) else 0)
      have hlhs : matTVec (memMatrix S_D) ν ⟨i, u⟩ =
          ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
            if i ∈ projSupport Q.1 then
              ν Q * (if u ∈ fiberSlice Q.1 i then (1 : ℝ) else 0)
            else 0 := by
        simp only [matTVec, memMatrix]
        refine Finset.sum_congr rfl fun Q _ => ?_
        by_cases hmem : (⟨i, u⟩ : Σ j, V j) ∈ Q.1
        · have hi : i ∈ projSupport Q.1 := mem_projSupport.mpr ⟨u, hmem⟩
          have hu : u ∈ fiberSlice Q.1 i := mem_fiberSlice.mpr hmem
          simp [hmem, hi, hu]
        · have hu : u ∉ fiberSlice Q.1 i := by simpa [mem_fiberSlice] using hmem
          simp [hmem, hu]
      rw [hlhs, hψ]
      congr 1
      · congr 1
        simp only [memMarginal, matTVec, memMatrix]
        refine Finset.sum_congr rfl fun R _ => by ring
      · congr 1
        simp only [memMarginal, matTVec, memMatrix]
        refine Finset.sum_congr rfl fun R _ => by ring
    · rintro ⟨μ, π, σ, rfl⟩
      refine ⟨prodLiftLaw hOB μ π σ, ?_⟩
      simp only [colMax]
      congr 1
      funext ⟨i, u⟩
      have hψ := prodLiftLaw_fiber_expectation hOB μ π σ i (fun R => if u ∈ R then (1 : ℝ) else 0)
      have hlhs : matTVec (memMatrix S_D) (prodLiftLaw hOB μ π σ) ⟨i, u⟩ =
          ∑ Q : {Q : Finset (Σ i, V i) // S_D Q},
            if i ∈ projSupport Q.1 then
              prodLiftLaw hOB μ π σ Q * (if u ∈ fiberSlice Q.1 i then (1 : ℝ) else 0)
            else 0 := by
        simp only [matTVec, memMatrix]
        refine Finset.sum_congr rfl fun Q _ => ?_
        by_cases hmem : (⟨i, u⟩ : Σ j, V j) ∈ Q.1
        · have hi : i ∈ projSupport Q.1 := mem_projSupport.mpr ⟨u, hmem⟩
          have hu : u ∈ fiberSlice Q.1 i := mem_fiberSlice.mpr hmem
          simp [hmem, hi, hu]
        · have hu : u ∉ fiberSlice Q.1 i := by simpa [mem_fiberSlice] using hmem
          simp [hmem, hu]
      rw [hlhs, hψ]
      congr 1
      · congr 1
        simp only [memMarginal, matTVec, memMatrix]
        refine Finset.sum_congr rfl fun R _ => by ring
      · congr 1
        simp only [memMarginal, matTVec, memMatrix]
        refine Finset.sum_congr rfl fun R _ => by ring
  rw [vDual, hset]

/-- **Zero-Bypass Specialization:** when `E_B ≡ ∅` (covering acyclic covers and `t = 1`
kernels), the coupled-polytope membership minimax decouples completely across fibers:
`v_S(B[H]) = min_{μ ∈ Δ(S_B)} max_i Pr_μ[i ∈ A] * v_S(H_i)`. -/
theorem zero_bypass_membership_minimax_eq [Nonempty I] [∀ i, Nonempty (V i)]
    [Nonempty (Σ i, V i)]
    {S_D : Finset (Σ i, V i) → Prop} {S_B : Finset I → Prop}
    {S_H S_byp : ∀ i, Finset (V i) → Prop} {E_B : Finset I → Finset I}
    (hOB : HasBypassLifting S_D S_B S_H S_byp E_B)
    (hzero : ∀ A, E_B A = ∅)
    [Fintype {Q : Finset (Σ i, V i) // S_D Q}] [Nonempty {Q : Finset (Σ i, V i) // S_D Q}]
    [Fintype {A : Finset I // S_B A}] [Nonempty {A : Finset I // S_B A}]
    [∀ i, Fintype {R : Finset (V i) // S_H i R}] [∀ i, Nonempty {R : Finset (V i) // S_H i R}]
    [∀ i, Fintype {R : Finset (V i) // S_byp i R}]
    [∀ i, Nonempty {R : Finset (V i) // S_byp i R}] :
    vDual (memMatrix S_D) =
      sInf (Set.range fun μ : Simplex {A : Finset I // S_B A} =>
        Finset.univ.sup' Finset.univ_nonempty fun i : I =>
          supportProb μ i * vDual (memMatrix (S_H i))) := by
  have ha_eq : ∀ (μ : Simplex {A : Finset I // S_B A}) (i : I),
      aProb E_B μ i = supportProb μ i := fun μ i => by
    simp [aProb, supportProb, hzero]
  have hb_eq : ∀ (μ : Simplex {A : Finset I // S_B A}) (i : I),
      bProb E_B μ i = 0 := fun μ i => by
    simp [bProb, hzero]
  rw [bypass_membership_minimax_eq hOB]
  have hopt : ∀ i : I, ∃ πi : Simplex {R : Finset (V i) // S_H i R},
      colMax (memMatrix (S_H i)) πi = vDual (memMatrix (S_H i)) := fun i =>
    exists_colMax_eq_vDual (memMatrix (S_H i))
  let πOpt : ∀ i, Simplex {R : Finset (V i) // S_H i R} := fun i => (hopt i).choose
  let σ₀ : ∀ i, Simplex {R : Finset (V i) // S_byp i R} := fun _ => Simplex.uniform
  have hBddL : BddBelow {t : ℝ |
      ∃ (μ : Simplex {A : Finset I // S_B A})
        (π : ∀ i, Simplex {R : Finset (V i) // S_H i R})
        (σ : ∀ i, Simplex {R : Finset (V i) // S_byp i R}),
        t = Finset.univ.sup' Finset.univ_nonempty fun x : Σ i, V i =>
          aProb E_B μ x.1 * memMarginal (π x.1) x.2 +
          bProb E_B μ x.1 * memMarginal (σ x.1) x.2} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, π, σ, rfl⟩
    have hx0 : Σ i, V i := ⟨Classical.arbitrary I, Classical.arbitrary (V (Classical.arbitrary I))⟩
    calc (0 : ℝ)
        ≤ aProb E_B μ hx0.1 * memMarginal (π hx0.1) hx0.2 +
          bProb E_B μ hx0.1 * memMarginal (σ hx0.1) hx0.2 := by
          apply add_nonneg
          · apply mul_nonneg (aProb_nonneg E_B μ hx0.1)
            exact matTVec_nonneg (fun R u => by unfold memMatrix; split_ifs <;> norm_num)
              (π hx0.1).nonneg hx0.2
          · apply mul_nonneg (bProb_nonneg E_B μ hx0.1)
            exact matTVec_nonneg (fun R u => by unfold memMatrix; split_ifs <;> norm_num)
              (σ hx0.1).nonneg hx0.2
      _ ≤ _ := Finset.le_sup' (fun x : Σ i, V i =>
          aProb E_B μ x.1 * memMarginal (π x.1) x.2 +
          bProb E_B μ x.1 * memMarginal (σ x.1) x.2) (Finset.mem_univ hx0)
  have hBddR : BddBelow (Set.range fun μ : Simplex {A : Finset I // S_B A} =>
      Finset.univ.sup' Finset.univ_nonempty fun i : I =>
        supportProb μ i * vDual (memMatrix (S_H i))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, rfl⟩
    let i0 := Classical.arbitrary I
    have hv0 : 0 ≤ vDual (memMatrix (S_H i0)) := by
      obtain ⟨y, hy⟩ := exists_colMax_eq_vDual (memMatrix (S_H i0))
      rw [← hy]
      calc (0 : ℝ)
          ≤ matTVec (memMatrix (S_H i0)) y (Classical.arbitrary (V i0)) :=
            matTVec_nonneg (fun R u => by unfold memMatrix; split_ifs <;> norm_num) y.nonneg _
        _ ≤ colMax (memMatrix (S_H i0)) y := le_colMax _ _ _
    have hsp0 : 0 ≤ supportProb μ i0 := by
      rw [← ha_eq]; exact aProb_nonneg E_B μ i0
    exact le_trans (mul_nonneg hsp0 hv0)
      (Finset.le_sup' (fun i : I => supportProb μ i * vDual (memMatrix (S_H i)))
        (Finset.mem_univ i0))
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨Simplex.uniform, rfl⟩⟩ ?_
    rintro _ ⟨μ, rfl⟩
    have hmem : (Finset.univ.sup' Finset.univ_nonempty fun x : Σ i, V i =>
        aProb E_B μ x.1 * memMarginal (πOpt x.1) x.2 +
        bProb E_B μ x.1 * memMarginal (σ₀ x.1) x.2) ∈
      {t : ℝ |
        ∃ (μ : Simplex {A : Finset I // S_B A})
          (π : ∀ i, Simplex {R : Finset (V i) // S_H i R})
          (σ : ∀ i, Simplex {R : Finset (V i) // S_byp i R}),
          t = Finset.univ.sup' Finset.univ_nonempty fun x : Σ i, V i =>
            aProb E_B μ x.1 * memMarginal (π x.1) x.2 +
            bProb E_B μ x.1 * memMarginal (σ x.1) x.2} := ⟨μ, πOpt, σ₀, rfl⟩
    calc sInf _
        ≤ Finset.univ.sup' Finset.univ_nonempty fun x : Σ i, V i =>
            aProb E_B μ x.1 * memMarginal (πOpt x.1) x.2 +
            bProb E_B μ x.1 * memMarginal (σ₀ x.1) x.2 := csInf_le hBddL hmem
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun i : I =>
            supportProb μ i * vDual (memMatrix (S_H i)) := by
          rw [Finset.sup'_le_iff]
          rintro ⟨i, u⟩ _
          rw [ha_eq, hb_eq, zero_mul, add_zero]
          have hsp0 : 0 ≤ supportProb μ i := by rw [← ha_eq]; exact aProb_nonneg E_B μ i
          have hle_u : memMarginal (πOpt i) u ≤ vDual (memMatrix (S_H i)) := by
            rw [← (hopt i).choose_spec]
            exact le_colMax (memMatrix (S_H i)) (πOpt i) u
          exact le_trans (mul_le_mul_of_nonneg_left hle_u hsp0)
            (Finset.le_sup' (fun j : I => supportProb μ j * vDual (memMatrix (S_H j)))
              (Finset.mem_univ i))
  · refine le_csInf ⟨_, ⟨Simplex.uniform, πOpt, σ₀, rfl⟩⟩ ?_
    rintro _ ⟨μ, π, σ, rfl⟩
    calc sInf _
        ≤ Finset.univ.sup' Finset.univ_nonempty fun i : I =>
            supportProb μ i * vDual (memMatrix (S_H i)) := csInf_le hBddR ⟨μ, rfl⟩
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun x : Σ i, V i =>
            aProb E_B μ x.1 * memMarginal (π x.1) x.2 +
            bProb E_B μ x.1 * memMarginal (σ x.1) x.2 := by
          rw [Finset.sup'_le_iff]
          intro i _
          obtain ⟨u, hu⟩ := exists_colMax_eq (memMatrix (S_H i)) (π i)
          have hsp0 : 0 ≤ supportProb μ i := by rw [← ha_eq]; exact aProb_nonneg E_B μ i
          have hvle : vDual (memMatrix (S_H i)) ≤ memMarginal (π i) u := by
            rw [memMarginal, hu]
            exact vDual_le_colMax (memMatrix (S_H i)) (π i)
          calc supportProb μ i * vDual (memMatrix (S_H i))
              ≤ supportProb μ i * memMarginal (π i) u := mul_le_mul_of_nonneg_left hvle hsp0
            _ = aProb E_B μ i * memMarginal (π i) u + bProb E_B μ i * memMarginal (σ i) u := by
                rw [ha_eq, hb_eq, zero_mul, add_zero]
            _ ≤ _ := Finset.le_sup' (fun x : Σ j, V j =>
                aProb E_B μ x.1 * memMarginal (π x.1) x.2 +
                bProb E_B μ x.1 * memMarginal (σ x.1) x.2) (Finset.mem_univ (⟨i, u⟩ : Σ j, V j))

end CoupledPolytope

/-! #### All-`t` Quasi-Kernels Satisfy Axiom (OB) -/

section AllTQuasiKernelOB

variable {I : Type*} [DecidableEq I] {V : I → Type*}

/-- Exact horizon-`t` external bypass set
`E_B^(t)(A) = {i ∈ A : ∃ l ∈ [2, t], O_B^l(i) ∩ A ≠ ∅}`. -/
noncomputable def qkBypass (B : SimpleDigraph I) (t : ℕ) (A : Finset I) : Finset I :=
  open Classical in
  A.filter fun i => ∃ l, 2 ≤ l ∧ l ≤ t ∧ ∃ j ∈ A, B.ReachIn l i j

omit [DecidableEq I] in
theorem mem_qkBypass {B : SimpleDigraph I} {t : ℕ} {A : Finset I} {i : I} :
    i ∈ qkBypass B t A ↔ i ∈ A ∧ ∃ l, 2 ≤ l ∧ l ≤ t ∧ ∃ j ∈ A, B.ReachIn l i j := by
  classical
  simp [qkBypass]

omit [DecidableEq I] in
/-- At `t = 1` (classical kernels), the external bypass set is identically empty. -/
theorem qkBypass_one (B : SimpleDigraph I) (A : Finset I) : qkBypass B 1 A = ∅ := by
  ext i
  simp only [mem_qkBypass, Finset.notMem_empty, iff_false, not_and]
  intro _ ⟨l, hl2, hl1, _⟩
  omega

/-- Every walk inside fiber `H i` lifts directly to a walk in `lexSubst B H`. -/
theorem lexSubst_reachIn_of_fiber (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i))
    {i : I} {k : ℕ} {u v : V i} (h : (H i).ReachIn k u v) :
    (SimpleDigraph.lexSubst B H).ReachIn k ⟨i, u⟩ ⟨i, v⟩ := by
  induction k generalizing u with
  | zero =>
    subst h
    rfl
  | succ k ih =>
    obtain ⟨w, huw, hwk⟩ := h
    exact ⟨⟨i, w⟩, (SimpleDigraph.lexSubst_adj_same B H i u w).mpr huw, ih hwk⟩

/-- Every positive-length walk in base `B` lifts to a walk of the same length in `lexSubst B H`
between arbitrary endpoints in the start and end fibers. -/
theorem lexSubst_reachIn_of_base [∀ i, Nonempty (V i)]
    (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i))
    {k : ℕ} (hk : 1 ≤ k) {i j : I} (h : B.ReachIn k i j) (u : V i) (v : V j) :
    (SimpleDigraph.lexSubst B H).ReachIn k ⟨i, u⟩ ⟨j, v⟩ := by
  induction k generalizing i u with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨w, hiw, hwj⟩ := h
      have hw : w = j := hwj
      subst hw
      have hij : i ≠ w := fun heq => B.loopless i (heq ▸ hiw)
      exact ⟨⟨w, v⟩, (SimpleDigraph.lexSubst_adj_ne B H hij u v).mpr hiw, rfl⟩
    | succ k' =>
      obtain ⟨b, hib, hbj⟩ := h
      have hne : i ≠ b := fun heq => B.loopless i (heq ▸ hib)
      let w : V b := Classical.arbitrary (V b)
      exact ⟨⟨b, w⟩, (SimpleDigraph.lexSubst_adj_ne B H hne u w).mpr hib,
        ih (Nat.succ_le_succ (Nat.zero_le k')) hbj w⟩

/-- Every walk in `lexSubst B H` either stays entirely inside one fiber or projects to a
positive-length walk in `B` of length at most `k`. -/
theorem lexSubst_reachIn_cases (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i))
    {k : ℕ} {x y : Σ i, V i} (h : (SimpleDigraph.lexSubst B H).ReachIn k x y) :
    (∃ heq : x.1 = y.1, (H y.1).ReachIn k (heq ▸ x.2) y.2) ∨
      (∃ m, 1 ≤ m ∧ m ≤ k ∧ B.ReachIn m x.1 y.1) := by
  induction k generalizing x with
  | zero =>
    subst h
    exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    by_cases h1 : x.1 = z.1
    · have hadj : (H z.1).adj (h1 ▸ x.2) z.2 := by
        simpa [SimpleDigraph.lexSubst, h1] using hxz
      rcases ih hzy with ⟨h2, hwalk⟩ | ⟨m, hm1, hmk, hwalk⟩
      · refine Or.inl ⟨h1.trans h2, ?_⟩
        rcases x with ⟨ix, ux⟩
        rcases z with ⟨iz, uz⟩
        rcases y with ⟨iy, uy⟩
        dsimp at h1 h2 hadj hwalk
        subst h1
        subst h2
        exact ⟨uz, hadj, hwalk⟩
      · exact Or.inr ⟨m, hm1, Nat.le_succ_of_le hmk, h1 ▸ hwalk⟩
    · have hadj : B.adj x.1 z.1 := by
        simpa [SimpleDigraph.lexSubst, h1] using hxz
      rcases ih hzy with ⟨h2, _⟩ | ⟨m, hm1, hmk, hwalk⟩
      · exact Or.inr ⟨1, le_refl 1, Nat.succ_le_succ (Nat.zero_le k), ⟨z.1, hadj, h2⟩⟩
      · exact Or.inr ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), Nat.succ_le_succ hmk,
          ⟨z.1, hadj, hwalk⟩⟩

/-- **All-`t` Quasi-Kernels Satisfy Axiom (OB):**
for every horizon `t : ℕ`, `IsQuasiKernel (lexSubst B H) t` satisfies `HasBypassLifting` with
strict family `IsQuasiKernel (H i) t`, bypass family `IsNonemptyIndep (H i)`, and exact external
bypass set `qkBypass B t`. -/
theorem qk_hasBypassLifting [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i)) (t : ℕ) :
    HasBypassLifting
      (SimpleDigraph.lexSubst B H |>.IsQuasiKernel t)
      (B.IsQuasiKernel t)
      (fun i => (H i).IsQuasiKernel t)
      (fun i => (H i).IsNonemptyIndep)
      (qkBypass B t) where
  bypass_sub A _ := fun _ hi => (mem_qkBypass.mp hi).1
  nonempty_H i _ hQ := (H i).isQuasiKernel_nonempty hQ
  nonempty_byp _ _ hQ := hQ.1
  iff_lift Q := by
    let A := projSupport Q
    constructor
    · rintro ⟨hindD, habsD⟩
      have hindB : B.IsIndep A := by
        intro i hi j hj hadj
        obtain ⟨u, hu⟩ := mem_projSupport.mp hi
        obtain ⟨v, hv⟩ := mem_projSupport.mp hj
        have hij : i ≠ j := fun h => B.loopless i (h ▸ hadj)
        exact hindD ⟨i, u⟩ hu ⟨j, v⟩ hv
          ((SimpleDigraph.lexSubst_adj_ne B H hij u v).mpr hadj)
      have hindH : ∀ i, (H i).IsIndep (fiberSlice Q i) := by
        intro i u hu v hv hadj
        exact hindD ⟨i, u⟩ (mem_fiberSlice.mp hu) ⟨i, v⟩ (mem_fiberSlice.mp hv)
          ((SimpleDigraph.lexSubst_adj_same B H i u v).mpr hadj)
      refine ⟨⟨hindB, ?_⟩, ?_, ?_⟩
      · intro i
        by_cases hiA : i ∈ A
        · exact ⟨0, Nat.zero_le t, i, hiA, rfl⟩
        · let u : V i := Classical.arbitrary (V i)
          obtain ⟨k, hkt, y, hyQ, hwalk⟩ := habsD ⟨i, u⟩
          have hyA : y.1 ∈ A := mem_projSupport.mpr ⟨y.2, hyQ⟩
          rcases lexSubst_reachIn_cases B H hwalk with ⟨heq, _⟩ | ⟨m, _, hmk, hBwalk⟩
          · dsimp at heq
            exact absurd (heq ▸ hyA) hiA
          · exact ⟨m, le_trans hmk hkt, y.1, hyA, hBwalk⟩
      · intro i hi
        have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
        have hiNotByp : i ∉ qkBypass B t A := (Finset.mem_sdiff.mp hi).2
        refine ⟨hindH i, fun u => ?_⟩
        obtain ⟨k, hkt, y, hyQ, hwalk⟩ := habsD ⟨i, u⟩
        have hyA : y.1 ∈ A := mem_projSupport.mpr ⟨y.2, hyQ⟩
        rcases lexSubst_reachIn_cases B H hwalk with ⟨heq, hHwalk⟩ | ⟨m, hm1, hmk, hBwalk⟩
        · cases y with | mk j v =>
          dsimp at heq hHwalk
          subst heq
          exact ⟨k, hkt, v, mem_fiberSlice.mpr hyQ, hHwalk⟩
        · have hm2 : 2 ≤ m := by
            by_contra hlt
            have hm_eq : m = 1 := by omega
            subst hm_eq
            obtain ⟨w, hiw, hwy⟩ := hBwalk
            have hw : w = y.1 := hwy
            subst hw
            exact hindB i hiA y.1 hyA hiw
          exact absurd (mem_qkBypass.mpr ⟨hiA, m, hm2, le_trans hmk hkt, y.1, hyA, hBwalk⟩) hiNotByp
      · intro i hi
        exact ⟨fiberSlice_nonempty_iff.mpr (mem_qkBypass.mp hi).1, hindH i⟩
    · rintro ⟨⟨hindB, habsB⟩, hstrict, hbyp⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨i, u⟩ hu ⟨j, v⟩ hv hadj
        have hiA : i ∈ A := mem_projSupport.mpr ⟨u, hu⟩
        have hjA : j ∈ A := mem_projSupport.mpr ⟨v, hv⟩
        by_cases hij : i = j
        · subst hij
          have hadjH : (H i).adj u v := (SimpleDigraph.lexSubst_adj_same B H i u v).mp hadj
          by_cases he : i ∈ qkBypass B t A
          · exact (hbyp i he).2 u (mem_fiberSlice.mpr hu) v (mem_fiberSlice.mpr hv) hadjH
          · exact (hstrict i (Finset.mem_sdiff.mpr ⟨hiA, he⟩)).1
              u (mem_fiberSlice.mpr hu) v (mem_fiberSlice.mpr hv) hadjH
        · exact hindB i hiA j hjA ((SimpleDigraph.lexSubst_adj_ne B H hij u v).mp hadj)
      · rintro ⟨i, u⟩
        by_cases hiA : i ∈ A
        · by_cases he : i ∈ qkBypass B t A
          · obtain ⟨_, l, hl2, hlt, j, hjA, hBwalk⟩ := mem_qkBypass.mp he
            obtain ⟨v, hv⟩ := mem_projSupport.mp hjA
            exact ⟨l, hlt, ⟨j, v⟩, hv, lexSubst_reachIn_of_base B H (by omega) hBwalk u v⟩
          · obtain ⟨k, hkt, v, hv, hHwalk⟩ :=
              (hstrict i (Finset.mem_sdiff.mpr ⟨hiA, he⟩)).2 u
            exact ⟨k, hkt, ⟨i, v⟩, mem_fiberSlice.mp hv, lexSubst_reachIn_of_fiber B H hHwalk⟩
        · obtain ⟨k, hkt, j, hjA, hBwalk⟩ := habsB i
          have hk1 : 1 ≤ k := by
            cases k with
            | zero =>
              have : i = j := hBwalk
              exact absurd (this ▸ hjA) hiA
            | succ _ => omega
          obtain ⟨v, hv⟩ := mem_projSupport.mp hjA
          exact ⟨k, hkt, ⟨j, v⟩, hv, lexSubst_reachIn_of_base B H hk1 hBwalk u v⟩

/-- Every nonempty digraph has minimum nonempty-independent-set cardinality equal to `1`. -/
theorem minCard_isNonemptyIndep_eq_one {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleDigraph W) (h : ∃ Q : Finset W, H.IsNonemptyIndep Q) :
    minCard H.IsNonemptyIndep h = 1 := by
  apply le_antisymm
  · let w := Classical.arbitrary W
    have hsing : H.IsNonemptyIndep {w} := by
      refine ⟨Finset.singleton_nonempty w, fun u hu v hv hadj => ?_⟩
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      exact H.loopless w hadj
    exact le_trans (minCard_le h hsing) (by simp)
  · obtain ⟨Q, hQ, hcard⟩ := exists_minCard_eq h
    rw [← hcard]
    exact Finset.card_pos.mpr hQ.1

/-- **Exact `q_t(B[H])` Substitution Law:**
`q_t(B[H]) = min_{A ∈ QK_t(B)} (|E_B^(t)(A)| + ∑_{i ∈ A \ E_B^(t)(A)} q_t(H_i))`. -/
theorem qk_minCard_lexSubst [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (B : SimpleDigraph I) (H : ∀ i, SimpleDigraph (V i)) (t : ℕ)
    (hB : ∃ A, B.IsQuasiKernel t A) (hH : ∀ i, ∃ Q, (H i).IsQuasiKernel t Q) :
    ∃ hD : ∃ Q, (SimpleDigraph.lexSubst B H).IsQuasiKernel t Q,
      minCard (SimpleDigraph.lexSubst B H |>.IsQuasiKernel t) hD =
        minOn (B.IsQuasiKernel t) hB fun A =>
          (qkBypass B t A).card +
          ∑ i ∈ A \ qkBypass B t A, minCard ((H i).IsQuasiKernel t) (hH i) := by
  have hByp : ∀ i, ∃ Q, (H i).IsNonemptyIndep Q := fun i => by
    obtain ⟨Q, hQ⟩ := hH i
    exact ⟨Q, (H i).isQuasiKernel_nonempty hQ, hQ.1⟩
  obtain ⟨hD, heq⟩ := bypass_minCard_eq (qk_hasBypassLifting B H t) hB hH hByp
  refine ⟨hD, ?_⟩
  rw [heq]
  congr 1
  funext A
  congr 1
  calc ∑ i ∈ qkBypass B t A, minCard (H i).IsNonemptyIndep (hByp i)
      = ∑ _i ∈ qkBypass B t A, (1 : ℕ) :=
        Finset.sum_congr rfl fun i _ => minCard_isNonemptyIndep_eq_one (H i) (hByp i)
    _ = (qkBypass B t A).card := by simp

/-! #### Exact Quasi-Kernel Coverage Coupled-Polytope Law -/

/-- Base in-neighborhood activation probability `c_i(μ) = Pr_{A ∼ μ}[i ∈ I_B(A)]`. -/
def cProb [Fintype I] (B : SimpleDigraph I) [DecidableRel B.adj]
    [Fintype (QKSet B 2)] (μ : Simplex (QKSet B 2)) (i : I) : ℝ :=
  ∑ A : QKSet B 2, if i ∈ B.inNSet A.1 then μ A else 0

/-- Fiber closed-neighborhood coverage marginal `Pr_{Q ∼ π}[u ∈ B_H(Q)]`. -/
def covMarginal {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleDigraph W) [DecidableRel H.adj] {S : Finset W → Prop}
    [Fintype {Q : Finset W // S Q}] (π : Simplex {Q : Finset W // S Q}) (u : W) : ℝ :=
  ∑ Q : {Q : Finset W // S Q}, if u ∈ H.closedIn Q.1 then π Q else 0

/-- Exact fiber decomposition of `B_{B[H]}(Q)` for any `Q ∈ QK_2(B[H])`. -/
theorem lexSubst_mem_closedIn_iff [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (B : SimpleDigraph I) [DecidableRel B.adj]
    (H : ∀ i, SimpleDigraph (V i)) [∀ i, DecidableRel (H i).adj]
    [DecidableRel (SimpleDigraph.lexSubst B H).adj]
    (Q : Finset (Σ i, V i)) (i : I) (u : V i) :
    (⟨i, u⟩ : Σ j, V j) ∈ (SimpleDigraph.lexSubst B H).closedIn Q ↔
      i ∈ B.inNSet (projSupport Q) ∨ (i ∈ projSupport Q ∧ u ∈ (H i).closedIn (fiberSlice Q i)) := by
  simp only [SimpleDigraph.mem_closedIn, SimpleDigraph.mem_inNSet, mem_projSupport, mem_fiberSlice]
  constructor
  · rintro (hu | ⟨⟨j, v⟩, hvQ, hadj⟩)
    · exact Or.inr ⟨⟨u, hu⟩, Or.inl hu⟩
    · by_cases hij : i = j
      · subst hij
        have hH : (H i).adj u v := (SimpleDigraph.lexSubst_adj_same B H i u v).mp hadj
        exact Or.inr ⟨⟨v, hvQ⟩, Or.inr ⟨v, hvQ, hH⟩⟩
      · have hB : B.adj i j := (SimpleDigraph.lexSubst_adj_ne B H hij u v).mp hadj
        exact Or.inl ⟨j, ⟨v, hvQ⟩, hB⟩
  · rintro (⟨j, ⟨v, hvQ⟩, hB⟩ | ⟨_, (hu | ⟨v, hvQ, hH⟩)⟩)
    · have hij : i ≠ j := fun h => B.loopless i (h ▸ hB)
      exact Or.inr ⟨⟨j, v⟩, hvQ, (SimpleDigraph.lexSubst_adj_ne B H hij u v).mpr hB⟩
    · exact Or.inl hu
    · exact Or.inr ⟨⟨i, v⟩, hvQ, (SimpleDigraph.lexSubst_adj_same B H i u v).mpr hH⟩

/-- **Exact Quasi-Kernel Coverage Coupled-Polytope Substitution Law:**
`γ_{cov, 2}(B[H])` equals the exact coupled-polytope minimax over
`(μ, π_i, σ_i)`. -/
theorem qk_cov2_coupled_polytope_eq [Fintype I] [Nonempty (Σ i, V i)]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (B : SimpleDigraph I) [DecidableRel B.adj]
    (H : ∀ i, SimpleDigraph (V i)) [∀ i, DecidableRel (H i).adj]
    [DecidableRel (SimpleDigraph.lexSubst B H).adj]
    [Fintype (QKSet (SimpleDigraph.lexSubst B H) 2)]
    [Nonempty (QKSet (SimpleDigraph.lexSubst B H) 2)]
    [Fintype (QKSet B 2)] [Nonempty (QKSet B 2)]
    [∀ i, Fintype (QKSet (H i) 2)] [∀ i, Nonempty (QKSet (H i) 2)]
    [∀ i, Fintype {R : Finset (V i) // (H i).IsNonemptyIndep R}]
    [∀ i, Nonempty {R : Finset (V i) // (H i).IsNonemptyIndep R}] :
    gammaCov (SimpleDigraph.lexSubst B H) 2 =
      sSup {t : ℝ |
        ∃ (μ : Simplex (QKSet B 2))
          (π : ∀ i, Simplex (QKSet (H i) 2))
          (σ : ∀ i, Simplex {R : Finset (V i) // (H i).IsNonemptyIndep R}),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : Σ i, V i =>
            cProb B μ x.1 +
            aProb (qkBypass B 2) μ x.1 * covMarginal (H x.1) (π x.1) x.2 +
            bProb (qkBypass B 2) μ x.1 * covMarginal (H x.1) (σ x.1) x.2} := by
  let hOB := qk_hasBypassLifting B H 2
  have hcov_split : ∀ (ν : Simplex (QKSet (SimpleDigraph.lexSubst B H) 2)) (i : I) (u : V i),
      matVec (qkCovMatrix (SimpleDigraph.lexSubst B H) 2) ν ⟨i, u⟩ =
        cProb B (pushforwardBase hOB ν) i +
        (∑ Q : QKSet (SimpleDigraph.lexSubst B H) 2,
          if i ∈ projSupport Q.1 then
            ν Q * (if u ∈ (H i).closedIn (fiberSlice Q.1 i) then (1 : ℝ) else 0)
          else 0) := by
    intro ν i u
    have hc : cProb B (pushforwardBase hOB ν) i =
        ∑ Q : QKSet (SimpleDigraph.lexSubst B H) 2,
          if i ∈ B.inNSet (projSupport Q.1) then ν Q else 0 := by
      simp only [cProb, pushforwardBase]
      have hswap :
          (∑ A : QKSet B 2,
            if i ∈ B.inNSet A.1 then
              ∑ Q : QKSet (SimpleDigraph.lexSubst B H) 2,
                if projSupport Q.1 = A.1 then ν Q else 0
            else 0) =
          ∑ Q : QKSet (SimpleDigraph.lexSubst B H) 2,
            ∑ A : QKSet B 2,
              if i ∈ B.inNSet A.1 ∧ projSupport Q.1 = A.1 then ν Q else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases h : i ∈ B.inNSet A.1 <;> simp [h]
      rw [hswap]
      refine Finset.sum_congr rfl fun Q _ => ?_
      let AQ : QKSet B 2 := ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
      rw [Finset.sum_eq_single AQ]
      · simp [AQ]
      · intro A _ hne
        have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hc, ← Finset.sum_add_distrib]
    simp only [matVec, qkCovMatrix, SimpleDigraph.closedInIter]
    refine Finset.sum_congr rfl fun Q _ => ?_
    have hindB : B.IsIndep (projSupport Q.1) := (((hOB.iff_lift Q.1).mp Q.2).1).1
    have hdisj : ¬ (i ∈ B.inNSet (projSupport Q.1) ∧ i ∈ projSupport Q.1) := by
      rintro ⟨hin, hiA⟩
      obtain ⟨j, hjA, hij⟩ := B.mem_inNSet.mp hin
      exact hindB i hiA j hjA hij
    have hiff := lexSubst_mem_closedIn_iff B H Q.1 i u
    by_cases hin : i ∈ B.inNSet (projSupport Q.1)
    · have hnotA : i ∉ projSupport Q.1 := fun h => hdisj ⟨hin, h⟩
      have hmem : (⟨i, u⟩ : Σ j, V j) ∈ (SimpleDigraph.lexSubst B H).closedIn Q.1 :=
        hiff.mpr (Or.inl hin)
      simp [hin, hnotA, hmem]
    · by_cases hiA : i ∈ projSupport Q.1
      · by_cases hu : u ∈ (H i).closedIn (fiberSlice Q.1 i)
        · have hmem : (⟨i, u⟩ : Σ j, V j) ∈ (SimpleDigraph.lexSubst B H).closedIn Q.1 :=
            hiff.mpr (Or.inr ⟨hiA, hu⟩)
          simp [hin, hiA, hu, hmem]
        · have hmem : (⟨i, u⟩ : Σ j, V j) ∉ (SimpleDigraph.lexSubst B H).closedIn Q.1 := by
            rw [hiff]; simp [hin, hu]
          simp [hin, hiA, hu, hmem]
      · have hmem : (⟨i, u⟩ : Σ j, V j) ∉ (SimpleDigraph.lexSubst B H).closedIn Q.1 := by
          rw [hiff]; simp [hin, hiA]
        simp [hin, hiA, hmem]
  have hpush_prod : ∀ (μ : Simplex (QKSet B 2))
      (π : ∀ i, Simplex (QKSet (H i) 2))
      (σ : ∀ i, Simplex {R : Finset (V i) // (H i).IsNonemptyIndep R}),
      pushforwardBase hOB (prodLiftLaw hOB μ π σ) = μ := by
    intro μ π σ
    ext A
    simp only [pushforwardBase]
    let proj : QKSet (SimpleDigraph.lexSubst B H) 2 → QKSet B 2 :=
      fun Q => ⟨projSupport Q.1, ((hOB.iff_lift Q.1).mp Q.2).1⟩
    rw [← Fintype.sum_fiberwise proj]
    rw [Finset.sum_eq_single A]
    · let eSub : {Q : QKSet (SimpleDigraph.lexSubst B H) 2 // proj Q = A} ≃
          {Q : QKSet (SimpleDigraph.lexSubst B H) 2 // projSupport Q.1 = A.1} :=
        Equiv.subtypeEquivRight fun Q => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      rw [Fintype.sum_equiv eSub _
        (fun Q => μ A *
          ((∏ i : {i // i ∈ A.1 \ qkBypass B 2 A.1},
              π i.1 ⟨fiberSlice Q.1.1 i.1,
                ((hOB.iff_lift Q.1.1).mp Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
           (∏ i : {i // i ∈ qkBypass B 2 A.1},
              σ i.1 ⟨fiberSlice Q.1.1 i.1,
                ((hOB.iff_lift Q.1.1).mp Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))]
      · rw [← Finset.mul_sum, sum_fiberLift_prod hOB A (fun i R => π i R) (fun i R => σ i R)]
        simp [Simplex.sum_eq_one]
      · intro Q
        have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
        simp only [hproj, ↓reduceIte, eSub, Equiv.subtypeEquivRight_apply_coe]
        exact prodLiftWeight_eq_of_projSupport_eq hOB μ π σ Q.1 A hproj
    · intro A' _ hne
      refine Finset.sum_eq_zero fun Q _ => ?_
      have hne' : projSupport Q.1.1 ≠ A.1 := by
        have hproj : projSupport Q.1.1 = A'.1 := congrArg Subtype.val Q.2
        rw [hproj]
        exact fun h => hne (Subtype.ext h)
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hset :
      (Set.range fun ν : Simplex (QKSet (SimpleDigraph.lexSubst B H) 2) =>
          rowMin (qkCovMatrix (SimpleDigraph.lexSubst B H) 2) ν) =
      {t : ℝ |
        ∃ (μ : Simplex (QKSet B 2))
          (π : ∀ i, Simplex (QKSet (H i) 2))
          (σ : ∀ i, Simplex {R : Finset (V i) // (H i).IsNonemptyIndep R}),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : Σ i, V i =>
            cProb B μ x.1 +
            aProb (qkBypass B 2) μ x.1 * covMarginal (H x.1) (π x.1) x.2 +
            bProb (qkBypass B 2) μ x.1 * covMarginal (H x.1) (σ x.1) x.2} := by
    ext t
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ν, rfl⟩
      refine ⟨pushforwardBase hOB ν, condLawStrict hOB ν, condLawBypass hOB ν, ?_⟩
      simp only [rowMin]
      congr 1
      funext ⟨i, u⟩
      rw [hcov_split ν i u,
        condLaw_fiber_expectation hOB ν i (fun R => if u ∈ (H i).closedIn R then (1 : ℝ) else 0),
        add_assoc]
      congr 2
      · congr 1
        simp only [covMarginal]
        refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
      · congr 1
        simp only [covMarginal]
        refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
    · rintro ⟨μ, π, σ, rfl⟩
      refine ⟨prodLiftLaw hOB μ π σ, ?_⟩
      simp only [rowMin]
      congr 1
      funext ⟨i, u⟩
      rw [hcov_split (prodLiftLaw hOB μ π σ) i u, hpush_prod μ π σ,
        prodLiftLaw_fiber_expectation hOB μ π σ i
          (fun R => if u ∈ (H i).closedIn R then (1 : ℝ) else 0),
        add_assoc]
      congr 2
      · congr 1
        simp only [covMarginal]
        refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
      · congr 1
        simp only [covMarginal]
        refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
  rw [gammaCov, vPrimal, hset]

end AllTQuasiKernelOB

end BypassOperad

/-! ### Section 5: Minimal-Failure Strong-Connectivity & Primality Metatheorem -/

section PrimalityMetatheorem

/-- Mutual reachability relation defining strongly connected components (SCCs). -/
def SameSCC {V : Type*} (D : SimpleDigraph V) (u v : V) : Prop :=
  D.Reachable u v ∧ D.Reachable v u

/-- Strongly connected component containing `v`. -/
noncomputable def sccOf {V : Type*} [Fintype V] (D : SimpleDigraph V) (v : V) : Finset V :=
  open Classical in
  Finset.univ.filter (SameSCC D v)

theorem mem_sccOf {V : Type*} [Fintype V] (D : SimpleDigraph V) {v u : V} :
    u ∈ sccOf D v ↔ SameSCC D v u := by
  classical
  simp [sccOf]

theorem sccOf_nonempty {V : Type*} [Fintype V] (D : SimpleDigraph V) (v : V) :
    (sccOf D v).Nonempty :=
  ⟨v, mem_sccOf D |>.mpr ⟨D.reachable_refl v, D.reachable_refl v⟩⟩

/-- In any non-strongly-connected digraph, every SCC has strictly fewer vertices than `V`. -/
theorem sccOf_card_lt_of_not_stronglyConnected {V : Type*} [Fintype V]
    {D : SimpleDigraph V} (hnot : ¬ D.IsStronglyConnected) (v : V) :
    (sccOf D v).card < Fintype.card V := by
  by_contra hge
  have heq : (sccOf D v).card = Fintype.card V :=
    le_antisymm (Finset.card_le_univ _) (le_of_not_gt hge)
  have huniv : sccOf D v = Finset.univ := Finset.eq_univ_of_card _ heq
  apply hnot
  intro u w
  have hu : SameSCC D v u := (mem_sccOf D).mp (by rw [huniv]; exact Finset.mem_univ u)
  have hw : SameSCC D v w := (mem_sccOf D).mp (by rw [huniv]; exact Finset.mem_univ w)
  exact D.reachable_trans hu.2 hw.1

/-- A vertex subset `U` is a module of `D` if every outside vertex has uniform adjacency to `U`. -/
def SimpleDigraph.IsModule {V : Type*} (D : SimpleDigraph V) (U : Finset V) : Prop :=
  ∀ w, w ∉ U → ∀ u ∈ U, ∀ v ∈ U, (D.adj w u ↔ D.adj w v) ∧ (D.adj u w ↔ D.adj v w)

/-- A proper module has cardinality `2 ≤ |U| < |V|`. -/
def SimpleDigraph.IsProperModule {V : Type*} [Fintype V] (D : SimpleDigraph V) (U : Finset V) :
    Prop :=
  D.IsModule U ∧ 2 ≤ U.card ∧ U.card < Fintype.card V

/-- A digraph is module-prime if it contains no proper module. -/
def SimpleDigraph.IsModulePrime {V : Type*} [Fintype V] (D : SimpleDigraph V) : Prop :=
  ¬ ∃ U : Finset V, D.IsProperModule U

/-- Quotient digraph `D / U` contracting a nonempty module `U` to `none`. -/
noncomputable def quotientByModule {V : Type*} (D : SimpleDigraph V) (U : Finset V)
    (hU : U.Nonempty) : SimpleDigraph (Option {v : V // v ∉ U}) where
  adj
    | none, none => False
    | none, some w => D.adj hU.choose w.1
    | some w, none => D.adj w.1 hU.choose
    | some w₁, some w₂ => D.adj w₁.1 w₂.1
  loopless
    | none => id
    | some w => D.loopless w.1

/-- Contracting a module of size `≥ 2` strictly decreases the vertex count. -/
theorem card_quotientByModule_lt {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} (hU2 : 2 ≤ U.card) :
    Fintype.card (Option {v : V // v ∉ U}) < Fintype.card V := by
  have hcomp : Fintype.card {v : V // v ∉ U} = Fintype.card V - U.card := by
    have h1 : Fintype.card {v : V // v ∉ U} = (Finset.univ \ U).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun v => ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          invFun := fun v => ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [Fintype.card_option, hcomp]
  have hle : U.card ≤ Fintype.card V := Finset.card_le_univ U
  omega

/-- Fiber type family for single-vertex substitution at `none : Option α`. -/
abbrev OptionFiber (α W : Type*) : Option α → Type _
  | none => W
  | some _ => PUnit

instance optionFiberFintype {α W : Type*} [Fintype W] (i : Option α) :
    Fintype (OptionFiber α W i) := by
  cases i
  · exact ‹Fintype W›
  · exact inferInstanceAs (Fintype PUnit)

/-- Single-module lexicographic substitution `B[H, K₁, ..., K₁]` replacing `none` by `H`. -/
def optionSubst {α W : Type*} [DecidableEq α]
    (B : SimpleDigraph (Option α)) (H : SimpleDigraph W) :
    SimpleDigraph (Σ i : Option α, OptionFiber α W i) :=
  SimpleDigraph.lexSubst B fun
    | none => H
    | some _ => SimpleDigraph.singletonDigraph

/-- **Exact Module-Contraction Isomorphism:** every digraph `D` with a nonempty module `U` is
canonically isomorphic to `(D / U)[D[U], K₁, ..., K₁]`. -/
noncomputable def iso_optionSubst_quotientByModule {V : Type*} [DecidableEq V]
    (D : SimpleDigraph V) (U : Finset V) (hU : U.Nonempty) (hmod : D.IsModule U) :
    D.Iso (optionSubst (quotientByModule D U hU) (D.induce U)) where
  toEquiv :=
    { toFun := fun v =>
        if hv : v ∈ U then ⟨none, ⟨v, hv⟩⟩ else ⟨some ⟨v, hv⟩, PUnit.unit⟩
      invFun := fun
        | ⟨none, u⟩ => u.1
        | ⟨some w, _⟩ => w.1
      left_inv := fun v => by by_cases hv : v ∈ U <;> simp [hv]
      right_inv := fun
        | ⟨none, u⟩ => by
          rcases u with ⟨u, hu⟩
          simp [hu]
        | ⟨some w, PUnit.unit⟩ => by simp [w.2] }
  map_adj' u v := by
    dsimp only [Equiv.coe_fn_mk, optionSubst]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · simp only [hu, hv, ↓reduceDIte, SimpleDigraph.lexSubst_adj_same, SimpleDigraph.induce]
    · have hne : (none : Option {x : V // x ∉ U}) ≠ some ⟨v, hv⟩ := (Option.some_ne_none _).symm
      simp only [hu, hv, ↓reduceDIte]
      rw [SimpleDigraph.lexSubst_adj_ne _ _ hne]
      exact (hmod v hv hU.choose hU.choose_spec u hu).2
    · have hne : (some ⟨u, hu⟩ : Option {x : V // x ∉ U}) ≠ none := Option.some_ne_none _
      simp only [hu, hv, ↓reduceDIte]
      rw [SimpleDigraph.lexSubst_adj_ne _ _ hne]
      exact (hmod u hu hU.choose hU.choose_spec v hv).1
    · by_cases huv : u = v
      · subst huv
        simp only [hu, ↓reduceDIte, SimpleDigraph.lexSubst_adj_same,
          SimpleDigraph.singletonDigraph, D.loopless u]
      · have hne : (some ⟨u, hu⟩ : Option {x : V // x ∉ U}) ≠ some ⟨v, hv⟩ := by
          intro h
          exact huv (congrArg Subtype.val (Option.some.inj h))
        simp only [hu, hv, ↓reduceDIte]
        rw [SimpleDigraph.lexSubst_adj_ne _ _ hne]
        rfl

/-- Canonical reindexing of any finite digraph onto `Fin (Fintype.card V)`. -/
noncomputable def reindexFin {V : Type*} [Fintype V] (D : SimpleDigraph V) :
    SimpleDigraph (Fin (Fintype.card V)) where
  adj i j := D.adj ((Fintype.equivFin V).symm i) ((Fintype.equivFin V).symm j)
  loopless _ := D.loopless _

/-- Canonical isomorphism `D ≃g reindexFin D`. -/
noncomputable def reindexFin_iso {V : Type*} [Fintype V] (D : SimpleDigraph V) :
    D.Iso (reindexFin D) where
  toEquiv := Fintype.equivFin V
  map_adj' u v := by simp [reindexFin]

/-- Isomorphism invariance of a property on finite `Fin n`-indexed digraphs. -/
def IsIsoInvariant (P : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop) : Prop :=
  ∀ {n m : ℕ} {D₁ : SimpleDigraph (Fin n)} {D₂ : SimpleDigraph (Fin m)},
    D₁.Iso D₂ → P D₁ → P D₂

/-- A minimum-order counterexample `D` of order `n` to `Target` inside `Admissible`. -/
def IsMinCounterexample
    (Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop)
    (n : ℕ) (D : SimpleDigraph (Fin n)) : Prop :=
  Admissible D ∧ ¬ Target D ∧
    ∀ m < n, ∀ D' : SimpleDigraph (Fin m), Admissible D' → Target D'

/-- Whenever any counterexample exists, a minimum-order counterexample exists. -/
theorem exists_minCounterexample
    {Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop}
    (hex : ∃ n : ℕ, ∃ D : SimpleDigraph (Fin n), Admissible D ∧ ¬ Target D) :
    ∃ n : ℕ, ∃ D : SimpleDigraph (Fin n), IsMinCounterexample Admissible Target n D := by
  classical
  let n := Nat.find hex
  obtain ⟨D, hAdm, hNot⟩ := Nat.find_spec hex
  refine ⟨n, D, hAdm, hNot, ?_⟩
  intro m hm D' hAdm'
  by_contra hNot'
  exact Nat.find_min hex hm ⟨D', hAdm', hNot'⟩

/-- **Axiom (A1) — Condensation Reduction:**
every SCC of an admissible digraph is admissible, and `Target` on all SCCs implies `Target` on
the whole digraph. -/
def SatisfiesCondensationReduction
    (Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop) : Prop :=
  ∀ {n : ℕ} (D : SimpleDigraph (Fin n)), Admissible D →
    (∀ v : Fin n, Admissible (reindexFin (D.induce (sccOf D v)))) ∧
    ((∀ v : Fin n, Target (reindexFin (D.induce (sccOf D v)))) → Target D)

/-- **Axiom (A2') — Single-Module Substitution Closure:**
`Target` is preserved under substituting a module `H` into a quotient base `B`. -/
def SatisfiesModuleSubstClosure
    (Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop) : Prop :=
  ∀ {k m : ℕ} (B : SimpleDigraph (Option (Fin k))) (H : SimpleDigraph (Fin m)),
    Admissible (reindexFin B) → Target (reindexFin B) →
    Admissible H → Target H →
    Admissible (reindexFin (optionSubst B H)) →
    Target (reindexFin (optionSubst B H))

/-- **Axiom (A2) — Full Lexicographic Substitution Closure.** -/
def SatisfiesLexSubstClosure
    (Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop) : Prop :=
  ∀ {k : ℕ} (B : SimpleDigraph (Fin k)) (m : Fin k → ℕ)
    (H : ∀ i : Fin k, SimpleDigraph (Fin (m i))),
    Admissible B → Target B →
    (∀ i, Admissible (H i)) → (∀ i, Target (H i)) →
    Admissible (reindexFin (SimpleDigraph.lexSubst B H)) →
    Target (reindexFin (SimpleDigraph.lexSubst B H))

/-- Full lexicographic substitution closure `(A2)` together with the singleton `K₁` base case
implies single-module substitution closure `(A2')`. -/
theorem satisfiesModuleSubstClosure_of_lexSubst
    {Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop}
    (hInvA : IsIsoInvariant Admissible) (hInvT : IsIsoInvariant Target)
    (hA2 : SatisfiesLexSubstClosure Admissible Target)
    (hK1A : Admissible (reindexFin SimpleDigraph.singletonDigraph))
    (hK1T : Target (reindexFin SimpleDigraph.singletonDigraph)) :
    SatisfiesModuleSubstClosure Admissible Target := by
  intro k m B H hBA hBT hHA hHT hSubstA
  let eOpt : Option (Fin k) ≃ Fin (k + 1) :=
    { toFun := fun
        | none => 0
        | some a => a.succ
      invFun := Fin.cases none some
      left_inv := fun
        | none => rfl
        | some _ => rfl
      right_inv := Fin.cases rfl fun _ => rfl }
  let B' : SimpleDigraph (Fin (k + 1)) :=
    { adj := fun i j => B.adj (eOpt.symm i) (eOpt.symm j)
      loopless := fun _ => B.loopless _ }
  have hBiso : B.Iso B' :=
    { toEquiv := eOpt
      map_adj' := fun u v => by simp [B'] }
  have hBfinIso : (reindexFin B).Iso B' := (reindexFin_iso B).symm.trans hBiso
  have hB'A : Admissible B' := hInvA hBfinIso hBA
  have hB'T : Target B' := hInvT hBfinIso hBT
  let K1 : SimpleDigraph (Fin 1) := ⟨fun _ _ => False, fun _ => id⟩
  have hK1iso : (reindexFin SimpleDigraph.singletonDigraph).Iso K1 :=
    (reindexFin_iso _).symm.trans
      { toEquiv :=
          { toFun := fun _ => 0
            invFun := fun _ => PUnit.unit
            left_inv := fun u => by cases u; rfl
            right_inv := fun x => by fin_cases x; rfl }
        map_adj' := fun _ _ => Iff.rfl }
  have hK1A' : Admissible K1 := hInvA hK1iso hK1A
  have hK1T' : Target K1 := hInvT hK1iso hK1T
  let sz : Fin (k + 1) → ℕ := Fin.cases m fun _ => 1
  let H' : ∀ i : Fin (k + 1), SimpleDigraph (Fin (sz i)) := Fin.cases H fun _ => K1
  have hH'A : ∀ i, Admissible (H' i) := Fin.cases hHA fun _ => hK1A'
  have hH'T : ∀ i, Target (H' i) := Fin.cases hHT fun _ => hK1T'
  let toF : (Σ i : Option (Fin k), OptionFiber (Fin k) (Fin m) i) →
      (Σ j : Fin (k + 1), Fin (sz j)) := fun
    | ⟨none, x⟩ => ⟨0, x⟩
    | ⟨some a, _⟩ => ⟨a.succ, (0 : Fin 1)⟩
  let invF : (Σ j : Fin (k + 1), Fin (sz j)) →
      (Σ i : Option (Fin k), OptionFiber (Fin k) (Fin m) i) := fun ⟨j, y⟩ =>
    Fin.cases (motive := fun j => Fin (sz j) →
      Σ i : Option (Fin k), OptionFiber (Fin k) (Fin m) i)
      (fun x => ⟨none, x⟩) (fun a _ => ⟨some a, PUnit.unit⟩) j y
  have heq : (optionSubst B H).Iso (SimpleDigraph.lexSubst B' H') :=
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun
            | ⟨none, _⟩ => rfl
            | ⟨some _, PUnit.unit⟩ => rfl
          right_inv := fun ⟨j, y⟩ =>
            Fin.cases (motive := fun j => ∀ y : Fin (sz j), toF (invF ⟨j, y⟩) = ⟨j, y⟩)
              (fun _ => rfl) (fun _ y => by fin_cases y; rfl) j y }
      map_adj' := fun x y => by
        dsimp only [Equiv.coe_fn_mk, optionSubst]
        rcases x with ⟨x | a, ux⟩ <;> rcases y with ⟨y | b, uy⟩
        · dsimp only [toF]
          simp only [SimpleDigraph.lexSubst_adj_same]
          rfl
        · dsimp only [toF]
          have h1 : (none : Option (Fin k)) ≠ some b := (Option.some_ne_none b).symm
          have h2 : (0 : Fin (k + 1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
          simp [SimpleDigraph.lexSubst, h1, h2, B', eOpt]
        · dsimp only [toF]
          have h1 : (some a : Option (Fin k)) ≠ none := Option.some_ne_none a
          have h2 : a.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero a
          simp [SimpleDigraph.lexSubst, h1, h2, B', eOpt]
        · dsimp only [toF]
          by_cases hab : a = b
          · subst hab
            cases ux
            cases uy
            simp [SimpleDigraph.lexSubst, SimpleDigraph.singletonDigraph]
            exact (H' a.succ).loopless (0 : Fin 1)
          · have h1 : (some a : Option (Fin k)) ≠ some b := fun h => hab (Option.some.inj h)
            have h2 : a.succ ≠ b.succ := fun h => hab (Fin.succ_injective _ h)
            simp [SimpleDigraph.lexSubst, h1, h2, B', eOpt] }
  have hiso : (reindexFin (optionSubst B H)).Iso (reindexFin (SimpleDigraph.lexSubst B' H')) :=
    (reindexFin_iso (optionSubst B H)).symm.trans (heq.trans (reindexFin_iso _))
  have hLexA : Admissible (reindexFin (SimpleDigraph.lexSubst B' H')) := hInvA hiso hSubstA
  have hLexT : Target (reindexFin (SimpleDigraph.lexSubst B' H')) :=
    hA2 B' sz H' hB'A hB'T hH'A hH'T hLexA
  exact hInvT hiso.symm hLexT

/-- **Axiom (A3) — Contraction Admissibility:**
for every proper module `U` of an admissible digraph `D`, both `D[U]` and `D / U` are
admissible. -/
def SatisfiesContractionAdmissibility
    (Admissible : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop) : Prop :=
  ∀ {n : ℕ} (D : SimpleDigraph (Fin n)), Admissible D →
    ∀ (U : Finset (Fin n)) (hU : D.IsProperModule U),
      Admissible (reindexFin (D.induce U)) ∧
      Admissible (reindexFin (quotientByModule D U (Finset.card_pos.mp (by have := hU.2.1; omega))))

/-- **Minimal-Failure Strong-Connectivity Metatheorem:**
under Condensation Reduction `(A1)`, every minimum-order counterexample is strongly connected. -/
theorem minimal_counterexample_strongly_connected
    {Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop}
    (hA1 : SatisfiesCondensationReduction Admissible Target)
    {n : ℕ} {D : SimpleDigraph (Fin n)}
    (hmin : IsMinCounterexample Admissible Target n D) :
    D.IsStronglyConnected := by
  by_contra hnot
  obtain ⟨hAdm, hNotT, hLess⟩ := hmin
  obtain ⟨hSCCAdm, hSCCT⟩ := hA1 D hAdm
  apply hNotT
  apply hSCCT
  intro v
  have hlt : Fintype.card {u : Fin n // u ∈ sccOf D v} < n := by
    rw [Fintype.card_coe]
    simpa using sccOf_card_lt_of_not_stronglyConnected hnot v
  exact hLess _ hlt (reindexFin (D.induce (sccOf D v))) (hSCCAdm v)

/-- **Minimal-Failure Primality Metatheorem:**
under Module-Substitution Closure `(A2')` and Contraction Admissibility `(A3)`, every
minimum-order counterexample is strictly module-prime. -/
theorem minimal_counterexample_module_prime
    {Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop}
    (hInvA : IsIsoInvariant Admissible) (hInvT : IsIsoInvariant Target)
    (hA2' : SatisfiesModuleSubstClosure Admissible Target)
    (hA3 : SatisfiesContractionAdmissibility Admissible)
    {n : ℕ} {D : SimpleDigraph (Fin n)}
    (hmin : IsMinCounterexample Admissible Target n D) :
    D.IsModulePrime := by
  rintro ⟨U, hU⟩
  obtain ⟨hAdm, hNotT, hLess⟩ := hmin
  have hUne : U.Nonempty := Finset.card_pos.mp (by have := hU.2.1; omega)
  obtain ⟨hUAdm, hQAdm⟩ := hA3 D hAdm U hU
  have hU_lt : Fintype.card {v : Fin n // v ∈ U} < n := by
    rw [Fintype.card_coe]
    simpa using hU.2.2
  have hQ_lt : Fintype.card (Option {v : Fin n // v ∉ U}) < n := by
    simpa using card_quotientByModule_lt hU.2.1
  have hUT : Target (reindexFin (D.induce U)) := hLess _ hU_lt _ hUAdm
  have hQT : Target (reindexFin (quotientByModule D U hUne)) := hLess _ hQ_lt _ hQAdm
  -- Transport quotient base onto `Option (Fin k)` and apply `(A2')`
  let k := Fintype.card {v : Fin n // v ∉ U}
  let eComp : {v : Fin n // v ∉ U} ≃ Fin k := Fintype.equivFin _
  let B : SimpleDigraph (Option (Fin k)) :=
    { adj := fun x y => (quotientByModule D U hUne).adj (x.map eComp.symm) (y.map eComp.symm)
      loopless := fun x => (quotientByModule D U hUne).loopless _ }
  have hBiso : (quotientByModule D U hUne).Iso B :=
    { toEquiv := Equiv.optionCongr eComp
      map_adj' := fun x y => by cases x <;> cases y <;> simp [B] }
  have hBfinIso : (reindexFin (quotientByModule D U hUne)).Iso (reindexFin B) :=
    (reindexFin_iso _).symm.trans (hBiso.trans (reindexFin_iso _))
  have hBAdm : Admissible (reindexFin B) := hInvA hBfinIso hQAdm
  have hBT : Target (reindexFin B) := hInvT hBfinIso hQT
  let H := reindexFin (D.induce U)
  have hHiso : (D.induce U).Iso H := reindexFin_iso _
  have hSubstIso :
      (optionSubst (quotientByModule D U hUne) (D.induce U)).Iso (optionSubst B H) :=
    { toEquiv :=
        { toFun := fun
            | ⟨none, u⟩ => ⟨none, hHiso.toEquiv u⟩
            | ⟨some w, PUnit.unit⟩ => ⟨some (eComp w), PUnit.unit⟩
          invFun := fun
            | ⟨none, u⟩ => ⟨none, hHiso.toEquiv.symm u⟩
            | ⟨some w, PUnit.unit⟩ => ⟨some (eComp.symm w), PUnit.unit⟩
          left_inv := fun
            | ⟨none, u⟩ => by
              change (⟨none, hHiso.toEquiv.symm (hHiso.toEquiv u)⟩ :
                Σ i : Option {v : Fin n // v ∉ U}, OptionFiber _ _ i) = ⟨none, u⟩
              rw [Equiv.symm_apply_apply]
            | ⟨some w, PUnit.unit⟩ => by
              change (⟨some (eComp.symm (eComp w)), PUnit.unit⟩ :
                Σ i : Option {v : Fin n // v ∉ U}, OptionFiber _ _ i) = ⟨some w, PUnit.unit⟩
              rw [Equiv.symm_apply_apply]
          right_inv := fun
            | ⟨none, u⟩ => by
              change (⟨none, hHiso.toEquiv (hHiso.toEquiv.symm u)⟩ :
                Σ i : Option (Fin k), OptionFiber _ _ i) = ⟨none, u⟩
              rw [Equiv.apply_symm_apply]
            | ⟨some w, PUnit.unit⟩ => by
              change (⟨some (eComp (eComp.symm w)), PUnit.unit⟩ :
                Σ i : Option (Fin k), OptionFiber _ _ i) = ⟨some w, PUnit.unit⟩
              rw [Equiv.apply_symm_apply] }
      map_adj' := fun x y => by
        dsimp only [Equiv.coe_fn_mk, optionSubst]
        rcases x with ⟨x | x, ux⟩ <;> rcases y with ⟨y | y, uy⟩
        · simp only [SimpleDigraph.lexSubst_adj_same]
          exact hHiso.map_adj' ux uy
        · cases uy
          have h1 : (none : Option _) ≠ some y := (Option.some_ne_none y).symm
          have h2 : (none : Option _) ≠ some (eComp y) := (Option.some_ne_none (eComp y)).symm
          rw [SimpleDigraph.lexSubst_adj_ne _ _ h1, SimpleDigraph.lexSubst_adj_ne _ _ h2]
          simp [B]
        · cases ux
          have h1 : (some x : Option _) ≠ none := Option.some_ne_none x
          have h2 : (some (eComp x) : Option _) ≠ none := Option.some_ne_none (eComp x)
          rw [SimpleDigraph.lexSubst_adj_ne _ _ h1, SimpleDigraph.lexSubst_adj_ne _ _ h2]
          simp [B]
        · cases ux
          cases uy
          by_cases hxy : x = y
          · subst hxy
            simp only [SimpleDigraph.lexSubst_adj_same, SimpleDigraph.singletonDigraph]
          · have h1 : (some x : Option _) ≠ some y := fun h => hxy (Option.some.inj h)
            have h2 : (some (eComp x) : Option _) ≠ some (eComp y) :=
              fun h => hxy (eComp.injective (Option.some.inj h))
            rw [SimpleDigraph.lexSubst_adj_ne _ _ h1, SimpleDigraph.lexSubst_adj_ne _ _ h2]
            simp [B] }
  have hDiso : D.Iso (reindexFin (optionSubst B H)) :=
    (iso_optionSubst_quotientByModule D U hUne hU.1).trans
      (hSubstIso.trans (reindexFin_iso _))
  have hSubstAdm : Admissible (reindexFin (optionSubst B H)) := hInvA hDiso hAdm
  have hSubstT : Target (reindexFin (optionSubst B H)) := hA2' B H hBAdm hBT hUAdm hUT hSubstAdm
  exact hNotT (hInvT hDiso.symm hSubstT)

/-- **Unified Minimal-Failure Strong-Prime Metatheorem:**
under `(A1) + (A2') + (A3)`, every minimum-order counterexample is both strongly connected and
module-prime; equivalently, if `Target` holds on all strongly connected module-prime admissible
digraphs, it holds on all admissible digraphs. -/
theorem target_of_strong_prime
    {Admissible Target : ∀ {n : ℕ}, SimpleDigraph (Fin n) → Prop}
    (hInvA : IsIsoInvariant Admissible) (hInvT : IsIsoInvariant Target)
    (hA1 : SatisfiesCondensationReduction Admissible Target)
    (hA2' : SatisfiesModuleSubstClosure Admissible Target)
    (hA3 : SatisfiesContractionAdmissibility Admissible)
    (hSP : ∀ {n : ℕ} (D : SimpleDigraph (Fin n)),
      Admissible D → D.IsStronglyConnected → D.IsModulePrime → Target D) :
    ∀ {n : ℕ} (D : SimpleDigraph (Fin n)), Admissible D → Target D := by
  intro n D hAdm
  by_contra hNot
  obtain ⟨m, Dstar, hmin⟩ := exists_minCounterexample ⟨n, D, hAdm, hNot⟩
  have hSC := minimal_counterexample_strongly_connected hA1 hmin
  have hMP := minimal_counterexample_module_prime hInvA hInvT hA2' hA3 hmin
  exact hmin.2.1 (hSP Dstar hmin.1 hSC hMP)

end PrimalityMetatheorem

/-! ### Section 6: Universal Weighted-Lorentzian = `ℓ_∞`–Burg Minimax & Burg–Thompson Projective Packing Iteration -/

section WeightedLorentzianBurg

variable {R A : Type*} [Fintype R] [Fintype A]

/-- Weighted geometric-mean Lorentzian functional `∏_r (Mx)_r^{w_r}`. -/
noncomputable def lorentzianObj (M : R → A → ℝ) (w : Simplex R) (x : A → ℝ) : ℝ :=
  ∏ r : R, (matVec M x r) ^ (w r)

/-- Log weighted-Lorentzian functional `∑_r w_r log((Mx)_r)`. -/
noncomputable def logLorentzianObj (M : R → A → ℝ) (w : Simplex R) (x : A → ℝ) : ℝ :=
  ∑ r : R, w r * Real.log (matVec M x r)

/-- Kullback–Leibler divergence `D_KL(w ‖ p) = ∑_r w_r log(w_r / p_r)`. -/
noncomputable def klDiv (w p : Simplex R) : ℝ :=
  ∑ r : R, w r * Real.log (w r / p r)

theorem lorentzianObj_eq_exp_log {M : R → A → ℝ} {w : Simplex R} {x : A → ℝ}
    (hpos : ∀ r : R, 0 < matVec M x r) :
    lorentzianObj M w x = Real.exp (logLorentzianObj M w x) := by
  rw [logLorentzianObj, Real.exp_sum, lorentzianObj]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Real.rpow_def_of_pos (hpos r), mul_comm]

theorem lorentzianObj_nonneg {M : R → A → ℝ} {w : Simplex R} {x : A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hx : ∀ a, 0 ≤ x a) :
    0 ≤ lorentzianObj M w x :=
  Finset.prod_nonneg fun r _ => Real.rpow_nonneg (matVec_nonneg hM hx r) (w r)

theorem continuous_lorentzianObj (M : R → A → ℝ) (w : Simplex R) :
    Continuous (lorentzianObj M w) :=
  continuous_finsetProd _ fun r _ =>
    (Real.continuous_rpow_const (w.nonneg r)).comp (continuous_matVec M r)

/-- `D_KL(w ‖ w) = 0`. -/
@[simp]
theorem klDiv_self (w : Simplex R) : klDiv w w = 0 := by
  unfold klDiv
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : w r = 0
  · simp [h]
  · simp [div_self h]

/-- **Gibbs' Inequality:** `D_KL(w ‖ p) ≥ 0` for all `w, p ∈ Δ°(R)`. -/
theorem klDiv_nonneg {w p : Simplex R} (hw : w.IsPos) (hp : p.IsPos) :
    0 ≤ klDiv w p := by
  have hle : - klDiv w p ≤ 0 := by
    have hneg : - klDiv w p = ∑ r : R, w r * Real.log (p r / w r) := by
      simp only [klDiv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_neg, ← Real.log_inv, inv_div]
    rw [hneg]
    calc ∑ r : R, w r * Real.log (p r / w r)
        ≤ ∑ r : R, w r * (p r / w r - 1) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp r) (hw r)))
              (w.nonneg r)
      _ = ∑ r : R, (p r - w r) :=
          Finset.sum_congr rfl fun r _ => by
            have hne : w r ≠ 0 := ne_of_gt (hw r)
            field_simp [hne]
      _ = 0 := by rw [Finset.sum_sub_distrib, p.sum_eq_one, w.sum_eq_one, sub_self]
  linarith

/-- Strict Gibbs equality characterization: `D_KL(w ‖ p) = 0 ↔ w = p`. -/
theorem klDiv_eq_zero_iff {w p : Simplex R} (hw : w.IsPos) (hp : p.IsPos) :
    klDiv w p = 0 ↔ w = p := by
  constructor
  · intro h0
    ext r
    by_contra hne
    have hdiv_ne : p r / w r ≠ 1 := by
      intro hdiv
      have hwr : w r ≠ 0 := ne_of_gt (hw r)
      have heq : p r = w r := by rwa [div_eq_one_iff_eq hwr] at hdiv
      exact hne heq.symm
    have hneg : - klDiv w p = ∑ r' : R, w r' * Real.log (p r' / w r') := by
      simp only [klDiv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [← mul_neg, ← Real.log_inv, inv_div]
    have hlt : ∑ r' : R, w r' * Real.log (p r' / w r') < ∑ r' : R, w r' * (p r' / w r' - 1) := by
      refine Finset.sum_lt_sum (fun r' _ =>
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hp r') (hw r')))
          (w.nonneg r')) ?_
      exact ⟨r, Finset.mem_univ r,
        mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos (hp r) (hw r)) hdiv_ne) (hw r)⟩
    have hzero : ∑ r' : R, w r' * (p r' / w r' - 1) = 0 := by
      calc ∑ r' : R, w r' * (p r' / w r' - 1)
          = ∑ r' : R, (p r' - w r') :=
            Finset.sum_congr rfl fun r' _ => by
              have hne' : w r' ≠ 0 := ne_of_gt (hw r')
              field_simp [hne']
        _ = 0 := by rw [Finset.sum_sub_distrib, p.sum_eq_one, w.sum_eq_one, sub_self]
    linarith
  · rintro rfl
    exact klDiv_self w

variable [Nonempty R] [Nonempty A]

/-- Weighted Lorentzian functional `γ_Lor(M; w) = max_{x ∈ Δ(A)} ∏_r (Mx)_r^{w_r}`. -/
noncomputable def gammaLor (M : R → A → ℝ) (w : Simplex R) : ℝ :=
  sSup (Set.range fun x : Simplex A => lorentzianObj M w x)

/-- `ℓ_∞`–Burg dual functional `exp(D_KL(w ‖ p)) * max_a (Mᵀ p)_a`. -/
noncomputable def burgDualObj (M : R → A → ℝ) (w p : Simplex R) : ℝ :=
  Real.exp (klDiv w p) * colMax M p

/-- Log `ℓ_∞`–Burg dual functional `D_KL(w ‖ p) + log(max_a (Mᵀ p)_a)`. -/
noncomputable def logBurgDualObj (M : R → A → ℝ) (w p : Simplex R) : ℝ :=
  klDiv w p + Real.log (colMax M p)

/-- Infimum of the `ℓ_∞`–Burg dual over the positive simplex `Δ°(R)`. -/
noncomputable def burgDualInf (M : R → A → ℝ) (w : Simplex R) : ℝ :=
  sInf {t : ℝ | ∃ p : Simplex R, p.IsPos ∧ t = burgDualObj M w p}

theorem colMax_pos_of_pos_of_row_pos {M : R → A → ℝ}
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) {p : Simplex R} (hp : p.IsPos) :
    0 < colMax M p := by
  have hsum_pos : 0 < ∑ a : A, matTVec M p a := by
    have hswap := bilinear_swap M (fun _ : A => (1 : ℝ)) p
    have h1 : ∑ a : A, matTVec M p a = ∑ r : R, p r * ∑ a : A, M r a := by
      simpa [matVec] using hswap.symm
    rw [h1]
    exact Finset.sum_pos (fun r _ => mul_pos (hp r) (hrow r)) Finset.univ_nonempty
  have hle : ∑ a : A, matTVec M p a ≤ (Fintype.card A : ℝ) * colMax M p := by
    calc ∑ a : A, matTVec M p a
        ≤ ∑ _a : A, colMax M p := Finset.sum_le_sum fun a _ => le_colMax M p a
      _ = (Fintype.card A : ℝ) * colMax M p := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- **Log-Form Weak Weighted-Lorentzian ≤ `ℓ_∞`–Burg Inequality:**
`∑_r w_r log((Mx)_r) ≤ D_KL(w ‖ p) + log(max_a (Mᵀ p)_a)`. -/
theorem logLorentzian_le_logBurgDual {M : R → A → ℝ}
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a)
    {w p : Simplex R} (hw : w.IsPos) (hp : p.IsPos)
    {x : Simplex A} (hMx : ∀ r : R, 0 < matVec M x r) :
    logLorentzianObj M w x ≤ logBurgDualObj M w p := by
  have hL_pos : 0 < colMax M p := colMax_pos_of_pos_of_row_pos hrow hp
  set Λ : ℝ := colMax M p
  have hstep : ∑ r : R, w r * Real.log ((p r * matVec M x r) / (w r * Λ)) ≤ 0 := by
    calc ∑ r : R, w r * Real.log ((p r * matVec M x r) / (w r * Λ))
        ≤ ∑ r : R, w r * ((p r * matVec M x r) / (w r * Λ) - 1) :=
          Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (mul_pos (hp r) (hMx r))
                (mul_pos (hw r) hL_pos)))
              (w.nonneg r)
      _ = Λ⁻¹ * (∑ r : R, p r * matVec M x r) - 1 := by
          have hterm : ∀ r : R,
              w r * ((p r * matVec M x r) / (w r * Λ) - 1) =
                Λ⁻¹ * (p r * matVec M x r) - w r := fun r => by
            have hwr : w r ≠ 0 := ne_of_gt (hw r)
            have hLne : Λ ≠ 0 := ne_of_gt hL_pos
            field_simp [hwr, hLne]
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, w.sum_eq_one]
      _ = Λ⁻¹ * (∑ a : A, matTVec M p a * x a) - 1 := by rw [bilinear_swap M x p]
      _ ≤ Λ⁻¹ * (∑ a : A, Λ * x a) - 1 := by
          have hsum_le : ∑ a : A, matTVec M p a * x a ≤ ∑ a : A, Λ * x a :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (le_colMax M p a) (x.nonneg a)
          have := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hL_pos))
          linarith
      _ = 0 := by
          rw [← Finset.mul_sum, x.sum_eq_one, mul_one, inv_mul_cancel₀ (ne_of_gt hL_pos), sub_self]
  have hexpand :
      ∑ r : R, w r * Real.log ((p r * matVec M x r) / (w r * Λ)) =
        logLorentzianObj M w x - klDiv w p - Real.log Λ := by
    have hterm : ∀ r : R,
        w r * Real.log ((p r * matVec M x r) / (w r * Λ)) =
          w r * Real.log (matVec M x r) - w r * Real.log (w r / p r) - w r * Real.log Λ := by
      intro r
      have hpne : p r ≠ 0 := ne_of_gt (hp r)
      have hwne : w r ≠ 0 := ne_of_gt (hw r)
      have hMxne : matVec M x r ≠ 0 := ne_of_gt (hMx r)
      have hLne : Λ ≠ 0 := ne_of_gt hL_pos
      rw [Real.log_div (mul_ne_zero hpne hMxne) (mul_ne_zero hwne hLne),
        Real.log_mul hpne hMxne, Real.log_mul hwne hLne, Real.log_div hwne hpne]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, w.sum_eq_one, one_mul]
    rfl
  unfold logBurgDualObj
  linarith

/-- **Exponential-Form Weak Weighted-Lorentzian ≤ `ℓ_∞`–Burg Inequality:**
`∏_r (Mx)_r^{w_r} ≤ exp(D_KL(w ‖ p)) * max_a (Mᵀ p)_a`. -/
theorem lorentzian_le_burgDual {M : R → A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hrow : ∀ r : R, 0 < ∑ a : A, M r a)
    {w p : Simplex R} (hw : w.IsPos) (hp : p.IsPos) (x : Simplex A) :
    lorentzianObj M w x ≤ burgDualObj M w p := by
  have hL_pos : 0 < colMax M p := colMax_pos_of_pos_of_row_pos hrow hp
  by_cases hpos : ∀ r : R, 0 < matVec M x r
  · rw [lorentzianObj_eq_exp_log hpos]
    calc Real.exp (logLorentzianObj M w x)
        ≤ Real.exp (logBurgDualObj M w p) :=
          Real.exp_le_exp.mpr (logLorentzian_le_logBurgDual hrow hw hp hpos)
      _ = burgDualObj M w p := by
          rw [logBurgDualObj, Real.exp_add, Real.exp_log hL_pos, burgDualObj]
  · push Not at hpos
    obtain ⟨r₀, hr₀⟩ := hpos
    have h0 : matVec M x r₀ = 0 := le_antisymm hr₀ (matVec_nonneg hM x.nonneg r₀)
    have hprod0 : lorentzianObj M w x = 0 := by
      unfold lorentzianObj
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      rw [h0, Real.zero_rpow (ne_of_gt (hw r₀))]
    rw [hprod0]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hL_pos)

omit [Nonempty R] in
/-- Attainment of `γ_Lor(M; w)` on the compact simplex `Δ(A)`. -/
theorem exists_lorentzian_eq_gammaLor (M : R → A → ℝ) (w : Simplex R) :
    ∃ x : Simplex A, lorentzianObj M w x = gammaLor M w := by
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_simplexSet A).exists_isMaxOn
    (simplexSet_nonempty A) (continuous_lorentzianObj M w).continuousOn
  let x : Simplex A := Simplex.ofMemSimplexSet hx₀
  have hbdd : BddAbove (Set.range fun x' : Simplex A => lorentzianObj M w x') := by
    refine ⟨lorentzianObj M w x, ?_⟩
    rintro _ ⟨x', rfl⟩
    exact hmax x'.mem_simplexSet
  refine ⟨x, le_antisymm (le_csSup hbdd ⟨x, rfl⟩) ?_⟩
  refine csSup_le ⟨lorentzianObj M w x, ⟨x, rfl⟩⟩ ?_
  rintro _ ⟨x', rfl⟩
  exact hmax x'.mem_simplexSet

omit [Nonempty R] in
theorem lorentzianObj_le_gammaLor (M : R → A → ℝ) (w : Simplex R) (x : Simplex A) :
    lorentzianObj M w x ≤ gammaLor M w := by
  have hbdd : BddAbove (Set.range fun x' : Simplex A => lorentzianObj M w x') := by
    obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_simplexSet A).exists_isMaxOn
      (simplexSet_nonempty A) (continuous_lorentzianObj M w).continuousOn
    refine ⟨lorentzianObj M w (Simplex.ofMemSimplexSet hx₁), ?_⟩
    rintro _ ⟨x', rfl⟩
    exact hmax x'.mem_simplexSet
  exact le_csSup hbdd ⟨x, rfl⟩

/-- Weak minimax bound: `γ_Lor(M; w) ≤ exp(D_KL(w ‖ p)) * max_a (Mᵀ p)_a` for all `p ∈ Δ°(R)`. -/
theorem gammaLor_le_burgDual {M : R → A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hrow : ∀ r : R, 0 < ∑ a : A, M r a)
    {w p : Simplex R} (hw : w.IsPos) (hp : p.IsPos) :
    gammaLor M w ≤ burgDualObj M w p := by
  obtain ⟨x, hx⟩ := exists_lorentzian_eq_gammaLor M w
  rw [← hx]
  exact lorentzian_le_burgDual hM hrow hw hp x

/-- Universal primal lower bound: `vPrimal M ≤ γ_Lor(M; w)` for every `w ∈ Δ(R)`. -/
theorem vPrimal_le_gammaLor {M : R → A → ℝ}
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) (w : Simplex R) :
    vPrimal M ≤ gammaLor M w := by
  have hv_pos : 0 < vPrimal M := vPrimal_pos_of_row_pos hrow
  obtain ⟨x, hx⟩ := exists_rowMin_eq_vPrimal M
  have hMx_ge : ∀ r : R, vPrimal M ≤ matVec M x r := fun r => by
    rw [← hx]; exact rowMin_le M x r
  have hMx_pos : ∀ r : R, 0 < matVec M x r := fun r => lt_of_lt_of_le hv_pos (hMx_ge r)
  have hprod : vPrimal M ≤ lorentzianObj M w x := by
    rw [lorentzianObj_eq_exp_log hMx_pos]
    calc vPrimal M
        = (vPrimal M) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (vPrimal M) ^ (∑ r : R, w r) := by rw [w.sum_eq_one]
      _ = Real.exp (∑ r : R, w r * Real.log (vPrimal M)) := by
          rw [Real.rpow_def_of_pos hv_pos, ← Finset.sum_mul, mul_comm]
      _ ≤ Real.exp (logLorentzianObj M w x) :=
          Real.exp_le_exp.mpr <| Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (Real.log_le_log hv_pos (hMx_ge r)) (w.nonneg r)
  exact le_trans hprod (lorentzianObj_le_gammaLor M w x)

/-- Elementary quadratic lower bound `u - 2 u² ≤ log(1 + u)` for all `u ≥ -1/2`,
used for the derivative-free first-order optimality proof of exact weighted-Lorentzian duality. -/
private theorem sub_two_mul_sq_le_log_one_add {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h1 : Real.log (1 + u)⁻¹ ≤ (1 + u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have h2 : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := by linarith
  have h3 : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
    have hdiff : (1 - (1 + u)⁻¹) - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by
      have hne : 1 + u ≠ 0 := ne_of_gt hpos
      field_simp [hne]
      ring
    have hnn : 0 ≤ u ^ 2 * (1 + 2 * u) / (1 + u) := by
      apply div_nonneg
      · exact mul_nonneg (sq_nonneg u) (by linarith)
      · exact le_of_lt hpos
    linarith
  linarith

/-- **Exact Fixed-`w` Strong Weighted-Lorentzian = `ℓ_∞`–Burg Attainment:**
for every strictly positive polarization `w ∈ Δ°(R)`, there exists an explicit strictly positive
dual `p* ∈ Δ°(R)` achieving `burgDualObj M w p* = gammaLor M w`. -/
theorem exists_burgDual_eq_gammaLor {M : R → A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hrow : ∀ r : R, 0 < ∑ a : A, M r a)
    {w : Simplex R} (hw : w.IsPos) :
    ∃ p : Simplex R, p.IsPos ∧ burgDualObj M w p = gammaLor M w := by
  classical
  obtain ⟨x, hx⟩ := exists_lorentzian_eq_gammaLor M w
  have hgamma_pos : 0 < gammaLor M w :=
    lt_of_lt_of_le (vPrimal_pos_of_row_pos hrow) (vPrimal_le_gammaLor hrow w)
  have hMx_pos : ∀ r : R, 0 < matVec M x r := by
    intro r
    by_contra hle
    have h0 : matVec M x r = 0 := le_antisymm (le_of_not_gt hle) (matVec_nonneg hM x.nonneg r)
    have hprod0 : lorentzianObj M w x = 0 := by
      unfold lorentzianObj
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [h0, Real.zero_rpow (ne_of_gt (hw r))]
    linarith
  -- Construct KKT dual `q_r = w_r / (Mx)_r`, normalized to `p_r = q_r / Z`
  let q : R → ℝ := fun r => w r / matVec M x r
  have hq_pos : ∀ r : R, 0 < q r := fun r => div_pos (hw r) (hMx_pos r)
  set Z : ℝ := ∑ r : R, q r
  have hZ_pos : 0 < Z := Finset.sum_pos (fun r _ => hq_pos r) Finset.univ_nonempty
  -- First-order optimality: `(Mᵀ q)_a ≤ 1` for every column `a ∈ A`
  have hKKT : ∀ a : A, matTVec M q a ≤ 1 := by
    intro a
    let d : R → ℝ := fun r => (M r a - matVec M x r) / matVec M x r
    have hderiv_le : ∑ r : R, w r * d r ≤ 0 := by
      by_contra hpos
      have hpos' : 0 < ∑ r : R, w r * d r := lt_of_not_ge hpos
      set S₁ : ℝ := ∑ r : R, w r * d r
      set S₂ : ℝ := ∑ r : R, w r * (d r) ^ 2
      have hS₂_nn : 0 ≤ S₂ :=
        Finset.sum_nonneg fun r _ => mul_nonneg (w.nonneg r) (sq_nonneg (d r))
      set Dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r : R => |d r|
      have hDmax_nn : 0 ≤ Dmax :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun r : R => |d r|)
          (Finset.mem_univ (Classical.arbitrary R)))
      let lam : ℝ := min (min 1 (1 / (2 * (1 + Dmax)))) (S₁ / (4 * (1 + S₂)))
      have hlam_pos : 0 < lam := by
        apply lt_min
        · apply lt_min zero_lt_one
          exact div_pos zero_lt_one (by linarith)
        · exact div_pos hpos' (by linarith)
      have hlam_le1 : lam ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hlam_leD : lam ≤ 1 / (2 * (1 + Dmax)) := le_trans (min_le_left _ _) (min_le_right _ _)
      have hlam_leS : lam ≤ S₁ / (4 * (1 + S₂)) := min_le_right _ _
      let xlam : Simplex A :=
        Simplex.convexComb lam (le_of_lt hlam_pos) hlam_le1 x (Simplex.dirac a)
      have hstep_pos : ∀ r : R, -(1 / 2 : ℝ) ≤ lam * d r := by
        intro r
        have hle_abs : |d r| ≤ Dmax :=
          Finset.le_sup' (fun r' : R => |d r'|) (Finset.mem_univ r)
        have hmul : lam * (2 * (1 + Dmax)) ≤ 1 :=
          (le_div_iff₀ (by linarith)).mp hlam_leD
        have h1 : lam * |d r| ≤ 1 / 2 := by nlinarith
        have h2 : -|d r| ≤ d r := neg_abs_le (d r)
        nlinarith
      have hMxlam_pos : ∀ r : R, 0 < matVec M xlam r := by
        intro r
        have hrel : matVec M xlam r = matVec M x r * (1 + lam * d r) := by
          rw [matVec_convexComb, matVec_dirac]
          have hne : matVec M x r ≠ 0 := ne_of_gt (hMx_pos r)
          simp only [d]
          field_simp [hne]
          ring
        rw [hrel]
        exact mul_pos (hMx_pos r) (by linarith [hstep_pos r])
      have hlog_le : logLorentzianObj M w xlam ≤ logLorentzianObj M w x := by
        have hexp_le :
            Real.exp (logLorentzianObj M w xlam) ≤ Real.exp (logLorentzianObj M w x) := by
          rw [← lorentzianObj_eq_exp_log hMxlam_pos, ← lorentzianObj_eq_exp_log hMx_pos, hx]
          exact lorentzianObj_le_gammaLor M w xlam
        exact Real.exp_le_exp.mp hexp_le
      have hdiff_le : ∑ r : R, w r * Real.log (1 + lam * d r) ≤ 0 := by
        have heq : ∑ r : R, w r * Real.log (1 + lam * d r) =
            logLorentzianObj M w xlam - logLorentzianObj M w x := by
          simp only [logLorentzianObj, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hrel : matVec M xlam r = matVec M x r * (1 + lam * d r) := by
            rw [matVec_convexComb, matVec_dirac]
            have hne : matVec M x r ≠ 0 := ne_of_gt (hMx_pos r)
            simp only [d]
            field_simp [hne]
            ring
          rw [hrel, Real.log_mul (ne_of_gt (hMx_pos r)) (by linarith [hstep_pos r])]
          ring
        linarith
      have hdiff_ge : lam * S₁ - 2 * lam ^ 2 * S₂ ≤ ∑ r : R, w r * Real.log (1 + lam * d r) := by
        calc lam * S₁ - 2 * lam ^ 2 * S₂
            = ∑ r : R, w r * (lam * d r - 2 * (lam * d r) ^ 2) := by
                simp only [mul_sub, Finset.sum_sub_distrib, S₁, S₂, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun r _ => by ring
          _ ≤ ∑ r : R, w r * Real.log (1 + lam * d r) :=
              Finset.sum_le_sum fun r _ =>
                mul_le_mul_of_nonneg_left (sub_two_mul_sq_le_log_one_add (hstep_pos r)) (w.nonneg r)
      have hquad_pos : 0 < lam * S₁ - 2 * lam ^ 2 * S₂ := by
        have h1 : lam * (4 * (1 + S₂)) ≤ S₁ := (le_div_iff₀ (by linarith)).mp hlam_leS
        nlinarith
      linarith
    have hsplit : ∑ r : R, w r * d r = matTVec M q a - 1 := by
      have hterm : ∀ r : R, w r * d r = M r a * q r - w r := fun r => by
        have hne : matVec M x r ≠ 0 := ne_of_gt (hMx_pos r)
        simp only [d, q]
        field_simp [hne]
      simp_rw [hterm, Finset.sum_sub_distrib, w.sum_eq_one]
      rfl
    linarith
  let p : Simplex R :=
    { toFun := fun r => q r / Z
      nonneg := fun r => div_nonneg (le_of_lt (hq_pos r)) (le_of_lt hZ_pos)
      sum_eq_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos) }
  have hp_pos : p.IsPos := fun r => div_pos (hq_pos r) hZ_pos
  have hcol_le : colMax M p ≤ Z⁻¹ := by
    rw [colMax_le_iff]
    intro a
    have hmat : matTVec M p a = Z⁻¹ * matTVec M q a := by
      simp only [matTVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by
        change M r a * (q r / Z) = Z⁻¹ * (M r a * q r)
        ring
    rw [hmat]
    calc Z⁻¹ * matTVec M q a ≤ Z⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (hKKT a) (inv_nonneg.mpr (le_of_lt hZ_pos))
      _ = Z⁻¹ := mul_one _
  have hkl : klDiv w p = Real.log Z + logLorentzianObj M w x := by
    have hterm : ∀ r : R, w r * Real.log (w r / p r) =
        w r * Real.log Z + w r * Real.log (matVec M x r) := fun r => by
      have hratio : w r / p r = Z * matVec M x r := by
        change w r / ((w r / matVec M x r) / Z) = Z * matVec M x r
        have hwne : w r ≠ 0 := ne_of_gt (hw r)
        have hMxne : matVec M x r ≠ 0 := ne_of_gt (hMx_pos r)
        have hZne : Z ≠ 0 := ne_of_gt hZ_pos
        field_simp [hwne, hMxne, hZne]
      rw [hratio, Real.log_mul (ne_of_gt hZ_pos) (ne_of_gt (hMx_pos r)), mul_add]
    simp only [klDiv, hterm, Finset.sum_add_distrib, ← Finset.sum_mul, w.sum_eq_one, one_mul,
      logLorentzianObj]
  have hburg_le : burgDualObj M w p ≤ gammaLor M w := by
    rw [burgDualObj, hkl, Real.exp_add, Real.exp_log hZ_pos, ← lorentzianObj_eq_exp_log hMx_pos, hx]
    calc Z * gammaLor M w * colMax M p
        ≤ Z * gammaLor M w * Z⁻¹ :=
          mul_le_mul_of_nonneg_left hcol_le (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hgamma_pos))
      _ = gammaLor M w := by
          rw [mul_comm Z (gammaLor M w), mul_assoc, mul_inv_cancel₀ (ne_of_gt hZ_pos), mul_one]
  exact ⟨p, hp_pos, le_antisymm hburg_le (gammaLor_le_burgDual hM hrow hw hp_pos)⟩

/-- **Universal Weighted-Lorentzian = `ℓ_∞`–Burg Minimax Theorem:**
for every nonnegative matrix `M` with no zero rows and every `w ∈ Δ°(R)`,
`γ_Lor(M; w) = inf_{p ∈ Δ°(R)} exp(D_KL(w ‖ p)) * max_a (Mᵀ p)_a`. -/
theorem weighted_lorentzian_burg_minimax {M : R → A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hrow : ∀ r : R, 0 < ∑ a : A, M r a)
    {w : Simplex R} (hw : w.IsPos) :
    gammaLor M w = burgDualInf M w := by
  obtain ⟨p, hp, hpeq⟩ := exists_burgDual_eq_gammaLor hM hrow hw
  have hlb : ∀ t ∈ {t : ℝ | ∃ p' : Simplex R, p'.IsPos ∧ t = burgDualObj M w p'},
      gammaLor M w ≤ t := by
    rintro t ⟨p', hp', rfl⟩
    exact gammaLor_le_burgDual hM hrow hw hp'
  apply le_antisymm
  · exact le_csInf ⟨burgDualObj M w p, ⟨p, hp, rfl⟩⟩ hlb
  · rw [← hpeq]
    exact csInf_le ⟨gammaLor M w, hlb⟩ ⟨p, hp, rfl⟩

/-- **Exact Attainment at a Strictly Positive Optimal Dual:**
whenever `p* ∈ Δ°(R)` is dual-optimal (`colMax M p* = vDual M`), setting `w = p*` attains
`γ_Lor(M; p*) = vDual M = vPrimal M = burgDualObj M p* p*` with zero duality gap. -/
theorem gammaLor_eq_vDual_of_pos_optimal {M : R → A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hrow : ∀ r : R, 0 < ∑ a : A, M r a)
    {p : Simplex R} (hp : p.IsPos) (hopt : colMax M p = vDual M) :
    gammaLor M p = vDual M ∧ burgDualObj M p p = vDual M := by
  have hburg : burgDualObj M p p = vDual M := by
    rw [burgDualObj, klDiv_self, Real.exp_zero, one_mul, hopt]
  have hle : gammaLor M p ≤ vDual M := by
    rw [← hburg]
    exact gammaLor_le_burgDual hM hrow hp hp
  have hge : vDual M ≤ gammaLor M p := by
    rw [← vonNeumann_minimax M]
    exact vPrimal_le_gammaLor hrow p
  exact ⟨le_antisymm hle hge, hburg⟩

/-- **Zero Global Duality Gap over `Δ°(R)`:**
`inf_{w ∈ Δ°(R)} γ_Lor(M; w) = vPrimal M` unconditionally for every nonnegative `M` with no zero
rows (even when every optimal dual lies on the boundary `∂Δ(R)`). -/
theorem iInf_gammaLor_eq_vPrimal {M : R → A → ℝ}
    (hM : ∀ r a, 0 ≤ M r a) (hrow : ∀ r : R, 0 < ∑ a : A, M r a) :
    sInf {t : ℝ | ∃ w : Simplex R, w.IsPos ∧ t = gammaLor M w} = vPrimal M := by
  have hlb : ∀ t ∈ {t : ℝ | ∃ w : Simplex R, w.IsPos ∧ t = gammaLor M w}, vPrimal M ≤ t := by
    rintro t ⟨w, _, rfl⟩
    exact vPrimal_le_gammaLor hrow w
  have hne : {t : ℝ | ∃ w : Simplex R, w.IsPos ∧ t = gammaLor M w}.Nonempty :=
    ⟨gammaLor M Simplex.uniform, ⟨Simplex.uniform, Simplex.uniform_isPos, rfl⟩⟩
  apply le_antisymm
  · by_contra hlt
    have hlt' : vPrimal M < sInf {t : ℝ | ∃ w : Simplex R, w.IsPos ∧ t = gammaLor M w} :=
      lt_of_not_ge hlt
    set δ : ℝ := sInf {t : ℝ | ∃ w : Simplex R, w.IsPos ∧ t = gammaLor M w} - vPrimal M
    have hδ_pos : 0 < δ := by linarith
    obtain ⟨p₀, hp₀⟩ := exists_colMax_eq_vDual M
    have hcol_p0 : colMax M p₀ = vPrimal M := by rw [hp₀, vonNeumann_minimax M]
    set C : ℝ := max 1 (colMax M Simplex.uniform - vPrimal M)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    let eps : ℝ := min (1 / 2) (δ / (2 * C))
    have heps_pos : 0 < eps := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
    have heps_le1 : eps ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    let w : Simplex R := Simplex.convexComb eps (le_of_lt heps_pos) heps_le1 p₀ Simplex.uniform
    have hw_pos : w.IsPos :=
      Simplex.convexComb_isPos_of_pos heps_pos heps_le1 p₀ Simplex.uniform_isPos
    have hcol_w : colMax M w ≤ (1 - eps) * vPrimal M + eps * colMax M Simplex.uniform := by
      rw [colMax_le_iff]
      intro a
      rw [matTVec_convexComb]
      have h1 : matTVec M p₀ a ≤ vPrimal M := by rw [← hcol_p0]; exact le_colMax M p₀ a
      have h2 : matTVec M Simplex.uniform a ≤ colMax M Simplex.uniform :=
        le_colMax M Simplex.uniform a
      have h1e : 0 ≤ 1 - eps := sub_nonneg.mpr heps_le1
      nlinarith
    have hgam_le : gammaLor M w ≤ colMax M w := by
      have h := gammaLor_le_burgDual hM hrow hw_pos hw_pos
      simpa [burgDualObj, klDiv_self] using h
    have hinf_le : sInf {t : ℝ | ∃ w' : Simplex R, w'.IsPos ∧ t = gammaLor M w'} ≤
        gammaLor M w :=
      csInf_le ⟨vPrimal M, hlb⟩ ⟨w, hw_pos, rfl⟩
    have hepsC : eps * C ≤ δ / 2 := by
      have hle : eps ≤ δ / (2 * C) := min_le_right _ _
      have := (le_div_iff₀ (by linarith)).mp hle
      linarith
    have hdiff_le : colMax M Simplex.uniform - vPrimal M ≤ C := le_max_right 1 _
    have hbound : (1 - eps) * vPrimal M + eps * colMax M Simplex.uniform ≤ vPrimal M + δ / 2 := by
      nlinarith
    linarith
  · exact le_csInf hne hlb

/-! #### Generalized Burg–Thompson Projective Packing Operator -/

/-- Row-local maximum column load `Λ̄_r^M(p) = max_{a : M r a > 0} (Mᵀ p)_a`. -/
noncomputable def burgRowMax (M : R → A → ℝ) (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) (p : R → ℝ) (r : R) : ℝ :=
  open Classical in
  (Finset.univ.filter fun a : A => 0 < M r a).sup'
    (by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∑ a : A, M r a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hnot : a ∉ Finset.univ.filter (fun a' : A => 0 < M r a') := by simp [hempty]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hM r a)
      linarith [hrow r])
    (matTVec M p)

/-- Generalized Burg–Thompson projective packing operator `B_M(p)_r = p_r / Λ̄_r^M(p)`. -/
noncomputable def burgOp (M : R → A → ℝ) (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) (p : R → ℝ) (r : R) : ℝ :=
  p r / burgRowMax M hM hrow p r

omit [Nonempty R] [Nonempty A] in
theorem matTVec_le_burgRowMax {M : R → A → ℝ} (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) (p : R → ℝ) {r : R} {a : A} (hpos : 0 < M r a) :
    matTVec M p a ≤ burgRowMax M hM hrow p r := by
  classical
  unfold burgRowMax
  exact Finset.le_sup' (matTVec M p) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩)

omit [Nonempty R] [Nonempty A] in
theorem burgRowMax_pos {M : R → A → ℝ} (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) {p : R → ℝ} (hp : ∀ r, 0 < p r) (r : R) :
    0 < burgRowMax M hM hrow p r := by
  have hex : ∃ a : A, 0 < M r a := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ a : A, M r a = 0 :=
      Finset.sum_eq_zero fun a _ => le_antisymm (hnone a) (hM r a)
    linarith [hrow r]
  obtain ⟨a, ha⟩ := hex
  have hmat_pos : 0 < matTVec M p a :=
    Finset.sum_pos' (fun r' _ => mul_nonneg (hM r' a) (le_of_lt (hp r')))
      ⟨r, Finset.mem_univ r, mul_pos ha (hp r)⟩
  exact lt_of_lt_of_le hmat_pos (matTVec_le_burgRowMax hM hrow p ha)

omit [Nonempty R] [Nonempty A] in
theorem burgOp_pos {M : R → A → ℝ} (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) {p : R → ℝ} (hp : ∀ r, 0 < p r) (r : R) :
    0 < burgOp M hM hrow p r :=
  div_pos (hp r) (burgRowMax_pos hM hrow hp r)

omit [Nonempty R] [Nonempty A] in
/-- **Universal Packing Feasibility of `B_M(p)`:**
for every strictly positive seed `p > 0`, `Mᵀ B_M(p) ≤ 1`. -/
theorem burgOp_isPack {M : R → A → ℝ} (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) {p : R → ℝ} (hp : ∀ r, 0 < p r) :
    IsPack M (burgOp M hM hrow p) := by
  refine ⟨fun r => le_of_lt (burgOp_pos hM hrow hp r), fun a => ?_⟩
  by_cases hcol0 : matTVec M p a = 0
  · have hzero : ∀ r : R, M r a = 0 := fun r => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun r' _ => mul_nonneg (hM r' a) (le_of_lt (hp r')))).mp hcol0 r (Finset.mem_univ r)
      rcases mul_eq_zero.mp hterm with h0 | hp0
      · exact h0
      · linarith [hp r]
    have hmat0 : matTVec M (burgOp M hM hrow p) a = 0 := by
      simp [matTVec, hzero]
    linarith
  · have hcol_pos : 0 < matTVec M p a :=
      lt_of_le_of_ne (matTVec_nonneg hM (fun r => le_of_lt (hp r)) a) (Ne.symm hcol0)
    have hterm_le : ∀ r : R, M r a * burgOp M hM hrow p r ≤ M r a * p r / matTVec M p a := by
      intro r
      by_cases hM0 : M r a = 0
      · simp [hM0]
      · have hMpos : 0 < M r a := lt_of_le_of_ne (hM r a) (Ne.symm hM0)
        have hle := matTVec_le_burgRowMax hM hrow p hMpos
        unfold burgOp
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hMpos) (le_of_lt (hp r)))
          hcol_pos hle
    calc matTVec M (burgOp M hM hrow p) a
        ≤ ∑ r : R, M r a * p r / matTVec M p a := Finset.sum_le_sum fun r _ => hterm_le r
      _ = matTVec M p a / matTVec M p a := by rw [← Finset.sum_div]; rfl
      _ = 1 := div_self (ne_of_gt hcol_pos)

omit [Nonempty R] [Nonempty A] in
/-- **Entrywise Monotone Ascent of the Burg–Thompson Projective Packing Operator:**
`B_M(p) ≤ B_M(B_M(p))` entrywise for every `p > 0`. -/
theorem burgOp_le_burgOp_sq {M : R → A → ℝ} (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) {p : R → ℝ} (hp : ∀ r, 0 < p r) (r : R) :
    burgOp M hM hrow p r ≤ burgOp M hM hrow (burgOp M hM hrow p) r := by
  classical
  have hpack := burgOp_isPack hM hrow hp
  have hden_le : burgRowMax M hM hrow (burgOp M hM hrow p) r ≤ 1 := by
    unfold burgRowMax
    rw [Finset.sup'_le_iff]
    intro a _
    exact hpack.2 a
  have hden_pos : 0 < burgRowMax M hM hrow (burgOp M hM hrow p) r :=
    burgRowMax_pos hM hrow (burgOp_pos hM hrow hp) r
  have hnum_pos : 0 < burgOp M hM hrow p r := burgOp_pos hM hrow hp r
  change burgOp M hM hrow p r ≤
    burgOp M hM hrow p r / burgRowMax M hM hrow (burgOp M hM hrow p) r
  exact (le_div_iff₀ hden_pos).mpr (by nlinarith)

/-- **Universal Soundness of the Burg–Thompson Projective Packing Operator:**
`vPrimal M ≤ (∑ r, B_M(p)_r)⁻¹` for every strictly positive seed `p > 0`. -/
theorem vPrimal_le_inv_sum_burgOp {M : R → A → ℝ} (hM : ∀ r a, 0 ≤ M r a)
    (hrow : ∀ r : R, 0 < ∑ a : A, M r a) {p : R → ℝ} (hp : ∀ r, 0 < p r) :
    vPrimal M ≤ (∑ r : R, burgOp M hM hrow p r)⁻¹ := by
  have hv_pos : 0 < vPrimal M := vPrimal_pos_of_row_pos hrow
  have hS_pos : 0 < ∑ r : R, burgOp M hM hrow p r :=
    Finset.sum_pos (fun r _ => burgOp_pos hM hrow hp r) Finset.univ_nonempty
  have hpack := burgOp_isPack hM hrow hp
  have hle_nu : ∑ r : R, burgOp M hM hrow p r ≤ nuStar M := by
    have hbdd : BddAbove {s : ℝ | ∃ y : R → ℝ, IsPack M y ∧ s = ∑ r : R, y r} := by
      refine ⟨(vDual M)⁻¹, ?_⟩
      rintro s ⟨y, hy, rfl⟩
      rw [← nuStar_eq_inv_vDual hrow]
      obtain ⟨x₀, hx₀⟩ := exists_rowMin_eq_vPrimal M
      have hcov : IsCover M (fun a => (vPrimal M)⁻¹ * x₀ a) := by
        refine ⟨fun a => mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (x₀.nonneg a), fun r => ?_⟩
        rw [matVec_smul]
        have hle : vPrimal M ≤ matVec M x₀ r := by rw [← hx₀]; exact rowMin_le M x₀ r
        calc (1 : ℝ) = (vPrimal M)⁻¹ * vPrimal M := (inv_mul_cancel₀ (ne_of_gt hv_pos)).symm
          _ ≤ (vPrimal M)⁻¹ * matVec M x₀ r :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hv_pos))
      have hweak := weak_packing_covering_duality hcov hy
      have hsum : ∑ a : A, (vPrimal M)⁻¹ * x₀ a = (vPrimal M)⁻¹ := by
        rw [← Finset.mul_sum, x₀.sum_eq_one, mul_one]
      rw [nuStar_eq_inv_vDual hrow, ← vonNeumann_minimax M]
      linarith
    exact le_csSup hbdd ⟨burgOp M hM hrow p, hpack, rfl⟩
  rw [nuStar_eq_inv_vDual hrow, ← vonNeumann_minimax M] at hle_nu
  have hmul : (∑ r : R, burgOp M hM hrow p r) * vPrimal M ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hle_nu (le_of_lt hv_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt hv_pos)] at this
  rw [← one_div, le_div_iff₀ hS_pos]
  linarith

end WeightedLorentzianBurg

/-! ### Section 7: Finite-Group Equivariant Minimax Averaging & Transitive-Action Collapse -/

section EquivariantMinimax

variable {G R A : Type*} [Group G] [Fintype G] [Fintype R] [Fintype A]

/-- Orbit-averaged simplex distribution `(1 / |G|) ∑_{g : G} x(g⁻¹ • a)` for a finite group `G`
acting on a finite type `α`. -/
noncomputable def Simplex.orbitAvg {α : Type*} [Fintype α] [MulAction G α]
    (x : Simplex α) : Simplex α where
  toFun a := (Fintype.card G : ℝ)⁻¹ * ∑ g : G, x (g⁻¹ • a)
  nonneg a := mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => x.nonneg (g⁻¹ • a))
  sum_eq_one := by
    have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ g : G, ∑ a : α, x (g⁻¹ • a) = 1 := fun g => by
      have hcomp := Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun a : α => x a)
      simpa [MulAction.toPerm_apply, x.sum_eq_one] using hcomp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt hGpos)

@[simp]
theorem Simplex.orbitAvg_apply {α : Type*} [Fintype α] [MulAction G α]
    (x : Simplex α) (a : α) :
    Simplex.orbitAvg (G := G) x a = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, x (g⁻¹ • a) :=
  rfl

/-- Orbit-averaged distributions are `G`-invariant. -/
theorem Simplex.orbitAvg_invariant {α : Type*} [Fintype α] [MulAction G α]
    (x : Simplex α) (h : G) (a : α) :
    Simplex.orbitAvg (G := G) x (h • a) = Simplex.orbitAvg (G := G) x a := by
  simp only [Simplex.orbitAvg_apply]
  congr 1
  have heq : ∀ g : G, x (g⁻¹ • (h • a)) = x ((h⁻¹ * g)⁻¹ • a) := fun g => by
    rw [smul_smul, mul_inv_rev, inv_inv]
  simp_rw [heq]
  exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g : G => x (g⁻¹ • a))

omit [Fintype G] in
/-- Any `G`-invariant simplex distribution under a transitive `G`-action is `Simplex.uniform`. -/
theorem Simplex.eq_uniform_of_invariant_of_transitive {α : Type*} [Fintype α] [Nonempty α]
    [MulAction G α] (htrans : ∀ a₁ a₂ : α, ∃ g : G, g • a₁ = a₂)
    {x : Simplex α} (hinv : ∀ g : G, ∀ a : α, x (g • a) = x a) :
    x = Simplex.uniform := by
  ext a
  have hconst : ∀ b : α, x b = x a := fun b => by
    obtain ⟨g, rfl⟩ := htrans a b
    exact hinv g a
  have hsum : (Fintype.card α : ℝ) * x a = 1 := by
    have h1 : ∑ b : α, x b = ∑ _b : α, x a := Finset.sum_congr rfl fun b _ => hconst b
    rw [x.sum_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact h1.symm
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Simplex.uniform_apply]
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-- Under a transitive `G`-action, orbit-averaging any distribution produces `Simplex.uniform`. -/
theorem Simplex.orbitAvg_eq_uniform_of_transitive {α : Type*} [Fintype α] [Nonempty α]
    [MulAction G α] (htrans : ∀ a₁ a₂ : α, ∃ g : G, g • a₁ = a₂) (x : Simplex α) :
    Simplex.orbitAvg (G := G) x = Simplex.uniform :=
  Simplex.eq_uniform_of_invariant_of_transitive (G := G) htrans
    (Simplex.orbitAvg_invariant (G := G) x)

/-- Orbit-averaging a nonnegative vector `f : α → ℝ` preserves its total sum. -/
theorem sum_orbitAvg_fun {α : Type*} [Fintype α] [MulAction G α] (f : α → ℝ) :
    ∑ a : α, ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, f (g⁻¹ • a)) = ∑ a : α, f a := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ g : G, ∑ a : α, f (g⁻¹ • a) = ∑ a : α, f a := fun g =>
    Equiv.sum_comp (MulAction.toPerm g⁻¹) f
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hGpos), one_mul]

omit [Fintype R] in
/-- **Equivariant Matrix–Vector Averaging Identity:**
for a `G`-equivariant payoff matrix `M (g • r) (g • a) = M r a`,
`(M (orbitAvg x))_r = (1 / |G|) ∑_{g : G} (M x)_{g⁻¹ • r}`. -/
theorem matVec_orbitAvg [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (x : Simplex A) (r : R) :
    matVec M (Simplex.orbitAvg (G := G) x) r =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matVec M x (g⁻¹ • r) := by
  simp only [matVec, Simplex.orbitAvg_apply]
  have hpull : ∑ a : A, M r a * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, x (g⁻¹ • a)) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ a : A, M r a * x (g⁻¹ • a) := by
    rw [Finset.mul_sum]
    conv_rhs => arg 2; ext g; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, mul_comm (M r a), mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [hpull]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have hcomp := Equiv.sum_comp (MulAction.toPerm g) (fun a : A => M r a * x (g⁻¹ • a))
  rw [← hcomp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [MulAction.toPerm_apply, inv_smul_smul]
  have hM : M r (g • a) = M (g⁻¹ • r) a := by
    have h1 := hEq g (g⁻¹ • r) a
    simpa [smul_inv_smul] using h1
  rw [hM]

omit [Fintype A] in
/-- **Equivariant Transpose Matrix–Vector Averaging Identity:**
`(Mᵀ (orbitAvg y))_a = (1 / |G|) ∑_{g : G} (Mᵀ y)_{g⁻¹ • a}`. -/
theorem matTVec_orbitAvg [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (y : Simplex R) (a : A) :
    matTVec M (Simplex.orbitAvg (G := G) y) a =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matTVec M y (g⁻¹ • a) := by
  simp only [matTVec, Simplex.orbitAvg_apply]
  have hpull : ∑ r : R, M r a * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, y (g⁻¹ • r)) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ r : R, M r a * y (g⁻¹ • r) := by
    rw [Finset.mul_sum]
    conv_rhs => arg 2; ext g; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, mul_comm (M r a), mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [hpull]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  have hcomp := Equiv.sum_comp (MulAction.toPerm g) (fun r : R => M r a * y (g⁻¹ • r))
  rw [← hcomp]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [MulAction.toPerm_apply, inv_smul_smul]
  have hM : M (g • r) a = M r (g⁻¹ • a) := by
    have h1 := hEq g r (g⁻¹ • a)
    simpa [smul_inv_smul] using h1
  rw [hM]

omit [Fintype R] in
/-- Orbit-averaging preserves fractional covering feasibility and exact total mass. -/
theorem isCover_orbitAvg [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    {x : A → ℝ} (hx : IsCover M x) :
    let xbar : A → ℝ := fun a => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, x (g⁻¹ • a)
    IsCover M xbar ∧ (∀ g : G, ∀ a : A, xbar (g • a) = xbar a) ∧ ∑ a : A, xbar a = ∑ a : A, x a := by
  intro xbar
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmv : ∀ r : R, matVec M xbar r = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matVec M x (g⁻¹ • r) := by
    intro r
    simp only [matVec, xbar]
    have hpull : ∑ a : A, M r a * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, x (g⁻¹ • a)) =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ a : A, M r a * x (g⁻¹ • a) := by
      rw [Finset.mul_sum]
      conv_rhs => arg 2; ext g; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, mul_comm (M r a), mul_assoc, Finset.mul_sum, Finset.mul_sum]
    rw [hpull]; congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Equiv.sum_comp (MulAction.toPerm g) (fun a : A => M r a * x (g⁻¹ • a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [MulAction.toPerm_apply, inv_smul_smul]
    have hM : M r (g • a) = M (g⁻¹ • r) a := by simpa [smul_inv_smul] using hEq g (g⁻¹ • r) a
    rw [hM]
  refine ⟨⟨fun a => mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hx.1 _), fun r => ?_⟩,
    fun h a => ?_, sum_orbitAvg_fun (G := G) x⟩
  · rw [hmv r]
    calc (1 : ℝ) = (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (ne_of_gt hGpos)]
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matVec M x (g⁻¹ • r) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hx.2 _) (by positivity)
  · simp only [xbar]; congr 1
    have heq : ∀ g : G, x (g⁻¹ • (h • a)) = x ((h⁻¹ * g)⁻¹ • a) := fun g => by
      rw [smul_smul, mul_inv_rev, inv_inv]
    simp_rw [heq]
    exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g : G => x (g⁻¹ • a))

omit [Fintype A] in
/-- Orbit-averaging preserves fractional packing feasibility and exact total mass. -/
theorem isPack_orbitAvg [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    {y : R → ℝ} (hy : IsPack M y) :
    let ybar : R → ℝ := fun r => (Fintype.card G : ℝ)⁻¹ * ∑ g : G, y (g⁻¹ • r)
    IsPack M ybar ∧ (∀ g : G, ∀ r : R, ybar (g • r) = ybar r) ∧ ∑ r : R, ybar r = ∑ r : R, y r := by
  intro ybar
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmv : ∀ a : A, matTVec M ybar a = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matTVec M y (g⁻¹ • a) := by
    intro a
    simp only [matTVec, ybar]
    have hpull : ∑ r : R, M r a * ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, y (g⁻¹ • r)) =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ∑ r : R, M r a * y (g⁻¹ • r) := by
      rw [Finset.mul_sum]
      conv_rhs => arg 2; ext g; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, mul_comm (M r a), mul_assoc, Finset.mul_sum, Finset.mul_sum]
    rw [hpull]; congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Equiv.sum_comp (MulAction.toPerm g) (fun r : R => M r a * y (g⁻¹ • r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [MulAction.toPerm_apply, inv_smul_smul]
    have hM : M (g • r) a = M r (g⁻¹ • a) := by simpa [smul_inv_smul] using hEq g r (g⁻¹ • a)
    rw [hM]
  refine ⟨⟨fun r => mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => hy.1 _), fun a => ?_⟩,
    fun h r => ?_, sum_orbitAvg_fun (G := G) y⟩
  · rw [hmv a]
    calc (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matTVec M y (g⁻¹ • a)
        ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hy.2 _) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (ne_of_gt hGpos)]
  · simp only [ybar]; congr 1
    have heq : ∀ g : G, y (g⁻¹ • (h • r)) = y ((h⁻¹ * g)⁻¹ • r) := fun g => by
      rw [smul_smul, mul_inv_rev, inv_inv]
    simp_rw [heq]
    exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g : G => y (g⁻¹ • r))

/-- Orbit-averaging does not decrease the primal objective `rowMin M`. -/
theorem rowMin_le_rowMin_orbitAvg [Nonempty R] [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (x : Simplex A) :
    rowMin M x ≤ rowMin M (Simplex.orbitAvg (G := G) x) := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_rowMin_iff]
  intro r
  rw [matVec_orbitAvg (G := G) hEq x r]
  calc rowMin M x
      = (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, rowMin M x := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hGpos), one_mul]
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matVec M x (g⁻¹ • r) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => rowMin_le M x _) (by positivity)

/-- Orbit-averaging does not increase the dual objective `colMax M`. -/
theorem colMax_orbitAvg_le_colMax [Nonempty A] [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (y : Simplex R) :
    colMax M (Simplex.orbitAvg (G := G) y) ≤ colMax M y := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [colMax_le_iff]
  intro a
  rw [matTVec_orbitAvg (G := G) hEq y a]
  calc (Fintype.card G : ℝ)⁻¹ * ∑ g : G, matTVec M y (g⁻¹ • a)
      ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _g : G, colMax M y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => le_colMax M y _) (by positivity)
    _ = colMax M y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (ne_of_gt hGpos), one_mul]

/-- **Finite-Group Equivariant Minimax Theorem:**
every `G`-equivariant finite game admits a pair `(x*, y*)` of `G`-invariant primal and dual optimal
strategies achieving `rowMin M x* = vPrimal M = vDual M = colMax M y*`. -/
theorem exists_invariant_saddle_point [Nonempty R] [Nonempty A] [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a) :
    ∃ (x : Simplex A) (y : Simplex R),
      (∀ g : G, ∀ a : A, x (g • a) = x a) ∧
      (∀ g : G, ∀ r : R, y (g • r) = y r) ∧
      rowMin M x = vPrimal M ∧ colMax M y = vDual M ∧ rowMin M x = colMax M y := by
  obtain ⟨x₀, hx₀⟩ := exists_rowMin_eq_vPrimal M
  obtain ⟨y₀, hy₀⟩ := exists_colMax_eq_vDual M
  let x := Simplex.orbitAvg (G := G) x₀
  let y := Simplex.orbitAvg (G := G) y₀
  have hx_ge : vPrimal M ≤ rowMin M x := hx₀ ▸ rowMin_le_rowMin_orbitAvg (G := G) hEq x₀
  have hx_le : rowMin M x ≤ vPrimal M := rowMin_le_vPrimal M x
  have hy_le : colMax M y ≤ vDual M := hy₀ ▸ colMax_orbitAvg_le_colMax (G := G) hEq y₀
  have hy_ge : vDual M ≤ colMax M y := vDual_le_colMax M y
  have hx_eq : rowMin M x = vPrimal M := le_antisymm hx_le hx_ge
  have hy_eq : colMax M y = vDual M := le_antisymm hy_le hy_ge
  exact ⟨x, y, Simplex.orbitAvg_invariant (G := G) x₀, Simplex.orbitAvg_invariant (G := G) y₀,
    hx_eq, hy_eq, by rw [hx_eq, hy_eq, vonNeumann_minimax M]⟩

/-- Under a transitive `G`-action on rows `R`, orbit-averaging any primal strategy `x` produces a
constant row payoff equal to the row mean `(1 / |R|) ∑_{r' : R} (Mx)_{r'}` on every row `r`. -/
theorem matVec_orbitAvg_eq_rowMean_of_transitive [Nonempty R] [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (htrans : ∀ r₁ r₂ : R, ∃ g : G, g • r₁ = r₂) (x : Simplex A) (r : R) :
    matVec M (Simplex.orbitAvg (G := G) x) r =
      (Fintype.card R : ℝ)⁻¹ * ∑ r' : R, matVec M x r' := by
  have hRpos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : ∀ h : G, ∀ r' : R,
      matVec M (Simplex.orbitAvg (G := G) x) (h • r') =
        matVec M (Simplex.orbitAvg (G := G) x) r' := by
    intro h r'
    rw [matVec_orbitAvg (G := G) hEq x (h • r'), matVec_orbitAvg (G := G) hEq x r']
    congr 1
    have heq : ∀ g : G, matVec M x (g⁻¹ • (h • r')) = matVec M x ((h⁻¹ * g)⁻¹ • r') := fun g => by
      rw [smul_smul, mul_inv_rev, inv_inv]
    simp_rw [heq]
    exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) (fun g : G => matVec M x (g⁻¹ • r'))
  have hconst : ∀ r' : R,
      matVec M (Simplex.orbitAvg (G := G) x) r' = matVec M (Simplex.orbitAvg (G := G) x) r := by
    intro r'
    obtain ⟨g, rfl⟩ := htrans r r'
    exact hinv g r
  have hsum : ∑ r' : R, matVec M (Simplex.orbitAvg (G := G) x) r' =
      ∑ r' : R, matVec M x r' := by
    simp_rw [matVec_orbitAvg (G := G) hEq x]
    exact sum_orbitAvg_fun (G := G) (matVec M x)
  have hconst_sum : ∑ r' : R, matVec M (Simplex.orbitAvg (G := G) x) r' =
      (Fintype.card R : ℝ) * matVec M (Simplex.orbitAvg (G := G) x) r := by
    rw [Finset.sum_congr rfl fun r' _ => hconst r', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum, hconst_sum, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hRpos), one_mul]

/-- **Transitive-Action Equivariant Minimax Theorem (Row-Transitive Form):**
if a finite group `G` acts transitively on rows `R` and equivariantly on `(R, A, M)`, then:
1. the uniform dual `Simplex.uniform : Simplex R` is dual-optimal (`vPrimal M = vDual M = colMax M uniform`),
2. the minimax value equals the maximum column mean `max_{a : A} (1 / |R|) ∑_{r : R} M r a`, and
3. orbit-averaging any maximizing pure column `a₀` gives an explicit `G`-invariant primal optimizer
   attaining that exact constant value on every row `r`. -/
theorem transitive_equivariant_minimax [Nonempty R] [Nonempty A] [DecidableEq A]
    [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (htrans : ∀ r₁ r₂ : R, ∃ g : G, g • r₁ = r₂) :
    vPrimal M = colMax M Simplex.uniform ∧
    vPrimal M = Finset.univ.sup' Finset.univ_nonempty
      (fun a : A => (Fintype.card R : ℝ)⁻¹ * ∑ r : R, M r a) ∧
    ∃ a₀ : A, ∀ r : R,
      matVec M (Simplex.orbitAvg (G := G) (Simplex.dirac a₀)) r = vPrimal M := by
  obtain ⟨x, y, _, hy_inv, hx_opt, hy_opt, hxy⟩ := exists_invariant_saddle_point (G := G) hEq
  have hy_unif : y = Simplex.uniform :=
    Simplex.eq_uniform_of_invariant_of_transitive (G := G) htrans hy_inv
  have hv_unif : vPrimal M = colMax M Simplex.uniform := by
    rw [← hx_opt, hxy, hy_unif]
  have hcol_unif : ∀ a : A, matTVec M Simplex.uniform a =
      (Fintype.card R : ℝ)⁻¹ * ∑ r : R, M r a := fun a => by
    simp only [matTVec, Simplex.uniform_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hsup_eq : colMax M Simplex.uniform =
      Finset.univ.sup' Finset.univ_nonempty
        (fun a : A => (Fintype.card R : ℝ)⁻¹ * ∑ r : R, M r a) := by
    unfold colMax
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun a _ => hcol_unif a
  obtain ⟨a₀, ha₀⟩ := exists_colMax_eq M Simplex.uniform
  refine ⟨hv_unif, hv_unif.trans hsup_eq, a₀, fun r => ?_⟩
  rw [matVec_orbitAvg_eq_rowMean_of_transitive (G := G) hEq htrans (Simplex.dirac a₀) r]
  have hdir : ∑ r' : R, matVec M (Simplex.dirac a₀) r' = ∑ r' : R, M r' a₀ :=
    Finset.sum_congr rfl fun r' _ => matVec_dirac M a₀ r'
  rw [hdir, ← hcol_unif a₀, ha₀, hv_unif]

/-- Single-column orbit-averaging lower bound under a transitive row action:
for any column `a₀ : A`, `orbitAvg (dirac a₀)` achieves exact constant payoff
`(1 / |R|) ∑_r M r a₀` on every row, certifying `(1 / |R|) ∑_r M r a₀ ≤ vPrimal M`. -/
theorem colMean_le_vPrimal_of_transitive [Nonempty R] [Nonempty A] [DecidableEq A]
    [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (htrans : ∀ r₁ r₂ : R, ∃ g : G, g • r₁ = r₂) (a₀ : A) :
    (Fintype.card R : ℝ)⁻¹ * ∑ r : R, M r a₀ ≤ vPrimal M := by
  have hrow : ∀ r : R,
      matVec M (Simplex.orbitAvg (G := G) (Simplex.dirac a₀)) r =
        (Fintype.card R : ℝ)⁻¹ * ∑ r' : R, M r' a₀ := fun r => by
    rw [matVec_orbitAvg_eq_rowMean_of_transitive (G := G) hEq htrans (Simplex.dirac a₀) r]
    congr 1
    exact Finset.sum_congr rfl fun r' _ => matVec_dirac M a₀ r'
  have hmin : (Fintype.card R : ℝ)⁻¹ * ∑ r' : R, M r' a₀ ≤
      rowMin M (Simplex.orbitAvg (G := G) (Simplex.dirac a₀)) := by
    rw [le_rowMin_iff]
    intro r
    exact le_of_eq (hrow r).symm
  exact le_trans hmin (rowMin_le_vPrimal M _)

/-- Column-transitive dual form: if `G` acts transitively on columns `A` and equivariantly on
`(R, A, M)`, then `Simplex.uniform : Simplex A` is primal-optimal (`vPrimal M = kappa M`). -/
theorem vPrimal_eq_kappa_of_col_transitive [Nonempty R] [Nonempty A]
    [MulAction G R] [MulAction G A]
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (g • r) (g • a) = M r a)
    (htransA : ∀ a₁ a₂ : A, ∃ g : G, g • a₁ = a₂) :
    vPrimal M = kappa M := by
  obtain ⟨x, _, hx_inv, _, hx_opt, _, _⟩ := exists_invariant_saddle_point (G := G) hEq
  have hx_unif : x = Simplex.uniform :=
    Simplex.eq_uniform_of_invariant_of_transitive (G := G) htransA hx_inv
  rw [← hx_opt, hx_unif, kappa]

/-- Permutation-homomorphism wrapper for `transitive_equivariant_minimax`:
accepts explicit group homomorphisms `ρR : G →* Equiv.Perm R` and `ρA : G →* Equiv.Perm A`
without requiring external `MulAction` instances. -/
theorem transitive_equivariant_minimax_of_hom [Nonempty R] [Nonempty A] [DecidableEq A]
    (ρR : G →* Equiv.Perm R) (ρA : G →* Equiv.Perm A)
    {M : R → A → ℝ} (hEq : ∀ g : G, ∀ r : R, ∀ a : A, M (ρR g r) (ρA g a) = M r a)
    (htrans : ∀ r₁ r₂ : R, ∃ g : G, ρR g r₁ = r₂) :
    vPrimal M = colMax M Simplex.uniform ∧
    vPrimal M = Finset.univ.sup' Finset.univ_nonempty
      (fun a : A => (Fintype.card R : ℝ)⁻¹ * ∑ r : R, M r a) := by
  let _ : MulAction G R := MulAction.compHom R ρR
  let _ : MulAction G A := MulAction.compHom A ρA
  have h := transitive_equivariant_minimax (G := G) (M := M) hEq htrans
  exact ⟨h.1, h.2.1⟩

end EquivariantMinimax

/-! ### Section 8: Projective-Incidence / `(v, k, λ)`-Design Independent-Set Bounds -/

section ProjectiveIncidenceBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General `(n, k, λ)`-Incidence Cauchy–Schwarz Independent-Set Inequality:**
for any finite incidence relation `R : V → V → Prop` where every vertex in `S` has degree `k`,
every pair of distinct vertices in `S` shares at most `lam` common neighbors (`lam ≤ k`), and
`S` is `R`-independent (`∀ u ∈ S, ∀ v ∈ S, ¬ R u v`), double counting over `Sᶜ` yields
`(k * |S|)² ≤ (|V| - |S|) * (|S| * (k - lam) + lam * |S|²)`. -/
theorem design_indep_cauchy_schwarz (R : V → V → Prop) [DecidableRel R]
    {k lam : ℕ} (hlam_le : lam ≤ k) {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ R u v)
    (hdeg : ∀ u ∈ S, (Finset.univ.filter (fun w => R u w)).card = k)
    (hinter : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (Finset.univ.filter (fun w => R u w ∧ R v w)).card ≤ lam) :
    (k * S.card) ^ 2 ≤
      (Fintype.card V - S.card) * (S.card * (k - lam) + lam * S.card ^ 2) := by
  let c : V → ℕ := fun w => (S.filter (fun u => R u w)).card
  have hsub_compl : ∀ u ∈ S, Finset.univ.filter (fun w => R u w) ⊆ Sᶜ := by
    intro u hu w hw
    rw [Finset.mem_compl]
    intro hwS
    exact hind u hu w hwS (Finset.mem_filter.mp hw).2
  have hfirst : ∑ w ∈ Sᶜ, c w = k * S.card := by
    calc ∑ w ∈ Sᶜ, c w
        = ∑ w ∈ Sᶜ, ∑ u ∈ S, if R u w then 1 else 0 :=
            Finset.sum_congr rfl fun w _ => by simp [c]
      _ = ∑ u ∈ S, ∑ w ∈ Sᶜ, if R u w then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ S, (Sᶜ.filter (fun w => R u w)).card :=
            Finset.sum_congr rfl fun u _ => by simp
      _ = ∑ u ∈ S, (Finset.univ.filter (fun w => R u w)).card :=
            Finset.sum_congr rfl fun u hu => by
              congr 1; ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
              intro hR
              exact hsub_compl u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hR⟩)
      _ = ∑ _u ∈ S, k := Finset.sum_congr rfl fun u hu => hdeg u hu
      _ = k * S.card := by simp [mul_comm]
  have hsecond : ∑ w ∈ Sᶜ, (c w) ^ 2 ≤ S.card * (k - lam) + lam * S.card ^ 2 := by
    have hsq_expand : ∑ w ∈ Sᶜ, (c w) ^ 2 =
        ∑ u ∈ S, ∑ v ∈ S, (Finset.univ.filter (fun w => R u w ∧ R v w)).card := by
      have hterm : ∀ w : V, (c w) ^ 2 =
          ∑ u ∈ S, ∑ v ∈ S, if R u w ∧ R v w then 1 else 0 := fun w => by
        rw [sq]
        simp only [c, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : R u w <;> by_cases h2 : R v w <;> simp [h1, h2]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hR
      exact hsub_compl u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hR.1⟩)
    rw [hsq_expand]
    have hsplit : ∀ u ∈ S,
        ∑ v ∈ S, (Finset.univ.filter (fun w => R u w ∧ R v w)).card ≤
          k + lam * (S.card - 1) := by
      intro u hu
      rw [← Finset.add_sum_erase S _ hu]
      have hdiag : (Finset.univ.filter (fun w => R u w ∧ R u w)).card = k := by
        simpa [and_self] using hdeg u hu
      have hoff : ∑ v ∈ S.erase u, (Finset.univ.filter (fun w => R u w ∧ R v w)).card ≤
          lam * (S.card - 1) := by
        calc ∑ v ∈ S.erase u, (Finset.univ.filter (fun w => R u w ∧ R v w)).card
            ≤ ∑ _v ∈ S.erase u, lam := Finset.sum_le_sum fun v hv =>
                hinter u hu v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
          _ = lam * (S.erase u).card := by simp [mul_comm]
          _ = lam * (S.card - 1) := by rw [Finset.card_erase_of_mem hu]
      omega
    calc ∑ u ∈ S, ∑ v ∈ S, (Finset.univ.filter (fun w => R u w ∧ R v w)).card
        ≤ ∑ _u ∈ S, (k + lam * (S.card - 1)) := Finset.sum_le_sum hsplit
      _ = S.card * (k + lam * (S.card - 1)) := by simp
      _ ≤ S.card * (k - lam) + lam * S.card ^ 2 := by
          cases hSc : S.card with
          | zero => simp
          | succ m =>
            have h1 : (m + 1) * (k + lam * m) = (m + 1) * (k - lam) + lam * (m + 1) ^ 2 := by
              zify [hlam_le]
              ring
            simpa [hSc] using le_of_eq h1
  have hcs : (∑ w ∈ Sᶜ, c w) ^ 2 ≤ Sᶜ.card * ∑ w ∈ Sᶜ, (c w) ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ ∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, ((c x : ℤ) - (c y : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, ((c x : ℤ) - (c y : ℤ)) ^ 2 =
        2 * (Sᶜ.card : ℤ) * (∑ x ∈ Sᶜ, (c x : ℤ) ^ 2) - 2 * (∑ x ∈ Sᶜ, (c x : ℤ)) ^ 2 := by
      have hterm : ∀ x y : V, ((c x : ℤ) - (c y : ℤ)) ^ 2 =
          (c x : ℤ) ^ 2 + (c y : ℤ) ^ 2 - 2 * ((c x : ℤ) * (c y : ℤ)) := fun x y => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    have hZ : (∑ w ∈ Sᶜ, (c w : ℤ)) ^ 2 ≤ (Sᶜ.card : ℤ) * ∑ w ∈ Sᶜ, (c w : ℤ) ^ 2 := by
      linarith
    exact_mod_cast hZ
  have hcompl_card : Sᶜ.card = Fintype.card V - S.card := by
    rw [Finset.card_compl]
  rw [hfirst, hcompl_card] at hcs
  exact le_trans hcs (Nat.mul_le_mul_left _ hsecond)

/-- **Projective-Incidence (Singer-Type) Independent-Set Polynomial Bound:**
in any `(q² + q + 1, q + 1, 1)`-incidence system (every vertex has `q + 1` out-neighbors and any
two distinct vertices share at most `1` common out-neighbor), every independent set `S` satisfies
`(|S| + q)² ≤ (q + 1)² * q`. -/
theorem projective_incidence_indep_poly_bound (R : V → V → Prop) [DecidableRel R]
    {q : ℕ} (hcard : Fintype.card V = q ^ 2 + q + 1) {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ R u v)
    (hdeg : ∀ u ∈ S, (Finset.univ.filter (fun w => R u w)).card = q + 1)
    (hinter : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (Finset.univ.filter (fun w => R u w ∧ R v w)).card ≤ 1) :
    (S.card + q) ^ 2 ≤ (q + 1) ^ 2 * q := by
  by_cases hS0 : S.card = 0
  · rw [hS0, zero_add]
    nlinarith
  · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
    have hcs := design_indep_cauchy_schwarz R (k := q + 1) (lam := 1) (by omega) hind hdeg hinter
    rw [hcard] at hcs
    have hSle : S.card ≤ q ^ 2 + q + 1 := hcard ▸ Finset.card_le_univ S
    have hcsZ : (((q + 1) * S.card : ℕ) : ℤ) ^ 2 ≤
        (((q ^ 2 + q + 1 - S.card) * (S.card * (q + 1 - 1) + 1 * S.card ^ 2) : ℕ) : ℤ) := by
      exact_mod_cast hcs
    have hsubZ : ((q ^ 2 + q + 1 - S.card : ℕ) : ℤ) = (q : ℤ) ^ 2 + q + 1 - S.card := by
      rw [Nat.cast_sub hSle]; push_cast; ring
    have hposZ : (0 : ℤ) < (S.card : ℤ) := by exact_mod_cast hSpos
    have hlinZ : (S.card : ℤ) * ((q : ℤ) + 1) ^ 2 ≤
        ((q : ℤ) ^ 2 + q + 1 - S.card) * ((q : ℤ) + S.card) := by
      have hmul : (S.card : ℤ) * ((S.card : ℤ) * ((q : ℤ) + 1) ^ 2) ≤
          (S.card : ℤ) * (((q : ℤ) ^ 2 + q + 1 - S.card) * ((q : ℤ) + S.card)) := by
        push_cast [hsubZ] at hcsZ
        linarith
      exact le_of_mul_le_mul_left hmul hposZ
    have hpolyZ : ((S.card : ℤ) + q) ^ 2 ≤ ((q : ℤ) + 1) ^ 2 * q := by
      nlinarith
    exact_mod_cast hpolyZ

/-- **Projective-Incidence (Singer-Type) Independent-Set Square-Root Bound:**
every independent set `S` in a `(q² + q + 1, q + 1, 1)`-incidence system satisfies
`|S| ≤ (q + 1) * √q - q`. -/
theorem projective_incidence_indep_sqrt_bound (R : V → V → Prop) [DecidableRel R]
    {q : ℕ} (hcard : Fintype.card V = q ^ 2 + q + 1) {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ R u v)
    (hdeg : ∀ u ∈ S, (Finset.univ.filter (fun w => R u w)).card = q + 1)
    (hinter : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (Finset.univ.filter (fun w => R u w ∧ R v w)).card ≤ 1) :
    (S.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ) := by
  have hpoly : ((S.card : ℝ) + (q : ℝ)) ^ 2 ≤ (((q : ℝ) + 1) * Real.sqrt (q : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    exact_mod_cast projective_incidence_indep_poly_bound R hcard hind hdeg hinter
  have hnn : 0 ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) := by positivity
  have hle : (S.card : ℝ) + (q : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) := by
    nlinarith
  linarith

/-- In-neighborhood dual form of `projective_incidence_indep_poly_bound` (for systems where
in-degrees are `q + 1` and distinct vertices share at most `1` common in-neighbor). -/
theorem projective_incidence_inN_indep_poly_bound (R : V → V → Prop) [DecidableRel R]
    {q : ℕ} (hcard : Fintype.card V = q ^ 2 + q + 1) {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ R u v)
    (hdeg : ∀ u ∈ S, (Finset.univ.filter (fun w => R w u)).card = q + 1)
    (hinter : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (Finset.univ.filter (fun w => R w u ∧ R w v)).card ≤ 1) :
    (S.card + q) ^ 2 ≤ (q + 1) ^ 2 * q :=
  projective_incidence_indep_poly_bound (fun u w => R w u) hcard
    (fun u hu v hv => hind v hv u hu) hdeg hinter

/-- In-neighborhood dual form of `projective_incidence_indep_sqrt_bound`:
`|S| ≤ (q + 1) * √q - q`. -/
theorem projective_incidence_inN_indep_sqrt_bound (R : V → V → Prop) [DecidableRel R]
    {q : ℕ} (hcard : Fintype.card V = q ^ 2 + q + 1) {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ R u v)
    (hdeg : ∀ u ∈ S, (Finset.univ.filter (fun w => R w u)).card = q + 1)
    (hinter : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      (Finset.univ.filter (fun w => R w u ∧ R w v)).card ≤ 1) :
    (S.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ) :=
  projective_incidence_indep_sqrt_bound (fun u w => R w u) hcard
    (fun u hu v hv => hind v hv u hu) hdeg hinter

/-- `SimpleDigraph` wrapper for projective-incidence independent-set bounds:
every independent set (and hence every `t`-step quasi-kernel) in a `(q² + q + 1, q + 1, 1)`
projective-incidence digraph satisfies `(|S| + q)² ≤ (q + 1)² q` and `|S| ≤ (q + 1) √q - q`. -/
theorem SimpleDigraph.projective_indep_bound (D : SimpleDigraph V) [DecidableRel D.adj]
    {q : ℕ} (hcard : Fintype.card V = q ^ 2 + q + 1)
    (hdeg : ∀ u : V, (Finset.univ.filter (fun w => D.adj w u)).card = q + 1)
    (hinter : ∀ u v : V, u ≠ v →
      (Finset.univ.filter (fun w => D.adj w u ∧ D.adj w v)).card ≤ 1)
    {S : Finset V} (hS : D.IsIndep S) :
    (S.card + q) ^ 2 ≤ (q + 1) ^ 2 * q ∧
    (S.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ) :=
  ⟨projective_incidence_inN_indep_poly_bound D.adj hcard hS (fun u _ => hdeg u)
      (fun u _ v _ h => hinter u v h),
   projective_incidence_inN_indep_sqrt_bound D.adj hcard hS (fun u _ => hdeg u)
      (fun u _ v _ h => hinter u v h)⟩

/-- Corollary for `t`-step quasi-kernels in a `(q² + q + 1, q + 1, 1)` projective-incidence digraph. -/
theorem SimpleDigraph.projective_qk_bound (D : SimpleDigraph V) [DecidableRel D.adj]
    {q t : ℕ} (hcard : Fintype.card V = q ^ 2 + q + 1)
    (hdeg : ∀ u : V, (Finset.univ.filter (fun w => D.adj w u)).card = q + 1)
    (hinter : ∀ u v : V, u ≠ v →
      (Finset.univ.filter (fun w => D.adj w u ∧ D.adj w v)).card ≤ 1)
    {Q : Finset V} (hQ : D.IsQuasiKernel t Q) :
    (Q.card + q) ^ 2 ≤ (q + 1) ^ 2 * q ∧
    (Q.card : ℝ) ≤ ((q : ℝ) + 1) * Real.sqrt (q : ℝ) - (q : ℝ) :=
  D.projective_indep_bound hcard hdeg hinter hQ.1

end ProjectiveIncidenceBounds

end DATG.Core.DPCG
