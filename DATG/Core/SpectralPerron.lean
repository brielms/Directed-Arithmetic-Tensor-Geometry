/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.Coverage
import DATG.Core.TracialSOS
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

/-!
# DATG.Core.SpectralPerron — Nonnegative Spectral Theory, Birkhoff Polytope & Sinkhorn Scaling

Maximum-generality nonnegative-operator, doubly-stochastic polytope, and entropic matrix-scaling
engine for Directed Arithmetic Tensor Geometry (DATG) — zero conjecture-specific specializations:

1. **Nonnegative Matrices, Irreducibility, Primitivity, & Perron–Frobenius / Collatz–Wielandt:**
   - Entrywise positivity/irreducibility/primitivity predicates, path-shortening `(1 + A)^(n - 1)`
     characterization, and weak Collatz–Wielandt minimax + transpose duality.
   - Complete **Perron–Frobenius Theorem** via Wielandt's (1950) compact-cone proof (positive right
     and left eigenvectors with identical Perron root `ρ > 0`, **Exact Collatz–Wielandt Minimax**,
     nonnegative & full complex simplicity/uniqueness, complex eigenvalue dominance `‖λ‖ ≤ ρ`,
     strict entrywise monotonicity `ρ(A) < ρ(B)` even for reducible `A`, primitive strict
     dominance `‖λ‖ < ρ`, and primitive rank-1 geometric power convergence).
2. **Birkhoff–von Neumann Theorem (Doubly Stochastic Polytope):**
   - Exact convex-combination decomposition of every doubly stochastic matrix into permutation
     matrices via Hall's Marriage Theorem, complete extreme-point characterization, positivity of
     `Matrix.permanent P`, and the linear-program maximization corollary.
3. **Sinkhorn–Knopp Matrix Scaling & Entropic Variational Duality:**
   - Existence of doubly stochastic diagonal scaling `diagScale d₁ d₂ A` for every matrix with
     total support (including all strictly positive matrices), strict variational Schrödinger-bridge
     relative-entropy optimality, and uniqueness of the scaled doubly stochastic matrix.
4. **Cross-Engine Bridges (`DPCG` ↔ `SpectralPerron` ↔ `TracialSOS` ↔ `Coverage`):**
   - Digraph strong-connectivity ↔ adjacency-matrix irreducibility and strict-growth spectral floor,
     Frobenius norm bound `ρ(A)² ≤ ‖A‖_F²` and Hermitian symmetrization Rayleigh bound
     `ρ(A) ≤ λ_max((A + Aᵀ)/2)` (exact equality for symmetric irreducible `A`), and diagonal
     similarity / minimax / Lorentzian / Sinkhorn bridges to `DATG.Core.DPCG`.
-/

namespace DATG.Core.SpectralPerron

open Matrix Finset
open scoped BigOperators Classical

/-! ## Section 1: Nonnegative Matrices, Irreducibility, Primitivity, & Perron–Frobenius -/

section NonnegPredicates

variable {V : Type*}

/-- Entrywise nonnegativity of a real square matrix. -/
def IsNonneg (A : Matrix V V ℝ) : Prop :=
  ∀ i j : V, 0 ≤ A i j

/-- Entrywise strict positivity of a real square matrix. -/
def IsPos (A : Matrix V V ℝ) : Prop :=
  ∀ i j : V, 0 < A i j

/-- Irreducibility of a nonnegative matrix: every ordered pair `(i, j)` has some positive power
`k ≥ 1` with `(A ^ k) i j > 0`. -/
def IsIrreducible [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : Prop :=
  IsNonneg A ∧ ∀ i j : V, ∃ k : ℕ, 1 ≤ k ∧ 0 < (A ^ k) i j

/-- Primitivity of a nonnegative matrix: there exists a single exponent `k ≥ 1` such that `A ^ k`
is strictly entrywise positive. -/
def IsPrimitive [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) : Prop :=
  IsNonneg A ∧ ∃ k : ℕ, 1 ≤ k ∧ IsPos (A ^ k)

lemma IsPos.isNonneg {A : Matrix V V ℝ} (h : IsPos A) : IsNonneg A :=
  fun i j => le_of_lt (h i j)

lemma isNonneg_transpose_iff (A : Matrix V V ℝ) : IsNonneg Aᵀ ↔ IsNonneg A :=
  ⟨fun h i j => h j i, fun h i j => h j i⟩

lemma isPos_transpose_iff (A : Matrix V V ℝ) : IsPos Aᵀ ↔ IsPos A :=
  ⟨fun h i j => h j i, fun h i j => h j i⟩

lemma isNonneg_zero : IsNonneg (0 : Matrix V V ℝ) :=
  fun _ _ => le_rfl

lemma isNonneg_one [DecidableEq V] : IsNonneg (1 : Matrix V V ℝ) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma IsNonneg.add {A B : Matrix V V ℝ} (hA : IsNonneg A) (hB : IsNonneg B) :
    IsNonneg (A + B) :=
  fun i j => add_nonneg (hA i j) (hB i j)

lemma IsNonneg.smul {c : ℝ} (hc : 0 ≤ c) {A : Matrix V V ℝ} (hA : IsNonneg A) :
    IsNonneg (c • A) :=
  fun i j => mul_nonneg hc (hA i j)

lemma IsNonneg.mul [Fintype V] {A B : Matrix V V ℝ} (hA : IsNonneg A) (hB : IsNonneg B) :
    IsNonneg (A * B) :=
  fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

lemma IsNonneg.pow [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : IsNonneg A) (k : ℕ) :
    IsNonneg (A ^ k) := by
  induction k with
  | zero => simpa using isNonneg_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hA

lemma IsNonneg.mulVec_nonneg [Fintype V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) (i : V) : 0 ≤ (A *ᵥ x) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j)

lemma IsNonneg.mulVec_mono [Fintype V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x y : V → ℝ} (hxy : ∀ i, x i ≤ y i) (i : V) : (A *ᵥ x) i ≤ (A *ᵥ y) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hA i j)

lemma IsPos.mulVec_pos [Fintype V] {A : Matrix V V ℝ} (hA : IsPos A)
    {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx_pos : ∃ j, 0 < x j) (i : V) :
    0 < (A *ᵥ x) i := by
  obtain ⟨j, hj⟩ := hx_pos
  exact Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (hA i k)) (hx0 k))
    ⟨j, Finset.mem_univ j, mul_pos (hA i j) hj⟩

lemma IsPos.mulVec_lt_mulVec [Fintype V] {A : Matrix V V ℝ} (hA : IsPos A)
    {x y : V → ℝ} (hle : ∀ i, x i ≤ y i) (hlt : ∃ j, x j < y j) (i : V) :
    (A *ᵥ x) i < (A *ᵥ y) i := by
  obtain ⟨j, hj⟩ := hlt
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hle k) (le_of_lt (hA i k)))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hA i j)⟩

lemma IsPos.isPrimitive [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : IsPos A) :
    IsPrimitive A :=
  ⟨hA.isNonneg, 1, le_rfl, by simpa using hA⟩

lemma IsPrimitive.isIrreducible [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsPrimitive A) : IsIrreducible A := by
  rcases hA with ⟨hnn, k, hk, hpos⟩
  exact ⟨hnn, fun i j => ⟨k, hk, hpos i j⟩⟩

lemma pow_transpose [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) :
    Aᵀ ^ k = (A ^ k)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', ih, ← Matrix.transpose_mul]

lemma isIrreducible_transpose_iff [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    IsIrreducible Aᵀ ↔ IsIrreducible A := by
  constructor
  · rintro ⟨hnn, hreach⟩
    refine ⟨(isNonneg_transpose_iff A).mp hnn, fun i j => ?_⟩
    obtain ⟨k, hk, hpos⟩ := hreach j i
    rw [pow_transpose] at hpos
    exact ⟨k, hk, hpos⟩
  · rintro ⟨hnn, hreach⟩
    refine ⟨(isNonneg_transpose_iff A).mpr hnn, fun i j => ?_⟩
    obtain ⟨k, hk, hpos⟩ := hreach j i
    refine ⟨k, hk, ?_⟩
    rw [pow_transpose]
    exact hpos

lemma isPrimitive_transpose_iff [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) :
    IsPrimitive Aᵀ ↔ IsPrimitive A := by
  constructor
  · rintro ⟨hnn, k, hk, hpos⟩
    refine ⟨(isNonneg_transpose_iff A).mp hnn, k, hk, fun i j => ?_⟩
    have := hpos j i
    rwa [pow_transpose] at this
  · rintro ⟨hnn, k, hk, hpos⟩
    refine ⟨(isNonneg_transpose_iff A).mpr hnn, k, hk, fun i j => ?_⟩
    rw [pow_transpose]
    exact hpos j i

lemma pow_le_pow_of_le [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (hA : IsNonneg A) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) :
    ∀ i j, (A ^ k) i j ≤ (B ^ k) i j := by
  have hB : IsNonneg B := fun i j => le_trans (hA i j) (hAB i j)
  induction k with
  | zero => intro i j; simp
  | succ k ih =>
    intro i j
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun m _ => ?_
    exact mul_le_mul (ih i m) (hAB m j) (hA m j) (hB.pow k i m)

/-- Positivity of `(A ^ k) i j` for a nonnegative matrix is equivalent to existence of a positive
walk of length `k` from `i` to `j`. -/
lemma pow_apply_pos_iff_exists_walk [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsNonneg A) (k : ℕ) (i j : V) :
    0 < (A ^ k) i j ↔
      ∃ w : Fin (k + 1) → V, w 0 = i ∧ w (Fin.last k) = j ∧
        ∀ t : Fin k, 0 < A (w t.castSucc) (w t.succ) := by
  induction k generalizing j with
  | zero =>
    constructor
    · intro h
      have hij : i = j := by
        by_contra hne
        simp [hne] at h
      exact ⟨fun _ => i, rfl, hij, fun t => Fin.elim0 t⟩
    · rintro ⟨w, h0, hlast, _⟩
      have hij : i = j := by rw [← h0, ← hlast]; rfl
      subst hij
      simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · intro hpos
      have hex : ∃ m ∈ (Finset.univ : Finset V), 0 < (A ^ k) i m * A m j := by
        by_contra hall
        push Not at hall
        have hle : ∑ m : V, (A ^ k) i m * A m j ≤ 0 :=
          Finset.sum_nonpos fun m hm => hall m hm
        linarith
      obtain ⟨m, _, hm⟩ := hex
      have h1 : 0 < (A ^ k) i m := by
        by_contra hle
        have h0 : (A ^ k) i m = 0 := le_antisymm (le_of_not_gt hle) (hA.pow k i m)
        simp [h0] at hm
      have h2 : 0 < A m j := by
        by_contra hle
        have h0 : A m j = 0 := le_antisymm (le_of_not_gt hle) (hA m j)
        simp [h0] at hm
      obtain ⟨w, hw0, hwlast, hsteps⟩ := (ih m).mp h1
      let w' : Fin (k + 2) → V := Fin.snoc w j
      refine ⟨w', ?_, ?_, ?_⟩
      · simpa [w', Fin.snoc] using hw0
      · simp [w']
      · intro t
        refine Fin.lastCases ?_ ?_ t
        · have hcast : (Fin.last k).castSucc = Fin.castSucc (Fin.last k) := rfl
          simpa [w', Fin.snoc, hwlast] using h2
        · intro s
          have h1 : w' s.castSucc.castSucc = w s.castSucc := by
            simp [w', Fin.snoc_castSucc]
          have h2 : w' s.castSucc.succ = w s.succ := by
            have heq : s.castSucc.succ = s.succ.castSucc := by ext; simp
            dsimp only [w']
            rw [heq, Fin.snoc_castSucc]
          rw [h1, h2]
          exact hsteps s
    · rintro ⟨w, hw0, hwlast, hsteps⟩
      let m : V := w (Fin.last k).castSucc
      have hm_walk : ∃ w₀ : Fin (k + 1) → V, w₀ 0 = i ∧ w₀ (Fin.last k) = m ∧
          ∀ t : Fin k, 0 < A (w₀ t.castSucc) (w₀ t.succ) := by
        refine ⟨fun s => w s.castSucc, hw0, rfl, fun t => ?_⟩
        simpa using hsteps t.castSucc
      have h1 : 0 < (A ^ k) i m := (ih m).mpr hm_walk
      have h2 : 0 < A m j := by
        have := hsteps (Fin.last k)
        rwa [Fin.succ_last, hwlast] at this
      exact Finset.sum_pos' (fun x _ => mul_nonneg (hA.pow k i x) (hA x j))
        ⟨m, Finset.mem_univ m, mul_pos h1 h2⟩

/-- Walk-shortening lemma: in a nonnegative matrix, any positive walk between distinct vertices
`i ≠ j` can be shortened to length `1 ≤ m ≤ Fintype.card V - 1`. -/
lemma exists_short_pos_pow_of_ne [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : IsNonneg A) {i j : V} (hij : i ≠ j) {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < (A ^ k) i j) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V - 1 ∧ 0 < (A ^ m) i j := by
  let P : ℕ → Prop := fun m => 1 ≤ m ∧ 0 < (A ^ m) i j
  have hex : ∃ m, P m := ⟨k, hk, hpos⟩
  let m₀ : ℕ := Nat.find hex
  have hm₀ : P m₀ := Nat.find_spec hex
  have hmin : ∀ m < m₀, ¬ P m := fun m hm => Nat.find_min hex hm
  refine ⟨m₀, hm₀.1, ?_, hm₀.2⟩
  by_contra hgt
  have hm₀_ge : Fintype.card V ≤ m₀ := by omega
  obtain ⟨w, hw0, hwlast, hsteps⟩ := (pow_apply_pos_iff_exists_walk hA m₀ i j).mp hm₀.2
  have hcard_lt : Fintype.card V < Fintype.card (Fin (m₀ + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨a, b, hab_ne, hwab⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard_lt
  wlog hab_lt : a < b generalizing a b
  · exact this b a hab_ne.symm hwab.symm (lt_of_le_of_ne (le_of_not_gt hab_lt) hab_ne.symm)
  -- Excise the closed loop between `a` and `b`
  let m₁ : ℕ := m₀ - (b.val - a.val)
  have hb_le : b.val ≤ m₀ := Nat.le_of_lt_succ b.isLt
  have ha_lt_b : a.val < b.val := hab_lt
  have hm₁_lt : m₁ < m₀ := by omega
  have hnot_both : ¬ (a.val = 0 ∧ b.val = m₀) := by
    rintro ⟨ha0, hbm⟩
    have ha_eq : a = 0 := Fin.ext ha0
    have hb_eq : b = Fin.last m₀ := Fin.ext hbm
    rw [ha_eq, hb_eq, hw0, hwlast] at hwab
    exact hij hwab
  have hm₁_pos : 1 ≤ m₁ := by omega
  let idx : Fin (m₁ + 1) → Fin (m₀ + 1) := fun s =>
    if hs : s.val ≤ a.val then ⟨s.val, by omega⟩ else ⟨s.val + (b.val - a.val), by omega⟩
  have hwalk1 : 0 < (A ^ m₁) i j := by
    rw [pow_apply_pos_iff_exists_walk hA]
    refine ⟨fun s => w (idx s), ?_, ?_, ?_⟩
    · dsimp only
      have h0 : idx 0 = 0 := by ext; simp [idx]
      rw [h0, hw0]
    · dsimp only
      by_cases hbm : b.val = m₀
      · have ha_eq : idx (Fin.last m₁) = a := by
          ext
          simp only [idx, Fin.val_last]
          have hle : m₁ ≤ a.val := by omega
          simp only [hle, ↓reduceDIte]
          omega
        have hb_eq : b = Fin.last m₀ := Fin.ext hbm
        rw [ha_eq, hwab, hb_eq, hwlast]
      · have hlast : idx (Fin.last m₁) = Fin.last m₀ := by
          ext
          simp only [idx, Fin.val_last]
          have hnot : ¬ (m₁ ≤ a.val) := by omega
          simp only [hnot, ↓reduceDIte]
          omega
        rw [hlast, hwlast]
    · intro t
      dsimp only
      by_cases ht : t.val < a.val
      · have h1 : idx t.castSucc = ⟨t.val, by omega⟩ := by
          ext; simp [idx, Nat.le_of_lt ht]
        have h2 : idx t.succ = ⟨t.val + 1, by omega⟩ := by
          ext; simp [idx, Nat.succ_le_of_lt ht]
        rw [h1, h2]
        exact hsteps ⟨t.val, by omega⟩
      · by_cases hteq : t.val = a.val
        · have h1 : idx t.castSucc = a := by
            ext; simp [idx, hteq]
          have h2 : idx t.succ = ⟨b.val + 1, by omega⟩ := by
            ext
            have hnotle : ¬ (t.val + 1 ≤ a.val) := by omega
            simp only [idx, Fin.val_succ, hnotle, ↓reduceDIte]
            omega
          rw [h1, hwab, h2]
          exact hsteps ⟨b.val, by omega⟩
        · have hgt_a : a.val < t.val := by omega
          have hnot1 : ¬ (t.val ≤ a.val) := by omega
          have hnot2 : ¬ (t.val + 1 ≤ a.val) := by omega
          have h1 : idx t.castSucc = ⟨t.val + (b.val - a.val), by omega⟩ := by
            ext; simp [idx, hnot1]
          have h2 : idx t.succ = ⟨t.val + (b.val - a.val) + 1, by omega⟩ := by
            ext; simp only [idx, Fin.val_succ, hnot2, ↓reduceDIte]; omega
          rw [h1, h2]
          exact hsteps ⟨t.val + (b.val - a.val), by omega⟩
  exact hmin m₁ hm₁_lt ⟨hm₁_pos, hwalk1⟩

end NonnegPredicates

/-! ### Exact Irreducibility Characterization via `(1 + A) ^ (n - 1)` -/

section IrreducibilityChar

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma one_add_pow_eq_sum (A : Matrix V V ℝ) (r : ℕ) :
    (1 + A) ^ r = ∑ m ∈ Finset.range (r + 1), ((r.choose m : ℕ) : ℝ) • A ^ m := by
  have hcomm : Commute A (1 : Matrix V V ℝ) := Commute.one_right A
  rw [add_comm, hcomm.add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one]
  ext i j
  simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]

lemma one_add_pow_apply_eq_sum (A : Matrix V V ℝ) (r : ℕ) (i j : V) :
    ((1 + A) ^ r) i j = ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) * (A ^ m) i j := by
  rw [one_add_pow_eq_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Matrix.smul_apply]

/-- For every irreducible nonnegative matrix on a nonempty finite type (including `|V| = 1`),
`(1 + A) ^ (|V| - 1)` is strictly entrywise positive. -/
theorem IsIrreducible.isPos_one_add_pow [Nonempty V] {A : Matrix V V ℝ} (hA : IsIrreducible A) :
    IsPos ((1 + A) ^ (Fintype.card V - 1)) := by
  intro i j
  rw [one_add_pow_apply_eq_sum]
  have hnn : ∀ m ∈ Finset.range (Fintype.card V - 1 + 1),
      0 ≤ ((Fintype.card V - 1).choose m : ℝ) * (A ^ m) i j := fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (hA.1.pow m i j)
  by_cases hij : i = j
  · subst hij
    refine Finset.sum_pos' hnn ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    simp
  · obtain ⟨k, hk, hpos⟩ := hA.2 i j
    obtain ⟨m, hm1, hmn, hmpos⟩ := exists_short_pos_pow_of_ne hA.1 hij hk hpos
    refine Finset.sum_pos' hnn ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hmn)) hmpos

/-- **Irreducibility Characterization (`|V| ≥ 2`):** a nonnegative matrix `A` on `≥ 2` indices is
irreducible if and only if `(1 + A) ^ (|V| - 1)` is strictly entrywise positive. -/
theorem isIrreducible_iff_isPos_one_add_pow {A : Matrix V V ℝ} (hcard : 2 ≤ Fintype.card V) :
    IsIrreducible A ↔ IsNonneg A ∧ IsPos ((1 + A) ^ (Fintype.card V - 1)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hA
    exact ⟨hA.1, hA.isPos_one_add_pow⟩
  · rintro ⟨hnn, hpos⟩
    refine ⟨hnn, ?_⟩
    have hne_reach : ∀ u v : V, u ≠ v → ∃ k : ℕ, 1 ≤ k ∧ 0 < (A ^ k) u v := by
      intro u v huv
      have hsum := hpos u v
      rw [one_add_pow_apply_eq_sum] at hsum
      have hex : ∃ m ∈ Finset.range (Fintype.card V - 1 + 1),
          0 < ((Fintype.card V - 1).choose m : ℝ) * (A ^ m) u v := by
        by_contra hall
        push Not at hall
        linarith [Finset.sum_nonpos hall]
      obtain ⟨m, _, hm⟩ := hex
      have hm_ne0 : m ≠ 0 := by
        intro h0
        subst h0
        simp [huv] at hm
      have hAp : 0 < (A ^ m) u v := by
        by_contra hle
        have h0 : (A ^ m) u v = 0 := le_antisymm (le_of_not_gt hle) (hnn.pow m u v)
        simp [h0] at hm
      exact ⟨m, Nat.one_le_iff_ne_zero.mpr hm_ne0, hAp⟩
    intro i j
    by_cases hij : i = j
    · subst hij
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hvi⟩ := exists_ne i
      obtain ⟨k₁, hk₁, h1⟩ := hne_reach i v hvi.symm
      obtain ⟨k₂, hk₂, h2⟩ := hne_reach v i hvi
      refine ⟨k₁ + k₂, by omega, ?_⟩
      rw [pow_add, Matrix.mul_apply]
      exact Finset.sum_pos' (fun m _ => mul_nonneg (hnn.pow k₁ i m) (hnn.pow k₂ m i))
        ⟨v, Finset.mem_univ v, mul_pos h1 h2⟩
    · exact hne_reach i j hij

/-- Clean `1`-vertex irreducibility characterization: when `|V| = 1`, `A` is irreducible iff
`A` is strictly positive. -/
theorem isIrreducible_iff_isPos_of_card_eq_one {A : Matrix V V ℝ} (hcard : Fintype.card V = 1) :
    IsIrreducible A ↔ IsPos A := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  constructor
  · rintro ⟨hnn, hreach⟩ i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    obtain ⟨k, hk, hpos⟩ := hreach i i
    have hpow : ∀ m : ℕ, (A ^ m) i i = (A i i) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, Matrix.mul_apply,
          Finset.sum_eq_single i (fun b _ hbi => False.elim (hbi (Subsingleton.elim b i)))
            (fun hi => False.elim (hi (Finset.mem_univ i))), ih]
    rw [hpow k] at hpos
    by_contra hle
    have h0 : A i i = 0 := le_antisymm (le_of_not_gt hle) (hnn i i)
    rw [h0, zero_pow (by omega)] at hpos
    linarith
  · exact fun h => h.isPrimitive.isIrreducible

lemma IsIrreducible.row_sum_pos {A : Matrix V V ℝ} (hA : IsIrreducible A) (i : V) :
    0 < ∑ j : V, A i j := by
  obtain ⟨k, hk, hpos⟩ := hA.2 i i
  cases k with
  | zero => omega
  | succ k' =>
    rw [pow_succ', Matrix.mul_apply] at hpos
    have hex : ∃ j : V, 0 < A i j * (A ^ k') j i := by
      by_contra hall
      push Not at hall
      linarith [Finset.sum_nonpos (s := Finset.univ) (fun j _ => hall j)]
    obtain ⟨j, hj⟩ := hex
    have hAij : 0 < A i j := by
      by_contra hle
      have h0 : A i j = 0 := le_antisymm (le_of_not_gt hle) (hA.1 i j)
      simp [h0] at hj
    exact Finset.sum_pos' (fun m _ => hA.1 i m) ⟨j, Finset.mem_univ j, hAij⟩

lemma IsIrreducible.col_sum_pos {A : Matrix V V ℝ} (hA : IsIrreducible A) (j : V) :
    0 < ∑ i : V, A i j :=
  ((isIrreducible_transpose_iff A).mpr hA).row_sum_pos j

end IrreducibilityChar

/-! ### Collatz–Wielandt Functionals, Weak Duality, & Perron–Frobenius Theorem (Wielandt 1950) -/

section PerronFrobenius

variable {V : Type*} [Fintype V]

/-- Lower Collatz–Wielandt functional `min_i (A x)_i / x_i` on positive vectors `x > 0`. -/
noncomputable def cwLower [Nonempty V] (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)

/-- Upper Collatz–Wielandt functional `max_i (A x)_i / x_i` on positive vectors `x > 0`. -/
noncomputable def cwUpper [Nonempty V] (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (A *ᵥ x) i / x i)

/-- Extended Collatz–Wielandt functional `min_{i : x_i > 0} (A x)_i / x_i` on nonnegative vectors
`x ≥ 0` (with fallback `0` if `x ≤ 0`). -/
noncomputable def cwVal (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun i : V => 0 < x i).Nonempty then
    (Finset.univ.filter fun i : V => 0 < x i).inf' h (fun i => (A *ᵥ x) i / x i)
  else 0

/-- Perron root (Collatz–Wielandt spectral radius) `ρ(A) = inf_{x > 0} max_i (A x)_i / x_i`.
For every irreducible nonnegative matrix this equals the unique positive Perron eigenvalue and
agrees with both `sup_{x > 0} cwLower A x` and `sup_{0 ≠ x ≥ 0} cwVal A x`. -/
noncomputable def perronRoot [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper A x}

lemma cwLower_le_div [Nonempty V] (A : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    cwLower A x ≤ (A *ᵥ x) i / x i :=
  Finset.inf'_le (fun k => (A *ᵥ x) k / x k) (Finset.mem_univ i)

lemma div_le_cwUpper [Nonempty V] (A : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (A *ᵥ x) i / x i ≤ cwUpper A x :=
  Finset.le_sup' (fun k => (A *ᵥ x) k / x k) (Finset.mem_univ i)

lemma cwLower_mul_le [Nonempty V] (A : Matrix V V ℝ) {x : V → ℝ} (hx : ∀ i, 0 < x i) (i : V) :
    cwLower A x * x i ≤ (A *ᵥ x) i :=
  (le_div_iff₀ (hx i)).mp (cwLower_le_div A x i)

lemma mulVec_le_cwUpper_mul [Nonempty V] (A : Matrix V V ℝ) {x : V → ℝ} (hx : ∀ i, 0 < x i) (i : V) :
    (A *ᵥ x) i ≤ cwUpper A x * x i :=
  (div_le_iff₀ (hx i)).mp (div_le_cwUpper A x i)

lemma le_cwLower_iff [Nonempty V] (A : Matrix V V ℝ) {x : V → ℝ} (hx : ∀ i, 0 < x i) (r : ℝ) :
    r ≤ cwLower A x ↔ ∀ i, r * x i ≤ (A *ᵥ x) i := by
  simp only [cwLower, Finset.le_inf'_iff, Finset.mem_univ, true_implies, le_div_iff₀ (hx _)]

lemma cwUpper_le_iff [Nonempty V] (A : Matrix V V ℝ) {x : V → ℝ} (hx : ∀ i, 0 < x i) (r : ℝ) :
    cwUpper A x ≤ r ↔ ∀ i, (A *ᵥ x) i ≤ r * x i := by
  simp only [cwUpper, Finset.sup'_le_iff, Finset.mem_univ, true_implies, div_le_iff₀ (hx _)]

lemma cwVal_eq_cwLower_of_pos [Nonempty V] (A : Matrix V V ℝ) {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    cwVal A x = cwLower A x := by
  have hfilt : (Finset.univ.filter fun i : V => 0 < x i) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => hx i
  unfold cwVal cwLower
  have hne : (Finset.univ.filter fun i : V => 0 < x i).Nonempty := by
    rw [hfilt]; exact Finset.univ_nonempty
  simp only [hne, ↓reduceDIte]
  congr 1

lemma le_cwVal_iff_of_nonneg {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i) (r : ℝ) :
    r ≤ cwVal A x ↔ ∀ i, r * x i ≤ (A *ᵥ x) i := by
  have hne : (Finset.univ.filter fun i : V => 0 < x i).Nonempty := by
    obtain ⟨i, hi⟩ := hxpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  unfold cwVal
  simp only [hne, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i
    rcases eq_or_lt_of_le (hx0 i) with h0 | hpos
    · rw [← h0, mul_zero]
      exact hA.mulVec_nonneg hx0 i
    · exact (le_div_iff₀ hpos).mp (h i hpos)
  · intro h i hpos
    exact (le_div_iff₀ hpos).mpr (h i)

lemma cwVal_mul_le {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i) (i : V) :
    cwVal A x * x i ≤ (A *ᵥ x) i :=
  (le_cwVal_iff_of_nonneg hA hx0 hxpos (cwVal A x)).mp le_rfl i

lemma cwVal_smul {A : Matrix V V ℝ} (hA : IsNonneg A) {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i) :
    cwVal A (c • x) = cwVal A x := by
  have hcx0 : ∀ i, 0 ≤ (c • x) i := fun i => mul_nonneg (le_of_lt hc) (hx0 i)
  have hcxpos : ∃ i, 0 < (c • x) i := by
    obtain ⟨i, hi⟩ := hxpos
    exact ⟨i, mul_pos hc hi⟩
  apply le_antisymm
  · rw [le_cwVal_iff_of_nonneg hA hx0 hxpos]
    intro i
    have h := cwVal_mul_le hA hcx0 hcxpos i
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
    nlinarith
  · rw [le_cwVal_iff_of_nonneg hA hcx0 hcxpos]
    intro i
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h := cwVal_mul_le hA hx0 hxpos i
    nlinarith

lemma cwLower_nonneg [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    0 ≤ cwLower A x := by
  rw [le_cwLower_iff A hx]
  intro i
  simpa using hA.mulVec_nonneg (fun j => le_of_lt (hx j)) i

lemma cwUpper_nonneg [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    0 ≤ cwUpper A x :=
  le_trans (cwLower_nonneg hA hx) (le_trans (cwLower_le_div A x (Classical.arbitrary V))
    (div_le_cwUpper A x (Classical.arbitrary V)))

/-- **Weak Collatz–Wielandt Minimax Duality:** for every nonnegative matrix `A` and strictly
positive vectors `x > 0, y > 0`, `cwLower A x ≤ cwUpper A y`. -/
theorem cwLower_le_cwUpper [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x y : V → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    cwLower A x ≤ cwUpper A y := by
  let t : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => x i / y i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => x i / y i)
  have ht_pos : 0 < t := by
    change 0 < Finset.univ.sup' Finset.univ_nonempty (fun i => x i / y i)
    rw [hi₀]; exact div_pos (hx i₀) (hy i₀)
  have hle : ∀ j, x j ≤ (t • y) j := fun j =>
    (div_le_iff₀ (hy j)).mp (Finset.le_sup' (fun i => x i / y i) (Finset.mem_univ j))
  have heq : x i₀ = t * y i₀ := (div_eq_iff (ne_of_gt (hy i₀))).mp hi₀.symm
  have hmono : (A *ᵥ x) i₀ ≤ t * (A *ᵥ y) i₀ := by
    have h := hA.mulVec_mono hle i₀
    simpa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using h
  have h1 : cwLower A x * (t * y i₀) ≤ (A *ᵥ x) i₀ := by
    rw [← heq]; exact cwLower_mul_le A hx i₀
  have h2 : t * (A *ᵥ y) i₀ ≤ cwUpper A y * (t * y i₀) := by
    have := mul_le_mul_of_nonneg_left (mulVec_le_cwUpper_mul A hy i₀) (le_of_lt ht_pos)
    linarith
  have hpos : 0 < t * y i₀ := mul_pos ht_pos (hy i₀)
  nlinarith

/-- **Weak Collatz–Wielandt Transpose Duality:** for every real matrix `A` and strictly
positive vectors `x > 0, y > 0`, `cwLower A x ≤ cwUpper Aᵀ y`. -/
theorem cwLower_le_cwUpper_transpose [Nonempty V] (A : Matrix V V ℝ)
    {x y : V → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    cwLower A x ≤ cwUpper Aᵀ y := by
  have hdot_pos : 0 < ∑ i : V, y i * x i :=
    Finset.sum_pos (fun i _ => mul_pos (hy i) (hx i)) Finset.univ_nonempty
  have h1 : cwLower A x * ∑ i : V, y i * x i ≤ ∑ i : V, y i * (A *ᵥ x) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (cwLower_mul_le A hx i) (le_of_lt (hy i))
    linarith
  have hswap : ∑ i : V, y i * (A *ᵥ x) i = ∑ j : V, (Aᵀ *ᵥ y) j * x j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ j : V, (Aᵀ *ᵥ y) j * x j ≤ cwUpper Aᵀ y * ∑ j : V, y j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_right (mulVec_le_cwUpper_mul Aᵀ hy j) (le_of_lt (hx j))
    linarith
  nlinarith

private lemma cwUpper_set_nonempty [Nonempty V] (A : Matrix V V ℝ) :
    {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper A x}.Nonempty :=
  ⟨cwUpper A (fun _ => 1), fun _ => 1, fun _ => zero_lt_one, rfl⟩

lemma bddBelow_cwUpper_set [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A) :
    BddBelow {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper A x} := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact cwUpper_nonneg hA hx

lemma perronRoot_nonneg [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A) : 0 ≤ perronRoot A := by
  apply le_csInf (cwUpper_set_nonempty A)
  rintro r ⟨x, hx, rfl⟩
  exact cwUpper_nonneg hA hx

lemma perronRoot_le_cwUpper [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) : perronRoot A ≤ cwUpper A x :=
  csInf_le (bddBelow_cwUpper_set hA) ⟨x, hx, rfl⟩

lemma cwLower_le_perronRoot [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) : cwLower A x ≤ perronRoot A := by
  apply le_csInf (cwUpper_set_nonempty A)
  rintro r ⟨y, hy, rfl⟩
  exact cwLower_le_cwUpper hA hx hy

lemma cwVal_le_cwUpper [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i)
    {y : V → ℝ} (hy : ∀ i, 0 < y i) :
    cwVal A x ≤ cwUpper A y := by
  let t : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => x i / y i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => x i / y i)
  obtain ⟨j₀, hj₀⟩ := hxpos
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hj₀ (hy j₀))
    (Finset.le_sup' (fun i => x i / y i) (Finset.mem_univ j₀))
  have hle : ∀ j, x j ≤ (t • y) j := fun j =>
    (div_le_iff₀ (hy j)).mp (Finset.le_sup' (fun i => x i / y i) (Finset.mem_univ j))
  have heq : x i₀ = t * y i₀ := (div_eq_iff (ne_of_gt (hy i₀))).mp hi₀.symm
  have hmono : (A *ᵥ x) i₀ ≤ t * (A *ᵥ y) i₀ := by
    have h := hA.mulVec_mono hle i₀
    simpa [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using h
  have h1 : cwVal A x * (t * y i₀) ≤ (A *ᵥ x) i₀ := by
    rw [← heq]; exact cwVal_mul_le hA hx0 ⟨j₀, hj₀⟩ i₀
  have h2 : t * (A *ᵥ y) i₀ ≤ cwUpper A y * (t * y i₀) := by
    have := mul_le_mul_of_nonneg_left (mulVec_le_cwUpper_mul A hy i₀) (le_of_lt ht_pos)
    linarith
  have hpos : 0 < t * y i₀ := mul_pos ht_pos (hy i₀)
  nlinarith

lemma cwVal_le_perronRoot [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : V → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hxpos : ∃ i, 0 < x i) :
    cwVal A x ≤ perronRoot A := by
  apply le_csInf (cwUpper_set_nonempty A)
  rintro r ⟨y, hy, rfl⟩
  exact cwVal_le_cwUpper hA hx0 hxpos hy

/-- Weak entrywise monotonicity of `perronRoot` for arbitrary nonnegative matrices. -/
theorem perronRoot_mono [Nonempty V] {A B : Matrix V V ℝ}
    (hA : IsNonneg A) (hAB : ∀ i j, A i j ≤ B i j) :
    perronRoot A ≤ perronRoot B := by
  apply le_csInf (cwUpper_set_nonempty B)
  rintro r ⟨x, hx, rfl⟩
  have hle : cwUpper A x ≤ cwUpper B x := by
    rw [cwUpper_le_iff A hx]
    intro i
    have hmv : (A *ᵥ x) i ≤ (B *ᵥ x) i :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (le_of_lt (hx j))
    exact hmv.trans (mulVec_le_cwUpper_mul B hx i)
  exact (perronRoot_le_cwUpper hA hx).trans hle

/-- Every positive eigenvector of a nonnegative matrix has eigenvalue equal to `perronRoot A`. -/
theorem eigenvalue_eq_perronRoot_of_pos_eigenvector [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {v : V → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (heig : A *ᵥ v = ρ • v) :
    ρ = perronRoot A := by
  have hlow : cwLower A v = ρ := by
    apply le_antisymm
    · have h := cwLower_le_div A v (Classical.arbitrary V)
      rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (ne_of_gt (hv _))] at h
      exact h
    · rw [le_cwLower_iff A hv]
      intro i
      rw [heig, Pi.smul_apply, smul_eq_mul]
  have hup : cwUpper A v = ρ := by
    apply le_antisymm
    · rw [cwUpper_le_iff A hv]
      intro i
      rw [heig, Pi.smul_apply, smul_eq_mul]
    · have h := div_le_cwUpper A v (Classical.arbitrary V)
      rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (ne_of_gt (hv _))] at h
      exact h
  exact le_antisymm (hlow ▸ cwLower_le_perronRoot hA hv) (hup ▸ perronRoot_le_cwUpper hA hv)

private lemma continuous_mulVec_coord (M : Matrix V V ℝ) (i : V) :
    Continuous (fun x : V → ℝ => (M *ᵥ x) i) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

private lemma continuous_mulVec (M : Matrix V V ℝ) :
    Continuous (fun x : V → ℝ => M *ᵥ x) :=
  continuous_pi fun i => continuous_mulVec_coord M i

private lemma continuousOn_cwLower_pos [Nonempty V] (A : Matrix V V ℝ) :
    ContinuousOn (cwLower A) {y : V → ℝ | ∀ i, 0 < y i} := by
  have h : cwLower A = Finset.univ.inf' Finset.univ_nonempty (fun i y => (A *ᵥ y) i / y i) := by
    ext y; simp [cwLower]
  rw [h]
  refine ContinuousOn.finset_inf' Finset.univ_nonempty fun i _ => ?_
  exact (continuous_mulVec_coord A i).continuousOn.div (continuous_apply i).continuousOn
    fun y hy => ne_of_gt (hy i)

/-- **Perron–Frobenius Right-Eigenvector Existence (Wielandt 1950 Compact-Cone Proof):**
Every irreducible nonnegative matrix `A` has a strictly positive right eigenvector `v > 0`
normalized by `∑ i, v i = 1` with strictly positive eigenvalue `perronRoot A > 0`. -/
theorem perron_frobenius_exists_right_eigenvector [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsIrreducible A) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ (∑ i : V, v i = 1) ∧ 0 < perronRoot A ∧
      A *ᵥ v = perronRoot A • v := by
  let B : Matrix V V ℝ := (1 + A) ^ (Fintype.card V - 1)
  have hBpos : IsPos B := hA.isPos_one_add_pow
  have hBnn : IsNonneg B := hBpos.isNonneg
  have hAB : A * B = B * A := by
    have hcomm : Commute A (1 + A) := (Commute.one_right A).add_right (Commute.refl A)
    exact hcomm.pow_right (Fintype.card V - 1)
  -- `cwVal A x ≤ cwVal A (B *ᵥ x)` for every nonzero `x ≥ 0`
  have hstep_le : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
      cwVal A x ≤ cwLower A (B *ᵥ x) := by
    intro x hx0 hxpos
    have hBx_pos : ∀ i, 0 < (B *ᵥ x) i := hBpos.mulVec_pos hx0 hxpos
    rw [le_cwLower_iff A hBx_pos]
    intro i
    have hle : ∀ j, (cwVal A x • x) j ≤ (A *ᵥ x) j := fun j => cwVal_mul_le hA.1 hx0 hxpos j
    have h1 : (B *ᵥ (cwVal A x • x)) i ≤ (B *ᵥ (A *ᵥ x)) i := hBnn.mulVec_mono hle i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, ← hAB,
      ← Matrix.mulVec_mulVec] at h1
    exact h1
  -- Compact image `K = B '' simplexSet V ⊆ {y | ∀ i, 0 < y i}`
  let K : Set (V → ℝ) := (fun x => B *ᵥ x) '' DPCG.simplexSet V
  have hK_compact : IsCompact K :=
    (DPCG.isCompact_simplexSet V).image (continuous_mulVec B)
  have hK_ne : K.Nonempty := (DPCG.simplexSet_nonempty V).image _
  have hK_pos : K ⊆ {y : V → ℝ | ∀ i, 0 < y i} := by
    rintro y ⟨x, hx, rfl⟩
    have hxpos : ∃ j, 0 < x j := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : V, x j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (hx.1 j)
      linarith [hx.2]
    exact hBpos.mulVec_pos hx.1 hxpos
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    hK_compact.exists_isMaxOn hK_ne ((continuousOn_cwLower_pos A).mono hK_pos)
  have hy₀_pos : ∀ i, 0 < y₀ i := hK_pos hy₀_mem
  set ρ : ℝ := cwLower A y₀
  -- Global maximality of `ρ` over all nonzero nonnegative vectors
  have hglobal : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) → cwVal A x ≤ ρ := by
    intro x hx0 hxpos
    have hS_pos : 0 < ∑ i : V, x i := by
      obtain ⟨j, hj⟩ := hxpos
      exact Finset.sum_pos' (fun i _ => hx0 i) ⟨j, Finset.mem_univ j, hj⟩
    let x' : V → ℝ := (∑ i : V, x i)⁻¹ • x
    have hx'_mem : x' ∈ DPCG.simplexSet V := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (hx0 i), ?_⟩
      simp only [x', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt hS_pos)
    have hx'_pos : ∃ i, 0 < x' i := by
      obtain ⟨j, hj⟩ := hxpos
      exact ⟨j, mul_pos (inv_pos.mpr hS_pos) hj⟩
    have h1 : cwVal A x = cwVal A x' := (cwVal_smul hA.1 (inv_pos.mpr hS_pos) hx0 hxpos).symm
    have h2 : cwVal A x' ≤ cwLower A (B *ᵥ x') := hstep_le x' hx'_mem.1 hx'_pos
    have h3 : cwLower A (B *ᵥ x') ≤ ρ := hy₀_max ⟨x', hx'_mem, rfl⟩
    linarith
  -- Prove `A *ᵥ y₀ = ρ • y₀` via strict improvement on `B *ᵥ y₀`
  have heig_y₀ : A *ᵥ y₀ = ρ • y₀ := by
    by_contra hne
    have hle : ∀ i, (ρ • y₀) i ≤ (A *ᵥ y₀) i := fun i => cwLower_mul_le A hy₀_pos i
    have hex : ∃ j, (ρ • y₀) j < (A *ᵥ y₀) j := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact le_antisymm (hall i) (hle i)
    let z : V → ℝ := B *ᵥ y₀
    have hz_pos : ∀ i, 0 < z i :=
      hBpos.mulVec_pos (fun i => le_of_lt (hy₀_pos i)) ⟨Classical.arbitrary V, hy₀_pos _⟩
    have hstrict : ∀ i, ρ * z i < (A *ᵥ z) i := by
      intro i
      have h1 : (B *ᵥ (ρ • y₀)) i < (B *ᵥ (A *ᵥ y₀)) i := hBpos.mulVec_lt_mulVec hle hex i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, ← hAB,
        ← Matrix.mulVec_mulVec] at h1
      exact h1
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (A *ᵥ z) i / z i)
    have hlt_cw : ρ < cwLower A z := by
      change ρ < Finset.univ.inf' Finset.univ_nonempty (fun i => (A *ᵥ z) i / z i)
      rw [hi₁]
      exact (lt_div_iff₀ (hz_pos i₁)).mpr (hstrict i₁)
    have hle_global : cwLower A z ≤ ρ := by
      rw [← cwVal_eq_cwLower_of_pos A hz_pos]
      exact hglobal z (fun i => le_of_lt (hz_pos i)) ⟨Classical.arbitrary V, hz_pos _⟩
    linarith
  -- Normalize `y₀` to the probability simplex
  have hρ_eq : ρ = perronRoot A := eigenvalue_eq_perronRoot_of_pos_eigenvector hA.1 hy₀_pos heig_y₀
  have hρ_pos : 0 < ρ := by
    let i₀ : V := Classical.arbitrary V
    have hsum_pos : 0 < ∑ j : V, A i₀ j := hA.row_sum_pos i₀
    have hex : ∃ j : V, 0 < A i₀ j := by
      by_contra hall
      push Not at hall
      linarith [Finset.sum_nonpos (s := Finset.univ) (fun j _ => hall j)]
    obtain ⟨j₀, hj₀⟩ := hex
    have hmv_pos : 0 < (A *ᵥ y₀) i₀ :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hA.1 i₀ j) (le_of_lt (hy₀_pos j)))
        ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hy₀_pos j₀)⟩
    have hval := congr_fun heig_y₀ i₀
    rw [Pi.smul_apply, smul_eq_mul] at hval
    have : 0 < ρ * y₀ i₀ := hval ▸ hmv_pos
    exact pos_of_mul_pos_left this (le_of_lt (hy₀_pos i₀))
  set S : ℝ := ∑ i : V, y₀ i
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ => hy₀_pos i) Finset.univ_nonempty
  refine ⟨S⁻¹ • y₀, fun i => mul_pos (inv_pos.mpr hS_pos) (hy₀_pos i), ?_, hρ_eq ▸ hρ_pos, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hS_pos)
  · rw [Matrix.mulVec_smul, heig_y₀, hρ_eq, smul_comm]

/-- For every irreducible nonnegative matrix, `perronRoot Aᵀ = perronRoot A`. -/
theorem perronRoot_transpose_eq [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ} (hA : IsIrreducible A) :
    perronRoot Aᵀ = perronRoot A := by
  obtain ⟨v, hv, _, _, hAv⟩ := perron_frobenius_exists_right_eigenvector hA
  obtain ⟨u, hu, _, _, hAu⟩ :=
    perron_frobenius_exists_right_eigenvector ((isIrreducible_transpose_iff A).mpr hA)
  have hdot_pos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  have hswap : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hAv, hAu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hswap
  exact mul_right_cancel₀ (ne_of_gt hdot_pos) hswap.symm

/-- **Perron–Frobenius Right & Left Eigenvectors:** every irreducible nonnegative matrix `A` admits
normalized strictly positive right and left eigenvectors `v, u > 0` sharing the same strictly
positive Perron root `perronRoot A > 0`. -/
theorem perron_frobenius_exists_right_and_left [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsIrreducible A) :
    ∃ (v u : V → ℝ),
      (∀ i, 0 < v i) ∧ (∑ i : V, v i = 1) ∧
      (∀ i, 0 < u i) ∧ (∑ i : V, u i = 1) ∧
      0 < perronRoot A ∧ A *ᵥ v = perronRoot A • v ∧ Aᵀ *ᵥ u = perronRoot A • u := by
  obtain ⟨v, hv, hv1, hρ, hAv⟩ := perron_frobenius_exists_right_eigenvector hA
  obtain ⟨u, hu, hu1, _, hAu⟩ :=
    perron_frobenius_exists_right_eigenvector ((isIrreducible_transpose_iff A).mpr hA)
  rw [perronRoot_transpose_eq hA] at hAu
  exact ⟨v, u, hv, hv1, hu, hu1, hρ, hAv, hAu⟩

/-- **Exact Collatz–Wielandt Minimax Theorem:** for every irreducible nonnegative matrix `A`,
`max_{x > 0} cwLower A x = perronRoot A = min_{x > 0} cwUpper A x = max_{0 ≠ x ≥ 0} cwVal A x`. -/
theorem collatz_wielandt_minimax [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsIrreducible A) :
    sSup {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwLower A x} = perronRoot A ∧
    sInf {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper A x} = perronRoot A ∧
    sSup {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧ r = cwVal A x} =
      perronRoot A := by
  obtain ⟨v, hv, _, _, hAv⟩ := perron_frobenius_exists_right_eigenvector hA
  have hcwLow : cwLower A v = perronRoot A := by
    apply le_antisymm (cwLower_le_perronRoot hA.1 hv)
    rw [le_cwLower_iff A hv]
    intro i; rw [hAv, Pi.smul_apply, smul_eq_mul]
  have hcwVal : cwVal A v = perronRoot A := by
    rw [cwVal_eq_cwLower_of_pos A hv, hcwLow]
  have hne1 : {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwLower A x}.Nonempty :=
    ⟨cwLower A v, v, hv, rfl⟩
  have hne3 : {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧ r = cwVal A x}.Nonempty :=
    ⟨cwVal A v, v, fun i => le_of_lt (hv i), ⟨Classical.arbitrary V, hv _⟩, rfl⟩
  refine ⟨?_, rfl, ?_⟩
  · apply le_antisymm
    · apply csSup_le hne1
      rintro r ⟨x, hx, rfl⟩
      exact cwLower_le_perronRoot hA.1 hx
    · rw [← hcwLow]
      refine le_csSup ⟨perronRoot A, ?_⟩ ⟨v, hv, rfl⟩
      rintro r ⟨x, hx, rfl⟩
      exact cwLower_le_perronRoot hA.1 hx
  · apply le_antisymm
    · apply csSup_le hne3
      rintro r ⟨x, hx0, hxpos, rfl⟩
      exact cwVal_le_perronRoot hA.1 hx0 hxpos
    · rw [← hcwVal]
      refine le_csSup ⟨perronRoot A, ?_⟩
        ⟨v, fun i => le_of_lt (hv i), ⟨Classical.arbitrary V, hv _⟩, rfl⟩
      rintro r ⟨x, hx0, hxpos, rfl⟩
      exact cwVal_le_perronRoot hA.1 hx0 hxpos

/-- **Perron–Frobenius Simplicity & Uniqueness (Nonnegative Eigenvectors):**
for irreducible `A` with positive Perron eigenvector `v`, every nonzero nonnegative eigenvector
`w` of `A` has eigenvalue `perronRoot A`, is strictly positive, and is a positive scalar multiple
of `v`. -/
theorem perron_frobenius_unique_nonneg_eigenvector [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsIrreducible A)
    {v : V → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = perronRoot A • v)
    {w : V → ℝ} {μ : ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0) (hAw : A *ᵥ w = μ • w) :
    μ = perronRoot A ∧ (∀ i, 0 < w i) ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
  have hw_pos_ex : ∃ j, 0 < w j := by
    by_contra hall
    push Not at hall
    apply hw_ne
    ext i
    exact le_antisymm (hall i) (hw0 i)
  obtain ⟨_, u, _, _, hu, _, hρ_pos, _, hAu⟩ := perron_frobenius_exists_right_and_left hA
  have hμ_eq : μ = perronRoot A := by
    have hdot_pos : 0 < u ⬝ᵥ w := by
      obtain ⟨j, hj⟩ := hw_pos_ex
      exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hu i)) (hw0 i))
        ⟨j, Finset.mem_univ j, mul_pos (hu j) hj⟩
    have hswap : u ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ u) ⬝ᵥ w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hAw, hAu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hswap
    exact mul_right_cancel₀ (ne_of_gt hdot_pos) hswap
  subst hμ_eq
  -- Strict positivity of `w` via `(1 + A)^(n - 1) *ᵥ w = (1 + ρ)^(n - 1) • w`
  have hstrict_of_nonneg : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → (∃ j, 0 < z j) →
      A *ᵥ z = perronRoot A • z → ∀ i, 0 < z i := by
    intro z hz0 hzex hAz
    have h1 : ∀ k : ℕ, ((1 + A) ^ k) *ᵥ z = ((1 + perronRoot A) ^ k) • z := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.add_mulVec,
          Matrix.one_mulVec, hAz]
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_succ']
        ring
    have hB := h1 (Fintype.card V - 1)
    have hBpos := hA.isPos_one_add_pow.mulVec_pos hz0 hzex
    have hpow_pos : 0 < (1 + perronRoot A) ^ (Fintype.card V - 1) := by positivity
    intro i
    have hi := congr_fun hB i
    rw [Pi.smul_apply, smul_eq_mul] at hi
    exact pos_of_mul_pos_right (hi ▸ hBpos i) (le_of_lt hpow_pos)
  have hw_pos : ∀ i, 0 < w i := hstrict_of_nonneg w hw0 hw_pos_ex hAw
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => w i / v i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => w i / v i)
  have hc_pos : 0 < c := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty (fun i => w i / v i)
    rw [hi₀]; exact div_pos (hw_pos i₀) (hv i₀)
  let z : V → ℝ := w - c • v
  have hz0 : ∀ i, 0 ≤ z i := fun i => by
    have hle : c ≤ w i / v i := Finset.inf'_le (fun j => w j / v j) (Finset.mem_univ i)
    have hmul : c * v i ≤ w i := (le_div_iff₀ (hv i)).mp hle
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hzi₀ : z i₀ = 0 := by
    have heq : c = w i₀ / v i₀ := hi₀
    have hmul : c * v i₀ = w i₀ := (eq_div_iff (ne_of_gt (hv i₀))).mp heq
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hAz : A *ᵥ z = perronRoot A • z := by
    change A *ᵥ (w - c • v) = perronRoot A • (w - c • v)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAw, hAv, smul_sub, smul_comm]
  have hz_eq0 : z = 0 := by
    by_contra hzne
    have hzex : ∃ j, 0 < z j := by
      by_contra hall
      push Not at hall
      apply hzne
      ext i
      exact le_antisymm (hall i) (hz0 i)
    linarith [hstrict_of_nonneg z hz0 hzex hAz i₀]
  refine ⟨rfl, hw_pos, c, hc_pos, ?_⟩
  ext i
  have := congr_fun hz_eq0 i
  simp only [z, Pi.sub_apply, Pi.zero_apply] at this
  linarith

/-- **Perron–Frobenius Left-Eigenvector Simplicity & Uniqueness:**
dual statement for `Aᵀ`: every nonzero nonnegative left eigenvector `w` of irreducible `A` has
eigenvalue `perronRoot A`, is strictly positive, and is a positive scalar multiple of `u`. -/
theorem perron_frobenius_unique_nonneg_left_eigenvector [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsIrreducible A)
    {u : V → ℝ} (hu : ∀ i, 0 < u i) (hAu : Aᵀ *ᵥ u = perronRoot A • u)
    {w : V → ℝ} {μ : ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw_ne : w ≠ 0) (hAw : Aᵀ *ᵥ w = μ • w) :
    μ = perronRoot A ∧ (∀ i, 0 < w i) ∧ ∃ c : ℝ, 0 < c ∧ w = c • u := by
  have hAt : IsIrreducible Aᵀ := (isIrreducible_transpose_iff A).mpr hA
  have hρt : perronRoot Aᵀ = perronRoot A := perronRoot_transpose_eq hA
  rw [← hρt] at hAu ⊢
  exact perron_frobenius_unique_nonneg_eigenvector hAt hu hAu hw0 hw_ne hAw

/-- **Complex Eigenvalue Dominance:** for EVERY nonnegative matrix `A` (even reducible!) and every
complex eigenpair `(λ, z)` with `z ≠ 0` and `(A.map Complex.ofReal) *ᵥ z = λ • z`,
`‖λ‖ ≤ perronRoot A`. -/
theorem perron_frobenius_complex_eigenvalue_norm_le [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {lam : ℂ} {z : V → ℂ} (hz : z ≠ 0)
    (heig : (A.map Complex.ofReal) *ᵥ z = lam • z) :
    ‖lam‖ ≤ perronRoot A := by
  let az : V → ℝ := fun i => ‖z i‖
  have haz0 : ∀ i, 0 ≤ az i := fun i => norm_nonneg (z i)
  have haz_pos : ∃ j, 0 < az j := by
    by_contra hall
    push Not at hall
    apply hz
    ext i
    have h0 : ‖z i‖ = 0 := le_antisymm (hall i) (norm_nonneg (z i))
    exact norm_eq_zero.mp h0
  have hineq : ∀ i, ‖lam‖ * az i ≤ (A *ᵥ az) i := by
    intro i
    have hi := congr_fun heig i
    rw [Pi.smul_apply, smul_eq_mul] at hi
    calc ‖lam‖ * az i = ‖lam * z i‖ := (norm_mul lam (z i)).symm
      _ = ‖((A.map Complex.ofReal) *ᵥ z) i‖ := by rw [hi]
      _ = ‖∑ j : V, (A i j : ℂ) * z j‖ := rfl
      _ ≤ ∑ j : V, ‖(A i j : ℂ) * z j‖ := norm_sum_le _ _
      _ = (A *ᵥ az) i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
  have hcw : ‖lam‖ ≤ cwVal A az := (le_cwVal_iff_of_nonneg hA haz0 haz_pos ‖lam‖).mpr hineq
  exact hcw.trans (cwVal_le_perronRoot hA haz0 haz_pos)

/-- **Strict Entrywise Monotonicity:** if `0 ≤ A ≤ B`, `A ≠ B`, and `B` is irreducible, then
`perronRoot A < perronRoot B` strictly (even when `A` is reducible!). -/
theorem perron_frobenius_strict_mono [DecidableEq V] [Nonempty V] {A B : Matrix V V ℝ}
    (hA : IsNonneg A) (hB : IsIrreducible B) (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) :
    perronRoot A < perronRoot B := by
  obtain ⟨i₀, j₀, hij_ne⟩ : ∃ i j, A i j ≠ B i j := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    exact hall i j
  have hij_lt : A i₀ j₀ < B i₀ j₀ := lt_of_le_of_ne (hAB i₀ j₀) hij_ne
  -- Form the midpoint `M = (1/2) A + (1/2) B`, which is strictly below `B` and irreducible!
  let M : Matrix V V ℝ := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
  have hAM : ∀ i j, A i j ≤ M i j := fun i j => by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [hAB i j]
  have hMB : ∀ i j, M i j ≤ B i j := fun i j => by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [hAB i j]
  have hMB_lt : M i₀ j₀ < B i₀ j₀ := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith
  have hM_nn : IsNonneg M := (hA.smul (by norm_num)).add (hB.1.smul (by norm_num))
  have hhalfB_le : ∀ i j, ((1 / 2 : ℝ) • B) i j ≤ M i j := fun i j => by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [hA i j]
  have hM_irr : IsIrreducible M := by
    refine ⟨hM_nn, fun i j => ?_⟩
    obtain ⟨k, hk, hpos⟩ := hB.2 i j
    refine ⟨k, hk, ?_⟩
    have hpow := pow_le_pow_of_le (hB.1.smul (by norm_num)) hhalfB_le k i j
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul] at hpow
    have h1 : 0 < (1 / 2 : ℝ) ^ k * (B ^ k) i j := mul_pos (by positivity) hpos
    linarith
  obtain ⟨w, hw, _, _, hMw⟩ := perron_frobenius_exists_right_eigenvector hM_irr
  obtain ⟨_, u, _, _, hu, _, _, _, hBu⟩ := perron_frobenius_exists_right_and_left hB
  have hdot_pos : 0 < u ⬝ᵥ w :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hw i)) Finset.univ_nonempty
  have hstrict_sum : u ⬝ᵥ (M *ᵥ w) < u ⬝ᵥ (B *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => ?_) ?_
    · have h1 : M i j * w j ≤ B i j * w j := mul_le_mul_of_nonneg_right (hMB i j) (le_of_lt (hw j))
      nlinarith [hu i]
    · refine ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ => ?_) ?_⟩
      · have h1 : M i₀ j * w j ≤ B i₀ j * w j :=
          mul_le_mul_of_nonneg_right (hMB i₀ j) (le_of_lt (hw j))
        nlinarith [hu i₀]
      · refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
        have h1 : M i₀ j₀ * w j₀ < B i₀ j₀ * w j₀ :=
          mul_lt_mul_of_pos_right hMB_lt (hw j₀)
        nlinarith [hu i₀]
  have hswap : u ⬝ᵥ (B *ᵥ w) = (Bᵀ *ᵥ u) ⬝ᵥ w := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hMw, hswap, hBu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hstrict_sum
  have hlt_MB : perronRoot M < perronRoot B := by nlinarith
  exact lt_of_le_of_lt (perronRoot_mono hA hAM) hlt_MB

private lemma map_ofReal_pow [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) :
    (A ^ k).map Complex.ofReal = (A.map Complex.ofReal) ^ k := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma mulVec_pow_of_eigenvector [DecidableEq V] (M : Matrix V V ℂ) {lam : ℂ} {z : V → ℂ}
    (h : M *ᵥ z = lam • z) (k : ℕ) :
    (M ^ k) *ᵥ z = (lam ^ k) • z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ',
      mul_comm lam]

/-- Elementary complex triangle-inequality equality lemma: if `‖∑ j, w j‖ = ∑ j, ‖w j‖` and
`S = ∑ j, w j ≠ 0`, then every term is a nonnegative real multiple of `S / ‖S‖`. -/
private lemma complex_sum_norm_eq_imp_aligned {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (heq : ‖∑ j ∈ s, w j‖ = ∑ j ∈ s, ‖w j‖) (hS : ∑ j ∈ s, w j ≠ 0) :
    ∀ j ∈ s, w j = (‖w j‖ : ℂ) * ((∑ k ∈ s, w k) / (‖∑ k ∈ s, w k‖ : ℂ)) := by
  set S : ℂ := ∑ k ∈ s, w k
  have hSnorm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS
  have hterm_le : ∀ j ∈ s, (star S * w j).re ≤ ‖S‖ * ‖w j‖ := fun j _ => by
    calc (star S * w j).re ≤ ‖star S * w j‖ := Complex.re_le_norm _
      _ = ‖star S‖ * ‖w j‖ := norm_mul _ _
      _ = ‖S‖ * ‖w j‖ := by rw [norm_star]
  have hsum_eq : ∑ j ∈ s, (‖S‖ * ‖w j‖ - (star S * w j).re) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← heq, ← Complex.re_sum, ← Finset.mul_sum]
    have hSS : (star S * S).re = ‖S‖ * ‖S‖ := by
      have hns := Complex.normSq_eq_norm_sq S
      rw [Complex.normSq_apply] at hns
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith
    linarith
  intro j hj
  have hre_eq : (star S * w j).re = ‖S‖ * ‖w j‖ := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk => sub_nonneg.mpr (hterm_le k hk)).mp
      hsum_eq j hj
    linarith
  have hnorm_eq : ‖star S * w j‖ = ‖S‖ * ‖w j‖ := by rw [norm_mul, norm_star]
  have him_eq : (star S * w j).im = 0 := by
    have hsq := Complex.normSq_eq_norm_sq (star S * w j)
    rw [Complex.normSq_apply, hre_eq, hnorm_eq] at hsq
    nlinarith
  have hprod : star S * w j = ((‖S‖ * ‖w j‖ : ℝ) : ℂ) := by
    refine Complex.ext ?_ ?_
    · rw [hre_eq, Complex.ofReal_re]
    · rw [him_eq, Complex.ofReal_im]
  have hmul : (S * star S) * w j = S * ((‖S‖ * ‖w j‖ : ℝ) : ℂ) := by
    rw [mul_assoc, hprod]
  have hSS_c : S * star S = ((‖S‖ * ‖S‖ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [hSS_c] at hmul
  have hSnorm_c : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hSnorm_pos)
  apply mul_left_cancel₀ (mul_ne_zero hSnorm_c hSnorm_c)
  push_cast at hmul ⊢
  calc (‖S‖ : ℂ) * (‖S‖ : ℂ) * w j = S * ((‖S‖ : ℂ) * (‖w j‖ : ℂ)) := hmul
    _ = (‖S‖ : ℂ) * (‖S‖ : ℂ) * ((‖w j‖ : ℂ) * (S / (‖S‖ : ℂ))) := by
        field_simp [hSnorm_c]

/-- Helper: if `P` is strictly positive, `P *ᵥ v = μ • v`, `Pᵀ *ᵥ u = μ • u` with `u, v > 0`,
and `(P.map ofReal) *ᵥ z = η • z` with `z ≠ 0` and `‖η‖ = μ`, then `z` is a constant unit-phase
multiple of `fun i => (‖z i‖ : ℂ)`. -/
private lemma complex_eigenvector_phase_aligned_of_isPos [Nonempty V] {P : Matrix V V ℝ} (hP : IsPos P)
    {u : V → ℝ} (hu : ∀ i, 0 < u i) {μ : ℝ} (hPu : Pᵀ *ᵥ u = μ • u)
    {η : ℂ} {z : V → ℂ} (hz : z ≠ 0) (hPz : (P.map Complex.ofReal) *ᵥ z = η • z)
    (hnorm : ‖η‖ = μ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (∀ i, z i = (‖z i‖ : ℂ) * ζ) ∧ ∀ i, 0 < ‖z i‖ := by
  let az : V → ℝ := fun i => ‖z i‖
  have haz0 : ∀ i, 0 ≤ az i := fun i => norm_nonneg (z i)
  have haz_ex : ∃ j, 0 < az j := by
    by_contra hall
    push Not at hall
    apply hz
    ext i
    exact norm_eq_zero.mp (le_antisymm (hall i) (norm_nonneg (z i)))
  have hle : ∀ i, μ * az i ≤ (P *ᵥ az) i := fun i => by
    have hi := congr_fun hPz i
    rw [Pi.smul_apply, smul_eq_mul] at hi
    calc μ * az i = ‖η‖ * ‖z i‖ := by rw [hnorm]
      _ = ‖η * z i‖ := (norm_mul η (z i)).symm
      _ = ‖∑ j : V, (P i j : ℂ) * z j‖ := by rw [← hi]; rfl
      _ ≤ ∑ j : V, ‖(P i j : ℂ) * z j‖ := norm_sum_le _ _
      _ = (P *ᵥ az) i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hP i j))]
  have hsum0 : ∑ i : V, u i * ((P *ᵥ az) i - μ * az i) = 0 := by
    have hswap : ∑ i : V, u i * (P *ᵥ az) i = ∑ j : V, (Pᵀ *ᵥ u) j * az j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, hPu, Pi.smul_apply, smul_eq_mul]
    have : ∑ j : V, μ * u j * az j = ∑ j : V, u j * (μ * az j) :=
      Finset.sum_congr rfl fun j _ => by ring
    linarith
  have heq_all : ∀ i, μ * az i = (P *ᵥ az) i := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (le_of_lt (hu k)) (sub_nonneg.mpr (hle k))).mp hsum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with hui | hdiff
    · linarith [hu i]
    · linarith
  have hμ_pos : 0 < μ := by
    have hPaz := hP.mulVec_pos haz0 haz_ex (Classical.arbitrary V)
    rw [← heq_all] at hPaz
    exact pos_of_mul_pos_left hPaz (haz0 _)
  have haz_pos : ∀ i, 0 < az i := fun i => by
    have hPaz := hP.mulVec_pos haz0 haz_ex i
    rw [← heq_all i] at hPaz
    exact pos_of_mul_pos_right hPaz (le_of_lt hμ_pos)
  -- Pick `i₀` and apply `complex_sum_norm_eq_imp_aligned` to row `i₀`
  let i₀ : V := Classical.arbitrary V
  let w : V → ℂ := fun j => (P i₀ j : ℂ) * z j
  have hnorm_sum : ‖∑ j : V, w j‖ = ∑ j : V, ‖w j‖ := by
    have h1 : ∑ j : V, w j = η * z i₀ := by
      have hi := congr_fun hPz i₀
      simpa [w, Matrix.mulVec, dotProduct] using hi
    have h2 : ∑ j : V, ‖w j‖ = (P *ᵥ az) i₀ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hP i₀ j))]
    rw [h1, norm_mul, hnorm, h2, heq_all i₀]
  have hS_ne : ∑ j : V, w j ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_sum
    have hpos_sum : 0 < ∑ j : V, ‖w j‖ :=
      Finset.sum_pos (fun j _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hP i₀ j))]
        exact mul_pos (hP i₀ j) (haz_pos j)) Finset.univ_nonempty
    linarith
  let S : ℂ := ∑ k : V, w k
  let ζ : ℂ := S / (‖S‖ : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg S),
      div_self (ne_of_gt (norm_pos_iff.mpr hS_ne))]
  refine ⟨ζ, hζ_norm, fun j => ?_, haz_pos⟩
  have halign := complex_sum_norm_eq_imp_aligned Finset.univ w hnorm_sum hS_ne j (Finset.mem_univ j)
  have hP_ne : (P i₀ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hP i₀ j))
  have hw_norm : ‖w j‖ = P i₀ j * ‖z j‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hP i₀ j))]
  apply mul_left_cancel₀ hP_ne
  change w j = (P i₀ j : ℂ) * ((‖z j‖ : ℂ) * ζ)
  rw [halign, hw_norm]
  push_cast
  ring

/-- **Full Complex Geometric Simplicity of the Perron Root:** for any irreducible nonnegative
matrix `A` with Perron eigenvector `v > 0`, every complex eigenvector of `A` with eigenvalue
`perronRoot A` is a complex scalar multiple of `v`. -/
theorem perron_frobenius_complex_simple [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsIrreducible A)
    {v : V → ℝ} (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = perronRoot A • v)
    {z : V → ℂ} (hAz : (A.map Complex.ofReal) *ᵥ z = (perronRoot A : ℂ) • z) :
    ∃ c : ℂ, z = c • (fun i => (v i : ℂ)) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨_, u, _, _, hu, _, hρ_pos, _, hAu⟩ := perron_frobenius_exists_right_and_left hA
  let B : Matrix V V ℝ := (1 + A) ^ (Fintype.card V - 1)
  have hBpos : IsPos B := hA.isPos_one_add_pow
  have hBu : Bᵀ *ᵥ u = ((1 + perronRoot A) ^ (Fintype.card V - 1)) • u := by
    have h1 : ∀ k : ℕ, ((1 + Aᵀ) ^ k) *ᵥ u = ((1 + perronRoot A) ^ k) • u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.add_mulVec,
          Matrix.one_mulVec, hAu]
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pow_succ']
        ring
    have hBt : Bᵀ = (1 + Aᵀ) ^ (Fintype.card V - 1) := by
      dsimp only [B]
      rw [← pow_transpose, Matrix.transpose_add, Matrix.transpose_one]
    rw [hBt]
    exact h1 (Fintype.card V - 1)
  have hBz : (B.map Complex.ofReal) *ᵥ z =
      (((1 + perronRoot A) ^ (Fintype.card V - 1) : ℝ) : ℂ) • z := by
    have h1A : ((1 + A).map Complex.ofReal) *ᵥ z = ((1 + perronRoot A : ℝ) : ℂ) • z := by
      have hmap : (1 + A).map Complex.ofReal = 1 + A.map Complex.ofReal := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hmap, Matrix.add_mulVec, Matrix.one_mulVec, hAz]
      ext i; simp [add_mul]
    rw [map_ofReal_pow]
    simpa [Complex.ofReal_pow] using mulVec_pow_of_eigenvector _ h1A (Fintype.card V - 1)
  have hnorm : ‖(((1 + perronRoot A) ^ (Fintype.card V - 1) : ℝ) : ℂ)‖ =
      (1 + perronRoot A) ^ (Fintype.card V - 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨ζ, hζ_norm, halign, haz_pos⟩ :=
    complex_eigenvector_phase_aligned_of_isPos hBpos hu hBu hz hBz hnorm
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; linarith
  let az : V → ℝ := fun i => ‖z i‖
  have hAaz : A *ᵥ az = perronRoot A • az := by
    ext i
    have hi := congr_fun hAz i
    have hlhs : ((A.map Complex.ofReal) *ᵥ z) i = (((A *ᵥ az) i : ℝ) : ℂ) * ζ := by
      calc ((A.map Complex.ofReal) *ᵥ z) i
          = ∑ j : V, (A i j : ℂ) * ((az j : ℂ) * ζ) :=
            Finset.sum_congr rfl fun j _ => by
              change (A i j : ℂ) * z j = (A i j : ℂ) * ((‖z j‖ : ℂ) * ζ)
              conv_lhs => rw [halign j]
        _ = (∑ j : V, ((A i j * az j : ℝ) : ℂ)) * ζ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        _ = (((A *ᵥ az) i : ℝ) : ℂ) * ζ := by rw [← Complex.ofReal_sum]; rfl
    have hrhs : ((perronRoot A : ℂ) • z) i = ((perronRoot A * az i : ℝ) : ℂ) * ζ := by
      change (perronRoot A : ℂ) * z i = ((perronRoot A * ‖z i‖ : ℝ) : ℂ) * ζ
      conv_lhs => rw [halign i]
      push_cast
      ring
    rw [hlhs, hrhs] at hi
    exact Complex.ofReal_injective (mul_right_cancel₀ hζ_ne hi)
  have haz_ne : az ≠ 0 := fun h0 => by
    have := congr_fun h0 (Classical.arbitrary V)
    simp only [az, Pi.zero_apply] at this
    linarith [haz_pos (Classical.arbitrary V)]
  obtain ⟨_, _, c, _, hce⟩ :=
    perron_frobenius_unique_nonneg_eigenvector hA hv hAv (fun i => le_of_lt (haz_pos i)) haz_ne hAaz
  refine ⟨(c : ℂ) * ζ, ?_⟩
  ext i
  rw [halign i]
  have hci : az i = c * v i := congr_fun hce i
  simp only [az] at hci
  rw [hci]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- **Primitive Strict Dominance:** for every primitive matrix `A`, every complex eigenvalue
`λ ≠ perronRoot A` satisfies `‖λ‖ < perronRoot A` strictly. -/
theorem perron_frobenius_primitive_strict_dominance [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsPrimitive A)
    {lam : ℂ} {z : V → ℂ} (hz : z ≠ 0)
    (heig : (A.map Complex.ofReal) *ᵥ z = lam • z) (hne : lam ≠ (perronRoot A : ℂ)) :
    ‖lam‖ < perronRoot A := by
  have hle : ‖lam‖ ≤ perronRoot A := perron_frobenius_complex_eigenvalue_norm_le hA.1 hz heig
  refine lt_of_le_of_ne hle fun heq => hne ?_
  rcases hA with ⟨hnn, k, hk, hPk⟩
  have hIrr : IsIrreducible A := ⟨hnn, fun i j => ⟨k, hk, hPk i j⟩⟩
  obtain ⟨_, u, _, _, hu, _, hρ_pos, _, hAu⟩ := perron_frobenius_exists_right_and_left hIrr
  have hPu : (A ^ k)ᵀ *ᵥ u = ((perronRoot A) ^ k) • u := by
    rw [← pow_transpose]
    have hpow : ∀ m : ℕ, (Aᵀ ^ m) *ᵥ u = ((perronRoot A) ^ m) • u := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAu, smul_smul, pow_succ',
          mul_comm (perronRoot A)]
    exact hpow k
  have hPz : ((A ^ k).map Complex.ofReal) *ᵥ z = (lam ^ k) • z := by
    rw [map_ofReal_pow]
    exact mulVec_pow_of_eigenvector _ heig k
  have hnormk : ‖lam ^ k‖ = (perronRoot A) ^ k := by rw [norm_pow, heq]
  obtain ⟨ζ, hζ_norm, halign, haz_pos⟩ :=
    complex_eigenvector_phase_aligned_of_isPos hPk hu hPu hz hPz hnormk
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; linarith
  let i₀ : V := Classical.arbitrary V
  let az : V → ℝ := fun i => ‖z i‖
  have hi₀ := congr_fun heig i₀
  have hlhs : ((A.map Complex.ofReal) *ᵥ z) i₀ = (((A *ᵥ az) i₀ : ℝ) : ℂ) * ζ := by
    calc ((A.map Complex.ofReal) *ᵥ z) i₀
        = ∑ j : V, (A i₀ j : ℂ) * ((az j : ℂ) * ζ) :=
          Finset.sum_congr rfl fun j _ => by
            change (A i₀ j : ℂ) * z j = (A i₀ j : ℂ) * ((‖z j‖ : ℂ) * ζ)
            conv_lhs => rw [halign j]
      _ = (∑ j : V, ((A i₀ j * az j : ℝ) : ℂ)) * ζ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      _ = (((A *ᵥ az) i₀ : ℝ) : ℂ) * ζ := by rw [← Complex.ofReal_sum]; rfl
  have hrhs : (lam • z) i₀ = (lam * (az i₀ : ℂ)) * ζ := by
    change lam * z i₀ = (lam * (‖z i₀‖ : ℂ)) * ζ
    conv_lhs => rw [halign i₀]
    ring
  rw [hlhs, hrhs] at hi₀
  have hcancel : (((A *ᵥ az) i₀ : ℝ) : ℂ) = lam * (az i₀ : ℂ) := mul_right_cancel₀ hζ_ne hi₀
  have haz_ne : (az i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (haz_pos i₀))
  let r : ℝ := (A *ᵥ az) i₀ / az i₀
  have hlam_real : lam = (r : ℂ) := by
    apply mul_right_cancel₀ haz_ne
    rw [← hcancel]
    simp only [r, Complex.ofReal_div]
    field_simp [haz_ne]
  have hr_nn : 0 ≤ r := div_nonneg (hnn.mulVec_nonneg (fun j => le_of_lt (haz_pos j)) i₀)
    (le_of_lt (haz_pos i₀))
  have hr_eq : r = perronRoot A := by
    have := heq
    rw [hlam_real, Complex.norm_real, Real.norm_of_nonneg hr_nn] at this
    exact this
  rw [hlam_real, hr_eq]

/-- **Primitive Rank-1 Power Convergence Theorem (Dobrushin Oscillation Contraction):**
for every primitive matrix `A` with Perron eigenvectors `A *ᵥ v = ρ • v` (`v > 0`) and
`Aᵀ *ᵥ u = ρ • u` (`u > 0`), the normalized powers `(ρ⁻¹ • A) ^ m` converge entrywise to the
rank-1 projection `v i * u j / (u ⬝ᵥ v)`. -/
theorem perron_frobenius_primitive_power_converges [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsPrimitive A)
    {v u : V → ℝ} (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (hAv : A *ᵥ v = perronRoot A • v) (hAu : Aᵀ *ᵥ u = perronRoot A • u) (i j : V) :
    Filter.Tendsto (fun m : ℕ => (((perronRoot A)⁻¹ • A) ^ m) i j)
      Filter.atTop (nhds (v i * u j / (u ⬝ᵥ v))) := by
  rcases hA with ⟨hnn, k, hk, hPk⟩
  have hIrr : IsIrreducible A := ⟨hnn, fun a b => ⟨k, hk, hPk a b⟩⟩
  obtain ⟨_, _, _, hρ_pos, _⟩ := perron_frobenius_exists_right_eigenvector hIrr
  set ρ : ℝ := perronRoot A
  -- Similarity-transformed row-stochastic matrix `S i j = (v i)⁻¹ * (ρ⁻¹ * A i j) * v j`
  let S : Matrix V V ℝ := fun a b => (v a)⁻¹ * (ρ⁻¹ * A a b) * v b
  have hS_nn : IsNonneg S := fun a b => by
    have := hnn a b; have := hv a; have := hv b; positivity
  have hS_row : ∀ a, ∑ b : V, S a b = 1 := fun a => by
    have hsum : ∑ b : V, S a b = (v a)⁻¹ * ρ⁻¹ * (A *ᵥ v) a := by
      simp only [S, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, hAv, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt (hv a), ne_of_gt hρ_pos]
  have hS_pow_rel : ∀ m : ℕ, ∀ a b : V,
      (S ^ m) a b = (v a)⁻¹ * (((ρ⁻¹ • A) ^ m) a b) * v b := by
    intro m
    induction m with
    | zero =>
      intro a b
      by_cases hab : a = b
      · subst hab; simp [inv_mul_cancel₀ (ne_of_gt (hv a))]
      · simp [hab]
    | succ m ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      calc ∑ c : V, (S ^ m) a c * S c b
          = ∑ c : V, (v a)⁻¹ * (((ρ⁻¹ • A) ^ m) a c * (ρ⁻¹ * A c b)) * v b := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [ih a c]
              have hvc : v c ≠ 0 := ne_of_gt (hv c)
              simp only [S]
              field_simp [hvc]
        _ = (v a)⁻¹ * (∑ c : V, ((ρ⁻¹ • A) ^ m) a c * ((ρ⁻¹ • A) c b)) * v b := by
              simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  have hS_pow_row : ∀ m : ℕ, ∀ a : V, ∑ b : V, (S ^ m) a b = 1 := by
    intro m
    induction m with
    | zero => intro a; simp [Matrix.one_apply]
    | succ m ih =>
      intro a
      rw [pow_succ]
      simp_rw [Matrix.mul_apply]
      calc ∑ b : V, ∑ c : V, (S ^ m) a c * S c b
          = ∑ c : V, (S ^ m) a c * ∑ b : V, S c b := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ c : V, (S ^ m) a c * 1 := by simp_rw [hS_row]
        _ = 1 := by simp [ih a]
  -- Left stationary distribution `π a = u a * v a / (u ⬝ᵥ v)`
  have hZ_pos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun a _ => mul_pos (hu a) (hv a)) Finset.univ_nonempty
  let π : V → ℝ := fun a => u a * v a / (u ⬝ᵥ v)
  have hπ_nn : ∀ a, 0 ≤ π a := fun a => div_nonneg (mul_nonneg (le_of_lt (hu a)) (le_of_lt (hv a)))
    (le_of_lt hZ_pos)
  have hπ_sum : ∑ a : V, π a = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ_pos)
  have hπ_stat : Sᵀ *ᵥ π = π := by
    ext b
    change ∑ a : V, S a b * π a = π b
    simp only [S, π]
    have hterm : ∀ a : V, (v a)⁻¹ * (ρ⁻¹ * A a b) * v b * (u a * v a / (u ⬝ᵥ v)) =
        (ρ⁻¹ * v b / (u ⬝ᵥ v)) * (A a b * u a) := fun a => by
      have hva : v a ≠ 0 := ne_of_gt (hv a)
      field_simp [hva, ne_of_gt hZ_pos, ne_of_gt hρ_pos]
    simp_rw [hterm, ← Finset.mul_sum]
    have hcol : ∑ a : V, A a b * u a = (Aᵀ *ᵥ u) b := rfl
    rw [hcol, hAu, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hZ_pos, ne_of_gt hρ_pos]
  have hπ_pow_stat : ∀ m : ℕ, (S ^ m)ᵀ *ᵥ π = π := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← pow_transpose, pow_succ', ← Matrix.mulVec_mulVec, pow_transpose, ih, hπ_stat]
  -- Contraction factor `θ = 1 - |V| * δ ∈ [0, 1)` for `S ^ k`
  have hSk_pos : IsPos (S ^ k) := fun a b => by
    rw [hS_pow_rel k a b, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (mul_pos (inv_pos.mpr (hv a)) (mul_pos (by positivity) (hPk a b))) (hv b)
  let pairs : Finset (V × V) := Finset.univ
  have hpairs_ne : pairs.Nonempty := Finset.univ_nonempty
  let δ : ℝ := pairs.inf' hpairs_ne (fun p => (S ^ k) p.1 p.2)
  have hδ_pos : 0 < δ := by
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' hpairs_ne (fun p => (S ^ k) p.1 p.2)
    change 0 < pairs.inf' hpairs_ne (fun p => (S ^ k) p.1 p.2)
    rw [hp]; exact hSk_pos p.1 p.2
  have hδ_le : ∀ a b, δ ≤ (S ^ k) a b := fun a b =>
    Finset.inf'_le (fun p : V × V => (S ^ k) p.1 p.2) (Finset.mem_univ (a, b))
  let θ : ℝ := 1 - (Fintype.card V : ℝ) * δ
  have hθ_nn : 0 ≤ θ := by
    have hsum := hS_pow_row k (Classical.arbitrary V)
    have hle : (Fintype.card V : ℝ) * δ ≤ ∑ b : V, (S ^ k) (Classical.arbitrary V) b := by
      calc (Fintype.card V : ℝ) * δ = ∑ _b : V, δ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b : V, (S ^ k) (Classical.arbitrary V) b :=
            Finset.sum_le_sum fun b _ => hδ_le _ b
    linarith
  have hθ_lt1 : θ < 1 := by
    have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have : 0 < (Fintype.card V : ℝ) * δ := mul_pos hcard hδ_pos
    linarith
  -- Oscillation functional `osc x = max x - min x`
  let maxV : (V → ℝ) → ℝ := fun x => Finset.univ.sup' Finset.univ_nonempty x
  let minV : (V → ℝ) → ℝ := fun x => Finset.univ.inf' Finset.univ_nonempty x
  let osc : (V → ℝ) → ℝ := fun x => maxV x - minV x
  have hosc_step : ∀ x : V → ℝ, osc (S *ᵥ x) ≤ osc x := by
    intro x
    have hmax : maxV (S *ᵥ x) ≤ maxV x := by
      rw [Finset.sup'_le_iff]
      intro a _
      calc (S *ᵥ x) a ≤ ∑ b : V, S a b * maxV x :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ b)) (hS_nn a b)
        _ = maxV x := by rw [← Finset.sum_mul, hS_row a, one_mul]
    have hmin : minV x ≤ minV (S *ᵥ x) := by
      rw [Finset.le_inf'_iff]
      intro a _
      calc minV x = ∑ b : V, S a b * minV x := by rw [← Finset.sum_mul, hS_row a, one_mul]
        _ ≤ (S *ᵥ x) a :=
            Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ b)) (hS_nn a b)
    linarith
  have hosc_contract : ∀ x : V → ℝ, osc ((S ^ k) *ᵥ x) ≤ θ * osc x := by
    intro x
    have hrem_sum : ∀ a, ∑ b : V, ((S ^ k) a b - δ) = θ := fun a => by
      simp only [Finset.sum_sub_distrib, hS_pow_row k a, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, θ]
    have hsplit : ∀ a, ((S ^ k) *ᵥ x) a =
        (∑ b : V, ((S ^ k) a b - δ) * x b) + δ * ∑ b : V, x b := fun a => by
      simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    have hmax : maxV ((S ^ k) *ᵥ x) ≤ θ * maxV x + δ * ∑ b : V, x b := by
      rw [Finset.sup'_le_iff]
      intro a _
      rw [hsplit a]
      have h1 : ∑ b : V, ((S ^ k) a b - δ) * x b ≤ ∑ b : V, ((S ^ k) a b - δ) * maxV x :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ b))
            (sub_nonneg.mpr (hδ_le a b))
      rw [← Finset.sum_mul, hrem_sum a] at h1
      linarith
    have hmin : θ * minV x + δ * ∑ b : V, x b ≤ minV ((S ^ k) *ᵥ x) := by
      rw [Finset.le_inf'_iff]
      intro a _
      rw [hsplit a]
      have h1 : ∑ b : V, ((S ^ k) a b - δ) * minV x ≤ ∑ b : V, ((S ^ k) a b - δ) * x b :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (Finset.inf'_le x (Finset.mem_univ b))
            (sub_nonneg.mpr (hδ_le a b))
      rw [← Finset.sum_mul, hrem_sum a] at h1
      linarith
    have : maxV ((S ^ k) *ᵥ x) - minV ((S ^ k) *ᵥ x) ≤ θ * (maxV x - minV x) := by linarith
    exact this
  have hosc_pow : ∀ m : ℕ, ∀ x : V → ℝ, osc ((S ^ m) *ᵥ x) ≤ θ ^ (m / k) * osc x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x
      by_cases hmk : m < k
      · have hdiv : m / k = 0 := Nat.div_eq_of_lt hmk
        rw [hdiv, pow_zero, one_mul]
        clear hdiv hmk ih
        induction m with
        | zero => simp
        | succ m' ih' =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact (hosc_step _).trans ih'
      · have hge : k ≤ m := le_of_not_gt hmk
        have hlt : m - k < m := by omega
        have hdiv : m / k = (m - k) / k + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel hge]
          exact Nat.add_div_right (m - k) (by omega)
        have hm_eq : m = k + (m - k) := by omega
        rw [hm_eq, pow_add, ← Matrix.mulVec_mulVec, ← hm_eq, hdiv, pow_succ']
        calc osc ((S ^ k) *ᵥ ((S ^ (m - k)) *ᵥ x))
            ≤ θ * osc ((S ^ (m - k)) *ᵥ x) := hosc_contract _
          _ ≤ θ * (θ ^ ((m - k) / k) * osc x) :=
              mul_le_mul_of_nonneg_left (ih (m - k) hlt x) hθ_nn
          _ = θ * θ ^ ((m - k) / k) * osc x := by ring
  -- Apply to standard basis vector `e_j`
  let ej : V → ℝ := fun b => if b = j then 1 else 0
  have hS_ej : ∀ m : ℕ, ((S ^ m) *ᵥ ej) i = (S ^ m) i j := fun m => by
    simp [Matrix.mulVec, dotProduct, ej]
  have hπ_ej : π ⬝ᵥ ej = π j := by simp [dotProduct, ej]
  have hdist : ∀ m : ℕ, |(S ^ m) i j - π j| ≤ θ ^ (m / k) * osc ej := fun m => by
    let y : V → ℝ := (S ^ m) *ᵥ ej
    have hmean : π ⬝ᵥ y = π j := by
      have hswap : π ⬝ᵥ ((S ^ m) *ᵥ ej) = ((S ^ m)ᵀ *ᵥ π) ⬝ᵥ ej := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rw [hswap, hπ_pow_stat m, hπ_ej]
    have hmin_le : minV y ≤ π j := by
      rw [← hmean]
      calc minV y = ∑ a : V, π a * minV y := by rw [← Finset.sum_mul, hπ_sum, one_mul]
        _ ≤ ∑ a : V, π a * y a :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le y (Finset.mem_univ a)) (hπ_nn a)
    have hle_max : π j ≤ maxV y := by
      rw [← hmean]
      calc ∑ a : V, π a * y a ≤ ∑ a : V, π a * maxV y :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (Finset.le_sup' y (Finset.mem_univ a)) (hπ_nn a)
        _ = maxV y := by rw [← Finset.sum_mul, hπ_sum, one_mul]
    have hyi_min : minV y ≤ y i := Finset.inf'_le y (Finset.mem_univ i)
    have hyi_max : y i ≤ maxV y := Finset.le_sup' y (Finset.mem_univ i)
    have habs : |y i - π j| ≤ osc y := by
      rw [abs_le]
      constructor <;> linarith
    have hbound := hosc_pow m ej
    change |(S ^ m *ᵥ ej) i - π j| ≤ osc ((S ^ m) *ᵥ ej) at habs
    rw [hS_ej m] at habs
    exact habs.trans hbound
  -- `θ ^ (m / k) → 0` as `m → ∞`
  have hdiv_top : Filter.Tendsto (fun m : ℕ => m / k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro N
    refine ⟨N * k, fun m hm => ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hm
  have hθ_tendsto : Filter.Tendsto (fun m : ℕ => θ ^ (m / k)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt1).comp hdiv_top
  have hS_tendsto : Filter.Tendsto (fun m : ℕ => (S ^ m) i j) Filter.atTop (nhds (π j)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmul_tendsto : Filter.Tendsto (fun m : ℕ => θ ^ (m / k) * osc ej) Filter.atTop (nhds 0) := by
      simpa using hθ_tendsto.mul_const (osc ej)
    rw [Metric.tendsto_atTop] at hmul_tendsto
    obtain ⟨N, hN⟩ := hmul_tendsto ε hε
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero] at h1
    have hnn_rhs : 0 ≤ θ ^ (m / k) * osc ej := by
      have hosc_nn : 0 ≤ osc ej := by
        have := Finset.inf'_le ej (Finset.mem_univ i)
        have := Finset.le_sup' ej (Finset.mem_univ i)
        linarith
      exact mul_nonneg (pow_nonneg hθ_nn _) hosc_nn
    rw [abs_of_nonneg hnn_rhs] at h1
    exact lt_of_le_of_lt (hdist m) h1
  -- Undo similarity `((ρ⁻¹ • A) ^ m) i j = v i * (S ^ m) i j * (v j)⁻¹`
  have hundo : ∀ m : ℕ, (((ρ⁻¹ • A) ^ m) i j) = v i * (S ^ m) i j * (v j)⁻¹ := fun m => by
    rw [hS_pow_rel m i j]
    field_simp [ne_of_gt (hv i), ne_of_gt (hv j)]
  have htarget : v i * π j * (v j)⁻¹ = v i * u j / (u ⬝ᵥ v) := by
    simp only [π]
    field_simp [ne_of_gt (hv j), ne_of_gt hZ_pos]
  simp_rw [hundo]
  rw [← htarget]
  exact (hS_tendsto.const_mul (v i)).mul_const (v j)⁻¹

end PerronFrobenius

/-! ## Section 2: Birkhoff–von Neumann Theorem (Doubly Stochastic Polytope) -/

section BirkhoffVonNeumann

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A real square matrix is doubly stochastic if it is entrywise nonnegative and every row and
column sums to `1`. -/
def IsDoublyStochastic (P : Matrix V V ℝ) : Prop :=
  IsNonneg P ∧ (∀ i : V, ∑ j : V, P i j = 1) ∧ (∀ j : V, ∑ i : V, P i j = 1)

/-- Permutation matrix associated with `σ : Equiv.Perm V`: `1` at `(i, σ i)` and `0` elsewhere. -/
def permMatrix (σ : Equiv.Perm V) : Matrix V V ℝ :=
  fun i j => if σ i = j then 1 else 0

omit [Fintype V] in
@[simp]
lemma permMatrix_apply (σ : Equiv.Perm V) (i j : V) :
    permMatrix σ i j = if σ i = j then 1 else 0 := rfl

omit [Fintype V] in
lemma permMatrix_isNonneg (σ : Equiv.Perm V) : IsNonneg (permMatrix σ) := by
  intro i j; unfold permMatrix; split_ifs <;> norm_num

lemma permMatrix_isDoublyStochastic (σ : Equiv.Perm V) : IsDoublyStochastic (permMatrix σ) := by
  refine ⟨permMatrix_isNonneg σ, fun i => ?_, fun j => ?_⟩
  · simp [permMatrix]
  · have hbij : ∀ i : V, (σ i = j ↔ i = σ.symm j) := fun i => (Equiv.eq_symm_apply σ).symm
    simp [permMatrix, hbij]

lemma sum_mul_permMatrix (W : Matrix V V ℝ) (σ : Equiv.Perm V) :
    ∑ i : V, ∑ j : V, W i j * permMatrix σ i j = ∑ i : V, W i (σ i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [permMatrix]

/-- **Hall Marriage Peeling Lemma:** every nonnegative matrix with equal positive row and column
sums `s > 0` admits a permutation `σ : Equiv.Perm V` whose diagonal entries are all strictly
positive (`∀ i, 0 < A i (σ i)`). -/
theorem exists_pos_perm_of_scaled_doublyStochastic {A : Matrix V V ℝ} {s : ℝ}
    (hs : 0 < s) (hnn : IsNonneg A)
    (hrow : ∀ i : V, ∑ j : V, A i j = s) (hcol : ∀ j : V, ∑ i : V, A i j = s) :
    ∃ σ : Equiv.Perm V, ∀ i : V, 0 < A i (σ i) := by
  let t : V → Finset V := fun i => Finset.univ.filter fun j => 0 < A i j
  have hHall : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := by
    intro S
    let T : Finset V := S.biUnion t
    have hsum_row : ∑ i ∈ S, ∑ j ∈ T, A i j = (S.card : ℝ) * s := by
      have hinner : ∀ i ∈ S, ∑ j ∈ T, A i j = s := by
        intro i hi
        rw [← hrow i]
        refine Finset.sum_subset (Finset.subset_univ T) fun j _ hjT => ?_
        have hnot : j ∉ t i := fun hmem => hjT (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        exact le_antisymm hnot (hnn i j)
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    have hsum_le : ∑ i ∈ S, ∑ j ∈ T, A i j ≤ (T.card : ℝ) * s := by
      calc ∑ i ∈ S, ∑ j ∈ T, A i j
          ≤ ∑ i : V, ∑ j ∈ T, A i j :=
            Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => hnn i j
        _ = ∑ j ∈ T, ∑ i : V, A i j := Finset.sum_comm
        _ = ∑ _j ∈ T, s := Finset.sum_congr rfl fun j _ => hcol j
        _ = (T.card : ℝ) * s := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcast : (S.card : ℝ) ≤ (T.card : ℝ) := by nlinarith
    exact_mod_cast hcast
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hfbij, fun i => ?_⟩
  have := hft i
  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

private lemma birkhoff_scaled [Nonempty V] {s : ℝ} (hs : 0 ≤ s) {A : Matrix V V ℝ}
    (hnn : IsNonneg A) (hrow : ∀ i : V, ∑ j : V, A i j = s)
    (hcol : ∀ j : V, ∑ i : V, A i j = s) :
    ∃ (S : Finset (Equiv.Perm V)) (c : Equiv.Perm V → ℝ),
      (∀ σ ∈ S, 0 < c σ) ∧ ∑ σ ∈ S, c σ = s ∧ A = ∑ σ ∈ S, c σ • permMatrix σ := by
  let supp : Matrix V V ℝ → Finset (V × V) := fun M =>
    Finset.univ.filter fun p : V × V => 0 < M p.1 p.2
  suffices h : ∀ n : ℕ, ∀ (s : ℝ), 0 ≤ s → ∀ (A : Matrix V V ℝ),
      (supp A).card = n → IsNonneg A →
      (∀ i : V, ∑ j : V, A i j = s) → (∀ j : V, ∑ i : V, A i j = s) →
      ∃ (S : Finset (Equiv.Perm V)) (c : Equiv.Perm V → ℝ),
        (∀ σ ∈ S, 0 < c σ) ∧ ∑ σ ∈ S, c σ = s ∧ A = ∑ σ ∈ S, c σ • permMatrix σ from
    h (supp A).card s hs A rfl hnn hrow hcol
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs A hcard hnn hrow hcol
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · refine ⟨∅, fun _ => 0, by simp, by simp, ?_⟩
      ext i j
      simp only [Finset.sum_empty, Matrix.zero_apply]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn i k).mp (hrow i) j (Finset.mem_univ j)
    · obtain ⟨σ, hσ⟩ := exists_pos_perm_of_scaled_doublyStochastic hs_pos hnn hrow hcol
      let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => A i (σ i))
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => A i (σ i))
      have hα_pos : 0 < α := by
        change 0 < Finset.univ.inf' Finset.univ_nonempty (fun i => A i (σ i))
        rw [hi₀]; exact hσ i₀
      have hα_le : ∀ i, α ≤ A i (σ i) := fun i =>
        Finset.inf'_le (fun k => A k (σ k)) (Finset.mem_univ i)
      have hα_le_s : α ≤ s := by
        calc α ≤ A i₀ (σ i₀) := hα_le i₀
          _ ≤ ∑ j : V, A i₀ j :=
              Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ (σ i₀))
          _ = s := hrow i₀
      let A' : Matrix V V ℝ := A - α • permMatrix σ
      have hA'_nn : IsNonneg A' := fun i j => by
        simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply]
        split_ifs with h
        · subst h; linarith [hα_le i]
        · linarith [hnn i j]
      have hA'_row : ∀ i, ∑ j : V, A' i j = s - α := fun i => by
        simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, (permMatrix_isDoublyStochastic σ).2.1 i, mul_one, hrow i]
      have hA'_col : ∀ j, ∑ i : V, A' i j = s - α := fun j => by
        simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, (permMatrix_isDoublyStochastic σ).2.2 j, mul_one, hcol j]
      have hsupp_ssub : supp A' ⊂ supp A := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hp
          have : 0 ≤ α * permMatrix σ p.1 p.2 :=
            mul_nonneg (le_of_lt hα_pos) (permMatrix_isNonneg σ p.1 p.2)
          linarith
        · intro heq
          have hmem : (i₀, σ i₀) ∈ supp A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ i₀⟩
          rw [← heq] at hmem
          have hmem' : 0 < A' i₀ (σ i₀) := (Finset.mem_filter.mp hmem).2
          simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply,
            ↓reduceIte, mul_one] at hmem'
          have : α = A i₀ (σ i₀) := hi₀
          linarith
      have hcard_lt : (supp A').card < n := by
        rw [← hcard]; exact Finset.card_lt_card hsupp_ssub
      obtain ⟨S', c', hc'_pos, hc'_sum, hA'_eq⟩ :=
        ih (supp A').card hcard_lt (s - α) (sub_nonneg.mpr hα_le_s) A' rfl hA'_nn hA'_row hA'_col
      have hσ_not : σ ∉ S' := by
        intro hmem
        have h0 : A' i₀ (σ i₀) = 0 := by
          simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply,
            ↓reduceIte, mul_one]
          have : α = A i₀ (σ i₀) := hi₀
          linarith
        rw [hA'_eq, Matrix.sum_apply] at h0
        have hpos_sum : 0 < ∑ τ ∈ S', (c' τ • permMatrix τ) i₀ (σ i₀) :=
          Finset.sum_pos' (fun τ hτ => by
            rw [Matrix.smul_apply, smul_eq_mul]
            exact mul_nonneg (le_of_lt (hc'_pos τ hτ)) (permMatrix_isNonneg τ i₀ (σ i₀)))
            ⟨σ, hmem, by simp [hc'_pos σ hmem]⟩
        linarith
      refine ⟨insert σ S', fun τ => if τ = σ then α else c' τ, ?_, ?_, ?_⟩
      · intro τ hτ
        rcases Finset.mem_insert.mp hτ with rfl | hτ'
        · simp [hα_pos]
        · have hne : τ ≠ σ := fun heq => hσ_not (heq ▸ hτ')
          simp [hne, hc'_pos τ hτ']
      · rw [Finset.sum_insert hσ_not]
        simp only [↓reduceIte]
        have hcongr : ∑ τ ∈ S', (if τ = σ then α else c' τ) = ∑ τ ∈ S', c' τ :=
          Finset.sum_congr rfl fun τ hτ => by
            have hne : τ ≠ σ := fun heq => hσ_not (heq ▸ hτ)
            simp [hne]
        rw [hcongr, hc'_sum]
        ring
      · rw [Finset.sum_insert hσ_not]
        simp only [↓reduceIte]
        have hcongr : ∑ τ ∈ S', (if τ = σ then α else c' τ) • permMatrix τ =
            ∑ τ ∈ S', c' τ • permMatrix τ :=
          Finset.sum_congr rfl fun τ hτ => by
            have hne : τ ≠ σ := fun heq => hσ_not (heq ▸ hτ)
            simp [hne]
        rw [hcongr, ← hA'_eq]
        simp [A']

/-- **Birkhoff–von Neumann Theorem (1946):** every doubly stochastic matrix `P` is a finite convex
combination of permutation matrices with strictly positive weights. -/
theorem birkhoff_von_neumann {P : Matrix V V ℝ} (hP : IsDoublyStochastic P) :
    ∃ (S : Finset (Equiv.Perm V)) (c : Equiv.Perm V → ℝ),
      (∀ σ ∈ S, 0 < c σ) ∧ ∑ σ ∈ S, c σ = 1 ∧ P = ∑ σ ∈ S, c σ • permMatrix σ := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · refine ⟨{1}, fun _ => 1, by simp, by simp, ?_⟩
    ext i; exact isEmptyElim i
  · exact birkhoff_scaled zero_le_one hP.1 hP.2.1 hP.2.2

/-- Every permutation matrix is an extreme point of the Birkhoff polytope of doubly stochastic
matrices. -/
theorem permMatrix_isExtreme (σ : Equiv.Perm V) {P Q : Matrix V V ℝ}
    (hP : IsDoublyStochastic P) (hQ : IsDoublyStochastic Q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (heq : permMatrix σ = (1 - t) • P + t • Q) :
    P = permMatrix σ ∧ Q = permMatrix σ := by
  have hoff : ∀ i j, j ≠ σ i → P i j = 0 ∧ Q i j = 0 := by
    intro i j hne
    have h := congr_fun (congr_fun heq i) j
    simp only [permMatrix_apply, hne.symm, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at h
    have h1 : 0 ≤ (1 - t) * P i j := mul_nonneg (by linarith) (hP.1 i j)
    have h2 : 0 ≤ t * Q i j := mul_nonneg (le_of_lt ht0) (hQ.1 i j)
    have hP0 : (1 - t) * P i j = 0 := by linarith
    have hQ0 : t * Q i j = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hP0).resolve_left (by linarith),
      (mul_eq_zero.mp hQ0).resolve_left (ne_of_gt ht0)⟩
  constructor
  · ext i j
    by_cases h : σ i = j
    · subst h
      have hsum := hP.2.1 i
      rw [Finset.sum_eq_single (σ i) (fun b _ hb => (hoff i b hb).1)
        (fun hnot => False.elim (hnot (Finset.mem_univ _)))] at hsum
      simp [permMatrix_apply, hsum]
    · simp [permMatrix_apply, h, (hoff i j (Ne.symm h)).1]
  · ext i j
    by_cases h : σ i = j
    · subst h
      have hsum := hQ.2.1 i
      rw [Finset.sum_eq_single (σ i) (fun b _ hb => (hoff i b hb).2)
        (fun hnot => False.elim (hnot (Finset.mem_univ _)))] at hsum
      simp [permMatrix_apply, hsum]
    · simp [permMatrix_apply, h, (hoff i j (Ne.symm h)).2]

/-- **Extreme-Point Characterization of the Birkhoff Polytope:** a doubly stochastic matrix `P` is
an extreme point of the Birkhoff polytope if and only if `P` is a permutation matrix. -/
theorem isExtreme_doublyStochastic_iff_permMatrix {P : Matrix V V ℝ} (hP : IsDoublyStochastic P) :
    (∀ Q R : Matrix V V ℝ, IsDoublyStochastic Q → IsDoublyStochastic R →
      ∀ t : ℝ, 0 < t → t < 1 → P = (1 - t) • Q + t • R → Q = P ∧ R = P) ↔
      ∃ σ : Equiv.Perm V, P = permMatrix σ := by
  constructor
  · intro hext
    obtain ⟨S, c, hc_pos, hc_sum, hPeq⟩ := birkhoff_von_neumann hP
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      subst h; simp at hc_sum
    obtain ⟨σ, hσ⟩ := hSne
    refine ⟨σ, ?_⟩
    have hcσ_le : c σ ≤ 1 := by
      rw [← hc_sum]
      exact Finset.single_le_sum (fun τ hτ => le_of_lt (hc_pos τ hτ)) hσ
    rcases eq_or_lt_of_le hcσ_le with hc1 | hclt1
    · have hrest0 : ∑ τ ∈ S.erase σ, c τ = 0 := by
        have := Finset.add_sum_erase S c hσ
        linarith
      have hS_eq : S = {σ} := by
        ext τ
        simp only [Finset.mem_singleton]
        constructor
        · intro hτ
          by_contra hne
          have hmem : τ ∈ S.erase σ := Finset.mem_erase.mpr ⟨hne, hτ⟩
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
            le_of_lt (hc_pos x (Finset.mem_of_mem_erase hx))).mp hrest0 τ hmem
          linarith [hc_pos τ hτ]
        · rintro rfl; exact hσ
      rw [hPeq, hS_eq, Finset.sum_singleton, hc1, one_smul]
    · set t : ℝ := c σ
      have ht0 : 0 < t := hc_pos σ hσ
      have h1mt : 0 < 1 - t := by linarith
      let Q : Matrix V V ℝ := (1 - t)⁻¹ • ∑ τ ∈ S.erase σ, c τ • permMatrix τ
      have hrest_sum : ∑ τ ∈ S.erase σ, c τ = 1 - t := by
        have := Finset.add_sum_erase S c hσ
        linarith
      have hQ_ds : IsDoublyStochastic Q := by
        refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
        · simp only [Q, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
          refine mul_nonneg (inv_nonneg.mpr (le_of_lt h1mt)) (Finset.sum_nonneg fun τ hτ => ?_)
          exact mul_nonneg (le_of_lt (hc_pos τ (Finset.mem_of_mem_erase hτ)))
            (permMatrix_isNonneg τ i j)
        · simp only [Q, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ τ ∈ S.erase σ, ∑ j : V, c τ * permMatrix τ i j = c τ := fun τ _ => by
            rw [← Finset.mul_sum, (permMatrix_isDoublyStochastic τ).2.1 i, mul_one]
          rw [Finset.sum_congr rfl hinner, hrest_sum, inv_mul_cancel₀ (ne_of_gt h1mt)]
        · simp only [Q, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          have hinner : ∀ τ ∈ S.erase σ, ∑ i : V, c τ * permMatrix τ i j = c τ := fun τ _ => by
            rw [← Finset.mul_sum, (permMatrix_isDoublyStochastic τ).2.2 j, mul_one]
          rw [Finset.sum_congr rfl hinner, hrest_sum, inv_mul_cancel₀ (ne_of_gt h1mt)]
      have hcomb : P = (1 - t) • Q + t • permMatrix σ := by
        rw [hPeq, ← Finset.add_sum_erase _ _ hσ, add_comm]
        simp only [Q, smul_smul, mul_inv_cancel₀ (ne_of_gt h1mt), one_smul, t]
      exact (hext Q (permMatrix σ) hQ_ds (permMatrix_isDoublyStochastic σ) t ht0 hclt1 hcomb).2.symm
  · rintro ⟨σ, rfl⟩ Q R hQ hR t ht0 ht1 heq
    exact permMatrix_isExtreme σ hQ hR ht0 ht1 heq

/-- Every doubly stochastic matrix has strictly positive permanent (`0 < Matrix.permanent P`). -/
theorem permanent_pos_of_isDoublyStochastic {P : Matrix V V ℝ} (hP : IsDoublyStochastic P) :
    0 < Matrix.permanent P := by
  obtain ⟨σ, hσ⟩ := exists_pos_perm_of_scaled_doublyStochastic zero_lt_one hP.1 hP.2.1 hP.2.2
  unfold Matrix.permanent
  refine Finset.sum_pos' (fun τ _ => Finset.prod_nonneg fun i _ => hP.1 (τ i) i)
    ⟨σ.symm, Finset.mem_univ _, ?_⟩
  refine Finset.prod_pos fun i _ => ?_
  have h := hσ (σ.symm i)
  rwa [Equiv.apply_symm_apply] at h

/-- **Birkhoff Linear-Program Corollary:** every linear functional over doubly stochastic matrices
is bounded above by its maximum over permutation matrices. -/
theorem sum_mul_le_max_perm_of_isDoublyStochastic (W : Matrix V V ℝ) {P : Matrix V V ℝ}
    (hP : IsDoublyStochastic P) :
    ∑ i : V, ∑ j : V, W i j * P i j ≤
      Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm V => ∑ i : V, W i (σ i)) := by
  obtain ⟨S, c, hc_pos, hc_sum, hPeq⟩ := birkhoff_von_neumann hP
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun σ : Equiv.Perm V => ∑ i : V, W i (σ i))
  have hexpand : ∑ i : V, ∑ j : V, W i j * P i j =
      ∑ σ ∈ S, c σ * ∑ i : V, W i (σ i) := by
    rw [hPeq]
    calc ∑ i : V, ∑ j : V, W i j * (∑ σ ∈ S, c σ • permMatrix σ) i j
        = ∑ i : V, ∑ j : V, ∑ σ ∈ S, c σ * (W i j * permMatrix σ i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Matrix.smul_apply, smul_eq_mul]; ring
      _ = ∑ σ ∈ S, c σ * ∑ i : V, ∑ j : V, W i j * permMatrix σ i j := by
            trans (∑ i : V, ∑ σ ∈ S, ∑ j : V, c σ * (W i j * permMatrix σ i j))
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              simp only [Finset.mul_sum]
      _ = ∑ σ ∈ S, c σ * ∑ i : V, W i (σ i) :=
            Finset.sum_congr rfl fun σ _ => by rw [sum_mul_permMatrix]
  rw [hexpand]
  calc ∑ σ ∈ S, c σ * ∑ i : V, W i (σ i)
      ≤ ∑ σ ∈ S, c σ * M := Finset.sum_le_sum fun σ hσ =>
          mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun τ : Equiv.Perm V => ∑ i : V, W i (τ i)) (Finset.mem_univ σ))
            (le_of_lt (hc_pos σ hσ))
    _ = M := by rw [← Finset.sum_mul, hc_sum, one_mul]

end BirkhoffVonNeumann

/-! ## Section 3: Sinkhorn–Knopp Matrix Scaling & Entropic Variational Duality -/

section SinkhornKnopp

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two-sided diagonal matrix scaling `(D₁ A D₂)_{ij} = d₁ i * A i j * d₂ j`. -/
def diagScale (d₁ d₂ : V → ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => d₁ i * A i j * d₂ j

omit [Fintype V] [DecidableEq V] in
@[simp]
lemma diagScale_apply (d₁ d₂ : V → ℝ) (A : Matrix V V ℝ) (i j : V) :
    diagScale d₁ d₂ A i j = d₁ i * A i j * d₂ j := rfl

omit [Fintype V] [DecidableEq V] in
lemma diagScale_isNonneg {d₁ d₂ : V → ℝ} (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ j, 0 ≤ d₂ j)
    {A : Matrix V V ℝ} (hA : IsNonneg A) : IsNonneg (diagScale d₁ d₂ A) :=
  fun i j => mul_nonneg (mul_nonneg (hd₁ i) (hA i j)) (hd₂ j)

/-- Total support condition (Sinkhorn–Knopp 1967): `A` is nonnegative, admits at least one
positive permutation diagonal, and every positive entry `(i, j)` lies on some positive permutation
diagonal. -/
def HasTotalSupport (A : Matrix V V ℝ) : Prop :=
  IsNonneg A ∧
  (∃ σ : Equiv.Perm V, ∀ i : V, 0 < A i (σ i)) ∧
  ∀ i j : V, 0 < A i j → ∃ σ : Equiv.Perm V, σ i = j ∧ ∀ k : V, 0 < A k (σ k)

omit [Fintype V] in
/-- Every strictly entrywise positive matrix has total support. -/
theorem IsPos.hasTotalSupport {A : Matrix V V ℝ} (hA : IsPos A) : HasTotalSupport A := by
  refine ⟨hA.isNonneg, ⟨1, fun i => hA i i⟩, fun i j _ => ?_⟩
  exact ⟨Equiv.swap i j, Equiv.swap_apply_left i j, fun k => hA k _⟩

/-- Support-restricted relative entropy `∑_{(i,j) : A i j > 0} Q i j * log (Q i j / A i j)`. -/
noncomputable def relEntropy (A Q : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, if 0 < A i j then Q i j * Real.log (Q i j / A i j) else 0

/-- Continuous split form `∑_{(i,j) : A i j > 0} (Q i j * log (Q i j) - Q i j * log (A i j))`. -/
noncomputable def relEntropySplit (A Q : Matrix V V ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, if 0 < A i j then Q i j * Real.log (Q i j) - Q i j * Real.log (A i j) else 0

omit [DecidableEq V] in
lemma relEntropy_eq_relEntropySplit {A Q : Matrix V V ℝ} (hQ : IsNonneg Q) :
    relEntropy A Q = relEntropySplit A Q := by
  unfold relEntropy relEntropySplit
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hAij
  · rcases eq_or_lt_of_le (hQ i j) with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hAij), mul_sub]
  · rfl

omit [DecidableEq V] in
private lemma continuous_relEntropySplit (A : Matrix V V ℝ) :
    Continuous (relEntropySplit A) := by
  unfold relEntropySplit
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · have hcoord : Continuous (fun Q : Matrix V V ℝ => Q i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (Real.continuous_mul_log.comp hcoord).sub (hcoord.mul continuous_const)
  · exact continuous_const

/-- Elementary Gibbs term nonnegativity & strictness: for `q ≥ 0` and `p > 0`,
`0 ≤ q * log (q / p) - q + p`, with strict inequality whenever `q ≠ p`. -/
private lemma gibbs_term_nonneg {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) :
    0 ≤ q * Real.log (q / p) - q + p := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp [le_of_lt hp]
  · have hlog : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq_pos)
    have hinv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul : q * Real.log (p / q) ≤ p - q := by
      have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hq_pos)
      have h2 : q * (p / q - 1) = p - q := by field_simp [ne_of_gt hq_pos]
      linarith
    linarith

private lemma gibbs_term_pos_of_ne {q p : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hne : q ≠ p) :
    0 < q * Real.log (q / p) - q + p := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp [hp]
  · have hdiv_ne : p / q ≠ 1 := by
      intro hdiv
      exact hne ((div_eq_one_iff_eq (ne_of_gt hq_pos)).mp hdiv).symm
    have hlog : Real.log (p / q) < p / q - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp hq_pos) hdiv_ne
    have hinv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul : q * Real.log (p / q) < p - q := by
      have h1 := mul_lt_mul_of_pos_left hlog hq_pos
      have h2 : q * (p / q - 1) = p - q := by field_simp [ne_of_gt hq_pos]
      linarith
    linarith

omit [DecidableEq V] in
/-- **Variational Schrödinger-Bridge Relative-Entropy Optimality:**
if `P = diagScale d₁ d₂ A` (`d₁ > 0, d₂ > 0`) is doubly stochastic, then among all doubly
stochastic matrices `Q` supported inside `supp(A)`, `P` uniquely and strictly minimizes
`relEntropy A Q`. -/
theorem sinkhorn_strictly_minimizes_relEntropy {A : Matrix V V ℝ} (hA : IsNonneg A)
    {d₁ d₂ : V → ℝ} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    (hP_ds : IsDoublyStochastic (diagScale d₁ d₂ A))
    {Q : Matrix V V ℝ} (hQ_ds : IsDoublyStochastic Q)
    (hQ_supp : ∀ i j, A i j = 0 → Q i j = 0) :
    relEntropy A (diagScale d₁ d₂ A) ≤ relEntropy A Q ∧
      (Q ≠ diagScale d₁ d₂ A → relEntropy A (diagScale d₁ d₂ A) < relEntropy A Q) := by
  let P : Matrix V V ℝ := diagScale d₁ d₂ A
  have hP_pos : ∀ i j, 0 < A i j → 0 < P i j := fun i j hAij =>
    mul_pos (mul_pos (hd₁ i) hAij) (hd₂ j)
  have hP_zero : ∀ i j, A i j = 0 → P i j = 0 := fun i j h0 => by simp [P, h0]
  have hP_ent : relEntropy A P =
      (∑ i : V, Real.log (d₁ i)) + ∑ j : V, Real.log (d₂ j) := by
    have hterm : ∀ i j : V, (if 0 < A i j then P i j * Real.log (P i j / A i j) else 0) =
        P i j * Real.log (d₁ i) + P i j * Real.log (d₂ j) := fun i j => by
      split_ifs with hAij
      · have hratio : P i j / A i j = d₁ i * d₂ j := by
          simp only [P, diagScale_apply]
          field_simp [ne_of_gt hAij]
        rw [hratio, Real.log_mul (ne_of_gt (hd₁ i)) (ne_of_gt (hd₂ j)), mul_add]
      · have h0 : A i j = 0 := le_antisymm (le_of_not_gt hAij) (hA i j)
        simp [hP_zero i j h0]
    unfold relEntropy
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hP_ds.2.1 i, one_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hP_ds.2.2 j, one_mul]
  have hdiff : relEntropy A Q - relEntropy A P =
      ∑ i : V, ∑ j : V, if 0 < A i j then Q i j * Real.log (Q i j / P i j) - Q i j + P i j else 0 := by
    have hQ_shift : ∑ i : V, ∑ j : V, (Q i j * Real.log (d₁ i) + Q i j * Real.log (d₂ j)) =
        relEntropy A P := by
      rw [hP_ent]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hQ_ds.2.1 i, one_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, hQ_ds.2.2 j, one_mul]
    have hsum_QP : ∑ i : V, ∑ j : V, (if 0 < A i j then -Q i j + P i j else 0) = 0 := by
      have hterm : ∀ i j : V, (if 0 < A i j then -Q i j + P i j else 0) = -Q i j + P i j := by
        intro i j
        split_ifs with hAij
        · rfl
        · have h0 : A i j = 0 := le_antisymm (le_of_not_gt hAij) (hA i j)
          simp [hQ_supp i j h0, hP_zero i j h0]
      have hP_row : ∀ i : V, ∑ j : V, P i j = 1 := hP_ds.2.1
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      simp [hQ_ds.2.1, hP_row]
    have hrel : ∀ i j : V,
        (if 0 < A i j then Q i j * Real.log (Q i j / A i j) else 0) -
          (Q i j * Real.log (d₁ i) + Q i j * Real.log (d₂ j)) =
          if 0 < A i j then Q i j * Real.log (Q i j / P i j) else 0 := by
      intro i j
      split_ifs with hAij
      · rcases eq_or_lt_of_le (hQ_ds.1 i j) with hQ0 | hQpos
        · simp [← hQ0]
        · have hPpos := hP_pos i j hAij
          have hlog : Real.log (Q i j / A i j) - Real.log (Q i j / P i j) =
              Real.log (d₁ i) + Real.log (d₂ j) := by
            rw [Real.log_div (ne_of_gt hQpos) (ne_of_gt hAij),
              Real.log_div (ne_of_gt hQpos) (ne_of_gt hPpos)]
            have hlogP : Real.log (P i j) = Real.log (d₁ i) + Real.log (A i j) + Real.log (d₂ j) := by
              simp only [P, diagScale_apply]
              rw [Real.log_mul (ne_of_gt (mul_pos (hd₁ i) hAij)) (ne_of_gt (hd₂ j)),
                Real.log_mul (ne_of_gt (hd₁ i)) (ne_of_gt hAij)]
            linarith
          nlinarith
      · have h0 : A i j = 0 := le_antisymm (le_of_not_gt hAij) (hA i j)
        simp [hQ_supp i j h0]
    have h1 : relEntropy A Q - relEntropy A P =
        ∑ i : V, ∑ j : V, if 0 < A i j then Q i j * Real.log (Q i j / P i j) else 0 := by
      rw [← hQ_shift, relEntropy, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => hrel i j
    rw [h1]
    have h2 : ∑ i : V, ∑ j : V,
        (if 0 < A i j then Q i j * Real.log (Q i j / P i j) - Q i j + P i j else 0) =
        (∑ i : V, ∑ j : V, if 0 < A i j then Q i j * Real.log (Q i j / P i j) else 0) +
        (∑ i : V, ∑ j : V, if 0 < A i j then -Q i j + P i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    linarith
  have hterm_nn : ∀ i j : V,
      0 ≤ if 0 < A i j then Q i j * Real.log (Q i j / P i j) - Q i j + P i j else 0 := fun i j => by
    split_ifs with hAij
    · exact gibbs_term_nonneg (hQ_ds.1 i j) (hP_pos i j hAij)
    · exact le_rfl
  constructor
  · have hnn : 0 ≤ relEntropy A Q - relEntropy A P := by
      rw [hdiff]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j
    linarith
  · intro hne
    obtain ⟨i₀, j₀, hij_ne⟩ : ∃ i j, Q i j ≠ P i j := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext hall)
    have hA_pos : 0 < A i₀ j₀ := by
      by_contra hle
      have h0 : A i₀ j₀ = 0 := le_antisymm (le_of_not_gt hle) (hA i₀ j₀)
      exact hij_ne (by rw [hQ_supp i₀ j₀ h0, hP_zero i₀ j₀ h0])
    have hpos_diff : 0 < relEntropy A Q - relEntropy A P := by
      rw [hdiff]
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ => hterm_nn i₀ j)
          ⟨j₀, Finset.mem_univ j₀, ?_⟩⟩
      simp only [hA_pos, ↓reduceIte]
      exact gibbs_term_pos_of_ne (hQ_ds.1 i₀ j₀) (hP_pos i₀ j₀ hA_pos) hij_ne
    linarith

omit [DecidableEq V] in
/-- **Sinkhorn–Knopp Uniqueness Theorem:** if two positive diagonal scalings of a nonnegative
matrix `A` are both doubly stochastic, then they produce the exact same doubly stochastic
matrix. -/
theorem sinkhorn_scaling_unique {A : Matrix V V ℝ} (hA : IsNonneg A)
    {d₁ d₂ d₁' d₂' : V → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    (hd₁' : ∀ i, 0 < d₁' i) (hd₂' : ∀ j, 0 < d₂' j)
    (h1 : IsDoublyStochastic (diagScale d₁ d₂ A))
    (h2 : IsDoublyStochastic (diagScale d₁' d₂' A)) :
    diagScale d₁ d₂ A = diagScale d₁' d₂' A := by
  by_contra hne
  have hlt1 := (sinkhorn_strictly_minimizes_relEntropy hA hd₁ hd₂ h1 h2
    (fun i j h0 => by simp [diagScale, h0])).2 (Ne.symm hne)
  have hlt2 := (sinkhorn_strictly_minimizes_relEntropy hA hd₁' hd₂' h2 h1
    (fun i j h0 => by simp [diagScale, h0])).2 hne
  linarith

/-- Bipartite potential extraction: if a weight function `w` on an edge set `E ⊆ V × V` is
orthogonal to every balanced circulation `Δ` supported on `E` (zero row sums and zero column sums),
then `w(i, j) = u i + v j` on `E` for some potentials `u, v : V → ℝ`. -/
private lemma exists_bipartite_potentials_of_orth (E : Finset (V × V)) (w : V × V → ℝ)
    (horth : ∀ Δ : Matrix V V ℝ,
      (∀ i j, (i, j) ∉ E → Δ i j = 0) →
      (∀ i : V, ∑ j : V, Δ i j = 0) →
      (∀ j : V, ∑ i : V, Δ i j = 0) →
      ∑ p ∈ E, Δ p.1 p.2 * w p = 0) :
    ∃ u v : V → ℝ, ∀ p ∈ E, u p.1 + v p.2 = w p := by
  let Idx := {p : V × V // p ∈ E}
  let T : ((V → ℝ) × (V → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ Idx :=
    { toFun := fun uv => WithLp.toLp 2 (fun e : Idx => uv.1 e.1.1 + uv.2 e.1.2)
      map_add' := fun uv₁ uv₂ => by
        ext e; simp [add_assoc, add_left_comm]
      map_smul' := fun r uv => by
        ext e; simp [mul_add] }
  let W : Submodule ℝ (EuclideanSpace ℝ Idx) := LinearMap.range T
  let wVec : EuclideanSpace ℝ Idx := WithLp.toLp 2 (fun e : Idx => w e.1)
  have hw_mem_orth2 : wVec ∈ Wᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro ΔVec hΔ_mem
    let Δ : Matrix V V ℝ := fun i j =>
      if h : (i, j) ∈ E then ΔVec.ofLp ⟨(i, j), h⟩ else 0
    have hΔ_supp : ∀ i j, (i, j) ∉ E → Δ i j = 0 := fun i j hnot => by simp [Δ, hnot]
    have hinner_eq : ∀ uv : (V → ℝ) × (V → ℝ),
        ∑ e : Idx, (uv.1 e.1.1 + uv.2 e.1.2) * ΔVec.ofLp e = 0 := fun uv => by
      have h0 : @inner ℝ _ _ (T uv) ΔVec = 0 :=
        (Submodule.mem_orthogonal W ΔVec).mp hΔ_mem (T uv) ⟨uv, rfl⟩
      rw [PiLp.inner_apply] at h0
      simpa [T, mul_comm] using h0
    have hΔ_row : ∀ i₀ : V, ∑ j : V, Δ i₀ j = 0 := by
      intro i₀
      have h0 := hinner_eq (fun i => if i = i₀ then 1 else 0, 0)
      have hsum : ∑ j : V, Δ i₀ j =
          ∑ e : Idx, ((if e.1.1 = i₀ then (1 : ℝ) else 0) + (0 : ℝ)) * ΔVec.ofLp e := by
        have h1 : ∑ e : Idx, ((if e.1.1 = i₀ then (1 : ℝ) else 0) + (0 : ℝ)) * ΔVec.ofLp e =
            ∑ p ∈ E, (if p.1 = i₀ then Δ p.1 p.2 else 0) := by
          rw [← Finset.sum_attach E]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [add_zero, Δ, e.2, ↓reduceDIte]
          split_ifs <;> simp
        rw [h1]
        have h2 : ∑ p ∈ E, (if p.1 = i₀ then Δ p.1 p.2 else 0) =
            ∑ p : V × V, (if p.1 = i₀ then Δ p.1 p.2 else 0) := by
          refine Finset.sum_subset (Finset.subset_univ E) fun p _ hpE => ?_
          split_ifs
          · exact hΔ_supp p.1 p.2 hpE
          · rfl
        rw [h2, Fintype.sum_prod_type]
        simp
      rw [hsum]
      exact h0
    have hΔ_col : ∀ j₀ : V, ∑ i : V, Δ i j₀ = 0 := by
      intro j₀
      have h0 := hinner_eq (0, fun j => if j = j₀ then 1 else 0)
      have hsum : ∑ i : V, Δ i j₀ =
          ∑ e : Idx, ((0 : ℝ) + (if e.1.2 = j₀ then (1 : ℝ) else 0)) * ΔVec.ofLp e := by
        have h1 : ∑ e : Idx, ((0 : ℝ) + (if e.1.2 = j₀ then (1 : ℝ) else 0)) * ΔVec.ofLp e =
            ∑ p ∈ E, (if p.2 = j₀ then Δ p.1 p.2 else 0) := by
          rw [← Finset.sum_attach E]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [zero_add, Δ, e.2, ↓reduceDIte]
          split_ifs <;> simp
        rw [h1]
        have h2 : ∑ p ∈ E, (if p.2 = j₀ then Δ p.1 p.2 else 0) =
            ∑ p : V × V, (if p.2 = j₀ then Δ p.1 p.2 else 0) := by
          refine Finset.sum_subset (Finset.subset_univ E) fun p _ hpE => ?_
          split_ifs
          · exact hΔ_supp p.1 p.2 hpE
          · rfl
        rw [h2, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp
      rw [hsum]
      exact h0
    rw [PiLp.inner_apply]
    have hsum_w : ∑ e : Idx, w e.1 * ΔVec.ofLp e = ∑ p ∈ E, Δ p.1 p.2 * w p := by
      rw [← Finset.sum_attach E]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases e with ⟨⟨i, j⟩, hij⟩
      simp [Δ, hij, mul_comm]
    simpa [wVec, real_inner_eq_re_inner] using (hsum_w.trans (horth Δ hΔ_supp hΔ_row hΔ_col))
  have hw_mem : wVec ∈ W := by
    have hcompl : CompleteSpace W := FiniteDimensional.complete ℝ W
    rwa [Submodule.orthogonal_orthogonal W] at hw_mem_orth2
  rcases hw_mem with ⟨⟨u, v⟩, huv⟩
  refine ⟨u, v, fun p hp => ?_⟩
  have h := congr_arg (fun z : EuclideanSpace ℝ Idx => z.ofLp ⟨p, hp⟩) huv
  simpa [T, wVec] using h

/-- Elementary upper bound on `((1 - t) a + t b) log((1 - t) a + t b) - a log a` for `a > 0`,
`b ≥ 0`, `t ∈ (0, 1)`. -/
private lemma mul_log_convex_diff_le {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * a + t * b) * Real.log ((1 - t) * a + t * b) - a * Real.log a ≤
      t * ((1 + b / a) * |b - a| + |b - a| * |Real.log a|) := by
  set x : ℝ := (1 - t) * a + t * b
  have hx_pos : 0 < x := by nlinarith
  have hx_le : x ≤ a + b := by nlinarith
  have hsplit : x * Real.log x - a * Real.log a =
      x * Real.log (x / a) + (x - a) * Real.log a := by
    rw [Real.log_div (ne_of_gt hx_pos) (ne_of_gt ha)]
    ring
  have h1 : x * Real.log (x / a) ≤ x * (x / a - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx_pos ha)) (le_of_lt hx_pos)
  have h2 : x * (x / a - 1) = t * ((x / a) * (b - a)) := by
    have hxa : x - a = t * (b - a) := by simp only [x]; ring
    field_simp [ne_of_gt ha]
    linarith [hxa]
  have h3 : (x / a) * (b - a) ≤ (1 + b / a) * |b - a| := by
    have hxa_le : x / a ≤ 1 + b / a := by
      have : (a + b) / a = 1 + b / a := by field_simp [ne_of_gt ha]
      rw [← this]
      exact div_le_div_of_nonneg_right hx_le (le_of_lt ha)
    have hxa_nn : 0 ≤ x / a := div_nonneg (le_of_lt hx_pos) (le_of_lt ha)
    calc (x / a) * (b - a) ≤ (x / a) * |b - a| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hxa_nn
      _ ≤ (1 + b / a) * |b - a| := mul_le_mul_of_nonneg_right hxa_le (abs_nonneg _)
  have h4 : (x - a) * Real.log a ≤ t * (|b - a| * |Real.log a|) := by
    have hxa : x - a = t * (b - a) := by simp only [x]; ring
    rw [hxa, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ht0)
    calc (b - a) * Real.log a ≤ |(b - a) * Real.log a| := le_abs_self _
      _ = |b - a| * |Real.log a| := abs_mul _ _
  have h5 : t * ((x / a) * (b - a)) ≤ t * ((1 + b / a) * |b - a|) :=
    mul_le_mul_of_nonneg_left h3 (le_of_lt ht0)
  linarith

/-- **Sinkhorn–Knopp Existence Theorem (1964/1967):**
every nonnegative matrix `A` with total support admits strictly positive diagonal scaling vectors
`d₁, d₂ : V → ℝ` such that `diagScale d₁ d₂ A` is doubly stochastic. -/
theorem exists_sinkhorn_scaling_of_hasTotalSupport {A : Matrix V V ℝ} (hTS : HasTotalSupport A) :
    ∃ d₁ d₂ : V → ℝ, (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧
      IsDoublyStochastic (diagScale d₁ d₂ A) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact ⟨fun _ => 1, fun _ => 1, fun _ => zero_lt_one, fun _ => zero_lt_one,
      ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun j => isEmptyElim j⟩⟩
  let Bset : Set (Matrix V V ℝ) :=
    {Q | IsDoublyStochastic Q ∧ ∀ i j, A i j = 0 → Q i j = 0}
  -- Build a strictly support-positive doubly stochastic matrix `Q₀ ∈ Bset`
  let perms : Finset (Equiv.Perm V) := Finset.univ.filter fun σ => ∀ k : V, 0 < A k (σ k)
  have hperms_ne : perms.Nonempty := by
    obtain ⟨σ₀, hσ₀⟩ := hTS.2.1
    exact ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀⟩⟩
  have hperms_pos : (0 : ℝ) < (perms.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hperms_ne)
  let Q₀ : Matrix V V ℝ := (perms.card : ℝ)⁻¹ • ∑ σ ∈ perms, permMatrix σ
  have hQ₀_mem : Q₀ ∈ Bset := by
    refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j h0 => ?_⟩
    · simp only [Q₀, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hperms_pos))
        (Finset.sum_nonneg fun σ _ => permMatrix_isNonneg σ i j)
    · simp only [Q₀, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ σ ∈ perms, ∑ j : V, permMatrix σ i j = 1 :=
        fun σ _ => (permMatrix_isDoublyStochastic σ).2.1 i
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (ne_of_gt hperms_pos)]
    · simp only [Q₀, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ σ ∈ perms, ∑ i : V, permMatrix σ i j = 1 :=
        fun σ _ => (permMatrix_isDoublyStochastic σ).2.2 j
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (ne_of_gt hperms_pos)]
    · simp only [Q₀, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hsum0 : ∑ σ ∈ perms, permMatrix σ i j = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hσ_pos := (Finset.mem_filter.mp hσ).2 i
        have hne : σ i ≠ j := fun heq => by rw [heq, h0] at hσ_pos; linarith
        simp [permMatrix_apply, hne]
      rw [hsum0, mul_zero]
  have hQ₀_pos : ∀ i j, 0 < A i j → 0 < Q₀ i j := by
    intro i j hAij
    obtain ⟨σ, hσij, hσpos⟩ := hTS.2.2 i j hAij
    simp only [Q₀, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_pos (inv_pos.mpr hperms_pos) ?_
    refine Finset.sum_pos' (fun τ _ => permMatrix_isNonneg τ i j)
      ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσpos⟩, ?_⟩
    simp [permMatrix_apply, hσij]
  -- Compactness of `Bset`
  have hBset_closed : IsClosed Bset := by
    have h1 : IsClosed {Q : Matrix V V ℝ | IsNonneg Q} := by
      have : {Q : Matrix V V ℝ | IsNonneg Q} =
          ⋂ i : V, ⋂ j : V, {Q : Matrix V V ℝ | 0 ≤ Q i j} := by ext Q; simp [IsNonneg]
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed {Q : Matrix V V ℝ | ∀ i : V, ∑ j : V, Q i j = 1} := by
      have : {Q : Matrix V V ℝ | ∀ i : V, ∑ j : V, Q i j = 1} =
          ⋂ i : V, {Q : Matrix V V ℝ | ∑ j : V, Q i j = 1} := by ext Q; simp
      rw [this]
      exact isClosed_iInter fun i =>
        isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply j).comp (continuous_apply i))
          continuous_const
    have h3 : IsClosed {Q : Matrix V V ℝ | ∀ j : V, ∑ i : V, Q i j = 1} := by
      have : {Q : Matrix V V ℝ | ∀ j : V, ∑ i : V, Q i j = 1} =
          ⋂ j : V, {Q : Matrix V V ℝ | ∑ i : V, Q i j = 1} := by ext Q; simp
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply j).comp (continuous_apply i))
          continuous_const
    have h4 : IsClosed {Q : Matrix V V ℝ | ∀ i j : V, A i j = 0 → Q i j = 0} := by
      have : {Q : Matrix V V ℝ | ∀ i j : V, A i j = 0 → Q i j = 0} =
          ⋂ i : V, ⋂ j : V, ⋂ (_ : A i j = 0), {Q : Matrix V V ℝ | Q i j = 0} := by
        ext Q; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const
    have heq : Bset = {Q | IsNonneg Q} ∩ {Q | ∀ i, ∑ j, Q i j = 1} ∩
        {Q | ∀ j, ∑ i, Q i j = 1} ∩ {Q | ∀ i j, A i j = 0 → Q i j = 0} := by
      ext Q; simp [Bset, IsDoublyStochastic, and_assoc]
    rw [heq]
    exact ((h1.inter h2).inter h3).inter h4
  have hBset_compact : IsCompact Bset := by
    have hcube : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hcube.of_isClosed_subset hBset_closed fun Q hQ i _ j _ => ?_
    refine ⟨hQ.1.1 i j, ?_⟩
    have hle : Q i j ≤ ∑ k : V, Q i k :=
      Finset.single_le_sum (fun k _ => hQ.1.1 i k) (Finset.mem_univ j)
    linarith [hQ.1.2.1 i]
  -- Minimize continuous `relEntropySplit A` over compact nonempty `Bset`
  obtain ⟨P, hP_mem, hP_min⟩ :=
    hBset_compact.exists_isMinOn ⟨Q₀, hQ₀_mem⟩ (continuous_relEntropySplit A).continuousOn
  -- Step 1: Every support entry of `P` is strictly positive (`0 < A i j → 0 < P i j`)
  have hP_pos : ∀ i j, 0 < A i j → 0 < P i j := by
    intro i₀ j₀ hA0
    by_contra hle
    have hP0 : P i₀ j₀ = 0 := le_antisymm (le_of_not_gt hle) (hP_mem.1.1 i₀ j₀)
    let Cterm : V → V → ℝ := fun i j =>
      if 0 < A i j then
        (if 0 < P i j then
          (1 + Q₀ i j / P i j) * |Q₀ i j - P i j| + |Q₀ i j - P i j| * |Real.log (P i j)|
        else Q₀ i j * Real.log (Q₀ i j)) - (Q₀ i j - P i j) * Real.log (A i j)
      else 0
    set C : ℝ := ∑ i : V, ∑ j : V, Cterm i j
    have hQ0_pos : 0 < Q₀ i₀ j₀ := hQ₀_pos i₀ j₀ hA0
    let t : ℝ := min (1 / 2 : ℝ) (Real.exp (-(|C| + 1) / Q₀ i₀ j₀))
    have ht0 : 0 < t := lt_min (by norm_num) (Real.exp_pos _)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let Pt : Matrix V V ℝ := (1 - t) • P + t • Q₀
    have hPt_mem : Pt ∈ Bset := by
      refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j h0 => ?_⟩
      · simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (by linarith) (hP_mem.1.1 i j))
          (mul_nonneg (le_of_lt ht0) (hQ₀_mem.1.1 i j))
      · simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP_mem.1.2.1 i, hQ₀_mem.1.2.1 i]
        ring
      · simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP_mem.1.2.2 j, hQ₀_mem.1.2.2 j]
        ring
      · simp [Pt, hP_mem.2 i j h0, hQ₀_mem.2 i j h0]
    have hlogt_le : Real.log t ≤ -(|C| + 1) / Q₀ i₀ j₀ := by
      calc Real.log t ≤ Real.log (Real.exp (-(|C| + 1) / Q₀ i₀ j₀)) :=
            Real.log_le_log ht0 (min_le_right _ _)
        _ = -(|C| + 1) / Q₀ i₀ j₀ := Real.log_exp _
    have hlogt_neg : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt ht0) (le_of_lt ht1)
    have hterm_le : ∀ i j : V,
        (if 0 < A i j then Pt i j * Real.log (Pt i j) - Pt i j * Real.log (A i j) else 0) -
        (if 0 < A i j then P i j * Real.log (P i j) - P i j * Real.log (A i j) else 0) ≤
          (if i = i₀ ∧ j = j₀ then t * Q₀ i₀ j₀ * Real.log t else 0) + t * Cterm i j := by
      intro i j
      by_cases hAij : 0 < A i j
      · simp only [hAij, ↓reduceIte, Cterm]
        have hPtij : Pt i j = (1 - t) * P i j + t * Q₀ i j := rfl
        have hlin : Pt i j * Real.log (A i j) - P i j * Real.log (A i j) =
            t * ((Q₀ i j - P i j) * Real.log (A i j)) := by rw [hPtij]; ring
        by_cases hPpos : 0 < P i j
        · have hne0 : ¬ (i = i₀ ∧ j = j₀) := by
            rintro ⟨rfl, rfl⟩; linarith
          simp only [hPpos, hne0, ↓reduceIte, zero_add]
          have hcvx := mul_log_convex_diff_le hPpos (hQ₀_mem.1.1 i j) ht0 ht1
          rw [← hPtij] at hcvx
          linarith
        · have hPzero : P i j = 0 := le_antisymm (le_of_not_gt hPpos) (hP_mem.1.1 i j)
          simp only [hPpos, ↓reduceIte]
          simp only [hPzero, zero_mul, sub_zero]
          have hPt_eq : Pt i j = t * Q₀ i j := by rw [hPtij, hPzero]; ring
          rw [hPt_eq]
          have hmul_log : (t * Q₀ i j) * Real.log (t * Q₀ i j) =
              t * Q₀ i j * Real.log t + t * (Q₀ i j * Real.log (Q₀ i j)) := by
            rcases eq_or_lt_of_le (hQ₀_mem.1.1 i j) with hQzero | hQpos
            · simp [← hQzero]
            · rw [Real.log_mul (ne_of_gt ht0) (ne_of_gt hQpos)]; ring
          rw [hmul_log]
          by_cases hpair : i = i₀ ∧ j = j₀
          · rcases hpair with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte]
            linarith
          · simp only [hpair, ↓reduceIte, zero_add]
            have hneg : t * Q₀ i j * Real.log t ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt ht0) (hQ₀_mem.1.1 i j)) hlogt_neg
            linarith
      · have hne0 : ¬ (i = i₀ ∧ j = j₀) := by
          rintro ⟨rfl, rfl⟩; exact hAij hA0
        simp [hAij, Cterm, hne0]
    have hdiff_le : relEntropySplit A Pt - relEntropySplit A P ≤
        t * Q₀ i₀ j₀ * Real.log t + t * C := by
      unfold relEntropySplit
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ i : V, (∑ j : V, (if 0 < A i j then Pt i j * Real.log (Pt i j) - Pt i j * Real.log (A i j) else 0) -
            ∑ j : V, (if 0 < A i j then P i j * Real.log (P i j) - P i j * Real.log (A i j) else 0)) ≤
          ∑ i : V, ∑ j : V, ((if i = i₀ ∧ j = j₀ then t * Q₀ i₀ j₀ * Real.log t else 0) +
            t * Cterm i j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun j _ => hterm_le i j
      have h2 : ∑ i : V, ∑ j : V,
          ((if i = i₀ ∧ j = j₀ then t * Q₀ i₀ j₀ * Real.log t else 0) + t * Cterm i j) =
          t * Q₀ i₀ j₀ * Real.log t + t * C := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, C]
        congr 1
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by simp [hi]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      linarith
    have hstrict_neg : t * Q₀ i₀ j₀ * Real.log t + t * C < 0 := by
      have hmul : Q₀ i₀ j₀ * Real.log t ≤ -(|C| + 1) := by
        have := mul_le_mul_of_nonneg_left hlogt_le (le_of_lt hQ0_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hQ0_pos)] at this
      have hC_le : C ≤ |C| := le_abs_self C
      have hinner : Q₀ i₀ j₀ * Real.log t + C ≤ -1 := by linarith
      nlinarith
    have hmin_le : relEntropySplit A P ≤ relEntropySplit A Pt := hP_min hPt_mem
    linarith
  -- Step 2: First-order optimality along every balanced circulation `Δ` supported on `E`
  let E : Finset (V × V) := Finset.univ.filter fun p : V × V => 0 < A p.1 p.2
  have hE_ne : E.Nonempty := by
    obtain ⟨σ₀, hσ₀⟩ := hTS.2.1
    let i₀ : V := Classical.arbitrary V
    exact ⟨(i₀, σ₀ i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀ i₀⟩⟩
  let w : V × V → ℝ := fun p => Real.log (P p.1 p.2 / A p.1 p.2)
  have horth_one : ∀ Δ : Matrix V V ℝ,
      (∀ i j, (i, j) ∉ E → Δ i j = 0) →
      (∀ i : V, ∑ j : V, Δ i j = 0) →
      (∀ j : V, ∑ i : V, Δ i j = 0) →
      0 ≤ ∑ p ∈ E, Δ p.1 p.2 * w p := by
    intro Δ hΔ_supp hΔ_row hΔ_col
    by_contra hneg
    set L : ℝ := ∑ p ∈ E, Δ p.1 p.2 * w p
    have hL_neg : L < 0 := lt_of_not_ge hneg
    let mP : ℝ := E.inf' hE_ne (fun p => P p.1 p.2)
    have hmP_pos : 0 < mP := by
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_mem_eq_inf' hE_ne (fun p => P p.1 p.2)
      change 0 < E.inf' hE_ne (fun p => P p.1 p.2)
      rw [hmin]
      exact hP_pos p₀.1 p₀.2 (Finset.mem_filter.mp hp₀).2
    let MΔ : ℝ := 1 + E.sup' hE_ne (fun p => |Δ p.1 p.2|)
    have hMΔ_pos : 0 < MΔ := by
      have ⟨p₀, hp₀⟩ := hE_ne
      have hnn : 0 ≤ E.sup' hE_ne (fun p => |Δ p.1 p.2|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun p : V × V => |Δ p.1 p.2|) hp₀)
      linarith
    set Qsum : ℝ := ∑ p ∈ E, (Δ p.1 p.2) ^ 2 / P p.1 p.2
    have hQsum_nn : 0 ≤ Qsum := Finset.sum_nonneg fun p hp =>
      div_nonneg (sq_nonneg _) (le_of_lt (hP_pos p.1 p.2 (Finset.mem_filter.mp hp).2))
    let t : ℝ := min (mP / (2 * MΔ)) ((-L) / (2 * (1 + Qsum)))
    have ht_pos : 0 < t := lt_min (div_pos hmP_pos (by linarith))
      (div_pos (neg_pos.mpr hL_neg) (by linarith))
    have ht_le1 : t ≤ mP / (2 * MΔ) := min_le_left _ _
    have ht_le2 : t ≤ (-L) / (2 * (1 + Qsum)) := min_le_right _ _
    let Pt : Matrix V V ℝ := P + t • Δ
    have hPt_pos_E : ∀ p ∈ E, 0 < Pt p.1 p.2 := by
      intro p hp
      have hm_le : mP ≤ P p.1 p.2 := Finset.inf'_le (fun q : V × V => P q.1 q.2) hp
      have hM_le : |Δ p.1 p.2| ≤ MΔ := by
        have := Finset.le_sup' (fun q : V × V => |Δ q.1 q.2|) hp
        linarith
      have htM : t * (2 * MΔ) ≤ mP := (le_div_iff₀ (by linarith)).mp ht_le1
      have hbound : t * |Δ p.1 p.2| ≤ P p.1 p.2 / 2 := by nlinarith
      have hneg_abs : -|Δ p.1 p.2| ≤ Δ p.1 p.2 := neg_abs_le _
      simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hPp : 0 < P p.1 p.2 := hP_pos p.1 p.2 (Finset.mem_filter.mp hp).2
      nlinarith
    have hPt_mem : Pt ∈ Bset := by
      refine ⟨⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, fun i j h0 => ?_⟩
      · by_cases hp : (i, j) ∈ E
        · exact le_of_lt (hPt_pos_E (i, j) hp)
        · simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hΔ_supp i j hp,
            mul_zero, add_zero]
          exact hP_mem.1.1 i j
      · simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP_mem.1.2.1 i, hΔ_row i, mul_zero, add_zero]
      · simp only [Pt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP_mem.1.2.2 j, hΔ_col j, mul_zero, add_zero]
      · have hnot : (i, j) ∉ E := by simp [E, h0]
        simp [Pt, hP_mem.2 i j h0, hΔ_supp i j hnot]
    have hsum_ΔE : ∑ p ∈ E, Δ p.1 p.2 = 0 := by
      have h1 : ∑ p ∈ E, Δ p.1 p.2 = ∑ p : V × V, Δ p.1 p.2 :=
        Finset.sum_subset (Finset.subset_univ E) fun p _ hp => hΔ_supp p.1 p.2 hp
      rw [h1, Fintype.sum_prod_type]
      simp [hΔ_row]
    have hdiff_E : relEntropySplit A Pt - relEntropySplit A P =
        ∑ p ∈ E, ((Pt p.1 p.2 * Real.log (Pt p.1 p.2) - Pt p.1 p.2 * Real.log (A p.1 p.2)) -
          (P p.1 p.2 * Real.log (P p.1 p.2) - P p.1 p.2 * Real.log (A p.1 p.2))) := by
      unfold relEntropySplit
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ i : V, (∑ j : V, (if 0 < A i j then Pt i j * Real.log (Pt i j) - Pt i j * Real.log (A i j) else 0) -
            ∑ j : V, (if 0 < A i j then P i j * Real.log (P i j) - P i j * Real.log (A i j) else 0)) =
          ∑ p : V × V, if 0 < A p.1 p.2 then
            (Pt p.1 p.2 * Real.log (Pt p.1 p.2) - Pt p.1 p.2 * Real.log (A p.1 p.2)) -
            (P p.1 p.2 * Real.log (P p.1 p.2) - P p.1 p.2 * Real.log (A p.1 p.2))
          else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [h1, ← Finset.sum_filter]
    have hterm_ub : ∀ p ∈ E,
        (Pt p.1 p.2 * Real.log (Pt p.1 p.2) - Pt p.1 p.2 * Real.log (A p.1 p.2)) -
        (P p.1 p.2 * Real.log (P p.1 p.2) - P p.1 p.2 * Real.log (A p.1 p.2)) ≤
          t * Δ p.1 p.2 + t * (Δ p.1 p.2 * w p) + t ^ 2 * ((Δ p.1 p.2) ^ 2 / P p.1 p.2) := by
      intro p hp
      have hAp : 0 < A p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hPp : 0 < P p.1 p.2 := hP_pos p.1 p.2 hAp
      have hPtp : 0 < Pt p.1 p.2 := hPt_pos_E p hp
      have hsplit : Pt p.1 p.2 * Real.log (Pt p.1 p.2) - P p.1 p.2 * Real.log (P p.1 p.2) =
          Pt p.1 p.2 * Real.log (Pt p.1 p.2 / P p.1 p.2) +
            t * Δ p.1 p.2 * Real.log (P p.1 p.2) := by
        rw [Real.log_div (ne_of_gt hPtp) (ne_of_gt hPp)]
        have hpt : Pt p.1 p.2 = P p.1 p.2 + t * Δ p.1 p.2 := rfl
        rw [hpt]; ring
      have hlog_ub : Pt p.1 p.2 * Real.log (Pt p.1 p.2 / P p.1 p.2) ≤
          t * Δ p.1 p.2 + t ^ 2 * ((Δ p.1 p.2) ^ 2 / P p.1 p.2) := by
        have h1 := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hPtp hPp)) (le_of_lt hPtp)
        have h2 : Pt p.1 p.2 * (Pt p.1 p.2 / P p.1 p.2 - 1) =
            t * Δ p.1 p.2 + t ^ 2 * ((Δ p.1 p.2) ^ 2 / P p.1 p.2) := by
          have hpt : Pt p.1 p.2 = P p.1 p.2 + t * Δ p.1 p.2 := rfl
          rw [hpt]
          field_simp [ne_of_gt hPp]
          ring
        linarith
      have hw_eq : t * Δ p.1 p.2 * Real.log (P p.1 p.2) -
          (Pt p.1 p.2 * Real.log (A p.1 p.2) - P p.1 p.2 * Real.log (A p.1 p.2)) =
          t * (Δ p.1 p.2 * w p) := by
        have hpt : Pt p.1 p.2 = P p.1 p.2 + t * Δ p.1 p.2 := rfl
        rw [hpt]
        simp only [w, Real.log_div (ne_of_gt hPp) (ne_of_gt hAp)]
        ring
      linarith
    have hdiff_ub : relEntropySplit A Pt - relEntropySplit A P ≤ t * L + t ^ 2 * Qsum := by
      rw [hdiff_E]
      calc ∑ p ∈ E, ((Pt p.1 p.2 * Real.log (Pt p.1 p.2) - Pt p.1 p.2 * Real.log (A p.1 p.2)) -
            (P p.1 p.2 * Real.log (P p.1 p.2) - P p.1 p.2 * Real.log (A p.1 p.2)))
          ≤ ∑ p ∈ E, (t * Δ p.1 p.2 + t * (Δ p.1 p.2 * w p) +
              t ^ 2 * ((Δ p.1 p.2) ^ 2 / P p.1 p.2)) := Finset.sum_le_sum hterm_ub
        _ = t * (∑ p ∈ E, Δ p.1 p.2) + t * L + t ^ 2 * Qsum := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, L, Qsum]
        _ = t * L + t ^ 2 * Qsum := by rw [hsum_ΔE, mul_zero, zero_add]
    have hquad_neg : t * L + t ^ 2 * Qsum < 0 := by
      have h1 : t * (2 * (1 + Qsum)) ≤ -L := (le_div_iff₀ (by linarith)).mp ht_le2
      nlinarith
    have hmin_le : relEntropySplit A P ≤ relEntropySplit A Pt := hP_min hPt_mem
    linarith
  have horth : ∀ Δ : Matrix V V ℝ,
      (∀ i j, (i, j) ∉ E → Δ i j = 0) →
      (∀ i : V, ∑ j : V, Δ i j = 0) →
      (∀ j : V, ∑ i : V, Δ i j = 0) →
      ∑ p ∈ E, Δ p.1 p.2 * w p = 0 := by
    intro Δ hsupp hrow hcol
    have h1 := horth_one Δ hsupp hrow hcol
    have h2 := horth_one (-Δ)
      (fun i j hnot => by simp [hsupp i j hnot])
      (fun i => by simp [hrow i])
      (fun j => by simp [hcol j])
    have hneg_sum : ∑ p ∈ E, (-Δ) p.1 p.2 * w p = -(∑ p ∈ E, Δ p.1 p.2 * w p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by simp
    linarith
  -- Step 3: Extract potentials `u, v : V → ℝ` and exponentiate to `d₁, d₂ > 0`
  obtain ⟨u, v, huv⟩ := exists_bipartite_potentials_of_orth E w horth
  refine ⟨fun i => Real.exp (u i), fun j => Real.exp (v j),
    fun i => Real.exp_pos (u i), fun j => Real.exp_pos (v j), ?_⟩
  have hP_eq : diagScale (fun i => Real.exp (u i)) (fun j => Real.exp (v j)) A = P := by
    ext i j
    simp only [diagScale_apply]
    by_cases hAij : 0 < A i j
    · have hp : (i, j) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAij⟩
      have hlog : u i + v j = Real.log (P i j / A i j) := huv (i, j) hp
      have hPij : 0 < P i j := hP_pos i j hAij
      calc Real.exp (u i) * A i j * Real.exp (v j)
          = Real.exp (u i + v j) * A i j := by rw [Real.exp_add]; ring
        _ = (P i j / A i j) * A i j := by rw [hlog, Real.exp_log (div_pos hPij hAij)]
        _ = P i j := div_mul_cancel₀ _ (ne_of_gt hAij)
    · have h0 : A i j = 0 := le_antisymm (le_of_not_gt hAij) (hTS.1 i j)
      rw [h0, hP_mem.2 i j h0]
      ring
  rw [hP_eq]
  exact hP_mem.1

/-- **Sinkhorn–Knopp Existence for Strictly Positive Matrices (1964):**
every entrywise positive matrix `A` admits strictly positive diagonal scaling vectors `d₁, d₂`
such that `diagScale d₁ d₂ A` is doubly stochastic. -/
theorem exists_sinkhorn_scaling_of_isPos {A : Matrix V V ℝ} (hA : IsPos A) :
    ∃ d₁ d₂ : V → ℝ, (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧
      IsDoublyStochastic (diagScale d₁ d₂ A) :=
  exists_sinkhorn_scaling_of_hasTotalSupport hA.hasTotalSupport

end SinkhornKnopp

/-! ## Section 4: Cross-Engine Bridges (`Coverage` ↔ `TracialSOS` ↔ `DPCG`) -/

section CrossEngineBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 4.1 Digraph Adjacency Bridge (`DATG.Core.Coverage`) -/

/-- Real `{0, 1}` adjacency matrix of a finite loopless digraph `D : Coverage.Digraph V`. -/
noncomputable def adjMatrix (D : Coverage.Digraph V) : Matrix V V ℝ :=
  fun u v => if D.adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_isNonneg (D : Coverage.Digraph V) : IsNonneg (adjMatrix D) := by
  intro u v; unfold adjMatrix; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_pos_iff (D : Coverage.Digraph V) (u v : V) :
    0 < adjMatrix D u v ↔ D.adj u v := by
  unfold adjMatrix
  split_ifs with h <;> simp [h]

lemma adjMatrix_pow_pos_iff_transGen (D : Coverage.Digraph V) (u v : V) :
    (∃ k : ℕ, 1 ≤ k ∧ 0 < ((adjMatrix D) ^ k) u v) ↔ Relation.TransGen D.adj u v := by
  constructor
  · rintro ⟨k, hk, hpos⟩
    obtain ⟨w, hw0, hwlast, hsteps⟩ := (pow_apply_pos_iff_exists_walk (adjMatrix_isNonneg D) k u v).mp hpos
    have hwalk : ∀ m : ℕ, ∀ (hm : m ≤ k), 1 ≤ m →
        Relation.TransGen D.adj (w 0) (w ⟨m, by omega⟩) := by
      intro m
      induction m with
      | zero => intro _ h1; omega
      | succ m ih =>
        intro hm _
        have hadj : D.adj (w ⟨m, by omega⟩) (w ⟨m + 1, by omega⟩) :=
          (adjMatrix_pos_iff D _ _).mp (hsteps ⟨m, by omega⟩)
        cases m with
        | zero => exact Relation.TransGen.single hadj
        | succ m' => exact Relation.TransGen.tail (ih (by omega) (by omega)) hadj
    have hfin : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
    have htg := hwalk k le_rfl hk
    rw [hw0, hfin, hwlast] at htg
    exact htg
  · intro htg
    induction htg with
    | single hab =>
      exact ⟨1, le_rfl, by simpa [adjMatrix_pos_iff] using hab⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk, hpos⟩ := ih
      refine ⟨k + 1, by omega, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_pos' (fun m _ => mul_nonneg ((adjMatrix_isNonneg D).pow k u m)
        (adjMatrix_isNonneg D m _)) ⟨_, Finset.mem_univ _, mul_pos hpos ((adjMatrix_pos_iff D _ _).mpr hbc)⟩

/-- **Digraph Strong-Connectivity ↔ Adjacency-Matrix Irreducibility:**
on any finite vertex set with `2 ≤ |V|`, a loopless digraph `D : Coverage.Digraph V` is strongly
connected if and only if its real adjacency matrix `adjMatrix D` is irreducible. -/
theorem isStronglyConnected_iff_isIrreducible_adjMatrix
    (D : Coverage.Digraph V) (hcard : 2 ≤ Fintype.card V) :
    D.IsStronglyConnected ↔ IsIrreducible (adjMatrix D) := by
  constructor
  · intro hSC
    refine ⟨adjMatrix_isNonneg D, fun u v => ?_⟩
    rw [adjMatrix_pow_pos_iff_transGen]
    by_cases huv : u = v
    · subst huv
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hwu⟩ := exists_ne u
      have h1 : Relation.TransGen D.adj u w :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC u w)).resolve_left hwu
      have h2 : Relation.TransGen D.adj w u :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC w u)).resolve_left hwu.symm
      exact h1.trans h2
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp (hSC u v)).resolve_left (Ne.symm huv)
  · rintro ⟨_, hirr⟩ u v
    exact Relation.TransGen.to_reflTransGen ((adjMatrix_pow_pos_iff_transGen D u v).mp (hirr u v))

/-- **Strict-Growth Spectral Floor:** if `A` is irreducible and there exists a nonzero nonnegative
vector `f ≥ 0` with `∀ i, c * f i < (Aᵀ *ᵥ f) i`, then `c < perronRoot A`. -/
theorem lt_perronRoot_of_strict_transpose_growth [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsIrreducible A) {c : ℝ} {f : V → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf_pos : ∃ i, 0 < f i) (hgrow : ∀ i, c * f i < (Aᵀ *ᵥ f) i) :
    c < perronRoot A := by
  obtain ⟨v, hv, _, _, hAv⟩ := perron_frobenius_exists_right_eigenvector hA
  have hdot_pos : 0 < f ⬝ᵥ v := by
    obtain ⟨i₀, hi₀⟩ := hf_pos
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hf0 i) (le_of_lt (hv i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hv i₀)⟩
  have hlt : c * (f ⬝ᵥ v) < (Aᵀ *ᵥ f) ⬝ᵥ v := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    have := mul_lt_mul_of_pos_right (hgrow i) (hv i)
    linarith
  have hswap : (Aᵀ *ᵥ f) ⬝ᵥ v = f ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap, hAv, dotProduct_smul, smul_eq_mul] at hlt
  nlinarith

/-- **Unit Strict-Growth Spectral Lower Bound:** if `A` is irreducible and `∃ f ≥ 0` nonzero with
`∀ i, f i < (Aᵀ *ᵥ f) i`, then `1 < perronRoot A`. -/
theorem one_lt_perronRoot_of_strict_transpose_growth [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsIrreducible A) {f : V → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf_pos : ∃ i, 0 < f i) (hgrow : ∀ i, f i < (Aᵀ *ᵥ f) i) :
    1 < perronRoot A :=
  lt_perronRoot_of_strict_transpose_growth hA hf0 hf_pos (by simpa using hgrow)

omit [DecidableEq V] in
/-- Minimum out-degree lower bound on the adjacency Perron root of any digraph. -/
theorem min_outDeg_le_perronRoot_adjMatrix [Nonempty V] (D : Coverage.Digraph V) {d : ℕ}
    (hdeg : ∀ v : V, d ≤ (D.outN {v}).card) :
    (d : ℝ) ≤ perronRoot (adjMatrix D) := by
  have hcw : (d : ℝ) ≤ cwLower (adjMatrix D) (fun _ => 1) := by
    rw [le_cwLower_iff (adjMatrix D) (fun _ => zero_lt_one)]
    intro v
    have hrow : ((adjMatrix D) *ᵥ (fun _ => 1)) v = ((D.outN {v}).card : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, adjMatrix, mul_one]
      have hfilt : D.outN {v} = Finset.univ.filter (fun u => D.adj v u) := by
        ext u; simp [Coverage.Digraph.mem_outN]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hrow, mul_one]
    exact_mod_cast hdeg v
  exact hcw.trans (cwLower_le_perronRoot (adjMatrix_isNonneg D) (fun _ => zero_lt_one))

/-! ### 4.2 Frobenius & Hermitian Symmetrization Bridge (`DATG.Core.TracialSOS`) -/

/-- **Frobenius Spectral Bound (`TracialSOS` bridge):** for every irreducible nonnegative matrix
`A`, `(perronRoot A) ^ 2 ≤ TracialSOS.frobSq (A.map Complex.ofReal)`. -/
theorem perronRoot_sq_le_frobSq [Nonempty V] {A : Matrix V V ℝ} (hA : IsIrreducible A) :
    (perronRoot A) ^ 2 ≤ TracialSOS.frobSq (A.map Complex.ofReal) := by
  obtain ⟨v, hv, _, _, hAv⟩ := perron_frobenius_exists_right_eigenvector hA
  have hv_sq_pos : 0 < ∑ i : V, (v i) ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (hv i)) Finset.univ_nonempty
  have hfrob : TracialSOS.frobSq (A.map Complex.ofReal) = ∑ i : V, ∑ j : V, (A i j) ^ 2 := by
    rw [TracialSOS.frobSq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.normSq_ofReal, sq]
  rw [hfrob]
  have hcs : ∀ i : V, (perronRoot A * v i) ^ 2 ≤ (∑ j : V, (A i j) ^ 2) * ∑ j : V, (v j) ^ 2 := by
    intro i
    have hi := congr_fun hAv i
    rw [Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcs i
  have hlhs : ∑ i : V, (perronRoot A * v i) ^ 2 = (perronRoot A) ^ 2 * ∑ i : V, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs, ← Finset.sum_mul] at hsum
  exact le_of_mul_le_mul_right hsum hv_sq_pos

/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a real square matrix. -/
noncomputable def symPart (A : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

omit [Fintype V] [DecidableEq V] in
lemma symPart_isHermitian (A : Matrix V V ℝ) : (symPart A).IsHermitian := by
  ext i j
  simp only [symPart, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

omit [DecidableEq V] in
/-- Exact Rayleigh-quotient identity: `x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (symPart A *ᵥ x)` for all `x`. -/
theorem dotProduct_mulVec_eq_symPart (A : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (symPart A *ᵥ x) := by
  have hswap : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [symPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hswap,
    smul_eq_mul]
  ring

/-- Rayleigh upper bound for real symmetric matrices via `Matrix.IsHermitian.eigenvalues`. -/
theorem rayleigh_le_max_eigenvalue_of_isHermitian [Nonempty V] {S : Matrix V V ℝ}
    (hS : S.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (S *ᵥ x) ≤ (Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues) * (x ⬝ᵥ x) := by
  let U : Matrix V V ℝ := hS.eigenvectorUnitary
  let y : V → ℝ := Uᴴ *ᵥ x
  have hU_orth : Uᴴ * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hspec : S = U * Matrix.diagonal hS.eigenvalues * Uᴴ := by
    have h := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h
    simpa [Function.comp_def] using h
  have hyt : y = x ᵥ* U := by
    ext k
    simp only [y, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hquad : x ⬝ᵥ (S *ᵥ x) = ∑ k : V, hS.eigenvalues k * (y k) ^ 2 := by
    have h1 : x ⬝ᵥ (S *ᵥ x) = y ⬝ᵥ (Matrix.diagonal hS.eigenvalues *ᵥ y) := by
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← hyt]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hnorm : x ⬝ᵥ x = ∑ k : V, (y k) ^ 2 := by
    have h1 : x ⬝ᵥ x = y ⬝ᵥ y := by
      have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
      calc x ⬝ᵥ x = x ⬝ᵥ ((U * Uᴴ) *ᵥ x) := by rw [hUU, Matrix.one_mulVec]
        _ = x ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ x)) := by rw [← Matrix.mulVec_mulVec]
        _ = (x ᵥ* U) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
        _ = y ⬝ᵥ y := by rw [hyt]
    rw [h1]
    simp only [dotProduct, sq]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (Finset.le_sup' hS.eigenvalues (Finset.mem_univ k)) (sq_nonneg (y k))

/-- **Symmetrization Spectral Bound (`TracialSOS` bridge):** for every irreducible nonnegative
matrix `A`, `perronRoot A ≤ λ_max((1 / 2) • (A + Aᵀ))`. -/
theorem perronRoot_le_max_eigenvalue_symPart [Nonempty V] {A : Matrix V V ℝ} (hA : IsIrreducible A) :
    perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty (symPart_isHermitian A).eigenvalues := by
  obtain ⟨v, hv, _, _, hAv⟩ := perron_frobenius_exists_right_eigenvector hA
  have hv_pos : 0 < v ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hv i) (hv i)) Finset.univ_nonempty
  have hray := rayleigh_le_max_eigenvalue_of_isHermitian (symPart_isHermitian A) v
  rw [← dotProduct_mulVec_eq_symPart A v, hAv, dotProduct_smul, smul_eq_mul] at hray
  exact le_of_mul_le_mul_right hray hv_pos

/-- **Exact Symmetric Perron–Eigenvalue Identity:** for every symmetric (`A.IsHermitian`)
irreducible nonnegative matrix `A`, `perronRoot A = max_k hA.eigenvalues k`. -/
theorem perronRoot_eq_max_eigenvalue_of_isHermitian [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : IsIrreducible A) (hH : A.IsHermitian) :
    perronRoot A = Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := by
  have hsym : symPart A = A := by
    ext i j
    have hAt : A j i = A i j := by
      have := congr_fun (congr_fun hH.eq i) j
      simpa [Matrix.conjTranspose_apply, star_trivial] using this
    simp only [symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, hAt]
    ring
  have hle : perronRoot A ≤ Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues := by
    have h := perronRoot_le_max_eigenvalue_symPart hIrr
    obtain ⟨v, hv, _, _, hAv⟩ := perron_frobenius_exists_right_eigenvector hIrr
    have hv_pos : 0 < v ⬝ᵥ v :=
      Finset.sum_pos (fun i _ => mul_pos (hv i) (hv i)) Finset.univ_nonempty
    have hray := rayleigh_le_max_eigenvalue_of_isHermitian hH v
    rw [hAv, dotProduct_smul, smul_eq_mul] at hray
    exact le_of_mul_le_mul_right hray hv_pos
  have hge : Finset.univ.sup' Finset.univ_nonempty hH.eigenvalues ≤ perronRoot A := by
    rw [Finset.sup'_le_iff]
    intro k _
    let U : Matrix V V ℝ := hH.eigenvectorUnitary
    let ek : V → ℝ := fun i => U i k
    have hek_norm : ek ⬝ᵥ ek = 1 := by
      have h := congr_fun (congr_fun (Unitary.coe_star_mul_self hH.eigenvectorUnitary) k) k
      simpa [ek, U, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, star_trivial] using h
    have hek_ne : (fun i => (ek i : ℂ)) ≠ 0 := by
      intro h0
      have h1 : ek = 0 := funext fun i => Complex.ofReal_injective (congr_fun h0 i)
      rw [h1] at hek_norm
      simp at hek_norm
    have hAek : A *ᵥ ek = hH.eigenvalues k • ek := by
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hspec
      have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      have hcol : A * U = U * Matrix.diagonal hH.eigenvalues := by
        calc A * U = U * Matrix.diagonal hH.eigenvalues * (Uᴴ * U) := by
              conv_lhs => rw [hspec]
              simp only [U, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, Matrix.mul_assoc]
          _ = U * Matrix.diagonal hH.eigenvalues := by rw [hUU, Matrix.mul_one]
      ext i
      have h1 := congr_fun (congr_fun hcol i) k
      rw [Matrix.mul_diagonal] at h1
      simpa [ek, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h1
    have hAek_c : (A.map Complex.ofReal) *ᵥ (fun i => (ek i : ℂ)) =
        (hH.eigenvalues k : ℂ) • (fun i => (ek i : ℂ)) := by
      ext i
      have hi := congr_fun hAek i
      have hlhs : ((A.map Complex.ofReal) *ᵥ (fun j => (ek j : ℂ))) i =
          (((A *ᵥ ek) i : ℝ) : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [hlhs, hi]
      simp
    have hdom := perron_frobenius_complex_eigenvalue_norm_le hIrr.1 hek_ne hAek_c
    rw [Complex.norm_real] at hdom
    exact (le_abs_self _).trans hdom
  exact le_antisymm hle hge

/-! ### 4.3 Minimax, Lorentzian–Burg, & Sinkhorn Bridge (`DATG.Core.DPCG`) -/

/-- Positive diagonal similarity transform `diagSim d A = D A D⁻¹`. -/
noncomputable def diagSim (d : V → ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  diagScale d (fun j => (d j)⁻¹) A

omit [DecidableEq V] in
/-- Positive diagonal similarity preserves `perronRoot` for every nonnegative matrix. -/
theorem perronRoot_diagSim [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    perronRoot (diagSim d A) = perronRoot A := by
  have hDA_nn : IsNonneg (diagSim d A) :=
    diagScale_isNonneg (fun i => le_of_lt (hd i)) (fun j => inv_nonneg.mpr (le_of_lt (hd j))) hA
  have hcw_eq : ∀ x : V → ℝ, (∀ i, 0 < x i) →
      cwUpper (diagSim d A) x = cwUpper A (fun j => (d j)⁻¹ * x j) := by
    intro x hx
    unfold cwUpper
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ => ?_
    have hmv : ((diagSim d A) *ᵥ x) i = d i * (A *ᵥ (fun j => (d j)⁻¹ * x j)) i := by
      simp only [Matrix.mulVec, dotProduct, diagSim, diagScale_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmv]
    field_simp [ne_of_gt (hd i), ne_of_gt (hx i)]
  have hset : {r : ℝ | ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ r = cwUpper (diagSim d A) x} =
      {r : ℝ | ∃ y : V → ℝ, (∀ i, 0 < y i) ∧ r = cwUpper A y} := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun j => (d j)⁻¹ * x j, fun j => mul_pos (inv_pos.mpr (hd j)) (hx j), hcw_eq x hx⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun j => d j * y j, fun j => mul_pos (hd j) (hy j), ?_⟩
      rw [hcw_eq _ (fun j => mul_pos (hd j) (hy j))]
      congr 1
      ext j
      field_simp [ne_of_gt (hd j)]
  unfold perronRoot
  rw [hset]

omit [DecidableEq V] in
/-- Collatz–Wielandt lower bound on `DPCG.vPrimal` at any strictly positive simplex point `x`. -/
theorem cwLower_mul_min_le_vPrimal [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {x : DPCG.Simplex V} (hx : x.IsPos) :
    cwLower A x * (Finset.univ.inf' Finset.univ_nonempty x) ≤ DPCG.vPrimal A := by
  have hrow : cwLower A x * (Finset.univ.inf' Finset.univ_nonempty x) ≤ DPCG.rowMin A x := by
    refine (DPCG.le_rowMin_iff (M := fun i j => A i j) x _).mpr fun i => ?_
    calc cwLower A x * (Finset.univ.inf' Finset.univ_nonempty x)
        ≤ cwLower A x * x i :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le (fun k => x k) (Finset.mem_univ i))
            (cwLower_nonneg hA hx)
      _ ≤ (A *ᵥ x) i := cwLower_mul_le A hx i
      _ = DPCG.matVec A x i := rfl
  exact hrow.trans (DPCG.rowMin_le_vPrimal A x)

omit [DecidableEq V] in
/-- Collatz–Wielandt upper bound on `DPCG.vDual` at any strictly positive simplex point `y`. -/
theorem vDual_le_cwUpper_transpose_mul_max [Nonempty V] {A : Matrix V V ℝ} (hA : IsNonneg A)
    {y : DPCG.Simplex V} (hy : y.IsPos) :
    DPCG.vDual A ≤ cwUpper Aᵀ y * (Finset.univ.sup' Finset.univ_nonempty y) := by
  have hcol : DPCG.colMax A y ≤ cwUpper Aᵀ y * (Finset.univ.sup' Finset.univ_nonempty y) := by
    refine (DPCG.colMax_le_iff (M := fun i j => A i j) y _).mpr fun j => ?_
    have hmat : DPCG.matTVec A y j = (Aᵀ *ᵥ y) j := rfl
    rw [hmat]
    calc (Aᵀ *ᵥ y) j ≤ cwUpper Aᵀ y * y j := mulVec_le_cwUpper_mul Aᵀ hy j
      _ ≤ cwUpper Aᵀ y * (Finset.univ.sup' Finset.univ_nonempty y) :=
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => y k) (Finset.mem_univ j))
            (cwUpper_nonneg ((isNonneg_transpose_iff A).mpr hA) hy)
  exact (DPCG.vDual_le_colMax A y).trans hcol

/-- **Perron–Lorentzian–Burg Bridge (`DPCG`):** for every irreducible nonnegative matrix `A` with
normalized Perron eigenvectors `v, u : DPCG.Simplex V` (`A *ᵥ v = ρ • v`, `Aᵀ *ᵥ u = ρ • u`) and
every positive polarization `w : DPCG.Simplex V`, `DPCG.gammaLor A w` is sandwiched between
`ρ * ∏_i v_i^{w_i}` and `exp(D_KL(w ‖ u)) * ρ * max_j u_j`. -/
theorem perronRoot_dpcg_lorentzian_bounds [Nonempty V] {A : Matrix V V ℝ} (hA : IsIrreducible A)
    {v u : DPCG.Simplex V} (hu : u.IsPos)
    (hAv : A *ᵥ v = perronRoot A • v) (hAu : Aᵀ *ᵥ u = perronRoot A • u)
    {w : DPCG.Simplex V} (hw : w.IsPos) :
    perronRoot A * (∏ i : V, (v i) ^ (w i)) ≤ DPCG.gammaLor A w ∧
      DPCG.gammaLor A w ≤
        Real.exp (DPCG.klDiv w u) * (perronRoot A * Finset.univ.sup' Finset.univ_nonempty u) := by
  obtain ⟨_, _, _, hρ_pos, _⟩ := perron_frobenius_exists_right_eigenvector hA
  constructor
  · have hlor : DPCG.lorentzianObj A w v = perronRoot A * ∏ i : V, (v i) ^ (w i) := by
      unfold DPCG.lorentzianObj
      have hmv : ∀ i : V, DPCG.matVec A v i = perronRoot A * v i := fun i => by
        change (A *ᵥ v) i = perronRoot A * v i
        rw [hAv, Pi.smul_apply, smul_eq_mul]
      calc ∏ i : V, (DPCG.matVec A v i) ^ (w i)
          = ∏ i : V, ((perronRoot A) ^ (w i) * (v i) ^ (w i)) :=
            Finset.prod_congr rfl fun i _ => by
              rw [hmv i, Real.mul_rpow (le_of_lt hρ_pos) (v.nonneg i)]
        _ = (∏ i : V, (perronRoot A) ^ (w i)) * (∏ i : V, (v i) ^ (w i)) :=
            Finset.prod_mul_distrib
        _ = perronRoot A * (∏ i : V, (v i) ^ (w i)) := by
            congr 1
            rw [← Real.rpow_sum_of_pos hρ_pos, w.sum_eq_one, Real.rpow_one]
    rw [← hlor]
    exact DPCG.lorentzianObj_le_gammaLor A w v
  · have hcol : DPCG.colMax A u = perronRoot A * Finset.univ.sup' Finset.univ_nonempty u := by
      apply le_antisymm
      · refine (DPCG.colMax_le_iff (M := fun i j => A i j) u _).mpr fun j => ?_
        have h1 : DPCG.matTVec A u j = perronRoot A * u j := by
          change (Aᵀ *ᵥ u) j = perronRoot A * u j
          rw [hAu, Pi.smul_apply, smul_eq_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => u k) (Finset.mem_univ j))
          (le_of_lt hρ_pos)
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k => u k)
        have h1 : DPCG.matTVec A u j₀ = perronRoot A * u j₀ := by
          change (Aᵀ *ᵥ u) j₀ = perronRoot A * u j₀
          rw [hAu, Pi.smul_apply, smul_eq_mul]
        have hle := DPCG.le_colMax A u j₀
        change perronRoot A * (Finset.univ.sup' Finset.univ_nonempty fun k => u k) ≤ _
        rw [hj₀, ← h1]
        exact hle
    have hburg := DPCG.gammaLor_le_burgDual hA.1 hA.row_sum_pos hw hu
    change DPCG.gammaLor A w ≤ Real.exp (DPCG.klDiv w u) * DPCG.colMax A u at hburg
    rwa [hcol] at hburg

omit [DecidableEq V] in
/-- **Doubly Stochastic Exact Spectral & Minimax Identity:**
every doubly stochastic matrix `P` has `perronRoot P = 1`, `DPCG.vPrimal P = 1 / |V|`,
`DPCG.vDual P = 1 / |V|`, and `DPCG.gammaLor P uniform = 1 / |V|`. -/
theorem doublyStochastic_perronRoot_and_dpcg [Nonempty V] {P : Matrix V V ℝ}
    (hP : IsDoublyStochastic P) :
    perronRoot P = 1 ∧
      DPCG.vPrimal P = 1 / (Fintype.card V : ℝ) ∧
      DPCG.vDual P = 1 / (Fintype.card V : ℝ) ∧
      DPCG.gammaLor P DPCG.Simplex.uniform = 1 / (Fintype.card V : ℝ) := by
  have hP1 : P *ᵥ (fun _ => (1 : ℝ)) = (1 : ℝ) • (fun _ => (1 : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, hP.2.1 i]
  have hρ : perronRoot P = 1 :=
    (eigenvalue_eq_perronRoot_of_pos_eigenvector hP.1 (fun _ => zero_lt_one) hP1).symm
  have hrow_unif : DPCG.rowMin P DPCG.Simplex.uniform = 1 / (Fintype.card V : ℝ) := by
    change DPCG.kappa (fun i j => P i j) = 1 / (Fintype.card V : ℝ)
    rw [DPCG.kappa_eq]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : V => ∑ j : V, P i j) = 1 := by
      have hcon : (fun i : V => ∑ j : V, P i j) = fun _ => 1 := funext hP.2.1
      rw [hcon]
      apply le_antisymm
      · exact Finset.inf'_le (fun _ : V => (1 : ℝ)) (Finset.mem_univ (Classical.arbitrary V))
      · rw [Finset.le_inf'_iff]; intro _ _; exact le_rfl
    rw [hinf, mul_one, one_div]
  have hcol_unif : DPCG.colMax P DPCG.Simplex.uniform = 1 / (Fintype.card V : ℝ) := by
    apply le_antisymm
    · refine (DPCG.colMax_le_iff (M := fun i j => P i j) DPCG.Simplex.uniform _).mpr fun j => ?_
      simp only [DPCG.matTVec, DPCG.Simplex.uniform_apply, ← Finset.sum_mul, hP.2.2 j, one_mul,
        one_div, le_refl]
    · have hle := DPCG.le_colMax P DPCG.Simplex.uniform (Classical.arbitrary V)
      simp only [DPCG.matTVec, DPCG.Simplex.uniform_apply, ← Finset.sum_mul, hP.2.2 _, one_mul] at hle
      rw [one_div]
      exact hle
  have hvP : DPCG.vPrimal P = 1 / (Fintype.card V : ℝ) := by
    apply le_antisymm
    · calc DPCG.vPrimal P ≤ DPCG.vDual P := DPCG.vPrimal_le_vDual P
        _ ≤ DPCG.colMax P DPCG.Simplex.uniform := DPCG.vDual_le_colMax P _
        _ = 1 / (Fintype.card V : ℝ) := hcol_unif
    · rw [← hrow_unif]
      exact DPCG.rowMin_le_vPrimal P DPCG.Simplex.uniform
  have hvD : DPCG.vDual P = 1 / (Fintype.card V : ℝ) := by
    rw [← DPCG.vonNeumann_minimax P, hvP]
  have hrow_pos : ∀ i : V, 0 < ∑ j : V, P i j := fun i => by rw [hP.2.1 i]; exact zero_lt_one
  have hgam : DPCG.gammaLor P DPCG.Simplex.uniform = 1 / (Fintype.card V : ℝ) := by
    have hopt : DPCG.colMax P DPCG.Simplex.uniform = DPCG.vDual P := by rw [hcol_unif, hvD]
    rw [(DPCG.gammaLor_eq_vDual_of_pos_optimal hP.1 hrow_pos DPCG.Simplex.uniform_isPos hopt).1, hvD]
  exact ⟨hρ, hvP, hvD, hgam⟩

/-- **Sinkhorn–DPCG Unification Bridge:**
every matrix `A` with total support (in particular every strictly positive matrix `IsPos A`)
admits positive diagonal scalings `d₁, d₂` such that `P = diagScale d₁ d₂ A` is doubly stochastic
with `perronRoot P = 1`, `DPCG.vPrimal P = 1 / |V|`, and `DPCG.gammaLor P uniform = 1 / |V|`. -/
theorem sinkhorn_dpcg_bridge [Nonempty V] {A : Matrix V V ℝ} (hTS : HasTotalSupport A) :
    ∃ d₁ d₂ : V → ℝ, (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧
      IsDoublyStochastic (diagScale d₁ d₂ A) ∧
      perronRoot (diagScale d₁ d₂ A) = 1 ∧
      DPCG.vPrimal (diagScale d₁ d₂ A) = 1 / (Fintype.card V : ℝ) ∧
      DPCG.gammaLor (diagScale d₁ d₂ A) DPCG.Simplex.uniform = 1 / (Fintype.card V : ℝ) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, hds⟩ := exists_sinkhorn_scaling_of_hasTotalSupport hTS
  obtain ⟨hρ, hvP, _, hgam⟩ := doublyStochastic_perronRoot_and_dpcg hds
  exact ⟨d₁, d₂, hd₁, hd₂, hds, hρ, hvP, hgam⟩

/-- Strictly positive specialization of the Sinkhorn–DPCG bridge. -/
theorem sinkhorn_dpcg_bridge_of_isPos [Nonempty V] {A : Matrix V V ℝ} (hA : IsPos A) :
    ∃ d₁ d₂ : V → ℝ, (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧
      IsDoublyStochastic (diagScale d₁ d₂ A) ∧
      perronRoot (diagScale d₁ d₂ A) = 1 ∧
      DPCG.vPrimal (diagScale d₁ d₂ A) = 1 / (Fintype.card V : ℝ) ∧
      DPCG.gammaLor (diagScale d₁ d₂ A) DPCG.Simplex.uniform = 1 / (Fintype.card V : ℝ) :=
  sinkhorn_dpcg_bridge hA.hasTotalSupport

end CrossEngineBridges

end DATG.Core.SpectralPerron

