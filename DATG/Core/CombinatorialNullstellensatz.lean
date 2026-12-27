/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.RingTheory.Ideal.Span

/-!
# DATG.Core.CombinatorialNullstellensatz — Alon's Nullstellensatz & Alon–Tarsi List Coloring

Pure, maximum-generality algebraic, polynomial, permanent, and orientation list-coloring engine
for Directed Arithmetic Tensor Geometry (DATG) — zero conjecture-specific specialization:

1. **Alon's Combinatorial Nullstellensatz (1999) — Theorems I & II, Permanent Lemma, & Cauchy–Davenport:**
   - Ideal-membership / degree-bounded quotient decomposition (`combinatorial_nullstellensatz_I`,
     `mem_ideal_span_vanishingPoly`) over arbitrary commutative integral domains `R`.
   - Coefficient nonvanishing criterion (`combinatorial_nullstellensatz_finsupp`,
     `combinatorial_nullstellensatz`) with `totalDegree ≤ ∑ t`.
   - Exact permanent coefficient identity (`coeff_ones_linearProdPoly`) and the
     **Permanent Nonvanishing Lemma** (`permanent_nonzero_of_grid`).
   - **Cauchy–Davenport Theorem** (`cauchy_davenport`) in `ZMod p` via Combinatorial Nullstellensatz.

2. **Alon–Tarsi Theorem (1992) — Graph Polynomial, Eulerian Subdigraphs, & General List-Coloring:**
   - Graph polynomial `graphPoly R D = ∏_{(u,v) ∈ A(D)} (X u - X v)` on `DATG.Core.Coverage.Digraph V`.
   - Exact coefficient–Eulerian-subdigraph identity (`graphPoly_coeff_eq_eulerian_diff`):
     `[∏_v X_v^{d^+(v)}] P_D(X) = |EE(D)| - |EO(D)|` over ANY commutative ring `R`.
   - Full Alon–Tarsi list-coloring theorem over arbitrary integral domains
     (`alon_tarsi_list_coloring_domain`), characteristic-zero domains
     (`alon_tarsi_list_coloring_charZero`), and abstract color types (`alon_tarsi_list_coloring`),
     plus reversal symmetry (`eulerian_op_card_eq`, `alon_tarsi_inDeg_list_coloring`).
   - Exact cycle-parity reduction (`oddEulerian_eq_empty_of_no_odd_cycle`,
     `alon_tarsi_no_odd_cycle_list_coloring`), yielding both the acyclic orientation corollary
     (`alon_tarsi_acyclic_list_coloring`) and the bipartite orientation corollary
     (`alon_tarsi_bipartite_list_coloring`).

(Directed Vertex Menger's Theorem and Ai–Yi sharp fractional directed-cycle packing live in
`DATG.Core.CyclePacking`.)
-/

namespace DATG.Core.CombinatorialNullstellensatz

open Finset MvPolynomial
open scoped BigOperators Classical

/-! ## Section 1: Alon's Combinatorial Nullstellensatz, Permanent Lemma & Cauchy–Davenport -/

section Nullstellensatz

/-- Grid vanishing polynomial `g_i(X) = ∏_{s ∈ S} (X i - C s)` in variable `i`. -/
noncomputable def vanishingPoly {σ R : Type*} [CommRing R] (S : Finset R) (i : σ) :
    MvPolynomial σ R :=
  ∏ s ∈ S, (X i - C s)

lemma eval_vanishingPoly_eq_zero {σ R : Type*} [CommRing R] {S : Finset R} {i : σ}
    {x : σ → R} (hx : x i ∈ S) :
    MvPolynomial.eval x (vanishingPoly S i) = 0 := by
  unfold vanishingPoly
  rw [map_prod]
  exact Finset.prod_eq_zero hx (by simp)

private theorem degLex_monic_vanishingPoly {σ R : Type*} [CommRing R]
    [LinearOrder σ] [WellFoundedGT σ] (S : Finset R) (i : σ) :
    MonomialOrder.degLex.Monic (vanishingPoly S i) :=
  MonomialOrder.Monic.prod fun s _ => MonomialOrder.degLex.monic_X_sub_C i s

private theorem degLex_degree_vanishingPoly {σ R : Type*} [CommRing R] [Nontrivial R]
    [LinearOrder σ] [WellFoundedGT σ] (S : Finset R) (i : σ) :
    MonomialOrder.degLex.degree (vanishingPoly S i) = Finsupp.single i S.card := by
  unfold vanishingPoly
  rw [MonomialOrder.degree_prod_of_regular]
  · simp [Finset.sum_congr rfl fun s _ => MonomialOrder.degLex.degree_X_sub_C i s]
  · intro s _
    rw [MonomialOrder.degLex.monic_X_sub_C]
    exact isRegular_one

/-- Exact total degree of `h * vanishingPoly S i` over an integral domain when `h ≠ 0`. -/
theorem totalDegree_mul_vanishingPoly {σ R : Type*} [Finite σ] [CommRing R] [IsDomain R]
    (S : Finset R) (i : σ) {h : MvPolynomial σ R} (hh : h ≠ 0) :
    (h * vanishingPoly S i).totalDegree = h.totalDegree + S.card := by
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  rw [← MvPolynomial.degree_degLexDegree,
    MonomialOrder.degree_mul_of_isRegular_right hh
      (by simp [(degLex_monic_vanishingPoly S i).leadingCoeff_eq_one, isRegular_one]),
    degLex_degree_vanishingPoly, map_add, MvPolynomial.degree_degLexDegree, Finsupp.degree_single]

/-- **Alon's Combinatorial Nullstellensatz — Theorem I (Ideal Membership & Degree-Bounded Quotients):**
If `f ∈ MvPolynomial σ R` (over any commutative integral domain `R`) vanishes on the finite grid
`∏ i, S i` (with each `S i` nonempty), then `f = ∑ i, h i * ∏_{s ∈ S i} (X i - C s)` with
`(h i * g_i).totalDegree ≤ f.totalDegree` and explicit degree bound
`(h i).totalDegree + (S i).card ≤ f.totalDegree` whenever `h i ≠ 0`. -/
theorem combinatorial_nullstellensatz_I {σ R : Type*} [Fintype σ] [CommRing R] [IsDomain R]
    (S : σ → Finset R) (hSne : ∀ i, (S i).Nonempty)
    (f : MvPolynomial σ R) (hf : ∀ x : σ → R, (∀ i, x i ∈ S i) → MvPolynomial.eval x f = 0) :
    ∃ h : σ → MvPolynomial σ R,
      f = ∑ i : σ, h i * vanishingPoly (S i) i ∧
      (∀ i : σ, (h i * vanishingPoly (S i) i).totalDegree ≤ f.totalDegree) ∧
      (∀ i : σ, h i ≠ 0 → (h i).totalDegree + (S i).card ≤ f.totalDegree) := by
  obtain ⟨h₀, hdeg, hlin⟩ :=
    MvPolynomial.combinatorial_nullstellensatz_exists_linearCombination S hSne f hf
  refine ⟨fun i => h₀ i, ?_, ?_, ?_⟩
  · rw [hlin, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [vanishingPoly, smul_eq_mul]
  · intro i
    simpa [vanishingPoly, mul_comm] using hdeg i
  · intro i hi
    rw [← totalDegree_mul_vanishingPoly (S i) i hi]
    simpa [vanishingPoly, mul_comm] using hdeg i

/-- Ideal-theoretic formulation of Combinatorial Nullstellensatz Theorem I. -/
theorem mem_ideal_span_vanishingPoly {σ R : Type*} [Fintype σ] [CommRing R] [IsDomain R]
    (S : σ → Finset R) (hSne : ∀ i, (S i).Nonempty)
    (f : MvPolynomial σ R) (hf : ∀ x : σ → R, (∀ i, x i ∈ S i) → MvPolynomial.eval x f = 0) :
    f ∈ Ideal.span (Set.range fun i : σ => vanishingPoly (S i) i) := by
  obtain ⟨h, hsum, _, _⟩ := combinatorial_nullstellensatz_I S hSne f hf
  rw [hsum]
  refine Ideal.sum_mem _ fun i _ => ?_
  exact Ideal.mul_mem_left _ (h i) (Ideal.subset_span ⟨i, rfl⟩)

/-- **Alon's Combinatorial Nullstellensatz — Theorem II (`Finsupp` form):**
If `f ∈ MvPolynomial σ R` (over any integral domain `R`) satisfies `f.totalDegree ≤ t.degree`,
`f.coeff t ≠ 0`, and `t i < (S i).card` for all `i`, then `f` does not vanish on `∏ i, S i`. -/
theorem combinatorial_nullstellensatz_finsupp {σ R : Type*} [Finite σ] [CommRing R] [IsDomain R]
    (f : MvPolynomial σ R) (t : σ →₀ ℕ)
    (hdeg : f.totalDegree ≤ t.degree) (hcoeff : f.coeff t ≠ 0)
    (S : σ → Finset R) (hS : ∀ i, t i < (S i).card) :
    ∃ x : σ → R, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x f ≠ 0 := by
  have hge : t.degree ≤ f.totalDegree := by
    have ht : t ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff
    exact Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) ht
  exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
    f t hcoeff (le_antisymm hdeg hge) S hS

/-- **Alon's Combinatorial Nullstellensatz — Theorem II (Finite-index function form):**
Given `f ∈ MvPolynomial σ R` (`[Fintype σ]`, `[IsDomain R]`), exponent tuple `t : σ → ℕ` with
`f.totalDegree ≤ ∑ i, t i`, nonzero coefficient at `t`, and `|S i| > t i` for all `i`,
there exists `x ∈ ∏ i, S i` with `eval x f ≠ 0`. -/
theorem combinatorial_nullstellensatz {σ R : Type*} [Fintype σ] [CommRing R] [IsDomain R]
    (f : MvPolynomial σ R) (t : σ → ℕ)
    (hdeg : f.totalDegree ≤ ∑ i : σ, t i)
    (hcoeff : f.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0)
    (S : σ → Finset R) (hS : ∀ i, t i < (S i).card) :
    ∃ x : σ → R, (∀ i, x i ∈ S i) ∧ MvPolynomial.eval x f ≠ 0 := by
  let tf : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have htf_deg : tf.degree = ∑ i : σ, t i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
      simpa [Finsupp.mem_support_iff] using hi)
  exact combinatorial_nullstellensatz_finsupp f tf (htf_deg.symm ▸ hdeg) hcoeff S hS

/-! ### Permanent Nonvanishing Lemma -/

private lemma totalDegree_X_le_one {σ R : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- Product of affine linear forms `∏_i (∑_j A_{ij} X_j - b_i)`. -/
noncomputable def linearProdPoly {n R : Type*} [Fintype n] [CommRing R]
    (A : Matrix n n R) (b : n → R) : MvPolynomial n R :=
  ∏ i : n, ((∑ j : n, C (A i j) * X j) - C (b i))

private lemma totalDegree_linearForm_le {n R : Type*} [Fintype n] [CommRing R]
    (a : n → R) (c : R) :
    ((∑ j : n, C (a j) * X j) - C c : MvPolynomial n R).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact totalDegree_X_le_one j
  · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1

theorem totalDegree_linearProdPoly_le {n R : Type*} [Fintype n] [CommRing R]
    (A : Matrix n n R) (b : n → R) :
    (linearProdPoly A b).totalDegree ≤ Fintype.card n := by
  unfold linearProdPoly
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i : n, ((∑ j : n, C (A i j) * X j) - C (b i)).totalDegree
      ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => totalDegree_linearForm_le (A i) (b i)
    _ = Fintype.card n := by simp

private lemma prod_monomial_eq {σ ι R : Type*} [CommSemiring R]
    (s : Finset ι) (e : ι → (σ →₀ ℕ)) (c : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul_monomial]

/-- Exact permanent coefficient identity (holds over ANY commutative ring `R`):
the multilinear coefficient `[∏_j X_j]` of `∏_i (∑_j A_{ij} X_j - b_i)` equals `A.permanent`. -/
theorem coeff_ones_linearProdPoly {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (b : n → R) :
    (linearProdPoly A b).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) = A.permanent := by
  let ones : n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  let term : n → Option n → MvPolynomial n R := fun i o =>
    match o with
    | some j => MvPolynomial.monomial (Finsupp.single j 1) (A i j)
    | none => MvPolynomial.monomial 0 (-b i)
  let expF : (n → Option n) → (n →₀ ℕ) := fun f =>
    ∑ i : n, match f i with | some j => Finsupp.single j 1 | none => 0
  let scalF : (n → Option n) → R := fun f =>
    ∏ i : n, match f i with | some j => A i j | none => -b i
  have hfactor : ∀ i : n,
      (∑ j : n, C (A i j) * X j) - C (b i) = ∑ o : Option n, term i o := by
    intro i
    rw [Fintype.sum_option, sub_eq_add_neg, add_comm]
    congr 1
    · change -C (b i) = MvPolynomial.monomial 0 (-b i)
      rw [← map_neg, MvPolynomial.C_apply]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change C (A i j) * X j = MvPolynomial.monomial (Finsupp.single j 1) (A i j)
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  have hexpand : linearProdPoly A b =
      ∑ f : n → Option n, MvPolynomial.monomial (expF f) (scalF f) := by
    unfold linearProdPoly
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hprod := prod_monomial_eq Finset.univ
      (fun i => match f i with | some j => Finsupp.single j 1 | none => 0)
      (fun i => match f i with | some j => A i j | none => -b i)
    have hterm_eq : ∀ i : n, term i (f i) =
        MvPolynomial.monomial (match f i with | some j => Finsupp.single j 1 | none => 0)
          (match f i with | some j => A i j | none => -b i) := by
      intro i; cases f i <;> rfl
    rw [Finset.prod_congr rfl fun i _ => hterm_eq i]
    exact hprod
  rw [hexpand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hperm_iff : ∀ f : n → Option n,
      expF f = ones ↔ ∃ σ : Equiv.Perm n, f = fun i => some (σ i) := by
    intro f
    constructor
    · intro hf
      have hdeg : ∑ i : n, (match f i with | some _ => (1 : ℕ) | none => 0) = Fintype.card n := by
        have h1 : (expF f).degree = ones.degree := congrArg Finsupp.degree hf
        have h2 : ones.degree = Fintype.card n := by
          rw [Finsupp.degree_apply]
          have hsub : ∑ i ∈ ones.support, ones i = ∑ i : n, ones i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
              simpa [Finsupp.mem_support_iff] using hi)
          rw [hsub]
          simp [ones]
        have h3 : (expF f).degree =
            ∑ i : n, (match f i with | some _ => (1 : ℕ) | none => 0) := by
          simp only [expF, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases f i <;> simp
        omega
      have hsome : ∀ i : n, (f i).isSome = true := by
        intro i
        by_contra hnone
        have hfi : f i = none := by cases h : f i <;> simp_all
        have hlt : ∑ k : n, (match f k with | some _ => (1 : ℕ) | none => 0) <
            ∑ _k : n, (1 : ℕ) := by
          refine Finset.sum_lt_sum (fun k _ => by cases f k <;> simp) ⟨i, Finset.mem_univ i, ?_⟩
          simp [hfi]
        simp at hlt
        omega
      let g : n → n := fun i => (f i).get (hsome i)
      have hfg : ∀ i : n, f i = some (g i) := fun i => (Option.some_get (hsome i)).symm
      have hsurj : Function.Surjective g := by
        intro j
        have hj : (expF f) j = 1 := by
          rw [hf]
          rfl
        have hsumj : (expF f) j = ∑ i : n, if g i = j then 1 else 0 := by
          simp only [expF, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hfg i]
          simp [Finsupp.single_apply]
        rw [hsumj, Finset.sum_boole, Nat.cast_id] at hj
        have hne : (Finset.univ.filter fun i : n => g i = j).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      have hbij : Function.Bijective g :=
        ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      exact ⟨Equiv.ofBijective g hbij, funext fun i => hfg i⟩
    · rintro ⟨σ, rfl⟩
      ext j
      simp only [expF, Finsupp.finsetSum_apply, Finsupp.single_apply]
      have hiff : ∀ i : n, (σ i = j) ↔ (i = σ.symm j) := fun i =>
        ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
      simp_rw [hiff]
      simp [ones]
  let emb : Equiv.Perm n ↪ (n → Option n) :=
    ⟨fun σ i => some (σ i), fun σ₁ σ₂ h => by
      ext i
      exact Option.some.inj (congrFun h i)⟩
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun f : n → Option n => expF f = ones) =
      Finset.univ.map emb := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    rw [hperm_iff]
    constructor
    · rintro ⟨σ, rfl⟩; exact ⟨σ, rfl⟩
    · rintro ⟨σ, rfl⟩; exact ⟨σ, rfl⟩
  rw [hfilt, Finset.sum_map]
  have hperm_eq : ∑ σ : Equiv.Perm n, scalF (emb σ) = A.transpose.permanent := by
    unfold Matrix.permanent
    refine Finset.sum_congr rfl fun σ _ => ?_
    rfl
  rw [hperm_eq, Matrix.permanent_transpose]

/-- **Alon–Tarsi Permanent Nonvanishing Lemma (Alon–Tarsi 1989; Alon 1999 Theorem 2.1):**
If a square matrix `A` over an integral domain `R` has `A.permanent ≠ 0`, then for every target
vector `b : n → R` and every family of sets `S : n → Finset R` of size at least `2`, there exists
`x ∈ ∏ j, S j` such that `(A x)_i ≠ b_i` for every `i`. -/
theorem permanent_nonzero_of_grid {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [IsDomain R]
    (A : Matrix n n R) (hA : A.permanent ≠ 0) (b : n → R)
    (S : n → Finset R) (hS : ∀ j, 2 ≤ (S j).card) :
    ∃ x : n → R, (∀ j, x j ∈ S j) ∧ ∀ i : n, (∑ j : n, A i j * x j) ≠ b i := by
  have hdeg : (linearProdPoly A b).totalDegree ≤ ∑ _j : n, 1 := by
    simpa using totalDegree_linearProdPoly_le A b
  have hcoeff : (linearProdPoly A b).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) ≠ 0 := by
    rw [coeff_ones_linearProdPoly]
    exact hA
  obtain ⟨x, hxS, hxeval⟩ :=
    combinatorial_nullstellensatz (linearProdPoly A b) (fun _ => 1) hdeg hcoeff S
      (fun j => by have := hS j; omega)
  refine ⟨x, hxS, fun i hi => hxeval ?_⟩
  unfold linearProdPoly
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hi]

/-! ### Cauchy–Davenport Theorem via Combinatorial Nullstellensatz -/

private lemma totalDegree_prod_add_sub_C_le {R : Type*} [CommRing R] (K : Finset R) :
    (∏ c ∈ K, (X (0 : Fin 2) + X (1 : Fin 2) - C c : MvPolynomial (Fin 2) R)).totalDegree ≤
      K.card := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ c : R, (X (0 : Fin 2) + X (1 : Fin 2) - C c : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
    intro c
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one 0) (totalDegree_X_le_one 1))
    · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
  calc ∑ c ∈ K, (X (0 : Fin 2) + X (1 : Fin 2) - C c : MvPolynomial (Fin 2) R).totalDegree
      ≤ ∑ _c ∈ K, 1 := Finset.sum_le_sum fun c _ => h1 c
    _ = K.card := by simp

private lemma coeff_prod_add_sub_C_top {R : Type*} [CommRing R] (K : Finset R)
    (t : Fin 2 →₀ ℕ) (ht : t.degree = K.card) :
    (∏ c ∈ K, (X (0 : Fin 2) + X (1 : Fin 2) - C c : MvPolynomial (Fin 2) R)).coeff t =
      ((X (0 : Fin 2) + X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ K.card).coeff t := by
  induction K using Finset.induction_on generalizing t with
  | empty => simp
  | @insert c s hcs ih =>
    rw [Finset.prod_insert hcs, Finset.card_insert_of_notMem hcs, pow_succ']
    set P : MvPolynomial (Fin 2) R := ∏ x ∈ s, (X 0 + X 1 - C x)
    set Q : MvPolynomial (Fin 2) R := (X 0 + X 1) ^ s.card
    have hPdeg : P.totalDegree ≤ s.card := totalDegree_prod_add_sub_C_le s
    rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
    have hzero : P.coeff t = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      have ht' : t.degree = s.card + 1 := by simpa [Finset.card_insert_of_notMem hcs] using ht
      change P.totalDegree < t.degree
      omega
    rw [hzero, mul_zero, sub_zero, add_mul, add_mul]
    simp only [AddMonoidAlgebra.coeff_add]
    have hX : ∀ i : Fin 2, (X i * P).coeff t = (X i * Q).coeff t := by
      intro i
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul, one_mul]
        apply ih
        have hadd : (t - Finsupp.single i 1) + Finsupp.single i 1 = t :=
          tsub_add_cancel_of_le hle
        have hdeg_add : (t - Finsupp.single i 1).degree + 1 = t.degree := by
          have := congrArg Finsupp.degree hadd
          simpa [map_add, Finsupp.degree_single] using this
        have ht' : t.degree = s.card + 1 := by simpa [Finset.card_insert_of_notMem hcs] using ht
        omega
      · rfl
    change (X 0 * P).coeff t + (X 1 * P).coeff t = (X 0 * Q).coeff t + (X 1 * Q).coeff t
    rw [hX 0, hX 1]

private lemma coeff_X_add_X_pow {R : Type*} [CommRing R] (a b : ℕ) :
    ((X (0 : Fin 2) + X (1 : Fin 2) : MvPolynomial (Fin 2) R) ^ (a + b)).coeff
      (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) =
      ((a + b).choose a : R) := by
  rw [add_pow, MvPolynomial.coeff_sum]
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have hterm : ∀ k ∈ Finset.range (a + b + 1),
      ((X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ k * X 1 ^ (a + b - k) *
        ((a + b).choose k : MvPolynomial (Fin 2) R)).coeff t =
        if k = a then ((a + b).choose a : R) else 0 := by
    intro k hk
    have hmon : (X (0 : Fin 2) : MvPolynomial (Fin 2) R) ^ k * X 1 ^ (a + b - k) *
        ((a + b).choose k : MvPolynomial (Fin 2) R) =
        MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 (a + b - k))
          ((a + b).choose k : R) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, ← map_natCast MvPolynomial.C, mul_comm,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hka : k = a
    · subst k
      have : a + b - a = b := Nat.add_sub_cancel_left a b
      rw [this]
      simp [t]
    · have hne : Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (a + b - k) ≠ t := by
        intro heq
        have h0 := DFunLike.congr_fun heq (0 : Fin 2)
        simp [t] at h0
        exact hka h0
      rw [ite_eq_right (fun h => (hne h).elim), ite_eq_right (fun h => (hka h).elim)]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.mem_range]

/-- **Cauchy–Davenport Theorem (via Alon's Combinatorial Nullstellensatz):**
For any prime `p` and nonempty `A, B ⊆ ZMod p`, `|A + B| ≥ min p (|A| + |B| - 1)`. -/
theorem cauchy_davenport {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p))
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (Finset.image₂ (· + ·) A B).card := by
  set S : Finset (ZMod p) := Finset.image₂ (· + ·) A B
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
  by_cases hbig : p ≤ A.card + B.card - 1
  · rw [min_eq_left hbig]
    have hS_univ : S = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro c
      let B' : Finset (ZMod p) := B.image fun b => c - b
      have hB'_card : B'.card = B.card :=
        Finset.card_image_of_injective B fun x y hxy => by
          have : c - (c - x) = c - (c - y) := congrArg (c - ·) hxy
          simpa using this
      have hnotdisj : ¬ Disjoint A B' := by
        intro hdisj
        have hunion := Finset.card_union_of_disjoint hdisj
        have hle : (A ∪ B').card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
        rw [ZMod.card p] at hle
        omega
      rw [Finset.not_disjoint_iff] at hnotdisj
      obtain ⟨a, haA, haB'⟩ := hnotdisj
      obtain ⟨b, hbB, hab⟩ := Finset.mem_image.mp haB'
      refine Finset.mem_image₂.mpr ⟨a, haA, b, hbB, ?_⟩
      rw [← hab]
      ring
    rw [hS_univ, Finset.card_univ, ZMod.card p]
  · push Not at hbig
    rw [min_eq_right (le_of_lt hbig)]
    by_contra hlt
    push Not at hlt
    set a : ℕ := A.card - 1
    set b : ℕ := B.card - 1
    have hab_eq : a + b = A.card + B.card - 2 := by omega
    have hS_le : S.card ≤ a + b := by omega
    have hab_lt_p : a + b < p := by omega
    have hcomp_card : a + b - S.card ≤ (Finset.univ \ S).card := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, ZMod.card p] at hsdiff
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp_card
    let K : Finset (ZMod p) := S ∪ T
    have hSK : S ⊆ K := Finset.subset_union_left
    have hST_disj : Disjoint S T :=
      Finset.disjoint_sdiff.mono_right hTsub
    have hK_eq : K.card = a + b := by
      rw [Finset.card_union_of_disjoint hST_disj, hTcard]
      omega
    let f : MvPolynomial (Fin 2) (ZMod p) := ∏ c ∈ K, (X 0 + X 1 - C c)
    let t : Fin 2 → ℕ := ![a, b]
    have htf : Finsupp.equivFunOnFinite.symm t =
        Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b := by
      ext i
      fin_cases i <;> simp [t]
    have hdeg : f.totalDegree ≤ ∑ i : Fin 2, t i := by
      have hsumt : ∑ i : Fin 2, t i = a + b := by simp [Fin.sum_univ_two, t]
      rw [hsumt, ← hK_eq]
      exact totalDegree_prod_add_sub_C_le K
    have hcoeff : f.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0 := by
      rw [htf]
      have htdeg : (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b).degree = K.card := by
        rw [hK_eq, map_add, Finsupp.degree_single, Finsupp.degree_single]
      rw [coeff_prod_add_sub_C_top K _ htdeg, hK_eq, coeff_X_add_X_pow]
      intro hzero
      have hdvd : p ∣ (a + b).choose a := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have hcop : p.Coprime ((a + b).choose a) :=
        (Fact.out : p.Prime).coprime_choose_of_lt hab_lt_p (Nat.le_add_right a b)
      have h1 : p ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd dvd_rfl hdvd
      exact (Fact.out : p.Prime).not_dvd_one h1
    let lists : Fin 2 → Finset (ZMod p) := ![A, B]
    have hlists : ∀ i : Fin 2, t i < (lists i).card := by
      intro i
      fin_cases i <;> simp [t, lists, a, b] <;> omega
    obtain ⟨x, hx, hxeval⟩ := combinatorial_nullstellensatz f t hdeg hcoeff lists hlists
    have hx0 : x 0 ∈ A := hx 0
    have hx1 : x 1 ∈ B := hx 1
    have hmemK : x 0 + x 1 ∈ K := hSK (Finset.mem_image₂.mpr ⟨x 0, hx0, x 1, hx1, rfl⟩)
    apply hxeval
    unfold f
    rw [map_prod]
    exact Finset.prod_eq_zero hmemK (by simp)

end Nullstellensatz

/-! ## Section 2: Alon–Tarsi Theorem (1992) — Graph Polynomial, Eulerian Subdigraphs & List-Coloring -/

section AlonTarsi

open DATG.Core.Coverage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed arc set `A(D) ⊆ V × V` of a finite loopless digraph `D`. -/
noncomputable def arcSet (D : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun e => D.adj e.1 e.2

/-- Out-degree `d_D^+(v)` of vertex `v` in `D`. -/
noncomputable def outDeg (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj v u).card

/-- In-degree `d_D^-(v)` of vertex `v` in `D`. -/
noncomputable def inDeg (D : Digraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun u => D.adj u v).card

/-- Out-degree of vertex `v` inside a spanning arc subset `H ⊆ V × V`. -/
def subOutDeg (H : Finset (V × V)) (v : V) : ℕ :=
  (H.filter fun e => e.1 = v).card

/-- In-degree of vertex `v` inside a spanning arc subset `H ⊆ V × V`. -/
def subInDeg (H : Finset (V × V)) (v : V) : ℕ :=
  (H.filter fun e => e.2 = v).card

/-- A spanning subdigraph `H ⊆ A(D)` is Eulerian if `d_H^+(v) = d_H^-(v)` for all `v`. -/
def IsEulerianSubdigraph (D : Digraph V) (H : Finset (V × V)) : Prop :=
  H ⊆ arcSet D ∧ ∀ v : V, subOutDeg H v = subInDeg H v

/-- All Eulerian spanning subdigraphs of `D`. -/
noncomputable def eulerianSubdigraphs (D : Digraph V) : Finset (Finset (V × V)) :=
  (arcSet D).powerset.filter fun H => ∀ v : V, subOutDeg H v = subInDeg H v

/-- Even Eulerian spanning subdigraphs `EE(D)` (even number of arcs). -/
noncomputable def evenEulerian (D : Digraph V) : Finset (Finset (V × V)) :=
  (eulerianSubdigraphs D).filter fun H => Even H.card

/-- Odd Eulerian spanning subdigraphs `EO(D)` (odd number of arcs). -/
noncomputable def oddEulerian (D : Digraph V) : Finset (Finset (V × V)) :=
  (eulerianSubdigraphs D).filter fun H => Odd H.card

/-- Graph polynomial `P_D(X) = ∏_{(u,v) ∈ A(D)} (X u - X v)` over a commutative ring `R`. -/
noncomputable def graphPoly (R : Type*) [CommRing R] (D : Digraph V) : MvPolynomial V R :=
  ∏ e ∈ arcSet D, (X e.1 - X e.2)

/-- Out-degree monomial exponent `v ↦ d_D^+(v)` as a `Finsupp`. -/
noncomputable def outDegMonomial (D : Digraph V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (outDeg D)

/-- Proper vertex coloring of the underlying graph of `D` (`u → v ⇒ c u ≠ c v`). -/
def IsProperColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  ∀ u v : V, D.adj u v → c u ≠ c v

/-- Acyclicity of `D`: no vertex has a nonempty directed walk back to itself. -/
def IsAcyclic (D : Digraph V) : Prop :=
  ∀ v : V, ¬ Relation.TransGen D.adj v v

/-- Bipartiteness (2-colorability) of `D`. -/
def IsBipartite (D : Digraph V) : Prop :=
  ∃ φ : V → Bool, ∀ u v : V, D.adj u v → φ u ≠ φ v

/-- Directed walk predicate on vertex lists: consecutive vertices are joined by arcs of `D`. -/
def IsWalk {W : Type*} (D : Digraph W) : List W → Prop
  | [] => True
  | [_] => True
  | u :: v :: t => D.adj u v ∧ IsWalk D (v :: t)

/-- A simple directed cycle in `D`, represented as a nonempty duplicate-free vertex list `c`
forming a walk whose last vertex has an arc back to its first vertex. -/
def IsDirectedCycle {W : Type*} (D : Digraph W) (c : List W) : Prop :=
  ∃ (hne : c ≠ []), c.Nodup ∧ IsWalk D c ∧ D.adj (c.getLast hne) (c.head hne)

/-- Every simple directed cycle in `D` has even length. -/
def HasNoOddDirectedCycle (D : Digraph V) : Prop :=
  ∀ c : List V, IsDirectedCycle D c → Even c.length

omit [DecidableEq V] in
lemma mem_arcSet {D : Digraph V} {e : V × V} : e ∈ arcSet D ↔ D.adj e.1 e.2 := by
  simp [arcSet]

lemma mem_eulerianSubdigraphs {D : Digraph V} {H : Finset (V × V)} :
    H ∈ eulerianSubdigraphs D ↔ IsEulerianSubdigraph D H := by
  simp [eulerianSubdigraphs, IsEulerianSubdigraph]

lemma empty_mem_eulerianSubdigraphs (D : Digraph V) : ∅ ∈ eulerianSubdigraphs D := by
  rw [mem_eulerianSubdigraphs]
  exact ⟨Finset.empty_subset _, fun v => by simp [subOutDeg, subInDeg]⟩

lemma empty_mem_evenEulerian (D : Digraph V) : ∅ ∈ evenEulerian D := by
  simp [evenEulerian, empty_mem_eulerianSubdigraphs]

lemma subOutDeg_arcSet (D : Digraph V) (v : V) : subOutDeg (arcSet D) v = outDeg D v := by
  unfold subOutDeg outDeg
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, mem_arcSet] at he ⊢
    exact ⟨Finset.mem_univ _, he.2 ▸ he.1⟩
  · intro e₁ he₁ e₂ he₂ h2
    simp only [Finset.mem_filter] at he₁ he₂
    exact Prod.ext (he₁.2.trans he₂.2.symm) h2
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨(v, u), by simp [mem_arcSet, hu], rfl⟩

lemma subInDeg_arcSet (D : Digraph V) (v : V) : subInDeg (arcSet D) v = inDeg D v := by
  unfold subInDeg inDeg
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, mem_arcSet] at he ⊢
    exact ⟨Finset.mem_univ _, he.2 ▸ he.1⟩
  · intro e₁ he₁ e₂ he₂ h1
    simp only [Finset.mem_filter] at he₁ he₂
    exact Prod.ext h1 (he₁.2.trans he₂.2.symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨(u, v), by simp [mem_arcSet, hu], rfl⟩

lemma sum_outDeg_eq_card_arcSet (D : Digraph V) : ∑ v : V, outDeg D v = (arcSet D).card := by
  have hpart : ∑ v : V, subOutDeg (arcSet D) v = (arcSet D).card := by
    unfold subOutDeg
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro u _ v _ huv
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e heu hev
      simp only [Finset.mem_filter] at heu hev
      exact huv (heu.2.symm.trans hev.2)
  simpa [subOutDeg_arcSet] using hpart

omit [Fintype V] in
lemma subOutDeg_sdiff_add {A H : Finset (V × V)} (hH : H ⊆ A) (v : V) :
    subOutDeg H v + subOutDeg (A \ H) v = subOutDeg A v := by
  unfold subOutDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨he, h1⟩ | ⟨⟨he, _⟩, h1⟩)
      · exact ⟨hH he, h1⟩
      · exact ⟨he, h1⟩
    · rintro ⟨he, h1⟩
      by_cases heH : e ∈ H
      · exact Or.inl ⟨heH, h1⟩
      · exact Or.inr ⟨⟨he, heH⟩, h1⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at he1 he2
    exact he2.1.2 he1.1

omit [DecidableEq V] in
lemma eval_graphPoly_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    (D : Digraph V) (c : V → R) :
    MvPolynomial.eval c (graphPoly R D) ≠ 0 ↔ IsProperColoring D c := by
  unfold graphPoly IsProperColoring
  rw [map_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro h u v huv hc
    have hne := h (u, v) (mem_arcSet.mpr huv)
    simp [hc] at hne
  · intro h e he
    simp only [map_sub, MvPolynomial.eval_X, sub_ne_zero]
    exact h e.1 e.2 (mem_arcSet.mp he)

theorem totalDegree_graphPoly_le (R : Type*) [CommRing R] (D : Digraph V) :
    (graphPoly R D).totalDegree ≤ ∑ v : V, outDeg D v := by
  rw [sum_outDeg_eq_card_arcSet]
  unfold graphPoly
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ e : V × V, (X e.1 - X e.2 : MvPolynomial V R).totalDegree ≤ 1 := by
    intro e
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ?_)
    rw [MvPolynomial.totalDegree_neg]
    exact totalDegree_X_le_one _
  calc ∑ e ∈ arcSet D, (X e.1 - X e.2 : MvPolynomial V R).totalDegree
      ≤ ∑ _e ∈ arcSet D, 1 := Finset.sum_le_sum fun e _ => h1 e
    _ = (arcSet D).card := by simp

omit [Fintype V] in
private lemma prod_neg_X_snd {R : Type*} [CommRing R] (H : Finset (V × V)) :
    ∏ e ∈ H, (-X e.2 : MvPolynomial V R) =
      MvPolynomial.monomial (∑ e ∈ H, Finsupp.single e.2 1) ((-1 : R) ^ H.card) := by
  induction H using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert e s he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he, Finset.card_insert_of_notMem he, pow_succ', ih]
    have hneg : (-X e.2 : MvPolynomial V R) = MvPolynomial.monomial (Finsupp.single e.2 1) (-1) := by
      ext m
      simp [MvPolynomial.X, MvPolynomial.coeff_monomial]
    rw [hneg, MvPolynomial.monomial_mul_monomial]

omit [Fintype V] in
private lemma prod_X_fst {R : Type*} [CommRing R] (H : Finset (V × V)) :
    ∏ e ∈ H, (X e.1 : MvPolynomial V R) =
      MvPolynomial.monomial (∑ e ∈ H, Finsupp.single e.1 1) (1 : R) := by
  induction H using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert e s he ih =>
    rw [Finset.prod_insert he, Finset.sum_insert he, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- **Exact Alon–Tarsi Coefficient–Eulerian-Subdigraph Identity (Alon–Tarsi 1992):**
Over ANY commutative ring `R`, the coefficient of `∏_v X_v^{d_D^+(v)}` in the graph polynomial
`P_D(X) = ∏_{(u,v) ∈ A(D)} (X u - X v)` equals `|EE(D)| - |EO(D)|`. -/
theorem graphPoly_coeff_eq_eulerian_diff (R : Type*) [CommRing R] (D : Digraph V) :
    (graphPoly R D).coeff (outDegMonomial D) =
      ((evenEulerian D).card : R) - ((oddEulerian D).card : R) := by
  have hexpand : graphPoly R D =
      ∑ H ∈ (arcSet D).powerset,
        MvPolynomial.monomial
          ((∑ e ∈ H, Finsupp.single e.2 1) + (∑ e ∈ arcSet D \ H, Finsupp.single e.1 1))
          ((-1 : R) ^ H.card) := by
    unfold graphPoly
    have hsub : ∀ e ∈ arcSet D, (X e.1 - X e.2 : MvPolynomial V R) = (-X e.2) + X e.1 :=
      fun e _ => by ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_add]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [prod_neg_X_snd, prod_X_fst, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hexpand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have heq_iff : ∀ H ∈ (arcSet D).powerset,
      ((∑ e ∈ H, Finsupp.single e.2 1) + (∑ e ∈ arcSet D \ H, Finsupp.single e.1 1) =
        outDegMonomial D) ↔ (∀ v : V, subOutDeg H v = subInDeg H v) := by
    intro H hH
    have hHsub : H ⊆ arcSet D := Finset.mem_powerset.mp hH
    rw [DFunLike.ext_iff]
    refine forall_congr' fun v => ?_
    have h1 : (∑ e ∈ H, Finsupp.single e.2 (1 : ℕ)) v = subInDeg H v := by
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, subInDeg]
    have h2 : (∑ e ∈ arcSet D \ H, Finsupp.single e.1 (1 : ℕ)) v = subOutDeg (arcSet D \ H) v := by
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, subOutDeg]
    have h3 : outDegMonomial D v = outDeg D v := rfl
    have hadd := subOutDeg_sdiff_add hHsub v
    rw [subOutDeg_arcSet] at hadd
    rw [Finsupp.add_apply, h1, h2, h3]
    omega
  have hsum_euler :
      ∑ H ∈ (arcSet D).powerset,
        (if (∑ e ∈ H, Finsupp.single e.2 1) + (∑ e ∈ arcSet D \ H, Finsupp.single e.1 1) =
            outDegMonomial D
          then (-1 : R) ^ H.card else 0) =
      ∑ H ∈ eulerianSubdigraphs D, (-1 : R) ^ H.card := by
    rw [eulerianSubdigraphs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun H hH => ?_
    by_cases hE : ∀ v : V, subOutDeg H v = subInDeg H v
    · simp [hE, (heq_iff H hH).mpr hE]
    · simp [hE, mt (heq_iff H hH).mp hE]
  rw [hsum_euler]
  rw [← Finset.sum_filter_add_sum_filter_not (eulerianSubdigraphs D) (fun H => Even H.card)]
  have hodd_filt : (eulerianSubdigraphs D).filter (fun H => ¬ Even H.card) = oddEulerian D := by
    ext H
    simp [oddEulerian, Nat.not_even_iff_odd]
  rw [hodd_filt]
  have heven_sum : ∑ H ∈ evenEulerian D, (-1 : R) ^ H.card = ((evenEulerian D).card : R) := by
    have : ∀ H ∈ evenEulerian D, (-1 : R) ^ H.card = 1 := fun H hH =>
      Even.neg_one_pow (Finset.mem_filter.mp hH).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hodd_sum : ∑ H ∈ oddEulerian D, (-1 : R) ^ H.card = -((oddEulerian D).card : R) := by
    have : ∀ H ∈ oddEulerian D, (-1 : R) ^ H.card = -1 := fun H hH =>
      Odd.neg_one_pow (Finset.mem_filter.mp hH).2
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  change (∑ H ∈ evenEulerian D, (-1 : R) ^ H.card) +
      (∑ H ∈ oddEulerian D, (-1 : R) ^ H.card) = _
  rw [heven_sum, hodd_sum, sub_eq_add_neg]

/-- **Alon–Tarsi Theorem over Arbitrary Integral Domains (any characteristic):**
If `(|EE(D)| : R) ≠ (|EO(D)| : R)` in an integral domain `R`, then `D` is `L`-list-colorable
for every list assignment `L : V → Finset R` with `|L v| ≥ d_D^+(v) + 1`. -/
theorem alon_tarsi_list_coloring_domain {R : Type*} [CommRing R] [IsDomain R]
    (D : Digraph V)
    (hdiff : ((evenEulerian D).card : R) ≠ ((oddEulerian D).card : R))
    (L : V → Finset R) (hL : ∀ v : V, outDeg D v + 1 ≤ (L v).card) :
    ∃ c : V → R, (∀ v : V, c v ∈ L v) ∧ IsProperColoring D c := by
  have hcoeff : (graphPoly R D).coeff (outDegMonomial D) ≠ 0 := by
    rw [graphPoly_coeff_eq_eulerian_diff]
    exact sub_ne_zero.mpr hdiff
  obtain ⟨c, hcL, hceval⟩ :=
    combinatorial_nullstellensatz (graphPoly R D) (outDeg D)
      (totalDegree_graphPoly_le R D) hcoeff L (fun v => by have := hL v; omega)
  exact ⟨c, hcL, (eval_graphPoly_ne_zero_iff D c).mp hceval⟩

/-- **Alon–Tarsi Theorem over Characteristic-Zero Integral Domains (e.g., `ℤ`, `ℚ`, `ℝ`):**
If `|EE(D)| ≠ |EO(D)|`, then `D` is `L`-list-colorable for every `L : V → Finset R`
with `|L v| ≥ d_D^+(v) + 1`. -/
theorem alon_tarsi_list_coloring_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (D : Digraph V) (hdiff : (evenEulerian D).card ≠ (oddEulerian D).card)
    (L : V → Finset R) (hL : ∀ v : V, outDeg D v + 1 ≤ (L v).card) :
    ∃ c : V → R, (∀ v : V, c v ∈ L v) ∧ IsProperColoring D c :=
  alon_tarsi_list_coloring_domain D (by exact_mod_cast hdiff) L hL

/-- **Alon–Tarsi Theorem (1992) — Type-Agnostic General List-Coloring:**
For ANY color type `α` (`[DecidableEq α]`), if `|EE(D)| ≠ |EO(D)|` and `|L v| ≥ d_D^+(v) + 1`
for all `v`, then `D` has a proper `L`-coloring `c : V → α`. -/
theorem alon_tarsi_list_coloring {α : Type*} [DecidableEq α]
    (D : Digraph V) (hdiff : (evenEulerian D).card ≠ (oddEulerian D).card)
    (L : V → Finset α) (hL : ∀ v : V, outDeg D v + 1 ≤ (L v).card) :
    ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ IsProperColoring D c := by
  let U : Finset α := Finset.univ.biUnion L
  let e : {a : α // a ∈ U} ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let enc : {a : α // a ∈ U} → ℤ := fun a => (e a : ℤ)
  have henc_inj : Function.Injective enc := fun a b hab =>
    e.injective (Fin.ext (Int.ofNat.inj hab))
  let Lℤ : V → Finset ℤ := fun v =>
    (L v).attach.image fun a => enc ⟨a.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, a.2⟩⟩
  have hLℤ_card : ∀ v : V, (Lℤ v).card = (L v).card := by
    intro v
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      have hval : a.1 = b.1 := congrArg (Subtype.val : {x : α // x ∈ U} → α) (henc_inj hab)
      exact Subtype.ext hval
  obtain ⟨cℤ, hcℤL, hcℤprop⟩ :=
    alon_tarsi_list_coloring_charZero (R := ℤ) D hdiff Lℤ (fun v => by rw [hLℤ_card]; exact hL v)
  have hpull : ∀ v : V, ∃ a : α, ∃ ha : a ∈ L v,
      enc ⟨a, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ha⟩⟩ = cℤ v := by
    intro v
    obtain ⟨⟨a, ha⟩, _, hfa⟩ := Finset.mem_image.mp (hcℤL v)
    exact ⟨a, ha, hfa⟩
  choose c hcL hc_enc using hpull
  refine ⟨c, hcL, fun u v huv hcu => ?_⟩
  apply hcℤprop u v huv
  rw [← hc_enc u, ← hc_enc v]
  congr 1
  exact Subtype.ext hcu

/-! ### Reversal Symmetry & Cycle-Parity Corollaries (No-Odd-Cycle, Acyclic, Bipartite) -/

/-- Reversing all arcs preserves `|EE(D)|` and `|EO(D)|`. -/
theorem eulerian_op_card_eq (D : Digraph V) :
    (evenEulerian D.op).card = (evenEulerian D).card ∧
    (oddEulerian D.op).card = (oddEulerian D).card := by
  let swapF : Finset (V × V) → Finset (V × V) := fun H => H.image Prod.swap
  have hswap_invol : ∀ H : Finset (V × V), swapF (swapF H) = H := by
    intro H
    ext ⟨u, v⟩
    simp [swapF]
  have hswap_card : ∀ H : Finset (V × V), (swapF H).card = H.card := fun H =>
    Finset.card_image_of_injective H Prod.swap_injective
  have hswap_out : ∀ H : Finset (V × V), ∀ v : V, subOutDeg (swapF H) v = subInDeg H v := by
    intro H v
    unfold subOutDeg subInDeg swapF
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_image] at he ⊢
      rcases he.1 with ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨hab, he.2⟩
    · intro e₁ _ e₂ _ h; exact Prod.swap_injective h
    · intro e he
      simp only [Finset.mem_filter] at he
      exact ⟨e.swap, by simp [he.1, he.2], by simp⟩
  have hswap_in : ∀ H : Finset (V × V), ∀ v : V, subInDeg (swapF H) v = subOutDeg H v := by
    intro H v
    have := hswap_out (swapF H) v
    rw [hswap_invol] at this
    exact this.symm
  have hswap_eul : ∀ H : Finset (V × V),
      H ∈ eulerianSubdigraphs D ↔ swapF H ∈ eulerianSubdigraphs D.op := by
    intro H
    simp only [mem_eulerianSubdigraphs, IsEulerianSubdigraph]
    constructor
    · rintro ⟨hsub, hdeg⟩
      refine ⟨?_, fun v => by rw [hswap_out, hswap_in, hdeg]⟩
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have hadj : D.adj e'.1 e'.2 := mem_arcSet.mp (hsub he')
      exact mem_arcSet.mpr hadj
    · rintro ⟨hsub, hdeg⟩
      refine ⟨?_, fun v => by have := hdeg v; rw [hswap_out, hswap_in] at this; exact this.symm⟩
      intro e he
      have hadj : D.op.adj e.swap.1 e.swap.2 := mem_arcSet.mp (hsub (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      exact mem_arcSet.mpr hadj
  constructor
  · refine Finset.card_bij (fun H _ => swapF H) ?_ ?_ ?_
    · intro H hH
      simp only [evenEulerian, Finset.mem_filter] at hH ⊢
      exact ⟨(hswap_eul (swapF H)).mpr (by rw [hswap_invol]; exact hH.1), by rw [hswap_card]; exact hH.2⟩
    · intro H₁ _ H₂ _ h
      rw [← hswap_invol H₁, ← hswap_invol H₂, h]
    · intro H hH
      simp only [evenEulerian, Finset.mem_filter] at hH
      exact ⟨swapF H, by simp [evenEulerian, (hswap_eul H).mp hH.1, hswap_card, hH.2], hswap_invol H⟩
  · refine Finset.card_bij (fun H _ => swapF H) ?_ ?_ ?_
    · intro H hH
      simp only [oddEulerian, Finset.mem_filter] at hH ⊢
      exact ⟨(hswap_eul (swapF H)).mpr (by rw [hswap_invol]; exact hH.1), by rw [hswap_card]; exact hH.2⟩
    · intro H₁ _ H₂ _ h
      rw [← hswap_invol H₁, ← hswap_invol H₂, h]
    · intro H hH
      simp only [oddEulerian, Finset.mem_filter] at hH
      exact ⟨swapF H, by simp [oddEulerian, (hswap_eul H).mp hH.1, hswap_card, hH.2], hswap_invol H⟩

/-- In-degree Alon–Tarsi list-coloring via reversal symmetry. -/
theorem alon_tarsi_inDeg_list_coloring {α : Type*} [DecidableEq α]
    (D : Digraph V) (hdiff : (evenEulerian D).card ≠ (oddEulerian D).card)
    (L : V → Finset α) (hL : ∀ v : V, inDeg D v + 1 ≤ (L v).card) :
    ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ IsProperColoring D c := by
  have hdiff' : (evenEulerian D.op).card ≠ (oddEulerian D.op).card := by
    rw [(eulerian_op_card_eq D).1, (eulerian_op_card_eq D).2]
    exact hdiff
  obtain ⟨c, hcL, hcprop⟩ := alon_tarsi_list_coloring D.op hdiff' L hL
  exact ⟨c, hcL, fun u v huv hEq => hcprop v u huv hEq.symm⟩

/-! #### Cycle Extraction from Nonempty Eulerian Subdigraphs -/

/-- Arcs of a nonempty list treated as a cyclic sequence `(v₀→v₁, …, v_{k-1}→v₀)`. -/
def cycleArcs {W : Type*} : List W → List (W × W)
  | [] => []
  | [v] => [(v, v)]
  | v :: u :: t =>
    let rec go (first : W) : List W → List (W × W)
      | [] => []
      | [last] => [(last, first)]
      | a :: b :: rest => (a, b) :: go first (b :: rest)
    go v (v :: u :: t)

private lemma cycleArcs_go_length {W : Type*} (first : W) :
    ∀ l : List W, (cycleArcs.go first l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp [cycleArcs.go, cycleArcs_go_length first (b :: rest)]

private lemma cycleArcs_length {W : Type*} : ∀ l : List W, (cycleArcs l).length = l.length
  | [] => rfl
  | [_] => rfl
  | v :: u :: t => cycleArcs_go_length v (v :: u :: t)

private lemma cycleArcs_go_fst_eq {W : Type*} (first : W) :
    ∀ l : List W, (cycleArcs.go first l).map Prod.fst = l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp [cycleArcs.go, cycleArcs_go_fst_eq first (b :: rest)]

private lemma cycleArcs_fst_eq {W : Type*} : ∀ l : List W, (cycleArcs l).map Prod.fst = l
  | [] => rfl
  | [_] => rfl
  | v :: u :: t => cycleArcs_go_fst_eq v (v :: u :: t)

private lemma cycleArcs_go_snd_eq {W : Type*} (first : W) :
    ∀ (l : List W) (a : W) (t : List W), l = a :: t →
      (cycleArcs.go first l).map Prod.snd = t ++ [first]
  | _, a, [], rfl => rfl
  | _, a, b :: rest, rfl => by
    simp [cycleArcs.go, cycleArcs_go_snd_eq first (b :: rest) b rest rfl]

private lemma cycleArcs_snd_perm {W : Type*} (c : List W) :
    ((cycleArcs c).map Prod.snd).Perm c := by
  cases c with
  | nil => simp [cycleArcs]
  | cons v t =>
    cases t with
    | nil => simp [cycleArcs]
    | cons u rest =>
      change ((cycleArcs.go v (v :: u :: rest)).map Prod.snd).Perm (v :: u :: rest)
      rw [cycleArcs_go_snd_eq v (v :: u :: rest) v (u :: rest) rfl]
      exact List.perm_append_singleton v (u :: rest)

private lemma cycleArcs_nodup {W : Type*} {c : List W} (hnd : c.Nodup) :
    (cycleArcs c).Nodup := by
  have hfst : ((cycleArcs c).map Prod.fst).Nodup := by
    rw [cycleArcs_fst_eq]
    exact hnd
  exact List.Nodup.of_map Prod.fst hfst

private lemma cycleArcs_go_mem_iff_walk {W : Type*} (D : Digraph W) (first : W) :
    ∀ (l : List W) (hne : l ≠ []),
      (∀ e ∈ cycleArcs.go first l, D.adj e.1 e.2) ↔
        IsWalk D l ∧ D.adj (l.getLast hne) first
  | [], hne => (hne rfl).elim
  | [a], _ => by simp [cycleArcs.go, IsWalk]
  | a :: b :: rest, _ => by
    have ih := cycleArcs_go_mem_iff_walk D first (b :: rest) (List.cons_ne_nil _ _)
    simp only [cycleArcs.go, List.mem_cons, forall_eq_or_imp, IsWalk,
      List.getLast_cons (List.cons_ne_nil b rest)]
    rw [ih, and_assoc]

private lemma cycleArcs_subset_iff_cycle {W : Type*} [DecidableEq W]
    (D : Digraph W) {c : List W} (hne : c ≠ []) (hnd : c.Nodup) :
    (∀ e ∈ cycleArcs c, D.adj e.1 e.2) ↔ IsDirectedCycle D c := by
  cases c with
  | nil => exact (hne rfl).elim
  | cons v t =>
    cases t with
    | nil =>
      simp only [cycleArcs, List.mem_singleton, forall_eq, IsDirectedCycle, IsWalk,
        List.getLast_singleton, List.head_cons, hnd, true_and, exists_prop]
      exact ⟨fun h => (D.loopless v h).elim, fun ⟨_, h⟩ => (D.loopless v h).elim⟩
    | cons u rest =>
      change (∀ e ∈ cycleArcs.go v (v :: u :: rest), D.adj e.1 e.2) ↔ _
      rw [cycleArcs_go_mem_iff_walk D v (v :: u :: rest) (List.cons_ne_nil _ _)]
      constructor
      · rintro ⟨hw, hl⟩
        exact ⟨List.cons_ne_nil _ _, hnd, hw, hl⟩
      · rintro ⟨_, _, hw, hl⟩
        exact ⟨hw, hl⟩

private lemma cycleArcs_finset_card {W : Type*} [DecidableEq W] {c : List W} (hnd : c.Nodup) :
    (cycleArcs c).toFinset.card = c.length := by
  rw [List.toFinset_card_of_nodup (cycleArcs_nodup hnd), cycleArcs_length]

private lemma filter_card_eq_ite_of_nodup_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {l : List α} {f : α → β} (hnd : (l.map f).Nodup) (b : β) :
    (l.toFinset.filter fun a => f a = b).card = if b ∈ l.map f then 1 else 0 := by
  have hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, f a₁ = f a₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ hfeq
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem ha₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem ha₂
    have hget : (l.map f)[i₁]'(by simpa using hi₁) = (l.map f)[i₂]'(by simpa using hi₂) := by
      simpa using hfeq
    have hidx : i₁ = i₂ := by
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i₁, by simpa using hi₁⟩)
        (a₂ := ⟨i₂, by simpa using hi₂⟩) hget
      exact congrArg Fin.val this
    subst hidx
    rfl
  by_cases hb : b ∈ l.map f
  · simp only [hb, ↓reduceIte]
    obtain ⟨a₀, ha₀, hfa₀⟩ := List.mem_map.mp hb
    have hfilt_eq : l.toFinset.filter (fun a => f a = b) = {a₀} := by
      ext a
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hfa⟩
        exact hinj a ha a₀ ha₀ (hfa.trans hfa₀.symm)
      · rintro rfl
        exact ⟨ha₀, hfa₀⟩
    rw [hfilt_eq, Finset.card_singleton]
  · simp only [hb, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hfa
    exact hb (List.mem_map.mpr ⟨a, List.mem_toFinset.mp ha, hfa⟩)

private lemma cycleArcs_subOutDeg_eq_subInDeg {W : Type*} [DecidableEq W]
    {c : List W} (hnd : c.Nodup) (v : W) :
    subOutDeg (cycleArcs c).toFinset v = subInDeg (cycleArcs c).toFinset v := by
  have hnd1 : ((cycleArcs c).map Prod.fst).Nodup := by
    rw [cycleArcs_fst_eq]; exact hnd
  have hnd2 : ((cycleArcs c).map Prod.snd).Nodup :=
    (cycleArcs_snd_perm c).nodup_iff.mpr hnd
  have hout : subOutDeg (cycleArcs c).toFinset v = if v ∈ c then 1 else 0 := by
    unfold subOutDeg
    rw [filter_card_eq_ite_of_nodup_map hnd1 v, cycleArcs_fst_eq]
  have hin : subInDeg (cycleArcs c).toFinset v = if v ∈ c then 1 else 0 := by
    unfold subInDeg
    rw [filter_card_eq_ite_of_nodup_map hnd2 v]
    have hmem : v ∈ (cycleArcs c).map Prod.snd ↔ v ∈ c := (cycleArcs_snd_perm c).mem_iff
    simp [hmem]
  rw [hout, hin]

private lemma exists_cycle_of_forall_outDeg_pos {W : Type*} [Fintype W] [DecidableEq W]
    (D : Digraph W) (H : Finset (W × W)) (hHsub : H ⊆ arcSet D)
    (hstep : ∀ u v : W, (u, v) ∈ H → ∃ w : W, (v, w) ∈ H) (hHne : H.Nonempty) :
    ∃ c : List W, IsDirectedCycle D c ∧ (cycleArcs c).toFinset ⊆ H := by
  obtain ⟨⟨u₀, v₀⟩, h0⟩ := hHne
  have hnext : ∀ v : W, (∃ u, (u, v) ∈ H) → ∃ w, (v, w) ∈ H := by
    rintro v ⟨u, huv⟩
    exact hstep u v huv
  let walk : ℕ → {v : W // ∃ u, (u, v) ∈ H} :=
    Nat.rec ⟨v₀, u₀, h0⟩ fun _ cur =>
      ⟨Classical.choose (hnext cur.1 cur.2), cur.1, Classical.choose_spec (hnext cur.1 cur.2)⟩
  have hwalk_arc : ∀ k : ℕ, ((walk k).1, (walk (k + 1)).1) ∈ H := fun k =>
    Classical.choose_spec (hnext (walk k).1 (walk k).2)
  have hrep : ∃ i j : Fin (Fintype.card W + 1), i < j ∧ (walk i.1).1 = (walk j.1).1 := by
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card W + 1) => (walk k.1).1) (by simp)
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, heq⟩
    · exact ⟨j, i, hji, heq.symm⟩
  have hex_len : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, (walk i).1 = (walk (i + d)).1 := by
    obtain ⟨i, j, hij, heq⟩ := hrep
    exact ⟨j.1 - i.1, Nat.sub_pos_of_lt hij, i.1, by rwa [Nat.add_sub_of_le (le_of_lt hij)]⟩
  let d := Nat.find hex_len
  have hd_spec : 0 < d ∧ ∃ i : ℕ, (walk i).1 = (walk (i + d)).1 := Nat.find_spec hex_len
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨i, hi_eq⟩ := hd_spec.2
  let c : List W := (List.range d).map fun k => (walk (i + k)).1
  have hc_len : c.length = d := by simp [c]
  have hc_ne : c ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hc_len] at this
    omega
  have hc_nd : c.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    apply Fin.ext
    dsimp only
    simp only [c, List.getElem_map, List.getElem_range] at heq
    by_contra hab
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha heq.symm (Ne.symm hab) (by omega)
    have hdiff_pos : 0 < b - a := Nat.sub_pos_of_lt hlt
    have hb_lt_d : b < d := hc_len ▸ hb
    have hdiff_lt : b - a < d := by omega
    have hmin := Nat.find_min hex_len hdiff_lt
    apply hmin
    refine ⟨hdiff_pos, i + a, ?_⟩
    have : i + a + (b - a) = i + b := by omega
    rw [this]
    exact heq
  have harcs_sub : ∀ e ∈ cycleArcs c, e ∈ H := by
    have hgo : ∀ (m : ℕ) (hm : m ≤ d) (hmp : 0 < m),
        ∀ e ∈ cycleArcs.go (walk i).1 ((List.range m).map fun k => (walk (i + (d - m) + k)).1),
          e ∈ H := by
      intro m
      induction m with
      | zero => intro _ hmp; omega
      | succ m ih =>
        intro hm _
        cases m with
        | zero =>
          intro e he
          have hidx0 : i + (d - 1) + 0 = i + (d - 1) := by omega
          rw [List.range_one, List.map_singleton, hidx0] at he
          simp only [cycleArcs.go, List.mem_singleton] at he
          subst he
          have hlast : i + (d - 1) + 1 = i + d := by omega
          rw [hi_eq, ← hlast]
          exact hwalk_arc (i + (d - 1))
        | succ m' =>
          have hr : List.range (m' + 2) = 0 :: (List.range (m' + 1)).map (· + 1) := by
            simp [List.range_succ_eq_map]
          have hmap : ((List.range (m' + 2)).map fun k => (walk (i + (d - (m' + 2)) + k)).1) =
              (walk (i + (d - (m' + 2)))).1 ::
                ((List.range (m' + 1)).map fun k => (walk (i + (d - (m' + 1)) + k)).1) := by
            rw [hr, List.map_cons, List.map_map]
            simp only [add_zero]
            congr 1
            refine List.map_congr_left fun k _ => ?_
            have : i + (d - (m' + 2)) + (k + 1) = i + (d - (m' + 1)) + k := by omega
            simp [Function.comp, this]
          rw [hmap]
          have hmap2 : ∃ b rest,
              ((List.range (m' + 1)).map fun k => (walk (i + (d - (m' + 1)) + k)).1) = b :: rest ∧
              b = (walk (i + (d - (m' + 1)))).1 := by
            rw [List.range_succ_eq_map, List.map_cons]
            exact ⟨_, _, rfl, by simp⟩
          rcases hmap2 with ⟨b, rest, hbr, rfl⟩
          rw [hbr]
          intro e he
          simp only [cycleArcs.go, List.mem_cons] at he
          rcases he with rfl | he'
          · have : i + (d - (m' + 2)) + 1 = i + (d - (m' + 1)) := by omega
            rw [← this]
            exact hwalk_arc (i + (d - (m' + 2)))
          · rw [← hbr] at he'
            exact ih (by omega) (Nat.succ_pos m') e he'
    cases hd : d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero =>
        rw [hd] at hi_eq
        have hloop := hwalk_arc i
        rw [← hi_eq] at hloop
        exact (D.loopless _ (mem_arcSet.mp (hHsub hloop))).elim
      | succ d'' =>
        have hcc : c = (walk i).1 :: (walk (i + 1)).1 ::
            ((List.range d'').map fun k => (walk (i + (k + 2))).1) := by
          simp only [c, hd]
          rw [List.range_succ_eq_map, List.map_cons, List.range_succ_eq_map, List.map_cons,
            List.map_cons, List.map_map, List.map_map]
          simp only [add_zero, Function.comp_def]
        intro e he
        have hgo' := hgo d le_rfl hd_pos
        have hsub0 : d - d = 0 := Nat.sub_self d
        simp only [hsub0, add_zero] at hgo'
        have hceq : cycleArcs c = cycleArcs.go (walk i).1 c := by
          rw [hcc]
          rfl
        rw [hceq] at he
        exact hgo' e he
  have hcyc : IsDirectedCycle D c := by
    rw [← cycleArcs_subset_iff_cycle D hc_ne hc_nd]
    intro e he
    exact mem_arcSet.mp (hHsub (harcs_sub e he))
  refine ⟨c, hcyc, fun e he => harcs_sub e (List.mem_toFinset.mp he)⟩

/-- **Cycle-Parity Theorem:** If every simple directed cycle of `D` has even length,
then every Eulerian spanning subdigraph of `D` has even arc count, hence `EO(D) = ∅`. -/
theorem oddEulerian_eq_empty_of_no_odd_cycle (D : Digraph V) (hD : HasNoOddDirectedCycle D) :
    oddEulerian D = ∅ := by
  have heven : ∀ H ∈ eulerianSubdigraphs D, Even H.card := by
    intro H
    induction hcard : H.card using Nat.strong_induction_on generalizing H with
    | _ m ih =>
      intro hH
      by_cases hH0 : H = ∅
      · subst hH0
        rw [← hcard]
        exact ⟨0, by simp⟩
      · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH0
        rw [mem_eulerianSubdigraphs] at hH
        have hstep : ∀ u v : V, (u, v) ∈ H → ∃ w : V, (v, w) ∈ H := by
          intro u v huv
          have hin : 0 < subInDeg H v := Finset.card_pos.mpr
            ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩
          have hout : 0 < subOutDeg H v := by rw [hH.2 v]; exact hin
          obtain ⟨e, he⟩ := Finset.card_pos.mp hout
          rcases Finset.mem_filter.mp he with ⟨heH, he1⟩
          exact ⟨e.2, by rwa [← he1]⟩
        obtain ⟨c, hc, hcsub⟩ := exists_cycle_of_forall_outDeg_pos D H hH.1 hstep hHne
        rcases hc with ⟨hcne, hcnd, hcwalk, hclast⟩
        let A : Finset (V × V) := (cycleArcs c).toFinset
        have hAcard : A.card = c.length := cycleArcs_finset_card hcnd
        have hApos : 0 < A.card := by rw [hAcard]; exact List.length_pos_of_ne_nil hcne
        have hAeven : Even A.card := by
          rw [hAcard]
          exact hD c ⟨hcne, hcnd, hcwalk, hclast⟩
        have hH_split : H.card = (H \ A).card + A.card :=
          (Finset.card_sdiff_add_card_eq_card hcsub).symm
        have hH'_card : (H \ A).card < m := by omega
        have hH'_eul : H \ A ∈ eulerianSubdigraphs D := by
          rw [mem_eulerianSubdigraphs]
          refine ⟨Finset.sdiff_subset.trans hH.1, fun v => ?_⟩
          have hdegA : subOutDeg A v = subInDeg A v := cycleArcs_subOutDeg_eq_subInDeg hcnd v
          have hout := subOutDeg_sdiff_add hcsub v
          have hin : subInDeg A v + subInDeg (H \ A) v = subInDeg H v := by
            unfold subInDeg
            rw [← Finset.card_union_of_disjoint]
            · congr 1
              ext e
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
              constructor
              · rintro (⟨he, h2⟩ | ⟨⟨he, _⟩, h2⟩)
                · exact ⟨hcsub he, h2⟩
                · exact ⟨he, h2⟩
              · rintro ⟨he, h2⟩
                by_cases heA : e ∈ A
                · exact Or.inl ⟨heA, h2⟩
                · exact Or.inr ⟨⟨he, heA⟩, h2⟩
            · rw [Finset.disjoint_left]
              intro e he1 he2
              simp only [Finset.mem_filter, Finset.mem_sdiff] at he1 he2
              exact he2.1.2 he1.1
          have hdegH := hH.2 v
          change subOutDeg (H \ A) v = subInDeg (H \ A) v
          change subOutDeg A v + subOutDeg (H \ A) v = subOutDeg H v at hout
          omega
        have hH'_even : Even (H \ A).card := ih (H \ A).card hH'_card (H \ A) rfl hH'_eul
        rw [← hcard, hH_split]
        exact hH'_even.add hAeven
  rw [Finset.eq_empty_iff_forall_notMem]
  intro H hH
  simp only [oddEulerian, Finset.mem_filter] at hH
  exact (Nat.not_odd_iff_even.mpr (heven H hH.1)) hH.2

/-- **Alon–Tarsi for Digraphs without Odd Directed Cycles:**
Every finite loopless digraph with no odd directed cycle satisfies `|EO(D)| = 0 < 1 ≤ |EE(D)|`,
hence is `(d_D^+ + 1)`-list-colorable. -/
theorem alon_tarsi_no_odd_cycle_list_coloring {α : Type*} [DecidableEq α]
    (D : Digraph V) (hD : HasNoOddDirectedCycle D)
    (L : V → Finset α) (hL : ∀ v : V, outDeg D v + 1 ≤ (L v).card) :
    ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ IsProperColoring D c := by
  have hodd : (oddEulerian D).card = 0 := by
    rw [oddEulerian_eq_empty_of_no_odd_cycle D hD, Finset.card_empty]
  have heven : 0 < (evenEulerian D).card :=
    Finset.card_pos.mpr ⟨∅, empty_mem_evenEulerian D⟩
  exact alon_tarsi_list_coloring D (by omega) L hL

private lemma isWalk_transGen_last {W : Type*} (D : Digraph W) :
    ∀ (l : List W) (a b : W) (t : List W) (hl : l = a :: b :: t),
      IsWalk D l →
        Relation.TransGen D.adj a (l.getLast (by simp [hl]))
  | _, a, b, [], rfl, hw => Relation.TransGen.single hw.1
  | _, a, b, c :: rest, rfl, hw => by
    have ih := isWalk_transGen_last D (b :: c :: rest) b c rest rfl hw.2
    simpa [List.getLast_cons (List.cons_ne_nil b (c :: rest))] using
      Relation.TransGen.head hw.1 ih

omit [Fintype V] [DecidableEq V] in
private lemma not_isDirectedCycle_of_isAcyclic (D : Digraph V) (hD : IsAcyclic D)
    (c : List V) : ¬ IsDirectedCycle D c := by
  rintro ⟨hne, _, hwalk, hlast⟩
  cases c with
  | nil => exact hne rfl
  | cons a t =>
    cases t with
    | nil => exact D.loopless a hlast
    | cons b rest =>
      have hreach := isWalk_transGen_last D (a :: b :: rest) a b rest rfl hwalk
      exact hD a (Relation.TransGen.tail hreach hlast)

/-- Every acyclic digraph has `|EE(D)| = 1` and `|EO(D)| = 0`. -/
theorem eulerian_card_of_acyclic (D : Digraph V) (hD : IsAcyclic D) :
    (evenEulerian D).card = 1 ∧ (oddEulerian D).card = 0 := by
  have hno_cyc : HasNoOddDirectedCycle D := fun c hc =>
    (not_isDirectedCycle_of_isAcyclic D hD c hc).elim
  have hodd : oddEulerian D = ∅ := oddEulerian_eq_empty_of_no_odd_cycle D hno_cyc
  have heul_eq : eulerianSubdigraphs D = {∅} := by
    ext H
    simp only [Finset.mem_singleton]
    constructor
    · intro hH
      by_contra hne
      rw [mem_eulerianSubdigraphs] at hH
      have hstep : ∀ u v : V, (u, v) ∈ H → ∃ w : V, (v, w) ∈ H := by
        intro u v huv
        have hin : 0 < subInDeg H v := Finset.card_pos.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩
        have hout : 0 < subOutDeg H v := by rw [hH.2 v]; exact hin
        obtain ⟨e, he⟩ := Finset.card_pos.mp hout
        rcases Finset.mem_filter.mp he with ⟨heH, he1⟩
        exact ⟨e.2, by rwa [← he1]⟩
      obtain ⟨c, hc, _⟩ := exists_cycle_of_forall_outDeg_pos D H hH.1 hstep
        (Finset.nonempty_iff_ne_empty.mpr hne)
      exact not_isDirectedCycle_of_isAcyclic D hD c hc
    · rintro rfl
      exact empty_mem_eulerianSubdigraphs D
  have heven_eq : evenEulerian D = {∅} := by
    simp [evenEulerian, heul_eq]
  rw [heven_eq, hodd]
  simp

/-- **Alon–Tarsi Acyclic Orientation Corollary:**
Every acyclic digraph `D` has `|EE(D)| = 1, |EO(D)| = 0` and is `(d_D^+ + 1)`-list-colorable. -/
theorem alon_tarsi_acyclic_list_coloring {α : Type*} [DecidableEq α]
    (D : Digraph V) (hD : IsAcyclic D)
    (L : V → Finset α) (hL : ∀ v : V, outDeg D v + 1 ≤ (L v).card) :
    ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ IsProperColoring D c := by
  have hno : HasNoOddDirectedCycle D := fun c hc =>
    (not_isDirectedCycle_of_isAcyclic D hD c hc).elim
  exact alon_tarsi_no_odd_cycle_list_coloring D hno L hL

private lemma walk_parity_of_bipartite {W : Type*} (D : Digraph W) (φ : W → Bool)
    (hφ : ∀ u v : W, D.adj u v → φ u ≠ φ v) :
    ∀ (l : List W) (hne : l ≠ []), IsWalk D l →
      (φ (l.getLast hne) = φ (l.head hne) ↔ Odd l.length)
  | [], hne, _ => (hne rfl).elim
  | [a], _, _ => by simp
  | a :: b :: rest, _, hw => by
    have ih := walk_parity_of_bipartite D φ hφ (b :: rest) (List.cons_ne_nil _ _) hw.2
    have hab : φ a ≠ φ b := hφ a b hw.1
    rw [List.getLast_cons (List.cons_ne_nil b rest), List.head_cons]
    have hlen : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
    rw [hlen, Nat.odd_add_one]
    simp only [List.head_cons] at ih
    rw [← ih]
    cases hfa : φ a <;> cases hfb : φ b <;> cases hfl : φ ((b :: rest).getLast _) <;>
      simp_all

/-- **Alon–Tarsi Bipartite Orientation Corollary (Alon–Tarsi 1992, Corollary 1.2):**
Every orientation of a bipartite graph has no odd directed cycle (`|EO(D)| = 0, |EE(D)| ≥ 1`),
hence is `(d_D^+ + 1)`-list-colorable. -/
theorem alon_tarsi_bipartite_list_coloring {α : Type*} [DecidableEq α]
    (D : Digraph V) (hD : IsBipartite D)
    (L : V → Finset α) (hL : ∀ v : V, outDeg D v + 1 ≤ (L v).card) :
    ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ IsProperColoring D c := by
  obtain ⟨φ, hφ⟩ := hD
  have hno : HasNoOddDirectedCycle D := by
    rintro c ⟨hne, _, hwalk, hlast⟩
    have hpar := walk_parity_of_bipartite D φ hφ c hne hwalk
    have hne_end : φ (c.getLast hne) ≠ φ (c.head hne) := hφ _ _ hlast
    exact Nat.not_odd_iff_even.mp (fun hodd => hne_end (hpar.mpr hodd))
  exact alon_tarsi_no_odd_cycle_list_coloring D hno L hL

end AlonTarsi

end DATG.Core.CombinatorialNullstellensatz
