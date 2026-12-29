/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.RepairSampling
import Mathlib.Tactic

/-!
# DATG.Core.LinearTripleNibble — Finite Linear 3-Uniform Nibble, Randomized Padded Interval Partition & Dyadic Sparse-Pair Summation

Pure sovereign `DATG.Core` probabilistic and ordered-interval combinatorial engine with maximum
generality (finite set systems and finite ordered-pair families on `Fin n` only):

1. **Finite Nibble Packing for Linear 3-Uniform Set Systems (`linearTriple_smallWeight_packing`):**
   - For any finite row type `Row`, finite column type `Col`, 3-uniform linear incidence
     (`|(cols T)| = 3` and `|(cols T₁ ∩ cols T₂)| ≤ 1` for `T₁ ≠ T₂`), and nonnegative feasible
     fractional packing `y : Row → ℝ` (`load ≤ 1`) with `y T ≤ 10^(-32)`, extracts a pairwise
     column-disjoint integral packing `P : Finset Row` of size `≥ (99 / 100) * ∑ T, y T`.
   - Built directly on `DATG.Core.RepairSampling.prodProb` / `prodExpect` via single-round
     proposal + retention-coin sampling, exact joint survival bounds for sets of size `≤ 5`,
     variance-free quadratic truncation (`|t| ≤ a / 2 + t^2 / (2 a)`), sequential column excess
     trimming, and 5000-round backward induction with elementary rational power bounds.
2. **Randomized Padded Interval Block Partition (`padded_interval_partition`):**
   - For any finite line `Fin n`, marked strictly-ordered pair set `Bset`, integer `L ≥ 2`, and
     density threshold `a > 0`, constructs a partition of `Fin n` into nonempty consecutive
     intervals `blocks` satisfying simultaneously:
     - `∑_{P ∈ blocks, |P| > 1} |P|^2 ≤ 121 * L^2 * |Bset| / a`, and
     - `#(dense pairs in Bset crossing blocks) ≤ 52 * |Bset| / L`.
3. **Dyadic Sparse-Pair Scale Summation (`sparse_pairs_two_busy_bound`):**
   - General dyadic-scale count bound for sparse marked ordered pairs whose left and right
     endpoints are both busy within the pair's span.
-/

namespace DATG.Core.LinearTripleNibble

open Finset
open scoped BigOperators Classical
open DATG.Core.RepairSampling

/-! ## Section 1: Finite Product-Sampling Helpers & Elementary Power Bounds -/

section Helpers

variable {α : Type*}

/-- Reversed deterministic witness extraction with strictly positive probability support:
for any independent product law on `Y`, there exists `S ⊆ Y` with `0 < prodProb Y p S` and
`prodExpect Y p f ≤ f S`. -/
theorem exists_pos_prob_subset_ge_prodExpect {Y : Finset α} {p : α → ℝ}
    (hp : ∀ y ∈ Y, 0 ≤ p y ∧ p y ≤ 1) (f : Finset α → ℝ) :
    ∃ S ⊆ Y, 0 < prodProb Y p S ∧ prodExpect Y p f ≤ f S := by
  by_contra hno
  push Not at hno
  have hex_pos : ∃ S₀ ∈ Y.powerset, 0 < prodProb Y p S₀ := by
    by_contra h0
    push Not at h0
    have hle0 : ∑ S ∈ Y.powerset, prodProb Y p S ≤ 0 :=
      Finset.sum_nonpos fun S hS => h0 S hS
    rw [sum_prodProb_eq_one] at hle0
    linarith
  obtain ⟨S₀, hS₀, hpos₀⟩ := hex_pos
  have hle_each : ∀ S ∈ Y.powerset, prodProb Y p S * f S ≤ prodProb Y p S * prodExpect Y p f := by
    intro S hS
    have hnn := prodProb_nonneg hp (Finset.mem_powerset.mp hS)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hno S (Finset.mem_powerset.mp hS) hpos)) hnn
  have hlt_S₀ : prodProb Y p S₀ * f S₀ < prodProb Y p S₀ * prodExpect Y p f :=
    mul_lt_mul_of_pos_left (hno S₀ (Finset.mem_powerset.mp hS₀) hpos₀) hpos₀
  have hsum_lt :
      ∑ S ∈ Y.powerset, prodProb Y p S * f S <
        ∑ S ∈ Y.powerset, prodProb Y p S * prodExpect Y p f :=
    Finset.sum_lt_sum hle_each ⟨S₀, hS₀, hlt_S₀⟩
  have hconst : ∑ S ∈ Y.powerset, prodProb Y p S * prodExpect Y p f = prodExpect Y p f := by
    rw [← Finset.sum_mul, sum_prodProb_eq_one, one_mul]
  rw [hconst] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Exact subset-inclusion expectation: `E[1_{A ⊆ S}] = ∏ a ∈ A, p a` for `A ⊆ Y`. -/
theorem prodExpect_indicator_subset {Y A : Finset α} (hAY : A ⊆ Y) (p : α → ℝ) :
    prodExpect Y p (fun S => if A ⊆ S then (1 : ℝ) else 0) = ∏ a ∈ A, p a := by
  induction A using Finset.induction_on with
  | empty =>
    simp [prodExpect_const]
  | insert a A ha ih =>
    have haY : a ∈ Y := hAY (Finset.mem_insert_self a A)
    have hAY' : A ⊆ Y := (Finset.subset_insert a A).trans hAY
    have hsplit : ∀ S ⊆ Y,
        (if insert a A ⊆ S then (1 : ℝ) else 0) =
          (if a ∈ S then (1 : ℝ) else 0) * (if A ⊆ S then (1 : ℝ) else 0) := by
      intro S _
      by_cases h1 : a ∈ S <;> by_cases h2 : A ⊆ S <;> simp [Finset.insert_subset_iff, h1, h2]
    rw [prodExpect_congr hsplit]
    have hdisj : Disjoint ({a} : Finset α) A := Finset.disjoint_singleton_left.mpr ha
    have hdep1 : ∀ S ⊆ Y, (if a ∈ S then (1 : ℝ) else 0) = (if a ∈ S ∩ {a} then 1 else 0) := by
      intro S _; simp
    have hdep2 : ∀ S ⊆ Y, (if A ⊆ S then (1 : ℝ) else 0) = (if A ⊆ S ∩ A then 1 else 0) := by
      intro S _
      have hiff : A ⊆ S ↔ A ⊆ S ∩ A := by
        constructor
        · intro h x hx; exact Finset.mem_inter.mpr ⟨h hx, hx⟩
        · intro h x hx; exact (Finset.mem_inter.mp (h hx)).1
      simp [hiff]
    rw [prodExpect_mul_of_depends_disjoint (Finset.singleton_subset_iff.mpr haY) hAY' hdisj p hdep1 hdep2,
      prodExpect_indicator_mem haY, ih hAY', Finset.prod_insert ha]

/-- Elementary Weierstrass product lower bound: for `a i ∈ [0, 1]`,
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx_b := ha x (Finset.mem_insert_self x s)
    have hs_b : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hih := ih hs_b
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hs_b i hi).2
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx_b.2)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => (hs_b i hi).1
    nlinarith

/-- Elementary Bernoulli inequality for `(1 - x) ^ n` when `0 ≤ x ≤ 1`. -/
lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg x)]

/-- Quadratic upper bound on positive part: for `0 < a` and any `t : ℝ`,
`max 0 t ≤ a / 2 + t ^ 2 / (2 * a)`. -/
lemma max_zero_le_quad_bound {a t : ℝ} (ha : 0 < a) :
    max 0 t ≤ a / 2 + t ^ 2 / (2 * a) := by
  have h2a : 0 < 2 * a := by linarith
  by_cases ht : t ≤ 0
  · rw [max_eq_left ht]
    positivity
  · rw [max_eq_right (le_of_not_ge ht)]
    have hsq : 0 ≤ (t - a) ^ 2 := sq_nonneg (t - a)
    have hmul : t * (2 * a) ≤ a ^ 2 + t ^ 2 := by nlinarith
    have hdiv : t ≤ (a ^ 2 + t ^ 2) / (2 * a) := (le_div_iff₀ h2a).mpr hmul
    have heq : (a ^ 2 + t ^ 2) / (2 * a) = a / 2 + t ^ 2 / (2 * a) := by
      field_simp [ne_of_gt ha]
    linarith

/-- Elementary lower bound `(1 / 3 : ℝ) < (999 / 1000) ^ 1000` via two Bernoulli steps. -/
lemma nibble_r_pow_1000_gt : (1 / 3 : ℝ) < (999 / 1000 : ℝ) ^ 1000 := by
  have h1 : (99 / 100 : ℝ) ≤ (999 / 1000 : ℝ) ^ 10 := by
    have hb := one_sub_mul_le_one_sub_pow (x := (1 / 1000 : ℝ)) (by norm_num) 10
    have hl : (1 : ℝ) - (10 : ℕ) * (1 / 1000 : ℝ) = 99 / 100 := by norm_num
    have hr : (1 : ℝ) - (1 / 1000 : ℝ) = 999 / 1000 := by norm_num
    rwa [hl, hr] at hb
  have h2 : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 10 := by
    have hb := one_sub_mul_le_one_sub_pow (x := (1 / 100 : ℝ)) (by norm_num) 10
    have hl : (1 : ℝ) - (10 : ℕ) * (1 / 100 : ℝ) = 9 / 10 := by norm_num
    have hr : (1 : ℝ) - (1 / 100 : ℝ) = 99 / 100 := by norm_num
    rwa [hl, hr] at hb
  have h5 : (59 / 100 : ℝ) ≤ (9 / 10 : ℝ) ^ 5 := by norm_num
  have h3 : (1 / 3 : ℝ) < (9 / 10 : ℝ) ^ 10 := by
    have hsq : (1 / 3 : ℝ) < (59 / 100 : ℝ) ^ 2 := by norm_num
    have hp : (59 / 100 : ℝ) ^ 2 ≤ ((9 / 10 : ℝ) ^ 5) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h5 2
    rw [← pow_mul] at hp
    exact lt_of_lt_of_le hsq hp
  have h100 : (9 / 10 : ℝ) ≤ (999 / 1000 : ℝ) ^ 100 := by
    calc (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 10 := h2
      _ ≤ ((999 / 1000 : ℝ) ^ 10) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
      _ = (999 / 1000 : ℝ) ^ 100 := by rw [← pow_mul]
  calc (1 / 3 : ℝ) < (9 / 10 : ℝ) ^ 10 := h3
    _ ≤ ((999 / 1000 : ℝ) ^ 100) ^ 10 := pow_le_pow_left₀ (by norm_num) h100 10
    _ = (999 / 1000 : ℝ) ^ 1000 := by rw [← pow_mul]

/-- Elementary upper bound `(999 / 1000 : ℝ) ^ 5000 < 7 / 1000` via `1 - x ≤ exp(-x)` and
Taylor lower bound on `exp(1)`. -/
lemma nibble_r_pow_5000_lt : (999 / 1000 : ℝ) ^ 5000 < (7 / 1000 : ℝ) := by
  have hstep : (999 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 1000 : ℝ))
    linarith
  have hpow : (999 / 1000 : ℝ) ^ 5000 ≤ Real.exp (-5) := by
    calc (999 / 1000 : ℝ) ^ 5000
        ≤ (Real.exp (-(1 / 1000 : ℝ))) ^ 5000 := pow_le_pow_left₀ (by norm_num) hstep 5000
      _ = Real.exp ((5000 : ℕ) * (-(1 / 1000 : ℝ))) := (Real.exp_nat_mul _ 5000).symm
      _ = Real.exp (-5) := by congr 1; norm_num
  have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by
    have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    have hval : (271 / 100 : ℝ) ≤ ∑ k ∈ Finset.range 6, (1 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact hval.trans ht
  have he5 : (1000 / 7 : ℝ) < Real.exp 5 := by
    have hsq1 : (734 / 100 : ℝ) ≤ (271 / 100 : ℝ) ^ 2 := by norm_num
    have hsq2 : (538 / 10 : ℝ) ≤ (734 / 100 : ℝ) ^ 2 := by norm_num
    have h4 : (538 / 10 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 := by
      calc (538 / 10 : ℝ) ≤ (734 / 100 : ℝ) ^ 2 := hsq2
        _ ≤ ((271 / 100 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hsq1 2
        _ = (271 / 100 : ℝ) ^ 4 := by rw [← pow_mul]
    have h5 : (1000 / 7 : ℝ) < (271 / 100 : ℝ) ^ 5 := by
      have hmul : (538 / 10 : ℝ) * (271 / 100 : ℝ) ≤ (271 / 100 : ℝ) ^ 4 * (271 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right h4 (by norm_num)
      rw [← pow_succ] at hmul
      have hnum : (1000 / 7 : ℝ) < (538 / 10 : ℝ) * (271 / 100 : ℝ) := by norm_num
      exact lt_of_lt_of_le hnum hmul
    have hpow_e : (271 / 100 : ℝ) ^ 5 ≤ Real.exp 5 := by
      calc (271 / 100 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
        _ = Real.exp ((5 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 5).symm
        _ = Real.exp 5 := by congr 1; norm_num
    exact lt_of_lt_of_le h5 hpow_e
  have hexp_lt : Real.exp (-5) < (7 / 1000 : ℝ) := by
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1000 / 7) he5
    norm_num at hinv
    exact hinv
  exact lt_of_le_of_lt hpow hexp_lt

/-- Derived 10000-power weight bound `10^(-32) ≤ 10^(-24) * (999 / 1000) ^ 10000`. -/
lemma nibble_weight_cap_5000 :
    (1 / 10 ^ 32 : ℝ) ≤ (1 / 10 ^ 24 : ℝ) * (999 / 1000 : ℝ) ^ 10000 := by
  have h1 := nibble_r_pow_1000_gt
  have h10 : (1 / 3 : ℝ) ^ 10 ≤ ((999 / 1000 : ℝ) ^ 1000) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt h1) 10
  rw [← pow_mul] at h10
  have hnum : (1 / 10 ^ 8 : ℝ) ≤ (1 / 3 : ℝ) ^ 10 := by norm_num
  have hge : (1 / 10 ^ 8 : ℝ) ≤ (999 / 1000 : ℝ) ^ 10000 := hnum.trans h10
  calc (1 / 10 ^ 32 : ℝ) = (1 / 10 ^ 24 : ℝ) * (1 / 10 ^ 8 : ℝ) := by norm_num
    _ ≤ (1 / 10 ^ 24 : ℝ) * (999 / 1000 : ℝ) ^ 10000 :=
      mul_le_mul_of_nonneg_left hge (by positivity)

/-- Derived 5000-round packing ratio bound `p (1 - 3p) (1 - u^5000) / (1 - u) ≥ 99 / 100`. -/
lemma nibble_ratio_5000_ge :
    let p : ℝ := 1 / 1000
    let u : ℝ := 999 / 1000 - 18 / 10 ^ 12
    (99 / 100 : ℝ) ≤ p * (1 - 3 * p) * ((1 - u ^ 5000) / (1 - u)) := by
  intro p u
  have hu_nn : 0 ≤ u := by dsimp only [u]; norm_num
  have hu_le : u ≤ 999 / 1000 := by dsimp only [u]; norm_num
  have h5000 : u ^ 5000 ≤ (7 / 1000 : ℝ) :=
    (pow_le_pow_left₀ hu_nn hu_le 5000).trans (le_of_lt nibble_r_pow_5000_lt)
  have hden : 0 < 1 - u := by dsimp only [u]; norm_num
  have h1 : (993 / 1000 : ℝ) ≤ 1 - u ^ 5000 :=
    le_trans (by norm_num) (sub_le_sub_left h5000 1)
  have h2 : (99 / 100 : ℝ) * (1 - u) ≤ p * (1 - 3 * p) * (993 / 1000 : ℝ) := by
    dsimp only [p, u]; norm_num
  have h3 : p * (1 - 3 * p) * (993 / 1000 : ℝ) ≤ p * (1 - 3 * p) * (1 - u ^ 5000) :=
    mul_le_mul_of_nonneg_left h1 (by dsimp only [p]; norm_num)
  rw [mul_div_assoc', le_div_iff₀ hden]
  exact h2.trans h3

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have hale := hle a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have htle : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale htle ht0 (ha0.trans hale)

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      rw [← Finset.sum_union_inter]
      have hinter_nn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

end Helpers

/-! ## Section 2: Finite Nibble Packing for Linear 3-Uniform Set Systems -/

section LinearTripleNibble

variable {Row Col : Type*} [Fintype Row] [Fintype Col] [DecidableEq Row] [DecidableEq Col]

/-- Column load `∑_{T : e ∈ cols T} y T` of a real row weighting `y`. -/
noncomputable def colLoad (cols : Row → Finset Col) (y : Row → ℝ) (e : Col) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Row => e ∈ cols T), y T

omit [DecidableEq Row] in
/-- Sequential column excess trimming: decreases row weights pointwise to achieve `colLoad ≤ 1`
at every column while losing total weight at most `∑ e, max 0 (colLoad cols w e - 1)`. -/
lemma exists_trimmed_weights (cols : Row → Finset Col) (w : Row → ℝ) (hw : ∀ T, 0 ≤ w T) :
    ∃ w' : Row → ℝ,
      (∀ T, 0 ≤ w' T) ∧
      (∀ T, w' T ≤ w T) ∧
      (∀ e : Col, colLoad cols w' e ≤ 1) ∧
      (∑ T : Row, w T) - (∑ e : Col, max 0 (colLoad cols w e - 1)) ≤ ∑ T : Row, w' T := by
  suffices h : ∀ E : Finset Col,
      ∃ w' : Row → ℝ,
        (∀ T, 0 ≤ w' T) ∧
        (∀ T, w' T ≤ w T) ∧
        (∀ e ∈ E, colLoad cols w' e ≤ 1) ∧
        (∑ T : Row, w T) - (∑ e ∈ E, max 0 (colLoad cols w e - 1)) ≤ ∑ T : Row, w' T by
    obtain ⟨w', hnn, hle, hcap, hsum⟩ := h Finset.univ
    exact ⟨w', hnn, hle, fun e => hcap e (Finset.mem_univ e), hsum⟩
  intro E
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨w, hw, fun _ => le_rfl, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  | insert e E he ih =>
    obtain ⟨w₁, hw₁_nn, hw₁_le, hw₁_cap, hw₁_sum⟩ := ih
    by_cases hle1 : colLoad cols w₁ e ≤ 1
    · refine ⟨w₁, hw₁_nn, hw₁_le, fun c hc => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hc with rfl | hcE
        · exact hle1
        · exact hw₁_cap c hcE
      · rw [Finset.sum_insert he]
        have hmx : 0 ≤ max 0 (colLoad cols w e - 1) := le_max_left _ _
        linarith
    · push Not at hle1
      set L₁ : ℝ := colLoad cols w₁ e
      have hL₁_pos : 0 < L₁ := lt_trans zero_lt_one hle1
      let w₂ : Row → ℝ := fun T => if e ∈ cols T then w₁ T / L₁ else w₁ T
      have hw₂_nn : ∀ T, 0 ≤ w₂ T := fun T => by
        dsimp only [w₂]; split_ifs
        · exact div_nonneg (hw₁_nn T) (le_of_lt hL₁_pos)
        · exact hw₁_nn T
      have hw₂_le_w₁ : ∀ T, w₂ T ≤ w₁ T := fun T => by
        dsimp only [w₂]; split_ifs
        · exact div_le_self (hw₁_nn T) (le_of_lt hle1)
        · exact le_rfl
      have hw₂_le_w : ∀ T, w₂ T ≤ w T := fun T => (hw₂_le_w₁ T).trans (hw₁_le T)
      have hw₂_cap : ∀ c ∈ insert e E, colLoad cols w₂ c ≤ 1 := by
        intro c hc
        rcases Finset.mem_insert.mp hc with hce | hcE
        · rw [hce]
          unfold colLoad
          have hsum : ∑ T ∈ Finset.univ.filter (fun T : Row => e ∈ cols T), w₂ T =
              (∑ T ∈ Finset.univ.filter (fun T : Row => e ∈ cols T), w₁ T) / L₁ := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun T hT => ?_
            simp [w₂, (Finset.mem_filter.mp hT).2]
          rw [hsum]
          change L₁ / L₁ ≤ 1
          rw [div_self (ne_of_gt hL₁_pos)]
        · calc colLoad cols w₂ c
              ≤ colLoad cols w₁ c := Finset.sum_le_sum fun T _ => hw₂_le_w₁ T
            _ ≤ 1 := hw₁_cap c hcE
      have hloss : (∑ T : Row, w₁ T) - (∑ T : Row, w₂ T) = L₁ - 1 := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ T : Row, w₁ T - w₂ T =
            if e ∈ cols T then w₁ T * (1 - 1 / L₁) else 0 := by
          intro T
          dsimp only [w₂]
          split_ifs
          · field_simp [ne_of_gt hL₁_pos]
          · ring
        simp_rw [hterm, ← Finset.sum_filter, ← Finset.sum_mul]
        change L₁ * (1 - 1 / L₁) = L₁ - 1
        field_simp [ne_of_gt hL₁_pos]
      have hL₁_le : L₁ ≤ colLoad cols w e :=
        Finset.sum_le_sum fun T _ => hw₁_le T
      have hloss_le : L₁ - 1 ≤ max 0 (colLoad cols w e - 1) :=
        le_trans (by linarith) (le_max_right _ _)
      refine ⟨w₂, hw₂_nn, hw₂_le_w, hw₂_cap, ?_⟩
      rw [Finset.sum_insert he]
      linarith

/-- One-round probabilistic nibble step for linear 3-uniform set systems.
Given nonnegative weights `y` with `y T ≤ 10^(-24)` and `colLoad ≤ 1`, and any continuation
multiplier `G ≥ 0`, extracts a single deterministic outcome `(K, y')` where `K` is a pairwise
column-disjoint packing of positive-weight rows, `y'` is feasible with `y' T ≤ y T / r^2`
supported on rows column-disjoint from `K`, and
`p (1 - 3p) Y + G * u * Y ≤ |K| + G * ∑ y'`. -/
lemma linearTriple_one_round_step (cols : Row → Finset Col)
    (h3 : ∀ T : Row, (cols T).card = 3)
    (hlin : ∀ T₁ T₂ : Row, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1)
    (y : Row → ℝ) (hy_nn : ∀ T, 0 ≤ y T)
    (hy_cap : ∀ T, y T ≤ (1 / 10 ^ 24 : ℝ))
    (hy_load : ∀ e : Col, colLoad cols y e ≤ 1)
    {G : ℝ} (hG : 0 ≤ G) :
    let p : ℝ := 1 / 1000
    let r : ℝ := 999 / 1000
    let u : ℝ := r - 18 / 10 ^ 12
    ∃ (K : Finset Row) (y' : Row → ℝ),
      (∀ T ∈ K, 0 < y T) ∧
      (∀ T₁ ∈ K, ∀ T₂ ∈ K, T₁ ≠ T₂ → Disjoint (cols T₁) (cols T₂)) ∧
      (∀ T, 0 ≤ y' T) ∧
      (∀ T, y' T ≤ y T / r ^ 2) ∧
      (∀ e : Col, colLoad cols y' e ≤ 1) ∧
      (∀ T₁ ∈ K, ∀ T₂ : Row, 0 < y' T₂ → Disjoint (cols T₁) (cols T₂)) ∧
      (p * (1 - 3 * p) + G * u) * (∑ T : Row, y T) ≤ (K.card : ℝ) + G * (∑ T : Row, y' T) := by
  intro p r u
  set Δ : ℝ := 1 / 10 ^ 24
  set Y : ℝ := ∑ T : Row, y T
  have hp_pos : 0 < p := by dsimp only [p]; norm_num
  have hr_pos : 0 < r := by dsimp only [r]; norm_num
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; norm_num
  let inc (e : Col) : Finset Row := Finset.univ.filter fun T : Row => e ∈ cols T
  -- Column untouched probability `s e = ∏_{T ∈ inc e} (1 - p * y T) ∈ [r, 1]`.
  let s (e : Col) : ℝ := ∏ T ∈ inc e, (1 - p * y T)
  have hpy_b : ∀ T : Row, 0 ≤ p * y T ∧ p * y T ≤ p * Δ := fun T =>
    ⟨mul_nonneg (le_of_lt hp_pos) (hy_nn T), mul_le_mul_of_nonneg_left (hy_cap T) (le_of_lt hp_pos)⟩
  have hpy_le1 : ∀ T : Row, p * y T ≤ 1 := fun T =>
    (hpy_b T).2.trans (by dsimp only [p, Δ]; norm_num)
  have hpy_lt1 : ∀ T : Row, p * y T < 1 := fun T =>
    lt_of_le_of_lt (hpy_b T).2 (by dsimp only [p, Δ]; norm_num)
  have hs_ge_r : ∀ e : Col, r ≤ s e := fun e => by
    have h1 := one_sub_sum_le_prod_one_sub (inc e) (fun T => p * y T)
      (fun T _ => ⟨(hpy_b T).1, hpy_le1 T⟩)
    have hsum : ∑ T ∈ inc e, p * y T ≤ p := by
      rw [← Finset.mul_sum]
      calc p * colLoad cols y e ≤ p * 1 := mul_le_mul_of_nonneg_left (hy_load e) (le_of_lt hp_pos)
        _ = p := mul_one p
    have hr_eq : r = 1 - p := by dsimp only [p, r]; norm_num
    linarith
  have hs_le1 : ∀ e : Col, s e ≤ 1 := fun e => by
    dsimp only [s]
    induction (inc e) using Finset.induction_on with
    | empty => simp
    | insert T t hT ih =>
      rw [Finset.prod_insert hT]
      have h1 : 1 - p * y T ≤ 1 := by linarith [(hpy_b T).1]
      have h0 : 0 ≤ 1 - p * y T := sub_nonneg.mpr (hpy_le1 T)
      have hprod_nn : 0 ≤ ∏ T' ∈ t, (1 - p * y T') :=
        Finset.prod_nonneg fun T' _ => sub_nonneg.mpr (hpy_le1 T')
      nlinarith
  have hs_pos : ∀ e : Col, 0 < s e := fun e => lt_of_lt_of_le hr_pos (hs_ge_r e)
  -- Product sampling probability vector on `Row ⊕ Col`.
  let prob : Row ⊕ Col → ℝ
    | Sum.inl T => p * y T
    | Sum.inr e => r / s e
  have hprob : ∀ x ∈ (Finset.univ : Finset (Row ⊕ Col)), 0 ≤ prob x ∧ prob x ≤ 1 := by
    intro x _
    cases x with
    | inl T => exact ⟨(hpy_b T).1, hpy_le1 T⟩
    | inr e => exact ⟨div_nonneg (le_of_lt hr_pos) (le_of_lt (hs_pos e)),
        (div_le_one (hs_pos e)).mpr (hs_ge_r e)⟩
  -- For each outcome `S : Finset (Row ⊕ Col)`:
  let Kof (S : Finset (Row ⊕ Col)) : Finset Row :=
    Finset.univ.filter fun T =>
      Sum.inl T ∈ S ∧ ∀ T' : Row, T' ≠ T → ¬ Disjoint (cols T) (cols T') → Sum.inl T' ∉ S
  let Surv (S : Finset (Row ⊕ Col)) : Finset Col :=
    Finset.univ.filter fun e => (∀ T ∈ inc e, Sum.inl T ∉ S) ∧ Sum.inr e ∈ S
  let yProv (S : Finset (Row ⊕ Col)) (T : Row) : ℝ :=
    if cols T ⊆ Surv S then y T / r ^ 2 else 0
  have hyProv_nn : ∀ S T, 0 ≤ yProv S T := fun S T => by
    dsimp only [yProv]; split_ifs
    · exact div_nonneg (hy_nn T) (sq_nonneg r)
    · exact le_rfl
  let yNext (S : Finset (Row ⊕ Col)) : Row → ℝ :=
    Classical.choose (exists_trimmed_weights cols (yProv S) (hyProv_nn S))
  have hyNext_spec : ∀ S,
      (∀ T, 0 ≤ yNext S T) ∧ (∀ T, yNext S T ≤ yProv S T) ∧
      (∀ e : Col, colLoad cols (yNext S) e ≤ 1) ∧
      (∑ T : Row, yProv S T) - (∑ e : Col, max 0 (colLoad cols (yProv S) e - 1)) ≤
        ∑ T : Row, yNext S T :=
    fun S => Classical.choose_spec (exists_trimmed_weights cols (yProv S) (hyProv_nn S))
  -- Step 1: Expected kept proposals `E[|Kof S|] ≥ p * (1 - 3 * p) * Y`.
  have hE_K : p * (1 - 3 * p) * Y ≤ prodExpect Finset.univ prob (fun S => ((Kof S).card : ℝ)) := by
    have hcard_sum : ∀ S : Finset (Row ⊕ Col),
        ((Kof S).card : ℝ) = ∑ T : Row, if T ∈ Kof S then (1 : ℝ) else 0 := by
      intro S; simp
    rw [prodExpect_congr (fun S _ => hcard_sum S), prodExpect_sum]
    have hperT : ∀ T : Row, p * (1 - 3 * p) * y T ≤
        prodExpect Finset.univ prob (fun S => if T ∈ Kof S then (1 : ℝ) else 0) := by
      intro T
      let Nb : Finset Row := Finset.univ.filter fun T' => T' ≠ T ∧ ¬ Disjoint (cols T) (cols T')
      let NbInl : Finset (Row ⊕ Col) := Nb.image Sum.inl
      have hT_not_Nb : Sum.inl T ∉ NbInl := by
        simp [NbInl, Nb]
      have hdisj_Nb : Disjoint ({Sum.inl T} : Finset (Row ⊕ Col)) NbInl :=
        Finset.disjoint_singleton_left.mpr hT_not_Nb
      have hsplit : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
          (if T ∈ Kof S then (1 : ℝ) else 0) =
            (if Sum.inl T ∈ S then (1 : ℝ) else 0) * (if Disjoint S NbInl then (1 : ℝ) else 0) := by
        intro S _
        have hiff : T ∈ Kof S ↔ Sum.inl T ∈ S ∧ Disjoint S NbInl := by
          simp only [Kof, NbInl, Nb, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.disjoint_right, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun x hx => ?_⟩
            obtain ⟨T', ⟨hne, hnd⟩, rfl⟩ := hx
            exact h2 T' hne hnd
          · rintro ⟨h1, h2⟩
            refine ⟨h1, fun T' hne hnd => h2 ⟨T', ⟨hne, hnd⟩, rfl⟩⟩
        by_cases h1 : Sum.inl T ∈ S <;> by_cases h2 : Disjoint S NbInl <;> simp [hiff, h1, h2]
      rw [prodExpect_congr hsplit]
      have hmul_eq : prodExpect Finset.univ prob
          (fun S => (if Sum.inl T ∈ S then (1 : ℝ) else 0) * (if Disjoint S NbInl then (1 : ℝ) else 0)) =
          (prodExpect Finset.univ prob fun S => if Sum.inl T ∈ S then (1 : ℝ) else 0) *
          (prodExpect Finset.univ prob fun S => if Disjoint S NbInl then (1 : ℝ) else 0) :=
        prodExpect_mul_of_depends_disjoint (Finset.subset_univ _) (Finset.subset_univ _)
          hdisj_Nb prob
          (fun S _ => by
            split_ifs with h1 h2 h3
            · rfl
            · exfalso; apply h2; simp only [Finset.mem_inter, Finset.mem_singleton, and_true]; exact h1
            · exfalso; apply h1; simp only [Finset.mem_inter] at h3; exact h3.1
            · rfl)
          (fun S _ => by
            split_ifs with h1 h2 h3
            · rfl
            · exfalso; apply h2; rw [Finset.disjoint_left]; intro x hx1 hx2
              simp only [Finset.mem_inter] at hx1; exact Finset.disjoint_left.mp h1 hx1.1 hx2
            · exfalso; apply h1; rw [Finset.disjoint_left]; intro x hx1 hx2
              exact Finset.disjoint_left.mp h3 (by simp only [Finset.mem_inter]; exact ⟨hx1, hx2⟩) hx2
            · rfl)
      have hE1 : prodExpect Finset.univ prob (fun S => if Sum.inl T ∈ S then (1 : ℝ) else 0) =
          prob (Sum.inl T) := by
        convert prodExpect_indicator_mem (Y := Finset.univ) (Finset.mem_univ (Sum.inl T)) prob
      have hE2 : prodExpect Finset.univ prob (fun S => if Disjoint S NbInl then (1 : ℝ) else 0) =
          ∏ x ∈ NbInl, (1 - prob x) := by
        convert prodExpect_indicator_disjoint (Y := Finset.univ) (Finset.subset_univ NbInl) prob
      rw [hmul_eq, hE1, hE2]
      have hprod_eq : ∏ x ∈ NbInl, (1 - prob x) = ∏ T' ∈ Nb, (1 - p * y T') := by
        dsimp only [NbInl]
        rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
      rw [hprod_eq]
      have hNb_sum : ∑ T' ∈ Nb, p * y T' ≤ 3 * p := by
        rw [← Finset.mul_sum]
        have hsub : Nb ⊆ (cols T).biUnion inc := by
          intro T' hT'
          obtain ⟨_, hnd⟩ := (Finset.mem_filter.mp hT').2
          obtain ⟨e, heT, heT'⟩ := Finset.not_disjoint_iff.mp hnd
          exact Finset.mem_biUnion.mpr ⟨e, heT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT'⟩⟩
        have hy_sum : ∑ T' ∈ Nb, y T' ≤ 3 := by
          calc ∑ T' ∈ Nb, y T'
              ≤ ∑ T' ∈ (cols T).biUnion inc, y T' :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hy_nn _
            _ ≤ ∑ e ∈ cols T, ∑ T' ∈ inc e, y T' :=
                sum_biUnion_le_of_nonneg (cols T) inc y hy_nn
            _ ≤ ∑ _e ∈ cols T, (1 : ℝ) := Finset.sum_le_sum fun e _ => hy_load e
            _ = 3 := by simp [h3 T]
        nlinarith
      have hprod_ge : 1 - 3 * p ≤ ∏ T' ∈ Nb, (1 - p * y T') := by
        have h1 := one_sub_sum_le_prod_one_sub Nb (fun T' => p * y T')
          (fun T' _ => ⟨(hpy_b T').1, hpy_le1 T'⟩)
        linarith
      dsimp only [prob]
      have hmul := mul_le_mul_of_nonneg_left hprod_ge (hpy_b T).1
      linarith
    calc p * (1 - 3 * p) * Y = ∑ T : Row, p * (1 - 3 * p) * y T := by
          dsimp only [Y]; rw [Finset.mul_sum]
      _ ≤ ∑ T : Row, prodExpect Finset.univ prob (fun S => if T ∈ Kof S then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun T _ => hperT T
  -- Step 2: Exact joint survival probability formula for any column set `B : Finset Col`.
  have hsurv_exact : ∀ B : Finset Col,
      prodExpect Finset.univ prob (fun S => if B ⊆ Surv S then (1 : ℝ) else 0) =
        r ^ B.card *
          (∏ T ∈ Finset.univ.filter (fun T : Row => 2 ≤ (cols T ∩ B).card),
            (1 - p * y T) ^ ((cols T ∩ B).card - 1))⁻¹ := by
    intro B
    let incB : Finset Row := Finset.univ.filter fun T : Row => (cols T ∩ B).Nonempty
    let A₁ : Finset (Row ⊕ Col) := incB.image Sum.inl
    let A₂ : Finset (Row ⊕ Col) := B.image Sum.inr
    have hdisjA : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
      cases hEq
    have hsplit : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
        (if B ⊆ Surv S then (1 : ℝ) else 0) =
          (if Disjoint S A₁ then (1 : ℝ) else 0) * (if A₂ ⊆ S then (1 : ℝ) else 0) := by
      intro S _
      have hiff : B ⊆ Surv S ↔ Disjoint S A₁ ∧ A₂ ⊆ S := by
        simp only [Surv, A₁, A₂, incB, inc, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.disjoint_right, Finset.mem_image, Finset.Nonempty, Finset.mem_inter]
        constructor
        · intro h
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · obtain ⟨T, ⟨e, heT, heB⟩, rfl⟩ := hx
            exact (h heB).1 T heT
          · obtain ⟨e, heB, rfl⟩ := hx
            exact (h heB).2
        · rintro ⟨h1, h2⟩ e heB
          exact ⟨fun T heT => h1 ⟨T, ⟨e, heT, heB⟩, rfl⟩, h2 ⟨e, heB, rfl⟩⟩
      by_cases h1 : Disjoint S A₁ <;> by_cases h2 : A₂ ⊆ S <;> simp [hiff, h1, h2]
    rw [prodExpect_congr hsplit]
    have hmul_eq : prodExpect Finset.univ prob
        (fun S => (if Disjoint S A₁ then (1 : ℝ) else 0) * (if A₂ ⊆ S then (1 : ℝ) else 0)) =
        (prodExpect Finset.univ prob fun S => if Disjoint S A₁ then (1 : ℝ) else 0) *
        (prodExpect Finset.univ prob fun S => if A₂ ⊆ S then (1 : ℝ) else 0) :=
      prodExpect_mul_of_depends_disjoint (Finset.subset_univ _) (Finset.subset_univ _)
        hdisjA prob
        (fun S _ => by
          split_ifs with h1 h2 h3
          · rfl
          · exfalso; apply h2; rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_inter] at hx1; exact Finset.disjoint_left.mp h1 hx1.1 hx2
          · exfalso; apply h1; rw [Finset.disjoint_left]; intro x hx1 hx2
            exact Finset.disjoint_left.mp h3 (by simp only [Finset.mem_inter]; exact ⟨hx1, hx2⟩) hx2
          · rfl)
        (fun S _ => by
          split_ifs with h1 h2 h3
          · rfl
          · exfalso; apply h2; intro x hx; simp only [Finset.mem_inter]; exact ⟨h1 hx, hx⟩
          · exfalso; apply h1; intro x hx; have hx' := h3 hx; simp only [Finset.mem_inter] at hx'; exact hx'.1
          · rfl)
    have hE1 : prodExpect Finset.univ prob (fun S => if Disjoint S A₁ then (1 : ℝ) else 0) =
        ∏ x ∈ A₁, (1 - prob x) := by
      convert prodExpect_indicator_disjoint (Y := Finset.univ) (Finset.subset_univ A₁) prob
    have hE2 : prodExpect Finset.univ prob (fun S => if A₂ ⊆ S then (1 : ℝ) else 0) =
        ∏ x ∈ A₂, prob x := by
      convert prodExpect_indicator_subset (Y := Finset.univ) (Finset.subset_univ A₂) prob
    rw [hmul_eq, hE1, hE2]
    have hP1 : ∏ x ∈ A₁, (1 - prob x) = ∏ T ∈ incB, (1 - p * y T) := by
      dsimp only [A₁]; rw [Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h)]
    have hP2 : ∏ x ∈ A₂, prob x = r ^ B.card / ∏ e ∈ B, s e := by
      dsimp only [A₂]
      rw [Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
      change ∏ e ∈ B, (r / s e) = _
      rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [hP1, hP2]
    -- Rewrite `∏ e ∈ B, s e` as `∏ T, (1 - p * y T) ^ |(cols T ∩ B)|`.
    have hdenom : ∏ e ∈ B, s e = ∏ T : Row, (1 - p * y T) ^ (cols T ∩ B).card := by
      dsimp only [s]
      have hswap : ∀ e ∈ B, ∏ T ∈ inc e, (1 - p * y T) =
          ∏ T : Row, if e ∈ cols T then 1 - p * y T else 1 := fun e _ => by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      rw [Finset.prod_congr rfl hswap, Finset.prod_comm]
      refine Finset.prod_congr rfl fun T _ => ?_
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 2
      ext e; simp [Finset.mem_inter, and_comm]
    have hnum : ∏ T ∈ incB, (1 - p * y T) =
        ∏ T : Row, (1 - p * y T) ^ (if (cols T ∩ B).Nonempty then 1 else 0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun T : Row => (cols T ∩ B).Nonempty)]
      have h1 : ∏ T ∈ Finset.univ.filter (fun T : Row => (cols T ∩ B).Nonempty),
          (1 - p * y T) ^ (if (cols T ∩ B).Nonempty then 1 else 0) = ∏ T ∈ incB, (1 - p * y T) :=
        Finset.prod_congr rfl fun T hT => by simp [(Finset.mem_filter.mp hT).2]
      have h2 : ∏ T ∈ Finset.univ.filter (fun T : Row => ¬ (cols T ∩ B).Nonempty),
          (1 - p * y T) ^ (if (cols T ∩ B).Nonempty then 1 else 0) = 1 :=
        Finset.prod_eq_one fun T hT => by simp [(Finset.mem_filter.mp hT).2]
      rw [h1, h2, mul_one]
    have hexcess :
        (∏ T : Row, (1 - p * y T) ^ (cols T ∩ B).card) =
          (∏ T : Row, (1 - p * y T) ^ (if (cols T ∩ B).Nonempty then 1 else 0)) *
            (∏ T ∈ Finset.univ.filter (fun T : Row => 2 ≤ (cols T ∩ B).card),
              (1 - p * y T) ^ ((cols T ∩ B).card - 1)) := by
      have h2 : ∏ T ∈ Finset.univ.filter (fun T : Row => 2 ≤ (cols T ∩ B).card),
          (1 - p * y T) ^ ((cols T ∩ B).card - 1) =
          ∏ T : Row, (1 - p * y T) ^ ((cols T ∩ B).card - 1) := by
        refine Finset.prod_subset (Finset.filter_subset _ _) fun T _ hnot => ?_
        have hlt : (cols T ∩ B).card < 2 := by
          by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
        have h0 : (cols T ∩ B).card - 1 = 0 := by omega
        rw [h0, pow_zero]
      rw [h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun T _ => ?_
      rw [← pow_add]
      congr 1
      by_cases hne : (cols T ∩ B).Nonempty
      · have hpos : 1 ≤ (cols T ∩ B).card := Finset.card_pos.mpr hne
        simp only [hne, ↓reduceIte]; omega
      · have h0 : (cols T ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        simp only [hne, ↓reduceIte, h0]
    have hprod_pos : 0 < ∏ T ∈ incB, (1 - p * y T) :=
      Finset.prod_pos fun T _ => sub_pos.mpr (hpy_lt1 T)
    have hmult_pos : 0 < ∏ T ∈ Finset.univ.filter (fun T : Row => 2 ≤ (cols T ∩ B).card),
        (1 - p * y T) ^ ((cols T ∩ B).card - 1) :=
      Finset.prod_pos fun T _ => pow_pos (sub_pos.mpr (hpy_lt1 T)) _
    rw [hdenom, hexcess, ← hnum]
    field_simp [ne_of_gt hprod_pos, ne_of_gt hmult_pos]
  -- Step 3: Survival bounds `r^|B| ≤ P(B ⊆ Surv) ≤ (1 + Δ) r^|B|` for `|B| ≤ 5`, exact for `|B| = 1`.
  have hsurv_ge : ∀ B : Finset Col,
      r ^ B.card ≤ prodExpect Finset.univ prob (fun S => if B ⊆ Surv S then (1 : ℝ) else 0) := by
    intro B
    rw [hsurv_exact B]
    set P_B := ∏ T ∈ Finset.univ.filter (fun T : Row => 2 ≤ (cols T ∩ B).card),
      (1 - p * y T) ^ ((cols T ∩ B).card - 1)
    have hPB_pos : 0 < P_B :=
      Finset.prod_pos fun T _ => pow_pos (sub_pos.mpr (hpy_lt1 T)) _
    have hPB_le1 : P_B ≤ 1 :=
      real_prod_le_one _ _ (fun T _ => pow_nonneg (sub_nonneg.mpr (hpy_le1 T)) _)
        (fun T _ => pow_le_one₀ (sub_nonneg.mpr (hpy_le1 T)) (by linarith [(hpy_b T).1]))
    have hinv : 1 ≤ P_B⁻¹ := (one_le_inv₀ hPB_pos).mpr hPB_le1
    calc r ^ B.card = r ^ B.card * 1 := (mul_one _).symm
      _ ≤ r ^ B.card * P_B⁻¹ := mul_le_mul_of_nonneg_left hinv (pow_nonneg (le_of_lt hr_pos) _)
  have hsurv_singleton : ∀ e : Col,
      prodExpect Finset.univ prob (fun S => if e ∈ Surv S then (1 : ℝ) else 0) = r := by
    intro e
    have h1 := hsurv_exact {e}
    have hcongr : prodExpect Finset.univ prob (fun S => if e ∈ Surv S then (1 : ℝ) else 0) =
        prodExpect Finset.univ prob (fun S => if ({e} : Finset Col) ⊆ Surv S then (1 : ℝ) else 0) :=
      prodExpect_congr fun S _ => by simp
    rw [hcongr, h1]
    have hemp : (Finset.univ.filter fun T : Row => 2 ≤ (cols T ∩ {e}).card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _
      have : (cols T ∩ {e}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      omega
    rw [hemp]; simp
  have hsurv_le : ∀ B : Finset Col, B.card ≤ 5 →
      prodExpect Finset.univ prob (fun S => if B ⊆ Surv S then (1 : ℝ) else 0) ≤
        (1 + Δ) * r ^ B.card := by
    intro B hB5
    rw [hsurv_exact B]
    let multB := Finset.univ.filter fun T : Row => 2 ≤ (cols T ∩ B).card
    set P_B := ∏ T ∈ multB, (1 - p * y T) ^ ((cols T ∩ B).card - 1)
    -- Bound sum of excess exponents `≤ C(|B|, 2) ≤ 10` using pairwise linearity `hlin`.
    have hexp_le : ∑ T ∈ multB, ((cols T ∩ B).card - 1) ≤ 10 := by
      have hdisj_pairs : (multB : Set Row).PairwiseDisjoint
          (fun T => (cols T ∩ B).powersetCard 2) := by
        intro T₁ _ T₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro P hP1 hP2
        obtain ⟨hP1_sub, hP1_card⟩ := Finset.mem_powersetCard.mp hP1
        obtain ⟨hP2_sub, _⟩ := Finset.mem_powersetCard.mp hP2
        have hsub : P ⊆ cols T₁ ∩ cols T₂ := fun x hx =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hP1_sub hx)).1, (Finset.mem_inter.mp (hP2_sub hx)).1⟩
        have h2 : 2 ≤ (cols T₁ ∩ cols T₂).card := hP1_card ▸ Finset.card_le_card hsub
        have := hlin T₁ T₂ hne
        omega
      have hbi_sub : multB.biUnion (fun T => (cols T ∩ B).powersetCard 2) ⊆ B.powersetCard 2 := by
        intro P hP
        obtain ⟨T, _, hPT⟩ := Finset.mem_biUnion.mp hP
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hPT
        exact Finset.mem_powersetCard.mpr ⟨hsub.trans Finset.inter_subset_right, hcard⟩
      have hstep : ∀ T ∈ multB, (cols T ∩ B).card - 1 ≤ ((cols T ∩ B).powersetCard 2).card := by
        intro T hT
        rw [Finset.card_powersetCard]
        have hge2 : 2 ≤ (cols T ∩ B).card := (Finset.mem_filter.mp hT).2
        have hle3 : (cols T ∩ B).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (h3 T))
        have hcases : (cols T ∩ B).card = 2 ∨ (cols T ∩ B).card = 3 := by omega
        rcases hcases with h | h <;> rw [h] <;> decide
      calc ∑ T ∈ multB, ((cols T ∩ B).card - 1)
          ≤ ∑ T ∈ multB, ((cols T ∩ B).powersetCard 2).card := Finset.sum_le_sum hstep
        _ = (multB.biUnion (fun T => (cols T ∩ B).powersetCard 2)).card :=
            (Finset.card_biUnion hdisj_pairs).symm
        _ ≤ (B.powersetCard 2).card := Finset.card_le_card hbi_sub
        _ = Nat.choose B.card 2 := Finset.card_powersetCard 2 B
        _ ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 hB5
        _ = 10 := by decide
    have h1mpΔ_nn : 0 ≤ 1 - p * Δ := by dsimp only [p, Δ]; norm_num
    have h1mpΔ_le1 : 1 - p * Δ ≤ 1 := by dsimp only [p, Δ]; norm_num
    have hPB_ge : (1 - p * Δ) ^ 10 ≤ P_B := by
      calc (1 - p * Δ) ^ 10
          ≤ (1 - p * Δ) ^ (∑ T ∈ multB, ((cols T ∩ B).card - 1)) :=
            pow_le_pow_of_le_one h1mpΔ_nn h1mpΔ_le1 hexp_le
        _ = ∏ T ∈ multB, (1 - p * Δ) ^ ((cols T ∩ B).card - 1) := Finset.prod_pow_eq_pow_sum .. |>.symm
        _ ≤ ∏ T ∈ multB, (1 - p * y T) ^ ((cols T ∩ B).card - 1) :=
            real_prod_le_prod multB _ _ (fun T _ => pow_nonneg h1mpΔ_nn _) fun T _ =>
              pow_le_pow_left₀ h1mpΔ_nn (by linarith [(hpy_b T).2]) _
    have h10 : 1 / (1 + Δ) ≤ (1 - p * Δ) ^ 10 := by
      have hbern := one_sub_mul_le_one_sub_pow (by dsimp only [p, Δ]; norm_num : p * Δ ≤ 1) 10
      have hnum : 1 / (1 + Δ) ≤ 1 - (10 : ℝ) * (p * Δ) := by dsimp only [p, Δ]; norm_num
      linarith
    have hPB_ge' : 1 / (1 + Δ) ≤ P_B := h10.trans hPB_ge
    have hPB_pos : 0 < P_B := lt_of_lt_of_le (by dsimp only [Δ]; positivity) hPB_ge'
    have hinv_le : P_B⁻¹ ≤ 1 + Δ := by
      rw [inv_le_comm₀ hPB_pos (by dsimp only [Δ]; positivity)]
      simpa [one_div] using hPB_ge'
    calc r ^ B.card * P_B⁻¹ ≤ r ^ B.card * (1 + Δ) :=
          mul_le_mul_of_nonneg_left hinv_le (pow_nonneg (le_of_lt hr_pos) _)
      _ = (1 + Δ) * r ^ B.card := mul_comm _ _
  -- Step 4: Expected provisional mass `E[∑ yProv] ≥ r * Y`.
  have hE_prov : r * Y ≤ prodExpect Finset.univ prob (fun S => ∑ T : Row, yProv S T) := by
    rw [prodExpect_sum]
    have hperT : ∀ T : Row, r * y T ≤ prodExpect Finset.univ prob (fun S => yProv S T) := by
      intro T
      have hrew : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
          yProv S T = (y T / r ^ 2) * (if cols T ⊆ Surv S then (1 : ℝ) else 0) := fun S _ => by
        dsimp only [yProv]; split_ifs <;> ring
      rw [prodExpect_congr hrew, prodExpect_const_mul]
      have hge := hsurv_ge (cols T)
      rw [h3 T] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (div_nonneg (hy_nn T) (sq_nonneg r))
      have hid : y T / r ^ 2 * r ^ 3 = r * y T := by field_simp [ne_of_gt hr_pos]
      linarith
    calc r * Y = ∑ T : Row, r * y T := by dsimp only [Y]; rw [Finset.mul_sum]
      _ ≤ ∑ T : Row, prodExpect Finset.univ prob (fun S => yProv S T) :=
          Finset.sum_le_sum fun T _ => hperT T
  -- Step 5: Per-column expected excess `E[max 0 (X_e - 1)] ≤ 6 * 10^(-12) * L_e`.
  have hE_excess : ∀ e : Col,
      prodExpect Finset.univ prob (fun S => max 0 (colLoad cols (yProv S) e - 1)) ≤
        (6 / 10 ^ 12 : ℝ) * colLoad cols y e := by
    intro e
    set L : ℝ := colLoad cols y e
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun T _ => hy_nn T
    have hL_le1 : L ≤ 1 := hy_load e
    by_cases hLhalf : L < 1 / 2
    · -- Deterministic zero excess when `L < 1 / 2`!
      have hzero : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
          max 0 (colLoad cols (yProv S) e - 1) = 0 := by
        intro S _
        apply max_eq_left
        have hle : colLoad cols (yProv S) e ≤ L / r ^ 2 := by
          dsimp only [L, colLoad]
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun T _ => ?_
          dsimp only [yProv]; split_ifs
          · exact le_rfl
          · exact div_nonneg (hy_nn T) (sq_nonneg r)
        have hlt1 : L / r ^ 2 < 1 := by
          rw [div_lt_one (sq_pos_of_pos hr_pos)]
          dsimp only [r]; linarith
        linarith
      rw [prodExpect_congr hzero, prodExpect_const]
      positivity
    · push Not at hLhalf
      have hL_pos : 0 < L := by linarith
      let X (S : Finset (Row ⊕ Col)) : ℝ := colLoad cols (yProv S) e
      let Ie (S : Finset (Row ⊕ Col)) : ℝ := if e ∈ Surv S then (1 : ℝ) else 0
      -- When `e ∉ Surv S`, `X S = 0`.
      have hX_zero_of_not : ∀ S, e ∉ Surv S → X S = 0 := by
        intro S hnot
        refine Finset.sum_eq_zero fun T hT => ?_
        have heT : e ∈ cols T := (Finset.mem_filter.mp hT).2
        have hnsub : ¬ cols T ⊆ Surv S := fun hsub => hnot (hsub heT)
        simp [yProv, hnsub]
      -- First moment lower bound `r * L ≤ E[X]`.
      have hEX_ge : r * L ≤ prodExpect Finset.univ prob X := by
        dsimp only [X, colLoad]
        rw [prodExpect_sum]
        calc r * L = ∑ T ∈ inc e, r * y T := by dsimp only [L, colLoad, inc]; rw [Finset.mul_sum]
          _ ≤ ∑ T ∈ inc e, prodExpect Finset.univ prob (fun S => yProv S T) := by
              refine Finset.sum_le_sum fun T _ => ?_
              have hrew : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
                  yProv S T = (y T / r ^ 2) * (if cols T ⊆ Surv S then (1 : ℝ) else 0) := fun S _ => by
                dsimp only [yProv]; split_ifs <;> ring
              rw [prodExpect_congr hrew, prodExpect_const_mul]
              have hge := hsurv_ge (cols T)
              rw [h3 T] at hge
              have hmul := mul_le_mul_of_nonneg_left hge (div_nonneg (hy_nn T) (sq_nonneg r))
              have hid : y T / r ^ 2 * r ^ 3 = r * y T := by field_simp [ne_of_gt hr_pos]
              linarith
      -- Second moment upper bound `E[X^2] ≤ (1 + Δ) * r * L^2 + 2 * r * Δ * L`.
      have hEX2_le : prodExpect Finset.univ prob (fun S => (X S) ^ 2) ≤
          (1 + Δ) * r * L ^ 2 + 2 * r * Δ * L := by
        have hsq_eq : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
            (X S) ^ 2 = ∑ T₁ ∈ inc e, ∑ T₂ ∈ inc e, yProv S T₁ * yProv S T₂ := by
          intro S _
          dsimp only [X, colLoad, inc]
          rw [sq, Finset.sum_mul_sum]
        rw [prodExpect_congr hsq_eq, prodExpect_sum]
        simp_rw [prodExpect_sum]
        have hpair : ∀ T₁ ∈ inc e, ∀ T₂ ∈ inc e,
            prodExpect Finset.univ prob (fun S => yProv S T₁ * yProv S T₂) ≤
              (if T₁ = T₂ then 2 * r * Δ * y T₁ else (1 + Δ) * r * (y T₁ * y T₂)) := by
          intro T₁ hT₁ T₂ hT₂
          have hrew : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
              yProv S T₁ * yProv S T₂ =
                ((y T₁ / r ^ 2) * (y T₂ / r ^ 2)) *
                  (if cols T₁ ∪ cols T₂ ⊆ Surv S then (1 : ℝ) else 0) := by
            intro S _
            dsimp only [yProv]
            by_cases h1 : cols T₁ ⊆ Surv S <;> by_cases h2 : cols T₂ ⊆ Surv S <;>
              simp [Finset.union_subset_iff, h1, h2]
          rw [prodExpect_congr hrew, prodExpect_const_mul]
          by_cases hEq : T₁ = T₂
          · subst hEq
            rw [ite_eq_left rfl, Finset.union_idempotent]
            have hle := hsurv_le (cols T₁) (by rw [h3 T₁]; omega)
            rw [h3 T₁] at hle
            have h1 := mul_le_mul_of_nonneg_left hle
              (mul_nonneg (div_nonneg (hy_nn T₁) (sq_nonneg r)) (div_nonneg (hy_nn T₁) (sq_nonneg r)))
            have h2 : (y T₁ / r ^ 2) * (y T₁ / r ^ 2) * ((1 + Δ) * r ^ 3) =
                ((1 + Δ) / r) * y T₁ * y T₁ := by field_simp [ne_of_gt hr_pos]
            have h3' : ((1 + Δ) / r) * y T₁ * y T₁ ≤ 2 * r * Δ * y T₁ := by
              have hcoef : (1 + Δ) / r ≤ 2 * r := by dsimp only [r, Δ]; norm_num
              have hprod : ((1 + Δ) / r) * y T₁ ≤ (2 * r) * Δ :=
                mul_le_mul hcoef (hy_cap T₁) (hy_nn T₁) (by positivity)
              have := mul_le_mul_of_nonneg_right hprod (hy_nn T₁)
              linarith
            linarith
          · rw [ite_eq_right hEq]
            have he1 : e ∈ cols T₁ := (Finset.mem_filter.mp hT₁).2
            have he2 : e ∈ cols T₂ := (Finset.mem_filter.mp hT₂).2
            have hinter1 : 1 ≤ (cols T₁ ∩ cols T₂).card :=
              Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he1, he2⟩⟩
            have hinter_le1 : (cols T₁ ∩ cols T₂).card ≤ 1 := hlin T₁ T₂ hEq
            have hunion5 : (cols T₁ ∪ cols T₂).card = 5 := by
              have hcu := Finset.card_union_add_card_inter (cols T₁) (cols T₂)
              rw [h3 T₁, h3 T₂] at hcu
              omega
            have hle := hsurv_le (cols T₁ ∪ cols T₂) (by omega)
            rw [hunion5] at hle
            have h1 := mul_le_mul_of_nonneg_left hle
              (mul_nonneg (div_nonneg (hy_nn T₁) (sq_nonneg r)) (div_nonneg (hy_nn T₂) (sq_nonneg r)))
            have h2 : (y T₁ / r ^ 2) * (y T₂ / r ^ 2) * ((1 + Δ) * r ^ 5) =
                (1 + Δ) * r * (y T₁ * y T₂) := by field_simp [ne_of_gt hr_pos]
            linarith
        calc ∑ T₁ ∈ inc e, ∑ T₂ ∈ inc e, prodExpect Finset.univ prob (fun S => yProv S T₁ * yProv S T₂)
            ≤ ∑ T₁ ∈ inc e, ∑ T₂ ∈ inc e,
                (if T₁ = T₂ then 2 * r * Δ * y T₁ else (1 + Δ) * r * (y T₁ * y T₂)) :=
              Finset.sum_le_sum fun T₁ hT₁ => Finset.sum_le_sum fun T₂ hT₂ => hpair T₁ hT₁ T₂ hT₂
          _ ≤ ∑ T₁ ∈ inc e, ∑ T₂ ∈ inc e,
                ((if T₁ = T₂ then 2 * r * Δ * y T₁ else 0) + (1 + Δ) * r * (y T₁ * y T₂)) := by
              refine Finset.sum_le_sum fun T₁ _ => Finset.sum_le_sum fun T₂ _ => ?_
              split_ifs
              · have hnn : 0 ≤ (1 + Δ) * r * (y T₁ * y T₂) :=
                  mul_nonneg (mul_nonneg (by dsimp only [Δ]; positivity) (le_of_lt hr_pos))
                    (mul_nonneg (hy_nn T₁) (hy_nn T₂))
                linarith
              · linarith
          _ = (∑ T₁ ∈ inc e, ∑ T₂ ∈ inc e, if T₁ = T₂ then 2 * r * Δ * y T₁ else 0) +
              (∑ T₁ ∈ inc e, ∑ T₂ ∈ inc e, (1 + Δ) * r * (y T₁ * y T₂)) := by
              simp_rw [Finset.sum_add_distrib]
          _ = 2 * r * Δ * L + (1 + Δ) * r * L ^ 2 := by
              congr 1
              · have hdiag : ∑ T₁ ∈ inc e, ∑ T₂ ∈ inc e,
                    (if T₁ = T₂ then 2 * r * Δ * y T₁ else 0) =
                    ∑ T₁ ∈ inc e, 2 * r * Δ * y T₁ :=
                  Finset.sum_congr rfl fun T₁ hT₁ => by simp [hT₁]
                rw [hdiag, ← Finset.mul_sum]; rfl
              · simp_rw [← Finset.mul_sum]
                rw [← Finset.sum_mul, sq]; rfl
          _ = (1 + Δ) * r * L ^ 2 + 2 * r * Δ * L := add_comm _ _
      -- Centered second moment `E[Ie * (X - L)^2] ≤ 3 * r * Δ * L`.
      have hVar : prodExpect Finset.univ prob (fun S => Ie S * (X S - L) ^ 2) ≤ 3 * r * Δ * L := by
        have hid : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
            Ie S * (X S - L) ^ 2 = (X S) ^ 2 + ((-2 * L) * X S + L ^ 2 * Ie S) := by
          intro S _
          by_cases heS : e ∈ Surv S
          · simp only [Ie, heS, ↓reduceIte]; ring
          · simp only [Ie, heS, ↓reduceIte, hX_zero_of_not S heS]; ring
        rw [prodExpect_congr hid, prodExpect_add, prodExpect_add, prodExpect_const_mul,
          prodExpect_const_mul, hsurv_singleton e]
        have hL2_le_L : L ^ 2 ≤ L := by nlinarith
        have h1 : (-2 * L) * prodExpect Finset.univ prob X ≤ (-2 * L) * (r * L) := by nlinarith
        have h2 : Δ * r * L ^ 2 ≤ Δ * r * L := by
          have : 0 ≤ Δ * r := by positivity
          nlinarith
        nlinarith
      -- Quadratic positive-part bound with `a = 2 * 10^(-12) * L` (zero `Real.sqrt`).
      set a : ℝ := (2 / 10 ^ 12 : ℝ) * L
      have ha_pos : 0 < a := by dsimp only [a]; positivity
      have hpt : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
          max 0 (X S - 1) ≤ (a / 2) * Ie S + (1 / (2 * a)) * (Ie S * (X S - L) ^ 2) := by
        intro S _
        by_cases heS : e ∈ Surv S
        · simp only [Ie, heS, ↓reduceIte, mul_one, one_mul]
          have hle_L : max 0 (X S - 1) ≤ max 0 (X S - L) := max_le_max_left 0 (by linarith)
          have hq := max_zero_le_quad_bound ha_pos (t := X S - L)
          have hdiv : (X S - L) ^ 2 / (2 * a) = 1 / (2 * a) * (X S - L) ^ 2 := by ring
          linarith
        · simp only [Ie, heS, ↓reduceIte, hX_zero_of_not S heS, mul_zero, zero_mul, add_zero]
          have : (0 : ℝ) - 1 ≤ 0 := by norm_num
          rw [max_eq_left this]
      have hE_bound := (prodExpect_mono hprob hpt).trans_eq
        (by rw [prodExpect_add, prodExpect_const_mul, prodExpect_const_mul, hsurv_singleton e])
      have hterm2 : (1 / (2 * a)) * prodExpect Finset.univ prob (fun S => Ie S * (X S - L) ^ 2) ≤
          (3 / 4 : ℝ) * r * (1 / 10 ^ 12 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hVar (by positivity : 0 ≤ 1 / (2 * a))
        have heq : (1 / (2 * a)) * (3 * r * Δ * L) = (3 / 4 : ℝ) * r * (1 / 10 ^ 12 : ℝ) := by
          dsimp only [a, Δ]
          field_simp [ne_of_gt hL_pos]
          norm_num
        linarith
      have hr_le1 : r ≤ 1 := by dsimp only [r]; norm_num
      have h1_le_2L : (1 : ℝ) ≤ 2 * L := by linarith
      have hfinal : (a / 2) * r + (3 / 4 : ℝ) * r * (1 / 10 ^ 12 : ℝ) ≤ (6 / 10 ^ 12 : ℝ) * L := by
        dsimp only [a]
        nlinarith
      exact hE_bound.trans (by linarith)
  -- Step 6: Expected trimmed mass `E[∑ yNext] ≥ u * Y`.
  have hsum_loads : ∑ e : Col, colLoad cols y e = 3 * Y := by
    unfold colLoad
    have hrew : ∀ e : Col, ∑ T ∈ Finset.univ.filter (fun T : Row => e ∈ cols T), y T =
        ∑ T : Row, if e ∈ cols T then y T else 0 := fun e => by rw [Finset.sum_filter]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    calc ∑ T : Row, ∑ e : Col, (if e ∈ cols T then y T else 0)
        = ∑ T : Row, ∑ _e ∈ cols T, y T := Finset.sum_congr rfl fun T _ => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ T : Row, 3 * y T := Finset.sum_congr rfl fun T _ => by
            rw [Finset.sum_const, nsmul_eq_mul, h3 T]; norm_num
      _ = 3 * Y := by rw [← Finset.mul_sum]
  have hE_next : u * Y ≤ prodExpect Finset.univ prob (fun S => ∑ T : Row, yNext S T) := by
    have hpt : ∀ S ⊆ (Finset.univ : Finset (Row ⊕ Col)),
        (∑ T : Row, yProv S T) + (-1 : ℝ) * (∑ e : Col, max 0 (colLoad cols (yProv S) e - 1)) ≤
          ∑ T : Row, yNext S T := fun S _ => by linarith [(hyNext_spec S).2.2.2]
    have hmono := prodExpect_mono hprob hpt
    rw [prodExpect_add, prodExpect_const_mul] at hmono
    have hE_sum := prodExpect_sum (Finset.univ : Finset Col) (Finset.univ : Finset (Row ⊕ Col))
      prob (fun e S => max 0 (colLoad cols (yProv S) e - 1))
    rw [hE_sum] at hmono
    have hsum_ex : ∑ e : Col, prodExpect Finset.univ prob
        (fun S => max 0 (colLoad cols (yProv S) e - 1)) ≤ (18 / 10 ^ 12 : ℝ) * Y := by
      calc ∑ e : Col, prodExpect Finset.univ prob (fun S => max 0 (colLoad cols (yProv S) e - 1))
          ≤ ∑ e : Col, (6 / 10 ^ 12 : ℝ) * colLoad cols y e :=
            Finset.sum_le_sum fun e _ => hE_excess e
        _ = (6 / 10 ^ 12 : ℝ) * (3 * Y) := by rw [← Finset.mul_sum, hsum_loads]
        _ = (18 / 10 ^ 12 : ℝ) * Y := by ring
    calc u * Y = r * Y + -((18 / 10 ^ 12 : ℝ) * Y) := by dsimp only [u]; ring
      _ ≤ (prodExpect Finset.univ prob fun S => ∑ T : Row, yProv S T) +
          -(∑ e : Col, prodExpect Finset.univ prob fun S => max 0 (colLoad cols (yProv S) e - 1)) :=
          add_le_add hE_prov (neg_le_neg hsum_ex)
      _ = (prodExpect Finset.univ prob fun S => ∑ T : Row, yProv S T) +
          (-1 : ℝ) * (∑ e : Col, prodExpect Finset.univ prob fun S => max 0 (colLoad cols (yProv S) e - 1)) := by ring
      _ ≤ prodExpect Finset.univ prob fun S => ∑ T : Row, yNext S T := hmono
  -- Step 7: Combine objective `|Kof S| + G * ∑ yNext S` and extract a positive-probability witness `S₀`.
  let obj (S : Finset (Row ⊕ Col)) : ℝ := ((Kof S).card : ℝ) + G * (∑ T : Row, yNext S T)
  have hE_obj : (p * (1 - 3 * p) + G * u) * Y ≤ prodExpect Finset.univ prob obj := by
    dsimp only [obj]
    rw [prodExpect_add, prodExpect_const_mul]
    nlinarith
  obtain ⟨S₀, _, hpos₀, hge₀⟩ := exists_pos_prob_subset_ge_prodExpect hprob obj
  -- From `0 < prodProb univ prob S₀`, every `Sum.inl T ∈ S₀` must have `0 < y T`.
  have hpos_inl : ∀ T : Row, Sum.inl T ∈ S₀ → 0 < y T := by
    intro T hTS
    by_contra hle
    have hy0 : y T = 0 := le_antisymm (not_lt.mp hle) (hy_nn T)
    have hprod0 : ∏ x ∈ S₀, prob x = 0 :=
      Finset.prod_eq_zero hTS (by simp [prob, hy0])
    have h0 : prodProb Finset.univ prob S₀ = 0 := by
      unfold prodProb; rw [hprod0, zero_mul]
    linarith
  refine ⟨Kof S₀, yNext S₀, ?_, ?_, (hyNext_spec S₀).1, ?_, (hyNext_spec S₀).2.2.1, ?_, ?_⟩
  · intro T hTK
    exact hpos_inl T (Finset.mem_filter.mp hTK).2.1
  · intro T₁ h1 T₂ h2 hne
    by_contra hnd
    exact (Finset.mem_filter.mp h1).2.2 T₂ hne.symm hnd (Finset.mem_filter.mp h2).2.1
  · intro T
    have hle := (hyNext_spec S₀).2.1 T
    dsimp only [yProv] at hle
    split_ifs at hle
    · exact hle
    · exact hle.trans (div_nonneg (hy_nn T) (sq_nonneg r))
  · intro T₁ h1 T₂ h2pos
    have hle := (hyNext_spec S₀).2.1 T₂
    have hsub : cols T₂ ⊆ Surv S₀ := by
      by_contra hnsub
      simp only [yProv, hnsub, ↓reduceIte] at hle
      linarith
    rw [Finset.disjoint_left]
    intro e he1 he2
    have heSurv := hsub he2
    have hnot1 : Sum.inl T₁ ∉ S₀ :=
      (Finset.mem_filter.mp heSurv).2.1 T₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩)
    exact hnot1 (Finset.mem_filter.mp h1).2.1
  · exact hE_obj.trans hge₀

/-- Backward `k`-round nibble induction: if `y T ≤ 10^(-24) * (999/1000)^(2k)` and `colLoad ≤ 1`,
there exists a pairwise column-disjoint packing `P` of size at least
`p (1 - 3p) * (∑_{j=0}^{k-1} u^j) * (∑ T, y T)` supported on `{T | 0 < y T}`. -/
lemma linearTriple_nibble_rounds (cols : Row → Finset Col)
    (h3 : ∀ T : Row, (cols T).card = 3)
    (hlin : ∀ T₁ T₂ : Row, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1) :
    let p : ℝ := 1 / 1000
    let r : ℝ := 999 / 1000
    let u : ℝ := r - 18 / 10 ^ 12
    ∀ (k : ℕ) (y : Row → ℝ),
      (∀ T, 0 ≤ y T) →
      (∀ T, y T ≤ (1 / 10 ^ 24 : ℝ) * r ^ (2 * k)) →
      (∀ e : Col, colLoad cols y e ≤ 1) →
      ∃ P : Finset Row,
        (∀ T ∈ P, 0 < y T) ∧
        (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (cols T₁) (cols T₂)) ∧
        p * (1 - 3 * p) * ((1 - u ^ k) / (1 - u)) * (∑ T : Row, y T) ≤ (P.card : ℝ) := by
  intro p r u k
  have hp_pos : 0 < p := by dsimp only [p]; norm_num
  have hr_pos : 0 < r := by dsimp only [r]; norm_num
  have hr_le1 : r ≤ 1 := by dsimp only [r]; norm_num
  have hu_nn : 0 ≤ u := by dsimp only [u, r]; norm_num
  have hu_lt1 : u < 1 := by dsimp only [u, r]; norm_num
  have h1mu_pos : 0 < 1 - u := by linarith
  induction k with
  | zero =>
    intro y _ _ _
    exact ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  | succ k ih =>
    intro y hy_nn hy_cap hy_load
    set G : ℝ := p * (1 - 3 * p) * ((1 - u ^ k) / (1 - u))
    have hG_nn : 0 ≤ G := by
      have huk : u ^ k ≤ 1 := pow_le_one₀ hu_nn (le_of_lt hu_lt1)
      have h13 : 0 ≤ 1 - 3 * p := by dsimp only [p]; norm_num
      dsimp only [G]
      exact mul_nonneg (mul_nonneg (le_of_lt hp_pos) h13) (div_nonneg (by linarith) (le_of_lt h1mu_pos))
    have hy_cap_Δ : ∀ T, y T ≤ (1 / 10 ^ 24 : ℝ) := fun T => by
      have hpow : r ^ (2 * (k + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hr_pos) hr_le1
      have := hy_cap T
      have hmul : (1 / 10 ^ 24 : ℝ) * r ^ (2 * (k + 1)) ≤ (1 / 10 ^ 24 : ℝ) := by
        nlinarith
      linarith
    obtain ⟨K, y', hK_pos, hK_disj, hy'_nn, hy'_le, hy'_load, hK_disj_y', hstep⟩ :=
      linearTriple_one_round_step cols h3 hlin y hy_nn hy_cap_Δ hy_load hG_nn
    have hy'_cap : ∀ T, y' T ≤ (1 / 10 ^ 24 : ℝ) * r ^ (2 * k) := fun T => by
      have h1 := hy'_le T
      have h2 := hy_cap T
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hr2_pos)
      have hpow : r ^ (2 * (k + 1)) = r ^ (2 * k) * r ^ 2 := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      rw [hpow, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt hr2_pos)] at hdiv
      linarith
    obtain ⟨P', hP'_pos, hP'_disj, hP'_card⟩ := ih y' hy'_nn hy'_cap hy'_load
    have hdisj_KP' : Disjoint K P' := by
      rw [Finset.disjoint_left]
      intro T hTK hTP'
      have hdisj := hK_disj_y' T hTK T (hP'_pos T hTP')
      have hne : (cols T).Nonempty := Finset.card_pos.mp (by rw [h3 T]; omega)
      obtain ⟨e, he⟩ := hne
      exact Finset.disjoint_left.mp hdisj he he
    refine ⟨K ∪ P', ?_, ?_, ?_⟩
    · intro T hT
      rcases Finset.mem_union.mp hT with hTK | hTP'
      · exact hK_pos T hTK
      · have hpos := hP'_pos T hTP'
        have hle := hy'_le T
        have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
        by_contra hy0
        have : y T = 0 := le_antisymm (not_lt.mp hy0) (hy_nn T)
        rw [this, zero_div] at hle
        linarith
    · intro T₁ h1 T₂ h2 hne
      rcases Finset.mem_union.mp h1 with h1K | h1P <;> rcases Finset.mem_union.mp h2 with h2K | h2P
      · exact hK_disj T₁ h1K T₂ h2K hne
      · exact hK_disj_y' T₁ h1K T₂ (hP'_pos T₂ h2P)
      · exact (hK_disj_y' T₂ h2K T₁ (hP'_pos T₁ h1P)).symm
      · exact hP'_disj T₁ h1P T₂ h2P hne
    · rw [Finset.card_union_of_disjoint hdisj_KP', Nat.cast_add]
      have hG_rec : p * (1 - 3 * p) * ((1 - u ^ (k + 1)) / (1 - u)) = p * (1 - 3 * p) + G * u := by
        dsimp only [G]
        rw [pow_succ]
        field_simp [ne_of_gt h1mu_pos]
        ring
      rw [hG_rec]
      change (p * (1 - 3 * p) + G * u) * (∑ T : Row, y T) ≤ (K.card : ℝ) + G * (∑ T : Row, y' T) at hstep
      linarith

/-- **Finite Nibble Packing Theorem for Linear 3-Uniform Set Systems:**
In any finite 3-uniform linear set system (`|(cols T)| = 3`, `|(cols T₁ ∩ cols T₂)| ≤ 1` for
`T₁ ≠ T₂`), every feasible fractional packing `y` (`y ≥ 0`, column loads `≤ 1`) with maximum row
weight `y T ≤ 10^(-32)` has a pairwise column-disjoint integral packing `P` of cardinality at
least `(99 / 100) * ∑ T, y T` (and supported on `{T | 0 < y T}`). -/
theorem linearTriple_smallWeight_packing (cols : Row → Finset Col)
    (h3 : ∀ T : Row, (cols T).card = 3)
    (hlin : ∀ T₁ T₂ : Row, T₁ ≠ T₂ → (cols T₁ ∩ cols T₂).card ≤ 1)
    (y : Row → ℝ) (hy_nn : ∀ T, 0 ≤ y T)
    (hy_load : ∀ e : Col, colLoad cols y e ≤ 1)
    (hy_small : ∀ T, y T ≤ (1 / 10 ^ 32 : ℝ)) :
    ∃ P : Finset Row,
      (∀ T ∈ P, 0 < y T) ∧
      (∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (cols T₁) (cols T₂)) ∧
      (99 / 100 : ℝ) * (∑ T : Row, y T) ≤ (P.card : ℝ) := by
  have hy_cap : ∀ T, y T ≤ (1 / 10 ^ 24 : ℝ) * (999 / 1000 : ℝ) ^ (2 * 5000) := fun T => by
    rw [show 2 * 5000 = 10000 by decide]
    exact (hy_small T).trans nibble_weight_cap_5000
  obtain ⟨P, hP_pos, hP_disj, hP_card⟩ :=
    linearTriple_nibble_rounds cols h3 hlin 5000 y hy_nn hy_cap hy_load
  have hY_nn : 0 ≤ ∑ T : Row, y T := Finset.sum_nonneg fun T _ => hy_nn T
  have hratio := nibble_ratio_5000_ge
  refine ⟨P, hP_pos, hP_disj, le_trans ?_ hP_card⟩
  exact mul_le_mul_of_nonneg_right hratio hY_nn

end LinearTripleNibble

/-! ## Section 3: Randomized Padded Interval Block Partition -/

section PaddedIntervalPartition

/-- Number of marked pairs in `Bset` contained in the closed position interval `[l, r]`. -/
def intervalCount {n : ℕ} (Bset : Finset (Fin n × Fin n)) (l r : ℕ) : ℕ :=
  (Bset.filter fun p => l ≤ p.1.1 ∧ p.2.1 ≤ r).card

/-- A marked pair `p` is dense at level `a` if some closed interval `[l, r]` (`r < n`) containing
`p` has at least `a * (r - l + 1)^2` pairs from `Bset`. -/
def IsDensePair {n : ℕ} (Bset : Finset (Fin n × Fin n)) (a : ℝ) (p : Fin n × Fin n) : Prop :=
  ∃ l r : ℕ, l ≤ p.1.1 ∧ p.2.1 ≤ r ∧ r < n ∧
    a * ((r - l + 1 : ℕ) : ℝ) ^ 2 ≤ (intervalCount Bset l r : ℝ)

/-- A pair `p` crosses a block partition `blocks` if its two endpoints lie in different blocks. -/
def IsCrossing {n : ℕ} (blocks : Finset (Finset (Fin n))) (p : Fin n × Fin n) : Prop :=
  ∀ P ∈ blocks, ¬ (p.1 ∈ P ∧ p.2 ∈ P)

/-- A finite family `blocks` is a consecutive-interval partition of `Fin n`. -/
def IsIntervalPartition (n : ℕ) (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ P ∈ blocks, P.Nonempty) ∧
  (blocks : Set (Finset (Fin n))).PairwiseDisjoint id ∧
  blocks.biUnion id = Finset.univ ∧
  ∀ P ∈ blocks, ∀ x ∈ P, ∀ y ∈ P, ∀ z : Fin n, x ≤ z → z ≤ y → z ∈ P

/-- Length (number of positions) of a closed interval `(l, r)` on `Fin n`. -/
private def intLen {n : ℕ} (J : Fin n × Fin n) : ℕ := J.2.1 - J.1.1 + 1

/-- Lower integer endpoint of the `L`-pad of interval `J`. -/
private def padLo {n : ℕ} (L : ℕ) (J : Fin n × Fin n) : ℤ :=
  (J.1.1 : ℤ) - (L : ℤ) * (intLen J : ℤ)

/-- Upper integer endpoint of the `L`-pad of interval `J`. -/
private def padHi {n : ℕ} (L : ℕ) (J : Fin n × Fin n) : ℤ :=
  (J.2.1 : ℤ) + (L : ℤ) * (intLen J : ℤ)

/-- Disjointness of two integer `L`-pads. -/
private def padsDisjoint {n : ℕ} (L : ℕ) (J₁ J₂ : Fin n × Fin n) : Prop :=
  padHi L J₁ < padLo L J₂ ∨ padHi L J₂ < padLo L J₁

/-- Greedy core selection along a list of intervals: keep `J` iff its `L`-pad is disjoint from
every previously kept core's `L`-pad. -/
private noncomputable def selectCoresAux {n : ℕ} (L : ℕ) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → List (Fin n × Fin n)
  | [], acc => acc
  | J :: rest, acc =>
      if ∀ C ∈ acc, padsDisjoint L J C then
        selectCoresAux L rest (acc ++ [J])
      else
        selectCoresAux L rest acc

private lemma selectCoresAux_mem_imp {n : ℕ} (L : ℕ) (l acc : List (Fin n × Fin n)) :
    ∀ C ∈ selectCoresAux L l acc, C ∈ acc ∨ C ∈ l := by
  induction l generalizing acc with
  | nil => intro C hC; exact Or.inl hC
  | cons J rest ih =>
    intro C hC
    dsimp only [selectCoresAux] at hC
    split_ifs at hC with hdisj
    · rcases ih (acc ++ [J]) C hC with h1 | h2
      · rcases List.mem_append.mp h1 with hacc | hJ
        · exact Or.inl hacc
        · rw [List.mem_singleton.mp hJ]; exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · rcases ih acc C hC with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h2)

private lemma selectCoresAux_prefix {n : ℕ} (L : ℕ) (l acc : List (Fin n × Fin n)) :
    ∀ C ∈ acc, C ∈ selectCoresAux L l acc := by
  induction l generalizing acc with
  | nil => intro C hC; exact hC
  | cons J rest ih =>
    intro C hC
    dsimp only [selectCoresAux]
    split_ifs
    · exact ih (acc ++ [J]) C (List.mem_append_left [J] hC)
    · exact ih acc C hC

private lemma selectCoresAux_pairwise_disj {n : ℕ} (L : ℕ) (l acc : List (Fin n × Fin n))
    (hacc : acc.Pairwise (padsDisjoint L)) :
    (selectCoresAux L l acc).Pairwise (padsDisjoint L) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons J rest ih =>
    dsimp only [selectCoresAux]
    split_ifs with hdisj
    · apply ih
      rw [List.pairwise_append]
      refine ⟨hacc, List.pairwise_singleton _ _, fun C hC _ hJ => ?_⟩
      rw [List.mem_singleton.mp hJ]
      exact (hdisj C hC).symm
    · exact ih acc hacc

private lemma selectCoresAux_pairwise_len {n : ℕ} (L : ℕ) (l acc : List (Fin n × Fin n))
    (hacc : acc.Pairwise (fun a b => intLen b ≤ intLen a))
    (hl : l.Pairwise (fun a b => intLen b ≤ intLen a))
    (hcross : ∀ a ∈ acc, ∀ b ∈ l, intLen b ≤ intLen a) :
    (selectCoresAux L l acc).Pairwise (fun a b => intLen b ≤ intLen a) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons J rest ih =>
    obtain ⟨hJrest, hrest⟩ := List.pairwise_cons.mp hl
    dsimp only [selectCoresAux]
    split_ifs with hdisj
    · apply ih
      · rw [List.pairwise_append]
        refine ⟨hacc, List.pairwise_singleton _ _, fun C hC _ hJ => ?_⟩
        rw [List.mem_singleton.mp hJ]
        exact hcross C hC J (List.mem_cons_self ..)
      · exact hrest
      · intro a ha b hb
        rcases List.mem_append.mp ha with h1 | h2
        · exact hcross a h1 b (List.mem_cons_of_mem _ hb)
        · rw [List.mem_singleton.mp h2]; exact hJrest b hb
    · exact ih acc hacc hrest (fun a ha b hb => hcross a ha b (List.mem_cons_of_mem _ hb))

private lemma selectCoresAux_covers {n : ℕ} (L : ℕ) (l acc : List (Fin n × Fin n))
    (hl : l.Pairwise (fun a b => intLen b ≤ intLen a))
    (hcross : ∀ a ∈ acc, ∀ b ∈ l, intLen b ≤ intLen a)
    (hJle : ∀ J ∈ l, J.1.1 ≤ J.2.1) :
    ∀ J ∈ l, ∃ C ∈ selectCoresAux L l acc, intLen J ≤ intLen C ∧ ¬ padsDisjoint L J C := by
  induction l generalizing acc with
  | nil => intro J hJ; exact (List.not_mem_nil hJ).elim
  | cons H rest ih =>
    obtain ⟨hHrest, hrest⟩ := List.pairwise_cons.mp hl
    have hrest_le : ∀ J ∈ rest, J.1.1 ≤ J.2.1 := fun J hJ => hJle J (List.mem_cons_of_mem _ hJ)
    intro J hJ
    dsimp only [selectCoresAux]
    rcases List.mem_cons.mp hJ with rfl | hJrest
    · split_ifs with hdisj
      · refine ⟨J, selectCoresAux_prefix L rest (acc ++ [J]) J (List.mem_append_right _ (List.mem_singleton_self _)),
          le_rfl, ?_⟩
        intro hd
        have hle := hJle J (List.mem_cons_self ..)
        have hLnn : (0 : ℤ) ≤ (L : ℤ) * (intLen J : ℤ) := by positivity
        dsimp only [padsDisjoint, padLo, padHi] at hd
        rcases hd with h | h <;> omega
      · push Not at hdisj
        obtain ⟨C, hCacc, hnd⟩ := hdisj
        exact ⟨C, selectCoresAux_prefix L rest acc C hCacc,
          hcross C hCacc J (List.mem_cons_self ..), hnd⟩
    · split_ifs with hdisj
      · exact ih (acc ++ [H]) hrest (fun a ha b hb => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact hcross a h1 b (List.mem_cons_of_mem _ hb)
          · rw [List.mem_singleton.mp h2]; exact hHrest b hb) hrest_le J hJrest
      · exact ih acc hrest (fun a ha b hb => hcross a ha b (List.mem_cons_of_mem _ hb)) hrest_le J hJrest

/-- Count of integers in a half-open integer interval `[A, B)` is at most `(B - A).toNat`. -/
private lemma card_fin_in_int_Ico {M : ℕ} (A B : ℤ) (base : ℤ) :
    (Finset.univ.filter fun k : Fin M => A ≤ base + (k.1 : ℤ) ∧ base + (k.1 : ℤ) < B).card ≤
      (B - A).toNat := by
  let S := Finset.univ.filter fun k : Fin M => A ≤ base + (k.1 : ℤ) ∧ base + (k.1 : ℤ) < B
  let f : Fin M → ℕ := fun k => (base + (k.1 : ℤ) - A).toNat
  have hinj : Set.InjOn f S := by
    intro k₁ hk1 k₂ hk2 hEq
    have h1 := (Finset.mem_filter.mp hk1).2.1
    have h2 := (Finset.mem_filter.mp hk2).2.1
    have hZ : ((f k₁ : ℕ) : ℤ) = ((f k₂ : ℕ) : ℤ) := congrArg Nat.cast hEq
    dsimp only [f] at hZ
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hZ
    exact Fin.ext (by omega)
  have hsub : S.image f ⊆ Finset.range (B - A).toNat := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_range]
    dsimp only [f]
    omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (B - A).toNat).card := Finset.card_le_card hsub
    _ = (B - A).toNat := Finset.card_range _

/-- Packing of integer points pairwise separated by `step > 0` inside `[lo, hi]`:
if a nonempty set `S` of points lies in `[lo, hi]` with pairwise distance `≥ step`, then
`(|S| - 1) * step ≤ hi - lo`. -/
private lemma separated_int_card_bound {ι : Type*} (S : Finset ι) (hSne : S.Nonempty) (x : ι → ℤ)
    {lo hi step : ℤ} (hstep : 0 < step)
    (hbounds : ∀ i ∈ S, lo ≤ x i ∧ x i ≤ hi)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → step ≤ x j - x i ∨ step ≤ x i - x j) :
    ((S.card : ℤ) - 1) * step ≤ hi - lo := by
  have hinj : Set.InjOn x S := by
    intro i hi j hj hEq
    by_contra hne
    rcases hsep i hi j hj hne with h | h <;> linarith
  let img : Finset ℤ := S.image x
  have himg_card : img.card = S.card := Finset.card_image_of_injOn hinj
  let e : Fin S.card ↪o ℤ := img.orderEmbOfFin himg_card
  have he_mem : ∀ k : Fin S.card, e k ∈ img := fun k => Finset.orderEmbOfFin_mem img himg_card k
  have he_bounds : ∀ k : Fin S.card, lo ≤ e k ∧ e k ≤ hi := by
    intro k
    obtain ⟨i, hiS, hxi⟩ := Finset.mem_image.mp (he_mem k)
    rw [← hxi]; exact hbounds i hiS
  have he_step : ∀ k₁ k₂ : Fin S.card, k₁ < k₂ → step ≤ e k₂ - e k₁ := by
    intro k₁ k₂ hlt
    obtain ⟨i₁, hi₁, h1⟩ := Finset.mem_image.mp (he_mem k₁)
    obtain ⟨i₂, hi₂, h2⟩ := Finset.mem_image.mp (he_mem k₂)
    have hlt_val : e k₁ < e k₂ := e.strictMono hlt
    have hne : i₁ ≠ i₂ := fun h => ne_of_lt hlt_val (h1.symm.trans (h ▸ h2))
    rcases hsep i₁ hi₁ i₂ hi₂ hne with h | h <;> rw [h1, h2] at h <;> linarith
  have hind : ∀ m : ℕ, (hm : m < S.card) → e ⟨0, Finset.card_pos.mpr hSne⟩ + (m : ℤ) * step ≤ e ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < S.card := by omega
      have h1 := ih hm'
      have h2 := he_step ⟨m, hm'⟩ ⟨m + 1, hm⟩ (by simp [Fin.lt_def])
      push_cast
      linarith
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hlast := hind (S.card - 1) (by omega)
  have hb0 := (he_bounds ⟨0, hpos⟩).1
  have hbl := (he_bounds ⟨S.card - 1, by omega⟩).2
  have hcast : ((S.card - 1 : ℕ) : ℤ) = (S.card : ℤ) - 1 := by omega
  rw [hcast] at hlast
  linarith

/-- Sum of squares of nonnegative reals is bounded by the square of their sum. -/
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Geometric sum bound `∑ k ∈ range N, (1 / 2 : ℝ) ^ k ≤ 2`. -/
private lemma geom_sum_half_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have hid : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hid N]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Marginal coordinate count in a finite dependent product of `Fin (M i)`. -/
private lemma pi_fin_coord_card {m : ℕ} (M : Fin m → ℕ) (hM : ∀ i, 0 < M i)
    (i : Fin m) (P : Fin (M i) → Prop) :
    ((Finset.univ.filter fun ω : (∀ j : Fin m, Fin (M j)) => P (ω i)).card : ℝ) =
      (Fintype.card (∀ j : Fin m, Fin (M j)) : ℝ) *
        (((Finset.univ.filter fun off : Fin (M i) => P off).card : ℝ) / (M i : ℝ)) := by
  let Ω := ∀ j : Fin m, Fin (M j)
  let Rest := ∀ j : {j : Fin m // j ≠ i}, Fin (M j.1)
  let eqv : Ω ≃ Fin (M i) × Rest :=
    { toFun := fun ω => (ω i, fun j => ω j.1)
      invFun := fun ⟨v, g⟩ j => if h : j = i then h ▸ v else g ⟨j, h⟩
      left_inv := fun ω => by funext j; dsimp only; split_ifs with h; subst h; rfl; rfl
      right_inv := fun ⟨v, g⟩ => by
        apply Prod.ext
        · simp
        · funext j
          have hne : j.1 ≠ i := j.2
          simp [hne] }
  have hcard_Ω : Fintype.card Ω = M i * Fintype.card Rest := by
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin]
  have hcard_filt : (Finset.univ.filter fun ω : Ω => P (ω i)).card =
      (Finset.univ.filter fun off : Fin (M i) => P off).card * Fintype.card Rest := by
    rw [← Finset.card_univ (α := Rest), ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => eqv ω)
      (fun ω hω => Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eqv.injective h)
      (fun ⟨v, g⟩ hvg => ⟨eqv.symm (v, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hv := (Finset.mem_filter.mp (Finset.mem_product.mp hvg).1).2
        simpa [eqv] using hv⟩, eqv.apply_symm_apply _⟩)
  have hpos_den : (0 : ℝ) < (M i : ℝ) := by exact_mod_cast hM i
  rw [hcard_filt, hcard_Ω, Nat.cast_mul, Nat.cast_mul]
  field_simp [ne_of_gt hpos_den]

/-- Ownership-induced interval blocks from a sequence of cores `C : Fin m → Fin n × Fin n`
and expansion offsets `ω : ∀ i, Fin (L * intLen (C i))`. -/
private noncomputable def coreOwner {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) (x : Fin n) : Option (Fin m) :=
  let inExp (i : Fin m) : Prop :=
    let r : ℤ := 4 * (L : ℤ) * (intLen (C i) : ℤ) + ((ω i).1 : ℤ)
    ((C i).1.1 : ℤ) - r ≤ (x.1 : ℤ) ∧ (x.1 : ℤ) ≤ ((C i).2.1 : ℤ) + r
  if h : (Finset.univ.filter inExp).Nonempty then
    some ((Finset.univ.filter inExp).min' h)
  else none

private lemma coreOwner_eq_some {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) (x : Fin n) (i : Fin m) :
    coreOwner C ω x = some i ↔
      (((C i).1.1 : ℤ) - (4 * (L : ℤ) * (intLen (C i) : ℤ) + ((ω i).1 : ℤ)) ≤ (x.1 : ℤ) ∧
        (x.1 : ℤ) ≤ ((C i).2.1 : ℤ) + (4 * (L : ℤ) * (intLen (C i) : ℤ) + ((ω i).1 : ℤ))) ∧
      ∀ j : Fin m, j < i →
        ¬ (((C j).1.1 : ℤ) - (4 * (L : ℤ) * (intLen (C j) : ℤ) + ((ω j).1 : ℤ)) ≤ (x.1 : ℤ) ∧
          (x.1 : ℤ) ≤ ((C j).2.1 : ℤ) + (4 * (L : ℤ) * (intLen (C j) : ℤ) + ((ω j).1 : ℤ))) := by
  let inExp (k : Fin m) : Prop :=
    let r : ℤ := 4 * (L : ℤ) * (intLen (C k) : ℤ) + ((ω k).1 : ℤ)
    ((C k).1.1 : ℤ) - r ≤ (x.1 : ℤ) ∧ (x.1 : ℤ) ≤ ((C k).2.1 : ℤ) + r
  let S := Finset.univ.filter inExp
  change (if h : S.Nonempty then some (S.min' h) else none) = some i ↔
    inExp i ∧ ∀ j : Fin m, j < i → ¬ inExp j
  split_ifs with hne
  · simp only [Option.some.injEq]
    constructor
    · intro hEq
      subst hEq
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hne)).2, fun j hj hjin => ?_⟩
      exact not_lt_of_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjin⟩)) hj
    · rintro ⟨hi, hmin⟩
      apply le_antisymm
      · exact Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      · by_contra hlt
        push Not at hlt
        exact hmin _ hlt (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  · constructor
    · intro h; cases h
    · rintro ⟨hi, _⟩
      exact (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim

private noncomputable def coreSameAdj {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) (k : ℕ) (hk : k + 1 < n) : Prop :=
  (coreOwner C ω ⟨k, by omega⟩).isSome ∧
    coreOwner C ω ⟨k, by omega⟩ = coreOwner C ω ⟨k + 1, hk⟩

private noncomputable def coreBlkId {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) (x : Fin n) : ℕ :=
  ((Finset.range x.1).filter fun k => ∃ hk : k + 1 < n, ¬ coreSameAdj C ω k hk).card

private noncomputable def coreBlocks {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) : Finset (Finset (Fin n)) :=
  (Finset.univ.image (coreBlkId C ω)).image fun c => Finset.univ.filter fun x => coreBlkId C ω x = c

private lemma coreBlkId_mono {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) {x y : Fin n} (hxy : x ≤ y) :
    coreBlkId C ω x ≤ coreBlkId C ω y :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hxy))

private lemma coreBlkId_succ_eq {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) (k : ℕ) (hk : k + 1 < n) :
    coreBlkId C ω ⟨k, by omega⟩ = coreBlkId C ω ⟨k + 1, hk⟩ ↔ coreSameAdj C ω k hk := by
  dsimp only [coreBlkId]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hk_not : k ∉ (Finset.range k).filter fun j => ∃ hj : j + 1 < n, ¬ coreSameAdj C ω j hj := by
    simp
  split_ifs with hcut
  · rw [Finset.card_insert_of_notMem hk_not]
    constructor
    · intro h; omega
    · intro hs; rcases hcut with ⟨_, hns⟩; exact (hns hs).elim
  · push Not at hcut
    exact ⟨fun _ => hcut hk, fun _ => rfl⟩

private lemma coreBlocks_isIntervalPartition {n m L : ℕ} (C : Fin m → Fin n × Fin n)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) :
    IsIntervalPartition n (coreBlocks C ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  · intro P₁ hP1 P₂ hP2 hne
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hP1
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hP2
    have hcne : c₁ ≠ c₂ := fun h => hne (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hcne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
    refine ⟨Finset.univ.filter fun y => coreBlkId C ω y = coreBlkId C ω x, ?_,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact Finset.mem_image.mpr ⟨coreBlkId C ω x, Finset.mem_image_of_mem _ (Finset.mem_univ x), rfl⟩
  · intro P hP x hx y hy z hxz hzy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hP
    have hcx : coreBlkId C ω x = c := (Finset.mem_filter.mp hx).2
    have hcy : coreBlkId C ω y = c := (Finset.mem_filter.mp hy).2
    have h1 : c ≤ coreBlkId C ω z := hcx ▸ coreBlkId_mono C ω hxz
    have h2 : coreBlkId C ω z ≤ c := hcy ▸ coreBlkId_mono C ω hzy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm h2 h1⟩

private lemma coreBlocks_sq_sum_le {n m L : ℕ} (hL : 2 ≤ L) (C : Fin m → Fin n × Fin n)
    (hC_le : ∀ i, (C i).1.1 ≤ (C i).2.1)
    (ω : ∀ i : Fin m, Fin (L * intLen (C i))) :
    (∑ P ∈ (coreBlocks C ω).filter (fun P => 1 < P.card), (P.card : ℝ) ^ 2) ≤
      121 * (L : ℝ) ^ 2 * ∑ i : Fin m, ((intLen (C i) : ℕ) : ℝ) ^ 2 := by
  have hpart := coreBlocks_isIntervalPartition C ω
  have howner_blk : ∀ P ∈ (coreBlocks C ω).filter (fun P => 1 < P.card),
      ∃ i : Fin m, ∀ z ∈ P, coreOwner C ω z = some i := by
    intro P hP
    obtain ⟨hPb, hPgt1⟩ := Finset.mem_filter.mp hP
    have hPne : P.Nonempty := hpart.1 P hPb
    let x₀ := P.min' hPne
    let x₁ := P.max' hPne
    have hx₀P : x₀ ∈ P := Finset.min'_mem P hPne
    have hx₁P : x₁ ∈ P := Finset.max'_mem P hPne
    have hlt : x₀.1 < x₁.1 := by
      by_contra hge
      have hle : P.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
        have hu1 := Finset.min'_le P u hu
        have hu2 := Finset.le_max' P u hu
        have hv1 := Finset.min'_le P v hv
        have hv2 := Finset.le_max' P v hv
        exact Fin.ext (by omega)
      omega
    have hk0 : x₀.1 + 1 < n := by omega
    have hx₀1P : (⟨x₀.1 + 1, hk0⟩ : Fin n) ∈ P :=
      hpart.2.2.2 P hPb x₀ hx₀P x₁ hx₁P ⟨x₀.1 + 1, hk0⟩
        (by simp [Fin.le_def]) (by simp [Fin.le_def]; omega)
    obtain ⟨c, _, hPeq⟩ := Finset.mem_image.mp hPb
    have hsame0 : coreSameAdj C ω x₀.1 hk0 := by
      rw [← coreBlkId_succ_eq C ω x₀.1 hk0]
      have hx₀P' := hx₀P; rw [← hPeq] at hx₀P'
      have hx₀1P' := hx₀1P; rw [← hPeq] at hx₀1P'
      exact (Finset.mem_filter.mp hx₀P').2.trans (Finset.mem_filter.mp hx₀1P').2.symm
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsame0.1
    refine ⟨i, fun z hz => ?_⟩
    have hz0 : x₀.1 ≤ z.1 := Finset.min'_le P z hz
    have hz1 : z.1 ≤ x₁.1 := Finset.le_max' P z hz
    have hind : ∀ d : ℕ, (hd : x₀.1 + d ≤ x₁.1) → coreOwner C ω ⟨x₀.1 + d, by omega⟩ = some i := by
      intro d
      induction d with
      | zero => intro _; simpa using hi
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hkd : x₀.1 + d + 1 < n := by omega
        have hm1 : (⟨x₀.1 + d, by omega⟩ : Fin n) ∈ P :=
          hpart.2.2.2 P hPb x₀ hx₀P x₁ hx₁P _ (by simp [Fin.le_def]) (by simp [Fin.le_def]; omega)
        have hm2 : (⟨x₀.1 + d + 1, hkd⟩ : Fin n) ∈ P :=
          hpart.2.2.2 P hPb x₀ hx₀P x₁ hx₁P _ (by simp [Fin.le_def]; omega) (by simp [Fin.le_def]; omega)
        have hsame : coreSameAdj C ω (x₀.1 + d) hkd := by
          rw [← coreBlkId_succ_eq C ω (x₀.1 + d) hkd]
          have h1 : coreBlkId C ω ⟨x₀.1 + d, by omega⟩ = c :=
            (Finset.mem_filter.mp (show (⟨x₀.1 + d, by omega⟩ : Fin n) ∈
              Finset.univ.filter (fun x => coreBlkId C ω x = c) by rw [hPeq]; exact hm1)).2
          have h2 : coreBlkId C ω ⟨x₀.1 + d + 1, hkd⟩ = c :=
            (Finset.mem_filter.mp (show (⟨x₀.1 + d + 1, hkd⟩ : Fin n) ∈
              Finset.univ.filter (fun x => coreBlkId C ω x = c) by rw [hPeq]; exact hm2)).2
          exact h1.trans h2.symm
        have hfin : (⟨x₀.1 + (d + 1), by omega⟩ : Fin n) = ⟨x₀.1 + d + 1, hkd⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin, ← hsame.2, hprev]
    have hzeq : z = ⟨x₀.1 + (z.1 - x₀.1), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hzeq]
    exact hind (z.1 - x₀.1) (by omega)
  let NS := (coreBlocks C ω).filter fun P => 1 < P.card
  let ownerOf (i : Fin m) : Finset (Finset (Fin n)) :=
    NS.filter fun P => ∀ z ∈ P, coreOwner C ω z = some i
  have hNS_sub : NS ⊆ Finset.univ.biUnion ownerOf := fun P hP => by
    obtain ⟨i, hi⟩ := howner_blk P hP
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hP, hi⟩⟩
  have hNS_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint ownerOf := by
    intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro P h1 h2
    obtain ⟨x, hx⟩ := hpart.1 P (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have hi := (Finset.mem_filter.mp h1).2 x hx
    have hj := (Finset.mem_filter.mp h2).2 x hx
    exact hne (Option.some.inj (hi.symm.trans hj))
  have hNS_eq : NS = Finset.univ.biUnion ownerOf :=
    Finset.Subset.antisymm hNS_sub (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hper_core : ∀ i : Fin m,
      ∑ P ∈ ownerOf i, (P.card : ℝ) ^ 2 ≤ 121 * (L : ℝ) ^ 2 * ((intLen (C i) : ℕ) : ℝ) ^ 2 := by
    intro i
    let rad : ℤ := 4 * (L : ℤ) * (intLen (C i) : ℤ) + ((ω i).1 : ℤ)
    let ExpSet : Finset (Fin n) := Finset.univ.filter fun x =>
      ((C i).1.1 : ℤ) - rad ≤ (x.1 : ℤ) ∧ (x.1 : ℤ) ≤ ((C i).2.1 : ℤ) + rad
    have hcard_exp : ExpSet.card ≤ 11 * L * intLen (C i) := by
      have hsub : ExpSet ⊆ Finset.univ.filter fun x : Fin n =>
          ((C i).1.1 : ℤ) - rad ≤ (0 : ℤ) + (x.1 : ℤ) ∧
          (0 : ℤ) + (x.1 : ℤ) < ((C i).2.1 : ℤ) + rad + 1 := by
        intro x hx
        have h := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hle1 := (Finset.card_le_card hsub).trans
        (card_fin_in_int_Ico (M := n) (((C i).1.1 : ℤ) - rad) (((C i).2.1 : ℤ) + rad + 1) 0)
      have hrad_le : rad ≤ 5 * (L : ℤ) * (intLen (C i) : ℤ) := by
        dsimp only [rad]
        have hcast : ((ω i).1 : ℤ) ≤ (L : ℤ) * (intLen (C i) : ℤ) := by exact_mod_cast le_of_lt (ω i).isLt
        linarith
      have hci := hC_le i
      have hdiff : (((C i).2.1 : ℤ) + rad + 1 - (((C i).1.1 : ℤ) - rad)).toNat ≤ 11 * L * intLen (C i) := by
        have hs_eq : (intLen (C i) : ℤ) = ((C i).2.1 : ℤ) - ((C i).1.1 : ℤ) + 1 := by
          dsimp only [intLen]; omega
        have hbound : ((C i).2.1 : ℤ) + rad + 1 - (((C i).1.1 : ℤ) - rad) ≤
            (11 * L * intLen (C i) : ℕ) := by
          push_cast
          have h1 : (intLen (C i) : ℤ) ≤ (L : ℤ) * (intLen (C i) : ℤ) := by nlinarith
          linarith
        omega
      exact hle1.trans hdiff
    have hdisj_P : (ownerOf i : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hpart.2.1.subset (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    have hsub_exp : (ownerOf i).biUnion id ⊆ ExpSet := by
      intro x hx
      obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
      have how := (Finset.mem_filter.mp hP).2 x hxP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((coreOwner_eq_some C ω x i).mp how).1⟩
    have hsum_card : ∑ P ∈ ownerOf i, (P.card : ℝ) ≤ (11 * (L : ℝ) * ((intLen (C i) : ℕ) : ℝ)) := by
      have hnat : ∑ P ∈ ownerOf i, P.card ≤ 11 * L * intLen (C i) := by
        calc ∑ P ∈ ownerOf i, P.card = ((ownerOf i).biUnion id).card := (Finset.card_biUnion hdisj_P).symm
          _ ≤ ExpSet.card := Finset.card_le_card hsub_exp
          _ ≤ 11 * L * intLen (C i) := hcard_exp
      exact_mod_cast hnat
    calc ∑ P ∈ ownerOf i, (P.card : ℝ) ^ 2
        ≤ (∑ P ∈ ownerOf i, (P.card : ℝ)) ^ 2 :=
          sum_sq_le_sq_sum (ownerOf i) (fun P => (P.card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      _ ≤ (11 * (L : ℝ) * ((intLen (C i) : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum_card 2
      _ = 121 * (L : ℝ) ^ 2 * ((intLen (C i) : ℕ) : ℝ) ^ 2 := by ring
  calc ∑ P ∈ NS, (P.card : ℝ) ^ 2
      = ∑ i : Fin m, ∑ P ∈ ownerOf i, (P.card : ℝ) ^ 2 := by
        rw [hNS_eq, Finset.sum_biUnion hNS_disj]
    _ ≤ ∑ i : Fin m, 121 * (L : ℝ) ^ 2 * ((intLen (C i) : ℕ) : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hper_core i
    _ = 121 * (L : ℝ) ^ 2 * ∑ i : Fin m, ((intLen (C i) : ℕ) : ℝ) ^ 2 := (Finset.mul_sum ..).symm

/-- Given a sequence of pairwise `L`-pad-disjoint cores `C : Fin m → Fin n × Fin n` sorted by
nonincreasing length that covers every dense interval's `L`-pad by a core of at least its length,
there exists an offset vector `ω` with at most `52 * |Bset| / L` dense crossing pairs. -/
private lemma coreBlocks_dense_crossing_exists {n m L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (Bset : Finset (Fin n × Fin n)) (hB : ∀ p ∈ Bset, p.1.1 < p.2.1)
    (C : Fin m → Fin n × Fin n)
    (hC_le : ∀ i, (C i).1.1 ≤ (C i).2.1)
    (hC_disj : ∀ i j : Fin m, i ≠ j → padsDisjoint L (C i) (C j))
    (hC_len_anti : ∀ i j : Fin m, i ≤ j → intLen (C j) ≤ intLen (C i))
    (hcover_dense : ∀ J : Fin n × Fin n, J.1.1 ≤ J.2.1 →
      a * ((intLen J : ℕ) : ℝ) ^ 2 ≤ (intervalCount Bset J.1.1 J.2.1 : ℝ) →
      ∃ i : Fin m, intLen J ≤ intLen (C i) ∧ ¬ padsDisjoint L J (C i)) :
    ∃ ω : (∀ i : Fin m, Fin (L * intLen (C i))),
      ((Bset.filter fun p => IsDensePair Bset a p ∧ IsCrossing (coreBlocks C ω) p).card : ℝ) ≤
        52 * (Bset.card : ℝ) / (L : ℝ) := by
  have hs_pos : ∀ i : Fin m, 1 ≤ intLen (C i) := fun i => by dsimp only [intLen]; omega
  have hLsi_pos : ∀ i : Fin m, 0 < L * intLen (C i) := fun i => Nat.mul_pos (by omega) (hs_pos i)
  have : Nonempty (∀ i : Fin m, Fin (L * intLen (C i))) := ⟨fun i => ⟨0, hLsi_pos i⟩⟩
  let partCut (J : Fin n × Fin n) (i : Fin m) (off : Fin (L * intLen (C i))) : Prop :=
    let ρ : ℤ := 4 * (L : ℤ) * (intLen (C i) : ℤ) + (off.1 : ℤ)
    (((C i).1.1 : ℤ) - ρ ≤ (J.2.1 : ℤ) ∧ (J.1.1 : ℤ) ≤ ((C i).2.1 : ℤ) + ρ) ∧
    ((J.1.1 : ℤ) < ((C i).1.1 : ℤ) - ρ ∨ ((C i).2.1 : ℤ) + ρ < (J.2.1 : ℤ))
  have hsplit_imp_cut : ∀ (J : Fin n × Fin n), J.1.1 ≤ J.2.1 →
      a * ((intLen J : ℕ) : ℝ) ^ 2 ≤ (intervalCount Bset J.1.1 J.2.1 : ℝ) →
      ∀ (ω : ∀ i : Fin m, Fin (L * intLen (C i))),
      (∃ x y : Fin n, J.1.1 ≤ x.1 ∧ x.1 ≤ y.1 ∧ y.1 ≤ J.2.1 ∧ coreBlkId C ω x ≠ coreBlkId C ω y) →
      ∃ i : Fin m, intLen J ≤ intLen (C i) ∧ partCut J i (ω i) := by
    intro J hJle hJdens ω ⟨x, y, hJx, hxy, hyJ, hblk_ne⟩
    obtain ⟨i₀, hi0_len, hC₀_nd⟩ := hcover_dense J hJle hJdens
    let inExp (i : Fin m) (z : Fin n) : Prop :=
      let ρ : ℤ := 4 * (L : ℤ) * (intLen (C i) : ℤ) + ((ω i).1 : ℤ)
      ((C i).1.1 : ℤ) - ρ ≤ (z.1 : ℤ) ∧ (z.1 : ℤ) ≤ ((C i).2.1 : ℤ) + ρ
    have hcov_i0 : ∀ z : Fin n, J.1.1 ≤ z.1 → z.1 ≤ J.2.1 → inExp i₀ z := by
      intro z hJz1 hJz2
      dsimp only [padsDisjoint, padLo, padHi] at hC₀_nd
      push Not at hC₀_nd
      have hlen_J : (intLen J : ℤ) = (J.2.1 : ℤ) - (J.1.1 : ℤ) + 1 := by dsimp only [intLen]; omega
      have hlen_C : (intLen (C i₀) : ℤ) = ((C i₀).2.1 : ℤ) - ((C i₀).1.1 : ℤ) + 1 := by
        dsimp only [intLen]; have := hC_le i₀; omega
      have hlen_le : (intLen J : ℤ) ≤ (intLen (C i₀) : ℤ) := by exact_mod_cast hi0_len
      have h2L : (2 * (L : ℤ) + 1) * (intLen (C i₀) : ℤ) ≤ 4 * (L : ℤ) * (intLen (C i₀) : ℤ) := by
        have hL2 : (2 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
        have hs0 : (0 : ℤ) ≤ (intLen (C i₀) : ℤ) := by exact_mod_cast Nat.zero_le _
        nlinarith
      have hLnn : (0 : ℤ) ≤ (L : ℤ) := by positivity
      have hLmul : (L : ℤ) * (intLen J : ℤ) ≤ (L : ℤ) * (intLen (C i₀) : ℤ) :=
        mul_le_mul_of_nonneg_left hlen_le hLnn
      have hw0 : (0 : ℤ) ≤ ((ω i₀).1 : ℤ) := Nat.cast_nonneg _
      dsimp only [inExp]
      constructor <;> linarith
    let Hit : Finset (Fin m) := Finset.univ.filter fun i =>
      ∃ z : Fin n, J.1.1 ≤ z.1 ∧ z.1 ≤ J.2.1 ∧ inExp i z
    have hHit_ne : Hit.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨J.1, le_rfl, hJle, hcov_i0 J.1 le_rfl hJle⟩⟩⟩
    let iStar : Fin m := Hit.min' hHit_ne
    have hiStar_le : iStar ≤ i₀ :=
      Finset.min'_le Hit i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨J.1, le_rfl, hJle, hcov_i0 J.1 le_rfl hJle⟩⟩)
    have hiStar_len : intLen J ≤ intLen (C iStar) := le_trans hi0_len (hC_len_anti iStar i₀ hiStar_le)
    have hiStar_hit : ∃ z : Fin n, J.1.1 ≤ z.1 ∧ z.1 ≤ J.2.1 ∧ inExp iStar z :=
      (Finset.mem_filter.mp (Finset.min'_mem Hit hHit_ne)).2
    have hno_earlier : ∀ j : Fin m, j < iStar → ∀ z : Fin n, J.1.1 ≤ z.1 → z.1 ≤ J.2.1 → ¬ inExp j z := by
      intro j hj z hz1 hz2 hzin
      have hle := Finset.min'_le Hit j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz1, hz2, hzin⟩⟩)
      exact not_lt_of_ge hle hj
    set ρStar : ℤ := 4 * (L : ℤ) * (intLen (C iStar) : ℤ) + ((ω iStar).1 : ℤ)
    by_cases hall : (J.1.1 : ℤ) < ((C iStar).1.1 : ℤ) - ρStar ∨
        ((C iStar).2.1 : ℤ) + ρStar < (J.2.1 : ℤ)
    · obtain ⟨z, hz1, hz2, hzin⟩ := hiStar_hit
      dsimp only [inExp] at hzin
      exact ⟨iStar, hiStar_len, ⟨by omega, by omega⟩, hall⟩
    · exfalso
      push Not at hall
      have hown_const : ∀ z : Fin n, J.1.1 ≤ z.1 → z.1 ≤ J.2.1 → coreOwner C ω z = some iStar := by
        intro z hz1 hz2
        rw [coreOwner_eq_some]
        exact ⟨⟨by omega, by omega⟩, fun j hj => hno_earlier j hj z hz1 hz2⟩
      have hblk_const : ∀ d : ℕ, (hd : x.1 + d ≤ y.1) → coreBlkId C ω ⟨x.1 + d, by omega⟩ = coreBlkId C ω x := by
        intro d
        induction d with
        | zero => intro _; congr 1
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hkd : x.1 + d + 1 < n := by omega
          have h1 := hown_const ⟨x.1 + d, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have h2 := hown_const ⟨x.1 + d + 1, hkd⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hsame : coreSameAdj C ω (x.1 + d) hkd := ⟨by simp [h1], h1.trans h2.symm⟩
          have heq := (coreBlkId_succ_eq C ω (x.1 + d) hkd).mpr hsame
          have hfin : (⟨x.1 + (d + 1), by omega⟩ : Fin n) = ⟨x.1 + d + 1, hkd⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact heq.symm.trans hprev
      have hy_eq : y = ⟨x.1 + (y.1 - x.1), by omega⟩ := Fin.ext (by dsimp only; omega)
      exact hblk_ne (by rw [hy_eq]; exact (hblk_const (y.1 - x.1) (by omega)).symm)
  have hcut_card : ∀ (J : Fin n × Fin n), J.1.1 ≤ J.2.1 → ∀ i : Fin m,
      (Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card ≤ 2 * intLen J := by
    intro J hJle i
    let S1 := Finset.univ.filter fun off : Fin (L * intLen (C i)) =>
      ((C i).1.1 : ℤ) - (J.2.1 : ℤ) ≤ 4 * (L : ℤ) * (intLen (C i) : ℤ) + (off.1 : ℤ) ∧
      4 * (L : ℤ) * (intLen (C i) : ℤ) + (off.1 : ℤ) < ((C i).1.1 : ℤ) - (J.1.1 : ℤ)
    let S2 := Finset.univ.filter fun off : Fin (L * intLen (C i)) =>
      (J.1.1 : ℤ) - ((C i).2.1 : ℤ) ≤ 4 * (L : ℤ) * (intLen (C i) : ℤ) + (off.1 : ℤ) ∧
      4 * (L : ℤ) * (intLen (C i) : ℤ) + (off.1 : ℤ) < (J.2.1 : ℤ) - ((C i).2.1 : ℤ)
    have hsub : (Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off) ⊆ S1 ∪ S2 := by
      intro off hoff
      obtain ⟨⟨h1, h2⟩, h3 | h4⟩ := (Finset.mem_filter.mp hoff).2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
    have hS1 : S1.card ≤ intLen J := by
      have h1 := card_fin_in_int_Ico (M := L * intLen (C i))
        (((C i).1.1 : ℤ) - (J.2.1 : ℤ)) (((C i).1.1 : ℤ) - (J.1.1 : ℤ)) (4 * (L : ℤ) * (intLen (C i) : ℤ))
      have h2 : (((C i).1.1 : ℤ) - (J.1.1 : ℤ) - (((C i).1.1 : ℤ) - (J.2.1 : ℤ))).toNat ≤ intLen J := by
        dsimp only [intLen]; omega
      exact h1.trans h2
    have hS2 : S2.card ≤ intLen J := by
      have h1 := card_fin_in_int_Ico (M := L * intLen (C i))
        ((J.1.1 : ℤ) - ((C i).2.1 : ℤ)) ((J.2.1 : ℤ) - ((C i).2.1 : ℤ)) (4 * (L : ℤ) * (intLen (C i) : ℤ))
      have h2 : ((J.2.1 : ℤ) - ((C i).2.1 : ℤ) - ((J.1.1 : ℤ) - ((C i).2.1 : ℤ))).toNat ≤ intLen J := by
        dsimp only [intLen]; omega
      exact h1.trans h2
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (by omega))
  have hscale_card : ∀ (J : Fin n × Fin n), J.1.1 ≤ J.2.1 → ∀ (k : ℕ),
      let u : ℕ := 2 ^ k * intLen J
      (Finset.univ.filter fun i : Fin m =>
        u ≤ intLen (C i) ∧ intLen (C i) < 2 * u ∧ ∃ off : Fin (L * intLen (C i)), partCut J i off).card ≤ 13 := by
    intro J hJle k u
    let S := Finset.univ.filter fun i : Fin m =>
      u ≤ intLen (C i) ∧ intLen (C i) < 2 * u ∧ ∃ off : Fin (L * intLen (C i)), partCut J i off
    change S.card ≤ 13
    by_cases hSne : S.Nonempty
    · have hu_pos : 0 < u := Nat.mul_pos (pow_pos (by omega) k) (by dsimp only [intLen]; omega)
      have hstep_pos : (0 : ℤ) < (2 * (L : ℤ) + 1) * (u : ℤ) := by positivity
      have hbounds : ∀ i ∈ S,
          (J.1.1 : ℤ) - (10 * (L : ℤ) + 2) * (u : ℤ) ≤ ((C i).1.1 : ℤ) ∧
          ((C i).1.1 : ℤ) ≤ (J.2.1 : ℤ) + 10 * (L : ℤ) * (u : ℤ) := by
        intro i hi
        obtain ⟨hsu, hs2u, off, ⟨h1, h2⟩, _⟩ := (Finset.mem_filter.mp hi).2
        have hrho_le : 4 * (L : ℤ) * (intLen (C i) : ℤ) + (off.1 : ℤ) ≤ 10 * (L : ℤ) * (u : ℤ) := by
          have hoff_lt : (off.1 : ℤ) < (L : ℤ) * (intLen (C i) : ℤ) := by exact_mod_cast off.isLt
          have hsu_z : (intLen (C i) : ℤ) ≤ 2 * (u : ℤ) := by exact_mod_cast le_of_lt hs2u
          have hL_nn : (0 : ℤ) ≤ (L : ℤ) := by positivity
          nlinarith
        have hci_eq : ((C i).2.1 : ℤ) = ((C i).1.1 : ℤ) + (intLen (C i) : ℤ) - 1 := by
          dsimp only [intLen]; have := hC_le i; omega
        have hs2u_z : (intLen (C i) : ℤ) ≤ 2 * (u : ℤ) := by exact_mod_cast le_of_lt hs2u
        constructor <;> linarith
      have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          (2 * (L : ℤ) + 1) * (u : ℤ) ≤ ((C j).1.1 : ℤ) - ((C i).1.1 : ℤ) ∨
          (2 * (L : ℤ) + 1) * (u : ℤ) ≤ ((C i).1.1 : ℤ) - ((C j).1.1 : ℤ) := by
        intro i hi j hj hne
        have hsi : (u : ℤ) ≤ (intLen (C i) : ℤ) := by exact_mod_cast (Finset.mem_filter.mp hi).2.1
        have hsj : (u : ℤ) ≤ (intLen (C j) : ℤ) := by exact_mod_cast (Finset.mem_filter.mp hj).2.1
        have hci_eq : ((C i).2.1 : ℤ) = ((C i).1.1 : ℤ) + (intLen (C i) : ℤ) - 1 := by
          dsimp only [intLen]; have := hC_le i; omega
        have hcj_eq : ((C j).2.1 : ℤ) = ((C j).1.1 : ℤ) + (intLen (C j) : ℤ) - 1 := by
          dsimp only [intLen]; have := hC_le j; omega
        have hL_nn : (0 : ℤ) ≤ (L : ℤ) := by positivity
        rcases hC_disj i j hne with h | h
        · left
          dsimp only [padHi, padLo] at h
          have : (L : ℤ) * (u : ℤ) ≤ (L : ℤ) * (intLen (C i) : ℤ) := mul_le_mul_of_nonneg_left hsi hL_nn
          have : (L : ℤ) * (u : ℤ) ≤ (L : ℤ) * (intLen (C j) : ℤ) := mul_le_mul_of_nonneg_left hsj hL_nn
          linarith
        · right
          dsimp only [padHi, padLo] at h
          have : (L : ℤ) * (u : ℤ) ≤ (L : ℤ) * (intLen (C i) : ℤ) := mul_le_mul_of_nonneg_left hsi hL_nn
          have : (L : ℤ) * (u : ℤ) ≤ (L : ℤ) * (intLen (C j) : ℤ) := mul_le_mul_of_nonneg_left hsj hL_nn
          linarith
      have hpack := separated_int_card_bound S hSne (fun i => ((C i).1.1 : ℤ)) hstep_pos hbounds hsep
      have hJdiff : (J.2.1 : ℤ) - (J.1.1 : ℤ) ≤ (u : ℤ) := by
        have h1 : intLen J ≤ u := by
          dsimp only [u]
          exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) k)
        have h2 : (J.2.1 : ℤ) - (J.1.1 : ℤ) < (intLen J : ℤ) := by dsimp only [intLen]; omega
        have h3 : (intLen J : ℤ) ≤ (u : ℤ) := by exact_mod_cast h1
        linarith
      have hbound2 : ((S.card : ℤ) - 1) * ((2 * (L : ℤ) + 1) * (u : ℤ)) ≤
          (20 * (L : ℤ) + 3) * (u : ℤ) := by linarith
      have hu_zpos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu_pos
      have hdiv_u : ((S.card : ℤ) - 1) * (2 * (L : ℤ) + 1) ≤ 20 * (L : ℤ) + 3 :=
        le_of_mul_le_mul_right (by linarith) hu_zpos
      have hL2 : (2 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL
      have hScard_le : (S.card : ℤ) ≤ 13 := by nlinarith
      exact_mod_cast hScard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]; omega
  let DensePairs := Bset.filter (IsDensePair Bset a)
  have hper_pair : ∀ p ∈ DensePairs,
      (∑ ω : (∀ i : Fin m, Fin (L * intLen (C i))), if IsCrossing (coreBlocks C ω) p then (1 : ℝ) else 0) ≤
        (Fintype.card (∀ i : Fin m, Fin (L * intLen (C i))) : ℝ) * (52 / (L : ℝ)) := by
    intro p hp
    obtain ⟨hpB, l, r, hlp1, hp2r, hrn, hdens⟩ := Finset.mem_filter.mp hp
    have hplt := hB p hpB
    let J : Fin n × Fin n := (⟨l, by omega⟩, ⟨r, hrn⟩)
    have hJle : J.1.1 ≤ J.2.1 := by dsimp only [J]; omega
    have hcross_sub : (Finset.univ.filter fun ω : (∀ i : Fin m, Fin (L * intLen (C i))) => IsCrossing (coreBlocks C ω) p) ⊆
        (Finset.univ.filter fun i : Fin m => intLen J ≤ intLen (C i)).biUnion
          (fun i => Finset.univ.filter fun ω : (∀ j : Fin m, Fin (L * intLen (C j))) => partCut J i (ω i)) := by
      intro ω hω
      have hcr : IsCrossing (coreBlocks C ω) p := (Finset.mem_filter.mp hω).2
      have hblk_ne : coreBlkId C ω p.1 ≠ coreBlkId C ω p.2 := by
        intro hEq
        let P := Finset.univ.filter fun x => coreBlkId C ω x = coreBlkId C ω p.1
        have hPb : P ∈ coreBlocks C ω :=
          Finset.mem_image.mpr ⟨coreBlkId C ω p.1, Finset.mem_image_of_mem _ (Finset.mem_univ p.1), rfl⟩
        exact hcr P hPb ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq.symm⟩⟩
      obtain ⟨i, hi_len, hi_cut⟩ := hsplit_imp_cut J hJle hdens ω ⟨p.1, p.2, hlp1, le_of_lt hplt, hp2r, hblk_ne⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_len⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_cut⟩⟩
    have hsum_eq : (∑ ω : (∀ i : Fin m, Fin (L * intLen (C i))), if IsCrossing (coreBlocks C ω) p then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun ω : (∀ i : Fin m, Fin (L * intLen (C i))) => IsCrossing (coreBlocks C ω) p).card : ℝ) := by
      simp
    rw [hsum_eq]
    have hunion_le :
        ((Finset.univ.filter fun ω : (∀ i : Fin m, Fin (L * intLen (C i))) => IsCrossing (coreBlocks C ω) p).card : ℝ) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => intLen J ≤ intLen (C i)),
            ((Finset.univ.filter fun ω : (∀ j : Fin m, Fin (L * intLen (C j))) => partCut J i (ω i)).card : ℝ) := by
      have hnat := (Finset.card_le_card hcross_sub).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    let ActI := Finset.univ.filter fun i : Fin m => intLen J ≤ intLen (C i) ∧ ∃ off : Fin (L * intLen (C i)), partCut J i off
    have hAct_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => intLen J ≤ intLen (C i)),
            ((Finset.univ.filter fun ω : (∀ j : Fin m, Fin (L * intLen (C j))) => partCut J i (ω i)).card : ℝ) =
          ∑ i ∈ ActI, ((Finset.univ.filter fun ω : (∀ j : Fin m, Fin (L * intLen (C j))) => partCut J i (ω i)).card : ℝ) := by
      symm
      refine Finset.sum_subset (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩) ?_
      intro i hi hnot
      have hno : ¬ ∃ off : Fin (L * intLen (C i)), partCut J i off := fun hex =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2, hex⟩)
      have hemp : (Finset.univ.filter fun ω : (∀ j : Fin m, Fin (L * intLen (C j))) => partCut J i (ω i)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _ hcut; exact hno ⟨ω i, hcut⟩
      simp [hemp]
    let Band (k : ℕ) : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m =>
        2 ^ k * intLen J ≤ intLen (C i) ∧ intLen (C i) < 2 * (2 ^ k * intLen J) ∧
        ∃ off : Fin (L * intLen (C i)), partCut J i off
    have hAct_sub_bands : ActI ⊆ (Finset.range (n + 1)).biUnion Band := by
      intro i hi
      obtain ⟨hge, hex⟩ := (Finset.mem_filter.mp hi).2
      have hsi_le_n : intLen (C i) ≤ n := by dsimp only [intLen]; have := (C i).2.isLt; omega
      have ht_pos : 0 < intLen J := by dsimp only [intLen]; omega
      let q := intLen (C i) / intLen J
      have hq_pos : 1 ≤ q := Nat.div_pos hge ht_pos
      let k := Nat.log 2 q
      have hk_lo : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
      have hk_hi : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) q
      have hk_lt : k < n + 1 := by
        have hpow_le : 2 ^ k ≤ n := hk_lo.trans ((Nat.div_le_self _ _).trans hsi_le_n)
        have hlt2 : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hex⟩⟩
      · calc 2 ^ k * intLen J ≤ q * intLen J := Nat.mul_le_mul_right _ hk_lo
          _ ≤ intLen (C i) := Nat.div_mul_le_self _ _
      · have hq_succ : intLen (C i) < (q + 1) * intLen J := by
          have := Nat.div_add_mod (intLen (C i)) (intLen J)
          have := Nat.mod_lt (intLen (C i)) ht_pos
          dsimp only [q]
          nlinarith
        have hq_le : q + 1 ≤ 2 * 2 ^ k := by rw [pow_succ'] at hk_hi; omega
        calc intLen (C i) < (q + 1) * intLen J := hq_succ
          _ ≤ (2 * 2 ^ k) * intLen J := Nat.mul_le_mul_right _ hq_le
          _ = 2 * (2 ^ k * intLen J) := by ring
    have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hsum_ratio : ∑ i ∈ ActI,
        (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ)) ≤
          52 / (L : ℝ) := by
      calc ∑ i ∈ ActI, (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ))
          ≤ ∑ i ∈ (Finset.range (n + 1)).biUnion Band,
              (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hAct_sub_bands fun _ _ _ => by positivity
        _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Band k,
              (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ)) :=
            sum_biUnion_le_of_nonneg (Finset.range (n + 1)) Band _ fun _ => by positivity
        _ ≤ ∑ k ∈ Finset.range (n + 1), (26 / (L : ℝ)) * (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hper_i : ∀ i ∈ Band k,
                (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ)) ≤
                  (2 / (L : ℝ)) * (1 / 2 : ℝ) ^ k := by
              intro i hi
              have hnum : ((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) ≤
                  2 * (intLen J : ℝ) := by exact_mod_cast hcut_card J hJle i
              have hden_ge : ((L : ℝ) * ((2 ^ k * intLen J : ℕ) : ℝ)) ≤ ((L * intLen (C i) : ℕ) : ℝ) := by
                have hnat : L * (2 ^ k * intLen J) ≤ L * intLen (C i) :=
                  Nat.mul_le_mul_left L (Finset.mem_filter.mp hi).2.1
                exact_mod_cast hnat
              have hden_pos : (0 : ℝ) < (L : ℝ) * ((2 ^ k * intLen J : ℕ) : ℝ) := by
                have : 0 < intLen J := by dsimp only [intLen]; omega
                positivity
              have h1 := div_le_div₀ (by positivity) hnum hden_pos hden_ge
              have hEq : (2 * (intLen J : ℝ)) / ((L : ℝ) * ((2 ^ k * intLen J : ℕ) : ℝ)) =
                  (2 / (L : ℝ)) * (1 / 2 : ℝ) ^ k := by
                have htpos : (0 : ℝ) < (intLen J : ℝ) := by exact_mod_cast (show 0 < intLen J by dsimp only [intLen]; omega)
                rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
                field_simp [ne_of_gt hL_posR, ne_of_gt htpos]
              linarith
            calc ∑ i ∈ Band k, (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ))
                ≤ ∑ _i ∈ Band k, (2 / (L : ℝ)) * (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hper_i
              _ = ((Band k).card : ℝ) * ((2 / (L : ℝ)) * (1 / 2 : ℝ) ^ k) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (13 : ℝ) * ((2 / (L : ℝ)) * (1 / 2 : ℝ) ^ k) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hscale_card J hJle k) (by positivity)
              _ = (26 / (L : ℝ)) * (1 / 2 : ℝ) ^ k := by ring
        _ = (26 / (L : ℝ)) * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := (Finset.mul_sum ..).symm
        _ ≤ (26 / (L : ℝ)) * 2 := mul_le_mul_of_nonneg_left (geom_sum_half_le_two (n + 1)) (by positivity)
        _ = 52 / (L : ℝ) := by ring
    calc ((Finset.univ.filter fun ω : (∀ i : Fin m, Fin (L * intLen (C i))) => IsCrossing (coreBlocks C ω) p).card : ℝ)
        ≤ ∑ i ∈ ActI, ((Finset.univ.filter fun ω : (∀ j : Fin m, Fin (L * intLen (C j))) => partCut J i (ω i)).card : ℝ) := by
          rw [← hAct_sum]; exact hunion_le
      _ = ∑ i ∈ ActI, (Fintype.card (∀ j : Fin m, Fin (L * intLen (C j))) : ℝ) *
            (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by
            convert pi_fin_coord_card (fun j => L * intLen (C j)) hLsi_pos i (partCut J i)
      _ = (Fintype.card (∀ j : Fin m, Fin (L * intLen (C j))) : ℝ) * ∑ i ∈ ActI,
            (((Finset.univ.filter fun off : Fin (L * intLen (C i)) => partCut J i off).card : ℝ) / ((L * intLen (C i) : ℕ) : ℝ)) :=
          (Finset.mul_sum ..).symm
      _ ≤ (Fintype.card (∀ j : Fin m, Fin (L * intLen (C j))) : ℝ) * (52 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ratio (Nat.cast_nonneg _)
  have havg : ∑ ω : (∀ i : Fin m, Fin (L * intLen (C i))),
      ((Bset.filter fun p => IsDensePair Bset a p ∧ IsCrossing (coreBlocks C ω) p).card : ℝ) ≤
      (Fintype.card (∀ i : Fin m, Fin (L * intLen (C i))) : ℝ) * (52 * (Bset.card : ℝ) / (L : ℝ)) := by
    have hrew : ∀ ω : (∀ i : Fin m, Fin (L * intLen (C i))),
        ((Bset.filter fun p => IsDensePair Bset a p ∧ IsCrossing (coreBlocks C ω) p).card : ℝ) =
        ∑ p ∈ DensePairs, if IsCrossing (coreBlocks C ω) p then (1 : ℝ) else 0 := by
      intro ω
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext p; simp [DensePairs, and_assoc]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    calc ∑ p ∈ DensePairs, ∑ ω : (∀ i : Fin m, Fin (L * intLen (C i))), (if IsCrossing (coreBlocks C ω) p then (1 : ℝ) else 0)
        ≤ ∑ _p ∈ DensePairs, (Fintype.card (∀ i : Fin m, Fin (L * intLen (C i))) : ℝ) * (52 / (L : ℝ)) :=
            Finset.sum_le_sum hper_pair
      _ = (DensePairs.card : ℝ) * ((Fintype.card (∀ i : Fin m, Fin (L * intLen (C i))) : ℝ) * (52 / (L : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Bset.card : ℝ) * ((Fintype.card (∀ i : Fin m, Fin (L * intLen (C i))) : ℝ) * (52 / (L : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le Bset _) (by positivity)
      _ = (Fintype.card (∀ i : Fin m, Fin (L * intLen (C i))) : ℝ) * (52 * (Bset.card : ℝ) / (L : ℝ)) := by ring
  by_contra hno
  push Not at hno
  have hlt : ∑ _ω : (∀ i : Fin m, Fin (L * intLen (C i))), (52 * (Bset.card : ℝ) / (L : ℝ)) <
      ∑ ω : (∀ i : Fin m, Fin (L * intLen (C i))),
        ((Bset.filter fun p => IsDensePair Bset a p ∧ IsCrossing (coreBlocks C ω) p).card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hno ω
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  linarith

/-- **Randomized Padded Interval Block Partition (`padded_interval_partition`):**
Given a finite line `Fin n`, a set `Bset` of strictly ordered marked pairs `(i, j)` (`i < j`), an
integer `L ≥ 2`, and a density threshold `a > 0`, there exists a consecutive-interval partition
`blocks` of `Fin n` satisfying simultaneously:
1. `∑_{P ∈ blocks, |P| > 1} |P|^2 ≤ 121 * L^2 * |Bset| / a`;
2. `#(dense pairs in Bset crossing blocks) ≤ 52 * |Bset| / L`. -/
theorem padded_interval_partition {n : ℕ} (Bset : Finset (Fin n × Fin n))
    (hB : ∀ p ∈ Bset, p.1.1 < p.2.1) {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ blocks : Finset (Finset (Fin n)),
      IsIntervalPartition n blocks ∧
      (∑ P ∈ blocks.filter (fun P => 1 < P.card), (P.card : ℝ) ^ 2) ≤
        121 * (L : ℝ) ^ 2 * (Bset.card : ℝ) / a ∧
      ((Bset.filter fun p => IsDensePair Bset a p ∧ IsCrossing blocks p).card : ℝ) ≤
        52 * (Bset.card : ℝ) / (L : ℝ) := by
  let DenseInts : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun J =>
      J.1.1 ≤ J.2.1 ∧ a * ((intLen J : ℕ) : ℝ) ^ 2 ≤ (intervalCount Bset J.1.1 J.2.1 : ℝ)
  let leInt : (Fin n × Fin n) → (Fin n × Fin n) → Prop := fun x y =>
    intLen y < intLen x ∨
      (intLen y = intLen x ∧ (x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.2.1 ≤ y.2.1)))
  have : Std.Total leInt := ⟨fun x y => by dsimp only [leInt]; omega⟩
  have : Std.Antisymm leInt :=
    ⟨fun x y hxy hyx => by
      dsimp only [leInt] at hxy hyx
      have h1 : x.1.1 = y.1.1 := by omega
      have h2 : x.2.1 = y.2.1 := by omega
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
  have : IsTrans (Fin n × Fin n) leInt :=
    ⟨fun x y z hxy hyz => by dsimp only [leInt] at hxy hyz ⊢; omega⟩
  let ints : List (Fin n × Fin n) := DenseInts.sort leInt
  have hints_mem : ∀ J, J ∈ ints ↔ J ∈ DenseInts := fun J => Finset.mem_sort leInt
  have hints_pw : ints.Pairwise (fun x y => intLen y ≤ intLen x) :=
    (Finset.pairwise_sort DenseInts leInt).imp fun {x y} h => by dsimp only [leInt] at h; omega
  let cores : List (Fin n × Fin n) := selectCoresAux L ints []
  let m : ℕ := cores.length
  let C (i : Fin m) : Fin n × Fin n := cores[i]
  have hC_mem_dense : ∀ i : Fin m, C i ∈ DenseInts := fun i => by
    have h1 := selectCoresAux_mem_imp L ints [] (C i) (List.getElem_mem i.isLt)
    rcases h1 with hnil | hint
    · exact (List.not_mem_nil hnil).elim
    · exact (hints_mem _).mp hint
  have hC_le : ∀ i : Fin m, (C i).1.1 ≤ (C i).2.1 := fun i => (Finset.mem_filter.mp (hC_mem_dense i)).2.1
  have hcores_disj_pw : cores.Pairwise (padsDisjoint L) :=
    selectCoresAux_pairwise_disj L ints [] List.Pairwise.nil
  have hcores_len_pw : cores.Pairwise (fun x y => intLen y ≤ intLen x) :=
    selectCoresAux_pairwise_len L ints [] List.Pairwise.nil hints_pw (fun _ h => (List.not_mem_nil h).elim)
  have hC_disj : ∀ i j : Fin m, i ≠ j → padsDisjoint L (C i) (C j) := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hcores_disj_pw i.1 j.1 i.isLt j.isLt hlt
    · exact (List.pairwise_iff_getElem.mp hcores_disj_pw j.1 i.1 j.isLt i.isLt hgt).symm
  have hC_len_anti : ∀ i j : Fin m, i ≤ j → intLen (C j) ≤ intLen (C i) := by
    intro i j hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hcores_len_pw i.1 j.1 i.isLt j.isLt hlt
  have hcores_sq_sum : ∑ i : Fin m, ((intLen (C i) : ℕ) : ℝ) ^ 2 ≤ (Bset.card : ℝ) / a := by
    let Bcore (i : Fin m) : Finset (Fin n × Fin n) :=
      Bset.filter fun p => (C i).1.1 ≤ p.1.1 ∧ p.2.1 ≤ (C i).2.1
    have hBcore_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Bcore := by
      intro i _ j _ hne
      change Disjoint (Bcore i) (Bcore j)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      have hp_lt := hB p (Finset.mem_filter.mp hp1).1
      have hpd := hC_disj i j hne
      dsimp only [padsDisjoint, padLo, padHi] at hpd
      have hLi : (0 : ℤ) ≤ (L : ℤ) * (intLen (C i) : ℤ) := by positivity
      have hLj : (0 : ℤ) ≤ (L : ℤ) * (intLen (C j) : ℤ) := by positivity
      rcases hpd with h | h <;> omega
    have hsum_B : ∑ i : Fin m, (Bcore i).card ≤ Bset.card := by
      rw [← Finset.card_biUnion hBcore_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
    have hsum_R : a * (∑ i : Fin m, ((intLen (C i) : ℕ) : ℝ) ^ 2) ≤ (Bset.card : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin m, a * ((intLen (C i) : ℕ) : ℝ) ^ 2
          ≤ ∑ i : Fin m, ((Bcore i).card : ℝ) :=
            Finset.sum_le_sum fun i _ => (Finset.mem_filter.mp (hC_mem_dense i)).2.2
        _ = ((∑ i : Fin m, (Bcore i).card : ℕ) : ℝ) := by rw [Nat.cast_sum]
        _ ≤ (Bset.card : ℝ) := by exact_mod_cast hsum_B
    exact (le_div_iff₀ ha).mpr (by linarith)
  have hcover_dense : ∀ J : Fin n × Fin n, J.1.1 ≤ J.2.1 →
      a * ((intLen J : ℕ) : ℝ) ^ 2 ≤ (intervalCount Bset J.1.1 J.2.1 : ℝ) →
      ∃ i : Fin m, intLen J ≤ intLen (C i) ∧ ¬ padsDisjoint L J (C i) := by
    intro J hJle hJdens
    have hJmem : J ∈ DenseInts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJle, hJdens⟩
    obtain ⟨C₀, hC₀_mem, hC₀_len, hC₀_nd⟩ :=
      selectCoresAux_covers L ints [] hints_pw (fun _ h => (List.not_mem_nil h).elim)
        (fun J' hJ' => (Finset.mem_filter.mp ((hints_mem J').mp hJ')).2.1)
        J ((hints_mem J).mpr hJmem)
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hC₀_mem
    refine ⟨⟨i₀, hi₀_lt⟩, ?_, ?_⟩
    · change intLen J ≤ intLen (cores[i₀]'hi₀_lt); rw [hi₀_eq]; exact hC₀_len
    · change ¬ padsDisjoint L J (cores[i₀]'hi₀_lt); rw [hi₀_eq]; exact hC₀_nd
  obtain ⟨ω₀, hω₀⟩ := coreBlocks_dense_crossing_exists hL Bset hB C hC_le hC_disj hC_len_anti hcover_dense
  refine ⟨coreBlocks C ω₀, coreBlocks_isIntervalPartition C ω₀, ?_, hω₀⟩
  calc ∑ P ∈ (coreBlocks C ω₀).filter (fun P => 1 < P.card), (P.card : ℝ) ^ 2
      ≤ 121 * (L : ℝ) ^ 2 * ∑ i : Fin m, ((intLen (C i) : ℕ) : ℝ) ^ 2 := coreBlocks_sq_sum_le hL C hC_le ω₀
    _ ≤ 121 * (L : ℝ) ^ 2 * ((Bset.card : ℝ) / a) :=
        mul_le_mul_of_nonneg_left hcores_sq_sum (by positivity)
    _ = 121 * (L : ℝ) ^ 2 * (Bset.card : ℝ) / a := by ring

end PaddedIntervalPartition

/-! ## Section 4: Dyadic Scale Summation for Sparse Two-Busy Ordered Pairs -/

section SparseScaleSummation

/-- Helper: the count of positive natural numbers `d ≥ 1` strictly below `M : ℝ` (`0 ≤ M`) is
bounded by `M`. -/
private lemma card_pos_nat_lt_le {S : Finset ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hpos : ∀ d ∈ S, 1 ≤ d) (hlt : ∀ d ∈ S, (d : ℝ) < M) :
    (S.card : ℝ) ≤ M := by
  by_cases hSne : S.Nonempty
  · let m := S.max' hSne
    have hmS : m ∈ S := Finset.max'_mem S hSne
    have hsub : S ⊆ Finset.Icc 1 m := fun d hd =>
      Finset.mem_Icc.mpr ⟨hpos d hd, Finset.le_max' S d hd⟩
    have hcard : S.card ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hcast : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
    exact hcast.trans (le_of_lt (hlt m hmS))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    exact hM

/-- **Sparse Ordered-Pair Two-Busy Scale Summation (`sparse_pairs_two_busy_bound`):**
Let `Bset` be a set of strictly ordered pairs `(i, j)` (`i < j`) on `Fin n`, and `Cand ⊆ Bset`
satisfy:
- Every `p ∈ Cand` has length `j - i ≥ 1 / δ`,
- Every interval `[l, r]` containing any `p ∈ Cand` has `intervalCount Bset l r ≤ b * (r - l + 1)^2`,
- Both endpoints of every `p ∈ Cand` have at least `δ * (j - i)` incident pairs in `Bset` toward
  the other endpoint inside `[i, j]`.
Then for any `S_max : ℕ` with `6 / δ ≤ 2 ^ S_max`:
`|Cand| ≤ 108 * S_max * b * |Bset| / δ^2`. -/
theorem sparse_pairs_two_busy_bound {n : ℕ} (Bset Cand : Finset (Fin n × Fin n))
    (hB : ∀ p ∈ Bset, p.1.1 < p.2.1) (hCand : Cand ⊆ Bset)
    {δ b : ℝ} (hδ_pos : 0 < δ) (hb_pos : 0 < b)
    {S_max : ℕ} (hS : 6 / δ ≤ (2 : ℝ) ^ S_max)
    (hsparse : ∀ p ∈ Cand, ∀ l r : ℕ, l ≤ p.1.1 → p.2.1 ≤ r → r < n →
      (intervalCount Bset l r : ℝ) ≤ b * ((r - l + 1 : ℕ) : ℝ) ^ 2)
    (hbusyL : ∀ p ∈ Cand,
      δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) ≤
        ((Bset.filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1).card : ℝ))
    (hbusyR : ∀ p ∈ Cand,
      δ * ((p.2.1 - p.1.1 : ℕ) : ℝ) ≤
        ((Bset.filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1).card : ℝ)) :
    (Cand.card : ℝ) ≤ 108 * (S_max : ℝ) * b * (Bset.card : ℝ) / δ ^ 2 := by
  -- Dyadic scale index `k ∈ range n` with `r = 2^k ≤ p.2 - p.1 < 2 * r`,
  -- and block index `m ∈ range (n + 1)` with `m * r ≤ p.1 < (m + 1) * r`.
  let Kset (k m : ℕ) : Finset (Fin n × Fin n) :=
    Cand.filter fun p =>
      2 ^ k ≤ p.2.1 - p.1.1 ∧ p.2.1 - p.1.1 < 2 * 2 ^ k ∧
      m * 2 ^ k ≤ p.1.1 ∧ p.1.1 < (m + 1) * 2 ^ k
  let Wset (k m : ℕ) : Finset (Fin n × Fin n) :=
    Bset.filter fun q =>
      m * 2 ^ k ≤ q.1.1 ∧ q.2.1 < (m + 3) * 2 ^ k ∧
      δ * ((2 ^ k : ℕ) : ℝ) / 2 ≤ ((q.2.1 - q.1.1 : ℕ) : ℝ)
  -- Step 1: Every `p ∈ Cand` belongs to some `Kset k m` with `k < n` and `m ≤ n`.
  have hCand_sub : Cand ⊆ (Finset.range n ×ˢ Finset.range (n + 1)).biUnion (fun km => Kset km.1 km.2) := by
    intro p hp
    have hlt := hB p (hCand hp)
    have hlen_pos : 1 ≤ p.2.1 - p.1.1 := by omega
    let k := Nat.log 2 (p.2.1 - p.1.1)
    have hk_lo : 2 ^ k ≤ p.2.1 - p.1.1 := Nat.pow_log_le_self 2 (by omega)
    have hk_hi : p.2.1 - p.1.1 < 2 * 2 ^ k := by
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (p.2.1 - p.1.1)
      rw [pow_succ'] at this; exact this
    have hk_lt_n : k < n := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : p.2.1 < n := p.2.isLt
      omega
    let m := p.1.1 / 2 ^ k
    have hm_le : m < n + 1 := by
      have h1 : m ≤ p.1.1 := Nat.div_le_self _ _
      have h2 : p.1.1 < n := p.1.isLt
      omega
    have hm_lo : m * 2 ^ k ≤ p.1.1 := Nat.div_mul_le_self _ _
    have hm_hi : p.1.1 < (m + 1) * 2 ^ k := by
      have hpos : 0 < 2 ^ k := pow_pos (by omega) k
      have := Nat.div_add_mod p.1.1 (2 ^ k)
      have := Nat.mod_lt p.1.1 hpos
      dsimp only [m]
      nlinarith
    exact Finset.mem_biUnion.mpr ⟨(k, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt_n,
      Finset.mem_range.mpr hm_le⟩, Finset.mem_filter.mpr ⟨hp, hk_lo, hk_hi, hm_lo, hm_hi⟩⟩
  -- Step 2: For each `(k, m)`, `|Kset k m| ≤ 36 * b * |Wset k m| / δ^2`.
  have hper_km : ∀ k m : ℕ, ((Kset k m).card : ℝ) ≤ 36 * b * ((Wset k m).card : ℝ) / δ ^ 2 := by
    intro k m
    by_cases hne : (Kset k m).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      obtain ⟨hp₀C, hlen0_lo, hlen0_hi, hm0_lo, hm0_hi⟩ := Finset.mem_filter.mp hp₀
      set r : ℕ := 2 ^ k
      have hr_pos : 0 < r := pow_pos (by omega) k
      have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hm1_eq : (m + 1) * r = m * r + r := by ring
      have hm3_eq : (m + 3) * r = m * r + 3 * r := by ring
      -- Clip right endpoint of `K'` to `n - 1`.
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p₀.2.isLt
      let rHi : ℕ := min (n - 1) ((m + 3) * r - 1)
      have hp₀_in_K' : m * r ≤ p₀.1.1 ∧ p₀.2.1 ≤ rHi ∧ rHi < n := by
        have hp2_lt : p₀.2.1 < n := p₀.2.isLt
        have hp2_le : p₀.2.1 ≤ (m + 3) * r - 1 := by omega
        exact ⟨hm0_lo, le_min (by omega) hp2_le, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
      have hK'_len : rHi - m * r + 1 ≤ 3 * r := by
        have h1 : rHi ≤ (m + 3) * r - 1 := min_le_right _ _
        omega
      -- Sparsity bound on `Wset k m`: `|Wset k m| ≤ intervalCount Bset (m*r) rHi ≤ 9 * b * r^2`.
      have hW_le : ((Wset k m).card : ℝ) ≤ 9 * b * (r : ℝ) ^ 2 := by
        have hsubW : Wset k m ⊆ Bset.filter (fun q => m * r ≤ q.1.1 ∧ q.2.1 ≤ rHi) := by
          intro q hq
          obtain ⟨hqB, hq1, hq2, _⟩ := Finset.mem_filter.mp hq
          have hq2n : q.2.1 ≤ n - 1 := by have := q.2.isLt; omega
          change q.2.1 < (m + 3) * r at hq2
          exact Finset.mem_filter.mpr ⟨hqB, hq1, le_min hq2n (by omega)⟩
        have h1 : ((Wset k m).card : ℝ) ≤ (intervalCount Bset (m * r) rHi : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubW
        have h2 := hsparse p₀ hp₀C (m * r) rHi hp₀_in_K'.1 hp₀_in_K'.2.1 hp₀_in_K'.2.2
        have h3 : ((rHi - m * r + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * (r : ℝ)) ^ 2 := by
          have hc : ((rHi - m * r + 1 : ℕ) : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hK'_len
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
        nlinarith
      -- Left busy positions `Lpos` and right busy positions `Rpos`.
      let Lpos : Finset (Fin n) := (Kset k m).image Prod.fst
      let Rpos : Finset (Fin n) := (Kset k m).image Prod.snd
      have hK_le_prod : (Kset k m).card ≤ Lpos.card * Rpos.card := by
        have hsub : Kset k m ⊆ Lpos ×ˢ Rpos := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
        exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_product Lpos Rpos))
      -- Bound `|Lpos| * (δ * r / 2) ≤ |Wset k m|`.
      have hLpos_bound : (Lpos.card : ℝ) * (δ * (r : ℝ) / 2) ≤ ((Wset k m).card : ℝ) := by
        have hper_i : ∀ i ∈ Lpos, δ * (r : ℝ) / 2 ≤ ((Wset k m).filter fun q => q.1 = i).card := by
          intro i hi
          obtain ⟨p, hpK, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨hpC, hp_lo, hp_hi, hpm_lo, hpm_hi⟩ := Finset.mem_filter.mp hpK
          let AllI := Bset.filter fun q => q.1 = p.1 ∧ q.2.1 ≤ p.2.1
          let ShortI := AllI.filter fun q => ((q.2.1 - q.1.1 : ℕ) : ℝ) < δ * (r : ℝ) / 2
          let LongI := AllI.filter fun q => δ * (r : ℝ) / 2 ≤ ((q.2.1 - q.1.1 : ℕ) : ℝ)
          have hAll_ge : δ * (r : ℝ) ≤ (AllI.card : ℝ) := by
            have h1 := hbusyL p hpC
            have h2 : (r : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ) := by exact_mod_cast hp_lo
            nlinarith
          have hShort_le : (ShortI.card : ℝ) ≤ δ * (r : ℝ) / 2 := by
            let diffs : Finset ℕ := ShortI.image fun q => q.2.1 - q.1.1
            have hinj : Set.InjOn (fun q : Fin n × Fin n => q.2.1 - q.1.1) ShortI := by
              intro q₁ h1 q₂ h2 hEq
              have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
              have h2' := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
              have hlt1 := hB q₁ h1'.1
              have hlt2 := hB q₂ h2'.1
              have hfst : q₁.1 = q₂.1 := h1'.2.1.trans h2'.2.1.symm
              dsimp only at hEq
              exact Prod.ext hfst (Fin.ext (by rw [hfst] at hEq; omega))
            have hcard_eq : ShortI.card = diffs.card := (Finset.card_image_of_injOn hinj).symm
            rw [hcard_eq]
            refine card_pos_nat_lt_le (by positivity) ?_ ?_
            · intro d hd
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
              have := hB q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              omega
            · intro d hd
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
              exact (Finset.mem_filter.mp hq).2
          have hsplit : LongI.card + ShortI.card = AllI.card := by
            have h := Finset.card_filter_add_card_filter_not (s := AllI)
              (p := fun q => δ * (r : ℝ) / 2 ≤ ((q.2.1 - q.1.1 : ℕ) : ℝ))
            simpa only [not_le] using h
          have hLong_sub : LongI ⊆ (Wset k m).filter fun q => q.1 = p.1 := by
            intro q hq
            obtain ⟨hqAll, hqLong⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqB, hq1, hq2⟩ := Finset.mem_filter.mp hqAll
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqB, ?_, ?_, hqLong⟩, hq1⟩
            · rw [hq1]; exact hpm_lo
            · change q.2.1 < (m + 3) * r
              change p.2.1 - p.1.1 < 2 * r at hp_hi
              change p.1.1 < (m + 1) * r at hpm_hi
              omega
          have hLong_le : (LongI.card : ℝ) ≤ (((Wset k m).filter fun q => q.1 = p.1).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hLong_sub
          have hspR : (LongI.card : ℝ) + (ShortI.card : ℝ) = (AllI.card : ℝ) := by exact_mod_cast hsplit
          linarith
        have hdisj : (Lpos : Set (Fin n)).PairwiseDisjoint (fun i => (Wset k m).filter fun q => q.1 = i) := by
          intro i₁ _ i₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro q h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hsum_le : ∑ i ∈ Lpos, (((Wset k m).filter fun q => q.1 = i).card : ℝ) ≤ ((Wset k m).card : ℝ) := by
          have hnat : ∑ i ∈ Lpos, ((Wset k m).filter fun q => q.1 = i).card ≤ (Wset k m).card := by
            rw [← Finset.card_biUnion hdisj]
            exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
          exact_mod_cast hnat
        calc (Lpos.card : ℝ) * (δ * (r : ℝ) / 2)
            = ∑ _i ∈ Lpos, δ * (r : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Lpos, (((Wset k m).filter fun q => q.1 = i).card : ℝ) := Finset.sum_le_sum hper_i
          _ ≤ ((Wset k m).card : ℝ) := hsum_le
      -- Symmetrically bound `|Rpos| * (δ * r / 2) ≤ |Wset k m|`.
      have hRpos_bound : (Rpos.card : ℝ) * (δ * (r : ℝ) / 2) ≤ ((Wset k m).card : ℝ) := by
        have hper_j : ∀ j ∈ Rpos, δ * (r : ℝ) / 2 ≤ ((Wset k m).filter fun q => q.2 = j).card := by
          intro j hj
          obtain ⟨p, hpK, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨hpC, hp_lo, hp_hi, hpm_lo, hpm_hi⟩ := Finset.mem_filter.mp hpK
          let AllJ := Bset.filter fun q => q.2 = p.2 ∧ p.1.1 ≤ q.1.1
          let ShortJ := AllJ.filter fun q => ((q.2.1 - q.1.1 : ℕ) : ℝ) < δ * (r : ℝ) / 2
          let LongJ := AllJ.filter fun q => δ * (r : ℝ) / 2 ≤ ((q.2.1 - q.1.1 : ℕ) : ℝ)
          have hAll_ge : δ * (r : ℝ) ≤ (AllJ.card : ℝ) := by
            have h1 := hbusyR p hpC
            have h2 : (r : ℝ) ≤ ((p.2.1 - p.1.1 : ℕ) : ℝ) := by exact_mod_cast hp_lo
            nlinarith
          have hShort_le : (ShortJ.card : ℝ) ≤ δ * (r : ℝ) / 2 := by
            let diffs : Finset ℕ := ShortJ.image fun q => q.2.1 - q.1.1
            have hinj : Set.InjOn (fun q : Fin n × Fin n => q.2.1 - q.1.1) ShortJ := by
              intro q₁ h1 q₂ h2 hEq
              have h1' := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
              have h2' := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
              have hlt1 := hB q₁ h1'.1
              have hlt2 := hB q₂ h2'.1
              have hsnd : q₁.2 = q₂.2 := h1'.2.1.trans h2'.2.1.symm
              dsimp only at hEq
              exact Prod.ext (Fin.ext (by rw [hsnd] at hEq; omega)) hsnd
            have hcard_eq : ShortJ.card = diffs.card := (Finset.card_image_of_injOn hinj).symm
            rw [hcard_eq]
            refine card_pos_nat_lt_le (by positivity) ?_ ?_
            · intro d hd
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
              have := hB q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              omega
            · intro d hd
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
              exact (Finset.mem_filter.mp hq).2
          have hsplit : LongJ.card + ShortJ.card = AllJ.card := by
            have h := Finset.card_filter_add_card_filter_not (s := AllJ)
              (p := fun q => δ * (r : ℝ) / 2 ≤ ((q.2.1 - q.1.1 : ℕ) : ℝ))
            simpa only [not_le] using h
          have hLong_sub : LongJ ⊆ (Wset k m).filter fun q => q.2 = p.2 := by
            intro q hq
            obtain ⟨hqAll, hqLong⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqB, hq2, hq1⟩ := Finset.mem_filter.mp hqAll
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqB, ?_, ?_, hqLong⟩, hq2⟩
            · omega
            · rw [hq2]
              change p.2.1 < (m + 3) * r
              change p.2.1 - p.1.1 < 2 * r at hp_hi
              change p.1.1 < (m + 1) * r at hpm_hi
              omega
          have hLong_le : (LongJ.card : ℝ) ≤ (((Wset k m).filter fun q => q.2 = p.2).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hLong_sub
          have hspR : (LongJ.card : ℝ) + (ShortJ.card : ℝ) = (AllJ.card : ℝ) := by exact_mod_cast hsplit
          linarith
        have hdisj : (Rpos : Set (Fin n)).PairwiseDisjoint (fun j => (Wset k m).filter fun q => q.2 = j) := by
          intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro q h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hsum_le : ∑ j ∈ Rpos, (((Wset k m).filter fun q => q.2 = j).card : ℝ) ≤ ((Wset k m).card : ℝ) := by
          have hnat : ∑ j ∈ Rpos, ((Wset k m).filter fun q => q.2 = j).card ≤ (Wset k m).card := by
            rw [← Finset.card_biUnion hdisj]
            exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
          exact_mod_cast hnat
        calc (Rpos.card : ℝ) * (δ * (r : ℝ) / 2)
            = ∑ _j ∈ Rpos, δ * (r : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Rpos, (((Wset k m).filter fun q => q.2 = j).card : ℝ) := Finset.sum_le_sum hper_j
          _ ≤ ((Wset k m).card : ℝ) := hsum_le
      -- Combine: `|Kset| ≤ |Lpos| * |Rpos| ≤ 4 * w^2 / (δ^2 * r^2) ≤ 36 * b * w / δ^2`.
      have hden_pos : 0 < δ * (r : ℝ) / 2 := by positivity
      have hL_div : (Lpos.card : ℝ) ≤ ((Wset k m).card : ℝ) / (δ * (r : ℝ) / 2) :=
        (le_div_iff₀ hden_pos).mpr hLpos_bound
      have hR_div : (Rpos.card : ℝ) ≤ ((Wset k m).card : ℝ) / (δ * (r : ℝ) / 2) :=
        (le_div_iff₀ hden_pos).mpr hRpos_bound
      have hK_R : ((Kset k m).card : ℝ) ≤ (Lpos.card : ℝ) * (Rpos.card : ℝ) := by
        exact_mod_cast hK_le_prod
      have hprod : (Lpos.card : ℝ) * (Rpos.card : ℝ) ≤
          4 * ((Wset k m).card : ℝ) * ((Wset k m).card : ℝ) / (δ ^ 2 * (r : ℝ) ^ 2) := by
        have h1 := mul_le_mul hL_div hR_div (Nat.cast_nonneg _) (by positivity)
        have hid : (((Wset k m).card : ℝ) / (δ * (r : ℝ) / 2)) *
            (((Wset k m).card : ℝ) / (δ * (r : ℝ) / 2)) =
            4 * ((Wset k m).card : ℝ) * ((Wset k m).card : ℝ) / (δ ^ 2 * (r : ℝ) ^ 2) := by
          field_simp [ne_of_gt hδ_pos, ne_of_gt hr_posR]
          ring
        linarith
      have hfinal : 4 * ((Wset k m).card : ℝ) * ((Wset k m).card : ℝ) / (δ ^ 2 * (r : ℝ) ^ 2) ≤
          36 * b * ((Wset k m).card : ℝ) / δ ^ 2 := by
        have hnum : 4 * ((Wset k m).card : ℝ) * ((Wset k m).card : ℝ) ≤
            4 * (9 * b * (r : ℝ) ^ 2) * ((Wset k m).card : ℝ) := by
          have h1 : 4 * ((Wset k m).card : ℝ) ≤ 4 * (9 * b * (r : ℝ) ^ 2) := by linarith
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ δ ^ 2 * (r : ℝ) ^ 2)
        have hid : 4 * (9 * b * (r : ℝ) ^ 2) * ((Wset k m).card : ℝ) / (δ ^ 2 * (r : ℝ) ^ 2) =
            36 * b * ((Wset k m).card : ℝ) / δ ^ 2 := by
          field_simp [ne_of_gt hδ_pos, ne_of_gt hr_posR]
          ring
        linarith
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  -- Step 3: Double-count `∑_k ∑_m |Wset k m| ≤ 3 * S_max * |Bset|`.
  have hsum_W : ∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1), (Wset km.1 km.2).card ≤
      3 * S_max * Bset.card := by
    have hswap : ∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1), (Wset km.1 km.2).card =
        ∑ q ∈ Bset, ((Finset.range n ×ˢ Finset.range (n + 1)).filter fun km => q ∈ Wset km.1 km.2).card := by
      have hrew : ∀ km : ℕ × ℕ, (Wset km.1 km.2).card = ∑ q ∈ Bset, if q ∈ Wset km.1 km.2 then 1 else 0 := by
        intro km
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext q; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
      simp_rw [hrew]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by simp
    rw [hswap]
    calc ∑ q ∈ Bset, ((Finset.range n ×ˢ Finset.range (n + 1)).filter fun km => q ∈ Wset km.1 km.2).card
        ≤ ∑ _q ∈ Bset, 3 * S_max := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq_lt : q.1.1 < q.2.1 := hB q hq
          let Kvalid : Finset ℕ := (Finset.range n).filter fun k =>
            q.2.1 - q.1.1 < 3 * 2 ^ k ∧ δ * ((2 ^ k : ℕ) : ℝ) / 2 ≤ ((q.2.1 - q.1.1 : ℕ) : ℝ)
          let Mvalid (k : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun m =>
            m * 2 ^ k ≤ q.1.1 ∧ q.1.1 < (m + 3) * 2 ^ k
          have hsub_km : ((Finset.range n ×ˢ Finset.range (n + 1)).filter fun km => q ∈ Wset km.1 km.2) ⊆
              ((Kvalid.sigma Mvalid).image fun x => (x.1, x.2)) := by
            intro ⟨k, m⟩ hkm
            obtain ⟨hprod, hqW⟩ := Finset.mem_filter.mp hkm
            obtain ⟨hkR, hmR⟩ := Finset.mem_product.mp hprod
            obtain ⟨_, hq1, hq2, hqL⟩ := Finset.mem_filter.mp hqW
            refine Finset.mem_image.mpr ⟨⟨k, m⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
            · dsimp only at *
              have hm3 : (m + 3) * 2 ^ k = m * 2 ^ k + 3 * 2 ^ k := by ring
              exact Finset.mem_filter.mpr ⟨hkR, by omega, hqL⟩
            · dsimp only at *
              exact Finset.mem_filter.mpr ⟨hmR, hq1, by omega⟩
          -- At most `3` valid `m` for each `k`.
          have hM_le3 : ∀ k : ℕ, (Mvalid k).card ≤ 3 := by
            intro k
            let m0 := q.1.1 / 2 ^ k
            have hsubM : Mvalid k ⊆ Finset.Icc (m0 - 2) m0 := by
              intro m hm
              obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hm
              have hpos : 0 < 2 ^ k := pow_pos (by omega) k
              have hdiv := Nat.div_add_mod q.1.1 (2 ^ k)
              have hmod := Nat.mod_lt q.1.1 hpos
              have hm_le : m ≤ m0 := by
                by_contra hgt; push Not at hgt
                have : (m0 + 1) * 2 ^ k ≤ m * 2 ^ k := Nat.mul_le_mul_right _ hgt
                dsimp only [m0] at *
                nlinarith
              have hm_ge : m0 - 2 ≤ m := by
                by_contra hlt; push Not at hlt
                have : (m + 3) * 2 ^ k ≤ m0 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
                have hmc : 2 ^ k * (q.1.1 / 2 ^ k) = (q.1.1 / 2 ^ k) * 2 ^ k := mul_comm _ _
                dsimp only [m0] at *
                omega
              exact Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩
            calc (Mvalid k).card ≤ (Finset.Icc (m0 - 2) m0).card := Finset.card_le_card hsubM
              _ = m0 + 1 - (m0 - 2) := Nat.card_Icc _ _
              _ ≤ 3 := by omega
          -- At most `S_max` valid scales `k`.
          have hK_le : Kvalid.card ≤ S_max := by
            by_cases hKne : Kvalid.Nonempty
            · let kMin := Kvalid.min' hKne
              let kMax := Kvalid.max' hKne
              have hmin := (Finset.mem_filter.mp (Finset.min'_mem Kvalid hKne)).2
              have hmax := (Finset.mem_filter.mp (Finset.max'_mem Kvalid hKne)).2
              have hk_le : kMin ≤ kMax := Finset.min'_le Kvalid kMax (Finset.max'_mem Kvalid hKne)
              have hpow_lt : (2 : ℝ) ^ (kMax - kMin) < (2 : ℝ) ^ S_max := by
                have h1 : ((q.2.1 - q.1.1 : ℕ) : ℝ) < 3 * (2 : ℝ) ^ kMin := by exact_mod_cast hmin.1
                have h2 : δ * (2 : ℝ) ^ kMax / 2 ≤ ((q.2.1 - q.1.1 : ℕ) : ℝ) := by
                  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmax.2
                have h2min_pos : (0 : ℝ) < (2 : ℝ) ^ kMin := by positivity
                have hsplit : (2 : ℝ) ^ kMax = (2 : ℝ) ^ (kMax - kMin) * (2 : ℝ) ^ kMin := by
                  rw [← pow_add, Nat.sub_add_cancel hk_le]
                rw [hsplit] at h2
                have h3 : (2 : ℝ) ^ (kMax - kMin) < 6 / δ := by
                  rw [lt_div_iff₀ hδ_pos]
                  nlinarith
                exact lt_of_lt_of_le h3 hS
              have hdiff_lt : kMax - kMin < S_max := by
                by_contra hge; push Not at hge
                have hpow_ge : (2 : ℝ) ^ S_max ≤ (2 : ℝ) ^ (kMax - kMin) :=
                  pow_le_pow_right₀ (by norm_num) hge
                linarith
              have hsubK : Kvalid ⊆ Finset.Icc kMin kMax := fun k hk =>
                Finset.mem_Icc.mpr ⟨Finset.min'_le Kvalid k hk, Finset.le_max' Kvalid k hk⟩
              calc Kvalid.card ≤ (Finset.Icc kMin kMax).card := Finset.card_le_card hsubK
                _ = kMax + 1 - kMin := Nat.card_Icc _ _
                _ ≤ S_max := by omega
            · rw [Finset.not_nonempty_iff_eq_empty.mp hKne, Finset.card_empty]
              exact Nat.zero_le _
          calc ((Finset.range n ×ˢ Finset.range (n + 1)).filter fun km => q ∈ Wset km.1 km.2).card
              ≤ ((Kvalid.sigma Mvalid).image fun x => (x.1, x.2)).card := Finset.card_le_card hsub_km
            _ ≤ (Kvalid.sigma Mvalid).card := Finset.card_image_le
            _ = ∑ k ∈ Kvalid, (Mvalid k).card := Finset.card_sigma Kvalid Mvalid
            _ ≤ ∑ _k ∈ Kvalid, 3 := Finset.sum_le_sum fun k _ => hM_le3 k
            _ = Kvalid.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ S_max * 3 := Nat.mul_le_mul_right 3 hK_le
            _ = 3 * S_max := mul_comm _ _
      _ = 3 * S_max * Bset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 4: Sum `hper_km` over all `(k, m)` and apply `hsum_W`.
  have hCand_sum : (Cand.card : ℝ) ≤
      ∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1), ((Kset km.1 km.2).card : ℝ) := by
    have hnat : Cand.card ≤ ∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1), (Kset km.1 km.2).card :=
      (Finset.card_le_card hCand_sub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  calc (Cand.card : ℝ)
      ≤ ∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1), ((Kset km.1 km.2).card : ℝ) := hCand_sum
    _ ≤ ∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1),
          (36 * b / δ ^ 2) * ((Wset km.1 km.2).card : ℝ) := by
        refine Finset.sum_le_sum fun km _ => ?_
        have := hper_km km.1 km.2
        have hrew : 36 * b * ((Wset km.1 km.2).card : ℝ) / δ ^ 2 =
            (36 * b / δ ^ 2) * ((Wset km.1 km.2).card : ℝ) := by ring
        linarith
    _ = (36 * b / δ ^ 2) * ∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1), ((Wset km.1 km.2).card : ℝ) :=
        (Finset.mul_sum ..).symm
    _ ≤ (36 * b / δ ^ 2) * (3 * (S_max : ℝ) * (Bset.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcast : ((∑ km ∈ Finset.range n ×ˢ Finset.range (n + 1), (Wset km.1 km.2).card : ℕ) : ℝ) ≤
            ((3 * S_max * Bset.card : ℕ) : ℝ) := by exact_mod_cast hsum_W
        simpa [Nat.cast_sum, Nat.cast_mul] using hcast
    _ = 108 * (S_max : ℝ) * b * (Bset.card : ℝ) / δ ^ 2 := by ring

end SparseScaleSummation

end DATG.Core.LinearTripleNibble
